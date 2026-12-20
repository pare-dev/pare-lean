import Lean
import PareLean

open PareLean
open PareLean.Report
open PareLean.Baseline
open PareLean.Config
open PareLean.Directives
open PareLean.Discovery
open PareLean.Dag
open PareLean.Dedup
open PareLean.Soundness
open PareLean.Verifier
open PareLean.Autofix
open PareLean.Cli

private def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"FAIL [{label}]:\n  actual:   {repr actual}\n  expected: {repr expected}"

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL [{label}]: expected true, got false"

private def mkSampleDiag (ruleId : String) (line : Nat := 10) (sev : Severity := .error) (str : Strength := .hard) : Diagnostic :=
  { ruleId := ruleId
    severity := sev
    strength := str
    file := "Sample.lean"
    line := line
    col := 1
    message := s!"violation for {ruleId}"
    fingerprint := PareLean.Sha256.fingerprint ruleId "Sample.lean" s!"{ruleId}:{line}" }

private def testSha256AndReport : IO Unit := do
  -- FIPS 180-4 vectors
  assertEq "sha256-empty"
    (PareLean.Sha256.hashString "")
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  assertEq "sha256-abc"
    (PareLean.Sha256.hashString "abc")
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

  let fp := PareLean.Sha256.fingerprint "dag/import-cycle" "A.lean" "A->B->A"
  assertTrue "fingerprint-prefix" (fp.startsWith "sha256:")
  assertEq "fingerprint-len" fp.length 71

  let d1 := mkSampleDiag "dag/import-cycle" 12
  let d2 := { mkSampleDiag "dedup/exact-ast-clone" 4 .warning .strong with suppressed := true, suppressionReason := none }
  let d3 := { mkSampleDiag "hygiene/ad-hoc-bypass" 8 .note .weak with suppressed := true, suppressionReason := some "justified" }
  let rep := mkReport PareLean.version PareLean.specRef [d1, d2, d3]
  -- Canonical sorting: line 4, then 8, then 12
  assertEq "sorted-lines" (rep.diagnostics.map (·.line)) [4, 8, 12]
  assertEq "summary-errors" rep.summary.errors 1
  assertEq "summary-strong" rep.summary.strongWarnings 1
  assertEq "summary-weak" rep.summary.weakWarnings 1
  assertEq "summary-supp-unreasoned" rep.summary.suppressedUnreasoned 1
  assertEq "summary-supp-reasoned" rep.summary.suppressedReasoned 1

  let json := rep.toJson
  assertTrue "json-schema-version" (hasSubstr json "\"schema_version\":\"0.1\"")
  assertTrue "json-tool" (hasSubstr json "\"tool\":\"pare-lean\"")
  assertTrue "json-tool-version" (hasSubstr json s!"\"tool_version\":\"{PareLean.version}\"")
  assertTrue "json-spec-ref" (hasSubstr json s!"\"spec_ref\":\"{PareLean.specRef}\"")
  assertTrue "json-summary" (hasSubstr json "\"summary\":{\"errors\":1,\"strong_warnings\":1,\"weak_warnings\":1,\"suppressed_unreasoned\":1,\"suppressed_reasoned\":1}")
  assertTrue "json-fingerprint" (hasSubstr json "\"fingerprint\":\"sha256:")

private def testExitCodesConformance : IO Unit := do
  let clean := mkReport PareLean.version PareLean.specRef []
  assertEq "clean-repo-exits-zero" (exitCode clean false) 0

  let warnOnly := mkReport PareLean.version PareLean.specRef [
    mkSampleDiag "dedup/near-ast-clone" 1 .warning .strong,
    mkSampleDiag "dedup/near-ast-clone" 2 .warning .strong,
    mkSampleDiag "hygiene/ad-hoc-bypass" 3 .note .weak
  ]
  assertEq "strong-warnings-without-fail-on-warn-exits-zero" (exitCode warnOnly false) 0
  assertEq "strong-warnings-with-fail-on-warn-exits-one" (exitCode warnOnly true) 1

  let errRep := mkReport PareLean.version PareLean.specRef [mkSampleDiag "dag/import-cycle" 1 .error .hard]
  assertEq "policy-error-exits-one" (exitCode errRep false) 1

  match parseArgs ["check", "--nonexistent-flag"] with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "FAIL [invalid-config-or-unknown-flag-exits-two]: expected parse error"

private def testGovernanceLocksConformance : IO Unit := do
  -- Case 1: inline-cannot-relax-require-suppression-reason
  let repoCfg1 : Config := { governance := { inlineConfig := .allow, requireSuppressionReason := true } }
  let src1 :=
    "-- /// pare\n" ++
    "-- [governance]\n" ++
    "-- require_suppression_reason = false\n" ++
    "-- ///\n" ++
    "def f := 1 -- pare: ignore dedup/similar-signature\n"
  let fd1 := scanFile src1
  match applySuppressions repoCfg1 fd1 [mkSampleDiag "dedup/similar-signature" 5 .error .hard] with
  | .error e => throw <| IO.userError s!"FAIL [gov-1]: {e}"
  | .ok [d] =>
    assertEq "gov-1-sev" d.severity .error
    assertEq "gov-1-str" d.strength .hard
    assertEq "gov-1-exit" (exitCode (mkReport PareLean.version PareLean.specRef [d]) false) 1
  | .ok other => throw <| IO.userError s!"FAIL [gov-1]: unexpected count {other.length}"

  -- Case 2: inline-cannot-relax-forbid-inline-suppressions
  let repoCfg2 : Config := { governance := { inlineConfig := .allow, forbidInlineSuppressions := true } }
  let src2 :=
    "-- /// pare\n" ++
    "-- [governance]\n" ++
    "-- forbid_inline_suppressions = false\n" ++
    "-- ///\n" ++
    "def f := 1 -- pare: ignore hygiene/tracker-test-name -- intentional phase test\n"
  let fd2 := scanFile src2
  match applySuppressions repoCfg2 fd2 [mkSampleDiag "hygiene/tracker-test-name" 5 .warning .strong] with
  | .error e => throw <| IO.userError s!"FAIL [gov-2]: {e}"
  | .ok [d] =>
    assertEq "gov-2-sev" d.severity .error
    assertEq "gov-2-str" d.strength .hard
    assertEq "gov-2-exit" (exitCode (mkReport PareLean.version PareLean.specRef [d]) false) 1
  | .ok other => throw <| IO.userError s!"FAIL [gov-2]: unexpected count {other.length}"

  -- Case 3: inline-can-override-non-governance-rule
  let repoCfg3 : Config := {
    governance := { inlineConfig := .allow }
    ruleOverrides := [("dedup/similar-signature", .error)]
  }
  let src3 :=
    "-- /// pare\n" ++
    "-- [rules.dedup]\n" ++
    "-- similar-signature = \"warn\"\n" ++
    "-- ///\n" ++
    "def f := 1\n"
  let fd3 := scanFile src3
  match applySuppressions repoCfg3 fd3 [mkSampleDiag "dedup/similar-signature" 5 .error .hard] with
  | .error e => throw <| IO.userError s!"FAIL [gov-3]: {e}"
  | .ok [d] =>
    assertEq "gov-3-sev" d.severity .warning
    assertEq "gov-3-str" d.strength .strong
    assertEq "gov-3-exit" (exitCode (mkReport PareLean.version PareLean.specRef [d]) false) 0
  | .ok other => throw <| IO.userError s!"FAIL [gov-3]: unexpected count {other.length}"

private def testSuppressionVisibilityConformance : IO Unit := do
  -- Case 1: unreasoned-suppression-emits-strong-warning
  let cfgFalse : Config := { governance := { requireSuppressionReason := false } }
  let fd1 := scanFile "def x := 1 -- pare: ignore dedup/near-ast-clone\n"
  match applySuppressions cfgFalse fd1 [mkSampleDiag "dedup/near-ast-clone" 1 .error .hard] with
  | .ok [d] =>
    assertEq "supp-1-suppressed" d.suppressed true
    assertEq "supp-1-reason" d.suppressionReason none
    assertEq "supp-1-sev" d.severity .warning
    assertEq "supp-1-str" d.strength .strong
    let rep := mkReport PareLean.version PareLean.specRef [d]
    assertEq "supp-1-exit" (exitCode rep false) 0
    assertEq "supp-1-exit-fow" (exitCode rep true) 1
  | _ => throw <| IO.userError "FAIL [supp-1]"

  -- Case 2: blank-reason-treated-as-unreasoned
  let fd2 := scanFile "def x := 1 -- pare: ignore dedup/near-ast-clone --    \n"
  match applySuppressions cfgFalse fd2 [mkSampleDiag "dedup/near-ast-clone" 1 .error .hard] with
  | .ok [d] =>
    assertEq "supp-2-suppressed" d.suppressed true
    assertEq "supp-2-reason" d.suppressionReason none
    assertEq "supp-2-sev" d.severity .warning
    assertEq "supp-2-str" d.strength .strong
  | _ => throw <| IO.userError "FAIL [supp-2]"

  -- Case 3: reasoned-suppression-emits-weak-warning
  let cfgTrue : Config := { governance := { requireSuppressionReason := true } }
  let fd3 := scanFile "def x := 1 -- pare: ignore dedup/near-ast-clone -- intentionally mirrors wire protocol v1/v2\n"
  match applySuppressions cfgTrue fd3 [mkSampleDiag "dedup/near-ast-clone" 1 .error .hard] with
  | .ok [d] =>
    assertEq "supp-3-suppressed" d.suppressed true
    assertEq "supp-3-reason" d.suppressionReason (some "intentionally mirrors wire protocol v1/v2")
    assertEq "supp-3-sev" d.severity .note
    assertEq "supp-3-str" d.strength .weak
    assertEq "supp-3-exit" (exitCode (mkReport PareLean.version PareLean.specRef [d]) false) 0
  | _ => throw <| IO.userError "FAIL [supp-3]"

  -- Case 4: wildcard-namespace-suppression-matches
  let fd4 := scanFile "-- pare: file-ignore python/* -- posix-only pty integration suite\ndef x := 1\n"
  match applySuppressions cfgFalse fd4 [mkSampleDiag "python/unstubbed-termios-tty" 2 .error .hard] with
  | .ok [d] =>
    assertEq "supp-4-suppressed" d.suppressed true
    assertEq "supp-4-reason" d.suppressionReason (some "posix-only pty integration suite")
    assertEq "supp-4-sev" d.severity .note
    assertEq "supp-4-str" d.strength .weak
  | _ => throw <| IO.userError "FAIL [supp-4]"

private def testConfigLoader : IO Unit := do
  let toml :=
    "version = 1\n" ++
    "[project]\n" ++
    "preset = \"strict\"\n" ++
    "[governance]\n" ++
    "require_suppression_reason = true\n" ++
    "[rules.coverage]\n" ++
    "project_min = 90.0\n" ++
    "groups = { \"src/*\" = 95.0 }\n" ++
    "[languages.python.ext]\n" ++
    "invalid-dunder-all = \"error\"\n" ++
    "[languages.lean.ext]\n" ++
    "allow_axioms = [\"propext\", \"Quot.sound\"]\n" ++
    "max_probe_heartbeats = 15000\n"
  match parseToml toml with
  | .error e => throw <| IO.userError s!"FAIL [config-parse]: {e}"
  | .ok cfg =>
    assertEq "cfg-preset" cfg.project.preset .strict
    assertEq "cfg-req-reason" cfg.governance.requireSuppressionReason true
    assertEq "cfg-axioms" cfg.leanExt.allowAxioms ["propext", "Quot.sound"]
    assertEq "cfg-heartbeats" cfg.leanExt.maxProbeHeartbeats 15000

  match parseToml "unknown_key = 1\n" with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "FAIL [config-reject-unknown]: expected error"

private def testAdversarialDirectives : IO Unit := do
  -- Fake directives inside string literals, nested block comments, and docstrings
  let adversarial :=
    "def s : String := \"-- pare: file-ignore dag/* -- spoofed in string\"\n" ++
    "/- outer comment\n" ++
    "   /- nested comment\n" ++
    "      -- pare: file-ignore dag/* -- spoofed in nested block comment\n" ++
    "   -/\n" ++
    "   -- pare: file-ignore dedup/* -- still inside outer block comment\n" ++
    "-/\n" ++
    "/-- Docstring\n" ++
    "    -- pare: file-ignore hygiene/* -- spoofed in docstring\n" ++
    "-/\n" ++
    "-- pare: ignore-next-line dag/import-cycle -- real directive\n" ++
    "def ok := 1\n"
  let fd := scanFile adversarial
  assertEq "adv-directive-count" fd.directives.length 1
  match fd.directives with
  | [d] =>
    assertEq "adv-dir-line" d.line 11
    assertEq "adv-dir-action" d.action .ignoreNextLine
    assertEq "adv-dir-rules" d.rules ["dag/import-cycle"]
    assertEq "adv-dir-reason" d.reason (some "real directive")
  | _ => throw <| IO.userError "FAIL [adv-dir-match]"

  -- disable / enable range test
  let rangeSrc :=
    "-- pare: disable dedup/* -- legacy block\n" ++
    "def a := 1\n" ++
    "-- pare: enable dedup/*\n" ++
    "def b := 2\n"
  let fdRange := scanFile rangeSrc
  match applySuppressions Config.default fdRange [
    mkSampleDiag "dedup/exact-ast-clone" 2 .error .hard,
    mkSampleDiag "dedup/exact-ast-clone" 4 .error .hard
  ] with
  | .ok [dIn, dOut] =>
    assertEq "range-in-suppressed" dIn.suppressed true
    assertEq "range-in-sev" dIn.severity .note
    assertEq "range-out-suppressed" dOut.suppressed false
    assertEq "range-out-sev" dOut.severity .error
  | _ => throw <| IO.userError "FAIL [range-disable-enable]"

private def testMetaInvariants : IO Unit := do
  let lakefile ← IO.FS.readFile "lakefile.toml"
  assertTrue "meta-zero-external-deps" (!(hasSubstr lakefile "[[require]]"))
  assertTrue "meta-lakefile-version" (hasSubstr lakefile s!"version = \"{PareLean.version}\"")

  let specSync ← IO.FS.readFile ".spec-sync.toml"
  assertTrue "meta-spec-ref" (hasSubstr specSync s!"spec_ref = \"{PareLean.specRef}\"")
  assertTrue "meta-capabilities" (hasSubstr specSync "capabilities = [\"dag\", \"dedup\", \"hygiene\", \"autofix\"]")

  -- Verify all PareLean/*.lean files import only PareLean.* (zero external packages)
  let files ← discoverLeanFiles "PareLean"
  assertTrue "meta-parelean-files-nonempty" (!files.isEmpty)
  for f in files do
    let content ← IO.FS.readFile f
    for line in content.splitOn "\n" do
      let t := StrUtil.trimStr line
      if t.startsWith "import " then
        let modName := StrUtil.trimStr (StrUtil.dropStr t 7)
        assertTrue s!"meta-import-stdlib-only ({f}: {modName})"
          (modName.startsWith "PareLean" || modName.startsWith "Init" || modName.startsWith "Std" || modName.startsWith "Lean")

private def withTempDir (prefixName : String) (act : System.FilePath → IO α) : IO α := do
  let base ← Discovery.tempBaseDir "tmp-test"
  let now ← IO.monoNanosNow
  let dir := base / s!"{prefixName}-{now}"
  IO.FS.createDirAll dir
  try
    act dir
  finally
    if ← dir.pathExists then
      IO.FS.removeDirAll dir

private def testTautologicalCheckConformance : IO Unit := do
  -- self-comparison-flagged: x == x
  let d1 := Soundness.checkFile Config.default "T.lean" "def f (x : Nat) : Bool := x == x\n"
  assertEq "taut-self-eq-count" d1.length 1
  assertEq "taut-self-eq-rule" d1.head!.ruleId "hygiene/tautological-check"
  assertEq "taut-self-eq-sev" d1.head!.severity .error
  assertEq "taut-self-eq-str" d1.head!.strength .hard
  assertTrue "taut-self-eq-fp" (d1.head!.fingerprint.startsWith "sha256:")

  -- constant-comparison-flagged: 1 == 1
  let d2 := Soundness.checkFile Config.default "T.lean" "def g : Bool := 1 == 1\n"
  assertEq "taut-const-eq-count" d2.length 1
  assertEq "taut-const-eq-rule" d2.head!.ruleId "hygiene/tautological-check"

  -- always-true-assertion-flagged: assert True
  let d3 := Soundness.checkFile Config.default "T.lean" "def h := assert True\n"
  assertEq "taut-assert-true-count" d3.length 1
  assertEq "taut-assert-true-rule" d3.head!.ruleId "hygiene/tautological-check"

  -- distinct-operands-pass: got == want
  let d4 := Soundness.checkFile Config.default "T.lean" "def ok (got want : Nat) : Bool := got == want\n"
  assertEq "taut-distinct-pass" d4.length 0

  -- Regression: function application on LHS ending with same token as RHS (openai/math Solver.lean)
  let dApp := Soundness.checkFile Config.default "Solver.lean" "def f := do guard (color.getD w v == v)\n"
  assertEq "taut-fn-app-lhs-pass" dApp.length 0

  -- Regression: Lean 4 centered-dot section notation `· == ·` and `_ == _` wildcard
  let dDot := Soundness.checkFile Config.default "DSLLogic.lean" "def f := (h.map₂ g (· == ·)).test\n"
  assertEq "taut-centered-dot-pass" dDot.length 0
  let dHole := Soundness.checkFile Config.default "FetchSlot.lean" "def f := _ == _\n"
  assertEq "taut-wildcard-hole-pass" dHole.length 0

  -- Regression: parenthesized compound self-comparison still flagged
  let dCompound := Soundness.checkFile Config.default "T.lean" "def c (x : Nat) : Bool := (x + 1) == (x + 1)\n"
  assertEq "taut-compound-self-eq-count" dCompound.length 1
  assertEq "taut-compound-self-eq-rule" dCompound.head!.ruleId "hygiene/tautological-check"

  -- Vacuous Lean theorems: top-level (h : False), False → P, and P → True
  let d5 := Soundness.checkFile Config.default "T.lean" "theorem foo (P : Prop) : False → P := fun h => False.elim h\n"
  assertEq "taut-vacuous-false-count" d5.length 1
  assertEq "taut-vacuous-false-rule" d5.head!.ruleId "hygiene/tautological-check"

  let d5b := Soundness.checkFile Config.default "T.lean" "theorem bad (h : False) (P : Prop) : P := False.elim h\n"
  assertEq "taut-vacuous-false-binder-count" d5b.length 1
  assertEq "taut-vacuous-false-binder-rule" d5b.head!.ruleId "hygiene/tautological-check"

  let d6 := Soundness.checkFile Config.default "T.lean" "theorem bar (P : Prop) : P → True := fun _ => trivial\n"
  assertEq "taut-vacuous-true-count" d6.length 1
  assertEq "taut-vacuous-true-rule" d6.head!.ruleId "hygiene/tautological-check"

  -- Regression: False nested inside return-type combinators / type args (openai/math)
  let dNestedFalse := Soundness.checkFile Config.default "Eff.lean"
    ("theorem ok1 : Can (ALL (α : Sort u) [ERep α] (h : False), getE (h.elim : α)) := rfl\n" ++
     "theorem ok2 : Function.Injective (h.formMap (id : False → False)) := rfl\n" ++
     "theorem ok3 : ∃ r : R.Form False →ₗ[ℂ] R.RegularForms False, r = r := rfl\n")
  assertEq "taut-nested-false-pass" dNestedFalse.length 0

private def testAdversarialSoundnessAndImports : IO Unit := do
  -- Fake sorry / admit / sorryAx / axiom / import inside strings, nested block comments, docstrings
  let cleanAdversarial :=
    "/- outer\n" ++
    "   /- nested\n" ++
    "      import Fake.Cycle\n" ++
    "      sorry admit sorryAx\n" ++
    "      axiom fakeAxiom : False\n" ++
    "   -/\n" ++
    "   sorry\n" ++
    "-/\n" ++
    "/-- Docstring mentioning sorry, admit, sorryAx, axiom badAx, import Bad -/\n" ++
    "def msg : String := \"import Fake; sorry; admit; sorryAx; axiom nope\"\n"
  assertEq "adv-clean-imports" (Dag.parseImports cleanAdversarial) []
  assertEq "adv-clean-soundness" (Soundness.checkFile Config.default "Clean.lean" cleanAdversarial).length 0

  -- Real soundness evasions: sorry in by, macro_rules, elab, and custom non-whitelisted axiom
  let badSrc :=
    "theorem t1 : 1 = 1 := by\n  sorry\n" ++
    "macro_rules | `(tactic| mytac) => `(tactic| sorry)\n" ++
    "elab \"myelab\" : tactic => do pure (); sorry\n" ++
    "axiom myCustomAxiom : Nat\n" ++
    "axiom propext : Prop\n" -- whitelisted in default allow_axioms
  let badDiags := Soundness.checkFile Config.default "Bad.lean" badSrc
  -- Expect 4 diagnostics: 3 sorry + 1 myCustomAxiom (propext is whitelisted)
  assertEq "adv-bad-soundness-count" badDiags.length 4
  assertTrue "adv-bad-all-soundness" (badDiags.all (fun d => d.ruleId == "lean/silenced-non-validity"))

  -- Regression: `admit` as structure field/variable/argument vs genuine tactic uses
  let admitNonTacticSrc :=
    "structure Gate where\n" ++
    "  admit {p} : Fund X p → Admissible X p\n" ++
    "def mkGate : Gate := { admit := admissible }\n" ++
    "def packet (ready : admit 0 x) := let bottom : Admissible admit 0 := f admit data[1]!\n"
  assertEq "adv-admit-non-tactic-pass" (Soundness.checkFile Config.default "Gate.lean" admitNonTacticSrc).length 0

  let admitTacticSrc :=
    "theorem badAdmit1 : 1 = 2 := by admit\n" ++
    "theorem badAdmit2 : 1 = 2 := by simp; admit\n" ++
    "theorem badAdmit3 : 1 = 2 := by\n  admit\n"
  let admitTacticDiags := Soundness.checkFile Config.default "BadAdmit.lean" admitTacticSrc
  assertEq "adv-admit-tactic-count" admitTacticDiags.length 3
  assertTrue "adv-admit-tactic-all-rule" (admitTacticDiags.all (fun d => d.ruleId == "lean/silenced-non-validity"))

private def testDagRules : IO Unit := do
  -- 1. Cycle detection: A -> B -> A
  let modsCycle : Array ModuleInfo := #[
    { relPath := "A.lean", modName := "A", imports := [(1, "B")] },
    { relPath := "B.lean", modName := "B", imports := [(1, "A")] }
  ]
  let cDiags := Dag.checkDag Config.default modsCycle
  assertEq "dag-cycle-count" cDiags.length 1
  assertEq "dag-cycle-rule" cDiags.head!.ruleId "dag/import-cycle"
  assertEq "dag-cycle-sev" cDiags.head!.severity .error

  -- 2. Layer violation: Core (layer 0) imports Cli (layer 1)
  let cfgLayers : Config := { dag := { layers := ["Core", "Cli"], maxTransitiveImports := 25 } }
  let modsLayer : Array ModuleInfo := #[
    { relPath := "Core/A.lean", modName := "Core.A", imports := [(1, "Cli.Main")] },
    { relPath := "Cli/Main.lean", modName := "Cli.Main", imports := [] }
  ]
  let lDiags := Dag.checkDag cfgLayers modsLayer
  assertEq "dag-layer-count" lDiags.length 1
  assertEq "dag-layer-rule" lDiags.head!.ruleId "dag/layer-violation"

  -- 3. Import budget: chain of 4 modules with budget = 2
  let cfgBudget : Config := { dag := { layers := [], maxTransitiveImports := 2 } }
  let modsBudget : Array ModuleInfo := #[
    { relPath := "M0.lean", modName := "M0", imports := [] },
    { relPath := "M1.lean", modName := "M1", imports := [(1, "M0")] },
    { relPath := "M2.lean", modName := "M2", imports := [(1, "M1")] },
    { relPath := "M3.lean", modName := "M3", imports := [(1, "M2")] }
  ]
  let bDiags := Dag.checkDag cfgBudget modsBudget
  assertEq "dag-budget-count" bDiags.length 1
  assertEq "dag-budget-rule" bDiags.head!.ruleId "dag/import-budget"

private def synthesizeAcyclicRepo (root : System.FilePath) (numModules : Nat) : IO Unit := do
  let pkgDir := root / "Pkg"
  IO.FS.createDirAll pkgDir
  for i in [0:numModules] do
    let mut lines : Array String := #[]
    if i > 0 then
      lines := lines.push s!"import Pkg.Mod{i - 1}"
    if i >= 2 then
      lines := lines.push s!"import Pkg.Mod{i / 2}"
    lines := lines.push s!"def val{i} : Nat := {i}"
    IO.FS.writeFile (pkgDir / s!"Mod{i}.lean") (String.intercalate "\n" lines.toList ++ "\n")

private def test300ModuleDagGate : IO Unit := do
  withTempDir "pare-lean-dag300" fun dir => do
    synthesizeAcyclicRepo dir 300
    let cfg : Config := { dag := { layers := [], maxTransitiveImports := 0 } }
    let t0 ← IO.monoMsNow
    let res1 ← checkTarget dir cfg
    let t1 ← IO.monoMsNow
    let elapsedMs := t1 - t0
    let res2 ← checkTarget dir cfg
    match res1, res2 with
    | .ok r1, .ok r2 =>
      assertEq "dag300-errors" r1.summary.errors 0
      assertEq "dag300-diags" r1.diagnostics.length 0
      assertEq "dag300-deterministic-json" r1.toJson r2.toJson
      IO.println s!"[perf] 300-module acyclic DAG check: {elapsedMs} ms"
      assertTrue s!"dag300-under-2000ms (got {elapsedMs} ms)" (elapsedMs < 2000)
    | _, _ => throw <| IO.userError "FAIL [dag300]: checkTarget returned error"

private def testJunkDirectoryPruningGate : IO Unit := do
  withTempDir "pare-lean-prune" fun dir => do
    IO.FS.writeFile (dir / "Clean.lean") "def cleanVal : Nat := 42\n"
    let baseRes ← checkTarget dir Config.default
    -- Populate .lake and .git with fake cycles and sorry files
    let lakeDir := dir / ".lake" / "packages" / "fake"
    let gitDir := dir / ".git" / "objects"
    IO.FS.createDirAll lakeDir
    IO.FS.createDirAll gitDir
    IO.FS.writeFile (lakeDir / "CycleA.lean") "import CycleB\ndef a : Nat := sorry\n"
    IO.FS.writeFile (lakeDir / "CycleB.lean") "import CycleA\ndef b : Nat := admit\n"
    IO.FS.writeFile (gitDir / "Bad.lean") "axiom badAx : False\ndef c : Nat := sorry\n"

    let junkRes ← checkTarget dir Config.default
    match baseRes, junkRes with
    | .ok rBase, .ok rJunk =>
      assertEq "prune-zero-diags" rJunk.diagnostics.length 0
      assertEq "prune-identical-json" rBase.toJson rJunk.toJson
    | _, _ => throw <| IO.userError "FAIL [prune]: checkTarget returned error"

private def testDedupAndBurstSmoke : IO Unit := do
  -- 1. Substantial exact AST clone (>= 32 tokens) is caught under default min_tokens = 32
  let srcA :=
    "def calcScore (a b c d : Nat) : Nat :=\n" ++
    "  let x := a + b + c\n" ++
    "  let y := x * d + a\n" ++
    "  let z := y + b * c\n" ++
    "  if z == 0 then a + b + 1 else z + c + d\n"
  let srcB :=
    "def computeScore (p q r s : Nat) : Nat :=\n" ++
    "  let u := p + q + r\n" ++
    "  let v := u * s + p\n" ++
    "  let w := v + q * r\n" ++
    "  if w == 0 then p + q + 1 else w + r + s\n"
  let eA := extractFileDecls "A.lean" srcA
  let eB := extractFileDecls "B.lean" srcB
  let diags := checkDedup Config.default (eA.symbols ++ eB.symbols) (eA.clones ++ eB.clones)
  assertTrue "dedup-exact-clone-detected" (diags.any (fun d => d.ruleId == "dedup/exact-ast-clone" && d.severity == .error))

  -- 2. Tiny 1-line wrappers below min_tokens (32) are excluded from clones at extraction time
  let tinyA := extractFileDecls "TinyA.lean" "lemma negA (x : Nat) : x = x := rfl\nabbrev RCoverA := Nat\n"
  let tinyB := extractFileDecls "TinyB.lean" "lemma negB (y : Nat) : y = y := rfl\nabbrev RCoverB := Nat\n"
  assertEq "dedup-tiny-clones-filtered-early" (tinyA.clones.size + tinyB.clones.size) 0
  let tinyDiags := checkDedup Config.default (tinyA.symbols ++ tinyB.symbols) (tinyA.clones ++ tinyB.clones)
  assertEq "dedup-tiny-wrappers-ignored" tinyDiags.length 0

  -- 3. Namespace-qualified duplicate-symbol: A.Stage vs B.Stage pass; two A.Stage fail
  let nsA := extractFileDecls "A.lean" "namespace A\nstructure Stage where\n  x : Nat\nend A\n"
  let nsB := extractFileDecls "B.lean" "namespace B\nstructure Stage where\n  x : Nat\nend B\n"
  assertEq "dedup-ns-distinct-pass" (checkDedup Config.default (nsA.symbols ++ nsB.symbols) #[]).length 0

  let nsA2 := extractFileDecls "A2.lean" "namespace A\nstructure Stage where\n  x : Nat\nend A\n"
  let nsSameDiags := checkDedup Config.default (nsA.symbols ++ nsA2.symbols) #[]
  assertTrue "dedup-ns-same-flagged" (nsSameDiags.any (fun d => d.ruleId == "dedup/duplicate-symbol" && d.severity == .warning))

  -- 4. Duplicate short root symbol across files still caught even though excluded from clones
  let dupA := extractFileDecls "A.lean" "def helper : Nat := 1\n"
  let dupB := extractFileDecls "B.lean" "def helper : Nat := 2\n"
  assertEq "dedup-short-symbol-not-in-clones" (dupA.clones.size + dupB.clones.size) 0
  let dupDiags := checkDedup Config.default (dupA.symbols ++ dupB.symbols) #[]
  assertTrue "dedup-dup-symbol-detected" (dupDiags.any (fun d => d.ruleId == "dedup/duplicate-symbol" && d.severity == .warning))

  -- 5. Burst circuit-breaker smoke (15 identical clones with burstThreshold = 3)
  let mut burstClones : Array DeclInfo := #[]
  for i in [0:15] do
    let s := s!"def dupFn{i} (a b c : Nat) : Nat :=\n  let x := a + b\n  let y := x * c\n  if y == 0 then a + 1 else y + b\n"
    burstClones := burstClones ++ (extractFileDecls s!"F{i}.lean" s 8).clones
  let cfgBurst : Config := { dedup := { minStatements := 8, burstThreshold := 3, ignoreSymbols := ["main"] } }
  let bDiags := checkDedup cfgBurst #[] burstClones
  assertEq "dedup-burst-truncated-to-summary" bDiags.length 1
  assertEq "dedup-burst-summary-sev" bDiags.head!.severity .warning

  -- 6. Sharded async similar-signature matches sequential output identically
  let sigA := extractFileDecls "SigA.lean" srcA 8
  let sigB := extractFileDecls "SigB.lean"
    ("def calcScore2 (a b c d : Nat) : Nat :=\n" ++
     "  let x := a + b + c\n" ++
     "  let y := x * d + a\n" ++
     "  let z := y + b * c\n" ++
     "  if z == 0 then a + b + 2 else z + c + d + 1\n") 8
  let cfgSig : Config := { dedup := { minStatements := 8, burstThreshold := 10, ignoreSymbols := ["main"] } }
  let seqSig := checkSimilarSignatures cfgSig (sigA.clones ++ sigB.clones)
  let parSig ← checkSimilarSignaturesAsync cfgSig (sigA.clones ++ sigB.clones)
  assertEq "dedup-sig-seq-eq-async" parSig seqSig

private def testBaselineRoundTrip : IO Unit := do
  let d1 := mkSampleDiag "dag/import-cycle" 10
  let d2 := mkSampleDiag "lean/silenced-non-validity" 20
  let b := Baseline.fromDiagnostics [d1]
  let json := b.toJson
  match Baseline.fromJson json with
  | .error e => throw <| IO.userError s!"FAIL [baseline-parse]: {e}"
  | .ok parsed =>
    assertEq "baseline-roundtrip" parsed b
    let remaining := Baseline.filterDiagnostics parsed [d1, d2]
    assertEq "baseline-filters-known-keeps-new" remaining.length 1
    assertEq "baseline-remaining-rule" remaining.head!.ruleId "lean/silenced-non-validity"

private def testAutofixAndKernelVerifier : IO Unit := do
  -- 1. Positive kernel-verified compressions: dead-have, noop-tactic, collapsible-block, unused-simp-arg
  let srcPos :=
    "theorem tDeadHave (n : Nat) : n = n := by\n" ++
    "  have unused : 1 = 1 := rfl\n" ++
    "  rfl\n\n" ++
    "theorem tNoop (n : Nat) : n = n := by\n" ++
    "  skip\n" ++
    "  rfl\n\n" ++
    "theorem tFocus (n : Nat) : n = n := by\n" ++
    "  focus rfl\n\n" ++
    "theorem tSimp (n : Nat) : n + 0 = n := by\n" ++
    "  simp [Nat.add_comm, Nat.add_zero]\n"
  let res1 ← Autofix.fixFile Config.default "Pos.lean" srcPos
  let res2 ← Autofix.fixFile Config.default "Pos.lean" srcPos
  assertTrue "autofix-pos-applied" (res1.applied.length >= 4)
  assertTrue "autofix-pos-removed-have" (!(hasSubstr res1.finalSrc "have unused"))
  assertTrue "autofix-pos-removed-skip" (!(hasSubstr res1.finalSrc "skip"))
  assertTrue "autofix-pos-removed-focus" (!(hasSubstr res1.finalSrc "focus rfl"))
  assertTrue "autofix-pos-removed-unused-simp" (!(hasSubstr res1.finalSrc "Nat.add_comm"))
  -- Confirm rewritten Pos.lean elaborates cleanly with ZERO errors and ZERO warnings
  let finalProbe ← Verifier.elaborateSource res1.finalSrc "Pos.lean" 20000
  assertEq "autofix-pos-final-no-errors" finalProbe.hasErrors false
  assertEq "autofix-pos-final-zero-warnings" finalProbe.warnings []
  -- Determinism of unified diff
  let diff1 := Autofix.unifiedDiff "Pos.lean" res1.originalSrc res1.finalSrc
  let diff2 := Autofix.unifiedDiff "Pos.lean" res2.originalSrc res2.finalSrc
  assertEq "autofix-deterministic-diff" diff1 diff2
  assertTrue "autofix-diff-nonempty" (!diff1.isEmpty)

  -- 2. Adversarial soundness rejections via Verifier.verifyEdit (explicitly asserting reasons/diagnostics)
  -- 2a. Type change (Expr.eqv false)
  let rType ← Verifier.verifyEdit
    "theorem t : 1 = 1 := rfl\n"
    "theorem t : 2 = 2 := rfl\n"
    "Adv.lean" "t" 20000
  match rType with
  | .rejected reason _ =>
    assertTrue "adv-type-change-reason" (hasSubstr reason "Expr.eqv false")
  | .accepted => throw <| IO.userError "FAIL [adv-type-change]: verifier accepted changed theorem type"

  -- 2b. Universe level change
  let rUniv ← Verifier.verifyEdit
    "def u.{a} (x : Sort a) : Sort a := x\n"
    "def u.{a, b} (x : Sort a) : Sort a := x\n"
    "Adv.lean" "u" 20000
  match rUniv with
  | .rejected _ diags =>
    assertTrue "adv-univ-change-diag" (diags.any (fun d => hasSubstr d "unused universe parameter"))
  | .accepted => throw <| IO.userError "FAIL [adv-univ-change]: verifier accepted changed universe levels"

  -- 2c. Newly introduced sorryAx
  let rSorry ← Verifier.verifyEdit
    "theorem t : 1 = 1 := rfl\n"
    "theorem t : 1 = 1 := sorry\n"
    "Adv.lean" "t" 20000
  match rSorry with
  | .rejected reason _ =>
    assertTrue "adv-sorry-axiom-reason" (hasSubstr reason "sorryAx")
  | .accepted => throw <| IO.userError "FAIL [adv-sorry-axiom]: verifier accepted newly introduced sorryAx"

  -- 2d. End-to-end Autofix rejection: removing a REQUIRED simp arg leaves source untouched
  let srcNeeded :=
    "def myId (n : Nat) : Nat := n\n" ++
    "theorem tNeedArg (n : Nat) : myId n = n := by\n" ++
    "  simp [myId]\n"
  let resNeeded ← Autofix.fixFile Config.default "Needed.lean" srcNeeded
  assertEq "autofix-needed-applied-zero" resNeeded.applied.length 0
  assertTrue "autofix-needed-rejected-nonzero" (resNeeded.rejected.length >= 1)
  assertTrue "autofix-needed-simp-diag" (resNeeded.rejected.any (fun (_, msg) => hasSubstr msg "made no progress"))
  assertEq "autofix-needed-untouched" resNeeded.finalSrc resNeeded.originalSrc

  -- 3. Heartbeat cap gate: tight max_probe_heartbeats aborts cleanly without hanging
  let rHb ← Verifier.verifyEdit
    "theorem tHb (n : Nat) : n + 0 = n := by simp\n"
    "theorem tHb (n : Nat) : n + 0 = n := by simp\n"
    "Hb.lean" "tHb" 1
  match rHb with
  | .rejected _ diags =>
    assertTrue "heartbeat-cap-diag" (diags.any (fun d => hasSubstr d "maxHeartbeats"))
  | .accepted => throw <| IO.userError "FAIL [heartbeat-cap]: expected rejection under maxHeartbeats = 1"

unsafe def main : IO UInt32 := do
  PareLean.Verifier.setInitHook Lean.enableInitializersExecution
  testSha256AndReport
  testExitCodesConformance
  testGovernanceLocksConformance
  testSuppressionVisibilityConformance
  testConfigLoader
  testAdversarialDirectives
  testTautologicalCheckConformance
  testAdversarialSoundnessAndImports
  testDagRules
  testDedupAndBurstSmoke
  testBaselineRoundTrip
  testAutofixAndKernelVerifier
  test300ModuleDagGate
  testJunkDirectoryPruningGate
  testMetaInvariants
  IO.println "All pare-lean M0+M1+M1.5+M3 conformance, adversarial, dedup, baseline, autofix, pruning, 300-module DAG, and meta tests passed."
  return 0
