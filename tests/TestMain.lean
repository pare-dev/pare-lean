import PareLean

open PareLean.Report
open PareLean.Config
open PareLean.Directives
open PareLean.Cli

private def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"FAIL [{label}]:\n  actual:   {repr actual}\n  expected: {repr expected}"

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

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
  let files ← collectLeanFiles "PareLean"
  assertTrue "meta-parelean-files-nonempty" (!files.isEmpty)
  for f in files do
    let content ← IO.FS.readFile f
    for line in content.splitOn "\n" do
      let t := line.trim
      if t.startsWith "import " then
        let modName := (t.drop 7).trim
        assertTrue s!"meta-import-stdlib-only ({f}: {modName})"
          (modName.startsWith "PareLean" || modName.startsWith "Init" || modName.startsWith "Std" || modName.startsWith "Lean")

def main : IO UInt32 := do
  testSha256AndReport
  testExitCodesConformance
  testGovernanceLocksConformance
  testSuppressionVisibilityConformance
  testConfigLoader
  testAdversarialDirectives
  testMetaInvariants
  IO.println "All pare-lean M0 conformance, adversarial, and meta tests passed."
  return 0
