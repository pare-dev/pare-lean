import Std.Data.HashMap
import Std.Sync.Mutex
import PareLean.Autofix
import PareLean.Baseline
import PareLean.Config
import PareLean.Dag
import PareLean.Dedup
import PareLean.Directives
import PareLean.Discovery
import PareLean.Report
import PareLean.Soundness
import PareLean.Verifier

namespace PareLean.Cli

def toolVersion : String := "0.1.1"
def toolSpecRef : String := "6ce00e6"

inductive OutputFormat where
  | text
  | json
  deriving Repr, BEq, DecidableEq

structure CheckOptions where
  paths : List String := []
  format : OutputFormat := .text
  failOnWarn : Bool := false
  selectPatterns : List String := []
  ignorePatterns : List String := []
  configPath : Option String := none
  baselinePath : Option String := none
  updateBaseline : Bool := false
  strict : Bool := false
  forbidInline : Bool := false
  deriving Repr, BEq

structure SkillInstallOptions where
  dest : Option String := none
  dryRun : Bool := false
  deriving Repr, BEq

structure FixOptions where
  paths : List String := []
  diffOnly : Bool := false
  dryRun : Bool := false
  format : OutputFormat := .text
  selectPatterns : List String := []
  ignorePatterns : List String := []
  configPath : Option String := none
  deriving Repr, BEq

inductive Command where
  | version
  | help
  | check (opts : CheckOptions)
  | fix (opts : FixOptions)
  | skillInstall (opts : SkillInstallOptions)
  deriving Repr, BEq

private def parseCheckArgs (args : List String) (opts : CheckOptions) : Except String CheckOptions :=
  match args with
  | [] => return opts
  | "--format" :: fmt :: rest =>
    match fmt with
    | "text" => parseCheckArgs rest { opts with format := .text }
    | "json" => parseCheckArgs rest { opts with format := .json }
    | other => throw s!"invalid --format value: {other} (expected text or json)"
  | ["--format"] => throw "missing value for --format"
  | "--fail-on-warn" :: rest => parseCheckArgs rest { opts with failOnWarn := true }
  | "--strict" :: rest => parseCheckArgs rest { opts with strict := true }
  | "--forbid-inline" :: rest => parseCheckArgs rest { opts with forbidInline := true }
  | "--select" :: pat :: rest => parseCheckArgs rest { opts with selectPatterns := opts.selectPatterns ++ [pat] }
  | ["--select"] => throw "missing value for --select"
  | "--ignore" :: pat :: rest => parseCheckArgs rest { opts with ignorePatterns := opts.ignorePatterns ++ [pat] }
  | ["--ignore"] => throw "missing value for --ignore"
  | "--config" :: p :: rest => parseCheckArgs rest { opts with configPath := some p }
  | ["--config"] => throw "missing value for --config"
  | "--baseline" :: p :: rest => parseCheckArgs rest { opts with baselinePath := some p }
  | ["--baseline"] => throw "missing value for --baseline"
  | "--update-baseline" :: rest => parseCheckArgs rest { opts with updateBaseline := true }
  | flag :: rest =>
    if flag.startsWith "-" then
      throw s!"unknown flag: {flag}"
    else
      parseCheckArgs rest { opts with paths := opts.paths ++ [flag] }

private def parseSkillInstallArgs (args : List String) (opts : SkillInstallOptions) : Except String SkillInstallOptions :=
  match args with
  | [] => return opts
  | "--dest" :: p :: rest => parseSkillInstallArgs rest { opts with dest := some p }
  | ["--dest"] => throw "missing value for --dest"
  | "--dry-run" :: rest => parseSkillInstallArgs rest { opts with dryRun := true }
  | flag :: _ => throw s!"unknown flag for skill install: {flag}"

private def parseFixArgs (args : List String) (opts : FixOptions) : Except String FixOptions :=
  match args with
  | [] => return opts
  | "--diff" :: rest => parseFixArgs rest { opts with diffOnly := true }
  | "--dry-run" :: rest => parseFixArgs rest { opts with dryRun := true }
  | "--format" :: fmt :: rest =>
    match fmt with
    | "text" => parseFixArgs rest { opts with format := .text }
    | "json" => parseFixArgs rest { opts with format := .json }
    | other => throw s!"invalid --format value: {other} (expected text or json)"
  | ["--format"] => throw "missing value for --format"
  | "--select" :: pat :: rest => parseFixArgs rest { opts with selectPatterns := opts.selectPatterns ++ [pat] }
  | ["--select"] => throw "missing value for --select"
  | "--ignore" :: pat :: rest => parseFixArgs rest { opts with ignorePatterns := opts.ignorePatterns ++ [pat] }
  | ["--ignore"] => throw "missing value for --ignore"
  | "--config" :: p :: rest => parseFixArgs rest { opts with configPath := some p }
  | ["--config"] => throw "missing value for --config"
  | flag :: rest =>
    if flag.startsWith "-" then
      throw s!"unknown flag for fix: {flag}"
    else
      parseFixArgs rest { opts with paths := opts.paths ++ [flag] }

def parseArgs (args : List String) : Except String Command :=
  match args with
  | [] => return .help
  | ["--version"] | ["-V"] => return .version
  | ["--help"] | ["-h"] => return .help
  | "check" :: rest => do
    let opts ← parseCheckArgs rest {}
    return .check opts
  | "fix" :: rest => do
    let opts ← parseFixArgs rest {}
    return .fix opts
  | "skill" :: "install" :: rest => do
    let opts ← parseSkillInstallArgs rest {}
    return .skillInstall opts
  | other :: _ => throw s!"unknown command or flag: {other}"

private def filterBySelectIgnore (selectPatterns ignorePatterns : List String) (diags : List Report.Diagnostic) : List Report.Diagnostic :=
  diags.filter fun d =>
    let selected := selectPatterns.isEmpty || selectPatterns.any (fun p => Directives.ruleMatches p d.ruleId)
    let ignored := ignorePatterns.any (fun p => Directives.ruleMatches p d.ruleId)
    selected && !ignored

structure CheckResult where
  discoveredFiles : Nat
  parsedEdges : Nat
  report : Report.Report
  deriving Repr, BEq

private structure ChunkResult where
  modules : Array Dag.ModuleInfo := #[]
  symbols : Array Dedup.SymbolInfo := #[]
  clones : Array Dedup.DeclInfo := #[]
  sparseDirectives : Array (String × Directives.FileDirectives) := #[]
  diags : Array Report.Diagnostic := #[]
  edges : Nat := 0

private def processFileChunk (root : System.FilePath) (cfg : Config.Config)
    (files : Array System.FilePath) (start stop : Nat) : IO (Except String ChunkResult) := do
  let mut res : ChunkResult := {}
  for idx in [start:stop] do
    let f := files[idx]!
    let src ← IO.FS.readFile f
    let rel := Discovery.relativePath root f
    let modName := Discovery.moduleNameOfRelPath rel
    let imports := Dag.parseImports src
    let fd := Directives.scanFile src
    let toks := Soundness.tokenize src
    let soundDiags := Soundness.checkTokens cfg rel toks
    let extracted := Dedup.extractFileDeclsFromTokens rel toks cfg.dedup.minStatements
    match Directives.applySuppressions cfg fd soundDiags with
    | .ok applied =>
      res := { res with
        diags := res.diags ++ applied.toArray
        modules := res.modules.push { relPath := rel, modName := modName, imports := imports }
        symbols := res.symbols ++ extracted.symbols
        clones := res.clones ++ extracted.clones
        edges := res.edges + imports.length
        sparseDirectives :=
          if !fd.directives.isEmpty || !fd.inlineBlocks.isEmpty then
            res.sparseDirectives.push (rel, fd)
          else
            res.sparseDirectives
      }
    | .error err => return .error s!"inline config error in {rel}: {err}"
  return .ok res

private def scanBatchSize : Nat := 64
private def scanWorkerCount : Nat := 12

private def runDynamicWorker (root : System.FilePath) (cfg : Config.Config)
    (files : Array System.FilePath) (cursor : Std.Mutex Nat) : IO (Except String (Array (Nat × ChunkResult))) := do
  let n := files.size
  let mut batches : Array (Nat × ChunkResult) := #[]
  while true do
    let start ← cursor.atomically do
      let cur ← get
      set (cur + scanBatchSize)
      return cur
    if start >= n then
      break
    let stop := min n (start + scanBatchSize)
    match ← processFileChunk root cfg files start stop with
    | .ok cr => batches := batches.push (start, cr)
    | .error err => return .error err
  return .ok batches

/-- Run the full check pipeline streaming per file across bounded dynamic micro-batch workers:
    tokenize once, apply per-file soundness/tautology/directive checks immediately,
    retain only compact DAG/Dedup metadata and sparse non-empty directives, and merge
    batches in deterministic file-index order. -/
def checkTargetWithStats (root : System.FilePath) (cfg : Config.Config)
    (selectPatterns : List String := []) (ignorePatterns : List String := [])
    (baseline : Option Baseline.Baseline := none) : IO (Except String CheckResult) := do
  let filesList ← Discovery.discoverLeanFiles root cfg.project.excludeDirs
  let files := filesList.toArray
  let n := files.size

  let mut orderedBatches : Array (Nat × ChunkResult) := #[]
  if n <= scanBatchSize then
    match ← processFileChunk root cfg files 0 n with
    | .ok cr => orderedBatches := #[(0, cr)]
    | .error err => return .error err
  else
    let numWorkers := min scanWorkerCount ((n + scanBatchSize - 1) / scanBatchSize)
    let cursor ← Std.Mutex.new (0 : Nat)
    let mut tasks : Array (Task (Except IO.Error (Except String (Array (Nat × ChunkResult))))) := #[]
    for _ in [0:numWorkers] do
      let t ← IO.asTask (prio := .dedicated) (runDynamicWorker root cfg files cursor)
      tasks := tasks.push t
    for t in tasks do
      match ← IO.ofExcept (← IO.wait t) with
      | .ok workerBatches => orderedBatches := orderedBatches ++ workerBatches
      | .error err => return .error err
    orderedBatches := orderedBatches.qsort (fun a b => a.1 < b.1)

  let mut modules : Array Dag.ModuleInfo := #[]
  let mut allSymbols : Array Dedup.SymbolInfo := #[]
  let mut allClones : Array Dedup.DeclInfo := #[]
  let mut sparseDirectives : Std.HashMap String Directives.FileDirectives := {}
  let mut allDiags : Array Report.Diagnostic := #[]
  let mut totalEdges : Nat := 0
  for (_, cr) in orderedBatches do
    modules := modules ++ cr.modules
    allSymbols := allSymbols ++ cr.symbols
    allClones := allClones ++ cr.clones
    allDiags := allDiags ++ cr.diags
    totalEdges := totalEdges + cr.edges
    for (rel, fd) in cr.sparseDirectives do
      sparseDirectives := sparseDirectives.insert rel fd

  let dagDiags := Dag.checkDag cfg modules
  let dedupDiags ← Dedup.checkDedupAsync cfg allSymbols allClones
  for d in (dagDiags ++ dedupDiags) do
    let fd := (sparseDirectives.get? d.file).getD {}
    match Directives.applySuppressions cfg fd [d] with
    | .ok applied =>
      for ad in applied do
        allDiags := allDiags.push ad
    | .error err => return .error s!"inline config error in {d.file}: {err}"

  let filtered := filterBySelectIgnore selectPatterns ignorePatterns allDiags.toList
  let finalDiags := match baseline with
    | some b => Baseline.filterDiagnostics b filtered
    | none => filtered
  return .ok {
    discoveredFiles := n
    parsedEdges := totalEdges
    report := Report.mkReport toolVersion toolSpecRef finalDiags
  }

def checkTarget (root : System.FilePath) (cfg : Config.Config)
    (selectPatterns : List String := []) (ignorePatterns : List String := []) : IO (Except String Report.Report) := do
  match ← checkTargetWithStats root cfg selectPatterns ignorePatterns none with
  | .ok res => return .ok res.report
  | .error err => return .error err

private def runCheck (opts : CheckOptions) : IO UInt32 := do
  let cwd ← IO.currentDir
  let cfgRes ← Config.loadConfig (opts.configPath.map System.FilePath.mk) cwd
  let cfg0 ← match cfgRes with
    | .ok c => pure c
    | .error err =>
      IO.eprintln s!"pare-lean: config error: {err}"
      return 2
  let mut cfg := cfg0
  if opts.strict then
    cfg := { cfg with project := { cfg.project with preset := .strict } }
  if opts.forbidInline then
    cfg := { cfg with governance := { cfg.governance with forbidInlineSuppressions := true } }

  let baselineFile : Option System.FilePath :=
    match opts.baselinePath with
    | some p => some (System.FilePath.mk p)
    | none => cfg.project.baseline.map System.FilePath.mk

  let baselineObj : Option Baseline.Baseline ←
    if opts.updateBaseline then
      pure none
    else
      match baselineFile with
      | none => pure none
      | some bp =>
        if ← bp.pathExists then
          match ← Baseline.loadFile bp with
          | .ok b => pure (some b)
          | .error err =>
            IO.eprintln s!"pare-lean: baseline error: {err}"
            return 2
        else
          pure none

  let targetPaths := if opts.paths.isEmpty then [cwd] else opts.paths.map System.FilePath.mk
  let mut combinedDiags : List Report.Diagnostic := []
  for tp in targetPaths do
    match ← checkTargetWithStats tp cfg opts.selectPatterns opts.ignorePatterns baselineObj with
    | .ok res => combinedDiags := combinedDiags ++ res.report.diagnostics
    | .error err =>
      IO.eprintln s!"pare-lean: {err}"
      return 2

  let report := Report.mkReport toolVersion toolSpecRef combinedDiags
  if opts.updateBaseline then
    let outPath := baselineFile.getD (System.FilePath.mk ".pare-baseline.json")
    Baseline.writeFile outPath (Baseline.fromDiagnostics report.diagnostics)
  match opts.format with
  | .text => IO.println report.toText
  | .json => IO.println report.toJson
  return Report.exitCode report opts.failOnWarn

private def defaultSkillContent : String :=
  "# pare-lean\n\nDeterministic, zero-config structural hygiene for Lean 4.\n"

private def runSkillInstall (opts : SkillInstallOptions) : IO UInt32 := do
  let srcPath : System.FilePath := "skills/pare-lean/SKILL.md"
  let content ← if ← srcPath.pathExists then IO.FS.readFile srcPath else pure defaultSkillContent
  let destPath : System.FilePath ← match opts.dest with
    | some d => pure (System.FilePath.mk d)
    | none =>
      let home := (← IO.getEnv "HOME").getD "."
      pure (System.FilePath.mk home / ".gemini" / "config" / "skills" / "pare-lean" / "SKILL.md")
  if ← destPath.pathExists then
    let existing ← IO.FS.readFile destPath
    if existing == content then
      IO.println s!"skill already up-to-date: {destPath}"
      return 0
  if opts.dryRun then
    IO.println s!"[dry-run] would install skill to {destPath}"
    return 0
  if let some parent := destPath.parent then
    IO.FS.createDirAll parent
  let tmpPath := System.FilePath.mk (destPath.toString ++ ".tmp")
  IO.FS.writeFile tmpPath content
  IO.FS.rename tmpPath destPath
  IO.println s!"installed skill to {destPath}"
  return 0

private def runFix (opts : FixOptions) : IO UInt32 := do
  let cwd ← IO.currentDir
  let cfgRes ← Config.loadConfig (opts.configPath.map System.FilePath.mk) cwd
  let cfg ← match cfgRes with
    | .ok c => pure c
    | .error err =>
      IO.eprintln s!"pare-lean: config error: {err}"
      return 2

  let targetPaths := if opts.paths.isEmpty then [cwd] else opts.paths.map System.FilePath.mk
  let mut totalApplied : Nat := 0
  let mut totalRejected : Nat := 0
  let mut diffs : Array String := #[]

  for tp in targetPaths do
    let files ← Discovery.discoverLeanFiles tp cfg.project.excludeDirs
    for f in files do
      let src ← IO.FS.readFile f
      let rel := Discovery.relativePath tp f
      let res ← Autofix.fixFile cfg rel src opts.selectPatterns opts.ignorePatterns
      totalApplied := totalApplied + res.applied.length
      totalRejected := totalRejected + res.rejected.length
      if res.finalSrc != res.originalSrc then
        if opts.diffOnly then
          diffs := diffs.push (Autofix.unifiedDiff rel res.originalSrc res.finalSrc)
        else if !opts.dryRun then
          let tmpPath := System.FilePath.mk (f.toString ++ ".pare.tmp")
          IO.FS.writeFile tmpPath res.finalSrc
          IO.FS.rename tmpPath f

  if opts.diffOnly then
    for d in diffs do
      IO.print d
  else if opts.format == .json then
    IO.println s!"\{\"applied\":{totalApplied},\"rejected\":{totalRejected}}"
  else
    let mode := if opts.dryRun then " (dry-run)" else ""
    IO.println s!"pare-lean fix{mode}: {totalApplied} applied, {totalRejected} rejected"
  return 0

def usageText : String :=
  "Usage: pare-lean <command> [options]\n\n" ++
  "Commands:\n" ++
  "  check [paths...]    Run structural hygiene checks\n" ++
  "  fix [paths...]      Run kernel-verified proof compression\n" ++
  "  skill install       Install bundled pare-lean SKILL.md\n\n" ++
  "Options:\n" ++
  "  --version, -V       Print version\n" ++
  "  --format text|json  Output format (default: text)\n" ++
  "  --fail-on-warn      Exit 1 on strong warnings\n" ++
  "  --diff              Preview unified diff without writing (fix)\n" ++
  "  --dry-run           Verify without writing (fix / skill install)\n" ++
  "  --select <pat>      Select rules matching pattern\n" ++
  "  --ignore <pat>      Ignore rules matching pattern\n" ++
  "  --config <path>     Explicit pare.toml path\n" ++
  "  --baseline <path>   Explicit .pare-baseline.json path\n" ++
  "  --update-baseline   Write current findings to baseline\n" ++
  "  --strict            Use strict preset\n" ++
  "  --forbid-inline     Forbid inline suppressions\n"

def run (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error err =>
    IO.eprintln s!"pare-lean: {err}"
    return 2
  | .ok .version =>
    IO.println s!"pare-lean {toolVersion}"
    return 0
  | .ok .help =>
    IO.println usageText
    return 0
  | .ok (.check opts) =>
    runCheck opts
  | .ok (.fix opts) =>
    runFix opts
  | .ok (.skillInstall opts) =>
    runSkillInstall opts

end PareLean.Cli
