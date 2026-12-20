import Std.Data.HashMap
import Std.Data.HashSet
import Std.Sync.Mutex
import PareLean.Config
import PareLean.Report
import PareLean.Sha256
import PareLean.Soundness
import PareLean.StrUtil

namespace PareLean.Dedup

open PareLean.StrUtil

/-- Minimal symbol metadata for `dedup/duplicate-symbol` (retained for all public symbols). -/
structure SymbolInfo where
  file : String
  line : Nat
  col : Nat
  name : String
  qualifiedName : String
  deriving Repr, BEq, Inhabited

/-- Compact per-declaration metadata for clone/similarity rules (only retained when `normTokenCount >= min_tokens`). -/
structure DeclInfo where
  file : String
  line : Nat
  col : Nat
  name : String
  qualifiedName : String
  isPrivate : Bool
  params : Array String
  normTokenCount : Nat
  bodyHash : String
  shingleHashes : Array UInt64
  deriving Repr, BEq, Inhabited

structure ExtractedFileDecls where
  symbols : Array SymbolInfo := #[]
  clones : Array DeclInfo := #[]
  deriving Repr, BEq, Inhabited

private def isLeanKeyword (s : String) : Bool :=
  s == "def" || s == "theorem" || s == "lemma" || s == "abbrev" || s == "let" ||
  s == "in" || s == "if" || s == "then" || s == "else" || s == "match" ||
  s == "with" || s == "do" || s == "for" || s == "while" || s == "return" ||
  s == "fun" || s == "by" || s == "where" || s == "true" || s == "false" ||
  s == "some" || s == "none" || s == "pure" || s == "mut" || s == "continue" ||
  s == "break" || s == "try" || s == "catch" || s == "finally" || s == "have" ||
  s == "show" || s == "from" || s == "exact" || s == "rfl" || s == "simp"

private def isTopLevelStop (s : String) : Bool :=
  match s with
  | "def" | "theorem" | "lemma" | "abbrev" | "inductive" | "structure" | "class"
  | "instance" | "namespace" | "section" | "end" | "private" | "protected"
  | "partial" | "noncomputable" | "axiom" | "opaque" | "macro" | "syntax" | "elab" => true
  | _ => false

private def fnv1a64 (s : String) : UInt64 := Id.run do
  let mut h : UInt64 := 14695981039346656037
  for b in s.toUTF8 do
    h := h ^^^ b.toUInt64
    h := h * 1099511628211
  return h

private def normalizeTokens (toks : Array Soundness.Token) : Array String := Id.run do
  let mut idMap : Std.HashMap String String := {}
  let mut nextId : Nat := 0
  let mut out : Array String := #[]
  for t in toks do
    match t.kind with
    | .op | .punct => out := out.push t.text
    | .number => out := out.push "$NUM"
    | .ident =>
      if isLeanKeyword t.text then
        out := out.push t.text
      else
        match idMap.get? t.text with
        | some sym => out := out.push sym
        | none =>
          let sym := s!"$v{nextId}"
          nextId := nextId + 1
          idMap := idMap.insert t.text sym
          out := out.push sym
  return out

private def computeShingleHashes (normToks : Array String) (maxShingles : Nat := 32) : Array UInt64 := Id.run do
  if normToks.size < 3 then
    return #[]
  let total := normToks.size - 2
  let step := max 1 (total / maxShingles)
  let mut seen : Std.HashSet UInt64 := {}
  let mut out : Array UInt64 := #[]
  let mut i : Nat := 0
  while i < total && out.size < maxShingles do
    let sh := fnv1a64 (normToks[i]! ++ " " ++ normToks[i + 1]! ++ " " ++ normToks[i + 2]!)
    if !seen.contains sh then
      seen := seen.insert sh
      out := out.push sh
    i := i + step
  return out

private def qualifyName (nsStack : Array String) (name : String) : String :=
  if nsStack.isEmpty then name
  else String.intercalate "." (nsStack.toList ++ [name])

/-- Extract compact `SymbolInfo` (for all public symbols) and clone-eligible `DeclInfo`
    (filtered strictly to `bodyLen >= minStatements` inside the per-file worker). -/
def extractFileDeclsFromTokens (relPath : String) (toks : Array Soundness.Token) (minStatements : Nat := 32) : ExtractedFileDecls := Id.run do
  let n := toks.size
  let mut symbols : Array SymbolInfo := #[]
  let mut clones : Array DeclInfo := #[]
  let mut nsStack : Array String := #[]
  let mut i : Nat := 0

  while i < n do
    let t := toks[i]!
    if t.kind == .ident && t.text == "namespace" && i + 1 < n && toks[i + 1]!.kind == .ident && toks[i + 1]!.line == t.line then
      for seg in toks[i + 1]!.text.splitOn "." do
        if !seg.isEmpty then
          nsStack := nsStack.push seg
      i := i + 2
      continue
    if t.kind == .ident && t.text == "end" && t.col == 1 then
      if i + 1 < n && toks[i + 1]!.kind == .ident && toks[i + 1]!.line == t.line then
        let popCount := (toks[i + 1]!.text.splitOn ".").length
        for _ in [0:popCount] do
          if !nsStack.isEmpty then
            nsStack := nsStack.pop
        i := i + 2
      else
        if !nsStack.isEmpty then
          nsStack := nsStack.pop
        i := i + 1
      continue

    if t.kind == .ident && (t.text == "structure" || t.text == "inductive") && i + 1 < n && toks[i + 1]!.kind == .ident then
      let isPriv := (i > 0 && toks[i - 1]!.text == "private") || (i > 1 && toks[i - 2]!.text == "private")
      let declName := toks[i + 1]!.text
      if !isPriv then
        symbols := symbols.push {
          file := relPath, line := t.line, col := t.col,
          name := declName, qualifiedName := qualifyName nsStack declName
        }
      i := i + 2
      continue

    if t.kind == .ident && (t.text == "def" || t.text == "theorem" || t.text == "lemma" || t.text == "abbrev") && i + 1 < n && toks[i + 1]!.kind == .ident then
      let isPriv := (i > 0 && toks[i - 1]!.text == "private") || (i > 1 && toks[i - 2]!.text == "private")
      let declName := toks[i + 1]!.text
      let qName := qualifyName nsStack declName
      if !isPriv then
        symbols := symbols.push {
          file := relPath, line := t.line, col := t.col,
          name := declName, qualifiedName := qName
        }
      let mut j := i + 2
      let mut params : Array String := #[]
      let mut parenDepth : Nat := 0
      while j < n do
        let tj := toks[j]!
        if tj.text == ":=" || tj.text == "where" then
          break
        if tj.text == "(" then
          parenDepth := parenDepth + 1
          if parenDepth == 1 && j + 1 < n && toks[j + 1]!.kind == .ident then
            params := params.push toks[j + 1]!.text
        else if tj.text == ")" && parenDepth > 0 then
          parenDepth := parenDepth - 1
        j := j + 1

      if j < n && toks[j]!.text == ":=" then
        j := j + 1
        let bodyStart := j
        while j < n do
          let tj := toks[j]!
          if tj.col == 1 && tj.kind == .ident && isTopLevelStop tj.text then
            break
          j := j + 1
        let bodyLen := j - bodyStart
        if bodyLen >= minStatements then
          let bodyToks := toks.extract bodyStart j
          let norm := normalizeTokens bodyToks
          let bodyHash := Sha256.hashString (String.intercalate " " norm.toList)
          let shHashes := computeShingleHashes norm
          clones := clones.push {
            file := relPath
            line := t.line
            col := t.col
            name := declName
            qualifiedName := qName
            isPrivate := isPriv
            params := params
            normTokenCount := norm.size
            bodyHash := bodyHash
            shingleHashes := shHashes
          }
        i := j
      else
        i := i + 1
    else
      i := i + 1
  return { symbols := symbols, clones := clones }

/-- Convenience wrapper for unit tests. -/
def extractFileDecls (relPath src : String) (minStatements : Nat := 32) : ExtractedFileDecls :=
  extractFileDeclsFromTokens relPath (Soundness.tokenize src) minStatements

private def jaccardPct [BEq α] [Hashable α] (a b : Array α) : Nat := Id.run do
  if a.isEmpty && b.isEmpty then
    return 100
  if a.isEmpty || b.isEmpty then
    return 0
  let mut setA : Std.HashSet α := {}
  for x in a do setA := setA.insert x
  let mut inter : Nat := 0
  let mut setB : Std.HashSet α := {}
  for y in b do
    if !setB.contains y then
      setB := setB.insert y
      if setA.contains y then
        inter := inter + 1
  let union := setA.size + setB.size - inter
  if union == 0 then 0 else (inter * 100) / union

private def bigrams (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  if cs.size < 2 then
    return #[s]
  let mut out : Array String := #[]
  for i in [0:(cs.size - 1)] do
    out := out.push (String.ofList [cs[i]!, cs[i + 1]!])
  return out

private def nameSimilarityPct (a b : String) : Nat :=
  jaccardPct (bigrams a) (bigrams b)

private def mkBurstSummary (ruleId file : String) (line threshold total : Nat) : Report.Diagnostic :=
  { ruleId := ruleId
    severity := .warning
    strength := .strong
    file := file
    line := line
    col := 1
    message := s!"Burst circuit-breaker triggered for {ruleId} ({total} findings exceeded burst_threshold = {threshold}); truncated remaining findings"
    fingerprint := Sha256.fingerprint ruleId file s!"burst:{ruleId}"
    hint := some "Adjust [rules.dedup].burst_threshold in pare.toml or refactor the duplicated family"
  }

/-- 1. `dedup/exact-ast-clone` with immediate burst short-circuiting. -/
def checkExactClones (cfg : Config.Config) (decls : Array DeclInfo) : Array Report.Diagnostic := Id.run do
  let threshold := cfg.dedup.burstThreshold
  let minToks := cfg.dedup.minStatements
  let mut firstByHash : Std.HashMap String Nat := {}
  let mut diags : Array Report.Diagnostic := #[]
  for idx in [0:decls.size] do
    let d := decls[idx]!
    if d.normTokenCount >= minToks && !d.bodyHash.isEmpty then
      match firstByHash.get? d.bodyHash with
      | none =>
        firstByHash := firstByHash.insert d.bodyHash idx
      | some firstIdx =>
        if diags.size >= threshold then
          let firstD := if diags.size > 0 then diags[0]! else {
            ruleId := "dedup/exact-ast-clone", severity := .warning, strength := .strong,
            file := d.file, line := d.line, col := 1, message := "", fingerprint := ""
          }
          return #[mkBurstSummary "dedup/exact-ast-clone" firstD.file firstD.line threshold (threshold + 1)]
        let first := decls[firstIdx]!
        diags := diags.push {
          ruleId := "dedup/exact-ast-clone"
          severity := .error
          strength := .hard
          file := d.file
          line := d.line
          col := d.col
          message := s!"Exact AST clone of `{first.name}` ({first.file}:{first.line}) in `{d.name}`"
          fingerprint := Sha256.fingerprint "dedup/exact-ast-clone" d.file s!"{d.name}:{d.bodyHash}"
          hint := some "Extract the duplicated body into a shared helper"
        }
  return diags

/-- 2. `dedup/duplicate-symbol` keyed on namespace-qualified symbol name with immediate burst short-circuiting. -/
def checkDuplicateSymbols (cfg : Config.Config) (symbols : Array SymbolInfo) : Array Report.Diagnostic := Id.run do
  let threshold := cfg.dedup.burstThreshold
  let mut firstByQName : Std.HashMap String Nat := {}
  let mut diags : Array Report.Diagnostic := #[]
  for idx in [0:symbols.size] do
    let s := symbols[idx]!
    if !cfg.dedup.ignoreSymbols.contains s.name && !cfg.dedup.ignoreSymbols.contains s.qualifiedName then
      match firstByQName.get? s.qualifiedName with
      | none =>
        firstByQName := firstByQName.insert s.qualifiedName idx
      | some firstIdx =>
        let first := symbols[firstIdx]!
        if s.file != first.file then
          if diags.size >= threshold then
            let firstD := if diags.size > 0 then diags[0]! else {
              ruleId := "dedup/duplicate-symbol", severity := .warning, strength := .strong,
              file := s.file, line := s.line, col := 1, message := "", fingerprint := ""
            }
            return #[mkBurstSummary "dedup/duplicate-symbol" firstD.file firstD.line threshold (threshold + 1)]
          diags := diags.push {
            ruleId := "dedup/duplicate-symbol"
            severity := .warning
            strength := .strong
            file := s.file
            line := s.line
            col := s.col
            message := s!"Duplicate top-level symbol `{s.qualifiedName}` also defined in {first.file}:{first.line}"
            fingerprint := Sha256.fingerprint "dedup/duplicate-symbol" s.file s.qualifiedName
            hint := some "Consolidate duplicate definitions or scope with a namespace/private modifier"
          }
  return diags

/-- Build signature buckets sorted by shingle count for sliding-window pruning. -/
private def buildSigBuckets (minToks : Nat) (decls : Array DeclInfo) : Array (Array Nat) := Id.run do
  let mut byKey : Std.HashMap String (Array Nat) := {}
  for idx in [0:decls.size] do
    let d := decls[idx]!
    if d.params.size >= 1 && d.normTokenCount >= minToks && !d.shingleHashes.isEmpty then
      let key := takeStr d.name 2
      let prev := (byKey.get? key).getD #[]
      if prev.size < 64 then
        byKey := byKey.insert key (prev.push idx)
  let mut buckets : Array (Array Nat) := #[]
  for (_, b) in byKey.toList do
    if b.size >= 2 then
      let sorted := b.qsort (fun a c =>
        let sa := decls[a]!.shingleHashes.size
        let sc := decls[c]!.shingleHashes.size
        if sa != sc then sa < sc else a < c)
      buckets := buckets.push sorted
  return buckets

/-- Scan a single length-sorted signature bucket using a sliding window (`len_i / len_j >= 0.35`),
    recording findings keyed by `(minIdx, maxIdx)`. -/
private def scanSigBucket (decls : Array DeclInfo) (bucket : Array Nat)
    (limit : Nat) : Array ((Nat × Nat) × Report.Diagnostic) := Id.run do
  let mut hits : Array ((Nat × Nat) × Report.Diagnostic) := #[]
  let m := bucket.size
  for a in [0:m] do
    let ia := bucket[a]!
    let da := decls[ia]!
    let lenA := da.shingleHashes.size
    for b in [(a + 1):m] do
      let ib := bucket[b]!
      let db := decls[ib]!
      let lenB := db.shingleHashes.size
      -- Sliding-window early exit: since lenB >= lenA, Jaccard <= lenA / lenB < 0.35
      if lenA * 100 < 35 * lenB then
        break
      if da.file != db.file && da.name != db.name && da.bodyHash != db.bodyHash then
        if nameSimilarityPct da.name db.name >= 80 &&
           jaccardPct da.params db.params >= 75 &&
           jaccardPct da.shingleHashes db.shingleHashes >= 35 then
          let (i1, i2) := if ia < ib then (ia, ib) else (ib, ia)
          let d1 := decls[i1]!
          let d2 := decls[i2]!
          hits := hits.push ((i1, i2), {
            ruleId := "dedup/similar-signature"
            severity := .warning
            strength := .strong
            file := d2.file
            line := d2.line
            col := d2.col
            message := s!"Similar signature and body between `{d1.name}` ({d1.file}:{d1.line}) and `{d2.name}`"
            fingerprint := Sha256.fingerprint "dedup/similar-signature" d2.file s!"{d1.name}:{d2.name}"
            hint := some "Consider unifying similar helpers or documenting intent with `-- pare: ignore dedup/similar-signature -- <reason>`"
          })
          if hits.size > limit then
            return hits
  return hits

private def finalizeSigHits (threshold : Nat) (decls : Array DeclInfo)
    (allHits : Array ((Nat × Nat) × Report.Diagnostic)) : Array Report.Diagnostic :=
  let sorted := allHits.qsort (fun a b =>
    if a.1.1 != b.1.1 then a.1.1 < b.1.1 else a.1.2 < b.1.2)
  if sorted.size > threshold then
    let anchorFile := if decls.size > 0 then decls[0]!.file else ""
    #[mkBurstSummary "dedup/similar-signature" anchorFile 1 threshold (threshold + 1)]
  else
    sorted.map Prod.snd

/-- 3a. Sequential `dedup/similar-signature` (for unit tests). -/
def checkSimilarSignatures (cfg : Config.Config) (decls : Array DeclInfo) : Array Report.Diagnostic := Id.run do
  let threshold := cfg.dedup.burstThreshold
  let buckets := buildSigBuckets cfg.dedup.minStatements decls
  let mut allHits : Array ((Nat × Nat) × Report.Diagnostic) := #[]
  for bucket in buckets do
    let remaining := threshold - min allHits.size threshold
    let hits := scanSigBucket decls bucket remaining
    allHits := allHits ++ hits
    if allHits.size > threshold then
      break
  return finalizeSigHits threshold decls allHits

/-- 3b. Parallel sharded `dedup/similar-signature` with shared `burst_threshold` stop flag. -/
def checkSimilarSignaturesAsync (cfg : Config.Config) (decls : Array DeclInfo) : IO (Array Report.Diagnostic) := do
  let threshold := cfg.dedup.burstThreshold
  let buckets := buildSigBuckets cfg.dedup.minStatements decls
  if buckets.size < 16 then
    return checkSimilarSignatures cfg decls
  let numWorkers := min 8 buckets.size
  let cursor ← Std.Mutex.new (0 : Nat)
  let sharedHits ← Std.Mutex.new (0 : Nat)
  let mut tasks : Array (Task (Except IO.Error (Array ((Nat × Nat) × Report.Diagnostic)))) := #[]
  for _ in [0:numWorkers] do
    let t ← IO.asTask (prio := .dedicated) do
      let mut localHits : Array ((Nat × Nat) × Report.Diagnostic) := #[]
      while true do
        let curTotal ← sharedHits.atomically get
        if curTotal > threshold then
          break
        let bIdx ← cursor.atomically do
          let c ← get
          set (c + 1)
          return c
        if bIdx >= buckets.size then
          break
        let hits := scanSigBucket decls buckets[bIdx]! threshold
        if !hits.isEmpty then
          localHits := localHits ++ hits
          let newTotal ← sharedHits.atomically do
            let prev ← get
            let nxt := prev + hits.size
            set nxt
            return nxt
          if newTotal > threshold then
            break
      return localHits
    tasks := tasks.push t
  let mut allHits : Array ((Nat × Nat) × Report.Diagnostic) := #[]
  for t in tasks do
    let workerHits ← IO.ofExcept (← IO.wait t)
    allHits := allHits ++ workerHits
  return finalizeSigHits threshold decls allHits

/-- 4. `dedup/near-ast-clone` with inverted UInt64 shingle index and immediate burst short-circuiting. -/
def checkNearClones (cfg : Config.Config) (decls : Array DeclInfo) : Array Report.Diagnostic := Id.run do
  let threshold := cfg.dedup.burstThreshold
  let minToks := cfg.dedup.minStatements
  let mut byShingle : Std.HashMap UInt64 (Array Nat) := {}
  let mut checkedPairs : Std.HashSet (Nat × Nat) := {}
  let mut diags : Array Report.Diagnostic := #[]
  for idx in [0:decls.size] do
    let d2 := decls[idx]!
    if d2.normTokenCount >= minToks && d2.shingleHashes.size >= 3 then
      let cap := min d2.shingleHashes.size 4
      for sIdx in [0:cap] do
        let sh := d2.shingleHashes[sIdx]!
        let cand := (byShingle.get? sh).getD #[]
        for i1 in cand do
          let pair := (i1, idx)
          if checkedPairs.contains pair then
            continue
          checkedPairs := checkedPairs.insert pair
          let d1 := decls[i1]!
          if d1.bodyHash != d2.bodyHash && jaccardPct d1.shingleHashes d2.shingleHashes >= 85 then
            if diags.size >= threshold then
              let firstD := if diags.size > 0 then diags[0]! else {
                ruleId := "dedup/near-ast-clone", severity := .warning, strength := .strong,
                file := d2.file, line := d2.line, col := 1, message := "", fingerprint := ""
              }
              return #[mkBurstSummary "dedup/near-ast-clone" firstD.file firstD.line threshold (threshold + 1)]
            diags := diags.push {
              ruleId := "dedup/near-ast-clone"
              severity := .warning
              strength := .strong
              file := d2.file
              line := d2.line
              col := d2.col
              message := s!"Near AST clone of `{d1.name}` ({d1.file}:{d1.line}) in `{d2.name}`"
              fingerprint := Sha256.fingerprint "dedup/near-ast-clone" d2.file s!"{d1.name}:{d2.name}"
              hint := some "Factor out shared logic into a parameterized helper"
            }
        if cand.size < 32 then
          byShingle := byShingle.insert sh (cand.push idx)
  return diags

/-- Pure sequential `dedup/*` pass (for unit tests). -/
def checkDedup (cfg : Config.Config) (symbols : Array SymbolInfo) (clones : Array DeclInfo) : List Report.Diagnostic :=
  (checkExactClones cfg clones ++
   checkDuplicateSymbols cfg symbols ++
   checkSimilarSignatures cfg clones ++
   checkNearClones cfg clones).toList

/-- Run all four `dedup/*` passes concurrently (with `checkSimilarSignaturesAsync` sharded
    across workers) and merge in fixed deterministic order. -/
def checkDedupAsync (cfg : Config.Config) (symbols : Array SymbolInfo) (clones : Array DeclInfo) : IO (List Report.Diagnostic) := do
  let tExact ← IO.asTask (prio := .dedicated) (pure (checkExactClones cfg clones))
  let tDup   ← IO.asTask (prio := .dedicated) (pure (checkDuplicateSymbols cfg symbols))
  let tNear  ← IO.asTask (prio := .dedicated) (pure (checkNearClones cfg clones))
  let rSig   ← checkSimilarSignaturesAsync cfg clones
  let rExact ← IO.ofExcept (← IO.wait tExact)
  let rDup   ← IO.ofExcept (← IO.wait tDup)
  let rNear  ← IO.ofExcept (← IO.wait tNear)
  return (rExact ++ rDup ++ rSig ++ rNear).toList

end PareLean.Dedup
