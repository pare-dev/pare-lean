import Std.Data.HashMap
import Std.Data.HashSet
import PareLean.Config
import PareLean.Report
import PareLean.Sha256
import PareLean.Soundness
import PareLean.StrUtil

namespace PareLean.Dedup

open PareLean.StrUtil

/-- Compact per-declaration metadata retained across files (no raw token/shingle strings). -/
structure DeclInfo where
  file : String
  line : Nat
  col : Nat
  name : String
  isPrivate : Bool
  params : Array String
  normTokenCount : Nat
  bodyHash : String
  shingleHashes : Array UInt64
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

/-- Extract compact Lean declarations (`def`, `theorem`, `lemma`, `abbrev`) from a pre-tokenized file. -/
def extractDeclsFromTokens (relPath : String) (toks : Array Soundness.Token) (minStatements : Nat := 8) : Array DeclInfo := Id.run do
  let n := toks.size
  let mut decls : Array DeclInfo := #[]
  let mut i : Nat := 0

  while i < n do
    let t := toks[i]!
    if t.kind == .ident && (t.text == "def" || t.text == "theorem" || t.text == "lemma" || t.text == "abbrev") && i + 1 < n && toks[i + 1]!.kind == .ident then
      let isPriv := (i > 0 && toks[i - 1]!.text == "private") || (i > 1 && toks[i - 2]!.text == "private")
      let nameTok := toks[i + 1]!
      let declName := nameTok.text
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
        -- Only hash/shingle bodies meeting the minStatements floor; keep tiny public decls for duplicate-symbol
        if bodyLen >= minStatements then
          let bodyToks := toks.extract bodyStart j
          let norm := normalizeTokens bodyToks
          let bodyHash := Sha256.hashString (String.intercalate " " norm.toList)
          let shHashes := computeShingleHashes norm
          decls := decls.push {
            file := relPath
            line := t.line
            col := t.col
            name := declName
            isPrivate := isPriv
            params := params
            normTokenCount := norm.size
            bodyHash := bodyHash
            shingleHashes := shHashes
          }
        else if !isPriv then
          decls := decls.push {
            file := relPath
            line := t.line
            col := t.col
            name := declName
            isPrivate := false
            params := #[]
            normTokenCount := bodyLen
            bodyHash := ""
            shingleHashes := #[]
          }
        i := j
      else
        i := i + 1
    else
      i := i + 1
  return decls

/-- Extract compact Lean declarations from source text. -/
def extractDecls (relPath src : String) (minStatements : Nat := 8) : Array DeclInfo :=
  extractDeclsFromTokens relPath (Soundness.tokenize src) minStatements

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

/-- Run `dedup/exact-ast-clone`, `dedup/duplicate-symbol`, `dedup/similar-signature`,
    and `dedup/near-ast-clone` with `burst_threshold` circuit-breaker. -/
def checkDedup (cfg : Config.Config) (decls : Array DeclInfo) : List Report.Diagnostic := Id.run do
  let threshold := cfg.dedup.burstThreshold
  let minToks := cfg.dedup.minStatements
  let mut out : Array Report.Diagnostic := #[]

  -- 1. dedup/exact-ast-clone (O(N) hash grouping)
  let mut byHash : Std.HashMap String (Array Nat) := {}
  for idx in [0:decls.size] do
    let d := decls[idx]!
    if d.normTokenCount >= minToks && !d.bodyHash.isEmpty then
      let prev := (byHash.get? d.bodyHash).getD #[]
      if prev.size <= threshold + 1 then
        byHash := byHash.insert d.bodyHash (prev.push idx)

  let mut exactPairs : Std.HashSet (Nat × Nat) := {}
  let mut exactDiags : Array Report.Diagnostic := #[]
  let mut exactBurst : Bool := false
  for (_, group) in byHash.toList do
    if group.size >= 2 then
      let first := decls[group[0]!]!
      for k in [1:group.size] do
        let otherIdx := group[k]!
        let other := decls[otherIdx]!
        exactPairs := exactPairs.insert (group[0]!, otherIdx)
        if exactDiags.size < threshold then
          exactDiags := exactDiags.push {
            ruleId := "dedup/exact-ast-clone"
            severity := .error
            strength := .hard
            file := other.file
            line := other.line
            col := other.col
            message := s!"Exact AST clone of `{first.name}` ({first.file}:{first.line}) in `{other.name}`"
            fingerprint := Sha256.fingerprint "dedup/exact-ast-clone" other.file s!"{other.name}:{other.bodyHash}"
            hint := some "Extract the duplicated body into a shared helper"
          }
        else
          exactBurst := true
          break
      if exactBurst then
        break
  if exactBurst && exactDiags.size > 0 then
    let firstD := exactDiags[0]!
    out := out.push (mkBurstSummary "dedup/exact-ast-clone" firstD.file firstD.line threshold (threshold + 1))
  else
    out := out ++ exactDiags

  -- 2. dedup/duplicate-symbol (O(N) name grouping across distinct files, excluding private & ignoreSymbols)
  let mut byName : Std.HashMap String (Array Nat) := {}
  for idx in [0:decls.size] do
    let d := decls[idx]!
    if !d.isPrivate && !cfg.dedup.ignoreSymbols.contains d.name then
      let prev := (byName.get? d.name).getD #[]
      if prev.size <= threshold + 1 then
        byName := byName.insert d.name (prev.push idx)

  let mut dupDiags : Array Report.Diagnostic := #[]
  let mut dupBurst : Bool := false
  for (symName, group) in byName.toList do
    if group.size >= 2 then
      let first := decls[group[0]!]!
      for k in [1:group.size] do
        let other := decls[group[k]!]!
        if other.file != first.file then
          if dupDiags.size < threshold then
            dupDiags := dupDiags.push {
              ruleId := "dedup/duplicate-symbol"
              severity := .warning
              strength := .strong
              file := other.file
              line := other.line
              col := other.col
              message := s!"Duplicate top-level symbol `{symName}` also defined in {first.file}:{first.line}"
              fingerprint := Sha256.fingerprint "dedup/duplicate-symbol" other.file symName
              hint := some "Consolidate duplicate definitions or scope with a namespace/private modifier"
            }
          else
            dupBurst := true
            break
      if dupBurst then
        break
  if dupBurst && dupDiags.size > 0 then
    let firstD := dupDiags[0]!
    out := out.push (mkBurstSummary "dedup/duplicate-symbol" firstD.file firstD.line threshold (threshold + 1))
  else
    out := out ++ dupDiags

  -- 3. dedup/similar-signature (bucketed by 2-char name prefix to avoid O(N^2))
  let mut byPrefix : Std.HashMap String (Array Nat) := {}
  for idx in [0:decls.size] do
    let d := decls[idx]!
    if d.params.size >= 1 && d.normTokenCount >= minToks then
      let pfx := takeStr d.name 2
      let prev := (byPrefix.get? pfx).getD #[]
      if prev.size <= threshold * 4 then
        byPrefix := byPrefix.insert pfx (prev.push idx)

  let mut sigDiags : Array Report.Diagnostic := #[]
  let mut sigBurst : Bool := false
  for (_, bucket) in byPrefix.toList do
    if bucket.size >= 2 && bucket.size <= threshold * 4 then
      for a in [0:bucket.size] do
        for b in [(a + 1):bucket.size] do
          let i1 := bucket[a]!
          let i2 := bucket[b]!
          if exactPairs.contains (i1, i2) then
            continue
          let d1 := decls[i1]!
          let d2 := decls[i2]!
          if d1.file != d2.file && d1.name != d2.name then
            if nameSimilarityPct d1.name d2.name >= 80 &&
               jaccardPct d1.params d2.params >= 75 &&
               jaccardPct d1.shingleHashes d2.shingleHashes >= 35 then
              if sigDiags.size < threshold then
                sigDiags := sigDiags.push {
                  ruleId := "dedup/similar-signature"
                  severity := .warning
                  strength := .strong
                  file := d2.file
                  line := d2.line
                  col := d2.col
                  message := s!"Similar signature and body between `{d1.name}` ({d1.file}:{d1.line}) and `{d2.name}`"
                  fingerprint := Sha256.fingerprint "dedup/similar-signature" d2.file s!"{d1.name}:{d2.name}"
                  hint := some "Consider unifying similar helpers or documenting intent with `-- pare: ignore dedup/similar-signature -- <reason>`"
                }
              else
                sigBurst := true
                break
        if sigBurst then break
    if sigBurst then break
  if sigBurst && sigDiags.size > 0 then
    let firstD := sigDiags[0]!
    out := out.push (mkBurstSummary "dedup/similar-signature" firstD.file firstD.line threshold (threshold + 1))
  else
    out := out ++ sigDiags

  -- 4. dedup/near-ast-clone (inverted UInt64 shingle index, bounded by burst_threshold)
  let mut byShingle : Std.HashMap UInt64 (Array Nat) := {}
  for idx in [0:decls.size] do
    let d := decls[idx]!
    if d.normTokenCount >= minToks && d.shingleHashes.size >= 3 then
      let cap := min d.shingleHashes.size 4
      for sIdx in [0:cap] do
        let sh := d.shingleHashes[sIdx]!
        let prev := (byShingle.get? sh).getD #[]
        if prev.size <= threshold * 3 then
          byShingle := byShingle.insert sh (prev.push idx)

  let mut checkedPairs : Std.HashSet (Nat × Nat) := {}
  let mut nearDiags : Array Report.Diagnostic := #[]
  let mut nearBurst : Bool := false
  for (_, cand) in byShingle.toList do
    if cand.size >= 2 then
      for a in [0:cand.size] do
        for b in [(a + 1):cand.size] do
          let i1 := min cand[a]! cand[b]!
          let i2 := max cand[a]! cand[b]!
          if i1 == i2 || exactPairs.contains (i1, i2) || checkedPairs.contains (i1, i2) then
            continue
          checkedPairs := checkedPairs.insert (i1, i2)
          let d1 := decls[i1]!
          let d2 := decls[i2]!
          if d1.bodyHash != d2.bodyHash && jaccardPct d1.shingleHashes d2.shingleHashes >= 85 then
            if nearDiags.size < threshold then
              nearDiags := nearDiags.push {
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
            else
              nearBurst := true
              break
        if nearBurst then break
    if nearBurst then break
  if nearBurst && nearDiags.size > 0 then
    let firstD := nearDiags[0]!
    out := out.push (mkBurstSummary "dedup/near-ast-clone" firstD.file firstD.line threshold (threshold + 1))
  else
    out := out ++ nearDiags

  return out.toList

end PareLean.Dedup
