import Std.Data.HashMap
import PareLean.Config
import PareLean.Discovery
import PareLean.Report
import PareLean.Sha256

namespace PareLean.Dag

structure ModuleInfo where
  relPath : String
  modName : String
  imports : List (Nat × String) -- (1-based line, imported module name)
  deriving Repr, BEq, Inhabited

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '!' || c == '?'

/-- Lexically scan top-of-file Lean `import <Module>` statements, ignoring
    string literals, nested `/- ... -/` block comments, `/-- ... -/` docstrings,
    and `-- ...` line comments. Stops at the first non-import top-level token. -/
def parseImports (src : String) : List (Nat × String) := Id.run do
  let chars := src.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  let mut line : Nat := 1
  let mut blockDepth : Nat := 0
  let mut inLineComment : Bool := false
  let mut inStr : Bool := false
  let mut escaped : Bool := false
  let mut out : Array (Nat × String) := #[]
  let mut expectModName : Bool := false
  let mut importLine : Nat := 1

  while i < n do
    let c := chars[i]!
    if inLineComment then
      if c == '\n' then
        inLineComment := false
        line := line + 1
      i := i + 1
    else if inStr then
      if escaped then
        escaped := false
      else if c == '\\' then
        escaped := true
      else if c == '"' then
        inStr := false
      if c == '\n' then
        line := line + 1
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && i + 1 < n && chars[i + 1]! == '-' then
        blockDepth := blockDepth + 1
        i := i + 2
      else if c == '-' && i + 1 < n && chars[i + 1]! == '/' then
        blockDepth := blockDepth - 1
        i := i + 2
      else
        if c == '\n' then
          line := line + 1
        i := i + 1
    else
      if c == ' ' || c == '\t' || c == '\r' then
        i := i + 1
      else if c == '\n' then
        line := line + 1
        i := i + 1
      else if c == '"' then
        if !expectModName then
          break
        inStr := true
        i := i + 1
      else if c == '/' && i + 1 < n && chars[i + 1]! == '-' then
        blockDepth := 1
        i := i + 2
      else if c == '-' && i + 1 < n && chars[i + 1]! == '-' then
        inLineComment := true
        i := i + 2
      else if isIdentChar c then
        let start := i
        let tokLine := line
        while i < n && isIdentChar chars[i]! do
          i := i + 1
        let tok := String.mk ((chars.extract start i).toList)
        if expectModName then
          out := out.push (importLine, tok)
          expectModName := false
        else if tok == "import" then
          expectModName := true
          importLine := tokLine
        else if tok == "prelude" then
          continue
        else
          break
      else
        break
  return out.toList

private structure TarjanState where
  index : Nat := 0
  indices : Array (Option Nat)
  lowlink : Array Nat
  onStack : Array Bool
  stack : Array Nat := #[]
  sccs : Array (Array Nat) := #[]

private partial def strongConnect (adj : Array (Array Nat)) (v : Nat) (st : TarjanState) : TarjanState := Id.run do
  let mut s := st
  let vIdx := s.index
  s := { s with
    index := vIdx + 1
    indices := s.indices.set! v (some vIdx)
    lowlink := s.lowlink.set! v vIdx
    onStack := s.onStack.set! v true
    stack := s.stack.push v
  }
  for w in adj[v]! do
    match s.indices[w]! with
    | none =>
      s := strongConnect adj w s
      let lowV := s.lowlink[v]!
      let lowW := s.lowlink[w]!
      if lowW < lowV then
        s := { s with lowlink := s.lowlink.set! v lowW }
    | some idxW =>
      if s.onStack[w]! then
        let lowV := s.lowlink[v]!
        if idxW < lowV then
          s := { s with lowlink := s.lowlink.set! v idxW }

  if s.lowlink[v]! == vIdx then
    let mut comp : Array Nat := #[]
    let mut done := false
    while !done do
      let w := s.stack.back!
      s := { s with
        stack := s.stack.pop
        onStack := s.onStack.set! w false
      }
      comp := comp.push w
      if w == v then
        done := true
    s := { s with sccs := s.sccs.push comp }
  return s

private def tarjanSCC (adj : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let n := adj.size
  let mut st : TarjanState := {
    indices := Array.mkArray n none
    lowlink := Array.mkArray n 0
    onStack := Array.mkArray n false
  }
  for v in [0:n] do
    if st.indices[v]!.isNone then
      st := strongConnect adj v st
  return st.sccs

private def layerIndexOf (layers : List String) (modName : String) : Option Nat := Id.run do
  let mut idx := 0
  for layer in layers do
    if modName == layer || modName.startsWith (layer ++ ".") then
      return some idx
    idx := idx + 1
  return none

/-- Early-exit bounded BFS counting transitive local imports up to `limit + 1`
    in O(limit) per node, avoiding quadratic blowup on large DAGs. -/
private def countTransitiveCapped (adj : Array (Array Nat)) (start : Nat) (limit : Nat) (visited : Array Nat) (stamp : Nat) : (Nat × Array Nat) := Id.run do
  let mut vis := visited
  let mut queue : Array Nat := #[start]
  let mut head : Nat := 0
  let mut count : Nat := 0
  vis := vis.set! start stamp
  while head < queue.size && count <= limit do
    let u := queue[head]!
    head := head + 1
    for w in adj[u]! do
      if vis[w]! != stamp then
        vis := vis.set! w stamp
        count := count + 1
        if count > limit then
          break
        queue := queue.push w
  return (count, vis)

/-- Run all `dag/*` rules (`dag/import-cycle`, `dag/layer-violation`, `dag/import-budget`)
    across the discovered modules. -/
def checkDag (cfg : Config.Config) (modules : Array ModuleInfo) : List Report.Diagnostic := Id.run do
  let n := modules.size
  let mut modToIdx : Std.HashMap String Nat := {}
  for i in [0:n] do
    modToIdx := modToIdx.insert modules[i]!.modName i

  -- Build local adjacency list and edge line lookup
  let mut adj : Array (Array Nat) := Array.mkArray n #[]
  let mut edgeLines : Array (Array (Nat × Nat)) := Array.mkArray n #[]
  for i in [0:n] do
    let m := modules[i]!
    let mut nbrs : Array Nat := #[]
    let mut lines : Array (Nat × Nat) := #[]
    for (ln, imp) in m.imports do
      if let some j := modToIdx.get? imp then
        nbrs := nbrs.push j
        lines := lines.push (j, ln)
    adj := adj.set! i nbrs
    edgeLines := edgeLines.set! i lines

  let mut diags : Array Report.Diagnostic := #[]

  -- 1. dag/import-cycle via Tarjan SCC
  let sccs := tarjanSCC adj
  for comp in sccs do
    let isSelfLoop := comp.size == 1 && (adj[comp[0]!]!.contains comp[0]!)
    if comp.size > 1 || isSelfLoop then
      let sortedComp := comp.qsort (fun a b => modules[a]!.modName < modules[b]!.modName)
      let names := sortedComp.toList.map (fun idx => modules[idx]!.modName)
      let cycleStr := String.intercalate " -> " (names ++ [names.head!])
      let repIdx := sortedComp[0]!
      let repMod := modules[repIdx]!
      let cycleLine := match edgeLines[repIdx]!.find? (fun p => sortedComp.contains p.1) with
        | some (_, ln) => ln
        | none => 1
      diags := diags.push {
        ruleId := "dag/import-cycle"
        severity := .error
        strength := .hard
        file := repMod.relPath
        line := cycleLine
        col := 1
        message := s!"Import cycle detected: {cycleStr}"
        fingerprint := Sha256.fingerprint "dag/import-cycle" repMod.relPath cycleStr
        hint := some "Break the cycle by extracting shared definitions into a lower-layer module"
      }

  -- 2. dag/layer-violation
  if !cfg.dag.layers.isEmpty then
    for i in [0:n] do
      let srcMod := modules[i]!
      if let some srcLayer := layerIndexOf cfg.dag.layers srcMod.modName then
        for (j, ln) in edgeLines[i]! do
          let dstMod := modules[j]!
          if let some dstLayer := layerIndexOf cfg.dag.layers dstMod.modName then
            if srcLayer < dstLayer then
              let key := s!"{srcMod.modName}->{dstMod.modName}"
              diags := diags.push {
                ruleId := "dag/layer-violation"
                severity := .error
                strength := .hard
                file := srcMod.relPath
                line := ln
                col := 1
                message := s!"Layer violation: {srcMod.modName} (layer {srcLayer}) imports {dstMod.modName} (layer {dstLayer})"
                fingerprint := Sha256.fingerprint "dag/layer-violation" srcMod.relPath key
                hint := some "Lower layers must not import from higher layers"
              }

  -- 3. dag/import-budget (early-exit bounded BFS)
  let budget := cfg.dag.maxTransitiveImports
  if budget > 0 then
    let mut visited : Array Nat := Array.mkArray n 0
    for i in [0:n] do
      let (cnt, vis') := countTransitiveCapped adj i budget visited (i + 1)
      visited := vis'
      if cnt > budget then
        let m := modules[i]!
        let firstLine := match m.imports.head? with
          | some (ln, _) => ln
          | none => 1
        diags := diags.push {
          ruleId := "dag/import-budget"
          severity := .warning
          strength := .strong
          file := m.relPath
          line := firstLine
          col := 1
          message := s!"Transitive import count exceeds budget ({budget}) for module {m.modName}"
          fingerprint := Sha256.fingerprint "dag/import-budget" m.relPath m.modName
          hint := some "Split module or trim unnecessary imports"
        }

  return diags.toList

end PareLean.Dag
