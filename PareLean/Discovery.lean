import PareLean.StrUtil

namespace PareLean.Discovery

open PareLean.StrUtil

def defaultIgnoredDirs : List String :=
  [".git", ".lake", ".venv", "build", "dist", "node_modules", "target", "__pycache__"]

def normalizeSlashes (s : String) : String :=
  s.map (fun c => if c == '\\' then '/' else c)

/-- Match simple exclude glob patterns (e.g. `**/fixtures/**`, `**/generated/**`, `foo/bar`). -/
def matchesExcludePattern (relPath segment : String) (pat : String) : Bool :=
  let p := normalizeSlashes pat
  let r := normalizeSlashes relPath
  if p.startsWith "**/" && p.endsWith "/**" then
    let mid := dropEndStr (dropStr p 3) 3
    segment == mid || (r.splitOn ("/" ++ mid ++ "/")).length > 1 || r.startsWith (mid ++ "/") || r == mid
  else if p.startsWith "**/" then
    let suf := dropStr p 3
    segment == suf || r.endsWith ("/" ++ suf) || r == suf
  else if p.endsWith "/**" then
    let pre := dropEndStr p 3
    segment == pre || r.startsWith (pre ++ "/") || r == pre
  else
    segment == p || r == p

def isExcluded (relPath segment : String) (excludePatterns : List String) : Bool :=
  defaultIgnoredDirs.contains segment ||
  excludePatterns.any (matchesExcludePattern relPath segment)

def relativePath (root file : System.FilePath) : String :=
  let r := normalizeSlashes root.toString
  let f := normalizeSlashes file.toString
  let prefixWithSlash := if r.endsWith "/" then r else r ++ "/"
  if f.startsWith prefixWithSlash then
    dropStr f prefixWithSlash.length
  else if f == r then
    ""
  else
    f

def moduleNameOfRelPath (rel : String) : String :=
  let norm := normalizeSlashes rel
  let withoutExt := if norm.endsWith ".lean" then dropEndStr norm 5 else norm
  String.intercalate "." ((withoutExt.splitOn "/").filter (fun s => !s.isEmpty && s != "."))

/-- Recursively discover `.lean` files from `root`, pruning ignored and excluded
    directories at traversal time (never descending into pruned directories). -/
partial def discoverLeanFiles (root : System.FilePath) (excludePatterns : List String := []) : IO (List System.FilePath) := do
  if !(← root.pathExists) then
    return []
  if !(← root.isDir) then
    if root.extension == some "lean" then
      return [root]
    else
      return []
  let mut acc : Array System.FilePath := #[]
  let rec walk (dir : System.FilePath) (relPrefix : String) (acc : Array System.FilePath) : IO (Array System.FilePath) := do
    let entries ← dir.readDir
    let mut cur := acc
    for entry in entries do
      let name := entry.fileName
      let rel := if relPrefix.isEmpty then name else relPrefix ++ "/" ++ name
      if isExcluded rel name excludePatterns then
        continue
      if ← entry.path.isDir then
        cur ← walk entry.path rel cur
      else if entry.path.extension == some "lean" then
        cur := cur.push entry.path
    return cur
  acc ← walk root "" acc
  let sorted := acc.qsort (fun a b => normalizeSlashes a.toString < normalizeSlashes b.toString)
  return sorted.toList

/-- Cross-platform temporary base directory for tests/tooling (never hardcoded to `/tmp`). -/
def tempBaseDir (fallbackSubdir : String := "tmp-test") : IO System.FilePath := do
  for var in ["TMPDIR", "TEMP", "TMP"] do
    if let some val ← IO.getEnv var then
      if !(trimStr val).isEmpty then
        return System.FilePath.mk val
  return System.FilePath.mk ".lake" / fallbackSubdir

end PareLean.Discovery
