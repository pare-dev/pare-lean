import PareLean

def main (args : List String) : IO Unit := do
  if args.contains "--version" || args.contains "-V" then
    IO.println s!"pare-lean {PareLean.version}"
  else
    IO.println s!"pare-lean {PareLean.version} (spec stub — see https://github.com/pare-dev/pare-spec)"
