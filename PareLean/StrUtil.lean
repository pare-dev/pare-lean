namespace PareLean.StrUtil

def trimStr (s : String) : String :=
  s.trimAscii.toString

def dropStr (s : String) (n : Nat) : String :=
  (s.drop n).toString

def dropEndStr (s : String) (n : Nat) : String :=
  (s.dropEnd n).toString

def takeStr (s : String) (n : Nat) : String :=
  (s.take n).toString

end PareLean.StrUtil
