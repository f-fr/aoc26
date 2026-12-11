import Aoc26.Basic

inductive Instruction where
| Add (n : Int)
| AddIfLt (n cond : Int)
| AddIfGt (n cond : Int)
| Sub (n : Int)
| SubIfLt (n cond : Int)
| SubIfGt (n cond : Int)
deriving Repr

abbrev Prog := List Instruction

def Instruction.ofString (s : String) : Except String Instruction := do
  match s.splitOn " " with
  | ["acc", "=", "acc", "+", x] => return .Add (← parseInt x)
  | ["acc", "=", "acc", "+", x, "if", "acc", "<", y] => return .AddIfLt (← parseInt x) (← parseInt y)
  | ["acc", "=", "acc", "+", x, "if", "acc", ">", y] => return .AddIfGt (← parseInt x) (← parseInt y)
  | ["acc", "=", x, "-", "acc"] => return .Sub (← parseInt x)
  | ["acc", "=", x, "-", "acc", "if", "acc", "<", y] => return .SubIfLt (← parseInt x) (← parseInt y)
  | ["acc", "=", x, "-", "acc", "if", "acc", ">", y] => return .SubIfGt (← parseInt x) (← parseInt y)
  | _ => throw s!"invalid instruction {s}"

def Instruction.exec (input : Int) : Instruction → Int
| Add x        => input + x
| AddIfLt x y  => if input < y then input + x else input
| AddIfGt x y  => if input > y then input + x else input
| Sub x        => x - input
| SubIfLt x y  => if input < y then x - input else input
| SubIfGt x y  => if input > y then x - input else input

-- compute backward instruction on the output interval (a, b)
def Instruction.back (output : (Int × Int)) (inst : Instruction) : List (Int × Int) :=
  (match inst with
    | Add x        => [(output.1 - x, output.2 - x)]
    | Sub x        => [(x - output.2, x - output.1)]
    | AddIfLt x y  => [(max output.1 y, output.2), (output.1 - x, min (output.2 - x) (y - 1))]
    | AddIfGt x y  => [(output.1, min output.2 y), (max (output.1 - x) (y + 1), output.2 - x)]
    | SubIfLt x y  => [(max output.1 y, output.2), (x - output.2, min (x - output.1) (y - 1))]
    | SubIfGt x y  => [(output.1, min output.2 y), (max (x - output.2) (y + 1), x - output.1)])
  |>.filter fun (a, b) => a ≤ b -- drop empty intervals

def Prog.run (prog : Prog) (input : Int) : Int :=
  prog.foldl Instruction.exec input

-- possibly merge consecutive intervals
-- (must be ordered by interval start)
def compress : List (Int × Int) → List (Int × Int)
| [] => []
| [x] => [x]
| (a,b)::(c,d)::invs =>
  if c ≤ b + 1 then
    compress ((a, max b d) :: invs)
  else
    (a,b) :: compress ((c,d) :: invs)
termination_by xs => xs.length

def Prog.backtrack (prog : Prog) (output : Int) : List (Int × Int) :=
  match prog with
  | [] => [(output, output)]
  | inst :: instrs =>
    Prog.backtrack instrs output
    |>.map inst.back
    |>.flatten
    |>.toArray
    |>.qsort (·.1 < ·.2)
    |>.toList
    |> compress

def readProgFromFile (fileName : Option String) : ErrIO Prog := do
  (← readAllLinesFromFile fileName).toList.mapM (liftM ∘ Instruction.ofString)

def mainWithError (args : List String) : ErrIO Unit := do
  let cfg ← Config.fromArgs args
  let prog ← readProgFromFile cfg.fileName
  IO.println s!"part 1: {prog.run 2026}"
  let part2 := ((prog.backtrack 2026).map (fun (a, b) => b - a + 1)).sum
  IO.println s!"part 2: {part2}"

def main (args : List String) : IO UInt32 := do
  match (←mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
