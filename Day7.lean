import Aoc26.Basic
import Batteries.Data.List

inductive Rule where
  | at (a : String) (x y : Int)
  | from (a : String) (dx dy : Int) (b : String)
  | btw (m a b : String)

def Rule.vars : Rule → List String
  | .at a _ _ => [a]
  | .from a _ _ b => [a, b]
  | .btw m a b => [m, a, b]

def parseCoords (coords : String) : Except String (Int × Int) := do
  match coords.splitOn "," with
  | [x, y] => return (← parseInt x, ← parseInt y)
  | _ => throw s!"invalid coordinates: {coords}"
      

def parseRule (line : String) : Except String Rule := do
  match (line.splitOn " ").filter (!·.isEmpty) with
  | [a, "is", "at", coords] => let (x, y) ← parseCoords coords; return .at a x y
  | [a, "is", coords, "from", b] => let (x, y) ← parseCoords coords; return .from a x y b
  | [m, "is", "between", b, "and", c] => return .btw m b c
  | _ => throw s!"invalid rule: {line}"

def readRulesFromFile (fileName : Option String) : ErrIO (List Rule) := do
  let lines ← readAllLinesFromFile fileName
  let rules := lines.toList.mapM parseRule
  return ← rules

structure Equation where
  lhs : List (Nat × Int)
  rhs : Int × Int -- both for x and y

def Rule.toEquation (id : String → Nat) : Rule → Equation
  | .at a x y => ⟨[(id a, 1)], (x, y)⟩
  | .from a dx dy b => ⟨[(id a, 1), (id b, -1)], (dx, dy)⟩
  | .btw m a b => ⟨[(id m, 2), (id a, -1), (id b, -1)], (0, 0)⟩

def csv [ToString α] (xs : List α) : String :=  ", ".intercalate (xs.map toString)

def juliaFromEquations (eqs : List Equation) : String :=
  let entries := eqs.zipIdx.flatMap fun (eq, i) => eq.lhs.map fun (v, c) => (i + 1, v + 1, c)
  let B := "; ".intercalate (eqs.map fun e => s!"{e.rhs.1} {e.rhs.2}")
  s!"using SparseArrays
begin
  A = sparse([{csv (entries.map (·.1))}], [{csv (entries.map (·.2.1))}], [{csv (entries.map (·.2.2))}])
  B = [{B}]
  X = round.(Int, A \\ B)
  for r in eachrow(X) println(r[1], \",\", r[2]) end
end
"

def mainWithError (args : List String) : ErrIO Unit := do
  let cfg ← Config.fromArgs args
  let rules ← readRulesFromFile cfg.fileName
  let names := (rules.flatMap Rule.vars).eraseDups
  let ids := Std.HashMap.ofList (names.mapIdx fun i n => (n, i))
  let eqs := rules.map fun r => r.toEquation (fun id => ids[id]!)
  let out ← runWithStdin "julia" #[] (juliaFromEquations eqs)
  let lines := (out.stdout.splitOn "\n").filter (!·.isEmpty)
  let coords := (← (lines.mapM parseCoords : Except String _)).toArray
  let pos (name : String) := coords[ids[name]!]!
  let (x, y) := pos "SHOVEL"
  IO.println s!"part 1: {x},{y}"
  let (x, y) := pos "X"
  IO.println s!"part 2: {x},{y}"

def main (args : List String) : IO UInt32 := do
  match (←mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
