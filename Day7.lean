import Aoc26.Basic
import Aoc26.PriorityQueue
import Std.Data.HashMap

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

def readRulesFromFile (args : List String) : ErrIO (List Rule) := do
  let lines ← readAllLinesFromFiles args
  let rules := lines.toList.mapM parseRule
  return ← rules

structure Equation where
  lhs : List (Nat × Float)
  rhs : Float × Float -- both for x and y

def eqToString (eq : Equation) (names : Array String) : String :=
    let rhs := s!"({eq.rhs.1}, {eq.rhs.2})"
    let lhs := " ".intercalate (eq.lhs.map fun (v, c) => s!"{c.round.toInt64} {names[v]!}")
    s!"{rhs} = {lhs}"

def Rule.toEquation (id : String → Nat) : Rule → Equation
  | .at a x y => ⟨[(id a, 1)], (x.toFloat, y.toFloat)⟩
  | .from a dx dy b => ⟨[(id a, 1), (id b, -1)], (dx.toFloat, dy.toFloat)⟩
  | .btw m a b => ⟨[(id m, 2), (id a, -1), (id b, -1)], (0, 0)⟩

def Equation.evalLhs (eq : Equation) (values : Array (Option (Float × Float))) : Option (Float × Float) :=
  let lhs := eq.lhs.filterMap fun (v, c) => (values[v]!.map fun (x, y) => (x * c, y * c))
  if lhs.isEmpty then none else some ((lhs.map (·.1)).sum, (lhs.map (·.2)).sum)

def Equation.reduce
    (eq : Equation)
    (values : Array (Option (Float × Float)))
    (replacement : Option (Nat × Nat × Float × Float × Float)) : Equation :=
  -- replace fixed values
  let eq := match eq.evalLhs values with
            | none => eq
            | some (vlhs1, vlhs2) =>
              let new_rhs := (eq.rhs.1 - vlhs1, eq.rhs.2 - vlhs2)
              let new_lhs := eq.lhs.filter fun (v, _) => values[v]!.isNone
              ⟨new_lhs, new_rhs⟩
  -- replace variable v₁ by l - factor * v₂
  if let some (v₁, v₂, factor, l₁, l₂) := replacement then
    let coeff (u : Nat) := (eq.lhs.filterMap fun (v, c) => if v == u then some c else none).sum
    let c₁ := coeff v₁
    if c₁ == 0 then eq else
    let c₂ := coeff v₂ - c₁ * factor
    let rest := eq.lhs.filter fun (v, _) => v != v₁ && v != v₂
    { lhs := if c₂.abs < 1e-9 then rest else (v₂, c₂) :: rest
      rhs := (eq.rhs.1 - c₁ * l₁, eq.rhs.2 - c₁ * l₂) }
  else
    eq

instance : Ord Equation where
  compare eq1 eq2 := compare eq1.lhs.length eq2.lhs.length

def solve (n : Nat) (xid : Nat) (equations : List Equation) : List Equation × Array (Option (Float × Float)) := Id.run do
  let mut eqs := PriorityQueue.ofList equations
  let mut vals := Array.replicate n none
  while !eqs.isEmpty do
    let mut fixed := false
    let mut remaining_eqs := PriorityQueue.empty
    while let some (eq, eqs') := eqs.popMin? do
      eqs := eqs'
      let eq := eq.reduce vals none
      match eq.lhs with
      | [] => pure ()
      | [(v, c)] =>
        fixed := true
        vals := vals.set! v (eq.rhs.1 / c, eq.rhs.2 / c)
      | _ => remaining_eqs := remaining_eqs.insert eq
    eqs := remaining_eqs
    if fixed then continue
    if let some (eq, eqs') := eqs.popMin? then
      if let [(v₁, c₁), (v₂, c₂)] := eq.lhs then
        let replacement := if v₁ == xid then
          some (v₂, v₁, c₁ / c₂, eq.rhs.1 / c₂, eq.rhs.2 / c₂)
        else
          some (v₁, v₂, c₂ / c₁, eq.rhs.1 / c₁, eq.rhs.2 / c₁)
        remaining_eqs := PriorityQueue.empty
        for eq in eqs'.toList do
          remaining_eqs := remaining_eqs.insert (eq.reduce vals replacement)
        eqs := remaining_eqs
      else
        -- no 2-variable equation found
        break
    else
      break
  return (eqs.toList, vals)

def mainWithError (args : List String) : ErrIO Unit := do
  let rules ← readRulesFromFile args
  let names := (rules.flatMap Rule.vars).eraseDups
  let ids := Std.HashMap.ofList (names.mapIdx fun i n => (n, i))
  let eqs := rules.map fun r => r.toEquation (fun id => ids[id]!)
  let (_, coords) := solve ids.size ids["X"]! eqs
  let pos (name : String) :=
    let id := ids[name]!
    let (x, y) := coords[id]!.get!
    s!"{x.round.toInt64},{y.round.toInt64}"
  IO.println s!"part 1: {pos "SHOVEL"}"
  IO.println s!"part 2: {pos "X"}"

def main (args : List String) : IO UInt32 := do
  match (←mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
