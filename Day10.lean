import Aoc26.Basic
import Std.Data.HashSet

abbrev Pnt := Nat × Nat

structure Field where
  grid: Array (Array Bool)
  starts: Array Pnt
  ends: Array Pnt

instance : ToString Field where
  toString (field : Field) : String :=
    "\n".intercalate
      (field.grid.mapIdx (fun i ln =>
        String.ofList (ln.mapIdx fun j c =>
          if field.starts.contains (i, j)    then '@'
          else if field.ends.contains (i, j) then 'S'
          else if c                          then '.'
          else                                    '#').toList)).toList

def Field.fromGrid (grid : Array (Array Char)): Field := Id.run do
  let mut starts := []
  let mut ends := []
  for i in 0...grid.size do
    for j in 0...grid[i]!.size do
      match grid[i]![j]! with
      | '@' => starts := (i, j) :: starts
      | 'S' => ends := (i, j) :: ends
      | _ => ()
  return {
    grid := grid.map fun l => l.map fun c => c != '#'
    starts := starts.toArray.qsort fun a b => a.2 < b.2,
    ends := ends.toArray.qsort fun a b => a.2 < b.2,
  }

def readFieldsFromFile (fileName : Option String) : ErrIO (List Field) := do
  let lines ← readAllLinesFromFile fileName (skipEmpty := false)
  return lines.toList.splitOn ""
    |>.map fun grid => Field.fromGrid (grid.toArray.map (·.toList.toArray))

def Field.neighsOf (f : Field) (p : Pnt) : List Pnt :=
  [(p.1 - 1, p.2), (p.1, p.2 - 1), (p.1 + 1, p.2), (p.1, p.2 + 1)].filter fun (i, j) => f.grid[i]![j]!

def Field.bfsFrom (f : Field) : Array (Array (Option Nat)) := Id.run do
  let mut q := f.ends.toList
  let mut dists := f.grid.map fun l => Array.replicate l.size Option.none
  for (i, j) in q do
    dists := dists.modify i fun ln => ln.set! j (some 0)
  let mut d := 0
  while !q.isEmpty do
    d := d + 1
    let mut next := []
    for u in q do
      for v in f.neighsOf u do
        if dists[v.1]![v.2]!.isSome then continue
        dists := dists.modify v.1 fun ln => ln.set! v.2 (some d)
        next := v :: next
    q := next
  return dists

structure Item where
  prio: Nat
  dist: Nat
  node: Array Pnt

instance : Ord Item where
  compare (it1 it2 : Item) := compare it1.prio it2.prio

def Field.move (f : Field) (dir : Int × Int) (p : Pnt) : Pnt :=
  let q := ((p.1 + dir.1).toNat, (p.2 + dir.2).toNat)
  if f.grid[q.1]![q.2]! then q else p

def Field.searchWithDists (f : Field) (dists : Array (Array (Option Nat))) : Nat := Id.run do
  let h := fun ps => ps.foldl (fun m (i, j) => max m (dists[i]![j]!.getD 0)) 0
  let mut q : PriorityQueue Item := PriorityQueue.empty
  let mut seen : Std.HashSet (Array Pnt) := {}
  q := q.insert ⟨h f.starts, 0, f.starts⟩
  repeat
    let some (⟨_, d, u⟩, q') := q.popMin? | break
    q := q'
    if u.all fun (i, j) => dists[i]![j]! == some 0 then return d
    if seen.contains u then continue
    seen := seen.insert u
    for dir in [(-1, 0), (0, -1), (1, 0), (0, 1)] do
      let v := u.map (f.move dir)
      if seen.contains v then continue
      q := q.insert ⟨d + 1 + h v, d + 1, v⟩
  return 0

def mainWithError (args : List String) : ErrIO Unit := do
  let cfg ← Config.fromArgs args
  let fields ← readFieldsFromFile cfg.fileName
  let results := fields.map fun f =>
    let dists := f.bfsFrom
    let val1 := (f.starts.map fun (i, j) => dists[i]![j]!.getD 0).sum
    let val2 := f.searchWithDists dists
    (val1, val2)
  IO.println s!"part 1: {(results.map (·.1)).prod}"
  IO.println s!"part 2: {(results.map (·.2)).prod}"

def main (args : List String) : IO UInt32 := do
  match (←mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
