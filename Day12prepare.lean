import Aoc26.Basic

structure Room where
  id : Nat
  name : Char
  mundane : Array (Array Bool)
  recursive : Array (Array Nat)
deriving Inhabited

def Room.dim (room : Room) : Nat := room.mundane.size

instance : ToString (Array Room) where
  toString rooms :=
    "\n\n".intercalate (rooms.toList.map fun r =>
      s!"Room \"{r.name}\" ({r.id}):\n\n" ++
      "\n".intercalate (r.recursive.toList.map fun ln => String.ofList (ln.toList.map fun id => (rooms[id]?.map Room.name).getD ' ')) ++ "\n\n" ++
      "\n".intercalate (r.mundane.toList.map fun ln => String.ofList (ln.toList.map fun x => if x then '.' else '#')))

def getRoomName (line : String) : Except String Char :=
  match line.splitOn "\"" with
  | [_, c, _] => return c.front
  | _ => throw s!"invalid room name {line}"

def readRoomsFromFile (fileName : Option String) : ErrIO (Array Room) := do
  let lines ← readAllLinesFromFile fileName (skipEmpty := false)
  let mut ids : Std.HashMap Char Nat := {}
  let mut rooms := #[]
  -- first collect all rooms
  for line in lines do
    if line.startsWith "Room" then
      let name ← getRoomName line
      let id := ids.size
      ids := ids.insert name id
      rooms := rooms.push (⟨id, name, #[], #[]⟩ : Room)
  -- now read the room patterns
  let mut step := 0
  let mut id := 0
  for line in lines do
    if line.startsWith "Room" then
      id := id + 1 -- current room-id + 1
      step := 0
    else if line.isEmpty then
      step := step + 1
    else if step = 1 then
      let ln := (line.toList.map fun name => ids.get! name).toArray
      rooms := rooms.modify (id - 1) fun r => {r with recursive := r.recursive.push ln }
    else
      let ln := (line.toList.map fun x => x == '.').toArray
      rooms := rooms.modify (id - 1) fun r => {r with mundane := r.mundane.push ln }
  return rooms

structure Dists where
  top_right : Option Nat
  top_bottom : Option Nat
  left_top : Option Nat
  left_right : Option Nat
  left_bottom : Option Nat
  bottom_top : Option Nat
  bottom_right : Option Nat
deriving Repr, Inhabited

instance : ToString Dists where
  toString d :=
    "\n".intercalate
      ([d.top_right.map fun x => s!"top_right: {x}",
       d.top_bottom.map fun x => s!"top_bottom: {x}",
       d.left_top.map fun x => s!"left_top: {x}",
       d.left_right.map fun x => s!"left_right: {x}",
       d.left_bottom.map fun x => s!"left_bottom: {x}",
       d.bottom_top.map fun x => s!"bottom_top: {x}",
       d.bottom_right.map fun x => s!"bottom_right: {x}"].filterMap id)

def Dists.numPathsOf (d : Dists) : Nat :=
  (if d.top_right.isSome then 1 else 0) +
  (if d.top_bottom.isSome then 1 else 0) +
  (if d.left_top.isSome then 1 else 0) +
  (if d.left_right.isSome then 1 else 0) +
  (if d.left_bottom.isSome then 1 else 0) +
  (if d.bottom_top.isSome then 1 else 0) +
  (if d.bottom_right.isSome then 1 else 0)

def Dists.hasLeft (d : Dists) : Bool :=  d.left_top.isSome ∨ d.left_right.isSome ∨ d.left_bottom.isSome
def Dists.hasTop (d : Dists) : Bool :=  d.left_top.isSome ∨ d.top_right.isSome ∨ d.top_bottom.isSome
def Dists.hasRight (d : Dists) : Bool :=  d.left_right.isSome ∨ d.top_right.isSome ∨ d.bottom_right.isSome
def Dists.hasBottom (d : Dists) : Bool :=  d.left_bottom.isSome ∨ d.top_bottom.isSome ∨ d.bottom_right.isSome

def computeDistsFrom (room : Room) (s : (Nat × Nat)) : (Option Nat × Option Nat × Option Nat) := Id.run do
  let n := room.dim
  let mut seen := ({} : Std.HashSet (Nat × Nat)).insert s
  let mut q := [s]
  let mut top := none
  let mut right := none
  let mut bottom := none
  let mut d := 1
  while !q.isEmpty do
    let mut next := []
    for u in q do
      if u.1 == 0 ∧ u != s then
        top := some d
      else if u.2 == n - 1 ∧ u != s then
        right := some d
      else if u.1 == n - 1 ∧ u != s then
        bottom := some d
      else
        for v in [(u.1 - 1, u.2), (u.1, u.2 + 1), (u.1 + 1, u.2), (u.1, u.2 - 1)] do
          if seen.contains v then continue
          if v.1 >= n ∨ v.2 ≥ n then continue
          if !room.mundane[v.1]![v.2]! then continue
          seen := seen.insert v
          next := v :: next
    d := d + 1
    q := next
  return ⟨top, right, bottom⟩

def computeDists (room : Room) : Dists := 
  let n := room.dim
  let top := (0, n / 2)
  let left := (n / 2, 0)
  let bottom := (n - 1, n / 2)
  let ⟨_, top_right, top_bottom⟩ := computeDistsFrom room top
  let ⟨left_top, left_right, left_bottom⟩ := computeDistsFrom room left
  let ⟨bottom_top, bottom_right, _⟩ := computeDistsFrom room bottom
  {
    top_right := top_right,
    top_bottom := top_bottom,
    left_top := left_top,
    left_right := left_right,
    left_bottom := left_bottom,
    bottom_top := bottom_top,
    bottom_right := bottom_right,
  }

def simplifyPattern (dists : Array Dists) (room : Room) : Room := Id.run do
  -- mark everything reachable from a boundary field
  let n := room.dim
  let mut bnd : Std.HashSet (Nat × Nat) := {}
  let mut q := []
  for i in 0...n do
    bnd := bnd.insert (i, 0) |>.insert (0, i) |>.insert (i, n - 1) |>.insert (n - 1, i)
    if dists[room.recursive[i]![0]!]!.hasLeft then q := (i, 0) :: q
    if dists[room.recursive[i]![n - 1]!]!.hasRight then q := (i, n - 1) :: q
    if dists[room.recursive[0]![i]!]!.hasTop then q := (0, i) :: q
    if dists[room.recursive[n - 1]![i]!]!.hasBottom then q := (n - 1, i) :: q
  let mut seen : Std.HashSet (Nat × Nat) := Std.HashSet.ofList q
  while !q.isEmpty do
    let mut next := []
    for u in q do
      for (i, j, uchk, vchk) in [(u.1 - 1, u.2, Dists.hasTop, Dists.hasBottom),
                                 (u.1, u.2 + 1, Dists.hasRight, Dists.hasLeft),
                                 (u.1 + 1, u.2, Dists.hasBottom, Dists.hasTop),
                                 (u.1, u.2 - 1, Dists.hasLeft, Dists.hasRight)] do
        if i >= n ∨ j >= n then continue
        if seen.contains (i, j) then continue
        if bnd.contains (i, j) then continue
        let v := (i, j)
        if !(uchk dists[room.recursive[u.1]![u.2]!]!) then continue
        if !(vchk dists[room.recursive[v.1]![v.2]!]!) then continue
        seen := seen.insert v
        next := v :: next
    q := next
  let mut room := room
  for i in 0...n do
    for j in 0...n do
      if !seen.contains (i, j) then
      room := { room with recursive := room.recursive.modify i (·.set! j 1000) }
  return room


def mainWithError (args : List String) : ErrIO Unit := do
  let cfg ← Config.fromArgs args
  let mut rooms ← readRoomsFromFile cfg.fileName
  let dists := rooms.map computeDists
  for room in rooms do
    let n := dists[room.id]!.numPathsOf
    if n > 0 then IO.println s!"{room.name} : {n}"
  for room in rooms do
    let n := dists[room.id]!.numPathsOf
    if n > 0 then IO.println s!"--- {room.name} ---\n{dists[room.id]!}"
  -- hide blocked rooms
  rooms := rooms.map (simplifyPattern dists)
  IO.println s!"part 1: {rooms}"

def main (args : List String) : IO UInt32 := do
  match (←mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
