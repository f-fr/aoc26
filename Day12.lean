import Aoc26.Basic

abbrev Pnt := Nat × Nat
abbrev IntPnt := Int × Int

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
       d.bottom_right.map fun x => s!"bottom_right: {x}"].filterMap id)

def Dists.numConnections (d : Dists) : Nat :=
  (if d.top_right.isSome then 1 else 0) +
  (if d.top_bottom.isSome then 1 else 0) +
  (if d.left_top.isSome then 1 else 0) +
  (if d.left_right.isSome then 1 else 0) +
  (if d.left_bottom.isSome then 1 else 0) +
  (if d.bottom_right.isSome then 1 else 0)

def Dists.hasLeft (d : Dists) : Bool :=  d.left_top.isSome ∨ d.left_right.isSome ∨ d.left_bottom.isSome
def Dists.hasTop (d : Dists) : Bool :=  d.left_top.isSome ∨ d.top_right.isSome ∨ d.top_bottom.isSome
def Dists.hasRight (d : Dists) : Bool :=  d.left_right.isSome ∨ d.top_right.isSome ∨ d.bottom_right.isSome
def Dists.hasBottom (d : Dists) : Bool :=  d.left_bottom.isSome ∨ d.top_bottom.isSome ∨ d.bottom_right.isSome

-- computation of distances for a room starting at s
def computeDistsFrom (room : Room) (s : Pnt) : (Option Nat × Option Nat × Option Nat) := Id.run do
  let n := room.dim
  let mut seen := ({} : Std.HashSet Pnt).insert s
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

-- compute distances of a room for all pairs of entrances
def computeDists (room : Room) : Dists := 
  let n := room.dim
  let top := (0, n / 2)
  let left := (n / 2, 0)
  let bottom := (n - 1, n / 2)
  let ⟨_, top_right, top_bottom⟩ := computeDistsFrom room top
  let ⟨left_top, left_right, left_bottom⟩ := computeDistsFrom room left
  let ⟨_, bottom_right, _⟩ := computeDistsFrom room bottom
  {
    top_right := top_right,
    top_bottom := top_bottom,
    left_top := left_top,
    left_right := left_right,
    left_bottom := left_bottom,
    bottom_right := bottom_right,
  }


inductive Dir where
  | left | up | right | down
deriving BEq, Hashable, Repr

structure Item where
  pnt : IntPnt  -- the field
  dir : Dir  -- entering movement direction
  dist : Nat

instance : Ord Item where
  compare it1 it2 := compare it1.dist it2.dist

def distsOf (dists : Array Dists) (room : Room) (pos : Pnt) (enteringDir leavingDir : Dir) :=
  let d := dists[room.recursive[pos.1]![pos.2]!]!
  match enteringDir, leavingDir with
  | .right, .up    | .down,  .left => d.left_top
  | .right, .right | .left,  .left => d.left_right
  | .right, .down  | .up,    .left => d.left_bottom
  | .down , .right | .left,  .up   => d.top_right
  | .down , .down  | .up,    .up   => d.top_bottom
  | .up   , .right | .left,  .down => d.bottom_right
  | .left,  .right | .right, .left | .up, .down | .down, .up => none

def computeRoomLevelFrom (dists : Array Dists) (room : Room) (sdir : Dir) :
  (Option Nat × Option Nat × Option Nat) := Id.run do
  let n := room.dim
  -- sdir is the direction of movement, get starting point
  let s := match sdir with
           | .right => (n / 2, 0)
           | .down => (0, n / 2)
           | .left => (n / 2, n - 1)
           | .up => (n - 1, n / 2)
  let mut q : PriorityQueue Item := .empty
  let mut seen : Std.HashMap (IntPnt × Dir) Nat := {}
  q := q.insert ⟨s, sdir, 0⟩
  let mut top := none
  let mut right := none
  let mut bottom := none
  while let some ⟨⟨u, enteringDir, d⟩, q'⟩  := q.popMin? do
    q := q'
    if seen.contains ⟨u, enteringDir⟩ then continue
    seen := seen.insert ⟨u, enteringDir⟩ d
    if u.2 == -1 then
      continue
    if u.1 == -1 then
      top := some d
      continue
    if u.1 == n then
      bottom := some d
      continue
    if u.2 == n then
      right := some d 
      continue
    for leavingDir in [.left, .right, .up, .down] do
      let v := match leavingDir with
               | .up    => ⟨u.1 - 1, u.2⟩
               | .left  => ⟨u.1, u.2 - 1⟩
               | .down  => ⟨u.1 + 1, u.2⟩
               | .right => ⟨u.1, u.2 + 1⟩
      if seen.contains ⟨v, leavingDir⟩ then continue
      if let some c := distsOf dists room ⟨u.1.toNat, u.2.toNat⟩ enteringDir leavingDir then
        q := q.insert ⟨v, leavingDir, d + c⟩
  return ⟨top, right, bottom⟩

-- compute the distances for a room based on distances of a previous level
-- `room` is the room itself, `dists` contains the distances for all rooms
-- on the previous level
def computeRoomLevel (dists : Array Dists) (room : Room) : Dists :=
  let ⟨_, top_right, top_bottom⟩ := computeRoomLevelFrom dists room .down
  let ⟨left_top, left_right, left_bottom⟩ := computeRoomLevelFrom dists room .right
  let ⟨_, bottom_right, _⟩ := computeRoomLevelFrom dists room .up
  {
    top_right := top_right,
    top_bottom := top_bottom,
    left_top := left_top,
    left_right := left_right,
    left_bottom := left_bottom,
    bottom_right := bottom_right,
  }

def computeAllRoomsLevel (dists : Array Dists) (rooms : Array Room) : Array Dists :=
  rooms.map (computeRoomLevel dists)


def mainWithError (args : List String) : ErrIO Unit := do
  let cfg ← Config.fromArgs args
  let mut rooms ← readRoomsFromFile cfg.fileName
  let mut dists := rooms.map computeDists
  for _ in 1...=9 do dists := computeAllRoomsLevel dists rooms
  let rid := rooms.findIdx (·.name == 'T')
  IO.println s!"part1: {dists[rid]!.left_right.getD 0 - 1}"

def main (args : List String) : IO UInt32 := do
  match (←mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
