import Aoc26.Basic
import Batteries.Data.List

inductive Tile where
| h | v | tl | tr | bl | br | empty | blocked
deriving Inhabited, Repr, BEq

abbrev Grid := Array (Array Tile)


def Tile.ofChar [Monad m] [MonadExcept String m] (c : Char) : m Tile := do
  match c with
    | '-' => return Tile.h
    | '|' => return Tile.v
    | 'F' => return Tile.tl
    | '7' => return Tile.tr
    | 'L' => return Tile.bl
    | 'J' => return Tile.br
    | '.' => return Tile.empty
    | '#' => return Tile.blocked
    | _ => throw s!"invalid tile: {c}"

def Char.ofTile : Tile -> Char
  | .h => '-'
  | .v => '|'
  | .tl => 'F'
  | .tr => '7'
  | .bl => 'L'
  | .br => 'J'
  | .empty => '.'
  | .blocked => '#'

def gridToString (grid : Grid) : String :=
    "\n".intercalate (grid.toList.map fun l => String.ofList (l.toList.map Char.ofTile))

structure Adj where
  edge : Nat
  node : Nat
deriving Repr

inductive EdgeState where
| undecided
| fixed
| forbidden
deriving Repr, BEq, Inhabited

structure Graph where
  n : Nat
  nFree : Nat
  edges: Array (Nat × Nat)
  edgeStates : Array EdgeState
  adj: Array (List Adj)
deriving Repr

def Graph.stateOf (g : Graph) (e : Nat) : EdgeState := g.edgeStates[e]!

def Graph.setState (g : Graph) (e : Nat) (newState : EdgeState) : Graph :=
  { g with edgeStates := g.edgeStates.set! e newState }

abbrev Pair := Nat × Nat

def idxOf (n : Nat) (p : Pair) : Nat :=  p.1 * n + p.2

def Graph.nodeOf (g : Graph) (p : Pair) : Nat := idxOf g.n p

def Graph.findEdge? (g : Graph) (u v : Nat) : Option Nat :=
  g.adj[u]!.find? (·.node == v) |>.map (·.edge)

def Graph.outEdges (g : Graph) (u : Nat) : List Adj :=
  g.adj[u]!.filter (g.stateOf ·.edge == .fixed)

def Graph.isFixed (g : Graph) (i j : Nat) : Bool :=
  0 == g.adj[g.nodeOf (i, j)]!.countP (g.stateOf ·.edge == .undecided)

def Graph.mkFull (n : Nat) : Graph := Id.run do
  let mut edges := #[]
  let mut adj := Array.replicate (n * n) []
  for i in 0...n do
    for j in 1...n do
      for (p, q) in [((i, j - 1), (i,  j)), ((j - 1, i), (j, i))] do
        let u := idxOf n p
        let v := idxOf n q
        let e := edges.size
        edges := edges.push (u, v)
        adj := adj.modify u (⟨e, v⟩ :: ·)
        adj := adj.modify v (⟨e, u⟩ :: ·)
  -- return the graph
  return {
    n := n,
    nFree := n * n
    edges := edges
    edgeStates := Array.replicate edges.size .undecided
    adj := adj
  }

def Graph.ofGrid (grid : Grid) : Graph := Id.run do
  let n := grid.size
  let mut g := Graph.mkFull n
  let mut m := 0
  for i in 0...n do
    for j in 0...n do
      let u := g.nodeOf (i, j)
      -- list of forbidden neighbors
      if grid[i]![j]! == .blocked then m := m + 1
      let ds : Array (Int × Int) := match grid[i]![j]! with
        | .h  => #[(-1, 0), (1, 0)]
        | .v  => #[(0, -1), (0, 1)]
        | .tl => #[(-1, 0), (0, -1)]
        | .tr => #[(-1, 0), (0, 1)]
        | .bl => #[(1, 0),  (0, -1)]
        | .br => #[(1, 0),  (0, 1)]
        | .empty => #[]
        | .blocked => #[(-1, 0), (0, -1), (1, 0), (0, 1)]
      for (di, dj) in ds do
        let a := (i : Int) + di
        let b := (j : Int) + dj
        if a < 0 ∨ b < 0 ∨ a ≥ n ∨ b ≥ n then continue
        let v := g.nodeOf (a.toNat, b.toNat)
        if let some e := g.findEdge? u v then
          g := g.setState e .forbidden
      if grid[i]![j]! == .blocked then
        g := { g with adj := g.adj.set! u [] }
  return { g with nFree := g.nFree - m }

def Grid.ofGraph (g : Graph) : Grid := Id.run do
  let mut grid := Array.replicate g.n (Array.replicate g.n Tile.empty)
  for i in 0...g.n do
    for j in 0...g.n do
      let u := g.nodeOf (i, j)
      let ns : List Nat := g.adj[u]!.filterMap (fun e => if g.stateOf e.edge != .forbidden then
        some (Adj.node e)
      else
        none)
      let c := if ns.isEmpty then
                 Tile.blocked 
               else if ns.length == 2 then
                 let north := ns.contains (g.nodeOf (i - 1, j))
                 let east := ns.contains (g.nodeOf (i, j + 1))
                 let south := ns.contains (g.nodeOf (i + 1, j))
                 let west := ns.contains (g.nodeOf (i, j - 1))
                 (match north, east, south, west with
                 | true,  false, true,  false => .v
                 | false, true,  false, true  => .h
                 | false, true,  true,  false => .tl
                 | false, false, true,  true  => .tr
                 | true,  true,  false, false => .bl
                 | true,  false, false, true  => .br
                 | _, _, _, _ => panic! "should not happen")
               else
                 Tile.empty
      grid := grid.modify i (fun l => l.set! j c)
  return grid

def Graph.fixEdges (graph : Graph) : Option Graph := Id.run do
  let mut g := graph
  let mut modified := true
  while modified do
    modified := false
    -- fix edges for all nodes of degree 2
    for i in 0...g.n do
      for j in 0...g.n do
        let u := g.nodeOf (i, j)
        let ns := g.adj[u]!.filterMap (fun e => if g.stateOf e.edge != .forbidden then
          some e
        else
          none)
        if !g.adj[u]!.isEmpty ∧ ns.length < 2 then return none
        if ns.length == 2 then
          for e in ns do
            if g.stateOf e.edge != .fixed then
              modified := true
              g := g.setState e.edge .fixed
    -- forbid other edges for all nodes with exactly two fixed edges
    for i in 0...g.n do
      for j in 0...g.n do
        let u := g.nodeOf (i, j)
        let nfixed := g.adj[u]!.countP (g.stateOf ·.edge == .fixed)
        if nfixed == 2 then
          for e in g.adj[u]! do
            if g.stateOf e.edge == .undecided then
              modified := true
              g := g.setState e.edge .forbidden
  return g
  
def Grid.score (grid : Grid) : Nat := Id.run do
  let mut score := 0
  for i in 0...grid.size do
    for j in 0...grid[i]!.size do
      let s := match grid[i]![j]! with
                 | .h => 3
                 | .v => 2
                 | .tl => 5
                 | .tr => 7
                 | .bl => 11
                 | .br => 13
                 | _ => 0
      score := score + s * ((1 + i + j * 1000))
  return score

instance : ToString Graph where
  toString (g : Graph) : String := gridToString (Grid.ofGraph g)

def Graph.hasShortLoopFrom (g : Graph) (s : Nat) : Bool := Id.run do
  let mut cur := s
  let mut prev := s
  let mut seen := ({} : Std.HashSet Nat).insert s
  repeat
    let some e := (g.outEdges cur).find? (·.node != prev) | return false
      if e.node == prev then continue
      if seen.contains e.node then return seen.size < g.nFree
      seen := seen.insert e.node
      prev := cur
      cur := e.node
  return false

def Graph.fixForbidden (g : Graph) : Option Graph := Id.run do
  let mut g := g;
  let mut modified := true
  while modified do
    modified := false
    for e in 0...g.edges.size do
      if g.stateOf e != .undecided then continue
      match (g.setState e .fixed).fixEdges.map (·.hasShortLoopFrom g.edges[e]!.1) with
      | some false =>
        -- no problem detected, revert to undecided
        g := g.setState e .undecided
      | _ =>
        -- problem detected, edge must be forbidden
        modified := true
        let some g' := (g.setState e .forbidden).fixEdges | return none
        g := g'
  return g

partial def bruteForce (g : Graph) (i j : Nat) : Option Graph := Id.run do
  if g.hasShortLoopFrom (g.nodeOf (i,j)) then return none
  let mut i := i
  let mut j := j
  while g.isFixed i j do
    (i, j) := if j + 1 < g.n then (i, j +1) else (i + 1, 0)
    if i == g.n then return g
  return g.adj[g.nodeOf (i, j)]!
    |>.filter (g.stateOf ·.edge == .undecided)
    |>.findSome? fun e =>
       (g.setState e.edge .fixed).fixEdges.bind (bruteForce · i j)

def readGraphFromFile (fileName : Option String) : ErrIO Graph := do
  let grid ← (← readAllLinesFromFile fileName).mapM fun line => line.toList.toArray.mapM Tile.ofChar
  let g := Graph.ofGrid grid
  return g

def mainWithError (args : List String) : ErrIO Unit := do
  let cfg ← Config.fromArgs args
  let gin ← readGraphFromFile cfg.fileName
  let some g := gin.fixEdges | throw s!"infeasible"
  let part1 := (Grid.ofGraph g).score
  IO.println s!"part 1: {part1}"
  let some g := g.fixForbidden | throw s!"infeasible"
  match bruteForce g 0 0 with
  | some g' =>
    let part2 := (Grid.ofGraph g').score
    IO.println s!"part 2: {part2}"
  | none =>
    IO.println s!"part 2: none"


def main (args : List String) : IO UInt32 := do
  match (←mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
