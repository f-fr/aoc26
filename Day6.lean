import Aoc26.Basic
import Std.Data.HashMap

def parseEdges (line : String) : Except String (Nat × (List Nat)) := do
  match line.splitOn "-" with
  | [u, v] =>
    let a ← parseNat u.trimAscii.toString
    let bs ← (v.splitOn ",").mapM (fun s => parseNat s.trimAscii.toString)
    if (a :: bs).contains 0 then throw s!"node numbers must be > 0"
    return (a, bs)
  | _ => throw s!"missing -"

def readGraph (lines : List String) : Except String (Array (List Nat) × Array Nat × Std.HashMap Nat Nat) := do
  let edges ← (lines.filter (!·.isEmpty)).mapM parseEdges
  -- new node numbers
  let mut ids : Std.HashMap Nat Nat := ∅
  let mut names := #[]
  for (a, bs) in edges do
    for u in a :: bs do
      if !ids.contains u then
        ids := ids.insert u ids.size
        names := names.push u
  -- create adjacency lists
  let mut adj := Array.replicate names.size []
  for (a, bs) in edges do
    let a' := ids[a]!
    if !adj[a']!.isEmpty then throw s!"duplicate list for {a}"
    adj := adj.set! a' (bs.map (ids[·]!))
  -- add reverse
  for (a, bs) in edges do
    for b in bs do
      adj := adj.modify ids[b]! (ids[a]! :: ·)
  -- remove duplicates
  adj := adj.map List.eraseDups
  return (adj, names, ids)

def readGraphFromFile (args : List String) : ErrIO (Array (List Nat) × Array Nat × Std.HashMap Nat Nat) := do
  let lines := (← readAllLinesFromFiles args).toList
  return ← readGraph lines

def bfsDists (graph : Array (List Nat)) (s : Nat) : Array Nat := Id.run do
  let mut dists := (Array.replicate graph.size graph.size).set! s 0
  let mut q := [s]
  let mut d := 0
  while !q.isEmpty do
    let mut next := []
    d := d + 1
    for u in q do
      for v in graph[u]! do
        if dists[v]! = graph.size then
          next := v :: next
          dists := dists.set! v d
    q := next
  return dists

def bfsLevels (graph : Array (List Nat)) (s : Nat) : Nat := 
  (bfsDists graph s).max?.getD 0

abbrev Point := Int × Int

def dist (p q : Point) : Nat :=  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

def findCandidates (maxLength : Option Nat := none) (pnts : List (Point × Nat)): List Point := Id.run do
  let minx := (pnts.map fun ((x, _), d) => x - d).max?.get!
  let maxx := (pnts.map fun ((x, _), d) => x + d).min?.get!
  let miny := (pnts.map fun ((_, y), d) => y - d).max?.get!
  let maxy := (pnts.map fun ((_, y), d) => y + d).min?.get!
  let mut result := []
  for x in minx...=maxx do
    for y in miny...=maxy do
      if pnts.all fun (q, d) => dist (x, y) q = d then
        result := (x, y) :: result
        if maxLength.any (· ≤ result.length) then return result
  return result

def mainWithError (args : List String) : ErrIO Unit := do
  let (edges, names, ids) ← readGraphFromFile args
  -- part 1
  let dists := (List.range names.size).map (bfsLevels edges)
  let part1 := (dists.min?.map (names[dists.idxOf ·]!)).getD 0
  IO.println s!"part 1: {part1}"
  -- part 2
  let us : List (Point × Nat) := [((47, 30), ids[1]!), ((29, 59), ids[2]!), ((56, 35), ids[3]!)]
  let uDists := us.map (bfsDists edges ·.2)
  let located := (List.range edges.size).filterMap fun v =>
    match findCandidates (some 2) (us.zipWith (ys := uDists) fun (p, _) d => (p, d[v]!))  with
    | [p] => some (v, p)
    | _ => none
  let distsFromS := bfsDists edges ids[2026]!
  let pnts := located.map fun (v, p) => (p, distsFromS[v]!)
  let (x, y) := (findCandidates (some 1) pnts).head!
  IO.println s!"part 2: {x},{y}"

def main (args : List String) : IO UInt32 := do
  match (←mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
