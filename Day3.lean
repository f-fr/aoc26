import Aoc26.Basic

abbrev Pnt := Vector Int 2

structure Grid where
  data : Array (Array Bool)
  pnts : List Pnt

instance : ToString Pnt where
  toString p := s!"({p[0]},{p[1]})"

def Grid.treeAt (grid : Grid) (p : Pnt) : Bool :=
  if h₁ : 0 ≤ p[0] ∧ p[0] < grid.data.size then
    let i := p[0].toNat
    if h₂ : 0 ≤ p[1] ∧ p[1] < grid.data[i].size then
      let j := p[1].toNat
      grid.data[i][j]
    else
      false
  else
    false

def getPoints (grid : Array (Array Bool)) : List Pnt := Id.run do
  let mut pnts := []
  for hi : i in 0...grid.size do
    for hj : j in 0...grid[i].size do
      if grid[i][j] then
        pnts := #v[Int.ofNat i, Int.ofNat j] :: pnts
  return pnts

def readGrid (cfg : Config) : ErrIO Grid := do
  let lines <- readAllLinesFromFile cfg.fileName
  let data := lines.map (fun ln => (ln.toList.map (fun c => if c = '#' then true else false)).toArray)
  let pnts := getPoints data
  return ⟨data, pnts⟩ 


abbrev Square := Array Pnt

def Grid.countSquares (grid : Grid) (onlyOrth : Bool): Nat := Id.run do
  let mut squares := []
  let mut rest := grid.pnts
  while h : !rest.isEmpty do
    match rest with
    | [] => break
    | a::xs =>
      for b in xs do
        let d₁ := b - a
        let d₂ := #v[-d₁[1], d₁[0]]
        let c := a + d₂
        let d := c + d₁
        if onlyOrth ∧ d₁[1] ≠ 0 then continue
        if (grid.treeAt c) ∧ (grid.treeAt d) then
          let square := #[a, b, c, d].qsort (fun x y => if x[0] != y[0] then x[0] < y[0] else x[1] < y[1])
          squares := square :: squares
      rest := xs
  return squares.eraseDups.length

def mainWithError (args : List String) : ErrIO Unit := do
  let cfg <- Config.fromArgs args
  let grid <- readGrid cfg
  let part1 := grid.countSquares true
  let part2 := grid.countSquares false
  IO.println s!"part 1: {part1}"
  IO.println s!"part 2: {part2}"

def main (args : List String) : IO UInt32 := do
  match (<-mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
