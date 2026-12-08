import Aoc26.Basic
import Batteries.Data.List

structure PassSeed where
  seed : String
  start : Nat
  length : Nat

def readPassSeedFromFile (fileName : Option String) : ErrIO PassSeed := do
  let mut seed := none
  let mut start := none
  let mut length := none
  for line in (← (readAllLinesFromFile fileName)).filter (!·.isEmpty) do
    match (line.splitOn ":").map String.trimAscii with
    | ["Seed", s] => seed := some s.toString
    | ["Password start", s] => start := some (← (parseNat s.toString))
    | ["Password length", s] => length := some (← (parseNat s.toString))
    | _ => throw s!"invalid line: {line}"
  match seed, start, length with
  | some seed', some start', some length' => return ⟨seed', start', length'⟩
  | _, _, _ => throw s!"invalid input"

-- length after `r` rounds, initial size `s`
def lengthAfterRounds (s r : Nat) := s + r * (r + 1) / 2

-- minimal number of rounds for containing position `i`, initial size `s`
def minRoundsContaining (s i : Nat) :=
  if i < s then
    0
  else
    (-0.5 + (0.25 + 2.0 * (i - s).toFloat).sqrt).floor.toUInt64.toNat + 1

-- return the position of `i` (0-based) of in the seed
partial def positionOf (size : Nat) (i : Nat) : Nat :=
  if i < size then
    i
  else
    -- compute minimal number of rounds so that `i` is within range
    let r := minRoundsContaining size i
    let n := lengthAfterRounds size r
    -- compute the original position of this character
    let j := (r - 1) + (n - i - 1)
    positionOf size j

def computePassword (seed : PassSeed) : String :=
  let ps := ((seed.start - 1)...(seed.start - 1 + seed.length)).toList.map (positionOf seed.seed.length)
  let pwd := seed.seed.toList.toArray
  String.ofList (ps.map (pwd[·]!))


def mainWithError (args : List String) : ErrIO Unit := do
  let cfg ← Config.fromArgs args
  let seed ← readPassSeedFromFile cfg.fileName
  let part1 := computePassword seed
  let part2 := computePassword { seed with start := seed.start + 100000000000000 }
  IO.println s!"part 1: {part1}"
  IO.println s!"part 2: {part2}"

def main (args : List String) : IO UInt32 := do
  match (←mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
