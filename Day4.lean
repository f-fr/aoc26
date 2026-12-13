import Aoc26.Basic

def unifyChar : Char → Char → Option Char
  | '?', c | c, '?' => some c
  | x, y => if x = y then some x else none

def applyPattern (pat : Array Char) (ary : Subarray Char) : Option (Array Char) :=
  (pat.zipWith unifyChar ary).mapM id

def tryPattern (pattern : Array Char) (ary : Subarray Char) : Bool :=
  if pattern.size == 0 then
    false
  else if ary.size == 0 then
    true
  else if let some pat := applyPattern pattern ary[0...pattern.size] then
    tryPattern pat ary[pattern.size...ary.size]
  else
    false
termination_by ary.size
decreasing_by simp_all[← Array.size_pos_iff]; omega

def scoreLine (line : String) : Nat := Id.run do
  let line := line.toList.toArray
  for i in 1...line.size do
    if tryPattern (Array.replicate i '?') line.toSubarray then
      return i
  return line.size

def mainWithError (args : List String) : ErrIO Unit := do
  let lines <- readAllLinesFromFiles args
  let part1 := (lines.map scoreLine).sum
  IO.println s!"part 1: {part1}"
  let part2 := scoreLine (String.join lines.toList)
  IO.println s!"part 2: {part2}"

def main (args : List String) : IO UInt32 := do
  match (<-mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
