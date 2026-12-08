import Aoc26.Basic
import Batteries.Data.List

def unifyChar : Char → Char → Option Char
  | '?', c | c, '?' => some c
  | x, y => if x = y then some x else none

def applyPattern (pat1 pat2 : List Char) : Option (List Char) :=
  if pat1.length < pat2.length then
    none
  else
    (pat1.zipWith unifyChar pat2).mapM id

def tryPattern : List (List Char) → Bool
  | [] => false
  | x::xs => (xs.foldlM applyPattern x).isSome

def scoreLine (line : String) : Nat := Id.run do
  for i in 1...line.length do
    if tryPattern (line.toList.toChunks i) then
      return i
  return line.length

def mainWithError (args : List String) : ErrIO Unit := do
  let cfg <- Config.fromArgs args
  let lines <- readAllLinesFromFile cfg.fileName
  let part1 := (lines.map scoreLine).sum
  let part2 := scoreLine (String.join lines.toList)
  IO.println s!"part 1: {part1}"
  IO.println s!"part 2: {part2}"

def main (args : List String) : IO UInt32 := do
  match (<-mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
