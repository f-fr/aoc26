import Aoc26.Basic
import Std.Data.HashMap

def readProgram (cfg : Config) : ExceptT String IO (List Nat) := do
  let lines <- readAllLinesFromFile cfg.fileName
  let prg := lines[0]!.toList.map fun c => ("roygbv".find c).offset.byteIdx
  return prg

def countSteps (pos : Nat) : (prg : List Nat) → Nat
  | [] => 0
  | x::xs =>
    if pos = x then
      6 + countSteps pos xs
    else if pos < x then
      (x - pos) + countSteps x xs
    else
      (6 + x - pos) + countSteps x xs

def mainWithError (args : List String) : ExceptT String IO Unit := do
  let cfg <- Config.fromArgs args
  let prg <- readProgram cfg
  let result1 := countSteps 0 prg
  IO.println s!"part 1: {result1}"
  let counts := (((0 ... 6).toList.map fun c => (c, prg.count c)).rotateLeft.reverse.map fun x =>
    List.replicate x.2 x.1) |> List.flatten |> countSteps 0
  IO.println s!"part 2: {counts}"


def main (args : List String) : IO UInt32 := do
  match (<-mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
