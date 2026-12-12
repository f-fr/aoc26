import Aoc26.Basic
import Std.Data.HashMap

def mainWithError (args : List String) : ExceptT String IO Unit := do
  let cfg <- Config.fromArgs args
  let lines <- readAllLinesFromFile cfg.fileName
  let nums := lines.mapM parseInt
  let counts : Std.HashMap Int Nat := (<-nums).foldl (init := ∅) fun acc x =>
    Std.HashMap.insert acc x (acc.getD x 0 + 1)
  let numsSorted := ((Std.HashMap.toArray counts).qsort (fun a b => a.2 < b.2))
  let result1 := (numsSorted.extract (numsSorted.size - 3) numsSorted.size).foldl (fun acc x => acc * x.1) 1
  let result2 := numsSorted.take 3 |> Array.foldl (fun acc x => acc * x.1) 1
  IO.println s!"part 1: {result1}"
  IO.println s!"part 2: {result2}"


def main (args : List String) : IO UInt32 := do
  match (<-mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
