import Std.Data.HashMap

structure Config where
  fileName : Option String := none

abbrev ConfigIO (α : Type) := ReaderT Config IO α

def usage: String :=
  "Usage: day1 <inputfile>"

def Config.fromArgs : List String -> Except String Config
  | [] => pure {}
  | a :: args => do
    let cfg <- fromArgs args
    match a with
    | file =>
        if cfg.fileName.isNone then
          pure { cfg with fileName := file}
        else
          throw "At most a single file name may be specified"

def readAllLines(stream : IO.FS.Stream): IO (Array String) := do
  let lines <- stream.lines
  return lines.filterMap fun line =>
    let line := line.trimAscii
    if !line.isEmpty then
      some line.toString
    else
      none

def fileStream (filename : System.FilePath) : ExceptT String IO IO.FS.Stream := do
  if not (<- filename.pathExists) then
     throw s!"File not found: {filename}"
  else
     let handle <- IO.FS.Handle.mk filename IO.FS.Mode.read
     pure (IO.FS.Stream.ofHandle handle)

def readAllLinesFromFile (fileName : Option String): ExceptT String IO (Array String) :=
  match fileName with
  | some fileName => do readAllLines (<-fileStream fileName)
  | none => throw "Missing file name"

def toInt (s : String): Except String Int :=
  match s.toInt? with
  | some n => pure n
  | none => throw s!"Invalid integer: {s}"

def mainWithError (args : List String) : ExceptT String IO Unit := do
  let cfg <- Config.fromArgs args
  let lines <- readAllLinesFromFile cfg.fileName
  let nums := lines.mapM toInt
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
