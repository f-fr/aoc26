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
