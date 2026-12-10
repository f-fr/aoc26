import Lean

structure Config where
  fileName : Option String := none

abbrev ConfigIO (α : Type) := ReaderT Config IO α

abbrev ErrIO (α :Type) := ExceptT String IO α

def usage: IO String := do
  let exe := (← IO.appPath).fileName.getD "dayX"
  return s!"Usage: {exe} <inputfile>"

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

def readAllLines (stream : IO.FS.Stream) (skipEmpty := true) : IO (Array String) := do
  let lines <- stream.lines
  return lines.filterMap fun line =>
    let line := line.trimAscii
    if !skipEmpty ∨ !line.isEmpty then
      some line.toString
    else
      none

def fileStream (filename : System.FilePath) : ErrIO IO.FS.Stream := do
  if not (<- filename.pathExists) then
     throw s!"File not found: {filename}"
  else
     let handle <- IO.FS.Handle.mk filename IO.FS.Mode.read
     pure (IO.FS.Stream.ofHandle handle)

def readAllLinesFromFile (fileName : Option String) (skipEmpty := true): ErrIO (Array String) :=
  match fileName with
  | some fileName => do readAllLines (<-fileStream fileName) skipEmpty
  | none => throw "Missing file name"

def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none   => .error s!"invalid natural: '{s}'"

def parseInt (s : String) : Except String Int :=
  match (s.dropPrefix '+').toInt? with
  | some n => .ok n
  | none   => .error s!"invalid integer: '{s}'"

def String.toFloat? (s : String) : Option Float :=
  match Lean.Json.parse s.trimAscii.toString with
  | .ok (.num n) => some n.toFloat
  | _            => none

def runWithStdin (cmd : String) (args : Array String) (input : String) : IO IO.Process.Output := do
  let child ← IO.Process.spawn {
    cmd := cmd
    args := args
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  -- Take ownership of stdin so it drops (sends EOF) when the block ends
  let (stdin, child) ← child.takeStdin
  stdin.putStr input
  stdin.flush
  -- Read stdout and stderr before waiting to avoid pipe deadlocks
  let stdout ← child.stdout.readToEnd
  let stderr ← child.stderr.readToEnd
  let exitCode ← child.wait
  return { exitCode, stdout, stderr }
