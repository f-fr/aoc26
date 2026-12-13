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
  let neg := s.startsWith "-"
  let s := if neg then s.drop 1 else s
  let sign (x : Float) := if neg then -x else x
  match s.toString.splitOn "." with
  | [i] => i.toNat?.map (fun n => sign n.toFloat)
  | [i, f] => do
      let ip ← if i.isEmpty then some 0 else i.toNat?
      let fp ← f.toNat?
      -- Mantisse * 10^(-Nachkommastellen)
      pure (sign (Float.ofScientific (ip * 10 ^ f.length + fp) true f.length))
  | _ => none

def List.toChunks (n : Nat) (xs : List α) : List (List α) :=
  if n = 0 then [xs] else go xs
where
  go : List α → List (List α)
    | [] => []
    | x::xs => (x :: xs.take (n-1)) :: go (xs.drop (n - 1))
  termination_by xs => xs.length
  decreasing_by
    simp_wf
    omega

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




