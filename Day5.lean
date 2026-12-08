import Aoc26.Basic
import Batteries.Data.List

inductive Button where
  | Digit (n : Nat)
  | Mult (n : Nat)
  | Div (n : Nat)
  | Replace (n m : Nat)
  | Oct
  | Bksp
deriving Repr

def Button.apply (b : Button) (n : Nat) : Nat :=
  match b with
  | Digit x => if n = 0 then x else 10 * n + x
  | Mult x => n * x
  | Div x => n / x
  | Replace x y =>
    let x' := x.digitChar
    let y' := y.digitChar
    ((toString n).map fun c => if c = x' then y' else c).toNat!
  | Oct => Nat.ofDigitChars 10 (n.toDigits (base := 8)) 0
  | Bksp => n / 10

def Button.parse (s : String) : Except String Button := do
  if s = "bksp" then return .Bksp
  if s = "oct" then return .Oct
  if let some r := s.dropPrefix? "*" then
    return .Mult (← parseNat r.toString)
  else if let some r := s.dropPrefix? "/" then
    return .Div (← parseNat r.toString)
  else match s.splitOn "->" with
    | [a, b] => return .Replace (← parseNat a) (← parseNat b)
    | _      => return .Digit (← parseNat s)

def buttonsFromString (input : String) : Except String (List Button) :=
  input.split ']'
  |>.map (fun s => (s.trimAscii.dropPrefix "[").toString)
  |>.filter (!·.isEmpty)
  |>.mapM Button.parse
  |>.toList

#eval buttonsFromString "[9] [bksp]"

def readButtonsFromFile (fileName: Option String) : ErrIO (List Button) := do
  let input := String.join (<-readAllLinesFromFile fileName).toList
  return (←buttonsFromString input)

def computeReachableFrom (buttons : List Button) (nums : List Nat) : List Nat := Id.run do
  (buttons.flatMap fun b => nums.map b.apply).filter (· < 10000)

def computeReachable (bs : List Button) (limit : Nat := 10000) : List Nat := Id.run do
  let mut all_nums: Std.HashSet Nat := {}
  let mut nums := [0]
  for _ in 1...=limit do
    let new_nums := computeReachableFrom bs nums |> List.eraseDups
    nums := []
    for x in new_nums do
      let (already, all_nums') := all_nums.containsThenInsert x
      if ¬already then nums := x :: nums
      all_nums := all_nums'
    if nums.isEmpty then break
  return all_nums.toList

def mainWithError (args : List String) : ErrIO Unit := do
  let cfg <- Config.fromArgs args
  let buttons <- readButtonsFromFile cfg.fileName
  let part1 := (computeReachable (limit := 3) buttons).sum
  let part2 := (computeReachable buttons).sum
  IO.println s!"part 1: {part1}"
  IO.println s!"part 2: {part2}"

def main (args : List String) : IO UInt32 := do
  match (<-mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
