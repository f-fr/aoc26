import Aoc26.Basic
import Std.Data.HashSet

inductive Button where
  | Digit (n : Nat)
  | Mult (n : Nat)
  | Div (n : Nat)
  | Replace (n m : Nat)
  | Oct
  | Bksp
deriving Repr

def octify (n : Nat) : Nat :=
  if n > 0 then
    10 * (octify (n / 8)) + (n % 8)
  else
    0

def replaceDigit (x y : Nat) (n : Nat) :=
  if n > 0 then
    let d := n % 10
    10 * (replaceDigit x y (n / 10)) + (if d == x then y else d)
  else
    0

def Button.apply (b : Button) (n : Nat) : Nat :=
  match b with
  | Digit x => if n = 0 then x else 10 * n + x
  | Mult x => n * x
  | Div x => n / x
  | Replace x y => if n > 0 then replaceDigit x y n else if x == 0 then y else 0
  | Oct => octify n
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

def readButtonsFromFile (args : List String) : ErrIO (List Button) := do
  let input := String.join (<-readAllLinesFromFiles args).toList
  return (←buttonsFromString input)

def computeReachableFrom (buttons : List Button) (nums : List Nat) : List Nat :=
  (buttons.flatMap fun b => nums.map b.apply).filter (· < 10000)

def computeReachable (bs : List Button) (limit : Nat := 10000) : List Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut nums := [0]
  for _ in 1...=limit do
    nums := (computeReachableFrom bs nums).filter (!seen.contains ·) |>.eraseDups
    if nums.isEmpty then break
    seen := seen.insertMany nums
  return seen.toList

def mainWithError (args : List String) : ErrIO Unit := do
  let buttons <- readButtonsFromFile args
  let part1 := (computeReachable (limit := 3) buttons).sum
  IO.println s!"part 1: {part1}"
  let part2 := (computeReachable buttons).sum
  IO.println s!"part 2: {part2}"

def main (args : List String) : IO UInt32 := do
  match (<-mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
