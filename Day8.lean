import Aoc26.Basic

structure PassSeed where
  seed : String
  start : Nat
  length : Nat

def readPassSeedFromFile (args : List String) : ErrIO PassSeed := do
  let mut seed := none
  let mut start := none
  let mut length := none
  for line in (← (readAllLinesFromFiles args)).filter (!·.isEmpty) do
    match (line.splitOn ":").map String.trimAscii with
    | ["Seed", s] => seed := some s.toString
    | ["Password start", s] => start := some (← (parseNat s.toString))
    | ["Password length", s] => length := some (← (parseNat s.toString))
    | _ => throw s!"invalid line: {line}"
  match seed, start, length with
  | some seed', some start', some length' => return ⟨seed', start', length'⟩
  | _, _, _ => throw s!"invalid input"

def findInvFast (s i : Nat) : Nat :=
  if i < s then 0 else (-0.5 + (0.25 + 2.0 * (i - s).toFloat).sqrt).floor.toUInt64.toNat + 1

-- variant without sqrt so that we can reason about it
def findStep (r d : Nat) : Nat :=
  if h : 2 * d < r * (r + 1) then
    r
  else
    findStep (r + 1) d
  termination_by d + 1 - r
  decreasing_by
    rw[Nat.mul_add, Nat.mul_one] at h
    have := Nat.le_mul_self r
    omega

def findInv (s i : Nat) : Nat := findStep 1 (i - s)

-- Exact and fast version. Uses fast version first and verifies the result. If the
-- result is proved wrong, the slow and exact version is used.
def findInterval (s i : Nat) : Nat :=
  let r := findInvFast s i
  if (r - 1) * r ≤ 2 * (i - s) ∧ 2 * (i - s) < (r + 1) * r then
    r
  else
    findInv s i

theorem findStep_bound : ∀ r d, (r - 1) * r ≤ 2 * d → (findStep r d - 1) * (findStep r d) ≤ 2 * d := by
  intro r d _
  fun_induction findStep r d <;> simp_all

theorem th5_r (hs : s ≥ 5) (h : s ≤ i) (hr : (r - 1) * r ≤ 2 * (i - s)):
        r - 1 + (s + (r + 1) * r / 2 - i - 1) < i :=
by
  have : 4 ≤ r → 4 * (r - 1) ≤ 2 * (i - s) := by
    intro h₄
    calc 4 * (r - 1)
      _ ≤ r * (r - 1) := Nat.mul_le_mul_right _ h₄
      _ ≤ 2 * (i - s) := by rwa[Nat.mul_comm]
  rw[Nat.sub_mul] at hr
  rw[Nat.add_mul]
  omega

theorem findInterval_bound (h₁ : s ≥ 5) (h₂ : s ≤ i) :
    (findInterval s i) - 1 + (s + (findInterval s i + 1) * (findInterval s i) /2  - i - 1) < i :=
by
  suffices (findInterval s i - 1) * findInterval s i ≤ 2 * (i - s) from th5_r h₁ h₂ this
  simp only [findInterval]
  split
  · rename_i h; exact h.1
  · exact findStep_bound 1 (i - s) (by simp)

-- return the position of `i` (0-based) of in the seed
def positionOf (size : {x : Nat // x ≥ 5}) (i : Nat): Nat :=
  if i < size then
    i
  else
    let r := findInterval size i
    let n := size + (r + 1) * r / 2
    let j := (r - 1) + (n - i - 1)
    positionOf size j
termination_by i
decreasing_by exact findInterval_bound size.property (by simp_all)

def computePassword (seed : PassSeed) : String :=
  if h : seed.seed.length ≥ 5 then
    let ps := ((seed.start - 1)...(seed.start - 1 + seed.length)).toList.map (positionOf ⟨seed.seed.length, h⟩)
    let pwd := seed.seed.toList.toArray
    String.ofList (ps.map (pwd[·]!))
  else
    "seed too short"

def mainWithError (args : List String) : ErrIO Unit := do
  let seed ← readPassSeedFromFile args
  let part1 := computePassword seed
  let part2 := computePassword { seed with start := seed.start + 100000000000000 }
  IO.println s!"part 1: {part1}"
  IO.println s!"part 2: {part2}"

def main (args : List String) : IO UInt32 := do
  match (←mainWithError args) with
  | .ok _ => return 0
  | .error msg =>
     IO.eprintln msg
     IO.eprintln (←usage)
     return 1
