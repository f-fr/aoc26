import Aoc26.Basic

structure PassSeed where
  seed : String
  start : Nat
  length : Nat

def readPassSeedFromFile (fileName : Option String) : ErrIO PassSeed := do
  let mut seed := none
  let mut start := none
  let mut length := none
  for line in (← (readAllLinesFromFile fileName)).filter (!·.isEmpty) do
    match (line.splitOn ":").map String.trimAscii with
    | ["Seed", s] => seed := some s.toString
    | ["Password start", s] => start := some (← (parseNat s.toString))
    | ["Password length", s] => length := some (← (parseNat s.toString))
    | _ => throw s!"invalid line: {line}"
  match seed, start, length with
  | some seed', some start', some length' => return ⟨seed', start', length'⟩
  | _, _, _ => throw s!"invalid input"

-- length after `r` rounds, initial size `s`
def lengthAfterRounds (s r : Nat) := s + r * (r + 1) / 2

-- minimal number of rounds for containing position `i`, initial size `s`
def minRoundsContaining (s i : Nat) :=
  if i < s then
    0
  else
    (-0.5 + (0.25 + 2.0 * (i - s).toFloat).sqrt).floor.toUInt64.toNat + 1

def findInterval (s i : Nat) :=
  let r := minRoundsContaining s i
  let n := lengthAfterRounds s r
  (r, n)

-- variant without sqrt so that we can reason about them
def findStep (r d : Nat) : Nat :=
  if h : 2 * d < r * (r + 1) then
    r
  else
    have : d - r < d + 1 - r := by
      rw[Nat.mul_add, Nat.mul_one] at h
      have := Nat.le_mul_self r
      omega
    findStep (r + 1) d
  termination_by d + 1 - r

-- requires i ≥ s
def findInv (s i : Nat) : (Nat × Nat) :=
  let r := findStep 1 (i - s)
  let n := s + (r + 1) * r / 2
  (r, n)

theorem th1 : 2 * d < (findStep r d + 1) * (findStep r d) := by
  fun_induction findStep r d with
  | case1 r h  =>
    rw[Nat.mul_add, Nat.mul_one] at h
    rwa[Nat.add_mul, Nat.one_mul]
  | case2 => trivial

theorem lemma2 : ∀ r, ∀ d, (h : (r - 1) * r ≤ 2 * d) → (findStep r d - 1) * (findStep r d) ≤ 2 * d := by
  intro r d
  fun_induction findStep r d with
  | case1 r h => intro h₁; trivial
  | case2 r h h₁ ih =>
    simp at ih h
    intro
    exact ih h

theorem th2 : (findStep 1 d - 1) * (findStep 1 d) ≤ 2 * d := by
  exact lemma2 1 d (by simp)

theorem th3 : s ≤ i → i < (findInv s i).2 := by
  intro h
  rw[findInv]
  simp
  have := th1 (d := i - s) (r := 1)
  have h₂ : 2 ∣ (findStep 1 (i - s) + 1) * findStep 1 (i - s) := by
    apply Nat.dvd_of_mod_eq_zero
    rw[Nat.mul_mod, Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one (findStep 1 (i - s)) with h | h <;> simp[h]
  omega

theorem th4 : s ≤ i → (findInv s i).2 - (findInv s i).1 ≤ i := by
  intro h
  simp[findInv]
  have h₂ := th2 (d := i - s) 
  rw[Nat.sub_mul, Nat.one_mul] at h₂
  rw[Nat.add_mul, Nat.one_mul]
  omega

theorem th5 (hs : s ≥ 5) (h : s ≤ i) :
        (findInv s i).fst - 1 + ((findInv s i).snd - i - 1) < i := by
  let r := findStep 1 (i - s)
  have h₂ := th2 (d := i - s)
  have h₄ := th4 h
  have h₅ : (findInv s i).fst = r := rfl
  have h₆ : 2 * (r - 1) < i := by
    by_cases h₇ : r < 4
    · omega
    · simp at h₇
      have := calc 4 * (r - 1)
                _ ≤ r * (r - 1) := Nat.mul_le_mul_right _ h₇
                _ ≤ 2 * (i - s) := by rwa[Nat.mul_comm]
      omega
  omega

-- return the position of `i` (0-based) of in the seed
def positionOf (size : {x : Nat // x ≥ 5}) (i : Nat): Nat :=
  if h : i < size then
    i
  else
    let r := (findInv size i).1
    let n := (findInv size i).2
    let j := (r - 1) + (n - i - 1)
    have : (findInv size i).fst - 1 + ((findInv size i).snd - i - 1) < i :=
      th5 size.property (by omega)
    positionOf size j
termination_by i

def computePassword (seed : PassSeed) : String :=
  if h : seed.seed.length ≥ 5 then
    let ps := ((seed.start - 1)...(seed.start - 1 + seed.length)).toList.map (positionOf ⟨seed.seed.length, h⟩)
    let pwd := seed.seed.toList.toArray
    String.ofList (ps.map (pwd[·]!))
  else
    "seed too short"

def mainWithError (args : List String) : ErrIO Unit := do
  let cfg ← Config.fromArgs args
  let seed ← readPassSeedFromFile cfg.fileName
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
