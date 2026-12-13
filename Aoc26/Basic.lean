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




inductive PriorityQueue (α : Type) where
  | empty : PriorityQueue α
  | node (rank : Nat) (val : α) (left right : PriorityQueue α) : PriorityQueue α
  deriving Repr

namespace PriorityQueue

def rank : PriorityQueue α → Nat
  | empty => 0
  | node r _ _ _ => r

private def makeNode (x : α) (a b : PriorityQueue α) : PriorityQueue α :=
  if a.rank ≥ b.rank then
    node (b.rank + 1) x a b
  else
    node (a.rank + 1) x b a

def merge [Ord α] : PriorityQueue α → PriorityQueue α → PriorityQueue α
  | h, empty => h
  | empty, h => h
  | h1@(node _ x a1 b1), h2@(node _ y a2 b2) =>
    if compare x y != .gt then
      makeNode x a1 (merge b1 h2)
    else
      makeNode y a2 (merge h1 b2)
termination_by h1 h2 => sizeOf h1 + sizeOf h2

def insert [Ord α] (x : α) (q : PriorityQueue α) : PriorityQueue α :=
  merge (node 1 x empty empty) q

def peek? : PriorityQueue α → Option α
  | empty => none
  | node _ x _ _ => some x

def popMin? [Ord α] : PriorityQueue α → Option (α × PriorityQueue α)
  | empty => none
  | node _ x a b => some (x, merge a b)

def length : PriorityQueue α → Nat
  | empty => 1
  | node _ _ l r => 1 + l.length + r.length

-- theorems

-- rank and size

def isLeftist : PriorityQueue α → Prop
| empty => True
| node rnk _ l r => rnk = r.rank + 1 ∧ l.rank ≥ r.rank ∧ l.isLeftist ∧ r.isLeftist

theorem makeNode_isLeftist :
  l.isLeftist → r.isLeftist → (makeNode x l r).isLeftist :=
by
  intro hl hr
  unfold makeNode
  split <;> simp_all[isLeftist] <;> omega

theorem merge_isLeftist [Ord α] {l r : PriorityQueue α}:
  l.isLeftist → r.isLeftist → (merge l r).isLeftist :=
by
  fun_induction merge l r <;> simp_all[makeNode_isLeftist, isLeftist]

theorem insert_isLeftist [Ord α] {a : PriorityQueue α}:
  a.isLeftist → (a.insert x).isLeftist :=
  merge_isLeftist (by simp [isLeftist, rank])

theorem popMin?_isLeftist [Ord α] [Std.OrientedOrd α] (a : PriorityQueue α):
  a.isLeftist → a.popMin? = some (x, b) → b.isLeftist :=
by
  cases a <;> simp[popMin?]
  rintro ⟨_, _, hl, hr⟩ _ rfl
  exact merge_isLeftist hl hr

theorem isLeftist_length (a : PriorityQueue α) :
    a.isLeftist → a.length ≥ 2 ^ a.rank :=
by
  induction a with
  | empty => simp[rank, length]
  | node =>
    rintro ⟨_, hlr, _, _⟩
    have := Nat.pow_le_pow_of_le (by decide : 1 < 2) hlr
    simp_all only [rank, forall_const, length]
    omega

-- heap condition

def heapParent [Ord α] (x : α) (a : PriorityQueue α) :=
  if let some y := a.peek? then
    compare x y != Ordering.gt
  else
    True

def isHeap [Ord α]: PriorityQueue α → Prop
| empty => True
| node _ val l r =>
  heapParent val l ∧ heapParent val r ∧
  l.isHeap ∧ r.isHeap

theorem makeNode_isHeap [Ord α] (a b : PriorityQueue α):
  a.isHeap → b.isHeap → heapParent x a → heapParent x b → (makeNode x a b).isHeap :=
by
  intros
  simp[makeNode]
  split <;> simp_all[isHeap]

theorem makeNode_peek : (makeNode x a b).peek? = some x := by
  unfold makeNode
  split <;> rfl

theorem merge_heapParent [Ord α] {a b : PriorityQueue α} :
  heapParent x a → heapParent x b → heapParent x (merge a b) :=
by
  intro ha hb
  unfold merge
  split
  · exact ha
  · exact hb
  · split <;>
    simp_all[heapParent, makeNode_peek] <;> simp_all[peek?]

theorem merge_isHeap [Ord α] [Std.OrientedOrd α] {a b : PriorityQueue α}:
  a.isHeap → b.isHeap → (merge a b).isHeap :=
by
  fun_induction merge a b with
  | case1 => simp_all
  | case2 => simp_all
  | case3 _ x₁ a₁ b₁ _ x₂ a₂ b₂ hcmp ih =>
    rintro ⟨ha₁, hb₁, hl₁, hr₁⟩ h₂
    apply makeNode_isHeap _ _ hl₁ (ih hr₁ h₂) ha₁
    refine merge_heapParent hb₁ ?_
    simp[heapParent, peek?, hcmp]
  | case4 _ x₁ a₁ b₁ _ x₂ a₂ b₂ hcmp ih =>
    rintro h₁ ⟨ha₂, hb₂, hl₂, hr₂⟩
    apply makeNode_isHeap _ _ hl₂ (ih h₁ hr₂) ha₂
    refine merge_heapParent ?_ hb₂
    simp_all[heapParent, peek?, Std.OrientedCmp.eq_swap (a := x₂)]

theorem insert_isHeap [Ord α] [Std.OrientedOrd α] (a : PriorityQueue α):
  a.isHeap → (a.insert x).isHeap :=
  merge_isHeap (by simp?[isHeap, heapParent, peek?])

theorem popMin?_isHeap [Ord α] [Std.OrientedOrd α] (a : PriorityQueue α):
  a.isHeap → a.popMin? = some (x, b) → b.isHeap :=
by
  cases a <;> simp[popMin?]
  rintro ⟨_, _, hl, hr⟩ _ rfl
  exact merge_isHeap hl hr

end PriorityQueue
