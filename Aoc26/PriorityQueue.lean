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

def insertMany [Ord α] (xs : List α) (q : PriorityQueue α) : PriorityQueue α :=
  match xs with
  | [] => q
  | x::xs => (q.insert x).insertMany xs

def peek? : PriorityQueue α → Option α
  | empty => none
  | node _ x _ _ => some x

def popMin? [Ord α] : PriorityQueue α → Option (α × PriorityQueue α)
  | empty => none
  | node _ x a b => some (x, merge a b)

def size : PriorityQueue α → Nat
  | empty => 0
  | node _ _ l r => 1 + l.size + r.size

def isEmpty : PriorityQueue α → Bool
  | empty => true
  | _ => false

def ofList [Ord α] (xs : List α) : PriorityQueue α :=
  PriorityQueue.empty.insertMany xs

def toList [Ord α] (q : PriorityQueue α) : List α :=
  let rec collect acc : PriorityQueue α → List α
    | empty => acc
    | node _ x l r => collect (collect (x :: acc) r) l
  collect [] q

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

theorem insertMany_isLeftist [Ord α] {a : PriorityQueue α}:
  a.isLeftist → (a.insertMany x).isLeftist := by
  fun_induction insertMany x a <;> simp_all [insert_isLeftist]

theorem ofList_isLeftist [Ord α] {xs : List α}:
  (PriorityQueue.ofList xs).isLeftist := insertMany_isLeftist (by simp[isLeftist])

theorem popMin?_isLeftist [Ord α] [Std.OrientedOrd α] (a : PriorityQueue α):
  a.isLeftist → a.popMin? = some (x, b) → b.isLeftist :=
by
  cases a <;> simp[popMin?]
  rintro ⟨_, _, hl, hr⟩ _ rfl
  exact merge_isLeftist hl hr

theorem isLeftist_size (a : PriorityQueue α) :
    a.isLeftist → a.size + 1 ≥ 2 ^ a.rank :=
by
  induction a with
  | empty => simp[rank, size]
  | node =>
    rintro ⟨_, hlr, _, _⟩
    have := Nat.pow_le_pow_of_le (by decide : 1 < 2) hlr
    simp_all only [rank, forall_const, size]
    omega

-- heap condition

def isLE_heap [Ord α] (x : α) (a : PriorityQueue α) :=
  if let some y := a.peek? then
    compare x y != Ordering.gt
  else
    True

def isHeap [Ord α]: PriorityQueue α → Prop
| empty => True
| node _ val l r =>
  isLE_heap val l ∧ isLE_heap val r ∧
  l.isHeap ∧ r.isHeap

theorem makeNode_isHeap [Ord α] (a b : PriorityQueue α):
  a.isHeap → b.isHeap → isLE_heap x a → isLE_heap x b → (makeNode x a b).isHeap :=
by
  intros
  simp[makeNode]
  split <;> simp_all[isHeap]

theorem makeNode_peek : (makeNode x a b).peek? = some x := by
  unfold makeNode
  split <;> rfl

theorem merge_isLE_heap [Ord α] {a b : PriorityQueue α} :
  isLE_heap x a → isLE_heap x b → isLE_heap x (merge a b) :=
by
  intro ha hb
  unfold merge
  split
  · exact ha
  · exact hb
  · split <;>
    simp_all[isLE_heap, makeNode_peek] <;> simp_all[peek?]

theorem merge_isHeap [Ord α] [Std.OrientedOrd α] {a b : PriorityQueue α}:
  a.isHeap → b.isHeap → (merge a b).isHeap :=
by
  fun_induction merge a b with
  | case1 => simp_all
  | case2 => simp_all
  | case3 _ x₁ a₁ b₁ _ x₂ a₂ b₂ hcmp ih =>
    rintro ⟨ha₁, hb₁, hl₁, hr₁⟩ h₂
    apply makeNode_isHeap _ _ hl₁ (ih hr₁ h₂) ha₁
    refine merge_isLE_heap hb₁ ?_
    simp[isLE_heap, peek?, hcmp]
  | case4 _ x₁ a₁ b₁ _ x₂ a₂ b₂ hcmp ih =>
    rintro h₁ ⟨ha₂, hb₂, hl₂, hr₂⟩
    apply makeNode_isHeap _ _ hl₂ (ih h₁ hr₂) ha₂
    refine merge_isLE_heap ?_ hb₂
    simp_all[isLE_heap, peek?, Std.OrientedCmp.eq_swap (a := x₂)]

theorem insert_isHeap [Ord α] [Std.OrientedOrd α] (a : PriorityQueue α):
  a.isHeap → (a.insert x).isHeap :=
  merge_isHeap (by simp only [isHeap, isLE_heap, peek?, decide_true, and_self])

theorem insertMany_isHeap [Ord α] [Std.OrientedOrd α] {a : PriorityQueue α}:
  a.isHeap → (a.insertMany x).isHeap := by
  fun_induction insertMany x a <;> simp_all [insert_isHeap]

theorem ofList_isHeap [Ord α] [Std.OrientedOrd α] {xs : List α}:
  (PriorityQueue.ofList xs).isHeap := insertMany_isHeap (by simp[isHeap])

theorem popMin?_isHeap [Ord α] [Std.OrientedOrd α] (a : PriorityQueue α):
  a.isHeap → a.popMin? = some (x, b) → b.isHeap :=
by
  cases a <;> simp[popMin?]
  rintro ⟨_, _, hl, hr⟩ _ rfl
  exact merge_isHeap hl hr

-- other theorems
section ofList_perm
open List

theorem toList_of_empty [Ord α] :
    (empty : PriorityQueue α).toList = [] :=
by
  simp_all[toList, toList.collect]

theorem toList_collect_perm [Ord α] {acc : List α}:
    toList.collect acc q ~ acc ++ q.toList :=
by
  induction q generalizing acc with
  | empty => simp[toList.collect, toList]
  | node _ x l r ihl ihr =>
    rw[toList.collect]
    calc
      _ ~ _           := ihl
      _ ~ _           := ihr.append_right _
      _ ~ _ ++ _ :: _ := by rw[append_assoc]; exact perm_middle.symm
      _ = acc ++ (([x] ++ r.toList) ++ l.toList) := rfl
      _ ~ _           := (ihr.symm.append_right _).append_left _
      _ ~ _           := ihl.symm.append_left _

theorem node_toList_perm [Ord α] {a b : PriorityQueue α}:
    (node r x a b).toList ~ x :: (a.toList ++ b.toList) :=
  calc
    _ ~ (toList.collect [x] b) ++ a.toList := toList_collect_perm
    _ ~ [x] ++ b.toList ++ a.toList := toList_collect_perm.append_right _
    _ ~ x :: (a.toList ++ b.toList) := by simp[perm_append_comm]

theorem makeNode_toList_perm [Ord α] {a b : PriorityQueue α} :
    (makeNode x a b).toList ~ x :: (a.toList ++ b.toList) :=
by
  unfold makeNode
  split
  · exact node_toList_perm
  · exact node_toList_perm.trans (perm_append_comm.cons x)

theorem merge_toList_perm [Ord α] {a b : PriorityQueue α} :
    (merge a b).toList ~ a.toList ++ b.toList :=
by
  fun_induction merge
  case case1 => simp[toList_of_empty]
  case case2 => simp[toList_of_empty]
  case case3 ih => calc
      _ ~ _ := makeNode_toList_perm
      _ ~ _ := (ih.append_left _).cons _
      _ ~ _ ++ _ := by simp
      _ ~ _ := node_toList_perm.symm.append_right _
  case case4 ih => calc
      _ ~ _ := makeNode_toList_perm
      _ ~ _ := (ih.append_left _).cons _
      _ ~ _ ++ _ := by
        apply Perm.trans ?_ perm_append_comm
        simp [Perm.append_left, perm_append_comm]
      _ ~ _ := node_toList_perm.symm.append_left _

theorem insert_toList_perm [Ord α]
  {x : α} {q : PriorityQueue α} :
    (insert x q).toList ~ x :: q.toList := merge_toList_perm

theorem insertMany_toList_perm [Ord α]
  {xs : List α} {q : PriorityQueue α}:
    (insertMany xs q).toList ~ xs ++ q.toList :=
by
  fun_induction insertMany with
  | case1 => rfl
  | case2 q x xs ih =>
    calc
      _ ~ _ := ih
      _ ~ xs ++ x :: q.toList := insert_toList_perm.append_left xs
      _ ~ _ := perm_middle

theorem toList_of_ofList_perm [Ord α] {xs : List α}:
    (ofList xs).toList ~ xs :=
  insertMany_toList_perm.trans (by simp[toList_of_empty])

theorem popMin?_toList_perm [Ord α]
  {x : α} {q : PriorityQueue α} :
    some (x, q') = q.popMin? → x :: q'.toList ~ q.toList :=
by
  cases q <;> simp[popMin?]
  rintro rfl rfl
  calc _ ~ _ := merge_toList_perm.cons _
       _ ~ _ := node_toList_perm.symm

end ofList_perm

theorem isLE_heap_trans [Ord α] [Std.TransOrd α] {q : PriorityQueue α}:
  compare x y ≠ .gt → isLE_heap y q → isLE_heap x q :=
by
  intro hx hq
  cases q <;> simp_all[isLE_heap, peek?]
  rw[← Ordering.isLE_iff_ne_gt] at *
  exact Std.TransOrd.isLE_trans hx hq

theorem isLE_heap_le [Ord α] [Std.TransOrd α] {q : PriorityQueue α} :
  q.isHeap → isLE_heap x q → ∀ y ∈ q.toList, compare x y ≠ .gt := by
  intro hq hxq
  induction q with
  | empty => simp [toList_of_empty]
  | node _ z l r ihl ihr =>
    intro y hy
    have hxz : compare x z ≠ .gt := by simpa [isLE_heap, peek?] using hxq
    rw [node_toList_perm.mem_iff] at hy
    rw [List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact hxz
    · exact ihl hq.2.2.1 (isLE_heap_trans hxz hq.1) y hy
    · exact ihr hq.2.2.2 (isLE_heap_trans hxz hq.2.1) y hy

theorem peek?_min [Ord α] [Std.TransOrd α] {q : PriorityQueue α}
  (hq : q.isHeap) (h : some x = q.peek?):
    ∀ y ∈ q.toList, compare x y ≠ .gt :=
  isLE_heap_le hq (by simp [isLE_heap, ← h])

theorem popMin?_min [Ord α] [Std.TransOrd α] {q : PriorityQueue α}
  (hq : q.isHeap) (h : some (x, q') = q.popMin?):
    ∀ y ∈ q.toList, compare x y ≠ .gt :=
  peek?_min hq (by cases q <;> simp_all [popMin?, peek?])

-- running time

-- merge with counting of merge steps
def mergeWithCount [Ord α]: PriorityQueue α → PriorityQueue α → PriorityQueue α × Nat
  | h, empty => (h, 0)
  | empty, h => (h, 0)
  | h1@(node _ x a1 b1), h2@(node _ y a2 b2) =>
    if compare x y != .gt then
      let r := mergeWithCount b1 h2
      (makeNode x a1 r.1, r.2 + 1)
    else
      let r := mergeWithCount h1 b2
      (makeNode y a2 r.1, r.2 + 1)
termination_by h1 h2 => sizeOf h1 + sizeOf h2

theorem mergeWithCount_rank [Ord α] {a b : PriorityQueue α}:
   a.isLeftist → b.isLeftist → (mergeWithCount a b).2 ≤ a.rank + b.rank :=
by
  intro ha hb
  fun_induction mergeWithCount with
  | case1 | case2 => simp
  | case3 =>
    rename_i r ih
    have := ih ha.2.2.2 hb
    have := ha.1
    simp [r, rank] at *
    omega
  | case4 =>
    rename_i r ih
    have := ih ha hb.2.2.2
    have := hb.1
    simp [r, rank] at *
    omega

theorem isLeftist_size_log2 {a : PriorityQueue α} :
    a.isLeftist → a.rank ≤ (a.size + 1).log2 :=
by
  rw[Nat.le_log2]
  · exact isLeftist_size a
  · simp

theorem mergeWithCount_le_log2_size [Ord α] {a b : PriorityQueue α} :
  a.isLeftist → b.isLeftist →
  (mergeWithCount a b).2 ≤ (a.size + 1).log2 + (b.size + 1).log2 :=
by
  intro ha hb
  have := mergeWithCount_rank ha hb
  have := isLeftist_size_log2 ha
  have := isLeftist_size_log2 hb
  omega

theorem mergeWithCount_eq_merge [Ord α] {a b : PriorityQueue α} :
  (mergeWithCount a b).1 = merge a b :=
by
  fun_induction mergeWithCount with
  | case1 | case2 => simp[merge]
  | case3 | case4 => rename_i r _; simp_all [merge, r]

end PriorityQueue
