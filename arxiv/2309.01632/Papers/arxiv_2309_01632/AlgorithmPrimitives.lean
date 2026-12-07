module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost-Instrumented Algorithmic Primitives: Merge Sort and Braun Priority Heap

This module provides cost-instrumented, functionally verified algorithmic primitives used to
implement and analyze Algorithms 1–5 (`main.tex:748-833, 983-988`) of Josef Hoppe and
Michael T. Schaub, *Representing Edge Flows on Graphs via Sparse Cell Complexes*
(`arXiv:2309.01632`):

- `Papers.arxiv_2309_01632.Costed`: value paired with an explicit primitive step count.
- `Papers.arxiv_2309_01632.mergeCosted`, `mergeSortCosted`: top-down merge sort with exact
  permutation/sortedness guarantees and `O(m log m)` comparison-step bound
  `mergeSortCosted_steps_le`.
- `Papers.arxiv_2309_01632.BraunHeap`: balanced Braun-tree priority queue with `insertCosted` and
  `popMaxCosted` in `O(log n)` steps and full heap-order/permutation correctness.
-/

public section

namespace Papers.arxiv_2309_01632

section CostedMonad

/-- Output value paired with an explicit count of primitive execution steps. -/
@[ext] structure Costed (α : Type*) where
  /-- Computed output value. -/
  val : α
  /-- Number of primitive steps charged during execution. -/
  steps : ℕ

namespace Costed

/-- Pure computation with zero step cost. -/
@[expose] def pure {α : Type*} (a : α) : Costed α := ⟨a, 0⟩

/-- Pure computation charged `s` primitive steps. -/
@[expose] def tick {α : Type*} (s : ℕ) (a : α) : Costed α := ⟨a, s⟩

/-- Sequential composition accumulating step counts additively. -/
@[expose] def bind {α β : Type*} (m : Costed α) (f : α → Costed β) : Costed β :=
  let r := f m.val
  ⟨r.val, m.steps + r.steps⟩

/-- Functorial map preserving step count. -/
@[expose] def map {α β : Type*} (f : α → β) (m : Costed α) : Costed β :=
  ⟨f m.val, m.steps⟩

@[simp] theorem pure_val {α : Type*} (a : α) : (pure a).val = a := rfl
@[simp] theorem pure_steps {α : Type*} (a : α) : (pure a).steps = 0 := rfl
@[simp] theorem tick_val {α : Type*} (s : ℕ) (a : α) : (tick s a).val = a := rfl
@[simp] theorem tick_steps {α : Type*} (s : ℕ) (a : α) : (tick s a).steps = s := rfl
@[simp] theorem bind_val {α β : Type*} (m : Costed α) (f : α → Costed β) :
    (bind m f).val = (f m.val).val := rfl
@[simp] theorem bind_steps {α β : Type*} (m : Costed α) (f : α → Costed β) :
    (bind m f).steps = m.steps + (f m.val).steps := rfl
@[simp] theorem map_val {α β : Type*} (f : α → β) (m : Costed α) :
    (map f m).val = f m.val := rfl
@[simp] theorem map_steps {α β : Type*} (f : α → β) (m : Costed α) :
    (map f m).steps = m.steps := rfl

end Costed

end CostedMonad

section MergeSort

private theorem nat_clog_le_log_add_one (m : ℕ) : Nat.clog 2 m ≤ Nat.log 2 m + 1 := by
  by_cases hm : m ≤ 1
  · match m with
    | 0 => simp
    | 1 => simp
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) m)

/-- Cost-instrumented sorted list merge, charging `1` step per element comparison. -/
@[expose] def mergeCosted {α : Type*} (le : α → α → Bool) :
    List α → List α → Costed (List α)
  | [], ys => Costed.pure ys
  | xs, [] => Costed.pure xs
  | x :: xs, y :: ys =>
    if le x y then
      let r := mergeCosted le xs (y :: ys)
      ⟨x :: r.val, r.steps + 1⟩
    else
      let r := mergeCosted le (x :: xs) ys
      ⟨y :: r.val, r.steps + 1⟩

/-- `(mergeCosted le xs ys).val` is a permutation of `xs ++ ys`. -/
theorem mergeCosted_perm {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (mergeCosted le xs ys).val.Perm (xs ++ ys) := by
  fun_induction mergeCosted le xs ys with
  | case1 ys => simp [Costed.pure]
  | case2 x xs => simp [Costed.pure]
  | case3 x xs y ys _ r ih => exact List.Perm.cons x ih
  | case4 x xs y ys _ r ih =>
    exact (List.Perm.cons y ih).trans List.perm_middle.symm

/-- `mergeCosted` performs at most `xs.length + ys.length` comparison steps. -/
theorem mergeCosted_steps_le {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (mergeCosted le xs ys).steps ≤ xs.length + ys.length := by
  fun_induction mergeCosted le xs ys with
  | case1 ys => simp [Costed.pure]
  | case2 x xs => simp [Costed.pure]
  | case3 x xs y ys _ r ih =>
    simp only [List.length_cons] at ih ⊢
    change (mergeCosted le xs (y :: ys)).steps + 1 ≤ xs.length + 1 + (ys.length + 1)
    omega
  | case4 x xs y ys _ r ih =>
    simp only [List.length_cons] at ih ⊢
    change (mergeCosted le (x :: xs) ys).steps + 1 ≤ xs.length + 1 + (ys.length + 1)
    omega

/-- Top-down merge sort charging every comparison step of `mergeCosted`. -/
@[expose] def mergeSortCosted {α : Type*} (le : α → α → Bool) (xs : List α) :
    Costed (List α) :=
  if _h : xs.length ≤ 1 then
    Costed.pure xs
  else
    let half := xs.length / 2
    let left := mergeSortCosted le (xs.take half)
    let right := mergeSortCosted le (xs.drop half)
    let merged := mergeCosted le left.val right.val
    ⟨merged.val, left.steps + right.steps + merged.steps⟩
termination_by xs.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop]
    omega

/-- `(mergeSortCosted le xs).val` is a permutation of `xs`. -/
theorem mergeSortCosted_perm {α : Type*} (le : α → α → Bool) (xs : List α) :
    (mergeSortCosted le xs).val.Perm xs := by
  fun_induction mergeSortCosted le xs with
  | case1 xs h => exact List.Perm.refl xs
  | case2 xs h half left right merged ihL ihR =>
    refine (mergeCosted_perm le left.val right.val).trans ?_
    refine (ihL.append ihR).trans ?_
    rw [List.take_append_drop]

/-- `(mergeSortCosted le xs).val` has the same length as `xs`. -/
theorem mergeSortCosted_length {α : Type*} (le : α → α → Bool) (xs : List α) :
    (mergeSortCosted le xs).val.length = xs.length :=
  (mergeSortCosted_perm le xs).length_eq

private theorem pairwise_mergeCosted_of_total {α : Type*} (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    {xs ys : List α}
    (hxs : xs.Pairwise (fun a b ↦ le a b = true))
    (hys : ys.Pairwise (fun a b ↦ le a b = true)) :
    (mergeCosted le xs ys).val.Pairwise (fun a b ↦ le a b = true) := by
  fun_induction mergeCosted le xs ys with
  | case1 ys => simpa [Costed.pure] using hys
  | case2 x xs => simpa [Costed.pure] using hxs
  | case3 x xs y ys h r ih =>
    rw [List.pairwise_cons] at hxs ⊢
    refine ⟨fun z hz ↦ ?_, ih hxs.2 hys⟩
    have hmem := (mergeCosted_perm le xs (y :: ys)).mem_iff.mp hz
    rw [List.mem_append, List.mem_cons] at hmem
    rcases hmem with hx | rfl | hy
    · exact hxs.1 z hx
    · exact h
    · rw [List.pairwise_cons] at hys
      exact htrans x y z h (hys.1 z hy)
  | case4 x xs y ys h r ih =>
    have hyx : le y x = true := (htot x y).resolve_left (by simp [h])
    rw [List.pairwise_cons] at hys ⊢
    refine ⟨fun z hz ↦ ?_, ih hxs hys.2⟩
    have hmem := (mergeCosted_perm le (x :: xs) ys).mem_iff.mp hz
    rw [List.mem_append, List.mem_cons] at hmem
    rcases hmem with (rfl | hx) | hy
    · exact hyx
    · rw [List.pairwise_cons] at hxs
      exact htrans y x z hyx (hxs.1 z hx)
    · exact hys.1 z hy

/-- Whenever `le` is a total transitive Boolean preorder, `(mergeSortCosted le xs).val` is sorted
in `Pairwise (fun a b ↦ le a b = true)` order. -/
theorem mergeSortCosted_pairwise {α : Type*} (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (xs : List α) :
    (mergeSortCosted le xs).val.Pairwise (fun a b ↦ le a b = true) := by
  fun_induction mergeSortCosted le xs with
  | case1 xs h =>
    match xs, h with
    | [], _ => exact List.Pairwise.nil
    | [x], _ => exact List.pairwise_singleton _ x
  | case2 xs h half left right merged ihL ihR =>
    exact pairwise_mergeCosted_of_total le htot htrans ihL ihR

private theorem mergeSortCosted_steps_le_pow {α : Type*} (le : α → α → Bool) :
    ∀ (d : ℕ) (xs : List α), xs.length ≤ 2 ^ d →
      (mergeSortCosted le xs).steps ≤ d * xs.length
  | 0, xs, hlen => by
    have h1 : xs.length ≤ 1 := by simpa using hlen
    simp [mergeSortCosted, h1]
  | d + 1, xs, hlen => by
    by_cases h1 : xs.length ≤ 1
    · simp [mergeSortCosted, h1]
    · conv_lhs => rw [mergeSortCosted]; simp only [h1, ↓reduceDIte]
      set half := xs.length / 2
      have htake_len : (xs.take half).length = half := List.length_take_of_le (Nat.div_le_self _ _)
      have hdrop_len : (xs.drop half).length = xs.length - half := List.length_drop
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have htake_pow : (xs.take half).length ≤ 2 ^ d := by
        rw [htake_len]
        omega
      have hdrop_pow : (xs.drop half).length ≤ 2 ^ d := by
        rw [hdrop_len]
        omega
      have ihL := mergeSortCosted_steps_le_pow le d (xs.take half) htake_pow
      have ihR := mergeSortCosted_steps_le_pow le d (xs.drop half) hdrop_pow
      have hm := mergeCosted_steps_le le (mergeSortCosted le (xs.take half)).val
        (mergeSortCosted le (xs.drop half)).val
      rw [mergeSortCosted_length, mergeSortCosted_length] at hm
      have hsum_len : (xs.take half).length + (xs.drop half).length = xs.length := by
        rw [htake_len, hdrop_len]
        omega
      calc (mergeSortCosted le (xs.take half)).steps +
              (mergeSortCosted le (xs.drop half)).steps +
              (mergeCosted le (mergeSortCosted le (xs.take half)).val
                (mergeSortCosted le (xs.drop half)).val).steps
          ≤ d * (xs.take half).length + d * (xs.drop half).length +
              ((xs.take half).length + (xs.drop half).length) := by omega
        _ = (d + 1) * ((xs.take half).length + (xs.drop half).length) := by ring
        _ = (d + 1) * xs.length := by rw [hsum_len]

/-- Worst-case `O(m log m)` step bound for `mergeSortCosted`: sorting `xs` takes at most
`xs.length * (Nat.log 2 xs.length + 1)` comparison steps. -/
theorem mergeSortCosted_steps_le {α : Type*} (le : α → α → Bool) (xs : List α) :
    (mergeSortCosted le xs).steps ≤ xs.length * (Nat.log 2 xs.length + 1) := by
  have h1 := mergeSortCosted_steps_le_pow le (Nat.clog 2 xs.length) xs
    (Nat.le_pow_clog (by norm_num) xs.length)
  have h2 : Nat.clog 2 xs.length ≤ Nat.log 2 xs.length + 1 :=
    nat_clog_le_log_add_one xs.length
  calc (mergeSortCosted le xs).steps
      ≤ Nat.clog 2 xs.length * xs.length := h1
    _ ≤ (Nat.log 2 xs.length + 1) * xs.length := Nat.mul_le_mul_right xs.length h2
    _ = xs.length * (Nat.log 2 xs.length + 1) := mul_comm _ _

end MergeSort

section BraunPriorityHeap

/-- Balanced Braun binary tree used as a max-priority queue with `O(log n)` worst-case insert
and pop-max operations. -/
inductive BraunHeap (α : Type*) where
  | empty : BraunHeap α
  | node (val : α) (left right : BraunHeap α) : BraunHeap α

namespace BraunHeap

/-- Number of elements stored in a Braun heap. -/
@[expose] def size {α : Type*} : BraunHeap α → ℕ
  | .empty => 0
  | .node _ l r => l.size + r.size + 1

/-- In-order list of elements stored in a Braun heap. -/
@[expose] def toList {α : Type*} : BraunHeap α → List α
  | .empty => []
  | .node x l r => x :: (l.toList ++ r.toList)

theorem length_toList {α : Type*} (h : BraunHeap α) : h.toList.length = h.size := by
  induction h with
  | empty => rfl
  | node x l r ihl ihr =>
    simp [toList, size, ihl, ihr]

/-- Braun structural balance invariant: `l.size = r.size` or `l.size = r.size + 1` at every node. -/
@[expose] def IsBraun {α : Type*} : BraunHeap α → Prop
  | .empty => True
  | .node _ l r => l.IsBraun ∧ r.IsBraun ∧ (l.size = r.size ∨ l.size = r.size + 1)

theorem isBraun_empty {α : Type*} : (empty : BraunHeap α).IsBraun := trivial

/-- Heap-order invariant with respect to comparator `ge`: each node dominates all elements in its
left and right subtrees. -/
@[expose] def HeapOrdered {α : Type*} (ge : α → α → Bool) : BraunHeap α → Prop
  | .empty => True
  | .node x l r =>
    l.HeapOrdered ge ∧ r.HeapOrdered ge ∧
      (∀ y ∈ l.toList, ge x y = true) ∧ (∀ y ∈ r.toList, ge x y = true)

theorem heapOrdered_empty {α : Type*} (ge : α → α → Bool) :
    (empty : BraunHeap α).HeapOrdered ge := trivial

/-- Insert `x` into a Braun heap using comparator `ge`, returning the updated heap and exact step
count. -/
@[expose] def insertCosted {α : Type*} (ge : α → α → Bool) (x : α) :
    BraunHeap α → Costed (BraunHeap α)
  | .empty => ⟨.node x .empty .empty, 1⟩
  | .node y l r =>
    if ge x y then
      let r' := insertCosted ge y r
      ⟨.node x r'.val l, r'.steps + 1⟩
    else
      let r' := insertCosted ge x r
      ⟨.node y r'.val l, r'.steps + 1⟩

theorem insertCosted_size {α : Type*} (ge : α → α → Bool) (x : α) (h : BraunHeap α) :
    (insertCosted ge x h).val.size = h.size + 1 := by
  induction h generalizing x with
  | empty => rfl
  | node y l r _ ihr =>
    simp only [insertCosted]
    split_ifs
    · simp only [size, ihr y]
      omega
    · simp only [size, ihr x]
      omega

theorem insertCosted_isBraun {α : Type*} (ge : α → α → Bool) (x : α) {h : BraunHeap α}
    (hb : h.IsBraun) : (insertCosted ge x h).val.IsBraun := by
  induction h generalizing x with
  | empty => simp [insertCosted, IsBraun, size]
  | node y l r _ ihr =>
    rcases hb with ⟨hbl, hbr, hsz⟩
    simp only [insertCosted]
    split_ifs
    · refine ⟨ihr y hbr, hbl, ?_⟩
      rw [insertCosted_size]
      omega
    · refine ⟨ihr x hbr, hbl, ?_⟩
      rw [insertCosted_size]
      omega

theorem insertCosted_perm {α : Type*} (ge : α → α → Bool) (x : α) (h : BraunHeap α) :
    (insertCosted ge x h).val.toList.Perm (x :: h.toList) := by
  induction h generalizing x with
  | empty => simp [insertCosted, toList]
  | node y l r _ ihr =>
    simp only [insertCosted]
    split_ifs
    · simp only [toList]
      refine List.Perm.cons x ?_
      have h1 : ((insertCosted ge y r).val.toList ++ l.toList).Perm
          ((y :: r.toList) ++ l.toList) :=
        (ihr y).append (List.Perm.refl _)
      exact h1.trans (List.perm_append_comm.trans (by simp))
    · simp only [toList]
      have h1 : (y :: ((insertCosted ge x r).val.toList ++ l.toList)).Perm
          (y :: ((x :: r.toList) ++ l.toList)) :=
        List.Perm.cons y ((ihr x).append (List.Perm.refl _))
      refine h1.trans ?_
      have h2 : (y :: (x :: r.toList ++ l.toList)).Perm
          (x :: y :: (l.toList ++ r.toList)) := by
        rw [List.cons_append]
        exact (List.Perm.swap x y _).trans
          (List.Perm.cons x (List.Perm.cons y List.perm_append_comm))
      exact h2

theorem insertCosted_heapOrdered {α : Type*} (ge : α → α → Bool)
    (htot : ∀ a b, ge a b = true ∨ ge b a = true)
    (htrans : ∀ a b c, ge a b = true → ge b c = true → ge a c = true)
    (x : α) {h : BraunHeap α} (ho : h.HeapOrdered ge) :
    (insertCosted ge x h).val.HeapOrdered ge := by
  induction h generalizing x with
  | empty => simp [insertCosted, HeapOrdered, toList]
  | node y l r _ ihr =>
    rcases ho with ⟨hol, hor, hxl, hxr⟩
    simp only [insertCosted]
    split_ifs with hxy
    · refine ⟨ihr y hor, hol, ?_, ?_⟩
      · intro z hz
        have hmem := (insertCosted_perm ge y r).mem_iff.mp hz
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hzr
        · exact hxy
        · exact htrans x y z hxy (hxr z hzr)
      · intro z hz
        exact htrans x y z hxy (hxl z hz)
    · have hyx : ge y x = true := (htot x y).resolve_left (by simp [hxy])
      refine ⟨ihr x hor, hol, ?_, hxl⟩
      intro z hz
      have hmem := (insertCosted_perm ge x r).mem_iff.mp hz
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hzr
      · exact hyx
      · exact hxr z hzr

private theorem insertCosted_steps_le_pow {α : Type*} (ge : α → α → Bool) :
    ∀ (d : ℕ) (x : α) (h : BraunHeap α),
      h.IsBraun → h.size + 1 ≤ 2 ^ d → (insertCosted ge x h).steps ≤ d + 1
  | 0, x, h, _, hsz => by
    cases h with
    | empty => simp [insertCosted]
    | node _ l r => simp [size] at hsz
  | d + 1, x, h, hb, hsz => by
    cases h with
    | empty => simp [insertCosted]
    | node y l r =>
      rcases hb with ⟨_, hbr, hlr⟩
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hr : r.size + 1 ≤ 2 ^ d := by
        simp only [size] at hsz
        rw [hpow] at hsz
        omega
      simp only [insertCosted]
      split_ifs <;> dsimp only
      · have ih := insertCosted_steps_le_pow ge d y r hbr hr
        omega
      · have ih := insertCosted_steps_le_pow ge d x r hbr hr
        omega

/-- Worst-case `O(log n)` step bound for `BraunHeap.insertCosted`. -/
theorem insertCosted_steps_le {α : Type*} (ge : α → α → Bool) (x : α) {h : BraunHeap α}
    (hb : h.IsBraun) :
    (insertCosted ge x h).steps ≤ Nat.log 2 (h.size + 1) + 2 := by
  have h1 := insertCosted_steps_le_pow ge (Nat.clog 2 (h.size + 1)) x h hb
    (Nat.le_pow_clog (by norm_num) (h.size + 1))
  have h2 := nat_clog_le_log_add_one (h.size + 1)
  omega

/-- Extract the leftmost leaf of a Braun heap while preserving the Braun balance invariant. -/
@[expose] def extractLeafCosted {α : Type*} :
    BraunHeap α → Costed (Option (α × BraunHeap α))
  | .empty => ⟨none, 1⟩
  | .node x .empty _ => ⟨some (x, .empty), 1⟩
  | .node x l@(.node _ _ _) r =>
    let res := extractLeafCosted l
    match res.val with
    | none => ⟨some (x, r), res.steps + 1⟩
    | some (z, l') => ⟨some (z, .node x r l'), res.steps + 1⟩

theorem extractLeafCosted_spec {α : Type*} (ge : α → α → Bool) :
    ∀ {h : BraunHeap α}, h.IsBraun → h ≠ .empty →
      ∃ z h', (extractLeafCosted h).val = some (z, h') ∧
        h'.IsBraun ∧ h'.size + 1 = h.size ∧ (z :: h'.toList).Perm h.toList ∧
        (h.HeapOrdered ge → h'.HeapOrdered ge) := by
  intro h hb hne
  induction h with
  | empty => exact absurd rfl hne
  | node x l r ihl _ =>
    rcases hb with ⟨hbl, hbr, hlr⟩
    cases l with
    | empty =>
      simp only [size] at hlr
      have hr0 : r.size = 0 := by omega
      cases r with
      | empty =>
        refine ⟨x, .empty, ?_, trivial, rfl, List.Perm.refl _, fun _ ↦ trivial⟩
        simp [extractLeafCosted]
      | node _ _ _ => simp [size] at hr0
    | node yl ll lr =>
      obtain ⟨z, l', hval, hbl', hsz', hperm', ho'⟩ := ihl hbl (by simp)
      refine ⟨z, .node x r l', ?_, ?_, ?_, ?_, ?_⟩
      · simp [extractLeafCosted, hval]
      · refine ⟨hbr, hbl', ?_⟩
        omega
      · simp only [size] at hsz' ⊢
        omega
      · simp only [toList]
        refine (List.Perm.swap x z _).trans ?_
        refine List.Perm.cons x ?_
        refine (List.Perm.cons z List.perm_append_comm).trans ?_
        rw [← List.cons_append]
        exact hperm'.append (List.Perm.refl _)
      · intro ho
        rcases ho with ⟨hol, hor, hxl, hxr⟩
        refine ⟨hor, ho' hol, hxr, fun y hy ↦ ?_⟩
        exact hxl y (hperm'.mem_iff.mp (List.mem_cons_of_mem z hy))

private theorem extractLeafCosted_steps_le_pow {α : Type*} :
    ∀ (d : ℕ) (h : BraunHeap α),
      h.IsBraun → h.size + 1 ≤ 2 ^ d → (extractLeafCosted h).steps ≤ d + 1
  | 0, h, _, hsz => by
    cases h with
    | empty => simp [extractLeafCosted]
    | node _ l r => simp [size] at hsz
  | d + 1, h, hb, hsz => by
    cases h with
    | empty => simp [extractLeafCosted]
    | node x l r =>
      rcases hb with ⟨hbl, _, hlr⟩
      cases l with
      | empty => simp [extractLeafCosted]
      | node yl ll lr =>
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        have hl : (node yl ll lr).size + 1 ≤ 2 ^ d := by
          simp only [size] at hsz hlr ⊢
          rw [hpow] at hsz
          omega
        have ih := extractLeafCosted_steps_le_pow d (node yl ll lr) hbl hl
        simp only [extractLeafCosted]
        split <;> dsimp only <;> omega

theorem extractLeafCosted_steps_le {α : Type*} {h : BraunHeap α} (hb : h.IsBraun) :
    (extractLeafCosted h).steps ≤ Nat.log 2 (h.size + 1) + 2 := by
  have h1 := extractLeafCosted_steps_le_pow (Nat.clog 2 (h.size + 1)) h hb
    (Nat.le_pow_clog (by norm_num) (h.size + 1))
  have h2 := nat_clog_le_log_add_one (h.size + 1)
  omega

/-- Sift `x` down from the root across balanced children `l` and `r`, restoring `HeapOrdered`. -/
@[expose] def siftDownCosted {α : Type*} (ge : α → α → Bool) (x : α)
    (l r : BraunHeap α) : Costed (BraunHeap α) :=
  match l, r with
  | .empty, _ => ⟨.node x l r, 1⟩
  | .node yl ll lr, .empty =>
    if ge x yl then ⟨.node x l r, 1⟩
    else
      let l' := siftDownCosted ge x ll lr
      ⟨.node yl l'.val .empty, l'.steps + 1⟩
  | .node yl ll lr, .node yr rl rr =>
    if ge yl yr then
      if ge x yl then ⟨.node x l r, 2⟩
      else
        let l' := siftDownCosted ge x ll lr
        ⟨.node yl l'.val r, l'.steps + 2⟩
    else
      if ge x yr then ⟨.node x l r, 2⟩
      else
        let r' := siftDownCosted ge x rl rr
        ⟨.node yr l r'.val, r'.steps + 2⟩
termination_by l.size + r.size
decreasing_by
  all_goals
    simp only [size]
    omega

theorem siftDownCosted_size {α : Type*} (ge : α → α → Bool) (x : α) (l r : BraunHeap α) :
    (siftDownCosted ge x l r).val.size = l.size + r.size + 1 := by
  fun_induction siftDownCosted ge x l r with
  | case1 => rfl
  | case2 yl ll lr hxy => simp [size]
  | case3 yl ll lr hxy l' ih =>
    simp only [size] at ih ⊢
    rw [show l' = siftDownCosted ge x ll lr from rfl, ih]
  | case4 yl ll lr yr rl rr hy hxy => simp [size]
  | case5 yl ll lr yr rl rr hy hxy l' ih =>
    simp only [size] at ih ⊢
    rw [show l' = siftDownCosted ge x ll lr from rfl, ih]
  | case6 yl ll lr yr rl rr hy hxy => simp [size]
  | case7 yl ll lr yr rl rr hy hxy r' ih =>
    simp only [size] at ih ⊢
    rw [show r' = siftDownCosted ge x rl rr from rfl, ih]

theorem siftDownCosted_isBraun {α : Type*} (ge : α → α → Bool) (x : α) {l r : BraunHeap α}
    (hb : (BraunHeap.node x l r).IsBraun) : (siftDownCosted ge x l r).val.IsBraun := by
  fun_induction siftDownCosted ge x l r with
  | case1 => exact hb
  | case2 yl ll lr hxy => exact hb
  | case3 yl ll lr hxy l' ih =>
    rcases hb with ⟨⟨hbll, hblr, hlsz⟩, hbr, hsz⟩
    refine ⟨ih ⟨hbll, hblr, hlsz⟩, trivial, ?_⟩
    rw [siftDownCosted_size]
    exact hsz
  | case4 yl ll lr yr rl rr hy hxy => exact hb
  | case5 yl ll lr yr rl rr hy hxy l' ih =>
    rcases hb with ⟨⟨hbll, hblr, hlsz⟩, hbr, hsz⟩
    refine ⟨ih ⟨hbll, hblr, hlsz⟩, hbr, ?_⟩
    rw [siftDownCosted_size]
    exact hsz
  | case6 yl ll lr yr rl rr hy hxy => exact hb
  | case7 yl ll lr yr rl rr hy hxy r' ih =>
    rcases hb with ⟨hbl, ⟨hbrl, hbrr, hrsz⟩, hsz⟩
    refine ⟨hbl, ih ⟨hbrl, hbrr, hrsz⟩, ?_⟩
    rw [siftDownCosted_size]
    exact hsz

theorem siftDownCosted_perm {α : Type*} (ge : α → α → Bool) (x : α) (l r : BraunHeap α) :
    (siftDownCosted ge x l r).val.toList.Perm (x :: (l.toList ++ r.toList)) := by
  fun_induction siftDownCosted ge x l r with
  | case1 => exact List.Perm.refl _
  | case2 yl ll lr hxy => exact List.Perm.refl _
  | case3 yl ll lr hxy l' ih =>
    simp only [toList, List.append_nil]
    refine (List.Perm.cons yl ih).trans ?_
    exact List.Perm.swap x yl _
  | case4 yl ll lr yr rl rr hy hxy => exact List.Perm.refl _
  | case5 yl ll lr yr rl rr hy hxy l' ih =>
    simp only [toList]
    refine (List.Perm.cons yl (ih.append (List.Perm.refl _))).trans ?_
    rw [List.cons_append, List.cons_append, List.append_assoc]
    exact List.Perm.swap x yl _
  | case6 yl ll lr yr rl rr hy hxy => exact List.Perm.refl _
  | case7 yl ll lr yr rl rr hy hxy r' ih =>
    simp only [toList]
    have h1 :
        (yr :: ((yl :: (ll.toList ++ lr.toList)) ++ (siftDownCosted ge x rl rr).val.toList)).Perm
          (yr :: ((yl :: (ll.toList ++ lr.toList)) ++ (x :: (rl.toList ++ rr.toList)))) :=
      List.Perm.cons yr (List.Perm.append_left _ ih)
    refine h1.trans ?_
    have h2 : (yr :: ((yl :: (ll.toList ++ lr.toList)) ++ (x :: (rl.toList ++ rr.toList)))).Perm
        (x :: ((yl :: (ll.toList ++ lr.toList)) ++ (yr :: (rl.toList ++ rr.toList)))) := by
      have hA : (yr :: ((yl :: (ll.toList ++ lr.toList)) ++ (x :: (rl.toList ++ rr.toList)))).Perm
          (((yl :: (ll.toList ++ lr.toList)) ++ (yr :: (x :: (rl.toList ++ rr.toList))))) :=
        List.perm_middle.symm
      have hB : ((yl :: (ll.toList ++ lr.toList)) ++ (yr :: (x :: (rl.toList ++ rr.toList)))).Perm
          ((yl :: (ll.toList ++ lr.toList)) ++ (x :: (yr :: (rl.toList ++ rr.toList)))) :=
        List.Perm.append_left _ (List.Perm.swap x yr _)
      exact hA.trans (hB.trans List.perm_middle)
    exact h2

private theorem eq_empty_of_isBraun_left_empty {α : Type*} {x : α} {r : BraunHeap α}
    (hb : (BraunHeap.node x .empty r).IsBraun) : r = .empty := by
  rcases hb with ⟨_, _, hsz⟩
  cases r with
  | empty => rfl
  | node _ _ _ => simp [size] at hsz

theorem siftDownCosted_heapOrdered {α : Type*} (ge : α → α → Bool)
    (htot : ∀ a b, ge a b = true ∨ ge b a = true)
    (htrans : ∀ a b c, ge a b = true → ge b c = true → ge a c = true)
    (x : α) (l r : BraunHeap α) (hb : (BraunHeap.node x l r).IsBraun)
    (hol : l.HeapOrdered ge) (hor : r.HeapOrdered ge) :
    (siftDownCosted ge x l r).val.HeapOrdered ge := by
  fun_induction siftDownCosted ge x l r with
  | case1 =>
    rw [eq_empty_of_isBraun_left_empty hb]
    exact ⟨trivial, trivial, by simp [toList], by simp [toList]⟩
  | case2 yl ll lr hxy =>
    rcases hol with ⟨holl, holr, hyll, hylr⟩
    refine ⟨⟨holl, holr, hyll, hylr⟩, trivial, ?_, by simp [toList]⟩
    intro z hz
    simp only [toList, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | hz | hz
    · exact hxy
    · exact htrans x yl z hxy (hyll z hz)
    · exact htrans x yl z hxy (hylr z hz)
  | case3 yl ll lr hxy l' ih =>
    rcases hb with ⟨⟨hbll, hblr, hlsz⟩, _, _⟩
    rcases hol with ⟨holl, holr, hyll, hylr⟩
    have hylx : ge yl x = true := (htot x yl).resolve_left (by simp [hxy])
    refine ⟨ih ⟨hbll, hblr, hlsz⟩ holl holr, trivial, ?_, by simp [toList]⟩
    intro z hz
    have hmem := (siftDownCosted_perm ge x ll lr).mem_iff.mp hz
    rw [List.mem_cons, List.mem_append] at hmem
    rcases hmem with rfl | hz | hz
    · exact hylx
    · exact hyll z hz
    · exact hylr z hz
  | case4 yl ll lr yr rl rr hy hxy =>
    rcases hol with ⟨holl, holr, hyll, hylr⟩
    rcases hor with ⟨horl, horr, hyrl, hyrr⟩
    have hxr : ge x yr = true := htrans x yl yr hxy hy
    refine ⟨⟨holl, holr, hyll, hylr⟩, ⟨horl, horr, hyrl, hyrr⟩, ?_, ?_⟩
    · intro z hz
      simp only [toList, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz | hz
      · exact hxy
      · exact htrans x yl z hxy (hyll z hz)
      · exact htrans x yl z hxy (hylr z hz)
    · intro z hz
      simp only [toList, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz | hz
      · exact hxr
      · exact htrans x yr z hxr (hyrl z hz)
      · exact htrans x yr z hxr (hyrr z hz)
  | case5 yl ll lr yr rl rr hy hxy l' ih =>
    rcases hb with ⟨⟨hbll, hblr, hlsz⟩, _, _⟩
    rcases hol with ⟨holl, holr, hyll, hylr⟩
    rcases hor with ⟨horl, horr, hyrl, hyrr⟩
    have hylx : ge yl x = true := (htot x yl).resolve_left (by simp [hxy])
    refine ⟨ih ⟨hbll, hblr, hlsz⟩ holl holr, ⟨horl, horr, hyrl, hyrr⟩, ?_, ?_⟩
    · intro z hz
      have hmem := (siftDownCosted_perm ge x ll lr).mem_iff.mp hz
      rw [List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | hz | hz
      · exact hylx
      · exact hyll z hz
      · exact hylr z hz
    · intro z hz
      simp only [toList, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz | hz
      · exact hy
      · exact htrans yl yr z hy (hyrl z hz)
      · exact htrans yl yr z hy (hyrr z hz)
  | case6 yl ll lr yr rl rr hy hxy =>
    rcases hol with ⟨holl, holr, hyll, hylr⟩
    rcases hor with ⟨horl, horr, hyrl, hyrr⟩
    have hyrl' : ge yr yl = true := (htot yl yr).resolve_left (by simp [hy])
    have hxl : ge x yl = true := htrans x yr yl hxy hyrl'
    refine ⟨⟨holl, holr, hyll, hylr⟩, ⟨horl, horr, hyrl, hyrr⟩, ?_, ?_⟩
    · intro z hz
      simp only [toList, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz | hz
      · exact hxl
      · exact htrans x yl z hxl (hyll z hz)
      · exact htrans x yl z hxl (hylr z hz)
    · intro z hz
      simp only [toList, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz | hz
      · exact hxy
      · exact htrans x yr z hxy (hyrl z hz)
      · exact htrans x yr z hxy (hyrr z hz)
  | case7 yl ll lr yr rl rr hy hxy r' ih =>
    rcases hb with ⟨_, ⟨hbrl, hbrr, hrsz⟩, _⟩
    rcases hol with ⟨holl, holr, hyll, hylr⟩
    rcases hor with ⟨horl, horr, hyrl, hyrr⟩
    have hyrl' : ge yr yl = true := (htot yl yr).resolve_left (by simp [hy])
    have hyrx : ge yr x = true := (htot x yr).resolve_left (by simp [hxy])
    refine ⟨⟨holl, holr, hyll, hylr⟩, ih ⟨hbrl, hbrr, hrsz⟩ horl horr, ?_, ?_⟩
    · intro z hz
      simp only [toList, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz | hz
      · exact hyrl'
      · exact htrans yr yl z hyrl' (hyll z hz)
      · exact htrans yr yl z hyrl' (hylr z hz)
    · intro z hz
      have hmem := (siftDownCosted_perm ge x rl rr).mem_iff.mp hz
      rw [List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | hz | hz
      · exact hyrx
      · exact hyrl z hz
      · exact hyrr z hz

private theorem siftDownCosted_steps_le_pow {α : Type*} (ge : α → α → Bool) :
    ∀ (d : ℕ) (x : α) (l r : BraunHeap α),
      (BraunHeap.node x l r).IsBraun → l.size + r.size + 2 ≤ 2 ^ d →
        (siftDownCosted ge x l r).steps ≤ 2 * d + 1
  | 0, x, l, r, _, hsz => by omega
  | d + 1, x, l, r, hb, hsz => by
    rcases hb with ⟨hbl, hbr, hlr⟩
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [hpow] at hsz
    cases l with
    | empty =>
      simp only [siftDownCosted]
      omega
    | node yl ll lr =>
      cases r with
      | empty =>
        simp only [siftDownCosted]
        split_ifs <;> dsimp only
        · omega
        · have hl : ll.size + lr.size + 2 ≤ 2 ^ d := by
            simp only [size] at hsz hlr ⊢
            omega
          have ih := siftDownCosted_steps_le_pow ge d x ll lr hbl hl
          omega
      | node yr rl rr =>
        simp only [siftDownCosted]
        split_ifs <;> dsimp only
        · omega
        · have hl : ll.size + lr.size + 2 ≤ 2 ^ d := by
            simp only [size] at hsz hlr ⊢
            omega
          have ih := siftDownCosted_steps_le_pow ge d x ll lr hbl hl
          omega
        · omega
        · have hr : rl.size + rr.size + 2 ≤ 2 ^ d := by
            simp only [size] at hsz hlr ⊢
            omega
          have ih := siftDownCosted_steps_le_pow ge d x rl rr hbr hr
          omega

theorem siftDownCosted_steps_le {α : Type*} (ge : α → α → Bool) (x : α) {l r : BraunHeap α}
    (hb : (BraunHeap.node x l r).IsBraun) :
    (siftDownCosted ge x l r).steps ≤ 2 * Nat.log 2 (l.size + r.size + 2) + 3 := by
  have h1 := siftDownCosted_steps_le_pow ge (Nat.clog 2 (l.size + r.size + 2)) x l r hb
    (Nat.le_pow_clog (by norm_num) (l.size + r.size + 2))
  have h2 := nat_clog_le_log_add_one (l.size + r.size + 2)
  omega

/-- Extract the maximum-priority root element from a Braun heap in `O(log n)` steps. -/
@[expose] def popMaxCosted {α : Type*} (ge : α → α → Bool) :
    BraunHeap α → Costed (Option (α × BraunHeap α))
  | .empty => ⟨none, 1⟩
  | .node top .empty _ => ⟨some (top, .empty), 1⟩
  | .node top l@(.node _ _ _) r =>
    let ext := extractLeafCosted l
    match ext.val with
    | none => ⟨some (top, r), ext.steps + 1⟩
    | some (z, l') =>
      let res := siftDownCosted ge z r l'
      ⟨some (top, res.val), ext.steps + res.steps + 1⟩

theorem popMaxCosted_spec {α : Type*} (ge : α → α → Bool)
    (htot : ∀ a b, ge a b = true ∨ ge b a = true)
    (htrans : ∀ a b c, ge a b = true → ge b c = true → ge a c = true)
    (hrefl : ∀ a, ge a a = true) :
    ∀ {h : BraunHeap α}, h.IsBraun → h ≠ .empty →
      ∃ top h', (popMaxCosted ge h).val = some (top, h') ∧
        h'.IsBraun ∧ h'.size + 1 = h.size ∧ (top :: h'.toList).Perm h.toList ∧
        (h.HeapOrdered ge → h'.HeapOrdered ge ∧ ∀ y ∈ h.toList, ge top y = true) := by
  intro h hb hne
  cases h with
  | empty => exact absurd rfl hne
  | node top l r =>
    rcases hb with ⟨hbl, hbr, hlr⟩
    cases l with
    | empty =>
      simp only [size] at hlr
      have hr0 : r.size = 0 := by omega
      cases r with
      | empty =>
        refine ⟨top, .empty, ?_, trivial, rfl, List.Perm.refl _, fun _ ↦ ⟨trivial, ?_⟩⟩
        · simp [popMaxCosted]
        · intro y hy
          simp only [toList, List.append_nil, List.mem_singleton] at hy
          rw [hy]
          exact hrefl top
      | node _ _ _ => simp [size] at hr0
    | node yl ll lr =>
      obtain ⟨z, l', hext, hbl', hsz', hperm', ho'⟩ :=
        extractLeafCosted_spec ge hbl (by simp)
      have hbNew : (BraunHeap.node z r l').IsBraun := ⟨hbr, hbl', by omega⟩
      refine ⟨top, (siftDownCosted ge z r l').val, ?_, ?_, ?_, ?_, ?_⟩
      · simp [popMaxCosted, hext]
      · exact siftDownCosted_isBraun ge z hbNew
      · rw [siftDownCosted_size]
        simp only [size] at hsz' ⊢
        omega
      · simp only [toList]
        refine List.Perm.cons top ?_
        refine (siftDownCosted_perm ge z r l').trans ?_
        have h1 : (z :: (r.toList ++ l'.toList)).Perm (z :: (l'.toList ++ r.toList)) :=
          List.Perm.cons z List.perm_append_comm
        refine h1.trans ?_
        rw [← List.cons_append]
        exact hperm'.append (List.Perm.refl _)
      · intro ho
        rcases ho with ⟨hol, hor, htl, htr⟩
        refine ⟨siftDownCosted_heapOrdered ge htot htrans z r l' hbNew hor (ho' hol), ?_⟩
        intro y hy
        rw [toList, List.mem_cons, List.mem_append] at hy
        rcases hy with rfl | hy | hy
        · exact hrefl y
        · exact htl y hy
        · exact htr y hy

theorem popMaxCosted_steps_le {α : Type*} (ge : α → α → Bool) {h : BraunHeap α}
    (hb : h.IsBraun) :
    (popMaxCosted ge h).steps ≤ 3 * Nat.log 2 (h.size + 1) + 6 := by
  cases h with
  | empty => simp [popMaxCosted]
  | node top l r =>
    rcases hb with ⟨hbl, hbr, hlr⟩
    cases l with
    | empty => simp [popMaxCosted]
    | node yl ll lr =>
      simp only [popMaxCosted]
      have hext_step := extractLeafCosted_steps_le (h := node yl ll lr) hbl
      have hl_sz : (node yl ll lr).size + 1 ≤ (node top (node yl ll lr) r).size + 1 := by
        simp only [size]
        omega
      have hl_log : Nat.log 2 ((node yl ll lr).size + 1) ≤
          Nat.log 2 ((node top (node yl ll lr) r).size + 1) :=
        Nat.log_mono_right hl_sz
      cases hval : (extractLeafCosted (node yl ll lr)).val with
      | none =>
        dsimp only
        omega
      | some p =>
        obtain ⟨z, l', hext_eq, hbl', hsz', _, _⟩ := extractLeafCosted_spec (fun _ _ ↦ true) hbl
          (by simp)
        obtain rfl : p = (z, l') := Option.some.inj (hval.symm.trans hext_eq)
        have hbNew : (BraunHeap.node z r l').IsBraun := ⟨hbr, hbl', by omega⟩
        have hsift := siftDownCosted_steps_le ge z hbNew
        have hsift_sz : r.size + l'.size + 2 ≤ (node top (node yl ll lr) r).size + 1 := by
          simp only [size] at hsz' ⊢
          omega
        have hsift_log : Nat.log 2 (r.size + l'.size + 2) ≤
            Nat.log 2 ((node top (node yl ll lr) r).size + 1) :=
          Nat.log_mono_right hsift_sz
        dsimp only
        omega

/-- Pop up to `k` maximum-priority elements from a Braun heap, returning the extracted list in
priority order along with total primitive steps. -/
@[expose] def popKCosted {α : Type*} (ge : α → α → Bool) :
    ℕ → BraunHeap α → Costed (List α)
  | 0, _ => ⟨[], 0⟩
  | k + 1, h =>
    let res := popMaxCosted ge h
    match res.val with
    | none => ⟨[], res.steps⟩
    | some (x, h') =>
      let rest := popKCosted ge k h'
      ⟨x :: rest.val, res.steps + rest.steps⟩

theorem popKCosted_length_le {α : Type*} (ge : α → α → Bool) (k : ℕ) (h : BraunHeap α) :
    (popKCosted ge k h).val.length ≤ k := by
  induction k generalizing h with
  | zero => simp [popKCosted]
  | succ k ih =>
    simp only [popKCosted]
    cases (popMaxCosted ge h).val with
    | none => simp
    | some p =>
      simp only [List.length_cons]
      exact Nat.succ_le_succ (ih p.2)

theorem popKCosted_steps_le {α : Type*} (ge : α → α → Bool)
    (htot : ∀ a b, ge a b = true ∨ ge b a = true)
    (htrans : ∀ a b c, ge a b = true → ge b c = true → ge a c = true)
    (hrefl : ∀ a, ge a a = true) :
    ∀ (k : ℕ) (h : BraunHeap α), h.IsBraun →
      (popKCosted ge k h).steps ≤ k * (3 * Nat.log 2 (h.size + 1) + 6)
  | 0, h, _ => by simp [popKCosted]
  | k + 1, h, hb => by
    simp only [popKCosted]
    have hp := popMaxCosted_steps_le ge hb
    cases hval : (popMaxCosted ge h).val with
    | none =>
      dsimp only
      have : 1 * (3 * Nat.log 2 (h.size + 1) + 6) ≤ (k + 1) * (3 * Nat.log 2 (h.size + 1) + 6) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    | some p =>
      by_cases hempty : h = .empty
      · subst hempty; simp [popMaxCosted] at hval
      · obtain ⟨top, h', heq, hb', hsz', _, _⟩ :=
          popMaxCosted_spec ge htot htrans hrefl hb hempty
        obtain rfl : p = (top, h') := Option.some.inj (hval.symm.trans heq)
        have ih := popKCosted_steps_le ge htot htrans hrefl k h' hb'
        have hlog : Nat.log 2 (h'.size + 1) ≤ Nat.log 2 (h.size + 1) :=
          Nat.log_mono_right (by omega)
        have hstep_ih : (popKCosted ge k h').steps ≤ k * (3 * Nat.log 2 (h.size + 1) + 6) :=
          ih.trans (Nat.mul_le_mul_left k (by omega))
        dsimp only
        calc (popMaxCosted ge h).steps + (popKCosted ge k h').steps
            ≤ (3 * Nat.log 2 (h.size + 1) + 6) + k * (3 * Nat.log 2 (h.size + 1) + 6) :=
              Nat.add_le_add hp hstep_ih
          _ = (k + 1) * (3 * Nat.log 2 (h.size + 1) + 6) := by ring

end BraunHeap

end BraunPriorityHeap

end Papers.arxiv_2309_01632
