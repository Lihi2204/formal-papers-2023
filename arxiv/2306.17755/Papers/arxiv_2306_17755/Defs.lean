module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski,
   Agnieszka Tatarczuk, "An Improved Deterministic Algorithm for the Online Min-Sum Set Cover
   Problem", arXiv:2306.17755, https://arxiv.org/abs/2306.17755. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.ListUpdate.MoveToFront
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Online Min-Sum Set Cover: Model, Cost Functions, and Benchmarks

This module formalizes the online Min-Sum Set Cover (MSSC) model and benchmark scenarios from
Section 1.1–1.2 and Section 5 of Basiak, Bienkowski, and Tatarczuk,
*An Improved Deterministic Algorithm for the Online Min-Sum Set Cover Problem* (`arXiv:2306.17755`).

Configurations are list arrangements (`Cslib.DataStructure.ListUpdate.IsArrangement`) over a finite
universe `α`. A request is a nonempty subset `R ⊆ α` of cardinality at most `r` (`MSSCRequest`).
On request `R` from arrangement `l` to arrangement `l'`, an algorithm pays:

* **Access cost**: `accessCostStep l R = min_{z ∈ R} pos l z`, where `pos l z = l.idxOf z + 1`
  is the 1-based list position of `z`.
* **Reordering cost**: `Cslib.DataStructure.ListUpdate.inversions l l'`, the number of inversions
  (minimum number of adjacent swaps) transforming `l` into `l'`.

We package the dynamic scenario directly as a `Cslib.DataStructure.Online.Problem` (`msscProblem`),
and also define the static benchmark (`staticCost`, `IsStaticCompetitive`), the learning scenario
(`learningCost`, `IsLearningCompetitive`), and the class of MTF-based offline schedules
(`IsMTFBasedSchedule`, Section 5).

## Main definitions

* `Papers.arxiv_2306_17755.MSSCRequest`: nonempty subset of `α` of cardinality at most `r`.
* `Papers.arxiv_2306_17755.pos`: 1-based list position `π(z) = l.idxOf z + 1`.
* `Papers.arxiv_2306_17755.accessCostStep`, `Papers.arxiv_2306_17755.firstElem`: minimum
  1-based position of an element of `R` and the unique element of `R` attaining it.
* `Papers.arxiv_2306_17755.msscStepCost`, `Papers.arxiv_2306_17755.msscProblem`: the dynamic
  online MSSC problem as a `Cslib.DataStructure.Online.Problem`.
* `Papers.arxiv_2306_17755.staticCost`, `Papers.arxiv_2306_17755.IsStaticCompetitive`:
  static fixed-permutation benchmark and competitiveness.
* `Papers.arxiv_2306_17755.learningCost`, `Papers.arxiv_2306_17755.IsLearningCompetitive`:
  learning scenario (access cost only).
* `Papers.arxiv_2306_17755.IsMTFBasedStep`, `Papers.arxiv_2306_17755.IsMTFBasedSchedule`:
  MTF-based offline schedules (`MTFB`).
-/

public section

namespace Papers.arxiv_2306_17755

open Cslib.DataStructure.Online Cslib.DataStructure.ListUpdate

/-! ### Requests -/

/-- A request in the online MSSC problem with cardinality bound `r`: a nonempty finite subset of
the universe `α` of size at most `r`. -/
@[ext]
structure MSSCRequest (α : Type) (r : ℕ) where
  /-- The requested set of elements. -/
  items : Finset α
  /-- Every request contains at least one element. -/
  nonempty : items.Nonempty
  /-- The requested set has cardinality at most `r`. -/
  card_le : items.card ≤ r

/-- Every `MSSCRequest α r` forces `1 ≤ r`. -/
theorem MSSCRequest.one_le_bound {α : Type} {r : ℕ} (R : MSSCRequest α r) : 1 ≤ r := by
  have hpos : 0 < R.items.card := Finset.card_pos.2 R.nonempty
  have hle : R.items.card ≤ r := R.card_le
  omega

/-! ### 1-based positions in an arrangement -/

section Positions

variable {α : Type} [DecidableEq α]

/-- The 1-based position `π(z)` of element `z` in list `l`. -/
@[expose]
def pos (l : List α) (z : α) : ℕ :=
  l.idxOf z + 1

/-- 1-based position equals 0-based index plus `1`. -/
theorem pos_eq_idxOf_add_one (l : List α) (z : α) : pos l z = l.idxOf z + 1 := rfl

/-- Strict order on 1-based positions agrees with strict order on 0-based indices. -/
theorem pos_lt_iff_idxOf_lt {l : List α} {x y : α} :
    pos l x < pos l y ↔ l.idxOf x < l.idxOf y :=
  Nat.succ_lt_succ_iff

/-- Every element has 1-based position at least `1`. -/
theorem pos_ge_one (l : List α) (z : α) : 1 ≤ pos l z :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Every element has strictly positive 1-based position. -/
theorem pos_pos (l : List α) (z : α) : 0 < pos l z :=
  Nat.succ_pos _

/-- In an arrangement of `α`, every element's 1-based position is at most `Fintype.card α`. -/
theorem pos_le_card [Fintype α] {l : List α} (hl : IsArrangement l) (z : α) :
    pos l z ≤ Fintype.card α := by
  have hlt : l.idxOf z < l.length := List.idxOf_lt_length_iff.2 (hl.2 z)
  rw [hl.length_eq] at hlt
  exact hlt

/-- 1-based positions in an arrangement are injective. -/
theorem pos_inj {l : List α} (hl : IsArrangement l) {x y : α} :
    pos l x = pos l y ↔ x = y := by
  simp only [pos, Nat.add_right_cancel_iff, hl.idxOf_inj]

/-- After `moveToFront z l`, element `z` sits at position `1`. -/
@[simp]
theorem pos_moveToFront_self (l : List α) (z : α) : pos (moveToFront z l) z = 1 := by
  simp only [pos, idxOf_moveToFront_self]

/-- Helper: `idxOf` of an element `w ≠ z` after erasing `z` from a duplicate-free list. -/
private theorem idxOf_erase_of_lt {l : List α} (hnd : l.Nodup) {w z : α}
    (hw : w ∈ l) (hlt : l.idxOf w < l.idxOf z) :
    (l.erase z).idxOf w = l.idxOf w := by
  induction l with
  | nil => exact absurd hw List.not_mem_nil
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.1 hnd
    by_cases haz : a = z
    · subst haz
      rw [List.idxOf_cons_self] at hlt
      omega
    · rw [List.erase_cons_tail (by simpa using haz)]
      by_cases haw : a = w
      · subst haw
        simp only [List.idxOf_cons_self]
      · have hwt : w ∈ t := (List.mem_cons.1 hw).resolve_left (Ne.symm haw)
        rw [List.idxOf_cons_ne _ haw, List.idxOf_cons_ne _ haw]
        rw [List.idxOf_cons_ne _ haw, List.idxOf_cons_ne _ haz] at hlt
        rw [ih ht hwt (by omega)]

/-- Helper: `idxOf` of an element `w` appearing after `z` in a duplicate-free list decreases by `1`
when `z` is erased. -/
private theorem idxOf_erase_of_gt {l : List α} (hnd : l.Nodup) {w z : α}
    (hw : w ∈ l) (hz : z ∈ l) (hgt : l.idxOf z < l.idxOf w) :
    (l.erase z).idxOf w + 1 = l.idxOf w := by
  induction l with
  | nil => exact absurd hw List.not_mem_nil
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.1 hnd
    by_cases haz : a = z
    · subst haz
      have haw : a ≠ w := by
        intro h
        subst h
        omega
      rw [List.erase_cons_head, List.idxOf_cons_ne _ haw]
    · have hzt : z ∈ t := (List.mem_cons.1 hz).resolve_left (Ne.symm haz)
      have haw : a ≠ w := by
        intro h
        subst h
        rw [List.idxOf_cons_self] at hgt
        omega
      have hwt : w ∈ t := (List.mem_cons.1 hw).resolve_left (Ne.symm haw)
      rw [List.erase_cons_tail (by simpa using haz), List.idxOf_cons_ne _ haw,
        List.idxOf_cons_ne _ haw]
      rw [List.idxOf_cons_ne _ haz, List.idxOf_cons_ne _ haw] at hgt
      have := ih ht hwt hzt (by omega)
      omega

/-- Elements strictly before `z` in an arrangement have their position incremented by `1` when
`moveToFront z l` is executed. -/
theorem pos_moveToFront_of_lt {l : List α} (hl : IsArrangement l) {w z : α}
    (hlt : pos l w < pos l z) : pos (moveToFront z l) w = pos l w + 1 := by
  have hwz : w ≠ z := by
    intro h
    subst h
    omega
  have hidx : l.idxOf w < l.idxOf z := by
    simp only [pos] at hlt
    omega
  simp only [pos, idxOf_moveToFront_of_ne hwz, idxOf_erase_of_lt hl.1 (hl.2 w) hidx]

/-- Elements strictly after `z` in an arrangement keep their exact position when
`moveToFront z l` is executed. -/
theorem pos_moveToFront_of_gt {l : List α} (hl : IsArrangement l) {w z : α}
    (hgt : pos l z < pos l w) : pos (moveToFront z l) w = pos l w := by
  have hwz : w ≠ z := by
    intro h
    subst h
    omega
  have hidx : l.idxOf z < l.idxOf w := by
    simp only [pos] at hgt
    omega
  have her := idxOf_erase_of_gt hl.1 (hl.2 w) (hl.2 z) hidx
  simp only [pos, idxOf_moveToFront_of_ne hwz]
  omega

/-- Every element `w ≠ z` has non-decreasing position under `moveToFront z l`. -/
theorem pos_le_pos_moveToFront {l : List α} (hl : IsArrangement l) {w z : α} (hwz : w ≠ z) :
    pos l w ≤ pos (moveToFront z l) w := by
  rcases lt_trichotomy (pos l w) (pos l z) with hlt | heq | hgt
  · rw [pos_moveToFront_of_lt hl hlt]
    omega
  · exact absurd ((pos_inj hl).1 heq) hwz
  · rw [pos_moveToFront_of_gt hl hgt]

/-- At most `k` elements of an arrangement have 1-based position at most `k`. -/
theorem card_filter_pos_le [Fintype α] {l : List α} (hl : IsArrangement l) (k : ℕ) :
    (Finset.univ.filter fun w => pos l w ≤ k).card ≤ k := by
  have hsub : (Finset.univ.filter fun w => pos l w ≤ k) ⊆ (l.take k).toFinset := by
    intro w hw
    have hle : pos l w ≤ k := (Finset.mem_filter.1 hw).2
    simp only [pos] at hle
    rw [List.mem_toFinset]
    exact (List.mem_take_iff_idxOf_lt (hl.2 w)).2 (by omega)
  calc
    (Finset.univ.filter fun w => pos l w ≤ k).card
      ≤ (l.take k).toFinset.card := Finset.card_le_card hsub
    _ ≤ (l.take k).length := List.toFinset_card_le _
    _ ≤ k := List.length_take_le k l

/-- Sum of 1-based positions over all elements of an arrangement equals `n * (n + 1) / 2`
(stated cleanly as `2 * ∑ z, pos l z = n * (n + 1)`). -/
theorem two_mul_sum_pos [Fintype α] {l : List α} (hl : IsArrangement l) :
    2 * ∑ z : α, pos l z = Fintype.card α * (Fintype.card α + 1) := by
  have hbij : ∑ z : α, pos l z = ∑ i ∈ Finset.range (Fintype.card α), (i + 1) := by
    refine Finset.sum_nbij (fun z => l.idxOf z) ?_ ?_ ?_ ?_
    · intro z _
      rw [Finset.mem_range, ← hl.length_eq]
      exact List.idxOf_lt_length_iff.2 (hl.2 z)
    · intro x _ y _ hxy
      exact hl.idxOf_inj.1 hxy
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_range, ← hl.length_eq] at hi
      refine ⟨l[i], Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
      exact List.Nodup.idxOf_getElem hl.1 i hi
    · intro z _
      rfl
  rw [hbij]
  have hsum : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      ring
  exact hsum (Fintype.card α)

/-- In an arrangement, `moveToFront z l = l` when `pos l z = 1`. -/
theorem moveToFront_eq_self_of_pos_eq_one {l : List α} (hl : IsArrangement l) {z : α}
    (hz : pos l z = 1) : moveToFront z l = l := by
  cases l with
  | nil => exact absurd (hl.2 z) List.not_mem_nil
  | cons a t =>
    have hidx : (a :: t).idxOf z = 0 := by
      simp only [pos] at hz
      omega
    have haz : a = z := by
      by_contra hne
      rw [List.idxOf_cons_ne _ hne] at hidx
      omega
    subst haz
    simp only [moveToFront, List.erase_cons_head]

/-! ### Access cost and first element of a request -/

/-- Access cost of serving request `R` in arrangement `l`: `min_{z ∈ R} pos l z`. -/
@[expose]
def accessCostStep {r : ℕ} (l : List α) (R : MSSCRequest α r) : ℕ :=
  (R.items.image (pos l)).min' (R.nonempty.image (pos l))

/-- Every element of `R` has position at least `accessCostStep l R`. -/
theorem accessCostStep_le_of_mem {r : ℕ} (l : List α) (R : MSSCRequest α r) {z : α}
    (hz : z ∈ R.items) : accessCostStep l R ≤ pos l z :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem (pos l) hz)

/-- There exists an element of `R` attaining `accessCostStep l R`. -/
theorem exists_mem_pos_eq_accessCostStep {r : ℕ} (l : List α) (R : MSSCRequest α r) :
    ∃ z ∈ R.items, pos l z = accessCostStep l R := by
  have hmem := Finset.min'_mem (R.items.image (pos l)) (R.nonempty.image (pos l))
  rcases Finset.mem_image.1 hmem with ⟨z, hz, hpos⟩
  exact ⟨z, hz, hpos⟩

/-- Access cost is always at least `1`. -/
theorem one_le_accessCostStep {r : ℕ} (l : List α) (R : MSSCRequest α r) :
    1 ≤ accessCostStep l R := by
  obtain ⟨z, _, hpos⟩ := exists_mem_pos_eq_accessCostStep l R
  rw [← hpos]
  exact pos_ge_one l z

/-- Access cost is at most `Fintype.card α` for any arrangement. -/
theorem accessCostStep_le_card [Fintype α] {r : ℕ} {l : List α} (hl : IsArrangement l)
    (R : MSSCRequest α r) : accessCostStep l R ≤ Fintype.card α := by
  obtain ⟨z, hz⟩ := R.nonempty
  exact (accessCostStep_le_of_mem l R hz).trans (pos_le_card hl z)

/-- The first element of `R` appearing in list `l` (as an `Option α`, computable). -/
@[expose]
def firstElem? {r : ℕ} (l : List α) (R : MSSCRequest α r) : Option α :=
  l.find? (fun x => decide (x ∈ R.items))

/-- When the head `a` of `a :: t` belongs to `R.items`, `firstElem? (a :: t) R = some a`. -/
theorem firstElem?_cons_of_mem {r : ℕ} {a : α} {t : List α} (R : MSSCRequest α r)
    (ha : a ∈ R.items) : firstElem? (a :: t) R = some a := by
  simp only [firstElem?, List.find?_cons, decide_eq_true ha]

/-- When the head `a` of `a :: t` is not in `R.items`, `firstElem? (a :: t) R = firstElem? t R`. -/
theorem firstElem?_cons_of_notMem {r : ℕ} {a : α} {t : List α} (R : MSSCRequest α r)
    (ha : a ∉ R.items) : firstElem? (a :: t) R = firstElem? t R := by
  simp only [firstElem?, List.find?_cons, decide_eq_false ha]

/-- The first element of `R` appearing in list `l` (uniquely determined for any arrangement `l`). -/
noncomputable def firstElem {r : ℕ} (l : List α) (R : MSSCRequest α r) : α :=
  (firstElem? l R).getD R.nonempty.choose

private theorem firstElem?_spec_aux {r : ℕ} (l : List α) (R : MSSCRequest α r)
    (h : ∃ z ∈ l, z ∈ R.items) :
    ∃ x, firstElem? l R = some x ∧ x ∈ R.items ∧ x ∈ l ∧
      ∀ y ∈ R.items, y ∈ l → l.idxOf x ≤ l.idxOf y := by
  induction l with
  | nil =>
    rcases h with ⟨z, hz, _⟩
    exact absurd hz List.not_mem_nil
  | cons a t ih =>
    simp only [firstElem?, List.find?_cons]
    by_cases ha : a ∈ R.items
    · simp only [decide_eq_true ha]
      refine ⟨a, rfl, ha, List.mem_cons_self, fun y _ _ => ?_⟩
      simp only [List.idxOf_cons_self, Nat.zero_le]
    · simp only [decide_eq_false ha]
      have ht : ∃ z ∈ t, z ∈ R.items := by
        rcases h with ⟨z, hz, hzR⟩
        rcases List.mem_cons.1 hz with rfl | hzt
        · exact absurd hzR ha
        · exact ⟨z, hzt, hzR⟩
      obtain ⟨x, hxEq, hmemR, hmemt, hmin⟩ := ih ht
      refine ⟨x, hxEq, hmemR, List.mem_cons_of_mem _ hmemt, fun y hyR hyl => ?_⟩
      have hya : a ≠ y := by
        intro heq
        subst heq
        exact ha hyR
      have hyt : y ∈ t := (List.mem_cons.1 hyl).resolve_left (Ne.symm hya)
      have hfa : a ≠ x := by
        intro heq
        subst heq
        exact ha hmemR
      rw [List.idxOf_cons_ne _ hfa, List.idxOf_cons_ne _ hya]
      exact Nat.succ_le_succ (hmin y hyR hyt)

/-- In an arrangement, `firstElem? l R` succeeds and returns `some (firstElem l R)`. -/
theorem firstElem?_eq_some {r : ℕ} {l : List α} (hl : IsArrangement l) (R : MSSCRequest α r) :
    firstElem? l R = some (firstElem l R) := by
  obtain ⟨z, hz⟩ := R.nonempty
  obtain ⟨x, hxEq, _⟩ := firstElem?_spec_aux l R ⟨z, hl.2 z, hz⟩
  simp only [firstElem, hxEq, Option.getD_some]

/-- In an arrangement, `firstElem l R` belongs to `R.items`. -/
theorem firstElem_mem {r : ℕ} {l : List α} (hl : IsArrangement l) (R : MSSCRequest α r) :
    firstElem l R ∈ R.items := by
  obtain ⟨z, hz⟩ := R.nonempty
  obtain ⟨x, hxEq, hmemR, _⟩ := firstElem?_spec_aux l R ⟨z, hl.2 z, hz⟩
  have hEq : firstElem l R = x := by simp only [firstElem, hxEq, Option.getD_some]
  exact hEq ▸ hmemR

/-- In an arrangement, `firstElem l R` has minimal position among elements of `R.items`. -/
theorem pos_firstElem_le_of_mem {r : ℕ} {l : List α} (hl : IsArrangement l)
    (R : MSSCRequest α r) {y : α} (hy : y ∈ R.items) :
    pos l (firstElem l R) ≤ pos l y := by
  obtain ⟨z, hz⟩ := R.nonempty
  obtain ⟨x, hxEq, _, _, hmin⟩ := firstElem?_spec_aux l R ⟨z, hl.2 z, hz⟩
  have hEq : firstElem l R = x := by simp only [firstElem, hxEq, Option.getD_some]
  have h := hmin y hy (hl.2 y)
  simp only [pos, hEq]
  omega

/-- In an arrangement, every element of `R.items` distinct from `firstElem l R` has strictly
larger position. -/
theorem pos_firstElem_lt_of_mem_ne {r : ℕ} {l : List α} (hl : IsArrangement l)
    (R : MSSCRequest α r) {y : α} (hy : y ∈ R.items) (hne : y ≠ firstElem l R) :
    pos l (firstElem l R) < pos l y := by
  have hle := pos_firstElem_le_of_mem hl R hy
  have hnePos : pos l (firstElem l R) ≠ pos l y := fun h => hne ((pos_inj hl).1 h).symm
  omega

/-- In an arrangement, `pos l (firstElem l R)` equals `accessCostStep l R`. -/
theorem pos_firstElem_eq_accessCostStep {r : ℕ} {l : List α} (hl : IsArrangement l)
    (R : MSSCRequest α r) : pos l (firstElem l R) = accessCostStep l R := by
  refine le_antisymm ?_ (accessCostStep_le_of_mem l R (firstElem_mem hl R))
  obtain ⟨z, hz, hpos⟩ := exists_mem_pos_eq_accessCostStep l R
  rw [← hpos]
  exact pos_firstElem_le_of_mem hl R hz

end Positions

/-! ### Online MSSC problem, static benchmark, learning benchmark, and `MTFB` -/

section StaticCost

variable {α : Type} [DecidableEq α]

/-- Total access cost of a fixed static arrangement `s_off` on request sequence `reqs` (no
reordering cost, Section 1.2). -/
@[expose]
def staticCost {r : ℕ} (s_off : List α) : List (MSSCRequest α r) → ℕ
  | [] => 0
  | R :: rs => accessCostStep s_off R + staticCost s_off rs

@[simp]
theorem staticCost_nil {r : ℕ} (s_off : List α) :
    staticCost (r := r) s_off [] = 0 := rfl

@[simp]
theorem staticCost_cons {r : ℕ} (s_off : List α) (R : MSSCRequest α r)
    (rs : List (MSSCRequest α r)) :
    staticCost s_off (R :: rs) = accessCostStep s_off R + staticCost s_off rs := rfl

end StaticCost

section ProblemAndBenchmarks

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Single-step cost in online MSSC: access cost in the pre-step arrangement `s` plus reordering
cost `inversions s s'`. -/
@[expose]
def msscStepCost {r : ℕ} (s : List α) (R : MSSCRequest α r) (s' : List α) : ℕ :=
  accessCostStep s R + inversions s s'

/-- Decomposition of `msscStepCost` into access cost plus inversion distance. -/
theorem msscStepCost_eq {r : ℕ} (s : List α) (R : MSSCRequest α r) (s' : List α) :
    msscStepCost s R s' = accessCostStep s R + inversions s s' := rfl

/-- When the list does not change, `msscStepCost s R s` equals the access cost. -/
@[simp]
theorem msscStepCost_self {r : ℕ} (s : List α) (R : MSSCRequest α r) :
    msscStepCost s R s = accessCostStep s R := by
  simp only [msscStepCost, inversions_self, Nat.add_zero]

end ProblemAndBenchmarks

/-- The online Min-Sum Set Cover (MSSC) problem in the dynamic scenario, instantiated as a
`Cslib.DataStructure.Online.Problem`. -/
abbrev msscProblem (α : Type) [Fintype α] [DecidableEq α] (r : ℕ) : Problem where
  State := List α
  Req := MSSCRequest α r
  ValidInit := IsArrangement
  ValidStep s _ s' := IsArrangement s ∧ IsArrangement s'
  stepCost := msscStepCost

section Benchmarks

variable {α : Type} [Fintype α] [DecidableEq α]

/-- In the static scenario, a fixed permutation `s_off` is a valid dynamic schedule whose schedule
cost equals `staticCost s_off reqs`. -/
theorem staticCost_eq_scheduleCost_replicate {r : ℕ} {s_off : List α}
    (reqs : List (MSSCRequest α r)) :
    (msscProblem α r).scheduleCost s_off reqs (List.replicate reqs.length s_off) =
      staticCost s_off reqs := by
  induction reqs with
  | nil => rfl
  | cons R rs ih =>
    change msscStepCost s_off R s_off +
        (msscProblem α r).scheduleCost s_off rs (List.replicate rs.length s_off) =
      accessCostStep s_off R + staticCost s_off rs
    rw [ih, msscStepCost, inversions_self, Nat.add_zero]

/-- An online MSSC strategy `A` is `(c, b)`-competitive in the **static scenario** if for any
admissible initial arrangement `s₀` of `A`, any fixed arrangement `s_off`, and any request
sequence `reqs`, `A.cost s₀ reqs ≤ c * staticCost s_off reqs + b`. -/
@[expose]
def IsStaticCompetitive {r : ℕ} (A : DetStrategy (msscProblem α r)) (c b : ℕ) : Prop :=
  ∀ s₀ s_off reqs, IsArrangement s₀ → IsArrangement s_off →
    A.cost s₀ reqs ≤ c * staticCost s_off reqs + b

/-- Total access cost incurred by an online strategy `A` starting from internal memory `m`
(the **learning scenario**, where reordering incurs no cost; Section 1.2). -/
@[expose]
def learningCostFrom {r : ℕ} (A : DetStrategy (msscProblem α r)) (m : A.Mem) :
    List (MSSCRequest α r) → ℕ
  | [] => 0
  | R :: rs => accessCostStep (A.project m) R + learningCostFrom A (A.step m R) rs

/-- Total learning-scenario cost of `A` starting from initial arrangement `s₀`. -/
@[expose]
def learningCost {r : ℕ} (A : DetStrategy (msscProblem α r)) (s₀ : List α)
    (reqs : List (MSSCRequest α r)) : ℕ :=
  learningCostFrom A (A.init s₀) reqs

/-- The learning-scenario cost of `A` never exceeds its full MSSC cost (access + reordering). -/
theorem learningCostFrom_le_costFrom {r : ℕ} (A : DetStrategy (msscProblem α r)) (m : A.Mem)
    (reqs : List (MSSCRequest α r)) :
    learningCostFrom A m reqs ≤ A.costFrom m reqs := by
  induction reqs generalizing m with
  | nil => exact Nat.le_refl 0
  | cons R rs ih =>
    change accessCostStep (A.project m) R + learningCostFrom A (A.step m R) rs ≤
      msscStepCost (A.project m) R (A.project (A.step m R)) + A.costFrom (A.step m R) rs
    have := ih (A.step m R)
    simp only [msscStepCost]
    omega

/-- The learning-scenario cost of `A` from an admissible initial arrangement never exceeds its
full MSSC cost. -/
theorem learningCost_le_cost {r : ℕ} (A : DetStrategy (msscProblem α r)) {s₀ : List α}
    (hs₀ : IsArrangement s₀) (reqs : List (MSSCRequest α r)) :
    learningCost A s₀ reqs ≤ A.cost s₀ reqs := by
  rw [learningCost, A.cost_eq_costFrom hs₀]
  exact learningCostFrom_le_costFrom A (A.init s₀) reqs

/-- An online MSSC strategy `A` is `(c, b)`-competitive in the **learning scenario** if its
access-only cost is at most `c * staticCost s_off reqs + b` for all admissible `s₀`, `s_off`,
and `reqs`. -/
@[expose]
def IsLearningCompetitive {r : ℕ} (A : DetStrategy (msscProblem α r)) (c b : ℕ) : Prop :=
  ∀ s₀ s_off reqs, IsArrangement s₀ → IsArrangement s_off →
    learningCost A s₀ reqs ≤ c * staticCost s_off reqs + b

/-- Any `(c, b)`-competitive strategy in the static scenario is `(c, b)`-competitive in the
learning scenario. -/
theorem IsStaticCompetitive.toLearning {r : ℕ} {A : DetStrategy (msscProblem α r)} {c b : ℕ}
    (h : IsStaticCompetitive A c b) : IsLearningCompetitive A c b :=
  fun s₀ s_off reqs hs₀ hs_off =>
    (learningCost_le_cost A hs₀ reqs).trans (h s₀ s_off reqs hs₀ hs_off)

/-- A single offline step is **MTF-based** (`MTFB`, Section 5) if it chooses one element `z ∈ R`
and moves it to the front of the list without touching the remaining elements. -/
@[expose]
def IsMTFBasedStep {r : ℕ} (s : List α) (R : MSSCRequest α r) (s' : List α) : Prop :=
  ∃ z ∈ R.items, s' = moveToFront z s

/-- An offline schedule is **MTF-based** (`MTFB`, Section 5) if every step is MTF-based. -/
@[expose]
def IsMTFBasedSchedule {r : ℕ} :
    List α → List (MSSCRequest α r) → List (List α) → Prop
  | _, [], [] => True
  | s, R :: rs, s' :: ss => IsMTFBasedStep s R s' ∧ IsMTFBasedSchedule s' rs ss
  | _, _, _ => False

/-- Every MTF-based schedule from an admissible initial arrangement is a valid MSSC schedule. -/
theorem IsMTFBasedSchedule.validSchedule {r : ℕ} {s₀ : List α} (hs₀ : IsArrangement s₀)
    {reqs : List (MSSCRequest α r)} {states : List (List α)}
    (hmtf : IsMTFBasedSchedule s₀ reqs states) :
    (msscProblem α r).ValidSchedule s₀ reqs states := by
  induction reqs generalizing s₀ states with
  | nil =>
    cases states with
    | nil => trivial
    | cons _ _ => cases hmtf
  | cons R rs ih =>
    cases states with
    | nil => cases hmtf
    | cons s' ss =>
      obtain ⟨⟨z, _, rfl⟩, hrest⟩ := hmtf
      have hs' := isArrangement_moveToFront hs₀ z
      exact ⟨⟨hs₀, hs'⟩, ih hs' hrest⟩

end Benchmarks

end Papers.arxiv_2306_17755
