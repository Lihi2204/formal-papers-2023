module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadeem Abdul Hamid, "(Nearest) Neighbors
   You Can Rely On: Formally Verified k-d Tree Construction and Search in Coq",
   arXiv:2311.10965, https://arxiv.org/abs/2311.10965. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Data.Nat.Notation
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Partitioning Quickselect (`arXiv:2311.10965`, Section 3.1 & Section 4.3)

This module formalizes the three-way partitioning quickselect algorithm from Nadeem Abdul Hamid,
*(Nearest) Neighbors You Can Rely On: Formally Verified k-d Tree Construction and Search in Coq*
(`arXiv:2311.10965`, Figure `fig:quickselect`, Section 3.1, Section 4.3, and Appendix A).

## Main definitions

- `leProps`: transitivity and totality for a Boolean comparison predicate `le : X → X → Bool`.
- `partitionSmEqLg`: three-way partition of a list around a pivot into strictly smaller, equivalent,
  and strictly larger elements.
- `qsp`: fuel-indexed quickselect returning the `k`-th smallest element together with left and
  right partitions of the remaining elements.
- `quickSelect`: wrapper calling `qsp` with fuel equal to `l.length`.
- `medianPartition`: `quickSelect` at index `l.length / 2`.

## Main results

- `qsp_works` (`prop:qsp_works`): `qsp` succeeds whenever `k < l.length` and `l.length ≤ steps`.
- `quick_select_always_some`, `quick_select_permutation`, `qsp_position`, `qsp_all_smaller`,
  `qsp_all_larger`, and `quick_select_exists_correct` (`prop:quick_select_exists_correct`).
- `quick_select_filter_counts`: the alternative filter-count characterization discussed in
  Section 4.3.
-/

public section

namespace Papers.arxiv_2311_10965

universe u

/-- Transitivity and totality of a Boolean comparison predicate (`le_props`, Section 4.3). -/
@[expose] def leProps {X : Type u} (le : X → X → Bool) : Prop :=
  (∀ a b c, le a b = true → le b c = true → le a c = true) ∧
  (∀ a b, le a b = true ∨ le b a = true)

/-- Transitivity extracted from `leProps`. -/
theorem leProps_trans {X : Type u} {le : X → X → Bool} (hle : leProps le)
    {a b c : X} (hab : le a b = true) (hbc : le b c = true) : le a c = true :=
  hle.1 a b c hab hbc

/-- Totality extracted from `leProps`. -/
theorem leProps_total {X : Type u} {le : X → X → Bool} (hle : leProps le) (a b : X) :
    le a b = true ∨ le b a = true :=
  hle.2 a b

/-- Reflexivity follows from totality in `leProps`. -/
theorem leProps_refl {X : Type u} {le : X → X → Bool} (hle : leProps le) (a : X) :
    le a a = true := by
  rcases hle.2 a a with h | h <;> exact h

/-- Three-way partition of `lst` around `pivot` into elements strictly smaller than, equivalent to,
and strictly larger than `pivot` with respect to `le` (`partition_sm_eq_lg`, Figure 2). -/
@[expose] def partitionSmEqLg {X : Type u} (pivot : X) (lst : List X) (le : X → X → Bool) :
    List X × List X × List X :=
  match lst with
  | [] => ([], [], [])
  | x :: xs =>
    let (sm, eq, lg) := partitionSmEqLg pivot xs le
    if le x pivot then
      if le pivot x then (sm, x :: eq, lg) else (x :: sm, eq, lg)
    else
      (sm, eq, x :: lg)

/-- `partitionSmEqLg` always produces a permutation of the input list. -/
theorem partitionSmEqLg_perm {X : Type u} (pivot : X) (lst : List X) (le : X → X → Bool) :
    let (sm, eq, lg) := partitionSmEqLg pivot lst le
    lst.Perm (sm ++ eq ++ lg) := by
  induction lst with
  | nil => simp [partitionSmEqLg]
  | cons x xs ih =>
    simp only [partitionSmEqLg]
    rcases hp : partitionSmEqLg pivot xs le with ⟨sm, eq, lg⟩
    rw [hp] at ih
    dsimp only
    split_ifs
    · have h1 : (x :: xs).Perm (x :: (sm ++ eq ++ lg)) := ih.cons x
      have h2 : (sm ++ (x :: eq) ++ lg).Perm (x :: (sm ++ eq ++ lg)) := by
        have hm := List.perm_middle (a := x) (l₁ := sm) (l₂ := eq ++ lg)
        simp only [List.append_assoc] at hm ⊢
        exact hm
      exact h1.trans h2.symm
    · simpa [List.append_assoc] using ih.cons x
    · have h1 : (x :: xs).Perm (x :: (sm ++ eq ++ lg)) := ih.cons x
      have h2 : (sm ++ eq ++ x :: lg).Perm (x :: (sm ++ eq ++ lg)) := by
        simpa [List.append_assoc] using
          (List.perm_middle (a := x) (l₁ := sm ++ eq) (l₂ := lg))
      exact h1.trans h2.symm

/-- Length sum invariant of `partitionSmEqLg`. -/
theorem partitionSmEqLg_length {X : Type u} (pivot : X) (lst : List X) (le : X → X → Bool) :
    let (sm, eq, lg) := partitionSmEqLg pivot lst le
    sm.length + eq.length + lg.length = lst.length := by
  have h := partitionSmEqLg_perm pivot lst le
  rcases hp : partitionSmEqLg pivot lst le with ⟨sm, eq, lg⟩
  rw [hp] at h
  have hlen := h.length_eq
  simpa [List.length_append, Nat.add_assoc] using hlen.symm

private theorem partitionSmEqLg_spec {X : Type u} (pivot : X) (lst : List X) (le : X → X → Bool) :
    let (sm, eq, lg) := partitionSmEqLg pivot lst le
    (∀ x ∈ sm, le x pivot = true ∧ le pivot x = false) ∧
    (∀ x ∈ eq, le x pivot = true ∧ le pivot x = true) ∧
    (∀ x ∈ lg, le x pivot = false) := by
  induction lst with
  | nil => simp [partitionSmEqLg]
  | cons y ys ih =>
    simp only [partitionSmEqLg]
    rcases hrec : partitionSmEqLg pivot ys le with ⟨sm', eq', lg'⟩
    rw [hrec] at ih
    dsimp only
    split_ifs with h1 h2
    · refine ⟨ih.1, ?_, ih.2.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨h1, h2⟩
      · exact ih.2.1 x hx'
    · refine ⟨?_, ih.2.1, ih.2.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨h1, by simpa using h2⟩
      · exact ih.1 x hx'
    · refine ⟨ih.1, ih.2.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simpa using h1
      · exact ih.2.2 x hx'

/-- Elements placed in the `sm` partition satisfy `le x pivot = true` and `le pivot x = false`. -/
theorem partitionSmEqLg_mem_sm {X : Type u} {pivot : X} {lst : List X} {le : X → X → Bool}
    {sm eq lg : List X} (hp : partitionSmEqLg pivot lst le = (sm, eq, lg))
    {x : X} (hx : x ∈ sm) : le x pivot = true ∧ le pivot x = false := by
  have h := partitionSmEqLg_spec pivot lst le
  rw [hp] at h
  exact h.1 x hx

/-- Elements placed in the `eq` partition satisfy `le x pivot = true` and `le pivot x = true`. -/
theorem partitionSmEqLg_mem_eq {X : Type u} {pivot : X} {lst : List X} {le : X → X → Bool}
    {sm eq lg : List X} (hp : partitionSmEqLg pivot lst le = (sm, eq, lg))
    {x : X} (hx : x ∈ eq) : le x pivot = true ∧ le pivot x = true := by
  have h := partitionSmEqLg_spec pivot lst le
  rw [hp] at h
  exact h.2.1 x hx

/-- Elements placed in the `lg` partition satisfy `le x pivot = false`. -/
theorem partitionSmEqLg_mem_lg {X : Type u} {pivot : X} {lst : List X} {le : X → X → Bool}
    {sm eq lg : List X} (hp : partitionSmEqLg pivot lst le = (sm, eq, lg))
    {x : X} (hx : x ∈ lg) : le x pivot = false := by
  have h := partitionSmEqLg_spec pivot lst le
  rw [hp] at h
  exact h.2.2 x hx

/-- Under `leProps le`, elements in the `lg` partition satisfy `le pivot x = true`. -/
theorem partitionSmEqLg_mem_lg_le {X : Type u} {pivot : X} {lst : List X} {le : X → X → Bool}
    (hle : leProps le) {sm eq lg : List X} (hp : partitionSmEqLg pivot lst le = (sm, eq, lg))
    {x : X} (hx : x ∈ lg) : le pivot x = true := by
  have hfalse := partitionSmEqLg_mem_lg hp hx
  rcases hle.2 x pivot with h | h
  · rw [h] at hfalse; contradiction
  · exact h

/-- Fuel-indexed partitioning quickselect (`qsp`, Figure `fig:quickselect`).
Returns `some (a, x, b)` where `x` is the `k`-th smallest element (0-indexed), `a` holds the `k`
elements preceding `x`, and `b` holds the remaining elements. -/
@[expose] def qsp {X : Type u} (steps k : ℕ) (l : List X) (le : X → X → Bool) :
    Option (List X × X × List X) :=
  match steps with
  | 0 => none
  | steps' + 1 =>
    match l with
    | [] => none
    | pivot :: lst =>
      let (sm, eq, lg) := partitionSmEqLg pivot lst le
      if k < sm.length then
        match qsp steps' k sm le with
        | none => none
        | some (a, x, b) => some (a, x, b ++ ((pivot :: eq) ++ lg))
      else if sm.length + eq.length < k then
        match qsp steps' (k - (sm.length + eq.length + 1)) lg le with
        | none => none
        | some (a, x, b) => some (a ++ (sm ++ (pivot :: eq)), x, b)
      else
        some (sm ++ eq.take (k - sm.length), pivot, eq.drop (k - sm.length) ++ lg)

/-- Partitioning quickselect with fuel `l.length` (`quick_select`, Figure `fig:quickselect`). -/
@[expose] def quickSelect {X : Type u} (k : ℕ) (l : List X) (le : X → X → Bool) :
    Option (List X × X × List X) :=
  qsp l.length k l le

/-- Partition a list around its median element (`median_partition`, Figure `fig:quickselect`). -/
@[expose] def medianPartition {X : Type u} (l : List X) (le : X → X → Bool) :
    Option (List X × X × List X) :=
  quickSelect (l.length / 2) l le

/-- Lemma `qsp_works` (`prop:qsp_works`, Appendix A): whenever `k < l.length` and
`l.length ≤ steps`, `qsp steps k l le` produces `some p`. -/
theorem qsp_works {X : Type u} (steps k : ℕ) (l : List X) (le : X → X → Bool)
    (hk : k < l.length) (hsteps : l.length ≤ steps) :
    ∃ p, qsp steps k l le = some p := by
  induction steps generalizing k l with
  | zero =>
    omega
  | succ steps' ih =>
    cases l with
    | nil => simp at hk
    | cons pivot lst =>
      simp only [qsp]
      have hlen := partitionSmEqLg_length pivot lst le
      rcases hp : partitionSmEqLg pivot lst le with ⟨sm, eq, lg⟩
      rw [hp] at hlen
      dsimp only
      simp only [List.length_cons] at hk hsteps
      by_cases h1 : k < sm.length
      · simp only [h1, ↓reduceIte]
        have hsm : sm.length ≤ steps' := by omega
        rcases ih k sm h1 hsm with ⟨⟨a, x, b⟩, hrec⟩
        rw [hrec]
        exact ⟨_, rfl⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : sm.length + eq.length < k
        · simp only [h2, ↓reduceIte]
          have hklg : k - (sm.length + eq.length + 1) < lg.length := by omega
          have hlg : lg.length ≤ steps' := by omega
          rcases ih (k - (sm.length + eq.length + 1)) lg hklg hlg with ⟨⟨a, x, b⟩, hrec⟩
          rw [hrec]
          exact ⟨_, rfl⟩
        · simp only [h2, ↓reduceIte]
          exact ⟨_, rfl⟩

/-- Theorem `quick_select_always_some` (`prop:quick_select_exists_correct`, Appendix A):
whenever `k < l.length`, `quickSelect k l le` succeeds and returns a triple `(l1, v, l2)`. -/
theorem quick_select_always_some {X : Type u} (k : ℕ) (l : List X) (le : X → X → Bool)
    (hk : k < l.length) :
    ∃ l1 v l2, quickSelect k l le = some (l1, v, l2) := by
  rcases qsp_works l.length k l le hk (Nat.le_refl _) with ⟨⟨l1, v, l2⟩, h⟩
  exact ⟨l1, v, l2, h⟩

private theorem qsp_ind {X : Type u} (le : X → X → Bool)
    (P : ℕ → List X → List X → X → List X → Prop)
    (hsm : ∀ (steps' k : ℕ) (pivot : X) (lst sm eq lg a b : List X) (x : X),
      partitionSmEqLg pivot lst le = (sm, eq, lg) →
      k < sm.length →
      qsp steps' k sm le = some (a, x, b) →
      P k sm a x b →
      P k (pivot :: lst) a x (b ++ ((pivot :: eq) ++ lg)))
    (hlg : ∀ (steps' k : ℕ) (pivot : X) (lst sm eq lg a b : List X) (x : X),
      partitionSmEqLg pivot lst le = (sm, eq, lg) →
      ¬k < sm.length →
      sm.length + eq.length < k →
      qsp steps' (k - (sm.length + eq.length + 1)) lg le = some (a, x, b) →
      P (k - (sm.length + eq.length + 1)) lg a x b →
      P k (pivot :: lst) (a ++ (sm ++ (pivot :: eq))) x b)
    (heq : ∀ (k : ℕ) (pivot : X) (lst sm eq lg : List X),
      partitionSmEqLg pivot lst le = (sm, eq, lg) →
      ¬k < sm.length →
      ¬sm.length + eq.length < k →
      P k (pivot :: lst) (sm ++ eq.take (k - sm.length)) pivot
        (eq.drop (k - sm.length) ++ lg)) :
    ∀ (steps k : ℕ) (l : List X) {l1 l2 : List X} {v : X},
      qsp steps k l le = some (l1, v, l2) → P k l l1 v l2 := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ hq; simp [qsp] at hq
  | succ steps' ih =>
    intro k l l1 l2 v hq
    cases l with
    | nil => simp [qsp] at hq
    | cons pivot lst =>
      simp only [qsp] at hq
      rcases hp : partitionSmEqLg pivot lst le with ⟨sm, eq, lg⟩
      rw [hp] at hq
      dsimp only at hq
      split_ifs at hq with h1 h2
      · cases hrec : qsp steps' k sm le with
        | none => rw [hrec] at hq; simp at hq
        | some res =>
          rcases res with ⟨a, x, b⟩
          rw [hrec] at hq
          cases hq
          exact hsm steps' k pivot lst sm eq lg l1 b v hp h1 hrec (ih k sm hrec)
      · cases hrec : qsp steps' (k - (sm.length + eq.length + 1)) lg le with
        | none => rw [hrec] at hq; simp at hq
        | some res =>
          rcases res with ⟨a, x, b⟩
          rw [hrec] at hq
          cases hq
          exact hlg steps' k pivot lst sm eq lg a l2 v hp h1 h2 hrec
            (ih (k - (sm.length + eq.length + 1)) lg hrec)
      · cases hq
        exact heq k v lst sm eq lg hp h1 h2

/-- Generalized permutation invariant for `qsp`: if `qsp steps k l le = some (l1, v, l2)`, then
`l` is a permutation of `l1 ++ v :: l2`. -/
theorem qsp_permutation {X : Type u} (steps k : ℕ) (l : List X) (le : X → X → Bool)
    {l1 l2 : List X} {v : X} (hq : qsp steps k l le = some (l1, v, l2)) :
    l.Perm (l1 ++ v :: l2) := by
  refine qsp_ind le (fun _ l l1 v l2 ↦ l.Perm (l1 ++ v :: l2)) ?_ ?_ ?_ steps k l hq
  · intro _ _ pivot lst sm eq lg a b x hp _ _ hih
    have hperm := partitionSmEqLg_perm pivot lst le
    rw [hp] at hperm
    have hstep1 : (pivot :: lst).Perm (pivot :: (sm ++ eq ++ lg)) := hperm.cons pivot
    have hstep2 : (pivot :: (sm ++ eq ++ lg)).Perm
        (pivot :: ((a ++ x :: b) ++ eq ++ lg)) :=
      ((hih.append_right eq).append_right lg).cons pivot
    have hstep3 : (pivot :: ((a ++ x :: b) ++ eq ++ lg)).Perm
        (a ++ x :: (b ++ ((pivot :: eq) ++ lg))) := by
      have hm := List.perm_middle (a := pivot) (l₁ := a ++ x :: b) (l₂ := eq ++ lg)
      simpa [List.append_assoc] using hm.symm
    exact (hstep1.trans hstep2).trans hstep3
  · intro _ _ pivot lst sm eq lg a b x hp _ _ _ hih
    have hperm := partitionSmEqLg_perm pivot lst le
    rw [hp] at hperm
    have hstep1 : (pivot :: lst).Perm (pivot :: (sm ++ eq ++ lg)) := hperm.cons pivot
    have hstep2 : (pivot :: (sm ++ eq ++ lg)).Perm
        (pivot :: (sm ++ eq ++ (a ++ x :: b))) :=
      (hih.append_left (sm ++ eq)).cons pivot
    have hstep3 : (pivot :: (sm ++ eq ++ (a ++ x :: b))).Perm
        ((sm ++ (pivot :: eq)) ++ (a ++ x :: b)) := by
      have hm := List.perm_middle (a := pivot) (l₁ := sm) (l₂ := eq ++ (a ++ x :: b))
      simpa [List.append_assoc] using hm.symm
    have hstep4 : ((sm ++ (pivot :: eq)) ++ (a ++ x :: b)).Perm
        ((a ++ (sm ++ (pivot :: eq))) ++ x :: b) := by
      have ha := List.perm_append_comm (l₁ := sm ++ (pivot :: eq)) (l₂ := a)
      simpa [List.append_assoc] using ha.append_right (x :: b)
    exact ((hstep1.trans hstep2).trans hstep3).trans hstep4
  · intro k' pivot lst sm eq lg hp _ _
    have hperm := partitionSmEqLg_perm pivot lst le
    rw [hp] at hperm
    have hstep1 : (pivot :: lst).Perm (pivot :: (sm ++ eq ++ lg)) := hperm.cons pivot
    have hstep2 : (pivot :: (sm ++ eq ++ lg)).Perm
        ((sm ++ eq.take (k' - sm.length)) ++ pivot :: (eq.drop (k' - sm.length) ++ lg)) := by
      have hm := (List.perm_middle (a := pivot)
        (l₁ := sm ++ eq.take (k' - sm.length)) (l₂ := eq.drop (k' - sm.length) ++ lg)).symm
      have hmerge : sm ++ eq.take (k' - sm.length) ++ (eq.drop (k' - sm.length) ++ lg) =
          sm ++ eq ++ lg := by
        simp only [List.append_assoc]
        rw [← List.append_assoc (eq.take (k' - sm.length)), List.take_append_drop]
      rwa [hmerge] at hm
    exact hstep1.trans hstep2

/-- Theorem `quick_select_permutation` (`prop:quick_select_exists_correct`, Appendix A):
if `quickSelect k l le = some (l1, v, l2)`, then `l` is a permutation of `l1 ++ v :: l2`. -/
theorem quick_select_permutation {X : Type u} (k : ℕ) (l : List X) (le : X → X → Bool)
    {l1 l2 : List X} {v : X} (hq : quickSelect k l le = some (l1, v, l2)) :
    l.Perm (l1 ++ v :: l2) :=
  qsp_permutation l.length k l le hq

/-- Theorem `qsp_position` (`prop:quick_select_exists_correct`, Appendix A):
if `qsp steps k l le = some (l1, v, l2)`, then `l1.length = k`. -/
theorem qsp_position {X : Type u} (steps k : ℕ) (l : List X) (le : X → X → Bool)
    {l1 l2 : List X} {v : X} (hq : qsp steps k l le = some (l1, v, l2)) :
    l1.length = k := by
  refine qsp_ind le (fun k _ l1 _ _ ↦ l1.length = k) ?_ ?_ ?_ steps k l hq
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hih; exact hih
  · intro _ k' _ _ sm eq _ a _ _ _ _ h2 _ hih
    simp only [List.length_append, List.length_cons]
    omega
  · intro k' _ _ sm eq _ _ h1 h2
    simp only [List.length_append, List.length_take]
    omega

/-- Theorem `qsp_all_smaller` (`prop:quick_select_exists_correct`, Appendix A):
under `leProps le`, every element of the left partition `l1` satisfies `le x v = true`. -/
theorem qsp_all_smaller {X : Type u} (steps k : ℕ) (l : List X) (le : X → X → Bool)
    {l1 l2 : List X} {v : X} (hle : leProps le)
    (hq : qsp steps k l le = some (l1, v, l2)) :
    ∀ x ∈ l1, le x v = true := by
  refine qsp_ind le (fun _ _ l1 v _ ↦ ∀ x ∈ l1, le x v = true) ?_ ?_ ?_ steps k l hq
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hih; exact hih
  · intro steps' k' pivot lst sm eq lg a b x hp _ _ hrec hih
    have hperm := qsp_permutation steps' (k' - (sm.length + eq.length + 1)) lg le hrec
    have hxlg : x ∈ lg := hperm.mem_iff.mpr (by simp)
    have hpivx : le pivot x = true := partitionSmEqLg_mem_lg_le hle hp hxlg
    intro y hy
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hya | hysm | rfl | hyeq
    · exact hih y hya
    · exact leProps_trans hle (partitionSmEqLg_mem_sm hp hysm).1 hpivx
    · exact hpivx
    · exact leProps_trans hle (partitionSmEqLg_mem_eq hp hyeq).1 hpivx
  · intro _ pivot _ sm eq _ hp _ _ y hy
    simp only [List.mem_append] at hy
    rcases hy with hysm | hyeq
    · exact (partitionSmEqLg_mem_sm hp hysm).1
    · exact (partitionSmEqLg_mem_eq hp (List.mem_of_mem_take hyeq)).1

/-- Theorem `qsp_all_larger` (`prop:quick_select_exists_correct`, Appendix A):
under `leProps le`, every element of the right partition `l2` satisfies `le v x = true`. -/
theorem qsp_all_larger {X : Type u} (steps k : ℕ) (l : List X) (le : X → X → Bool)
    {l1 l2 : List X} {v : X} (hle : leProps le)
    (hq : qsp steps k l le = some (l1, v, l2)) :
    ∀ x ∈ l2, le v x = true := by
  refine qsp_ind le (fun _ _ _ v l2 ↦ ∀ x ∈ l2, le v x = true) ?_ ?_ ?_ steps k l hq
  · intro steps' k' pivot lst sm eq lg a b x hp _ hrec hih
    have hperm := qsp_permutation steps' k' sm le hrec
    have hxsm : x ∈ sm := hperm.mem_iff.mpr (by simp)
    have hxpiv : le x pivot = true := (partitionSmEqLg_mem_sm hp hxsm).1
    intro y hy
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hyb | (rfl | hyeq) | hylg
    · exact hih y hyb
    · exact hxpiv
    · exact leProps_trans hle hxpiv (partitionSmEqLg_mem_eq hp hyeq).2
    · exact leProps_trans hle hxpiv (partitionSmEqLg_mem_lg_le hle hp hylg)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hih; exact hih
  · intro _ pivot _ sm eq lg hp _ _ y hy
    simp only [List.mem_append] at hy
    rcases hy with hyeq | hylg
    · exact (partitionSmEqLg_mem_eq hp (List.mem_of_mem_drop hyeq)).2
    · exact partitionSmEqLg_mem_lg_le hle hp hylg

/-- Theorem `quick_select_exists_correct` (`prop:quick_select_exists_correct`, Section 4.3 &
Appendix A): full correctness specification of `quickSelect`. -/
theorem quick_select_exists_correct {X : Type u} (k : ℕ) (l : List X) (le : X → X → Bool)
    (hle : leProps le) (hk : k < l.length) :
    ∃ l1 v l2,
      quickSelect k l le = some (l1, v, l2) ∧
      l.Perm (l1 ++ v :: l2) ∧
      l1.length = k ∧
      (∀ x ∈ l1, le x v = true) ∧
      (∀ x ∈ l2, le v x = true) := by
  rcases quick_select_always_some k l le hk with ⟨l1, v, l2, hq⟩
  exact ⟨l1, v, l2, hq,
    quick_select_permutation k l le hq,
    qsp_position l.length k l le hq,
    qsp_all_smaller l.length k l le hle hq,
    qsp_all_larger l.length k l le hle hq⟩

/-- Alternative filter-count characterization of `quickSelect` discussed in Section 4.3:
for `lt a b := le a b && !le b a` and `eqv a b := le a b && le b a`, if
`quickSelect k l le = some (l1, v, l2)`, then the count of elements strictly less than `v` is at
most `k`, the count of elements equivalent to `v` is at most `l.length`, and the count of elements
strictly greater than `v` is strictly less than `l.length - k`. -/
theorem quick_select_filter_counts {X : Type u} (k : ℕ) (l : List X) (le : X → X → Bool)
    {l1 l2 : List X} {v : X} (hle : leProps le)
    (hq : quickSelect k l le = some (l1, v, l2)) :
    (l.filter (fun x ↦ le x v && !le v x)).length ≤ k ∧
    (l.filter (fun x ↦ le x v && le v x)).length ≤ l.length ∧
    (l.filter (fun x ↦ le v x && !le x v)).length < l.length - k := by
  have hperm := quick_select_permutation k l le hq
  have hpos := qsp_position l.length k l le hq
  have hsm := qsp_all_smaller l.length k l le hle hq
  have hlg := qsp_all_larger l.length k l le hle hq
  have hlen : l.length = l1.length + 1 + l2.length := by
    have := hperm.length_eq
    simp only [List.length_append, List.length_cons] at this
    omega
  refine ⟨?_, List.length_filter_le _ _, ?_⟩
  · have hfilt : (l.filter (fun x ↦ le x v && !le v x)).length =
        ((l1 ++ v :: l2).filter (fun x ↦ le x v && !le v x)).length :=
      (hperm.filter _).length_eq
    rw [hfilt, List.filter_append, List.filter_cons]
    have hv : (le v v && !le v v) = false := by simp [leProps_refl hle v]
    have hl2 : l2.filter (fun x ↦ le x v && !le v x) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp [hlg x hx]
    rw [hv, hl2]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    calc (l1.filter (fun x ↦ le x v && !le v x)).length ≤ l1.length := List.length_filter_le _ _
      _ = k := hpos
  · have hfilt : (l.filter (fun x ↦ le v x && !le x v)).length =
        ((l1 ++ v :: l2).filter (fun x ↦ le v x && !le x v)).length :=
      (hperm.filter _).length_eq
    rw [hfilt, List.filter_append, List.filter_cons]
    have hv : (le v v && !le v v) = false := by simp [leProps_refl hle v]
    have hl1 : l1.filter (fun x ↦ le v x && !le x v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp [hsm x hx]
    rw [hv, hl1]
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    have hle2 : (l2.filter (fun x ↦ le v x && !le x v)).length ≤ l2.length :=
      List.length_filter_le _ _
    omega

/-- Concrete quickselect benchmark from Section 3.1:
`quickSelect 3 [15, 90, 32, 7, 86] Nat.ble = some ([32, 7, 15], 86, [90])`. -/
theorem quick_select_example :
    quickSelect 3 [15, 90, 32, 7, 86] Nat.ble = some ([32, 7, 15], 86, [90]) := rfl

end Papers.arxiv_2311_10965

end
