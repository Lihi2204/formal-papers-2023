module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"Ehrhart positivity for a certain class of panhandle matroids",
arXiv:2303.04113 (2023-03-07 preprint), https://arxiv.org/abs/2303.04113.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_04113/README.md.
-/

public import Papers.arxiv_2303_04113.CycleOrderedPerm
public import Papers.arxiv_2303_04113.MultiHypersimplex

/-!
# Panhandle Cycle-Weight Compatibility, Sets `S₁, …, S₄`, and Signed Block Expansion

This module formalizes Definition 4.1, the four cycle-ordered weighted
permutation families `S₁, S₂, S₃, S₄` of Theorem 4.2, and the unified signed
block-expansion identity `panhandle_block_sum_eq` from Section 4 of Daniel McGinnis, *Ehrhart
positivity for a certain class of panhandle matroids* (`arXiv:2303.04113`).

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.elemPrev`,
  `Papers.arxiv_2303_04113.Combinatorics.elemLast`,
  `Papers.arxiv_2303_04113.Combinatorics.extendPanhandleC`,
  `Papers.arxiv_2303_04113.Combinatorics.cInitOnFin`,
  `Papers.arxiv_2303_04113.Combinatorics.panhandleCycleCap`,
  `Papers.arxiv_2303_04113.Combinatorics.IsProperlyPanhandleWeighted`,
  `Papers.arxiv_2303_04113.Combinatorics.IsPanhandleCompatible`:
  proper `(a, c)`-weighting of cycles and `(a, c)`-compatibility for `a = (1^(n-2), 2)` and
  `c = (c₁, …, c_{n-2}, 1)`.
- `Papers.arxiv_2303_04113.Combinatorics.panhandleS1`,
  `Papers.arxiv_2303_04113.Combinatorics.panhandleS2`,
  `Papers.arxiv_2303_04113.Combinatorics.panhandleS3`,
  `Papers.arxiv_2303_04113.Combinatorics.panhandleS4`:
  the four combinatorial families `S₁, S₂, S₃, S₄`.
- `Papers.arxiv_2303_04113.Combinatorics.panhandle_block_sum_eq`:
  unified signed block-expansion identity evaluating the five alternating sums `a₁, …, a₅`.

## Source correspondence

In `main.tex` (Section 4):

- Definition 4.1 (`\label{def:mainComb}`, lines 353–360):
  `Combinatorics.IsProperlyPanhandleWeighted`, `Combinatorics.IsPanhandleCompatible`.
- Theorem 4.2 (`\label{thm:main}`, lines 366–480):
  `Combinatorics.panhandleS1`, `Combinatorics.panhandleS2`, `Combinatorics.panhandleS3`,
  `Combinatorics.panhandleS4`, `Combinatorics.panhandle_block_sum_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Finset Polynomial

namespace Combinatorics

section MainCombDef

/-- The penultimate element `n - 2` of `Fin n` (corresponding to `n - 1` in 1-indexed notation). -/
def elemPrev (n : ℕ) (hn : 2 ≤ n) : Fin n :=
  ⟨n - 2, by omega⟩

/-- Unfolded definition of `Combinatorics.elemPrev`. -/
theorem elemPrev_def (n : ℕ) (hn : 2 ≤ n) : elemPrev n hn = ⟨n - 2, by omega⟩ := rfl

/-- The last element `n - 1` of `Fin n` (corresponding to `n` in 1-indexed notation). -/
def elemLast (n : ℕ) (hn : 2 ≤ n) : Fin n :=
  ⟨n - 1, by omega⟩

/-- Unfolded definition of `Combinatorics.elemLast`. -/
theorem elemLast_def (n : ℕ) (hn : 2 ≤ n) : elemLast n hn = ⟨n - 1, by omega⟩ := rfl

@[simp]
theorem elemPrev_ne_elemLast {n : ℕ} (hn : 2 ≤ n) : elemPrev n hn ≠ elemLast n hn := by
  intro h; have := congr_arg Fin.val h; simp [elemPrev, elemLast] at this; omega

@[simp]
theorem elemLast_ne_elemPrev {n : ℕ} (hn : 2 ≤ n) : elemLast n hn ≠ elemPrev n hn :=
  (elemPrev_ne_elemLast hn).symm

/-- Extension of `cInit : Fin (n - 2) → ℕ` to `Fin (n - 1) → ℕ` with final entry `1`. -/
def extendPanhandleC {n : ℕ} (cInit : Fin (n - 2) → ℕ) : Fin (n - 1) → ℕ :=
  fun i ↦ if hi : i.val < n - 2 then cInit ⟨i.val, hi⟩ else 1

/-- Unfolded definition of `Combinatorics.extendPanhandleC`. -/
theorem extendPanhandleC_def {n : ℕ} (cInit : Fin (n - 2) → ℕ)
    (i : Fin (n - 1)) :
    extendPanhandleC cInit i = if hi : i.val < n - 2 then cInit ⟨i.val, hi⟩ else 1 := rfl

@[simp]
theorem extendPanhandleC_of_lt {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (u : Fin (n - 2)) :
    extendPanhandleC cInit ⟨u.val, by omega⟩ = cInit u := by
  simp [extendPanhandleC, u.isLt]

@[simp]
theorem extendPanhandleC_last {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) :
    extendPanhandleC cInit ⟨n - 2, by omega⟩ = 1 := by
  simp [extendPanhandleC]

/-- Extension of `cInit : Fin (n - 2) → ℕ` to `Fin n → ℕ` taking value `0` on `n - 2` and
`n - 1` (i.e., `elemPrev` and `elemLast`). -/
def cInitOnFin {n : ℕ} (cInit : Fin (n - 2) → ℕ) (j : Fin n) : ℕ :=
  if hj : j.val < n - 2 then cInit ⟨j.val, hj⟩ else 0

/-- Unfolded definition of `Combinatorics.cInitOnFin`. -/
theorem cInitOnFin_def {n : ℕ} (cInit : Fin (n - 2) → ℕ) (j : Fin n) :
    cInitOnFin cInit j = if hj : j.val < n - 2 then cInit ⟨j.val, hj⟩ else 0 := rfl

@[simp]
theorem cInitOnFin_elemPrev {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) :
    cInitOnFin cInit (elemPrev n hn) = 0 := by
  simp [cInitOnFin, elemPrev]

@[simp]
theorem cInitOnFin_elemLast {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) :
    cInitOnFin cInit (elemLast n hn) = 0 := by
  dsimp [cInitOnFin, elemLast]
  rw [dite_eq_right (by omega)]

/-- Strict weight upper bound (capacity) for a cycle `C : Finset (Fin n)` under
`a = (1^(n-2), 2)` and `c = (cInit, 1)`: equals `∑ j ∈ C, cInitOnFin cInit j` if neither
`elemPrev` nor `elemLast` lies in `C`, and `1 + ∑ j ∈ C, cInitOnFin cInit j` otherwise. -/
def panhandleCycleCap {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (C : Finset (Fin n)) : ℕ :=
  (if elemPrev n hn ∈ C ∨ elemLast n hn ∈ C then 1 else 0) + ∑ j ∈ C, cInitOnFin cInit j

/-- Unfolded definition of `Combinatorics.panhandleCycleCap`. -/
theorem panhandleCycleCap_def {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (C : Finset (Fin n)) :
    panhandleCycleCap hn cInit C =
      (if elemPrev n hn ∈ C ∨ elemLast n hn ∈ C then 1 else 0) +
        ∑ j ∈ C, cInitOnFin cInit j := rfl

/-- A cycle `C` of `x : CycleOrderedWeightedPerm n` is *properly `(a, c)`-weighted* if
`x.weight C < panhandleCycleCap hn cInit C`. -/
def IsProperlyPanhandleWeighted {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (x : CycleOrderedWeightedPerm n) (C : Finset (Fin n)) : Prop :=
  x.weight C < panhandleCycleCap hn cInit C

/-- Unfolded definition of `Combinatorics.IsProperlyPanhandleWeighted`. -/
theorem isProperlyPanhandleWeighted_def {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (x : CycleOrderedWeightedPerm n) (C : Finset (Fin n)) :
    IsProperlyPanhandleWeighted hn cInit x C = (x.weight C < panhandleCycleCap hn cInit C) := rfl

instance instDecidableIsProperlyPanhandleWeighted {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (x : CycleOrderedWeightedPerm n) (C : Finset (Fin n)) :
    Decidable (IsProperlyPanhandleWeighted hn cInit x C) :=
  inferInstanceAs (Decidable (x.weight C < panhandleCycleCap hn cInit C))

/-- `x : CycleOrderedWeightedPerm n` is *`(a, c)`-compatible* if every cycle `C ∈ permCycles x.perm`
is properly `(a, c)`-weighted. -/
def IsPanhandleCompatible {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (x : CycleOrderedWeightedPerm n) : Prop :=
  ∀ C ∈ permCycles x.perm, IsProperlyPanhandleWeighted hn cInit x C

/-- Unfolded definition of `Combinatorics.IsPanhandleCompatible`. -/
theorem isPanhandleCompatible_def {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (x : CycleOrderedWeightedPerm n) :
    IsPanhandleCompatible hn cInit x =
      (∀ C ∈ permCycles x.perm, IsProperlyPanhandleWeighted hn cInit x C) := rfl

instance instDecidablePredIsPanhandleCompatible {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) :
    DecidablePred (IsPanhandleCompatible hn cInit) := fun x ↦
  inferInstanceAs (Decidable (∀ C ∈ permCycles x.perm, IsProperlyPanhandleWeighted hn cInit x C))

end MainCombDef

section MainCombSets

/-- First positive combinatorial set `S₁`: `(a, c)`-compatible cycle-ordered weighted permutations
of type `(n, m + 1, k)` when `k < n - 1` or `0 < m`, and all permutations of type `(n, 1, k)`
otherwise. -/
def panhandleS1 (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (m : ℕ) :
    Finset (CycleOrderedWeightedPerm n) :=
  if k < n - 1 ∨ 0 < m then
    (cowpOfTypeFinset n (m + 1) k).filter (IsPanhandleCompatible hn cInit)
  else
    cowpOfTypeFinset n (m + 1) k

/-- Unfolded definition of `Combinatorics.panhandleS1`. -/
theorem panhandleS1_def (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (m : ℕ) :
    panhandleS1 k hn cInit m =
      if k < n - 1 ∨ 0 < m then
        (cowpOfTypeFinset n (m + 1) k).filter (IsPanhandleCompatible hn cInit)
      else
        cowpOfTypeFinset n (m + 1) k := rfl

/-- Second positive combinatorial set `S₂`: cycle-ordered weighted permutations of type
`(n, m + 1, k)` with `elemPrev` and `elemLast` in distinct cycles, `elemPrev`'s cycle improperly
weighted, all other cycles properly weighted, and `elemLast`'s cycle at weight
`∑ j ∈ C, cInitOnFin cInit j`. -/
def panhandleS2 (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (m : ℕ) :
    Finset (CycleOrderedWeightedPerm n) :=
  (cowpOfTypeFinset n (m + 1) k).filter fun x ↦
    (∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → IsProperlyPanhandleWeighted hn cInit x C) ∧
    permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
    ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) ∧
    x.weight (permCycleOfElem x.perm (elemLast n hn)) =
      ∑ j ∈ permCycleOfElem x.perm (elemLast n hn), cInitOnFin cInit j

/-- Unfolded definition of `Combinatorics.panhandleS2`. -/
theorem panhandleS2_def (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (m : ℕ) :
    panhandleS2 k hn cInit m =
      (cowpOfTypeFinset n (m + 1) k).filter fun x ↦
        (∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → IsProperlyPanhandleWeighted hn cInit x C) ∧
        permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
        ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) ∧
        x.weight (permCycleOfElem x.perm (elemLast n hn)) =
          ∑ j ∈ permCycleOfElem x.perm (elemLast n hn), cInitOnFin cInit j := rfl

/-- First negative combinatorial set `S₃`: cycle-ordered weighted permutations of type `(n, m, k)`
with `elemPrev` and `elemLast` in distinct cycles, `elemPrev`'s cycle improperly weighted, cycles
avoiding both elements properly weighted, and `elemLast`'s cycle weight strictly below
`∑ j ∈ C, cInitOnFin cInit j`. -/
def panhandleS3 (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (m : ℕ) :
    Finset (CycleOrderedWeightedPerm n) :=
  (cowpOfTypeFinset n m k).filter fun x ↦
    (∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
      IsProperlyPanhandleWeighted hn cInit x C) ∧
    permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
    ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) ∧
    x.weight (permCycleOfElem x.perm (elemLast n hn)) <
      ∑ j ∈ permCycleOfElem x.perm (elemLast n hn), cInitOnFin cInit j

/-- Unfolded definition of `Combinatorics.panhandleS3`. -/
theorem panhandleS3_def (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (m : ℕ) :
    panhandleS3 k hn cInit m =
      (cowpOfTypeFinset n m k).filter fun x ↦
        (∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
          IsProperlyPanhandleWeighted hn cInit x C) ∧
        permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
        ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) ∧
        x.weight (permCycleOfElem x.perm (elemLast n hn)) <
          ∑ j ∈ permCycleOfElem x.perm (elemLast n hn), cInitOnFin cInit j := rfl

/-- Second negative combinatorial set `S₄`: for `1 < m`, cycle-ordered weighted permutations of
type `(n, m, k)` with `elemPrev` and `elemLast` in a common improperly weighted cycle and all
remaining cycles properly weighted; empty for `m ≤ 1`. -/
def panhandleS4 (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (m : ℕ) :
    Finset (CycleOrderedWeightedPerm n) :=
  if 1 < m then
    (cowpOfTypeFinset n m k).filter fun x ↦
      permCycleOfElem x.perm (elemPrev n hn) = permCycleOfElem x.perm (elemLast n hn) ∧
      ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) ∧
      (∀ C ∈ permCycles x.perm, C ≠ permCycleOfElem x.perm (elemPrev n hn) →
        IsProperlyPanhandleWeighted hn cInit x C)
  else
    ∅

/-- Unfolded definition of `Combinatorics.panhandleS4`. -/
theorem panhandleS4_def (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (m : ℕ) :
    panhandleS4 k hn cInit m =
      if 1 < m then
        (cowpOfTypeFinset n m k).filter fun x ↦
          permCycleOfElem x.perm (elemPrev n hn) = permCycleOfElem x.perm (elemLast n hn) ∧
          ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) ∧
          (∀ C ∈ permCycles x.perm, C ≠ permCycleOfElem x.perm (elemPrev n hn) →
            IsProperlyPanhandleWeighted hn cInit x C)
      else
        ∅ := rfl

end MainCombSets

section BlockExpansion

private def initEmb (n : ℕ) (hn : 2 ≤ n) : Fin (n - 2) ↪ Fin n :=
  ⟨fun u ↦ ⟨u.val, by omega⟩, fun _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h)⟩

private lemma mem_map_initEmb_iff {n : ℕ} (hn : 2 ≤ n) (A : Finset (Fin (n - 2))) (j : Fin n) :
    j ∈ A.map (initEmb n hn) ↔ ∃ (hj : j.val < n - 2), (⟨j.val, hj⟩ : Fin (n - 2)) ∈ A := by
  simp only [Finset.mem_map, initEmb]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u.isLt, hu⟩
  · rintro ⟨hj, hmem⟩; exact ⟨⟨j.val, hj⟩, hmem, rfl⟩

private lemma disjoint_map_initEmb_of_subset_pair {n : ℕ} (hn : 2 ≤ n)
    (A : Finset (Fin (n - 2))) {B : Finset (Fin n)}
    (hB : B ⊆ {elemPrev n hn, elemLast n hn}) :
    Disjoint (A.map (initEmb n hn)) B := by
  refine Finset.disjoint_left.mpr fun j hjA hjB ↦ ?_
  obtain ⟨hj, _⟩ := (mem_map_initEmb_iff hn A j).mp hjA
  rcases Finset.mem_insert.mp (hB hjB) with rfl | hlast
  · simp [elemPrev] at hj
  · rw [Finset.mem_singleton] at hlast; subst hlast; simp [elemLast] at hj; omega

/-- Unified signed block-expansion identity evaluating alternating interval elementary symmetric
sums weighted by `subsetWeightCount` as signed counts of cycle-ordered weighted permutations. -/
theorem panhandle_block_sum_eq {n m k : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k)
    (hm : m < n) (cInit : Fin (n - 2) → ℕ) (hcInit : ∀ u, 1 ≤ cInit u)
    (B : Finset (Fin n)) (hB : B ⊆ {elemPrev n hn, elemLast n hn})
    (u : Fin n → ℕ)
    (hu_init : ∀ (j : Fin n) (hj : j.val < n - 2), u j = cInit ⟨j.val, hj⟩)
    (hb_pos : B = ∅ ∨ 0 < m) :
    (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
      ∑ v ∈ Finset.range (k - ∑ j ∈ B, u j),
        ((k - v - ∑ j ∈ B, u j : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (1 - ((i + #B : ℕ) : ℤ))
            ((n : ℤ) - ((i + #B : ℕ) : ℤ) - 1) *
          (subsetWeightCount cInit i v : ℤ)) =
      (-1 : ℤ) ^ #B *
        ∑ x ∈ cowpOfTypeFinset n (m + 1) k,
          if (∀ C ∈ permCycles x.perm, ¬ Disjoint C B →
                (∀ j ∈ C, j.val < n - 2 ∨ j ∈ B) ∧ ∑ j ∈ C, u j ≤ x.weight C) ∧
             (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                x.weight C < ∑ j ∈ C, cInitOnFin cInit j) then
            (-1 : ℤ) ^ #{C ∈ permCycles x.perm | ¬ Disjoint C B}
          else 0 := by
  set b : ℕ := ∑ j ∈ B, u j
  have hlhs_A0 :
      (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
        ∑ v ∈ Finset.range (k - b), ((k - v - b : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (1 - ((i + #B : ℕ) : ℤ))
            ((n : ℤ) - ((i + #B : ℕ) : ℤ) - 1) *
          (subsetWeightCount cInit i v : ℤ)) =
      (-1 : ℤ) ^ #B *
        ∑ A₀ ∈ Finset.univ.filter (fun A₀ : Finset (Fin (n - 2)) ↦ ∑ j ∈ A₀, cInit j < k - b),
          (-1 : ℤ) ^ #(A₀.map (initEmb n hn) ∪ B) *
            ((k - ∑ j ∈ A₀.map (initEmb n hn) ∪ B, u j : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (1 - (#(A₀.map (initEmb n hn) ∪ B) : ℤ))
              ((n : ℤ) - (#(A₀.map (initEmb n hn) ∪ B) : ℤ) - 1) := by
    have hstep1 : ∀ i ∈ Finset.range k,
        (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range (k - b), ((k - v - b : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (1 - ((i + #B : ℕ) : ℤ))
              ((n : ℤ) - ((i + #B : ℕ) : ℤ) - 1) *
            (subsetWeightCount cInit i v : ℤ) =
        (-1 : ℤ) ^ #B *
          ∑ A₀ ∈ (Finset.univ : Finset (Fin (n - 2))).powersetCard i with
              ∑ j ∈ A₀, cInit j < k - b,
            (-1 : ℤ) ^ #(A₀.map (initEmb n hn) ∪ B) *
              ((k - ∑ j ∈ A₀.map (initEmb n hn) ∪ B, u j : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m) (1 - (#(A₀.map (initEmb n hn) ∪ B) : ℤ))
                ((n : ℤ) - (#(A₀.map (initEmb n hn) ∪ B) : ℤ) - 1) := fun i _ ↦ by
      simp only [subsetWeightCount_def, Finset.card_filter, Nat.cast_sum, Nat.cast_one,
        Finset.mul_sum, mul_one, ← Finset.sum_filter]
      have hfib :
          (∑ A₀ ∈ (Finset.univ : Finset (Fin (n - 2))).powersetCard i with
              ∑ j ∈ A₀, cInit j < k - b,
            (-1 : ℤ) ^ #B *
              ((-1 : ℤ) ^ #(A₀.map (initEmb n hn) ∪ B) *
                ((k - ∑ j ∈ A₀.map (initEmb n hn) ∪ B, u j : ℕ) : ℤ) ^ m *
                elemSymmInterval (n - 1 - m) (1 - (#(A₀.map (initEmb n hn) ∪ B) : ℤ))
                  ((n : ℤ) - (#(A₀.map (initEmb n hn) ∪ B) : ℤ) - 1))) =
          ∑ v ∈ Finset.range (k - b),
            ∑ A₀ ∈ (Finset.univ : Finset (Fin (n - 2))).powersetCard i with
                ∑ j ∈ A₀, cInit j = v,
              (-1 : ℤ) ^ #B *
                ((-1 : ℤ) ^ #(A₀.map (initEmb n hn) ∪ B) *
                  ((k - ∑ j ∈ A₀.map (initEmb n hn) ∪ B, u j : ℕ) : ℤ) ^ m *
                  elemSymmInterval (n - 1 - m) (1 - (#(A₀.map (initEmb n hn) ∪ B) : ℤ))
                    ((n : ℤ) - (#(A₀.map (initEmb n hn) ∪ B) : ℤ) - 1)) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext A₀
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.mem_biUnion, Finset.mem_range]
          exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨∑ j ∈ A₀, cInit j, hlt, hi, rfl⟩,
            fun ⟨v, hvk, hi, hv⟩ ↦ ⟨hi, hv ▸ hvk⟩⟩
        · intro v₁ _ v₂ _ hne
          refine Finset.disjoint_left.mpr fun A₀ h1 h2 ↦ hne ?_
          exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      rw [hfib]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun A₀ hA₀ ↦ ?_
      obtain ⟨hA₀_card, hA₀_wt⟩ := Finset.mem_filter.mp hA₀
      have hiA₀ : #A₀ = i := (Finset.mem_powersetCard.mp hA₀_card).2
      have hdisj := disjoint_map_initEmb_of_subset_pair hn A₀ hB
      have hcard_U : #(A₀.map (initEmb n hn) ∪ B) = i + #B := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hiA₀]
      have hsum_U : ∑ j ∈ A₀.map (initEmb n hn) ∪ B, u j = v + b := by
        rw [Finset.sum_union hdisj, Finset.sum_map]
        have hsum_A₀ : ∑ x ∈ A₀, u (initEmb n hn x) = v := by
          rw [← hA₀_wt]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          exact hu_init (initEmb n hn x) x.isLt
        rw [hsum_A₀]
      rw [hcard_U, hsum_U, pow_add]
      have hneg1 : (-1 : ℤ) ^ #B * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ #B) = (-1 : ℤ) ^ i := by
        calc (-1 : ℤ) ^ #B * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ #B)
            = (-1 : ℤ) ^ i * ((-1 : ℤ) ^ #B * (-1 : ℤ) ^ #B) := by ring
          _ = (-1 : ℤ) ^ i * ((-1 : ℤ) ^ 2) ^ #B := by rw [← pow_add, ← two_mul, pow_mul]
          _ = (-1 : ℤ) ^ i := by norm_num
      have hsub_eq : k - (v + b) = k - v - b := by omega
      rw [hsub_eq]; push_cast
      calc (-1 : ℤ) ^ i * (((k - v - b : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m) (1 - ((i : ℤ) + (#B : ℤ)))
                ((n : ℤ) - ((i : ℤ) + (#B : ℤ)) - 1))
          = ((-1 : ℤ) ^ #B * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ #B)) *
              (((k - v - b : ℕ) : ℤ) ^ m *
                elemSymmInterval (n - 1 - m) (1 - ((i : ℤ) + (#B : ℤ)))
                  ((n : ℤ) - ((i : ℤ) + (#B : ℤ)) - 1)) := by rw [hneg1]
        _ = (-1 : ℤ) ^ #B * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ #B *
              ((k - v - b : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m) (1 - ((i : ℤ) + (#B : ℤ)))
                ((n : ℤ) - ((i : ℤ) + (#B : ℤ)) - 1)) := by ring
    rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum, ← Finset.sum_biUnion]
    · congr 2; ext A₀
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_univ]
      refine ⟨by rintro ⟨i, _, hi, hlt⟩; exact hlt, fun hlt ↦ ⟨#A₀, ?_, rfl, hlt⟩⟩
      have hle_sum : #A₀ ≤ ∑ j ∈ A₀, cInit j := by
        calc #A₀ = ∑ _j ∈ A₀, (1 : ℕ) := by simp
          _ ≤ ∑ j ∈ A₀, cInit j := Finset.sum_le_sum fun j _ ↦ hcInit j
      omega
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun A₀ h1 h2 ↦ hij ?_
      have hi : #A₀ = i := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
      have hj : #A₀ = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
      exact hi.symm.trans hj
  rw [hlhs_A0]; congr 1
  have hterm_cowp :
      (∑ A₀ ∈ Finset.univ.filter (fun A₀ : Finset (Fin (n - 2)) ↦ ∑ j ∈ A₀, cInit j < k - b),
        (-1 : ℤ) ^ #(A₀.map (initEmb n hn) ∪ B) *
          ((k - ∑ j ∈ A₀.map (initEmb n hn) ∪ B, u j : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (1 - (#(A₀.map (initEmb n hn) ∪ B) : ℤ))
            ((n : ℤ) - (#(A₀.map (initEmb n hn) ∪ B) : ℤ) - 1)) =
      ∑ A₀ ∈ Finset.univ.filter (fun A₀ : Finset (Fin (n - 2)) ↦ ∑ j ∈ A₀, cInit j < k - b),
        ∑ x ∈ cowpOfTypeFinset n (m + 1) k with
            (∀ C ∈ permCycles x.perm,
              C ⊆ A₀.map (initEmb n hn) ∪ B ∨ Disjoint C (A₀.map (initEmb n hn) ∪ B)) ∧
            (∀ C ∈ permCycles x.perm,
              C ⊆ A₀.map (initEmb n hn) ∪ B → ∑ j ∈ C, u j ≤ x.weight C),
          (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A₀.map (initEmb n hn) ∪ B} := by
    refine Finset.sum_congr rfl fun A₀ hA₀ ↦ ?_
    have hlt : ∑ j ∈ A₀, cInit j < k - b := (Finset.mem_filter.mp hA₀).2
    have hle : ∑ j ∈ A₀.map (initEmb n hn) ∪ B, u j ≤ k := by
      rw [Finset.sum_union (disjoint_map_initEmb_of_subset_pair hn A₀ hB), Finset.sum_map]
      have hsum_A₀ : ∑ x ∈ A₀, u (initEmb n hn x) = ∑ x ∈ A₀, cInit x :=
        Finset.sum_congr rfl fun x _ ↦ hu_init (initEmb n hn x) x.isLt
      rw [hsum_A₀]; omega
    exact signed_elemSymmInterval_eq_sum_cowp_subset hm u (A₀.map (initEmb n hn) ∪ B) hle
  rw [hterm_cowp]
  have hswap :
      (∑ A₀ ∈ Finset.univ.filter (fun A₀ : Finset (Fin (n - 2)) ↦ ∑ j ∈ A₀, cInit j < k - b),
        ∑ x ∈ cowpOfTypeFinset n (m + 1) k with
            (∀ C ∈ permCycles x.perm,
              C ⊆ A₀.map (initEmb n hn) ∪ B ∨ Disjoint C (A₀.map (initEmb n hn) ∪ B)) ∧
            (∀ C ∈ permCycles x.perm,
              C ⊆ A₀.map (initEmb n hn) ∪ B → ∑ j ∈ C, u j ≤ x.weight C),
          (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A₀.map (initEmb n hn) ∪ B}) =
      ∑ x ∈ cowpOfTypeFinset n (m + 1) k,
        ∑ A₀ ∈ Finset.univ.filter (fun A₀ : Finset (Fin (n - 2)) ↦
            ∑ j ∈ A₀, cInit j < k - b ∧
            (∀ C ∈ permCycles x.perm,
              C ⊆ A₀.map (initEmb n hn) ∪ B ∨ Disjoint C (A₀.map (initEmb n hn) ∪ B)) ∧
            (∀ C ∈ permCycles x.perm,
              C ⊆ A₀.map (initEmb n hn) ∪ B → ∑ j ∈ C, u j ≤ x.weight C)),
          (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A₀.map (initEmb n hn) ∪ B} := by
    simp_rw [Finset.sum_filter]
    have hpush : ∀ A₀ : Finset (Fin (n - 2)),
        (if ∑ j ∈ A₀, cInit j < k - b then
          ∑ x ∈ cowpOfTypeFinset n (m + 1) k,
            if (∀ C ∈ permCycles x.perm,
                  C ⊆ A₀.map (initEmb n hn) ∪ B ∨ Disjoint C (A₀.map (initEmb n hn) ∪ B)) ∧
               (∀ C ∈ permCycles x.perm,
                  C ⊆ A₀.map (initEmb n hn) ∪ B → ∑ j ∈ C, u j ≤ x.weight C) then
              (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A₀.map (initEmb n hn) ∪ B}
            else 0
        else 0) =
        ∑ x ∈ cowpOfTypeFinset n (m + 1) k,
          if ∑ j ∈ A₀, cInit j < k - b ∧
             (∀ C ∈ permCycles x.perm,
                C ⊆ A₀.map (initEmb n hn) ∪ B ∨ Disjoint C (A₀.map (initEmb n hn) ∪ B)) ∧
             (∀ C ∈ permCycles x.perm,
                C ⊆ A₀.map (initEmb n hn) ∪ B → ∑ j ∈ C, u j ≤ x.weight C) then
            (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A₀.map (initEmb n hn) ∪ B}
          else 0 := fun A₀ ↦ by
      by_cases h1 : ∑ j ∈ A₀, cInit j < k - b <;> simp [h1]
    simp_rw [hpush]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  let I_free : Finset (Finset (Fin n)) :=
    (permCycles x.perm).filter fun C ↦
      (∀ j ∈ C, j.val < n - 2) ∧ ∑ j ∈ C, cInitOnFin cInit j ≤ x.weight C
  let J_forced : Finset (Finset (Fin n)) :=
    (permCycles x.perm).filter fun C ↦ ¬ Disjoint C B
  have hdisj_IJ : Disjoint I_free J_forced :=
    Finset.disjoint_left.mpr fun C h1 h2 ↦ by
      obtain ⟨_, hClt, _⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, hnd⟩ := Finset.mem_filter.mp h2
      obtain ⟨y, hyC, hyB⟩ := Finset.not_disjoint_iff.mp hnd
      have hy_lt := hClt y hyC
      rcases Finset.mem_insert.mp (hB hyB) with rfl | hlast
      · simp [elemPrev] at hy_lt
      · rw [Finset.mem_singleton] at hlast; subst hlast; simp [elemLast] at hy_lt; omega
  have hsum_u_init : ∀ C : Finset (Fin n),
      (∀ j ∈ C, j.val < n - 2) → ∑ j ∈ C, u j = ∑ j ∈ C, cInitOnFin cInit j := fun C hC ↦
    Finset.sum_congr rfl fun j hj ↦ by
      have hjlt := hC j hj
      simp [cInitOnFin, hjlt, hu_init j hjlt]
  have hinner :
      (∑ A₀ ∈ Finset.univ.filter (fun A₀ : Finset (Fin (n - 2)) ↦
          ∑ j ∈ A₀, cInit j < k - b ∧
          (∀ C ∈ permCycles x.perm,
            C ⊆ A₀.map (initEmb n hn) ∪ B ∨ Disjoint C (A₀.map (initEmb n hn) ∪ B)) ∧
          (∀ C ∈ permCycles x.perm,
            C ⊆ A₀.map (initEmb n hn) ∪ B → ∑ j ∈ C, u j ≤ x.weight C)),
        (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A₀.map (initEmb n hn) ∪ B}) =
      if (∀ C ∈ permCycles x.perm, ¬ Disjoint C B →
            (∀ j ∈ C, j.val < n - 2 ∨ j ∈ B) ∧ ∑ j ∈ C, u j ≤ x.weight C) ∧
         (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
            x.weight C < ∑ j ∈ C, cInitOnFin cInit j) then
        (-1 : ℤ) ^ #J_forced
      else 0 := by
    by_cases hforced_ok :
        ∀ C ∈ permCycles x.perm, ¬ Disjoint C B →
          (∀ j ∈ C, j.val < n - 2 ∨ j ∈ B) ∧ ∑ j ∈ C, u j ≤ x.weight C
    · let mkA₀ : Finset (Finset (Fin n)) → Finset (Fin (n - 2)) := fun J ↦
        Finset.univ.filter fun u₀ : Fin (n - 2) ↦
          ∃ C ∈ J ∪ J_forced, initEmb n hn u₀ ∈ C
      have hbi_A : ∀ J ⊆ I_free,
          (mkA₀ J).map (initEmb n hn) ∪ B = (J ∪ J_forced).biUnion id := fun J hJ ↦ by
        ext j; simp only [Finset.mem_union, mem_map_initEmb_iff, mkA₀, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
        constructor
        · rintro (⟨hj, C, hCJ, hjC⟩ | hjB)
          · exact ⟨C, hCJ, hjC⟩
          · refine ⟨permCycleOfElem x.perm j, Or.inr ?_, self_mem_permCycleOfElem x.perm j⟩
            exact Finset.mem_filter.mpr ⟨permCycleOfElem_mem_permCycles x.perm j,
              Finset.not_disjoint_iff.mpr ⟨j, self_mem_permCycleOfElem x.perm j, hjB⟩⟩
        · rintro ⟨C, hCJ, hjC⟩
          rcases hCJ with hCJf | hCJb
          · obtain ⟨hC_lt, _⟩ := (Finset.mem_filter.mp (hJ hCJf)).2
            left; exact ⟨hC_lt j hjC, C, Or.inl hCJf, hjC⟩
          · obtain ⟨hc_cyc, hnd⟩ := Finset.mem_filter.mp hCJb
            rcases (hforced_ok C hc_cyc hnd).1 j hjC with hjlt | hjB
            · left; exact ⟨hjlt, C, Or.inr hCJb, hjC⟩
            · right; exact hjB
      have hJ_sum_lt : ∀ J ⊆ I_free, ∑ u₀ ∈ mkA₀ J, cInit u₀ < k - b := fun J hJ ↦ by
        have hdisj_J :
            ((J ∪ J_forced : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
          fun C₁ h₁ C₂ h₂ hne ↦ by
            have hc₁ : C₁ ∈ permCycles x.perm := by
              rcases Finset.mem_union.mp h₁ with h | h
              · exact (Finset.mem_filter.mp (hJ h)).1
              · exact (Finset.mem_filter.mp h).1
            have hc₂ : C₂ ∈ permCycles x.perm := by
              rcases Finset.mem_union.mp h₂ with h | h
              · exact (Finset.mem_filter.mp (hJ h)).1
              · exact (Finset.mem_filter.mp h).1
            exact disjoint_of_mem_permCycles hc₁ hc₂ hne
        have hU_wt : ∑ j ∈ (mkA₀ J).map (initEmb n hn) ∪ B, u j ≤ x.totalWeight := by
          rw [hbi_A J hJ, Finset.sum_biUnion hdisj_J]
          calc ∑ C ∈ J ∪ J_forced, ∑ j ∈ id C, u j
              ≤ ∑ C ∈ J ∪ J_forced, x.weight C := by
                refine Finset.sum_le_sum fun C hC ↦ ?_
                rcases Finset.mem_union.mp hC with h | h
                · obtain ⟨_, hClt, hCwt⟩ := Finset.mem_filter.mp (hJ h)
                  dsimp only [id_eq]; rw [hsum_u_init C hClt]; exact hCwt
                · obtain ⟨hc_cyc, hnd⟩ := Finset.mem_filter.mp h
                  exact (hforced_ok C hc_cyc hnd).2
            _ ≤ x.totalWeight := by
                rw [CycleOrderedWeightedPerm.totalWeight_def]
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun C hC ↦ ?_)
                  (fun _ _ _ ↦ Nat.zero_le _)
                rcases Finset.mem_union.mp hC with h | h
                · exact (Finset.mem_filter.mp (hJ h)).1
                · exact (Finset.mem_filter.mp h).1
        have hLHS_eq : ∑ j ∈ (mkA₀ J).map (initEmb n hn) ∪ B, u j =
            (∑ u₀ ∈ mkA₀ J, cInit u₀) + b := by
          rw [Finset.sum_union (disjoint_map_initEmb_of_subset_pair hn (mkA₀ J) hB), Finset.sum_map]
          congr 1; exact Finset.sum_congr rfl fun u₀ _ ↦ hu_init (initEmb n hn u₀) u₀.isLt
        obtain ⟨hcyc, htot⟩ := mem_cowpOfTypeFinset_iff.mp hx
        have horb : TauCeti.orbitCount x.perm = m + 1 :=
          (card_permCycles_eq_orbitCount x.perm).symm.trans hcyc
        rcases eq_or_ne m 0 with rfl | hm0
        · rcases hb_pos with rfl | hm_pos
          · have hcard1 : #(permCycles x.perm) = 1 := by omega
            obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
            have hbu := biUnion_permCycles x.perm
            simp only [hc₀, Finset.singleton_biUnion, id_eq] at hbu
            have hprev_c₀ : elemPrev n hn ∈ c₀ := hbu ▸ Finset.mem_univ _
            have hJ_emp : J = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro C hC
              obtain ⟨hcC, hClt, _⟩ := Finset.mem_filter.mp (hJ hC)
              rw [hc₀, Finset.mem_singleton] at hcC; subst hcC
              have := hClt (elemPrev n hn) hprev_c₀; simp [elemPrev] at this
            have hJf_emp : J_forced = ∅ := by simp [J_forced]
            simp [mkA₀, hJ_emp, hJf_emp, b, hk0]
          · omega
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          have hpos : 0 < #(permCycles x.perm) := by omega
          let uLast : Fin #(permCycles x.perm) := ⟨m - 1, by omega⟩
          have hu_val : (uLast : ℕ) = m - 1 := rfl
          have hu_succ : (⟨(uLast : ℕ) + 1, by omega⟩ : Fin #(permCycles x.perm)) =
              ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
            Fin.ext (by dsimp only; omega)
          have hlast_c :
              x.orderedCycle ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
              permCycleOfElem x.perm ⟨0, by omega⟩ :=
            x.orderedCycle_last_eq_permCycleOfElem_zero (by omega) hpos
          have hmin_last : x.orderedCycleMin
              ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ = ⟨0, by omega⟩ := by
            rw [← x.min'_orderedCycle]
            have hzero_mem : (⟨0, by omega⟩ : Fin n) ∈
                x.orderedCycle ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
              rw [hlast_c]; exact self_mem_permCycleOfElem x.perm _
            exact le_antisymm (Finset.min'_le _ _ hzero_mem) (Fin.le_def.mpr (Nat.zero_le _))
          have hmin_ne : x.orderedCycleMin uLast ≠ ⟨0, by omega⟩ := by
            intro heq
            have hc_eq : x.orderedCycle uLast =
                x.orderedCycle ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
              rw [hlast_c]
              exact eq_permCycleOfElem_of_mem (x.orderedCycle_mem_permCycles uLast)
                (heq ▸ x.min'_orderedCycle uLast ▸ Finset.min'_mem _ _)
            have hu_eq := x.orderedCycle_injective hc_eq
            have := congr_arg Fin.val hu_eq; dsimp only at this; omega
          have hdes_at : x.orderPerm.IsDescentAt uLast := by
            rw [x.isDescentAt_orderPerm_iff]
            refine ⟨by omega, ?_⟩
            rw [hu_succ, hmin_last]
            exact Nat.pos_of_ne_zero fun h0 ↦ hmin_ne (Fin.ext h0)
          have hdes_pos : 1 ≤ x.descentCount := by
            rw [CycleOrderedWeightedPerm.descentCount_def, Equiv.Perm.descentCount_def,
              Equiv.Perm.descentSet_def]
            refine Finset.card_pos.mpr ⟨uLast, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hdes_at
          omega
      have hsum_J :
          (∑ A₀ ∈ Finset.univ.filter (fun A₀ : Finset (Fin (n - 2)) ↦
              ∑ j ∈ A₀, cInit j < k - b ∧
              (∀ C ∈ permCycles x.perm,
                C ⊆ A₀.map (initEmb n hn) ∪ B ∨ Disjoint C (A₀.map (initEmb n hn) ∪ B)) ∧
              (∀ C ∈ permCycles x.perm,
                C ⊆ A₀.map (initEmb n hn) ∪ B → ∑ j ∈ C, u j ≤ x.weight C)),
            (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A₀.map (initEmb n hn) ∪ B}) =
          ∑ J ∈ I_free.powerset, (-1 : ℤ) ^ (#J + #J_forced) := by
        refine Finset.sum_nbij'
          (fun A₀ ↦ (permCycles x.perm).filter fun C ↦
            C ⊆ A₀.map (initEmb n hn) ∪ B ∧ Disjoint C B)
          mkA₀ ?_ ?_ ?_ ?_ ?_
        · intro A₀ hA₀
          obtain ⟨_, hpart, hwt⟩ := (Finset.mem_filter.mp hA₀).2
          refine Finset.mem_powerset.mpr fun C hC ↦ ?_
          obtain ⟨hc_cyc, hsub, hdisjB⟩ := Finset.mem_filter.mp hC
          have hClt : ∀ j ∈ C, j.val < n - 2 := fun j hjC ↦ by
            rcases Finset.mem_union.mp (hsub hjC) with hjA | hjB
            · exact ((mem_map_initEmb_iff hn A₀ j).mp hjA).1
            · exact absurd hjB (Finset.disjoint_left.mp hdisjB hjC)
          refine Finset.mem_filter.mpr ⟨hc_cyc, hClt, ?_⟩
          rw [← hsum_u_init C hClt]; exact hwt C hc_cyc hsub
        · intro J hJ
          have hJ_sub : J ⊆ I_free := Finset.mem_powerset.mp hJ
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ_sum_lt J hJ_sub, ?_, ?_⟩
          · intro C hc_cyc
            by_cases hCJ : C ∈ J ∪ J_forced
            · left; rw [hbi_A J hJ_sub]; exact Finset.subset_biUnion_of_mem id hCJ
            · right; rw [hbi_A J hJ_sub]
              refine Finset.disjoint_left.mpr fun y hyC hyU ↦ ?_
              obtain ⟨C', hC'J, hyC'⟩ := Finset.mem_biUnion.mp hyU
              have hc' : C' ∈ permCycles x.perm := by
                rcases Finset.mem_union.mp hC'J with h | h
                · exact (Finset.mem_filter.mp (hJ_sub h)).1
                · exact (Finset.mem_filter.mp h).1
              exact Finset.disjoint_left.mp
                (disjoint_of_mem_permCycles hc_cyc hc' (fun hcc' ↦ hCJ (hcc' ▸ hC'J))) hyC hyC'
          · intro C hc_cyc hsub
            rw [hbi_A J hJ_sub] at hsub
            obtain ⟨y, hyC⟩ := nonempty_of_mem_permCycles hc_cyc
            obtain ⟨C', hC'J, hyC'⟩ := Finset.mem_biUnion.mp (hsub hyC)
            have hc' : C' ∈ permCycles x.perm := by
              rcases Finset.mem_union.mp hC'J with h | h
              · exact (Finset.mem_filter.mp (hJ_sub h)).1
              · exact (Finset.mem_filter.mp h).1
            have hcc' : C = C' :=
              (eq_permCycleOfElem_of_mem hc_cyc hyC).trans
                (eq_permCycleOfElem_of_mem hc' hyC').symm
            subst hcc'
            rcases Finset.mem_union.mp hC'J with h | h
            · obtain ⟨_, hClt, hCwt⟩ := Finset.mem_filter.mp (hJ_sub h)
              rw [hsum_u_init C hClt]; exact hCwt
            · obtain ⟨_, hnd⟩ := Finset.mem_filter.mp h
              exact (hforced_ok C hc_cyc hnd).2
        · intro A₀ hA₀
          obtain ⟨_, hpart, _⟩ := (Finset.mem_filter.mp hA₀).2
          ext u₀; simp only [mkA₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            J_forced]
          refine ⟨?_, ?_⟩
          · rintro ⟨C, (⟨hc_cyc, hsub, _⟩ | ⟨hc_cyc, hndB⟩), hu₀C⟩
            · have hu₀_map : initEmb n hn u₀ ∈ A₀.map (initEmb n hn) := by
                rcases Finset.mem_union.mp (hsub hu₀C) with hm | hb
                · exact hm
                · exact absurd hb
                    (Finset.disjoint_left.mp (disjoint_map_initEmb_of_subset_pair hn {u₀} hB)
                      (by simp))
              exact ((mem_map_initEmb_iff hn A₀ (initEmb n hn u₀)).mp hu₀_map).2
            · rcases hpart C hc_cyc with hsub | hdisj
              · have hu₀_map : initEmb n hn u₀ ∈ A₀.map (initEmb n hn) := by
                  rcases Finset.mem_union.mp (hsub hu₀C) with hm | hb
                  · exact hm
                  · exact absurd hb
                      (Finset.disjoint_left.mp (disjoint_map_initEmb_of_subset_pair hn {u₀} hB)
                        (by simp))
                exact ((mem_map_initEmb_iff hn A₀ (initEmb n hn u₀)).mp hu₀_map).2
              · exact absurd (Finset.disjoint_of_subset_right Finset.subset_union_right hdisj) hndB
          · intro hu₀A
            let C := permCycleOfElem x.perm (initEmb n hn u₀)
            have hc_cyc : C ∈ permCycles x.perm := permCycleOfElem_mem_permCycles _ _
            have hu₀C : initEmb n hn u₀ ∈ C := self_mem_permCycleOfElem _ _
            have hsub : C ⊆ A₀.map (initEmb n hn) ∪ B := by
              rcases hpart C hc_cyc with hs | hd
              · exact hs
              · exact absurd (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hu₀A))
                  (Finset.disjoint_left.mp hd hu₀C)
            by_cases hdisjB : Disjoint C B
            · exact ⟨C, Or.inl ⟨hc_cyc, hsub, hdisjB⟩, hu₀C⟩
            · exact ⟨C, Or.inr ⟨hc_cyc, hdisjB⟩, hu₀C⟩
        · intro J hJ
          have hJ_sub : J ⊆ I_free := Finset.mem_powerset.mp hJ
          ext C; simp only [Finset.mem_filter]
          refine ⟨fun ⟨hc_cyc, hsub, hdisjB⟩ ↦ ?_, fun hCJ ↦ ?_⟩
          · rw [hbi_A J hJ_sub] at hsub
            obtain ⟨y, hyC⟩ := nonempty_of_mem_permCycles hc_cyc
            obtain ⟨C', hC'J, hyC'⟩ := Finset.mem_biUnion.mp (hsub hyC)
            have hc' : C' ∈ permCycles x.perm := by
              rcases Finset.mem_union.mp hC'J with h | h
              · exact (Finset.mem_filter.mp (hJ_sub h)).1
              · exact (Finset.mem_filter.mp h).1
            have hcc' : C = C' :=
              (eq_permCycleOfElem_of_mem hc_cyc hyC).trans
                (eq_permCycleOfElem_of_mem hc' hyC').symm
            subst hcc'
            rcases Finset.mem_union.mp hC'J with h | h
            · exact h
            · exact absurd (Finset.mem_filter.mp h).2 (not_not.mpr hdisjB)
          · have hCi := hJ_sub hCJ
            obtain ⟨hc_cyc, hClt, _⟩ := Finset.mem_filter.mp hCi
            refine ⟨hc_cyc, ?_, ?_⟩
            · rw [hbi_A J hJ_sub]
              exact Finset.subset_biUnion_of_mem id (Finset.mem_union_left _ hCJ)
            · exact Finset.disjoint_left.mpr fun y hyC hyB ↦
                Finset.disjoint_left.mp hdisj_IJ hCi
                  (Finset.mem_filter.mpr ⟨hc_cyc, Finset.not_disjoint_iff.mpr ⟨y, hyC, hyB⟩⟩)
        · intro A₀ hA₀
          obtain ⟨_, hpart, _⟩ := (Finset.mem_filter.mp hA₀).2
          have hdisj_AB : Disjoint
              ((permCycles x.perm).filter fun C ↦ C ⊆ A₀.map (initEmb n hn) ∪ B ∧ Disjoint C B)
              J_forced :=
            Finset.disjoint_left.mpr fun C h1 h2 ↦
              (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.2
          rw [← Finset.card_union_of_disjoint hdisj_AB]
          refine congr_arg (fun S : Finset (Finset (Fin n)) ↦ (-1 : ℤ) ^ #S) ?_
          ext C; simp only [Finset.mem_filter, Finset.mem_union, J_forced]
          refine ⟨fun ⟨hc_cyc, hsub⟩ ↦ by
              by_cases hd : Disjoint C B
              · exact Or.inl ⟨hc_cyc, hsub, hd⟩
              · exact Or.inr ⟨hc_cyc, hd⟩,
            fun h ↦ h.elim (fun ⟨hc, hs, _⟩ ↦ ⟨hc, hs⟩) (fun ⟨hc, hnd⟩ ↦ ⟨hc, by
              rcases hpart C hc with hs | hd
              · exact hs
              · exact absurd (Finset.disjoint_of_subset_right Finset.subset_union_right hd) hnd⟩)⟩
      rw [hsum_J]
      simp_rw [pow_add, ← Finset.sum_mul]
      by_cases hIf : I_free = ∅
      · simp only [hIf, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
          one_mul]
        split
        · rfl
        · rename_i hnot
          exfalso; apply hnot; refine ⟨hforced_ok, fun C hc_cyc hClt ↦ ?_⟩
          by_contra hle
          have hmem : C ∈ I_free := Finset.mem_filter.mpr ⟨hc_cyc, hClt, Nat.not_lt.mp hle⟩
          rw [hIf] at hmem; exact Finset.notMem_empty C hmem
      · have halt : (∑ J ∈ I_free.powerset, (-1 : ℤ) ^ #J) = 0 := by
          simpa using (Finset.sum_powerset_neg_one_pow_card_of_nonempty
            (Finset.nonempty_iff_ne_empty.mpr hIf))
        rw [halt, zero_mul]
        split
        · rename_i hok
          exfalso
          obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hIf
          obtain ⟨hc_cyc, hClt, hCwt⟩ := Finset.mem_filter.mp hC
          exact Nat.not_lt.mpr hCwt (hok.2 C hc_cyc hClt)
        · rfl
    · rw [ite_eq_right (fun h ↦ hforced_ok h.1)]
      refine Finset.sum_eq_zero fun A₀ hA₀ ↦ ?_
      exfalso; apply hforced_ok
      obtain ⟨_, hpart, hwt⟩ := (Finset.mem_filter.mp hA₀).2
      intro C hc_cyc hnd
      obtain ⟨y, hyC, hyB⟩ := Finset.not_disjoint_iff.mp hnd
      have hsub : C ⊆ A₀.map (initEmb n hn) ∪ B := by
        rcases hpart C hc_cyc with hs | hd
        · exact hs
        · exact absurd (Finset.mem_union_right _ hyB) (Finset.disjoint_left.mp hd hyC)
      refine ⟨fun j hjC ↦ ?_, hwt C hc_cyc hsub⟩
      rcases Finset.mem_union.mp (hsub hjC) with hjA | hjB
      · left; exact ((mem_map_initEmb_iff hn A₀ j).mp hjA).1
      · right; exact hjB
  rw [hinner]

end BlockExpansion

end Combinatorics

end Papers.arxiv_2303_04113
