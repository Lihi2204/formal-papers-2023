module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Weak Compositions, Pairing Involutions, and Support Decompositions

Combinatorial foundations for N. Belousov, S. Derkachov, S. Kharchev, and S. Khoroshkin,
*Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`).

## Main declarations

- **Weak compositions of `K` into `n` parts**:
  `Papers.arxiv_2303_07350.weakCompositions`,
  `Papers.arxiv_2303_07350.weakCompositions_def`,
  `Papers.arxiv_2303_07350.mem_weakCompositions`,
  `Papers.arxiv_2303_07350.weakCompositions_zero_right`,
  `Papers.arxiv_2303_07350.weakCompositions_zero_left_zero`,
  `Papers.arxiv_2303_07350.weakCompositions_zero_left_succ`,
  `Papers.arxiv_2303_07350.weakCompositions_one`,
  `Papers.arxiv_2303_07350.comp_perm_mem_weakCompositions`,
  `Papers.arxiv_2303_07350.sum_weakCompositions_comp_perm`,
  `Papers.arxiv_2303_07350.sum_weakCompositions_filter_le_coord`,
  `Papers.arxiv_2303_07350.weakCompositions_filter_le_coord_eq_empty`.
- **Pairing sets and involutive bijections for diagonal residue cancellation**:
  `Papers.arxiv_2303_07350.groupI`, `Papers.arxiv_2303_07350.groupI_def`,
  `Papers.arxiv_2303_07350.mem_groupI`,
  `Papers.arxiv_2303_07350.groupII`, `Papers.arxiv_2303_07350.groupII_def`,
  `Papers.arxiv_2303_07350.mem_groupII`,
  `Papers.arxiv_2303_07350.swapShift`, `Papers.arxiv_2303_07350.swapShift_def`,
  `Papers.arxiv_2303_07350.swapShift_apply_left`,
  `Papers.arxiv_2303_07350.swapShift_apply_right`,
  `Papers.arxiv_2303_07350.swapShift_apply_of_ne`,
  `Papers.arxiv_2303_07350.disjoint_groupI_groupII`,
  `Papers.arxiv_2303_07350.swapShift_mem_groupII_of_mem_groupI`,
  `Papers.arxiv_2303_07350.swapShift_mem_groupI_of_mem_groupII`,
  `Papers.arxiv_2303_07350.swapShift_involutive_of_mem_groupI`,
  `Papers.arxiv_2303_07350.swapShift_involutive_of_mem_groupII`,
  `Papers.arxiv_2303_07350.phiEquiv`, `Papers.arxiv_2303_07350.psiEquiv`,
  `Papers.arxiv_2303_07350.sum_weakCompositions_eq_sum_groupI_add_rest`,
  `Papers.arxiv_2303_07350.not_mem_groupI_iff`,
  `Papers.arxiv_2303_07350.not_mem_groupII_iff`,
  `Papers.arxiv_2303_07350.unique_zero_idx_of_mem_groupI`,
  `Papers.arxiv_2303_07350.unique_zero_idx_of_mem_groupII`.
- **Support stratification and low-degree kernel-identity reductions**:
  `Papers.arxiv_2303_07350.compSupport`, `Papers.arxiv_2303_07350.compSupport_def`,
  `Papers.arxiv_2303_07350.mem_compSupport`,
  `Papers.arxiv_2303_07350.card_compSupport_le_of_mem_weakCompositions`,
  `Papers.arxiv_2303_07350.sum_weakCompositions_by_support`,
  `Papers.arxiv_2303_07350.sum_weakCompositions_by_support_of_pos`,
  `Papers.arxiv_2303_07350.sum_weakCompositions_compSupport`,
  `Papers.arxiv_2303_07350.weakCompositionsOneEquivPowersetCard`,
  `Papers.arxiv_2303_07350.weakCompositionsTwoEquivPowersetCard`,
  `Papers.arxiv_2303_07350.sum_weakCompositions_one_right`,
  `Papers.arxiv_2303_07350.sum_weakCompositions_two_right`.

## Source correspondence

Source file: `main.tex`:

- `\label{I3}`: `Papers.arxiv_2303_07350.weakCompositions` and weak-composition API.
- `\label{lemmap1}` (part 1): `Papers.arxiv_2303_07350.groupI`,
  `Papers.arxiv_2303_07350.groupII`, `Papers.arxiv_2303_07350.swapShift`,
  `Papers.arxiv_2303_07350.phiEquiv`, `Papers.arxiv_2303_07350.psiEquiv`,
  `Papers.arxiv_2303_07350.sum_weakCompositions_eq_sum_groupI_add_rest`, and vanishing-index
  lemmas.
- `\label{A1}`, `\label{A3}`: `Papers.arxiv_2303_07350.compSupport`,
  `Papers.arxiv_2303_07350.sum_weakCompositions_by_support`,
  `Papers.arxiv_2303_07350.weakCompositionsOneEquivPowersetCard`, and
  `Papers.arxiv_2303_07350.weakCompositionsTwoEquivPowersetCard`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2303_07350

/-! ### Weak compositions of `K` into `n` parts -/

/-- The finite set of weak compositions of `K` into `n` nonnegative parts, represented as
functions `k : Fin n → ℕ` summing to `K`. -/
def weakCompositions (n K : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun (_ : Fin n) ↦ Finset.range (K + 1)).filter fun k ↦ ∑ i, k i = K

/-- Definitional unfolding of `Papers.arxiv_2303_07350.weakCompositions`. -/
theorem weakCompositions_def (n K : ℕ) :
    weakCompositions n K =
      (Fintype.piFinset fun (_ : Fin n) ↦ Finset.range (K + 1)).filter fun k ↦ ∑ i, k i = K :=
  rfl

/-- Membership in `weakCompositions n K` is characterized solely by `∑ i, k i = K`. -/
@[simp, grind =]
theorem mem_weakCompositions {n K : ℕ} {k : Fin n → ℕ} :
    k ∈ weakCompositions n K ↔ ∑ i, k i = K := by
  simp only [weakCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : k i ≤ ∑ j, k j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The unique weak composition of `0` into `n` parts is the zero tuple. -/
@[simp]
theorem weakCompositions_zero_right (n : ℕ) : weakCompositions n 0 = {0} := by
  ext k
  simp [Finset.sum_eq_zero_iff, funext_iff]

/-- The unique weak composition of `0` into `0` parts is `Fin.elim0`. -/
theorem weakCompositions_zero_left_zero : weakCompositions 0 0 = {Fin.elim0} := by
  ext k
  simp [Subsingleton.elim (0 : Fin 0 → ℕ) Fin.elim0, Subsingleton.elim k Fin.elim0]

/-- There are no weak compositions of `K + 1` into `0` parts. -/
@[simp]
theorem weakCompositions_zero_left_succ (K : ℕ) : weakCompositions 0 (K + 1) = ∅ := by
  ext k
  simp

/-- The unique weak composition of `K` into `1` part is the constant tuple `fun _ ↦ K`. -/
@[simp]
theorem weakCompositions_one (K : ℕ) : weakCompositions 1 K = {fun _ ↦ K} := by
  ext k
  simp only [mem_weakCompositions, Fin.sum_univ_one, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h], fun h ↦ by simp [h]⟩

/-- Weak compositions are invariant under permuting coordinates by `σ : Equiv.Perm (Fin n)`. -/
theorem comp_perm_mem_weakCompositions {n K : ℕ} (σ : Equiv.Perm (Fin n)) {k : Fin n → ℕ} :
    k ∘ σ ∈ weakCompositions n K ↔ k ∈ weakCompositions n K := by
  simp only [mem_weakCompositions, Function.comp_apply]
  rw [Fintype.sum_equiv σ (fun i ↦ k (σ i)) k fun _ ↦ rfl]

/-- Summing a function over `weakCompositions n K` is invariant under permuting coordinates by
`σ : Equiv.Perm (Fin n)`. -/
theorem sum_weakCompositions_comp_perm {M : Type*} [AddCommMonoid M]
    (n K : ℕ) (σ : Equiv.Perm (Fin n)) (f : (Fin n → ℕ) → M) :
    ∑ k ∈ weakCompositions n K, f (k ∘ σ) = ∑ k ∈ weakCompositions n K, f k := by
  refine Finset.sum_bij (fun k _ ↦ k ∘ σ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    exact (comp_perm_mem_weakCompositions σ).mpr hk
  · intro k₁ _ k₂ _ h
    funext i
    have hi := congrFun h (σ.symm i)
    simpa using hi
  · intro k hk
    refine ⟨k ∘ σ.symm, (comp_perm_mem_weakCompositions σ.symm).mpr hk, ?_⟩
    funext i
    simp

/-- Filtering `weakCompositions n K` by `p ≤ k i₀` (when `p ≤ K`) reindexes onto
`weakCompositions n (K - p)` by shifting coordinate `i₀` by `p`. -/
theorem sum_weakCompositions_filter_le_coord {M : Type*} [AddCommMonoid M]
    {n K p : ℕ} (i₀ : Fin n) (hp : p ≤ K) (f : (Fin n → ℕ) → M) :
    ∑ k ∈ (weakCompositions n K).filter (fun k ↦ p ≤ k i₀), f k =
      ∑ k ∈ weakCompositions n (K - p), f (Function.update k i₀ (k i₀ + p)) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ Function.update k i₀ (k i₀ + p)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [mem_weakCompositions] at hk
    rw [Finset.mem_filter, mem_weakCompositions]
    refine ⟨?_, by simp⟩
    rw [Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
    have hadd := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
    omega
  · intro k₁ _ k₂ _ h
    funext i
    by_cases hi : i = i₀
    · subst hi
      have h0 := congrFun h i
      simp only [Function.update_self] at h0
      omega
    · have h0 := congrFun h i
      simpa [Function.update_of_ne hi] using h0
  · intro k hk
    rw [Finset.mem_filter, mem_weakCompositions] at hk
    rcases hk with ⟨hsum, hle⟩
    refine ⟨Function.update k i₀ (k i₀ - p), mem_weakCompositions.mpr ?_, ?_⟩
    · rw [Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
      have hadd := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
      omega
    · funext i
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self]
        omega
      · simp [Function.update_of_ne hi]

/-- No weak composition of `K` can have a coordinate `k i₀ ≥ p` when `K < p`. -/
theorem weakCompositions_filter_le_coord_eq_empty {n K p : ℕ} (i₀ : Fin n) (hp : K < p) :
    (weakCompositions n K).filter (fun k ↦ p ≤ k i₀) = ∅ := by
  ext k
  simp only [Finset.mem_filter, mem_weakCompositions, Finset.notMem_empty, iff_false, not_and]
  intro hsum hle
  have hsingle : k i₀ ≤ ∑ i, k i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  omega

/-! ### Pairing sets `groupI`, `groupII` and involutive bijections `phiEquiv`, `psiEquiv` -/

/-- The first pairing group `I_p` of weak compositions `k ∈ weakCompositions n K` satisfying
`(k i₂ : ℤ) - (k i₁ : ℤ) + 1 ≤ p ≤ (k i₂ : ℤ)`. -/
def groupI (n K : ℕ) (i₁ i₂ : Fin n) (p : ℤ) : Finset (Fin n → ℕ) :=
  (weakCompositions n K).filter fun k ↦ (k i₂ : ℤ) - (k i₁ : ℤ) + 1 ≤ p ∧ p ≤ (k i₂ : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2303_07350.groupI`. -/
theorem groupI_def (n K : ℕ) (i₁ i₂ : Fin n) (p : ℤ) :
    groupI n K i₁ i₂ p =
      (weakCompositions n K).filter fun k ↦ (k i₂ : ℤ) - (k i₁ : ℤ) + 1 ≤ p ∧ p ≤ (k i₂ : ℤ) :=
  rfl

/-- Membership characterization for `groupI n K i₁ i₂ p`. -/
@[simp, grind =]
theorem mem_groupI {n K : ℕ} {i₁ i₂ : Fin n} {p : ℤ} {k : Fin n → ℕ} :
    k ∈ groupI n K i₁ i₂ p ↔
      ∑ i, k i = K ∧ (k i₂ : ℤ) - (k i₁ : ℤ) + 1 ≤ p ∧ p ≤ (k i₂ : ℤ) := by
  simp only [groupI, Finset.mem_filter, mem_weakCompositions]

/-- The second pairing group `II_p` of weak compositions `k ∈ weakCompositions n K` satisfying
`-(k i₁ : ℤ) ≤ p ≤ (k i₂ : ℤ) - (k i₁ : ℤ) - 1`. -/
def groupII (n K : ℕ) (i₁ i₂ : Fin n) (p : ℤ) : Finset (Fin n → ℕ) :=
  (weakCompositions n K).filter fun k ↦ -(k i₁ : ℤ) ≤ p ∧ p ≤ (k i₂ : ℤ) - (k i₁ : ℤ) - 1

/-- Definitional unfolding of `Papers.arxiv_2303_07350.groupII`. -/
theorem groupII_def (n K : ℕ) (i₁ i₂ : Fin n) (p : ℤ) :
    groupII n K i₁ i₂ p =
      (weakCompositions n K).filter fun k ↦
        -(k i₁ : ℤ) ≤ p ∧ p ≤ (k i₂ : ℤ) - (k i₁ : ℤ) - 1 :=
  rfl

/-- Membership characterization for `groupII n K i₁ i₂ p`. -/
@[simp, grind =]
theorem mem_groupII {n K : ℕ} {i₁ i₂ : Fin n} {p : ℤ} {k : Fin n → ℕ} :
    k ∈ groupII n K i₁ i₂ p ↔
      ∑ i, k i = K ∧ -(k i₁ : ℤ) ≤ p ∧ p ≤ (k i₂ : ℤ) - (k i₁ : ℤ) - 1 := by
  simp only [groupII, Finset.mem_filter, mem_weakCompositions]

/-- The swap-and-shift map `(k i₁, k i₂) ↦ ((k i₂ : ℤ) - p, (k i₁ : ℤ) + p)` on weak
compositions, preserving all other coordinates. -/
def swapShift {n : ℕ} (i₁ i₂ : Fin n) (p : ℤ) (k : Fin n → ℕ) : Fin n → ℕ :=
  Function.update (Function.update k i₁ ((k i₂ : ℤ) - p).toNat) i₂ ((k i₁ : ℤ) + p).toNat

/-- Definitional unfolding of `Papers.arxiv_2303_07350.swapShift`. -/
theorem swapShift_def {n : ℕ} (i₁ i₂ : Fin n) (p : ℤ) (k : Fin n → ℕ) :
    swapShift i₁ i₂ p k =
      Function.update (Function.update k i₁ ((k i₂ : ℤ) - p).toNat) i₂ ((k i₁ : ℤ) + p).toNat :=
  rfl

@[simp, grind =]
theorem swapShift_apply_left {n : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (p : ℤ) (k : Fin n → ℕ) :
    swapShift i₁ i₂ p k i₁ = ((k i₂ : ℤ) - p).toNat := by
  simp [swapShift, Function.update_of_ne hi]

@[simp, grind =]
theorem swapShift_apply_right {n : ℕ} (i₁ i₂ : Fin n) (p : ℤ) (k : Fin n → ℕ) :
    swapShift i₁ i₂ p k i₂ = ((k i₁ : ℤ) + p).toNat := by
  simp [swapShift]

@[simp, grind =]
theorem swapShift_apply_of_ne {n : ℕ} {i₁ i₂ j : Fin n} (hj₁ : j ≠ i₁) (hj₂ : j ≠ i₂)
    (p : ℤ) (k : Fin n → ℕ) :
    swapShift i₁ i₂ p k j = k j := by
  simp [swapShift, Function.update_of_ne hj₁, Function.update_of_ne hj₂]

/-- The sets `groupI n K i₁ i₂ p` and `groupII n K i₁ i₂ p` are disjoint. -/
theorem disjoint_groupI_groupII (n K : ℕ) (i₁ i₂ : Fin n) (p : ℤ) :
    Disjoint (groupI n K i₁ i₂ p) (groupII n K i₁ i₂ p) := by
  rw [Finset.disjoint_left]
  intro k hkI hkII
  rw [mem_groupI] at hkI
  rw [mem_groupII] at hkII
  omega

private theorem sum_swapShift_eq {n : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) {p : ℤ} {k : Fin n → ℕ}
    (h₁ : 0 ≤ (k i₂ : ℤ) - p) (h₂ : 0 ≤ (k i₁ : ℤ) + p) :
    ∑ i, swapShift i₁ i₂ p k i = ∑ i, k i := by
  have hi₁ : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i₁⟩
  calc
    ∑ i, swapShift i₁ i₂ p k i
      = ((k i₁ : ℤ) + p).toNat +
          ∑ i ∈ Finset.univ.erase i₂, Function.update k i₁ ((k i₂ : ℤ) - p).toNat i := by
          simp only [swapShift, Finset.sum_update_of_mem (Finset.mem_univ i₂),
            Finset.sdiff_singleton_eq_erase]
    _ = ((k i₁ : ℤ) + p).toNat + (((k i₂ : ℤ) - p).toNat +
          ∑ i ∈ (Finset.univ.erase i₂).erase i₁, k i) := by
          rw [Finset.sum_update_of_mem hi₁, Finset.sdiff_singleton_eq_erase]
    _ = k i₂ + (k i₁ + ∑ i ∈ (Finset.univ.erase i₂).erase i₁, k i) := by
          omega
    _ = k i₂ + ∑ i ∈ Finset.univ.erase i₂, k i := by
          rw [Finset.add_sum_erase (Finset.univ.erase i₂) k hi₁]
    _ = ∑ i, k i := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₂)

private theorem swapShift_involutive_aux {n : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) {p : ℤ}
    {k : Fin n → ℕ} (h₁ : 0 ≤ (k i₂ : ℤ) - p) (h₂ : 0 ≤ (k i₁ : ℤ) + p) :
    swapShift i₁ i₂ p (swapShift i₁ i₂ p k) = k := by
  funext j
  by_cases hj₁ : j = i₁
  · subst hj₁
    simp only [swapShift_apply_left hi, swapShift_apply_right]
    omega
  · by_cases hj₂ : j = i₂
    · subst hj₂
      simp only [swapShift_apply_right, swapShift_apply_left hi]
      omega
    · simp [hj₁, hj₂]

/-- When `i₁ ≠ i₂`, `swapShift i₁ i₂ p` maps `groupI n K i₁ i₂ p` into `groupII n K i₁ i₂ p`. -/
theorem swapShift_mem_groupII_of_mem_groupI {n K : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    {p : ℤ} {k : Fin n → ℕ} (hk : k ∈ groupI n K i₁ i₂ p) :
    swapShift i₁ i₂ p k ∈ groupII n K i₁ i₂ p := by
  rw [mem_groupI] at hk
  rcases hk with ⟨hsum, hlo, hhi⟩
  have h₁ : 0 ≤ (k i₂ : ℤ) - p := by omega
  have h₂ : 0 ≤ (k i₁ : ℤ) + p := by omega
  rw [mem_groupII]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_swapShift_eq hi h₁ h₂, hsum]
  · simp only [swapShift_apply_left hi]
    omega
  · simp only [swapShift_apply_left hi, swapShift_apply_right]
    omega

/-- When `i₁ ≠ i₂`, `swapShift i₁ i₂ p` maps `groupII n K i₁ i₂ p` into `groupI n K i₁ i₂ p`. -/
theorem swapShift_mem_groupI_of_mem_groupII {n K : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    {p : ℤ} {k : Fin n → ℕ} (hk : k ∈ groupII n K i₁ i₂ p) :
    swapShift i₁ i₂ p k ∈ groupI n K i₁ i₂ p := by
  rw [mem_groupII] at hk
  rcases hk with ⟨hsum, hlo, hhi⟩
  have h₁ : 0 ≤ (k i₂ : ℤ) - p := by omega
  have h₂ : 0 ≤ (k i₁ : ℤ) + p := by omega
  rw [mem_groupI]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_swapShift_eq hi h₁ h₂, hsum]
  · simp only [swapShift_apply_left hi, swapShift_apply_right]
    omega
  · simp only [swapShift_apply_right]
    omega

/-- When `i₁ ≠ i₂`, `swapShift i₁ i₂ p` is an involution on `groupI n K i₁ i₂ p`. -/
theorem swapShift_involutive_of_mem_groupI {n K : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    {p : ℤ} {k : Fin n → ℕ} (hk : k ∈ groupI n K i₁ i₂ p) :
    swapShift i₁ i₂ p (swapShift i₁ i₂ p k) = k := by
  rw [mem_groupI] at hk
  exact swapShift_involutive_aux hi (by omega) (by omega)

/-- When `i₁ ≠ i₂`, `swapShift i₁ i₂ p` is an involution on `groupII n K i₁ i₂ p`. -/
theorem swapShift_involutive_of_mem_groupII {n K : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    {p : ℤ} {k : Fin n → ℕ} (hk : k ∈ groupII n K i₁ i₂ p) :
    swapShift i₁ i₂ p (swapShift i₁ i₂ p k) = k := by
  rw [mem_groupII] at hk
  exact swapShift_involutive_aux hi (by omega) (by omega)

/-- The bijection `φ_p : I_p ≃ II_p` given by `swapShift i₁ i₂ p`. -/
def phiEquiv (n K : ℕ) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (p : ℤ) :
    {k // k ∈ groupI n K i₁ i₂ p} ≃ {k // k ∈ groupII n K i₁ i₂ p} where
  toFun k := ⟨swapShift i₁ i₂ p k.1, swapShift_mem_groupII_of_mem_groupI hi k.2⟩
  invFun k := ⟨swapShift i₁ i₂ p k.1, swapShift_mem_groupI_of_mem_groupII hi k.2⟩
  left_inv k := Subtype.ext (swapShift_involutive_of_mem_groupI hi k.2)
  right_inv k := Subtype.ext (swapShift_involutive_of_mem_groupII hi k.2)

@[simp]
theorem coe_phiEquiv (n K : ℕ) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (p : ℤ)
    (k : {k // k ∈ groupI n K i₁ i₂ p}) :
    (phiEquiv n K hi p k : Fin n → ℕ) = swapShift i₁ i₂ p k.1 :=
  rfl

@[simp]
theorem coe_phiEquiv_symm (n K : ℕ) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (p : ℤ)
    (k : {k // k ∈ groupII n K i₁ i₂ p}) :
    ((phiEquiv n K hi p).symm k : Fin n → ℕ) = swapShift i₁ i₂ p k.1 :=
  rfl

/-- The inverse bijection `ψ_p : II_p ≃ I_p`, given by `(phiEquiv n K hi p).symm` and
represented by the same `swapShift i₁ i₂ p` formula. -/
def psiEquiv (n K : ℕ) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (p : ℤ) :
    {k // k ∈ groupII n K i₁ i₂ p} ≃ {k // k ∈ groupI n K i₁ i₂ p} :=
  (phiEquiv n K hi p).symm

/-- Definitional unfolding of `Papers.arxiv_2303_07350.psiEquiv`. -/
theorem psiEquiv_def (n K : ℕ) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (p : ℤ) :
    psiEquiv n K hi p = (phiEquiv n K hi p).symm :=
  rfl

@[simp]
theorem coe_psiEquiv (n K : ℕ) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (p : ℤ)
    (k : {k // k ∈ groupII n K i₁ i₂ p}) :
    (psiEquiv n K hi p k : Fin n → ℕ) = swapShift i₁ i₂ p k.1 :=
  rfl

@[simp]
theorem coe_psiEquiv_symm (n K : ℕ) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (p : ℤ)
    (k : {k // k ∈ groupI n K i₁ i₂ p}) :
    ((psiEquiv n K hi p).symm k : Fin n → ℕ) = swapShift i₁ i₂ p k.1 :=
  rfl

/-- Grouping a sum over `weakCompositions n K` into paired terms `k ∈ groupI` with
`swapShift i₁ i₂ p k ∈ groupII`, plus the remaining terms outside `groupI ∪ groupII`. -/
theorem sum_weakCompositions_eq_sum_groupI_add_rest {M : Type*} [AddCommMonoid M]
    (n K : ℕ) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (p : ℤ) (f : (Fin n → ℕ) → M) :
    ∑ k ∈ weakCompositions n K, f k =
      ∑ k ∈ groupI n K i₁ i₂ p, (f k + f (swapShift i₁ i₂ p k)) +
        ∑ k ∈ (weakCompositions n K) \ (groupI n K i₁ i₂ p ∪ groupII n K i₁ i₂ p), f k := by
  have hsub : groupI n K i₁ i₂ p ∪ groupII n K i₁ i₂ p ⊆ weakCompositions n K := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · rw [mem_groupI] at hk
      exact mem_weakCompositions.mpr hk.1
    · rw [mem_groupII] at hk
      exact mem_weakCompositions.mpr hk.1
  have hpart := (Finset.sum_sdiff hsub (f := f)).symm
  rw [Finset.sum_union (disjoint_groupI_groupII n K i₁ i₂ p)] at hpart
  have hbij :
      ∑ k ∈ groupII n K i₁ i₂ p, f k =
        ∑ k ∈ groupI n K i₁ i₂ p, f (swapShift i₁ i₂ p k) := by
    refine (Finset.sum_bij (fun k _ ↦ swapShift i₁ i₂ p k) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro k hk
      exact swapShift_mem_groupII_of_mem_groupI hi hk
    · intro k₁ hk₁ k₂ hk₂ h
      calc
        k₁ = swapShift i₁ i₂ p (swapShift i₁ i₂ p k₁) :=
          (swapShift_involutive_of_mem_groupI hi hk₁).symm
        _ = swapShift i₁ i₂ p (swapShift i₁ i₂ p k₂) := by rw [h]
        _ = k₂ := swapShift_involutive_of_mem_groupI hi hk₂
    · intro k hk
      exact ⟨swapShift i₁ i₂ p k, swapShift_mem_groupI_of_mem_groupII hi hk,
        swapShift_involutive_of_mem_groupII hi hk⟩
  rw [hbij, ← Finset.sum_add_distrib] at hpart
  rw [hpart, add_comm (∑ k ∈ _ \ _, f k)]

/-- A weak composition `k ∈ weakCompositions n K` lies outside `groupI n K i₁ i₂ p` if and only
if every `r < k i₁` satisfies `(r : ℤ) - (k i₂ : ℤ) + p ≠ 0`. -/
theorem not_mem_groupI_iff {n K : ℕ} {i₁ i₂ : Fin n} {p : ℤ} {k : Fin n → ℕ}
    (hk : k ∈ weakCompositions n K) :
    k ∉ groupI n K i₁ i₂ p ↔ ∀ r < k i₁, (r : ℤ) - (k i₂ : ℤ) + p ≠ 0 := by
  rw [mem_weakCompositions] at hk
  rw [mem_groupI]
  constructor
  · intro hnot r hr hzero
    apply hnot
    refine ⟨hk, ?_, ?_⟩ <;> omega
  · intro hall ⟨_, hlo, hhi⟩
    exact hall ((k i₂ : ℤ) - p).toNat (by omega) (by omega)

/-- A weak composition `k ∈ weakCompositions n K` lies outside `groupII n K i₁ i₂ p` if and only
if every `r < k i₂` satisfies `(r : ℤ) - (k i₁ : ℤ) - p ≠ 0`. -/
theorem not_mem_groupII_iff {n K : ℕ} {i₁ i₂ : Fin n} {p : ℤ} {k : Fin n → ℕ}
    (hk : k ∈ weakCompositions n K) :
    k ∉ groupII n K i₁ i₂ p ↔ ∀ r < k i₂, (r : ℤ) - (k i₁ : ℤ) - p ≠ 0 := by
  rw [mem_weakCompositions] at hk
  rw [mem_groupII]
  constructor
  · intro hnot r hr hzero
    apply hnot
    refine ⟨hk, ?_, ?_⟩ <;> omega
  · intro hall ⟨_, hlo, hhi⟩
    exact hall ((k i₁ : ℤ) + p).toNat (by omega) (by omega)

/-- For `k ∈ groupI n K i₁ i₂ p`, the unique index `r < k i₁` with `(r : ℤ) - (k i₂ : ℤ) + p = 0`
is `((k i₂ : ℤ) - p).toNat`. -/
theorem unique_zero_idx_of_mem_groupI {n K : ℕ} {i₁ i₂ : Fin n} {p : ℤ} {k : Fin n → ℕ}
    (hk : k ∈ groupI n K i₁ i₂ p) {r : ℕ} :
    (r < k i₁ ∧ (r : ℤ) - (k i₂ : ℤ) + p = 0) ↔ r = ((k i₂ : ℤ) - p).toNat := by
  rw [mem_groupI] at hk
  rcases hk with ⟨_, hlo, hhi⟩
  constructor
  · rintro ⟨_, hzero⟩
    omega
  · rintro rfl
    exact ⟨by omega, by omega⟩

/-- For `k ∈ groupII n K i₁ i₂ p`, the unique index `r < k i₂` with
`(r : ℤ) - (k i₁ : ℤ) - p = 0` is `((k i₁ : ℤ) + p).toNat`. -/
theorem unique_zero_idx_of_mem_groupII {n K : ℕ} {i₁ i₂ : Fin n} {p : ℤ} {k : Fin n → ℕ}
    (hk : k ∈ groupII n K i₁ i₂ p) {r : ℕ} :
    (r < k i₂ ∧ (r : ℤ) - (k i₁ : ℤ) - p = 0) ↔ r = ((k i₁ : ℤ) + p).toNat := by
  rw [mem_groupII] at hk
  rcases hk with ⟨_, hlo, hhi⟩
  constructor
  · rintro ⟨_, hzero⟩
    omega
  · rintro rfl
    exact ⟨by omega, by omega⟩

/-! ### Support decomposition for kernel-identity limits -/

/-- The support `{i : Fin n | k i ≠ 0}` of a weak composition `k : Fin n → ℕ`. -/
def compSupport {n : ℕ} (k : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ k i ≠ 0

/-- Definitional unfolding of `Papers.arxiv_2303_07350.compSupport`. -/
theorem compSupport_def {n : ℕ} (k : Fin n → ℕ) :
    compSupport k = Finset.univ.filter fun i ↦ k i ≠ 0 :=
  rfl

/-- Membership characterization for `compSupport k`. -/
@[simp, grind =]
theorem mem_compSupport {n : ℕ} {k : Fin n → ℕ} {i : Fin n} :
    i ∈ compSupport k ↔ k i ≠ 0 := by
  simp [compSupport]

private theorem sum_compSupport_eq {n : ℕ} (k : Fin n → ℕ) :
    ∑ i ∈ compSupport k, k i = ∑ i, k i :=
  Finset.sum_subset (Finset.filter_subset _ _) fun _ _ hi ↦ by
    simpa [mem_compSupport] using hi

/-- The cardinality of `compSupport k` for `k ∈ weakCompositions n K` is at most `min n K`. -/
theorem card_compSupport_le_of_mem_weakCompositions {n K : ℕ} {k : Fin n → ℕ}
    (hk : k ∈ weakCompositions n K) : (compSupport k).card ≤ min n K := by
  rw [mem_weakCompositions] at hk
  refine le_min ?_ ?_
  · simpa using Finset.card_le_univ (compSupport k)
  · have hpos : ∀ i ∈ compSupport k, 1 ≤ k i := fun i hi ↦ by
      rw [mem_compSupport] at hi
      omega
    calc
      (compSupport k).card = ∑ _i ∈ compSupport k, 1 := by simp
      _ ≤ ∑ i ∈ compSupport k, k i := Finset.sum_le_sum hpos
      _ = ∑ i, k i := sum_compSupport_eq k
      _ = K := hk

private theorem card_compSupport_pos_of_mem_weakCompositions {n K : ℕ} (hK : 1 ≤ K)
    {k : Fin n → ℕ} (hk : k ∈ weakCompositions n K) : 1 ≤ (compSupport k).card := by
  rw [mem_weakCompositions] at hk
  by_contra hlt
  have hzero : compSupport k = ∅ := Finset.card_eq_zero.mp (by omega)
  have hall : ∀ i, k i = 0 := fun i ↦ by
    have hnot : i ∉ compSupport k := hzero ▸ Finset.notMem_empty i
    simpa [mem_compSupport] using hnot
  have hsum : ∑ i, k i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
  omega

/-- Grouping a sum over `weakCompositions n K` by support cardinality `r ≤ min n K` and exact
support set `I ∈ Finset.univ.powersetCard r`. -/
theorem sum_weakCompositions_by_support {M : Type*} [AddCommMonoid M]
    (n K : ℕ) (f : (Fin n → ℕ) → M) :
    ∑ k ∈ weakCompositions n K, f k =
      ∑ r ∈ Finset.range (min n K + 1),
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), f k := by
  have h1 :
      ∑ k ∈ weakCompositions n K, f k =
        ∑ r ∈ Finset.range (min n K + 1),
          ∑ k ∈ (weakCompositions n K).filter (fun k ↦ (compSupport k).card = r), f k := by
    refine (Finset.sum_fiberwise_of_maps_to (fun k hk ↦ ?_) f).symm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (card_compSupport_le_of_mem_weakCompositions hk))
  rw [h1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h2 :
      ∑ k ∈ (weakCompositions n K).filter (fun k ↦ (compSupport k).card = r), f k =
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∑ k ∈ ((weakCompositions n K).filter (fun k ↦ (compSupport k).card = r)).filter
              (fun k ↦ compSupport k = I), f k := by
    refine (Finset.sum_fiberwise_of_maps_to (fun k hk ↦ ?_) f).symm
    rw [Finset.mem_filter] at hk
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hk.2⟩
  rw [h2]
  refine Finset.sum_congr rfl fun I hI ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  have hcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
  ext k
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hk, _⟩, hsup⟩ ↦ ⟨hk, hsup⟩, fun ⟨hk, hsup⟩ ↦ ⟨⟨hk, hsup ▸ hcard⟩, hsup⟩⟩

/-- For `1 ≤ K`, grouping a sum over `weakCompositions n K` by support cardinality omits `r = 0`
and ranges over `r ∈ Finset.Icc 1 (min n K)`. -/
theorem sum_weakCompositions_by_support_of_pos {M : Type*} [AddCommMonoid M]
    (n : ℕ) {K : ℕ} (hK : 1 ≤ K) (f : (Fin n → ℕ) → M) :
    ∑ k ∈ weakCompositions n K, f k =
      ∑ r ∈ Finset.Icc 1 (min n K),
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), f k := by
  rw [sum_weakCompositions_by_support, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
  have hzero :
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard 0,
        ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), f k = 0 := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    have hempty : (weakCompositions n K).filter (fun k ↦ compSupport k = ∅) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hk hsup
      have hpos := card_compSupport_pos_of_mem_weakCompositions hK hk
      rw [hsup, Finset.card_empty] at hpos
      omega
    rw [hempty, Finset.sum_empty]
  rw [hzero, zero_add, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]

private theorem card_filter_compSupport_eq {n K r : ℕ} {I : Finset (Fin n)} (hI : I.card = r)
    (hrK : r ≤ K) :
    ((weakCompositions n K).filter (fun k ↦ compSupport k = I)).card =
      (weakCompositions r (K - r)).card := by
  classical
  let e : Fin r ≃o I := I.orderIsoOfFin hI
  refine Finset.card_bij
    (fun k _ j ↦ k (e j).1 - 1)
    (fun k hk ↦ ?_)
    (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun m hm ↦ ?_)
  · rw [Finset.mem_filter, mem_weakCompositions] at hk
    rcases hk with ⟨hsum, hsup⟩
    rw [mem_weakCompositions]
    have hm_sum : ∑ j : Fin r, k (e j).1 = K := by
      calc
        ∑ j : Fin r, k (e j).1 = ∑ i : I, k i.1 := e.toEquiv.sum_comp fun i ↦ k i.1
        _ = ∑ i ∈ I, k i := (Finset.sum_coe_sort I k)
        _ = ∑ i ∈ compSupport k, k i := by rw [hsup]
        _ = ∑ i, k i := sum_compSupport_eq k
        _ = K := hsum
    have hge : ∀ j : Fin r, 1 ≤ k (e j).1 := fun j ↦ by
      have hj : (e j).1 ∈ compSupport k := hsup.symm ▸ (e j).2
      rw [mem_compSupport] at hj
      omega
    have hadd :
        ∑ j : Fin r, (k (e j).1 - 1 + 1) = (∑ j : Fin r, (k (e j).1 - 1)) + r := by
      calc
        ∑ j : Fin r, (k (e j).1 - 1 + 1)
          = (∑ j : Fin r, (k (e j).1 - 1)) + ∑ _j : Fin r, 1 := Finset.sum_add_distrib
        _ = (∑ j : Fin r, (k (e j).1 - 1)) + r := by simp
    have hcongr : ∑ j : Fin r, (k (e j).1 - 1 + 1) = ∑ j : Fin r, k (e j).1 :=
      Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hge j)
    omega
  · rw [Finset.mem_filter] at hk₁ hk₂
    funext i
    by_cases hi : i ∈ I
    · obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
      have hge₁ : 1 ≤ k₁ (e j).1 := by
        have hmem : (e j).1 ∈ compSupport k₁ := hk₁.2.symm ▸ (e j).2
        rw [mem_compSupport] at hmem
        omega
      have hge₂ : 1 ≤ k₂ (e j).1 := by
        have hmem : (e j).1 ∈ compSupport k₂ := hk₂.2.symm ▸ (e j).2
        rw [mem_compSupport] at hmem
        omega
      have hval := congrFun h j
      have hsub : (e j).1 = i := congrArg Subtype.val hj
      rw [← hsub]
      omega
    · have hnot₁ : i ∉ compSupport k₁ := hk₁.2.symm ▸ hi
      have hnot₂ : i ∉ compSupport k₂ := hk₂.2.symm ▸ hi
      rw [mem_compSupport, not_not] at hnot₁ hnot₂
      exact hnot₁.trans hnot₂.symm
  · rw [mem_weakCompositions] at hm
    let k : Fin n → ℕ := fun i ↦ if hi : i ∈ I then m (e.symm ⟨i, hi⟩) + 1 else 0
    refine ⟨k, Finset.mem_filter.mpr ⟨mem_weakCompositions.mpr ?_, ?_⟩, ?_⟩
    · calc
        ∑ i, k i = ∑ i ∈ Finset.univ \ I, k i + ∑ i ∈ I, k i :=
          (Finset.sum_sdiff (Finset.subset_univ I)).symm
        _ = ∑ i ∈ I, k i := by
          have hz : ∑ i ∈ Finset.univ \ I, k i = 0 := Finset.sum_eq_zero fun i hi ↦ by
            have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
            simp [k, hni]
          rw [hz, zero_add]
        _ = ∑ i : I, k i.1 := (Finset.sum_coe_sort I k).symm
        _ = ∑ i : I, (m (e.symm i) + 1) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [k, i.2]
        _ = ∑ j : Fin r, (m j + 1) :=
          e.symm.sum_comp (fun j ↦ m j + 1)
        _ = (∑ j : Fin r, m j) + r := by rw [Finset.sum_add_distrib]; simp
        _ = K := by omega
    · ext i
      simp only [mem_compSupport, k]
      by_cases hi : i ∈ I <;> simp [hi]
    · funext j
      simp [k, (e j).2]

/-- Summing a support-dependent function `g (compSupport k)` over `weakCompositions n K` (`1 ≤ K`)
expands as the `K`-subset sum plus lower-cardinality subset sums weighted by
`(weakCompositions r (K - r)).card`. -/
theorem sum_weakCompositions_compSupport {M : Type*} [AddCommMonoid M]
    (n : ℕ) {K : ℕ} (hK : 1 ≤ K) (g : Finset (Fin n) → M) :
    ∑ k ∈ weakCompositions n K, g (compSupport k) =
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard K, g I) +
        ∑ r ∈ Finset.Ico 1 K, (weakCompositions r (K - r)).card •
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, g I := by
  have hIco :
      ∑ r ∈ Finset.Icc 1 (min n K), (weakCompositions r (K - r)).card •
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, g I =
        ∑ r ∈ Finset.Icc 1 K, (weakCompositions r (K - r)).card •
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, g I := by
    by_cases hnK : n ≤ K
    · have hmin : min n K = n := min_eq_left hnK
      rw [hmin]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hnK) fun r hr hnot ↦ ?_
      rw [Finset.mem_Icc] at hr hnot
      have hnr : n < r := by omega
      have hpow : (Finset.univ : Finset (Fin n)).powersetCard r = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simpa using hnr)
      simp [hpow]
    · have hmin : min n K = K := min_eq_right (by omega)
      rw [hmin]
  rw [sum_weakCompositions_by_support_of_pos n hK (fun k ↦ g (compSupport k))]
  have hcongr :
      ∑ r ∈ Finset.Icc 1 (min n K),
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), g (compSupport k) =
        ∑ r ∈ Finset.Icc 1 (min n K), (weakCompositions r (K - r)).card •
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, g I := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hinner :
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), g (compSupport k) =
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (weakCompositions r (K - r)).card • g I := by
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      have hIcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
      have hconst :
          ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), g (compSupport k) =
            ∑ _k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), g I :=
        Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      rw [hconst, Finset.sum_const,
        card_filter_compSupport_eq hIcard (le_trans hr.2 (min_le_right n K))]
    rw [hinner, Finset.smul_sum]
  rw [hcongr, hIco, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hK]
  simp [add_comm]

/-- Canonical bijection between `weakCompositions n 1` and `1`-element subsets of `Fin n`. -/
def weakCompositionsOneEquivPowersetCard (n : ℕ) :
    {k // k ∈ weakCompositions n 1} ≃
      {I // I ∈ (Finset.univ : Finset (Fin n)).powersetCard 1} where
  toFun k := ⟨compSupport k.1, by
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    have hle := card_compSupport_le_of_mem_weakCompositions k.2
    have hge := card_compSupport_pos_of_mem_weakCompositions (le_refl 1) k.2
    omega⟩
  invFun I := ⟨fun i ↦ if i ∈ I.1 then 1 else 0, by
    rw [mem_weakCompositions]
    have hI := (Finset.mem_powersetCard.mp I.2).2
    simp [hI]⟩
  left_inv k := by
    ext i
    have hk := mem_weakCompositions.mp k.2
    have hle : k.1 i ≤ 1 := by
      have hsingle : k.1 i ≤ ∑ j, k.1 j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    by_cases hi : i ∈ compSupport k.1
    · simp only [hi, ↓reduceIte]
      rw [mem_compSupport] at hi
      omega
    · simp only [hi, ↓reduceIte]
      rw [mem_compSupport, not_not] at hi
      exact hi.symm
  right_inv I := by
    ext i
    simp

@[simp]
theorem coe_weakCompositionsOneEquivPowersetCard (n : ℕ)
    (k : {k // k ∈ weakCompositions n 1}) :
    (weakCompositionsOneEquivPowersetCard n k : Finset (Fin n)) = compSupport k.1 :=
  rfl

@[simp]
theorem coe_weakCompositionsOneEquivPowersetCard_symm (n : ℕ)
    (I : {I // I ∈ (Finset.univ : Finset (Fin n)).powersetCard 1}) :
    ((weakCompositionsOneEquivPowersetCard n).symm I : Fin n → ℕ) =
      fun i ↦ if i ∈ I.1 then 1 else 0 :=
  rfl

/-- Exact evaluation of sums over `weakCompositions n 1` as sums over `1`-element subsets of
`Fin n`. -/
theorem sum_weakCompositions_one_right {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : (Fin n → ℕ) → M) :
    ∑ k ∈ weakCompositions n 1, f k =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard 1,
        f (fun i ↦ if i ∈ I then 1 else 0) := by
  have h1 :
      ∑ k ∈ weakCompositions n 1, f k =
        ∑ k : {k // k ∈ weakCompositions n 1}, f k.1 :=
    (Finset.sum_coe_sort (weakCompositions n 1) f).symm
  rw [h1, ← (weakCompositionsOneEquivPowersetCard n).symm.sum_comp]
  exact Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard 1)
    fun I ↦ f (fun i ↦ if i ∈ I then 1 else 0)

private theorem eq_two_indicator_of_card_one {n : ℕ} {k : Fin n → ℕ}
    (hk : k ∈ weakCompositions n 2) (hcard : (compSupport k).card = 1) :
    k = fun i ↦ if i ∈ compSupport k then 2 else 0 := by
  rw [mem_weakCompositions] at hk
  rcases Finset.card_eq_one.mp hcard with ⟨i₀, hi₀⟩
  funext i
  by_cases hi : i ∈ compSupport k
  · have hi_eq : i = i₀ := by
      have : i ∈ ({i₀} : Finset (Fin n)) := hi₀ ▸ hi
      exact Finset.mem_singleton.mp this
    subst hi_eq
    have hsum : ∑ j ∈ compSupport k, k j = 2 := by rw [sum_compSupport_eq, hk]
    rw [hi₀, Finset.sum_singleton] at hsum
    simp [hi, hsum]
  · rw [mem_compSupport, not_not] at hi
    have hnot : i ∉ compSupport k := fun hmem ↦ by
      rw [mem_compSupport] at hmem
      exact hmem hi
    simp [hi, hnot]

private theorem eq_one_indicator_of_card_two {n : ℕ} {k : Fin n → ℕ}
    (hk : k ∈ weakCompositions n 2) (hcard : (compSupport k).card = 2) :
    k = fun i ↦ if i ∈ compSupport k then 1 else 0 := by
  rw [mem_weakCompositions] at hk
  have hsum : ∑ j ∈ compSupport k, k j = 2 := by rw [sum_compSupport_eq, hk]
  funext i
  by_cases hi : i ∈ compSupport k
  · have hpos : ∀ j ∈ compSupport k, 1 ≤ k j := fun j hj ↦ by
      rw [mem_compSupport] at hj
      omega
    have herase := Finset.add_sum_erase (compSupport k) k hi
    have hcard_erase : ((compSupport k).erase i).card = 1 := by
      rw [Finset.card_erase_of_mem hi, hcard]
    have hge_erase : 1 ≤ ∑ j ∈ (compSupport k).erase i, k j := by
      calc
        1 = ∑ _j ∈ (compSupport k).erase i, 1 := by simp [hcard_erase]
        _ ≤ ∑ j ∈ (compSupport k).erase i, k j :=
          Finset.sum_le_sum fun j hj ↦ hpos j (Finset.mem_of_mem_erase hj)
    have hki_ge : 1 ≤ k i := hpos i hi
    simp only [hi, ↓reduceIte]
    omega
  · rw [mem_compSupport, not_not] at hi
    have hnot : i ∉ compSupport k := fun hmem ↦ by
      rw [mem_compSupport] at hmem
      exact hmem hi
    simp [hi, hnot]

/-- Canonical bijection partitioning `weakCompositions n 2` into `1`-element subsets of `Fin n`
(corresponding to `2 e_i`) and `2`-element subsets of `Fin n` (corresponding to `e_i + e_j`). -/
def weakCompositionsTwoEquivPowersetCard (n : ℕ) :
    {k // k ∈ weakCompositions n 2} ≃
      {I // I ∈ (Finset.univ : Finset (Fin n)).powersetCard 1} ⊕
        {I // I ∈ (Finset.univ : Finset (Fin n)).powersetCard 2} where
  toFun k :=
    if h1 : (compSupport k.1).card = 1 then
      Sum.inl ⟨compSupport k.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1⟩⟩
    else
      Sum.inr ⟨compSupport k.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        have hle := card_compSupport_le_of_mem_weakCompositions k.2
        have hge := card_compSupport_pos_of_mem_weakCompositions (by decide : 1 ≤ 2) k.2
        omega⟩⟩
  invFun
    | Sum.inl I => ⟨fun i ↦ if i ∈ I.1 then 2 else 0, by
        rw [mem_weakCompositions]
        have hI := (Finset.mem_powersetCard.mp I.2).2
        simp [hI]⟩
    | Sum.inr I => ⟨fun i ↦ if i ∈ I.1 then 1 else 0, by
        rw [mem_weakCompositions]
        have hI := (Finset.mem_powersetCard.mp I.2).2
        simp [hI]⟩
  left_inv k := by
    by_cases h1 : (compSupport k.1).card = 1
    · simp only [h1, ↓reduceDIte]
      exact Subtype.ext (eq_two_indicator_of_card_one k.2 h1).symm
    · simp only [h1, ↓reduceDIte]
      have hle := card_compSupport_le_of_mem_weakCompositions k.2
      have hge := card_compSupport_pos_of_mem_weakCompositions (by decide : 1 ≤ 2) k.2
      have h2 : (compSupport k.1).card = 2 := by omega
      exact Subtype.ext (eq_one_indicator_of_card_two k.2 h2).symm
  right_inv x := by
    rcases x with I | I
    · have hsup : compSupport (fun i ↦ if i ∈ I.1 then 2 else 0) = I.1 := by
        ext i; simp
      have h1 : (compSupport (fun i ↦ if i ∈ I.1 then 2 else 0)).card = 1 := by
        rw [hsup]
        exact (Finset.mem_powersetCard.mp I.2).2
      simp only [h1, ↓reduceDIte, Sum.inl.injEq]
      exact Subtype.ext hsup
    · have hsup : compSupport (fun i ↦ if i ∈ I.1 then 1 else 0) = I.1 := by
        ext i; simp
      have h2 : (compSupport (fun i ↦ if i ∈ I.1 then 1 else 0)).card = 2 := by
        rw [hsup]
        exact (Finset.mem_powersetCard.mp I.2).2
      have hne1 : (compSupport (fun i ↦ if i ∈ I.1 then 1 else 0)).card ≠ 1 := by omega
      simp only [hne1, ↓reduceDIte, Sum.inr.injEq]
      exact Subtype.ext hsup

@[simp]
theorem weakCompositionsTwoEquivPowersetCard_symm_inl (n : ℕ)
    (I : {I // I ∈ (Finset.univ : Finset (Fin n)).powersetCard 1}) :
    ((weakCompositionsTwoEquivPowersetCard n).symm (Sum.inl I) : Fin n → ℕ) =
      fun i ↦ if i ∈ I.1 then 2 else 0 :=
  rfl

@[simp]
theorem weakCompositionsTwoEquivPowersetCard_symm_inr (n : ℕ)
    (I : {I // I ∈ (Finset.univ : Finset (Fin n)).powersetCard 2}) :
    ((weakCompositionsTwoEquivPowersetCard n).symm (Sum.inr I) : Fin n → ℕ) =
      fun i ↦ if i ∈ I.1 then 1 else 0 :=
  rfl

/-- Exact decomposition of sums over `weakCompositions n 2` into `1`-element subsets (`2 e_i`) and
`2`-element subsets (`e_i + e_j`) of `Fin n`. -/
theorem sum_weakCompositions_two_right {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : (Fin n → ℕ) → M) :
    ∑ k ∈ weakCompositions n 2, f k =
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard 1,
          f (fun i ↦ if i ∈ I then 2 else 0)) +
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          f (fun i ↦ if i ∈ I then 1 else 0) := by
  have h1 :
      ∑ k ∈ weakCompositions n 2, f k =
        ∑ k : {k // k ∈ weakCompositions n 2}, f k.1 :=
    (Finset.sum_coe_sort (weakCompositions n 2) f).symm
  rw [h1, ← (weakCompositionsTwoEquivPowersetCard n).symm.sum_comp]
  rw [Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard 1)
      fun I ↦ f (fun i ↦ if i ∈ I then 2 else 0)
  · exact Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard 2)
      fun I ↦ f (fun i ↦ if i ∈ I then 1 else 0)

/-- Specialization of `sum_weakCompositions_one_right` to functions depending only on
`compSupport k` (corresponding to `\mathcal{H}_1 = \mathcal{K}_1`). -/
theorem sum_weakCompositions_one_right_compSupport {M : Type*} [AddCommMonoid M]
    (n : ℕ) (g : Finset (Fin n) → M) :
    ∑ k ∈ weakCompositions n 1, g (compSupport k) =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard 1, g I := by
  rw [sum_weakCompositions_one_right]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsup : compSupport (fun i ↦ if i ∈ I then 1 else 0) = I := by ext i; simp
  rw [hsup]

/-- Specialization of `sum_weakCompositions_two_right` to functions depending only on
`compSupport k` (corresponding to `\mathcal{H}_2 = \mathcal{K}_1 + \mathcal{K}_2`). -/
theorem sum_weakCompositions_two_right_compSupport {M : Type*} [AddCommMonoid M]
    (n : ℕ) (g : Finset (Fin n) → M) :
    ∑ k ∈ weakCompositions n 2, g (compSupport k) =
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard 1, g I) +
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, g I := by
  rw [sum_weakCompositions_two_right]
  congr 1 <;> refine Finset.sum_congr rfl fun I _ ↦ ?_
  · have hsup : compSupport (fun i ↦ if i ∈ I then 2 else 0) = I := by ext i; simp
    rw [hsup]
  · have hsup : compSupport (fun i ↦ if i ∈ I then 1 else 0) = I := by ext i; simp
    rw [hsup]

end Papers.arxiv_2303_07350

end
