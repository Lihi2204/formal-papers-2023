module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bharadwaj, Serkan Hoşten, "Complex
   Critical Points of Deep Linear Neural Networks", arXiv:2301.12651 (v1),
   https://arxiv.org/abs/2301.12651v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12651.GenericCritical
public import Papers.arxiv_2301_12651.SingleHiddenLayer

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Zero Patterns of Critical Points and Improved Single-Hidden-Layer Bound

This module formalizes Section 4 (`\ref{sec4}`) of Bharadwaj–Hoşten (`arXiv:2301.12651v1`):

* `singleSampleResidual`, `gradRowFactor`, `gradColFactor`, `gradLoss_singleSample_apply`, and
  `gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero`: rank-one outer-product
  factorization `D_i E_j = -Λ_{k,i,j} W_{k,i,j}` (`eq:no-stray-zeros`) for a single data point.
* `row_or_col_eq_zero_of_entry_eq_zero`: Proposition 3 (`prop:no-stray-zeros`), showing that any
  zero entry of a weight matrix forces its entire row or column to vanish.
* `row_eq_zero_iff_col_eq_zero`: Theorem 2 (`thm:row-zero-column-zero`), showing that row `i`
  of `W_{k-1}` vanishes if and only if column `i` of `W_k` vanishes.
* `row_zero_eq_zero_of_entry_eq_zero` and `col_last_eq_zero_of_entry_eq_zero`: Corollaries 1 and 2
  (`cor:matrix-1`, `cor:matrix-H+1`) for the boundary matrices `W_1` and `W_{H+1}`.
* `zeroPatternStratum`, `exists_poly_ne_zero_ncard_criticalPointSet_le_reduced`, and
  `exists_real_poly_ne_zero_ncard_criticalPointSet_le_reduced`: Corollary 3 (`cor:reduced`),
  bounding all complex critical points for `H = 1, m = 1` by `(1 + 4 * p) ^ d_1`.
* `example_H1_m1_222_bounds`, `example_H1_m1_222_flavor_bounds`, `example_H1_m1_112_torus_empty`,
  `example_H1_m1_112_total_card`, `example_H2_m1_2222_unrealized_patterns`, and
  `example_H2_m1_2222_pattern_count`: verification of the Section 4 examples.
* `ZeroPatternMultiSampleConjecture` and `zeroPatternSingleSample_generic`: formal statement of
  the Section 4 conjecture for arbitrary sample count `m` and proof of its `m = 1` specialization.
-/

@[expose] public section

namespace Papers.arxiv_2301_12651

open scoped Matrix

section SingleSampleZeroPatterns

/-- Residual vector `R = W x - y` for a deep linear network evaluated on a single input `x`. -/
def singleSampleResidual {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last (H + 1))) → R) (W : WeightTuple R H d) :
    Fin (d (Fin.last (H + 1))) → R :=
  (totalWeightMatrix W).mulVec x - y

theorem singleSampleResidual_def {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last (H + 1))) → R) (W : WeightTuple R H d) :
    singleSampleResidual x y W = (totalWeightMatrix W).mulVec x - y := rfl

/-- Row factor `D_i = ((U_kᵀ) R)_i` in the rank-one single-sample gradient factorization. -/
def gradRowFactor {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last (H + 1))) → R) (W : WeightTuple R H d)
    (k : Fin (H + 1)) (i : Fin (d k.succ)) : R :=
  ((suffixProd W k)ᵀ.mulVec (singleSampleResidual x y W)) i

theorem gradRowFactor_def {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last (H + 1))) → R) (W : WeightTuple R H d)
    (k : Fin (H + 1)) (i : Fin (d k.succ)) :
    gradRowFactor x y W k i = ((suffixProd W k)ᵀ.mulVec (singleSampleResidual x y W)) i := rfl

/-- Column factor `E_j = (V_k x)_j` in the rank-one single-sample gradient factorization. -/
def gradColFactor {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (x : Fin (d 0) → R) (W : WeightTuple R H d) (k : Fin (H + 1)) (j : Fin (d k.castSucc)) : R :=
  ((prefixProd W k).mulVec x) j

theorem gradColFactor_def {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (x : Fin (d 0) → R) (W : WeightTuple R H d) (k : Fin (H + 1)) (j : Fin (d k.castSucc)) :
    gradColFactor x W k j = ((prefixProd W k).mulVec x) j := rfl

private lemma singleSample_outer_apply {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last (H + 1))) → R) (W : WeightTuple R H d)
    (r : Fin (d (Fin.last (H + 1)))) (c : Fin (d 0)) :
    (totalWeightMatrix W * Matrix.replicateCol (Fin 1) x * (Matrix.replicateCol (Fin 1) x)ᵀ -
      Matrix.replicateCol (Fin 1) y * (Matrix.replicateCol (Fin 1) x)ᵀ) r c =
      singleSampleResidual x y W r * x c := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.transpose_apply, Matrix.replicateCol_apply, singleSampleResidual_def,
    Pi.sub_apply, Matrix.mulVec, dotProduct]
  ring

/-- Rank-one factorization of the single-sample gradient matrix (`eq:no-stray-zeros`). -/
theorem gradLoss_singleSample_apply {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last (H + 1))) → R) (Λ W : WeightTuple R H d)
    (k : Fin (H + 1)) (i : Fin (d k.succ)) (j : Fin (d k.castSucc)) :
    gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W k i j =
      gradRowFactor x y W k i * gradColFactor x W k j + Λ k i j * W k i j := by
  rw [gradLoss_def, Matrix.add_apply, Matrix.hadamard_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, singleSample_outer_apply,
    gradRowFactor_def, gradColFactor_def, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  calc (∑ c : Fin (d 0),
          ∑ r : Fin (d (Fin.last (H + 1))),
            suffixProd W k r i * (singleSampleResidual x y W r * x c) * prefixProd W k j c)
      = ∑ c : Fin (d 0),
          ∑ r : Fin (d (Fin.last (H + 1))),
            suffixProd W k r i * singleSampleResidual x y W r * (prefixProd W k j c * x c) := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        ring

/-- At any single-sample critical point, `D_i E_j = -Λ_{k,i,j} W_{k,i,j}` (`eq:no-stray-zeros`). -/
theorem gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero {R : Type*} [CommRing R]
    {H : ℕ} {d : Fin (H + 2) → ℕ} {x : Fin (d 0) → R} {y : Fin (d (Fin.last (H + 1))) → R}
    {Λ W : WeightTuple R H d}
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (k : Fin (H + 1)) (i : Fin (d k.succ)) (j : Fin (d k.castSucc)) :
    gradRowFactor x y W k i * gradColFactor x W k j = -(Λ k i j * W k i j) := by
  have he := congr_fun (congr_fun (congr_fun hW k) i) j
  rw [gradLoss_singleSample_apply] at he
  exact eq_neg_of_add_eq_zero_left he

private lemma row_eq_zero_of_gradRowFactor_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {H : ℕ} {d : Fin (H + 2) → ℕ} {x : Fin (d 0) → K} {y : Fin (d (Fin.last (H + 1))) → K}
    {Λ W : WeightTuple K H d}
    (hΛ : ∀ l r c, Λ l r c ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    {k : Fin (H + 1)} {i : Fin (d k.succ)} (hD : gradRowFactor x y W k i = 0) :
    ∀ j' : Fin (d k.castSucc), W k i j' = 0 := by
  intro j'
  have h := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW k i j'
  rw [hD, zero_mul, eq_comm, neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (hΛ k i j')

private lemma col_eq_zero_of_gradColFactor_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {H : ℕ} {d : Fin (H + 2) → ℕ} {x : Fin (d 0) → K} {y : Fin (d (Fin.last (H + 1))) → K}
    {Λ W : WeightTuple K H d}
    (hΛ : ∀ l r c, Λ l r c ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    {k : Fin (H + 1)} {j : Fin (d k.castSucc)} (hE : gradColFactor x W k j = 0) :
    ∀ i' : Fin (d k.succ), W k i' j = 0 := by
  intro i'
  have h := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW k i' j
  rw [hE, mul_zero, eq_comm, neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (hΛ k i' j)

/-- **Proposition 3 (`prop:no-stray-zeros`)**: for a deep linear network trained on a single data
point with nonzero regularization entries `Λ_{l,r,c} ≠ 0`, if entry `(i, j)` of weight matrix `W_k`
vanishes at a critical point, then either the `i`-th row or the `j`-th column of `W_k` is zero. -/
theorem row_or_col_eq_zero_of_entry_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {H : ℕ} {d : Fin (H + 2) → ℕ} {x : Fin (d 0) → K} {y : Fin (d (Fin.last (H + 1))) → K}
    {Λ W : WeightTuple K H d}
    (hΛ : ∀ l r c, Λ l r c ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (k : Fin (H + 1)) (i : Fin (d k.succ)) (j : Fin (d k.castSucc)) (hz : W k i j = 0) :
    (∀ j' : Fin (d k.castSucc), W k i j' = 0) ∨ (∀ i' : Fin (d k.succ), W k i' j = 0) := by
  have h := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW k i j
  rw [hz, mul_zero, neg_zero] at h
  rcases mul_eq_zero.mp h with hD | hE
  · exact Or.inl (row_eq_zero_of_gradRowFactor_eq_zero hΛ hW hD)
  · exact Or.inr (col_eq_zero_of_gradColFactor_eq_zero hΛ hW hE)

/-- **Theorem 2 (`thm:row-zero-column-zero`)**: at any single-sample critical point with
nonvanishing regularization weights `Λ_{l,r,c} ≠ 0`, row `i` of `W_{k-1}` is zero if and only if
column `i` of `W_k` is zero. -/
theorem row_eq_zero_iff_col_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {H : ℕ} {d : Fin (H + 2) → ℕ} {x : Fin (d 0) → K} {y : Fin (d (Fin.last (H + 1))) → K}
    {Λ W : WeightTuple K H d}
    (hΛ : ∀ l r c, Λ l r c ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (k : Fin H) (i : Fin (d k.succ.castSucc)) :
    (∀ c : Fin (d k.castSucc.castSucc), W k.castSucc i c = 0) ↔
      (∀ r : Fin (d k.succ.succ), W k.succ r i = 0) := by
  refine ⟨fun hrow ↦ ?_, fun hcol ↦ ?_⟩
  · have hE : gradColFactor x W k.succ i = 0 := by
      rw [gradColFactor_def, prefixProd_succ, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [Matrix.mul_apply]
      have hrow_prod : (∑ a : Fin (d k.castSucc.castSucc),
          W k.castSucc i a * prefixProd W k.castSucc a c) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [hrow a, zero_mul]
      rw [hrow_prod, zero_mul]
    exact col_eq_zero_of_gradColFactor_eq_zero hΛ hW hE
  · have hD : gradRowFactor x y W k.castSucc i = 0 := by
      rw [gradRowFactor_def, suffixProd_castSucc, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.mul_apply]
      have hcol_prod : (∑ a : Fin (d k.succ.succ),
          suffixProd W k.succ r a * W k.succ a i) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [hcol a, mul_zero]
      rw [hcol_prod, zero_mul]
    exact row_eq_zero_of_gradRowFactor_eq_zero hΛ hW hD

/-- **Corollary 1 (`cor:matrix-1`)**: at a single-sample critical point with `x_j ≠ 0` and
`Λ_{l,r,c} ≠ 0`, if entry `(i, j)` of the first weight matrix `W_0` is zero, then the entire
`i`-th row of `W_0` is zero. -/
theorem row_zero_eq_zero_of_entry_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {H : ℕ} {d : Fin (H + 2) → ℕ} {x : Fin (d 0) → K} {y : Fin (d (Fin.last (H + 1))) → K}
    {Λ W : WeightTuple K H d}
    (hx : ∀ j, x j ≠ 0) (hΛ : ∀ l r c, Λ l r c ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (i : Fin (d (0 : Fin (H + 1)).succ)) (j : Fin (d 0)) (hz : W 0 i j = 0) :
    ∀ j' : Fin (d 0), W 0 i j' = 0 := by
  have h := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW 0 i j
  have hE0 : gradColFactor x W 0 j = x j := by
    change ((prefixProd W 0).mulVec x) j = x j
    rw [prefixProd_zero]
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hz, mul_zero, neg_zero, hE0] at h
  have hD0 : gradRowFactor x y W 0 i = 0 := (mul_eq_zero.mp h).resolve_right (hx j)
  exact row_eq_zero_of_gradRowFactor_eq_zero hΛ hW hD0

/-- **Corollary 2 (`cor:matrix-H+1`)**: at a single-sample critical point with `y_i ≠ 0` and
`Λ_{l,r,c} ≠ 0`, if entry `(i, j)` of the last weight matrix `W_{H}` is zero, then the entire
`j`-th column of `W_{H}` is zero. -/
theorem col_last_eq_zero_of_entry_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {H : ℕ} {d : Fin (H + 2) → ℕ} {x : Fin (d 0) → K} {y : Fin (d (Fin.last (H + 1))) → K}
    {Λ W : WeightTuple K H d}
    (hy : ∀ k, y k ≠ 0) (hΛ : ∀ l r c, Λ l r c ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (i : Fin (d (Fin.last (H + 1)))) (j : Fin (d (Fin.last H).castSucc))
    (hz : W (Fin.last H) i j = 0) :
    ∀ i' : Fin (d (Fin.last (H + 1))), W (Fin.last H) i' j = 0 := by
  have h := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW (Fin.last H) i j
  have hDlast : gradRowFactor x y W (Fin.last H) i = singleSampleResidual x y W i := by
    simp [gradRowFactor_def, suffixProd_last]
  rw [hz, mul_zero, neg_zero, hDlast] at h
  rcases mul_eq_zero.mp h with hRi | hEj
  · exfalso
    have hD0 : gradRowFactor x y W (Fin.last H) i = 0 := by rwa [hDlast]
    have hrow : ∀ c : Fin (d (Fin.last H).castSucc), W (Fin.last H) i c = 0 :=
      row_eq_zero_of_gradRowFactor_eq_zero hΛ hW hD0
    have hWrow : ∀ c : Fin (d 0), totalWeightMatrix W i c = 0 := by
      intro c
      rw [totalWeightMatrix_eq_suffixProd_mul_prefixProd W (Fin.last H), suffixProd_last,
        Matrix.one_mul, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by rw [hrow a, zero_mul]
    rw [singleSampleResidual_def, Pi.sub_apply, Matrix.mulVec, dotProduct] at hRi
    have hsum0 : (∑ c : Fin (d 0), totalWeightMatrix W i c * x c) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by rw [hWrow c, zero_mul]
    rw [hsum0, zero_sub, neg_eq_zero] at hRi
    exact hy i hRi
  · exact col_eq_zero_of_gradColFactor_eq_zero hΛ hW hEj

end SingleSampleZeroPatterns

section ReducedSingleHiddenLayerBound

private def reducedWidths {d : Fin 3 → ℕ} (S : Finset (Fin (d 1))) : Fin 3 → ℕ :=
  ![d 0, S.card, d (Fin.last 2)]

private def restrictWeightTuple {K : Type*} {d : Fin 3 → ℕ} {S : Finset (Fin (d 1))}
    (eS : Fin S.card ≃ S) (W : WeightTuple K 1 d) :
    WeightTuple K 1 (reducedWidths S) := fun l ↦
  match l with
  | 0 => Matrix.of fun (r : Fin S.card) (c : Fin (d 0)) ↦ W 0 (eS r).1 c
  | 1 => Matrix.of fun (r : Fin (d (Fin.last 2))) (c : Fin S.card) ↦ W 1 r (eS c).1

private def liftSingleSampleParamIdx {d : Fin 3 → ℕ} {S : Finset (Fin (d 1))}
    (eS : Fin S.card ≃ S) :
    SingleSampleParamIdx (reducedWidths S) → SingleSampleParamIdx d
  | Sum.inl j => Sum.inl j
  | Sum.inr (Sum.inl k) => Sum.inr (Sum.inl k)
  | Sum.inr (Sum.inr ⟨0, r, c⟩) => Sum.inr (Sum.inr ⟨0, (eS r).1, c⟩)
  | Sum.inr (Sum.inr ⟨1, r, c⟩) => Sum.inr (Sum.inr ⟨1, r, (eS c).1⟩)

private lemma liftSingleSampleParamIdx_injective {d : Fin 3 → ℕ} {S : Finset (Fin (d 1))}
    (eS : Fin S.card ≃ S) : Function.Injective (liftSingleSampleParamIdx eS) := by
  intro p₁ p₂ h
  rcases p₁ with j₁ | k₁ | ⟨l₁, r₁, c₁⟩ <;> rcases p₂ with j₂ | k₂ | ⟨l₂, r₂, c₂⟩
  · injection h with h'; subst h'; rfl
  · simp [liftSingleSampleParamIdx] at h
  · rcases (by fin_cases l₂ <;> simp : l₂ = 0 ∨ l₂ = 1) with rfl | rfl <;>
      simp [liftSingleSampleParamIdx] at h
  · simp [liftSingleSampleParamIdx] at h
  · injection h with h'; injection h' with h''; subst h''; rfl
  · rcases (by fin_cases l₂ <;> simp : l₂ = 0 ∨ l₂ = 1) with rfl | rfl <;>
      simp [liftSingleSampleParamIdx] at h
  · rcases (by fin_cases l₁ <;> simp : l₁ = 0 ∨ l₁ = 1) with rfl | rfl <;>
      simp [liftSingleSampleParamIdx] at h
  · rcases (by fin_cases l₁ <;> simp : l₁ = 0 ∨ l₁ = 1) with rfl | rfl <;>
      simp [liftSingleSampleParamIdx] at h
  · rcases (by fin_cases l₁ <;> simp : l₁ = 0 ∨ l₁ = 1) with rfl | rfl <;>
      rcases (by fin_cases l₂ <;> simp : l₂ = 0 ∨ l₂ = 1) with rfl | rfl
    · simp only [liftSingleSampleParamIdx, Sum.inr.injEq, Sigma.mk.injEq,
        heq_eq_eq, true_and] at h
      obtain ⟨hr, hc⟩ := Prod.mk.inj h
      obtain rfl : r₁ = r₂ := eS.injective (Subtype.ext hr); subst hc; rfl
    · simp only [liftSingleSampleParamIdx, Sum.inr.injEq, Sigma.mk.injEq] at h
      exact absurd h.1 (by decide)
    · simp only [liftSingleSampleParamIdx, Sum.inr.injEq, Sigma.mk.injEq] at h
      exact absurd h.1 (by decide)
    · simp only [liftSingleSampleParamIdx, Sum.inr.injEq, Sigma.mk.injEq,
        heq_eq_eq, true_and] at h
      obtain ⟨hr, hc⟩ := Prod.mk.inj h
      obtain rfl : c₁ = c₂ := eS.injective (Subtype.ext hc); subst hr; rfl

private lemma packSingleSampleParam_comp_lift {K : Type*} {d : Fin 3 → ℕ}
    {S : Finset (Fin (d 1))} (eS : Fin S.card ≃ S)
    (x : Fin (d 0) → K) (y : Fin (d (Fin.last 2)) → K) (Λ : WeightTuple K 1 d) :
    packSingleSampleParam x y Λ ∘ liftSingleSampleParamIdx eS =
      packSingleSampleParam (d := reducedWidths S) x y (restrictWeightTuple eS Λ) := by
  ext p
  rcases p with j | k | ⟨l, r, c⟩
  · rfl
  · rfl
  · fin_cases l <;> rfl

private lemma restrictWeightTuple_gradLoss_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {d : Fin 3 → ℕ} {S : Finset (Fin (d 1))} (eS : Fin S.card ≃ S)
    {x : Fin (d 0) → K} {y : Fin (d (Fin.last 2)) → K} {Λ W : WeightTuple K 1 d}
    (hΛ : ∀ l r c, Λ l r c ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (hsupp : ∀ i : Fin (d 1), i ∉ S → ∀ j : Fin (d 0), W 0 i j = 0) :
    gradLoss (d := reducedWidths S) (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateCol (Fin 1) y)
      (restrictWeightTuple eS Λ) (restrictWeightTuple eS W) = 0 := by
  have hcol_zero : ∀ i : Fin (d 1), i ∉ S → ∀ k : Fin (d (Fin.last 2)), W 1 k i = 0 :=
    fun i hiS ↦ (row_eq_zero_iff_col_eq_zero hΛ hW (0 : Fin 1) i).mp (hsupp i hiS)
  let x' : Fin (reducedWidths S 0) → K := x
  let y' : Fin (reducedWidths S (Fin.last 2)) → K := y
  have hact : ∀ r : Fin S.card,
      hiddenActivation (d := reducedWidths S) x' ((restrictWeightTuple eS W) 0) r =
        hiddenActivation x (W 0) (eS r).1 := fun r ↦ rfl
  have hres : ∀ k : Fin (d (Fin.last 2)),
      outputResidual (d := reducedWidths S) x' y'
        ((restrictWeightTuple eS W) 0) ((restrictWeightTuple eS W) 1) k =
        outputResidual x y (W 0) (W 1) k := by
    intro k
    simp only [outputResidual_def]
    refine congrArg (· - y k) ?_
    calc (∑ r : Fin S.card, restrictWeightTuple eS W 1 k r *
            hiddenActivation (d := reducedWidths S) x' (restrictWeightTuple eS W 0) r)
        = ∑ s : S, W 1 k s.1 * hiddenActivation x (W 0) s.1 := by
          rw [← Equiv.sum_comp eS]; exact Finset.sum_congr rfl fun r _ ↦ rfl
      _ = ∑ i ∈ S, W 1 k i * hiddenActivation x (W 0) i :=
          Finset.sum_coe_sort S (fun i ↦ W 1 k i * hiddenActivation x (W 0) i)
      _ = ∑ i : Fin (d 1), W 1 k i * hiddenActivation x (W 0) i :=
          Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by
            rw [hcol_zero i hiS k, zero_mul]
  refine funext fun l ↦ ?_
  rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1) with rfl | rfl
  · refine funext fun r ↦ funext fun c ↦ ?_
    let c₀ : Fin (d 0) := c
    have h0 := congr_fun (congr_fun (congr_fun hW 0) (eS r).1) c₀
    rw [gradLoss_H_one_m_one_layer0] at h0
    let r' : Fin (reducedWidths S 1) := r
    let c' : Fin (reducedWidths S 0) := c
    change gradLoss (d := reducedWidths S) (Matrix.replicateCol (Fin 1) x')
      (Matrix.replicateCol (Fin 1) y') (restrictWeightTuple eS Λ) (restrictWeightTuple eS W)
      0 r' c' = 0
    rw [gradLoss_H_one_m_one_layer0]
    have hres_sum : (∑ k : Fin (reducedWidths S (Fin.last 2)),
        restrictWeightTuple eS W 1 k r' * outputResidual (d := reducedWidths S) x' y'
          (restrictWeightTuple eS W 0) (restrictWeightTuple eS W 1) k) =
        ∑ k : Fin (d (Fin.last 2)), W 1 k (eS r).1 * outputResidual x y (W 0) (W 1) k :=
      Finset.sum_congr rfl fun k _ ↦ congrArg (W 1 k (eS r).1 * ·) (hres k)
    rw [hres_sum]; exact h0
  · refine funext fun r ↦ funext fun c ↦ ?_
    let r₀ : Fin (d (Fin.last 2)) := r
    have h1 := congr_fun (congr_fun (congr_fun hW 1) r₀) (eS c).1
    rw [gradLoss_H_one_m_one_layer1] at h1
    let r' : Fin (reducedWidths S (Fin.last 2)) := r
    let c' : Fin (reducedWidths S 1) := c
    change gradLoss (d := reducedWidths S) (Matrix.replicateCol (Fin 1) x')
      (Matrix.replicateCol (Fin 1) y') (restrictWeightTuple eS Λ) (restrictWeightTuple eS W)
      1 r' c' = 0
    rw [gradLoss_H_one_m_one_layer1, hres r', hact c']; exact h1

/-- Zero-pattern stratum of critical points for `H = 1, m = 1` indexed by the active hidden
neuron subset `S : Finset (Fin (d 1))`: rows of `W_0` and columns of `W_1` in `S` have all
nonzero entries, while those outside `S` vanish identically. -/
def zeroPatternStratum {R : Type*} [CommRing R] {d : Fin 3 → ℕ}
    (X : Matrix (Fin (d 0)) (Fin 1) R) (Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) R)
    (Λ : WeightTuple R 1 d) (S : Finset (Fin (d 1))) : Set (WeightIdx d → R) :=
  {w ∈ criticalPointSet X Y Λ |
    (∀ i ∈ S, (∀ j, (weightEquiv.symm w) 0 i j ≠ 0) ∧
      (∀ k, (weightEquiv.symm w) 1 k i ≠ 0)) ∧
    (∀ i ∉ S, (∀ j, (weightEquiv.symm w) 0 i j = 0) ∧
      (∀ k, (weightEquiv.symm w) 1 k i = 0))}

theorem zeroPatternStratum_def {R : Type*} [CommRing R] {d : Fin 3 → ℕ}
    (X : Matrix (Fin (d 0)) (Fin 1) R) (Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) R)
    (Λ : WeightTuple R 1 d) (S : Finset (Fin (d 1))) :
    zeroPatternStratum X Y Λ S =
      {w ∈ criticalPointSet X Y Λ |
        (∀ i ∈ S, (∀ j, (weightEquiv.symm w) 0 i j ≠ 0) ∧
          (∀ k, (weightEquiv.symm w) 1 k i ≠ 0)) ∧
        (∀ i ∉ S, (∀ j, (weightEquiv.symm w) 0 i j = 0) ∧
          (∀ k, (weightEquiv.symm w) 1 k i = 0))} := rfl

@[simp]
theorem mem_zeroPatternStratum_iff {R : Type*} [CommRing R] {d : Fin 3 → ℕ}
    (X : Matrix (Fin (d 0)) (Fin 1) R) (Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) R)
    (Λ : WeightTuple R 1 d) (S : Finset (Fin (d 1))) (w : WeightIdx d → R) :
    w ∈ zeroPatternStratum X Y Λ S ↔
      w ∈ criticalPointSet X Y Λ ∧
        (∀ i ∈ S, (∀ j, (weightEquiv.symm w) 0 i j ≠ 0) ∧
          (∀ k, (weightEquiv.symm w) 1 k i ≠ 0)) ∧
        (∀ i ∉ S, (∀ j, (weightEquiv.symm w) 0 i j = 0) ∧
          (∀ k, (weightEquiv.symm w) 1 k i = 0)) := Iff.rfl

private lemma criticalPointSet_eq_biUnion_zeroPatternStratum
    {d : Fin 3 → ℕ} (hd0 : 0 < d 0)
    {x : Fin (d 0) → ℂ} {y : Fin (d (Fin.last 2)) → ℂ} {Λ : WeightTuple ℂ 1 d}
    (hx : ∀ j, x j ≠ 0) (hy : ∀ k, y k ≠ 0) (hΛ : ∀ l r c, Λ l r c ≠ 0) :
    let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
    let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
    (criticalPointSet X Y Λ =
      ⋃ S ∈ (Finset.univ : Finset (Finset (Fin (d 1)))), zeroPatternStratum X Y Λ S) ∧
    (∀ S₁ S₂ : Finset (Fin (d 1)), S₁ ≠ S₂ →
      Disjoint (zeroPatternStratum X Y Λ S₁) (zeroPatternStratum X Y Λ S₂)) := by
  classical
  let j₀ : Fin (d 0) := ⟨0, hd0⟩
  let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
  let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
  let supp : (WeightIdx d → ℂ) → Finset (Fin (d 1)) := fun w ↦
    Finset.univ.filter fun i : Fin (d 1) ↦ (weightEquiv.symm w) 0 i j₀ ≠ 0
  have hgrad : ∀ w ∈ criticalPointSet X Y Λ, gradLoss X Y Λ (weightEquiv.symm w) = 0 :=
    fun w hw ↦ by ext l r c; have he := hw ⟨l, r, c⟩; rwa [eval_gradLossPoly] at he
  refine ⟨?_, ?_⟩
  · ext w
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, mem_zeroPatternStratum_iff]
    refine ⟨fun hw ↦ ⟨supp w, hw, fun i hi ↦ ⟨?_, ?_⟩, fun i hi ↦ ⟨?_, ?_⟩⟩,
      fun ⟨_, hw, _⟩ ↦ hw⟩
    · have hi0 : (weightEquiv.symm w) 0 i j₀ ≠ 0 := (Finset.mem_filter.mp hi).2
      exact fun j ↦ (forall_layer0_ne_zero_iff_of_gradLoss_eq_zero hd0 hx
        (fun r c ↦ hΛ 0 r c) (hgrad w hw) i).mpr hi0 j
    · intro k hk0
      have hi0 : (weightEquiv.symm w) 0 i j₀ ≠ 0 := (Finset.mem_filter.mp hi).2
      have hcol : ∀ k', (weightEquiv.symm w) 1 k' i = 0 :=
        col_last_eq_zero_of_entry_eq_zero hy hΛ (hgrad w hw) k i hk0
      exact hi0 ((row_eq_zero_iff_col_eq_zero hΛ (hgrad w hw) (0 : Fin 1) i).mpr hcol j₀)
    · have hi0 : (weightEquiv.symm w) 0 i j₀ = 0 :=
        by_contra fun hne ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      exact row_zero_eq_zero_of_entry_eq_zero hx hΛ (hgrad w hw) i j₀ hi0
    · have hi0 : (weightEquiv.symm w) 0 i j₀ = 0 :=
        by_contra fun hne ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      exact (row_eq_zero_iff_col_eq_zero hΛ (hgrad w hw) (0 : Fin 1) i).mp
        (row_zero_eq_zero_of_entry_eq_zero hx hΛ (hgrad w hw) i j₀ hi0)
  · intro S₁ S₂ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    apply hne
    ext i
    refine ⟨fun hi ↦ by_contra fun hi2 ↦ (hw₁.2.1 i hi).1 j₀ ((hw₂.2.2 i hi2).1 j₀),
      fun hi ↦ by_contra fun hi1 ↦ (hw₂.2.1 i hi).1 j₀ ((hw₁.2.2 i hi1).1 j₀)⟩

private lemma exists_poly_ne_zero_zeroPattern_strata {d : Fin 3 → ℕ} (hd0 : 0 < d 0) :
    ∃ Q : MvPolynomial (SingleSampleParamIdx d) ℂ, Q ≠ 0 ∧
      ∀ (x : Fin (d 0) → ℂ) (y : Fin (d (Fin.last 2)) → ℂ) (Λ : WeightTuple ℂ 1 d),
        MvPolynomial.eval (packSingleSampleParam x y Λ) Q ≠ 0 →
        let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
        let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
        (criticalPointSet X Y Λ =
          ⋃ S ∈ (Finset.univ : Finset (Finset (Fin (d 1)))), zeroPatternStratum X Y Λ S) ∧
        (∀ S₁ S₂ : Finset (Fin (d 1)), S₁ ≠ S₂ →
          Disjoint (zeroPatternStratum X Y Λ S₁) (zeroPatternStratum X Y Λ S₂)) ∧
        (∀ S : Finset (Fin (d 1)),
          (zeroPatternStratum X Y Λ S).Finite ∧
            (zeroPatternStratum X Y Λ S).ncard ≤ (4 * d (Fin.last 2)) ^ S.card) ∧
        (criticalPointSet X Y Λ).Finite ∧
        (criticalPointSet X Y Λ).ncard ≤ (1 + 4 * d (Fin.last 2)) ^ d 1 := by
  classical
  let Q_x : MvPolynomial (SingleSampleParamIdx d) ℂ := ∏ j : Fin (d 0), MvPolynomial.X (Sum.inl j)
  let Q_y : MvPolynomial (SingleSampleParamIdx d) ℂ :=
    ∏ k : Fin (d (Fin.last 2)), MvPolynomial.X (Sum.inr (Sum.inl k))
  let Q_Λ : MvPolynomial (SingleSampleParamIdx d) ℂ :=
    ∏ e : WeightIdx d, MvPolynomial.X (Sum.inr (Sum.inr e))
  have h_sub : ∀ S : Finset (Fin (d 1)),
      ∃ QS : MvPolynomial (SingleSampleParamIdx d) ℂ, QS ≠ 0 ∧
        ∀ (x : Fin (d 0) → ℂ) (y : Fin (d (Fin.last 2)) → ℂ) (Λ : WeightTuple ℂ 1 d),
          MvPolynomial.eval (packSingleSampleParam x y Λ) QS ≠ 0 →
          let eS : Fin S.card ≃ S := S.equivFin.symm
          let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
          let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
          (torusCriticalLayer0Set (d := reducedWidths S) X Y (restrictWeightTuple eS Λ)).Finite ∧
            (torusCriticalLayer0Set (d := reducedWidths S) X Y (restrictWeightTuple eS Λ)).ncard ≤
              (4 * d (Fin.last 2)) ^ S.card := by
    intro S; let eS : Fin S.card ≃ S := S.equivFin.symm
    obtain ⟨Q₀, hQ₀_ne, hQ₀⟩ :=
      exists_poly_ne_zero_ncard_torusCriticalLayer0Set_le (d := reducedWidths S) hd0
    let QS : MvPolynomial (SingleSampleParamIdx d) ℂ :=
      MvPolynomial.rename (liftSingleSampleParamIdx eS) Q₀
    refine ⟨QS, (MvPolynomial.rename_injective _ (liftSingleSampleParamIdx_injective eS)).ne
      hQ₀_ne, fun x y Λ hQS ↦ ?_⟩
    have hQ₀_eval : MvPolynomial.eval
        (packSingleSampleParam (d := reducedWidths S) x y (restrictWeightTuple eS Λ)) Q₀ ≠ 0 := by
      rw [← packSingleSampleParam_comp_lift eS x y Λ, ← MvPolynomial.eval_rename]; exact hQS
    simpa [reducedWidths] using hQ₀ x y (restrictWeightTuple eS Λ) hQ₀_eval
  choose QS hQS_ne hQS using h_sub
  let Q : MvPolynomial (SingleSampleParamIdx d) ℂ :=
    Q_x * Q_y * Q_Λ * ∏ S : Finset (Fin (d 1)), QS S
  have hQ_ne : Q ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ MvPolynomial.X_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ MvPolynomial.X_ne_zero _))
    (Finset.prod_ne_zero_iff.mpr fun e _ ↦ MvPolynomial.X_ne_zero _))
    (Finset.prod_ne_zero_iff.mpr fun S _ ↦ hQS_ne S)
  refine ⟨Q, hQ_ne, fun x y Λ hQ ↦ ?_⟩
  let X₁ : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
  let Y₁ : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
  let θ := packSingleSampleParam x y Λ
  have hx : ∀ j, x j ≠ 0 := fun j h0 ↦ hQ (by
    change MvPolynomial.eval θ Q = 0; dsimp only [Q, Q_x]
    simp only [map_mul, map_prod, MvPolynomial.eval_X]
    erw [Finset.prod_eq_zero (Finset.mem_univ j) h0]; ring)
  have hy : ∀ k, y k ≠ 0 := fun k h0 ↦ hQ (by
    change MvPolynomial.eval θ Q = 0; dsimp only [Q, Q_y]
    simp only [map_mul, map_prod, MvPolynomial.eval_X]
    erw [Finset.prod_eq_zero (Finset.mem_univ k) h0]; ring)
  have hΛ : ∀ l r c, Λ l r c ≠ 0 := fun l r c h0 ↦ hQ (by
    change MvPolynomial.eval θ Q = 0; dsimp only [Q, Q_Λ]
    simp only [map_mul, map_prod, MvPolynomial.eval_X]
    have he : θ (Sum.inr (Sum.inr ⟨l, r, c⟩)) = 0 := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨l, r, c⟩) he]; ring)
  have hQS_eval : ∀ S : Finset (Fin (d 1)), MvPolynomial.eval θ (QS S) ≠ 0 := fun S h0 ↦ hQ (by
    change MvPolynomial.eval θ Q = 0; dsimp only [Q]; simp only [map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ S) h0]; ring)
  have hgrad_w : ∀ w ∈ criticalPointSet X₁ Y₁ Λ,
      gradLoss X₁ Y₁ Λ (weightEquiv.symm w) = 0 := fun w hw ↦ by
    ext l r c; have he := hw ⟨l, r, c⟩; rwa [eval_gradLossPoly] at he
  obtain ⟨hunion, hdisj⟩ := criticalPointSet_eq_biUnion_zeroPatternStratum hd0 hx hy hΛ
  have hfiber_bound : ∀ S : Finset (Fin (d 1)),
      (zeroPatternStratum X₁ Y₁ Λ S).Finite ∧
        (zeroPatternStratum X₁ Y₁ Λ S).ncard ≤ (4 * d (Fin.last 2)) ^ S.card := fun S ↦ by
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let πS : (WeightIdx d → ℂ) → (WeightIdx (reducedWidths S) → ℂ) := fun w ↦
      weightEquiv (restrictWeightTuple eS (weightEquiv.symm w))
    have hmap_sub : πS '' zeroPatternStratum X₁ Y₁ Λ S ⊆
        torusCriticalLayer0Set (d := reducedWidths S) X₁ Y₁ (restrictWeightTuple eS Λ) := by
      rintro _ ⟨w, hw, rfl⟩
      have hgrad_red := restrictWeightTuple_gradLoss_eq_zero eS hΛ (hgrad_w w hw.1)
        (fun i hiS ↦ (hw.2.2 i hiS).1)
      refine ⟨fun e ↦ (eval_gradLossPoly (d := reducedWidths S) X₁ Y₁
        (restrictWeightTuple eS Λ) (πS w) e).trans
        (congr_fun (congr_fun (congr_fun hgrad_red e.1) e.2.1) e.2.2),
        fun r c ↦ (hw.2.1 (eS r).1 (eS r).2).1 c⟩
    have hinj : Set.InjOn πS (zeroPatternStratum X₁ Y₁ Λ S) := fun w₁ hw₁ w₂ hw₂ hπ ↦ by
      apply weightEquiv.symm.injective; refine funext fun l ↦ ?_
      rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1) with rfl | rfl
      · refine funext fun r ↦ funext fun c ↦ ?_
        by_cases hrS : r ∈ S
        · have h := congr_fun hπ ⟨0, eS.symm ⟨r, hrS⟩, c⟩
          change (weightEquiv.symm w₁) 0 (eS (eS.symm ⟨r, hrS⟩)).1 c =
            (weightEquiv.symm w₂) 0 (eS (eS.symm ⟨r, hrS⟩)).1 c at h
          rwa [Equiv.apply_symm_apply] at h
        · exact ((hw₁.2.2 r hrS).1 c).trans ((hw₂.2.2 r hrS).1 c).symm
      · refine funext fun r ↦ funext fun c ↦ ?_
        by_cases hcS : c ∈ S
        · have h := congr_fun hπ ⟨1, r, eS.symm ⟨c, hcS⟩⟩
          change (weightEquiv.symm w₁) 1 r (eS (eS.symm ⟨c, hcS⟩)).1 =
            (weightEquiv.symm w₂) 1 r (eS (eS.symm ⟨c, hcS⟩)).1 at h
          rwa [Equiv.apply_symm_apply] at h
        · exact ((hw₁.2.2 c hcS).2 r).trans ((hw₂.2.2 c hcS).2 r).symm
    obtain ⟨hfinT, hcardT⟩ := hQS S x y Λ (hQS_eval S)
    have hfin_f : (zeroPatternStratum X₁ Y₁ Λ S).Finite :=
      Set.Finite.of_finite_image (hfinT.subset hmap_sub) hinj
    refine ⟨hfin_f, ?_⟩
    calc (zeroPatternStratum X₁ Y₁ Λ S).ncard =
          (πS '' zeroPatternStratum X₁ Y₁ Λ S).ncard := hinj.ncard_image.symm
      _ ≤ (torusCriticalLayer0Set (d := reducedWidths S) X₁ Y₁
            (restrictWeightTuple eS Λ)).ncard := Set.ncard_le_ncard hmap_sub hfinT
      _ ≤ (4 * d (Fin.last 2)) ^ S.card := hcardT
  dsimp only
  refine ⟨hunion, hdisj, hfiber_bound, ?_, ?_⟩
  · rw [hunion]
    exact (Finset.univ : Finset (Finset (Fin (d 1)))).finite_toSet.biUnion
      fun S _ ↦ (hfiber_bound S).1
  · have hsum : (∑ S : Finset (Fin (d 1)), (4 * d (Fin.last 2)) ^ S.card) =
        (1 + 4 * d (Fin.last 2)) ^ d 1 := by
      have h := @Finset.prod_one_add _ ℕ _ (fun _ ↦ 4 * d (Fin.last 2))
        (Finset.univ : Finset (Fin (d 1)))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h
      simp_rw [Finset.prod_const] at h
      exact h.symm
    have hbiUnion_le : ∀ (U : Finset (Finset (Fin (d 1)))),
        (⋃ S ∈ U, zeroPatternStratum X₁ Y₁ Λ S).ncard ≤
          ∑ S ∈ U, (zeroPatternStratum X₁ Y₁ Λ S).ncard := fun U ↦ by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    rw [hunion]
    calc (⋃ S ∈ (Finset.univ : Finset (Finset (Fin (d 1)))),
            zeroPatternStratum X₁ Y₁ Λ S).ncard
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d 1)))),
            (zeroPatternStratum X₁ Y₁ Λ S).ncard := hbiUnion_le Finset.univ
      _ ≤ ∑ S : Finset (Fin (d 1)), (4 * d (Fin.last 2)) ^ S.card :=
          Finset.sum_le_sum fun S _ ↦ (hfiber_bound S).2
      _ = (1 + 4 * d (Fin.last 2)) ^ d 1 := hsum

/-- **Corollary 3 (`cor:reduced`)**: for a linear neural network with one hidden layer (`H = 1`)
trained on a single data point (`m = 1`), there exists a nonzero polynomial `Q` in `(x, y, Λ)` over
`ℂ` such that whenever `eval (x, y, Λ) Q ≠ 0`, the set of all complex critical points is finite and
has cardinality at most `(1 + 4 * d (Fin.last 2)) ^ d 1`. -/
theorem exists_poly_ne_zero_ncard_criticalPointSet_le_reduced {d : Fin 3 → ℕ} :
    ∃ Q : MvPolynomial (SingleSampleParamIdx d) ℂ, Q ≠ 0 ∧
      ∀ (x : Fin (d 0) → ℂ) (y : Fin (d (Fin.last 2)) → ℂ) (Λ : WeightTuple ℂ 1 d),
        MvPolynomial.eval (packSingleSampleParam x y Λ) Q ≠ 0 →
        let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
        let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
        (criticalPointSet X Y Λ).Finite ∧
          (criticalPointSet X Y Λ).ncard ≤ (1 + 4 * d (Fin.last 2)) ^ d 1 := by
  by_cases hd0 : 0 < d 0
  · obtain ⟨Q, hQ_ne, hQ⟩ := exists_poly_ne_zero_zeroPattern_strata hd0
    exact ⟨Q, hQ_ne, fun x y Λ hQ_eval ↦ (hQ x y Λ hQ_eval).2.2.2⟩
  · have hd0_zero : d 0 = 0 := Nat.eq_zero_of_not_pos hd0
    let Q : MvPolynomial (SingleSampleParamIdx d) ℂ :=
      ∏ e : WeightIdx d, MvPolynomial.X (Sum.inr (Sum.inr e))
    refine ⟨Q, Finset.prod_ne_zero_iff.mpr fun _ _ ↦ MvPolynomial.X_ne_zero _,
      fun x y Λ hQ_eval ↦ ?_⟩
    have hΛ : ∀ e : WeightIdx d, Λ e.1 e.2.1 e.2.2 ≠ 0 := fun e he0 ↦ hQ_eval (by
      simp only [Q, map_prod, MvPolynomial.eval_X]
      exact Finset.prod_eq_zero (Finset.mem_univ e) he0)
    let X₁ := Matrix.replicateCol (Fin 1) x; let Y₁ := Matrix.replicateCol (Fin 1) y
    have hXXt : X₁ * X₁ᵀ = 0 := by ext a b; exact Fin.elim0 (hd0_zero ▸ a)
    have hYXt : Y₁ * X₁ᵀ = 0 := by ext a b; exact Fin.elim0 (hd0_zero ▸ b)
    have hcrit_eq : criticalPointSet X₁ Y₁ Λ = ({0} : Set (WeightIdx d → ℂ)) := by
      ext w
      simp only [mem_criticalPointSet_iff, eval_gradLossPoly, gradLoss_def,
        Matrix.mul_assoc (totalWeightMatrix _), hXXt, hYXt, Matrix.mul_zero, sub_zero,
        Matrix.zero_mul, zero_add, Matrix.hadamard_apply, weightEquiv_symm_apply,
        Set.mem_singleton_iff]
      exact ⟨fun hw ↦ funext fun e ↦ (mul_eq_zero.mp (hw e)).resolve_left (hΛ e),
        by rintro rfl e; simp⟩
    dsimp only; rw [hcrit_eq, Set.ncard_singleton]
    exact ⟨Set.finite_singleton 0, one_le_pow₀ (by omega)⟩

/-- Real-parameter version of Corollary 3 (`cor:reduced`): there exists a nonzero real polynomial
`QR` in `(x, y, Λ)` over `ℝ` such that whenever `eval (x, y, Λ) QR ≠ 0`, the complex critical
points of the embedded real system for `H = 1, m = 1` are finite and number at most
`(1 + 4 * d (Fin.last 2)) ^ d 1`. -/
theorem exists_real_poly_ne_zero_ncard_criticalPointSet_le_reduced {d : Fin 3 → ℕ} :
    ∃ QR : MvPolynomial (SingleSampleParamIdx d) ℝ, QR ≠ 0 ∧
      ∀ (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last 2)) → ℝ) (Λ : WeightTuple ℝ 1 d),
        MvPolynomial.eval (packSingleSampleParam x y Λ) QR ≠ 0 →
        let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (Complex.ofReal ∘ x)
        let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ :=
          Matrix.replicateCol (Fin 1) (Complex.ofReal ∘ y)
        let ΛC : WeightTuple ℂ 1 d := fun i ↦ (Λ i).map Complex.ofReal
        (criticalPointSet X Y ΛC).Finite ∧
          (criticalPointSet X Y ΛC).ncard ≤ (1 + 4 * d (Fin.last 2)) ^ d 1 := by
  obtain ⟨Q, hQ_ne, hQ⟩ := exists_poly_ne_zero_ncard_criticalPointSet_le_reduced
  obtain ⟨QR, hQR_ne, hiff⟩ := exists_real_poly_ne_zero_iff_eval_complex Q hQ_ne
  refine ⟨QR, hQR_ne, fun x y Λ hQR ↦ ?_⟩
  let ΛC : WeightTuple ℂ 1 d := fun i ↦ (Λ i).map Complex.ofReal
  have hcomp : Complex.ofReal ∘ packSingleSampleParam x y Λ =
      packSingleSampleParam (Complex.ofReal ∘ x) (Complex.ofReal ∘ y) ΛC := by
    ext p; rcases p with _ | _ | ⟨_, _, _⟩ <;> rfl
  have hiff' := (hiff (packSingleSampleParam x y Λ)).mp hQR
  rw [hcomp] at hiff'; exact hQ _ _ _ hiff'

end ReducedSingleHiddenLayerBound

section SectionFourExamplesAndConjecture

/-- Numerical verification of Example 4.1 (`main.tex:438-462`) for `H = 1, m = 1` and
`d_x = d_y = d_1 = 2`: `N = 8`, classical Bézout bound `3^8 = 6561`, torus bound `(4 * 2)^2 = 64`,
and total bound `(1 + 4 * 2)^2 = 81 = 64 + 8 + 8 + 1`. -/
theorem example_H1_m1_222_bounds :
    Fintype.card (WeightIdx (![2, 2, 2] : Fin 3 → ℕ)) = 8 ∧
      (2 * 1 + 1) ^ 8 = 6561 ∧
      (4 * 2) ^ 2 = 64 ∧
      (1 + 4 * 2) ^ 2 = 81 ∧
      ∑ r ∈ Finset.range 3, Nat.choose 2 r * (4 * 2) ^ (2 - r) = 81 := by
  decide

/-- Zero-pattern stratum decomposition and bounds for Example 4.1 (`main.tex:438-462`): for
`H = 1, m = 1` and `d = ![2, 2, 2]`, outside the zero locus of a nonzero polynomial `Q`,
`criticalPointSet X Y Λ` partitions into the four zero-pattern strata indexed by
`S : Finset (Fin 2)` (`Finset.univ`, `{1}`, `{0}`, `∅`) with cardinalities at most
`64, 8, 8, 1` respectively and total cardinality at most `81`. -/
theorem example_H1_m1_222_flavor_bounds :
    let d : Fin 3 → ℕ := ![2, 2, 2]
    ∃ Q : MvPolynomial (SingleSampleParamIdx d) ℂ, Q ≠ 0 ∧
      ∀ (x : Fin (d 0) → ℂ) (y : Fin (d (Fin.last 2)) → ℂ) (Λ : WeightTuple ℂ 1 d),
        MvPolynomial.eval (packSingleSampleParam x y Λ) Q ≠ 0 →
        let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
        let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
        let i0 : Fin (d 1) := ⟨0, by decide⟩
        let i1 : Fin (d 1) := ⟨1, by decide⟩
        (criticalPointSet X Y Λ =
          zeroPatternStratum X Y Λ Finset.univ ∪
            zeroPatternStratum X Y Λ {i1} ∪
            zeroPatternStratum X Y Λ {i0} ∪
            zeroPatternStratum X Y Λ ∅) ∧
        (criticalPointSet X Y Λ =
          ⋃ S : Finset (Fin (d 1)), zeroPatternStratum X Y Λ S) ∧
        (∀ S₁ S₂ : Finset (Fin (d 1)), S₁ ≠ S₂ →
          Disjoint (zeroPatternStratum X Y Λ S₁) (zeroPatternStratum X Y Λ S₂)) ∧
        (∀ S : Finset (Fin (d 1)), (zeroPatternStratum X Y Λ S).Finite) ∧
        (zeroPatternStratum X Y Λ Finset.univ).ncard ≤ 64 ∧
        (zeroPatternStratum X Y Λ {i1}).ncard ≤ 8 ∧
        (zeroPatternStratum X Y Λ {i0}).ncard ≤ 8 ∧
        (zeroPatternStratum X Y Λ ∅).ncard ≤ 1 ∧
        (criticalPointSet X Y Λ).Finite ∧
        (criticalPointSet X Y Λ).ncard ≤ 81 := by
  intro d
  obtain ⟨Q, hQ_ne, hQ⟩ := exists_poly_ne_zero_zeroPattern_strata (by decide : 0 < d 0)
  refine ⟨Q, hQ_ne, fun x y Λ hQ_eval ↦ ?_⟩
  obtain ⟨hunion, hdisj, hstrata, hfin_tot, hcard_tot⟩ := hQ x y Λ hQ_eval
  set X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
  set Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
  let i0 : Fin (d 1) := ⟨0, by decide⟩
  let i1 : Fin (d 1) := ⟨1, by decide⟩
  have huniv_eq : (Finset.univ : Finset (Finset (Fin (d 1)))) =
      {Finset.univ, {i1}, {i0}, ∅} := by decide
  have hunion4 : criticalPointSet X Y Λ =
      zeroPatternStratum X Y Λ Finset.univ ∪ zeroPatternStratum X Y Λ {i1} ∪
        zeroPatternStratum X Y Λ {i0} ∪ zeroPatternStratum X Y Λ ∅ := by
    rw [hunion, huniv_eq]; simp [Set.union_assoc]
  refine ⟨hunion4, by simpa using hunion, hdisj, fun S ↦ (hstrata S).1,
    (hstrata Finset.univ).2.trans_eq (by decide), (hstrata {i1}).2.trans_eq (by decide),
    (hstrata {i0}).2.trans_eq (by decide), (hstrata ∅).2.trans_eq (by decide),
    hfin_tot, hcard_tot.trans_eq (by decide)⟩

/-- Verification of the first part of Example 4.2 (`main.tex:463-466`): for `H = 1, m = 1` and
`d_x = d_y = 1, d_1 = 2`, whenever
`Λ 0 0 0 * Λ 1 0 0 ≠ Λ 0 1 0 * Λ 1 0 1`, there are no complex critical points in `(ℂ^*)^N`. -/
theorem example_H1_m1_112_torus_empty
    {x : Fin ((![1, 2, 1] : Fin 3 → ℕ) 0) → ℂ}
    {y : Fin ((![1, 2, 1] : Fin 3 → ℕ) (Fin.last 2)) → ℂ}
    {Λ : WeightTuple ℂ 1 (![1, 2, 1] : Fin 3 → ℕ)}
    (hgen : Λ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ * Λ 1 ⟨0, by decide⟩ ⟨0, by decide⟩ ≠
      Λ 0 ⟨1, by decide⟩ ⟨0, by decide⟩ * Λ 1 ⟨0, by decide⟩ ⟨1, by decide⟩) :
    torusCriticalLayer0Set (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateCol (Fin 1) y) Λ = ∅ := by
  let i0 : Fin ((![1, 2, 1] : Fin 3 → ℕ) 0) := ⟨0, by decide⟩
  let h0 : Fin ((![1, 2, 1] : Fin 3 → ℕ) 1) := ⟨0, by decide⟩
  let h1 : Fin ((![1, 2, 1] : Fin 3 → ℕ) 1) := ⟨1, by decide⟩
  let y0 : Fin ((![1, 2, 1] : Fin 3 → ℕ) (Fin.last 2)) := ⟨0, by decide⟩
  set X := Matrix.replicateCol (Fin 1) x
  set Y := Matrix.replicateCol (Fin 1) y
  ext w
  simp only [torusCriticalLayer0Set_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hcrit, hw_ne⟩
  let W : WeightTuple ℂ 1 (![1, 2, 1] : Fin 3 → ℕ) := weightEquiv.symm w
  have hgrad : gradLoss X Y Λ W = 0 := by
    ext l r c; have he := hcrit ⟨l, r, c⟩; rwa [eval_gradLossPoly] at he
  have ha0 : W 0 h0 i0 ≠ 0 := hw_ne h0 i0
  have ha1 : W 0 h1 i0 ≠ 0 := hw_ne h1 i0
  have h00 : gradLoss X Y Λ W 0 h0 i0 = 0 := congr_fun (congr_fun (congr_fun hgrad 0) h0) i0
  have h01 : gradLoss X Y Λ W 0 h1 i0 = 0 := congr_fun (congr_fun (congr_fun hgrad 0) h1) i0
  have h10 : gradLoss X Y Λ W 1 y0 h0 = 0 := congr_fun (congr_fun (congr_fun hgrad 1) y0) h0
  have h11 : gradLoss X Y Λ W 1 y0 h1 = 0 := congr_fun (congr_fun (congr_fun hgrad 1) y0) h1
  rw [gradLoss_H_one_m_one_layer0] at h00 h01
  rw [gradLoss_H_one_m_one_layer1] at h10 h11
  simp only [hiddenActivation_def] at h00 h01 h10 h11
  have hsum_i : ∀ f : Fin ((![1, 2, 1] : Fin 3 → ℕ) 0) → ℂ, ∑ j, f j = f i0 := fun f ↦
    Finset.sum_eq_single i0 (fun j _ hj ↦ absurd (Fin.ext (Nat.lt_one_iff.mp j.2)) hj)
      (fun h ↦ absurd (Finset.mem_univ i0) h)
  have hsum_y : ∀ f : Fin ((![1, 2, 1] : Fin 3 → ℕ) (Fin.last 2)) → ℂ, ∑ k, f k = f y0 := fun f ↦
    Finset.sum_eq_single y0 (fun k _ hk ↦ absurd (Fin.ext (Nat.lt_one_iff.mp k.2)) hk)
      (fun h ↦ absurd (Finset.mem_univ y0) h)
  rw [hsum_y] at h00 h01
  rw [hsum_i] at h10 h11
  set R : ℂ := outputResidual x y (W 0) (W 1) y0
  have hid0 : Λ 0 h0 i0 * Λ 1 y0 h0 = R ^ 2 * x i0 ^ 2 := by
    have hmul : W 0 h0 i0 * (Λ 0 h0 i0 * Λ 1 y0 h0 - R ^ 2 * x i0 ^ 2) = 0 := by
      linear_combination Λ 1 y0 h0 * h00 - R * x i0 * h10
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha0)
  have hid1 : Λ 0 h1 i0 * Λ 1 y0 h1 = R ^ 2 * x i0 ^ 2 := by
    have hmul : W 0 h1 i0 * (Λ 0 h1 i0 * Λ 1 y0 h1 - R ^ 2 * x i0 ^ 2) = 0 := by
      linear_combination Λ 1 y0 h1 * h01 - R * x i0 * h11
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha1)
  exact hgen (hid0.trans hid1.symm)

private lemma sum_fin_two_eq_add {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 2)
    {a b : Fin n} (hab : a ≠ b) (f : Fin n → α) :
    ∑ x : Fin n, f x = f a + f b := by
  subst hn; fin_cases a <;> fin_cases b <;> simp_all [Fin.sum_univ_two, add_comm]

private lemma sq_eq_set_ncard_eq_two {a : ℂ} (ha : a ≠ 0) :
    {z : ℂ | z ^ 2 = a}.Finite ∧ {z : ℂ | z ^ 2 = a}.ncard = 2 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.isSquare a
  have hr_sq : r ^ 2 = a := by rw [sq, ← hr]
  have hset : {z : ℂ | z ^ 2 = a} = {r, -r} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ← hr_sq]
    exact sq_eq_sq_iff_eq_or_eq_neg
  have hne : r ≠ -r := fun heq ↦ ha (by
    have hr0 : r = 0 :=
      (mul_eq_zero.mp (by linear_combination heq : (2 : ℂ) * r = 0)).resolve_left (by norm_num)
    rw [← hr_sq, hr0]; norm_num)
  rw [hset]; exact ⟨Set.toFinite _, Set.ncard_pair hne⟩

private lemma two_step_sq_set_ncard_eq_four {c₁ : ℂ} (hc₁ : c₁ ≠ 0) {f : ℂ → ℂ}
    (hf : ∀ u : ℂ, u ^ 2 = c₁ → f u ≠ 0) :
    {p : ℂ × ℂ | p.1 ^ 2 = c₁ ∧ p.2 ^ 2 = f p.1}.Finite ∧
      {p : ℂ × ℂ | p.1 ^ 2 = c₁ ∧ p.2 ^ 2 = f p.1}.ncard = 4 := by
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.isSquare c₁
  have hr₁_sq : r₁ ^ 2 = c₁ := by rw [sq, ← hr₁]
  have hne : r₁ ≠ -r₁ := fun heq ↦ hc₁ (by
    have hr0 : r₁ = 0 :=
      (mul_eq_zero.mp (by linear_combination heq : (2 : ℂ) * r₁ = 0)).resolve_left (by norm_num)
    rw [← hr₁_sq, hr0]; norm_num)
  let T₁ : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 = r₁ ∧ p.2 ^ 2 = f r₁}
  let T₂ : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 = -r₁ ∧ p.2 ^ 2 = f (-r₁)}
  have hunion : {p : ℂ × ℂ | p.1 ^ 2 = c₁ ∧ p.2 ^ 2 = f p.1} = T₁ ∪ T₂ := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, T₁, T₂]
    refine ⟨fun ⟨hu, hv⟩ ↦ ?_, ?_⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hr₁_sq.symm) with rfl | rfl
      · exact Or.inl ⟨rfl, hv⟩
      · exact Or.inr ⟨rfl, hv⟩
    · rintro (⟨rfl, hv⟩ | ⟨rfl, hv⟩)
      · exact ⟨hr₁_sq, hv⟩
      · exact ⟨by rw [neg_sq, hr₁_sq], hv⟩
  have hdisj : Disjoint T₁ T₂ :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2)
  have hT₁_eq : T₁ = Prod.mk r₁ '' {v : ℂ | v ^ 2 = f r₁} := by
    ext ⟨u, v⟩; simp only [T₁, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨v, h2, h1.symm, rfl⟩, fun ⟨w, hw, h1, h2⟩ ↦ ⟨h1.symm, h2 ▸ hw⟩⟩
  have hT₂_eq : T₂ = Prod.mk (-r₁) '' {v : ℂ | v ^ 2 = f (-r₁)} := by
    ext ⟨u, v⟩; simp only [T₂, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨v, h2, h1.symm, rfl⟩, fun ⟨w, hw, h1, h2⟩ ↦ ⟨h1.symm, h2 ▸ hw⟩⟩
  obtain ⟨hfin1, hcard1⟩ := sq_eq_set_ncard_eq_two (hf r₁ hr₁_sq)
  obtain ⟨hfin2, hcard2⟩ := sq_eq_set_ncard_eq_two (hf (-r₁) (by rw [neg_sq, hr₁_sq]))
  have hT₁_fin : T₁.Finite := hT₁_eq ▸ hfin1.image (Prod.mk r₁)
  have hT₂_fin : T₂.Finite := hT₂_eq ▸ hfin2.image (Prod.mk (-r₁))
  rw [hunion]
  refine ⟨hT₁_fin.union hT₂_fin, ?_⟩
  rw [Set.ncard_union_eq hdisj hT₁_fin hT₂_fin, hT₁_eq, hT₂_eq,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), hcard1, hcard2]

private lemma example_H1_m1_112_singleton_stratum_card
    {x : Fin ((![1, 2, 1] : Fin 3 → ℕ) 0) → ℂ}
    {y : Fin ((![1, 2, 1] : Fin 3 → ℕ) (Fin.last 2)) → ℂ}
    {Λ : WeightTuple ℂ 1 (![1, 2, 1] : Fin 3 → ℕ)}
    (hx0 : x ⟨0, by decide⟩ ≠ 0) (hΛ0 : ∀ r c, Λ 0 r c ≠ 0) (hΛ1 : ∀ r c, Λ 1 r c ≠ 0)
    (k k' : Fin ((![1, 2, 1] : Fin 3 → ℕ) 1)) (hk_ne : k ≠ k')
    (hxyΛ : x ⟨0, by decide⟩ ^ 2 * y ⟨0, by decide⟩ ^ 2 ≠
      Λ 0 k ⟨0, by decide⟩ * Λ 1 ⟨0, by decide⟩ k) :
    let X : Matrix (Fin ((![1, 2, 1] : Fin 3 → ℕ) 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
    let Y : Matrix (Fin ((![1, 2, 1] : Fin 3 → ℕ) (Fin.last 2))) (Fin 1) ℂ :=
      Matrix.replicateCol (Fin 1) y
    (zeroPatternStratum X Y Λ {k}).Finite ∧ (zeroPatternStratum X Y Λ {k}).ncard = 4 := by
  let d : Fin 3 → ℕ := ![1, 2, 1]
  let i0 : Fin (d 0) := ⟨0, by decide⟩; let y0 : Fin (d (Fin.last 2)) := ⟨0, by decide⟩
  let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
  let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
  have hi_uniq : ∀ j : Fin (d 0), j = i0 := fun j ↦ Fin.ext (Nat.lt_one_iff.mp j.2)
  have hy_uniq : ∀ s : Fin (d (Fin.last 2)), s = y0 := fun s ↦ Fin.ext (Nat.lt_one_iff.mp s.2)
  have hk_or : ∀ r : Fin (d 1), r = k ∨ r = k' := fun r ↦ by
    have : r.1 < 2 ∧ k.1 < 2 ∧ k'.1 < 2 ∧ k.1 ≠ k'.1 :=
      ⟨r.2, k.2, k'.2, fun h ↦ hk_ne (Fin.ext h)⟩
    rcases (by omega : r.1 = k.1 ∨ r.1 = k'.1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hsum_i : ∀ f : Fin (d 0) → ℂ, ∑ j, f j = f i0 := fun f ↦
    Finset.sum_eq_single i0 (fun j _ hj ↦ absurd (hi_uniq j) hj) (by simp)
  have hsum_y : ∀ f : Fin (d (Fin.last 2)) → ℂ, ∑ s, f s = f y0 := fun f ↦
    Finset.sum_eq_single y0 (fun s _ hs ↦ absurd (hy_uniq s) hs) (by simp)
  let c₁ : ℂ := Λ 0 k i0 * Λ 1 y0 k / x i0 ^ 2
  have hc₁ : c₁ ≠ 0 := div_ne_zero (mul_ne_zero (hΛ0 k i0) (hΛ1 y0 k)) (pow_ne_zero 2 hx0)
  let f : ℂ → ℂ := fun u ↦ -(Λ 1 y0 k * (u + y y0) / (u * x i0 ^ 2))
  have hf : ∀ u : ℂ, u ^ 2 = c₁ → f u ≠ 0 := fun u hu ↦ by
    have hu_ne : u ≠ 0 := fun h0 ↦ hc₁ (by rw [← hu, h0]; norm_num)
    have hu_add : u + y y0 ≠ 0 := fun h0 ↦ hxyΛ (by
      have hu_eq : u = -y y0 := eq_neg_of_add_eq_zero_left h0
      rw [hu_eq, neg_sq] at hu
      exact (((eq_div_iff (pow_ne_zero 2 hx0)).mp hu).symm.trans (mul_comm _ _)).symm)
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (hΛ1 y0 k) hu_add)
      (mul_ne_zero hu_ne (pow_ne_zero 2 hx0)))
  let T : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 ^ 2 = c₁ ∧ p.2 ^ 2 = f p.1}
  obtain ⟨hT_fin, hT_card⟩ := two_step_sq_set_ncard_eq_four hc₁ hf
  let mkW : ℂ × ℂ → WeightTuple ℂ 1 d := fun p l ↦ match l with
    | 0 => Matrix.of fun r _ ↦ if r = k then p.2 else 0
    | 1 => Matrix.of fun _ c ↦ if c = k then -(p.1 * p.2 * x i0 / Λ 1 y0 k) else 0
  have hR_mkW : ∀ p : T,
      outputResidual x y (mkW p.1 0) (mkW p.1 1) y0 = p.1.1 := fun ⟨⟨p₁, p₂⟩, hp₁, hp₂⟩ ↦ by
    have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ hc₁ (by rw [← hp₁, h0]; norm_num)
    have hΛ1k := hΛ1 y0 k; have hx0' : x i0 ≠ 0 := hx0
    rw [outputResidual_def, sum_fin_two_eq_add (by decide) hk_ne]
    simp only [hiddenActivation_def, mkW, Matrix.of_apply, ↓reduceIte, hk_ne.symm,
      zero_mul, add_zero]
    rw [hsum_i (fun j ↦ p₂ * x j)]
    calc -(p₁ * p₂ * x i0 / Λ 1 y0 k) * (p₂ * x i0) - y y0
        = -(p₁ * p₂ ^ 2 * x i0 ^ 2 / Λ 1 y0 k) - y y0 := by ring
      _ = -(p₁ * f p₁ * x i0 ^ 2 / Λ 1 y0 k) - y y0 := by rw [hp₂]
      _ = p₁ := by dsimp only [f]; field_simp [hp₁_ne, hx0', hΛ1k]; ring
  have hto : ∀ w ∈ zeroPatternStratum X Y Λ {k},
      (outputResidual x y ((weightEquiv.symm w) 0) ((weightEquiv.symm w) 1) y0,
        (weightEquiv.symm w) 0 k i0) ∈ T := fun w hw ↦ by
    let W := weightEquiv.symm w
    have ha : W 0 k i0 ≠ 0 := (hw.2.1 k (Finset.mem_singleton_self k)).1 i0
    have ha' : W 0 k' i0 = 0 := (hw.2.2 k' (Finset.notMem_singleton.mpr hk_ne.symm)).1 i0
    have hb' : W 1 y0 k' = 0 := (hw.2.2 k' (Finset.notMem_singleton.mpr hk_ne.symm)).2 y0
    have hgrad : gradLoss X Y Λ W = 0 := by
      ext l r c; have he := hw.1 ⟨l, r, c⟩; rwa [eval_gradLossPoly] at he
    have h0k : gradLoss X Y Λ W 0 k i0 = 0 := congr_fun (congr_fun (congr_fun hgrad 0) k) i0
    have h1k : gradLoss X Y Λ W 1 y0 k = 0 := congr_fun (congr_fun (congr_fun hgrad 1) y0) k
    rw [gradLoss_H_one_m_one_layer0, hsum_y] at h0k
    rw [gradLoss_H_one_m_one_layer1, hiddenActivation_def, hsum_i] at h1k
    set R : ℂ := outputResidual x y (W 0) (W 1) y0
    have hR_eq : R = W 1 y0 k * W 0 k i0 * x i0 - y y0 := by
      dsimp only [R]; rw [outputResidual_def, sum_fin_two_eq_add (by decide) hk_ne,
        hiddenActivation_def, hsum_i, hiddenActivation_def, hsum_i, ha', hb']; ring
    have hmul : W 0 k i0 * (Λ 0 k i0 * Λ 1 y0 k - R ^ 2 * x i0 ^ 2) = 0 := by
      linear_combination Λ 1 y0 k * h0k - R * x i0 * h1k
    have hp1 : R ^ 2 = c₁ := eq_div_of_mul_eq (pow_ne_zero 2 hx0)
      (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)).symm
    have hR_ne : R ≠ 0 := fun h0 ↦ hc₁ (by rw [← hp1, h0]; norm_num)
    have hW0_sq : W 0 k i0 ^ 2 * (R * x i0 ^ 2) = -(Λ 1 y0 k * (R + y y0)) := by
      linear_combination W 0 k i0 * x i0 * h1k + Λ 1 y0 k * hR_eq
    have hW0_div := eq_div_of_mul_eq (mul_ne_zero hR_ne (pow_ne_zero 2 hx0)) hW0_sq
    rw [neg_div] at hW0_div
    exact ⟨hp1, hW0_div⟩
  have hinv_mem : ∀ p : T, weightEquiv (mkW p.1) ∈ zeroPatternStratum X Y Λ {k} := by
    rintro ⟨⟨p₁, p₂⟩, hp₁, hp₂⟩
    have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ hc₁ (by rw [← hp₁, h0]; norm_num)
    have hp₂_ne : p₂ ≠ 0 := fun h0 ↦ hf p₁ hp₁ (by rw [← hp₂, h0]; norm_num)
    have hΛ1k := hΛ1 y0 k; have hx0' : x i0 ≠ 0 := hx0
    have hb_ne : -(p₁ * p₂ * x i0 / Λ 1 y0 k) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero hp₁_ne hp₂_ne) hx0) hΛ1k)
    have hR_val := hR_mkW ⟨(p₁, p₂), hp₁, hp₂⟩
    refine ⟨fun e ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [eval_gradLossPoly, weightEquiv.symm_apply_apply]; dsimp only [X, Y]
      rcases e with ⟨l, r, c⟩
      rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1) with rfl | rfl
      · let r₀ : Fin (d 1) := r; let c₀ : Fin (d 0) := c
        change gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ
          (mkW (p₁, p₂)) 0 r₀ c₀ = 0
        rw [gradLoss_H_one_m_one_layer0, hsum_y, hi_uniq c₀, hR_val]
        rcases hk_or r₀ with rfl | rfl
        · simp only [mkW, Matrix.of_apply, ↓reduceIte]
          have hsq : p₁ ^ 2 * x i0 ^ 2 / Λ 1 y0 r₀ = Λ 0 r₀ i0 := by
            rw [hp₁]; dsimp only [c₁]; field_simp [hx0', hΛ1k]
          calc -(p₁ * p₂ * x i0 / Λ 1 y0 r₀) * p₁ * x i0 + Λ 0 r₀ i0 * p₂
              = p₂ * (Λ 0 r₀ i0 - p₁ ^ 2 * x i0 ^ 2 / Λ 1 y0 r₀) := by ring
            _ = 0 := by rw [hsq, sub_self, mul_zero]
        · simp [mkW, hk_ne.symm]
      · let r₀ : Fin (d (Fin.last 2)) := r; let c₀ : Fin (d 1) := c
        change gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ
          (mkW (p₁, p₂)) 1 r₀ c₀ = 0
        rw [gradLoss_H_one_m_one_layer1, hiddenActivation_def, hsum_i, hy_uniq r₀, hR_val]
        rcases hk_or c₀ with rfl | rfl
        · simp only [mkW, Matrix.of_apply, ↓reduceIte]; field_simp [hΛ1k]; ring
        · simp [mkW, hk_ne.symm]
    · obtain rfl := Finset.mem_singleton.mp hi
      simp only [weightEquiv.symm_apply_apply, mkW, Matrix.of_apply, ↓reduceIte]
      exact ⟨fun _ ↦ hp₂_ne, fun _ ↦ hb_ne⟩
    · have hik : i ≠ k := Finset.notMem_singleton.mp hi; simp [mkW, hik]
  let e : zeroPatternStratum X Y Λ {k} ≃ T :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨_, hto w hw⟩, invFun := fun p ↦ ⟨_, hinv_mem p⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        ext ⟨l, r, c⟩; let W := weightEquiv.symm w
        have ha' : W 0 k' i0 = 0 := (hw.2.2 k' (Finset.notMem_singleton.mpr hk_ne.symm)).1 i0
        have hb' : W 1 y0 k' = 0 := (hw.2.2 k' (Finset.notMem_singleton.mpr hk_ne.symm)).2 y0
        have hgrad : gradLoss X Y Λ W = 0 := by
          ext l' r' c'; have he := hw.1 ⟨l', r', c'⟩; rwa [eval_gradLossPoly] at he
        have h1k : gradLoss X Y Λ W 1 y0 k = 0 := congr_fun (congr_fun (congr_fun hgrad 1) y0) k
        rw [gradLoss_H_one_m_one_layer1, hiddenActivation_def, hsum_i] at h1k
        rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1) with rfl | rfl
        · change weightEquiv (mkW (outputResidual x y (W 0) (W 1) y0, W 0 k i0))
            ⟨0, (r : Fin (d 1)), (c : Fin (d 0))⟩ = w ⟨0, r, c⟩
          rw [hi_uniq c]; rcases hk_or r with rfl | rfl
          · simp [mkW, W]
          · simp only [weightEquiv_apply, mkW, Matrix.of_apply, hk_ne.symm, ↓reduceIte]
            exact ha'.symm
        · change weightEquiv (mkW (outputResidual x y (W 0) (W 1) y0, W 0 k i0))
            ⟨1, (r : Fin (d (Fin.last 2))), (c : Fin (d 1))⟩ = w ⟨1, r, c⟩
          rw [hy_uniq r]; rcases hk_or c with rfl | rfl
          · simp only [weightEquiv_apply, mkW, Matrix.of_apply, ↓reduceIte]
            have hΛ1k := hΛ1 y0 c
            have h1k0 : outputResidual x y (W 0) (W 1) y0 * (W 0 c i0 * x i0) +
                Λ 1 y0 c * W 1 y0 c = 0 := h1k
            change -(outputResidual x y (W 0) (W 1) y0 * W 0 c i0 * x i0 / Λ 1 y0 c) = W 1 y0 c
            field_simp [hΛ1k]; linear_combination -h1k0
          · simp only [weightEquiv_apply, mkW, Matrix.of_apply, hk_ne.symm, ↓reduceIte]
            exact hb'.symm
      right_inv := fun p ↦ Subtype.ext (Prod.ext (hR_mkW p) (by simp [mkW])) }
  let _ : Finite T := hT_fin.to_subtype
  refine ⟨Set.finite_coe_iff.mpr (Finite.of_equiv T e.symm), ?_⟩
  rw [← Nat.card_coe_set_eq (zeroPatternStratum X Y Λ {k}), Nat.card_congr e,
    Nat.card_coe_set_eq T, hT_card]

/-- Verification of the total critical point count in Example 4.2 (`main.tex:463-466`): for
`H = 1, m = 1` and `d = ![1, 2, 1]`, there exists a nonzero polynomial `Q` in `(x, y, Λ)` over `ℂ`
such that whenever `eval (x, y, Λ) Q ≠ 0`, `torusCriticalLayer0Set X Y Λ = ∅` and the total number
of complex critical points is `9` (`0 + 4 + 4 + 1`). -/
theorem example_H1_m1_112_total_card :
    let d : Fin 3 → ℕ := ![1, 2, 1]
    ∃ Q : MvPolynomial (SingleSampleParamIdx d) ℂ, Q ≠ 0 ∧
      ∀ (x : Fin (d 0) → ℂ) (y : Fin (d (Fin.last 2)) → ℂ) (Λ : WeightTuple ℂ 1 d),
        MvPolynomial.eval (packSingleSampleParam x y Λ) Q ≠ 0 →
        let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
        let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
        torusCriticalLayer0Set X Y Λ = ∅ ∧
          (criticalPointSet X Y Λ).Finite ∧
          (criticalPointSet X Y Λ).ncard = 9 := by
  intro d
  let i0 : Fin (d 0) := ⟨0, by decide⟩; let y0 : Fin (d (Fin.last 2)) := ⟨0, by decide⟩
  let h0 : Fin (d 1) := ⟨0, by decide⟩; let h1 : Fin (d 1) := ⟨1, by decide⟩
  let X_x : MvPolynomial (SingleSampleParamIdx d) ℂ := MvPolynomial.X (Sum.inl i0)
  let X_y : MvPolynomial (SingleSampleParamIdx d) ℂ := MvPolynomial.X (Sum.inr (Sum.inl y0))
  let X_Λ : WeightIdx d → MvPolynomial (SingleSampleParamIdx d) ℂ :=
    fun e ↦ MvPolynomial.X (Sum.inr (Sum.inr e))
  let P_gen := X_Λ ⟨0, h0, i0⟩ * X_Λ ⟨1, y0, h0⟩ - X_Λ ⟨0, h1, i0⟩ * X_Λ ⟨1, y0, h1⟩
  let P_0 := X_x ^ 2 * X_y ^ 2 - X_Λ ⟨0, h0, i0⟩ * X_Λ ⟨1, y0, h0⟩
  let P_1 := X_x ^ 2 * X_y ^ 2 - X_Λ ⟨0, h1, i0⟩ * X_Λ ⟨1, y0, h1⟩
  let Q := X_x * X_y * (∏ e : WeightIdx d, X_Λ e) * P_gen * P_0 * P_1
  have hQ_ne : Q ≠ 0 := by
    intro h0_eq
    let θ₀ : SingleSampleParamIdx d → ℂ := fun p ↦ match p with
      | Sum.inl _ => 1 | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr ⟨l, r, _⟩) =>
        if l.1 = 0 ∧ r.1 = 1 then 3 else if l.1 = 0 ∧ r.1 = 0 then 2 else 1
    have hev := congrArg (MvPolynomial.eval θ₀) h0_eq
    simp only [Q, P_gen, P_0, P_1, X_x, X_y, X_Λ, map_mul, map_sub, map_pow, map_prod, map_zero,
      MvPolynomial.eval_X] at hev
    have hprod : (∏ e : WeightIdx d, θ₀ (Sum.inr (Sum.inr e))) = 6 := by
      rw [Fintype.prod_sigma, Fin.prod_univ_two]; simp_rw [Fintype.prod_prod_type]
      have p0 : (∏ x : Fin (d 1), ∏ y : Fin (d 0), θ₀ (Sum.inr (Sum.inr ⟨0, x, y⟩))) = 6 := by
        change (∏ x : Fin 2, ∏ y : Fin 1, θ₀ (Sum.inr (Sum.inr ⟨0, x, y⟩))) = 6
        simp [Fin.prod_univ_two, θ₀]; norm_num
      have p1 : (∏ x : Fin (d (Fin.last 2)), ∏ y : Fin (d 1),
          θ₀ (Sum.inr (Sum.inr ⟨1, x, y⟩))) = 1 := by simp [θ₀]
      erw [p0, p1]; norm_num
    rw [hprod] at hev; simp only [θ₀, i0, h0, h1, y0] at hev; norm_num at hev
  refine ⟨Q, hQ_ne, fun x y Λ hQ_eval ↦ ?_⟩
  simp only [Q, P_gen, P_0, P_1, X_x, X_y, X_Λ, map_mul, map_sub, map_pow, map_prod,
    MvPolynomial.eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_true_left, sub_ne_zero] at hQ_eval
  rcases hQ_eval with ⟨⟨⟨⟨⟨hx0, hy0⟩, hΛe⟩, hgen⟩, hxyΛ0⟩, hxyΛ1⟩
  have hx : ∀ j, x j ≠ 0 := fun j ↦ (Fin.ext (Nat.lt_one_iff.mp j.2) : j = i0) ▸ hx0
  have hy : ∀ k, y k ≠ 0 := fun k ↦ (Fin.ext (Nat.lt_one_iff.mp k.2) : k = y0) ▸ hy0
  have hΛ : ∀ l r c, Λ l r c ≠ 0 := fun l r c ↦ hΛe ⟨l, r, c⟩
  obtain ⟨hunion, hdisj⟩ :=
    criticalPointSet_eq_biUnion_zeroPatternStratum (by decide : 0 < d 0) hx hy hΛ
  set X := Matrix.replicateCol (Fin 1) x; set Y := Matrix.replicateCol (Fin 1) y
  have htorus : torusCriticalLayer0Set X Y Λ = ∅ := example_H1_m1_112_torus_empty hgen
  have huniv_eq : (Finset.univ : Finset (Finset (Fin (d 1)))) =
      {Finset.univ, {h0}, {h1}, ∅} := by decide
  have hunion4 : criticalPointSet X Y Λ =
      zeroPatternStratum X Y Λ Finset.univ ∪ (zeroPatternStratum X Y Λ {h0} ∪
        (zeroPatternStratum X Y Λ {h1} ∪ zeroPatternStratum X Y Λ ∅)) := by
    rw [hunion, huniv_eq]; simp
  have hS_univ : zeroPatternStratum X Y Λ Finset.univ = ∅ := by
    ext w; simp only [mem_zeroPatternStratum_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw, hpos, _⟩
    have hmem : w ∈ torusCriticalLayer0Set X Y Λ :=
      ⟨hw, fun r c ↦ (hpos r (Finset.mem_univ r)).1 c⟩
    rw [htorus] at hmem; exact hmem
  have hS_emp : zeroPatternStratum X Y Λ ∅ = {0} := by
    ext w; simp only [mem_zeroPatternStratum_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hzero⟩ ↦ funext fun ⟨l, r, c⟩ ↦ ?_, ?_⟩
    · fin_cases l
      · exact (hzero r (Finset.notMem_empty r)).1 c
      · exact (hzero c (Finset.notMem_empty c)).2 r
    · rintro rfl
      refine ⟨fun e ↦ ?_, fun i hi ↦ False.elim (Finset.notMem_empty i hi),
        fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
      rw [eval_gradLossPoly, weightEquiv_symm_zero]; dsimp only [X, Y]; rcases e with ⟨l, r, c⟩
      rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1) with rfl | rfl
      · change gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ
          (0 : WeightTuple ℂ 1 d) 0 (r : Fin (d 1)) (c : Fin (d 0)) = 0
        rw [gradLoss_H_one_m_one_layer0]; simp
      · change gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ
          (0 : WeightTuple ℂ 1 d) 1 (r : Fin (d (Fin.last 2))) (c : Fin (d 1)) = 0
        rw [gradLoss_H_one_m_one_layer1, hiddenActivation_def]; simp
  obtain ⟨hfin_h0, hcard_h0⟩ := example_H1_m1_112_singleton_stratum_card
    hx0 (hΛ 0) (hΛ 1) h0 h1 (by decide) hxyΛ0
  obtain ⟨hfin_h1, hcard_h1⟩ := example_H1_m1_112_singleton_stratum_card
    hx0 (hΛ 0) (hΛ 1) h1 h0 (by decide) hxyΛ1
  have hfin_u := hS_univ ▸ Set.finite_empty
  have hfin_e := hS_emp ▸ Set.finite_singleton (0 : WeightIdx d → ℂ)
  have hd_1 := hdisj {h1} ∅ (by decide)
  have hd_0 := (hdisj {h0} {h1} (by decide)).union_right (hdisj {h0} ∅ (by decide))
  have hd_u := (hdisj Finset.univ {h0} (by decide)).union_right
    ((hdisj Finset.univ {h1} (by decide)).union_right (hdisj Finset.univ ∅ (by decide)))
  refine ⟨htorus, hunion4 ▸ hfin_u.union (hfin_h0.union (hfin_h1.union hfin_e)), ?_⟩
  rw [hunion4, Set.ncard_union_eq hd_u hfin_u (hfin_h0.union (hfin_h1.union hfin_e)),
    Set.ncard_union_eq hd_0 hfin_h0 (hfin_h1.union hfin_e),
    Set.ncard_union_eq hd_1 hfin_h1 hfin_e, hS_univ, Set.ncard_empty, hcard_h0, hcard_h1,
    hS_emp, Set.ncard_singleton]

/-- Verification of the second part of Example 4.2 (`main.tex:466-481`): for `H = 2, m = 1` with
`d_x = d_y = d_1 = d_2 = 2` and generic `(x, Λ)`, no critical point can have full support in `W_1`
(`W 0`) while row `r₀` of `W_2` (`W 1`) is zero and row `r₁` of `W_2` is nonzero. -/
theorem example_H2_m1_2222_unrealized_patterns
    {x : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 0) → ℂ}
    {y : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) (Fin.last 3)) → ℂ}
    {Λ : WeightTuple ℂ 2 (![2, 2, 2, 2] : Fin 4 → ℕ)}
    {W : WeightTuple ℂ 2 (![2, 2, 2, 2] : Fin 4 → ℕ)}
    (hx : ∀ j, x j ≠ 0) (hΛ : ∀ l r c, Λ l r c ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (hW0 : ∀ r c, W 0 r c ≠ 0)
    (r₀ r₁ : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) (Fin.succ 1))) (hr_ne : r₀ ≠ r₁)
    (hrow0 : ∀ c, W 1 r₀ c = 0)
    (hrow1 : ∀ c, W 1 r₁ c ≠ 0)
    (hgen :
      let i0 : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 0) := ⟨0, by decide⟩
      let i1 : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 0) := ⟨1, by decide⟩
      let h0 : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 1) := ⟨0, by decide⟩
      let h1 : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 1) := ⟨1, by decide⟩
      Λ 0 h0 i0 * Λ 1 r₁ h0 * (x i0 ^ 2 * Λ 0 h1 i1 + x i1 ^ 2 * Λ 0 h1 i0) * Λ 0 h0 i1 ≠
        Λ 0 h1 i0 * Λ 1 r₁ h1 * (x i0 ^ 2 * Λ 0 h0 i1 + x i1 ^ 2 * Λ 0 h0 i0) * Λ 0 h1 i1) :
    False := by
  let i0 : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 0) := ⟨0, by decide⟩
  let i1 : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 0) := ⟨1, by decide⟩
  let h0 : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 1) := ⟨0, by decide⟩
  let h1 : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 1) := ⟨1, by decide⟩
  have hi_ne : i0 ≠ i1 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  have hE0_eval : ∀ j : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 0), gradColFactor x W 0 j = x j :=
    fun j ↦ by rw [gradColFactor_def, prefixProd_zero, Matrix.one_mulVec]
  have hW0_ratio : ∀ r : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 1),
      W 0 r i1 = (x i1 / Λ 0 r i1) * (Λ 0 r i0 / x i0) * W 0 r i0 := fun r ↦ by
    have e0 := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW 0 r i0
    have e1 := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW 0 r i1
    rw [hE0_eval i0] at e0; rw [hE0_eval i1] at e1
    have hx0 := hx i0; have hΛr1 := hΛ 0 r i1
    have hmul : W 0 r i1 * (Λ 0 r i1 * x i0) = x i1 * Λ 0 r i0 * W 0 r i0 := by
      linear_combination x i0 * e1 - x i1 * e0
    rw [eq_div_of_mul_eq (mul_ne_zero hΛr1 hx0) hmul]; ring
  have hE2 : ∀ c : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 1),
      gradColFactor x W 1 c =
        (x i0 ^ 2 * Λ 0 c i1 + x i1 ^ 2 * Λ 0 c i0) / (x i0 * Λ 0 c i1) * W 0 c i0 := fun c ↦ by
    have hpre1 : prefixProd W 1 = W 0 := layerProd_succ_self W (a := 0) (by decide)
    rw [gradColFactor_def, hpre1, Matrix.mulVec, dotProduct,
      sum_fin_two_eq_add (by decide) hi_ne, hW0_ratio c]
    have hx0 := hx i0; have hΛc1 := hΛ 0 c i1; field_simp [hx0, hΛc1]
  have hD1 : ∀ c : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) 1),
      gradRowFactor x y W 0 c = W 1 r₁ c * gradRowFactor x y W 1 r₁ := fun c ↦ by
    have hsuf0 : suffixProd W 0 = suffixProd W 1 * W 1 := suffixProd_castSucc W (0 : Fin 2)
    rw [gradRowFactor_def, gradRowFactor_def, hsuf0,
      Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [sum_fin_two_eq_add (by decide) hr_ne, hrow0 c, mul_zero, zero_mul, zero_add]; ring
  have e00 := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW 0 h0 i0
  have e01 := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW 0 h1 i0
  have e10 := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW 1 r₁ h0
  have e11 := gradRowFactor_mul_gradColFactor_eq_neg_of_gradLoss_eq_zero hW 1 r₁ h1
  rw [hE0_eval i0, hD1 h0] at e00; rw [hE0_eval i0, hD1 h1] at e01
  rw [hE2 h0] at e10; rw [hE2 h1] at e11
  have hx0 := hx i0; have hΛ001 := hΛ 0 h0 i1; have hΛ011 := hΛ 0 h1 i1
  have ha00 := hW0 h0 i0; have ha10 := hW0 h1 i0; have hb0 := hrow1 h0; have hb1 := hrow1 h1
  have hrel1 : W 1 r₁ h0 * (Λ 0 h1 i0 * W 0 h1 i0) = W 1 r₁ h1 * (Λ 0 h0 i0 * W 0 h0 i0) := by
    linear_combination W 1 r₁ h0 * e01 - W 1 r₁ h1 * e00
  have hD1_ne : gradRowFactor x y W 1 r₁ ≠ 0 := fun h0' ↦ by
    rw [h0', zero_mul] at e10
    exact mul_ne_zero (hΛ 1 r₁ h0) hb0 (neg_eq_zero.mp e10.symm)
  have e10' : gradRowFactor x y W 1 r₁ *
      (x i0 ^ 2 * Λ 0 h0 i1 + x i1 ^ 2 * Λ 0 h0 i0) * W 0 h0 i0 =
      -(Λ 1 r₁ h0 * W 1 r₁ h0 * x i0 * Λ 0 h0 i1) := by
    have h := congrArg (· * (x i0 * Λ 0 h0 i1)) e10
    field_simp [hx0, hΛ001] at h; linear_combination h
  have e11' : gradRowFactor x y W 1 r₁ *
      (x i0 ^ 2 * Λ 0 h1 i1 + x i1 ^ 2 * Λ 0 h1 i0) * W 0 h1 i0 =
      -(Λ 1 r₁ h1 * W 1 r₁ h1 * x i0 * Λ 0 h1 i1) := by
    have h := congrArg (· * (x i0 * Λ 0 h1 i1)) e11
    field_simp [hx0, hΛ011] at h; linear_combination h
  have hrel2 :
      W 1 r₁ h0 * Λ 1 r₁ h0 * (x i0 ^ 2 * Λ 0 h1 i1 + x i1 ^ 2 * Λ 0 h1 i0) * W 0 h1 i0 *
        Λ 0 h0 i1 =
      W 1 r₁ h1 * Λ 1 r₁ h1 * (x i0 ^ 2 * Λ 0 h0 i1 + x i1 ^ 2 * Λ 0 h0 i0) * W 0 h0 i0 *
        Λ 0 h1 i1 := by
    apply mul_left_cancel₀ hD1_ne
    linear_combination -(W 1 r₁ h1 * Λ 1 r₁ h1 * Λ 0 h1 i1) * e10' +
      (W 1 r₁ h0 * Λ 1 r₁ h0 * Λ 0 h0 i1) * e11'
  apply hgen
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hb1) ha00) ha10)
  have h12 : (W 1 r₁ h1 * (Λ 0 h0 i0 * W 0 h0 i0)) * (W 1 r₁ h0 * Λ 1 r₁ h0 *
      (x i0 ^ 2 * Λ 0 h1 i1 + x i1 ^ 2 * Λ 0 h1 i0) * W 0 h1 i0 * Λ 0 h0 i1) =
    (W 1 r₁ h0 * (Λ 0 h1 i0 * W 0 h1 i0)) * (W 1 r₁ h1 * Λ 1 r₁ h1 *
      (x i0 ^ 2 * Λ 0 h0 i1 + x i1 ^ 2 * Λ 0 h0 i0) * W 0 h0 i0 * Λ 0 h1 i1) := by
    rw [hrel1, hrel2]
  linear_combination h12

/-- Zero-pattern stratum of critical points for `H = 2, m = 1` indexed by active hidden-neuron
subsets `(S₁, S₂) : Finset (Fin (d 1)) × Finset (Fin (d 2))`:
* in `W_0`, row `i` has all entries nonzero iff `i ∈ S₁` (and vanishes iff `i ∉ S₁`),
* in `W_1`, entry `(r, i)` is nonzero iff `r ∈ S₂` and `i ∈ S₁`,
* in `W_2`, column `r` has all entries nonzero iff `r ∈ S₂` (and vanishes iff `r ∉ S₂`). -/
def twoHiddenZeroPatternStratum {R : Type*} [CommRing R] {d : Fin 4 → ℕ}
    (X : Matrix (Fin (d 0)) (Fin 1) R) (Y : Matrix (Fin (d (Fin.last 3))) (Fin 1) R)
    (Λ : WeightTuple R 2 d) (S₁ : Finset (Fin (d 1))) (S₂ : Finset (Fin (d 2))) :
    Set (WeightIdx d → R) :=
  {w ∈ criticalPointSet X Y Λ |
    ((∀ i ∈ S₁, ∀ j, (weightEquiv.symm w) 0 i j ≠ 0) ∧
      (∀ i ∉ S₁, ∀ j, (weightEquiv.symm w) 0 i j = 0)) ∧
    (∀ r i, (weightEquiv.symm w) 1 r i ≠ 0 ↔ r ∈ S₂ ∧ i ∈ S₁) ∧
    ((∀ r ∈ S₂, ∀ k, (weightEquiv.symm w) 2 k r ≠ 0) ∧
      (∀ r ∉ S₂, ∀ k, (weightEquiv.symm w) 2 k r = 0))}

theorem twoHiddenZeroPatternStratum_def {R : Type*} [CommRing R] {d : Fin 4 → ℕ}
    (X : Matrix (Fin (d 0)) (Fin 1) R) (Y : Matrix (Fin (d (Fin.last 3))) (Fin 1) R)
    (Λ : WeightTuple R 2 d) (S₁ : Finset (Fin (d 1))) (S₂ : Finset (Fin (d 2))) :
    twoHiddenZeroPatternStratum X Y Λ S₁ S₂ =
      {w ∈ criticalPointSet X Y Λ |
        ((∀ i ∈ S₁, ∀ j, (weightEquiv.symm w) 0 i j ≠ 0) ∧
          (∀ i ∉ S₁, ∀ j, (weightEquiv.symm w) 0 i j = 0)) ∧
        (∀ r i, (weightEquiv.symm w) 1 r i ≠ 0 ↔ r ∈ S₂ ∧ i ∈ S₁) ∧
        ((∀ r ∈ S₂, ∀ k, (weightEquiv.symm w) 2 k r ≠ 0) ∧
          (∀ r ∉ S₂, ∀ k, (weightEquiv.symm w) 2 k r = 0))} := rfl

@[simp]
theorem mem_twoHiddenZeroPatternStratum_iff {R : Type*} [CommRing R] {d : Fin 4 → ℕ}
    (X : Matrix (Fin (d 0)) (Fin 1) R) (Y : Matrix (Fin (d (Fin.last 3))) (Fin 1) R)
    (Λ : WeightTuple R 2 d) (S₁ : Finset (Fin (d 1))) (S₂ : Finset (Fin (d 2)))
    (w : WeightIdx d → R) :
    w ∈ twoHiddenZeroPatternStratum X Y Λ S₁ S₂ ↔
      w ∈ criticalPointSet X Y Λ ∧
        ((∀ i ∈ S₁, ∀ j, (weightEquiv.symm w) 0 i j ≠ 0) ∧
          (∀ i ∉ S₁, ∀ j, (weightEquiv.symm w) 0 i j = 0)) ∧
        (∀ r i, (weightEquiv.symm w) 1 r i ≠ 0 ↔ r ∈ S₂ ∧ i ∈ S₁) ∧
        ((∀ r ∈ S₂, ∀ k, (weightEquiv.symm w) 2 k r ≠ 0) ∧
          (∀ r ∉ S₂, ∀ k, (weightEquiv.symm w) 2 k r = 0)) := Iff.rfl

private lemma twoHiddenCriticalPoint_exists_unique_pattern
    {d : Fin 4 → ℕ} (hd0 : 0 < d 0) (hd3 : 0 < d (Fin.last 3))
    {x : Fin (d 0) → ℂ} {y : Fin (d (Fin.last 3)) → ℂ} {Λ : WeightTuple ℂ 2 d}
    (hx : ∀ j, x j ≠ 0) (hy : ∀ k, y k ≠ 0) (hΛ : ∀ l r c, Λ l r c ≠ 0) :
    let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
    let Y : Matrix (Fin (d (Fin.last 3))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
    ∀ w ∈ criticalPointSet X Y Λ,
      ∃! p : Finset (Fin (d 1)) × Finset (Fin (d 2)),
        (p.1 = ∅ ↔ p.2 = ∅) ∧ w ∈ twoHiddenZeroPatternStratum X Y Λ p.1 p.2 := by
  classical
  let j₀ : Fin (d 0) := ⟨0, hd0⟩; let k₀ : Fin (d (Fin.last 3)) := ⟨0, hd3⟩
  intro X Y w hw
  let W := weightEquiv.symm w
  have hW : gradLoss X Y Λ W = 0 := by
    ext l r c; have he := hw ⟨l, r, c⟩; rwa [eval_gradLossPoly] at he
  let S₁ : Finset (Fin (d 1)) := Finset.univ.filter fun i : Fin (d 1) ↦ W 0 i j₀ ≠ 0
  let S₂ : Finset (Fin (d 2)) := Finset.univ.filter fun r : Fin (d 2) ↦ W 2 k₀ r ≠ 0
  have hW0_pos : ∀ i ∈ S₁, ∀ j, W 0 i j ≠ 0 := fun i hi j h0 ↦
    (Finset.mem_filter.mp hi).2 (row_zero_eq_zero_of_entry_eq_zero hx hΛ hW i j h0 j₀)
  have hW0_neg : ∀ i ∉ S₁, ∀ j, W 0 i j = 0 := fun i hi ↦ row_zero_eq_zero_of_entry_eq_zero
    hx hΛ hW i j₀ (by_contra fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  have hW2_pos : ∀ r ∈ S₂, ∀ k, W 2 k r ≠ 0 := fun r hr k h0 ↦
    (Finset.mem_filter.mp hr).2 (col_last_eq_zero_of_entry_eq_zero hy hΛ hW k r h0 k₀)
  have hW2_neg : ∀ r ∉ S₂, ∀ k, W 2 k r = 0 := fun r hr ↦ col_last_eq_zero_of_entry_eq_zero
    hy hΛ hW k₀ r (by_contra fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩))
  have hW1_iff : ∀ r i, W 1 r i ≠ 0 ↔ r ∈ S₂ ∧ i ∈ S₁ := fun r i ↦ by
    refine ⟨fun hri ↦ ⟨by_contra fun hr ↦ hri ((row_eq_zero_iff_col_eq_zero hΛ hW (1 : Fin 2) r).mpr
        (hW2_neg r hr) i),
      by_contra fun hi ↦ hri ((row_eq_zero_iff_col_eq_zero hΛ hW (0 : Fin 2) i).mp
        (hW0_neg i hi) r)⟩, fun ⟨hr, hi⟩ h0 ↦ ?_⟩
    rcases row_or_col_eq_zero_of_entry_eq_zero hΛ hW (1 : Fin 3) r i h0 with hrow | hcol
    · exact hW2_pos r hr k₀ ((row_eq_zero_iff_col_eq_zero hΛ hW (1 : Fin 2) r).mp hrow k₀)
    · exact hW0_pos i hi j₀ ((row_eq_zero_iff_col_eq_zero hΛ hW (0 : Fin 2) i).mpr hcol j₀)
  have hemp : S₁ = ∅ ↔ S₂ = ∅ := by
    refine ⟨fun h1 ↦ Finset.eq_empty_of_forall_notMem fun r hr ↦ ?_,
      fun h2 ↦ Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_⟩
    · have hnot : ¬(∀ i, W 1 r i = 0) := fun hall ↦
        hW2_pos r hr k₀ ((row_eq_zero_iff_col_eq_zero hΛ hW (1 : Fin 2) r).mp hall k₀)
      push Not at hnot; obtain ⟨i, hi⟩ := hnot
      exact Finset.notMem_empty i (h1 ▸ ((hW1_iff r i).mp hi).2)
    · have hnot : ¬(∀ r, W 1 r i = 0) := fun hall ↦
        hW0_pos i hi j₀ ((row_eq_zero_iff_col_eq_zero hΛ hW (0 : Fin 2) i).mpr hall j₀)
      push Not at hnot; obtain ⟨r, hr⟩ := hnot
      exact Finset.notMem_empty r (h2 ▸ ((hW1_iff r i).mp hr).1)
  refine ⟨(S₁, S₂), ⟨hemp, hw, ⟨hW0_pos, hW0_neg⟩, hW1_iff, ⟨hW2_pos, hW2_neg⟩⟩, ?_⟩
  rintro ⟨S₁', S₂'⟩ ⟨_, hw'⟩
  change w ∈ twoHiddenZeroPatternStratum X Y Λ S₁' S₂' at hw'
  refine Prod.ext (Finset.ext fun i ↦ ?_) (Finset.ext fun r ↦ ?_)
  · dsimp only
    exact ⟨fun hi' ↦ by_contra fun hi ↦ (hw'.2.1.1 i hi' j₀) (hW0_neg i hi j₀),
      fun hi ↦ by_contra fun hi' ↦ (hW0_pos i hi j₀) (hw'.2.1.2 i hi' j₀)⟩
  · dsimp only
    exact ⟨fun hr' ↦ by_contra fun hr ↦ (hw'.2.2.2.1 r hr' k₀) (hW2_neg r hr k₀),
      fun hr ↦ by_contra fun hr' ↦ (hW2_pos r hr k₀) (hw'.2.2.2.2 r hr' k₀)⟩

/-- Verification of the zero-pattern type count in Example 4.2 (`main.tex:466-481`): for
`H = 2, m = 1` and `d = ![2, 2, 2, 2]`:
1. The valid zero-pattern types `(S₁, S₂) : Finset (Fin 2) × Finset (Fin 2)` satisfying
   `S₁ = ∅ ↔ S₂ = ∅` have cardinality `10`.
2. Outside the zero locus of a nonzero polynomial `Q` in `(x, y, Λ)` over `ℂ`, every critical
   point belongs to `twoHiddenZeroPatternStratum X Y Λ S₁ S₂` for a unique valid pair
   `(S₁, S₂)`.
3. The two types `(Finset.univ, {i1})` and `(Finset.univ, {i0})` are empty, leaving `8`
   potentially realizable zero-pattern types. -/
theorem example_H2_m1_2222_pattern_count :
    let d : Fin 4 → ℕ := ![2, 2, 2, 2]
    let i0 : Fin 2 := ⟨0, by decide⟩
    let i1 : Fin 2 := ⟨1, by decide⟩
    let validTypes : Finset (Finset (Fin 2) × Finset (Fin 2)) :=
      Finset.univ.filter fun p ↦ p.1 = ∅ ↔ p.2 = ∅
    let unrealizedTypes : Finset (Finset (Fin 2) × Finset (Fin 2)) :=
      {(Finset.univ, {i1}), (Finset.univ, {i0})}
    validTypes.card = 10 ∧
      unrealizedTypes ⊆ validTypes ∧
      (validTypes \ unrealizedTypes).card = 8 ∧
      ∃ Q : MvPolynomial (Fin (d 0) ⊕ Fin (d (Fin.last 3)) ⊕ WeightIdx d) ℂ, Q ≠ 0 ∧
        ∀ (x : Fin (d 0) → ℂ) (y : Fin (d (Fin.last 3)) → ℂ) (Λ : WeightTuple ℂ 2 d),
          MvPolynomial.eval
            (fun p ↦ match p with
              | Sum.inl j => x j
              | Sum.inr (Sum.inl k) => y k
              | Sum.inr (Sum.inr e) => Λ e.1 e.2.1 e.2.2) Q ≠ 0 →
          let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
          let Y : Matrix (Fin (d (Fin.last 3))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
          (∀ w ∈ criticalPointSet X Y Λ,
            ∃! p ∈ validTypes, w ∈ twoHiddenZeroPatternStratum X Y Λ p.1 p.2) ∧
          (criticalPointSet X Y Λ =
            ⋃ p ∈ validTypes, twoHiddenZeroPatternStratum X Y Λ p.1 p.2) ∧
          twoHiddenZeroPatternStratum X Y Λ Finset.univ {i1} = ∅ ∧
          twoHiddenZeroPatternStratum X Y Λ Finset.univ {i0} = ∅ ∧
          (criticalPointSet X Y Λ =
            ⋃ p ∈ (validTypes \ unrealizedTypes),
              twoHiddenZeroPatternStratum X Y Λ p.1 p.2) := by
  intro d i0 i1 validTypes unrealizedTypes
  refine ⟨by decide, by decide, by decide, ?_⟩
  let Idx := Fin (d 0) ⊕ Fin (d (Fin.last 3)) ⊕ WeightIdx d
  let X_x : Fin (d 0) → MvPolynomial Idx ℂ := fun j ↦ MvPolynomial.X (Sum.inl j)
  let X_y : Fin (d (Fin.last 3)) → MvPolynomial Idx ℂ :=
    fun k ↦ MvPolynomial.X (Sum.inr (Sum.inl k))
  let X_Λ : (l : Fin 3) → Fin (d l.succ) → Fin (d l.castSucc) → MvPolynomial Idx ℂ :=
    fun l r c ↦ MvPolynomial.X (Sum.inr (Sum.inr ⟨l, r, c⟩))
  let genPoly : Fin 2 → MvPolynomial Idx ℂ := fun r₁ ↦
    X_Λ 0 i0 i0 * X_Λ 1 r₁ i0 * (X_x i0 ^ 2 * X_Λ 0 i1 i1 + X_x i1 ^ 2 * X_Λ 0 i1 i0) *
      X_Λ 0 i0 i1 -
    X_Λ 0 i1 i0 * X_Λ 1 r₁ i1 * (X_x i0 ^ 2 * X_Λ 0 i0 i1 + X_x i1 ^ 2 * X_Λ 0 i0 i0) *
      X_Λ 0 i1 i1
  let Q : MvPolynomial Idx ℂ :=
    (∏ j : Fin (d 0), X_x j) * (∏ k : Fin (d (Fin.last 3)), X_y k) *
      (∏ e : WeightIdx d, X_Λ e.1 e.2.1 e.2.2) * genPoly i1 * genPoly i0
  have hQ_ne : Q ≠ 0 := by
    intro h0_eq
    let θ₀ : Idx → ℂ := fun p ↦ match p with
      | Sum.inl _ => 1 | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr ⟨l, r, c⟩) => if l.1 = 0 ∧ r.1 = 1 ∧ c.1 = 1 then 2 else 1
    have hev := congrArg (MvPolynomial.eval θ₀) h0_eq
    simp only [Q, genPoly, X_x, X_y, X_Λ, map_mul, map_sub, map_add, map_pow, map_prod, map_zero,
      MvPolynomial.eval_X] at hev
    have hprod_x : (∏ j : Fin (d 0), θ₀ (Sum.inl j)) = 1 := by simp [d, θ₀]
    have hprod_y : (∏ k : Fin (d (Fin.last 3)), θ₀ (Sum.inr (Sum.inl k))) = 1 := by simp [d, θ₀]
    have hprod_Λ : (∏ e : WeightIdx d, θ₀ (Sum.inr (Sum.inr e))) = 2 := by
      rw [Fintype.prod_sigma, Fin.prod_univ_three]; simp_rw [Fintype.prod_prod_type]
      have p0 : (∏ r : Fin (d 1), ∏ c : Fin (d 0), θ₀ (Sum.inr (Sum.inr ⟨0, r, c⟩))) = 2 := by
        change (∏ r : Fin 2, ∏ c : Fin 2, θ₀ (Sum.inr (Sum.inr ⟨0, r, c⟩))) = 2
        simp [Fin.prod_univ_two, θ₀]
      have p1 : (∏ r : Fin (d 2), ∏ c : Fin (d 1), θ₀ (Sum.inr (Sum.inr ⟨1, r, c⟩))) = 1 := by
        simp [θ₀]
      erw [p0, p1]; norm_num
    rw [hprod_x, hprod_y, hprod_Λ] at hev; simp only [θ₀, i0, i1] at hev; norm_num at hev
  refine ⟨Q, hQ_ne, fun x y Λ hQ_eval ↦ ?_⟩
  simp only [Q, genPoly, X_x, X_y, X_Λ, map_mul, map_sub, map_add, map_pow, map_prod,
    MvPolynomial.eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_true_left, sub_ne_zero] at hQ_eval
  rcases hQ_eval with ⟨⟨⟨⟨hx, hy⟩, hΛe⟩, hgen1⟩, hgen0⟩
  have hΛ : ∀ l r c, Λ l r c ≠ 0 := fun l r c ↦ hΛe ⟨l, r, c⟩
  have hgen_row : ∀ r₁ : Fin 2,
      Λ 0 i0 i0 * Λ 1 r₁ i0 * (x i0 ^ 2 * Λ 0 i1 i1 + x i1 ^ 2 * Λ 0 i1 i0) * Λ 0 i0 i1 ≠
        Λ 0 i1 i0 * Λ 1 r₁ i1 * (x i0 ^ 2 * Λ 0 i0 i1 + x i1 ^ 2 * Λ 0 i0 i0) * Λ 0 i1 i1 := by
    intro r₁; fin_cases r₁ <;> assumption
  let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
  let Y : Matrix (Fin (d (Fin.last 3))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
  have huniq : ∀ w ∈ criticalPointSet X Y Λ,
      ∃! p ∈ validTypes, w ∈ twoHiddenZeroPatternStratum X Y Λ p.1 p.2 := fun w hw ↦ by
    obtain ⟨p, ⟨hp_emp, hpw⟩, hp_uniq⟩ := twoHiddenCriticalPoint_exists_unique_pattern
      (by decide : 0 < d 0) (by decide : 0 < d (Fin.last 3)) hx hy hΛ w hw
    exact ⟨p, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_emp⟩, hpw⟩,
      fun q ⟨hq_mem, hqw⟩ ↦ hp_uniq q ⟨(Finset.mem_filter.mp hq_mem).2, hqw⟩⟩
  have hunion_all : criticalPointSet X Y Λ =
      ⋃ p ∈ validTypes, twoHiddenZeroPatternStratum X Y Λ p.1 p.2 := by
    ext w; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun hw ↦ let ⟨p, hp, _⟩ := huniq w hw; ⟨p, hp.1, hp.2⟩, fun ⟨_, _, hpw⟩ ↦ hpw.1⟩
  have hemp_row : ∀ r₀ r₁ : Fin 2, r₀ ≠ r₁ →
      twoHiddenZeroPatternStratum X Y Λ Finset.univ {r₁} = ∅ := fun r₀ r₁ hr_ne ↦ by
    ext w; simp only [mem_twoHiddenZeroPatternStratum_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw, ⟨hpos, _⟩, hmid, _⟩
    have hW : gradLoss X Y Λ (weightEquiv.symm w) = 0 := by
      ext l r c; have he := hw ⟨l, r, c⟩; rwa [eval_gradLossPoly] at he
    exact example_H2_m1_2222_unrealized_patterns hx hΛ hW
      (fun r c ↦ hpos r (Finset.mem_univ r) c) r₀ r₁ hr_ne
      (fun c ↦ by_contra fun h0' ↦ hr_ne (Finset.mem_singleton.mp ((hmid r₀ c).mp h0').1))
      (fun c ↦ (hmid r₁ c).mpr ⟨Finset.mem_singleton_self r₁, Finset.mem_univ c⟩) (hgen_row r₁)
  have hemp1 : twoHiddenZeroPatternStratum X Y Λ Finset.univ {i1} = ∅ := hemp_row i0 i1 (by decide)
  have hemp0 : twoHiddenZeroPatternStratum X Y Λ Finset.univ {i0} = ∅ := hemp_row i1 i0 (by decide)
  refine ⟨huniq, hunion_all, hemp1, hemp0, ?_⟩
  rw [hunion_all]; ext w
  simp only [Set.mem_iUnion, Finset.mem_sdiff, unrealizedTypes, Finset.mem_insert,
    Finset.mem_singleton, not_or, exists_prop]
  refine ⟨fun ⟨p, hp, hpw⟩ ↦ ⟨p, ⟨hp, fun h1 ↦ ?_, fun h0 ↦ ?_⟩, hpw⟩,
    fun ⟨p, ⟨hp, _⟩, hpw⟩ ↦ ⟨p, hp, hpw⟩⟩
  · rw [h1] at hpw; exact (hemp1 ▸ hpw : w ∈ (∅ : Set _))
  · rw [h0] at hpw; exact (hemp0 ▸ hpw : w ∈ (∅ : Set _))

/-- **Section 4 Conjecture (`main.tex:482-487`)**: Bharadwaj and Hoşten conjecture that for any
sample count `m`, any depth `H`, and any layer widths `d : Fin (H + 2) → ℕ`, for generic complex
data `(X, Y)` and generic regularization matrices `Λ` (outside the zero locus of a nonzero
polynomial `Q`), every complex critical point `W` of `Loss^Λ` satisfies the same row/column zero
propagation laws proved in Section 4 for `m = 1`:
1. Any zero entry `W k i j = 0` forces row `i` or column `j` of `W k` to vanish.
2. Row `i` of `W k.castSucc` vanishes iff column `i` of `W k.succ` vanishes.
3. Any zero entry in `W 0` forces its row to vanish, and any zero entry in `W (Fin.last H)`
   forces its column to vanish.

Reference: Ayush Bharadwaj and Serkan Hoşten, *Complex Critical Points of Deep Linear Neural
Networks*, `arXiv:2301.12651v1` (2023), Conjecture in Section 4. -/
def ZeroPatternMultiSampleConjecture : Prop :=
  ∀ (H m : ℕ) (d : Fin (H + 2) → ℕ),
    ∃ Q : MvPolynomial ((Fin (d 0) × Fin m) ⊕
        (Fin (d (Fin.last (H + 1))) × Fin m) ⊕ WeightIdx d) ℂ, Q ≠ 0 ∧
      ∀ (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
        (Λ : WeightTuple ℂ H d),
        MvPolynomial.eval (fun p ↦ match p with
          | Sum.inl ⟨r, c⟩ => X r c | Sum.inr (Sum.inl ⟨r, c⟩) => Y r c
          | Sum.inr (Sum.inr e) => Λ e.1 e.2.1 e.2.2) Q ≠ 0 →
        ∀ W : WeightTuple ℂ H d, gradLoss X Y Λ W = 0 →
          (∀ (k : Fin (H + 1)) (i : Fin (d k.succ)) (j : Fin (d k.castSucc)),
            W k i j = 0 → (∀ j', W k i j' = 0) ∨ (∀ i', W k i' j = 0)) ∧
          (∀ (k : Fin H) (i : Fin (d k.succ.castSucc)),
            (∀ c, W k.castSucc i c = 0) ↔ (∀ r, W k.succ r i = 0)) ∧
          (∀ (i : Fin (d (0 : Fin (H + 1)).succ)) (j : Fin (d 0)),
            W 0 i j = 0 → ∀ j', W 0 i j' = 0) ∧
          (∀ (i : Fin (d (Fin.last (H + 1)))) (j : Fin (d (Fin.last H).castSucc)),
            W (Fin.last H) i j = 0 → ∀ i', W (Fin.last H) i' j = 0)

theorem ZeroPatternMultiSampleConjecture_def :
    ZeroPatternMultiSampleConjecture ↔
      ∀ (H m : ℕ) (d : Fin (H + 2) → ℕ),
        ∃ Q : MvPolynomial ((Fin (d 0) × Fin m) ⊕
            (Fin (d (Fin.last (H + 1))) × Fin m) ⊕ WeightIdx d) ℂ, Q ≠ 0 ∧
          ∀ (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
            (Λ : WeightTuple ℂ H d),
            MvPolynomial.eval (fun p ↦ match p with
              | Sum.inl ⟨r, c⟩ => X r c | Sum.inr (Sum.inl ⟨r, c⟩) => Y r c
              | Sum.inr (Sum.inr e) => Λ e.1 e.2.1 e.2.2) Q ≠ 0 →
            ∀ W : WeightTuple ℂ H d, gradLoss X Y Λ W = 0 →
              (∀ (k : Fin (H + 1)) (i : Fin (d k.succ)) (j : Fin (d k.castSucc)),
                W k i j = 0 → (∀ j', W k i j' = 0) ∨ (∀ i', W k i' j = 0)) ∧
              (∀ (k : Fin H) (i : Fin (d k.succ.castSucc)),
                (∀ c, W k.castSucc i c = 0) ↔ (∀ r, W k.succ r i = 0)) ∧
              (∀ (i : Fin (d (0 : Fin (H + 1)).succ)) (j : Fin (d 0)),
                W 0 i j = 0 → ∀ j', W 0 i j' = 0) ∧
              (∀ (i : Fin (d (Fin.last (H + 1)))) (j : Fin (d (Fin.last H).castSucc)),
                W (Fin.last H) i j = 0 → ∀ i', W (Fin.last H) i' j = 0) := Iff.rfl

/-- Single-sample (`m = 1`) specialization of `ZeroPatternMultiSampleConjecture`, proved directly
from Proposition 3 (`row_or_col_eq_zero_of_entry_eq_zero`), Theorem 2
(`row_eq_zero_iff_col_eq_zero`), Corollary 1 (`row_zero_eq_zero_of_entry_eq_zero`), and
Corollary 2 (`col_last_eq_zero_of_entry_eq_zero`). -/
theorem zeroPatternSingleSample_generic (H : ℕ) (d : Fin (H + 2) → ℕ) :
    ∃ Q : MvPolynomial ((Fin (d 0) × Fin 1) ⊕
        (Fin (d (Fin.last (H + 1))) × Fin 1) ⊕ WeightIdx d) ℂ, Q ≠ 0 ∧
      ∀ (X : Matrix (Fin (d 0)) (Fin 1) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin 1) ℂ)
        (Λ : WeightTuple ℂ H d),
        MvPolynomial.eval (fun p ↦ match p with
          | Sum.inl ⟨r, c⟩ => X r c | Sum.inr (Sum.inl ⟨r, c⟩) => Y r c
          | Sum.inr (Sum.inr e) => Λ e.1 e.2.1 e.2.2) Q ≠ 0 →
        ∀ W : WeightTuple ℂ H d, gradLoss X Y Λ W = 0 →
          (∀ (k : Fin (H + 1)) (i : Fin (d k.succ)) (j : Fin (d k.castSucc)),
            W k i j = 0 → (∀ j', W k i j' = 0) ∨ (∀ i', W k i' j = 0)) ∧
          (∀ (k : Fin H) (i : Fin (d k.succ.castSucc)),
            (∀ c, W k.castSucc i c = 0) ↔ (∀ r, W k.succ r i = 0)) ∧
          (∀ (i : Fin (d (0 : Fin (H + 1)).succ)) (j : Fin (d 0)),
            W 0 i j = 0 → ∀ j', W 0 i j' = 0) ∧
          (∀ (i : Fin (d (Fin.last (H + 1)))) (j : Fin (d (Fin.last H).castSucc)),
            W (Fin.last H) i j = 0 → ∀ i', W (Fin.last H) i' j = 0) := by
  let Q : MvPolynomial ((Fin (d 0) × Fin 1) ⊕
      (Fin (d (Fin.last (H + 1))) × Fin 1) ⊕ WeightIdx d) ℂ :=
    (∏ j : Fin (d 0), MvPolynomial.X (Sum.inl (j, ⟨0, Nat.zero_lt_one⟩))) *
    (∏ k : Fin (d (Fin.last (H + 1))),
      MvPolynomial.X (Sum.inr (Sum.inl (k, ⟨0, Nat.zero_lt_one⟩)))) *
    (∏ e : WeightIdx d, MvPolynomial.X (Sum.inr (Sum.inr e)))
  refine ⟨Q, mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ MvPolynomial.X_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ MvPolynomial.X_ne_zero _))
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ MvPolynomial.X_ne_zero _), fun X Y Λ hQ W hW ↦ ?_⟩
  let x : Fin (d 0) → ℂ := fun j ↦ X j ⟨0, Nat.zero_lt_one⟩
  let y : Fin (d (Fin.last (H + 1))) → ℂ := fun k ↦ Y k ⟨0, Nat.zero_lt_one⟩
  have hX : X = Matrix.replicateCol (Fin 1) x := by
    ext j c; obtain rfl : c = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Fin.val_eq_zero c); rfl
  have hY : Y = Matrix.replicateCol (Fin 1) y := by
    ext k c; obtain rfl : c = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Fin.val_eq_zero c); rfl
  have h1' := mul_ne_zero_iff.mp (by simpa only [Q, map_mul] using hQ)
  have h2' := mul_ne_zero_iff.mp (by simpa only [map_mul] using h1'.1)
  have hx : ∀ j, x j ≠ 0 := fun j ↦ Finset.prod_ne_zero_iff.mp
    (by simpa only [map_prod, MvPolynomial.eval_X] using h2'.1) j (Finset.mem_univ _)
  have hy : ∀ k, y k ≠ 0 := fun k ↦ Finset.prod_ne_zero_iff.mp
    (by simpa only [map_prod, MvPolynomial.eval_X] using h2'.2) k (Finset.mem_univ _)
  have hΛ : ∀ l r c, Λ l r c ≠ 0 := fun l r c ↦ Finset.prod_ne_zero_iff.mp
    (by simpa only [map_prod, MvPolynomial.eval_X] using h1'.2)
    (⟨l, r, c⟩ : WeightIdx d) (Finset.mem_univ _)
  have hW' : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0 := by
    rwa [← hX, ← hY]
  exact ⟨row_or_col_eq_zero_of_entry_eq_zero hΛ hW', row_eq_zero_iff_col_eq_zero hΛ hW',
    row_zero_eq_zero_of_entry_eq_zero hx hΛ hW', col_last_eq_zero_of_entry_eq_zero hy hΛ hW'⟩

end SectionFourExamplesAndConjecture

end Papers.arxiv_2301_12651
