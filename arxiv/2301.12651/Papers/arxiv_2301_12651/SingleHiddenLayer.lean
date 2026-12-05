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

public import Papers.arxiv_2301_12651.AffineBezout
public import Papers.arxiv_2301_12651.NetworkModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Single-Hidden-Layer Neural Networks on a Single Data Point

Section 3 (`\ref{sec3}`) of `arXiv:2301.12651v1`, analyzing critical points of the regularized loss
for a linear neural network with one hidden layer (`H = 1`) trained on a single data point
(`m = 1`) with layer widths `d : Fin 3 → ℕ` (`n = d 0`, `d₁ = d 1`, `p = d (Fin.last 2)`):

* `hiddenActivation`, `outputResidual`: hidden activations `S_i` and output residuals `R_k`.
* `gradLoss_H_one_m_one_layer0`, `gradLoss_H_one_m_one_layer1`: gradient equations (`e_a`, `e_b`).
* `rowScaleFactor`, `row_ratio_of_gradLoss_eq_zero`, `hiddenActivation_eq_of_gradLoss_eq_zero`:
  row proportionality (`e_a'`) and hidden-activation reduction (`e_A'`).
* `reducedDenomSum`, `one_add_reducedDenomSum_ne_zero_of_gradLoss_eq_zero`,
  `layer1_eq_of_gradLoss_eq_zero`, `outputResidual_eq_of_gradLoss_eq_zero`: rational elimination
  of `B = W_1` in terms of the first column `a₀` of `A`.
* `reducedDenomPoly`, `reducedPoly`, `eval_reducedPoly_eq_zero_of_gradLoss_eq_zero`,
  `totalDegree_reducedPoly_le`: reduced polynomial system `F_i(a₀)` (`e_6.1`) of degree
  at most `4 * d (Fin.last 2)`.
* `torusCriticalLayer0Set`, `SingleSampleParamIdx`, `packSingleSampleParam`,
  `exists_poly_ne_zero_ncard_torusCriticalLayer0Set_le`,
  `exists_real_poly_ne_zero_ncard_torusCriticalLayer0Set_le`: Theorem 1 (`thm:solutions_in_C_star`)
  bounding complex critical points with all `A`-entries nonzero by `(4 * d (Fin.last 2)) ^ d 1`.
-/

@[expose] public section

namespace Papers.arxiv_2301_12651
open scoped Matrix
section ExplicitGradientEquations
/-- Hidden-layer linear activation `S_i = ∑_j A_{i,j} x_j` for `H = 1, m = 1`. -/
def hiddenActivation {R : Type*} [CommSemiring R] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (A : Matrix (Fin (d 1)) (Fin (d 0)) R) (i : Fin (d 1)) : R :=
  ∑ j : Fin (d 0), A i j * x j
theorem hiddenActivation_def {R : Type*} [CommSemiring R] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (A : Matrix (Fin (d 1)) (Fin (d 0)) R) (i : Fin (d 1)) :
    hiddenActivation x A i = ∑ j : Fin (d 0), A i j * x j := rfl
/-- Output residual `R_k = ∑_i B_{k,i} S_i - y_k` for `H = 1, m = 1`. -/
def outputResidual {R : Type*} [CommRing R] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last 2)) → R)
    (A : Matrix (Fin (d 1)) (Fin (d 0)) R) (B : Matrix (Fin (d (Fin.last 2))) (Fin (d 1)) R)
    (k : Fin (d (Fin.last 2))) : R :=
  ∑ i : Fin (d 1), B k i * hiddenActivation x A i - y k
theorem outputResidual_def {R : Type*} [CommRing R] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last 2)) → R)
    (A : Matrix (Fin (d 1)) (Fin (d 0)) R) (B : Matrix (Fin (d (Fin.last 2))) (Fin (d 1)) R)
    (k : Fin (d (Fin.last 2))) :
    outputResidual x y A B k = ∑ i : Fin (d 1), B k i * hiddenActivation x A i - y k := rfl
private lemma residual_col_apply {R : Type*} [CommRing R] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last 2)) → R)
    (W : WeightTuple R 1 d) (k : Fin (d (Fin.last 2))) (j : Fin (d 0)) :
    (totalWeightMatrix W * Matrix.replicateCol (Fin 1) x * (Matrix.replicateCol (Fin 1) x)ᵀ -
      Matrix.replicateCol (Fin 1) y * (Matrix.replicateCol (Fin 1) x)ᵀ) k j =
      outputResidual x y (W 0) (W 1) k * x j := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.transpose_apply, Matrix.replicateCol_apply, totalWeightMatrix_H_one_apply]
  have hS : (∑ r : Fin (d 0), (∑ i : Fin (d 1), W 1 k i * W 0 i r) * x r) =
      ∑ i : Fin (d 1), W 1 k i * hiddenActivation x (W 0) i := by
    simp only [hiddenActivation_def, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hS, outputResidual_def]; ring
/-- Explicit layer-`0` gradient equation (`e_a`) for `H = 1, m = 1`. -/
theorem gradLoss_H_one_m_one_layer0 {R : Type*} [CommRing R] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last 2)) → R)
    (Λ W : WeightTuple R 1 d) (i : Fin (d 1)) (j : Fin (d 0)) :
    gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W 0 i j =
      (∑ k : Fin (d (Fin.last 2)), W 1 k i * outputResidual x y (W 0) (W 1) k) * x j +
        Λ 0 i j * W 0 i j := by
  rw [gradLoss_def, Matrix.add_apply, Matrix.hadamard_apply]; congr 1
  have hsuf : suffixProd W 0 = W 1 := layerProd_succ_self W (a := (1 : Fin 3)) (by decide)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixProd_zero, Matrix.one_apply,
    hsuf, residual_col_apply]
  rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [Ne.symm hr])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp only [↓reduceIte, mul_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring
/-- Explicit layer-`1` gradient equation (`e_b`) for `H = 1, m = 1`. -/
theorem gradLoss_H_one_m_one_layer1 {R : Type*} [CommRing R] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last 2)) → R)
    (Λ W : WeightTuple R 1 d) (k : Fin (d (Fin.last 2))) (i : Fin (d 1)) :
    gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W 1 k i =
      outputResidual x y (W 0) (W 1) k * hiddenActivation x (W 0) i + Λ 1 k i * W 1 k i := by
  rw [gradLoss_def, Matrix.add_apply, Matrix.hadamard_apply]; congr 1
  have hsuf : ∀ a b, suffixProd W (1 : Fin 2) a b =
      (1 : Matrix (Fin (d (Fin.last 2))) (Fin (d (Fin.last 2))) R) a b :=
    fun a b ↦ congr_fun (congr_fun (suffixProd_last W) a) b
  have hpre : prefixProd W 1 = W 0 := layerProd_succ_self W (a := (0 : Fin 3)) (by decide)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hsuf, Matrix.one_apply,
    hpre, residual_col_apply, hiddenActivation_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (a := k)]
  · simp only [↓reduceIte]; ring
  · intro r _ hr; simp [hr]
  · intro hk; exact (hk (Finset.mem_univ k)).elim
end ExplicitGradientEquations
section RowProportionalityLemma
/-- Row scaling factor `C_i = (∑_j x_j^2 / Λ_{0,i,j}) * (Λ_{0,i,0} / x_0)` in (`e_A'`). -/
def rowScaleFactor {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0) (i : Fin (d 1)) : K :=
  (∑ j : Fin (d 0), x j ^ 2 / Λ 0 i j) * (Λ 0 i ⟨0, hd0⟩ / x ⟨0, hd0⟩)
theorem rowScaleFactor_def {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0) (i : Fin (d 1)) :
    rowScaleFactor x Λ hd0 i =
      (∑ j : Fin (d 0), x j ^ 2 / Λ 0 i j) * (Λ 0 i ⟨0, hd0⟩ / x ⟨0, hd0⟩) := rfl
/-- Row proportionality (`e_a'`): at any critical point `W` with `x_j ≠ 0` and `Λ_{0,i,j} ≠ 0`,
`W_{0,i,j} = (x_j / Λ_{0,i,j}) * (Λ_{0,i,0} / x_0) * W_{0,i,0}`. -/
theorem row_ratio_of_gradLoss_eq_zero {K : Type*} [Field K] {d : Fin 3 → ℕ}
    {x : Fin (d 0) → K} {y : Fin (d (Fin.last 2)) → K} {Λ W : WeightTuple K 1 d}
    (hd0 : 0 < d 0) (hx : ∀ j, x j ≠ 0) (hΛ0 : ∀ i j, Λ 0 i j ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (i : Fin (d 1)) (j : Fin (d 0)) :
    W 0 i j = (x j / Λ 0 i j) * (Λ 0 i ⟨0, hd0⟩ / x ⟨0, hd0⟩) * W 0 i ⟨0, hd0⟩ := by
  let j₀ : Fin (d 0) := ⟨0, hd0⟩
  have h0 : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W 0 i j₀ =
      0 := congr_fun (congr_fun (congr_fun hW 0) i) j₀
  have hj : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W 0 i j =
      0 := congr_fun (congr_fun (congr_fun hW 0) i) j
  rw [gradLoss_H_one_m_one_layer0] at h0 hj
  rw [eq_div_of_mul_eq (hx j₀) (eq_neg_of_add_eq_zero_left h0)] at hj
  have hmul : Λ 0 i j * W 0 i j = (Λ 0 i j₀ * W 0 i j₀ / x j₀) * x j := by
    calc _ = -(-(Λ 0 i j₀ * W 0 i j₀) / x j₀ * x j) := eq_neg_of_add_eq_zero_right hj
      _ = _ := by ring
  calc W 0 i j = W 0 i j * Λ 0 i j / Λ 0 i j := (mul_div_cancel_right₀ _ (hΛ0 i j)).symm
    _ = ((Λ 0 i j₀ * W 0 i j₀ / x j₀) * x j) / Λ 0 i j := by rw [mul_comm (W 0 i j), hmul]
    _ = _ := by ring
/-- Hidden-activation formula (`e_A'`): `S_i = rowScaleFactor x Λ hd0 i * W_{0,i,0}`. -/
theorem hiddenActivation_eq_of_gradLoss_eq_zero {K : Type*} [Field K] {d : Fin 3 → ℕ}
    {x : Fin (d 0) → K} {y : Fin (d (Fin.last 2)) → K} {Λ W : WeightTuple K 1 d}
    (hd0 : 0 < d 0) (hx : ∀ j, x j ≠ 0) (hΛ0 : ∀ i j, Λ 0 i j ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (i : Fin (d 1)) :
    hiddenActivation x (W 0) i = rowScaleFactor x Λ hd0 i * W 0 i ⟨0, hd0⟩ := by
  rw [hiddenActivation_def, rowScaleFactor_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [row_ratio_of_gradLoss_eq_zero hd0 hx hΛ0 hW i j]; ring
/-- Every entry in row `i` of `W_0` is nonzero iff the first entry `W_{0,i,0}` is nonzero. -/
theorem forall_layer0_ne_zero_iff_of_gradLoss_eq_zero {K : Type*} [Field K] {d : Fin 3 → ℕ}
    {x : Fin (d 0) → K} {y : Fin (d (Fin.last 2)) → K} {Λ W : WeightTuple K 1 d}
    (hd0 : 0 < d 0) (hx : ∀ j, x j ≠ 0) (hΛ0 : ∀ i j, Λ 0 i j ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (i : Fin (d 1)) :
    (∀ j : Fin (d 0), W 0 i j ≠ 0) ↔ W 0 i ⟨0, hd0⟩ ≠ 0 := by
  refine ⟨fun h ↦ h ⟨0, hd0⟩, fun h0 j ↦ ?_⟩
  rw [row_ratio_of_gradLoss_eq_zero hd0 hx hΛ0 hW i j]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (hx j) (hΛ0 i j))
    (div_ne_zero (hΛ0 i ⟨0, hd0⟩) (hx ⟨0, hd0⟩))) h0
/-- When `C_i ≠ 0` and `W_{0,i,0} ≠ 0`, the hidden activation `S_i` is nonzero. -/
theorem hiddenActivation_ne_zero_of_gradLoss_eq_zero {K : Type*} [Field K] {d : Fin 3 → ℕ}
    {x : Fin (d 0) → K} {y : Fin (d (Fin.last 2)) → K} {Λ W : WeightTuple K 1 d}
    (hd0 : 0 < d 0) (hx : ∀ j, x j ≠ 0) (hΛ0 : ∀ i j, Λ 0 i j ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    {i : Fin (d 1)} (hC : rowScaleFactor x Λ hd0 i ≠ 0) (ha0 : W 0 i ⟨0, hd0⟩ ≠ 0) :
    hiddenActivation x (W 0) i ≠ 0 := by
  rw [hiddenActivation_eq_of_gradLoss_eq_zero hd0 hx hΛ0 hW i]; exact mul_ne_zero hC ha0
end RowProportionalityLemma
section RationalEliminationAndReducedSystem
/-- Rational denominator sum `T_k(a₀) = ∑_i (C_i a₀_i)^2 / Λ_{1,k,i}`. -/
def reducedDenomSum {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0)
    (a₀ : Fin (d 1) → K) (k : Fin (d (Fin.last 2))) : K :=
  ∑ i : Fin (d 1), (rowScaleFactor x Λ hd0 i * a₀ i) ^ 2 / Λ 1 k i
theorem reducedDenomSum_def {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0)
    (a₀ : Fin (d 1) → K) (k : Fin (d (Fin.last 2))) :
    reducedDenomSum x Λ hd0 a₀ k =
      ∑ i : Fin (d 1), (rowScaleFactor x Λ hd0 i * a₀ i) ^ 2 / Λ 1 k i := rfl
private lemma outputResidual_mul_one_add_reducedDenomSum {K : Type*} [Field K] {d : Fin 3 → ℕ}
    {x : Fin (d 0) → K} {y : Fin (d (Fin.last 2)) → K} {Λ W : WeightTuple K 1 d}
    (hd0 : 0 < d 0) (hx : ∀ j, x j ≠ 0) (hΛ0 : ∀ i j, Λ 0 i j ≠ 0) (hΛ1 : ∀ k i, Λ 1 k i ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (k : Fin (d (Fin.last 2))) :
    outputResidual x y (W 0) (W 1) k *
        (1 + reducedDenomSum x Λ hd0 (fun i ↦ W 0 i ⟨0, hd0⟩) k) = -y k := by
  have hB : ∀ i : Fin (d 1),
      W 1 k i = -outputResidual x y (W 0) (W 1) k * hiddenActivation x (W 0) i / Λ 1 k i := by
    intro i
    have h1 : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W 1 k i =
        0 := congr_fun (congr_fun (congr_fun hW 1) k) i
    rw [gradLoss_H_one_m_one_layer1] at h1
    calc W 1 k i = W 1 k i * Λ 1 k i / Λ 1 k i := (mul_div_cancel_right₀ _ (hΛ1 k i)).symm
      _ = _ := by rw [mul_comm (W 1 k i), eq_neg_of_add_eq_zero_right h1]; ring
  have hR : outputResidual x y (W 0) (W 1) k = -outputResidual x y (W 0) (W 1) k *
      reducedDenomSum x Λ hd0 (fun i ↦ W 0 i ⟨0, hd0⟩) k - y k := by
    conv_lhs => rw [outputResidual_def]
    rw [reducedDenomSum_def, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hB i, hiddenActivation_eq_of_gradLoss_eq_zero hd0 hx hΛ0 hW i]; ring
  calc _ = outputResidual x y (W 0) (W 1) k + outputResidual x y (W 0) (W 1) k *
          reducedDenomSum x Λ hd0 (fun i ↦ W 0 i ⟨0, hd0⟩) k := by ring
    _ = -y k := by (conv_lhs => arg 1; rw [hR]); ring
/-- Nonvanishing of `1 + T_k(a₀)` at any critical point when `y_k ≠ 0`. -/
theorem one_add_reducedDenomSum_ne_zero_of_gradLoss_eq_zero {K : Type*} [Field K] {d : Fin 3 → ℕ}
    {x : Fin (d 0) → K} {y : Fin (d (Fin.last 2)) → K} {Λ W : WeightTuple K 1 d}
    (hd0 : 0 < d 0) (hx : ∀ j, x j ≠ 0) (hy : ∀ k, y k ≠ 0)
    (hΛ0 : ∀ i j, Λ 0 i j ≠ 0) (hΛ1 : ∀ k i, Λ 1 k i ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (k : Fin (d (Fin.last 2))) :
    1 + reducedDenomSum x Λ hd0 (fun i ↦ W 0 i ⟨0, hd0⟩) k ≠ 0 := by
  intro hzero
  have hmul := outputResidual_mul_one_add_reducedDenomSum hd0 hx hΛ0 hΛ1 hW k
  rw [hzero, mul_zero] at hmul; exact hy k (neg_eq_zero.mp hmul.symm)
/-- Rational formula for the output residual `R_k = -y_k / (1 + T_k(a₀))`. -/
theorem outputResidual_eq_of_gradLoss_eq_zero {K : Type*} [Field K] {d : Fin 3 → ℕ}
    {x : Fin (d 0) → K} {y : Fin (d (Fin.last 2)) → K} {Λ W : WeightTuple K 1 d}
    (hd0 : 0 < d 0) (hx : ∀ j, x j ≠ 0) (hy : ∀ k, y k ≠ 0)
    (hΛ0 : ∀ i j, Λ 0 i j ≠ 0) (hΛ1 : ∀ k i, Λ 1 k i ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (k : Fin (d (Fin.last 2))) :
    outputResidual x y (W 0) (W 1) k =
      -y k / (1 + reducedDenomSum x Λ hd0 (fun i ↦ W 0 i ⟨0, hd0⟩) k) :=
  eq_div_of_mul_eq (one_add_reducedDenomSum_ne_zero_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW k)
    (outputResidual_mul_one_add_reducedDenomSum hd0 hx hΛ0 hΛ1 hW k)
/-- Rational elimination of `B = W_1` (`main.tex:296`):
`W_{1,k,i} = y_k (C_i a_{0,i}) / (Λ_{1,k,i} (1 + T_k(a₀)))`. -/
theorem layer1_eq_of_gradLoss_eq_zero {K : Type*} [Field K] {d : Fin 3 → ℕ}
    {x : Fin (d 0) → K} {y : Fin (d (Fin.last 2)) → K} {Λ W : WeightTuple K 1 d}
    (hd0 : 0 < d 0) (hx : ∀ j, x j ≠ 0) (hy : ∀ k, y k ≠ 0)
    (hΛ0 : ∀ i j, Λ 0 i j ≠ 0) (hΛ1 : ∀ k i, Λ 1 k i ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    (k : Fin (d (Fin.last 2))) (i : Fin (d 1)) :
    W 1 k i = y k * (rowScaleFactor x Λ hd0 i * W 0 i ⟨0, hd0⟩) /
      (Λ 1 k i * (1 + reducedDenomSum x Λ hd0 (fun r ↦ W 0 r ⟨0, hd0⟩) k)) := by
  have h1 : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W 1 k i =
      0 := congr_fun (congr_fun (congr_fun hW 1) k) i
  rw [gradLoss_H_one_m_one_layer1, outputResidual_eq_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW k,
    hiddenActivation_eq_of_gradLoss_eq_zero hd0 hx hΛ0 hW i] at h1
  calc W 1 k i = W 1 k i * Λ 1 k i / Λ 1 k i := (mul_div_cancel_right₀ _ (hΛ1 k i)).symm
    _ = _ := by
      rw [mul_comm (W 1 k i), eq_neg_of_add_eq_zero_right h1]; simp only [div_eq_mul_inv, mul_inv]
      ring
/-- Polynomial form `T_k(a₀) = ∑_{i'} (C_{i'}^2 / Λ_{1,k,i'}) X_{i'}^2` of the denominator sum. -/
noncomputable def reducedDenomPoly {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0)
    (k : Fin (d (Fin.last 2))) : MvPolynomial (Fin (d 1)) K :=
  ∑ i' : Fin (d 1),
    MvPolynomial.C (rowScaleFactor x Λ hd0 i' ^ 2 / Λ 1 k i') * MvPolynomial.X i' ^ 2

theorem reducedDenomPoly_def {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0)
    (k : Fin (d (Fin.last 2))) :
    reducedDenomPoly x Λ hd0 k =
      ∑ i' : Fin (d 1),
        MvPolynomial.C (rowScaleFactor x Λ hd0 i' ^ 2 / Λ 1 k i') * MvPolynomial.X i' ^ 2 := rfl

@[simp]
theorem eval_reducedDenomPoly {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0)
    (a₀ : Fin (d 1) → K) (k : Fin (d (Fin.last 2))) :
    MvPolynomial.eval a₀ (reducedDenomPoly x Λ hd0 k) = reducedDenomSum x Λ hd0 a₀ k := by
  rw [reducedDenomPoly_def, reducedDenomSum_def, map_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring

/-- Reduced polynomial `F_i(a₀)` (`e_6.1`) after rational elimination of `B = W_1`. -/
noncomputable def reducedPoly {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (y : Fin (d (Fin.last 2)) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0)
    (i : Fin (d 1)) : MvPolynomial (Fin (d 1)) K :=
  (∏ k : Fin (d (Fin.last 2)), (1 + reducedDenomPoly x Λ hd0 k) ^ 2) -
    MvPolynomial.C (∑ j : Fin (d 0), x j ^ 2 / Λ 0 i j) *
      ∑ k : Fin (d (Fin.last 2)),
        MvPolynomial.C (y k ^ 2 / Λ 1 k i) *
          ∏ r ∈ Finset.univ.erase k, (1 + reducedDenomPoly x Λ hd0 r) ^ 2

theorem reducedPoly_def {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (y : Fin (d (Fin.last 2)) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0)
    (i : Fin (d 1)) :
    reducedPoly x y Λ hd0 i =
      (∏ k : Fin (d (Fin.last 2)), (1 + reducedDenomPoly x Λ hd0 k) ^ 2) -
        MvPolynomial.C (∑ j : Fin (d 0), x j ^ 2 / Λ 0 i j) *
          ∑ k : Fin (d (Fin.last 2)),
            MvPolynomial.C (y k ^ 2 / Λ 1 k i) *
              ∏ r ∈ Finset.univ.erase k, (1 + reducedDenomPoly x Λ hd0 r) ^ 2 := rfl

/-- Every critical point `W` with `W_{0,i,0} ≠ 0` satisfies the reduced polynomial system
`reducedPoly x y Λ hd0 i (a₀) = 0` (`e_6.1`). -/
theorem eval_reducedPoly_eq_zero_of_gradLoss_eq_zero {K : Type*} [Field K] {d : Fin 3 → ℕ}
    {x : Fin (d 0) → K} {y : Fin (d (Fin.last 2)) → K} {Λ W : WeightTuple K 1 d}
    (hd0 : 0 < d 0) (hx : ∀ j, x j ≠ 0) (hy : ∀ k, y k ≠ 0)
    (hΛ0 : ∀ i j, Λ 0 i j ≠ 0) (hΛ1 : ∀ k i, Λ 1 k i ≠ 0)
    (hW : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W = 0)
    {i : Fin (d 1)} (ha0 : W 0 i ⟨0, hd0⟩ ≠ 0) :
    MvPolynomial.eval (fun r ↦ W 0 r ⟨0, hd0⟩) (reducedPoly x y Λ hd0 i) = 0 := by
  let j₀ : Fin (d 0) := ⟨0, hd0⟩
  let a₀ : Fin (d 1) → K := fun r ↦ W 0 r j₀
  let T : Fin (d (Fin.last 2)) → K := fun k ↦ 1 + reducedDenomSum x Λ hd0 a₀ k
  have hT_ne := one_add_reducedDenomSum_ne_zero_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW
  have h0 : gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ W 0 i j₀ =
      0 := congr_fun (congr_fun (congr_fun hW 0) i) j₀
  rw [gradLoss_H_one_m_one_layer0] at h0
  let Csum := ∑ j : Fin (d 0), x j ^ 2 / Λ 0 i j
  have hterm : ∀ k : Fin (d (Fin.last 2)), W 1 k i * outputResidual x y (W 0) (W 1) k * x j₀ =
      -(Λ 0 i j₀ * a₀ i) * (Csum * (y k ^ 2 / Λ 1 k i) * (T k ^ 2)⁻¹) := fun k ↦ by
    rw [layer1_eq_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW k i,
      outputResidual_eq_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW k, rowScaleFactor_def]
    change (y k * (Csum * (Λ 0 i j₀ / x j₀) * a₀ i) / (Λ 1 k i * T k)) * (-y k / T k) * x j₀ = _
    have hxj0 := hx j₀; have hTk := hT_ne k; have hΛk := hΛ1 k i
    field_simp [hxj0, hTk, hΛk]
  rw [Finset.sum_mul] at h0
  have hfactor : (Λ 0 i j₀ * a₀ i) *
      (1 - Csum * ∑ k : Fin (d (Fin.last 2)), (y k ^ 2 / Λ 1 k i) * (T k ^ 2)⁻¹) = 0 := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, add_comm, ← h0]
    simp_rw [hterm]; dsimp only [a₀]; rw [← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h1sub : 1 - Csum * ∑ k : Fin (d (Fin.last 2)), (y k ^ 2 / Λ 1 k i) * (T k ^ 2)⁻¹ = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (mul_ne_zero (hΛ0 i j₀) ha0)
  rw [reducedPoly_def, map_sub, map_prod, map_mul, MvPolynomial.eval_C, map_sum]
  simp only [map_pow, map_add, map_one, eval_reducedDenomPoly, map_mul, MvPolynomial.eval_C,
    map_prod]
  change (∏ k : Fin (d (Fin.last 2)), T k ^ 2) - Csum * ∑ k : Fin (d (Fin.last 2)),
      (y k ^ 2 / Λ 1 k i) * ∏ r ∈ Finset.univ.erase k, T r ^ 2 = 0
  have hprod_mul : ∀ k : Fin (d (Fin.last 2)),
      (∏ r : Fin (d (Fin.last 2)), T r ^ 2) * (T k ^ 2)⁻¹ =
        ∏ r ∈ Finset.univ.erase k, T r ^ 2 := fun k ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ T r ^ 2) (Finset.mem_univ k),
      mul_comm (T k ^ 2), mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (hT_ne k)), mul_one]
  calc _ = (∏ r : Fin (d (Fin.last 2)), T r ^ 2) *
          (1 - Csum * ∑ k : Fin (d (Fin.last 2)), (y k ^ 2 / Λ 1 k i) * (T k ^ 2)⁻¹) := by
        rw [mul_sub, mul_one, mul_left_comm (∏ r : Fin (d (Fin.last 2)), T r ^ 2) Csum]
        congr 2
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hprod_mul k]; ring
    _ = 0 := by rw [h1sub, mul_zero]

private lemma totalDegree_X_le_one_local {R σ : Type*} [CommSemiring R] (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp)

private lemma totalDegree_finset_prod_le {R ι σ : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
/-- Each denominator polynomial `reducedDenomPoly x Λ hd0 k` has total degree at most `2`. -/
theorem totalDegree_reducedDenomPoly_le {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0) (k : Fin (d (Fin.last 2))) :
    (reducedDenomPoly x Λ hd0 k).totalDegree ≤ 2 := by
  rw [reducedDenomPoly_def]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i' _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left 2 (totalDegree_X_le_one_local i')).trans (by omega))
private lemma totalDegree_one_add_reducedDenomPoly_sq_le {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0) (k : Fin (d (Fin.last 2))) :
    ((1 + reducedDenomPoly x Λ hd0 k) ^ 2).totalDegree ≤ 4 := by
  have h1 : (1 + reducedDenomPoly x Λ hd0 k).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (totalDegree_reducedDenomPoly_le ..))
  exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
/-- Each reduced polynomial `reducedPoly x y Λ hd0 i` has total degree at most `4 * d (Fin.last 2)`.
-/
theorem totalDegree_reducedPoly_le {K : Type*} [Field K] {d : Fin 3 → ℕ}
    (x : Fin (d 0) → K) (y : Fin (d (Fin.last 2)) → K) (Λ : WeightTuple K 1 d) (hd0 : 0 < d 0)
    (i : Fin (d 1)) :
    (reducedPoly x y Λ hd0 i).totalDegree ≤ 4 * d (Fin.last 2) := by
  rw [reducedPoly_def, sub_eq_add_neg]
  have h1 : (∏ k : Fin (d (Fin.last 2)), (1 + reducedDenomPoly x Λ hd0 k) ^ 2).totalDegree ≤
      4 * d (Fin.last 2) :=
    (totalDegree_finset_prod_le Finset.univ _).trans
      ((Finset.sum_le_sum fun k _ ↦ totalDegree_one_add_reducedDenomPoly_sq_le x Λ hd0 k).trans_eq
        (by simp [Nat.mul_comm]))
  have h2 : (-(MvPolynomial.C (∑ j : Fin (d 0), x j ^ 2 / Λ 0 i j) *
      ∑ k : Fin (d (Fin.last 2)), MvPolynomial.C (y k ^ 2 / Λ 1 k i) *
        ∏ r ∈ Finset.univ.erase k, (1 + reducedDenomPoly x Λ hd0 r) ^ 2)).totalDegree ≤
      4 * d (Fin.last 2) := by
    rw [MvPolynomial.totalDegree_neg]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (totalDegree_finset_prod_le (Finset.univ.erase k) _).trans ?_
    exact (Finset.sum_le_sum fun r _ ↦ totalDegree_one_add_reducedDenomPoly_sq_le x Λ hd0 r).trans
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (by simp [Nat.mul_comm]))
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)
end RationalEliminationAndReducedSystem
section TheoremOne
/-- Critical points of `gradLossPoly X Y Λ` whose layer-`0` weights `A = W_0` are all nonzero. -/
def torusCriticalLayer0Set {K : Type*} [CommRing K] {d : Fin 3 → ℕ}
    (X : Matrix (Fin (d 0)) (Fin 1) K) (Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) K)
    (Λ : WeightTuple K 1 d) : Set (WeightIdx d → K) :=
  {w | (∀ e, MvPolynomial.eval w (gradLossPoly X Y Λ e) = 0) ∧
    ∀ (i : Fin (d 1)) (j : Fin (d 0)), w ⟨0, i, j⟩ ≠ 0}
theorem torusCriticalLayer0Set_def {K : Type*} [CommRing K] {d : Fin 3 → ℕ}
    (X : Matrix (Fin (d 0)) (Fin 1) K) (Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) K)
    (Λ : WeightTuple K 1 d) :
    torusCriticalLayer0Set X Y Λ =
      {w | (∀ e, MvPolynomial.eval w (gradLossPoly X Y Λ e) = 0) ∧
        ∀ (i : Fin (d 1)) (j : Fin (d 0)), w ⟨0, i, j⟩ ≠ 0} := rfl
/-- Parameter index type `(x, y, Λ)` for `H = 1, m = 1` with layer widths `d : Fin 3 → ℕ`. -/
abbrev SingleSampleParamIdx (d : Fin 3 → ℕ) : Type := Fin (d 0) ⊕ Fin (d (Fin.last 2)) ⊕ WeightIdx d
/-- Extract the input vector `x` from a packed parameter vector `θ`. -/
def paramX {R : Type*} {d : Fin 3 → ℕ} (θ : SingleSampleParamIdx d → R) : Fin (d 0) → R :=
  fun j ↦ θ (Sum.inl j)
/-- Extract the output vector `y` from a packed parameter vector `θ`. -/
def paramY {R : Type*} {d : Fin 3 → ℕ} (θ : SingleSampleParamIdx d → R) :
    Fin (d (Fin.last 2)) → R := fun k ↦ θ (Sum.inr (Sum.inl k))

/-- Extract the regularization weight tuple `Λ` from a packed parameter vector `θ`. -/
def paramLambda {R : Type*} {d : Fin 3 → ℕ} (θ : SingleSampleParamIdx d → R) : WeightTuple R 1 d :=
  fun i j k ↦ θ (Sum.inr (Sum.inr ⟨i, j, k⟩))

/-- Pack `(x, y, Λ)` into a single parameter vector `SingleSampleParamIdx d → R`. -/
def packSingleSampleParam {R : Type*} {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last 2)) → R) (Λ : WeightTuple R 1 d) :
    SingleSampleParamIdx d → R
  | Sum.inl j => x j | Sum.inr (Sum.inl k) => y k | Sum.inr (Sum.inr e) => Λ e.1 e.2.1 e.2.2

@[simp] theorem paramX_packSingleSampleParam {R : Type*} {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last 2)) → R) (Λ : WeightTuple R 1 d) :
    paramX (packSingleSampleParam x y Λ) = x := rfl

@[simp] theorem paramY_packSingleSampleParam {R : Type*} {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last 2)) → R) (Λ : WeightTuple R 1 d) :
    paramY (packSingleSampleParam x y Λ) = y := rfl

@[simp] theorem paramLambda_packSingleSampleParam {R : Type*} {d : Fin 3 → ℕ}
    (x : Fin (d 0) → R) (y : Fin (d (Fin.last 2)) → R) (Λ : WeightTuple R 1 d) :
    paramLambda (packSingleSampleParam x y Λ) = Λ := rfl

private lemma isClosed_eval_eq_zero {σ : Type*} (P : MvPolynomial σ ℂ) :
    @IsClosed (σ → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ σ)
      {x : σ → ℂ | MvPolynomial.eval x P = 0} := by
  have heq : {x : σ → ℂ | MvPolynomial.eval x P = 0} =
      MvPolynomial.zeroLocus ℂ (Ideal.span ({P} : Set (MvPolynomial σ ℂ))) := by
    ext x; simp only [Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff,
      Ideal.mem_span_singleton, MvPolynomial.aeval_eq_eval]
    exact ⟨fun h p ⟨q, hq⟩ ↦ by rw [hq, map_mul, h, zero_mul], fun h ↦ h P dvd_rfl⟩
  rw [heq]; exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

private lemma isConstructible_eval_eq_zero {σ : Type*} [Finite σ] (P : MvPolynomial σ ℂ) :
    @Topology.IsConstructible (σ → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ σ)
      {x : σ → ℂ | MvPolynomial.eval x P = 0} :=
  AlgebraicGeometry.isConstructible_affineZariski_of_isClosed (isClosed_eval_eq_zero P)

private lemma isConstructible_eval_ne_zero {σ : Type*} [Finite σ] (P : MvPolynomial σ ℂ) :
    @Topology.IsConstructible (σ → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ σ)
      {x : σ → ℂ | MvPolynomial.eval x P ≠ 0} := by
  let _ : TopologicalSpace (σ → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ σ
  exact AlgebraicGeometry.isConstructible_affineZariski_of_isOpen
    (isClosed_eval_eq_zero P).isOpen_compl

private lemma hasStrictFDerivAt_mvPolynomial_eval {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (z : σ → ℂ) :
    HasStrictFDerivAt (fun w : σ → ℂ ↦ MvPolynomial.eval w P)
      (∑ i : σ, (MvPolynomial.eval z (MvPolynomial.pderiv i P)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C, MvPolynomial.pderiv_C] using hasStrictFDerivAt_const (𝕜 := ℂ) a z
  | add p q hp hq =>
    have hfun : (fun w : σ → ℂ ↦ MvPolynomial.eval w (p + q)) =
        fun w ↦ MvPolynomial.eval w p + MvPolynomial.eval w q := funext fun w ↦ by simp
    rw [hfun]; refine (hp.add hq).congr_fderiv ?_
    ext v; simp [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hfun : (fun w : σ → ℂ ↦ MvPolynomial.eval w (p * MvPolynomial.X j)) =
        fun w ↦ MvPolynomial.eval w p * w j := funext fun w ↦ by simp
    rw [hfun]; refine (hp.mul (hasStrictFDerivAt_apply j z)).congr_fderiv ?_
    ext v
    have hp_term : ∀ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
        MvPolynomial.eval z (MvPolynomial.pderiv i p) * z j +
          MvPolynomial.eval z p * (if j = i then 1 else 0) := fun i ↦ by
      by_cases hji : j = i
      · subst hji; simp [MvPolynomial.pderiv_X]; ring
      · simp [MvPolynomial.pderiv_X, hji]; ring
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      hp_term, add_mul]
    rw [Finset.sum_add_distrib, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    · symm; rw [Finset.sum_eq_single j
        (fun i _ hi ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi.symm)]; ring)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp only [↓reduceIte, mul_one]

private lemma hasStrictFDerivAt_polyMap {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (P : τ → MvPolynomial σ ℂ) (z : σ → ℂ) :
    HasStrictFDerivAt (fun w : σ → ℂ ↦ fun i : τ ↦ MvPolynomial.eval w (P i))
      (Matrix.toLin' (TauCeti.jacobiMatrixAt P z)).toContinuousLinearMap z := by
  refine hasStrictFDerivAt_pi'.mpr fun i ↦
    (hasStrictFDerivAt_mvPolynomial_eval (P i) z).congr_fderiv ?_
  ext v; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply]

private lemma hasFDerivAt_neg_div_coord {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ ℂ) (k : σ) {z : σ → ℂ} (hz : z k ≠ 0) :
    HasFDerivAt (fun w : σ → ℂ ↦ -MvPolynomial.eval w P / w k)
      (∑ j : σ, (-(MvPolynomial.eval z (MvPolynomial.pderiv j P) * z k -
        MvPolynomial.eval z P * (if k = j then 1 else 0)) / (z k ^ 2)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j) z := by
  have hfun : (fun w : σ → ℂ ↦ -MvPolynomial.eval w P / w k) =
      fun w ↦ -MvPolynomial.eval w P * (w k)⁻¹ := funext fun w ↦ div_eq_mul_inv _ _
  have hnum : HasFDerivAt (fun w : σ → ℂ ↦ -MvPolynomial.eval w P)
      (-∑ i : σ, (MvPolynomial.eval z (MvPolynomial.pderiv i P)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) i) z :=
    (hasStrictFDerivAt_mvPolynomial_eval P z).hasFDerivAt.neg
  have hden : HasFDerivAt (fun w : σ → ℂ ↦ w k)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) k) z :=
    (hasStrictFDerivAt_apply k z).hasFDerivAt
  have hinv : HasFDerivAt (fun w : σ → ℂ ↦ (w k)⁻¹)
      ((-(z k ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) k) z :=
    (hasDerivAt_inv hz).comp_hasFDerivAt z hden
  rw [hfun]; refine (hnum.mul hinv).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.proj_apply, neg_apply, add_apply, sum_apply, smul_apply,
    smul_eq_mul, neg_mul]
  have hdiag : (∑ j : σ, (MvPolynomial.eval z (MvPolynomial.pderiv j P) * z k -
      MvPolynomial.eval z P * (if k = j then 1 else 0)) / z k ^ 2 * v j) =
      (∑ j : σ, (z k)⁻¹ * (MvPolynomial.eval z (MvPolynomial.pderiv j P) * v j)) -
        MvPolynomial.eval z P * (z k ^ 2)⁻¹ * v k := by
    simp_rw [sub_div, sub_mul, Finset.sum_sub_distrib]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hz]
    · rw [Finset.sum_eq_single k
        (fun j _ hj ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj.symm)]; ring)
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp only [↓reduceIte, mul_one]; ring
  simp only [neg_div, neg_mul, Finset.sum_neg_distrib, hdiag, mul_neg, Finset.mul_sum]; ring

private lemma pderiv_rename_of_injective {R σ τ : Type*} [CommSemiring R]
    {f : σ → τ} (hf : Function.Injective f) (j : σ) (P : MvPolynomial σ R) :
    MvPolynomial.pderiv (f j) (MvPolynomial.rename f P) =
      MvPolynomial.rename f (MvPolynomial.pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    by_cases hv : j = v <;> [subst hv; skip] <;> simp [MvPolynomial.pderiv_X, *, hf.ne]

private lemma exists_poly_ne_zero_nondeg_diagParam
    {τ κ σ : Type*} [Fintype τ] [DecidableEq τ] [Finite κ] [Finite σ]
    (c : τ ⊕ κ ≃ σ) (P₀ : τ → MvPolynomial (τ ⊕ κ) ℂ) :
    ∃ Q : MvPolynomial σ ℂ, Q ≠ 0 ∧
      ∀ θ : σ → ℂ, MvPolynomial.eval θ Q ≠ 0 →
        ∀ w : τ → ℂ, (∀ i, w i ≠ 0) →
          (∀ i, MvPolynomial.eval (Sum.elim w (fun k ↦ θ (c (Sum.inr k)))) (P₀ i) +
            θ (c (Sum.inl i)) * w i = 0) →
          (Matrix.of fun i j : τ ↦
            MvPolynomial.eval (Sum.elim w (fun k ↦ θ (c (Sum.inr k))))
              (MvPolynomial.pderiv (Sum.inl j) (P₀ i)) +
            if i = j then θ (c (Sum.inl i)) else 0).det ≠ 0 := by
  let _ := Fintype.ofFinite σ; classical
  let g_ren : τ ⊕ κ → τ ⊕ σ := Sum.elim Sum.inl (fun k ↦ Sum.inr (c (Sum.inr k)))
  have hg_inj : Function.Injective g_ren := by
    rintro (i₁ | k₁) (i₂ | k₂) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · exact absurd h (by simp [g_ren])
    · exact absurd h (by simp [g_ren])
    · exact congrArg Sum.inr (Sum.inr.inj (c.injective (Sum.inr.inj h)))
  let F_aug : τ → MvPolynomial (τ ⊕ σ) ℂ := fun i ↦ MvPolynomial.rename g_ren (P₀ i) +
    MvPolynomial.X (Sum.inr (c (Sum.inl i))) * MvPolynomial.X (Sum.inl i)
  let Det_aug : MvPolynomial (τ ⊕ σ) ℂ :=
    Matrix.det (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (Sum.inl j) (F_aug i))
  let E : Set (τ ⊕ σ → ℂ) := {z | (∀ i, z (Sum.inl i) ≠ 0) ∧
    (∀ i, MvPolynomial.eval z (F_aug i) = 0) ∧ MvPolynomial.eval z Det_aug = 0}
  let Bad : Set (σ → ℂ) := (fun z ↦ z ∘ Sum.inr) '' E
  have hBad_cons : @Topology.IsConstructible (σ → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ σ) Bad := by
    let _ : TopologicalSpace (τ ⊕ σ → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ (τ ⊕ σ)
    have h1 : Topology.IsConstructible {z : τ ⊕ σ → ℂ | ∀ i, z (Sum.inl i) ≠ 0} := by
      rw [Set.ofPred_forall]; refine Topology.IsConstructible.iInter fun (i : τ) ↦ ?_
      convert isConstructible_eval_ne_zero
        (MvPolynomial.X (Sum.inl i) : MvPolynomial (τ ⊕ σ) ℂ) using 1; ext; simp
    have h2 : Topology.IsConstructible
        {z : τ ⊕ σ → ℂ | ∀ i, MvPolynomial.eval z (F_aug i) = 0} := by
      rw [Set.ofPred_forall]
      exact Topology.IsConstructible.iInter fun (i : τ) ↦ isConstructible_eval_eq_zero (F_aug i)
    exact AlgebraicGeometry.isConstructible_affineZariski_image_precomp Sum.inr
      (h1.inter (h2.inter (isConstructible_eval_eq_zero Det_aug)))
  let liftPoly : τ → MvPolynomial σ ℂ := fun i ↦ MvPolynomial.rename c (P₀ i)
  have heval_lift : ∀ (u : σ → ℂ) (i : τ),
      MvPolynomial.eval u (liftPoly i) = MvPolynomial.eval (u ∘ c) (P₀ i) := fun u i ↦ by
    simp [liftPoly, MvPolynomial.eval_rename]
  have hpderiv_lift : ∀ (u : σ → ℂ) (i j : τ),
      MvPolynomial.eval u (MvPolynomial.pderiv (c (Sum.inl j)) (liftPoly i)) =
        MvPolynomial.eval (u ∘ c) (MvPolynomial.pderiv (Sum.inl j) (P₀ i)) := fun u i j ↦ by
    simp [liftPoly, pderiv_rename_of_injective c.injective, MvPolynomial.eval_rename]
  let ρ : (σ → ℂ) → (σ → ℂ) := fun u s ↦ match c.symm s with
    | Sum.inl i => -MvPolynomial.eval u (liftPoly i) / u s | Sum.inr _ => u s
  let Jρ : (σ → ℂ) → Matrix σ σ ℂ := fun u ↦ Matrix.of fun a b ↦ match c.symm a with
    | Sum.inl i => -(MvPolynomial.eval u (MvPolynomial.pderiv b (liftPoly i)) * u a -
        MvPolynomial.eval u (liftPoly i) * (if a = b then 1 else 0)) / (u a ^ 2)
    | Sum.inr _ => if a = b then 1 else 0
  let S : Set (σ → ℂ) := {u | ∀ i, u (c (Sum.inl i)) ≠ 0}
  have hρ_fderiv : ∀ u ∈ S, HasFDerivAt ρ (Matrix.toLin' (Jρ u)).toContinuousLinearMap u := by
    intro u hu; refine hasFDerivAt_pi'.mpr fun a ↦ ?_; dsimp only [ρ]
    cases hc : c.symm a with
    | inl i =>
      have ha : u a ≠ 0 := by rw [← Equiv.apply_symm_apply c a, hc]; exact hu i
      refine (hasFDerivAt_neg_div_coord (liftPoly i) a ha).congr_fderiv ?_
      ext v; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Jρ, hc]
    | inr k =>
      refine (hasFDerivAt_apply a u).congr_fderiv ?_; ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Jρ, Matrix.of_apply, hc]
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
  have hcomp_ren : ∀ (w : τ → ℂ) (θ : σ → ℂ),
      (Sum.elim w θ) ∘ g_ren = Sum.elim w (fun k ↦ θ (c (Sum.inr k))) := fun _ _ ↦
    funext fun v ↦ by cases v <;> rfl
  have heval_F_aug : ∀ (w : τ → ℂ) (θ : σ → ℂ) (i : τ), MvPolynomial.eval (Sum.elim w θ) (F_aug i) =
      MvPolynomial.eval (Sum.elim w (fun k ↦ θ (c (Sum.inr k)))) (P₀ i) +
        θ (c (Sum.inl i)) * w i := fun w θ i ↦ by
    dsimp only [F_aug]
    rw [map_add, map_mul, MvPolynomial.eval_rename, hcomp_ren, MvPolynomial.eval_X,
      MvPolynomial.eval_X]; simp
  have heval_Det_aug : ∀ (w : τ → ℂ) (θ : σ → ℂ), MvPolynomial.eval (Sum.elim w θ) Det_aug =
      (Matrix.of fun i j : τ ↦ MvPolynomial.eval (Sum.elim w (fun k ↦ θ (c (Sum.inr k))))
        (MvPolynomial.pderiv (Sum.inl j) (P₀ i)) + if i = j then θ (c (Sum.inl i)) else 0).det :=
    fun w θ ↦ by
      dsimp only [Det_aug]; rw [RingHom.map_det]; congr 1; ext i j
      have hren : MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.rename g_ren (P₀ i)) =
          MvPolynomial.rename g_ren (MvPolynomial.pderiv (Sum.inl j) (P₀ i)) :=
        pderiv_rename_of_injective hg_inj (Sum.inl j) (P₀ i)
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, F_aug, map_add,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, hren,
        MvPolynomial.eval_rename, hcomp_ren]
      by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
  have hBad_sub : Bad ⊆ ρ '' (S ∩ {u | (Jρ u).det = 0}) := by
    rintro θ ⟨z, ⟨hw_ne, hcrit, hdet0⟩, rfl⟩
    let w : τ → ℂ := fun i ↦ z (Sum.inl i); let θ₀ : σ → ℂ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim w θ₀ := by ext v; cases v <;> rfl
    rw [hz_eq] at hcrit hdet0; rw [heval_Det_aug] at hdet0
    let u : σ → ℂ := fun s ↦ match c.symm s with
      | Sum.inl i => w i | Sum.inr k => θ₀ (c (Sum.inr k))
    have huc : u ∘ c = Sum.elim w (fun k ↦ θ₀ (c (Sum.inr k))) := by ext v; cases v <;> simp [u]
    have hρu : ρ u = θ₀ := by
      ext s; rcases hc : c.symm s with i | k
      · simp only [ρ, u, hc, heval_lift, huc]; have hi := hcrit i; rw [heval_F_aug] at hi
        rw [eq_neg_of_add_eq_zero_left hi, neg_neg, mul_div_cancel_right₀ _ (hw_ne i),
          ← hc, Equiv.apply_symm_apply]
      · simp only [ρ, u, hc]; rw [← hc, Equiv.apply_symm_apply]
    refine ⟨u, ⟨fun i ↦ by dsimp only [u]; rw [Equiv.symm_apply_apply]; exact hw_ne i, ?_⟩, hρu⟩
    let Cblock : Matrix τ κ ℂ := Matrix.of fun i k ↦ Jρ u (c (Sum.inl i)) (c (Sum.inr k))
    let Mblock : Matrix τ τ ℂ := Matrix.diagonal (fun i ↦ -(w i)⁻¹) *
      Matrix.of fun i j : τ ↦ MvPolynomial.eval (Sum.elim w (fun k ↦ θ₀ (c (Sum.inr k))))
        (MvPolynomial.pderiv (Sum.inl j) (P₀ i)) + if i = j then θ₀ (c (Sum.inl i)) else 0
    have hJ_blocks : Matrix.reindex c.symm c.symm (Jρ u) = Matrix.fromBlocks Mblock Cblock 0 1 := by
      ext a b; rcases a with i | k₁ <;> rcases b with j | k₂
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₁, Jρ, Matrix.of_apply, Equiv.symm_apply_apply,
          Mblock, Matrix.diagonal_mul]
        have hui : u (c (Sum.inl i)) = w i := by dsimp only [u]; rw [Equiv.symm_apply_apply]
        rw [hui, hpderiv_lift, heval_lift, huc]
        have hi := hcrit i; rw [heval_F_aug] at hi; rw [eq_neg_of_add_eq_zero_left hi]
        have hwi : w i ≠ 0 := hw_ne i
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, mul_one]; field_simp [hwi]; ring
        · simp only [hij, ↓reduceIte, c.injective.ne (Sum.inl_injective.ne hij)]
          field_simp [hwi]; ring
      all_goals simp [Cblock, Jρ, Matrix.one_apply]
    let _ := Fintype.ofFinite κ
    have hdet_eq : (Jρ u).det = Mblock.det := by
      have h1 := congrArg Matrix.det hJ_blocks
      rwa [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at h1
    change (Jρ u).det = 0; rw [hdet_eq, Matrix.det_mul, hdet0, mul_zero]
  have hBad_null : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (σ → ℂ)) Bad = 0 :=
    MeasureTheory.measure_mono_null hBad_sub (addHaar_image_det_eq_zero hρ_fderiv)
  obtain ⟨Q, hQ_ne, hQ_compl⟩ :=
    exists_poly_ne_zero_subset_compl_of_isConstructible_of_addHaar_eq_zero hBad_cons hBad_null
  refine ⟨Q, hQ_ne, fun θ hQθ w hw_ne hcrit ↦ ?_⟩
  by_contra hdet0; refine hQ_compl θ hQθ ⟨Sum.elim w θ, ⟨hw_ne, fun i ↦ ?_, ?_⟩, rfl⟩
  · rw [heval_F_aug]; exact hcrit i
  · rw [heval_Det_aug]; exact hdet0

private lemma exists_poly_ne_zero_nondeg_gradLoss (d : Fin 3 → ℕ) :
    ∃ Q : MvPolynomial (SingleSampleParamIdx d) ℂ, Q ≠ 0 ∧
      ∀ θ : SingleSampleParamIdx d → ℂ, MvPolynomial.eval θ Q ≠ 0 →
        ∀ w : WeightIdx d → ℂ, (∀ e, w e ≠ 0) →
          (∀ e, MvPolynomial.eval w (gradLossPoly (Matrix.replicateCol (Fin 1) (paramX θ))
            (Matrix.replicateCol (Fin 1) (paramY θ)) (paramLambda θ) e) = 0) →
          (TauCeti.jacobiMatrixAt (gradLossPoly (Matrix.replicateCol (Fin 1) (paramX θ))
            (Matrix.replicateCol (Fin 1) (paramY θ)) (paramLambda θ)) w).det ≠ 0 := by
  let c : WeightIdx d ⊕ (Fin (d 0) ⊕ Fin (d (Fin.last 2))) ≃ SingleSampleParamIdx d :=
    (Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _)
  let Idx₀ := WeightIdx d ⊕ (Fin (d 0) ⊕ Fin (d (Fin.last 2)))
  let X₀ : Matrix (Fin (d 0)) (Fin 1) (MvPolynomial Idx₀ ℂ) :=
    Matrix.replicateCol (Fin 1) fun j ↦ MvPolynomial.X (Sum.inr (Sum.inl j))
  let Y₀ : Matrix (Fin (d (Fin.last 2))) (Fin 1) (MvPolynomial Idx₀ ℂ) :=
    Matrix.replicateCol (Fin 1) fun k ↦ MvPolynomial.X (Sum.inr (Sum.inr k))
  let W₀ : WeightTuple (MvPolynomial Idx₀ ℂ) 1 d := fun i j k ↦ MvPolynomial.X (Sum.inl ⟨i, j, k⟩)
  let P₀ : WeightIdx d → MvPolynomial Idx₀ ℂ := fun e ↦ gradLoss X₀ Y₀ 0 W₀ e.1 e.2.1 e.2.2
  let φ : (SingleSampleParamIdx d → ℂ) → MvPolynomial Idx₀ ℂ →ₐ[ℂ] MvPolynomial (WeightIdx d) ℂ :=
    fun θ ↦ MvPolynomial.aeval fun
      | Sum.inl e₁ => MvPolynomial.X e₁
      | Sum.inr (Sum.inl j) => MvPolynomial.C (paramX θ j)
      | Sum.inr (Sum.inr k) => MvPolynomial.C (paramY θ k)
  have hbase : ∀ (θ : SingleSampleParamIdx d → ℂ) (e : WeightIdx d),
      φ θ (P₀ e) = gradLossBasePoly (Matrix.replicateCol (Fin 1) (paramX θ))
        (Matrix.replicateCol (Fin 1) (paramY θ)) e := fun θ e ↦ by
    rw [gradLossBasePoly_def]; dsimp only [P₀]
    have hmap := congr_fun (congr_fun (map_gradLoss (φ θ).toRingHom X₀ Y₀ 0 W₀ e.1) e.2.1) e.2.2
    simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmap
    rw [hmap,
      (by refine Matrix.ext fun i j ↦ ?_; simp [X₀, φ] :
        X₀.map (φ θ) = (Matrix.replicateCol (Fin 1) (paramX θ)).map MvPolynomial.C),
      (by refine Matrix.ext fun i j ↦ ?_; simp [Y₀, φ] :
        Y₀.map (φ θ) = (Matrix.replicateCol (Fin 1) (paramY θ)).map MvPolynomial.C),
      (by funext k; refine Matrix.ext fun i j ↦ ?_; simp :
        (fun k ↦ (0 : WeightTuple (MvPolynomial Idx₀ ℂ) 1 d) k |>.map (φ θ)) = 0),
      (by funext k; refine Matrix.ext fun i j ↦ ?_
          change (φ θ) (W₀ k i j) = weightVar ℂ d k i j
          dsimp only [W₀, φ]; rw [MvPolynomial.aeval_X, weightVar_apply] :
        (fun k ↦ (W₀ k).map (φ θ)) = weightVar ℂ d)]
  have heval_φ : ∀ (w : WeightIdx d → ℂ) (θ : SingleSampleParamIdx d → ℂ) (R : MvPolynomial Idx₀ ℂ),
      MvPolynomial.eval w (φ θ R) =
        MvPolynomial.eval (Sum.elim w (fun k ↦ θ (c (Sum.inr k)))) R := fun w θ R ↦ by
    induction R using MvPolynomial.induction_on with
    | C a => dsimp only [φ]; simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p v hp =>
      have hv : MvPolynomial.eval w (φ θ (MvPolynomial.X v)) =
          MvPolynomial.eval (Sum.elim w (fun k ↦ θ (c (Sum.inr k)))) (MvPolynomial.X v) := by
        dsimp only [φ]; rcases v with e₁ | j | k <;> simp [c, paramX, paramY]
      rw [map_mul, map_mul, hp, hv, ← map_mul]
  have hpderiv_comm : ∀ (θ : SingleSampleParamIdx d → ℂ) (e' : WeightIdx d)
      (R : MvPolynomial Idx₀ ℂ),
      MvPolynomial.pderiv e' (φ θ R) = φ θ (MvPolynomial.pderiv (Sum.inl e') R) := fun θ e' R ↦ by
    induction R using MvPolynomial.induction_on with
    | C a => dsimp only [φ]; simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p v hp =>
      have hv : φ θ (MvPolynomial.X v) = match v with
        | Sum.inl e₁ => MvPolynomial.X e₁ | Sum.inr (Sum.inl j) => MvPolynomial.C (paramX θ j)
        | Sum.inr (Sum.inr k) => MvPolynomial.C (paramY θ k) := by dsimp only [φ]; simp
      rw [map_mul, MvPolynomial.pderiv_mul, hv, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        Pi.single_apply, map_add, map_mul, map_mul, hv, hp]
      rcases v with e₁ | j | k
      · by_cases h1 : e₁ = e' <;> [subst h1; skip] <;> simp [*]
      · simp
      · simp
  obtain ⟨Q, hQ_ne, hQ⟩ := exists_poly_ne_zero_nondeg_diagParam c P₀
  refine ⟨Q, hQ_ne, fun θ hQθ w hw_ne hw_crit ↦ ?_⟩
  have h1 : ∀ e, MvPolynomial.eval (Sum.elim w (fun k ↦ θ (c (Sum.inr k)))) (P₀ e) +
      θ (c (Sum.inl e)) * w e = 0 := fun e ↦ by
    rw [← heval_φ, hbase]; have he := hw_crit e
    rwa [gradLossPoly_def, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at he
  convert hQ θ hQθ w hw_ne h1 using 2; ext e e'
  have hpderiv_e : MvPolynomial.eval (Sum.elim w (fun k ↦ θ (c (Sum.inr k))))
      (MvPolynomial.pderiv (Sum.inl e') (P₀ e)) = MvPolynomial.eval w (MvPolynomial.pderiv e'
        (gradLossBasePoly (Matrix.replicateCol (Fin 1) (paramX θ))
          (Matrix.replicateCol (Fin 1) (paramY θ)) e)) := by
    rw [← hbase, hpderiv_comm, heval_φ]
  simp only [TauCeti.jacobiMatrixAt_apply, gradLossPoly_def, map_add, MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_X, Pi.single_apply, Matrix.of_apply, hpderiv_e]
  by_cases hee : e = e'
  · subst hee; simp [c, paramLambda]
  · simp [hee]

private lemma dual_isUnit_of_fst_ne_zero {z : TrivSqZeroExt ℂ ℂ} (hz : z.fst ≠ 0) : IsUnit z := by
  let invZ : TrivSqZeroExt ℂ ℂ :=
    TrivSqZeroExt.inl z.fst⁻¹ + TrivSqZeroExt.inr (-z.fst⁻¹ * z.fst⁻¹ * z.snd)
  refine ⟨⟨z, invZ, ?_, ?_⟩, rfl⟩
  · refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_mul, invZ, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_one]
      exact mul_inv_cancel₀ hz
    · simp only [TrivSqZeroExt.snd_mul, invZ, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, TrivSqZeroExt.snd_one]
      field_simp [hz]; ring
  · refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_mul, invZ, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_one]
      exact inv_mul_cancel₀ hz
    · simp only [TrivSqZeroExt.snd_mul, invZ, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, TrivSqZeroExt.snd_one]
      field_simp [hz]; ring

private lemma jacobiMatrixAt_reducedPoly_det_ne_zero
    {d : Fin 3 → ℕ} (hd0 : 0 < d 0)
    {x : Fin (d 0) → ℂ} {y : Fin (d (Fin.last 2)) → ℂ} {Λ : WeightTuple ℂ 1 d}
    (hx : ∀ j, x j ≠ 0) (hy : ∀ k, y k ≠ 0)
    (hΛ0 : ∀ i j, Λ 0 i j ≠ 0) (hΛ1 : ∀ k i, Λ 1 k i ≠ 0)
    (hC : ∀ i, rowScaleFactor x Λ hd0 i ≠ 0)
    (hnondeg : ∀ w : WeightIdx d → ℂ, (∀ e, w e ≠ 0) →
      (∀ e, MvPolynomial.eval w (gradLossPoly (Matrix.replicateCol (Fin 1) x)
        (Matrix.replicateCol (Fin 1) y) Λ e) = 0) →
      (TauCeti.jacobiMatrixAt (gradLossPoly (Matrix.replicateCol (Fin 1) x)
        (Matrix.replicateCol (Fin 1) y) Λ) w).det ≠ 0)
    {w : WeightIdx d → ℂ}
    (hw : w ∈ torusCriticalLayer0Set (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateCol (Fin 1) y) Λ) :
    (TauCeti.jacobiMatrixAt (reducedPoly x y Λ hd0)
      (fun i ↦ w ⟨0, i, ⟨0, hd0⟩⟩)).det ≠ 0 := by
  let X₁ := Matrix.replicateCol (Fin 1) x; let Y₁ := Matrix.replicateCol (Fin 1) y
  let j₀ : Fin (d 0) := ⟨0, hd0⟩; let W : WeightTuple ℂ 1 d := weightEquiv.symm w
  have hW_crit : gradLoss X₁ Y₁ Λ W = 0 := by
    ext i j k; have he := hw.1 ⟨i, j, k⟩; rwa [eval_gradLossPoly] at he
  let a₀ : Fin (d 1) → ℂ := fun i ↦ w ⟨0, i, j₀⟩
  have ha₀_ne : ∀ i, a₀ i ≠ 0 := fun i ↦ hw.2 i j₀
  have hw_all_ne : ∀ e : WeightIdx d, w e ≠ 0 := by
    rintro ⟨l, r, c⟩; fin_cases l
    · exact hw.2 r c
    · change W 1 r c ≠ 0
      rw [layer1_eq_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW_crit r c]
      exact div_ne_zero (mul_ne_zero (hy r) (mul_ne_zero (hC c) (ha₀_ne c)))
        (mul_ne_zero (hΛ1 r c)
          (one_add_reducedDenomSum_ne_zero_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW_crit r))
  have hfull_det : (TauCeti.jacobiMatrixAt (gradLossPoly X₁ Y₁ Λ) w).det ≠ 0 :=
    hnondeg w hw_all_ne hw.1
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]; rintro ⟨v, hv0, hv_ker⟩; apply hv0
  let D := TrivSqZeroExt ℂ ℂ; let inlC : ℂ →+* D := TrivSqZeroExt.inlHom ℂ ℂ
  let atilde : Fin (d 1) → D := fun i ↦ TrivSqZeroExt.inl (a₀ i) + TrivSqZeroExt.inr (v i)
  have hfst_comp : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (MvPolynomial.aeval atilde) =
      MvPolynomial.eval a₀ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      simp only [AlgHom.coe_toRingHom, MvPolynomial.eval_X]
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, TrivSqZeroExt.fstHom_apply]
      dsimp only [atilde]
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  have hfst_eval : ∀ P : MvPolynomial (Fin (d 1)) ℂ,
      (MvPolynomial.aeval atilde P).fst = MvPolynomial.eval a₀ P := fun P ↦
    RingHom.congr_fun hfst_comp P
  have hatilde_red : ∀ i : Fin (d 1), MvPolynomial.aeval atilde (reducedPoly x y Λ hd0 i) = 0 := by
    intro i; ext
    · rw [hfst_eval]
      exact eval_reducedPoly_eq_zero_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW_crit (ha₀_ne i)
    · rw [← TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval]; exact congr_fun hv_ker i
  let Ttilde : Fin (d (Fin.last 2)) → D := fun k ↦
    MvPolynomial.aeval atilde (reducedDenomPoly x Λ hd0 k)
  have h1pT_unit : ∀ k : Fin (d (Fin.last 2)), IsUnit (1 + Ttilde k) := fun k ↦ by
    refine dual_isUnit_of_fst_ne_zero ?_
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, hfst_eval, eval_reducedDenomPoly]
    exact one_add_reducedDenomSum_ne_zero_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW_crit k
  let inv1pT : Fin (d (Fin.last 2)) → D := fun k ↦ ↑(h1pT_unit k).unit⁻¹
  have hinv1pT_mul : ∀ k, (1 + Ttilde k) * inv1pT k = 1 := fun k ↦ (h1pT_unit k).mul_val_inv
  let Stilde : Fin (d 1) → D := fun i ↦ inlC (rowScaleFactor x Λ hd0 i) * atilde i
  let Wtilde : WeightTuple D 1 d := fun l ↦ match l with
    | 0 => Matrix.of fun i j ↦ inlC ((x j / Λ 0 i j) * (Λ 0 i j₀ / x j₀)) * atilde i
    | 1 => Matrix.of fun k i ↦ inlC (y k / Λ 1 k i) * Stilde i * inv1pT k
  have hStilde_act : ∀ i : Fin (d 1),
      hiddenActivation (fun j ↦ inlC (x j)) (Wtilde 0) i = Stilde i := fun i ↦ by
    dsimp only [Stilde]
    rw [hiddenActivation_def, rowScaleFactor_def, Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Wtilde, Matrix.of_apply]; rw [mul_right_comm, ← map_mul]; congr 2; ring
  have hTtilde_Stilde : ∀ k : Fin (d (Fin.last 2)),
      Ttilde k = ∑ i : Fin (d 1), inlC (1 / Λ 1 k i) * Stilde i ^ 2 := fun k ↦ by
    simp only [Ttilde, reducedDenomPoly_def, map_sum, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Stilde]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change inlC (rowScaleFactor x Λ hd0 i ^ 2 / Λ 1 k i) * atilde i ^ 2 =
      inlC (1 / Λ 1 k i) * (inlC (rowScaleFactor x Λ hd0 i) * atilde i) ^ 2
    rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]; congr 2; ring
  have hRtilde : ∀ k : Fin (d (Fin.last 2)),
      outputResidual (fun j ↦ inlC (x j)) (fun r ↦ inlC (y r)) (Wtilde 0) (Wtilde 1) k =
        -inlC (y k) * inv1pT k := fun k ↦ by
    rw [outputResidual_def]; simp_rw [hStilde_act]
    have hsum : (∑ i : Fin (d 1), Wtilde 1 k i * Stilde i) = inlC (y k) * inv1pT k * Ttilde k := by
      rw [hTtilde_Stilde, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Wtilde, Matrix.of_apply]
      have hdiv : inlC (y k / Λ 1 k i) = inlC (y k) * inlC (1 / Λ 1 k i) := by
        rw [← map_mul]; congr 1; ring
      rw [hdiv]; ring
    rw [hsum]
    calc inlC (y k) * inv1pT k * Ttilde k - inlC (y k)
        = inlC (y k) * (inv1pT k * Ttilde k - (1 + Ttilde k) * inv1pT k) := by
          rw [hinv1pT_mul]; ring
      _ = -inlC (y k) * inv1pT k := by ring
  have hWtilde_grad : gradLoss (Matrix.replicateCol (Fin 1) fun j ↦ inlC (x j))
      (Matrix.replicateCol (Fin 1) fun r ↦ inlC (y r)) (fun l ↦ (Λ l).map inlC) Wtilde = 0 := by
    refine funext fun l ↦ Matrix.ext fun r c ↦ ?_; simp only [Pi.zero_apply, Matrix.zero_apply]
    match l with
    | 0 =>
      rw [gradLoss_H_one_m_one_layer0]; simp_rw [hRtilde]
      let Csum := ∑ j : Fin (d 0), x j ^ 2 / Λ 0 r j
      let β := x c * (Λ 0 r j₀ / x j₀)
      have hterm : ∀ k : Fin (d (Fin.last 2)),
          Wtilde 1 k r * (-inlC (y k) * inv1pT k) * inlC (x c) =
            -(inlC β * atilde r) * (inlC Csum * (inlC (y k ^ 2 / Λ 1 k r) * inv1pT k ^ 2)) :=
        fun k ↦ by
          simp only [Wtilde, Matrix.of_apply, Stilde, rowScaleFactor_def]
          have hsc : inlC (y k / Λ 1 k r) *
              (inlC (Csum * (Λ 0 r j₀ / x j₀)) * (-inlC (y k) * inlC (x c))) =
              -inlC β * (inlC Csum * inlC (y k ^ 2 / Λ 1 k r)) := by
            simp only [← map_neg, ← map_mul]; congr 1; dsimp only [β]
            field_simp [hx j₀, hΛ1 k r]
          calc _ = (inlC (y k / Λ 1 k r) * (inlC (Csum * (Λ 0 r j₀ / x j₀)) *
                (-inlC (y k) * inlC (x c)))) * (atilde r * inv1pT k ^ 2) := by ring
            _ = _ := by rw [hsc]; ring
      rw [Finset.sum_mul]; simp_rw [hterm]
      have hreg : (Λ 0).map inlC r c * Wtilde 0 r c = inlC β * atilde r := by
        simp only [Wtilde, Matrix.map_apply, Matrix.of_apply]; rw [← mul_assoc, ← map_mul]
        congr 2; dsimp only [β]; field_simp [hx j₀, hΛ0 r c]
      rw [hreg]
      have hfactor : (∑ k : Fin (d (Fin.last 2)), -(inlC β * atilde r) *
            (inlC Csum * (inlC (y k ^ 2 / Λ 1 k r) * inv1pT k ^ 2))) +
          inlC β * atilde r = inlC β * atilde r * (1 -
          inlC Csum * ∑ k : Fin (d (Fin.last 2)), inlC (y k ^ 2 / Λ 1 k r) * inv1pT k ^ 2) := by
        simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
      rw [hfactor]
      let Sprod := ∏ k : Fin (d (Fin.last 2)), (1 + Ttilde k) ^ 2
      have hprod_1pT : Sprod * (1 -
          inlC Csum * ∑ k : Fin (d (Fin.last 2)), inlC (y k ^ 2 / Λ 1 k r) * inv1pT k ^ 2) = 0 := by
        have hred := hatilde_red r
        rw [reducedPoly_def, map_sub, map_prod, map_mul, MvPolynomial.aeval_C,
          map_sum (MvPolynomial.aeval atilde)] at hred
        simp only [map_pow, map_add, map_one, map_prod, map_mul, MvPolynomial.aeval_C] at hred
        change Sprod - inlC Csum * ∑ k : Fin (d (Fin.last 2)),
          inlC (y k ^ 2 / Λ 1 k r) * ∏ s ∈ Finset.univ.erase k, (1 + Ttilde s) ^ 2 = 0 at hred
        have hmul_k : ∀ k : Fin (d (Fin.last 2)), Sprod * inv1pT k ^ 2 =
            ∏ s ∈ Finset.univ.erase k, (1 + Ttilde s) ^ 2 := fun k ↦ by
          dsimp only [Sprod]
          rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ (1 + Ttilde s) ^ 2) (Finset.mem_univ k),
            mul_comm ((1 + Ttilde k) ^ 2), mul_assoc, ← mul_pow, hinv1pT_mul, one_pow, mul_one]
        calc _ = Sprod - inlC Csum * ∑ k : Fin (d (Fin.last 2)),
                inlC (y k ^ 2 / Λ 1 k r) * ∏ s ∈ Finset.univ.erase k, (1 + Ttilde s) ^ 2 := by
              simp_rw [mul_sub, mul_one, Finset.mul_sum]; congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← hmul_k k]; ring
          _ = 0 := hred
      have hSprod_unit : IsUnit Sprod :=
        Finset.prod_induction _ (fun z ↦ IsUnit z) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
          fun k _ ↦ (h1pT_unit k).pow 2
      rw [hSprod_unit.mul_right_eq_zero.mp hprod_1pT, mul_zero]
    | 1 =>
      rw [gradLoss_H_one_m_one_layer1, hRtilde, hStilde_act]
      simp only [Wtilde, Matrix.map_apply, Matrix.of_apply]
      have hcancel : inlC (Λ 1 r c) * inlC (y r / Λ 1 r c) = inlC (y r) := by
        rw [← map_mul, mul_div_cancel₀ _ (hΛ1 r c)]
      calc -inlC (y r) * inv1pT r * Stilde c +
              inlC (Λ 1 r c) * (inlC (y r / Λ 1 r c) * Stilde c * inv1pT r)
          = (inlC (Λ 1 r c) * inlC (y r / Λ 1 r c)) * Stilde c * inv1pT r -
              inlC (y r) * inv1pT r * Stilde c := by ring
        _ = 0 := by rw [hcancel]; ring
  let δw : WeightIdx d → ℂ := fun e ↦ (weightEquiv Wtilde e).snd
  have hwtilde_decomp : ∀ e : WeightIdx d,
      weightEquiv Wtilde e = TrivSqZeroExt.inl (w e) + TrivSqZeroExt.inr (δw e) := fun e ↦ by
    refine TrivSqZeroExt.ext ?_
      (by rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add])
    rcases e with ⟨l, r, c⟩
    rw [weightEquiv_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      add_zero]
    match l with
    | 0 =>
      have hW0 : Wtilde 0 r c = inlC ((x c / Λ 0 r c) * (Λ 0 r j₀ / x j₀)) * atilde r := rfl
      rw [hW0]; dsimp only [inlC, atilde]
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      simpa [W, a₀, j₀] using (row_ratio_of_gradLoss_eq_zero hd0 hx hΛ0 hW_crit r c).symm
    | 1 =>
      have hW1 : Wtilde 1 r c = inlC (y r / Λ 1 r c) *
          (inlC (rowScaleFactor x Λ hd0 c) * atilde c) * (↑(h1pT_unit r).unit⁻¹ : D) := rfl
      have hatilde_fst : (atilde c).fst = a₀ c := by
        dsimp only [atilde]
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      rw [hW1, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, hatilde_fst]
      change (y r / Λ 1 r c) * (rowScaleFactor x Λ hd0 c * a₀ c) *
        (↑(h1pT_unit r).unit⁻¹ : D).fst = w ⟨1, r, c⟩
      have hinv_fst : (↑(h1pT_unit r).unit⁻¹ : D).fst = (1 + reducedDenomSum x Λ hd0 a₀ r)⁻¹ := by
        have hmul1 : ((1 + Ttilde r) * ↑(h1pT_unit r).unit⁻¹).fst = (1 : D).fst :=
          congrArg TrivSqZeroExt.fst (h1pT_unit r).mul_val_inv
        have hfst1 : (1 + Ttilde r).fst = 1 + reducedDenomSum x Λ hd0 a₀ r := by
          dsimp only [Ttilde]
          rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, hfst_eval, eval_reducedDenomPoly]
        rw [TrivSqZeroExt.fst_mul, hfst1, TrivSqZeroExt.fst_one] at hmul1
        exact (inv_eq_of_mul_eq_one_right hmul1).symm
      rw [hinv_fst, (by simpa [W, a₀, j₀] using
        layer1_eq_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW_crit r c :
        w ⟨1, r, c⟩ = y r * (rowScaleFactor x Λ hd0 c * a₀ c) /
          (Λ 1 r c * (1 + reducedDenomSum x Λ hd0 a₀ r)))]
      symm; rw [div_eq_mul_inv, mul_inv]; ring
  have hδw_ker : (TauCeti.jacobiMatrixAt (gradLossPoly X₁ Y₁ Λ) w).mulVec δw = 0 := by
    ext e; rw [Pi.zero_apply, TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval,
      ← funext fun e' ↦ hwtilde_decomp e']
    have heval_D : MvPolynomial.aeval (weightEquiv Wtilde) (gradLossPoly X₁ Y₁ Λ e) =
        gradLoss (Matrix.replicateCol (Fin 1) fun j ↦ inlC (x j))
          (Matrix.replicateCol (Fin 1) fun r ↦ inlC (y r))
          (fun l ↦ (Λ l).map inlC) Wtilde e.1 e.2.1 e.2.2 := by
      rw [gradLossPoly_def, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        gradLossBasePoly_def]
      let ev : MvPolynomial (WeightIdx d) ℂ →+* TrivSqZeroExt ℂ ℂ :=
        (MvPolynomial.aeval (weightEquiv Wtilde)).toRingHom
      have hmap := congr_fun (congr_fun (map_gradLoss ev
        (X₁.map (MvPolynomial.C (σ := WeightIdx d)))
        (Y₁.map (MvPolynomial.C (σ := WeightIdx d))) 0 (weightVar ℂ d) e.1) e.2.1) e.2.2
      simp only [Matrix.map_apply] at hmap
      change MvPolynomial.aeval (weightEquiv Wtilde)
        (gradLoss (X₁.map (MvPolynomial.C (σ := WeightIdx d)))
          (Y₁.map (MvPolynomial.C (σ := WeightIdx d))) 0 (weightVar ℂ d) e.1 e.2.1 e.2.2) =
        gradLoss ((X₁.map (MvPolynomial.C (σ := WeightIdx d))).map ev)
          ((Y₁.map (MvPolynomial.C (σ := WeightIdx d))).map ev)
          (fun k ↦ ((0 : WeightTuple (MvPolynomial (WeightIdx d) ℂ) 1 d) k).map ev)
          (fun k ↦ (weightVar ℂ d k).map ev) e.1 e.2.1 e.2.2 at hmap
      rw [hmap,
        (by refine Matrix.ext fun i j ↦ ?_; simp [X₁, ev, inlC]; rfl :
          (X₁.map (MvPolynomial.C (σ := WeightIdx d))).map ev =
            Matrix.replicateCol (Fin 1) fun j ↦ inlC (x j)),
        (by refine Matrix.ext fun i j ↦ ?_; simp [Y₁, ev, inlC]; rfl :
          (Y₁.map (MvPolynomial.C (σ := WeightIdx d))).map ev =
            Matrix.replicateCol (Fin 1) fun r ↦ inlC (y r)),
        (by funext l; refine Matrix.ext fun i j ↦ ?_; simp :
          (fun l ↦ ((0 : WeightTuple (MvPolynomial (WeightIdx d) ℂ) 1 d) l).map ev) = 0),
        (by funext l; refine Matrix.ext fun i j ↦ ?_; simp [ev, weightVar_apply] :
          (fun l ↦ (weightVar ℂ d l).map ev) = Wtilde),
        gradLoss_def, gradLoss_def]
      simp only [Matrix.add_apply, Pi.zero_apply, Matrix.zero_hadamard, Matrix.zero_apply,
        add_zero, Matrix.hadamard_apply, Matrix.map_apply, weightEquiv_apply]; rfl
    rw [heval_D, hWtilde_grad]; rfl
  have hδw0 : δw = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hfull_det))) (by simpa using hδw_ker)
  ext i; rw [Pi.zero_apply]
  have hWi : Wtilde 0 i j₀ = atilde i := by
    simp only [Wtilde, Matrix.of_apply, inlC]
    have h1 : (x j₀ / Λ 0 i j₀) * (Λ 0 i j₀ / x j₀) = 1 := by field_simp [hx j₀, hΛ0 i j₀]
    rw [h1, map_one, one_mul]
  have hδ0 : δw ⟨0, i, j₀⟩ = 0 := congr_fun hδw0 ⟨0, i, j₀⟩
  dsimp only [δw] at hδ0; rw [weightEquiv_apply, hWi] at hδ0; dsimp only [atilde] at hδ0
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at hδ0
  exact hδ0

private lemma hasStrictFDerivAt_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → E} {L₀ : E →L[ℂ] E} (hg : HasStrictFDerivAt g L₀ 0) :
    ∃ ρ > 0, ∀ y₁ ∈ Metric.ball (0 : E) ρ, ∀ y₂ ∈ Metric.ball (0 : E) ρ,
      ‖g y₁ - g y₂‖ ≤ (1 + ‖L₀‖) * ‖y₁ - y₂‖ := by
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hg.isLittleO.def zero_lt_one)
  refine ⟨ρ, hρ, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hp : (y₁, y₂) ∈ Metric.ball ((0 : E), (0 : E)) ρ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hy₁, Metric.mem_ball.mp hy₂⟩
  have h1 : ‖g y₁ - g y₂ - L₀ (y₁ - y₂)‖ ≤ ‖y₁ - y₂‖ := by
    have hb := hball (y₁, y₂) hp; rwa [one_mul] at hb
  calc ‖g y₁ - g y₂‖
      = ‖(g y₁ - g y₂ - L₀ (y₁ - y₂)) + L₀ (y₁ - y₂)‖ := by rw [sub_add_cancel]
    _ ≤ ‖g y₁ - g y₂ - L₀ (y₁ - y₂)‖ + ‖L₀ (y₁ - y₂)‖ := norm_add_le _ _
    _ ≤ ‖y₁ - y₂‖ + ‖L₀‖ * ‖y₁ - y₂‖ := add_le_add h1 (L₀.le_opNorm _)
    _ = (1 + ‖L₀‖) * ‖y₁ - y₂‖ := by ring

private lemma exists_perturbed_root_in_closedBall {M : ℕ}
    (f : (Fin M → ℂ) → (Fin M → ℂ)) (a : Fin M → ℂ) (f' : (Fin M → ℂ) ≃L[ℂ] (Fin M → ℂ))
    (hf : HasStrictFDerivAt f (f' : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) a)
    (hfa : f a = 0) (ha_ne : ∀ i, a i ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, r' ≤ r ∧ (∀ b ∈ Metric.closedBall a r', ∀ i, b i ≠ 0) ∧
      ∃ δ > 0, ∀ μ : Fin M → ℂ, ‖μ‖ < δ →
        ∃ b ∈ Metric.closedBall a r', ∀ i, f b i + μ i * b i = 0 := by
  open scoped NNReal in
  let g := hf.localInverse f f' a
  have hg0 : g 0 = a := by simpa [hfa] using hf.localInverse_apply_image
  have hg_strict : HasStrictFDerivAt g (f'.symm : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) 0 := by
    simpa [hfa] using hf.to_localInverse
  obtain ⟨ρ₁, hρ₁, hright⟩ :=
    Metric.eventually_nhds_iff_ball.mp (by simpa [hfa] using hf.eventually_right_inverse)
  obtain ⟨ρ₂, hρ₂, hlip_g⟩ := hasStrictFDerivAt_lipschitz hg_strict
  let L : ℝ := 1 + ‖(f'.symm : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ))‖
  have hL_pos : 0 < L := by positivity
  let ρ : ℝ := min ρ₁ ρ₂; have hρ_pos : 0 < ρ := lt_min hρ₁ hρ₂
  have h_r' : ∃ r' > 0, r' ≤ r ∧ ∀ b ∈ Metric.closedBall a r', ∀ i, b i ≠ 0 := by
    by_cases hM : M = 0
    · subst hM; exact ⟨r, hr, le_rfl, fun _ _ i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
      let m₀ : ℝ := Finset.univ.inf' hne fun i ↦ ‖a i‖
      have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ norm_pos_iff.mpr (ha_ne i)
      refine ⟨min r (m₀ / 2), lt_min hr (half_pos hm₀), min_le_left _ _, fun b hb i hbi0 ↦ ?_⟩
      have hb' : ‖b - a‖ ≤ min r (m₀ / 2) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
      have hdist_i : ‖b i - a i‖ ≤ m₀ / 2 :=
        (norm_le_pi_norm (b - a) i).trans (hb'.trans (min_le_right _ _))
      have hm₀_le : m₀ ≤ ‖a i‖ := Finset.inf'_le _ (Finset.mem_univ i)
      rw [hbi0, zero_sub, norm_neg] at hdist_i; linarith
  obtain ⟨r', hr', hr'_le, hb_ne⟩ := h_r'
  let B : ℝ := ‖a‖ + r'; have hB_pos : 0 < B := by positivity
  let δ : ℝ := min (ρ / (2 * B)) (min (1 / (2 * L)) (r' / (2 * L * B)))
  have hδ_pos : 0 < δ := lt_min (div_pos hρ_pos (by positivity))
    (lt_min (div_pos zero_lt_one (by positivity)) (div_pos hr' (by positivity)))
  refine ⟨r', hr', hr'_le, hb_ne, δ, hδ_pos, fun μ hμ ↦ ?_⟩
  let T : (Fin M → ℂ) → (Fin M → ℂ) := fun b ↦ g fun i ↦ -(μ i * b i)
  have hdiff_norm : ∀ u v : Fin M → ℂ,
      ‖(fun i ↦ -(μ i * u i)) - (fun i ↦ -(μ i * v i))‖ ≤ ‖μ‖ * ‖u - v‖ := fun u v ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      have hi : ((fun j ↦ -(μ j * u j)) - (fun j ↦ -(μ j * v j))) i = -(μ i * (u - v) i) := by
        simp only [Pi.sub_apply]; ring
      rw [hi, norm_neg, norm_mul]
      exact mul_le_mul (norm_le_pi_norm μ i) (norm_le_pi_norm (u - v) i)
        (norm_nonneg _) (norm_nonneg _)
  have hmul_norm : ∀ u : Fin M → ℂ, ‖fun i ↦ -(μ i * u i)‖ ≤ ‖μ‖ * ‖u‖ := fun u ↦ by
    have hsub : (fun i ↦ -(μ i * u i)) - (fun i ↦ -(μ i * (0 : Fin M → ℂ) i)) =
        fun i ↦ -(μ i * u i) := funext fun i ↦ by simp
    have h1 := hdiff_norm u 0; rwa [hsub, sub_zero] at h1
  have hnorm_B : ∀ b ∈ Metric.closedBall a r', ‖b‖ ≤ B := fun b hb ↦ by
    have hba : ‖b - a‖ ≤ r' := dist_eq_norm b a ▸ Metric.mem_closedBall.mp hb
    linarith [norm_add_le (b - a) a, show ‖(b - a) + a‖ = ‖b‖ by ring_nf]
  have hball_ρ : ∀ b ∈ Metric.closedBall a r', (fun i ↦ -(μ i * b i)) ∈ Metric.ball 0 ρ :=
    fun b hb ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖fun i ↦ -(μ i * b i)‖ ≤ ρ / 2 :=
        (hmul_norm b).trans ((mul_le_mul hμ.le (hnorm_B b hb) (norm_nonneg _) hδ_pos.le).trans
          ((mul_le_mul_of_nonneg_right (min_le_left _ _) hB_pos.le).trans_eq
            (by field_simp [hB_pos.ne'])))
      linarith
  have hmaps : Set.MapsTo T (Metric.closedBall a r') (Metric.closedBall a r') := fun b hb ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, ← hg0]
    have h1 : ‖(fun i ↦ -(μ i * b i)) - 0‖ ≤ (r' / (2 * L * B)) * B := by
      rw [sub_zero]; exact (hmul_norm b).trans ((mul_le_mul hμ.le (hnorm_B b hb) (norm_nonneg _)
        hδ_pos.le).trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        hB_pos.le))
    exact (hlip_g _ (Metric.ball_subset_ball (min_le_right _ _) (hball_ρ b hb)) _
      (Metric.mem_ball_self hρ₂)).trans ((mul_le_mul_of_nonneg_left h1 hL_pos.le).trans
      ((by field_simp [hL_pos.ne', hB_pos.ne'] : L * ((r' / (2 * L * B)) * B) = r' / 2) ▸
        half_le_self hr'.le))
  have hcontract : ContractingWith (1 / 2 : NNReal)
      (hmaps.restrict T (Metric.closedBall a r') (Metric.closedBall a r')) := by
    refine ⟨(by norm_num : (1 / 2 : NNReal) < 1), fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦ ?_⟩
    have hhalf : ((1 / 2 : NNReal) : ENNReal) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        one_div]; simp
    rw [edist_dist, edist_dist, hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    change dist (T b₁) (T b₂) ≤ (1 / 2 : ℝ) * dist b₁ b₂; rw [dist_eq_norm, dist_eq_norm]
    have h1 : ‖(fun i ↦ -(μ i * b₁ i)) - (fun i ↦ -(μ i * b₂ i))‖ ≤ (1 / (2 * L)) * ‖b₁ - b₂‖ :=
      (hdiff_norm b₁ b₂).trans ((mul_le_mul_of_nonneg_right hμ.le (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (norm_nonneg _)))
    exact (hlip_g _ (Metric.ball_subset_ball (min_le_right _ _) (hball_ρ b₁ hb₁)) _
      (Metric.ball_subset_ball (min_le_right _ _) (hball_ρ b₂ hb₂))).trans
      ((mul_le_mul_of_nonneg_left h1 hL_pos.le).trans_eq (by field_simp [hL_pos.ne']))
  obtain ⟨b, hb_mem, hb_fix, _, _⟩ :=
    hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
      (Metric.mem_closedBall_self hr'.le) (edist_ne_top a (T a))
  refine ⟨b, hb_mem, fun i ↦ ?_⟩
  have hfb : f b = fun j ↦ -(μ j * b j) := by
    conv_lhs => rw [← hb_fix]
    exact hright _ (Metric.ball_subset_ball (min_le_left _ _) (hball_ρ b hb_mem))
  rw [congr_fun hfb i]; ring

private lemma exists_pairwiseDisjoint_perturbed_roots {M : ℕ}
    (f : (Fin M → ℂ) → (Fin M → ℂ)) (S₀ : Finset (Fin M → ℂ))
    (hS₀_zero : ∀ a ∈ S₀, f a = 0) (hS₀_ne : ∀ a ∈ S₀, ∀ i, a i ≠ 0)
    (hS₀_fderiv : ∀ a ∈ S₀, ∃ f' : (Fin M → ℂ) ≃L[ℂ] (Fin M → ℂ),
      HasStrictFDerivAt f (f' : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) a) :
    ∃ δ > 0, ∀ μ : Fin M → ℂ, ‖μ‖ < δ →
      S₀.card ≤ {b : Fin M → ℂ | (∀ i, b i ≠ 0) ∧ ∀ i, f b i + μ i * b i = 0}.ncard ∨
        ¬ {b : Fin M → ℂ | (∀ i, b i ≠ 0) ∧ ∀ i, f b i + μ i * b i = 0}.Finite := by
  by_cases hS₀_empty : S₀ = ∅
  · subst hS₀_empty; exact ⟨1, zero_lt_one, fun _ _ ↦ Or.inl (by simp)⟩
  have hne : S₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS₀_empty
  have hrad : ∀ a ∈ S₀, ∃ r > 0, ∀ a' ∈ S₀, a' ≠ a →
      Disjoint (Metric.closedBall a r) (Metric.closedBall a' r) := by
    intro a ha; let S' := S₀.erase a
    by_cases hS' : S' = ∅
    · refine ⟨1, zero_lt_one, fun a' ha' hne' ↦ ?_⟩
      have hmem : a' ∈ S' := Finset.mem_erase.mpr ⟨hne', ha'⟩
      rw [hS'] at hmem; exact absurd hmem (Finset.notMem_empty _)
    · have hS'_ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'
      let dmin : ℝ := S'.inf' hS'_ne fun a' ↦ dist a a'
      have hdmin : 0 < dmin := (Finset.lt_inf'_iff hS'_ne).mpr fun a' ha' ↦
        dist_pos.mpr (Finset.ne_of_mem_erase ha').symm
      refine ⟨dmin / 3, by positivity, fun a' ha' hne' ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
      have hle : dmin ≤ dist a a' := Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne', ha'⟩)
      have hz1' : dist a z ≤ dmin / 3 := by simpa [dist_comm] using Metric.mem_closedBall.mp hz1
      have hz2' : dist z a' ≤ dmin / 3 := Metric.mem_closedBall.mp hz2
      linarith [dist_triangle a z a']
  choose r_sep hr_sep_pos hr_sep_disj using hrad
  let r_unif : ℝ := S₀.attach.inf' hne.attach fun a ↦ r_sep a.1 a.2
  have hr_unif_pos : 0 < r_unif := (Finset.lt_inf'_iff hne.attach).mpr fun a _ ↦ hr_sep_pos a.1 a.2
  choose r' hr'_pos hr'_le hb_ne δ_a hδ_a_pos hδ_a_sol using fun a (ha : a ∈ S₀) ↦
    let ⟨f', hf'⟩ := hS₀_fderiv a ha
    exists_perturbed_root_in_closedBall f a f' hf' (hS₀_zero a ha) (hS₀_ne a ha) hr_unif_pos
  let δ : ℝ := S₀.attach.inf' hne.attach fun a ↦ δ_a a.1 a.2
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne.attach).mpr fun a _ ↦ hδ_a_pos a.1 a.2
  refine ⟨δ, hδ, fun μ hμ ↦ ?_⟩
  let Zμ : Set (Fin M → ℂ) := {b | (∀ i, b i ≠ 0) ∧ ∀ i, f b i + μ i * b i = 0}
  by_cases hZμ_fin : Zμ.Finite
  · left
    choose b hb_ball hb_eq using fun a : S₀ ↦
      hδ_a_sol a.1 a.2 μ (hμ.trans_le (Finset.inf'_le _ (Finset.mem_attach _ a)))
    let φ : S₀ → Zμ := fun a ↦ ⟨b a, ⟨hb_ne a.1 a.2 (b a) (hb_ball a), hb_eq a⟩⟩
    have hφ_inj : Function.Injective φ := fun a₁ a₂ heq ↦ by
      by_contra hne_a
      have ha_ne : a₁.1 ≠ a₂.1 := fun h ↦ hne_a (Subtype.ext h)
      have hdisj := Set.disjoint_left.mp (hr_sep_disj a₁.1 a₁.2 a₂.1 a₂.2 ha_ne.symm)
      have hrunif_le₁ : r_unif ≤ r_sep a₁.1 a₁.2 := Finset.inf'_le _ (Finset.mem_attach _ a₁)
      have heq' : b a₁ = b a₂ := congrArg Subtype.val heq
      have hmem₂ : b a₁ ∈ Metric.closedBall a₂.1 (r_sep a₁.1 a₁.2) := by
        rw [heq']
        exact Metric.closedBall_subset_closedBall ((hr'_le a₂.1 a₂.2).trans hrunif_le₁) (hb_ball a₂)
      exact hdisj
        (Metric.closedBall_subset_closedBall ((hr'_le a₁.1 a₁.2).trans hrunif_le₁) (hb_ball a₁))
        hmem₂
    have _ : Finite Zμ := hZμ_fin.to_subtype
    rw [← Nat.card_coe_set_eq Zμ, ← Fintype.card_coe S₀, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective φ hφ_inj
  · exact Or.inr hZμ_fin

private lemma exists_poly_ne_zero_nondeg_perturbation {M : ℕ}
    (F : Fin M → MvPolynomial (Fin M) ℂ) :
    ∃ P : MvPolynomial (Fin M) ℂ, P ≠ 0 ∧
      ∀ μ : Fin M → ℂ, MvPolynomial.eval μ P ≠ 0 →
        ∀ b : Fin M → ℂ, (∀ i, b i ≠ 0) →
          (∀ i, MvPolynomial.eval b (F i + MvPolynomial.C (μ i) * MvPolynomial.X i) = 0) →
          (TauCeti.jacobiMatrixAt
            (fun i ↦ F i + MvPolynomial.C (μ i) * MvPolynomial.X i) b).det ≠ 0 := by
  let c : Fin M ⊕ Empty ≃ Fin M := Equiv.sumEmpty (Fin M) Empty
  let P₀ : Fin M → MvPolynomial (Fin M ⊕ Empty) ℂ := fun i ↦ MvPolynomial.rename Sum.inl (F i)
  obtain ⟨P, hP_ne, hP⟩ := exists_poly_ne_zero_nondeg_diagParam c P₀
  refine ⟨P, hP_ne, fun μ hPμ b hb_ne hb_crit ↦ ?_⟩
  have helim : (Sum.elim b fun k : Empty ↦ μ (c (Sum.inr k))) ∘ Sum.inl = b := by ext; rfl
  convert hP μ hPμ b hb_ne (fun i ↦ by
    simpa [P₀, MvPolynomial.eval_rename, helim, c] using hb_crit i) using 2; ext i j
  simp only [TauCeti.jacobiMatrixAt_apply, P₀, map_add, MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_X, Pi.single_apply, Matrix.of_apply,
    pderiv_rename_of_injective Sum.inl_injective, MvPolynomial.eval_rename, helim]
  by_cases hij : i = j <;> simp [hij, c]

private lemma exists_in_ball_eval_ne_zero {M : ℕ}
    (P : MvPolynomial (Fin M) ℂ) (hP : P ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ ∈ Metric.ball (0 : Fin M → ℂ) δ, MvPolynomial.eval μ P ≠ 0 := by
  have hnot_van : P ∉ MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Fin M → ℂ)) := by
    rwa [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot]
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot_van; push Not at hnot_van
  obtain ⟨μ₀, _, hμ₀⟩ := hnot_van; rw [MvPolynomial.aeval_eq_eval] at hμ₀
  let φ : MvPolynomial (Fin M) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun i ↦ Polynomial.C (μ₀ i) * Polynomial.X
  have hq_eval : ∀ (t : ℂ) (Q : MvPolynomial (Fin M) ℂ),
      (φ Q).eval t = MvPolynomial.eval (t • μ₀) Q := fun t Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p i hp =>
      simp only [map_mul, φ, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, hp]; ring
  have hq_ne : φ P ≠ 0 := fun hq0 ↦ by
    have h1 := hq_eval 1 P; rw [hq0, Polynomial.eval_zero, one_smul] at h1; exact hμ₀ h1.symm
  let seq : ℕ → ℂ := fun m ↦ ((m + 1 : ℂ))⁻¹
  have hseq_inj : Function.Injective seq := fun m₁ m₂ heq ↦ by
    exact_mod_cast add_right_cancel (inv_injective heq : (m₁ + 1 : ℂ) = (m₂ + 1 : ℂ))
  let badN : Finset ℕ := ((φ P).roots.toFinset).preimage seq hseq_inj.injOn
  obtain ⟨N, hN⟩ := exists_nat_gt (‖μ₀‖ / δ)
  let m₀ := max N (badN.sup id + 1)
  have hm₀_not : m₀ ∉ badN := fun hm ↦ by
    have := Finset.le_sup (f := id) hm; simp only [id_eq, m₀] at this; omega
  have hqm₀_ne : (φ P).eval (seq m₀) ≠ 0 := fun h0 ↦ hm₀_not
    (Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0)))
  refine ⟨seq m₀ • μ₀, ?_, by rwa [← hq_eval]⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul]
  have hm₀_pos : (0 : ℝ) < (m₀ + 1 : ℝ) := by positivity
  have hcast : ((m₀ + 1 : ℕ) : ℂ) = (m₀ + 1 : ℂ) := by push_cast; rfl
  have hnorm_seq : ‖seq m₀‖ = (m₀ + 1 : ℝ)⁻¹ := by
    dsimp only [seq]; rw [norm_inv, ← hcast, Complex.norm_natCast]; push_cast; rfl
  rw [hnorm_seq, inv_mul_eq_div, div_lt_iff₀ hm₀_pos, mul_comm]
  exact (div_lt_iff₀ hδ).mp (by have : (N : ℝ) ≤ m₀ := Nat.cast_le.mpr (le_max_left _ _); linarith)

/-- **Theorem 1 (`thm:solutions_in_C_star`)**: for `H = 1, m = 1` with `0 < d 0`, there exists a
nonzero polynomial `Q` in `(x, y, Λ)` over `ℂ` such that whenever `eval (x, y, Λ) Q ≠ 0`, the set of
complex critical points with all `A = W_0` entries nonzero is finite and has cardinality at most
`(4 * d (Fin.last 2)) ^ d 1`. -/
theorem exists_poly_ne_zero_ncard_torusCriticalLayer0Set_le {d : Fin 3 → ℕ} (hd0 : 0 < d 0) :
    ∃ Q : MvPolynomial (SingleSampleParamIdx d) ℂ, Q ≠ 0 ∧
      ∀ (x : Fin (d 0) → ℂ) (y : Fin (d (Fin.last 2)) → ℂ) (Λ : WeightTuple ℂ 1 d),
        MvPolynomial.eval (packSingleSampleParam x y Λ) Q ≠ 0 →
        let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x
        let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) y
        (torusCriticalLayer0Set X Y Λ).Finite ∧
          (torusCriticalLayer0Set X Y Λ).ncard ≤ (4 * d (Fin.last 2)) ^ d 1 := by
  by_cases hd1 : d 1 = 0
  · refine ⟨1, one_ne_zero, fun x y Λ _ ↦ ?_⟩
    have hemp : IsEmpty (WeightIdx d) := ⟨fun ⟨l, r, c⟩ ↦ by
      fin_cases l
      · have hr := r.2; change r.1 < d 1 at hr; rw [hd1] at hr; exact Nat.not_lt_zero _ hr
      · have hc := c.2; change c.1 < d 1 at hc; rw [hd1] at hc; exact Nat.not_lt_zero _ hc⟩
    let _ : Unique (WeightIdx d → ℂ) := Pi.uniqueOfIsEmpty _
    let X₁ := Matrix.replicateCol (Fin 1) x; let Y₁ := Matrix.replicateCol (Fin 1) y
    refine ⟨Set.toFinite _, ?_⟩
    calc (torusCriticalLayer0Set X₁ Y₁ Λ).ncard
        ≤ (Set.univ : Set (WeightIdx d → ℂ)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = 1 := by rw [Set.ncard_univ, Nat.card_unique]
      _ = (4 * d (Fin.last 2)) ^ d 1 := by rw [hd1, pow_zero]
  have hd1_pos : 0 < d 1 := Nat.pos_of_ne_zero hd1
  by_cases hdp : d (Fin.last 2) = 0
  · let Q : MvPolynomial (SingleSampleParamIdx d) ℂ :=
      ∏ e : WeightIdx d, MvPolynomial.X (Sum.inr (Sum.inr e))
    refine ⟨Q, Finset.prod_ne_zero_iff.mpr fun e _ ↦ MvPolynomial.X_ne_zero _, fun x y Λ hQ ↦ ?_⟩
    have hΛ0 : ∀ i j, Λ 0 i j ≠ 0 := fun i j h0 ↦ hQ (by
      simp only [Q, map_prod, MvPolynomial.eval_X, packSingleSampleParam]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, i, j⟩) h0)
    have hemp : torusCriticalLayer0Set (Matrix.replicateCol (Fin 1) x)
        (Matrix.replicateCol (Fin 1) y) Λ = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨hcrit, hw_ne⟩
      let i₀ : Fin (d 1) := ⟨0, hd1_pos⟩; let j₀ : Fin (d 0) := ⟨0, hd0⟩
      have he := hcrit ⟨0, i₀, j₀⟩; rw [eval_gradLossPoly] at he
      change gradLoss (Matrix.replicateCol (Fin 1) x) (Matrix.replicateCol (Fin 1) y) Λ
        (weightEquiv.symm w) 0 i₀ j₀ = 0 at he
      rw [gradLoss_H_one_m_one_layer0,
        Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 (hdp ▸ k)), zero_mul, zero_add] at he
      rcases mul_eq_zero.mp he with hΛ_zero | hw0
      · exact hΛ0 i₀ j₀ hΛ_zero
      · exact hw_ne i₀ j₀ hw0
    dsimp only; rw [hemp]; simp
  have hdp_pos : 0 < d (Fin.last 2) := Nat.pos_of_ne_zero hdp
  let j₀ : Fin (d 0) := ⟨0, hd0⟩
  let Q_x : MvPolynomial (SingleSampleParamIdx d) ℂ := ∏ j : Fin (d 0), MvPolynomial.X (Sum.inl j)
  let Q_y : MvPolynomial (SingleSampleParamIdx d) ℂ :=
    ∏ k : Fin (d (Fin.last 2)), MvPolynomial.X (Sum.inr (Sum.inl k))
  let Q_Λ : MvPolynomial (SingleSampleParamIdx d) ℂ :=
    ∏ e : WeightIdx d, MvPolynomial.X (Sum.inr (Sum.inr e))
  let Q_C : MvPolynomial (SingleSampleParamIdx d) ℂ :=
    ∏ i : Fin (d 1), ∑ j : Fin (d 0), MvPolynomial.X (Sum.inl j) ^ 2 *
      ∏ j' ∈ Finset.univ.erase j, MvPolynomial.X (Sum.inr (Sum.inr ⟨0, i, j'⟩))
  obtain ⟨Q_nondeg, hQ_nondeg_ne, hQ_nondeg⟩ := exists_poly_ne_zero_nondeg_gradLoss d
  have hQ_C_ne : Q_C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ hsum0 ↦ by
    have hev := congrArg (MvPolynomial.eval
      (fun p : SingleSampleParamIdx d ↦ match p with
        | Sum.inl j => if j = j₀ then (1 : ℂ) else 0 | _ => 1)) hsum0
    simp only [map_sum, map_zero] at hev
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
      (fun hj ↦ absurd (Finset.mem_univ j₀) hj)] at hev
    simp at hev
  let Q : MvPolynomial (SingleSampleParamIdx d) ℂ := Q_x * Q_y * Q_Λ * Q_C * Q_nondeg
  have hQ_ne : Q ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ MvPolynomial.X_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ MvPolynomial.X_ne_zero _))
    (Finset.prod_ne_zero_iff.mpr fun e _ ↦ MvPolynomial.X_ne_zero _)) hQ_C_ne) hQ_nondeg_ne
  refine ⟨Q, hQ_ne, fun x y Λ hQ ↦ ?_⟩
  let X₁ := Matrix.replicateCol (Fin 1) x; let Y₁ := Matrix.replicateCol (Fin 1) y
  let θ := packSingleSampleParam x y Λ
  have hQC : MvPolynomial.eval θ Q_C ≠ 0 :=
    fun h ↦ hQ (by change MvPolynomial.eval θ Q = 0; dsimp only [Q]; simp [map_mul, h])
  have hQn : MvPolynomial.eval θ Q_nondeg ≠ 0 :=
    fun h ↦ hQ (by change MvPolynomial.eval θ Q = 0; dsimp only [Q]; simp [map_mul, h])
  have hx : ∀ j, x j ≠ 0 := fun j h0 ↦ hQ (by
    change MvPolynomial.eval θ Q = 0; dsimp only [Q, Q_x]
    simp only [map_mul, map_prod, MvPolynomial.eval_X, θ, packSingleSampleParam]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0]; ring)
  have hy : ∀ k, y k ≠ 0 := fun k h0 ↦ hQ (by
    change MvPolynomial.eval θ Q = 0; dsimp only [Q, Q_y]
    simp only [map_mul, map_prod, MvPolynomial.eval_X, θ, packSingleSampleParam]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h0]; ring)
  have hΛ0 : ∀ i j, Λ 0 i j ≠ 0 := fun i j h0 ↦ hQ (by
    change MvPolynomial.eval θ Q = 0; dsimp only [Q, Q_Λ]
    simp only [map_mul, map_prod, MvPolynomial.eval_X, θ, packSingleSampleParam]
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, i, j⟩) h0]; ring)
  have hΛ1 : ∀ k i, Λ 1 k i ≠ 0 := fun k i h0 ↦ hQ (by
    change MvPolynomial.eval θ Q = 0; dsimp only [Q, Q_Λ]
    simp only [map_mul, map_prod, MvPolynomial.eval_X, θ, packSingleSampleParam]
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨1, k, i⟩) h0]; ring)
  have hC : ∀ i, rowScaleFactor x Λ hd0 i ≠ 0 := fun i hCi0 ↦ hQC (by
    simp only [Q_C, map_prod, map_sum]; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [rowScaleFactor_def] at hCi0
    have hsum0 : (∑ j : Fin (d 0), x j ^ 2 / Λ 0 i j) = 0 :=
      (mul_eq_zero.mp hCi0).resolve_right (div_ne_zero (hΛ0 i j₀) (hx j₀))
    let fΛ : Fin (d 0) → ℂ := fun j' ↦ Λ 0 i j'
    have hprod_mul : ∀ j : Fin (d 0), MvPolynomial.eval θ (MvPolynomial.X (Sum.inl j) ^ 2 *
          ∏ j' ∈ Finset.univ.erase j, MvPolynomial.X (Sum.inr (Sum.inr ⟨0, i, j'⟩))) =
        (∏ j' : Fin (d 0), fΛ j') * (x j ^ 2 / fΛ j) := fun j ↦ by
      rw [← Finset.mul_prod_erase Finset.univ fΛ (Finset.mem_univ j)]
      simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_X, θ, packSingleSampleParam, fΛ]
      rw [mul_right_comm, mul_div_cancel₀ _ (hΛ0 i j)]
    calc (∑ j : Fin (d 0), MvPolynomial.eval θ (MvPolynomial.X (Sum.inl j) ^ 2 *
            ∏ j' ∈ Finset.univ.erase j, MvPolynomial.X (Sum.inr (Sum.inr ⟨0, i, j'⟩))))
        = (∏ j' : Fin (d 0), fΛ j') * ∑ j : Fin (d 0), x j ^ 2 / fΛ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hprod_mul j
      _ = 0 := by rw [hsum0, mul_zero])
  let F : Fin (d 1) → MvPolynomial (Fin (d 1)) ℂ := reducedPoly x y Λ hd0
  let f : (Fin (d 1) → ℂ) → (Fin (d 1) → ℂ) := fun a i ↦ MvPolynomial.eval a (F i)
  let Crit := torusCriticalLayer0Set X₁ Y₁ Λ
  let π : (WeightIdx d → ℂ) → (Fin (d 1) → ℂ) := fun w i ↦ w ⟨0, i, j₀⟩
  let ImCrit : Set (Fin (d 1) → ℂ) := π '' Crit
  have hcrit_grad : ∀ w ∈ Crit, gradLoss X₁ Y₁ Λ (weightEquiv.symm w) = 0 := fun w hw ↦ by
    ext l r c; have he := hw.1 ⟨l, r, c⟩; rwa [eval_gradLossPoly] at he
  have hπ_inj : Set.InjOn π Crit := fun w₁ hw₁ w₂ hw₂ hπ_eq ↦ by
    have hW₁ := hcrit_grad w₁ hw₁; have hW₂ := hcrit_grad w₂ hw₂
    have ha₀_eq : (fun r ↦ weightEquiv.symm w₁ 0 r ⟨0, hd0⟩) =
        (fun r ↦ weightEquiv.symm w₂ 0 r ⟨0, hd0⟩) := funext fun r ↦ congr_fun hπ_eq r
    ext ⟨l, r, c⟩; fin_cases l
    · change weightEquiv.symm w₁ 0 r c = weightEquiv.symm w₂ 0 r c
      rw [row_ratio_of_gradLoss_eq_zero hd0 hx hΛ0 hW₁ r c,
        row_ratio_of_gradLoss_eq_zero hd0 hx hΛ0 hW₂ r c]
      exact congrArg _ (congr_fun hπ_eq r)
    · change weightEquiv.symm w₁ 1 r c = weightEquiv.symm w₂ 1 r c
      rw [layer1_eq_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW₁ r c,
        layer1_eq_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1 hW₂ r c]
      exact congrArg (fun a₀ : Fin (d 1) → ℂ ↦ y r * (rowScaleFactor x Λ hd0 c * a₀ c) /
        (Λ 1 r c * (1 + reducedDenomSum x Λ hd0 a₀ r))) ha₀_eq
  let D : ℕ := 4 * d (Fin.last 2); have hD_pos : 0 < D := by positivity
  obtain ⟨P_μ, hP_μ_ne, hP_μ⟩ := exists_poly_ne_zero_nondeg_perturbation F
  have hS₀_bound : ∀ S₀ : Finset (Fin (d 1) → ℂ), (S₀ : Set (Fin (d 1) → ℂ)) ⊆ ImCrit →
      S₀.card ≤ D ^ d 1 := fun S₀ hS₀ ↦ by
    have hS₀_zero : ∀ a ∈ S₀, f a = 0 := fun a ha ↦ by
      obtain ⟨w, hw, rfl⟩ := hS₀ ha; ext i
      exact eval_reducedPoly_eq_zero_of_gradLoss_eq_zero hd0 hx hy hΛ0 hΛ1
        (hcrit_grad w hw) (hw.2 i j₀)
    have hS₀_ne : ∀ a ∈ S₀, ∀ i, a i ≠ 0 := fun a ha i ↦ by
      obtain ⟨w, hw, rfl⟩ := hS₀ ha; exact hw.2 i j₀
    have hS₀_fderiv : ∀ a ∈ S₀, ∃ f' : (Fin (d 1) → ℂ) ≃L[ℂ] (Fin (d 1) → ℂ),
        HasStrictFDerivAt f (f' : (Fin (d 1) → ℂ) →L[ℂ] (Fin (d 1) → ℂ)) a := fun a ha ↦ by
      obtain ⟨w, hw, rfl⟩ := hS₀ ha
      have hdet := jacobiMatrixAt_reducedPoly_det_ne_zero hd0 hx hy hΛ0 hΛ1 hC (hQ_nondeg θ hQn) hw
      have hlin_inj : Function.Injective (Matrix.toLin' (TauCeti.jacobiMatrixAt F (π w))) :=
        Matrix.mulVec_injective_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))
      let f' := (LinearEquiv.ofBijective (Matrix.toLin' (TauCeti.jacobiMatrixAt F (π w)))
        ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩).toContinuousLinearEquiv
      refine ⟨f', (hasStrictFDerivAt_polyMap F (π w)).congr_fderiv ?_⟩
      ext v; rfl
    obtain ⟨δ, hδ, hpert⟩ := exists_pairwiseDisjoint_perturbed_roots f S₀ hS₀_zero hS₀_ne hS₀_fderiv
    obtain ⟨μ, hμ_ball, hPμ_ne⟩ := exists_in_ball_eval_ne_zero P_μ hP_μ_ne hδ
    have hμ_norm : ‖μ‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hμ_ball
    let F_μ : Fin (d 1) → MvPolynomial (Fin (d 1)) ℂ := fun i ↦
      F i + MvPolynomial.C (μ i) * MvPolynomial.X i
    let u_torus : MvPolynomial (Fin (d 1)) ℂ := ∏ i : Fin (d 1), MvPolynomial.X i
    have hdeg_μ : ∀ i : Fin (d 1), (F_μ i).totalDegree ≤ D := fun i ↦ by
      have hm : (MvPolynomial.C (μ i) * MvPolynomial.X i).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_X_le_one_local i)
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (totalDegree_reducedPoly_le x y Λ hd0 i) (hm.trans (by omega)))
    have hnondeg_μ : ∀ b : Fin (d 1) → ℂ, MvPolynomial.eval b u_torus ≠ 0 →
        (∀ i, MvPolynomial.eval b (F_μ i) = 0) →
        (TauCeti.jacobiMatrixAt F_μ b).det ≠ 0 := fun b hu hb ↦
      hP_μ μ hPμ_ne b (fun i h0 ↦ hu (by
        simp only [u_torus, map_prod, MvPolynomial.eval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0)) hb
    obtain ⟨hZμ_fin, hZμ_card⟩ :=
      finite_and_ncard_zeroLocus_le_pow_of_det_ne_zero u_torus F_μ D hdeg_μ hnondeg_μ
    have hZμ_eq : {b : Fin (d 1) → ℂ | MvPolynomial.eval b u_torus ≠ 0 ∧
        ∀ i, MvPolynomial.eval b (F_μ i) = 0} =
        {b : Fin (d 1) → ℂ | (∀ i, b i ≠ 0) ∧ ∀ i, f b i + μ i * b i = 0} := by
      ext b; simp only [Set.mem_ofPred_eq, u_torus, map_prod, MvPolynomial.eval_X,
        Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, F_μ, f, map_add, map_mul,
        MvPolynomial.eval_C]
    rw [hZμ_eq] at hZμ_fin hZμ_card
    rcases hpert μ hμ_norm with hle | hnot_fin
    · exact hle.trans hZμ_card
    · exact (hnot_fin hZμ_fin).elim
  have hIm_fin : ImCrit.Finite := by
    by_contra hinf
    obtain ⟨S₀, hS₀_sub, _⟩ := Set.Infinite.exists_subset_card_eq hinf (D ^ d 1 + 1)
    have := hS₀_bound S₀ hS₀_sub; omega
  have hIm_card : ImCrit.ncard ≤ D ^ d 1 := by
    simpa [Set.ncard_eq_toFinset_card ImCrit hIm_fin] using hS₀_bound hIm_fin.toFinset (by simp)
  have hCrit_fin : Crit.Finite := Set.Finite.of_finite_image hIm_fin hπ_inj
  let _ : Finite Crit := hCrit_fin.to_subtype; let _ : Finite ImCrit := hIm_fin.to_subtype
  refine ⟨hCrit_fin, ?_⟩
  rw [Set.ncard_def Crit]; rw [Set.ncard_def ImCrit] at hIm_card
  exact (Nat.card_congr (Equiv.Set.imageOfInjOn π Crit hπ_inj)).trans_le hIm_card

/-- Real-parameter version of Theorem 1 (`thm:solutions_in_C_star`): there exists a nonzero real
polynomial `QR` in `(x, y, Λ)` over `ℝ` such that whenever `eval (x, y, Λ) QR ≠ 0`, the complex
critical points of the embedded system with all `A = W_0` entries nonzero are finite and number
at most `(4 * d (Fin.last 2)) ^ d 1`. -/
theorem exists_real_poly_ne_zero_ncard_torusCriticalLayer0Set_le {d : Fin 3 → ℕ} (hd0 : 0 < d 0) :
    ∃ QR : MvPolynomial (SingleSampleParamIdx d) ℝ, QR ≠ 0 ∧
      ∀ (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last 2)) → ℝ) (Λ : WeightTuple ℝ 1 d),
        MvPolynomial.eval (packSingleSampleParam x y Λ) QR ≠ 0 →
        let X : Matrix (Fin (d 0)) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (Complex.ofReal ∘ x)
        let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℂ :=
          Matrix.replicateCol (Fin 1) (Complex.ofReal ∘ y)
        let ΛC : WeightTuple ℂ 1 d := fun i ↦ (Λ i).map Complex.ofReal
        (torusCriticalLayer0Set X Y ΛC).Finite ∧
          (torusCriticalLayer0Set X Y ΛC).ncard ≤ (4 * d (Fin.last 2)) ^ d 1 := by
  obtain ⟨Q, hQ_ne, hQ⟩ := exists_poly_ne_zero_ncard_torusCriticalLayer0Set_le hd0
  obtain ⟨QR, hQR_ne, hiff⟩ := exists_real_poly_ne_zero_iff_eval_complex Q hQ_ne
  refine ⟨QR, hQR_ne, fun x y Λ hQR ↦ ?_⟩
  let ΛC : WeightTuple ℂ 1 d := fun i ↦ (Λ i).map Complex.ofReal
  have hcomp : Complex.ofReal ∘ packSingleSampleParam x y Λ =
      packSingleSampleParam (Complex.ofReal ∘ x) (Complex.ofReal ∘ y) ΛC := by
    ext p; rcases p with _ | _ | ⟨_, _, _⟩ <;> rfl
  have hiff' := (hiff (packSingleSampleParam x y Λ)).mp hQR
  rw [hcomp] at hiff'; exact hQ _ _ _ hiff'
end TheoremOne
end Papers.arxiv_2301_12651
