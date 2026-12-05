module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Fioresi, F. Zanchetta, "Deep Learning
   and Geometric Deep Learning: an introduction for mathematicians and physicists",
   arXiv:2305.05601 (v1), https://arxiv.org/abs/2305.05601v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Papers.arxiv_2305_05601.Classification
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regression Tasks, CNNs/MLPs, and the Universal Approximation Theorem

This module formalizes Appendices B, C, and D (, , and
, `dl-notes2.tex` lines 2000–2117) of R. Fioresi and F. Zanchetta,
*Deep Learning and Geometric Deep Learning: an introduction for mathematicians and physicists*
(`arXiv:2305.05601v1`), proved entirely under standard Lean axioms.

## Main Definitions and Results

- **Appendix B: Regression tasks**:
  - `mseLoss`, `rmseLoss`, and `maeLoss`: Mean Squared Error (`L_2`-norm squared), Root Mean
    Squared Error, and Mean Absolute Error (`L_1`-norm) on finite datasets `(x, y)` in
    `ℝ^d × ℝ^c`.
  - Coordinate sum identities `mseLoss_eq_sum_sq` and `maeLoss_eq_sum_abs`, nonnegativity
    (`mseLoss_nonneg`, `rmseLoss_nonneg`, `maeLoss_nonneg`), `sq_rmseLoss`, and order equivalence
    `mseLoss_le_iff_rmseLoss_le`.
  - Single-layer MLP regression equivalence (`singleLayerMLP_realize_eq_affine`,
    `mseLoss_singleLayerMLP_eq_affineRegression`), non-differentiability of 1D MAE
    (`not_differentiableAt_abs_sub`), and smoothness/nonnegativity of `logCoshLoss`.
- **Appendix C: Multi-layer perceptrons and Convolutional Neural Networks**:
  - `affineLayerEquivWeights`: explicit equivalence
    `NeuralNetwork.AffineLayer n m ≃ (Fin (m * n + m) → ℝ)` concatenating weight matrix entries and
    bias vector.
  - `padVec1d`, `conv1dOp`, and `Conv1dLayer (d l r : ℕ)` with injective input index schedules,
    weight concatenation `Conv1dLayer.weights`, and recovery of `simpleConv1d`
    (`conv1dOp_recovers_simpleConv1d`).
  - `poolingOp`, `meanPoolingOp`, and `maxPoolingOp` (weight-free pooling layers), proving
    linearity of `meanPoolingOp` and monotonicity of `maxPoolingOp`.
  - `padMat2d`, `conv2dOp`, `Conv2dLayer (n m r s d q : ℕ)`, and `conv2dToConv1d` mapping 2D
    convolutional layers to 1D convolutional layers via `finProdFinEquiv`, preserving injectivity
    of index schedules and commuting with matrix flattening (`flattenMatrix_conv2dLayer_eval`).
  - `IsActivationFunction`, `SigmaMlp` (with `SigmaMlp.toANN` preserving realization),
    `CnnHiddenLayer`, `SigmaCnn`, and `networkScore`.
- **Appendix D: Universal Approximation Theorem**:
  - `hornikSpike`: Hornik's ReLU spike function `relu (x - a) - 2 * relu x + relu (x + a)`,
    proving continuity, compact support (`hornikSpike_of_abs_le`), global bound
    `abs_hornikSpike_le`, `isActivationFunction_hornikSpike`, and
    `not_isPolynomialFun_hornikSpike`.
  - `IsActivationFunction.continuous_and_not_isPolynomialFun`, `universal_approximation_sigmaMlp`,
    `universal_approximation_sigmaMlp_multi`, and `universal_approximation_hornikSpike_one`.
-/

public section

namespace Papers.arxiv_2305_05601

open scoped Matrix BigOperators

/-! ## Appendix B: Regression Tasks -/

/-- Mean Squared Error (MSE) regression loss
`L(w) = (1 / N) * ∑_{i : Fin N} ‖P(x_i, w) - y_i‖_2^2`. -/
noncomputable def mseLoss {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (P (x i) w - y i)‖ ^ 2

/-- Function-level definitional identity for `mseLoss`. -/
theorem mseLoss_def {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) :
    mseLoss P x y =
      fun w ↦ (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (P (x i) w - y i)‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `mseLoss`. -/
@[simp, grind =]
theorem mseLoss_apply {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) :
    mseLoss P x y w =
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (P (x i) w - y i)‖ ^ 2 := by rfl

/-- Coordinate sum-of-squares expansion of `mseLoss`. -/
theorem mseLoss_eq_sum_sq {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) :
    mseLoss P x y w =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin c, (P (x i) w j - y i j) ^ 2 := by
  rw [mseLoss_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- `mseLoss` is always nonnegative. -/
theorem mseLoss_nonneg {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) :
    0 ≤ mseLoss P x y w := by
  rw [mseLoss_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Root Mean Squared Error (RMSE) regression loss `L(w) = √(mseLoss P x y w)`. -/
noncomputable def rmseLoss {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) : ℝ :=
  Real.sqrt (mseLoss P x y w)

/-- Function-level definitional identity for `rmseLoss`. -/
theorem rmseLoss_def {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) :
    rmseLoss P x y = fun w ↦ Real.sqrt (mseLoss P x y w) := by rfl

/-- Pointwise evaluation formula for `rmseLoss`. -/
@[simp, grind =]
theorem rmseLoss_apply {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) :
    rmseLoss P x y w = Real.sqrt (mseLoss P x y w) := by rfl

/-- `rmseLoss` is always nonnegative. -/
theorem rmseLoss_nonneg {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) :
    0 ≤ rmseLoss P x y w :=
  Real.sqrt_nonneg _

/-- Squaring `rmseLoss` recovers `mseLoss`. -/
theorem sq_rmseLoss {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) :
    (rmseLoss P x y w) ^ 2 = mseLoss P x y w :=
  Real.sq_sqrt (mseLoss_nonneg P x y w)

/-- Minimizing or comparing `mseLoss` across parameter vectors `w₁, w₂` is equivalent to
comparing `rmseLoss`. -/
theorem mseLoss_le_iff_rmseLoss_le {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w₁ w₂ : Fin p → ℝ) :
    mseLoss P x y w₁ ≤ mseLoss P x y w₂ ↔ rmseLoss P x y w₁ ≤ rmseLoss P x y w₂ :=
  (Real.sqrt_le_sqrt_iff (mseLoss_nonneg P x y w₂)).symm

/-- Mean Absolute Error (MAE) regression loss
`L(w) = (1 / N) * ∑_{i : Fin N} ‖P(x_i, w) - y_i‖_1`. -/
noncomputable def maeLoss {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 1 (P (x i) w - y i)‖

/-- Function-level definitional identity for `maeLoss`. -/
theorem maeLoss_def {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) :
    maeLoss P x y =
      fun w ↦ (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 1 (P (x i) w - y i)‖ := by rfl

/-- Pointwise evaluation formula for `maeLoss`. -/
@[simp, grind =]
theorem maeLoss_apply {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) :
    maeLoss P x y w =
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 1 (P (x i) w - y i)‖ := by rfl

/-- Coordinate sum-of-absolute-values expansion of `maeLoss`. -/
theorem maeLoss_eq_sum_abs {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) :
    maeLoss P x y w =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin c, |P (x i) w j - y i j| := by
  rw [maeLoss_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [PiLp.norm_eq_of_L1, Real.norm_eq_abs]

/-- `maeLoss` is always nonnegative. -/
theorem maeLoss_nonneg {N d p c : ℕ}
    (P : (Fin d → ℝ) → (Fin p → ℝ) → (Fin c → ℝ))
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) :
    0 ≤ maeLoss P x y w := by
  rw [maeLoss_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- A single-layer MLP `(NeuralNetwork.ANN.single L).realize σ` computes the affine transformation
`z ↦ L.weight *ᵥ z + L.bias` regardless of the activation function `σ`. -/
theorem singleLayerMLP_realize_eq_affine {d c : ℕ} (L : NeuralNetwork.AffineLayer d c)
    (σ : ℝ → ℝ) (z : Fin d → ℝ) :
    (NeuralNetwork.ANN.single L).realize σ z = L.weight *ᵥ z + L.bias := by
  rw [NeuralNetwork.ANN.realize_single, NeuralNetwork.AffineLayer.eval_def]

/-- Regression with `mseLoss` on a parameterized single-layer MLP family
`w ↦ (NeuralNetwork.ANN.single (L w)).realize σ` coincides identically with ordinary affine linear
regression `w ↦ (L w).weight *ᵥ z + (L w).bias`. -/
theorem mseLoss_singleLayerMLP_eq_affineRegression {N d p c : ℕ}
    (L : (Fin p → ℝ) → NeuralNetwork.AffineLayer d c) (σ : ℝ → ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin c → ℝ) (w : Fin p → ℝ) :
    mseLoss (fun z w' ↦ (NeuralNetwork.ANN.single (L w')).realize σ z) x y w =
      mseLoss (fun z w' ↦ (L w').weight *ᵥ z + (L w').bias) x y w := by
  simp only [mseLoss_apply, singleLayerMLP_realize_eq_affine]

/-- The 1D MAE objective `w ↦ |w - y₀|` is not differentiable at `w = y₀`. -/
theorem not_differentiableAt_abs_sub (y₀ : ℝ) :
    ¬ DifferentiableAt ℝ (fun w : ℝ ↦ |w - y₀|) y₀ := by
  intro hdiff
  have hlin : HasDerivAt (fun t : ℝ ↦ t + y₀) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const y₀
  have hd : HasDerivAt (fun t : ℝ ↦ |t|) (deriv (fun w : ℝ ↦ |w - y₀|) y₀ * 1) 0 := by
    have hcomp := hdiff.hasDerivAt.comp_of_eq (0 : ℝ) hlin (zero_add y₀).symm
    simpa [Function.comp_def] using hcomp
  have h1 := hd.tendsto_slope_zero
  have hleft := h1.mono_left (nhdsWithin_mono 0 (s := Set.Iio 0) fun _ hx ↦ ne_of_lt hx)
  have hright := h1.mono_left (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ hx ↦ ne_of_gt hx)
  have hleft_neg : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (|0 + t| - |0|))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (-1)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [abs_of_neg ht, smul_eq_mul, inv_mul_cancel₀ (ne_of_lt ht)]
  have hright_pos : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (|0 + t| - |0|))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [abs_of_pos ht, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt ht)]
  linarith [tendsto_nhds_unique hleft hleft_neg, tendsto_nhds_unique hright hright_pos]

/-- Smooth `log(cosh)` regression residual loss `u ↦ log (cosh u)`. -/
noncomputable def logCoshLoss (u : ℝ) : ℝ := Real.log (Real.cosh u)

/-- Function-level definitional identity for `logCoshLoss`. -/
theorem logCoshLoss_def : logCoshLoss = fun u ↦ Real.log (Real.cosh u) := by rfl

/-- Pointwise evaluation formula for `logCoshLoss`. -/
@[simp, grind =]
theorem logCoshLoss_apply (u : ℝ) : logCoshLoss u = Real.log (Real.cosh u) := by rfl

/-- `logCoshLoss` vanishes at `0`. -/
theorem logCoshLoss_zero : logCoshLoss 0 = 0 := by simp [logCoshLoss]

/-- `logCoshLoss u` is nonnegative for every `u : ℝ`. -/
theorem logCoshLoss_nonneg (u : ℝ) : 0 ≤ logCoshLoss u :=
  Real.log_nonneg (Real.one_le_cosh u)

/-- Unlike MAE, `logCoshLoss` is everywhere differentiable on `ℝ`. -/
theorem differentiable_logCoshLoss : Differentiable ℝ logCoshLoss := fun u ↦
  (Real.differentiable_cosh u).log (Real.cosh_pos u).ne'

/-- Derivative of `logCoshLoss` at `u` is `Real.tanh u`. -/
theorem deriv_logCoshLoss (u : ℝ) : deriv logCoshLoss u = Real.tanh u := by
  have hd : HasDerivAt logCoshLoss (Real.sinh u / Real.cosh u) u :=
    (Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne'
  rw [hd.deriv, Real.tanh_eq_sinh_div_cosh]

/-! ## Appendix C: MLPs, 1D/2D Convolutions, Pooling, and CNNs -/

/-- Canonical equivalence identifying an affine layer `L : NeuralNetwork.AffineLayer n m` with its
concatenated weight-and-bias parameter vector `w ∈ ℝ^{m * n + m}` (`dl-notes2.tex:2019`). -/
@[expose] def affineLayerEquivWeights (n m : ℕ) :
    NeuralNetwork.AffineLayer n m ≃ (Fin (m * n + m) → ℝ) where
  toFun L :=
    Fin.addCases
      (fun k : Fin (m * n) ↦
        L.weight (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      L.bias
  invFun w :=
    { weight := Matrix.of fun i j ↦ w (Fin.castAdd m (finProdFinEquiv (i, j)))
      bias := fun i ↦ w (Fin.natAdd (m * n) i) }
  left_inv L := by
    ext i j
    · simp only [Matrix.of_apply, Fin.addCases_left, Equiv.symm_apply_apply]
    · simp only [Fin.addCases_right]
  right_inv w := by
    ext k
    refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
    · simp only [Fin.addCases_left, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    · simp only [Fin.addCases_right]

/-- Matrix-entry projection of `affineLayerEquivWeights`. -/
@[simp, grind =]
theorem affineLayerEquivWeights_apply_castAdd {n m : ℕ}
    (L : NeuralNetwork.AffineLayer n m) (i : Fin m) (j : Fin n) :
    affineLayerEquivWeights n m L (Fin.castAdd m (finProdFinEquiv (i, j))) = L.weight i j := by
  simp only [affineLayerEquivWeights, Equiv.coe_fn_mk, Fin.addCases_left, Equiv.symm_apply_apply]

/-- Bias-entry projection of `affineLayerEquivWeights`. -/
@[simp, grind =]
theorem affineLayerEquivWeights_apply_natAdd {n m : ℕ}
    (L : NeuralNetwork.AffineLayer n m) (i : Fin m) :
    affineLayerEquivWeights n m L (Fin.natAdd (m * n) i) = L.bias i := by
  simp only [affineLayerEquivWeights, Equiv.coe_fn_mk, Fin.addCases_right]

/-- Inverse weight matrix recovered by `(affineLayerEquivWeights n m).symm w`. -/
@[simp, grind =]
theorem affineLayerEquivWeights_symm_weight {n m : ℕ}
    (w : Fin (m * n + m) → ℝ) (i : Fin m) (j : Fin n) :
    ((affineLayerEquivWeights n m).symm w).weight i j =
      w (Fin.castAdd m (finProdFinEquiv (i, j))) := rfl

/-- Inverse bias vector recovered by `(affineLayerEquivWeights n m).symm w`. -/
@[simp, grind =]
theorem affineLayerEquivWeights_symm_bias {n m : ℕ}
    (w : Fin (m * n + m) → ℝ) (i : Fin m) :
    ((affineLayerEquivWeights n m).symm w).bias i = w (Fin.natAdd (m * n) i) := rfl

/-- Zero-padded 1D vector lookup returning `x ⟨k, hk⟩` when `k < d` and `0` when `k ≥ d`. -/
@[expose] def padVec1d {d : ℕ} (x : Fin d → ℝ) (k : ℕ) : ℝ :=
  if hk : k < d then x ⟨k, hk⟩ else 0

/-- Definitional identity for `padVec1d`. -/
theorem padVec1d_def {d : ℕ} (x : Fin d → ℝ) (k : ℕ) :
    padVec1d x k = if hk : k < d then x ⟨k, hk⟩ else 0 := by rfl

/-- In-bounds evaluation of `padVec1d`. -/
@[simp]
theorem padVec1d_of_lt {d : ℕ} (x : Fin d → ℝ) {k : ℕ} (hk : k < d) :
    padVec1d x k = x ⟨k, hk⟩ := by
  simp [padVec1d, hk]

/-- Out-of-bounds zero-padding of `padVec1d`. -/
@[simp]
theorem padVec1d_of_ge {d : ℕ} (x : Fin d → ℝ) {k : ℕ} (hk : d ≤ k) :
    padVec1d x k = 0 := by
  simp [padVec1d, Nat.not_lt.mpr hk]

/-- `padVec1d` on zero vector is `0`. -/
@[simp]
theorem padVec1d_zero {d : ℕ} (k : ℕ) : padVec1d (0 : Fin d → ℝ) k = 0 := by
  by_cases hk : k < d
  · simp [padVec1d_of_lt _ hk]
  · simp [padVec1d_of_ge _ (Nat.not_lt.mp hk)]

/-- `padVec1d` is additive in `x`. -/
theorem padVec1d_add {d : ℕ} (x y : Fin d → ℝ) (k : ℕ) :
    padVec1d (x + y) k = padVec1d x k + padVec1d y k := by
  by_cases hk : k < d
  · simp [padVec1d_of_lt _ hk]
  · simp [padVec1d_of_ge _ (Nat.not_lt.mp hk)]

/-- `padVec1d` commutes with scalar multiplication in `x`. -/
theorem padVec1d_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) (k : ℕ) :
    padVec1d (c • x) k = c * padVec1d x k := by
  by_cases hk : k < d
  · simp [padVec1d_of_lt _ hk]
  · simp [padVec1d_of_ge _ (Nat.not_lt.mp hk)]

/-- General 1D discrete convolution operator
`conv1dOp a α K b x i = ∑_{j : Fin d} K_{α(i, j)} x_{a(i, j)} + b_i`
(`dl-notes2.tex:2030-2035`). -/
@[expose] def conv1dOp {d l r : ℕ} (a α : Fin l → Fin d → ℕ) (K : Fin r → ℝ) (b : Fin l → ℝ)
    (x : Fin d → ℝ) (i : Fin l) : ℝ :=
  (∑ j : Fin d, padVec1d K (α i j) * padVec1d x (a i j)) + b i

/-- Function-level definitional identity for `conv1dOp`. -/
theorem conv1dOp_def {d l r : ℕ} (a α : Fin l → Fin d → ℕ) (K : Fin r → ℝ) (b : Fin l → ℝ) :
    conv1dOp a α K b =
      fun x i ↦ (∑ j : Fin d, padVec1d K (α i j) * padVec1d x (a i j)) + b i := by rfl

/-- Coordinatewise evaluation formula for `conv1dOp`. -/
@[simp, grind =]
theorem conv1dOp_apply {d l r : ℕ} (a α : Fin l → Fin d → ℕ) (K : Fin r → ℝ) (b : Fin l → ℝ)
    (x : Fin d → ℝ) (i : Fin l) :
    conv1dOp a α K b x i = (∑ j : Fin d, padVec1d K (α i j) * padVec1d x (a i j)) + b i := by rfl

/-- A 1D convolutional layer bundling index schedules `a, α`, injectivity of `a(i, -)`,
kernel `K ∈ ℝ^r`, and bias `b ∈ ℝ^l` (`dl-notes2.tex:2030-2035`). -/
structure Conv1dLayer (d l r : ℕ) where
  /-- Input index schedule `a(i, j)`. -/
  inputIndex : Fin l → Fin d → ℕ
  /-- Kernel index schedule `α(i, j)`. -/
  kernelIndex : Fin l → Fin d → ℕ
  /-- Injectivity of `a(i, -)` for every output index `i : Fin l`. -/
  inputIndex_injective : ∀ i : Fin l, Function.Injective (inputIndex i)
  /-- Filter / kernel vector `K ∈ ℝ^r`. -/
  kernel : Fin r → ℝ
  /-- Bias vector `b ∈ ℝ^l`. -/
  bias : Fin l → ℝ

/-- Evaluation map `(Fin d → ℝ) → (Fin l → ℝ)` of a `Conv1dLayer d l r`. -/
@[expose] def Conv1dLayer.eval {d l r : ℕ} (C : Conv1dLayer d l r) (x : Fin d → ℝ) : Fin l → ℝ :=
  conv1dOp C.inputIndex C.kernelIndex C.kernel C.bias x

/-- Definitional identity for `Conv1dLayer.eval`. -/
theorem Conv1dLayer.eval_def {d l r : ℕ} (C : Conv1dLayer d l r) :
    C.eval = conv1dOp C.inputIndex C.kernelIndex C.kernel C.bias := by rfl

/-- Coordinatewise evaluation of `Conv1dLayer.eval`. -/
@[simp, grind =]
theorem Conv1dLayer.eval_apply {d l r : ℕ} (C : Conv1dLayer d l r)
    (x : Fin d → ℝ) (i : Fin l) :
    C.eval x i =
      (∑ j : Fin d, padVec1d C.kernel (C.kernelIndex i j) * padVec1d x (C.inputIndex i j)) +
        C.bias i := by rfl

/-- Concatenated weight vector `w ∈ ℝ^{r + l}` of a `Conv1dLayer d l r` combining `kernel` and
`bias` (`dl-notes2.tex:2035`). -/
@[expose] def Conv1dLayer.weights {d l r : ℕ} (C : Conv1dLayer d l r) : Fin (r + l) → ℝ :=
  Fin.addCases C.kernel C.bias

/-- Definitional identity for `Conv1dLayer.weights`. -/
theorem Conv1dLayer.weights_def {d l r : ℕ} (C : Conv1dLayer d l r) :
    C.weights = Fin.addCases C.kernel C.bias := by rfl

/-- Kernel projection of `Conv1dLayer.weights`. -/
@[simp, grind =]
theorem Conv1dLayer.weights_castAdd {d l r : ℕ} (C : Conv1dLayer d l r) (h : Fin r) :
    C.weights (Fin.castAdd l h) = C.kernel h := by
  simp only [Conv1dLayer.weights, Fin.addCases_left]

/-- Bias projection of `Conv1dLayer.weights`. -/
@[simp, grind =]
theorem Conv1dLayer.weights_natAdd {d l r : ℕ} (C : Conv1dLayer d l r) (i : Fin l) :
    C.weights (Fin.natAdd r i) = C.bias i := by
  simp only [Conv1dLayer.weights, Fin.addCases_right]

/-- Setting `a(i, j) = i + j`, `α(i, j) = j`, `l = d - r`, and `b = 0` in `conv1dOp` recovers
`simpleConv1d` (`dl-notes2.tex:2037-2039`). -/
theorem conv1dOp_recovers_simpleConv1d {d r : ℕ} (K : Fin r → ℝ) (x : Fin d → ℝ) :
    conv1dOp (l := d - r) (fun i j ↦ i.1 + j.1) (fun _ j ↦ j.1) K 0 x = simpleConv1d K x := by
  ext i
  rw [conv1dOp_apply, Pi.zero_apply, add_zero, simpleConv1d_apply]
  rcases le_or_gt r d with hrd | hrd
  · have hrhs : ∑ j : Fin r, K j * x ⟨i.1 + j.1, by omega⟩ =
        ∑ j : Fin r, padVec1d K j.1 * padVec1d x (i.1 + j.1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [padVec1d_of_lt K j.isLt, padVec1d_of_lt x (by omega)]
    rw [hrhs, Fin.sum_univ_eq_sum_range (fun j ↦ padVec1d K j * padVec1d x (i.1 + j)) d,
      Fin.sum_univ_eq_sum_range (fun j ↦ padVec1d K j * padVec1d x (i.1 + j)) r]
    symm
    refine Finset.sum_subset (Finset.range_mono hrd) fun j _ hjr ↦ ?_
    rw [Finset.mem_range, not_lt] at hjr
    simp [padVec1d_of_ge K hjr]
  · exact absurd i.isLt (by omega)

/-- Canonical `Conv1dLayer d (d - r) r` realizing `simpleConv1d K`. -/
@[expose] def simpleConv1dLayer {d r : ℕ} (K : Fin r → ℝ) : Conv1dLayer d (d - r) r where
  inputIndex i j := i.1 + j.1
  kernelIndex _ j := j.1
  inputIndex_injective _ _ _ h := Fin.ext (Nat.add_left_cancel h)
  kernel := K
  bias := 0

/-- Evaluation of `simpleConv1dLayer K` equals `simpleConv1d K`. -/
@[simp]
theorem simpleConv1dLayer_eval {d r : ℕ} (K : Fin r → ℝ) :
    (simpleConv1dLayer (d := d) K).eval = simpleConv1d K :=
  funext (conv1dOp_recovers_simpleConv1d K)

/-- General 1D pooling operator `P(x)_i = φ(x_{a(i, -)})` without trainable weights
(`dl-notes2.tex:2043-2048`). -/
@[expose] def poolingOp {d l : ℕ} (a : Fin l → Fin d → ℕ) (φ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (i : Fin l) : ℝ :=
  φ (fun j : Fin d ↦ padVec1d x (a i j))

/-- Function-level definitional identity for `poolingOp`. -/
theorem poolingOp_def {d l : ℕ} (a : Fin l → Fin d → ℕ) (φ : (Fin d → ℝ) → ℝ) :
    poolingOp a φ = fun x i ↦ φ (fun j : Fin d ↦ padVec1d x (a i j)) := by rfl

/-- Coordinatewise evaluation of `poolingOp`. -/
@[simp, grind =]
theorem poolingOp_apply {d l : ℕ} (a : Fin l → Fin d → ℕ) (φ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (i : Fin l) :
    poolingOp a φ x i = φ (fun j : Fin d ↦ padVec1d x (a i j)) := by rfl

/-- 1D arithmetic-mean pooling operator (`dl-notes2.tex:2044`). -/
@[expose] noncomputable def meanPoolingOp {d l : ℕ} (a : Fin l → Fin d → ℕ)
    (x : Fin d → ℝ) : Fin l → ℝ :=
  poolingOp a (fun v ↦ (1 / (d : ℝ)) * ∑ j : Fin d, v j) x

/-- Function-level definitional identity for `meanPoolingOp`. -/
theorem meanPoolingOp_def {d l : ℕ} (a : Fin l → Fin d → ℕ) :
    meanPoolingOp a =
      fun x i ↦ (1 / (d : ℝ)) * ∑ j : Fin d, padVec1d x (a i j) := by rfl

/-- Coordinatewise evaluation of `meanPoolingOp`. -/
@[simp, grind =]
theorem meanPoolingOp_apply {d l : ℕ} (a : Fin l → Fin d → ℕ) (x : Fin d → ℝ) (i : Fin l) :
    meanPoolingOp a x i = (1 / (d : ℝ)) * ∑ j : Fin d, padVec1d x (a i j) := by rfl

/-- `meanPoolingOp a` is additive in the input signal `x`. -/
theorem meanPoolingOp_add {d l : ℕ} (a : Fin l → Fin d → ℕ) (x y : Fin d → ℝ) :
    meanPoolingOp a (x + y) = meanPoolingOp a x + meanPoolingOp a y := by
  ext i
  simp [meanPoolingOp_apply, padVec1d_add, Finset.sum_add_distrib, mul_add]

/-- `meanPoolingOp a` commutes with scalar multiplication in the input signal `x`. -/
theorem meanPoolingOp_smul {d l : ℕ} (a : Fin l → Fin d → ℕ) (c : ℝ) (x : Fin d → ℝ) :
    meanPoolingOp a (c • x) = c • meanPoolingOp a x := by
  ext i
  simp only [meanPoolingOp_apply, Pi.smul_apply, smul_eq_mul, padVec1d_smul, ← Finset.mul_sum]
  ring

/-- 1D maximum pooling operator (`dl-notes2.tex:2044`) for nonempty receptive windows
`[NeZero d]`. -/
@[expose] def maxPoolingOp {d l : ℕ} [NeZero d] (a : Fin l → Fin d → ℕ)
    (x : Fin d → ℝ) : Fin l → ℝ :=
  poolingOp a (fun v ↦ Finset.univ.sup' Finset.univ_nonempty v) x

/-- Function-level definitional identity for `maxPoolingOp`. -/
theorem maxPoolingOp_def {d l : ℕ} [NeZero d] (a : Fin l → Fin d → ℕ) :
    maxPoolingOp a =
      fun x i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ padVec1d x (a i j)) := by
  rfl

/-- Coordinatewise evaluation of `maxPoolingOp`. -/
@[simp, grind =]
theorem maxPoolingOp_apply {d l : ℕ} [NeZero d] (a : Fin l → Fin d → ℕ)
    (x : Fin d → ℝ) (i : Fin l) :
    maxPoolingOp a x i =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ padVec1d x (a i j)) := by rfl

/-- `maxPoolingOp a` is coordinatewise monotone in the input signal `x`. -/
theorem maxPoolingOp_mono {d l : ℕ} [NeZero d] (a : Fin l → Fin d → ℕ)
    {x y : Fin d → ℝ} (hxy : ∀ j : Fin d, x j ≤ y j) (i : Fin l) :
    maxPoolingOp a x i ≤ maxPoolingOp a y i := by
  rw [maxPoolingOp_apply, maxPoolingOp_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
  have hpad : padVec1d x (a i j) ≤ padVec1d y (a i j) := by
    by_cases hk : a i j < d
    · simp only [padVec1d_of_lt _ hk, hxy]
    · simp only [padVec1d_of_ge _ (Nat.not_lt.mp hk), le_rfl]
  exact hpad.trans (Finset.le_sup' (fun j' : Fin d ↦ padVec1d y (a i j')) (Finset.mem_univ j))

/-- Zero-padded 2D matrix lookup returning `A ⟨i, hi⟩ ⟨j, hj⟩` when `i < n` and `j < m`, and `0`
otherwise (`dl-notes2.tex:2059`). -/
@[expose] def padMat2d {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i j : ℕ) : ℝ :=
  if hi : i < n then if hj : j < m then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

/-- Definitional identity for `padMat2d`. -/
theorem padMat2d_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i j : ℕ) :
    padMat2d A i j = if hi : i < n then if hj : j < m then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  rfl

/-- In-bounds evaluation of `padMat2d`. -/
@[simp]
theorem padMat2d_of_lt {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) {i j : ℕ}
    (hi : i < n) (hj : j < m) :
    padMat2d A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [padMat2d, hi, hj]

/-- Out-of-bounds row zero-padding of `padMat2d`. -/
@[simp]
theorem padMat2d_of_ge_left {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) {i : ℕ} (hi : n ≤ i) (j : ℕ) :
    padMat2d A i j = 0 := by
  simp [padMat2d, Nat.not_lt.mpr hi]

/-- Out-of-bounds column zero-padding of `padMat2d`. -/
@[simp]
theorem padMat2d_of_ge_right {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : ℕ) {j : ℕ} (hj : m ≤ j) :
    padMat2d A i j = 0 := by
  by_cases hi : i < n <;> simp [padMat2d, hi, Nat.not_lt.mpr hj]

/-- General 2D discrete convolution operator mapping `M_{n,m}(ℝ)` to `M_{r,s}(ℝ)`
(`dl-notes2.tex:2054-2059`). -/
@[expose] def conv2dOp {n m r s d q : ℕ}
    (a α : Fin r → Fin n → ℕ) (b β : Fin s → Fin m → ℕ)
    (K : Matrix (Fin d) (Fin q) ℝ) (bias : Matrix (Fin r) (Fin s) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin r) (Fin s) ℝ :=
  Matrix.of fun i j ↦
    (∑ h : Fin n, ∑ k : Fin m,
      padMat2d K (α i h) (β j k) * padMat2d A (a i h) (b j k)) + bias i j

/-- Function-level definitional identity for `conv2dOp`. -/
theorem conv2dOp_def {n m r s d q : ℕ}
    (a α : Fin r → Fin n → ℕ) (b β : Fin s → Fin m → ℕ)
    (K : Matrix (Fin d) (Fin q) ℝ) (bias : Matrix (Fin r) (Fin s) ℝ) :
    conv2dOp a α b β K bias =
      fun A ↦ Matrix.of fun i j ↦
        (∑ h : Fin n, ∑ k : Fin m,
          padMat2d K (α i h) (β j k) * padMat2d A (a i h) (b j k)) + bias i j := by rfl

/-- Entrywise evaluation of `conv2dOp`. -/
@[simp, grind =]
theorem conv2dOp_apply {n m r s d q : ℕ}
    (a α : Fin r → Fin n → ℕ) (b β : Fin s → Fin m → ℕ)
    (K : Matrix (Fin d) (Fin q) ℝ) (bias : Matrix (Fin r) (Fin s) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin r) (j : Fin s) :
    conv2dOp a α b β K bias A i j =
      (∑ h : Fin n, ∑ k : Fin m,
        padMat2d K (α i h) (β j k) * padMat2d A (a i h) (b j k)) + bias i j := by rfl

/-- A 2D convolutional layer bundling row/column index schedules, injectivity of `a(i, -)` and
`b(j, -)`, filter matrix `K ∈ M_{d,q}(ℝ)`, and bias matrix `B ∈ M_{r,s}(ℝ)`
(`dl-notes2.tex:2054-2064`). -/
structure Conv2dLayer (n m r s d q : ℕ) where
  /-- Row input index schedule `a(i, h)`. -/
  rowInputIndex : Fin r → Fin n → ℕ
  /-- Column input index schedule `b(j, k)`. -/
  colInputIndex : Fin s → Fin m → ℕ
  /-- Row kernel index schedule `α(i, h)`. -/
  rowKernelIndex : Fin r → Fin n → ℕ
  /-- Column kernel index schedule `β(j, k)`. -/
  colKernelIndex : Fin s → Fin m → ℕ
  /-- Injectivity of `a(i, -)` for each output row `i : Fin r`. -/
  rowInputIndex_injective : ∀ i : Fin r, Function.Injective (rowInputIndex i)
  /-- Injectivity of `b(j, -)` for each output column `j : Fin s`. -/
  colInputIndex_injective : ∀ j : Fin s, Function.Injective (colInputIndex j)
  /-- Filter / kernel matrix `K ∈ M_{d,q}(ℝ)`. -/
  kernel : Matrix (Fin d) (Fin q) ℝ
  /-- Bias matrix `B ∈ M_{r,s}(ℝ)`. -/
  bias : Matrix (Fin r) (Fin s) ℝ

/-- Evaluation map `Matrix (Fin n) (Fin m) ℝ → Matrix (Fin r) (Fin s) ℝ` of a `Conv2dLayer`. -/
@[expose] def Conv2dLayer.eval {n m r s d q : ℕ} (C : Conv2dLayer n m r s d q)
    (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin r) (Fin s) ℝ :=
  conv2dOp C.rowInputIndex C.rowKernelIndex C.colInputIndex C.colKernelIndex C.kernel C.bias A

/-- Definitional identity for `Conv2dLayer.eval`. -/
theorem Conv2dLayer.eval_def {n m r s d q : ℕ} (C : Conv2dLayer n m r s d q) :
    C.eval =
      conv2dOp C.rowInputIndex C.rowKernelIndex C.colInputIndex C.colKernelIndex
        C.kernel C.bias := by rfl

/-- Entrywise evaluation of `Conv2dLayer.eval`. -/
@[simp, grind =]
theorem Conv2dLayer.eval_apply {n m r s d q : ℕ} (C : Conv2dLayer n m r s d q)
    (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin r) (j : Fin s) :
    C.eval A i j =
      (∑ h : Fin n, ∑ k : Fin m,
        padMat2d C.kernel (C.rowKernelIndex i h) (C.colKernelIndex j k) *
          padMat2d A (C.rowInputIndex i h) (C.colInputIndex j k)) + C.bias i j := by rfl

/-- Canonical matrix flattening equivalence `Matrix (Fin n) (Fin m) ℝ ≃ (Fin (n * m) → ℝ)` via
`finProdFinEquiv` (`dl-notes2.tex:2062`). -/
@[expose] def flattenMatrixEquiv (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ ≃ (Fin (n * m) → ℝ) where
  toFun := flattenImage
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  left_inv A := by ext i j; simp
  right_inv v := by
    ext k
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp

/-- Flattens a matrix `A : Matrix (Fin n) (Fin m) ℝ` into `Fin (n * m) → ℝ`. -/
@[expose] def flattenMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Fin (n * m) → ℝ :=
  flattenMatrixEquiv n m A

/-- Definitional identity for `flattenMatrix`. -/
theorem flattenMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    flattenMatrix A = flattenImage A := by rfl

/-- Entrywise evaluation of `flattenMatrix` at `finProdFinEquiv (i, j)`. -/
@[simp, grind =]
theorem flattenMatrix_finProdFinEquiv {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    flattenMatrix A (finProdFinEquiv (i, j)) = A i j := by
  simp only [flattenMatrix, flattenMatrixEquiv, Equiv.coe_fn_mk, flattenImage_finProdFinEquiv]

private def encodeIdx2d (n m r c : ℕ) : ℕ :=
  if hr : r < n then
    if hc : c < m then (finProdFinEquiv (⟨r, hr⟩, ⟨c, hc⟩)).1
    else n * m + Nat.pair r c
  else n * m + Nat.pair r c

private lemma encodeIdx2d_injective (n m : ℕ) :
    Function.Injective (fun p : ℕ × ℕ ↦ encodeIdx2d n m p.1 p.2) := by
  rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
  by_cases hr₁ : r₁ < n <;> by_cases hc₁ : c₁ < m <;>
    by_cases hr₂ : r₂ < n <;> by_cases hc₂ : c₂ < m <;>
    simp only [encodeIdx2d, hr₁, hc₁, hr₂, hc₂, ↓reduceDIte] at h
  · have hp := finProdFinEquiv.injective (Fin.ext h)
    exact Prod.ext (congrArg Fin.val (Prod.mk.inj hp).1) (congrArg Fin.val (Prod.mk.inj hp).2)
  all_goals
    first
    | exact False.elim (by have hlt := (finProdFinEquiv (⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩)).isLt; omega)
    | exact False.elim (by have hlt := (finProdFinEquiv (⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩)).isLt; omega)
    | (have hp := Nat.pair_eq_pair.mp (Nat.add_left_cancel h); exact Prod.ext hp.1 hp.2)

private lemma padVec1d_flattenMatrix_encodeIdx2d {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (r c : ℕ) :
    padVec1d (flattenMatrix A) (encodeIdx2d n m r c) = padMat2d A r c := by
  dsimp only [encodeIdx2d]
  split_ifs with hr hc
  · have hlt : (finProdFinEquiv (⟨r, hr⟩, ⟨c, hc⟩)).1 < n * m :=
      (finProdFinEquiv (⟨r, hr⟩, ⟨c, hc⟩)).isLt
    rw [padVec1d_of_lt _ hlt, padMat2d_of_lt _ hr hc]
    exact flattenMatrix_finProdFinEquiv A ⟨r, hr⟩ ⟨c, hc⟩
  · rw [padVec1d_of_ge _ (Nat.le_add_right _ _), padMat2d_of_ge_right _ _ (Nat.not_lt.mp hc)]
  · rw [padVec1d_of_ge _ (Nat.le_add_right _ _), padMat2d_of_ge_left _ (Nat.not_lt.mp hr) _]

/-- Canonical reduction mapping a 2D convolutional layer `Conv2dLayer n m r s d q` to a 1D
convolutional layer `Conv1dLayer (n * m) (r * s) (d * q)` via `finProdFinEquiv`, preserving
injectivity of the input index schedules (`dl-notes2.tex:2061-2064`). -/
def conv2dToConv1d {n m r s d q : ℕ} (C : Conv2dLayer n m r s d q) :
    Conv1dLayer (n * m) (r * s) (d * q) where
  inputIndex idx jdx :=
    encodeIdx2d n m
      (C.rowInputIndex (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm jdx).1)
      (C.colInputIndex (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm jdx).2)
  kernelIndex idx jdx :=
    encodeIdx2d d q
      (C.rowKernelIndex (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm jdx).1)
      (C.colKernelIndex (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm jdx).2)
  inputIndex_injective idx jdx₁ jdx₂ h := by
    have hp := encodeIdx2d_injective n m
      (a₁ := (C.rowInputIndex (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm jdx₁).1,
              C.colInputIndex (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm jdx₁).2))
      (a₂ := (C.rowInputIndex (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm jdx₂).1,
              C.colInputIndex (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm jdx₂).2)) h
    have hp1 := Prod.mk.inj hp
    have hr := C.rowInputIndex_injective (finProdFinEquiv.symm idx).1 hp1.1
    have hc := C.colInputIndex_injective (finProdFinEquiv.symm idx).2 hp1.2
    exact finProdFinEquiv.symm.injective (Prod.ext hr hc)
  kernel := flattenMatrix C.kernel
  bias := flattenMatrix C.bias

/-- Associated weight vector `w ∈ ℝ^{d * q + r * s}` of a `Conv2dLayer n m r s d q`, defined as the
weight vector of its associated 1D convolutional layer (`dl-notes2.tex:2063`). -/
def Conv2dLayer.weights {n m r s d q : ℕ} (C : Conv2dLayer n m r s d q) :
    Fin (d * q + r * s) → ℝ :=
  (conv2dToConv1d C).weights

/-- Definitional identity for `Conv2dLayer.weights`. -/
theorem Conv2dLayer.weights_def {n m r s d q : ℕ} (C : Conv2dLayer n m r s d q) :
    C.weights = (conv2dToConv1d C).weights := by rfl

/-- Flattening the output of a 2D convolutional layer `C.eval A` commutes identically with
evaluating `conv2dToConv1d C` on `flattenMatrix A` (`dl-notes2.tex:2061-2064`). -/
theorem flattenMatrix_conv2dLayer_eval {n m r s d q : ℕ}
    (C : Conv2dLayer n m r s d q) (A : Matrix (Fin n) (Fin m) ℝ) :
    flattenMatrix (C.eval A) = (conv2dToConv1d C).eval (flattenMatrix A) := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [flattenMatrix_finProdFinEquiv, Conv2dLayer.eval_apply, Conv1dLayer.eval_apply]
  simp only [conv2dToConv1d, Equiv.symm_apply_apply, flattenMatrix_finProdFinEquiv]
  congr 1
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Equiv.symm_apply_apply, padVec1d_flattenMatrix_encodeIdx2d]

/-- Recovery of `C.eval A` from `(conv2dToConv1d C).eval (flattenMatrix A)` via
`(flattenMatrixEquiv r s).symm`. -/
theorem conv2dLayer_eval_eq_symm_flatten {n m r s d q : ℕ}
    (C : Conv2dLayer n m r s d q) (A : Matrix (Fin n) (Fin m) ℝ) :
    C.eval A = (flattenMatrixEquiv r s).symm ((conv2dToConv1d C).eval (flattenMatrix A)) := by
  rw [← flattenMatrix_conv2dLayer_eval]
  exact ((flattenMatrixEquiv r s).symm_apply_apply (C.eval A)).symm

/-- An activation function `σ : ℝ → ℝ` is either a bounded, non-constant continuous function or
`NeuralNetwork.relu` (`dl-notes2.tex:2077`). -/
def IsActivationFunction (σ : ℝ → ℝ) : Prop :=
  (Continuous σ ∧ (∃ B : ℝ, ∀ x : ℝ, |σ x| ≤ B) ∧ (∃ x₁ x₂ : ℝ, σ x₁ ≠ σ x₂)) ∨
    σ = NeuralNetwork.relu

/-- Definitional characterization of `IsActivationFunction`. -/
@[simp]
theorem isActivationFunction_iff (σ : ℝ → ℝ) :
    IsActivationFunction σ ↔
      (Continuous σ ∧ (∃ B : ℝ, ∀ x : ℝ, |σ x| ≤ B) ∧ (∃ x₁ x₂ : ℝ, σ x₁ ≠ σ x₂)) ∨
        σ = NeuralNetwork.relu := by rfl

/-- `NeuralNetwork.relu` is an activation function (`dl-notes2.tex:2077`). -/
theorem isActivationFunction_relu : IsActivationFunction NeuralNetwork.relu :=
  Or.inr rfl

/-- A `σ`-multilayer perceptron (`σ`-MLP) from `ℝ^{N₀}` to `ℝ^{N_L}` (`L ≥ 1` layers): a sequence
of `L - 1` hidden layers `x ↦ σ (A_i x)` followed by an affine output layer `G`
(`dl-notes2.tex:2083-2084`). -/
inductive SigmaMlp (σ : ℝ → ℝ) : ℕ → ℕ → Type where
  /-- Single affine output layer `G : ℝ^n → ℝ^m` (`L = 1`). -/
  | output {n m : ℕ} (G : NeuralNetwork.AffineLayer n m) : SigmaMlp σ n m
  /-- Prepending an affine hidden layer `x ↦ σ (A x)` before `rest`. -/
  | hidden {n k m : ℕ} (A : NeuralNetwork.AffineLayer n k) (rest : SigmaMlp σ k m) :
      SigmaMlp σ n m

/-- Number of layers `L ≥ 1` of a `SigmaMlp`. -/
@[expose] def SigmaMlp.length {σ : ℝ → ℝ} : {n m : ℕ} → SigmaMlp σ n m → ℕ
  | _, _, .output _ => 1
  | _, _, .hidden _ rest => rest.length + 1

/-- Every `SigmaMlp` has at least one layer (`1 ≤ M.length`). -/
theorem SigmaMlp.one_le_length {σ : ℝ → ℝ} {n m : ℕ} (M : SigmaMlp σ n m) : 1 ≤ M.length := by
  cases M with
  | output _ => exact le_rfl
  | hidden _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Forward evaluation `(Fin n → ℝ) → (Fin m → ℝ)` of a `SigmaMlp`. -/
@[expose] def SigmaMlp.eval {σ : ℝ → ℝ} : {n m : ℕ} → SigmaMlp σ n m → (Fin n → ℝ) → (Fin m → ℝ)
  | _, _, .output G, x => G.eval x
  | _, _, .hidden A rest, x => rest.eval (NeuralNetwork.multidimAct σ (A.eval x))

/-- Evaluation of `SigmaMlp.output G` equals `G.eval`. -/
@[simp, grind =]
theorem SigmaMlp.eval_output {σ : ℝ → ℝ} {n m : ℕ}
    (G : NeuralNetwork.AffineLayer n m) (x : Fin n → ℝ) :
    (SigmaMlp.output (σ := σ) G).eval x = G.eval x := rfl

/-- Evaluation of `SigmaMlp.hidden A rest`. -/
@[simp, grind =]
theorem SigmaMlp.eval_hidden {σ : ℝ → ℝ} {n k m : ℕ}
    (A : NeuralNetwork.AffineLayer n k) (rest : SigmaMlp σ k m) (x : Fin n → ℝ) :
    (SigmaMlp.hidden A rest).eval x = rest.eval (NeuralNetwork.multidimAct σ (A.eval x)) := rfl

/-- Total parameter count of a `SigmaMlp`. -/
@[expose] def SigmaMlp.paramCount {σ : ℝ → ℝ} : {n m : ℕ} → SigmaMlp σ n m → ℕ
  | _, _, .output (n := n) (m := m) _ => m * n + m
  | _, _, .hidden (n := n) (k := k) _ rest => (k * n + k) + rest.paramCount

/-- Concatenated weight vector `w_F ∈ ℝ^{M.paramCount}` of a `SigmaMlp` (`dl-notes2.tex:2087`). -/
@[expose] def SigmaMlp.weights {σ : ℝ → ℝ} :
    {n m : ℕ} → (M : SigmaMlp σ n m) → Fin M.paramCount → ℝ
  | n, m, .output G => affineLayerEquivWeights n m G
  | n, _, .hidden (k := k) A rest => Fin.addCases (affineLayerEquivWeights n k A) rest.weights

/-- Convert a `SigmaMlp σ n m` to its underlying `NeuralNetwork.ANNChain n m`. -/
@[expose] def SigmaMlp.toANNChain {σ : ℝ → ℝ} :
    {n m : ℕ} → SigmaMlp σ n m → NeuralNetwork.ANNChain n m
  | _, _, .output G => NeuralNetwork.ANNChain.single G
  | _, _, .hidden A rest => NeuralNetwork.ANNChain.cons A rest.toANNChain

/-- Convert a `SigmaMlp σ n m` to a canonical `NeuralNetwork.ANN`. -/
@[expose] def SigmaMlp.toANN {σ : ℝ → ℝ} {n m : ℕ} (M : SigmaMlp σ n m) : NeuralNetwork.ANN :=
  ⟨n, m, M.toANNChain⟩

/-- Input dimension of `M.toANN` is `n`. -/
@[simp, grind =]
theorem SigmaMlp.inDim_toANN {σ : ℝ → ℝ} {n m : ℕ} (M : SigmaMlp σ n m) : M.toANN.inDim = n := rfl

/-- Output dimension of `M.toANN` is `m`. -/
@[simp, grind =]
theorem SigmaMlp.outDim_toANN {σ : ℝ → ℝ} {n m : ℕ} (M : SigmaMlp σ n m) : M.toANN.outDim = m := rfl

/-- `M.toANN.realize σ` coincides identically with `M.eval`. -/
@[simp, grind =]
theorem SigmaMlp.realize_toANN {σ : ℝ → ℝ} {n m : ℕ} (M : SigmaMlp σ n m) (x : Fin n → ℝ) :
    M.toANN.realize σ x = M.eval x := by
  induction M with
  | output G => rfl
  | hidden A rest ih =>
    simp only [SigmaMlp.toANN, SigmaMlp.toANNChain, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, SigmaMlp.eval_hidden] at ih ⊢
    rw [ih]

/-- Hidden layer of a `σ`-CNN (`dl-notes2.tex:2085`): either a weight-free pooling layer, an
activated affine layer `σ ∘ A`, or an activated 1D convolutional layer `σ ∘ C`. -/
inductive CnnHiddenLayer (n k : ℕ) where
  /-- Weight-free pooling layer `x ↦ poolingOp a φ x`. -/
  | pooling (inputIndex : Fin k → Fin n → ℕ) (poolFn : (Fin n → ℝ) → ℝ) :
      CnnHiddenLayer n k
  /-- Activated affine hidden layer `x ↦ σ (A.eval x)`. -/
  | affine (layer : NeuralNetwork.AffineLayer n k) : CnnHiddenLayer n k
  /-- Activated 1D convolutional hidden layer `x ↦ σ (C.eval x)`. -/
  | conv1d {r : ℕ} (layer : Conv1dLayer n k r) : CnnHiddenLayer n k

/-- Forward evaluation `(Fin n → ℝ) → (Fin k → ℝ)` of a `CnnHiddenLayer` with activation `σ`. -/
@[expose] def CnnHiddenLayer.eval (σ : ℝ → ℝ) {n k : ℕ} :
    CnnHiddenLayer n k → (Fin n → ℝ) → (Fin k → ℝ)
  | .pooling a φ, x => poolingOp a φ x
  | .affine A, x => NeuralNetwork.multidimAct σ (A.eval x)
  | .conv1d C, x => NeuralNetwork.multidimAct σ (C.eval x)

/-- Trainable parameter count of a `CnnHiddenLayer` (`0` for pooling layers). -/
@[expose] def CnnHiddenLayer.paramCount {n k : ℕ} : CnnHiddenLayer n k → ℕ
  | .pooling _ _ => 0
  | .affine _ => k * n + k
  | .conv1d (r := r) _ => r + k

/-- Trainable weight vector of a `CnnHiddenLayer`. -/
@[expose] def CnnHiddenLayer.weights {n k : ℕ} : (H : CnnHiddenLayer n k) → Fin H.paramCount → ℝ
  | .pooling _ _ => 0
  | .affine A => affineLayerEquivWeights n k A
  | .conv1d C => C.weights

/-- A `σ`-convolutional neural network (`σ`-CNN) from `ℝ^{N₀}` to `ℝ^{N_L}` (`L ≥ 1` layers):
a sequence of `L - 1` CNN hidden layers (pooling, `σ ∘ affine`, or `σ ∘ conv1d`) followed by an
affine output layer `G` (`dl-notes2.tex:2085-2086`). -/
inductive SigmaCnn (σ : ℝ → ℝ) : ℕ → ℕ → Type where
  /-- Single affine output layer `G : ℝ^n → ℝ^m` (`L = 1`). -/
  | output {n m : ℕ} (G : NeuralNetwork.AffineLayer n m) : SigmaCnn σ n m
  /-- Prepending a CNN hidden layer `H` before `rest`. -/
  | hidden {n k m : ℕ} (H : CnnHiddenLayer n k) (rest : SigmaCnn σ k m) : SigmaCnn σ n m

/-- Number of layers `L ≥ 1` of a `SigmaCnn`. -/
@[expose] def SigmaCnn.length {σ : ℝ → ℝ} : {n m : ℕ} → SigmaCnn σ n m → ℕ
  | _, _, .output _ => 1
  | _, _, .hidden _ rest => rest.length + 1

/-- Every `SigmaCnn` has at least one layer (`1 ≤ C.length`). -/
theorem SigmaCnn.one_le_length {σ : ℝ → ℝ} {n m : ℕ} (C : SigmaCnn σ n m) : 1 ≤ C.length := by
  cases C with
  | output _ => exact le_rfl
  | hidden _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Forward evaluation `(Fin n → ℝ) → (Fin m → ℝ)` of a `SigmaCnn`. -/
@[expose] def SigmaCnn.eval {σ : ℝ → ℝ} : {n m : ℕ} → SigmaCnn σ n m → (Fin n → ℝ) → (Fin m → ℝ)
  | _, _, .output G, x => G.eval x
  | _, _, .hidden H rest, x => rest.eval (H.eval σ x)

/-- Evaluation of `SigmaCnn.output G` equals `G.eval`. -/
@[simp, grind =]
theorem SigmaCnn.eval_output {σ : ℝ → ℝ} {n m : ℕ}
    (G : NeuralNetwork.AffineLayer n m) (x : Fin n → ℝ) :
    (SigmaCnn.output (σ := σ) G).eval x = G.eval x := rfl

/-- Evaluation of `SigmaCnn.hidden H rest`. -/
@[simp, grind =]
theorem SigmaCnn.eval_hidden {σ : ℝ → ℝ} {n k m : ℕ}
    (H : CnnHiddenLayer n k) (rest : SigmaCnn σ k m) (x : Fin n → ℝ) :
    (SigmaCnn.hidden H rest).eval x = rest.eval (H.eval σ x) := rfl

/-- Total trainable parameter count of a `SigmaCnn`. -/
@[expose] def SigmaCnn.paramCount {σ : ℝ → ℝ} : {n m : ℕ} → SigmaCnn σ n m → ℕ
  | _, _, .output (n := n) (m := m) _ => m * n + m
  | _, _, .hidden H rest => H.paramCount + rest.paramCount

/-- Concatenated weight vector `w_F ∈ ℝ^{C.paramCount}` of a `SigmaCnn` (`dl-notes2.tex:2087`). -/
@[expose] def SigmaCnn.weights {σ : ℝ → ℝ} :
    {n m : ℕ} → (C : SigmaCnn σ n m) → Fin C.paramCount → ℝ
  | n, m, .output G => affineLayerEquivWeights n m G
  | _, _, .hidden H rest => Fin.addCases H.weights rest.weights

/-- Every `SigmaMlp` embeds into `SigmaCnn` with identical forward evaluation and parameter
count. -/
@[expose] def SigmaMlp.toSigmaCnn {σ : ℝ → ℝ} : {n m : ℕ} → SigmaMlp σ n m → SigmaCnn σ n m
  | _, _, .output G => SigmaCnn.output G
  | _, _, .hidden A rest => SigmaCnn.hidden (.affine A) rest.toSigmaCnn

/-- `M.toSigmaCnn` preserves forward evaluation. -/
@[simp, grind =]
theorem SigmaMlp.eval_toSigmaCnn {σ : ℝ → ℝ} {n m : ℕ} (M : SigmaMlp σ n m) (x : Fin n → ℝ) :
    M.toSigmaCnn.eval x = M.eval x := by
  induction M with
  | output _ => rfl
  | hidden _ _ ih => simp [SigmaMlp.toSigmaCnn, CnnHiddenLayer.eval, ih]

/-- Score function `s(x, w) = F(w)(x)` associated to a parameterized network family
`w ↦ F(w)` (`dl-notes2.tex:2097-2098`). -/
@[expose] def networkScore {d p C : ℕ} (F : (Fin p → ℝ) → (Fin d → ℝ) → (Fin C → ℝ))
    (x : Fin d → ℝ) (w : Fin p → ℝ) : Fin C → ℝ :=
  F w x

/-- Function-level definitional identity for `networkScore`. -/
theorem networkScore_def {d p C : ℕ} (F : (Fin p → ℝ) → (Fin d → ℝ) → (Fin C → ℝ)) :
    networkScore F = fun x w ↦ F w x := by rfl

/-- Pointwise evaluation formula for `networkScore`. -/
@[simp, grind =]
theorem networkScore_apply {d p C : ℕ} (F : (Fin p → ℝ) → (Fin d → ℝ) → (Fin C → ℝ))
    (x : Fin d → ℝ) (w : Fin p → ℝ) :
    networkScore F x w = F w x := by rfl

/-! ## Appendix D: Hornik Spike Function and Universal Approximation -/

/-- Hornik's ReLU spike function
`r(x) = relu(x - a) - 2 * relu(x) + relu(x + a)` (`dl-notes2.tex:2109-2110`). -/
@[expose] def hornikSpike (a x : ℝ) : ℝ :=
  NeuralNetwork.relu (x - a) - 2 * NeuralNetwork.relu x + NeuralNetwork.relu (x + a)

/-- Function-level definitional identity for `hornikSpike`. -/
theorem hornikSpike_def (a : ℝ) :
    hornikSpike a =
      fun x ↦ NeuralNetwork.relu (x - a) - 2 * NeuralNetwork.relu x + NeuralNetwork.relu (x + a) :=
  by rfl

/-- Pointwise evaluation formula for `hornikSpike`. -/
@[simp, grind =]
theorem hornikSpike_apply (a x : ℝ) :
    hornikSpike a x =
      NeuralNetwork.relu (x - a) - 2 * NeuralNetwork.relu x + NeuralNetwork.relu (x + a) := by
  rfl

/-- `hornikSpike a` is continuous on `ℝ` for every `a : ℝ`. -/
theorem continuous_hornikSpike (a : ℝ) : Continuous (hornikSpike a) := by
  unfold hornikSpike
  exact ((NeuralNetwork.continuous_relu.comp (continuous_id.sub continuous_const)).sub
    (continuous_const.mul NeuralNetwork.continuous_relu)).add
    (NeuralNetwork.continuous_relu.comp (continuous_id.add continuous_const))

/-- At `x = 0`, `hornikSpike a 0 = |a|`. -/
theorem hornikSpike_zero (a : ℝ) : hornikSpike a 0 = |a| := by
  rw [hornikSpike_apply, zero_sub, NeuralNetwork.relu_zero, mul_zero, sub_zero, zero_add]
  rcases le_total 0 a with ha | ha
  · rw [NeuralNetwork.relu_eq_zero_of_nonpos (neg_nonpos.mpr ha),
      NeuralNetwork.relu_eq_self_of_nonneg ha, zero_add, abs_of_nonneg ha]
  · rw [NeuralNetwork.relu_eq_self_of_nonneg (neg_nonneg.mpr ha),
      NeuralNetwork.relu_eq_zero_of_nonpos ha, add_zero, abs_of_nonpos ha]

/-- `hornikSpike a` vanishes identically outside `(-|a|, |a|)`: if `|a| ≤ |x|`, then
`hornikSpike a x = 0`. -/
theorem hornikSpike_of_abs_le {a x : ℝ} (hx : |a| ≤ |x|) : hornikSpike a x = 0 := by
  rw [hornikSpike_apply]
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    obtain ⟨ha1, ha2⟩ := abs_le.mp hx
    rw [NeuralNetwork.relu_eq_self_of_nonneg (by linarith),
      NeuralNetwork.relu_eq_self_of_nonneg hx0,
      NeuralNetwork.relu_eq_self_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonpos hx0] at hx
    obtain ⟨ha1, ha2⟩ := abs_le.mp hx
    rw [NeuralNetwork.relu_eq_zero_of_nonpos (by linarith),
      NeuralNetwork.relu_eq_zero_of_nonpos hx0,
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith)]
    ring

/-- Global uniform bound `|hornikSpike a x| ≤ |a|` for all `a, x : ℝ`. -/
theorem abs_hornikSpike_le (a x : ℝ) : |hornikSpike a x| ≤ |a| := by
  rcases le_or_gt |a| |x| with hge | hlt
  · rw [hornikSpike_of_abs_le hge, abs_zero]
    exact abs_nonneg a
  · rw [hornikSpike_apply]
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha] at hlt ⊢
      obtain ⟨hx1, hx2⟩ := abs_lt.mp hlt
      have h1 : NeuralNetwork.relu (x - a) = 0 :=
        NeuralNetwork.relu_eq_zero_of_nonpos (by linarith)
      have h2 : NeuralNetwork.relu (x + a) = x + a :=
        NeuralNetwork.relu_eq_self_of_nonneg (by linarith)
      rw [h1, h2]
      rcases le_total 0 x with hx0 | hx0
      · rw [NeuralNetwork.relu_eq_self_of_nonneg hx0]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [NeuralNetwork.relu_eq_zero_of_nonpos hx0]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos ha] at hlt ⊢
      obtain ⟨hx1, hx2⟩ := abs_lt.mp hlt
      have h1 : NeuralNetwork.relu (x - a) = x - a :=
        NeuralNetwork.relu_eq_self_of_nonneg (by linarith)
      have h2 : NeuralNetwork.relu (x + a) = 0 :=
        NeuralNetwork.relu_eq_zero_of_nonpos (by linarith)
      rw [h1, h2]
      rcases le_total 0 x with hx0 | hx0
      · rw [NeuralNetwork.relu_eq_self_of_nonneg hx0]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [NeuralNetwork.relu_eq_zero_of_nonpos hx0]
        exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For every `a ≠ 0`, `hornikSpike a` is bounded, continuous, and non-constant, hence satisfies
`IsActivationFunction` (`dl-notes2.tex:2110`). -/
theorem isActivationFunction_hornikSpike {a : ℝ} (ha : a ≠ 0) :
    IsActivationFunction (hornikSpike a) := by
  refine Or.inl ⟨continuous_hornikSpike a, ⟨|a|, abs_hornikSpike_le a⟩, ⟨0, |a|, ?_⟩⟩
  rw [hornikSpike_zero, hornikSpike_of_abs_le (by simp)]
  exact (abs_pos.mpr ha).ne'

private theorem not_isPolynomialFun_of_bounded_nonconst {σ : ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x : ℝ, |σ x| ≤ B) (hnc : ∃ x₁ x₂ : ℝ, σ x₁ ≠ σ x₂) :
    ¬ NeuralNetwork.IsPolynomialFun σ := by
  rintro ⟨p, hp⟩
  rcases hbdd with ⟨B, hB⟩
  rcases hnc with ⟨x₁, x₂, hne⟩
  have hdeg_pos : 0 < p.natDegree := by
    by_contra h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    apply hne
    rw [← hp x₁, ← hp x₂, hc, Polynomial.eval_C, Polynomial.eval_C]
  have hdeg : (0 : WithBot ℕ) < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos
  have htend := Polynomial.tendsto_abv_atTop (abv := abs) p hdeg Filter.tendsto_abs_atTop_atTop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop B))
  have h1 := hM (max M 0) (le_max_left M 0)
  have h2 := hB (max M 0)
  rw [hp (max M 0)] at h1
  linarith

/-- For every `a ≠ 0`, `hornikSpike a` is not a polynomial function. -/
theorem not_isPolynomialFun_hornikSpike {a : ℝ} (ha : a ≠ 0) :
    ¬ NeuralNetwork.IsPolynomialFun (hornikSpike a) :=
  not_isPolynomialFun_of_bounded_nonconst ⟨|a|, abs_hornikSpike_le a⟩
    ⟨0, |a|, by rw [hornikSpike_zero, hornikSpike_of_abs_le (by simp)]; exact (abs_pos.mpr ha).ne'⟩

/-- `NeuralNetwork.relu` is not a polynomial function. -/
theorem not_isPolynomialFun_relu : ¬ NeuralNetwork.IsPolynomialFun NeuralNetwork.relu := by
  rintro ⟨p, hp⟩
  have hroots : ∀ x ∈ Set.Iic (0 : ℝ), Polynomial.IsRoot p x := fun x hx ↦ by
    rw [Polynomial.IsRoot.def, hp x, NeuralNetwork.relu_eq_zero_of_nonpos hx]
  have hinf : {x : ℝ | Polynomial.IsRoot p x}.Infinite :=
    (Set.Iic_infinite (0 : ℝ)).mono fun x hx ↦ hroots x hx
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  have h1 := hp 1
  rw [hp0, Polynomial.eval_zero, NeuralNetwork.relu_eq_self_of_nonneg zero_le_one] at h1
  norm_num at h1

/-- Every activation function `σ` in the sense of Appendix C is continuous and non-polynomial. -/
theorem IsActivationFunction.continuous_and_not_isPolynomialFun {σ : ℝ → ℝ}
    (hσ : IsActivationFunction σ) :
    Continuous σ ∧ ¬ NeuralNetwork.IsPolynomialFun σ := by
  rcases hσ with ⟨hcont, hbdd, hnc⟩ | rfl
  · exact ⟨hcont, not_isPolynomialFun_of_bounded_nonconst hbdd hnc⟩
  · exact ⟨NeuralNetwork.continuous_relu, not_isPolynomialFun_relu⟩

/-- **Universal Approximation Theorem for scalar-output `σ`-MLPs (`dl-notes2.tex:2105-2111`)**:
for any activation function `σ`, input dimension `n : ℕ`, compact subset
`K ⊆ EuclideanSpace ℝ (Fin n)`, function `f : EuclideanSpace ℝ (Fin n) → ℝ` continuous on `K`,
and `ε > 0`, there exists a single-hidden-layer `SigmaMlp σ n 1` uniformly approximating `f`
within `ε` on `K`. -/
theorem universal_approximation_sigmaMlp {σ : ℝ → ℝ} (hσ : IsActivationFunction σ)
    (n : ℕ) {K : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ M : SigmaMlp σ n 1, ∀ x ∈ K, |M.eval x.ofLp 0 - f x| < ε := by
  obtain ⟨hcont, hnotpoly⟩ := hσ.continuous_and_not_isPolynomialFun
  obtain ⟨N, W₁, b₁, w₂, b₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_approx_compact_of_not_polynomial
      hcont hnotpoly hK hf hε
  let M : SigmaMlp σ n 1 :=
    SigmaMlp.hidden ⟨W₁, b₁⟩ (SigmaMlp.output ⟨Matrix.of fun _ j ↦ w₂ j, fun _ ↦ b₂⟩)
  refine ⟨M, fun x hx ↦ ?_⟩
  have heval : M.eval x.ofLp 0 =
      (NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ rfl rfl x := by
    rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer]
    simp [M, SigmaMlp.eval_hidden, SigmaMlp.eval_output, NeuralNetwork.AffineLayer.eval_def,
      Matrix.mulVec, dotProduct]
  rw [heval]
  exact happrox x hx

/-- **Vector-valued Universal Approximation Theorem for `σ`-MLPs (`dl-notes2.tex:2115`)**:
for any activation function `σ`, dimensions `n m : ℕ`, compact `K ⊆ EuclideanSpace ℝ (Fin n)`,
componentwise continuous map `f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)`, and `ε > 0`, there
exists a single-hidden-layer `SigmaMlp σ n m` approximating `f` uniformly within `ε` on `K` both
in `ℓ²` norm and in every coordinate. -/
theorem universal_approximation_sigmaMlp_multi {σ : ℝ → ℝ} (hσ : IsActivationFunction σ)
    (n m : ℕ) {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {ε : ℝ}
    (hK : IsCompact K) (hf : ∀ j : Fin m, ContinuousOn (fun x ↦ f x j) K) (hε : 0 < ε) :
    ∃ M : SigmaMlp σ n m, ∀ x ∈ K,
      ‖WithLp.toLp 2 (M.eval x.ofLp) - WithLp.toLp 2 (f x)‖ < ε ∧
      ∀ j : Fin m, |M.eval x.ofLp j - f x j| < ε := by
  obtain ⟨hcont, hnotpoly⟩ := hσ.continuous_and_not_isPolynomialFun
  obtain ⟨N, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      hcont hnotpoly hK hf hε
  let M : SigmaMlp σ n m := SigmaMlp.hidden ⟨W₁, b₁⟩ (SigmaMlp.output ⟨W₂, 0⟩)
  refine ⟨M, fun x hx ↦ ?_⟩
  have heval : ∀ j : Fin m, M.eval x.ofLp j =
      (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x.ofLp j := fun j ↦ by
    simp [M, SigmaMlp.eval_hidden, SigmaMlp.eval_output, NeuralNetwork.AffineLayer.eval_def,
      NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply, Matrix.mulVec, dotProduct]
  have hvec : WithLp.toLp 2 (M.eval x.ofLp) =
      WithLp.toLp 2
        (fun j : Fin m ↦ (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x.ofLp j) :=
    PiLp.ext fun j ↦ heval j
  rw [hvec]
  simpa only [heval] using happrox x hx

/-- Concrete universal approximation specialization for Hornik's unit spike activation
`hornikSpike 1`. -/
theorem universal_approximation_hornikSpike_one
    (n : ℕ) {K : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ M : SigmaMlp (hornikSpike 1) n 1, ∀ x ∈ K, |M.eval x.ofLp 0 - f x| < ε :=
  universal_approximation_sigmaMlp (isActivationFunction_hornikSpike one_ne_zero) n hK hf hε

end Papers.arxiv_2305_05601

end
