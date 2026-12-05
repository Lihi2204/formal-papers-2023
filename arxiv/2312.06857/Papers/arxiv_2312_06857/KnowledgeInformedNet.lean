module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Lukashevich, Ivan Tyukin, Nikolay
   Brilliantov, "Knowledge-Informed Neuro-Integrators for Aggregation Kinetics",
   arXiv:2312.06857 (v1), https://arxiv.org/abs/2312.06857. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Knowledge-Informed Parametrizing Networks, Coordinate Scaling, and Training Losses

This module formalizes the endogenous coordinate and parameter transformations, ReLU parametrizing
neural networks, alternating-derivative physics priors, and integral training losses developed for
knowledge-informed neuro-integrators of aggregation kinetics in `arXiv:2312.06857v1`:

1. **Endogenous logarithmic cutoff scaling and inverse reconstruction**: `logCutoffTransform` and
   `expCutoffInverse`, their `max` representations, monotonicity, positivity and cutoff bounds,
   exact round-trip identities above the cutoff, Lipschitz continuity on bounded-above log domains,
   and log-to-linear approximation error propagation.
2. **One-neuron and two-neuron ReLU parametrizing networks**: `reluParamNet1` and `reluParamNet2`
   built as concrete `NeuralNetwork.ANN` instances via `ANN.singleHiddenLayer1D`, their two-segment
   and three-segment piecewise-linear realizations under `relu`, exact inclusion of the one-neuron
   family in the two-neuron family, and strict expressivity separation.
3. **Bijective parameter transformations and alternating-sign derivatives**: `transformW`,
   `restoreW`, `transformB`, `restoreB`, bundled bijections `transformWEquiv` and
   `transformBOrderIso` on `(0, ∞)`, and `HasAlternatingThreeDerivsOn` verified for both sublinear
   power laws `t ↦ c * t ^ γ` (`0 < γ < 1`) on `(0, ∞)` and logarithmic profiles
   `t ↦ c * log (1 + α * t)` on `[0, ∞)`.
4. **Knowledge-informed derivative-penalty and supervised data-fit losses**: `derivPenaltyLoss` and
   `dataFitLoss` defined via interval integrals, their nonnegativity, exact-zero characterizations
   under smoothness/continuity, and vanishing of `derivPenaltyLoss` on trajectories satisfying
   `HasAlternatingThreeDerivsOn`.

## Main declarations

* `Papers.arxiv_2312_06857.logCutoffTransform`, `Papers.arxiv_2312_06857.expCutoffInverse`,
  `Papers.arxiv_2312_06857.expCutoffInverse_logCutoffTransform`,
  `Papers.arxiv_2312_06857.abs_expCutoffInverse_sub_le`,
  `Papers.arxiv_2312_06857.abs_expCutoffInverse_sub_le_of_log_error`
* `Papers.arxiv_2312_06857.reluParamNet1`, `Papers.arxiv_2312_06857.realize_reluParamNet1`,
  `Papers.arxiv_2312_06857.reluParamNet2`, `Papers.arxiv_2312_06857.realize_reluParamNet2`,
  `Papers.arxiv_2312_06857.realize_reluParamNet2_zero_right`,
  `Papers.arxiv_2312_06857.exists_reluParamNet2_not_eq_reluParamNet1`
* `Papers.arxiv_2312_06857.transformW`, `Papers.arxiv_2312_06857.restoreW`,
  `Papers.arxiv_2312_06857.transformWEquiv`, `Papers.arxiv_2312_06857.transformB`,
  `Papers.arxiv_2312_06857.restoreB`, `Papers.arxiv_2312_06857.transformBOrderIso`
* `Papers.arxiv_2312_06857.HasAlternatingThreeDerivsOn`,
  `Papers.arxiv_2312_06857.hasAlternatingThreeDerivsOn_mul_rpow`,
  `Papers.arxiv_2312_06857.hasAlternatingThreeDerivsOn_mul_log_one_add`
* `Papers.arxiv_2312_06857.derivPenaltyLoss`,
  `Papers.arxiv_2312_06857.derivPenaltyLoss_eq_zero_iff`,
  `Papers.arxiv_2312_06857.derivPenaltyLoss_eq_zero_of_hasAlternatingThreeDerivsOn`,
  `Papers.arxiv_2312_06857.dataFitLoss`, `Papers.arxiv_2312_06857.dataFitLoss_eq_zero_iff`

## Source correspondence

From `main.tex` (`arXiv:2312.06857v1`):

* Section II.D, `\eqref{eq:solution-transformation}` and inverse reconstruction:
  `logCutoffTransform`, `logCutoffTransform_eq_log_max`, `logCutoffTransform_monotone`,
  `log_le_logCutoffTransform`, `expCutoffInverse`, `expCutoffInverse_eq_max_exp`,
  `le_expCutoffInverse`, `expCutoffInverse_pos`, `expCutoffInverse_logCutoffTransform`,
  `expCutoffInverse_logCutoffTransform_of_le`, `abs_expCutoffInverse_sub_le`,
  `abs_expCutoffInverse_sub_le_of_le`, `abs_expCutoffInverse_sub_le_of_log_error`.
* Section II.D, `\eqref{eq:NN_p_equation}`, and Section III.C:
  `reluParamNet1`, `realize_reluParamNet1`, `realize_reluParamNet1_of_le`,
  `realize_reluParamNet1_of_ge`, `reluParamNet2`, `realize_reluParamNet2`,
  `realize_reluParamNet2_of_le_left`, `realize_reluParamNet2_of_mem_Icc`,
  `realize_reluParamNet2_of_ge_right`, `realize_reluParamNet2_zero_right`,
  `exists_reluParamNet2_not_eq_reluParamNet1`.
* Section II.E, `\eqref{eq:params_transform}`, `\eqref{eq:params_modified_property}`, and
  Section III.A parameter restoration: `transformW`, `restoreW`, `restoreW_transformW`,
  `transformW_restoreW`, `transformWEquiv`, `transformB`, `restoreB`, `restoreB_transformB`,
  `transformB_restoreB`, `transformBOrderIso`, `HasAlternatingThreeDerivsOn`,
  `hasAlternatingThreeDerivsOn_mul_rpow`, `hasAlternatingThreeDerivsOn_mul_log_one_add`.
* Section II.F, `\eqref{eq:L_d_loss}` and `\eqref{eq:L_u_loss}`: `derivPenaltyLoss`,
  `derivPenaltyLoss_nonneg`, `derivPenaltyLoss_eq_zero_iff`,
  `derivPenaltyLoss_eq_zero_of_hasAlternatingThreeDerivsOn`, `dataFitLoss`, `dataFitLoss_nonneg`,
  `dataFitLoss_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06857

open NeuralNetwork

/-! ### 1. Endogenous Logarithmic Cutoff Scaling and Inverse Reconstruction -/

section LogCutoffScaling

/-- Endogenous logarithmic scaling with lower cutoff `ε`, mapping `u ↦ log u` for `u > ε` and
clamping values `u ≤ ε` to `log ε`. -/
noncomputable def logCutoffTransform (ε u : ℝ) : ℝ :=
  if ε < u then Real.log u else Real.log ε

lemma logCutoffTransform_def (ε u : ℝ) :
    logCutoffTransform ε u = if ε < u then Real.log u else Real.log ε := by rfl

lemma logCutoffTransform_of_lt {ε u : ℝ} (h : ε < u) :
    logCutoffTransform ε u = Real.log u :=
  ite_eq_left h

lemma logCutoffTransform_of_le {ε u : ℝ} (h : u ≤ ε) :
    logCutoffTransform ε u = Real.log ε :=
  ite_eq_right (not_lt.mpr h)

@[simp, grind =]
lemma logCutoffTransform_self (ε : ℝ) : logCutoffTransform ε ε = Real.log ε :=
  logCutoffTransform_of_le le_rfl

/-- `logCutoffTransform ε u` coincides with `Real.log (max u ε)`. -/
theorem logCutoffTransform_eq_log_max (ε u : ℝ) :
    logCutoffTransform ε u = Real.log (max u ε) := by
  rw [logCutoffTransform_def]
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h)]

/-- For `0 < ε`, `logCutoffTransform ε` is monotone on `ℝ`. -/
theorem logCutoffTransform_monotone {ε : ℝ} (hε : 0 < ε) :
    Monotone (logCutoffTransform ε) := by
  intro u₁ u₂ hu
  rw [logCutoffTransform_eq_log_max, logCutoffTransform_eq_log_max]
  exact Real.log_le_log (lt_of_lt_of_le hε (le_max_right u₁ ε)) (max_le_max_right ε hu)

/-- For `0 < ε`, `logCutoffTransform ε u` is bounded below by the cutoff level `Real.log ε`. -/
theorem log_le_logCutoffTransform {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    Real.log ε ≤ logCutoffTransform ε u := by
  rw [logCutoffTransform_eq_log_max]
  exact Real.log_le_log hε (le_max_right u ε)

/-- For `0 < ε`, `logCutoffTransform ε` is continuous on `ℝ`. -/
theorem continuous_logCutoffTransform {ε : ℝ} (hε : 0 < ε) :
    Continuous (logCutoffTransform ε) := by
  rw [funext (logCutoffTransform_eq_log_max ε)]
  exact (continuous_id.max continuous_const).log fun x ↦
    (lt_of_lt_of_le hε (le_max_right x ε)).ne'

/-- Inverse cutoff reconstruction mapping a log-space prediction `z` back to `exp z` when
`z > log ε` and to the positive floor `ε` otherwise. -/
noncomputable def expCutoffInverse (ε z : ℝ) : ℝ :=
  if Real.log ε < z then Real.exp z else ε

lemma expCutoffInverse_def (ε z : ℝ) :
    expCutoffInverse ε z = if Real.log ε < z then Real.exp z else ε := by rfl

lemma expCutoffInverse_of_lt {ε z : ℝ} (h : Real.log ε < z) :
    expCutoffInverse ε z = Real.exp z :=
  ite_eq_left h

lemma expCutoffInverse_of_le {ε z : ℝ} (h : z ≤ Real.log ε) :
    expCutoffInverse ε z = ε :=
  ite_eq_right (not_lt.mpr h)

@[simp, grind =]
lemma expCutoffInverse_log (ε : ℝ) : expCutoffInverse ε (Real.log ε) = ε :=
  expCutoffInverse_of_le le_rfl

/-- For `0 < ε`, `expCutoffInverse ε z` coincides with `max (Real.exp z) ε`. -/
theorem expCutoffInverse_eq_max_exp {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    expCutoffInverse ε z = max (Real.exp z) ε := by
  rw [expCutoffInverse_def]
  split_ifs with h
  · have hlt : ε < Real.exp z := by
      rw [← Real.exp_log hε]
      exact Real.exp_lt_exp.mpr h
    exact (max_eq_left hlt.le).symm
  · have hle : Real.exp z ≤ ε := by
      rw [← Real.exp_log hε]
      exact Real.exp_le_exp.mpr (not_lt.mp h)
    exact (max_eq_right hle).symm

/-- Every output of `expCutoffInverse ε` is at least `ε`. -/
theorem le_expCutoffInverse (ε z : ℝ) : ε ≤ expCutoffInverse ε z := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [expCutoffInverse_def]
    split_ifs
    · exact hε.trans (Real.exp_pos z).le
    · exact le_rfl
  · rw [expCutoffInverse_eq_max_exp hε]
    exact le_max_right _ _

/-- For `0 < ε`, `expCutoffInverse ε z` is strictly positive for all `z : ℝ`. -/
theorem expCutoffInverse_pos {ε : ℝ} (hε : 0 < ε) (z : ℝ) : 0 < expCutoffInverse ε z :=
  lt_of_lt_of_le hε (le_expCutoffInverse ε z)

/-- Exact round-trip identity: for `0 < ε`, applying `expCutoffInverse ε` after
`logCutoffTransform ε` recovers the cutoff-clamped value `max u ε`. -/
@[simp, grind =]
theorem expCutoffInverse_logCutoffTransform {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    expCutoffInverse ε (logCutoffTransform ε u) = max u ε := by
  rw [expCutoffInverse_eq_max_exp hε, logCutoffTransform_eq_log_max,
    Real.exp_log (lt_of_lt_of_le hε (le_max_right u ε)), max_assoc, max_self]

/-- Above the cutoff `ε ≤ u` (`0 < ε`), `expCutoffInverse ε` is a left inverse of
`logCutoffTransform ε`. -/
theorem expCutoffInverse_logCutoffTransform_of_le {ε u : ℝ} (hε : 0 < ε) (hu : ε ≤ u) :
    expCutoffInverse ε (logCutoffTransform ε u) = u := by
  rw [expCutoffInverse_logCutoffTransform hε, max_eq_left hu]

/-- Above the log-cutoff `Real.log ε ≤ z` (`0 < ε`), `logCutoffTransform ε` is a left inverse of
`expCutoffInverse ε`. -/
theorem logCutoffTransform_expCutoffInverse {ε z : ℝ} (hε : 0 < ε) (hz : Real.log ε ≤ z) :
    logCutoffTransform ε (expCutoffInverse ε z) = z := by
  have hexp : ε ≤ Real.exp z := by
    rw [← Real.exp_log hε]
    exact Real.exp_le_exp.mpr hz
  rw [expCutoffInverse_eq_max_exp hε, max_eq_left hexp, logCutoffTransform_eq_log_max,
    max_eq_left hexp, Real.log_exp]

private lemma abs_exp_sub_exp_le_of_le {z₁ z₂ M : ℝ} (hz₁ : z₁ ≤ M) (hz₂ : z₂ ≤ M) :
    |Real.exp z₁ - Real.exp z₂| ≤ Real.exp M * |z₁ - z₂| := by
  have hderiv : ∀ x ∈ Set.Iic M, ‖deriv Real.exp x‖ ≤ Real.exp M := fun x hx ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx
  simpa [Real.norm_eq_abs] using
    (convex_Iic M).norm_image_sub_le_of_norm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_exp) hderiv hz₂ hz₁

/-- Lipschitz bound for `expCutoffInverse ε` on `(-∞, M]`: for `0 < ε` and `z₁, z₂ ≤ M`,
`|expCutoffInverse ε z₁ - expCutoffInverse ε z₂| ≤ Real.exp M * |z₁ - z₂|`. -/
theorem abs_expCutoffInverse_sub_le {ε z₁ z₂ M : ℝ} (hε : 0 < ε)
    (hz₁ : z₁ ≤ M) (hz₂ : z₂ ≤ M) :
    |expCutoffInverse ε z₁ - expCutoffInverse ε z₂| ≤ Real.exp M * |z₁ - z₂| := by
  rw [expCutoffInverse_eq_max_exp hε, expCutoffInverse_eq_max_exp hε]
  exact (abs_max_sub_max_le_abs (Real.exp z₁) (Real.exp z₂) ε).trans
    (abs_exp_sub_exp_le_of_le hz₁ hz₂)

/-- Error propagation from log-space approximation `z = ℱ(k, p)` to density reconstruction
`F(k, p) = expCutoffInverse ε z` when `0 < ε`, `ε ≤ c`, and both `z` and `Real.log c` lie in
`(-∞, M]`. -/
theorem abs_expCutoffInverse_sub_le_of_le {ε z c M : ℝ} (hε : 0 < ε) (hc : ε ≤ c)
    (hz : z ≤ M) (hcM : Real.log c ≤ M) :
    |expCutoffInverse ε z - c| ≤ Real.exp M * |z - logCutoffTransform ε c| := by
  have hc_eq : c = expCutoffInverse ε (logCutoffTransform ε c) :=
    (expCutoffInverse_logCutoffTransform_of_le hε hc).symm
  have hlog_eq : logCutoffTransform ε c = Real.log c := by
    rw [logCutoffTransform_eq_log_max, max_eq_left hc]
  nth_rw 1 [hc_eq]
  exact abs_expCutoffInverse_sub_le hε hz (hlog_eq ▸ hcM)

/-- Relative error propagation through `expCutoffInverse`: if `0 < ε`, `ε ≤ c`, and the log-space
error satisfies `|z - logCutoffTransform ε c| ≤ δ`, then
`|expCutoffInverse ε z - c| ≤ c * (Real.exp δ - 1)`. -/
theorem abs_expCutoffInverse_sub_le_of_log_error {ε z c δ : ℝ} (hε : 0 < ε) (hc : ε ≤ c)
    (herr : |z - logCutoffTransform ε c| ≤ δ) :
    |expCutoffInverse ε z - c| ≤ c * (Real.exp δ - 1) := by
  have hc_pos : 0 < c := lt_of_lt_of_le hε hc
  have hδ : 0 ≤ δ := (abs_nonneg _).trans herr
  have hlog : logCutoffTransform ε c = Real.log c := by
    rw [logCutoffTransform_eq_log_max, max_eq_left hc]
  rw [hlog] at herr
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp herr
  have hexp_hi : Real.exp z ≤ c * Real.exp δ := by
    rw [← Real.exp_log hc_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_lo : c * Real.exp (-δ) ≤ Real.exp z := by
    rw [← Real.exp_log hc_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hc_le_expδ : c ≤ c * Real.exp δ :=
    le_mul_of_one_le_right hc_pos.le (Real.one_le_exp hδ)
  rw [expCutoffInverse_eq_max_exp hε, abs_le]
  refine ⟨?_, ?_⟩
  · have hmax_lo : c * Real.exp (-δ) ≤ max (Real.exp z) ε :=
      hexp_lo.trans (le_max_left _ _)
    have hexp_sum : 2 ≤ Real.exp δ + Real.exp (-δ) := by
      have hprod : Real.exp δ * Real.exp (-δ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [sq_nonneg (Real.exp δ - 1)]
    nlinarith
  · have hmax_hi : max (Real.exp z) ε ≤ c * Real.exp δ :=
      max_le hexp_hi (hc.trans hc_le_expδ)
    linarith

end LogCutoffScaling

/-! ### 2. One-Neuron and Two-Neuron ReLU Parametrizing Networks -/

section ReluParamNet

/-- One-neuron ReLU parametrizing network `NN_p(x) = W * relu (-x + B) + b` with frozen input
weight `-1`, hidden bias `B`, readout weight `W`, and output cutoff bias `b`. -/
def reluParamNet1 (W B b : ℝ) : ANN :=
  ANN.singleHiddenLayer1D (fun _ : Fin 1 ↦ -1) (fun _ ↦ B) (fun _ ↦ W) b

lemma reluParamNet1_def (W B b : ℝ) :
    reluParamNet1 W B b =
      ANN.singleHiddenLayer1D (fun _ : Fin 1 ↦ -1) (fun _ ↦ B) (fun _ ↦ W) b := by rfl

@[simp, grind =]
lemma inDim_reluParamNet1 (W B b : ℝ) : (reluParamNet1 W B b).inDim = 1 :=
  ANN.inDim_singleHiddenLayer1D _ _ _ _

@[simp, grind =]
lemma outDim_reluParamNet1 (W B b : ℝ) : (reluParamNet1 W B b).outDim = 1 :=
  ANN.outDim_singleHiddenLayer1D _ _ _ _

/-- Output dimension of `reluParamNet1` is `1 ≠ 0`, enabling `0`-coordinate indexing. -/
instance instNeZeroOutDimReluParamNet1 (W B b : ℝ) : NeZero (reluParamNet1 W B b).outDim :=
  ⟨by rw [outDim_reluParamNet1]; exact Nat.one_ne_zero⟩

@[simp, grind =]
lemma dims_reluParamNet1 (W B b : ℝ) : (reluParamNet1 W B b).dims = [1, 1, 1] :=
  ANN.dims_singleHiddenLayer1D _ _ _ _

/-- Pointwise realization of the one-neuron ReLU parametrizing network `reluParamNet1`. -/
@[simp]
theorem realize_reluParamNet1 (W B b x : ℝ) :
    (reluParamNet1 W B b).realize relu (fun _ ↦ x) 0 = W * relu (-x + B) + b := by
  change (ANN.singleHiddenLayer1D (fun _ : Fin 1 ↦ -1) (fun _ ↦ B) (fun _ ↦ W) b).realize
    relu (fun _ ↦ x) 0 = _
  rw [ANN.realize_singleHiddenLayer1D, Fin.sum_univ_one, neg_one_mul]

/-- Active linear segment of `reluParamNet1` on `(-∞, B]`. -/
theorem realize_reluParamNet1_of_le {W B b x : ℝ} (hx : x ≤ B) :
    (reluParamNet1 W B b).realize relu (fun _ ↦ x) 0 = W * (-x + B) + b := by
  rw [realize_reluParamNet1, relu_eq_self_of_nonneg (by linarith)]

/-- Flat cutoff segment of `reluParamNet1` on `[B, ∞)`. -/
theorem realize_reluParamNet1_of_ge {W B b x : ℝ} (hx : B ≤ x) :
    (reluParamNet1 W B b).realize relu (fun _ ↦ x) 0 = b := by
  rw [realize_reluParamNet1, relu_eq_zero_of_nonpos (by linarith), mul_zero, zero_add]

/-- Higher-order two-neuron ReLU parametrizing network
`NN_p(x) = w₁ * relu (-x + b₁) + w₂ * relu (-x + b₂) + b` with frozen input weights `-1`. -/
def reluParamNet2 (w₁ w₂ b₁ b₂ b : ℝ) : ANN :=
  ANN.singleHiddenLayer1D ![-1, -1] ![b₁, b₂] ![w₁, w₂] b

lemma reluParamNet2_def (w₁ w₂ b₁ b₂ b : ℝ) :
    reluParamNet2 w₁ w₂ b₁ b₂ b =
      ANN.singleHiddenLayer1D ![-1, -1] ![b₁, b₂] ![w₁, w₂] b := by rfl

@[simp, grind =]
lemma inDim_reluParamNet2 (w₁ w₂ b₁ b₂ b : ℝ) : (reluParamNet2 w₁ w₂ b₁ b₂ b).inDim = 1 :=
  ANN.inDim_singleHiddenLayer1D _ _ _ _

@[simp, grind =]
lemma outDim_reluParamNet2 (w₁ w₂ b₁ b₂ b : ℝ) : (reluParamNet2 w₁ w₂ b₁ b₂ b).outDim = 1 :=
  ANN.outDim_singleHiddenLayer1D _ _ _ _

/-- Output dimension of `reluParamNet2` is `1 ≠ 0`, enabling `0`-coordinate indexing. -/
instance instNeZeroOutDimReluParamNet2 (w₁ w₂ b₁ b₂ b : ℝ) :
    NeZero (reluParamNet2 w₁ w₂ b₁ b₂ b).outDim :=
  ⟨by rw [outDim_reluParamNet2]; exact Nat.one_ne_zero⟩

@[simp, grind =]
lemma dims_reluParamNet2 (w₁ w₂ b₁ b₂ b : ℝ) : (reluParamNet2 w₁ w₂ b₁ b₂ b).dims = [1, 2, 1] :=
  ANN.dims_singleHiddenLayer1D _ _ _ _

/-- Pointwise realization of the two-neuron ReLU parametrizing network `reluParamNet2`. -/
@[simp]
theorem realize_reluParamNet2 (w₁ w₂ b₁ b₂ b x : ℝ) :
    (reluParamNet2 w₁ w₂ b₁ b₂ b).realize relu (fun _ ↦ x) 0 =
      w₁ * relu (-x + b₁) + w₂ * relu (-x + b₂) + b := by
  change (ANN.singleHiddenLayer1D ![-1, -1] ![b₁, b₂] ![w₁, w₂] b).realize
    relu (fun _ ↦ x) 0 = _
  rw [ANN.realize_singleHiddenLayer1D, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_one_mul]

/-- First linear segment of `reluParamNet2` on `(-∞, b₁]` when `b₁ ≤ b₂`, where both ReLU units
are active. -/
theorem realize_reluParamNet2_of_le_left {w₁ w₂ b₁ b₂ b x : ℝ} (hb : b₁ ≤ b₂) (hx : x ≤ b₁) :
    (reluParamNet2 w₁ w₂ b₁ b₂ b).realize relu (fun _ ↦ x) 0 =
      w₁ * (-x + b₁) + w₂ * (-x + b₂) + b := by
  rw [realize_reluParamNet2, relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith)]

/-- Middle linear segment of `reluParamNet2` on `[b₁, b₂]`, where the first ReLU unit is inactive
and the second ReLU unit is active. -/
theorem realize_reluParamNet2_of_mem_Icc {w₁ w₂ b₁ b₂ b x : ℝ} (hx : x ∈ Set.Icc b₁ b₂) :
    (reluParamNet2 w₁ w₂ b₁ b₂ b).realize relu (fun _ ↦ x) 0 = w₂ * (-x + b₂) + b := by
  rw [realize_reluParamNet2, relu_eq_zero_of_nonpos (by linarith [hx.1]),
    relu_eq_self_of_nonneg (by linarith [hx.2]), mul_zero, zero_add]

/-- Third (flat cutoff) segment of `reluParamNet2` on `[b₂, ∞)` when `b₁ ≤ b₂`, where both ReLU
units are inactive. -/
theorem realize_reluParamNet2_of_ge_right {w₁ w₂ b₁ b₂ b x : ℝ} (hb : b₁ ≤ b₂) (hx : b₂ ≤ x) :
    (reluParamNet2 w₁ w₂ b₁ b₂ b).realize relu (fun _ ↦ x) 0 = b := by
  rw [realize_reluParamNet2, relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith), mul_zero, mul_zero, add_zero, zero_add]

/-- Exact inclusion: setting `w₂ = 0` in `reluParamNet2` recovers `reluParamNet1`. -/
theorem realize_reluParamNet2_zero_right (w₁ b₁ b₂ b x : ℝ) :
    (reluParamNet2 w₁ 0 b₁ b₂ b).realize relu (fun _ ↦ x) 0 =
      (reluParamNet1 w₁ b₁ b).realize relu (fun _ ↦ x) 0 := by
  rw [realize_reluParamNet2, realize_reluParamNet1, zero_mul, add_zero]

/-- Strict expressivity separation: the two-neuron family `reluParamNet2` realizes three-segment
piecewise-linear functions that cannot be represented by any one-neuron network `reluParamNet1`. -/
theorem exists_reluParamNet2_not_eq_reluParamNet1 :
    ∃ w₁ w₂ b₁ b₂ b : ℝ, ¬ ∃ W B b' : ℝ, ∀ x : ℝ,
      (reluParamNet2 w₁ w₂ b₁ b₂ b).realize relu (fun _ ↦ x) 0 =
        (reluParamNet1 W B b').realize relu (fun _ ↦ x) 0 := by
  refine ⟨1, 1, 1, 2, 0, ?_⟩
  rintro ⟨W, B, b', h⟩
  have h0 : 3 = W * relu B + b' := by
    have := h 0
    rw [realize_reluParamNet2_of_le_left (by norm_num) (by norm_num),
      realize_reluParamNet1] at this
    simp only [neg_zero, zero_add] at this
    linarith
  have h1 : 1 = W * relu (-1 + B) + b' := by
    have := h 1
    rw [realize_reluParamNet2_of_mem_Icc ⟨by norm_num, by norm_num⟩,
      realize_reluParamNet1] at this
    linarith
  have h32 : (1 / 2 : ℝ) = W * relu (-(3 / 2 : ℝ) + B) + b' := by
    have := h (3 / 2)
    rw [realize_reluParamNet2_of_mem_Icc ⟨by norm_num, by norm_num⟩,
      realize_reluParamNet1] at this
    linarith
  have h2 : 0 = W * relu (-2 + B) + b' := by
    have := h 2
    rw [realize_reluParamNet2_of_ge_right (by norm_num) (by norm_num),
      realize_reluParamNet1] at this
    linarith
  rcases le_or_gt B (3 / 2) with hB | hB
  · rw [relu_eq_zero_of_nonpos (by linarith)] at h32
    rw [relu_eq_zero_of_nonpos (by linarith)] at h2
    linarith
  · rw [relu_eq_self_of_nonneg (by linarith)] at h0
    rw [relu_eq_self_of_nonneg (by linarith)] at h1
    rw [relu_eq_self_of_nonneg (by linarith)] at h32
    linarith

end ReluParamNet

/-! ### 3. Bijective Parameter Transformations and Alternating-Derivative Property -/

section ParameterTransformations

/-- Logarithmic decay transformation `𝒯_W(W) = -(log W - log W₀)` mapping `W ∈ (0, ∞)` to `ℝ` with
`𝒯_W(W₀) = 0`. -/
noncomputable def transformW (W₀ W : ℝ) : ℝ :=
  -(Real.log W - Real.log W₀)

lemma transformW_def (W₀ W : ℝ) :
    transformW W₀ W = -(Real.log W - Real.log W₀) := by rfl

/-- Inverse restoration map `W = W₀ * exp (-u)` recovering `W ∈ (0, ∞)` from `u = 𝒯_W(W)`. -/
noncomputable def restoreW (W₀ u : ℝ) : ℝ :=
  W₀ * Real.exp (-u)

lemma restoreW_def (W₀ u : ℝ) : restoreW W₀ u = W₀ * Real.exp (-u) := by rfl

@[simp, grind =]
lemma transformW_self (W₀ : ℝ) : transformW W₀ W₀ = 0 := by
  simp [transformW_def]

@[simp, grind =]
lemma restoreW_zero (W₀ : ℝ) : restoreW W₀ 0 = W₀ := by
  simp [restoreW_def]

/-- For `0 < W₀`, `restoreW W₀ u` is strictly positive for all `u : ℝ`. -/
theorem restoreW_pos {W₀ : ℝ} (hW₀ : 0 < W₀) (u : ℝ) : 0 < restoreW W₀ u := by
  rw [restoreW_def]
  exact mul_pos hW₀ (Real.exp_pos (-u))

/-- Left-inverse identity `restoreW W₀ (transformW W₀ W) = W` for `0 < W₀` and `0 < W`. -/
@[simp, grind =]
theorem restoreW_transformW {W₀ W : ℝ} (hW₀ : 0 < W₀) (hW : 0 < W) :
    restoreW W₀ (transformW W₀ W) = W := by
  rw [restoreW_def, transformW_def, neg_neg, Real.exp_sub, Real.exp_log hW, Real.exp_log hW₀]
  field_simp [hW₀.ne']

/-- Right-inverse identity `transformW W₀ (restoreW W₀ u) = u` for `0 < W₀`. -/
@[simp, grind =]
theorem transformW_restoreW {W₀ : ℝ} (hW₀ : 0 < W₀) (u : ℝ) :
    transformW W₀ (restoreW W₀ u) = u := by
  rw [transformW_def, restoreW_def, Real.log_mul hW₀.ne' (Real.exp_pos (-u)).ne', Real.log_exp]
  ring

/-- `transformW W₀` is strictly decreasing on `(0, ∞)`, converting positive parameter decay towards
`0` into monotone growth. -/
theorem strictAntiOn_transformW (W₀ : ℝ) : StrictAntiOn (transformW W₀) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [transformW_def, transformW_def, neg_lt_neg_iff, sub_lt_sub_iff_right]
  exact Real.log_lt_log hx hxy

/-- Bundled bijection `(0, ∞) ≃ ℝ` induced by `transformW W₀` and `restoreW W₀` for `0 < W₀`. -/
noncomputable def transformWEquiv (W₀ : ℝ) (hW₀ : 0 < W₀) : Set.Ioi (0 : ℝ) ≃ ℝ where
  toFun W := transformW W₀ W.1
  invFun u := ⟨restoreW W₀ u, restoreW_pos hW₀ u⟩
  left_inv W := Subtype.ext (restoreW_transformW hW₀ W.2)
  right_inv u := transformW_restoreW hW₀ u

@[simp, grind =]
lemma transformWEquiv_apply (W₀ : ℝ) (hW₀ : 0 < W₀) (W : Set.Ioi (0 : ℝ)) :
    transformWEquiv W₀ hW₀ W = transformW W₀ W.1 := by rfl

@[simp, grind =]
lemma transformWEquiv_symm_apply (W₀ : ℝ) (hW₀ : 0 < W₀) (u : ℝ) :
    (transformWEquiv W₀ hW₀).symm u = ⟨restoreW W₀ u, restoreW_pos hW₀ u⟩ := by rfl

/-- Logarithmic growth transformation `𝒯_B(B) = log B - log B₀` mapping `B ∈ (0, ∞)` to `ℝ` with
`𝒯_B(B₀) = 0`. -/
noncomputable def transformB (B₀ B : ℝ) : ℝ :=
  Real.log B - Real.log B₀

lemma transformB_def (B₀ B : ℝ) :
    transformB B₀ B = Real.log B - Real.log B₀ := by rfl

/-- Inverse restoration map `B = B₀ * exp u` recovering `B ∈ (0, ∞)` from `u = 𝒯_B(B)`. -/
noncomputable def restoreB (B₀ u : ℝ) : ℝ :=
  B₀ * Real.exp u

lemma restoreB_def (B₀ u : ℝ) : restoreB B₀ u = B₀ * Real.exp u := by rfl

@[simp, grind =]
lemma transformB_self (B₀ : ℝ) : transformB B₀ B₀ = 0 := by
  simp [transformB_def]

@[simp, grind =]
lemma restoreB_zero (B₀ : ℝ) : restoreB B₀ 0 = B₀ := by
  simp [restoreB_def]

/-- For `0 < B₀`, `restoreB B₀ u` is strictly positive for all `u : ℝ`. -/
theorem restoreB_pos {B₀ : ℝ} (hB₀ : 0 < B₀) (u : ℝ) : 0 < restoreB B₀ u := by
  rw [restoreB_def]
  exact mul_pos hB₀ (Real.exp_pos u)

/-- Left-inverse identity `restoreB B₀ (transformB B₀ B) = B` for `0 < B₀` and `0 < B`. -/
@[simp, grind =]
theorem restoreB_transformB {B₀ B : ℝ} (hB₀ : 0 < B₀) (hB : 0 < B) :
    restoreB B₀ (transformB B₀ B) = B := by
  rw [restoreB_def, transformB_def, Real.exp_sub, Real.exp_log hB, Real.exp_log hB₀]
  field_simp [hB₀.ne']

/-- Right-inverse identity `transformB B₀ (restoreB B₀ u) = u` for `0 < B₀`. -/
@[simp, grind =]
theorem transformB_restoreB {B₀ : ℝ} (hB₀ : 0 < B₀) (u : ℝ) :
    transformB B₀ (restoreB B₀ u) = u := by
  rw [transformB_def, restoreB_def, Real.log_mul hB₀.ne' (Real.exp_pos u).ne', Real.log_exp]
  ring

/-- Bundled order isomorphism `(0, ∞) ≃o ℝ` induced by `transformB B₀` and `restoreB B₀` for
`0 < B₀`. -/
noncomputable def transformBOrderIso (B₀ : ℝ) (hB₀ : 0 < B₀) : Set.Ioi (0 : ℝ) ≃o ℝ where
  toFun B := transformB B₀ B.1
  invFun u := ⟨restoreB B₀ u, restoreB_pos hB₀ u⟩
  left_inv B := Subtype.ext (restoreB_transformB hB₀ B.2)
  right_inv u := transformB_restoreB hB₀ u
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, transformB_def, sub_le_sub_iff_right]
    exact Real.log_le_log_iff a.2 b.2

@[simp, grind =]
lemma transformBOrderIso_apply (B₀ : ℝ) (hB₀ : 0 < B₀) (B : Set.Ioi (0 : ℝ)) :
    transformBOrderIso B₀ hB₀ B = transformB B₀ B.1 := by rfl

@[simp, grind =]
lemma transformBOrderIso_symm_apply (B₀ : ℝ) (hB₀ : 0 < B₀) (u : ℝ) :
    (transformBOrderIso B₀ hB₀).symm u = ⟨restoreB B₀ u, restoreB_pos hB₀ u⟩ := by rfl

/-- Alternating-sign three-derivative condition `g'(t) > 0`, `g''(t) < 0`, `g'''(t) > 0` for all
`t ∈ s`, capturing sublinear monotone growth of transformed network parameters. -/
def HasAlternatingThreeDerivsOn (g : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < deriv g t ∧ iteratedDeriv 2 g t < 0 ∧ 0 < iteratedDeriv 3 g t

lemma hasAlternatingThreeDerivsOn_def (g : ℝ → ℝ) (s : Set ℝ) :
    HasAlternatingThreeDerivsOn g s ↔
      ∀ t ∈ s, 0 < deriv g t ∧ iteratedDeriv 2 g t < 0 ∧ 0 < iteratedDeriv 3 g t :=
  Iff.rfl

@[simp, grind =]
lemma hasAlternatingThreeDerivsOn_iff {g : ℝ → ℝ} {s : Set ℝ} :
    HasAlternatingThreeDerivsOn g s ↔
      ∀ t ∈ s, 0 < deriv g t ∧ iteratedDeriv 2 g t < 0 ∧ 0 < iteratedDeriv 3 g t :=
  Iff.rfl

/-- `HasAlternatingThreeDerivsOn` restricts to any subset. -/
theorem HasAlternatingThreeDerivsOn.mono {g : ℝ → ℝ} {s₁ s₂ : Set ℝ}
    (h : HasAlternatingThreeDerivsOn g s₂) (hs : s₁ ⊆ s₂) :
    HasAlternatingThreeDerivsOn g s₁ :=
  fun t ht ↦ h t (hs ht)

private lemma deriv_mul_rpow_of_pos (c p : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ c * s ^ p) t = c * p * t ^ (p - 1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ p) (c * (p * t ^ (p - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul c
  rw [hd.deriv, mul_assoc]

/-- Sublinear power laws `t ↦ c * t ^ γ` satisfy `HasAlternatingThreeDerivsOn` on `(0, ∞)` whenever
`0 < c`, `0 < γ`, and `γ < 1`. -/
theorem hasAlternatingThreeDerivsOn_mul_rpow {c γ : ℝ} (hc : 0 < c) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    HasAlternatingThreeDerivsOn (fun t : ℝ ↦ c * t ^ γ) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ c * t ^ γ
  have hd1 : ∀ t > (0 : ℝ), deriv g t = (c * γ) * t ^ (γ - 1) :=
    fun t ht ↦ deriv_mul_rpow_of_pos c γ ht
  have hd2 : ∀ t > (0 : ℝ), iteratedDeriv 2 g t = (c * γ * (γ - 1)) * t ^ (γ - 2) := by
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv g =ᶠ[nhds t] fun s ↦ (c * γ) * s ^ (γ - 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hd1 s hs
    rw [heq.deriv_eq, deriv_mul_rpow_of_pos (c * γ) (γ - 1) ht]
    ring_nf
  have hd3 : ∀ t > (0 : ℝ),
      iteratedDeriv 3 g t = (c * γ * (γ - 1) * (γ - 2)) * t ^ (γ - 3) := by
    intro t ht
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv 2 g =ᶠ[nhds t] fun s ↦ (c * γ * (γ - 1)) * s ^ (γ - 2) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hd2 s hs
    rw [heq.deriv_eq, deriv_mul_rpow_of_pos (c * γ * (γ - 1)) (γ - 2) ht]
    ring_nf
  intro t ht
  have ht_pos : 0 < t := ht
  rw [hd1 t ht_pos, hd2 t ht_pos, hd3 t ht_pos]
  refine ⟨?_, ?_, ?_⟩
  · exact mul_pos (mul_pos hc hγ₀) (Real.rpow_pos_of_pos ht_pos _)
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hc hγ₀) (by linarith))
      (Real.rpow_pos_of_pos ht_pos _)
  · have hcoef : 0 < c * γ * (γ - 1) * (γ - 2) := by
      have h12 : 0 < (γ - 1) * (γ - 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      nlinarith [mul_pos hc hγ₀]
    exact mul_pos hcoef (Real.rpow_pos_of_pos ht_pos _)

/-- Logarithmic profiles `t ↦ c * log (1 + α * t)` satisfy `HasAlternatingThreeDerivsOn` on
`[0, ∞)` whenever `0 < c` and `0 < α`. -/
theorem hasAlternatingThreeDerivsOn_mul_log_one_add {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    HasAlternatingThreeDerivsOn (fun t : ℝ ↦ c * Real.log (1 + α * t)) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun t ↦ c * Real.log (1 + α * t)
  let U : Set ℝ := { s : ℝ | 0 < 1 + α * s }
  have hU_open : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hlin : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ 1 + α * r) α s := fun s ↦ by
    simpa using ((hasDerivAt_id s).const_mul α).const_add 1
  have hd1 : ∀ s ∈ U, deriv g s = (c * α) * (1 + α * s)⁻¹ := by
    intro s hs
    have hpos : 0 < 1 + α * s := hs
    have hd : HasDerivAt g (c * (α / (1 + α * s))) s :=
      ((hlin s).log hpos.ne').const_mul c
    rw [hd.deriv, div_eq_mul_inv, mul_assoc]
  have hd2 : ∀ s ∈ U, iteratedDeriv 2 g s = -(c * α ^ 2) * ((1 + α * s) ^ 2)⁻¹ := by
    intro s hs
    have hpos : 0 < 1 + α * s := hs
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv g =ᶠ[nhds s] fun r ↦ (c * α) * (1 + α * r)⁻¹ :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hs) fun r hr ↦ hd1 r hr
    have hd : HasDerivAt (fun r ↦ (c * α) * (1 + α * r)⁻¹)
        ((c * α) * (-α / (1 + α * s) ^ 2)) s :=
      ((hlin s).inv hpos.ne').const_mul (c * α)
    rw [heq.deriv_eq, hd.deriv]
    ring
  have hd3 : ∀ s ∈ U, iteratedDeriv 3 g s = (2 * c * α ^ 3) / (1 + α * s) ^ 3 := by
    intro s hs
    have hpos : 0 < 1 + α * s := hs
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv 2 g =ᶠ[nhds s] fun r ↦ -(c * α ^ 2) * ((1 + α * r) ^ 2)⁻¹ :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hs) fun r hr ↦ hd2 r hr
    have hsq : HasDerivAt (fun r ↦ (1 + α * r) ^ 2) (2 * (1 + α * s) * α) s := by
      convert (hlin s).pow 2 using 1; ring
    have hd : HasDerivAt (fun r ↦ -(c * α ^ 2) * ((1 + α * r) ^ 2)⁻¹)
        (-(c * α ^ 2) * (-(2 * (1 + α * s) * α) / ((1 + α * s) ^ 2) ^ 2)) s :=
      (hsq.inv (pow_ne_zero 2 hpos.ne')).const_mul (-(c * α ^ 2))
    rw [heq.deriv_eq, hd.deriv]
    field_simp [hpos.ne']
  intro t ht
  have htU : t ∈ U := by
    change 0 < 1 + α * t
    have hnonneg : 0 ≤ t := ht
    positivity
  have hpos : 0 < 1 + α * t := htU
  rw [hd1 t htU, hd2 t htU, hd3 t htU]
  refine ⟨by positivity, ?_, by positivity⟩
  have hneg : 0 < (c * α ^ 2) * ((1 + α * t) ^ 2)⁻¹ := by positivity
  linarith

end ParameterTransformations

/-! ### 4. Knowledge-Informed Derivative-Penalty and Supervised Data-Fit Losses -/

section TrainingLosses

/-- Knowledge-informed derivative-penalty loss
`L_d(u) = ∫ t in 0..T, (C₁ * relu (-u'(t)) + C₂ * relu (u''(t)) + C₃ * relu (-u'''(t)))`
penalizing violations of `u' ≥ 0`, `u'' ≤ 0`, `u''' ≥ 0` over `[0, T]`. -/
noncomputable def derivPenaltyLoss (C₁ C₂ C₃ T : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (C₁ * relu (-deriv u t) + C₂ * relu (iteratedDeriv 2 u t) +
      C₃ * relu (-iteratedDeriv 3 u t))

lemma derivPenaltyLoss_def (C₁ C₂ C₃ T : ℝ) (u : ℝ → ℝ) :
    derivPenaltyLoss C₁ C₂ C₃ T u =
      ∫ t in (0 : ℝ)..T,
        (C₁ * relu (-deriv u t) + C₂ * relu (iteratedDeriv 2 u t) +
          C₃ * relu (-iteratedDeriv 3 u t)) := by rfl

/-- Supervised squared-error data-fit loss `L_u(u, target) = ∫ t in 0..τ, |u t - target t| ^ 2`
over the training window `[0, τ]`. -/
noncomputable def dataFitLoss (τ : ℝ) (u target : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, |u t - target t| ^ 2

lemma dataFitLoss_def (τ : ℝ) (u target : ℝ → ℝ) :
    dataFitLoss τ u target = ∫ t in (0 : ℝ)..τ, |u t - target t| ^ 2 := by rfl

/-- For nonnegative weights `C₁, C₂, C₃ ≥ 0` and horizon `T ≥ 0`, `derivPenaltyLoss` is
nonnegative. -/
theorem derivPenaltyLoss_nonneg {C₁ C₂ C₃ T : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hT : 0 ≤ T) (u : ℝ → ℝ) :
    0 ≤ derivPenaltyLoss C₁ C₂ C₃ T u := by
  rw [derivPenaltyLoss_def]
  refine intervalIntegral.integral_nonneg hT fun t _ ↦ ?_
  have h1 := relu_nonneg (-deriv u t)
  have h2 := relu_nonneg (iteratedDeriv 2 u t)
  have h3 := relu_nonneg (-iteratedDeriv 3 u t)
  positivity

private lemma intervalIntegral_eq_zero_iff_of_continuousOn_nonneg {a b : ℝ} (hab : a < b)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc a b)) (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ φ t) :
    (∫ t in a..b, φ t) = 0 ↔ ∀ t ∈ Set.Icc a b, φ t = 0 := by
  constructor
  · intro hint t ht
    by_contra hne
    have hpos_t : 0 < φ t := lt_of_le_of_ne (hnonneg t ht) (Ne.symm hne)
    have hint_pos : 0 < ∫ s in a..b, φ s :=
      intervalIntegral.integral_pos hab hcont
        (fun s hs ↦ hnonneg s (Set.Ioc_subset_Icc_self hs)) ⟨t, ht, hpos_t⟩
    linarith
  · intro hzero
    have heq : Set.EqOn φ 0 (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact fun t ht ↦ hzero t ht
    rw [intervalIntegral.integral_congr heq]
    simp

private lemma relu_eq_zero_iff_nonpos {x : ℝ} : relu x = 0 ↔ x ≤ 0 := by
  rw [relu_def]
  exact ⟨fun h ↦ by linarith [le_max_left x 0], max_eq_right⟩

/-- Exact-zero characterization of `derivPenaltyLoss`: for `C₁, C₂, C₃ > 0`, `T > 0`, and
`ContDiff ℝ 3 u`, the penalty loss vanishes if and only if `0 ≤ u'(t)`, `u''(t) ≤ 0`, and
`0 ≤ u'''(t)` for every `t ∈ [0, T]`. -/
theorem derivPenaltyLoss_eq_zero_iff {C₁ C₂ C₃ T : ℝ} {u : ℝ → ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hT : 0 < T) (hu : ContDiff ℝ 3 u) :
    derivPenaltyLoss C₁ C₂ C₃ T u = 0 ↔
      ∀ t ∈ Set.Icc 0 T,
        0 ≤ deriv u t ∧ iteratedDeriv 2 u t ≤ 0 ∧ 0 ≤ iteratedDeriv 3 u t := by
  let φ : ℝ → ℝ := fun t ↦
    C₁ * relu (-deriv u t) + C₂ * relu (iteratedDeriv 2 u t) + C₃ * relu (-iteratedDeriv 3 u t)
  have hc1 : Continuous (deriv u) := by
    rw [← iteratedDeriv_one]
    exact hu.continuous_iteratedDeriv 1 (by norm_num)
  have hc2 : Continuous (iteratedDeriv 2 u) := hu.continuous_iteratedDeriv 2 (by norm_num)
  have hc3 : Continuous (iteratedDeriv 3 u) := hu.continuous_iteratedDeriv 3 (by norm_num)
  have hφ_cont : Continuous φ :=
    (((continuous_const.mul (continuous_relu.comp hc1.neg)).add
      (continuous_const.mul (continuous_relu.comp hc2))).add
      (continuous_const.mul (continuous_relu.comp hc3.neg)))
  have hφ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t := fun t _ ↦ by
    dsimp [φ]
    have := relu_nonneg (-deriv u t)
    have := relu_nonneg (iteratedDeriv 2 u t)
    have := relu_nonneg (-iteratedDeriv 3 u t)
    positivity
  rw [derivPenaltyLoss_def,
    intervalIntegral_eq_zero_iff_of_continuousOn_nonneg hT hφ_cont.continuousOn hφ_nonneg]
  refine forall₂_congr fun t _ ↦ ?_
  dsimp [φ]
  have hr1 := relu_nonneg (-deriv u t)
  have hr2 := relu_nonneg (iteratedDeriv 2 u t)
  have hr3 := relu_nonneg (-iteratedDeriv 3 u t)
  constructor
  · intro hsum
    have hz1 : relu (-deriv u t) = 0 := by nlinarith
    have hz2 : relu (iteratedDeriv 2 u t) = 0 := by nlinarith
    have hz3 : relu (-iteratedDeriv 3 u t) = 0 := by nlinarith
    rw [relu_eq_zero_iff_nonpos] at hz1 hz2 hz3
    exact ⟨by linarith, hz2, by linarith⟩
  · rintro ⟨hd1, hd2, hd3⟩
    rw [relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos hd2,
      relu_eq_zero_of_nonpos (by linarith)]
    ring

/-- Every function `u` satisfying `HasAlternatingThreeDerivsOn u (Set.Icc 0 T)` (`0 ≤ T`) incurs
zero derivative-penalty loss `derivPenaltyLoss C₁ C₂ C₃ T u = 0`. -/
theorem derivPenaltyLoss_eq_zero_of_hasAlternatingThreeDerivsOn (C₁ C₂ C₃ : ℝ) {T : ℝ}
    (hT : 0 ≤ T) {u : ℝ → ℝ} (hu : HasAlternatingThreeDerivsOn u (Set.Icc 0 T)) :
    derivPenaltyLoss C₁ C₂ C₃ T u = 0 := by
  rw [derivPenaltyLoss_def]
  have heq : Set.EqOn
      (fun t ↦ C₁ * relu (-deriv u t) + C₂ * relu (iteratedDeriv 2 u t) +
        C₃ * relu (-iteratedDeriv 3 u t))
      0 (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hu t ht
    simp only [Pi.zero_apply, relu_eq_zero_of_nonpos (by linarith : -deriv u t ≤ 0),
      relu_eq_zero_of_nonpos h2.le,
      relu_eq_zero_of_nonpos (by linarith : -iteratedDeriv 3 u t ≤ 0)]
    ring
  rw [intervalIntegral.integral_congr heq]
  simp

/-- For `0 ≤ τ`, the supervised data-fit loss `dataFitLoss τ u target` is nonnegative. -/
theorem dataFitLoss_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (u target : ℝ → ℝ) :
    0 ≤ dataFitLoss τ u target := by
  rw [dataFitLoss_def]
  exact intervalIntegral.integral_nonneg hτ fun t _ ↦ sq_nonneg _

/-- Exact-zero characterization of `dataFitLoss`: for `0 < τ` and functions `u`, `target`
continuous on `[0, τ]`, `dataFitLoss τ u target = 0` if and only if `u` and `target` agree
everywhere on `[0, τ]`. -/
theorem dataFitLoss_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) {u target : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 τ)) (htarget : ContinuousOn target (Set.Icc 0 τ)) :
    dataFitLoss τ u target = 0 ↔ Set.EqOn u target (Set.Icc 0 τ) := by
  have hcont : ContinuousOn (fun t ↦ |u t - target t| ^ 2) (Set.Icc 0 τ) :=
    (hu.sub htarget).abs.pow 2
  rw [dataFitLoss_def,
    intervalIntegral_eq_zero_iff_of_continuousOn_nonneg hτ hcont fun _ _ ↦ sq_nonneg _]
  refine forall₂_congr fun t _ ↦ ?_
  rw [sq_eq_zero_iff, abs_eq_zero, sub_eq_zero]

end TrainingLosses

end Papers.arxiv_2312_06857
