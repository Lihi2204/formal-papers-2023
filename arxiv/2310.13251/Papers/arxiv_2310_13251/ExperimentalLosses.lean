module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Experimental Nonconvex Loss Functions for Sparse Binary Classification

Exact gradients, everywhere differentiability, and coordinate-free `L`-smoothness
(`TauCeti.HasLipschitzGrad`) on arbitrary real inner product spaces for the four nonconvex binary
classification loss functions used in the experimental evaluation of Wang and Peng (*Stochastic
Conjugate Frameworks for Nonconvex and Nonsmooth Optimization*, `arXiv:2310.13251`, Section 6.1):

1. Lorenz loss (`lorenzLossScalar`, `lorenzLoss`, `lorenzLossGrad`);
2. Normalized sigmoid loss (`normSigmoidLossScalar`, `normSigmoidLoss`, `normSigmoidLossGrad`);
3. Logistic difference loss (`logisticDiffLossScalar`, `logisticDiffLoss`, `logisticDiffLossGrad`);
4. Nonconvex two-layer neural network loss (`twoLayerNNLossScalar`, `twoLayerNNLoss`,
   `twoLayerNNLossGrad`).

## Main declarations

* `Papers.arxiv_2310_13251.hasLipschitzGrad_comp_inner`: general chain-rule smoothness transfer
  from a scalar loss `ℓ : ℝ → ℝ` with Lipschitz derivative `ℓ'` to `w ↦ ℓ (b * ⟪a, w⟫_ℝ)` on any
  real inner product space `H`.
* `Papers.arxiv_2310_13251.lorenzLossScalar`, `Papers.arxiv_2310_13251.lorenzLossScalarDeriv`,
  `Papers.arxiv_2310_13251.lorenzLoss`, `Papers.arxiv_2310_13251.lorenzLossGrad`,
  `Papers.arxiv_2310_13251.hasDerivAt_lorenzLossScalar`,
  `Papers.arxiv_2310_13251.abs_lorenzLossScalarDeriv_sub_le`,
  `Papers.arxiv_2310_13251.hasLipschitzGrad_lorenzLoss`,
  `Papers.arxiv_2310_13251.hasLipschitzGrad_four_lorenzLoss`: Lorenz loss, everywhere
  differentiability (including at the boundary `t = 1`), `2`-Lipschitz scalar derivative, and
  `4`-smoothness under `|b| ≤ 1` and `‖a‖ ≤ 1`.
* `Papers.arxiv_2310_13251.normSigmoidLossScalar`,
  `Papers.arxiv_2310_13251.normSigmoidLossScalar_eq_one_sub_tanh`,
  `Papers.arxiv_2310_13251.normSigmoidLossScalarDeriv`,
  `Papers.arxiv_2310_13251.normSigmoidLoss`, `Papers.arxiv_2310_13251.normSigmoidLossGrad`,
  `Papers.arxiv_2310_13251.hasDerivAt_normSigmoidLossScalar`,
  `Papers.arxiv_2310_13251.abs_normSigmoidLossScalarDeriv_sub_le`,
  `Papers.arxiv_2310_13251.hasLipschitzGrad_normSigmoidLoss`: normalized sigmoid loss
  `1 - tanh t`, gradient formula, and sharp `4 / (3 * √3)` scalar derivative Lipschitz constant.
* `Papers.arxiv_2310_13251.logisticDiffLossScalar`,
  `Papers.arxiv_2310_13251.logisticDiffLossScalarDeriv`,
  `Papers.arxiv_2310_13251.logisticDiffLoss`, `Papers.arxiv_2310_13251.logisticDiffLossGrad`,
  `Papers.arxiv_2310_13251.hasDerivAt_logisticDiffLossScalar`,
  `Papers.arxiv_2310_13251.abs_logisticDiffLossScalarDeriv_sub_le`,
  `Papers.arxiv_2310_13251.abs_logisticDiffLossScalarDeriv_sub_le_paper`,
  `Papers.arxiv_2310_13251.hasLipschitzGrad_logisticDiffLoss`,
  `Papers.arxiv_2310_13251.hasLipschitzGrad_logisticDiffLoss_paper`,
  `Papers.arxiv_2310_13251.hasLipschitzGrad_logisticDiffLoss_unit_paper`,
  `Papers.arxiv_2310_13251.logisticDiffLossScalarDeriv_zero_ne_normSigmoidLossScalarDeriv_zero`,
  `Papers.arxiv_2310_13251.logisticDiffLossGrad_ne_printed_formula`: logistic difference loss,
  exact gradient, closed-form `1 / (6 * √3)` bound and exact paper `92372 / 1000000` smoothness
  bound, plus counterexamples witnessing the printed gradient discrepancy.
* `Papers.arxiv_2310_13251.twoLayerNNLossScalar`,
  `Papers.arxiv_2310_13251.twoLayerNNLossScalarDeriv`,
  `Papers.arxiv_2310_13251.twoLayerNNLoss`, `Papers.arxiv_2310_13251.twoLayerNNLossGrad`,
  `Papers.arxiv_2310_13251.hasDerivAt_twoLayerNNLossScalar`,
  `Papers.arxiv_2310_13251.abs_twoLayerNNLossScalarDeriv_sub_le`,
  `Papers.arxiv_2310_13251.hasLipschitzGrad_twoLayerNNLoss`,
  `Papers.arxiv_2310_13251.not_abs_twoLayerNNLossScalarDeriv_sub_le_paper`,
  `Papers.arxiv_2310_13251.not_hasLipschitzGrad_twoLayerNNLoss_paper`: two-layer neural network
  loss, gradient, valid `4 / 25 = 0.16` smoothness bound, and explicit disproof of the printed
  `L = 0.15405` (`3081 / 20000`) claim at `t₀ = -Real.log (5 / 8)`.

## Source correspondence

From `SCG.tex` (`arXiv:2310.13251`), Section 6.1 (lines 843–906):

* `\label{loss1}`: `lorenzLossScalar`, `lorenzLoss`, `lorenzLossGrad`,
  `hasLipschitzGrad_lorenzLoss`, `hasLipschitzGrad_four_lorenzLoss`.
* `\label{loss2}`: `normSigmoidLossScalar`, `normSigmoidLossScalar_eq_one_sub_tanh`,
  `normSigmoidLoss`, `normSigmoidLossGrad`, `hasLipschitzGrad_normSigmoidLoss`.
* `\label{loss3}`: `logisticDiffLossScalar`, `logisticDiffLoss`, `logisticDiffLossGrad`,
  `hasLipschitzGrad_logisticDiffLoss_paper`, `hasLipschitzGrad_logisticDiffLoss_unit_paper`,
  `hasLipschitzGrad_logisticDiffLoss`.
* `\label{loss4}`: `twoLayerNNLossScalar`, `twoLayerNNLoss`, `twoLayerNNLossGrad`,
  `hasLipschitzGrad_twoLayerNNLoss`, `not_abs_twoLayerNNLossScalarDeriv_sub_le_paper`,
  `not_hasLipschitzGrad_twoLayerNNLoss_paper`.

## Source notes

* In `SCG.tex` Section 6.1 (line 890, immediately after `\label{loss3}`), the printed gradient
  `\nabla_w \ell_c` inadvertently duplicates the normalized sigmoid gradient formula
  `\nabla_w \ell_b` from `\label{loss2}`. The actual gradient `logisticDiffLossGrad` disagrees
  with this printed formula at `w = 0` for every `a ≠ 0` and `b ≠ 0`
  (`logisticDiffLossScalarDeriv_zero_ne_normSigmoidLossScalarDeriv_zero`,
  `logisticDiffLossGrad_ne_printed_formula`). Meanwhile, the printed smoothness constant
  `L = 0.092372` at line 892 holds rigorously (`hasLipschitzGrad_logisticDiffLoss_paper`).
* For `\label{loss4}`, `SCG.tex` line 905 states `L = 0.15405` (`3081 / 20000`), which is strictly
  smaller than `ℓ_d''(-log (5 / 8)) = 4400 / 28561 ≈ 0.15405623`; this printed constant is refuted
  by `not_abs_twoLayerNNLossScalarDeriv_sub_le_paper` and
  `not_hasLipschitzGrad_twoLayerNNLoss_paper`, and replaced by the valid global bound `4 / 25 =
  0.16` (`hasLipschitzGrad_twoLayerNNLoss`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2310_13251

/-! ### General composition helper -/

section Composition

/-- Transfer `M`-Lipschitzness of a scalar derivative `ℓ'` and everywhere differentiability of
`ℓ` to coordinate-free `L`-smoothness of `w ↦ ℓ (b * ⟪a, w⟫_ℝ)` on any real inner product space
`H`, with Lipschitz constant `M * b ^ 2 * ‖a‖ ^ 2` and gradient
`w ↦ (b * ℓ' (b * ⟪a, w⟫_ℝ)) • a`. -/
theorem hasLipschitzGrad_comp_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ℓ ℓ' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ t : ℝ, HasDerivAt ℓ (ℓ' t) t)
    (hlip : ∀ t s : ℝ, |ℓ' t - ℓ' s| ≤ M * |t - s|) (a : H) (b : ℝ) :
    TauCeti.HasLipschitzGrad (M * b ^ 2 * ‖a‖ ^ 2)
      (fun w : H ↦ ℓ (b * ⟪a, w⟫_ℝ))
      (fun w : H ↦ (b * ℓ' (b * ⟪a, w⟫_ℝ)) • a) := by
  refine ⟨by positivity, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun x : H ↦ b * ⟪a, x⟫_ℝ) (b • innerSL ℝ a) w :=
      (b • innerSL ℝ a).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp)
    have hcomp := (hd (b * ⟪a, w⟫_ℝ)).comp_hasFDerivAt w hlin
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    ring
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_sub, abs_mul]
    have hstep := hlip (b * ⟪a, x⟫_ℝ) (b * ⟪a, y⟫_ℝ)
    have hinner : |b * ⟪a, x⟫_ℝ - b * ⟪a, y⟫_ℝ| ≤ |b| * (‖a‖ * ‖x - y‖) := by
      rw [← mul_sub, abs_mul, ← inner_sub_right]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a (x - y)) (abs_nonneg b)
    calc
      |b| * |ℓ' (b * ⟪a, x⟫_ℝ) - ℓ' (b * ⟪a, y⟫_ℝ)| * ‖a‖
          ≤ |b| * (M * |b * ⟪a, x⟫_ℝ - b * ⟪a, y⟫_ℝ|) * ‖a‖ := by
            gcongr
      _ ≤ |b| * (M * (|b| * (‖a‖ * ‖x - y‖))) * ‖a‖ := by
            gcongr
      _ = M * b ^ 2 * ‖a‖ ^ 2 * ‖x - y‖ := by
            rw [← sq_abs b]
            ring

end Composition

/-! ### Lorenz loss -/

section LorenzLoss

/-- Scalar Lorenz loss `t ↦ log (1 + (t - 1) ^ 2)` for `t ≤ 1` and `0` for `t > 1`. -/
def lorenzLossScalar (t : ℝ) : ℝ :=
  if t ≤ 1 then Real.log (1 + (t - 1) ^ 2) else 0

/-- Defining formula for `lorenzLossScalar`. -/
theorem lorenzLossScalar_def (t : ℝ) :
    lorenzLossScalar t = if t ≤ 1 then Real.log (1 + (t - 1) ^ 2) else 0 := rfl

/-- Derivative of the scalar Lorenz loss: `2 * (t - 1) / (1 + (t - 1) ^ 2)` for `t ≤ 1` and `0`
for `t > 1`. -/
def lorenzLossScalarDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 then 2 * (t - 1) / (1 + (t - 1) ^ 2) else 0

/-- Defining formula for `lorenzLossScalarDeriv`. -/
theorem lorenzLossScalarDeriv_def (t : ℝ) :
    lorenzLossScalarDeriv t = if t ≤ 1 then 2 * (t - 1) / (1 + (t - 1) ^ 2) else 0 := rfl

private lemma lorenzLossScalar_le_sq_sub_one (x : ℝ) :
    ‖lorenzLossScalar x‖ ≤ ‖x - 1‖ ^ 2 := by
  rw [lorenzLossScalar_def]
  split_ifs with hx
  · have hpos : 0 < 1 + (x - 1) ^ 2 := by positivity
    have hge : 1 ≤ 1 + (x - 1) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hnonneg : 0 ≤ Real.log (1 + (x - 1) ^ 2) := Real.log_nonneg hge
    have hle : Real.log (1 + (x - 1) ^ 2) ≤ (x - 1) ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    rw [Real.norm_of_nonneg hnonneg, Real.norm_eq_abs, sq_abs]
    exact hle
  · simp [sq_nonneg]

/-- The scalar Lorenz loss is differentiable everywhere on `ℝ` (including at `t = 1`), with
derivative `lorenzLossScalarDeriv`. -/
theorem hasDerivAt_lorenzLossScalar (t : ℝ) :
    HasDerivAt lorenzLossScalar (lorenzLossScalarDeriv t) t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hmem : Iio (1 : ℝ) ∈ 𝓝 t := isOpen_Iio.mem_nhds hlt
    have heq : lorenzLossScalar =ᶠ[𝓝 t] fun x : ℝ ↦ Real.log (1 + (x - 1) ^ 2) := by
      filter_upwards [hmem] with x hx
      rw [lorenzLossScalar_def, ite_eq_left_iff.2 fun h ↦ absurd hx.le h]
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have hsq : HasDerivAt (fun x : ℝ ↦ 1 + (x - 1) ^ 2) (2 * (t - 1)) t := by
      have hp := (hsub.fun_pow 2).const_add 1
      simpa [Nat.cast_ofNat, pow_one, mul_one] using hp
    have hden : (1 + (t - 1) ^ 2) ≠ 0 := by positivity
    have hlog := hsq.log hden
    rw [lorenzLossScalarDeriv_def, ite_eq_left_iff.2 fun h ↦ absurd hlt.le h]
    exact hlog.congr_of_eventuallyEq heq
  · have hval : lorenzLossScalar 1 = 0 := by simp [lorenzLossScalar_def]
    have hder : lorenzLossScalarDeriv 1 = 0 := by simp [lorenzLossScalarDeriv_def]
    rw [hder]
    refine HasDerivAt.of_isLittleO ?_
    rw [hval]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hc] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    simp only [sub_zero, smul_eq_mul, mul_zero]
    calc
      ‖lorenzLossScalar x‖ ≤ ‖x - 1‖ ^ 2 := lorenzLossScalar_le_sq_sub_one x
      _ = ‖x - 1‖ * ‖x - 1‖ := sq _
      _ ≤ c * ‖x - 1‖ := mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)
  · have hmem : Ioi (1 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds hgt
    have heq : lorenzLossScalar =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with x hx
      rw [lorenzLossScalar_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)]
    rw [lorenzLossScalarDeriv_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hgt)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq

private lemma abs_lorenz_branch_sub_le (u v : ℝ) :
    |2 * u / (1 + u ^ 2) - 2 * v / (1 + v ^ 2)| ≤ 2 * |u - v| := by
  have hu : 0 < 1 + u ^ 2 := by positivity
  have hv : 0 < 1 + v ^ 2 := by positivity
  have hid : 2 * u / (1 + u ^ 2) - 2 * v / (1 + v ^ 2) =
      2 * (u - v) * (1 - u * v) / ((1 + u ^ 2) * (1 + v ^ 2)) := by
    field_simp
    ring
  rw [hid, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos (mul_pos hu hv)]
  have hnum : |1 - u * v| ≤ (1 + u ^ 2) * (1 + v ^ 2) := by
    refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (u - v), sq_nonneg (u * v)]
    · nlinarith [sq_nonneg (u + v), sq_nonneg (u * v)]
  calc
    2 * |u - v| * |1 - u * v| / ((1 + u ^ 2) * (1 + v ^ 2))
        ≤ 2 * |u - v| * ((1 + u ^ 2) * (1 + v ^ 2)) / ((1 + u ^ 2) * (1 + v ^ 2)) := by
          gcongr
    _ = 2 * |u - v| := mul_div_cancel_right₀ _ (mul_pos hu hv).ne'

/-- The scalar Lorenz loss derivative is globally `2`-Lipschitz on `ℝ`. -/
theorem abs_lorenzLossScalarDeriv_sub_le (t s : ℝ) :
    |lorenzLossScalarDeriv t - lorenzLossScalarDeriv s| ≤ 2 * |t - s| := by
  rw [lorenzLossScalarDeriv_def, lorenzLossScalarDeriv_def]
  by_cases ht : t ≤ 1 <;> by_cases hs : s ≤ 1
  · simp only [ht, hs, ↓reduceIte]
    simpa only [sub_sub_sub_cancel_right] using abs_lorenz_branch_sub_le (t - 1) (s - 1)
  · simp only [ht, hs, ↓reduceIte, sub_zero]
    have hlt : 1 < s := not_le.1 hs
    have h0 : |2 * (t - 1) / (1 + (t - 1) ^ 2) - 2 * (0 : ℝ) / (1 + 0 ^ 2)| ≤ 2 * |(t - 1) - 0| :=
      abs_lorenz_branch_sub_le (t - 1) 0
    simp only [mul_zero, zero_div, sub_zero] at h0
    have hts : |t - 1| ≤ |t - s| := by
      rw [abs_of_nonpos (sub_nonpos.2 ht), abs_of_nonpos (sub_nonpos.2 (ht.trans hlt.le))]
      linarith
    exact h0.trans (mul_le_mul_of_nonneg_left hts (by norm_num))
  · simp only [ht, hs, ↓reduceIte, zero_sub, abs_neg]
    have hlt : 1 < t := not_le.1 ht
    have h0 : |2 * (s - 1) / (1 + (s - 1) ^ 2) - 2 * (0 : ℝ) / (1 + 0 ^ 2)| ≤ 2 * |(s - 1) - 0| :=
      abs_lorenz_branch_sub_le (s - 1) 0
    simp only [mul_zero, zero_div, sub_zero] at h0
    have hst : |s - 1| ≤ |t - s| := by
      rw [abs_of_nonpos (sub_nonpos.2 hs), abs_of_nonneg (sub_nonneg.2 (hs.trans hlt.le))]
      linarith
    exact h0.trans (mul_le_mul_of_nonneg_left hst (by norm_num))
  · simp only [ht, hs, ↓reduceIte, sub_self, abs_zero]
    positivity

section Vector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lorenz loss `w ↦ lorenzLossScalar (b * ⟪a, w⟫_ℝ)` on a real inner product space `H`. -/
def lorenzLoss (a : H) (b : ℝ) (w : H) : ℝ :=
  lorenzLossScalar (b * ⟪a, w⟫_ℝ)

/-- Defining formula for `lorenzLoss`. -/
theorem lorenzLoss_def (a : H) (b : ℝ) (w : H) :
    lorenzLoss a b w = lorenzLossScalar (b * ⟪a, w⟫_ℝ) := rfl

/-- Gradient of the Lorenz loss with respect to `w`. -/
def lorenzLossGrad (a : H) (b : ℝ) (w : H) : H :=
  (b * lorenzLossScalarDeriv (b * ⟪a, w⟫_ℝ)) • a

/-- Defining formula for `lorenzLossGrad`. -/
theorem lorenzLossGrad_def (a : H) (b : ℝ) (w : H) :
    lorenzLossGrad a b w = (b * lorenzLossScalarDeriv (b * ⟪a, w⟫_ℝ)) • a := rfl

/-- The Lorenz loss is `(2 * b ^ 2 * ‖a‖ ^ 2)`-smooth on any real inner product space `H`. -/
theorem hasLipschitzGrad_lorenzLoss (a : H) (b : ℝ) :
    TauCeti.HasLipschitzGrad (2 * b ^ 2 * ‖a‖ ^ 2) (lorenzLoss a b) (lorenzLossGrad a b) :=
  hasLipschitzGrad_comp_inner (by norm_num) hasDerivAt_lorenzLossScalar
    abs_lorenzLossScalarDeriv_sub_le a b

/-- Under unit bounds `|b| ≤ 1` and `‖a‖ ≤ 1`, the Lorenz loss is `4`-smooth on `H`. -/
theorem hasLipschitzGrad_four_lorenzLoss {a : H} {b : ℝ} (hb : |b| ≤ 1) (ha : ‖a‖ ≤ 1) :
    TauCeti.HasLipschitzGrad 4 (lorenzLoss a b) (lorenzLossGrad a b) := by
  have hb2 : b ^ 2 ≤ 1 := by
    rw [← sq_abs b]
    nlinarith [abs_nonneg b]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hle : 2 * b ^ 2 * ‖a‖ ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg b, sq_nonneg ‖a‖]
  exact (hasLipschitzGrad_lorenzLoss a b).mono hle

end Vector

end LorenzLoss

/-! ### Normalized sigmoid loss -/

section NormSigmoidLoss

/-- Scalar normalized sigmoid loss `t ↦ 2 * exp (-t) / (exp t + exp (-t))`. -/
def normSigmoidLossScalar (t : ℝ) : ℝ :=
  2 * Real.exp (-t) / (Real.exp t + Real.exp (-t))

/-- Defining formula for `normSigmoidLossScalar`. -/
theorem normSigmoidLossScalar_def (t : ℝ) :
    normSigmoidLossScalar t = 2 * Real.exp (-t) / (Real.exp t + Real.exp (-t)) := rfl

/-- Identity `normSigmoidLossScalar t = 1 - Real.tanh t`. -/
theorem normSigmoidLossScalar_eq_one_sub_tanh (t : ℝ) :
    normSigmoidLossScalar t = 1 - Real.tanh t := by
  rw [normSigmoidLossScalar_def, Real.tanh_eq]
  have hden : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
  field_simp
  ring

/-- Derivative of the scalar normalized sigmoid loss: `-4 / (exp t + exp (-t)) ^ 2`. -/
def normSigmoidLossScalarDeriv (t : ℝ) : ℝ :=
  -4 / (Real.exp t + Real.exp (-t)) ^ 2

/-- Defining formula for `normSigmoidLossScalarDeriv`. -/
theorem normSigmoidLossScalarDeriv_def (t : ℝ) :
    normSigmoidLossScalarDeriv t = -4 / (Real.exp t + Real.exp (-t)) ^ 2 := rfl

private lemma normSigmoidLossScalarDeriv_eq_tanh_sq_sub_one (t : ℝ) :
    normSigmoidLossScalarDeriv t = Real.tanh t ^ 2 - 1 := by
  rw [normSigmoidLossScalarDeriv_def, Real.tanh_eq]
  have hden : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp
  nlinarith [hexp]

private lemma hasDerivAt_tanh (t : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have hneg : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hnum : HasDerivAt (fun x : ℝ ↦ Real.exp x - Real.exp (-x))
      (Real.exp t + Real.exp (-t)) t := by
    simpa [sub_neg_eq_add] using (Real.hasDerivAt_exp t).fun_sub hneg
  have hden : HasDerivAt (fun x : ℝ ↦ Real.exp x + Real.exp (-x))
      (Real.exp t - Real.exp (-t)) t := by
    simpa [sub_eq_add_neg] using (Real.hasDerivAt_exp t).fun_add hneg
  have hne : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
  have hd : HasDerivAt (fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)))
      (1 - Real.tanh t ^ 2) t := by
    refine (hnum.fun_div hden hne).congr_deriv ?_
    rw [Real.tanh_eq]
    field_simp
  exact hd.congr_of_eventuallyEq (Eventually.of_forall Real.tanh_eq)

/-- The scalar normalized sigmoid loss is differentiable everywhere on `ℝ` with derivative
`normSigmoidLossScalarDeriv`. -/
theorem hasDerivAt_normSigmoidLossScalar (t : ℝ) :
    HasDerivAt normSigmoidLossScalar (normSigmoidLossScalarDeriv t) t := by
  rw [normSigmoidLossScalarDeriv_eq_tanh_sq_sub_one]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.tanh x) (-(1 - Real.tanh t ^ 2)) t := by
    simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_tanh t)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall normSigmoidLossScalar_eq_one_sub_tanh)
    |>.congr_deriv ?_
  ring

/-- The derivative of the scalar normalized sigmoid loss is globally `4 / (3 * √3)`-Lipschitz
on `ℝ`. -/
theorem abs_normSigmoidLossScalarDeriv_sub_le (t s : ℝ) :
    |normSigmoidLossScalarDeriv t - normSigmoidLossScalarDeriv s| ≤
      4 / (3 * Real.sqrt 3) * |t - s| := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt normSigmoidLossScalarDeriv
      (2 * Real.tanh x * (1 - Real.tanh x ^ 2)) univ x := by
    intro x _
    have hsq := ((hasDerivAt_tanh x).fun_pow 2).sub_const (1 : ℝ)
    have hderiv : HasDerivAt normSigmoidLossScalarDeriv
        (2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
      refine hsq.congr_of_eventuallyEq
        (Eventually.of_forall normSigmoidLossScalarDeriv_eq_tanh_sq_sub_one) |>.congr_deriv ?_
      norm_num
    exact hderiv.hasDerivWithinAt
  have hbound : ∀ x ∈ (univ : Set ℝ),
      ‖2 * Real.tanh x * (1 - Real.tanh x ^ 2)‖ ≤ 4 / (3 * Real.sqrt 3) := by
    intro x _
    rw [Real.norm_eq_abs]
    set u := Real.tanh x
    have hu2 : u ^ 2 < 1 := Real.tanh_sq_lt_one x
    have hcalc : (4 / (3 * Real.sqrt 3)) ^ 2 - (2 * u * (1 - u ^ 2)) ^ 2 =
        4 / 27 * ((4 - 3 * u ^ 2) * (1 - 3 * u ^ 2) ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hprod : 0 ≤ (4 - 3 * u ^ 2) * (1 - 3 * u ^ 2) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hsq : (2 * u * (1 - u ^ 2)) ^ 2 ≤ (4 / (3 * Real.sqrt 3)) ^ 2 := by
      linarith
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq (by positivity))
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (mem_univ s) (mem_univ t)
  simpa only [Real.norm_eq_abs] using hmvt

section Vector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Normalized sigmoid loss `w ↦ normSigmoidLossScalar (b * ⟪a, w⟫_ℝ)` on a real inner product
space `H`. -/
def normSigmoidLoss (a : H) (b : ℝ) (w : H) : ℝ :=
  normSigmoidLossScalar (b * ⟪a, w⟫_ℝ)

/-- Defining formula for `normSigmoidLoss`. -/
theorem normSigmoidLoss_def (a : H) (b : ℝ) (w : H) :
    normSigmoidLoss a b w = normSigmoidLossScalar (b * ⟪a, w⟫_ℝ) := rfl

/-- Gradient of the normalized sigmoid loss with respect to `w`. -/
def normSigmoidLossGrad (a : H) (b : ℝ) (w : H) : H :=
  (b * normSigmoidLossScalarDeriv (b * ⟪a, w⟫_ℝ)) • a

/-- Defining formula for `normSigmoidLossGrad`. -/
theorem normSigmoidLossGrad_def (a : H) (b : ℝ) (w : H) :
    normSigmoidLossGrad a b w = (b * normSigmoidLossScalarDeriv (b * ⟪a, w⟫_ℝ)) • a := rfl

/-- The normalized sigmoid loss is `(4 / (3 * √3) * b ^ 2 * ‖a‖ ^ 2)`-smooth on any real inner
product space `H`. -/
theorem hasLipschitzGrad_normSigmoidLoss (a : H) (b : ℝ) :
    TauCeti.HasLipschitzGrad (4 / (3 * Real.sqrt 3) * b ^ 2 * ‖a‖ ^ 2)
      (normSigmoidLoss a b) (normSigmoidLossGrad a b) :=
  hasLipschitzGrad_comp_inner (by positivity) hasDerivAt_normSigmoidLossScalar
    abs_normSigmoidLossScalarDeriv_sub_le a b

end Vector

end NormSigmoidLoss

/-! ### Logistic difference loss -/

section LogisticDiffLoss

/-- Scalar logistic difference loss `t ↦ log (1 + exp (-t)) - log (1 + exp (-t - 1))`. -/
def logisticDiffLossScalar (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-t)) - Real.log (1 + Real.exp (-t - 1))

/-- Defining formula for `logisticDiffLossScalar`. -/
theorem logisticDiffLossScalar_def (t : ℝ) :
    logisticDiffLossScalar t =
      Real.log (1 + Real.exp (-t)) - Real.log (1 + Real.exp (-t - 1)) := rfl

/-- Derivative of the scalar logistic difference loss:
`-exp (-t) / (1 + exp (-t)) + exp (-t - 1) / (1 + exp (-t - 1))`. -/
def logisticDiffLossScalarDeriv (t : ℝ) : ℝ :=
  -Real.exp (-t) / (1 + Real.exp (-t)) + Real.exp (-t - 1) / (1 + Real.exp (-t - 1))

/-- Defining formula for `logisticDiffLossScalarDeriv`. -/
theorem logisticDiffLossScalarDeriv_def (t : ℝ) :
    logisticDiffLossScalarDeriv t =
      -Real.exp (-t) / (1 + Real.exp (-t)) + Real.exp (-t - 1) / (1 + Real.exp (-t - 1)) := rfl

private lemma hasDerivAt_log_one_add_exp_neg (c : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp (-x - c)))
      (-Real.exp (-t - c) / (1 + Real.exp (-t - c))) t := by
  have harg : HasDerivAt (fun x : ℝ ↦ -x - c) (-1) t :=
    (hasDerivAt_neg t).sub_const c
  have hexp : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x - c)) (-Real.exp (-t - c)) t := by
    simpa [mul_neg_one] using (harg.exp).const_add 1
  exact hexp.log (by positivity)

/-- The scalar logistic difference loss is differentiable everywhere on `ℝ` with derivative
`logisticDiffLossScalarDeriv`. -/
theorem hasDerivAt_logisticDiffLossScalar (t : ℝ) :
    HasDerivAt logisticDiffLossScalar (logisticDiffLossScalarDeriv t) t := by
  have hd := (hasDerivAt_log_one_add_exp_neg 0 t).fun_sub (hasDerivAt_log_one_add_exp_neg 1 t)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp [logisticDiffLossScalar_def]
  · rw [logisticDiffLossScalarDeriv_def, sub_zero]
    ring

private lemma hasDerivAt_neg_logistic_sigmoid (c : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Real.exp (-x - c) / (1 + Real.exp (-x - c)))
      (Real.exp (-t - c) / (1 + Real.exp (-t - c)) ^ 2) t := by
  have harg : HasDerivAt (fun x : ℝ ↦ -x - c) (-1) t := (hasDerivAt_neg t).sub_const c
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x - c)) (-Real.exp (-t - c)) t := by
    simpa [mul_neg_one] using harg.exp
  have hnum : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x - c)) (Real.exp (-t - c)) t := by
    simpa [neg_neg] using he.fun_neg
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x - c)) (-Real.exp (-t - c)) t := by
    simpa using he.const_add 1
  refine (hnum.fun_div hden (by positivity)).congr_deriv ?_
  have hd : 1 + Real.exp (-t - c) ≠ 0 := by positivity
  field_simp
  ring

private lemma exp_neg_div_one_add_sq_eq_neg_quarter_normSigmoid (u : ℝ) :
    Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 = -(1 / 4) * normSigmoidLossScalarDeriv (u / 2) := by
  rw [normSigmoidLossScalarDeriv_def]
  have h1 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have h3 : Real.exp (u / 2) ^ 2 * Real.exp (-u) = 1 := by
    rw [← h2, ← mul_pow, h1, one_pow]
  have hd1 : 1 + Real.exp (-u) ≠ 0 := by positivity
  have hd2 : Real.exp (u / 2) + Real.exp (-(u / 2)) ≠ 0 := by positivity
  field_simp
  calc
    Real.exp (-u) * (Real.exp (u / 2) + Real.exp (-(u / 2))) ^ 2
        = Real.exp (u / 2) ^ 2 * Real.exp (-u) +
            2 * Real.exp (-u) * (Real.exp (u / 2) * Real.exp (-(u / 2))) +
            Real.exp (-u) * Real.exp (-(u / 2)) ^ 2 := by ring
    _ = 1 + 2 * Real.exp (-u) + Real.exp (-u) ^ 2 := by rw [h3, h1, h2]; ring
    _ = (1 + Real.exp (-u)) ^ 2 := by ring

private lemma exp_neg_one_bounds :
    (367879 / 10 ^ 6 : ℝ) ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ (367880 / 10 ^ 6 : ℝ) := by
  have hlo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hhi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg 1, inv_eq_one_div]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hepos]
    linarith
  · rw [div_le_div_iff₀ hepos (by norm_num)]
    linarith

private lemma logisticDiffLossScalarDeriv_hasDerivAt (x : ℝ) :
    HasDerivAt logisticDiffLossScalarDeriv
      (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 -
        Real.exp (-x - 1) / (1 + Real.exp (-x - 1)) ^ 2) x := by
  have h0 := hasDerivAt_neg_logistic_sigmoid 0 x
  have h1 := hasDerivAt_neg_logistic_sigmoid 1 x
  have hsub := h0.fun_sub h1
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv
    (by simp [sub_zero])
  rw [logisticDiffLossScalarDeriv_def]
  dsimp only
  simp only [sub_zero]
  ring

private lemma logisticDiffLossScalarDeriv_secondDeriv_eq (x : ℝ) :
    Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 -
        Real.exp (-x - 1) / (1 + Real.exp (-x - 1)) ^ 2 =
      Real.exp (-x) * (1 - Real.exp (-1)) * (1 - Real.exp (-1) * Real.exp (-x) ^ 2) /
        ((1 + Real.exp (-x)) ^ 2 * (1 + Real.exp (-1) * Real.exp (-x)) ^ 2) := by
  have hexp : Real.exp (-x - 1) = Real.exp (-1) * Real.exp (-x) := by
    rw [show -x - 1 = -1 + -x by ring, Real.exp_add]
  have hd1 : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hd2 : 1 + Real.exp (-1) * Real.exp (-x) ≠ 0 := by positivity
  rw [hexp]
  field_simp
  ring

private lemma logisticDiffLossScalarDeriv_secondDeriv_symm (x : ℝ) :
    (Real.exp (-(-1 - x)) / (1 + Real.exp (-(-1 - x))) ^ 2 -
        Real.exp (-(-1 - x) - 1) / (1 + Real.exp (-(-1 - x) - 1)) ^ 2) =
      -(Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 -
        Real.exp (-x - 1) / (1 + Real.exp (-x - 1)) ^ 2) := by
  have h1 : Real.exp (-(-1 - x)) = Real.exp 1 * Real.exp x := by
    rw [show -(-1 - x) = 1 + x by ring, Real.exp_add]
  have h2 : Real.exp (-(-1 - x) - 1) = Real.exp x := by
    rw [show -(-1 - x) - 1 = x by ring]
  have h3 : Real.exp (-x - 1) = (Real.exp x * Real.exp 1)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have h4 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have h5 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h6 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [h1, h2, h3, h4]
  have hd1 : 1 + Real.exp 1 * Real.exp x ≠ 0 := by positivity
  have hd2 : 1 + Real.exp x ≠ 0 := by positivity
  have hd3 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have hd4 : 1 + (Real.exp x * Real.exp 1)⁻¹ ≠ 0 := by positivity
  field_simp
  ring

private lemma logisticDiffLossScalarDeriv_secondDeriv_bound_of_mul_sq_le_one
    {E c : ℝ} (hE : 0 < E) (hc_lo : 367879 / 10 ^ 6 ≤ c) (hc_hi : c ≤ 367880 / 10 ^ 6)
    (hEc : c * E ^ 2 ≤ 1) :
    |E * (1 - c) * (1 - c * E ^ 2) / ((1 + E) ^ 2 * (1 + c * E) ^ 2)| ≤ 92372 / 10 ^ 6 := by
  have hc_pos : 0 < c := by linarith
  have hc1 : 0 ≤ 1 - c := by linarith
  have hden : 0 < (1 + E) ^ 2 * (1 + c * E) ^ 2 := by positivity
  have hnum_nn : 0 ≤ E * (1 - c) * (1 - c * E ^ 2) :=
    mul_nonneg (mul_nonneg hE.le hc1) (sub_nonneg.2 hEc)
  rw [abs_of_nonneg (div_nonneg hnum_nn hden.le), div_le_iff₀ hden]
  set clo : ℝ := 367879 / 10 ^ 6
  set chi : ℝ := 367880 / 10 ^ 6
  set M : ℝ := 92372 / 10 ^ 6
  set E0 : ℝ := 421 / 1000
  have hden_lb : (1 + E) ^ 2 * (1 + clo * E) ^ 2 ≤ (1 + E) ^ 2 * (1 + c * E) ^ 2 := by
    have hmul : clo * E ≤ c * E := mul_le_mul_of_nonneg_right hc_lo hE.le
    gcongr
  have hnum_ub : E * (1 - c) * (1 - c * E ^ 2) ≤ E - clo * (E + E ^ 3) + chi ^ 2 * E ^ 3 := by
    have h1 : E - c * (E + E ^ 3) = E * (1 - c) * (1 - c * E ^ 2) - c ^ 2 * E ^ 3 := by ring
    have hc_e : clo * (E + E ^ 3) ≤ c * (E + E ^ 3) :=
      mul_le_mul_of_nonneg_right hc_lo (by positivity)
    have hcsq : c ^ 2 * E ^ 3 ≤ chi ^ 2 * E ^ 3 := by
      have hc2 : c ^ 2 ≤ chi ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hc2 (by positivity)
    linarith
  set q2 : ℝ := 3125290199896613 / 250000000000000000
  set q1 : ℝ := 42004380321053087073 / 125000000000000000000
  set q0 : ℝ := 130381456088230136046199 / 250000000000000000000000
  set r1 : ℝ := 9499693830558534772093 / 62500000000000000000000000
  set r0 : ℝ := 57825876663029591847653 / 250000000000000000000000000000
  have hid : M * ((1 + E) ^ 2 * (1 + clo * E) ^ 2) - (E - clo * (E + E ^ 3) + chi ^ 2 * E ^ 3) =
      q2 * E ^ 2 * (E - E0) ^ 2 + q1 * E * (E - E0) ^ 2 +
        (q0 * (E - E0) + r1 / 2) ^ 2 / q0 + (r0 - r1 ^ 2 / (4 * q0)) := by
    dsimp only [M, clo, chi, E0, q2, q1, q0, r1, r0]
    ring
  have hrem_pos : 0 ≤ q2 * E ^ 2 * (E - E0) ^ 2 + q1 * E * (E - E0) ^ 2 +
      (q0 * (E - E0) + r1 / 2) ^ 2 / q0 + (r0 - r1 ^ 2 / (4 * q0)) := by
    have hq2 : 0 ≤ q2 * E ^ 2 * (E - E0) ^ 2 := by positivity
    have hq1 : 0 ≤ q1 * E * (E - E0) ^ 2 := by positivity
    have hq0 : 0 ≤ (q0 * (E - E0) + r1 / 2) ^ 2 / q0 := by positivity
    have hdisc : 0 ≤ r0 - r1 ^ 2 / (4 * q0) := by
      dsimp only [q0, r1, r0]; norm_num
    exact add_nonneg (add_nonneg (add_nonneg hq2 hq1) hq0) hdisc
  have hM_nn : 0 ≤ M := by norm_num [M]
  have hpoly : E - clo * (E + E ^ 3) + chi ^ 2 * E ^ 3 ≤ M * ((1 + E) ^ 2 * (1 + clo * E) ^ 2) :=
    sub_nonneg.1 (hid ▸ hrem_pos)
  exact hnum_ub.trans (hpoly.trans (mul_le_mul_of_nonneg_left hden_lb hM_nn))

private lemma abs_logisticDiffLossScalarDeriv_sub_le_paper_aux (x : ℝ) :
    ‖Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 -
        Real.exp (-x - 1) / (1 + Real.exp (-x - 1)) ^ 2‖ ≤ 92372 / 10 ^ 6 := by
  rw [Real.norm_eq_abs]
  obtain ⟨hc_lo, hc_hi⟩ := exp_neg_one_bounds
  by_cases hEc : Real.exp (-1) * Real.exp (-x) ^ 2 ≤ 1
  · rw [logisticDiffLossScalarDeriv_secondDeriv_eq]
    exact logisticDiffLossScalarDeriv_secondDeriv_bound_of_mul_sq_le_one
      (Real.exp_pos (-x)) hc_lo hc_hi hEc
  · have hEc' : Real.exp (-1) * Real.exp (-(-1 - x)) ^ 2 ≤ 1 := by
      have hsq : Real.exp (-1) * Real.exp (-(-1 - x)) ^ 2 =
          (Real.exp (-1) * Real.exp (-x) ^ 2)⁻¹ := by
        have hsum : Real.exp (-1) * Real.exp (-x) ^ 2 = Real.exp (-1 - 2 * x) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        have hsum' : Real.exp (-1) * Real.exp (-(-1 - x)) ^ 2 = Real.exp (1 + 2 * x) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        rw [hsum, hsum', ← Real.exp_neg]; congr 1; ring
      rw [hsq]
      exact inv_le_one_of_one_le₀ (not_le.1 hEc).le
    rw [← abs_neg, ← logisticDiffLossScalarDeriv_secondDeriv_symm,
      logisticDiffLossScalarDeriv_secondDeriv_eq]
    exact logisticDiffLossScalarDeriv_secondDeriv_bound_of_mul_sq_le_one
      (Real.exp_pos (-(-1 - x))) hc_lo hc_hi hEc'

/-- The derivative of the scalar logistic difference loss is globally `(92372 / 1000000)`-Lipschitz
on `ℝ`, matching the paper constant `L = 0.092372` (`SCG.tex` line 892). -/
theorem abs_logisticDiffLossScalarDeriv_sub_le_paper (t s : ℝ) :
    |logisticDiffLossScalarDeriv t - logisticDiffLossScalarDeriv s| ≤
      (92372 / 1000000 : ℝ) * |t - s| := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt logisticDiffLossScalarDeriv
      (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 -
        Real.exp (-x - 1) / (1 + Real.exp (-x - 1)) ^ 2) univ x :=
    fun x _ ↦ (logisticDiffLossScalarDeriv_hasDerivAt x).hasDerivWithinAt
  have hbound : ∀ x ∈ (univ : Set ℝ),
      ‖Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 -
        Real.exp (-x - 1) / (1 + Real.exp (-x - 1)) ^ 2‖ ≤ 92372 / 1000000 :=
    fun x _ ↦ by simpa only [show (10 : ℝ) ^ 6 = 1000000 by norm_num] using
      abs_logisticDiffLossScalarDeriv_sub_le_paper_aux x
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (mem_univ s) (mem_univ t)
  simpa only [Real.norm_eq_abs] using hmvt

/-- The derivative of the scalar logistic difference loss is globally `1 / (6 * √3)`-Lipschitz
on `ℝ`. -/
theorem abs_logisticDiffLossScalarDeriv_sub_le (t s : ℝ) :
    |logisticDiffLossScalarDeriv t - logisticDiffLossScalarDeriv s| ≤
      1 / (6 * Real.sqrt 3) * |t - s| := by
  have hle : (92372 / 1000000 : ℝ) ≤ 1 / (6 * Real.sqrt 3) := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt 3 := by positivity
    rw [le_div_iff₀ (by positivity : 0 < 6 * Real.sqrt 3)]
    nlinarith [hsq, hsqrt_pos]
  exact (abs_logisticDiffLossScalarDeriv_sub_le_paper t s).trans
    (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

section Vector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Logistic difference loss `w ↦ logisticDiffLossScalar (b * ⟪a, w⟫_ℝ)` on a real inner product
space `H`. -/
def logisticDiffLoss (a : H) (b : ℝ) (w : H) : ℝ :=
  logisticDiffLossScalar (b * ⟪a, w⟫_ℝ)

/-- Defining formula for `logisticDiffLoss`. -/
theorem logisticDiffLoss_def (a : H) (b : ℝ) (w : H) :
    logisticDiffLoss a b w = logisticDiffLossScalar (b * ⟪a, w⟫_ℝ) := rfl

/-- Exact gradient of the logistic difference loss with respect to `w`. -/
def logisticDiffLossGrad (a : H) (b : ℝ) (w : H) : H :=
  (b * logisticDiffLossScalarDeriv (b * ⟪a, w⟫_ℝ)) • a

/-- Defining formula for `logisticDiffLossGrad`. -/
theorem logisticDiffLossGrad_def (a : H) (b : ℝ) (w : H) :
    logisticDiffLossGrad a b w = (b * logisticDiffLossScalarDeriv (b * ⟪a, w⟫_ℝ)) • a := rfl

/-- The logistic difference loss is `(92372 / 1000000 * b ^ 2 * ‖a‖ ^ 2)`-smooth on any real inner
product space `H` (`SCG.tex` line 892). -/
theorem hasLipschitzGrad_logisticDiffLoss_paper (a : H) (b : ℝ) :
    TauCeti.HasLipschitzGrad ((92372 / 1000000 : ℝ) * b ^ 2 * ‖a‖ ^ 2)
      (logisticDiffLoss a b) (logisticDiffLossGrad a b) :=
  hasLipschitzGrad_comp_inner (by norm_num) hasDerivAt_logisticDiffLossScalar
    abs_logisticDiffLossScalarDeriv_sub_le_paper a b

/-- Under unit bounds `|b| ≤ 1` and `‖a‖ ≤ 1`, the logistic difference loss is
`(92372 / 1000000)`-smooth on `H`, matching the paper constant `L = 0.092372` (`SCG.tex` line
892). -/
theorem hasLipschitzGrad_logisticDiffLoss_unit_paper {a : H} {b : ℝ} (hb : |b| ≤ 1)
    (ha : ‖a‖ ≤ 1) :
    TauCeti.HasLipschitzGrad (92372 / 1000000 : ℝ)
      (logisticDiffLoss a b) (logisticDiffLossGrad a b) := by
  have hb2 : b ^ 2 ≤ 1 := by
    rw [← sq_abs b]
    nlinarith [abs_nonneg b]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hle : (92372 / 1000000 : ℝ) * b ^ 2 * ‖a‖ ^ 2 ≤ 92372 / 1000000 := by
    nlinarith [sq_nonneg b, sq_nonneg ‖a‖]
  exact (hasLipschitzGrad_logisticDiffLoss_paper a b).mono hle

/-- The logistic difference loss is `(1 / (6 * √3) * b ^ 2 * ‖a‖ ^ 2)`-smooth on any real inner
product space `H`. -/
theorem hasLipschitzGrad_logisticDiffLoss (a : H) (b : ℝ) :
    TauCeti.HasLipschitzGrad (1 / (6 * Real.sqrt 3) * b ^ 2 * ‖a‖ ^ 2)
      (logisticDiffLoss a b) (logisticDiffLossGrad a b) :=
  hasLipschitzGrad_comp_inner (by positivity) hasDerivAt_logisticDiffLossScalar
    abs_logisticDiffLossScalarDeriv_sub_le a b

end Vector

/-- Discrepancy witness (scalar): at `t = 0`, the true logistic difference derivative
`-1 / 2 + exp (-1) / (1 + exp (-1))` is strictly greater than `-1 = normSigmoidLossScalarDeriv 0`,
refuting the duplicated gradient formula printed for the logistic difference loss. -/
theorem logisticDiffLossScalarDeriv_zero_ne_normSigmoidLossScalarDeriv_zero :
    logisticDiffLossScalarDeriv 0 ≠ normSigmoidLossScalarDeriv 0 := by
  rw [logisticDiffLossScalarDeriv_def, normSigmoidLossScalarDeriv_def]
  simp only [neg_zero, zero_sub, Real.exp_zero]
  have hpos : 0 < Real.exp (-1) / (1 + Real.exp (-1)) :=
    div_pos (Real.exp_pos (-1)) (by positivity)
  linarith

/-- Discrepancy witness (vector): for every `a ≠ 0` and `b ≠ 0` in any real inner product space `H`,
the exact gradient `logisticDiffLossGrad a b 0` disagrees with the duplicated normalized-sigmoid
formula printed for the logistic difference loss. -/
theorem logisticDiffLossGrad_ne_printed_formula {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a : H} {b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logisticDiffLossGrad a b 0 ≠
      (-4 * b / (Real.exp (b * ⟪a, 0⟫_ℝ) + Real.exp (-(b * ⟪a, 0⟫_ℝ))) ^ 2) • a := by
  intro heq
  rw [logisticDiffLossGrad_def, inner_zero_right, mul_zero] at heq
  have hcoef := smul_left_injective ℝ ha heq
  have hsc : logisticDiffLossScalarDeriv 0 = normSigmoidLossScalarDeriv 0 := by
    apply mul_left_cancel₀ hb
    rw [hcoef, normSigmoidLossScalarDeriv_def]
    simp only [neg_zero, Real.exp_zero]
    ring
  exact logisticDiffLossScalarDeriv_zero_ne_normSigmoidLossScalarDeriv_zero hsc

end LogisticDiffLoss

/-! ### Nonconvex two-layer neural network loss -/

section TwoLayerNNLoss

/-- Scalar nonconvex two-layer neural network loss `t ↦ (1 - 1 / (1 + exp (-t))) ^ 2`. -/
def twoLayerNNLossScalar (t : ℝ) : ℝ :=
  (1 - 1 / (1 + Real.exp (-t))) ^ 2

/-- Defining formula for `twoLayerNNLossScalar`. -/
theorem twoLayerNNLossScalar_def (t : ℝ) :
    twoLayerNNLossScalar t = (1 - 1 / (1 + Real.exp (-t))) ^ 2 := rfl

/-- Derivative of the scalar two-layer neural network loss:
`-2 * (exp (-t)) ^ 2 / (1 + exp (-t)) ^ 3`. -/
def twoLayerNNLossScalarDeriv (t : ℝ) : ℝ :=
  -2 * (Real.exp (-t)) ^ 2 / (1 + Real.exp (-t)) ^ 3

/-- Defining formula for `twoLayerNNLossScalarDeriv`. -/
theorem twoLayerNNLossScalarDeriv_def (t : ℝ) :
    twoLayerNNLossScalarDeriv t = -2 * (Real.exp (-t)) ^ 2 / (1 + Real.exp (-t)) ^ 3 := rfl

/-- The scalar two-layer neural network loss is differentiable everywhere on `ℝ` with derivative
`twoLayerNNLossScalarDeriv`. -/
theorem hasDerivAt_twoLayerNNLossScalar (t : ℝ) :
    HasDerivAt twoLayerNNLossScalar (twoLayerNNLossScalarDeriv t) t := by
  have he : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_neg t).exp).const_add 1
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 - 1 / (1 + Real.exp (-x)))
      (-Real.exp (-t) / (1 + Real.exp (-t)) ^ 2) t := by
    have hdiv := he.inv (by positivity : 1 + Real.exp (-t) ≠ 0)
    have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub hdiv
    refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [one_div])).congr_deriv
      ?_
    ring
  have hsq := hinv.fun_pow 2
  refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ rfl)).congr_deriv ?_
  rw [twoLayerNNLossScalarDeriv_def]
  have hd : 1 + Real.exp (-t) ≠ 0 := by positivity
  norm_num
  field_simp
  ring

private lemma hasDerivAt_twoLayerNNLossScalarDeriv (x : ℝ) :
    HasDerivAt twoLayerNNLossScalarDeriv
      (2 * Real.exp (-x) ^ 2 * (2 - Real.exp (-x)) / (1 + Real.exp (-x)) ^ 4) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hnum : HasDerivAt (fun y : ℝ ↦ -2 * (Real.exp (-y)) ^ 2) (4 * Real.exp (-x) ^ 2) x := by
    have hp := (hexp.fun_pow 2).const_mul (-2 : ℝ)
    refine hp.congr_deriv ?_
    norm_num
    ring
  have hden : HasDerivAt (fun y : ℝ ↦ (1 + Real.exp (-y)) ^ 3)
      (-3 * (1 + Real.exp (-x)) ^ 2 * Real.exp (-x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using hexp.const_add 1
    refine (h1.fun_pow 3).congr_deriv ?_
    norm_num
  have hdiv := hnum.fun_div hden (by positivity : (1 + Real.exp (-x)) ^ 3 ≠ 0)
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_deriv ?_
  have hpos : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp
  ring

/-- The derivative of the scalar two-layer neural network loss is globally `(4 / 25)`-Lipschitz
on `ℝ`. -/
theorem abs_twoLayerNNLossScalarDeriv_sub_le (t s : ℝ) :
    |twoLayerNNLossScalarDeriv t - twoLayerNNLossScalarDeriv s| ≤ 4 / 25 * |t - s| := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt twoLayerNNLossScalarDeriv
      (2 * Real.exp (-x) ^ 2 * (2 - Real.exp (-x)) / (1 + Real.exp (-x)) ^ 4) univ x :=
    fun x _ ↦ (hasDerivAt_twoLayerNNLossScalarDeriv x).hasDerivWithinAt
  have hbound : ∀ x ∈ (univ : Set ℝ),
      ‖2 * Real.exp (-x) ^ 2 * (2 - Real.exp (-x)) / (1 + Real.exp (-x)) ^ 4‖ ≤ 4 / 25 := by
    intro x _
    rw [Real.norm_eq_abs]
    set E := Real.exp (-x)
    have hE : 0 < E := Real.exp_pos (-x)
    have hden : 0 < (1 + E) ^ 4 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    refine abs_le.2 ⟨?_, ?_⟩
    · have hquad : 0 ≤ E ^ 2 * (4 * E - 17) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith [hE.le, hquad]
    · have hcub : 0 ≤ E * (3 * E - 2) ^ 2 := mul_nonneg hE.le (sq_nonneg _)
      have hsq : 0 ≤ (9 * E - 5) ^ 2 := sq_nonneg _
      have hp4 : 0 ≤ (E ^ 2) ^ 2 := sq_nonneg _
      nlinarith [hcub, hsq, hp4]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (mem_univ s) (mem_univ t)
  simpa only [Real.norm_eq_abs] using hmvt

private lemma abs_deriv_le_of_lipschitz {f : ℝ → ℝ} {L d t₀ : ℝ}
    (hlip : ∀ t s : ℝ, |f t - f s| ≤ L * |t - s|) (hd : HasDerivAt f d t₀) : |d| ≤ L := by
  have hslope : Tendsto (fun k : ℝ ↦ (f (t₀ + k) - f t₀) / k) (𝓝[>] 0) (𝓝 d) :=
    hd.tendsto_slope_zero_right.congr' (Eventually.of_forall fun k ↦ by
      simp [smul_eq_mul, div_eq_inv_mul])
  have habs : Tendsto (fun k : ℝ ↦ |f (t₀ + k) - f t₀| / k) (𝓝[>] 0) (𝓝 |d|) := by
    have h1 := hslope.abs
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [abs_div, abs_of_pos (mem_Ioi.1 hk)]
  have hle : ∀ᶠ k in (𝓝[>] (0 : ℝ)), |f (t₀ + k) - f t₀| / k ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk_pos : 0 < k := mem_Ioi.1 hk
    have hk_lip := hlip (t₀ + k) t₀
    rw [add_sub_cancel_left, abs_of_pos hk_pos] at hk_lip
    exact (div_le_iff₀ hk_pos).2 hk_lip
  exact le_of_tendsto habs hle

/-- Disproof of the printed scalar smoothness constant `L = 0.15405` (`3081 / 20000`) for
`\label{loss4}` (`SCG.tex` line 905): at `t₀ = -Real.log (5 / 8)`, the second derivative is
`4400 / 28561 > 3081 / 20000`, so `twoLayerNNLossScalarDeriv` is not `(3081 / 20000)`-Lipschitz. -/
theorem not_abs_twoLayerNNLossScalarDeriv_sub_le_paper :
    ¬ ∀ t s : ℝ, |twoLayerNNLossScalarDeriv t - twoLayerNNLossScalarDeriv s| ≤
      (3081 / 20000 : ℝ) * |t - s| := by
  intro h
  let t₀ : ℝ := -Real.log (5 / 8)
  have hexp : Real.exp (-t₀) = 5 / 8 := by
    dsimp only [t₀]
    rw [neg_neg, Real.exp_log (by norm_num)]
  have hd := hasDerivAt_twoLayerNNLossScalarDeriv t₀
  have hd_val : 2 * Real.exp (-t₀) ^ 2 * (2 - Real.exp (-t₀)) / (1 + Real.exp (-t₀)) ^ 4 =
      4400 / 28561 := by
    rw [hexp]; norm_num
  rw [hd_val] at hd
  have hbd := abs_deriv_le_of_lipschitz h hd
  norm_num at hbd

section Vector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nonconvex two-layer neural network loss `w ↦ twoLayerNNLossScalar (b * ⟪a, w⟫_ℝ)` on a real
inner product space `H`. -/
def twoLayerNNLoss (a : H) (b : ℝ) (w : H) : ℝ :=
  twoLayerNNLossScalar (b * ⟪a, w⟫_ℝ)

/-- Defining formula for `twoLayerNNLoss`. -/
theorem twoLayerNNLoss_def (a : H) (b : ℝ) (w : H) :
    twoLayerNNLoss a b w = twoLayerNNLossScalar (b * ⟪a, w⟫_ℝ) := rfl

/-- Gradient of the two-layer neural network loss with respect to `w`. -/
def twoLayerNNLossGrad (a : H) (b : ℝ) (w : H) : H :=
  (b * twoLayerNNLossScalarDeriv (b * ⟪a, w⟫_ℝ)) • a

/-- Defining formula for `twoLayerNNLossGrad`. -/
theorem twoLayerNNLossGrad_def (a : H) (b : ℝ) (w : H) :
    twoLayerNNLossGrad a b w = (b * twoLayerNNLossScalarDeriv (b * ⟪a, w⟫_ℝ)) • a := rfl

/-- The two-layer neural network loss is `(4 / 25 * b ^ 2 * ‖a‖ ^ 2)`-smooth on any real inner
product space `H`. -/
theorem hasLipschitzGrad_twoLayerNNLoss (a : H) (b : ℝ) :
    TauCeti.HasLipschitzGrad (4 / 25 * b ^ 2 * ‖a‖ ^ 2)
      (twoLayerNNLoss a b) (twoLayerNNLossGrad a b) :=
  hasLipschitzGrad_comp_inner (by norm_num) hasDerivAt_twoLayerNNLossScalar
    abs_twoLayerNNLossScalarDeriv_sub_le a b

/-- Disproof of the printed smoothness claim `L = 0.15405 * b ^ 2 * ‖a‖ ^ 2` for `\label{loss4}`
(`SCG.tex` line 905) whenever `a ≠ 0` and `b ≠ 0` in any real inner product space `H`. -/
theorem not_hasLipschitzGrad_twoLayerNNLoss_paper {a : H} {b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ TauCeti.HasLipschitzGrad ((3081 / 20000 : ℝ) * b ^ 2 * ‖a‖ ^ 2)
      (twoLayerNNLoss a b) (twoLayerNNLossGrad a b) := by
  intro h
  apply not_abs_twoLayerNNLossScalarDeriv_sub_le_paper
  intro t s
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hba_ne : b * ‖a‖ ^ 2 ≠ 0 := mul_ne_zero hb (pow_ne_zero 2 ha_pos.ne')
  let x : H := (t / (b * ‖a‖ ^ 2)) • a
  let y : H := (s / (b * ‖a‖ ^ 2)) • a
  have hbx : b * ⟪a, x⟫_ℝ = t := by
    dsimp only [x]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hba_ne]
  have hby : b * ⟪a, y⟫_ℝ = s := by
    dsimp only [y]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hba_ne]
  have hlip := h.lipschitz x y
  rw [twoLayerNNLossGrad_def, twoLayerNNLossGrad_def, hbx, hby, ← sub_smul, norm_smul,
    Real.norm_eq_abs, ← mul_sub, abs_mul] at hlip
  have hxy : ‖x - y‖ = |t - s| / (|b| * ‖a‖) := by
    dsimp only [x, y]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_div, abs_div, abs_mul,
      abs_sq]
    field_simp [abs_pos.2 hb, ha_pos.ne']
  rw [hxy] at hlip
  have hfac : (3081 / 20000 : ℝ) * b ^ 2 * ‖a‖ ^ 2 * (|t - s| / (|b| * ‖a‖)) =
      (|b| * ‖a‖) * ((3081 / 20000 : ℝ) * |t - s|) := by
    have hb_sq : b ^ 2 = |b| * |b| := by rw [← sq_abs b, sq]
    rw [hb_sq, sq]
    field_simp [abs_pos.2 hb, ha_pos.ne']
  have hmul_lhs : (|b| * ‖a‖) * |twoLayerNNLossScalarDeriv t - twoLayerNNLossScalarDeriv s| =
      |b| * |twoLayerNNLossScalarDeriv t - twoLayerNNLossScalarDeriv s| * ‖a‖ := by ring
  rw [hfac, ← hmul_lhs] at hlip
  exact le_of_mul_le_mul_left hlip (mul_pos (abs_pos.2 hb) ha_pos)

/-- Disproof of the printed unit smoothness constant `L = 0.15405` (`3081 / 20000`) for
`\label{loss4}` (`SCG.tex` line 905) on `H = ℝ` with `a = 1` and `b = 1`. -/
theorem not_hasLipschitzGrad_twoLayerNNLoss_unit_paper :
    ¬ TauCeti.HasLipschitzGrad (3081 / 20000 : ℝ)
      (twoLayerNNLoss (1 : ℝ) 1) (twoLayerNNLossGrad (1 : ℝ) 1) := by
  simpa using not_hasLipschitzGrad_twoLayerNNLoss_paper (H := ℝ) one_ne_zero one_ne_zero

end Vector

end TwoLayerNNLoss

end Papers.arxiv_2310_13251

end

end
