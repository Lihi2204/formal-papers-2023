module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, Boumediène
   Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz, "On the boundary stabilization of
   the KdV-KdV system with time-dependent delay", arXiv:2305.15532 (arXiv:2305.15532v3),
   https://arxiv.org/abs/2305.15532, DOI: https://doi.org/10.1016/j.nonrwa2024.104122. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2305_15532.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Lyapunov Parameterization and Optimization of the Exponential Decay Rate

This module formalizes the explicit $(\mu_1, \mu_2)$ parameterization of the Lyapunov boundary
matrix $\Psi_{\mu_1, \mu_2}$, the optimization of the decay rate
$\lambda(\mu_1) = \min\{f(\mu_1), g(\mu_1)\}$, and the time-varying-delay benchmark from
Capistrano-Filho, Chentouf, Gonzalez Martinez, and Muñoz (`arXiv:2305.15532v3`) under standard Lean
axioms.

## Main declarations

* `mu1UpperBound`, `mu2Companion`, `det_psiMatrix_eq`, `psiMatrix_mu2Companion_zero_zero`,
  `det_psiMatrix_mu2Companion_pos`, `quadForm2_psiMatrix_mu2Companion_nonpos`,
  `exists_gap_psiMatrix_mu2Companion`: explicit $(\mu_1, \mu_2)$ parameterization, determinant
  formula, and negative (semi)definiteness of $\Psi_{\mu_1, \mu_2}$ without $|\alpha| < 1$.
* `spatialDecayBranch`, `delayDecayBranch`, `combinedDecayRate`,
  `mu2Companion_decay_eq_delayDecayBranch`: branches $f(\mu_1)$, $g(\mu_1)$, and $\lambda(\mu_1)$.
* `hasDerivAt_spatialDecayBranch`, `hasDerivAt_delayDecayBranch`,
  `strictMonoOn_spatialDecayBranch`, `strictAntiOn_delayDecayBranch`: derivatives and monotonicity.
* `existsUnique_eq_decayBranches`, `optimalMu1`, `optimalDecayRate`,
  `isMaxOn_combinedDecayRate_Ico`, `isMaxOn_combinedDecayRate_Icc`,
  `combinedDecayRate_lt_optimalDecayRate`: unique intersection and global maximization of $\lambda$.
* `five_pos_and_lt_sqrt_three_mul_pi`, `isFeedbackGain_fig1`, `isAdmissibleDelay_fig1`,
  `mu1UpperBound_fig1`, `optimalMu1_fig1_mem_Ioo`, `optimalDecayRate_fig1_pos`: benchmark checks.

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v3`):
  * Section 4.1(5) (lines 1138--1209): `mu1UpperBound`, `mu2Companion`, `det_psiMatrix_eq`,
    `quadForm2_psiMatrix_mu2Companion_nonpos`, `exists_gap_psiMatrix_mu2Companion`.
  * Section 3.2 (Proposition 3.1, Eq. (3.8), Claims 2--3, lines
    1038--1099): `spatialDecayBranch`, `delayDecayBranch`, `combinedDecayRate`,
    `strictMonoOn_spatialDecayBranch`, `strictAntiOn_delayDecayBranch`,
    `existsUnique_eq_decayBranches`, `optimalMu1`, `optimalDecayRate`,
    `isMaxOn_combinedDecayRate_Ico`, `isMaxOn_combinedDecayRate_Icc`.
  * Benchmark (Figure 1, line 1101): `five_pos_and_lt_sqrt_three_mul_pi`,
    `isFeedbackGain_fig1`, `isAdmissibleDelay_fig1`, `mu1UpperBound_fig1`,
    `optimalMu1_fig1_mem_Ioo`, `optimalDecayRate_fig1_pos`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2305_15532

/-! ### Section 1: Explicit `(μ₁, μ₂)` Parameterization of `Ψ_{μ₁, μ₂}` -/

/-- Upper endpoint `((2 α - |β|)(1 - d) - |β|) / (L (1 - d)(1 + α²))` for `μ₁`. -/
def mu1UpperBound (α β d L : ℝ) : ℝ :=
  ((2 * α - |β|) * (1 - d) - |β|) / (L * (1 - d) * (1 + α ^ 2))

/-- Definitional formula for `mu1UpperBound`. -/
theorem mu1UpperBound_def (α β d L : ℝ) :
    mu1UpperBound α β d L = ((2 * α - |β|) * (1 - d) - |β|) / (L * (1 - d) * (1 + α ^ 2)) := by rfl

/-- Companion Lyapunov multiplier parameter `μ₂` paired with `μ₁`. -/
def mu2Companion (α β d L μ₁ : ℝ) : ℝ :=
  ((2 * α - |β|) * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁) / (|β| * (1 - d))

/-- Definitional formula for `mu2Companion`. -/
theorem mu2Companion_def (α β d L μ₁ : ℝ) :
    mu2Companion α β d L μ₁ =
      ((2 * α - |β|) * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁) / (|β| * (1 - d)) := by rfl

/-- Reduction of the two upper bounds on `μ₁` to `mu1UpperBound`. -/
theorem min_eq_mu1UpperBound {α β d L : ℝ} (hL : 0 < L) (hgain : IsFeedbackGain α β d) :
    min ((2 * α - |β|) / (L * (1 + α ^ 2))) (mu1UpperBound α β d L) = mu1UpperBound α β d L := by
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hden1 : 0 < L * (1 + α ^ 2) := by positivity
  refine min_eq_right ?_
  rw [mu1UpperBound_def]
  have hrew : ((2 * α - |β|) * (1 - d) - |β|) / (L * (1 - d) * (1 + α ^ 2)) =
      (2 * α - |β| - |β| / (1 - d)) / (L * (1 + α ^ 2)) := by field_simp [hL.ne', h1d.ne']
  rw [hrew]
  exact div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg (abs_nonneg β) h1d.le)) hden1.le

/-- Reduction of the two candidate expressions for `μ₂` to `mu2Companion`. -/
theorem min_eq_mu2Companion {α β d L μ₁ : ℝ} (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    min (((2 * α - |β|) - L * (1 + α ^ 2) * μ₁) / |β|) (mu2Companion α β d L μ₁) =
      mu2Companion α β d L μ₁ := by
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hβp : 0 < |β| := abs_pos.mpr hβ
  refine min_eq_right ?_
  rw [mu2Companion_def]
  have hrew : ((2 * α - |β|) * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁) / (|β| * (1 - d)) =
      ((2 * α - |β|) - L * (1 + α ^ 2) * μ₁) / |β| - 1 / (1 - d) := by
    field_simp [h1d.ne', hβp.ne']; ring
  rw [hrew]
  linarith [div_pos zero_lt_one h1d]

/-- Strict positivity of `mu1UpperBound α β d L` under `0 < L` and `IsFeedbackGain α β d`. -/
theorem mu1UpperBound_pos {α β d L : ℝ} (hL : 0 < L) (hgain : IsFeedbackGain α β d) :
    0 < mu1UpperBound α β d L := by
  rw [mu1UpperBound_def]
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  exact div_pos (sub_pos.mpr hgain.gain_gt) (by positivity)

/-- Weak upper bound `mu1UpperBound α β d L * L ≤ 1` for all `β : ℝ` under `0 < L` and
`IsFeedbackGain α β d`. -/
theorem mu1UpperBound_mul_L_le_one {α β d L : ℝ} (hL : 0 < L) (hgain : IsFeedbackGain α β d) :
    mu1UpperBound α β d L * L ≤ 1 := by
  rw [mu1UpperBound_def]
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hden : 0 < (1 - d) * (1 + α ^ 2) := by positivity
  have hsimp : ((2 * α - |β|) * (1 - d) - |β|) / (L * (1 - d) * (1 + α ^ 2)) * L =
      ((2 * α - |β|) * (1 - d) - |β|) / ((1 - d) * (1 + α ^ 2)) := by field_simp [hL.ne', h1d.ne']
  rw [hsimp, div_le_one hden]
  have hid : (1 - d) * (1 + α ^ 2) - ((2 * α - |β|) * (1 - d) - |β|) =
      (1 - d) * (1 - α) ^ 2 + |β| * (2 - d) := by ring
  nlinarith [sq_nonneg (1 - α), h1d, hid, mul_nonneg (abs_nonneg β) (show 0 ≤ 2 - d by linarith)]

/-- Every `μ₁ < mu1UpperBound α β d L` satisfies `μ₁ * L < 1` under `0 < L` and
`IsFeedbackGain α β d` (including when `β = 0`). -/
theorem mul_L_lt_one_of_lt_mu1UpperBound {α β d L μ₁ : ℝ} (hL : 0 < L)
    (hgain : IsFeedbackGain α β d) (hμ₁ : μ₁ < mu1UpperBound α β d L) :
    μ₁ * L < 1 :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_right hμ₁ hL) (mu1UpperBound_mul_L_le_one hL hgain)

/-- Strict bound `mu1UpperBound α β d L * L < 1` whenever `0 < L`, `IsFeedbackGain α β d`, and
`β ≠ 0`. -/
theorem mu1UpperBound_mul_L_lt_one {α β d L : ℝ} (hL : 0 < L) (hgain : IsFeedbackGain α β d)
    (hβ : β ≠ 0) :
    mu1UpperBound α β d L * L < 1 := by
  rw [mu1UpperBound_def]
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hden : 0 < (1 - d) * (1 + α ^ 2) := by positivity
  have hsimp : ((2 * α - |β|) * (1 - d) - |β|) / (L * (1 - d) * (1 + α ^ 2)) * L =
      ((2 * α - |β|) * (1 - d) - |β|) / ((1 - d) * (1 + α ^ 2)) := by field_simp [hL.ne', h1d.ne']
  rw [hsimp, div_lt_one hden]
  have hid : (1 - d) * (1 + α ^ 2) - ((2 * α - |β|) * (1 - d) - |β|) =
      (1 - d) * (1 - α) ^ 2 + |β| * (2 - d) := by ring
  have h2d : 0 < |β| * (2 - d) := mul_pos (abs_pos.mpr hβ) (by linarith [hgain.d_lt_one])
  nlinarith [sq_nonneg (1 - α), h1d, hid, h2d]

private lemma psiMatrix_entries (α β d L μ₁ μ₂ : ℝ) :
    psiMatrix α β d L μ₁ μ₂ 0 0 = -2 * α + |β| + L * μ₁ * (α ^ 2 + 1) + |β| * μ₂ ∧
    psiMatrix α β d L μ₁ μ₂ 1 1 = |β| * (d - 1) + L * μ₁ * β ^ 2 ∧
    psiMatrix α β d L μ₁ μ₂ 0 1 = β * (1 - L * μ₁ * α) ∧
    psiMatrix α β d L μ₁ μ₂ 1 0 = β * (1 - L * μ₁ * α) := by
  set Q := psiMatrix α β d L μ₁ μ₂
  have hsym : Q 0 1 = Q 1 0 := by
    have ht := congr_arg (fun M ↦ M 1 0) (psiMatrix_transpose α β d L μ₁ μ₂)
    simpa [Matrix.transpose_apply] using ht
  have h10 := quadForm2_psiMatrix α β d L μ₁ μ₂ 1 0
  have h01 := quadForm2_psiMatrix α β d L μ₁ μ₂ 0 1
  have h11 := quadForm2_psiMatrix α β d L μ₁ μ₂ 1 1
  rw [quadForm2_apply, quadForm2_phiMatrix] at h10 h01 h11
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> linarith [hsym]

/-- Exact determinant expansion of the Lyapunov boundary matrix `psiMatrix α β d L μ₁ μ₂`. -/
theorem det_psiMatrix_eq (α β d L μ₁ μ₂ : ℝ) :
    (psiMatrix α β d L μ₁ μ₂).det =
      |β| * ((L * μ₁) ^ 2 * |β| + L * μ₁ * (1 + μ₂) * |β| ^ 2 -
        L * μ₁ * (α ^ 2 + 1) * (1 - d) + (2 * α - |β|) * (1 - d) -
        |β| * μ₂ * (1 - d) - |β|) := by
  obtain ⟨h00, h11, h01, h10⟩ := psiMatrix_entries α β d L μ₁ μ₂
  rw [Matrix.det_fin_two, h00, h11, h01, h10]
  have hsq : β ^ 2 = |β| ^ 2 := (sq_abs β).symm
  have hmul : β * β = |β| ^ 2 := by nlinarith [hsq]
  calc
    (-2 * α + |β| + L * μ₁ * (α ^ 2 + 1) + |β| * μ₂) * (|β| * (d - 1) + L * μ₁ * β ^ 2) -
        β * (1 - L * μ₁ * α) * (β * (1 - L * μ₁ * α))
      = (-2 * α + |β| + L * μ₁ * (α ^ 2 + 1) + |β| * μ₂) * (|β| * (d - 1) + L * μ₁ * |β| ^ 2) -
          (1 - L * μ₁ * α) ^ 2 * (β * β) := by rw [hsq]; ring
    _ = (-2 * α + |β| + L * μ₁ * (α ^ 2 + 1) + |β| * μ₂) * (|β| * (d - 1) + L * μ₁ * |β| ^ 2) -
          (1 - L * μ₁ * α) ^ 2 * |β| ^ 2 := by rw [hmul]
    _ = |β| * ((L * μ₁) ^ 2 * |β| + L * μ₁ * (1 + μ₂) * |β| ^ 2 -
          L * μ₁ * (α ^ 2 + 1) * (1 - d) + (2 * α - |β|) * (1 - d) -
          |β| * μ₂ * (1 - d) - |β|) := by ring

/-- Nonnegativity of `mu2Companion α β d L μ₁` for `μ₁ ≤ mu1UpperBound α β d L`. -/
theorem mu2Companion_nonneg {α β d L μ₁ : ℝ} (hL : 0 < L) (hgain : IsFeedbackGain α β d)
    (hβ : β ≠ 0) (hμ₁ : μ₁ ≤ mu1UpperBound α β d L) :
    0 ≤ mu2Companion α β d L μ₁ := by
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hdenL : 0 < L * (1 - d) * (1 + α ^ 2) := by positivity
  rw [mu1UpperBound_def, le_div_iff₀ hdenL] at hμ₁
  rw [mu2Companion_def]
  exact div_nonneg (by linarith) (mul_pos (abs_pos.mpr hβ) h1d).le

/-- Strict positivity of `mu2Companion α β d L μ₁` for `μ₁ < mu1UpperBound α β d L`. -/
theorem mu2Companion_pos {α β d L μ₁ : ℝ} (hL : 0 < L) (hgain : IsFeedbackGain α β d)
    (hβ : β ≠ 0) (hμ₁ : μ₁ < mu1UpperBound α β d L) :
    0 < mu2Companion α β d L μ₁ := by
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hdenL : 0 < L * (1 - d) * (1 + α ^ 2) := by positivity
  rw [mu1UpperBound_def, lt_div_iff₀ hdenL] at hμ₁
  rw [mu2Companion_def]
  exact div_pos (by linarith) (mul_pos (abs_pos.mpr hβ) h1d)

/-- Vanishing of `mu2Companion` at the right endpoint `mu1UpperBound`. -/
theorem mu2Companion_mu1UpperBound {α β d L : ℝ} (hL : 0 < L) (hgain : IsFeedbackGain α β d)
    (hβ : β ≠ 0) :
    mu2Companion α β d L (mu1UpperBound α β d L) = 0 := by
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hdenL : L * (1 - d) * (1 + α ^ 2) ≠ 0 := by positivity
  have hβp : |β| ≠ 0 := abs_ne_zero.mpr hβ
  rw [mu2Companion_def, mu1UpperBound_def]
  field_simp [hdenL, hβp, h1d.ne']
  ring

/-- Exact top-left entry `-|β| / (1 - d)` of `psiMatrix` along `μ₂ = mu2Companion α β d L μ₁`,
holding without any `|α| < 1` restriction. -/
theorem psiMatrix_mu2Companion_zero_zero {α β d L μ₁ : ℝ} (hgain : IsFeedbackGain α β d)
    (hβ : β ≠ 0) :
    psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁) 0 0 = -|β| / (1 - d) := by
  have h1d : 1 - d ≠ 0 := (sub_pos.mpr hgain.d_lt_one).ne'
  have hβp : |β| ≠ 0 := (abs_pos.mpr hβ).ne'
  rw [(psiMatrix_entries α β d L μ₁ (mu2Companion α β d L μ₁)).1, mu2Companion_def]
  field_simp [h1d, hβp]; ring

/-- Strict negativity of the `(0, 0)` entry of `psiMatrix` along `μ₂ = mu2Companion α β d L μ₁`. -/
theorem psiMatrix_mu2Companion_zero_zero_neg {α β d L μ₁ : ℝ} (hgain : IsFeedbackGain α β d)
    (hβ : β ≠ 0) :
    psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁) 0 0 < 0 := by
  rw [psiMatrix_mu2Companion_zero_zero hgain hβ, neg_div]
  exact neg_lt_zero.mpr (div_pos (abs_pos.mpr hβ) (sub_pos.mpr hgain.d_lt_one))

/-- Simplified positive-factor form of `det (psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁))`. -/
theorem det_psiMatrix_mu2Companion_eq {α β d L μ₁ : ℝ} (hgain : IsFeedbackGain α β d)
    (hβ : β ≠ 0) :
    (psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁)).det =
      β ^ 2 * L * μ₁ * (L * μ₁ + (1 + mu2Companion α β d L μ₁) * |β|) := by
  have h1d : 1 - d ≠ 0 := (sub_pos.mpr hgain.d_lt_one).ne'
  have hβp : |β| ≠ 0 := (abs_pos.mpr hβ).ne'
  have hcancel : |β| * mu2Companion α β d L μ₁ * (1 - d) =
      (2 * α - |β|) * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁ := by
    rw [mu2Companion_def]; field_simp [h1d, hβp]
  rw [det_psiMatrix_eq, hcancel, ← sq_abs β]; ring

/-- Strict positivity of `det (psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁))` for every
`μ₁ ∈ (0, mu1UpperBound α β d L)`. -/
theorem det_psiMatrix_mu2Companion_pos {α β d L μ₁ : ℝ} (hL : 0 < L)
    (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0)
    (hμ₁ : μ₁ ∈ Ioo 0 (mu1UpperBound α β d L)) :
    0 < (psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁)).det := by
  rw [det_psiMatrix_mu2Companion_eq hgain hβ]
  have hμ₂ := mu2Companion_pos hL hgain hβ hμ₁.2
  have hβp : 0 < |β| := abs_pos.mpr hβ
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hμ₁_pos : 0 < μ₁ := hμ₁.1
  positivity

private lemma quadForm2_nonpos_of_symm_neg_det_nonneg {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : Q 0 1 = Q 1 0) (h00 : Q 0 0 < 0) (hdet : 0 ≤ Q.det) (a b : ℝ) :
    quadForm2 Q a b ≤ 0 := by
  rw [quadForm2_apply]
  rw [Matrix.det_fin_two, ← hsym] at hdet
  have hid : (-Q 0 0) * (Q 0 0 * a ^ 2 + (Q 0 1 + Q 1 0) * a * b + Q 1 1 * b ^ 2) =
      -(Q 0 0 * a + Q 0 1 * b) ^ 2 - (Q 0 0 * Q 1 1 - Q 0 1 * Q 0 1) * b ^ 2 := by
    rw [← hsym]; ring
  refine nonpos_of_mul_nonpos_right ?_ (neg_pos.mpr h00)
  rw [hid]; nlinarith [sq_nonneg (Q 0 0 * a + Q 0 1 * b), sq_nonneg b]

private lemma exists_gap_of_symm_neg_det_pos {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : Q 0 1 = Q 1 0) (h00 : Q 0 0 < 0) (hdet : 0 < Q.det) :
    ∃ c > 0, ∀ a b : ℝ, quadForm2 Q a b ≤ -c * (a ^ 2 + b ^ 2) := by
  rw [Matrix.det_fin_two, ← hsym] at hdet
  set A : ℝ := -Q 0 0; set B : ℝ := -Q 1 1; set p : ℝ := Q 0 1
  have hA : 0 < A := neg_pos.mpr h00
  have hABp : 0 < A * B - p ^ 2 := by dsimp [A, B, p]; nlinarith [hdet]
  have hB : 0 < B := by nlinarith [sq_nonneg p, hA, hABp]
  have hAB : 0 < A + B := add_pos hA hB
  set c : ℝ := (A * B - p ^ 2) / (A + B)
  have hcB : 0 < B - c := by
    dsimp [c]; rw [sub_pos, div_lt_iff₀ hAB]; nlinarith [sq_nonneg p, sq_pos_of_pos hB]
  have hcmul : c * (A + B) = A * B - p ^ 2 := div_mul_cancel₀ _ hAB.ne'
  refine ⟨c, div_pos hABp hAB, fun a b ↦ ?_⟩
  rw [quadForm2_apply, ← hsym]
  have hrew : Q 0 0 * a ^ 2 + (Q 0 1 + Q 0 1) * a * b + Q 1 1 * b ^ 2 =
      -A * a ^ 2 + 2 * p * a * b - B * b ^ 2 := by dsimp [A, B, p]; ring
  rw [hrew]
  have hid : (B - c) * ((-A * a ^ 2 + 2 * p * a * b - B * b ^ 2) + c * (a ^ 2 + b ^ 2)) =
      -((B - c) * b - p * a) ^ 2 - c ^ 2 * a ^ 2 := by nlinarith [hcmul]
  have hle : (-A * a ^ 2 + 2 * p * a * b - B * b ^ 2) + c * (a ^ 2 + b ^ 2) ≤ 0 := by
    refine nonpos_of_mul_nonpos_right ?_ hcB
    rw [hid]; nlinarith [sq_nonneg ((B - c) * b - p * a), sq_nonneg (c * a)]
  linarith

/-- Negative semidefiniteness of `psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁)` across the
closed interval `μ₁ ∈ [0, mu1UpperBound α β d L]`. -/
theorem quadForm2_psiMatrix_mu2Companion_nonpos {α β d L μ₁ : ℝ} (hL : 0 < L)
    (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0)
    (hμ₁ : μ₁ ∈ Icc 0 (mu1UpperBound α β d L)) (a b : ℝ) :
    quadForm2 (psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁)) a b ≤ 0 := by
  obtain ⟨_, _, h01, h10⟩ := psiMatrix_entries α β d L μ₁ (mu2Companion α β d L μ₁)
  have hdet : 0 ≤ (psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁)).det := by
    rw [det_psiMatrix_mu2Companion_eq hgain hβ]
    have hμ₂ := mu2Companion_nonneg hL hgain hβ hμ₁.2
    have hμ₁_nn := hμ₁.1
    positivity
  exact quadForm2_nonpos_of_symm_neg_det_nonneg (h01.trans h10.symm)
    (psiMatrix_mu2Companion_zero_zero_neg hgain hβ) hdet a b

/-- Strict negative definiteness (uniform quadratic coercivity gap) of
`psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁)` on `μ₁ ∈ (0, mu1UpperBound α β d L)`. -/
theorem exists_gap_psiMatrix_mu2Companion {α β d L μ₁ : ℝ} (hL : 0 < L)
    (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0)
    (hμ₁ : μ₁ ∈ Ioo 0 (mu1UpperBound α β d L)) :
    ∃ c > 0, ∀ a b : ℝ,
      quadForm2 (psiMatrix α β d L μ₁ (mu2Companion α β d L μ₁)) a b ≤ -c * (a ^ 2 + b ^ 2) := by
  obtain ⟨_, _, h01, h10⟩ := psiMatrix_entries α β d L μ₁ (mu2Companion α β d L μ₁)
  exact exists_gap_of_symm_neg_det_pos (h01.trans h10.symm)
    (psiMatrix_mu2Companion_zero_zero_neg hgain hβ)
    (det_psiMatrix_mu2Companion_pos hL hgain hβ hμ₁)

/-! ### Section 2: Decay Rate Functions `f(μ₁)`, `g(μ₁)`, and `λ(μ₁)` -/

/-- Spatial Poincaré dissipation decay-rate branch
`f(μ₁) = μ₁ (3 π² - L²) / (L² (1 + μ₁ L))`. -/
def spatialDecayBranch (L μ₁ : ℝ) : ℝ :=
  μ₁ * (3 * Real.pi ^ 2 - L ^ 2) / (L ^ 2 * (1 + μ₁ * L))

/-- Definitional formula for `spatialDecayBranch`. -/
theorem spatialDecayBranch_def (L μ₁ : ℝ) :
    spatialDecayBranch L μ₁ = μ₁ * (3 * Real.pi ^ 2 - L ^ 2) / (L ^ 2 * (1 + μ₁ * L)) := by rfl

/-- Delay transport dissipation decay-rate branch `g(μ₁)`. -/
def delayDecayBranch (α β d M L μ₁ : ℝ) : ℝ :=
  (((2 * α - |β|) * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁) /
    (M * (2 * α * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁))) * (1 - d)

/-- Definitional formula for `delayDecayBranch`. -/
theorem delayDecayBranch_def (α β d M L μ₁ : ℝ) :
    delayDecayBranch α β d M L μ₁ =
      (((2 * α - |β|) * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁) /
        (M * (2 * α * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁))) * (1 - d) := by rfl

/-- Combined Lyapunov exponential decay rate `λ(μ₁) = min (f(μ₁), g(μ₁))`. -/
def combinedDecayRate (α β d M L μ₁ : ℝ) : ℝ :=
  min (spatialDecayBranch L μ₁) (delayDecayBranch α β d M L μ₁)

/-- Definitional formula for `combinedDecayRate`. -/
theorem combinedDecayRate_def (α β d M L μ₁ : ℝ) :
    combinedDecayRate α β d M L μ₁ =
      min (spatialDecayBranch L μ₁) (delayDecayBranch α β d M L μ₁) := by rfl

private lemma delayDecayDenom_pos {α β d L μ₁ : ℝ} (hL : 0 < L) (hd : d < 1) (hβ : β ≠ 0)
    (hμ₁ : μ₁ ≤ mu1UpperBound α β d L) :
    0 < 2 * α * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁ := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd
  have hdenL : 0 < L * (1 - d) * (1 + α ^ 2) := by positivity
  rw [mu1UpperBound_def, le_div_iff₀ hdenL] at hμ₁
  nlinarith [mul_pos (abs_pos.mpr hβ) h1d]

/-- Algebraic identity expressing `μ₂ (1 - d) / (M (1 + μ₂))` at `μ₂ = mu2Companion α β d L μ₁` as
`delayDecayBranch α β d M L μ₁`. -/
theorem mu2Companion_decay_eq_delayDecayBranch {α β d M L μ₁ : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0)
    (hμ₁ : μ₁ ≤ mu1UpperBound α β d L) :
    mu2Companion α β d L μ₁ * (1 - d) / (M * (1 + mu2Companion α β d L μ₁)) =
      delayDecayBranch α β d M L μ₁ := by
  have h1d : 1 - d ≠ 0 := (sub_pos.mpr hgain.d_lt_one).ne'
  have hβp : |β| ≠ 0 := (abs_pos.mpr hβ).ne'
  have hD : 2 * α * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁ ≠ 0 :=
    (delayDecayDenom_pos hL hgain.d_lt_one hβ hμ₁).ne'
  rw [delayDecayBranch_def]
  have h1 : 1 + mu2Companion α β d L μ₁ =
      (2 * α * (1 - d) - |β| - L * (1 - d) * (1 + α ^ 2) * μ₁) / (|β| * (1 - d)) := by
    rw [mu2Companion_def]; field_simp [h1d, hβp]; ring
  rw [h1, mu2Companion_def]
  field_simp [h1d, hβp, hM.ne', hD]

/-! ### Section 3: Monotonicity, Unique Equilibrium, and Decay-Rate Optimization -/

private lemma three_mul_pi_sq_sub_sq_pos {L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) : 0 < 3 * Real.pi ^ 2 - L ^ 2 := by
  have hsq : L ^ 2 < (Real.sqrt 3 * Real.pi) ^ 2 := pow_lt_pow_left₀ hL_ub hL.le (by decide)
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith

/-- Exact derivative `f'(μ₁) = (3 π² - L²) / (L² (1 + μ₁ L)²)` of `spatialDecayBranch L` wherever
`0 < L` and `0 < 1 + μ₁ * L`. -/
theorem hasDerivAt_spatialDecayBranch {L μ₁ : ℝ} (hL : 0 < L) (hden : 0 < 1 + μ₁ * L) :
    HasDerivAt (spatialDecayBranch L)
      ((3 * Real.pi ^ 2 - L ^ 2) / (L ^ 2 * (1 + μ₁ * L) ^ 2)) μ₁ := by
  have hu : HasDerivAt (fun x ↦ x * (3 * Real.pi ^ 2 - L ^ 2))
      (1 * (3 * Real.pi ^ 2 - L ^ 2)) μ₁ := (hasDerivAt_id μ₁).mul_const _
  have hv : HasDerivAt (fun x ↦ L ^ 2 * (1 + x * L)) (L ^ 2 * (0 + 1 * L)) μ₁ :=
    ((hasDerivAt_const μ₁ (1 : ℝ)).add ((hasDerivAt_id μ₁).mul_const L)).const_mul (L ^ 2)
  have hq := hu.div hv (by positivity : L ^ 2 * (1 + μ₁ * L) ≠ 0)
  change HasDerivAt (fun x ↦ x * (3 * Real.pi ^ 2 - L ^ 2) / (L ^ 2 * (1 + x * L))) _ μ₁
  convert hq using 1; field_simp [hL.ne', hden.ne']; ring

/-- Positivity of `deriv (spatialDecayBranch L) μ₁` for `0 < L < √3 π` and `0 ≤ μ₁`. -/
theorem deriv_spatialDecayBranch_pos {L μ₁ : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) (hμ₁ : 0 ≤ μ₁) :
    0 < deriv (spatialDecayBranch L) μ₁ := by
  rw [(hasDerivAt_spatialDecayBranch hL (by nlinarith)).deriv]
  have hnum := three_mul_pi_sq_sub_sq_pos hL hL_ub
  positivity

/-- Exact derivative formula for `delayDecayBranch α β d M L` on `[0, mu1UpperBound α β d L]`. -/
theorem hasDerivAt_delayDecayBranch {α β d M L μ₁ : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) (hμ₁ : μ₁ ∈ Icc 0 (mu1UpperBound α β d L)) :
    HasDerivAt (delayDecayBranch α β d M L)
      (-(|β| * (1 - d) ^ 2 / (M * L * (1 - d) * (1 + α ^ 2))) *
        (1 / ((2 * α * (1 - d) - |β|) / (L * (1 - d) * (1 + α ^ 2)) - μ₁) ^ 2)) μ₁ := by
  set A : ℝ := L * (1 - d) * (1 + α ^ 2); set P : ℝ := 2 * α * (1 - d) - |β|
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < P - A * μ₁ := delayDecayDenom_pos hL hgain.d_lt_one hβ hμ₁.2
  have hu : HasDerivAt (fun x ↦ (2 * α - |β|) * (1 - d) - |β| - A * x) (0 - A * 1) μ₁ :=
    (hasDerivAt_const μ₁ _).sub ((hasDerivAt_id μ₁).const_mul A)
  have hv : HasDerivAt (fun x ↦ M * (P - A * x)) (M * (0 - A * 1)) μ₁ :=
    ((hasDerivAt_const μ₁ P).sub ((hasDerivAt_id μ₁).const_mul A)).const_mul M
  have hq := (hu.div hv (mul_pos hM hD).ne').mul_const (1 - d)
  change HasDerivAt
    (fun x ↦ (((2 * α - |β|) * (1 - d) - |β| - A * x) / (M * (P - A * x))) * (1 - d)) _ μ₁
  convert hq using 1
  have hPA : P / A - μ₁ = (P - A * μ₁) / A := by field_simp [hA.ne']
  rw [hPA]; dsimp [P]; field_simp [hM.ne', hA.ne', hD.ne']; dsimp [A]; ring

/-- Strict negativity of the derivative of `delayDecayBranch α β d M L` on
`[0, mu1UpperBound α β d L]`. -/
theorem deriv_delayDecayBranch_neg {α β d M L μ₁ : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) (hμ₁ : μ₁ ∈ Icc 0 (mu1UpperBound α β d L)) :
    deriv (delayDecayBranch α β d M L) μ₁ < 0 := by
  rw [(hasDerivAt_delayDecayBranch hL hM hgain hβ hμ₁).deriv]
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hβp : 0 < |β| := abs_pos.mpr hβ
  have hA : 0 < L * (1 - d) * (1 + α ^ 2) := by positivity
  have hD := delayDecayDenom_pos hL hgain.d_lt_one hβ hμ₁.2
  have hPA : 0 < (2 * α * (1 - d) - |β|) / (L * (1 - d) * (1 + α ^ 2)) - μ₁ := by
    rw [lt_sub_iff_add_lt, zero_add, lt_div_iff₀ hA]; linarith
  have hpos : 0 < (|β| * (1 - d) ^ 2 / (M * L * (1 - d) * (1 + α ^ 2))) *
      (1 / ((2 * α * (1 - d) - |β|) / (L * (1 - d) * (1 + α ^ 2)) - μ₁) ^ 2) := by positivity
  linarith

/-- Continuity of `spatialDecayBranch L` on `[0, mu1UpperBound α β d L]` when `0 < L`. -/
theorem continuousOn_spatialDecayBranch {α β d L : ℝ} (hL : 0 < L) :
    ContinuousOn (spatialDecayBranch L) (Icc 0 (mu1UpperBound α β d L)) := fun x hx ↦
  (hasDerivAt_spatialDecayBranch (μ₁ := x) hL (by nlinarith [hx.1])).continuousAt.continuousWithinAt

/-- Continuity of `delayDecayBranch α β d M L` on `[0, mu1UpperBound α β d L]`. -/
theorem continuousOn_delayDecayBranch {α β d M L : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    ContinuousOn (delayDecayBranch α β d M L) (Icc 0 (mu1UpperBound α β d L)) := fun x hx ↦
  (hasDerivAt_delayDecayBranch (μ₁ := x) hL hM hgain hβ hx).continuousAt.continuousWithinAt

/-- Strict monotonicity of `spatialDecayBranch L` on `[0, mu1UpperBound α β d L]`. -/
theorem strictMonoOn_spatialDecayBranch {α β d L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) :
    StrictMonoOn (spatialDecayBranch L) (Icc 0 (mu1UpperBound α β d L)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_spatialDecayBranch hL) fun _ hx ↦
    deriv_spatialDecayBranch_pos hL hL_ub (interior_subset hx).1

/-- Strict monotonicity of `spatialDecayBranch L` on `[0, mu1UpperBound α β d L)`. -/
theorem strictMonoOn_spatialDecayBranch_Ico {α β d L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) :
    StrictMonoOn (spatialDecayBranch L) (Ico 0 (mu1UpperBound α β d L)) :=
  (strictMonoOn_spatialDecayBranch hL hL_ub).mono Ico_subset_Icc_self

/-- Strict antotonicity of `delayDecayBranch α β d M L` on `[0, mu1UpperBound α β d L]`. -/
theorem strictAntiOn_delayDecayBranch {α β d M L : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    StrictAntiOn (delayDecayBranch α β d M L) (Icc 0 (mu1UpperBound α β d L)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_delayDecayBranch hL hM hgain hβ)
    fun _ hx ↦ deriv_delayDecayBranch_neg hL hM hgain hβ (interior_subset hx)

/-- Strict antotonicity of `delayDecayBranch α β d M L` on `[0, mu1UpperBound α β d L)`. -/
theorem strictAntiOn_delayDecayBranch_Ico {α β d M L : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    StrictAntiOn (delayDecayBranch α β d M L) (Ico 0 (mu1UpperBound α β d L)) :=
  (strictAntiOn_delayDecayBranch hL hM hgain hβ).mono Ico_subset_Icc_self

/-- Vanishing of `spatialDecayBranch L` at `μ₁ = 0`. -/
@[simp]
theorem spatialDecayBranch_zero (L : ℝ) : spatialDecayBranch L 0 = 0 := by
  simp [spatialDecayBranch]

/-- Strict positivity of `spatialDecayBranch L (mu1UpperBound α β d L)`. -/
theorem spatialDecayBranch_mu1UpperBound_pos {α β d L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) (hgain : IsFeedbackGain α β d) :
    0 < spatialDecayBranch L (mu1UpperBound α β d L) := by
  rw [spatialDecayBranch_def]
  have hμ := mu1UpperBound_pos hL hgain
  have hnum := three_mul_pi_sq_sub_sq_pos hL hL_ub
  positivity

/-- Strict positivity of `delayDecayBranch α β d M L 0`. -/
theorem delayDecayBranch_zero_pos {α β d M : ℝ} (hM : 0 < M) (hgain : IsFeedbackGain α β d)
    (L : ℝ) : 0 < delayDecayBranch α β d M L 0 := by
  rw [delayDecayBranch_def]; simp only [mul_zero, sub_zero]
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hnum : 0 < (2 * α - |β|) * (1 - d) - |β| := sub_pos.mpr hgain.gain_gt
  have hden0 : 0 < 2 * α * (1 - d) - |β| := by nlinarith [abs_nonneg β, h1d, hnum]
  exact mul_pos (div_pos hnum (mul_pos hM hden0)) h1d

/-- Vanishing of `delayDecayBranch α β d M L` at the right endpoint `mu1UpperBound α β d L`. -/
theorem delayDecayBranch_mu1UpperBound {α β d M L : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    delayDecayBranch α β d M L (mu1UpperBound α β d L) = 0 := by
  have h1d : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one
  have hdenL : L * (1 - d) * (1 + α ^ 2) ≠ 0 := by positivity
  have hden : M * (2 * α * (1 - d) - |β| - ((2 * α - |β|) * (1 - d) - |β|)) ≠ 0 := by
    rw [show 2 * α * (1 - d) - |β| - ((2 * α - |β|) * (1 - d) - |β|) = |β| * (1 - d) by ring]
    exact mul_ne_zero hM.ne' (mul_ne_zero (abs_ne_zero.mpr hβ) h1d.ne')
  rw [delayDecayBranch_def, mu1UpperBound_def, mul_div_cancel₀ _ hdenL]
  field_simp [hden]
  ring

/-- Existence and uniqueness of `μ₁ ∈ [0, mu1UpperBound α β d L)` solving
`spatialDecayBranch L μ₁ = delayDecayBranch α β d M L μ₁`. -/
theorem existsUnique_eq_decayBranches {α β d M L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) (hM : 0 < M) (hgain : IsFeedbackGain α β d)
    (hβ : β ≠ 0) :
    ∃! μ₁, μ₁ ∈ Ico 0 (mu1UpperBound α β d L) ∧
      spatialDecayBranch L μ₁ = delayDecayBranch α β d M L μ₁ := by
  set b : ℝ := mu1UpperBound α β d L
  have hb_pos : 0 < b := mu1UpperBound_pos hL hgain
  set diff : ℝ → ℝ := fun x ↦ spatialDecayBranch L x - delayDecayBranch α β d M L x
  have hcont : ContinuousOn diff (Icc 0 b) :=
    (continuousOn_spatialDecayBranch hL).sub (continuousOn_delayDecayBranch hL hM hgain hβ)
  have h0 : diff 0 < 0 := by
    dsimp [diff]; rw [spatialDecayBranch_zero, zero_sub, neg_lt_zero]
    exact delayDecayBranch_zero_pos hM hgain L
  have hb : 0 < diff b := by
    dsimp [diff, b]; rw [delayDecayBranch_mu1UpperBound hL hM hgain hβ, sub_zero]
    exact spatialDecayBranch_mu1UpperBound_pos hL hL_ub hgain
  rcases intermediate_value_Icc hb_pos.le hcont ⟨h0.le, hb.le⟩ with ⟨r, hr_mem, hr_eq⟩
  have hr_ico : r ∈ Ico 0 b := ⟨hr_mem.1, lt_of_le_of_ne hr_mem.2 fun hrb ↦ hb.ne' (hrb ▸ hr_eq)⟩
  refine ⟨r, ⟨hr_ico, sub_eq_zero.mp hr_eq⟩, fun y ⟨hy_ico, hy_fg⟩ ↦ ?_⟩
  have hmono_f := strictMonoOn_spatialDecayBranch_Ico (α := α) (β := β) (d := d) hL hL_ub
  have hanti_g := strictAntiOn_delayDecayBranch_Ico hL hM hgain hβ
  have hr_fg : spatialDecayBranch L r = delayDecayBranch α β d M L r := sub_eq_zero.mp hr_eq
  rcases lt_trichotomy y r with hyr | rfl | hry
  · linarith [hmono_f hy_ico hr_ico hyr, hanti_g hy_ico hr_ico hyr]
  · rfl
  · linarith [hmono_f hr_ico hy_ico hry, hanti_g hr_ico hy_ico hry]

/-- Optimal multiplier parameter `μ₁`, defined canonically as the supremum of the sublevel set on
`[0, mu1UpperBound α β d L]` where `spatialDecayBranch L μ₁ ≤ delayDecayBranch α β d M L μ₁`. -/
def optimalMu1 (α β d M L : ℝ) : ℝ :=
  sSup {μ₁ ∈ Icc 0 (mu1UpperBound α β d L) |
    spatialDecayBranch L μ₁ ≤ delayDecayBranch α β d M L μ₁}

/-- Definitional formula for `optimalMu1`. -/
theorem optimalMu1_def (α β d M L : ℝ) :
    optimalMu1 α β d M L =
      sSup {μ₁ ∈ Icc 0 (mu1UpperBound α β d L) |
        spatialDecayBranch L μ₁ ≤ delayDecayBranch α β d M L μ₁} := by rfl

/-- Maximum combined exponential decay rate `λ(optimalMu1 α β d M L)`. -/
def optimalDecayRate (α β d M L : ℝ) : ℝ :=
  combinedDecayRate α β d M L (optimalMu1 α β d M L)

/-- Definitional formula for `optimalDecayRate`. -/
theorem optimalDecayRate_def (α β d M L : ℝ) :
    optimalDecayRate α β d M L = combinedDecayRate α β d M L (optimalMu1 α β d M L) := by rfl

private lemma optimalMu1_spec_aux {α β d M L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) (hM : 0 < M) (hgain : IsFeedbackGain α β d)
    (hβ : β ≠ 0) :
    optimalMu1 α β d M L ∈ Ioo 0 (mu1UpperBound α β d L) ∧
      spatialDecayBranch L (optimalMu1 α β d M L) =
        delayDecayBranch α β d M L (optimalMu1 α β d M L) := by
  obtain ⟨r, ⟨hr_ico, hr_eq⟩, _⟩ := existsUnique_eq_decayBranches hL hL_ub hM hgain hβ
  have hr_icc : r ∈ Icc 0 (mu1UpperBound α β d L) := Ico_subset_Icc_self hr_ico
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr_ico.1 fun h0 ↦ ?_
    rw [← h0, spatialDecayBranch_zero] at hr_eq
    exact (delayDecayBranch_zero_pos hM hgain L).ne hr_eq
  have hmono_f := strictMonoOn_spatialDecayBranch (α := α) (β := β) (d := d) hL hL_ub
  have hanti_g := strictAntiOn_delayDecayBranch hL hM hgain hβ
  have hset : {μ₁ ∈ Icc 0 (mu1UpperBound α β d L) |
      spatialDecayBranch L μ₁ ≤ delayDecayBranch α β d M L μ₁} = Icc 0 r := by
    ext x; simp only [mem_ofPred_eq, mem_Icc]; constructor
    · rintro ⟨⟨hx0, hxb⟩, hfg⟩
      refine ⟨hx0, ?_⟩
      by_contra hxr
      have hrx : r < x := lt_of_not_ge hxr
      linarith [hmono_f hr_icc ⟨hx0, hxb⟩ hrx, hanti_g hr_icc ⟨hx0, hxb⟩ hrx]
    · rintro ⟨hx0, hxr⟩
      have hxb : x ≤ mu1UpperBound α β d L := hxr.trans hr_ico.2.le
      exact ⟨⟨hx0, hxb⟩, by
        linarith [hmono_f.monotoneOn ⟨hx0, hxb⟩ hr_icc hxr,
          hanti_g.antitoneOn ⟨hx0, hxb⟩ hr_icc hxr]⟩
  have hopt_eq : optimalMu1 α β d M L = r := by rw [optimalMu1_def, hset, csSup_Icc hr_pos.le]
  rw [hopt_eq]; exact ⟨⟨hr_pos, hr_ico.2⟩, hr_eq⟩

/-- Strict interior membership `optimalMu1 α β d M L ∈ (0, mu1UpperBound α β d L)`. -/
theorem optimalMu1_mem_Ioo {α β d M L : ℝ} (hL : 0 < L) (hL_ub : L < Real.sqrt 3 * Real.pi)
    (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    optimalMu1 α β d M L ∈ Ioo 0 (mu1UpperBound α β d L) :=
  (optimalMu1_spec_aux hL hL_ub hM hgain hβ).1

/-- Membership `optimalMu1 α β d M L ∈ [0, mu1UpperBound α β d L)`. -/
theorem optimalMu1_mem_Ico {α β d M L : ℝ} (hL : 0 < L) (hL_ub : L < Real.sqrt 3 * Real.pi)
    (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    optimalMu1 α β d M L ∈ Ico 0 (mu1UpperBound α β d L) :=
  Ioo_subset_Ico_self (optimalMu1_mem_Ioo hL hL_ub hM hgain hβ)

/-- Automatic admissibility `optimalMu1 α β d M L * L < 1` of the optimal multiplier parameter. -/
theorem optimalMu1_mul_L_lt_one {α β d M L : ℝ} (hL : 0 < L) (hL_ub : L < Real.sqrt 3 * Real.pi)
    (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    optimalMu1 α β d M L * L < 1 :=
  mul_L_lt_one_of_lt_mu1UpperBound hL hgain (optimalMu1_mem_Ioo hL hL_ub hM hgain hβ).2

/-- Equality of the spatial and delay decay-rate branches at `optimalMu1 α β d M L`. -/
theorem spatialDecayBranch_optimalMu1_eq_delayDecayBranch {α β d M L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    spatialDecayBranch L (optimalMu1 α β d M L) =
      delayDecayBranch α β d M L (optimalMu1 α β d M L) :=
  (optimalMu1_spec_aux hL hL_ub hM hgain hβ).2

/-- Uniqueness characterization of `optimalMu1 α β d M L` on `[0, mu1UpperBound α β d L]`. -/
theorem eq_optimalMu1_iff {α β d M L μ₁ : ℝ} (hL : 0 < L) (hL_ub : L < Real.sqrt 3 * Real.pi)
    (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0)
    (hμ₁ : μ₁ ∈ Icc 0 (mu1UpperBound α β d L)) :
    spatialDecayBranch L μ₁ = delayDecayBranch α β d M L μ₁ ↔ μ₁ = optimalMu1 α β d M L := by
  have hopt_icc := Ioo_subset_Icc_self (optimalMu1_mem_Ioo hL hL_ub hM hgain hβ)
  have hopt_eq := spatialDecayBranch_optimalMu1_eq_delayDecayBranch hL hL_ub hM hgain hβ
  refine ⟨fun hfg ↦ ?_, fun h ↦ h ▸ hopt_eq⟩
  have hmono_f := strictMonoOn_spatialDecayBranch (α := α) (β := β) (d := d) hL hL_ub
  have hanti_g := strictAntiOn_delayDecayBranch hL hM hgain hβ
  rcases lt_trichotomy μ₁ (optimalMu1 α β d M L) with hlt | rfl | hgt
  · linarith [hmono_f hμ₁ hopt_icc hlt, hanti_g hμ₁ hopt_icc hlt]
  · rfl
  · linarith [hmono_f hopt_icc hμ₁ hgt, hanti_g hopt_icc hμ₁ hgt]

/-- Characterization of `optimalDecayRate` via `spatialDecayBranch` at `optimalMu1`. -/
theorem optimalDecayRate_eq_spatialDecayBranch {α β d M L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    optimalDecayRate α β d M L = spatialDecayBranch L (optimalMu1 α β d M L) := by
  rw [optimalDecayRate_def, combinedDecayRate_def,
    ← spatialDecayBranch_optimalMu1_eq_delayDecayBranch hL hL_ub hM hgain hβ, min_self]

/-- Characterization of `optimalDecayRate` via `delayDecayBranch` at `optimalMu1`. -/
theorem optimalDecayRate_eq_delayDecayBranch {α β d M L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    optimalDecayRate α β d M L = delayDecayBranch α β d M L (optimalMu1 α β d M L) := by
  rw [optimalDecayRate_eq_spatialDecayBranch hL hL_ub hM hgain hβ,
    spatialDecayBranch_optimalMu1_eq_delayDecayBranch hL hL_ub hM hgain hβ]

/-- Strict positivity `0 < optimalDecayRate α β d M L` of the optimal exponential decay rate. -/
theorem optimalDecayRate_pos {α β d M L : ℝ} (hL : 0 < L) (hL_ub : L < Real.sqrt 3 * Real.pi)
    (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    0 < optimalDecayRate α β d M L := by
  rw [optimalDecayRate_eq_spatialDecayBranch hL hL_ub hM hgain hβ]
  have hopt := optimalMu1_mem_Ioo hL hL_ub hM hgain hβ
  have h0_mem : (0 : ℝ) ∈ Icc 0 (mu1UpperBound α β d L) :=
    ⟨le_rfl, (mu1UpperBound_pos hL hgain).le⟩
  have hlt := strictMonoOn_spatialDecayBranch hL hL_ub h0_mem (Ioo_subset_Icc_self hopt) hopt.1
  rwa [spatialDecayBranch_zero] at hlt

/-- Strict uniqueness of the maximizer on `[0, mu1UpperBound α β d L]`. -/
theorem combinedDecayRate_lt_optimalDecayRate {α β d M L μ₁ : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0)
    (hμ₁ : μ₁ ∈ Icc 0 (mu1UpperBound α β d L)) (hne : μ₁ ≠ optimalMu1 α β d M L) :
    combinedDecayRate α β d M L μ₁ < optimalDecayRate α β d M L := by
  have hopt_icc := Ioo_subset_Icc_self (optimalMu1_mem_Ioo hL hL_ub hM hgain hβ)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [combinedDecayRate_def, optimalDecayRate_eq_spatialDecayBranch hL hL_ub hM hgain hβ]
    exact lt_of_le_of_lt (min_le_left _ _)
      (strictMonoOn_spatialDecayBranch hL hL_ub hμ₁ hopt_icc hlt)
  · rw [combinedDecayRate_def, optimalDecayRate_eq_delayDecayBranch hL hL_ub hM hgain hβ]
    exact lt_of_le_of_lt (min_le_right _ _)
      (strictAntiOn_delayDecayBranch hL hM hgain hβ hopt_icc hμ₁ hgt)

/-- Global maximization of `combinedDecayRate α β d M L` over `[0, mu1UpperBound α β d L]`. -/
theorem isMaxOn_combinedDecayRate_Icc {α β d M L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    IsMaxOn (combinedDecayRate α β d M L) (Icc 0 (mu1UpperBound α β d L))
      (optimalMu1 α β d M L) := by
  rw [isMaxOn_iff]; intro x hx
  rcases eq_or_ne x (optimalMu1 α β d M L) with rfl | hxe
  · exact le_rfl
  · exact (combinedDecayRate_lt_optimalDecayRate hL hL_ub hM hgain hβ hx hxe).le

/-- Global maximization of `combinedDecayRate α β d M L` over `[0, mu1UpperBound α β d L)`. -/
theorem isMaxOn_combinedDecayRate_Ico {α β d M L : ℝ} (hL : 0 < L)
    (hL_ub : L < Real.sqrt 3 * Real.pi) (hM : 0 < M) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    IsMaxOn (combinedDecayRate α β d M L) (Ico 0 (mu1UpperBound α β d L))
      (optimalMu1 α β d M L) :=
  (isMaxOn_combinedDecayRate_Icc hL hL_ub hM hgain hβ).of_subset Ico_subset_Icc_self

/-! ### Section 4: Intended-Domain Non-Vacuity Verification on Benchmark Parameters -/

/-- Verification that the spatial length `L = 5` lies strictly inside `(0, √3 π)`. -/
theorem five_pos_and_lt_sqrt_three_mul_pi :
    0 < (5 : ℝ) ∧ (5 : ℝ) < Real.sqrt 3 * Real.pi := by
  refine ⟨by norm_num, ?_⟩
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hrhs_nn : 0 ≤ Real.sqrt 3 * Real.pi := mul_nonneg (Real.sqrt_nonneg 3) Real.pi_pos.le
  have hsq : (5 : ℝ) ^ 2 < (Real.sqrt 3 * Real.pi) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [hpi]
  nlinarith [hsq, hrhs_nn]

/-- Verification of the feedback-gain constraint `IsFeedbackGain 1 (1 / 2) (1 / 2)`. -/
theorem isFeedbackGain_fig1 : IsFeedbackGain 1 (1 / 2) (1 / 2) := by
  rw [isFeedbackGain_def]; norm_num

private lemma memLp_top_affine_exp_neg (a b T : ℝ) :
    MemLp (fun t : ℝ ↦ a + b * Real.exp (-t)) ⊤ (volume.restrict (Ioo (0 : ℝ) T)) := by
  refine (memLp_top_const (|a| + |b|)).mono'
    (by fun_prop : Measurable (fun t : ℝ ↦ a + b * Real.exp (-t))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  rw [Real.norm_eq_abs]
  calc
    |a + b * Real.exp (-t)| ≤ |a| + |b * Real.exp (-t)| := abs_add_le _ _
    _ = |a| + |b| * Real.exp (-t) := by rw [abs_mul, abs_of_pos hexp_pos]
    _ ≤ |a| + |b| * 1 := by gcongr
    _ = |a| + |b| := by ring

private lemma hasDerivAt_affine_exp_neg (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + b * Real.exp (-s)) (-b * Real.exp (-t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
    (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  convert (hexp.const_mul b).const_add a using 1; ring

/-- Time-varying delay admissibility for `τ(t) = 1 + (1 / 2) * (1 - exp (-t))`. -/
theorem isAdmissibleDelay_fig1 :
    IsAdmissibleDelay 3 (1 / 2) (fun t ↦ 1 + (1 / 2) * (1 - Real.exp (-t))) := by
  set τ : ℝ → ℝ := fun t ↦ 1 + (1 / 2 : ℝ) * (1 - Real.exp (-t))
  have hτ0 : τ 0 = 1 := by simp [τ]
  have hτ_eq : τ = fun t ↦ (3 / 2 : ℝ) + -(1 / 2 : ℝ) * Real.exp (-t) := by ext t; dsimp [τ]; ring
  have hderiv : ∀ t : ℝ, HasDerivAt τ ((1 / 2 : ℝ) * Real.exp (-t)) t := fun t ↦ by
    rw [hτ_eq]; convert hasDerivAt_affine_exp_neg (3 / 2) (-(1 / 2)) t using 1; ring
  have hderiv_eq : deriv τ = fun t ↦ 0 + (1 / 2 : ℝ) * Real.exp (-t) := by
    ext t; rw [(hderiv t).deriv, zero_add]
  have hderiv2_eq : iteratedDeriv 2 τ = fun t ↦ 0 + -(1 / 2 : ℝ) * Real.exp (-t) := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq,
      (hasDerivAt_affine_exp_neg 0 (1 / 2) t).deriv]; ring
  rw [isAdmissibleDelay_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [hτ0]; norm_num, ?_,
    (show ContDiff ℝ 1 τ by dsimp [τ]; fun_prop).contDiffOn, ?_, ?_⟩
  · intro t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hτ0]; dsimp [τ]; constructor <;> linarith
  · intro t ht
    rw [(hderiv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
    linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
  · intro T _
    have hcd2 : ContDiffOn ℝ 2 τ (Ioo (0 : ℝ) T) :=
      (show ContDiff ℝ 2 τ by dsimp [τ]; fun_prop).contDiffOn
    obtain ⟨w, hw, _, _⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hcd2
      (hτ_eq ▸ memLp_top_affine_exp_neg _ _ T) (hderiv_eq ▸ memLp_top_affine_exp_neg _ _ T)
      (hderiv2_eq ▸ memLp_top_affine_exp_neg _ _ T)
    exact ⟨w, hw⟩

/-- Exact evaluation `mu1UpperBound 1 (1 / 2) (1 / 2) 5 = 1 / 20` on the benchmark parameters. -/
theorem mu1UpperBound_fig1 : mu1UpperBound 1 (1 / 2) (1 / 2) 5 = 1 / 20 := by
  rw [mu1UpperBound_def]; norm_num

/-- Strict enclosure `0 < optimalMu1 1 (1 / 2) (1 / 2) 3 5 < 1 / 20` on the benchmark. -/
theorem optimalMu1_fig1_mem_Ioo :
    0 < optimalMu1 1 (1 / 2) (1 / 2) 3 5 ∧ optimalMu1 1 (1 / 2) (1 / 2) 3 5 < 1 / 20 := by
  have hmem := optimalMu1_mem_Ioo five_pos_and_lt_sqrt_three_mul_pi.1
    five_pos_and_lt_sqrt_three_mul_pi.2 (by norm_num : (0 : ℝ) < 3)
    isFeedbackGain_fig1 (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rwa [mu1UpperBound_fig1] at hmem

/-- Strict positivity `0 < optimalDecayRate 1 (1 / 2) (1 / 2) 3 5` on the benchmark. -/
theorem optimalDecayRate_fig1_pos :
    0 < optimalDecayRate 1 (1 / 2) (1 / 2) 3 5 :=
  optimalDecayRate_pos five_pos_and_lt_sqrt_three_mul_pi.1
    five_pos_and_lt_sqrt_three_mul_pi.2 (by norm_num : (0 : ℝ) < 3)
    isFeedbackGain_fig1 (by norm_num : (1 / 2 : ℝ) ≠ 0)

end Papers.arxiv_2305_15532
