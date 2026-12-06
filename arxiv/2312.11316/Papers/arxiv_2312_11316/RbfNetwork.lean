module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Vito Difonzo, Luciano Lopez, Sabrina
   Francesca Pellegrino, "Physics Informed Neural Networks for an Inverse Problem in Peridynamic
   Models", arXiv:2312.11316, https://arxiv.org/abs/2312.11316. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Radial Basis Function Inverse PINN (RBF-iPINN) Architecture and Activation Families

This module formalizes the Radial Basis Function (RBF) activation families, layerwise feedforward
neural network realizations, and the serialized RBF-iPINN architecture introduced by Difonzo,
Lopez, and Pellegrino (`arXiv:2312.11316`) for learning the micromodulus kernel `C(x)` and
displacement field `θ(x, t)` in one-dimensional linear peridynamic models.

## Main declarations

- **Radial symmetry and parametric RBF activation families**: `IsRadialAbout`,
  `isRadialAbout_symm`, `even_of_isRadialAbout_zero`, `invQuadRbf`, `invQuadRbf_pos`,
  `invQuadRbf_le`, `invQuadRbf_eq_self_iff`, `invQuadRbf_symm`, `even_invQuadRbf_zero`,
  `isRadialAbout_invQuadRbf`, `contDiff_invQuadRbf`, `tendsto_invQuadRbf_atTop`,
  `tendsto_invQuadRbf_atBot`, `multiquadricRbf`, `le_multiquadricRbf`, `multiquadricRbf_pos`,
  `multiquadricRbf_eq_self_iff`, `multiquadricRbf_symm`, `even_multiquadricRbf_zero`,
  `isRadialAbout_multiquadricRbf`, `contDiff_multiquadricRbf`, `convexOn_multiquadricRbf`,
  `abs_sub_le_multiquadricRbf`, `tendsto_multiquadricRbf_sub_asymptote`, `fig1InvQuadRbf`,
  `fig1MultiquadricRbf`.
- **Layerwise feedforward networks**: `LayerwiseChain`, `LayerwiseChain.length`,
  `LayerwiseChain.paramCount`, `LayerwiseChain.realize`, `LayerwiseChain.uniform`,
  `LayerwiseChain.realize_uniform_eq_annChain`.
- **Serialized RBF-iPINN kernel and solution branches**: `RbfKernelBranch`,
  `RbfKernelBranch.eval`, `RbfKernelBranch.paramCount`, `RbfKernelBranch.IsPaperArch`,
  `IsNonnegAffineLayer`, `IsNonnegANNChain`, `RbfKernelBranch.eval_nonneg`,
  `RbfKernelBranch.eval_even_of_zero_bias`, `RbfKernelBranch.eval_even_of_paired_centers`,
  `RbfKernelBranch.eval_even_of_radial_paired_biases`, `RbfIpinnNet`, `RbfIpinnNet.evalKernel`,
  `RbfIpinnNet.evalSol`, `RbfIpinnNet.eval`, `RbfIpinnNet.paramCount`, `RbfIpinnNet.IsPaperArch`,
  `RbfIpinnNet.contDiff_evalSol_in_time`, `RbfIpinnNet.contDiff_evalSol`,
  `paperDefaultRbfIpinn`, `paperDefaultRbfIpinn_isPaperArch`, `paperDefaultRbfIpinn_paramCount`,
  `paperDefaultRbfIpinn_evalKernel_pos`, `paperDefaultRbfIpinn_evalKernel_even`,
  `paperNonnegRbfIpinn`, `paperNonnegRbfIpinn_isPaperArch`, `paperNonnegRbfIpinn_paramCount`,
  `paperNonnegRbfIpinn_isNonneg`, `paperNonnegRbfIpinn_evalKernel_pos`,
  `paperNonnegRbfIpinn_evalKernel_even_of_isRadialAbout`.

## Source correspondence

From `peridynamicPinn.tex` (`arXiv:2312.11316v1`):

- Eq. (2.1): `LayerwiseChain`, `LayerwiseChain.length`, `LayerwiseChain.paramCount`,
  `LayerwiseChain.realize`, `LayerwiseChain.uniform`, `LayerwiseChain.realize_uniform_eq_annChain`.
- Eq. (3.1): `IsRadialAbout`, `isRadialAbout_symm`, `even_of_isRadialAbout_zero`.
- Eq. (3.2a): `invQuadRbf` and its positivity, upper bound, peak characterization,
  symmetry, radiality, $C^\infty$ smoothness, and decay to `0` at `±∞`.
- Eq. (3.2b): `multiquadricRbf` and its lower bound, positivity, minimum characterization,
  symmetry, radiality, $C^\infty$ smoothness, global convexity, V-cone bound, and slant asymptote.
- Figure 1: `fig1InvQuadRbf` and `fig1MultiquadricRbf`.
- Figure 2: `RbfKernelBranch`, `RbfIpinnNet`, `RbfKernelBranch.IsPaperArch`,
  `RbfIpinnNet.IsPaperArch`, `RbfKernelBranch.eval_nonneg`,
  `RbfKernelBranch.eval_even_of_zero_bias`, `RbfKernelBranch.eval_even_of_paired_centers`,
  `RbfKernelBranch.eval_even_of_radial_paired_biases`, `RbfIpinnNet.contDiff_evalSol_in_time`,
  `RbfIpinnNet.contDiff_evalSol`, `paperDefaultRbfIpinn` (`6442` parameters), and
  `paperNonnegRbfIpinn` (`6442` nonnegative parameters).

## Formalization notes

1. **Section 3.2 prose vs. Figure 2 (`peridynamicPinn.tex`, lines 375 and 508–513)**: The prose
   in Section 3.2 specifies a single RBF-activated first layer followed by 8 ReLU hidden layers of
   width 20 for `C(x)`, whose output is concatenated with `t` and passed into 8 sigmoid hidden
   layers of width 20 for `θ(x, t)`, whereas Figure 2 also labels the first hidden layer of the
   second subnetwork as an RBF layer. `RbfIpinnNet` follows the Section 3.2 prose, matching the
   time-smoothness (`contDiff_evalSol_in_time`) and sigmoid universal approximation properties.
2. **Parameter nonnegativity and symmetry (`peridynamicPinn.tex`, line 299)**: Section 3 states
   that nonnegativity of `C` is enforced by requiring all trainable parameters to be nonnegative.
   `paperDefaultRbfIpinn` uses paired opposite-sign weights `±(j + 1)` in `paperRbfLayer` so that
   `paperDefaultRbfIpinn_evalKernel_even` holds unconditionally for *every* `σRbf : ℝ → ℝ`, while
   `paperNonnegRbfIpinn` (via `eval_even_of_radial_paired_biases`) realizes the all-nonnegative
   parameter regime (`paperNonnegRbfIpinn_isNonneg`) for radial activations centered at `μ = 1`
   (including `invQuadRbf ρ γ 1` and `multiquadricRbf ρ γ 1`).
-/

public section

namespace Papers.arxiv_2312_11316

/-! ### Radial Symmetry and Parametric RBF Activation Functions -/

section RadialSymmetry

/-- A real-valued function `φ` on a normed additive group `E` is *radial about `c`* if `φ x`
depends only on the distance `‖x - c‖`. -/
@[expose] def IsRadialAbout {E : Type*} [NormedAddCommGroup E] (φ : E → ℝ) (c : E) : Prop :=
  ∀ x y : E, ‖x - c‖ = ‖y - c‖ → φ x = φ y

lemma isRadialAbout_def {E : Type*} [NormedAddCommGroup E] (φ : E → ℝ) (c : E) :
    IsRadialAbout φ c ↔ ∀ x y : E, ‖x - c‖ = ‖y - c‖ → φ x = φ y :=
  Iff.rfl

/-- Every function radial about `c` is reflection-symmetric about `c`: `φ (c - v) = φ (c + v)`. -/
theorem isRadialAbout_symm {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ} {c : E}
    (hφ : IsRadialAbout φ c) (v : E) : φ (c - v) = φ (c + v) := by
  apply hφ
  rw [sub_sub_cancel_left, add_sub_cancel_left, norm_neg]

/-- Every function radial about the origin `0` is an even function. -/
theorem even_of_isRadialAbout_zero {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ}
    (hφ : IsRadialAbout φ 0) : Function.Even φ := by
  intro x
  apply hφ
  simp

end RadialSymmetry

section InverseQuadraticRbf

/-- Inverse quadratic radial basis activation `x ↦ ρ / (1 + γ * (x - μ)^2)`. -/
@[expose] noncomputable def invQuadRbf (ρ γ μ x : ℝ) : ℝ := ρ / (1 + γ * (x - μ) ^ 2)

lemma invQuadRbf_def (ρ γ μ x : ℝ) : invQuadRbf ρ γ μ x = ρ / (1 + γ * (x - μ) ^ 2) := rfl

@[simp, grind =] lemma invQuadRbf_apply (ρ γ μ x : ℝ) :
    invQuadRbf ρ γ μ x = ρ / (1 + γ * (x - μ) ^ 2) := rfl

/-- For `ρ > 0` and `γ ≥ 0`, the inverse quadratic RBF is strictly positive everywhere. -/
theorem invQuadRbf_pos {ρ γ μ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ) (x : ℝ) :
    0 < invQuadRbf ρ γ μ x := div_pos hρ (by positivity)

/-- For `ρ ≥ 0` and `γ ≥ 0`, the inverse quadratic RBF is bounded above by its peak `ρ`. -/
theorem invQuadRbf_le {ρ γ μ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (x : ℝ) :
    invQuadRbf ρ γ μ x ≤ ρ := div_le_self hρ (by linarith [mul_nonneg hγ (sq_nonneg (x - μ))])

/-- For `ρ ≠ 0` and `γ > 0`, `invQuadRbf ρ γ μ x` attains the peak value `ρ` iff `x = μ`. -/
theorem invQuadRbf_eq_self_iff {ρ γ μ : ℝ} (hρ : ρ ≠ 0) (hγ : 0 < γ) (x : ℝ) :
    invQuadRbf ρ γ μ x = ρ ↔ x = μ := by
  have hden : 0 < 1 + γ * (x - μ) ^ 2 := by positivity
  rw [invQuadRbf_apply, div_eq_iff hden.ne']
  constructor
  · intro h
    have hmul : γ * (x - μ) ^ 2 = 0 := by
      have h1 : ρ * 1 = ρ * (1 + γ * (x - μ) ^ 2) := by linarith
      linarith [mul_left_cancel₀ hρ h1]
    rcases mul_eq_zero.mp hmul with hγ0 | hsq
    · exact False.elim (hγ.ne' hγ0)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl; ring

/-- The inverse quadratic RBF is radial about its center `μ`. -/
theorem isRadialAbout_invQuadRbf (ρ γ μ : ℝ) : IsRadialAbout (invQuadRbf ρ γ μ) μ := by
  intro x y hxy
  simp only [Real.norm_eq_abs] at hxy
  have hsq : (x - μ) ^ 2 = (y - μ) ^ 2 := by rw [← sq_abs (x - μ), ← sq_abs (y - μ), hxy]
  simp only [invQuadRbf_apply, hsq]

/-- Reflection symmetry of `invQuadRbf ρ γ μ` about its center `μ`. -/
theorem invQuadRbf_symm (ρ γ μ v : ℝ) :
    invQuadRbf ρ γ μ (μ - v) = invQuadRbf ρ γ μ (μ + v) :=
  isRadialAbout_symm (isRadialAbout_invQuadRbf ρ γ μ) v

/-- When `μ = 0`, `invQuadRbf ρ γ 0` is an even function on `ℝ`. -/
theorem even_invQuadRbf_zero (ρ γ : ℝ) : Function.Even (invQuadRbf ρ γ 0) :=
  even_of_isRadialAbout_zero (isRadialAbout_invQuadRbf ρ γ 0)

/-- For `γ ≥ 0`, `invQuadRbf ρ γ μ` is `ContDiff ℝ n` for every regularity order `n`. -/
theorem contDiff_invQuadRbf {ρ γ μ : ℝ} (hγ : 0 ≤ γ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (invQuadRbf ρ γ μ) := by
  change ContDiff ℝ n fun x : ℝ ↦ ρ / (1 + γ * (x - μ) ^ 2)
  refine contDiff_const.div
    (contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))) ?_
  intro x; positivity

/-- As `x → +∞`, `invQuadRbf ρ γ μ x` converges to `0` whenever `γ > 0`. -/
theorem tendsto_invQuadRbf_atTop (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) (μ : ℝ) :
    Filter.Tendsto (invQuadRbf ρ γ μ) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun x : ℝ ↦ (x - μ) ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (-μ) Filter.tendsto_id)
  exact tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_left Filter.atTop 1 (Filter.Tendsto.const_mul_atTop hγ hsq))

/-- As `x → -∞`, `invQuadRbf ρ γ μ x` converges to `0` whenever `γ > 0`. -/
theorem tendsto_invQuadRbf_atBot (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) (μ : ℝ) :
    Filter.Tendsto (invQuadRbf ρ γ μ) Filter.atBot (nhds 0) := by
  have hsq : Filter.Tendsto (fun x : ℝ ↦ (x - μ) ^ 2) Filter.atBot Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (Filter.tendsto_neg_atBot_atTop.comp
      (Filter.tendsto_atBot_add_const_right Filter.atBot (-μ) Filter.tendsto_id))).congr
      fun x ↦ neg_sq (x - μ)
  exact tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_left Filter.atBot 1 (Filter.Tendsto.const_mul_atTop hγ hsq))

end InverseQuadraticRbf

section MultiquadricRbf

/-- Multiquadric radial basis activation `x ↦ ρ * √(1 + γ * (x - μ)^2)`. -/
@[expose] noncomputable def multiquadricRbf (ρ γ μ x : ℝ) : ℝ := ρ * Real.sqrt (1 + γ * (x - μ) ^ 2)

lemma multiquadricRbf_def (ρ γ μ x : ℝ) :
    multiquadricRbf ρ γ μ x = ρ * Real.sqrt (1 + γ * (x - μ) ^ 2) := rfl

@[simp, grind =] lemma multiquadricRbf_apply (ρ γ μ x : ℝ) :
    multiquadricRbf ρ γ μ x = ρ * Real.sqrt (1 + γ * (x - μ) ^ 2) := rfl

/-- For `ρ ≥ 0` and `γ ≥ 0`, the multiquadric RBF is bounded below by `ρ`. -/
theorem le_multiquadricRbf {ρ γ μ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (x : ℝ) :
    ρ ≤ multiquadricRbf ρ γ μ x := by
  have h1 : 1 ≤ Real.sqrt (1 + γ * (x - μ) ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + γ * (x - μ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [mul_nonneg hγ (sq_nonneg (x - μ))])
  calc ρ = ρ * 1 := (mul_one ρ).symm
    _ ≤ ρ * Real.sqrt (1 + γ * (x - μ) ^ 2) := mul_le_mul_of_nonneg_left h1 hρ

/-- For `ρ > 0` and `γ ≥ 0`, the multiquadric RBF is strictly positive everywhere. -/
theorem multiquadricRbf_pos {ρ γ μ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ) (x : ℝ) :
    0 < multiquadricRbf ρ γ μ x := mul_pos hρ (Real.sqrt_pos.mpr (by positivity))

/-- For `ρ ≠ 0` and `γ > 0`, `multiquadricRbf ρ γ μ x = ρ` iff `x = μ`. -/
theorem multiquadricRbf_eq_self_iff {ρ γ μ : ℝ} (hρ : ρ ≠ 0) (hγ : 0 < γ) (x : ℝ) :
    multiquadricRbf ρ γ μ x = ρ ↔ x = μ := by
  rw [multiquadricRbf_apply]
  constructor
  · intro h
    have hsqrt : Real.sqrt (1 + γ * (x - μ) ^ 2) = 1 :=
      mul_left_cancel₀ hρ (h.trans (mul_one ρ).symm)
    have hsq : 1 + γ * (x - μ) ^ 2 = 1 :=
      calc 1 + γ * (x - μ) ^ 2 = (Real.sqrt (1 + γ * (x - μ) ^ 2)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
        _ = 1 := by rw [hsqrt, one_pow]
    rcases mul_eq_zero.mp (by linarith : γ * (x - μ) ^ 2 = 0) with hγ0 | hsub
    · exact False.elim (hγ.ne' hγ0)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  · rintro rfl; simp

/-- The multiquadric RBF is radial about its center `μ`. -/
theorem isRadialAbout_multiquadricRbf (ρ γ μ : ℝ) :
    IsRadialAbout (multiquadricRbf ρ γ μ) μ := by
  intro x y hxy
  simp only [Real.norm_eq_abs] at hxy
  have hsq : (x - μ) ^ 2 = (y - μ) ^ 2 := by rw [← sq_abs (x - μ), ← sq_abs (y - μ), hxy]
  simp only [multiquadricRbf_apply, hsq]

/-- Reflection symmetry of `multiquadricRbf ρ γ μ` about its center `μ`. -/
theorem multiquadricRbf_symm (ρ γ μ v : ℝ) :
    multiquadricRbf ρ γ μ (μ - v) = multiquadricRbf ρ γ μ (μ + v) :=
  isRadialAbout_symm (isRadialAbout_multiquadricRbf ρ γ μ) v

/-- When `μ = 0`, `multiquadricRbf ρ γ 0` is an even function on `ℝ`. -/
theorem even_multiquadricRbf_zero (ρ γ : ℝ) : Function.Even (multiquadricRbf ρ γ 0) :=
  even_of_isRadialAbout_zero (isRadialAbout_multiquadricRbf ρ γ 0)

/-- For `γ ≥ 0`, `multiquadricRbf ρ γ μ` is `ContDiff ℝ n` for every regularity order `n`. -/
theorem contDiff_multiquadricRbf {ρ γ μ : ℝ} (hγ : 0 ≤ γ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (multiquadricRbf ρ γ μ) := by
  change ContDiff ℝ n fun x : ℝ ↦ ρ * Real.sqrt (1 + γ * (x - μ) ^ 2)
  have hpoly : ContDiff ℝ n fun x : ℝ ↦ 1 + γ * (x - μ) ^ 2 :=
    contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  exact contDiff_const.mul (hpoly.sqrt fun x ↦ by positivity)

/-- For `ρ ≥ 0` and `γ ≥ 0`, `multiquadricRbf ρ γ μ` is convex on all of `ℝ`. -/
theorem convexOn_multiquadricRbf {ρ γ μ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (multiquadricRbf ρ γ μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, multiquadricRbf_apply]
  rw [show a * (ρ * Real.sqrt (1 + γ * (x - μ) ^ 2)) +
      b * (ρ * Real.sqrt (1 + γ * (y - μ) ^ 2)) =
    ρ * (a * Real.sqrt (1 + γ * (x - μ) ^ 2) + b * Real.sqrt (1 + γ * (y - μ) ^ 2)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  set u : ℝ := x - μ
  set v : ℝ := y - μ
  set A : ℝ := Real.sqrt (1 + γ * u ^ 2)
  set B : ℝ := Real.sqrt (1 + γ * v ^ 2)
  have hA_sq : A ^ 2 = 1 + γ * u ^ 2 := Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = 1 + γ * v ^ 2 := Real.sq_sqrt (by positivity)
  have hAB_nonneg : 0 ≤ A * B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcs_sq : (1 + γ * u * v) ^ 2 ≤ (A * B) ^ 2 := by
    rw [mul_pow, hA_sq, hB_sq]
    nlinarith [mul_nonneg hγ (sq_nonneg (u - v))]
  have hcs : 1 + γ * u * v ≤ A * B := le_of_sq_le_sq hcs_sq hAB_nonneg
  have hcomb : a * x + b * y - μ = a * u + b * v := by
    calc a * x + b * y - μ = a * x + b * y - (a + b) * μ := by rw [hab, one_mul]
      _ = a * u + b * v := by dsimp [u, v]; ring
  rw [hcomb, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : (1 : ℝ) = a ^ 2 + b ^ 2 + 2 * a * b := by
    calc (1 : ℝ) = (a + b) ^ 2 := by rw [hab, one_pow]
      _ = a ^ 2 + b ^ 2 + 2 * a * b := by ring
  nlinarith [mul_nonneg ha hb]

/-- V-cone lower bound: `ρ * √γ * |x - μ| ≤ multiquadricRbf ρ γ μ x` for `ρ ≥ 0, γ ≥ 0`. -/
theorem abs_sub_le_multiquadricRbf {ρ γ μ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (x : ℝ) :
    ρ * Real.sqrt γ * |x - μ| ≤ multiquadricRbf ρ γ μ x := by
  rw [multiquadricRbf_apply, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  rw [← Real.sqrt_sq (abs_nonneg (x - μ)), sq_abs, ← Real.sqrt_mul hγ]
  exact Real.sqrt_le_sqrt (by linarith)

/-- As `x → +∞`, `multiquadricRbf ρ γ μ x` approaches its right slant asymptote
`ρ * √γ * (x - μ)` whenever `γ > 0`. -/
theorem tendsto_multiquadricRbf_sub_asymptote (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) (μ : ℝ) :
    Filter.Tendsto (fun x ↦ multiquadricRbf ρ γ μ x - ρ * Real.sqrt γ * (x - μ))
      Filter.atTop (nhds 0) := by
  have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hsub : Filter.Tendsto (fun x : ℝ ↦ x - μ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-μ) Filter.tendsto_id
  have hlin : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt γ * (x - μ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hsqrtγ_pos hsub
  have hden : Filter.Tendsto
      (fun x : ℝ ↦ Real.sqrt (1 + γ * (x - μ) ^ 2) + Real.sqrt γ * (x - μ))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun x ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)) hlin
  refine ((tendsto_const_nhds (x := ρ)).div_atTop hden).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop μ] with x hx
  set s₁ : ℝ := Real.sqrt (1 + γ * (x - μ) ^ 2)
  set s₂ : ℝ := Real.sqrt γ * (x - μ)
  have hs₁_sq : s₁ ^ 2 = 1 + γ * (x - μ) ^ 2 := Real.sq_sqrt (by positivity)
  have hs₂_sq : s₂ ^ 2 = γ * (x - μ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hγ.le]
  have hs_pos : 0 < s₁ + s₂ := by
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
    have hs₂_nonneg : 0 ≤ s₂ := mul_nonneg hsqrtγ_pos.le (sub_nonneg.mpr hx)
    linarith
  have hdiff : (s₁ - s₂) * (s₁ + s₂) = 1 := by
    calc (s₁ - s₂) * (s₁ + s₂) = s₁ ^ 2 - s₂ ^ 2 := by ring
      _ = 1 := by linarith
  have hinv : s₁ - s₂ = 1 / (s₁ + s₂) := eq_div_of_mul_eq hs_pos.ne' hdiff
  calc ρ / (s₁ + s₂) = ρ * (1 / (s₁ + s₂)) := by ring
    _ = ρ * (s₁ - s₂) := by rw [← hinv]
    _ = multiquadricRbf ρ γ μ x - ρ * Real.sqrt γ * (x - μ) := by
      simp only [multiquadricRbf_apply, s₁, s₂]; ring

/-- As `x → -∞`, `multiquadricRbf ρ γ μ x` approaches its left slant asymptote
`ρ * √γ * (μ - x)` whenever `γ > 0`. -/
theorem tendsto_multiquadricRbf_sub_asymptote_atBot (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) (μ : ℝ) :
    Filter.Tendsto (fun x ↦ multiquadricRbf ρ γ μ x - ρ * Real.sqrt γ * (μ - x))
      Filter.atBot (nhds 0) := by
  have hmap : Filter.Tendsto (fun x : ℝ ↦ 2 * μ - x) Filter.atBot Filter.atTop := by
    simpa only [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_left Filter.atBot (2 * μ) Filter.tendsto_neg_atBot_atTop
  refine (tendsto_multiquadricRbf_sub_asymptote ρ hγ μ).comp hmap |>.congr fun x ↦ ?_
  have hsq : (2 * μ - x - μ) ^ 2 = (x - μ) ^ 2 := by ring
  simp only [Function.comp_apply, multiquadricRbf_apply, hsq]
  ring

end MultiquadricRbf

section Figure1Specializations

/-- Canonical unit inverse quadratic RBF `x ↦ 1 / (1 + x^2)`. -/
@[expose] noncomputable def fig1InvQuadRbf (x : ℝ) : ℝ := invQuadRbf 1 1 0 x

lemma fig1InvQuadRbf_def (x : ℝ) : fig1InvQuadRbf x = invQuadRbf 1 1 0 x := rfl

@[simp, grind =] lemma fig1InvQuadRbf_apply (x : ℝ) : fig1InvQuadRbf x = 1 / (1 + x ^ 2) := by
  simp [fig1InvQuadRbf]

/-- Positivity of `fig1InvQuadRbf` on `ℝ`. -/
theorem fig1InvQuadRbf_pos (x : ℝ) : 0 < fig1InvQuadRbf x :=
  invQuadRbf_pos one_pos zero_le_one x

/-- Upper bound `fig1InvQuadRbf x ≤ 1`. -/
theorem fig1InvQuadRbf_le_one (x : ℝ) : fig1InvQuadRbf x ≤ 1 :=
  invQuadRbf_le zero_le_one zero_le_one x

/-- Global maximum characterization `fig1InvQuadRbf x = 1 ↔ x = 0`. -/
theorem fig1InvQuadRbf_eq_one_iff (x : ℝ) : fig1InvQuadRbf x = 1 ↔ x = 0 :=
  invQuadRbf_eq_self_iff one_ne_zero one_pos x

/-- Radial symmetry of `fig1InvQuadRbf` about `0`. -/
theorem isRadialAbout_fig1InvQuadRbf : IsRadialAbout fig1InvQuadRbf 0 :=
  isRadialAbout_invQuadRbf 1 1 0

/-- Evenness of `fig1InvQuadRbf`. -/
theorem even_fig1InvQuadRbf : Function.Even fig1InvQuadRbf := even_invQuadRbf_zero 1 1

/-- Smoothness (`ContDiff ℝ n`) of `fig1InvQuadRbf`. -/
theorem contDiff_fig1InvQuadRbf (n : WithTop ℕ∞) : ContDiff ℝ n fig1InvQuadRbf :=
  contDiff_invQuadRbf zero_le_one n

/-- Decay of `fig1InvQuadRbf x` to `0` as `x → +∞`. -/
theorem tendsto_fig1InvQuadRbf_atTop : Filter.Tendsto fig1InvQuadRbf Filter.atTop (nhds 0) :=
  tendsto_invQuadRbf_atTop 1 one_pos 0

/-- Decay of `fig1InvQuadRbf x` to `0` as `x → -∞`. -/
theorem tendsto_fig1InvQuadRbf_atBot : Filter.Tendsto fig1InvQuadRbf Filter.atBot (nhds 0) :=
  tendsto_invQuadRbf_atBot 1 one_pos 0

/-- Canonical unit multiquadric RBF `x ↦ √(1 + x^2)`. -/
@[expose] noncomputable def fig1MultiquadricRbf (x : ℝ) : ℝ := multiquadricRbf 1 1 0 x

lemma fig1MultiquadricRbf_def (x : ℝ) : fig1MultiquadricRbf x = multiquadricRbf 1 1 0 x := rfl

@[simp, grind =] lemma fig1MultiquadricRbf_apply (x : ℝ) :
    fig1MultiquadricRbf x = Real.sqrt (1 + x ^ 2) := by simp [fig1MultiquadricRbf]

/-- Lower bound `1 ≤ fig1MultiquadricRbf x`. -/
theorem one_le_fig1MultiquadricRbf (x : ℝ) : 1 ≤ fig1MultiquadricRbf x :=
  le_multiquadricRbf zero_le_one zero_le_one x

/-- Strict positivity of `fig1MultiquadricRbf` on `ℝ`. -/
theorem fig1MultiquadricRbf_pos (x : ℝ) : 0 < fig1MultiquadricRbf x :=
  multiquadricRbf_pos one_pos zero_le_one x

/-- Global minimum characterization `fig1MultiquadricRbf x = 1 ↔ x = 0`. -/
theorem fig1MultiquadricRbf_eq_one_iff (x : ℝ) : fig1MultiquadricRbf x = 1 ↔ x = 0 :=
  multiquadricRbf_eq_self_iff one_ne_zero one_pos x

/-- Radial symmetry of `fig1MultiquadricRbf` about `0`. -/
theorem isRadialAbout_fig1MultiquadricRbf : IsRadialAbout fig1MultiquadricRbf 0 :=
  isRadialAbout_multiquadricRbf 1 1 0

/-- Evenness of `fig1MultiquadricRbf`. -/
theorem even_fig1MultiquadricRbf : Function.Even fig1MultiquadricRbf :=
  even_multiquadricRbf_zero 1 1

/-- Smoothness (`ContDiff ℝ n`) of `fig1MultiquadricRbf`. -/
theorem contDiff_fig1MultiquadricRbf (n : WithTop ℕ∞) : ContDiff ℝ n fig1MultiquadricRbf :=
  contDiff_multiquadricRbf zero_le_one n

/-- Global convexity of `fig1MultiquadricRbf` on `ℝ`. -/
theorem convexOn_fig1MultiquadricRbf : ConvexOn ℝ Set.univ fig1MultiquadricRbf :=
  convexOn_multiquadricRbf zero_le_one zero_le_one

/-- V-cone lower bound `|x| ≤ fig1MultiquadricRbf x`. -/
theorem abs_le_fig1MultiquadricRbf (x : ℝ) : |x| ≤ fig1MultiquadricRbf x := by
  simpa [fig1MultiquadricRbf] using abs_sub_le_multiquadricRbf zero_le_one zero_le_one (μ := 0) x

/-- Right slant asymptote `fig1MultiquadricRbf x - x → 0` as `x → +∞`. -/
theorem tendsto_fig1MultiquadricRbf_sub_asymptote :
    Filter.Tendsto (fun x ↦ fig1MultiquadricRbf x - x) Filter.atTop (nhds 0) := by
  simpa [fig1MultiquadricRbf] using tendsto_multiquadricRbf_sub_asymptote 1 one_pos 0

/-- Left slant asymptote `fig1MultiquadricRbf x + x → 0` as `x → -∞`. -/
theorem tendsto_fig1MultiquadricRbf_sub_asymptote_atBot :
    Filter.Tendsto (fun x ↦ fig1MultiquadricRbf x + x) Filter.atBot (nhds 0) := by
  simpa [fig1MultiquadricRbf, sub_eq_add_neg] using
    tendsto_multiquadricRbf_sub_asymptote_atBot 1 one_pos 0

end Figure1Specializations

/-! ### Layerwise Feedforward Neural Networks -/

section LayerwiseChain

/-- A nonempty feedforward neural network chain where each affine layer `l` carries its own
scalar activation function `σ_l : ℝ → ℝ`. -/
inductive LayerwiseChain : ℕ → ℕ → Type
  /-- A single affine layer followed by coordinatewise activation `act`. -/
  | single {m n : ℕ} (layer : NeuralNetwork.AffineLayer m n) (act : ℝ → ℝ) : LayerwiseChain m n
  /-- Prepending an affine layer `head` and activation `act` before `tail`. -/
  | cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k) (act : ℝ → ℝ)
      (tail : LayerwiseChain k n) : LayerwiseChain m n

namespace LayerwiseChain

/-- Number of layers `L ≥ 1` in a `LayerwiseChain`. -/
@[expose] def length : {m n : ℕ} → LayerwiseChain m n → ℕ
  | _, _, single _ _ => 1
  | _, _, cons _ _ tail => tail.length + 1

@[simp, grind =] lemma length_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (act : ℝ → ℝ) : (single L act).length = 1 := rfl

@[simp, grind =] lemma length_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (act : ℝ → ℝ) (tail : LayerwiseChain k n) : (cons head act tail).length = tail.length + 1 :=
  rfl

/-- Total scalar parameter count `∑ l, outDim_l * (inDim_l + 1)` of a `LayerwiseChain`. -/
@[expose] def paramCount : {m n : ℕ} → LayerwiseChain m n → ℕ
  | _, _, single L _ => L.paramCount
  | _, _, cons head _ tail => head.paramCount + tail.paramCount

@[simp, grind =] lemma paramCount_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (act : ℝ → ℝ) : (single L act).paramCount = L.paramCount := rfl

@[simp, grind =] lemma paramCount_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (act : ℝ → ℝ) (tail : LayerwiseChain k n) :
    (cons head act tail).paramCount = head.paramCount + tail.paramCount := rfl

/-- Realization `ℝ^m → ℝ^n` of a `LayerwiseChain`, applying each layer's affine transformation
followed by its coordinatewise activation `NeuralNetwork.multidimAct act`. -/
@[expose] def realize : {m n : ℕ} → LayerwiseChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, single L act, x => NeuralNetwork.multidimAct act (L.eval x)
  | _, _, cons head act tail, x => tail.realize (NeuralNetwork.multidimAct act (head.eval x))

@[simp, grind =] lemma realize_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (act : ℝ → ℝ) (x : Fin m → ℝ) :
    (single L act).realize x = NeuralNetwork.multidimAct act (L.eval x) := rfl

@[simp, grind =] lemma realize_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (act : ℝ → ℝ) (tail : LayerwiseChain k n) (x : Fin m → ℝ) :
    (cons head act tail).realize x =
      tail.realize (NeuralNetwork.multidimAct act (head.eval x)) := rfl

/-- Construct a `LayerwiseChain` from a `NeuralNetwork.ANNChain` by assigning the same scalar
activation `a` to every layer (including the output layer). -/
@[expose] def uniform : {m n : ℕ} → NeuralNetwork.ANNChain m n → (ℝ → ℝ) → LayerwiseChain m n
  | _, _, .single L, a => single L a
  | _, _, .cons head tail, a => cons head a (uniform tail a)

@[simp, grind =] lemma uniform_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (a : ℝ → ℝ) : uniform (NeuralNetwork.ANNChain.single L) a = single L a := rfl

@[simp, grind =] lemma uniform_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (a : ℝ → ℝ) :
    uniform (NeuralNetwork.ANNChain.cons head tail) a = cons head a (uniform tail a) := rfl

@[simp, grind =] lemma length_uniform {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ) :
    (uniform c a).length = c.length := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] lemma paramCount_uniform {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (a : ℝ → ℝ) : (uniform c a).paramCount = c.paramCount := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ih]

/-- Realizing a uniformly activated `LayerwiseChain` equals applying `NeuralNetwork.multidimAct a`
to the `NeuralNetwork.ANNChain.realize` output. -/
theorem realize_uniform_eq_annChain {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (uniform c a).realize x = NeuralNetwork.multidimAct a (c.realize a x) := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
    simp only [uniform_cons, realize_cons, NeuralNetwork.ANNChain.realize_cons]
    exact ih (NeuralNetwork.multidimAct a (head.eval x))

end LayerwiseChain

end LayerwiseChain

/-! ### Serialized RBF-iPINN Architecture, Nonnegativity, Symmetry, and Smoothness -/

section NonnegativityAndHelpers

/-- Predicate asserting that every weight and bias entry of an affine layer is nonnegative. -/
@[expose] def IsNonnegAffineLayer {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : Prop :=
  (∀ i j, 0 ≤ L.weight i j) ∧ (∀ i, 0 ≤ L.bias i)

lemma isNonnegAffineLayer_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    IsNonnegAffineLayer L ↔ (∀ i j, 0 ≤ L.weight i j) ∧ (∀ i, 0 ≤ L.bias i) :=
  Iff.rfl

/-- Predicate asserting that every affine layer in an `ANNChain` has nonnegative weights and
biases. -/
@[expose] def IsNonnegANNChain : {m n : ℕ} → NeuralNetwork.ANNChain m n → Prop
  | _, _, .single L => IsNonnegAffineLayer L
  | _, _, .cons head tail => IsNonnegAffineLayer head ∧ IsNonnegANNChain tail

@[simp, grind =] lemma isNonnegANNChain_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    IsNonnegANNChain (NeuralNetwork.ANNChain.single L) ↔ IsNonnegAffineLayer L := Iff.rfl

@[simp, grind =] lemma isNonnegANNChain_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    IsNonnegANNChain (NeuralNetwork.ANNChain.cons head tail) ↔
      IsNonnegAffineLayer head ∧ IsNonnegANNChain tail := Iff.rfl

private lemma eval_nonneg_of_isNonnegAffineLayer {m n : ℕ}
    {L : NeuralNetwork.AffineLayer m n} (hL : IsNonnegAffineLayer L)
    {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n) : 0 ≤ L.eval x i := by
  rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hL.1 i j) (hx j)) (hL.2 i)

private lemma realize_relu_nonneg_of_isNonnegANNChain {m n : ℕ}
    {c : NeuralNetwork.ANNChain m n} (hc : IsNonnegANNChain c)
    {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n) :
    0 ≤ c.realize NeuralNetwork.relu x i := by
  induction c with
  | single L => exact eval_nonneg_of_isNonnegAffineLayer hc hx i
  | cons head tail ih =>
    rw [NeuralNetwork.ANNChain.realize_cons]
    refine ih hc.2 (fun k ↦ ?_) i
    rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def]
    exact le_max_right _ _

private lemma realize_eq_of_head_eval_eq {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ) {u v : Fin m → ℝ}
    (h : ∀ i : Fin (c.dimAt 1),
      (∑ r : Fin m, (c.layerAt 0).weight i r * u r) + (c.layerAt 0).bias i =
        (∑ r : Fin m, (c.layerAt 0).weight i r * v r) + (c.layerAt 0).bias i) :
    c.realize a u = c.realize a v := by
  cases c with
  | single L => ext i; exact h i
  | cons head tail =>
    simp only [NeuralNetwork.ANNChain.realize_cons]
    congr 1; ext i; exact congrArg a (h i)

private def pairFinEquiv {w k : ℕ} (hw : w = 2 * k) : Fin k × Fin 2 ≃ Fin w where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by ext <;> simp <;> omega
  right_inv i := by ext; simp; omega

private lemma sum_fin_eq_sum_pairs {w k : ℕ} (hw : w = 2 * k) (f : Fin w → ℝ) :
    ∑ i : Fin w, f i =
      ∑ j : Fin k, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  rw [← (pairFinEquiv hw).sum_comp f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]; rfl

end NonnegativityAndHelpers

section RbfKernelBranchSection

/-- Spatial kernel branch of the RBF-iPINN: a single input `x : ℝ` enters an affine layer
`1 → width` activated coordinatewise by a radial basis function `σRbf`, followed by a
ReLU-activated MLP `width → 1`. -/
@[ext]
structure RbfKernelBranch where
  /-- Width of the first (RBF-activated) layer. -/
  width : ℕ
  /-- First affine layer mapping `ℝ¹` to `ℝ^width`. -/
  rbfLayer : NeuralNetwork.AffineLayer 1 width
  /-- Subsequent ReLU-activated feedforward chain mapping `ℝ^width` to `ℝ¹`. -/
  reluChain : NeuralNetwork.ANNChain width 1

namespace RbfKernelBranch

/-- Scalar evaluation `x ↦ C(x)` of an `RbfKernelBranch` with first-layer activation `σRbf`. -/
@[expose] def eval (net : RbfKernelBranch) (σRbf : ℝ → ℝ) (x : ℝ) : ℝ :=
  net.reluChain.realize NeuralNetwork.relu
    (NeuralNetwork.multidimAct σRbf (net.rbfLayer.eval fun _ ↦ x)) 0

lemma eval_def (net : RbfKernelBranch) (σRbf : ℝ → ℝ) (x : ℝ) :
    net.eval σRbf x =
      net.reluChain.realize NeuralNetwork.relu
        (NeuralNetwork.multidimAct σRbf (net.rbfLayer.eval fun _ ↦ x)) 0 := rfl

/-- Total trainable scalar parameter count of `RbfKernelBranch`. -/
@[expose] def paramCount (net : RbfKernelBranch) : ℕ :=
  net.rbfLayer.paramCount + net.reluChain.paramCount

@[simp, grind =] lemma paramCount_eq (net : RbfKernelBranch) :
    net.paramCount = net.rbfLayer.paramCount + net.reluChain.paramCount := rfl

/-- Paper architectural specification for the kernel branch: width `20` in the RBF layer
followed by `8` ReLU hidden layers of `20` neurons each. -/
@[expose] def IsPaperArch (net : RbfKernelBranch) : Prop :=
  net.width = 20 ∧ net.reluChain.hiddenLength = 8 ∧ ∀ d ∈ net.reluChain.hiddenDim, d = 20

lemma isPaperArch_def (net : RbfKernelBranch) :
    net.IsPaperArch ↔
      net.width = 20 ∧ net.reluChain.hiddenLength = 8 ∧ ∀ d ∈ net.reluChain.hiddenDim, d = 20 :=
  by rfl

/-- Nonnegativity of the learned kernel `C(x) ≥ 0`: if `σRbf` is globally nonnegative and every
affine layer in `net.reluChain` has nonnegative weights and biases, then `net.eval σRbf x ≥ 0`. -/
theorem eval_nonneg (net : RbfKernelBranch) {σRbf : ℝ → ℝ} (hσ : ∀ z, 0 ≤ σRbf z)
    (hchain : IsNonnegANNChain net.reluChain) (x : ℝ) : 0 ≤ net.eval σRbf x := by
  rw [eval_def]
  exact realize_relu_nonneg_of_isNonnegANNChain (c := net.reluChain) hchain (fun i ↦ hσ _) 0

/-- Symmetry of the learned kernel under zero RBF-layer bias: if `net.rbfLayer.bias = 0` and
`σRbf` is an even function, then `net.eval σRbf` is an even function on `ℝ`. -/
theorem eval_even_of_zero_bias (net : RbfKernelBranch) {σRbf : ℝ → ℝ}
    (hσ : Function.Even σRbf) (hb : net.rbfLayer.bias = 0) :
    Function.Even (net.eval σRbf) := by
  intro x
  rw [eval_def, eval_def]
  have hvec :
      NeuralNetwork.multidimAct σRbf (net.rbfLayer.eval fun _ ↦ -x) =
        NeuralNetwork.multidimAct σRbf (net.rbfLayer.eval fun _ ↦ x) := by
    ext i
    simp only [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, hb, Pi.zero_apply, add_zero, mul_neg]
    exact hσ _
  rw [hvec]

private lemma eval_even_of_paired_swap (net : RbfKernelBranch) (σRbf : ℝ → ℝ)
    {k : ℕ} (hw : net.width = 2 * k)
    (hswap : ∀ (x : ℝ) (j : Fin k),
      σRbf (net.rbfLayer.eval (fun _ ↦ -x) ⟨2 * j.val, by omega⟩) =
        σRbf (net.rbfLayer.eval (fun _ ↦ x) ⟨2 * j.val + 1, by omega⟩) ∧
      σRbf (net.rbfLayer.eval (fun _ ↦ -x) ⟨2 * j.val + 1, by omega⟩) =
        σRbf (net.rbfLayer.eval (fun _ ↦ x) ⟨2 * j.val, by omega⟩))
    (hrelu_pair : ∀ (i : Fin (net.reluChain.dimAt 1)) (j : Fin k),
      (net.reluChain.layerAt 0).weight i ((⟨2 * j.val, by omega⟩ : Fin net.width).cast rfl) =
        (net.reluChain.layerAt 0).weight i
          ((⟨2 * j.val + 1, by omega⟩ : Fin net.width).cast rfl)) :
    Function.Even (net.eval σRbf) := by
  intro x
  rw [eval_def, eval_def]
  refine congrArg (fun v : Fin 1 → ℝ ↦ v 0)
    (realize_eq_of_head_eval_eq net.reluChain NeuralNetwork.relu fun i ↦ ?_)
  refine congrArg (· + (net.reluChain.layerAt 0).bias i) ?_
  rw [sum_fin_eq_sum_pairs hw, sum_fin_eq_sum_pairs hw]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨hs₁, hs₂⟩ := hswap x j
  let w0 : ℝ := (net.reluChain.layerAt 0).weight i
    ((⟨2 * j.val, by omega⟩ : Fin net.width).cast rfl)
  let w1 : ℝ := (net.reluChain.layerAt 0).weight i
    ((⟨2 * j.val + 1, by omega⟩ : Fin net.width).cast rfl)
  have hp : w0 = w1 := hrelu_pair i j
  simp only [NeuralNetwork.multidimAct_apply]
  rw [hs₁, hs₂]
  change w0 * σRbf (net.rbfLayer.eval (fun _ ↦ x) ⟨2 * j.val + 1, by omega⟩) +
      w1 * σRbf (net.rbfLayer.eval (fun _ ↦ x) ⟨2 * j.val, by omega⟩) =
    w0 * σRbf (net.rbfLayer.eval (fun _ ↦ x) ⟨2 * j.val, by omega⟩) +
      w1 * σRbf (net.rbfLayer.eval (fun _ ↦ x) ⟨2 * j.val + 1, by omega⟩)
  rw [hp]; ring

/-- Symmetry of the learned kernel via paired RBF neurons `(2j, 2j+1)` with opposite input
weights (`w_{2j+1} = -w_{2j}`), matched biases (`b_{2j} = b_{2j+1}`, such as `b_{2j} = b_{2j+1} = μ`
for `μ > 0`), and equal readout weights into the first ReLU layer. -/
theorem eval_even_of_paired_centers (net : RbfKernelBranch) (σRbf : ℝ → ℝ)
    {k : ℕ} (hw : net.width = 2 * k)
    (hw_opp : ∀ j : Fin k,
      net.rbfLayer.weight ⟨2 * j.val + 1, by omega⟩ 0 =
        -net.rbfLayer.weight ⟨2 * j.val, by omega⟩ 0)
    (hb_eq : ∀ j : Fin k,
      net.rbfLayer.bias ⟨2 * j.val, by omega⟩ =
        net.rbfLayer.bias ⟨2 * j.val + 1, by omega⟩)
    (hrelu_pair : ∀ (i : Fin (net.reluChain.dimAt 1)) (j : Fin k),
      (net.reluChain.layerAt 0).weight i ((⟨2 * j.val, by omega⟩ : Fin net.width).cast rfl) =
        (net.reluChain.layerAt 0).weight i
          ((⟨2 * j.val + 1, by omega⟩ : Fin net.width).cast rfl)) :
    Function.Even (net.eval σRbf) := by
  refine eval_even_of_paired_swap net σRbf hw (fun x j ↦ ?_) hrelu_pair
  simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  rw [hw_opp j, hb_eq j]
  constructor <;> exact congrArg σRbf (by ring)

/-- Symmetry of the learned kernel via paired RBF neurons `(2j, 2j+1)` with equal input weights,
biases symmetric around center `μ` (`b_{2j} + b_{2j+1} = 2 * μ`), radial activation
`IsRadialAbout σRbf μ`, and equal readout weights into the first ReLU layer. -/
theorem eval_even_of_radial_paired_biases (net : RbfKernelBranch) {σRbf : ℝ → ℝ} {μ : ℝ}
    (hσ : IsRadialAbout σRbf μ) {k : ℕ} (hw : net.width = 2 * k)
    (hw_eq : ∀ j : Fin k,
      net.rbfLayer.weight ⟨2 * j.val + 1, by omega⟩ 0 =
        net.rbfLayer.weight ⟨2 * j.val, by omega⟩ 0)
    (hb_symm : ∀ j : Fin k,
      net.rbfLayer.bias ⟨2 * j.val, by omega⟩ +
        net.rbfLayer.bias ⟨2 * j.val + 1, by omega⟩ = 2 * μ)
    (hrelu_pair : ∀ (i : Fin (net.reluChain.dimAt 1)) (j : Fin k),
      (net.reluChain.layerAt 0).weight i ((⟨2 * j.val, by omega⟩ : Fin net.width).cast rfl) =
        (net.reluChain.layerAt 0).weight i
          ((⟨2 * j.val + 1, by omega⟩ : Fin net.width).cast rfl)) :
    Function.Even (net.eval σRbf) := by
  refine eval_even_of_paired_swap net σRbf hw (fun x j ↦ ?_) hrelu_pair
  have hlin : ∀ (a b : Fin net.width),
      net.rbfLayer.weight a 0 = net.rbfLayer.weight b 0 →
      net.rbfLayer.bias a + net.rbfLayer.bias b = 2 * μ →
      net.rbfLayer.eval (fun _ ↦ -x) a - μ = -(net.rbfLayer.eval (fun _ ↦ x) b - μ) := by
    intro a b hab hbb
    simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    rw [hab]; linear_combination hbb
  have he1 := hlin ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ (hw_eq j).symm (hb_symm j)
  have he2 := hlin ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ (hw_eq j)
    ((add_comm _ _).trans (hb_symm j))
  exact ⟨hσ _ _ (by simp only [Real.norm_eq_abs, he1, abs_neg]),
    hσ _ _ (by simp only [Real.norm_eq_abs, he2, abs_neg])⟩

end RbfKernelBranch

end RbfKernelBranchSection

section RbfIpinnNetSection

/-- Serialized RBF-iPINN architecture: a spatial kernel branch `kernelBranch : RbfKernelBranch`
computing `C(x)` whose scalar output is concatenated with time `t` and fed into a
sigmoid-activated spatiotemporal solution branch `solChain : NeuralNetwork.ANNChain 2 1`. -/
@[ext]
structure RbfIpinnNet where
  /-- Spatial kernel subnetwork computing `C(x)`. -/
  kernelBranch : RbfKernelBranch
  /-- Spatiotemporal solution subnetwork mapping `(C(x), t)` to `θ(x, t)`. -/
  solChain : NeuralNetwork.ANNChain 2 1

namespace RbfIpinnNet

/-- Evaluate the spatial kernel branch `x ↦ C(x)`. -/
@[expose] def evalKernel (net : RbfIpinnNet) (σRbf : ℝ → ℝ) (x : ℝ) : ℝ :=
  net.kernelBranch.eval σRbf x

@[simp, grind =] lemma evalKernel_eq (net : RbfIpinnNet) (σRbf : ℝ → ℝ) (x : ℝ) :
    net.evalKernel σRbf x = net.kernelBranch.eval σRbf x := rfl

/-- Evaluate the spatiotemporal solution branch `(x, t) ↦ θ(x, t)` by concatenating
`(net.evalKernel σRbf x, t)` into `net.solChain.realize Real.sigmoid`. -/
@[expose] noncomputable def evalSol (net : RbfIpinnNet) (σRbf : ℝ → ℝ) (x t : ℝ) : ℝ :=
  net.solChain.realize Real.sigmoid ![net.evalKernel σRbf x, t] 0

lemma evalSol_def (net : RbfIpinnNet) (σRbf : ℝ → ℝ) (x t : ℝ) :
    net.evalSol σRbf x t = net.solChain.realize Real.sigmoid ![net.evalKernel σRbf x, t] 0 := rfl

/-- Overall serialized RBF-iPINN output `(C(x), θ(x, t))`. -/
@[expose] noncomputable def eval (net : RbfIpinnNet) (σRbf : ℝ → ℝ) (x t : ℝ) : ℝ × ℝ :=
  (net.evalKernel σRbf x, net.evalSol σRbf x t)

@[simp, grind =] lemma eval_fst (net : RbfIpinnNet) (σRbf : ℝ → ℝ) (x t : ℝ) :
    (net.eval σRbf x t).1 = net.evalKernel σRbf x := rfl

@[simp, grind =] lemma eval_snd (net : RbfIpinnNet) (σRbf : ℝ → ℝ) (x t : ℝ) :
    (net.eval σRbf x t).2 = net.evalSol σRbf x t := rfl

/-- Total trainable scalar parameter count across both branches of `RbfIpinnNet`. -/
@[expose] def paramCount (net : RbfIpinnNet) : ℕ :=
  net.kernelBranch.paramCount + net.solChain.paramCount

@[simp, grind =] lemma paramCount_eq (net : RbfIpinnNet) :
    net.paramCount = net.kernelBranch.paramCount + net.solChain.paramCount := rfl

/-- Paper architectural specification for the full serialized RBF-iPINN: the kernel branch has
RBF width `20` and `8` ReLU hidden layers of width `20`, and the solution branch has `8`
sigmoid hidden layers of width `20`. -/
@[expose] def IsPaperArch (net : RbfIpinnNet) : Prop :=
  net.kernelBranch.IsPaperArch ∧
    net.solChain.hiddenLength = 8 ∧ ∀ d ∈ net.solChain.hiddenDim, d = 20

lemma isPaperArch_def (net : RbfIpinnNet) :
    net.IsPaperArch ↔
      net.kernelBranch.IsPaperArch ∧
        net.solChain.hiddenLength = 8 ∧ ∀ d ∈ net.solChain.hiddenDim, d = 20 :=
  by rfl

/-- For every fixed spatial coordinate `x`, the solution branch `t ↦ net.evalSol σRbf x t` is
`ContDiff ℝ n` for every regularity order `n : WithTop ℕ∞` (including `n = ⊤`), because the
spatial branch is constant in `t` and `net.solChain` uses the smooth `Real.sigmoid` activation. -/
theorem contDiff_evalSol_in_time (net : RbfIpinnNet) (σRbf : ℝ → ℝ) (x : ℝ)
    (n : WithTop ℕ∞) : ContDiff ℝ n (fun t ↦ net.evalSol σRbf x t) := by
  change ContDiff ℝ n fun t : ℝ ↦ net.solChain.realize Real.sigmoid ![net.evalKernel σRbf x, t] 0
  have hin : ContDiff ℝ n fun t : ℝ ↦ ![net.evalKernel σRbf x, t] := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id
  have hsol : ContDiff ℝ n (net.solChain.realize Real.sigmoid) :=
    NeuralNetwork.ANNChain.contDiff_realize net.solChain NeuralNetwork.contDiff_sigmoid'
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (hsol.comp hin)

/-- Joint `C⁰` regularity of `net.evalSol σRbf` in `(x, t) : ℝ × ℝ` whenever `σRbf` is `C⁰`
(continuous), reflecting the ReLU hidden layers in the spatial kernel branch and sigmoid
hidden layers in the solution branch. -/
theorem contDiff_evalSol (net : RbfIpinnNet) {σRbf : ℝ → ℝ} (hσ : ContDiff ℝ 0 σRbf) :
    ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ net.evalSol σRbf p.1 p.2) := by
  have hrbf : ContDiff ℝ 0 fun x : ℝ ↦
      NeuralNetwork.multidimAct σRbf (net.kernelBranch.rbfLayer.eval fun _ ↦ x) := by
    refine contDiff_pi.mpr fun i ↦ hσ.comp ?_
    change ContDiff ℝ 0 fun x : ℝ ↦
      (∑ j : Fin 1, net.kernelBranch.rbfLayer.weight i j * x) + net.kernelBranch.rbfLayer.bias i
    exact (ContDiff.sum fun _ _ ↦ contDiff_const.mul contDiff_id).add contDiff_const
  have hrelu : ContDiff ℝ 0 (net.kernelBranch.reluChain.realize NeuralNetwork.relu) :=
    NeuralNetwork.ANNChain.contDiff_realize net.kernelBranch.reluChain
      (contDiff_zero.mpr NeuralNetwork.continuous_relu)
  have hker : ContDiff ℝ 0 (net.evalKernel σRbf) :=
    (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (hrelu.comp hrbf)
  have hin : ContDiff ℝ 0 fun p : ℝ × ℝ ↦ ![net.evalKernel σRbf p.1, p.2] := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hker.comp contDiff_fst
    · exact contDiff_snd
  have hsol : ContDiff ℝ 0 (net.solChain.realize Real.sigmoid) :=
    NeuralNetwork.ANNChain.contDiff_realize net.solChain NeuralNetwork.contDiff_sigmoid'
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (hsol.comp hin)

end RbfIpinnNet

end RbfIpinnNetSection

/-! ### Non-Degenerate Intended-Domain Witness (`6442` Parameters) -/

section PaperWitness

/-- Construct an `ANNChain` with `k` identical hidden affine layers `L : AffineLayer d d`
followed by output layer `outLayer : AffineLayer d outDim`. -/
@[expose] def uniformHiddenChain (d outDim : ℕ)
    (L : NeuralNetwork.AffineLayer d d) (outLayer : NeuralNetwork.AffineLayer d outDim) :
    ℕ → NeuralNetwork.ANNChain d outDim
  | 0 => NeuralNetwork.ANNChain.single outLayer
  | k + 1 => NeuralNetwork.ANNChain.cons L (uniformHiddenChain d outDim L outLayer k)

@[simp] lemma uniformHiddenChain_zero (d outDim : ℕ)
    (L : NeuralNetwork.AffineLayer d d) (outLayer : NeuralNetwork.AffineLayer d outDim) :
    uniformHiddenChain d outDim L outLayer 0 = NeuralNetwork.ANNChain.single outLayer := rfl

@[simp] lemma uniformHiddenChain_succ (d outDim : ℕ)
    (L : NeuralNetwork.AffineLayer d d) (outLayer : NeuralNetwork.AffineLayer d outDim) (k : ℕ) :
    uniformHiddenChain d outDim L outLayer (k + 1) =
      NeuralNetwork.ANNChain.cons L (uniformHiddenChain d outDim L outLayer k) := rfl

/-- Total layer count of `uniformHiddenChain d outDim L outLayer k` is `k + 1`. -/
lemma length_uniformHiddenChain (d outDim : ℕ)
    (L : NeuralNetwork.AffineLayer d d) (outLayer : NeuralNetwork.AffineLayer d outDim) (k : ℕ) :
    (uniformHiddenChain d outDim L outLayer k).length = k + 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [uniformHiddenChain_succ, NeuralNetwork.ANNChain.length_cons, ih]

@[simp] lemma hiddenLength_uniformHiddenChain (d outDim : ℕ)
    (L : NeuralNetwork.AffineLayer d d) (outLayer : NeuralNetwork.AffineLayer d outDim) (k : ℕ) :
    (uniformHiddenChain d outDim L outLayer k).hiddenLength = k := by
  rw [NeuralNetwork.ANNChain.hiddenLength_def, length_uniformHiddenChain]
  omega

private lemma dims_uniformHiddenChain (d outDim : ℕ)
    (L : NeuralNetwork.AffineLayer d d) (outLayer : NeuralNetwork.AffineLayer d outDim) (k : ℕ) :
    (uniformHiddenChain d outDim L outLayer k).dims = List.replicate (k + 1) d ++ [outDim] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [uniformHiddenChain_succ, NeuralNetwork.ANNChain.dims_cons, ih, List.replicate_succ]
    rfl

/-- Every hidden layer width of `uniformHiddenChain d outDim L outLayer k` equals `d`. -/
lemma mem_hiddenDim_uniformHiddenChain (d outDim : ℕ)
    (L : NeuralNetwork.AffineLayer d d) (outLayer : NeuralNetwork.AffineLayer d outDim) (k : ℕ) :
    ∀ m ∈ (uniformHiddenChain d outDim L outLayer k).hiddenDim, m = d := by
  intro m hm
  rw [NeuralNetwork.ANNChain.hiddenDim_def, dims_uniformHiddenChain, List.replicate_succ,
    List.cons_append, List.tail_cons, List.dropLast_append_of_ne_nil (by simp),
    List.dropLast_singleton, List.append_nil, List.mem_replicate] at hm
  exact hm.2

private lemma paramCount_uniformHiddenChain (d outDim : ℕ)
    (L : NeuralNetwork.AffineLayer d d) (outLayer : NeuralNetwork.AffineLayer d outDim) (k : ℕ) :
    (uniformHiddenChain d outDim L outLayer k).paramCount =
      k * L.paramCount + outLayer.paramCount := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [uniformHiddenChain_succ, NeuralNetwork.ANNChain.paramCount_cons,
      ← NeuralNetwork.AffineLayer.paramCount_eq L, ih]
    ring

/-- Constant-entry affine layer `m → n` with all weights equal to `w` and biases equal to `b`. -/
@[expose] def constLayer (m n : ℕ) (w b : ℝ) : NeuralNetwork.AffineLayer m n :=
  ⟨Matrix.of fun _ _ ↦ w, fun _ ↦ b⟩

@[simp] lemma constLayer_weight (m n : ℕ) (w b : ℝ) (i : Fin n) (j : Fin m) :
    (constLayer m n w b).weight i j = w := rfl

@[simp] lemma constLayer_bias (m n : ℕ) (w b : ℝ) (i : Fin n) :
    (constLayer m n w b).bias i = b := rfl

/-- First-layer affine map `1 → 20` with paired opposite weights `±(j + 1)` and unit bias `1`. -/
@[expose] noncomputable def paperRbfLayer : NeuralNetwork.AffineLayer 1 20 where
  weight := Matrix.of fun i _ ↦
    if i.val % 2 = 0 then ((i.val / 2 : ℕ) : ℝ) + 1 else -(((i.val / 2 : ℕ) : ℝ) + 1)
  bias := fun _ ↦ 1

@[simp] lemma paperRbfLayer_weight_zero :
    paperRbfLayer.weight 0 0 = 1 := by
  simp [paperRbfLayer]

private lemma isNonnegANNChain_uniformHiddenChain (d k : ℕ) :
    IsNonnegANNChain (uniformHiddenChain d 1 (constLayer d d 1 0) (constLayer d 1 1 0) k) := by
  induction k with
  | zero => exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
  | succ k ih => exact ⟨⟨fun _ _ ↦ zero_le_one, fun _ ↦ le_rfl⟩, ih⟩

private lemma realize_relu_pos_uniformHiddenChain (d : ℕ) [NeZero d] (k : ℕ)
    {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    0 < (uniformHiddenChain d 1 (constLayer d d 1 0) (constLayer d 1 1 0) k).realize
      NeuralNetwork.relu v 0 := by
  induction k generalizing v with
  | zero =>
    simp only [uniformHiddenChain_zero, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, constLayer, Matrix.mulVec, dotProduct,
      Matrix.of_apply, one_mul, add_zero]
    exact Finset.sum_pos (fun j _ ↦ hv j) Finset.univ_nonempty
  | succ k ih =>
    rw [uniformHiddenChain_succ, NeuralNetwork.ANNChain.realize_cons]
    refine ih fun i ↦ ?_
    simp only [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
      constLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, add_zero,
      NeuralNetwork.relu_def]
    exact lt_max_of_lt_left (Finset.sum_pos (fun j _ ↦ hv j) Finset.univ_nonempty)

/-- Canonical non-degenerate intended-domain witness of the serialized RBF-iPINN matching the
paper's exact dimensions (`1 → 20 → 20^8 → 1` concatenated with `t` into `2 → 20^8 → 1`),
with paired neurons of weights `±(j + 1)` and center bias `μ = 1 > 0`. -/
@[expose] noncomputable def paperDefaultRbfIpinn : RbfIpinnNet where
  kernelBranch :=
    { width := 20
      rbfLayer := paperRbfLayer
      reluChain := uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 8 }
  solChain :=
    NeuralNetwork.ANNChain.cons (constLayer 2 20 1 0)
      (uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 7)

@[simp] lemma paperDefaultRbfIpinn_kernelBranch_rbfLayer :
    paperDefaultRbfIpinn.kernelBranch.rbfLayer = paperRbfLayer := rfl

/-- `paperDefaultRbfIpinn` satisfies the full architectural specification `IsPaperArch`. -/
theorem paperDefaultRbfIpinn_isPaperArch : paperDefaultRbfIpinn.IsPaperArch := by
  refine ⟨⟨rfl, ?_, mem_hiddenDim_uniformHiddenChain 20 1 _ _ 8⟩, ?_,
    mem_hiddenDim_uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 8⟩
  · rw [NeuralNetwork.ANNChain.hiddenLength_def]
    exact congrArg (· - 1) (length_uniformHiddenChain 20 1 _ _ 8)
  · change (NeuralNetwork.ANNChain.cons (constLayer 2 20 1 0)
      (uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 7)).hiddenLength = 8
    rw [NeuralNetwork.ANNChain.hiddenLength_cons, length_uniformHiddenChain]

/-- `paperDefaultRbfIpinn` has `6442` scalar trainable parameters:
`20*(1+1) + (8*20*(20+1) + 1*(20+1)) + (20*(2+1) + 7*20*(20+1) + 1*(20+1)) = 6442`. -/
theorem paperDefaultRbfIpinn_paramCount : paperDefaultRbfIpinn.paramCount = 6442 := by
  rw [RbfIpinnNet.paramCount_eq, RbfKernelBranch.paramCount_eq]
  change paperRbfLayer.paramCount +
      (uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 8).paramCount +
      (NeuralNetwork.ANNChain.cons (constLayer 2 20 1 0)
        (uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 7)).paramCount =
      6442
  rw [NeuralNetwork.ANNChain.paramCount_cons, paramCount_uniformHiddenChain,
    paramCount_uniformHiddenChain]
  simp [paperRbfLayer, constLayer]

/-- For every nonnegative RBF activation `σRbf`, `paperDefaultRbfIpinn` yields a nonnegative
peridynamic kernel `C(x) ≥ 0`. -/
theorem paperDefaultRbfIpinn_evalKernel_nonneg {σRbf : ℝ → ℝ} (hσ : ∀ z, 0 ≤ σRbf z) (x : ℝ) :
    0 ≤ paperDefaultRbfIpinn.evalKernel σRbf x :=
  paperDefaultRbfIpinn.kernelBranch.eval_nonneg hσ (isNonnegANNChain_uniformHiddenChain 20 8) x

/-- For every strictly positive RBF activation `σRbf` (including `invQuadRbf` and `multiquadricRbf`
with `ρ > 0, γ ≥ 0`), `paperDefaultRbfIpinn` produces a strictly positive kernel everywhere. -/
theorem paperDefaultRbfIpinn_evalKernel_pos {σRbf : ℝ → ℝ} (hσ : ∀ z, 0 < σRbf z) (x : ℝ) :
    0 < paperDefaultRbfIpinn.evalKernel σRbf x := by
  rw [RbfIpinnNet.evalKernel_eq, RbfKernelBranch.eval_def]
  exact realize_relu_pos_uniformHiddenChain 20 8 fun i ↦ hσ _

/-- For every RBF activation `σRbf` (in particular `invQuadRbf ρ γ μ` and `multiquadricRbf ρ γ μ`
with `ρ, γ, μ > 0`), `paperDefaultRbfIpinn` produces an exact even peridynamic kernel
`C(-x) = C(x)`. -/
theorem paperDefaultRbfIpinn_evalKernel_even (σRbf : ℝ → ℝ) :
    Function.Even (paperDefaultRbfIpinn.evalKernel σRbf) := by
  refine paperDefaultRbfIpinn.kernelBranch.eval_even_of_paired_centers σRbf (k := 10) rfl
    (fun j ↦ ?_) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have hj : j.val < 10 := j.isLt
  have hmod1 : (2 * j.val + 1) % 2 = 1 := by omega
  have hmod0 : (2 * j.val) % 2 = 0 := by omega
  have hdiv1 : (2 * j.val + 1) / 2 = j.val := by omega
  have hdiv0 : (2 * j.val) / 2 = j.val := by omega
  simp only [paperDefaultRbfIpinn, paperRbfLayer, Matrix.of_apply]
  rw [hmod1, hmod0, hdiv1, hdiv0]; simp

/-- All-positive first-layer affine map `1 → 20` with paired equal weights `(j + 1)` and unit
bias `1`, realizing the nonnegative-parameter constraint of `peridynamicPinn.tex:299`. -/
@[expose] noncomputable def paperNonnegRbfLayer : NeuralNetwork.AffineLayer 1 20 where
  weight := Matrix.of fun i _ ↦ ((i.val / 2 : ℕ) : ℝ) + 1
  bias := fun _ ↦ 1

lemma paperNonnegRbfLayer_isNonneg : IsNonnegAffineLayer paperNonnegRbfLayer := by
  refine ⟨fun i j ↦ ?_, fun i ↦ zero_le_one⟩
  simp only [paperNonnegRbfLayer, Matrix.of_apply]
  positivity

/-- Canonical `6442`-parameter witness of `RbfIpinnNet` whose trainable weights and biases across
*all* layers (including the RBF layer) are nonnegative, matching `peridynamicPinn.tex:299`. -/
@[expose] noncomputable def paperNonnegRbfIpinn : RbfIpinnNet where
  kernelBranch :=
    { width := 20
      rbfLayer := paperNonnegRbfLayer
      reluChain := uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 8 }
  solChain :=
    NeuralNetwork.ANNChain.cons (constLayer 2 20 1 0)
      (uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 7)

/-- `paperNonnegRbfIpinn` satisfies `IsPaperArch`. -/
theorem paperNonnegRbfIpinn_isPaperArch : paperNonnegRbfIpinn.IsPaperArch := by
  refine ⟨⟨rfl, ?_, mem_hiddenDim_uniformHiddenChain 20 1 _ _ 8⟩, ?_,
    mem_hiddenDim_uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 8⟩
  · rw [NeuralNetwork.ANNChain.hiddenLength_def]
    exact congrArg (· - 1) (length_uniformHiddenChain 20 1 _ _ 8)
  · change (NeuralNetwork.ANNChain.cons (constLayer 2 20 1 0)
      (uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 7)).hiddenLength = 8
    rw [NeuralNetwork.ANNChain.hiddenLength_cons, length_uniformHiddenChain]

/-- `paperNonnegRbfIpinn` has `6442` trainable parameters. -/
theorem paperNonnegRbfIpinn_paramCount : paperNonnegRbfIpinn.paramCount = 6442 := by
  rw [RbfIpinnNet.paramCount_eq, RbfKernelBranch.paramCount_eq]
  change paperNonnegRbfLayer.paramCount +
      (uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 8).paramCount +
      (NeuralNetwork.ANNChain.cons (constLayer 2 20 1 0)
        (uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 7)).paramCount =
      6442
  rw [NeuralNetwork.ANNChain.paramCount_cons, paramCount_uniformHiddenChain,
    paramCount_uniformHiddenChain]
  simp [paperNonnegRbfLayer, constLayer]

/-- Every weight and bias across all layers of `paperNonnegRbfIpinn` is nonnegative. -/
theorem paperNonnegRbfIpinn_isNonneg :
    IsNonnegAffineLayer paperNonnegRbfIpinn.kernelBranch.rbfLayer ∧
      IsNonnegANNChain paperNonnegRbfIpinn.kernelBranch.reluChain ∧
      IsNonnegANNChain paperNonnegRbfIpinn.solChain :=
  ⟨paperNonnegRbfLayer_isNonneg, isNonnegANNChain_uniformHiddenChain 20 8,
    ⟨⟨fun _ _ ↦ zero_le_one, fun _ ↦ le_rfl⟩, isNonnegANNChain_uniformHiddenChain 20 7⟩⟩

/-- For every strictly positive RBF activation `σRbf`, `paperNonnegRbfIpinn` produces a strictly
positive kernel everywhere. -/
theorem paperNonnegRbfIpinn_evalKernel_pos {σRbf : ℝ → ℝ} (hσ : ∀ z, 0 < σRbf z) (x : ℝ) :
    0 < paperNonnegRbfIpinn.evalKernel σRbf x := by
  rw [RbfIpinnNet.evalKernel_eq, RbfKernelBranch.eval_def]
  exact realize_relu_pos_uniformHiddenChain 20 8 fun i ↦ hσ _

/-- For every RBF activation radial about `μ = 1` (in particular `invQuadRbf ρ γ 1` and
`multiquadricRbf ρ γ 1`), the all-nonnegative network `paperNonnegRbfIpinn` produces an exact even
peridynamic kernel `C(-x) = C(x)`. -/
theorem paperNonnegRbfIpinn_evalKernel_even_of_isRadialAbout {σRbf : ℝ → ℝ}
    (hσ : IsRadialAbout σRbf 1) :
    Function.Even (paperNonnegRbfIpinn.evalKernel σRbf) := by
  refine paperNonnegRbfIpinn.kernelBranch.eval_even_of_radial_paired_biases hσ (k := 10) rfl
    (fun j ↦ ?_) (fun _ ↦ ?_) (fun _ _ ↦ rfl)
  · have hj : j.val < 10 := j.isLt
    have hdiv1 : (2 * j.val + 1) / 2 = j.val := by omega
    have hdiv0 : (2 * j.val) / 2 = j.val := by omega
    simp only [paperNonnegRbfIpinn, paperNonnegRbfLayer, Matrix.of_apply]
    rw [hdiv1, hdiv0]
  · simp [paperNonnegRbfIpinn, paperNonnegRbfLayer]; ring

end PaperWitness

end Papers.arxiv_2312_11316
