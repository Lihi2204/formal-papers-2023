module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Karapetyants, "A fast continuous
   time approach for non-smooth convex optimization using Tikhonov regularization technique",
   arXiv:2303.09980 (v1), https://arxiv.org/abs/2303.09980. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.LipschitzCurve
public import PaperLib.Optimization.VariationalAnalysis.MoreauParameterCalculus

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and Standing Identities for `arXiv:2303.09980v1`

This module defines the canonical Hilbert-space objects, Tikhonov-perturbed Moreau envelopes,
strong global solution concept for the second-order Hessian-driven damped inertial system, and
Lyapunov energy quantities studied in Mikhail Karapetyants, *"A fast continuous time approach for
non-smooth convex optimization using Tikhonov regularization technique"* (`arXiv:2303.09980v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_09980.optValue`: optimal objective value `Φ* = (⨅ x : H, Φ x).toReal`.
* `Papers.arxiv_2303_09980.minNormMinimizer`: minimal-norm global minimizer
  `x* = Metric.nearestPointProj {x : H | IsMinOn Φ univ x} 0`.
* `Papers.arxiv_2303_09980.tikhonovEnvelope`: strongly convex Tikhonov-regularized Moreau
  envelope `φ_{ε(t), λ(t)}(x) = Φ_{λ(t)}(x) + (ε(t) / 2) ‖x‖²`.
* `Papers.arxiv_2303_09980.tikhonovMinimizer`: unique global minimizer `x_{ε(t), λ(t)}` of
  `φ_{ε(t), λ(t)}`.
* `Papers.arxiv_2303_09980.IsStrongGlobalSolution`: strong global solution of the dynamical
  system `(1)` on `[t₀, +∞)`.
* `Papers.arxiv_2303_09980.lyapunovVelocity`, `Papers.arxiv_2303_09980.lyapunovEnergy`,
  `Papers.arxiv_2303_09980.dampingRate`, `Papers.arxiv_2303_09980.integratingFactor`,
  `Papers.arxiv_2303_09980.forcingTerm`, `Papers.arxiv_2303_09980.upperForcingTerm`:
  Lyapunov energy `E(t)` and auxiliary functions `v(t)`, `μ(t)`, `Γ(t)`,
  `g(t)`, and `g̃(t)`.
* `Papers.arxiv_2303_09980.not_integrableOn_remark1_tikhonov`: Remark 1(1) divergence of
  `∫_{t₀}^{+∞} t^{3q} ε(t)² dt = ∫_{t₀}^{+∞} t^{-q} dt` for `ε(t) = t^{-2q}` and `0 < q < 1`.

## Source correspondence

Read against `arXiv:2303.09980v1`:

* Section 1 (`L80–88`), `\label{Syst_0}`: `optValue`, `minNormMinimizer`, `tikhonovEnvelope`,
  `tikhonovMinimizer`, `IsStrongGlobalSolution`.
* Section 1.1 (`L99–109`), `\label{deriv}`:
  `gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap`,
  `hasDerivAt_moreauEnvelope_along_param`.
* Section 1.2 Remark 1 (`L147–165`): `not_integrableOn_remark1_tikhonov`.
* Section 2.1 (`L175–181`), `\label{FOOC}`:
  `norm_proximalMap_sub_le_abs_mul_norm_gradient`,
  `gradient_moreauEnvelope_tikhonovMinimizer_add_smul`.
* Section 3 (`L427–465`), `\label{Energy_0}`: `lyapunovVelocity`, `lyapunovEnergy`, `dampingRate`,
  `integratingFactor`, `forcingTerm`.
* Section 4 (`L727–765`): `upperForcingTerm`, `forcingTerm_le_upperForcingTerm`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for downstream statement notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09980

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### 1. Optimal value and minimal-norm minimizer (`Φ*` and `x*`) -/

section OptValueDef

variable {H : Type*}

/-- Optimal global objective value `Φ* = (⨅ x : H, Φ x).toReal` of `Φ : H → EReal`. -/
def optValue (Φ : H → EReal) : ℝ :=
  (⨅ x : H, Φ x).toReal

/-- Definitional unfolding of `optValue`. -/
theorem optValue_def (Φ : H → EReal) :
    optValue Φ = (⨅ x : H, Φ x).toReal := by rfl

/-- At any global minimizer `z` of a proper functional `Φ`, `optValue Φ = (Φ z).toReal` and
`Φ z ≠ ⊤`. -/
theorem optValue_eq_toReal_of_isMinOn {Φ : H → EReal} (hΦ : IsProper Φ) {z : H}
    (hz : IsMinOn Φ univ z) :
    optValue Φ = (Φ z).toReal ∧ Φ z ≠ ⊤ := by
  obtain ⟨x₀, hx₀_top⟩ := hΦ.exists_ne_top
  have hz_le_x₀ : Φ z ≤ Φ x₀ := isMinOn_univ_iff.1 hz x₀
  have hz_top : Φ z ≠ ⊤ := ne_top_of_le_ne_top hx₀_top hz_le_x₀
  have hiInf : (⨅ x : H, Φ x) = Φ z :=
    le_antisymm (iInf_le Φ z) (le_iInf fun x ↦ isMinOn_univ_iff.1 hz x)
  exact ⟨by rw [optValue_def, hiInf], hz_top⟩

/-- If `Φ` is proper and attains a global minimum, `optValue Φ ≤ (Φ y).toReal` for every `y` with
`Φ y ≠ ⊤`. -/
theorem optValue_le_toReal {Φ : H → EReal} (hΦ : IsProper Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {y : H} (hy : Φ y ≠ ⊤) :
    optValue Φ ≤ (Φ y).toReal := by
  obtain ⟨z, hz⟩ := hmin
  obtain ⟨hopt, hz_top⟩ := optValue_eq_toReal_of_isMinOn hΦ hz
  rw [hopt, ← EReal.coe_le_coe_iff, EReal.coe_toReal hz_top (hΦ.ne_bot z),
    EReal.coe_toReal hy (hΦ.ne_bot y)]
  exact isMinOn_univ_iff.1 hz y

end OptValueDef

section MinNormDef

variable {H : Type*} [NormedAddCommGroup H]

/-- Minimal-norm global minimizer `x* = proj_{argmin Φ}(0)` of `Φ`, defined via metric nearest
point projection of `0` onto `{x : H | IsMinOn Φ univ x}`. -/
def minNormMinimizer (Φ : H → EReal) : H :=
  Metric.nearestPointProj {x : H | IsMinOn Φ univ x} 0

/-- Definitional unfolding of `minNormMinimizer`. -/
theorem minNormMinimizer_def (Φ : H → EReal) :
    minNormMinimizer Φ = Metric.nearestPointProj {x : H | IsMinOn Φ univ x} 0 := by rfl

end MinNormDef

section OptimalValueAndMinNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal}

/-- When `argmin Φ` is nonempty, `minNormMinimizer Φ` is a global minimizer of `Φ`. -/
theorem isMinOn_minNormMinimizer (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) :
    IsMinOn Φ univ (minNormMinimizer Φ) := by
  rw [minNormMinimizer_def]
  exact Optimization.nearestPointProj_setOf_isMinOn_mem hconv hlsc hmin

/-- Every global minimizer `z` of `Φ` has norm at least `‖minNormMinimizer Φ‖`. -/
theorem norm_minNormMinimizer_le (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {z : H} (hz : IsMinOn Φ univ z) :
    ‖minNormMinimizer Φ‖ ≤ ‖z‖ := by
  rw [minNormMinimizer_def]
  exact Optimization.norm_nearestPointProj_setOf_isMinOn_le hconv hlsc hmin hz

/-- Variational characterization of `x* = minNormMinimizer Φ`: `⟪z - x*, 0 - x*⟫ ≤ 0` for every
`z ∈ argmin Φ`. -/
theorem inner_sub_minNormMinimizer_le_zero (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {z : H} (hz : IsMinOn Φ univ z) :
    ⟪z - minNormMinimizer Φ, 0 - minNormMinimizer Φ⟫ ≤ 0 := by
  rw [minNormMinimizer_def]
  exact Optimization.inner_sub_zero_sub_le_zero_of_isMinOn hconv hlsc hmin hz

/-- Uniqueness of the minimal-norm minimizer: any global minimizer `y` with
`‖y‖ ≤ ‖minNormMinimizer Φ‖` equals `minNormMinimizer Φ`. -/
theorem eq_minNormMinimizer_of_isMinOn_of_norm_le (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {y : H} (hy : IsMinOn Φ univ y) (hnorm : ‖y‖ ≤ ‖minNormMinimizer Φ‖) :
    y = minNormMinimizer Φ := by
  set xStar := minNormMinimizer Φ
  have hvi := inner_sub_minNormMinimizer_le_zero hconv hlsc hmin hy
  change ⟪y - xStar, 0 - xStar⟫ ≤ 0 at hvi
  rw [zero_sub, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq] at hvi
  have hsq : ‖y - xStar‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real]
    have hy_sq : ‖y‖ ^ 2 ≤ ‖xStar‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg y) hnorm 2
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))

/-- At `x* = minNormMinimizer Φ`, the proximal operator fixes `x*`. -/
theorem proximalMap_minNormMinimizer (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {τ : ℝ≥0} (hτ : 0 < τ) :
    proximalMap Φ τ (minNormMinimizer Φ) = minNormMinimizer Φ :=
  (proximalMap_eq_self_iff_isMinOn hΦ hconv hlsc hτ (minNormMinimizer Φ)).2
    (isMinOn_minNormMinimizer hconv hlsc hmin)

/-- At `x* = minNormMinimizer Φ`, `∇ Φ_τ(x*) = 0`. -/
theorem gradient_moreauEnvelope_minNormMinimizer (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∇ (moreauEnvelope Φ τ) (minNormMinimizer Φ) = 0 := by
  rw [gradient_moreauEnvelope hΦ hconv hlsc hτ,
    proximalMap_minNormMinimizer hΦ hconv hlsc hmin hτ, sub_self, smul_zero]

/-- At `x* = minNormMinimizer Φ`, `moreauEnvelope Φ τ x* = optValue Φ`. -/
theorem moreauEnvelope_minNormMinimizer (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {τ : ℝ≥0} (hτ : 0 < τ) :
    moreauEnvelope Φ τ (minNormMinimizer Φ) = optValue Φ := by
  have hxStar := isMinOn_minNormMinimizer hconv hlsc hmin
  obtain ⟨hopt, -⟩ := optValue_eq_toReal_of_isMinOn hΦ hxStar
  rw [moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hτ (minNormMinimizer Φ),
    proximalMap_minNormMinimizer hΦ hconv hlsc hmin hτ, sub_self, norm_zero, hopt]
  ring

/-- For every `x : H` and `τ > 0`, `optValue Φ ≤ moreauEnvelope Φ τ x`. -/
theorem optValue_le_moreauEnvelope (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    optValue Φ ≤ moreauEnvelope Φ τ x := by
  rw [← moreauEnvelope_minNormMinimizer hΦ hconv hlsc hmin hτ]
  have hmin_env := (Optimization.isMinOn_moreauEnvelope_iff hΦ hconv hlsc hτ
    (minNormMinimizer Φ)).2 (isMinOn_minNormMinimizer hconv hlsc hmin)
  exact isMinOn_univ_iff.1 hmin_env x

/-- Decomposition `Φ_τ(x) - Φ* = (Φ(prox_{τ Φ}(x))).toReal - Φ* + ‖prox_{τ Φ}(x) - x‖² / (2 τ)`
with `optValue Φ ≤ (Φ (proximalMap Φ τ x)).toReal`. -/
theorem moreauEnvelope_sub_optValue_eq (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    moreauEnvelope Φ τ x - optValue Φ =
      ((Φ (proximalMap Φ τ x)).toReal - optValue Φ) +
        ‖proximalMap Φ τ x - x‖ ^ 2 / (2 * (τ : ℝ)) ∧
    0 ≤ (Φ (proximalMap Φ τ x)).toReal - optValue Φ := by
  refine ⟨?_, sub_nonneg.2 (optValue_le_toReal hΦ hmin
    (apply_proximalMap_ne_top hΦ hconv hlsc hτ x))⟩
  rw [moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hτ x, norm_sub_rev]
  ring

end OptimalValueAndMinNorm

/-! ### 2. Preparatory Moreau Identities and Tikhonov Perturbation -/

section TikhonovDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Time-dependent Tikhonov-regularized Moreau envelope
`φ_{ε(t), λ(t)}(x) = Φ_{λ(t)}(x) + (ε(t) / 2) ‖x‖²`. -/
def tikhonovEnvelope (Φ : H → EReal) (eps lam : ℝ → ℝ) (t : ℝ) (x : H) : ℝ :=
  Optimization.moreauTikhonov Φ (lam t).toNNReal (eps t) x

/-- Unapplied definitional unfolding of `tikhonovEnvelope`. -/
theorem tikhonovEnvelope_def (Φ : H → EReal) (eps lam : ℝ → ℝ) :
    tikhonovEnvelope Φ eps lam =
      fun t x ↦ Optimization.moreauTikhonov Φ (lam t).toNNReal (eps t) x := by rfl

@[simp, grind =]
theorem tikhonovEnvelope_apply (Φ : H → EReal) (eps lam : ℝ → ℝ) (t : ℝ) (x : H) :
    tikhonovEnvelope Φ eps lam t x =
      moreauEnvelope Φ (lam t).toNNReal x + (eps t / 2) * ‖x‖ ^ 2 := by
  change Optimization.moreauTikhonov Φ (lam t).toNNReal (eps t) x = _
  exact Optimization.moreauTikhonov_apply Φ (lam t).toNNReal (eps t) x

end TikhonovDefs

section TikhonovMinimizerDef

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Unique global minimizer `x_{ε(t), λ(t)} = argmin_H φ_{ε(t), λ(t)}` of the Tikhonov-regularized
Moreau envelope, given by the closed-form proximal resolvent identity
`(λ(t) ε(t) + 1)⁻¹ • prox_{(λ(t) + ε(t)⁻¹) Φ}(0)`. -/
def tikhonovMinimizer (Φ : H → EReal) (eps lam : ℝ → ℝ) (t : ℝ) : H :=
  (lam t * eps t + 1)⁻¹ • proximalMap Φ ((lam t).toNNReal + (eps t).toNNReal⁻¹) 0

/-- Definitional unfolding of `tikhonovMinimizer`. -/
theorem tikhonovMinimizer_def (Φ : H → EReal) (eps lam : ℝ → ℝ) (t : ℝ) :
    tikhonovMinimizer Φ eps lam t =
      (lam t * eps t + 1)⁻¹ • proximalMap Φ ((lam t).toNNReal + (eps t).toNNReal⁻¹) 0 := by rfl

end TikhonovMinimizerDef

section TikhonovRegularization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal}

/-- Moreau–Yosida gradient identity `∇ Φ_λ(x) = λ⁻¹ • (x - prox_{λ Φ}(x))` for `0 < λ`. -/
theorem gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ} (hlam : 0 < lam) (x : H) :
    ∇ (moreauEnvelope Φ lam.toNNReal) x =
      lam⁻¹ • (x - proximalMap Φ lam.toNNReal x) := by
  have h := gradient_moreauEnvelope hΦ hconv hlsc (Real.toNNReal_pos.2 hlam) x
  rwa [Real.coe_toNNReal lam hlam.le] at h

/-- Time derivative of the Moreau envelope along a differentiable positive parameter curve `λ`:
`(d/dt) Φ_{λ(t)}(x) = -(λ'(t) / 2) ‖∇ Φ_{λ(t)}(x)‖²`. -/
theorem hasDerivAt_moreauEnvelope_along_param (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {lam' t : ℝ} (hlam : HasDerivAt lam lam' t) (hpos : 0 < lam t) (x : H) :
    HasDerivAt (fun s : ℝ ↦ moreauEnvelope Φ (lam s).toNNReal x)
      (-(lam' / 2) * ‖∇ (moreauEnvelope Φ (lam t).toNNReal) x‖ ^ 2) t := by
  rw [gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hΦ hconv hlsc hpos x]
  exact Optimization.hasDerivAt_moreauEnvelope_comp_param hΦ hconv hlsc hlam hpos x

/-- Proximal parameter sensitivity bound:
`‖prox_{λ Φ}(x) - prox_{μ Φ}(x)‖ ≤ |λ - μ| ‖∇ Φ_λ(x)‖` for `0 < λ` and `0 < μ`. -/
theorem norm_proximalMap_sub_le_abs_mul_norm_gradient (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    ‖proximalMap Φ lam.toNNReal x - proximalMap Φ mu.toNNReal x‖ ≤
      |lam - mu| * ‖∇ (moreauEnvelope Φ lam.toNNReal) x‖ := by
  have h := Optimization.norm_proximalMap_sub_proximalMap_le hΦ hconv hlsc
    (Real.toNNReal_pos.2 hlam) (Real.toNNReal_pos.2 hmu) x
  rwa [Real.coe_toNNReal lam hlam.le, Real.coe_toNNReal mu hmu.le,
    ← gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hΦ hconv hlsc hlam x] at h

/-- Gradient formula `∇ φ_{ε(t), λ(t)}(x) = ∇ Φ_{λ(t)}(x) + ε(t) • x`. -/
theorem gradient_tikhonovEnvelope (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (x : H) :
    ∇ (tikhonovEnvelope Φ eps lam t) x =
      ∇ (moreauEnvelope Φ (lam t).toNNReal) x + eps t • x := by
  rw [tikhonovEnvelope_def]
  exact Optimization.gradient_moreauTikhonov hΦ hconv hlsc (Real.toNNReal_pos.2 hlam) (eps t) x

/-- First-order `ε(t)`-strong convexity inequality for `φ_{ε(t), λ(t)}`. -/
theorem strong_convexity_tikhonovEnvelope (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (x y : H) :
    tikhonovEnvelope Φ eps lam t x +
        ⟪∇ (tikhonovEnvelope Φ eps lam t) x, y - x⟫ + (eps t / 2) * ‖y - x‖ ^ 2 ≤
      tikhonovEnvelope Φ eps lam t y := by
  rw [gradient_tikhonovEnvelope hΦ hconv hlsc hlam x, tikhonovEnvelope_apply,
    tikhonovEnvelope_apply]
  exact Optimization.strong_convexity_moreauEnvelope_add_half_norm_sq hΦ hconv hlsc
    (Real.toNNReal_pos.2 hlam) (eps t) x y

/-- First-order optimality condition
`∇ Φ_{λ(t)}(x_{ε(t), λ(t)}) + ε(t) • x_{ε(t), λ(t)} = 0` and global optimality of
`tikhonovMinimizer`. -/
theorem gradient_moreauEnvelope_tikhonovMinimizer_add_smul (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (heps : 0 < eps t) :
    ∇ (moreauEnvelope Φ (lam t).toNNReal) (tikhonovMinimizer Φ eps lam t) +
        eps t • tikhonovMinimizer Φ eps lam t = 0 ∧
      IsMinOn (tikhonovEnvelope Φ eps lam t) univ (tikhonovMinimizer Φ eps lam t) := by
  have h := Optimization.isMinOn_moreauTikhonov_smul_proximalMap hΦ hconv hlsc
    (Real.toNNReal_pos.2 hlam) heps
  dsimp only at h
  rw [Real.coe_toNNReal (lam t) hlam.le, ← tikhonovMinimizer_def] at h
  refine ⟨h.1, ?_⟩
  simpa only [isMinOn_univ_iff, tikhonovEnvelope_apply] using isMinOn_univ_iff.1 h.2

/-- `tikhonovMinimizer Φ eps lam t` is the unique global minimizer of
`tikhonovEnvelope Φ eps lam t`. -/
theorem eq_tikhonovMinimizer_iff_isMinOn (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (heps : 0 < eps t) (y : H) :
    y = tikhonovMinimizer Φ eps lam t ↔
      IsMinOn (tikhonovEnvelope Φ eps lam t) univ y := by
  obtain ⟨-, hmin⟩ := gradient_moreauEnvelope_tikhonovMinimizer_add_smul hΦ hconv hlsc hlam heps
  obtain ⟨u, hu_min, hu_uniq⟩ :=
    Optimization.existsUnique_isMinOn_moreauEnvelope_add_half_norm_sq hΦ hconv hlsc
      (Real.toNNReal_pos.2 hlam) heps
  have hmin' : IsMinOn (fun z ↦ moreauEnvelope Φ (lam t).toNNReal z + (eps t / 2) * ‖z‖ ^ 2)
      univ (tikhonovMinimizer Φ eps lam t) := by
    simpa only [isMinOn_univ_iff, tikhonovEnvelope_apply] using isMinOn_univ_iff.1 hmin
  have htik_eq : tikhonovMinimizer Φ eps lam t = u := hu_uniq _ hmin'
  refine ⟨fun hy ↦ hy ▸ hmin, fun hy ↦ ?_⟩
  have hy' : IsMinOn (fun z ↦ moreauEnvelope Φ (lam t).toNNReal z + (eps t / 2) * ‖z‖ ^ 2)
      univ y := by
    simpa only [isMinOn_univ_iff, tikhonovEnvelope_apply] using isMinOn_univ_iff.1 hy
  exact (hu_uniq y hy').trans htik_eq.symm

/-- Quadratic growth of `φ_{ε(t), λ(t)}` around `x_{ε(t), λ(t)}`:
`(ε(t) / 2) ‖y - x_{ε(t), λ(t)}‖² ≤ φ_{ε(t), λ(t)}(y) - φ_{ε(t), λ(t)}(x_{ε(t), λ(t)})`. -/
theorem half_eps_mul_norm_sub_tikhonovMinimizer_sq_le (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (heps : 0 < eps t) (y : H) :
    (eps t / 2) * ‖y - tikhonovMinimizer Φ eps lam t‖ ^ 2 ≤
      tikhonovEnvelope Φ eps lam t y -
        tikhonovEnvelope Φ eps lam t (tikhonovMinimizer Φ eps lam t) := by
  have hsc := strong_convexity_tikhonovEnvelope (eps := eps) hΦ hconv hlsc hlam
    (tikhonovMinimizer Φ eps lam t) y
  rw [gradient_tikhonovEnvelope hΦ hconv hlsc hlam,
    (gradient_moreauEnvelope_tikhonovMinimizer_add_smul hΦ hconv hlsc hlam heps).1,
    inner_zero_left, add_zero] at hsc
  linarith

/-- Nested-envelope evaluation of the minimum Tikhonov value:
`φ_{ε(t), λ(t)}(x_{ε(t), λ(t)}) = Φ_{λ(t) + ε(t)⁻¹}(0)`. -/
theorem tikhonovEnvelope_tikhonovMinimizer_eq (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (heps : 0 < eps t) :
    tikhonovEnvelope Φ eps lam t (tikhonovMinimizer Φ eps lam t) =
      moreauEnvelope Φ (lam t + (eps t)⁻¹).toNNReal 0 := by
  set lnn : ℝ≥0 := (lam t).toNNReal
  set mnn : ℝ≥0 := (eps t).toNNReal⁻¹
  have hlnn : 0 < lnn := Real.toNNReal_pos.2 hlam
  have hmnn : 0 < mnn := inv_pos.2 (Real.toNNReal_pos.2 heps)
  have hmnn_coe : (mnn : ℝ) = (eps t)⁻¹ := by
    simp [mnn, Real.coe_toNNReal (eps t) heps.le]
  set ψ : H → EReal := fun y ↦ (moreauEnvelope Φ lnn y : EReal)
  have hψ_prop := Optimization.isProper_coe_moreauEnvelope Φ lnn
  have hψ_conv := Optimization.convex_epigraph_coe_moreauEnvelope hΦ hconv hlsc hlnn
  have hψ_lsc := Optimization.lowerSemicontinuous_coe_moreauEnvelope hΦ hconv hlsc hlnn
  have hprox_eq : proximalMap ψ mnn 0 = tikhonovMinimizer Φ eps lam t := by
    rw [Optimization.proximalMap_moreauEnvelope hΦ hconv hlsc hlnn hmnn 0, smul_zero, zero_add,
      Real.coe_toNNReal (lam t) hlam.le, hmnn_coe, tikhonovMinimizer_def]
    congr 1
    field_simp
  have henv := Optimization.moreauEnvelope_moreauEnvelope hΦ hconv hlsc hlnn hmnn 0
  rw [moreauEnvelope_eq_toReal_add_div hψ_prop hψ_conv hψ_lsc hmnn 0] at henv
  change (ψ (proximalMap ψ mnn 0)).toReal + ‖0 - proximalMap ψ mnn 0‖ ^ 2 / (2 * (mnn : ℝ)) =
    moreauEnvelope Φ (lnn + mnn) 0 at henv
  simp only [ψ, EReal.toReal_coe, zero_sub, norm_neg] at henv
  rw [hprox_eq, hmnn_coe] at henv
  have hadd_nn : lnn + mnn = (lam t + (eps t)⁻¹).toNNReal := by
    ext
    rw [NNReal.coe_add, Real.coe_toNNReal (lam t) hlam.le, hmnn_coe,
      Real.coe_toNNReal _ (by positivity)]
  rw [← hadd_nn, ← henv, tikhonovEnvelope_apply]
  change moreauEnvelope Φ lnn (tikhonovMinimizer Φ eps lam t) +
      eps t / 2 * ‖tikhonovMinimizer Φ eps lam t‖ ^ 2 = _
  field_simp

end TikhonovRegularization

/-! ### 3. Strong Global Solutions of `(1)` and Lyapunov Quantities -/

section DynamicalSystemAndLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong global solution of the second-order Tikhonov-regularized Hessian-driven damped inertial
system
`ẍ(t) + α √(ε(t)) ẋ(t) + β (d/dt)(∇ Φ_{λ(t)}(x(t))) + ∇ Φ_{λ(t)}(x(t)) + ε(t) x(t) = 0`
for `t ≥ t₀` with Cauchy initial data `x(t₀) = x₀` and `ẋ(t₀) = x₁`. -/
def IsStrongGlobalSolution (Φ : H → EReal) (α β : ℝ) (eps lam : ℝ → ℝ)
    (t₀ : ℝ) (x₀ x₁ : H) (x : ℝ → H) : Prop :=
  x t₀ = x₀ ∧
  derivWithin x (Ici t₀) t₀ = x₁ ∧
  (∀ t ≥ t₀, HasDerivWithinAt x (derivWithin x (Ici t₀) t) (Ici t₀) t) ∧
  (∀ a b, t₀ ≤ a → a ≤ b →
    ∃ K : ℝ≥0, LipschitzOnWith K (derivWithin x (Ici t₀)) (Icc a b)) ∧
  (∀ a b, t₀ ≤ a → a ≤ b →
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) (Icc a b)) ∧
  (∀ᵐ t ∂volume.restrict (Ioi t₀),
    deriv (deriv x) t + (α * Real.sqrt (eps t)) • deriv x t +
      β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t +
      ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) + eps t • x t = 0)

/-- Definitional unfolding of `IsStrongGlobalSolution`. -/
theorem isStrongGlobalSolution_def (Φ : H → EReal) (α β : ℝ) (eps lam : ℝ → ℝ)
    (t₀ : ℝ) (x₀ x₁ : H) (x : ℝ → H) :
    IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x =
      (x t₀ = x₀ ∧
      derivWithin x (Ici t₀) t₀ = x₁ ∧
      (∀ t ≥ t₀, HasDerivWithinAt x (derivWithin x (Ici t₀) t) (Ici t₀) t) ∧
      (∀ a b, t₀ ≤ a → a ≤ b →
        ∃ K : ℝ≥0, LipschitzOnWith K (derivWithin x (Ici t₀)) (Icc a b)) ∧
      (∀ a b, t₀ ≤ a → a ≤ b →
        ∃ K : ℝ≥0, LipschitzOnWith K
          (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) (Icc a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi t₀),
        deriv (deriv x) t + (α * Real.sqrt (eps t)) • deriv x t +
          β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t +
          ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) + eps t • x t = 0)) := by rfl

@[simp, grind =]
theorem isStrongGlobalSolution_iff {Φ : H → EReal} {α β : ℝ} {eps lam : ℝ → ℝ}
    {t₀ : ℝ} {x₀ x₁ : H} {x : ℝ → H} :
    IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x ↔
      x t₀ = x₀ ∧
      derivWithin x (Ici t₀) t₀ = x₁ ∧
      (∀ t ≥ t₀, HasDerivWithinAt x (derivWithin x (Ici t₀) t) (Ici t₀) t) ∧
      (∀ a b, t₀ ≤ a → a ≤ b →
        ∃ K : ℝ≥0, LipschitzOnWith K (derivWithin x (Ici t₀)) (Icc a b)) ∧
      (∀ a b, t₀ ≤ a → a ≤ b →
        ∃ K : ℝ≥0, LipschitzOnWith K
          (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) (Icc a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi t₀),
        deriv (deriv x) t + (α * Real.sqrt (eps t)) • deriv x t +
          β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t +
          ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) + eps t • x t = 0) := by
  rw [isStrongGlobalSolution_def]

/-- At every strictly interior time `t > t₀`, a strong global solution has two-sided derivative
`HasDerivAt x (deriv x t) t` with `derivWithin x (Ici t₀) t = deriv x t`. -/
theorem IsStrongGlobalSolution.hasDerivAt_of_gt {Φ : H → EReal} {α β : ℝ} {eps lam : ℝ → ℝ}
    {t₀ : ℝ} {x₀ x₁ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (deriv x t) t ∧ derivWithin x (Ici t₀) t = deriv x t := by
  rw [isStrongGlobalSolution_iff] at hx
  have hd_within := hx.2.2.1 t ht.le
  have hd : HasDerivAt x (derivWithin x (Ici t₀) t) t :=
    hd_within.hasDerivAt (Ici_mem_nhds ht)
  exact ⟨hd.deriv ▸ hd, hd.deriv.symm⟩

/-- Combined momentum `v(t) = γ √(ε(t)) (x(t) - x_{ε(t), λ(t)}) + ẋ(t) + β ∇ Φ_{λ(t)}(x(t))`
appearing in the Lyapunov energy `E(t)`. -/
def lyapunovVelocity (Φ : H → EReal) (β γ : ℝ) (eps lam : ℝ → ℝ)
    (t₀ : ℝ) (x : ℝ → H) (t : ℝ) : H :=
  (γ * Real.sqrt (eps t)) • (x t - tikhonovMinimizer Φ eps lam t) +
    derivWithin x (Ici t₀) t +
    β • ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t)

/-- Unapplied definitional unfolding of `lyapunovVelocity`. -/
theorem lyapunovVelocity_def (Φ : H → EReal) (β γ : ℝ) (eps lam : ℝ → ℝ)
    (t₀ : ℝ) (x : ℝ → H) :
    lyapunovVelocity Φ β γ eps lam t₀ x = fun t ↦
      (γ * Real.sqrt (eps t)) • (x t - tikhonovMinimizer Φ eps lam t) +
        derivWithin x (Ici t₀) t +
        β • ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) := by rfl

@[simp, grind =]
theorem lyapunovVelocity_apply (Φ : H → EReal) (β γ : ℝ) (eps lam : ℝ → ℝ)
    (t₀ : ℝ) (x : ℝ → H) (t : ℝ) :
    lyapunovVelocity Φ β γ eps lam t₀ x t =
      (γ * Real.sqrt (eps t)) • (x t - tikhonovMinimizer Φ eps lam t) +
        derivWithin x (Ici t₀) t +
        β • ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) := by rfl

/-- Lyapunov energy
`E(t) = φ_{ε(t), λ(t)}(x(t)) - φ_{ε(t), λ(t)}(x_{ε(t), λ(t)}) + (1 / 2) ‖v(t)‖²`. -/
def lyapunovEnergy (Φ : H → EReal) (β γ : ℝ) (eps lam : ℝ → ℝ)
    (t₀ : ℝ) (x : ℝ → H) (t : ℝ) : ℝ :=
  tikhonovEnvelope Φ eps lam t (x t) -
    tikhonovEnvelope Φ eps lam t (tikhonovMinimizer Φ eps lam t) +
    ‖lyapunovVelocity Φ β γ eps lam t₀ x t‖ ^ 2 / 2

/-- Unapplied definitional unfolding of `lyapunovEnergy`. -/
theorem lyapunovEnergy_def (Φ : H → EReal) (β γ : ℝ) (eps lam : ℝ → ℝ)
    (t₀ : ℝ) (x : ℝ → H) :
    lyapunovEnergy Φ β γ eps lam t₀ x = fun t ↦
      tikhonovEnvelope Φ eps lam t (x t) -
        tikhonovEnvelope Φ eps lam t (tikhonovMinimizer Φ eps lam t) +
        ‖lyapunovVelocity Φ β γ eps lam t₀ x t‖ ^ 2 / 2 := by rfl

@[simp, grind =]
theorem lyapunovEnergy_apply (Φ : H → EReal) (β γ : ℝ) (eps lam : ℝ → ℝ)
    (t₀ : ℝ) (x : ℝ → H) (t : ℝ) :
    lyapunovEnergy Φ β γ eps lam t₀ x t =
      tikhonovEnvelope Φ eps lam t (x t) -
        tikhonovEnvelope Φ eps lam t (tikhonovMinimizer Φ eps lam t) +
        ‖lyapunovVelocity Φ β γ eps lam t₀ x t‖ ^ 2 / 2 := by rfl

/-- Nonnegativity `0 ≤ E(t)` of the Lyapunov energy whenever `0 < lam t` and `0 < eps t`. -/
theorem lyapunovEnergy_nonneg {Φ : H → EReal} (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (β γ : ℝ) {eps lam : ℝ → ℝ} (t₀ : ℝ) (x : ℝ → H) {t : ℝ}
    (hlam : 0 < lam t) (heps : 0 < eps t) :
    0 ≤ lyapunovEnergy Φ β γ eps lam t₀ x t := by
  rw [lyapunovEnergy_apply]
  have hdiff := half_eps_mul_norm_sub_tikhonovMinimizer_sq_le hΦ hconv hlsc hlam heps (x t)
  have h1 : 0 ≤ tikhonovEnvelope Φ eps lam t (x t) -
      tikhonovEnvelope Φ eps lam t (tikhonovMinimizer Φ eps lam t) :=
    le_trans (by positivity) hdiff
  positivity

end DynamicalSystemAndLyapunov

section ScalarRates

/-- Instantaneous exponential decay rate `μ(t) = (α - γ) √(ε(t)) - ε'(t) / (2 ε(t))`. -/
def dampingRate (α γ : ℝ) (eps : ℝ → ℝ) (t : ℝ) : ℝ :=
  (α - γ) * Real.sqrt (eps t) - deriv eps t / (2 * eps t)

/-- Unapplied definitional unfolding of `dampingRate`. -/
theorem dampingRate_def (α γ : ℝ) (eps : ℝ → ℝ) :
    dampingRate α γ eps =
      fun t ↦ (α - γ) * Real.sqrt (eps t) - deriv eps t / (2 * eps t) := by rfl

@[simp, grind =]
theorem dampingRate_apply (α γ : ℝ) (eps : ℝ → ℝ) (t : ℝ) :
    dampingRate α γ eps t =
      (α - γ) * Real.sqrt (eps t) - deriv eps t / (2 * eps t) := by rfl

/-- Integrating factor `Γ(t) = exp(∫_{t₁}^t μ(s) ds)`. -/
def integratingFactor (α γ : ℝ) (eps : ℝ → ℝ) (t₁ t : ℝ) : ℝ :=
  Real.exp (∫ s in t₁..t, dampingRate α γ eps s)

/-- Unapplied definitional unfolding of `integratingFactor`. -/
theorem integratingFactor_def (α γ : ℝ) (eps : ℝ → ℝ) (t₁ : ℝ) :
    integratingFactor α γ eps t₁ =
      fun t ↦ Real.exp (∫ s in t₁..t, dampingRate α γ eps s) := by rfl

@[simp, grind =]
theorem integratingFactor_apply (α γ : ℝ) (eps : ℝ → ℝ) (t₁ t : ℝ) :
    integratingFactor α γ eps t₁ t =
      Real.exp (∫ s in t₁..t, dampingRate α γ eps s) := by rfl

/-- At the base time `t₁`, `Γ(t₁) = 1`. -/
theorem integratingFactor_self (α γ : ℝ) (eps : ℝ → ℝ) (t₁ : ℝ) :
    integratingFactor α γ eps t₁ t₁ = 1 := by
  simp [integratingFactor_apply]

/-- Strict positivity `0 < Γ(t)` of the integrating factor. -/
theorem integratingFactor_pos (α γ : ℝ) (eps : ℝ → ℝ) (t₁ t : ℝ) :
    0 < integratingFactor α γ eps t₁ t := by
  rw [integratingFactor_apply]
  exact Real.exp_pos _

/-- Right-hand Lyapunov forcing function `g(t)`:
`λ'(t) ε(t)² - ε'(t) + γ β ε'(t) √(ε(t)) / 2` plus
`γ (2a + c γ) √(ε(t)) (2 λ'(t)/λ(t) - ε'(t)/ε(t))²`. -/
def forcingTerm (β γ a c : ℝ) (eps lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv lam t * eps t ^ 2 - deriv eps t +
    γ * β * deriv eps t * Real.sqrt (eps t) / 2 +
    γ * (2 * a + c * γ) * Real.sqrt (eps t) *
      (2 * deriv lam t / lam t - deriv eps t / eps t) ^ 2

/-- Unapplied definitional unfolding of `forcingTerm`. -/
theorem forcingTerm_def (β γ a c : ℝ) (eps lam : ℝ → ℝ) :
    forcingTerm β γ a c eps lam = fun t ↦
      deriv lam t * eps t ^ 2 - deriv eps t +
        γ * β * deriv eps t * Real.sqrt (eps t) / 2 +
        γ * (2 * a + c * γ) * Real.sqrt (eps t) *
          (2 * deriv lam t / lam t - deriv eps t / eps t) ^ 2 := by rfl

@[simp, grind =]
theorem forcingTerm_apply (β γ a c : ℝ) (eps lam : ℝ → ℝ) (t : ℝ) :
    forcingTerm β γ a c eps lam t =
      deriv lam t * eps t ^ 2 - deriv eps t +
        γ * β * deriv eps t * Real.sqrt (eps t) / 2 +
        γ * (2 * a + c * γ) * Real.sqrt (eps t) *
          (2 * deriv lam t / lam t - deriv eps t / eps t) ^ 2 := by rfl

/-- Simplified upper forcing function `g̃(t)`:
`λ'(t) ε(t)² - ε'(t) + γ (2a + c γ) √(ε(t)) (2 λ'(t)/λ(t) - ε'(t)/ε(t))²`. -/
def upperForcingTerm (γ a c : ℝ) (eps lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv lam t * eps t ^ 2 - deriv eps t +
    γ * (2 * a + c * γ) * Real.sqrt (eps t) *
      (2 * deriv lam t / lam t - deriv eps t / eps t) ^ 2

/-- Unapplied definitional unfolding of `upperForcingTerm`. -/
theorem upperForcingTerm_def (γ a c : ℝ) (eps lam : ℝ → ℝ) :
    upperForcingTerm γ a c eps lam = fun t ↦
      deriv lam t * eps t ^ 2 - deriv eps t +
        γ * (2 * a + c * γ) * Real.sqrt (eps t) *
          (2 * deriv lam t / lam t - deriv eps t / eps t) ^ 2 := by rfl

@[simp, grind =]
theorem upperForcingTerm_apply (γ a c : ℝ) (eps lam : ℝ → ℝ) (t : ℝ) :
    upperForcingTerm γ a c eps lam t =
      deriv lam t * eps t ^ 2 - deriv eps t +
        γ * (2 * a + c * γ) * Real.sqrt (eps t) *
          (2 * deriv lam t / lam t - deriv eps t / eps t) ^ 2 := by rfl

/-- Pointwise dominance `forcingTerm β γ a c eps lam t ≤ upperForcingTerm γ a c eps lam t`
whenever `0 ≤ β`, `0 ≤ γ`, and `ε'(t) ≤ 0`. -/
theorem forcingTerm_le_upperForcingTerm {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (a c : ℝ)
    {eps lam : ℝ → ℝ} {t : ℝ} (hdeps : deriv eps t ≤ 0) :
    forcingTerm β γ a c eps lam t ≤ upperForcingTerm γ a c eps lam t := by
  rw [forcingTerm_apply, upperForcingTerm_apply]
  have hnonpos : γ * β * deriv eps t * Real.sqrt (eps t) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ hβ) hdeps) (Real.sqrt_nonneg _))
      zero_le_two
  linarith

/-- Nonnegativity `0 ≤ upperForcingTerm γ a c eps lam t` when `0 ≤ γ`, `0 ≤ a`, `0 ≤ c`,
`0 ≤ λ'(t)`, and `ε'(t) ≤ 0`. -/
theorem upperForcingTerm_nonneg {γ a c : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    {eps lam : ℝ → ℝ} {t : ℝ} (hdlam : 0 ≤ deriv lam t) (hdeps : deriv eps t ≤ 0) :
    0 ≤ upperForcingTerm γ a c eps lam t := by
  rw [upperForcingTerm_apply]
  have h1 : 0 ≤ deriv lam t * eps t ^ 2 := mul_nonneg hdlam (sq_nonneg _)
  have h2 : 0 ≤ -deriv eps t := neg_nonneg.2 hdeps
  have h3 : 0 ≤ γ * (2 * a + c * γ) * Real.sqrt (eps t) *
      (2 * deriv lam t / lam t - deriv eps t / eps t) ^ 2 := by positivity
  linarith

end ScalarRates

/-! ### 4. Section 1.2 Remark 1: Divergence of `∫_{t₀}^{+∞} t^{3q} ε(t)² dt` for `ε(t) = t^{-2q}` -/

section Remark1

/-- For any `t₀ > 0` and `0 < q < 1`, setting `ε(t) = t^{-2q}` gives
`t^{3q} ε(t)² = 1 / t^q` for all `t ≥ t₀`, and `t ↦ t^{3q} ε(t)²` is not integrable on
`[t₀, +∞)`. -/
theorem not_integrableOn_remark1_tikhonov {t₀ q : ℝ} (ht₀ : 0 < t₀) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    (∀ t ≥ t₀, t ^ (3 * q) * (t ^ (-2 * q)) ^ 2 = 1 / t ^ q) ∧
      ¬ IntegrableOn (fun t : ℝ ↦ t ^ (3 * q) * (t ^ (-2 * q)) ^ 2) (Ici t₀) volume := by
  have hident : ∀ t ≥ t₀, t ^ (3 * q) * (t ^ (-2 * q)) ^ 2 = 1 / t ^ q := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    rw [← Real.rpow_natCast (t ^ (-2 * q)) 2, ← Real.rpow_mul ht_pos.le,
      ← Real.rpow_add ht_pos, show 3 * q + -2 * q * (2 : ℕ) = -q by push_cast; ring,
      Real.rpow_neg ht_pos.le, one_div]
  refine ⟨hident, fun hint ↦ ?_⟩
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-q)) (Ioi t₀) volume := by
    refine (hint.mono_set Ioi_subset_Ici_self).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hident t ht.le, one_div, Real.rpow_neg (ht₀.trans ht).le]
  have h1q : 0 < 1 - q := sub_pos.2 hq₁
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ T ≥ t₀, ∫ t in t₀..T, t ^ (-q) ≤ M := by
    refine ⟨∫ t in Ioi t₀, ‖t ^ (-q)‖, fun T hT ↦ ?_⟩
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-q)) volume t₀ T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
        (hint_Ioi.mono_set Ioc_subset_Ioi_self)
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ ‖t ^ (-q)‖) volume t₀ T := hi1.norm
    calc ∫ t in t₀..T, t ^ (-q)
        ≤ ∫ t in t₀..T, ‖t ^ (-q)‖ :=
          intervalIntegral.integral_mono_on hT hi1 hi2 fun t _ ↦ Real.le_norm_self _
      _ = ∫ t in Ioc t₀ T, ‖t ^ (-q)‖ := intervalIntegral.integral_of_le hT
      _ ≤ ∫ t in Ioi t₀, ‖t ^ (-q)‖ :=
          setIntegral_mono_set hint_Ioi.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun _ ht ↦ ht.1)
  set T := max t₀ ((max M 0 * (1 - q) + t₀ ^ (1 - q) + 1) ^ (1 - q)⁻¹)
  have hT_ge : t₀ ≤ T := le_max_left _ _
  have hprim : ∀ t ∈ uIcc t₀ T,
      HasDerivAt (fun s : ℝ ↦ s ^ (1 - q) / (1 - q)) (t ^ (-q)) t := by
    rw [uIcc_of_le hT_ge]
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl ht_pos.ne')).div_const (1 - q)
    convert hd using 1
    rw [show 1 - q - 1 = -q by ring]
    field_simp
  have hcont_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (-q)) volume t₀ T :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT_ge]
      exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ht₀.trans_le ht.1).ne')
  have hint_val : ∫ t in t₀..T, t ^ (-q) = (T ^ (1 - q) - t₀ ^ (1 - q)) / (1 - q) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hcont_int]
    ring
  have hbound := hM T hT_ge
  rw [hint_val, div_le_iff₀ h1q] at hbound
  have hbase_pos : 0 < max M 0 * (1 - q) + t₀ ^ (1 - q) + 1 := by
    have : 0 ≤ max M 0 * (1 - q) := mul_nonneg (le_max_right M 0) h1q.le
    have : 0 < t₀ ^ (1 - q) := Real.rpow_pos_of_pos ht₀ _
    linarith
  have hT_pow : max M 0 * (1 - q) + t₀ ^ (1 - q) + 1 ≤ T ^ (1 - q) := by
    have hle_T : (max M 0 * (1 - q) + t₀ ^ (1 - q) + 1) ^ (1 - q)⁻¹ ≤ T := le_max_right _ _
    calc max M 0 * (1 - q) + t₀ ^ (1 - q) + 1
        = ((max M 0 * (1 - q) + t₀ ^ (1 - q) + 1) ^ (1 - q)⁻¹) ^ (1 - q) := by
          rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ h1q.ne', Real.rpow_one]
      _ ≤ T ^ (1 - q) := Real.rpow_le_rpow (by positivity) hle_T h1q.le
  have hM_le : M * (1 - q) ≤ max M 0 * (1 - q) :=
    mul_le_mul_of_nonneg_right (le_max_left M 0) h1q.le
  linarith

end Remark1

end Papers.arxiv_2303_09980

end

end
