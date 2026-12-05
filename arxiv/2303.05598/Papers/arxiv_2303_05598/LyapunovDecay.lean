module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty and Ferdinand Thein,
   "Boundary feedback control for hyperbolic systems", arXiv:2303.05598,
   https://arxiv.org/abs/2303.05598 (published in ESAIM: COCV 30 (2024) 71,
   DOI: 10.1051/cocv/2024062). Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Weighted $L^2$ / $H^1$ Lyapunov Functionals, Grönwall Decay, Gauss–Green, and Boundary Control

This module provides the analytic and measure-theoretic machinery underlying the Lyapunov
stabilization theory for symmetric hyperbolic systems:

1. **Spatial $L^2(\Omega)$ norms and weighted Lyapunov functionals**: defines `l2SqNorm`, `l2Norm`,
   the weighted $L^2$ Lyapunov functional `lyapunovFn`, and the weighted $H^1$ Lyapunov functional
   `lyapunovH1` on domains `Ω ⊆ EuclideanSpace ℝ (Fin d)`. Proves exact agreement of `l2Norm` with
   `(MeasureTheory.eLpNorm (fun x ↦ WithLp.toLp 2 (v x)) 2 (volume.restrict Ω)).toReal` for
   $L^2(\Omega)$ functions, as well as two-sided norm equivalences for `lyapunovFn` and
   `lyapunovH1` under bounded weights.
2. **Exponential stability in $L^2(\Omega)$ and differential Grönwall decay**: defines global and
   finite-horizon $L^2$ exponential stability (`IsExpStableL2`, `IsExpStableL2On`), establishes the
   scalar differential Grönwall inequality on `[0, t]`, `[0, ∞)`, and `[0, T)`, and deduces
   exponential $L^2$ stability with explicit constants `C₁ = Real.exp ((M - m) / 2)` and
   `C₂ = C_L / 2` from the Lyapunov differential inequality `L'(t) ≤ -C_L L(t)`.
3. **Differentiation under the integral sign**: proves `hasDerivAt_lyapunovFn_of_dominated`
   (dominated convergence form) and `hasDerivAt_lyapunovFn_of_continuousOn` (bounded-domain
   continuous form requiring no auxiliary domination witness).
4. **Exact Gauss–Green divergence formula on bounded Lipschitz domains**: proves
   `integral_trace_fderiv_eq_reducedBoundary` for every `MeasureTheory.IsBoundedLipschitzDomain` in
   `EuclideanSpace ℝ (Fin d)` and every `C¹` vector field `φ`.
5. **Boundary feedback control simplifications**: defines the characteristic inflow/outflow
   boundary partitions `boundaryPosPart` ($\Gamma_i^+$) and `boundaryNegPart` ($\Gamma_i^-$), the
   feedback inequality `BoundaryFeedbackIneq`, and proves all three simplifications (spatially
   uniform, component-uniform, and scalar controls with explicit square-root feedback law).

## Main declarations

* `Papers.arxiv_2303_05598.l2SqNorm`, `Papers.arxiv_2303_05598.l2Norm`,
  `Papers.arxiv_2303_05598.l2Norm_eq_eLpNorm_toReal`,
  `Papers.arxiv_2303_05598.lyapunovFn`, `Papers.arxiv_2303_05598.lyapunovH1`.
* `Papers.arxiv_2303_05598.IsExpStableL2`, `Papers.arxiv_2303_05598.IsExpStableL2On`.
* `Papers.arxiv_2303_05598.exp_mul_l2SqNorm_le_lyapunovFn`,
  `Papers.arxiv_2303_05598.lyapunovFn_le_exp_mul_l2SqNorm`,
  `Papers.arxiv_2303_05598.exp_mul_h1SqNorm_le_lyapunovH1`,
  `Papers.arxiv_2303_05598.lyapunovH1_le_exp_mul_h1SqNorm`.
* `Papers.arxiv_2303_05598.gronwall_exp_decay_Icc`,
  `Papers.arxiv_2303_05598.gronwall_exp_decay_Ici`,
  `Papers.arxiv_2303_05598.gronwall_exp_decay_Ico`,
  `Papers.arxiv_2303_05598.isExpStableL2_of_lyapunov_decay`,
  `Papers.arxiv_2303_05598.isExpStableL2On_of_lyapunov_decay`.
* `Papers.arxiv_2303_05598.hasDerivAt_lyapunovFn_of_dominated`,
  `Papers.arxiv_2303_05598.hasDerivAt_lyapunovFn_of_continuousOn`,
  `Papers.arxiv_2303_05598.continuousOn_lyapunovFn_Ico_of_continuousOn`,
  `Papers.arxiv_2303_05598.continuousOn_lyapunovFn_Ici_of_continuousOn`.
* `Papers.arxiv_2303_05598.integral_trace_fderiv_eq_reducedBoundary`.
* `Papers.arxiv_2303_05598.boundaryPosPart`, `Papers.arxiv_2303_05598.boundaryNegPart`,
  `Papers.arxiv_2303_05598.BoundaryFeedbackIneq`,
  `Papers.arxiv_2303_05598.boundaryFeedbackIneq_iff_sum_nonneg`,
  `Papers.arxiv_2303_05598.boundaryFeedbackIneq_uniformSpace_iff`,
  `Papers.arxiv_2303_05598.boundaryFeedbackIneq_uniformComp_iff`,
  `Papers.arxiv_2303_05598.boundaryFeedbackIneq_uniformScalar_iff`,
  `Papers.arxiv_2303_05598.boundaryFeedbackIneq_explicit_control`.

## Source correspondence

* `main.tex` (`arXiv:2303.05598`):
  * : `Papers.arxiv_2303_05598.IsExpStableL2`,
    `Papers.arxiv_2303_05598.IsExpStableL2On`.
  * : `Papers.arxiv_2303_05598.lyapunovFn`,
    `Papers.arxiv_2303_05598.exp_mul_l2SqNorm_le_lyapunovFn`,
    `Papers.arxiv_2303_05598.lyapunovFn_le_exp_mul_l2SqNorm`.
  *  (Grönwall decay, time derivative, and divergence theorem):
    `Papers.arxiv_2303_05598.gronwall_exp_decay_Icc`,
    `Papers.arxiv_2303_05598.gronwall_exp_decay_Ici`,
    `Papers.arxiv_2303_05598.gronwall_exp_decay_Ico`,
    `Papers.arxiv_2303_05598.isExpStableL2_of_lyapunov_decay`,
    `Papers.arxiv_2303_05598.isExpStableL2On_of_lyapunov_decay`,
    `Papers.arxiv_2303_05598.hasDerivAt_lyapunovFn_of_dominated`,
    `Papers.arxiv_2303_05598.hasDerivAt_lyapunovFn_of_continuousOn`,
    `Papers.arxiv_2303_05598.integral_trace_fderiv_eq_reducedBoundary`.
  *  ($H^1$ case): `Papers.arxiv_2303_05598.lyapunovH1`,
    `Papers.arxiv_2303_05598.exp_mul_h1SqNorm_le_lyapunovH1`,
    `Papers.arxiv_2303_05598.lyapunovH1_le_exp_mul_h1SqNorm`.
  * , , ,
    : `Papers.arxiv_2303_05598.boundaryPosPart`,
    `Papers.arxiv_2303_05598.boundaryNegPart`, `Papers.arxiv_2303_05598.BoundaryFeedbackIneq`,
    `Papers.arxiv_2303_05598.boundaryFeedbackIneq_iff_sum_nonneg`,
    `Papers.arxiv_2303_05598.boundaryFeedbackIneq_uniformSpace_iff`,
    `Papers.arxiv_2303_05598.boundaryFeedbackIneq_uniformComp_iff`,
    `Papers.arxiv_2303_05598.boundaryFeedbackIneq_uniformScalar_iff`,
    `Papers.arxiv_2303_05598.boundaryFeedbackIneq_explicit_control`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_05598

/-! ### 1. Spatial $L^2(\Omega)$ Norms and Weighted Lyapunov Functionals -/

section NormsAndLyapunov

variable {d n : ℕ}

/-- Squared spatial $L^2(\Omega)$ norm of a vector-valued field `v : ℝ^d → ℝ^n`, defined by
`∫ x in Ω, v x ⬝ᵥ v x` with respect to Lebesgue measure. -/
noncomputable def l2SqNorm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  ∫ x in Ω, v x ⬝ᵥ v x

/-- Definitional unfolding of `l2SqNorm`. -/
lemma l2SqNorm_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    l2SqNorm Ω v = ∫ x in Ω, v x ⬝ᵥ v x := by rfl

/-- Spatial $L^2(\Omega)$ norm of a vector-valued field `v : ℝ^d → ℝ^n`, defined as the square
root of `l2SqNorm Ω v`. -/
noncomputable def l2Norm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  Real.sqrt (l2SqNorm Ω v)

/-- Definitional unfolding of `l2Norm`. -/
lemma l2Norm_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    l2Norm Ω v = Real.sqrt (l2SqNorm Ω v) := by rfl

/-- Weighted $L^2(\Omega)$ Lyapunov functional `L(t) = ∫ x in Ω, (w t x ⬝ᵥ w t x) * exp (μ x)`. -/
noncomputable def lyapunovFn (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, (w t x ⬝ᵥ w t x) * Real.exp (μ x)

/-- Definitional unfolding of `lyapunovFn`. -/
lemma lyapunovFn_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (t : ℝ) :
    lyapunovFn Ω μ w t = ∫ x in Ω, (w t x ⬝ᵥ w t x) * Real.exp (μ x) := by rfl

/-- Weighted $H^1(\Omega)$ Lyapunov functional combining the weighted $L^2(\Omega)$ functional with
weighted $L^2(\Omega)$ functionals of all first partial derivatives `∂_{x_k} w`. -/
noncomputable def lyapunovH1 (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μgrad : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (t : ℝ) : ℝ :=
  lyapunovFn Ω μ₀ w t +
    ∑ k : Fin d, lyapunovFn Ω (μgrad k)
      (fun s x ↦ fderiv ℝ (w s) x (EuclideanSpace.single k 1)) t

/-- Definitional unfolding of `lyapunovH1`. -/
lemma lyapunovH1_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μgrad : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (t : ℝ) :
    lyapunovH1 Ω μ₀ μgrad w t = lyapunovFn Ω μ₀ w t +
      ∑ k : Fin d, lyapunovFn Ω (μgrad k)
        (fun s x ↦ fderiv ℝ (w s) x (EuclideanSpace.single k 1)) t := by rfl

private lemma dotProduct_self_nonneg (y : Fin n → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)

private lemma norm_toLp_sq_eq_dotProduct (y : Fin n → ℝ) :
    ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  simp only [sq]

@[simp, grind =]
lemma l2SqNorm_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    l2SqNorm Ω (0 : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) = 0 := by
  simp [l2SqNorm]

@[simp, grind =]
lemma l2Norm_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    l2Norm Ω (0 : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) = 0 := by
  simp [l2Norm]

@[simp, grind =]
lemma lyapunovFn_zero (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    lyapunovFn Ω μ (0 : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) t = 0 := by
  simp [lyapunovFn]

@[simp, grind =]
lemma lyapunovH1_zero (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μgrad : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    lyapunovH1 Ω μ₀ μgrad (0 : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) t = 0 := by
  simp [lyapunovH1, lyapunovFn]

/-- The squared spatial $L^2(\Omega)$ norm is nonnegative. -/
lemma l2SqNorm_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    0 ≤ l2SqNorm Ω v :=
  integral_nonneg fun x ↦ dotProduct_self_nonneg (v x)

/-- The spatial $L^2(\Omega)$ norm is nonnegative. -/
lemma l2Norm_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    0 ≤ l2Norm Ω v :=
  Real.sqrt_nonneg _

@[simp, grind =]
lemma sq_l2Norm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    l2Norm Ω v ^ 2 = l2SqNorm Ω v :=
  Real.sq_sqrt (l2SqNorm_nonneg Ω v)

/-- The weighted $L^2(\Omega)$ Lyapunov functional is nonnegative. -/
lemma lyapunovFn_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (t : ℝ) :
    0 ≤ lyapunovFn Ω μ w t :=
  integral_nonneg fun x ↦ mul_nonneg (dotProduct_self_nonneg (w t x)) (Real.exp_pos _).le

/-- The weighted $H^1(\Omega)$ Lyapunov functional is nonnegative. -/
lemma lyapunovH1_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μgrad : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (t : ℝ) :
    0 ≤ lyapunovH1 Ω μ₀ μgrad w t :=
  add_nonneg (lyapunovFn_nonneg Ω μ₀ w t)
    (Finset.sum_nonneg fun k _ ↦ lyapunovFn_nonneg Ω (μgrad k) _ t)

/-- For every $L^2(\Omega)$ field `v : ℝ^d → ℝ^n`, `l2Norm Ω v` agrees with the real value of
Mathlib's canonical `MeasureTheory.eLpNorm` of exponent `2` on `EuclideanSpace ℝ (Fin n)`. -/
theorem l2Norm_eq_eLpNorm_toReal {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hv : MemLp (fun x ↦ WithLp.toLp 2 (v x)) 2 (volume.restrict Ω)) :
    l2Norm Ω v = (MeasureTheory.eLpNorm (fun x ↦ WithLp.toLp 2 (v x)) 2
      (volume.restrict Ω)).toReal := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
    hv.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, l2Norm, l2SqNorm]
  rw [Real.sqrt_eq_rpow]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact (norm_toLp_sq_eq_dotProduct (v x)).symm
  · norm_num

/-- Lower bound comparing `lyapunovFn` to `l2SqNorm` when the weight `μ` is bounded below by `m`
on a measurable domain `Ω`. -/
theorem exp_mul_l2SqNorm_le_lyapunovFn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {t m : ℝ}
    (hΩ : MeasurableSet Ω)
    (hm : ∀ x ∈ Ω, m ≤ μ x)
    (hint : IntegrableOn (fun x ↦ w t x ⬝ᵥ w t x) Ω)
    (hintμ : IntegrableOn (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x)) Ω) :
    Real.exp m * l2SqNorm Ω (w t) ≤ lyapunovFn Ω μ w t := by
  rw [l2SqNorm_def, lyapunovFn_def, ← integral_const_mul]
  refine setIntegral_mono_on (hint.const_mul (Real.exp m)) hintμ hΩ fun x hx ↦ ?_
  rw [mul_comm (Real.exp m)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hm x hx)) (dotProduct_self_nonneg (w t x))

/-- Upper bound comparing `lyapunovFn` to `l2SqNorm` when the weight `μ` is bounded above by `M`
on a measurable domain `Ω`. -/
theorem lyapunovFn_le_exp_mul_l2SqNorm {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {t M : ℝ}
    (hΩ : MeasurableSet Ω)
    (hM : ∀ x ∈ Ω, μ x ≤ M)
    (hint : IntegrableOn (fun x ↦ w t x ⬝ᵥ w t x) Ω) :
    lyapunovFn Ω μ w t ≤ Real.exp M * l2SqNorm Ω (w t) := by
  by_cases hintμ : IntegrableOn (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x)) Ω
  · rw [l2SqNorm_def, lyapunovFn_def, ← integral_const_mul]
    refine setIntegral_mono_on hintμ (hint.const_mul (Real.exp M)) hΩ fun x hx ↦ ?_
    rw [mul_comm (Real.exp M)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM x hx)) (dotProduct_self_nonneg (w t x))
  · rw [lyapunovFn_def, integral_undef hintμ]
    exact mul_nonneg (Real.exp_pos M).le (l2SqNorm_nonneg Ω (w t))

/-- If `v x ⬝ᵥ v x` is integrable on a measurable set `Ω` and `μ` is a.e.-strongly measurable on
`Ω` with upper bound `μ x ≤ M`, then `(v x ⬝ᵥ v x) * Real.exp (μ x)` is integrable on `Ω`. -/
lemma integrableOn_dotProduct_mul_exp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {M : ℝ}
    (hΩ : MeasurableSet Ω) (hμ_meas : AEStronglyMeasurable μ (volume.restrict Ω))
    (hM : ∀ x ∈ Ω, μ x ≤ M) (hint : IntegrableOn (fun x ↦ v x ⬝ᵥ v x) Ω) :
    IntegrableOn (fun x ↦ (v x ⬝ᵥ v x) * Real.exp (μ x)) Ω := by
  refine (hint.mul_const (Real.exp M)).mono'
    (hint.aestronglyMeasurable.mul (Real.continuous_exp.comp_aestronglyMeasurable hμ_meas)) ?_
  filter_upwards [ae_restrict_mem hΩ] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (dotProduct_self_nonneg (v x)) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM x hx)) (dotProduct_self_nonneg (v x))

/-- Lower bound comparing `lyapunovH1` to the squared $H^1(\Omega)$ norm when all weights `μ₀` and
`μgrad k` are bounded below by `m` on a measurable domain `Ω`. -/
theorem exp_mul_h1SqNorm_le_lyapunovH1 {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μgrad : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {t m : ℝ}
    (hΩ : MeasurableSet Ω)
    (hm₀ : ∀ x ∈ Ω, m ≤ μ₀ x)
    (hmgrad : ∀ k : Fin d, ∀ x ∈ Ω, m ≤ μgrad k x)
    (hint₀ : IntegrableOn (fun x ↦ w t x ⬝ᵥ w t x) Ω)
    (hintμ₀ : IntegrableOn (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ₀ x)) Ω)
    (hintgrad : ∀ k : Fin d, IntegrableOn (fun x ↦
      fderiv ℝ (w t) x (EuclideanSpace.single k 1) ⬝ᵥ
        fderiv ℝ (w t) x (EuclideanSpace.single k 1)) Ω)
    (hintμgrad : ∀ k : Fin d, IntegrableOn (fun x ↦
      (fderiv ℝ (w t) x (EuclideanSpace.single k 1) ⬝ᵥ
        fderiv ℝ (w t) x (EuclideanSpace.single k 1)) * Real.exp (μgrad k x)) Ω) :
    Real.exp m * (l2SqNorm Ω (w t) +
        ∑ k : Fin d, l2SqNorm Ω (fun x ↦ fderiv ℝ (w t) x (EuclideanSpace.single k 1))) ≤
      lyapunovH1 Ω μ₀ μgrad w t := by
  rw [lyapunovH1_def, mul_add, Finset.mul_sum]
  refine add_le_add (exp_mul_l2SqNorm_le_lyapunovFn hΩ hm₀ hint₀ hintμ₀) ?_
  exact Finset.sum_le_sum fun k _ ↦
    exp_mul_l2SqNorm_le_lyapunovFn (w := fun s x ↦ fderiv ℝ (w s) x (EuclideanSpace.single k 1))
      hΩ (hmgrad k) (hintgrad k) (hintμgrad k)

/-- Upper bound comparing `lyapunovH1` to the squared $H^1(\Omega)$ norm when all weights `μ₀` and
`μgrad k` are bounded above by `M` on a measurable domain `Ω`. -/
theorem lyapunovH1_le_exp_mul_h1SqNorm {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μgrad : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {t M : ℝ}
    (hΩ : MeasurableSet Ω)
    (hM₀ : ∀ x ∈ Ω, μ₀ x ≤ M)
    (hMgrad : ∀ k : Fin d, ∀ x ∈ Ω, μgrad k x ≤ M)
    (hint₀ : IntegrableOn (fun x ↦ w t x ⬝ᵥ w t x) Ω)
    (hintgrad : ∀ k : Fin d, IntegrableOn (fun x ↦
      fderiv ℝ (w t) x (EuclideanSpace.single k 1) ⬝ᵥ
        fderiv ℝ (w t) x (EuclideanSpace.single k 1)) Ω) :
    lyapunovH1 Ω μ₀ μgrad w t ≤
      Real.exp M * (l2SqNorm Ω (w t) +
        ∑ k : Fin d, l2SqNorm Ω (fun x ↦ fderiv ℝ (w t) x (EuclideanSpace.single k 1))) := by
  rw [lyapunovH1_def, mul_add, Finset.mul_sum]
  refine add_le_add (lyapunovFn_le_exp_mul_l2SqNorm hΩ hM₀ hint₀) ?_
  exact Finset.sum_le_sum fun k _ ↦
    lyapunovFn_le_exp_mul_l2SqNorm (w := fun s x ↦ fderiv ℝ (w s) x (EuclideanSpace.single k 1))
      hΩ (hMgrad k) (hintgrad k)

end NormsAndLyapunov

/-! ### 2. Exponential Stability in $L^2(\Omega)$ and Differential Grönwall Decay -/

section ExponentialStability

variable {d n : ℕ}

/-- Global exponential stability in $L^2(\Omega)$: there exist positive constants `C₁, C₂ > 0`
such that `‖w(t, ·)‖_{L²(Ω)} ≤ C₁ * exp (-C₂ * t) * ‖w(0, ·)‖_{L²(Ω)}` for all `t ≥ 0`. -/
def IsExpStableL2 (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 0, l2Norm Ω (w t) ≤ C₁ * Real.exp (-C₂ * t) * l2Norm Ω (w 0)

@[simp, grind =]
lemma isExpStableL2_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    IsExpStableL2 Ω w ↔
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 0, l2Norm Ω (w t) ≤ C₁ * Real.exp (-C₂ * t) * l2Norm Ω (w 0) :=
  Iff.rfl

/-- Finite-horizon exponential stability in $L^2(\Omega)$ on `[0, T)`: there exist positive
constants `C₁, C₂ > 0` such that `‖w(t, ·)‖_{L²(Ω)} ≤ C₁ * exp (-C₂ * t) * ‖w(0, ·)‖_{L²(Ω)}`
for all `t ∈ [0, T)`. -/
def IsExpStableL2On (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ∈ Set.Ico 0 T,
    l2Norm Ω (w t) ≤ C₁ * Real.exp (-C₂ * t) * l2Norm Ω (w 0)

@[simp, grind =]
lemma isExpStableL2On_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    IsExpStableL2On T Ω w ↔
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ∈ Set.Ico 0 T,
        l2Norm Ω (w t) ≤ C₁ * Real.exp (-C₂ * t) * l2Norm Ω (w 0) :=
  Iff.rfl

/-- Global exponential stability implies finite-horizon exponential stability on any `[0, T)`. -/
lemma IsExpStableL2.to_on {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} (h : IsExpStableL2 Ω w) :
    IsExpStableL2On T Ω w := by
  rcases h with ⟨C₁, hC₁, C₂, hC₂, hbound⟩
  exact ⟨C₁, hC₁, C₂, hC₂, fun t ht ↦ hbound t ht.1⟩

/-- **Scalar differential Grönwall inequality on `[0, t]`.** If `L` is continuous on `[0, t]`
(`0 ≤ t`) and satisfies `L'(s) ≤ -c * L s` on `(0, t)`, then `L t ≤ exp (-c * t) * L 0`. -/
theorem gronwall_exp_decay_Icc {L : ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn L (Set.Icc 0 t))
    (hderiv : ∀ s ∈ Set.Ioo 0 t, ∃ L', HasDerivAt L L' s ∧ L' ≤ -c * L s) :
    L t ≤ Real.exp (-c * t) * L 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (c * s) * L s
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul hcont
  have hg_deriv : ∀ s ∈ interior (Set.Icc 0 t),
      ∃ g', HasDerivAt g g' s ∧ g' ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    rcases hderiv s hs with ⟨L', hL', hle⟩
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * s) * c) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
    refine ⟨Real.exp (c * s) * c * L s + Real.exp (c * s) * L', hexp.mul hL', ?_⟩
    have hfac : Real.exp (c * s) * c * L s + Real.exp (c * s) * L' =
        Real.exp (c * s) * (c * L s + L') := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hg_anti : AntitoneOn g (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
      (fun s hs ↦ by
        rcases hg_deriv s hs with ⟨_, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rcases hg_deriv s hs with ⟨g', hd, hle⟩; rwa [hd.deriv])
  have h0t : g t ≤ g 0 := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h0t' : Real.exp (c * t) * L t ≤ L 0 := by simpa [g] using h0t
  calc L t = Real.exp (-c * t) * (Real.exp (c * t) * L t) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp (-c * t) * L 0 := mul_le_mul_of_nonneg_left h0t' (Real.exp_pos _).le

/-- **Global scalar differential Grönwall inequality on `[0, ∞)`.** If `L` is continuous on `[0, ∞)`
and satisfies `L'(s) ≤ -c * L s` for all `s > 0`, then `L t ≤ exp (-c * t) * L 0` for all `t ≥ 0`.
-/
theorem gronwall_exp_decay_Ici {L : ℝ → ℝ} {c : ℝ}
    (hcont : ContinuousOn L (Set.Ici 0))
    (hderiv : ∀ s > 0, ∃ L', HasDerivAt L L' s ∧ L' ≤ -c * L s) :
    ∀ t ≥ 0, L t ≤ Real.exp (-c * t) * L 0 := fun _ ht ↦
  gronwall_exp_decay_Icc ht (hcont.mono fun _ hs ↦ hs.1) fun s hs ↦ hderiv s hs.1

/-- **Finite-horizon scalar differential Grönwall inequality on `[0, T)`.** If `L` is continuous on
`[0, T)` and satisfies `L'(s) ≤ -c * L s` for all `s ∈ (0, T)`, then `L t ≤ exp (-c * t) * L 0`
for all `t ∈ [0, T)`. -/
theorem gronwall_exp_decay_Ico {L : ℝ → ℝ} {c T : ℝ}
    (hcont : ContinuousOn L (Set.Ico 0 T))
    (hderiv : ∀ s ∈ Set.Ioo 0 T, ∃ L', HasDerivAt L L' s ∧ L' ≤ -c * L s) :
    ∀ t ∈ Set.Ico 0 T, L t ≤ Real.exp (-c * t) * L 0 := fun _ ht ↦
  gronwall_exp_decay_Icc ht.1 (hcont.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
    fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans ht.2⟩

private lemma l2Norm_le_exp_of_lyapunov_bound {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {m M C_L t : ℝ}
    (hΩ : MeasurableSet Ω) (hμ_meas : AEStronglyMeasurable μ (volume.restrict Ω))
    (hm : ∀ x ∈ Ω, m ≤ μ x) (hM : ∀ x ∈ Ω, μ x ≤ M)
    (hint_t : IntegrableOn (fun x ↦ w t x ⬝ᵥ w t x) Ω)
    (hint_0 : IntegrableOn (fun x ↦ w 0 x ⬝ᵥ w 0 x) Ω)
    (hdecay : lyapunovFn Ω μ w t ≤ Real.exp (-C_L * t) * lyapunovFn Ω μ w 0) :
    l2Norm Ω (w t) ≤
      Real.exp ((M - m) / 2) * Real.exp (-(C_L / 2) * t) * l2Norm Ω (w 0) := by
  have hintμ_t := integrableOn_dotProduct_mul_exp hΩ hμ_meas hM hint_t
  have hlow := exp_mul_l2SqNorm_le_lyapunovFn hΩ hm hint_t hintμ_t
  have hhigh := lyapunovFn_le_exp_mul_l2SqNorm hΩ hM hint_0
  have hsq : l2SqNorm Ω (w t) ≤
      (Real.exp ((M - m) / 2) * Real.exp (-(C_L / 2) * t)) ^ 2 * l2SqNorm Ω (w 0) := by
    have hmul : Real.exp m * l2SqNorm Ω (w t) ≤
        Real.exp (-C_L * t) * (Real.exp M * l2SqNorm Ω (w 0)) :=
      hlow.trans (hdecay.trans (mul_le_mul_of_nonneg_left hhigh (Real.exp_pos _).le))
    have hinv : l2SqNorm Ω (w t) ≤
        Real.exp (-m) * (Real.exp (-C_L * t) * (Real.exp M * l2SqNorm Ω (w 0))) := by
      have := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-m)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    have hexp_eq :
        (Real.exp ((M - m) / 2) * Real.exp (-(C_L / 2) * t)) ^ 2 =
          Real.exp (-m) * (Real.exp (-C_L * t) * Real.exp M) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [hexp_eq, mul_assoc, mul_assoc]
    exact hinv
  have hc_nonneg : 0 ≤ Real.exp ((M - m) / 2) * Real.exp (-(C_L / 2) * t) := by positivity
  calc l2Norm Ω (w t) = Real.sqrt (l2SqNorm Ω (w t)) := rfl
    _ ≤ Real.sqrt ((Real.exp ((M - m) / 2) * Real.exp (-(C_L / 2) * t)) ^ 2 *
          l2SqNorm Ω (w 0)) := Real.sqrt_le_sqrt hsq
    _ = Real.exp ((M - m) / 2) * Real.exp (-(C_L / 2) * t) * l2Norm Ω (w 0) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_nonneg, l2Norm_def]

/-- **Global exponential $L^2(\Omega)$ stability from Lyapunov decay.** If `μ` is a.e.-strongly
measurable and bounded on a measurable domain `Ω` by `m ≤ μ x ≤ M`, `lyapunovFn Ω μ w` is
continuous on `[0, ∞)` and satisfies `L'(s) ≤ -C_L * L s` for `s > 0` with `C_L > 0`, then `w` is
globally exponentially stable in $L^2(\Omega)$ with explicit constants
`C₁ = exp ((M - m) / 2)` and `C₂ = C_L / 2`. -/
theorem isExpStableL2_of_lyapunov_decay {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {m M C_L : ℝ}
    (hΩ : MeasurableSet Ω) (hCL : 0 < C_L)
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Ω))
    (hm : ∀ x ∈ Ω, m ≤ μ x) (hM : ∀ x ∈ Ω, μ x ≤ M)
    (hint : ∀ t ≥ 0, IntegrableOn (fun x ↦ w t x ⬝ᵥ w t x) Ω)
    (hcont : ContinuousOn (lyapunovFn Ω μ w) (Set.Ici 0))
    (hderiv : ∀ s > 0, ∃ L', HasDerivAt (lyapunovFn Ω μ w) L' s ∧
      L' ≤ -C_L * lyapunovFn Ω μ w s) :
    IsExpStableL2 Ω w := by
  refine ⟨Real.exp ((M - m) / 2), Real.exp_pos _, C_L / 2, half_pos hCL, fun t ht ↦ ?_⟩
  exact l2Norm_le_exp_of_lyapunov_bound hΩ hμ_meas hm hM (hint t ht) (hint 0 le_rfl)
    (gronwall_exp_decay_Ici hcont hderiv t ht)

/-- **Finite-horizon exponential $L^2(\Omega)$ stability from Lyapunov decay.** Under the same
boundedness and Lyapunov decay hypotheses on `[0, T)`, `w` is exponentially stable in $L^2(\Omega)$
on `[0, T)` with explicit constants `C₁ = exp ((M - m) / 2)` and `C₂ = C_L / 2`. -/
theorem isExpStableL2On_of_lyapunov_decay {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {m M C_L : ℝ}
    (hΩ : MeasurableSet Ω) (hCL : 0 < C_L)
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Ω))
    (hm : ∀ x ∈ Ω, m ≤ μ x) (hM : ∀ x ∈ Ω, μ x ≤ M)
    (hint : ∀ t ∈ Set.Ico 0 T, IntegrableOn (fun x ↦ w t x ⬝ᵥ w t x) Ω)
    (hcont : ContinuousOn (lyapunovFn Ω μ w) (Set.Ico 0 T))
    (hderiv : ∀ s ∈ Set.Ioo 0 T, ∃ L', HasDerivAt (lyapunovFn Ω μ w) L' s ∧
      L' ≤ -C_L * lyapunovFn Ω μ w s) :
    IsExpStableL2On T Ω w := by
  refine ⟨Real.exp ((M - m) / 2), Real.exp_pos _, C_L / 2, half_pos hCL, fun t ht ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  exact l2Norm_le_exp_of_lyapunov_bound hΩ hμ_meas hm hM (hint t ht) (hint 0 h0)
    (gronwall_exp_decay_Ico hcont hderiv t ht)

end ExponentialStability

/-! ### 3. Differentiation under the Integral Sign for `lyapunovFn` -/

section ParametricDifferentiation

variable {d n : ℕ}

private lemma hasDerivAt_dotProduct_self_mul_exp {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ}
    {t₀ c : ℝ} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t ↦ (f t ⬝ᵥ f t) * c) (2 * ((f t₀ ⬝ᵥ f') * c)) t₀ := by
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin n, f t i * f t i)
      (∑ i : Fin n, (f' i * f t₀ i + f t₀ i * f' i)) t₀ := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hi : HasDerivAt (fun t ↦ f t i) (f' i) t₀ := (hasDerivAt_pi.mp hf) i
    exact hi.mul hi
  have hdot : HasDerivAt (fun t ↦ f t ⬝ᵥ f t) (2 * (f t₀ ⬝ᵥ f')) t₀ := by
    have hval : 2 * (f t₀ ⬝ᵥ f') = ∑ i : Fin n, (f' i * f t₀ i + f t₀ i * f' i) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hval]
    exact hsum
  simpa [mul_assoc] using hdot.mul_const c

/-- **Differentiation under the integral sign for `lyapunovFn` (dominated-convergence form).**
Under local measurability, integrability at `t₀`, pointwise time differentiability on a
neighborhood `s ∈ 𝓝 t₀`, and an integrable dominating bound `bound` on the time derivative of the
integrand, `lyapunovFn Ω μ w` has derivative
`2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x)` at `t₀`. -/
theorem hasDerivAt_lyapunovFn_of_dominated {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w w_t : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {bound : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x)) (volume.restrict Ω))
    (hF_int : IntegrableOn (fun x ↦ (w t₀ x ⬝ᵥ w t₀ x) * Real.exp (μ x)) Ω)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ 2 * ((w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x))) (volume.restrict Ω))
    (hbound : ∀ᵐ x ∂volume.restrict Ω, ∀ t ∈ s,
      ‖2 * ((w t x ⬝ᵥ w_t t x) * Real.exp (μ x))‖ ≤ bound x)
    (hbound_int : IntegrableOn bound Ω)
    (hdiff : ∀ᵐ x ∂volume.restrict Ω, ∀ t ∈ s, HasDerivAt (fun τ ↦ w τ x) (w_t t x) t) :
    HasDerivAt (lyapunovFn Ω μ w)
      (2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x)) t₀ := by
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x))
    (F' := fun t x ↦ 2 * ((w t x ⬝ᵥ w_t t x) * Real.exp (μ x)))
    (bound := bound) (μ := volume.restrict Ω)
    hs hF_meas hF_int hF'_meas hbound hbound_int
    (hdiff.mono fun x hx t ht ↦ hasDerivAt_dotProduct_self_mul_exp (hx t ht))).2
  rw [integral_const_mul] at hmain
  have hfun : (fun t ↦ ∫ x in Ω, (w t x ⬝ᵥ w t x) * Real.exp (μ x)) = lyapunovFn Ω μ w := by
    ext t; exact (lyapunovFn_def Ω μ w t).symm
  rwa [hfun] at hmain

/-- **Differentiation under the integral sign for `lyapunovFn` on bounded measurable domains.**
When `Ω` is measurable and bounded, `μ` is continuous on `closure Ω`, `w` and `w_t` are continuous
on `(a, b) × closure Ω` with `t₀ ∈ (a, b)`, and `∂_t w = w_t` on `(a, b) × Ω`, `lyapunovFn Ω μ w`
is differentiable at `t₀` with derivative `2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x)`.
-/
theorem hasDerivAt_lyapunovFn_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w w_t : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {a b t₀ : ℝ}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (ht₀ : t₀ ∈ Set.Ioo a b)
    (hμ : ContinuousOn μ (closure Ω))
    (hw : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ioo a b ×ˢ closure Ω))
    (hwt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_t p.1 p.2)
      (Set.Ioo a b ×ˢ closure Ω))
    (hdiff : ∀ t ∈ Set.Ioo a b, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ w τ x) (w_t t x) t) :
    HasDerivAt (lyapunovFn Ω μ w)
      (2 * ∫ x in Ω, (w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x)) t₀ := by
  have hcl_cpt : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure
  have hΩ_lt_top : volume Ω < ⊤ := hΩb.measure_lt_top
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds ht₀)
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_sub : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ Set.Ioo a b := fun t ht ↦ by
    refine hr_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, show δ = r / 2 from rfl]
  have hK_cpt : IsCompact (Set.Icc (t₀ - δ) (t₀ + δ) ×ˢ closure Ω) :=
    isCompact_Icc.prod hcl_cpt
  have hK_sub : Set.Icc (t₀ - δ) (t₀ + δ) ×ˢ closure Ω ⊆ Set.Ioo a b ×ˢ closure Ω :=
    Set.prod_mono hIcc_sub Subset.rfl
  have hcont_dot : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ p.2) := by
    simp only [dotProduct]
    fun_prop
  have hcont_F : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (w p.1 p.2 ⬝ᵥ w p.1 p.2) * Real.exp (μ p.2)) (Set.Ioo a b ×ˢ closure Ω) :=
    (hcont_dot.comp_continuousOn (hw.prodMk hw)).mul
      ((Real.continuous_exp.comp_continuousOn hμ).comp continuousOn_snd fun _ hp ↦ hp.2)
  have hcont_F' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      2 * ((w p.1 p.2 ⬝ᵥ w_t p.1 p.2) * Real.exp (μ p.2))) (Set.Ioo a b ×ˢ closure Ω) :=
    continuousOn_const.mul ((hcont_dot.comp_continuousOn (hw.prodMk hwt)).mul
      ((Real.continuous_exp.comp_continuousOn hμ).comp continuousOn_snd fun _ hp ↦ hp.2))
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn (hcont_F'.mono hK_sub)
  have hmeas_at : ∀ t ∈ Set.Ioo a b,
      AEStronglyMeasurable (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x)) (volume.restrict Ω) := by
    intro t ht
    have hct : ContinuousOn (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x)) (closure Ω) :=
      hcont_F.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
    exact (hct.mono subset_closure).aestronglyMeasurable hΩm
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x)) (volume.restrict Ω) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) hmeas_at
  have hF_int : IntegrableOn (fun x ↦ (w t₀ x ⬝ᵥ w t₀ x) * Real.exp (μ x)) Ω := by
    have hct : ContinuousOn (fun x ↦ (w t₀ x ⬝ᵥ w t₀ x) * Real.exp (μ x)) (closure Ω) :=
      hcont_F.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht₀, hx⟩
    exact (hct.integrableOn_compact hcl_cpt).mono_set subset_closure
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ 2 * ((w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x))) (volume.restrict Ω) := by
    have hct : ContinuousOn (fun x ↦ 2 * ((w t₀ x ⬝ᵥ w_t t₀ x) * Real.exp (μ x))) (closure Ω) :=
      hcont_F'.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht₀, hx⟩
    exact (hct.mono subset_closure).aestronglyMeasurable hΩm
  have hbound : ∀ᵐ x ∂volume.restrict Ω, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      ‖2 * ((w t x ⬝ᵥ w_t t x) * Real.exp (μ x))‖ ≤ M :=
    (ae_restrict_mem hΩm).mono fun x hx t ht ↦ hM (t, x) ⟨ht, subset_closure hx⟩
  have hbound_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ M) Ω :=
    integrableOn_const hΩ_lt_top.ne
  have hdiff_ae : ∀ᵐ x ∂volume.restrict Ω, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ ↦ w τ x) (w_t t x) t :=
    (ae_restrict_mem hΩm).mono fun x hx t ht ↦ hdiff t (hIcc_sub ht) x hx
  exact hasDerivAt_lyapunovFn_of_dominated
    (Icc_mem_nhds (by linarith) (by linarith))
    hF_meas hF_int hF'_meas hbound hbound_int hdiff_ae

private lemma continuousWithinAt_lyapunovFn_of_compact_nhds {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {s K : Set ℝ} {t₀ : ℝ}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (ht₀ : t₀ ∈ s)
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ s) (hK_nhds : K ∈ 𝓝[s] t₀)
    (hμ : ContinuousOn μ (closure Ω))
    (hw : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (s ×ˢ closure Ω)) :
    ContinuousWithinAt (lyapunovFn Ω μ w) s t₀ := by
  have hcl_cpt : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure
  have hcont_dot : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ p.2) := by
    simp only [dotProduct]
    fun_prop
  have hcont_F : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (w p.1 p.2 ⬝ᵥ w p.1 p.2) * Real.exp (μ p.2)) (s ×ˢ closure Ω) :=
    (hcont_dot.comp_continuousOn (hw.prodMk hw)).mul
      ((Real.continuous_exp.comp_continuousOn hμ).comp continuousOn_snd fun _ hp ↦ hp.2)
  obtain ⟨M, hM⟩ := (hK_cpt.prod hcl_cpt).exists_bound_of_continuousOn
    (hcont_F.mono (Set.prod_mono hK_sub Subset.rfl))
  have hF_meas : ∀ᶠ t in 𝓝[s] t₀,
      AEStronglyMeasurable (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x)) (volume.restrict Ω) :=
    Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦
      ((hcont_F.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩).mono
        subset_closure).aestronglyMeasurable hΩm
  have hF_bound : ∀ᶠ t in 𝓝[s] t₀, ∀ᵐ x ∂volume.restrict Ω,
      ‖(w t x ⬝ᵥ w t x) * Real.exp (μ x)‖ ≤ M :=
    Filter.mem_of_superset hK_nhds fun t ht ↦
      (ae_restrict_mem hΩm).mono fun x hx ↦ hM (t, x) ⟨ht, subset_closure hx⟩
  have hF_cont : ∀ᵐ x ∂volume.restrict Ω,
      ContinuousWithinAt (fun t ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x)) s t₀ :=
    (ae_restrict_mem hΩm).mono fun x hx ↦
      (hcont_F.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦
        ⟨ht, subset_closure hx⟩).continuousWithinAt ht₀
  have hfun : lyapunovFn Ω μ w = fun t ↦ ∫ x in Ω, (w t x ⬝ᵥ w t x) * Real.exp (μ x) := by
    ext t; exact lyapunovFn_def Ω μ w t
  rw [hfun]
  exact continuousWithinAt_of_dominated hF_meas hF_bound
    (integrableOn_const hΩb.measure_lt_top.ne) hF_cont

/-- **Continuity of `lyapunovFn` on `[a, b)` for continuous fields on bounded measurable domains.**
-/
theorem continuousOn_lyapunovFn_Ico_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {a b : ℝ}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hμ : ContinuousOn μ (closure Ω))
    (hw : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ico a b ×ˢ closure Ω)) :
    ContinuousOn (lyapunovFn Ω μ w) (Set.Ico a b) := by
  intro t₀ ht₀
  let δ : ℝ := (b - t₀) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr ht₀.2)
  have hK_sub : Set.Icc a (t₀ + δ) ⊆ Set.Ico a b := fun t ht ↦
    ⟨ht.1, by linarith [ht.2, show δ = (b - t₀) / 2 from rfl]⟩
  have hK_nhds : Set.Icc a (t₀ + δ) ∈ 𝓝[Set.Ico a b] t₀ := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio (t₀ + δ), isOpen_Iio, lt_add_of_pos_right t₀ hδ,
      fun t ht ↦ ⟨ht.2.1, le_of_lt ht.1⟩⟩
  exact continuousWithinAt_lyapunovFn_of_compact_nhds hΩm hΩb ht₀ isCompact_Icc hK_sub hK_nhds
    hμ hw

/-- **Continuity of `lyapunovFn` on `[a, ∞)` for continuous fields on bounded measurable domains.**
-/
theorem continuousOn_lyapunovFn_Ici_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {a : ℝ}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hμ : ContinuousOn μ (closure Ω))
    (hw : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2)
      (Set.Ici a ×ˢ closure Ω)) :
    ContinuousOn (lyapunovFn Ω μ w) (Set.Ici a) := by
  intro t₀ ht₀
  have hK_sub : Set.Icc a (t₀ + 1) ⊆ Set.Ici a := fun _ ht ↦ ht.1
  have hK_nhds : Set.Icc a (t₀ + 1) ∈ 𝓝[Set.Ici a] t₀ := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀,
      fun t ht ↦ ⟨ht.2, le_of_lt ht.1⟩⟩
  exact continuousWithinAt_lyapunovFn_of_compact_nhds hΩm hΩb ht₀ isCompact_Icc hK_sub hK_nhds
    hμ hw

end ParametricDifferentiation

/-! ### 4. Exact Gauss–Green Divergence Formula on Bounded Lipschitz Domains -/

section BoundedLipschitzGaussGreen

/-- **Exact Gauss–Green divergence theorem on bounded Lipschitz domains in `ℝ^d`.**
For every bounded Lipschitz domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` and every `C¹` vector field
`φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`, the volume integral of the divergence
`tr (Dφ)` over `Ω` equals the `(d - 1)`-dimensional Euclidean Hausdorff surface integral of
`⟪φ, ν_Ω⟫` over the reduced boundary `∂*Ω`. -/
theorem integral_trace_fderiv_eq_reducedBoundary {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
          ∂μHE[d - 1] := by
  let W := EuclideanSpace ℝ (Fin d)
  let rb := TauCeti.reducedBoundary volume (⊤ : Opens W) Ω
  let ν := TauCeti.outerNormal volume (⊤ : Opens W) Ω
  have hΩb : Bornology.IsBounded Ω := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hKc : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure
  obtain ⟨χ, hχ, _, hχ1, hχc, _⟩ := hKc.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let φ' : W → W := fun x ↦ χ x • φ x
  have hφ' : ContDiff ℝ 1 φ' := (hχ.of_le (by simp)).smul hφ
  have h_eq_on : ∀ x ∈ closure Ω, φ' =ᶠ[𝓝 x] φ := fun x hx ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ1 hx)] with y hy
    simp [φ', show χ y = 1 from interior_subset hy]
  have hGG :=
    hΩ.hasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal
      hφ' hχc.smul_right (subset_univ _)
  rw [finrank_euclideanSpace_fin] at hGG
  have hLHS : ∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ x : W →ₗ[ℝ] W) =
      ∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ' x : W →ₗ[ℝ] W) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      rw [(h_eq_on x (subset_closure hx)).fderiv_eq]
  have hRHS : ∫ y in rb, ⟪φ' y, ν y⟫_ℝ ∂μHE[d - 1] = ∫ y in rb, ⟪φ y, ν y⟫_ℝ ∂μHE[d - 1] :=
    setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun y hy ↦ by
      rw [(h_eq_on y (frontier_subset_closure
        (TauCeti.reducedBoundary_subset_frontier hy))).eq_of_nhds]
  change ∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ x : W →ₗ[ℝ] W) =
    ∫ y in rb, ⟪φ y, ν y⟫_ℝ ∂μHE[d - 1]
  rw [hLHS, hGG, hRHS]

end BoundedLipschitzGaussGreen

/-! ### 5. Boundary Feedback Control Simplifications -/

section BoundaryPartition

variable {X : Type*} {n : ℕ}

/-- Outflow boundary subset `Γ_i⁺ = {x ∈ Γ | 0 ≤ λ_i(x)}` for the `i`-th characteristic speed. -/
def boundaryPosPart (Γ : Set X) (lam : Fin n → X → ℝ) (i : Fin n) : Set X :=
  {x ∈ Γ | 0 ≤ lam i x}

/-- Definitional unfolding of `boundaryPosPart`. -/
lemma boundaryPosPart_def (Γ : Set X) (lam : Fin n → X → ℝ) (i : Fin n) :
    boundaryPosPart Γ lam i = {x ∈ Γ | 0 ≤ lam i x} := by rfl

@[simp, grind =]
lemma mem_boundaryPosPart {Γ : Set X} {lam : Fin n → X → ℝ} {i : Fin n} {x : X} :
    x ∈ boundaryPosPart Γ lam i ↔ x ∈ Γ ∧ 0 ≤ lam i x := Iff.rfl

/-- Inflow boundary subset `Γ_i⁻ = {x ∈ Γ | λ_i(x) < 0}` for the `i`-th characteristic speed. -/
def boundaryNegPart (Γ : Set X) (lam : Fin n → X → ℝ) (i : Fin n) : Set X :=
  {x ∈ Γ | lam i x < 0}

/-- Definitional unfolding of `boundaryNegPart`. -/
lemma boundaryNegPart_def (Γ : Set X) (lam : Fin n → X → ℝ) (i : Fin n) :
    boundaryNegPart Γ lam i = {x ∈ Γ | lam i x < 0} := by rfl

@[simp, grind =]
lemma mem_boundaryNegPart {Γ : Set X} {lam : Fin n → X → ℝ} {i : Fin n} {x : X} :
    x ∈ boundaryNegPart Γ lam i ↔ x ∈ Γ ∧ lam i x < 0 := Iff.rfl

/-- The outflow and inflow parts `boundaryPosPart Γ lam i` and `boundaryNegPart Γ lam i` are
disjoint. -/
lemma disjoint_boundaryPosPart_boundaryNegPart (Γ : Set X) (lam : Fin n → X → ℝ) (i : Fin n) :
    Disjoint (boundaryPosPart Γ lam i) (boundaryNegPart Γ lam i) :=
  Set.disjoint_left.2 fun _ hxpos hxneg ↦ not_lt.mpr hxpos.2 hxneg.2

/-- The outflow and inflow parts partition `Γ`. -/
@[simp, grind =]
lemma boundaryPosPart_union_boundaryNegPart (Γ : Set X) (lam : Fin n → X → ℝ) (i : Fin n) :
    boundaryPosPart Γ lam i ∪ boundaryNegPart Γ lam i = Γ := by
  ext x
  simp only [mem_union, mem_boundaryPosPart, mem_boundaryNegPart]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (le_or_gt 0 (lam i x)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩

end BoundaryPartition

section BoundaryControl

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- Boundary feedback inequality controlling the weighted inflow quadratic energy by the weighted
outflow quadratic energy:
`-∑ i, ∫_{Γ_i⁻} λ_i(x) ũ_i(x)² exp(μ(x)) dσ ≤ ∑ i, ∫_{Γ_i⁺} λ_i(x) q_i(x)² exp(μ(x)) dσ`. -/
def BoundaryFeedbackIneq (σ : Measure X) (Γ : Set X) (lam : Fin n → X → ℝ)
    (μ : X → ℝ) (q utilde : Fin n → X → ℝ) : Prop :=
  -(∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i, lam i x * (utilde i x) ^ 2 * Real.exp (μ x) ∂σ) ≤
    ∑ i : Fin n, ∫ x in boundaryPosPart Γ lam i, lam i x * (q i x) ^ 2 * Real.exp (μ x) ∂σ

@[simp, grind =]
lemma boundaryFeedbackIneq_iff (σ : Measure X) (Γ : Set X) (lam : Fin n → X → ℝ)
    (μ : X → ℝ) (q utilde : Fin n → X → ℝ) :
    BoundaryFeedbackIneq σ Γ lam μ q utilde ↔
      -(∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i,
          lam i x * (utilde i x) ^ 2 * Real.exp (μ x) ∂σ) ≤
        ∑ i : Fin n, ∫ x in boundaryPosPart Γ lam i,
          lam i x * (q i x) ^ 2 * Real.exp (μ x) ∂σ := Iff.rfl

/-- Algebraic equivalence between `BoundaryFeedbackIneq` and nonnegativity of the total boundary
energy flux `∑ i, ∫_{Γ_i⁻} ... + ∑ i, ∫_{Γ_i⁺} ...`. -/
theorem boundaryFeedbackIneq_iff_sum_nonneg (σ : Measure X) (Γ : Set X) (lam : Fin n → X → ℝ)
    (μ : X → ℝ) (q utilde : Fin n → X → ℝ) :
    BoundaryFeedbackIneq σ Γ lam μ q utilde ↔
      0 ≤ (∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i,
            lam i x * (utilde i x) ^ 2 * Real.exp (μ x) ∂σ) +
          ∑ i : Fin n, ∫ x in boundaryPosPart Γ lam i,
            lam i x * (q i x) ^ 2 * Real.exp (μ x) ∂σ := by
  rw [boundaryFeedbackIneq_iff, neg_le_iff_add_nonneg']

/-- Spatially uniform feedback controls `utilde i x = c i`: the squared control values factor out
of each inflow boundary integral. -/
theorem boundaryFeedbackIneq_uniformSpace_iff (σ : Measure X) (Γ : Set X) (lam : Fin n → X → ℝ)
    (μ : X → ℝ) (q : Fin n → X → ℝ) (c : Fin n → ℝ) :
    BoundaryFeedbackIneq σ Γ lam μ q (fun i _ ↦ c i) ↔
      -(∑ i : Fin n, (c i) ^ 2 *
          ∫ x in boundaryNegPart Γ lam i, lam i x * Real.exp (μ x) ∂σ) ≤
        ∑ i : Fin n, ∫ x in boundaryPosPart Γ lam i,
          lam i x * (q i x) ^ 2 * Real.exp (μ x) ∂σ := by
  rw [boundaryFeedbackIneq_iff]
  have hEq : (∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i,
        lam i x * (c i) ^ 2 * Real.exp (μ x) ∂σ) =
      ∑ i : Fin n, (c i) ^ 2 * ∫ x in boundaryNegPart Γ lam i, lam i x * Real.exp (μ x) ∂σ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [hEq]

/-- Component-uniform feedback controls `utilde i x = utilde₀ x`: the same feedback control
function is applied across all characteristic components. -/
theorem boundaryFeedbackIneq_uniformComp_iff (σ : Measure X) (Γ : Set X) (lam : Fin n → X → ℝ)
    (μ : X → ℝ) (q : Fin n → X → ℝ) (utilde₀ : X → ℝ) :
    BoundaryFeedbackIneq σ Γ lam μ q (fun _ x ↦ utilde₀ x) ↔
      -(∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i,
          (utilde₀ x) ^ 2 * lam i x * Real.exp (μ x) ∂σ) ≤
        ∑ i : Fin n, ∫ x in boundaryPosPart Γ lam i,
          lam i x * (q i x) ^ 2 * Real.exp (μ x) ∂σ := by
  rw [boundaryFeedbackIneq_iff]
  have hEq : (∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i,
        lam i x * (utilde₀ x) ^ 2 * Real.exp (μ x) ∂σ) =
      ∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i,
        (utilde₀ x) ^ 2 * lam i x * Real.exp (μ x) ∂σ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ext x; ring
  rw [hEq]

/-- Spatially and component-uniform scalar control `utilde i x = c`: when the weighted inflow
factor `D = -(∑ i, ∫_{Γ_i⁻} λ_i(x) exp(μ(x)) dσ)` is strictly positive, `BoundaryFeedbackIneq`
holds if and only if `c^2 ≤ D⁻¹ * RHS`. -/
theorem boundaryFeedbackIneq_uniformScalar_iff (σ : Measure X) (Γ : Set X) (lam : Fin n → X → ℝ)
    (μ : X → ℝ) (q : Fin n → X → ℝ) (c : ℝ)
    (hD : 0 < -(∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i, lam i x * Real.exp (μ x) ∂σ)) :
    BoundaryFeedbackIneq σ Γ lam μ q (fun _ _ ↦ c) ↔
      c ^ 2 ≤ (-(∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i, lam i x * Real.exp (μ x) ∂σ))⁻¹ *
        ∑ i : Fin n, ∫ x in boundaryPosPart Γ lam i,
          lam i x * (q i x) ^ 2 * Real.exp (μ x) ∂σ := by
  rw [boundaryFeedbackIneq_uniformSpace_iff, ← Finset.mul_sum, ← mul_neg]
  set D : ℝ := -(∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i, lam i x * Real.exp (μ x) ∂σ)
  set R : ℝ := ∑ i : Fin n, ∫ x in boundaryPosPart Γ lam i,
    lam i x * (q i x) ^ 2 * Real.exp (μ x) ∂σ
  constructor
  · intro h
    calc c ^ 2 = D⁻¹ * (c ^ 2 * D) := by field_simp [hD.ne']
      _ ≤ D⁻¹ * R := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hD.le)
  · intro h
    calc c ^ 2 * D ≤ (D⁻¹ * R) * D := mul_le_mul_of_nonneg_right h hD.le
      _ = R := by field_simp [hD.ne']

/-- Explicit scalar boundary feedback control law: whenever the weighted inflow denominator
`D = -(∑ i, ∫_{Γ_i⁻} λ_i(x) exp(μ(x)) dσ)` is strictly positive, the outflow boundary sets
`boundaryPosPart Γ lam i` are measurable, and `C ∈ [-1, 1]`, the scalar feedback control
`c = C * Real.sqrt (D⁻¹ * RHS)` satisfies `BoundaryFeedbackIneq`. -/
theorem boundaryFeedbackIneq_explicit_control (σ : Measure X) (Γ : Set X) (lam : Fin n → X → ℝ)
    (μ : X → ℝ) (q : Fin n → X → ℝ) {C : ℝ} (hC : C ∈ Set.Icc (-1) 1)
    (hD : 0 < -(∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i, lam i x * Real.exp (μ x) ∂σ))
    (hpos : ∀ i : Fin n, MeasurableSet (boundaryPosPart Γ lam i)) :
    let D := -(∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i, lam i x * Real.exp (μ x) ∂σ)
    let R := ∑ i : Fin n, ∫ x in boundaryPosPart Γ lam i,
      lam i x * (q i x) ^ 2 * Real.exp (μ x) ∂σ
    BoundaryFeedbackIneq σ Γ lam μ q (fun _ _ ↦ C * Real.sqrt (D⁻¹ * R)) := by
  dsimp only
  rw [boundaryFeedbackIneq_uniformScalar_iff σ Γ lam μ q _ hD]
  set D := -(∑ i : Fin n, ∫ x in boundaryNegPart Γ lam i, lam i x * Real.exp (μ x) ∂σ)
  set R := ∑ i : Fin n, ∫ x in boundaryPosPart Γ lam i,
    lam i x * (q i x) ^ 2 * Real.exp (μ x) ∂σ
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦
    setIntegral_nonneg (hpos i) fun x hx ↦
      mul_nonneg (mul_nonneg hx.2 (sq_nonneg _)) (Real.exp_pos _).le
  have hDR : 0 ≤ D⁻¹ * R := mul_nonneg (inv_nonneg.mpr hD.le) hR
  have hCsq : C ^ 2 ≤ 1 := by nlinarith [hC.1, hC.2]
  rw [mul_pow, Real.sq_sqrt hDR]
  exact mul_le_of_le_one_left hDR hCsq

end BoundaryControl

end Papers.arxiv_2303_05598
