module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Entropy and Weak Solutions for a Degenerate Nonlinear Parabolic Equation

Formalizes the foundational definitions and basic properties from Section 1 and the scaling
reduction of Section 2 of Panov (arXiv:2301.13292) for the degenerate nonlinear parabolic Cauchy
problem
$$\partial_t u + v(u)\,\partial_x u - t\,\partial_x(a^2(u)\,\partial_x u) = 0, \quad
  u(0, x) = u_0(x)$$
on $\Pi = \{(t, x) \in \mathbb{R}^2 : t > 0\}$, under standard Lean axioms.

## Main declarations

- Domain and potentials: `upperHalfPlanePi`, `advectiveFlux`, `diffusionPotential`, together with
  evaluation, monotonicity, Lipschitz continuity, differentiability, and piecewise-constant
  increment formulas.
- Test-function calculus on `TestFunction upperHalfPlanePi ℝ 2` ($C_0^2(\Pi)$): `dt`, `dx`, `dxx`,
  vanishing integrals (`integral_dt_testFunction_eq_zero`, `integral_dx_testFunction_eq_zero`,
  `integral_fst_mul_dxx_testFunction_eq_zero`), and `exists_nonneg_testFunction_ge_one_on`.
- Entropy and weak solutions: `IsParabolicEntropySolution`,
  `IsParabolicEntropySolution.locallyIntegrableOn_diffusion_sq_of_memLp_top`,
  `IsParabolicWeakSolution`, `IsParabolicEntropySolution.isParabolicWeakSolution`, and
  `IsParabolicEntropySolution.isParabolicWeakSolution_of_memLp`.
- Kružkov specialization: `IsKruzkovParabolicReduction` and
  `isParabolicEntropySolution_iff_isKruzkovParabolicReduction`.
- Classical $C^2$ PDE and scaling invariance:
  `continuousOn_eq_zero_of_integral_mul_testFunction_eq_zero`,
  `IsParabolicWeakSolution.classical_pde_on`, `IsParabolicEntropySolution.classical_pde_on`,
  `IsParabolicEntropySolution.scale`, and `eq_div_of_scale_invariant`.
- Non-vacuity and selectivity witnesses: `neBot_nhdsWithin_Ioi_zero_inf_ae`,
  `isParabolicEntropySolution_const`, `not_isParabolicEntropySolution_step`.

## Source correspondence

- `NonltDiff.tex`:
  - L41--56, `\label{2}`: `upperHalfPlanePi`, `advectiveFlux`, `diffusionPotential`.
  - L59--76, `\label{eni}`: `IsParabolicEntropySolution`.
  - L45--48, L77, `\label{con}`: `IsKruzkovParabolicReduction`,
    `isParabolicEntropySolution_iff_isKruzkovParabolicReduction`.
  - L78--82: `IsParabolicWeakSolution`, `IsParabolicEntropySolution.isParabolicWeakSolution`.
  - L84: `IsParabolicWeakSolution.classical_pde_on`,
    `IsParabolicEntropySolution.classical_pde_on`.
  - L132--134: `IsParabolicEntropySolution.scale`, `eq_div_of_scale_invariant`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory TopologicalSpace
open scoped Distributions ENNReal NNReal Pointwise Topology

/-! ### Section 1: Half-Plane Domain and Potentials -/

section DomainAndPotentials

/-- The upper half-plane domain $\Pi = \{(t, x) \in \mathbb{R}^2 \mid t > 0\}$. -/
def upperHalfPlanePi : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < p.1}, isOpen_lt continuous_const continuous_fst⟩

/-- Definitional equality for `upperHalfPlanePi`. -/
lemma upperHalfPlanePi_def :
    upperHalfPlanePi = ⟨{p : ℝ × ℝ | 0 < p.1}, isOpen_lt continuous_const continuous_fst⟩ := by
  rw [upperHalfPlanePi]

/-- Membership characterization for the underlying set of `upperHalfPlanePi`. -/
@[grind =]
lemma mem_coe_upperHalfPlanePi (p : ℝ × ℝ) :
    p ∈ (upperHalfPlanePi : Set (ℝ × ℝ)) ↔ 0 < p.1 := by rw [upperHalfPlanePi]; exact Iff.rfl

/-- Membership characterization for `upperHalfPlanePi`. -/
@[simp, grind =]
lemma mem_upperHalfPlanePi (p : ℝ × ℝ) : p ∈ upperHalfPlanePi ↔ 0 < p.1 := by
  rw [← SetLike.mem_coe, mem_coe_upperHalfPlanePi]

/-- Set equality between `upperHalfPlanePi` and `Set.Ioi 0 ×ˢ Set.univ`. -/
lemma upperHalfPlanePi_eq_Ioi_prod_univ :
    (upperHalfPlanePi : Set (ℝ × ℝ)) = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by ext p; simp

private lemma intervalIntegrable_of_locallyIntegrable {g : ℝ → ℝ}
    (hg : LocallyIntegrable g volume) (a b : ℝ) : IntervalIntegrable g volume a b :=
  intervalIntegrable_iff.mpr ((hg.integrableOn_isCompact isCompact_uIcc).mono_set
    Set.uIoc_subset_uIcc)

private lemma ae_abs_le_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g ∞ μ) : ∀ᵐ x ∂μ, |g x| ≤ (eLpNorm g ∞ μ).toReal := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup g μ] with x hx
  simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
    (hx.trans eLpNormEssSup_le_eLpNorm_top)

private lemma locallyIntegrable_of_memLp_top {g : ℝ → ℝ} (hg : MemLp g ∞ volume) :
    LocallyIntegrable g volume := fun x ↦
  ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x 1).measure_lt_top⟩
    (hg.restrict (Metric.closedBall x 1)).integrable le_top⟩

private lemma locallyIntegrable_sq_of_memLp_top {g : ℝ → ℝ} (hg : MemLp g ∞ volume) :
    LocallyIntegrable (fun s ↦ g s ^ 2) volume := fun x ↦ by
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)
      (C := (eLpNorm g ∞ volume).toReal ^ 2)).mono'
      (hg.aestronglyMeasurable.pow 2).restrict ?_⟩
  filter_upwards [ae_restrict_of_ae (ae_abs_le_eLpNorm_top hg)] with s hs
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g s))] using
    sq_abs (g s) ▸ pow_le_pow_left₀ (abs_nonneg _) hs 2

/-- The advective flux potential $\varphi(u) = \int_0^u v(s)\,ds$ satisfying $\varphi' = v$. -/
def advectiveFlux (v : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, v s

/-- Unapplied definitional equality for `advectiveFlux`. -/
lemma advectiveFlux_def (v : ℝ → ℝ) :
    advectiveFlux v = fun u ↦ ∫ s in (0 : ℝ)..u, v s := by ext _; rw [advectiveFlux]

/-- Pointwise evaluation formula for `advectiveFlux`. -/
@[simp, grind =]
lemma advectiveFlux_apply (v : ℝ → ℝ) (u : ℝ) :
    advectiveFlux v u = ∫ s in (0 : ℝ)..u, v s := by rw [advectiveFlux]

/-- Normalization of `advectiveFlux` at zero: $\varphi(0) = 0$. -/
lemma advectiveFlux_zero (v : ℝ → ℝ) : advectiveFlux v 0 = 0 := by simp

/-- Increment formula for `advectiveFlux` between two states $u_1$ and $u_2$. -/
lemma advectiveFlux_sub_advectiveFlux {v : ℝ → ℝ} (hv : LocallyIntegrable v volume)
    (u₁ u₂ : ℝ) : advectiveFlux v u₂ - advectiveFlux v u₁ = ∫ s in u₁..u₂, v s := by
  simp only [advectiveFlux_apply]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_locallyIntegrable hv 0 u₁)
    (intervalIntegrable_of_locallyIntegrable hv u₁ u₂)]

/-- Global Lipschitz bound on `advectiveFlux v` when $|v| \le M$ everywhere. -/
lemma abs_advectiveFlux_sub_le {v : ℝ → ℝ} {M : ℝ} (hv_meas : LocallyIntegrable v volume)
    (hv : ∀ u, |v u| ≤ M) (u₁ u₂ : ℝ) :
    |advectiveFlux v u₂ - advectiveFlux v u₁| ≤ M * |u₂ - u₁| := by
  rw [advectiveFlux_sub_advectiveFlux hv_meas]
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u₁) (b := u₂) (C := M) (f := v) fun s _ ↦ by simpa [Real.norm_eq_abs] using hv s

/-- Bundled `LipschitzWith` continuity of `advectiveFlux v` when $|v| \le M$. -/
lemma lipschitzWith_advectiveFlux {v : ℝ → ℝ} {M : ℝ≥0} (hv_meas : LocallyIntegrable v volume)
    (hv : ∀ u, |v u| ≤ (M : ℝ)) : LipschitzWith M (advectiveFlux v) :=
  LipschitzWith.of_dist_le_mul fun u₂ u₁ ↦ by
    simpa [Real.dist_eq] using abs_advectiveFlux_sub_le hv_meas hv u₁ u₂

/-- Continuity of `advectiveFlux v` for any locally integrable velocity `v`. -/
lemma continuous_advectiveFlux {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) :
    Continuous (advectiveFlux v) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable hv) 0

/-- Derivative of `advectiveFlux v` at every continuity point of `v`: $\varphi'(u) = v(u)$. -/
lemma hasDerivAt_advectiveFlux {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) {u : ℝ}
    (hu : ContinuousAt v u) : HasDerivAt (advectiveFlux v) (v u) u :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_locallyIntegrable hv 0 u)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter hu

/-- Increment formula for `advectiveFlux v` on an interval where `v` is constant. -/
lemma advectiveFlux_sub_eq_mul_of_eqOn {v : ℝ → ℝ} (hv : LocallyIntegrable v volume)
    {u₁ u₂ c : ℝ} (hle : u₁ ≤ u₂) (hconst : ∀ s ∈ Set.Ioo u₁ u₂, v s = c) :
    advectiveFlux v u₂ - advectiveFlux v u₁ = c * (u₂ - u₁) := by
  rw [advectiveFlux_sub_advectiveFlux hv, intervalIntegral.integral_of_le hle,
    setIntegral_congr_ae measurableSet_Ioc (by
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ u₂} = 0)] with s hs
      exact fun hmem ↦ hconst s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle, mul_comm]

/-- The diffusion potential $A(u) = \int_0^u a(s)^2\,ds$ satisfying $A' = a^2$. -/
def diffusionPotential (a : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, a s ^ 2

/-- Unapplied definitional equality for `diffusionPotential`. -/
lemma diffusionPotential_def (a : ℝ → ℝ) :
    diffusionPotential a = fun u ↦ ∫ s in (0 : ℝ)..u, a s ^ 2 := by
  ext _; rw [diffusionPotential]

/-- Pointwise evaluation formula for `diffusionPotential`. -/
@[simp, grind =]
lemma diffusionPotential_apply (a : ℝ → ℝ) (u : ℝ) :
    diffusionPotential a u = ∫ s in (0 : ℝ)..u, a s ^ 2 := by rw [diffusionPotential]

/-- Normalization of `diffusionPotential` at zero: $A(0) = 0$. -/
lemma diffusionPotential_zero (a : ℝ → ℝ) : diffusionPotential a 0 = 0 := by simp

/-- Vanishing of `diffusionPotential a` when `a =ᵐ[volume] 0`. -/
lemma diffusionPotential_eq_zero_of_ae_zero {a : ℝ → ℝ} (ha : a =ᵐ[volume] 0) (u : ℝ) :
    diffusionPotential a u = 0 := by
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 u → a s ^ 2 = 0 := by
    filter_upwards [ha] with s hs _; simp [hs]
  rw [diffusionPotential_apply, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_zero]

/-- Increment formula for `diffusionPotential a` between $u_1$ and $u_2$. -/
lemma diffusionPotential_sub_diffusionPotential {a : ℝ → ℝ}
    (ha : LocallyIntegrable (fun s ↦ a s ^ 2) volume) (u₁ u₂ : ℝ) :
    diffusionPotential a u₂ - diffusionPotential a u₁ = ∫ s in u₁..u₂, a s ^ 2 := by
  simp only [diffusionPotential_apply]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_locallyIntegrable ha 0 u₁)
    (intervalIntegrable_of_locallyIntegrable ha u₁ u₂)]

/-- Non-decreasing monotonicity of `diffusionPotential a`. -/
lemma monotone_diffusionPotential {a : ℝ → ℝ}
    (ha : LocallyIntegrable (fun s ↦ a s ^ 2) volume) : Monotone (diffusionPotential a) := by
  intro u₁ u₂ hle
  rw [← sub_nonneg, diffusionPotential_sub_diffusionPotential ha]
  exact intervalIntegral.integral_nonneg hle fun s _ ↦ sq_nonneg (a s)

/-- Global Lipschitz bound on `diffusionPotential a` when $|a| \le M$ everywhere. -/
lemma abs_diffusionPotential_sub_le {a : ℝ → ℝ} {M : ℝ}
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    (ha : ∀ u, |a u| ≤ M) (u₁ u₂ : ℝ) :
    |diffusionPotential a u₂ - diffusionPotential a u₁| ≤ M ^ 2 * |u₂ - u₁| := by
  rw [diffusionPotential_sub_diffusionPotential ha_loc]
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u₁) (b := u₂) (C := M ^ 2) (f := fun s ↦ a s ^ 2) fun s _ ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (a s))] using
        sq_abs (a s) ▸ pow_le_pow_left₀ (abs_nonneg _) (ha s) 2

/-- Bundled `LipschitzWith` continuity of `diffusionPotential a` when $|a| \le M$. -/
lemma lipschitzWith_diffusionPotential {a : ℝ → ℝ} {M : ℝ≥0}
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    (ha : ∀ u, |a u| ≤ (M : ℝ)) : LipschitzWith (M ^ 2) (diffusionPotential a) :=
  LipschitzWith.of_dist_le_mul fun u₂ u₁ ↦ by
    simpa [Real.dist_eq, NNReal.coe_pow] using abs_diffusionPotential_sub_le ha_loc ha u₁ u₂

/-- Continuity of `diffusionPotential a` when $a^2$ is locally integrable. -/
lemma continuous_diffusionPotential {a : ℝ → ℝ}
    (ha : LocallyIntegrable (fun s ↦ a s ^ 2) volume) : Continuous (diffusionPotential a) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable ha) 0

/-- Derivative of `diffusionPotential a` at continuity points of $a^2$: $A'(u) = a(u)^2$. -/
lemma hasDerivAt_diffusionPotential_of_sq {a : ℝ → ℝ}
    (ha : LocallyIntegrable (fun s ↦ a s ^ 2) volume) {u : ℝ}
    (hu : ContinuousAt (fun s ↦ a s ^ 2) u) :
    HasDerivAt (diffusionPotential a) (a u ^ 2) u :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_locallyIntegrable ha 0 u)
    ha.aestronglyMeasurable.stronglyMeasurableAtFilter hu

/-- Derivative of `diffusionPotential a` at continuity points of $a$: $A'(u) = a(u)^2$. -/
lemma hasDerivAt_diffusionPotential {a : ℝ → ℝ}
    (ha : LocallyIntegrable (fun s ↦ a s ^ 2) volume) {u : ℝ} (hu : ContinuousAt a u) :
    HasDerivAt (diffusionPotential a) (a u ^ 2) u :=
  hasDerivAt_diffusionPotential_of_sq ha (hu.pow 2)

/-- Increment formula for `diffusionPotential a` on an interval where `a` is constant. -/
lemma diffusionPotential_sub_eq_mul_of_eqOn {a : ℝ → ℝ}
    (ha : LocallyIntegrable (fun s ↦ a s ^ 2) volume) {u₁ u₂ c : ℝ} (hle : u₁ ≤ u₂)
    (hconst : ∀ s ∈ Set.Ioo u₁ u₂, a s = c) :
    diffusionPotential a u₂ - diffusionPotential a u₁ = c ^ 2 * (u₂ - u₁) := by
  rw [diffusionPotential_sub_diffusionPotential ha, intervalIntegral.integral_of_le hle]
  have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioc u₁ u₂ → a s ^ 2 = c ^ 2 := by
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ u₂} = 0)] with s hs
    exact fun hmem ↦ by simp [hconst s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩]
  rw [setIntegral_congr_ae measurableSet_Ioc hae, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hle, mul_comm]

end DomainAndPotentials

/-! ### Section 2: Test-Function Partial Derivatives and Cutoffs on $\Pi$ -/

section TestFunctions

private lemma hasDerivAt_fst_of_contDiffAt {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ 1 g p) : HasDerivAt (fun t ↦ g (t, p.2)) (fderiv ℝ g p (1, 0)) p.1 :=
  (hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private lemma hasDerivAt_snd_of_contDiffAt {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ 1 g p) : HasDerivAt (fun x ↦ g (p.1, x)) (fderiv ℝ g p (0, 1)) p.2 :=
  (hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private lemma integrable_fderiv_dir_of_contDiff {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) (v : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ H p v) volume :=
  ((hH.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun _ hp ↦
      Classical.byContradiction fun hnp ↦ hp <| by
        simp [(notMem_tsupport_iff_eventuallyEq.mp hnp).fderiv_eq])

private lemma integrable_deriv_fst_of_contDiff {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) :
    Integrable (fun p : ℝ × ℝ ↦ deriv (fun t ↦ H (t, p.2)) p.1) volume :=
  (integrable_fderiv_dir_of_contDiff hH hsupp (1, 0)).congr
    (Filter.Eventually.of_forall fun _ ↦ (hasDerivAt_fst_of_contDiffAt hH.contDiffAt).deriv.symm)

private lemma integrable_deriv_snd_of_contDiff {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) :
    Integrable (fun p : ℝ × ℝ ↦ deriv (fun x ↦ H (p.1, x)) p.2) volume :=
  (integrable_fderiv_dir_of_contDiff hH hsupp (0, 1)).congr
    (Filter.Eventually.of_forall fun _ ↦ (hasDerivAt_snd_of_contDiffAt hH.contDiffAt).deriv.symm)

private lemma integral_deriv_eq_zero_of_hasCompactSupport' {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) : ∫ t : ℝ, deriv g t = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let b : ℝ := max R 0 + 1
  have hnb : ∀ {x : ℝ}, x ∈ tsupport g → |x| ≤ R :=
    fun hm ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hm
  have hbd : ∀ {x : ℝ}, R < |x| → g x = 0 :=
    fun hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ (hnb hm).not_gt hx
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -b) (b := b) fun t ht ↦ by
      have hcb := abs_le.mp (hnb (support_deriv_subset ht))
      exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg.differentiable one_ne_zero x)
      ((hg.continuous_deriv le_rfl).intervalIntegrable (-b) b),
    hbd (by rw [abs_of_nonneg (by positivity : 0 ≤ b)]; linarith [le_max_left R 0]),
    hbd (by rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ b)]; linarith [le_max_left R 0]),
    sub_self]

private lemma integral_deriv_fst_eq_zero {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) : ∫ p : ℝ × ℝ, deriv (fun t ↦ H (t, p.2)) p.1 = 0 := by
  rw [Measure.volume_eq_prod, integral_prod_symm _
    (by rw [← Measure.volume_eq_prod]; exact integrable_deriv_fst_of_contDiff hH hsupp)]
  simp [show ∀ y : ℝ, ∫ t : ℝ, deriv (fun s ↦ H (s, y)) t = 0 from fun y ↦
    integral_deriv_eq_zero_of_hasCompactSupport'
      (hH.comp ((contDiff_id (E := ℝ)).prodMk contDiff_const))
      (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
        fun s hs ↦ ⟨(s, y), subset_tsupport _ hs, rfl⟩)]

private lemma integral_deriv_snd_eq_zero {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) : ∫ p : ℝ × ℝ, deriv (fun x ↦ H (p.1, x)) p.2 = 0 := by
  rw [Measure.volume_eq_prod, integral_prod _
    (by rw [← Measure.volume_eq_prod]; exact integrable_deriv_snd_of_contDiff hH hsupp)]
  simp [show ∀ t : ℝ, ∫ x : ℝ, deriv (fun y ↦ H (t, y)) x = 0 from fun t ↦
    integral_deriv_eq_zero_of_hasCompactSupport'
      (hH.comp (contDiff_const.prodMk (contDiff_id (E := ℝ))))
      (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport _ hx, rfl⟩)]

/-- Partial time derivative $\partial_t f(t, x)$ of a $C_0^2(\Pi)$ test function. -/
def dt (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ f (t, p.2)) p.1

/-- Unapplied definitional equality for `dt`. -/
lemma dt_def (f : TestFunction upperHalfPlanePi ℝ 2) :
    dt f = fun p ↦ deriv (fun t ↦ f (t, p.2)) p.1 := by ext _; rw [dt]

/-- Pointwise evaluation formula for `dt`. -/
@[simp, grind =]
lemma dt_apply (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dt f p = deriv (fun t ↦ f (t, p.2)) p.1 := by rw [dt]

/-- Partial spatial derivative $\partial_x f(t, x)$ of a $C_0^2(\Pi)$ test function. -/
def dx (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ f (p.1, x)) p.2

/-- Unapplied definitional equality for `dx`. -/
lemma dx_def (f : TestFunction upperHalfPlanePi ℝ 2) :
    dx f = fun p ↦ deriv (fun x ↦ f (p.1, x)) p.2 := by ext _; rw [dx]

/-- Pointwise evaluation formula for `dx`. -/
@[simp, grind =]
lemma dx_apply (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dx f p = deriv (fun x ↦ f (p.1, x)) p.2 := by rw [dx]

/-- Second spatial derivative $\partial_{xx} f(t, x)$ of a $C_0^2(\Pi)$ test function. -/
def dxx (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ deriv (fun y ↦ f (p.1, y)) x) p.2

/-- Unapplied definitional equality for `dxx`. -/
lemma dxx_def (f : TestFunction upperHalfPlanePi ℝ 2) :
    dxx f = fun p ↦ deriv (fun x ↦ deriv (fun y ↦ f (p.1, y)) x) p.2 := by ext _; rw [dxx]

/-- Pointwise evaluation formula for `dxx`. -/
@[simp, grind =]
lemma dxx_apply (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dxx f p = deriv (fun x ↦ deriv (fun y ↦ f (p.1, y)) x) p.2 := by rw [dxx]

/-- Expresses `dt f p` as a directional Fréchet derivative of `f`. -/
lemma dt_eq_fderiv (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dt f p = fderiv ℝ (f : ℝ × ℝ → ℝ) p (1, 0) :=
  (hasDerivAt_fst_of_contDiffAt (f.contDiff.contDiffAt.of_le (by norm_num))).deriv

/-- Expresses `dx f p` as a directional Fréchet derivative of `f`. -/
lemma dx_eq_fderiv (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dx f p = fderiv ℝ (f : ℝ × ℝ → ℝ) p (0, 1) :=
  (hasDerivAt_snd_of_contDiffAt (f.contDiff.contDiffAt.of_le (by norm_num))).deriv

/-- Continuous differentiability of order $1$ for `dx f`. -/
lemma contDiff_dx (f : TestFunction upperHalfPlanePi ℝ 2) : ContDiff ℝ 1 (dx f) := by
  rw [show dx f = fun p ↦ fderiv ℝ (f : ℝ × ℝ → ℝ) p (0, 1) from funext (dx_eq_fderiv f)]
  exact (f.contDiff.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- Expresses `dxx f p` as a directional Fréchet derivative of `dx f`. -/
lemma dxx_eq_fderiv_dx (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dxx f p = fderiv ℝ (dx f) p (0, 1) := by
  rw [dxx_apply, show (fun x ↦ deriv (fun y ↦ f (p.1, y)) x) = fun x ↦ dx f (p.1, x) from
    funext fun x ↦ by simp [dx_apply]]
  exact (hasDerivAt_snd_of_contDiffAt (contDiff_dx f).contDiffAt).deriv

/-- Continuity of `dt f` on $\mathbb{R}^2$. -/
lemma continuous_dt (f : TestFunction upperHalfPlanePi ℝ 2) : Continuous (dt f) := by
  rw [show dt f = fun p ↦ fderiv ℝ (f : ℝ × ℝ → ℝ) p (1, 0) from funext (dt_eq_fderiv f)]
  exact (f.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Continuity of `dx f` on $\mathbb{R}^2$. -/
lemma continuous_dx (f : TestFunction upperHalfPlanePi ℝ 2) : Continuous (dx f) :=
  (contDiff_dx f).continuous

/-- Continuity of `dxx f` on $\mathbb{R}^2$. -/
lemma continuous_dxx (f : TestFunction upperHalfPlanePi ℝ 2) : Continuous (dxx f) := by
  rw [show dxx f = fun p ↦ fderiv ℝ (dx f) p (0, 1) from funext (dxx_eq_fderiv_dx f)]
  exact ((contDiff_dx f).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Additivity of `dt` on test functions. -/
lemma dt_add (f g : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dt (f + g) p = dt f p + dt g p := by
  have hf := hasDerivAt_fst_of_contDiffAt (f.contDiff.contDiffAt.of_le (by norm_num)) (p := p)
  have hg := hasDerivAt_fst_of_contDiffAt (g.contDiff.contDiffAt.of_le (by norm_num)) (p := p)
  rw [dt_apply, show (fun t ↦ (f + g) (t, p.2)) = (fun t ↦ f (t, p.2)) + (fun t ↦ g (t, p.2))
    from funext fun _ ↦ by simp, (hf.add hg).deriv, dt_eq_fderiv, dt_eq_fderiv]

/-- Scalar homogeneity of `dt` on test functions. -/
lemma dt_smul (c : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dt (c • f) p = c * dt f p := by simp [dt_apply, smul_eq_mul]

/-- Additivity of `dx` on test functions. -/
lemma dx_add (f g : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dx (f + g) p = dx f p + dx g p := by
  have hf := hasDerivAt_snd_of_contDiffAt (f.contDiff.contDiffAt.of_le (by norm_num)) (p := p)
  have hg := hasDerivAt_snd_of_contDiffAt (g.contDiff.contDiffAt.of_le (by norm_num)) (p := p)
  rw [dx_apply, show (fun x ↦ (f + g) (p.1, x)) = (fun x ↦ f (p.1, x)) + (fun x ↦ g (p.1, x))
    from funext fun _ ↦ by simp, (hf.add hg).deriv, dx_eq_fderiv, dx_eq_fderiv]

/-- Scalar homogeneity of `dx` on test functions. -/
lemma dx_smul (c : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dx (c • f) p = c * dx f p := by simp [dx_apply, smul_eq_mul]

/-- Additivity of `dxx` on test functions. -/
lemma dxx_add (f g : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dxx (f + g) p = dxx f p + dxx g p := by
  have hf := hasDerivAt_snd_of_contDiffAt (contDiff_dx f).contDiffAt (p := p)
  have hg := hasDerivAt_snd_of_contDiffAt (contDiff_dx g).contDiffAt (p := p)
  rw [dxx_apply, show (fun x ↦ deriv (fun y ↦ (f + g) (p.1, y)) x) =
    (fun x ↦ dx f (p.1, x)) + (fun x ↦ dx g (p.1, x)) from funext fun x ↦ dx_add f g (p.1, x),
    (hf.add hg).deriv, dxx_eq_fderiv_dx, dxx_eq_fderiv_dx]

/-- Scalar homogeneity of `dxx` on test functions. -/
lemma dxx_smul (c : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ) :
    dxx (c • f) p = c * dxx f p := by
  rw [dxx_apply, show (fun x ↦ deriv (fun y ↦ (c • f) (p.1, y)) x) =
    fun x ↦ c * dx f (p.1, x) from funext fun x ↦ dx_smul c f (p.1, x)]
  simp [dxx_apply, dx_apply]

/-- Vanishing of `dt f` outside `tsupport f`. -/
lemma dt_eq_zero_of_notMem_tsupport (f : TestFunction upperHalfPlanePi ℝ 2) {p : ℝ × ℝ}
    (hp : p ∉ tsupport (f : ℝ × ℝ → ℝ)) : dt f p = 0 := by
  rw [dt_eq_fderiv, (notMem_tsupport_iff_eventuallyEq.mp hp).fderiv_eq]; simp

/-- Vanishing of `dx f` outside `tsupport f`. -/
lemma dx_eq_zero_of_notMem_tsupport (f : TestFunction upperHalfPlanePi ℝ 2) {p : ℝ × ℝ}
    (hp : p ∉ tsupport (f : ℝ × ℝ → ℝ)) : dx f p = 0 := by
  rw [dx_eq_fderiv, (notMem_tsupport_iff_eventuallyEq.mp hp).fderiv_eq]; simp

/-- The topological support of `dx f` is contained in `tsupport f`. -/
lemma tsupport_dx_subset (f : TestFunction upperHalfPlanePi ℝ 2) :
    tsupport (dx f) ⊆ tsupport (f : ℝ × ℝ → ℝ) :=
  closure_minimal (fun _ hp ↦ Classical.byContradiction fun hnp ↦
    (Function.mem_support.mp hp) (dx_eq_zero_of_notMem_tsupport f hnp)) (isClosed_tsupport _)

/-- The topological support of `dt f` is contained in `tsupport f`. -/
lemma tsupport_dt_subset (f : TestFunction upperHalfPlanePi ℝ 2) :
    tsupport (dt f) ⊆ tsupport (f : ℝ × ℝ → ℝ) :=
  closure_minimal (fun _ hp ↦ Classical.byContradiction fun hnp ↦
    (Function.mem_support.mp hp) (dt_eq_zero_of_notMem_tsupport f hnp)) (isClosed_tsupport _)

/-- Vanishing of `dxx f` outside `tsupport f`. -/
lemma dxx_eq_zero_of_notMem_tsupport (f : TestFunction upperHalfPlanePi ℝ 2) {p : ℝ × ℝ}
    (hp : p ∉ tsupport (f : ℝ × ℝ → ℝ)) : dxx f p = 0 := by
  rw [dxx_eq_fderiv_dx, (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
    hp (tsupport_dx_subset f hm)).fderiv_eq]; simp

/-- Compact support of `dt f` on $\mathbb{R}^2$. -/
lemma hasCompactSupport_dt (f : TestFunction upperHalfPlanePi ℝ 2) : HasCompactSupport (dt f) :=
  HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport.isCompact fun _ hp ↦
    (tsupport_dt_subset f) (subset_tsupport _ hp)

/-- Compact support of `dx f` on $\mathbb{R}^2$. -/
lemma hasCompactSupport_dx (f : TestFunction upperHalfPlanePi ℝ 2) : HasCompactSupport (dx f) :=
  HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport.isCompact fun _ hp ↦
    (tsupport_dx_subset f) (subset_tsupport _ hp)

/-- Compact support of `dxx f` on $\mathbb{R}^2$. -/
lemma hasCompactSupport_dxx (f : TestFunction upperHalfPlanePi ℝ 2) : HasCompactSupport (dxx f) :=
  HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport.isCompact fun _ hp ↦
    Classical.byContradiction fun hnp ↦ hp (dxx_eq_zero_of_notMem_tsupport f hnp)

/-- Integrability of `dt f` on $\mathbb{R}^2$. -/
lemma integrable_dt (f : TestFunction upperHalfPlanePi ℝ 2) : Integrable (dt f) volume :=
  (continuous_dt f).integrable_of_hasCompactSupport (hasCompactSupport_dt f)

/-- Integrability of `dx f` on $\mathbb{R}^2$. -/
lemma integrable_dx (f : TestFunction upperHalfPlanePi ℝ 2) : Integrable (dx f) volume :=
  (continuous_dx f).integrable_of_hasCompactSupport (hasCompactSupport_dx f)

/-- Integrability of `dxx f` on $\mathbb{R}^2$. -/
lemma integrable_dxx (f : TestFunction upperHalfPlanePi ℝ 2) : Integrable (dxx f) volume :=
  (continuous_dxx f).integrable_of_hasCompactSupport (hasCompactSupport_dxx f)

/-- Integrability of $(t, x) \mapsto t\,\partial_{xx} f(t, x)$ on $\mathbb{R}^2$. -/
lemma integrable_fst_mul_dxx (f : TestFunction upperHalfPlanePi ℝ 2) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * dxx f p) volume :=
  (continuous_fst.mul (continuous_dxx f)).integrable_of_hasCompactSupport
    (hasCompactSupport_dxx f).mul_left

/-- Vanishing of $\int_\Pi \partial_t f\,dt\,dx$ for any $f \in C_0^2(\Pi)$. -/
theorem integral_dt_testFunction_eq_zero (f : TestFunction upperHalfPlanePi ℝ 2) :
    ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)), dt f p = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
    dt_eq_zero_of_notMem_tsupport f fun hm ↦ hp (f.tsupport_subset hm)]
  exact integral_deriv_fst_eq_zero (f.contDiff.of_le (by norm_num)) f.hasCompactSupport

/-- Vanishing of $\int_\Pi \partial_x f\,dt\,dx$ for any $f \in C_0^2(\Pi)$. -/
theorem integral_dx_testFunction_eq_zero (f : TestFunction upperHalfPlanePi ℝ 2) :
    ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)), dx f p = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
    dx_eq_zero_of_notMem_tsupport f fun hm ↦ hp (f.tsupport_subset hm)]
  exact integral_deriv_snd_eq_zero (f.contDiff.of_le (by norm_num)) f.hasCompactSupport

/-- Vanishing of $\int_\Pi t\,\partial_{xx} f\,dt\,dx$ for any $f \in C_0^2(\Pi)$. -/
theorem integral_fst_mul_dxx_testFunction_eq_zero (f : TestFunction upperHalfPlanePi ℝ 2) :
    ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)), p.1 * dxx f p = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [dxx_eq_zero_of_notMem_tsupport f fun hm ↦ hp (f.tsupport_subset hm), mul_zero],
    show (fun p : ℝ × ℝ ↦ p.1 * dxx f p) = fun p ↦ deriv (fun y ↦ p.1 * dx f (p.1, y)) p.2 from
      funext fun p ↦ by
        rw [dxx_eq_fderiv_dx,
          ((hasDerivAt_snd_of_contDiffAt (contDiff_dx f).contDiffAt).const_mul p.1).deriv]]
  exact integral_deriv_snd_eq_zero (contDiff_fst.mul (contDiff_dx f))
    (hasCompactSupport_dx f).mul_left

private def bump1 (c : ℝ) {r : ℝ} (hr : 0 < r) : ContDiffBump c :=
  ⟨r, 2 * r, hr, lt_two_mul_self hr⟩

private def prodBump (p₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) : ℝ × ℝ → ℝ :=
  fun p ↦ bump1 p₀.1 hr p.1 * bump1 p₀.2 hr p.2

private lemma prodBump_nonneg (p₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
    0 ≤ prodBump p₀ hr p := mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)

private lemma prodBump_contDiff (p₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 2 (prodBump p₀ hr) :=
  ((bump1 p₀.1 hr).contDiff.comp contDiff_fst).mul ((bump1 p₀.2 hr).contDiff.comp contDiff_snd)

private lemma prodBump_tsupport_subset (p₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    tsupport (prodBump p₀ hr) ⊆ Metric.closedBall p₀ (2 * r) :=
  closure_minimal (fun _ hp ↦ Metric.mem_closedBall.mpr (max_le
    (Metric.mem_closedBall.mp ((bump1 p₀.1 hr).tsupport_eq ▸
      subset_tsupport _ (left_ne_zero_of_mul hp)))
    (Metric.mem_closedBall.mp ((bump1 p₀.2 hr).tsupport_eq ▸
      subset_tsupport _ (right_ne_zero_of_mul hp))))) Metric.isClosed_closedBall

private lemma prodBump_hasCompactSupport (p₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (prodBump p₀ hr) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p₀ (2 * r)) fun _ hp ↦
    prodBump_tsupport_subset p₀ hr (subset_tsupport _ hp)

private lemma prodBump_one_of_mem_closedBall (p₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hp : p ∈ Metric.closedBall p₀ r) : prodBump p₀ hr p = 1 := by
  rw [Metric.mem_closedBall, Prod.dist_eq] at hp
  rw [prodBump, (bump1 p₀.1 hr).one_of_mem_closedBall
      (Metric.mem_closedBall.mpr ((le_max_left _ _).trans hp)),
    (bump1 p₀.2 hr).one_of_mem_closedBall
      (Metric.mem_closedBall.mpr ((le_max_right _ _).trans hp)), mul_one]

private lemma prodBump_zero_of_notMem_closedBall (p₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hp : p ∉ Metric.closedBall p₀ (2 * r)) : prodBump p₀ hr p = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ hp (prodBump_tsupport_subset p₀ hr hm)

private lemma testFunction_finset_sum_apply {ι : Type*} (s : Finset ι)
    (g : ι → TestFunction upperHalfPlanePi ℝ 2) (q : ℝ × ℝ) :
    (∑ p ∈ s, g p) q = ∑ p ∈ s, g p q := by
  classical
  induction s using Finset.induction_on <;> simp [*]

private lemma tsupport_finset_sum_subset {ι : Type*} (s : Finset ι)
    (g : ι → TestFunction upperHalfPlanePi ℝ 2) {U : Set (ℝ × ℝ)}
    (hg : ∀ p ∈ s, tsupport (g p : ℝ × ℝ → ℝ) ⊆ U) :
    tsupport ((∑ p ∈ s, g p : TestFunction upperHalfPlanePi ℝ 2) : ℝ × ℝ → ℝ) ⊆ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, show ((g a + ∑ p ∈ s, g p : TestFunction upperHalfPlanePi ℝ 2) :
      ℝ × ℝ → ℝ) = (g a : ℝ × ℝ → ℝ) +
      ((∑ p ∈ s, g p : TestFunction upperHalfPlanePi ℝ 2) : ℝ × ℝ → ℝ) from by ext q; simp]
    exact (tsupport_add _ _).trans (Set.union_subset (hg a (Finset.mem_insert_self a s))
      (ih fun p hp ↦ hg p (Finset.mem_insert_of_mem hp)))

/-- Existence of a smooth compactly supported test function $\chi \in C_0^2(U)$ with $\chi \ge 0$
everywhere and $\chi \ge 1$ on a given compact set $K \subseteq U$. -/
theorem exists_nonneg_testFunction_ge_one_on {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ))) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ χ : TestFunction upperHalfPlanePi ℝ 2,
      (∀ p, 0 ≤ χ p) ∧ (∀ p ∈ K, 1 ≤ χ p) ∧ tsupport (χ : ℝ × ℝ → ℝ) ⊆ U := by
  have hr : ∀ p : K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (p : ℝ × ℝ) (2 * r) ⊆ U := fun p ↦
    let ⟨R, _, hR_sub⟩ := Metric.isOpen_iff.mp hU_open p (hKU p.2)
    ⟨R / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hR_sub⟩
  choose r hr_pos hr_sub using hr
  let bump : K → TestFunction upperHalfPlanePi ℝ 2 := fun p ↦
    ⟨prodBump p (hr_pos p), prodBump_contDiff p (hr_pos p),
      prodBump_hasCompactSupport p (hr_pos p),
      fun _ hq ↦ hU_sub (hr_sub p (prodBump_tsupport_subset p _ hq))⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : K ↦ Metric.ball (p : ℝ × ℝ) (r p))
    (fun _ ↦ Metric.isOpen_ball) fun q hq ↦
      Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr_pos ⟨q, hq⟩)⟩
  refine ⟨∑ p ∈ t, bump p,
    fun q ↦ by rw [testFunction_finset_sum_apply]; exact Finset.sum_nonneg fun p _ ↦
      prodBump_nonneg _ _ q,
    fun q hqK ↦ by
      obtain ⟨p, hpt, hball⟩ := Set.mem_iUnion₂.mp (ht hqK)
      rw [testFunction_finset_sum_apply]
      exact (prodBump_one_of_mem_closedBall p _
        (Metric.ball_subset_closedBall hball)).symm.trans_le
        (Finset.single_le_sum (fun s _ ↦ show (0 : ℝ) ≤ bump s q from prodBump_nonneg _ _ q) hpt),
    tsupport_finset_sum_subset t bump fun p _ _ hq ↦ hr_sub p (prodBump_tsupport_subset p _ hq)⟩

end TestFunctions

/-! ### Section 3: Entropy Solutions and Weak Solutions -/

section EntropyAndWeakSolutions

private lemma locallyIntegrableOn_of_memLp_top_open {g : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hg : MemLp g ∞ (volume.restrict D)) : LocallyIntegrableOn g D volume :=
  fun p hp ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD p hp
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall p (r / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact ⟨Metric.closedBall p (r / 2),
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
      (hg.mono_measure (Measure.restrict_mono
        ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub) le_rfl)).integrable
        le_top⟩

private lemma integrableOn_mul_of_memLp_top {g w : ℝ × ℝ → ℝ}
    (hg : MemLp g ∞ (volume.restrict upperHalfPlanePi)) (hw_cont : Continuous w)
    (hw_cs : HasCompactSupport w) (hw_ts : tsupport w ⊆ (upperHalfPlanePi : Set (ℝ × ℝ))) :
    IntegrableOn (fun p ↦ g p * w p) upperHalfPlanePi volume := by
  simpa [smul_eq_mul] using ((locallyIntegrableOn_of_memLp_top_open upperHalfPlanePi.isOpen
    hg).integrable_smul_right_of_hasCompactSupport hw_cont hw_cs hw_ts).integrableOn

/-- Entropy solution in the sense of Panov / Carrillo for
$\partial_t u + v(u)\,\partial_x u - t\,\partial_x(a^2(u)\,\partial_x u) = 0$ on $\Pi$ with
initial datum $u_0$. -/
def IsParabolicEntropySolution (v a : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  MemLp u ∞ (volume.restrict upperHalfPlanePi) ∧
    LocallyIntegrableOn (fun p ↦ diffusionPotential a (u p) ^ 2) upperHalfPlanePi volume ∧
    (∀ (k : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2), (∀ p, 0 ≤ f p) →
      0 ≤ ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
        (|u p - k| * dt f p +
          Real.sign (u p - k) * ((advectiveFlux v (u p) - advectiveFlux v k) * dx f p +
            p.1 * (diffusionPotential a (u p) - diffusionPotential a k) * dxx f p))) ∧
    (∀ c₁ c₂ : ℝ, Tendsto (fun t ↦ ∫ x in Set.Icc c₁ c₂, |u (t, x) - u₀ x|)
      (𝓝[>] 0 ⊓ ae volume) (𝓝 0))

/-- Characterization of `IsParabolicEntropySolution`. -/
@[simp, grind =]
lemma isParabolicEntropySolution_iff {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ} :
    IsParabolicEntropySolution v a u₀ u ↔
      MemLp u ∞ (volume.restrict upperHalfPlanePi) ∧
        LocallyIntegrableOn (fun p ↦ diffusionPotential a (u p) ^ 2) upperHalfPlanePi volume ∧
        (∀ (k : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2), (∀ p, 0 ≤ f p) →
          0 ≤ ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
            (|u p - k| * dt f p +
              Real.sign (u p - k) * ((advectiveFlux v (u p) - advectiveFlux v k) * dx f p +
                p.1 * (diffusionPotential a (u p) - diffusionPotential a k) * dxx f p))) ∧
        (∀ c₁ c₂ : ℝ, Tendsto (fun t ↦ ∫ x in Set.Icc c₁ c₂, |u (t, x) - u₀ x|)
          (𝓝[>] 0 ⊓ ae volume) (𝓝 0)) := by rw [IsParabolicEntropySolution]

/-- $L^\infty(\Pi)$ membership of an entropy solution. -/
lemma IsParabolicEntropySolution.memLp_top {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u) :
    MemLp u ∞ (volume.restrict upperHalfPlanePi) := hu.1

/-- Local $L^2_{\mathrm{loc}}(\Pi)$ membership of $A(u)$ for an entropy solution. -/
lemma IsParabolicEntropySolution.locallyIntegrableOn_diffusion_sq {v a : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsParabolicEntropySolution v a u₀ u) :
    LocallyIntegrableOn (fun p ↦ diffusionPotential a (u p) ^ 2) upperHalfPlanePi volume :=
  hu.2.1

/-- Entropy inequality for an entropy solution and nonnegative
$f \in C_0^2(\Pi)$. -/
lemma IsParabolicEntropySolution.entropy_ineq {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u) (k : ℝ)
    {f : TestFunction upperHalfPlanePi ℝ 2} (hf : ∀ p, 0 ≤ f p) :
    0 ≤ ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
      (|u p - k| * dt f p +
        Real.sign (u p - k) * ((advectiveFlux v (u p) - advectiveFlux v k) * dx f p +
          p.1 * (diffusionPotential a (u p) - diffusionPotential a k) * dxx f p)) :=
  hu.2.2.1 k f hf

/-- Initial trace condition $\mathrm{ess\,lim}_{t \to 0^+} u(t, \cdot) = u_0$ in
$L^1_{\mathrm{loc}}(\mathbb{R})$. -/
lemma IsParabolicEntropySolution.trace {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u) (c₁ c₂ : ℝ) :
    Tendsto (fun t ↦ ∫ x in Set.Icc c₁ c₂, |u (t, x) - u₀ x|) (𝓝[>] 0 ⊓ ae volume) (𝓝 0) :=
  hu.2.2.2 c₁ c₂

private lemma memLp_top_comp_continuous {u : ℝ × ℝ → ℝ}
    (hu : MemLp u ∞ (volume.restrict upperHalfPlanePi)) {F : ℝ → ℝ} (hF : Continuous F) :
    MemLp (fun p ↦ F (u p)) ∞ (volume.restrict upperHalfPlanePi) := by
  let M : ℝ := (eLpNorm u ∞ (volume.restrict upperHalfPlanePi)).toReal
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hF.continuousOn
  refine memLp_top_of_bound (hF.comp_aestronglyMeasurable hu.aestronglyMeasurable) C ?_
  filter_upwards [ae_abs_le_eLpNorm_top hu] with p hp using hC (u p) (abs_le.mp hp)

/-- Condition (i) of `IsParabolicEntropySolution` ($A(u) \in L^2_{\mathrm{loc}}(\Pi)$) follows
automatically when $u \in L^\infty(\Pi)$ and $a^2 \in L^1_{\mathrm{loc}}(\mathbb{R})$. -/
lemma locallyIntegrableOn_diffusion_sq_of_locallyIntegrable {a : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : MemLp u ∞ (volume.restrict upperHalfPlanePi))
    (ha : LocallyIntegrable (fun s ↦ a s ^ 2) volume) :
    LocallyIntegrableOn (fun p ↦ diffusionPotential a (u p) ^ 2) upperHalfPlanePi volume :=
  locallyIntegrableOn_of_memLp_top_open upperHalfPlanePi.isOpen
    (memLp_top_comp_continuous hu ((continuous_diffusionPotential ha).pow 2))

/-- Condition (i) of `IsParabolicEntropySolution` ($A(u) \in L^2_{\mathrm{loc}}(\Pi)$) follows
automatically from $u \in L^\infty(\Pi)$ and $a \in L^\infty(\mathbb{R})$. -/
theorem IsParabolicEntropySolution.locallyIntegrableOn_diffusion_sq_of_memLp_top
    {a : ℝ → ℝ} {u : ℝ × ℝ → ℝ} (hu : MemLp u ∞ (volume.restrict upperHalfPlanePi))
    (ha : MemLp a ∞ volume) :
    LocallyIntegrableOn (fun p ↦ diffusionPotential a (u p) ^ 2) upperHalfPlanePi volume :=
  locallyIntegrableOn_diffusion_sq_of_locallyIntegrable hu (locallyIntegrable_sq_of_memLp_top ha)

/-- Weak solution predicate for
$u_t + \varphi(u)_x - t\,A(u)_{xx} = 0$ in $\mathcal{D}'(\Pi)$ with $u(0, \cdot) = u_0$. -/
def IsParabolicWeakSolution (v a : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  MemLp u ∞ (volume.restrict upperHalfPlanePi) ∧
    LocallyIntegrableOn (fun p ↦ diffusionPotential a (u p) ^ 2) upperHalfPlanePi volume ∧
    (∀ f : TestFunction upperHalfPlanePi ℝ 2,
      ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
        (u p * dt f p + advectiveFlux v (u p) * dx f p +
          p.1 * diffusionPotential a (u p) * dxx f p) = 0) ∧
    (∀ c₁ c₂ : ℝ, Tendsto (fun t ↦ ∫ x in Set.Icc c₁ c₂, |u (t, x) - u₀ x|)
      (𝓝[>] 0 ⊓ ae volume) (𝓝 0))

/-- Characterization of `IsParabolicWeakSolution`. -/
@[simp, grind =]
lemma isParabolicWeakSolution_iff {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ} :
    IsParabolicWeakSolution v a u₀ u ↔
      MemLp u ∞ (volume.restrict upperHalfPlanePi) ∧
        LocallyIntegrableOn (fun p ↦ diffusionPotential a (u p) ^ 2) upperHalfPlanePi volume ∧
        (∀ f : TestFunction upperHalfPlanePi ℝ 2,
          ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
            (u p * dt f p + advectiveFlux v (u p) * dx f p +
              p.1 * diffusionPotential a (u p) * dxx f p) = 0) ∧
        (∀ c₁ c₂ : ℝ, Tendsto (fun t ↦ ∫ x in Set.Icc c₁ c₂, |u (t, x) - u₀ x|)
          (𝓝[>] 0 ⊓ ae volume) (𝓝 0)) := by rw [IsParabolicWeakSolution]

/-- $L^\infty(\Pi)$ membership of a weak solution. -/
lemma IsParabolicWeakSolution.memLp_top {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicWeakSolution v a u₀ u) :
    MemLp u ∞ (volume.restrict upperHalfPlanePi) := hu.1

/-- Local $L^2_{\mathrm{loc}}(\Pi)$ membership of $A(u)$ for a weak solution. -/
lemma IsParabolicWeakSolution.locallyIntegrableOn_diffusion_sq {v a : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsParabolicWeakSolution v a u₀ u) :
    LocallyIntegrableOn (fun p ↦ diffusionPotential a (u p) ^ 2) upperHalfPlanePi volume :=
  hu.2.1

/-- Weak PDE identity in $\mathcal{D}'(\Pi)$ for any test function $f \in C_0^2(\Pi)$. -/
lemma IsParabolicWeakSolution.weak_eq {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicWeakSolution v a u₀ u) (f : TestFunction upperHalfPlanePi ℝ 2) :
    ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
      (u p * dt f p + advectiveFlux v (u p) * dx f p +
        p.1 * diffusionPotential a (u p) * dxx f p) = 0 := hu.2.2.1 f

/-- Initial trace condition for a weak solution. -/
lemma IsParabolicWeakSolution.trace {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicWeakSolution v a u₀ u) (c₁ c₂ : ℝ) :
    Tendsto (fun t ↦ ∫ x in Set.Icc c₁ c₂, |u (t, x) - u₀ x|) (𝓝[>] 0 ⊓ ae volume) (𝓝 0) :=
  hu.2.2.2 c₁ c₂

private lemma sign_mul_sub_of_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    Real.sign (b - a) * (g b - g a) = g b - g a := by
  rcases eq_or_lt_of_le hab with rfl | hlt <;> simp [Real.sign_of_pos, sub_pos.mpr, *]

private lemma sign_mul_sub_of_ge {g : ℝ → ℝ} {a b : ℝ} (hba : b ≤ a) :
    Real.sign (b - a) * (g b - g a) = -(g b - g a) := by
  rcases eq_or_lt_of_le hba with rfl | hlt <;> simp [Real.sign_of_neg, sub_neg.mpr, *]

private lemma integrableOn_weak_terms {v a : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : MemLp u ∞ (volume.restrict upperHalfPlanePi))
    (hv : LocallyIntegrable v volume) (ha : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    (f : TestFunction upperHalfPlanePi ℝ 2) :
    IntegrableOn (fun p ↦ u p * dt f p) upperHalfPlanePi volume ∧
      IntegrableOn (fun p ↦ advectiveFlux v (u p) * dx f p) upperHalfPlanePi volume ∧
      IntegrableOn (fun p ↦ p.1 * diffusionPotential a (u p) * dxx f p)
        upperHalfPlanePi volume := by
  have hts_tdxx : tsupport (fun p : ℝ × ℝ ↦ p.1 * dxx f p) ⊆
      (upperHalfPlanePi : Set (ℝ × ℝ)) := fun _ hp ↦
    f.tsupport_subset (closure_minimal (fun _ hq ↦ Classical.byContradiction fun hnq ↦
      (Function.mem_support.mp hq) (by rw [dxx_eq_zero_of_notMem_tsupport f hnq, mul_zero]))
      (isClosed_tsupport _) hp)
  exact ⟨integrableOn_mul_of_memLp_top hu (continuous_dt f) (hasCompactSupport_dt f)
      ((tsupport_dt_subset f).trans f.tsupport_subset),
    integrableOn_mul_of_memLp_top (memLp_top_comp_continuous hu (continuous_advectiveFlux hv))
      (continuous_dx f) (hasCompactSupport_dx f) ((tsupport_dx_subset f).trans f.tsupport_subset),
    (integrableOn_mul_of_memLp_top (memLp_top_comp_continuous hu (continuous_diffusionPotential ha))
      (continuous_fst.mul (continuous_dxx f)) (hasCompactSupport_dxx f).mul_left
      hts_tdxx).congr_fun (fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring)
      upperHalfPlanePi.isOpen.measurableSet⟩

private lemma integral_const_mul_test_terms (g : TestFunction upperHalfPlanePi ℝ 2)
    (c₁ c₂ c₃ : ℝ) :
    IntegrableOn (fun p ↦ c₁ * dt g p + c₂ * dx g p + c₃ * (p.1 * dxx g p))
      upperHalfPlanePi volume ∧
      ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
        (c₁ * dt g p + c₂ * dx g p + c₃ * (p.1 * dxx g p)) = 0 := by
  have h1 := ((integrable_dt g).const_mul c₁).integrableOn (s := (upperHalfPlanePi : Set _))
  have h2 := ((integrable_dx g).const_mul c₂).integrableOn (s := (upperHalfPlanePi : Set _))
  have h3 := ((integrable_fst_mul_dxx g).const_mul c₃).integrableOn
    (s := (upperHalfPlanePi : Set _))
  refine ⟨(h1.add h2).add h3, ?_⟩
  have ha1 := integral_add (h1.add h2) h3; have ha2 := integral_add h1 h2
  dsimp only [Pi.add_apply] at ha1 ha2
  rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_dt_testFunction_eq_zero g, integral_dx_testFunction_eq_zero g,
    integral_fst_mul_dxx_testFunction_eq_zero g]; ring

/-- Every parabolic entropy solution is a weak solution (Panov L78--82), proved by taking
$k = \pm M$ with $M = \|u\|_{L^\infty(\Pi)}$ in the entropy inequality and extending from
nonnegative test functions to arbitrary $f \in C_0^2(\Pi)$ via $f + C\chi$ and $C\chi$. -/
theorem IsParabolicEntropySolution.isParabolicWeakSolution {v a : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsParabolicEntropySolution v a u₀ u)
    (hv : LocallyIntegrable v volume) (ha : LocallyIntegrable (fun s ↦ a s ^ 2) volume) :
    IsParabolicWeakSolution v a u₀ u := by
  refine ⟨hu.memLp_top, hu.locallyIntegrableOn_diffusion_sq, fun f ↦ ?_, hu.trace⟩
  let M : ℝ := (eLpNorm u ∞ (volume.restrict upperHalfPlanePi)).toReal
  let W : TestFunction upperHalfPlanePi ℝ 2 → ℝ × ℝ → ℝ := fun g p ↦
    u p * dt g p + advectiveFlux v (u p) * dx g p + p.1 * diffusionPotential a (u p) * dxx g p
  have hnonneg : ∀ g : TestFunction upperHalfPlanePi ℝ 2, (∀ p, 0 ≤ g p) →
      ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)), W g p = 0 := by
    intro g hg_nn
    obtain ⟨hi1, hi2, hi3⟩ := integrableOn_weak_terms hu.memLp_top hv ha g
    have hi123 := (hi1.add hi2).add hi3
    have hge : 0 ≤ ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)), W g p := by
      obtain ⟨hc_int, hc_eq⟩ := integral_const_mul_test_terms g
        M (-advectiveFlux v (-M)) (-diffusionPotential a (-M))
      have hcongr : (fun p : ℝ × ℝ ↦ |u p - -M| * dt g p + Real.sign (u p - -M) *
          ((advectiveFlux v (u p) - advectiveFlux v (-M)) * dx g p +
            p.1 * (diffusionPotential a (u p) - diffusionPotential a (-M)) * dxx g p))
          =ᵐ[volume.restrict upperHalfPlanePi] fun p ↦ W g p + (M * dt g p +
            (-advectiveFlux v (-M)) * dx g p + (-diffusionPotential a (-M)) * (p.1 * dxx g p)) := by
        filter_upwards [ae_abs_le_eLpNorm_top hu.memLp_top] with p hp
        have hle : -M ≤ u p := (abs_le.mp hp).1
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linear_combination (dx g p) * sign_mul_sub_of_le (g := advectiveFlux v) hle +
          (p.1 * dxx g p) * sign_mul_sub_of_le (g := diffusionPotential a) hle
      have hk := hu.entropy_ineq (-M) hg_nn
      have ha3 := integral_add hi123 hc_int; dsimp only [Pi.add_apply] at ha3
      rwa [integral_congr_ae hcongr, ha3, hc_eq, add_zero] at hk
    have hle : ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)), W g p ≤ 0 := by
      obtain ⟨hc_int, hc_eq⟩ := integral_const_mul_test_terms g
        M (advectiveFlux v M) (diffusionPotential a M)
      have hcongr : (fun p : ℝ × ℝ ↦ |u p - M| * dt g p + Real.sign (u p - M) *
          ((advectiveFlux v (u p) - advectiveFlux v M) * dx g p +
            p.1 * (diffusionPotential a (u p) - diffusionPotential a M) * dxx g p))
          =ᵐ[volume.restrict upperHalfPlanePi] fun p ↦ -W g p + (M * dt g p +
            advectiveFlux v M * dx g p + diffusionPotential a M * (p.1 * dxx g p)) := by
        filter_upwards [ae_abs_le_eLpNorm_top hu.memLp_top] with p hp
        have hup : u p ≤ M := (abs_le.mp hp).2
        rw [abs_of_nonpos (sub_nonpos.mpr hup)]
        linear_combination (dx g p) * sign_mul_sub_of_ge (g := advectiveFlux v) hup +
          (p.1 * dxx g p) * sign_mul_sub_of_ge (g := diffusionPotential a) hup
      have hk := hu.entropy_ineq M hg_nn
      have ha3 := integral_add hi123.neg hc_int; dsimp only [Pi.add_apply, Pi.neg_apply] at ha3
      rw [integral_congr_ae hcongr, ha3, integral_neg, hc_eq, add_zero] at hk; linarith
    exact le_antisymm hle hge
  obtain ⟨C, hC⟩ := f.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    f.continuous.continuousOn
  obtain ⟨χ, hχ_nn, hχ_ge, _⟩ := exists_nonneg_testFunction_ge_one_on upperHalfPlanePi.isOpen
    Set.Subset.rfl f.hasCompactSupport.isCompact f.tsupport_subset
  let C' : ℝ := max C 0
  have h1 := hnonneg (f + C' • χ) fun p ↦ by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ tsupport (f : ℝ × ℝ → ℝ)
    · linarith [(abs_le.mp ((hC p hp).trans (le_max_left C 0))).1,
        mul_le_mul_of_nonneg_left (hχ_ge p hp) (le_max_right C 0)]
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_add]
      exact mul_nonneg (le_max_right C 0) (hχ_nn p)
  have h2 := hnonneg (C' • χ) fun p ↦ by
    simpa [smul_eq_mul] using mul_nonneg (le_max_right C 0) (hχ_nn p)
  obtain ⟨hf1, hf2, hf3⟩ := integrableOn_weak_terms hu.memLp_top hv ha f
  obtain ⟨hc1, hc2, hc3⟩ := integrableOn_weak_terms hu.memLp_top hv ha (C' • χ)
  have ha_lin := integral_add ((hf1.add hf2).add hf3) ((hc1.add hc2).add hc3)
  dsimp only [Pi.add_apply] at ha_lin
  rw [show W (f + C' • χ) = fun p ↦ W f p + W (C' • χ) p from funext fun p ↦ by
    simp only [W, dt_add, dx_add, dxx_add]; ring] at h1
  dsimp only [W] at h1 h2 ha_lin; linarith

/-- Corollary of `IsParabolicEntropySolution.isParabolicWeakSolution` under the standing
assumptions $v, a \in L^\infty(\mathbb{R})$ of Panov Section 1. -/
theorem IsParabolicEntropySolution.isParabolicWeakSolution_of_memLp {v a : ℝ → ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ} (hu : IsParabolicEntropySolution v a u₀ u)
    (hv : MemLp v ∞ volume) (ha : MemLp a ∞ volume) :
    IsParabolicWeakSolution v a u₀ u :=
  hu.isParabolicWeakSolution (locallyIntegrable_of_memLp_top hv)
    (locallyIntegrable_sq_of_memLp_top ha)

end EntropyAndWeakSolutions

/-! ### Section 4: Kružkov Specialization ($a \equiv 0$) -/

section KruzkovReduction

/-- Kružkov generalized entropy solution predicate on $C_0^2(\Pi)$ for the first-order
conservation law $u_t + \varphi(u)_x = 0$ (`\label{con}`, L77). -/
def IsKruzkovParabolicReduction (v : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  MemLp u ∞ (volume.restrict upperHalfPlanePi) ∧
    (∀ (k : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2), (∀ p, 0 ≤ f p) →
      0 ≤ ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
        (TauCeti.PDE.kruzkovEntropy k (u p) * dt f p +
          TauCeti.PDE.kruzkovFlux (advectiveFlux v) k (u p) * dx f p)) ∧
    (∀ c₁ c₂ : ℝ, Tendsto (fun t ↦ ∫ x in Set.Icc c₁ c₂, |u (t, x) - u₀ x|)
      (𝓝[>] 0 ⊓ ae volume) (𝓝 0))

/-- Characterization of `IsKruzkovParabolicReduction`. -/
@[simp, grind =]
lemma isKruzkovParabolicReduction_iff {v : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ} :
    IsKruzkovParabolicReduction v u₀ u ↔
      MemLp u ∞ (volume.restrict upperHalfPlanePi) ∧
        (∀ (k : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2), (∀ p, 0 ≤ f p) →
          0 ≤ ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
            (TauCeti.PDE.kruzkovEntropy k (u p) * dt f p +
              TauCeti.PDE.kruzkovFlux (advectiveFlux v) k (u p) * dx f p)) ∧
        (∀ c₁ c₂ : ℝ, Tendsto (fun t ↦ ∫ x in Set.Icc c₁ c₂, |u (t, x) - u₀ x|)
          (𝓝[>] 0 ⊓ ae volume) (𝓝 0)) := by rw [IsKruzkovParabolicReduction]

/-- $L^\infty(\Pi)$ membership of a Kružkov-reduced solution. -/
lemma IsKruzkovParabolicReduction.memLp_top {v : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsKruzkovParabolicReduction v u₀ u) :
    MemLp u ∞ (volume.restrict upperHalfPlanePi) := hu.1

/-- Kružkov entropy inequality for `IsKruzkovParabolicReduction`. -/
lemma IsKruzkovParabolicReduction.entropy_ineq {v : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsKruzkovParabolicReduction v u₀ u) (k : ℝ)
    {f : TestFunction upperHalfPlanePi ℝ 2} (hf : ∀ p, 0 ≤ f p) :
    0 ≤ ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
      (TauCeti.PDE.kruzkovEntropy k (u p) * dt f p +
        TauCeti.PDE.kruzkovFlux (advectiveFlux v) k (u p) * dx f p) := hu.2.1 k f hf

/-- Initial trace condition for `IsKruzkovParabolicReduction`. -/
lemma IsKruzkovParabolicReduction.trace {v : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsKruzkovParabolicReduction v u₀ u) (c₁ c₂ : ℝ) :
    Tendsto (fun t ↦ ∫ x in Set.Icc c₁ c₂, |u (t, x) - u₀ x|) (𝓝[>] 0 ⊓ ae volume) (𝓝 0) :=
  hu.2.2 c₁ c₂

/-- Identity $\mathrm{sgn}(u - k)(f(u) - f(k)) = q_k(u)$ connecting the parabolic entropy
flux to `TauCeti.PDE.kruzkovFlux`. -/
lemma real_sign_mul_sub_eq_kruzkovFlux (f : ℝ → ℝ) (k u : ℝ) :
    Real.sign (u - k) * (f u - f k) = TauCeti.PDE.kruzkovFlux f k u := by
  rw [TauCeti.PDE.kruzkovFlux_apply]
  rcases lt_trichotomy u k with hlt | rfl | hgt
  · simp [not_le.mpr hlt, Real.sign_of_neg (sub_neg.mpr hlt)]
  · simp
  · simp [hgt.le, Real.sign_of_pos (sub_pos.mpr hgt)]

/-- When $a = 0$ almost everywhere, the parabolic entropy solution predicate reduces identically
to the Kružkov conservation-law entropy predicate (`\label{con}`, L77). -/
theorem isParabolicEntropySolution_iff_isKruzkovParabolicReduction {v a : ℝ → ℝ}
    (ha : a =ᵐ[volume] 0) {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ} :
    IsParabolicEntropySolution v a u₀ u ↔ IsKruzkovParabolicReduction v u₀ u := by
  have hA := diffusionPotential_eq_zero_of_ae_zero ha
  have hloc : LocallyIntegrableOn (fun p ↦ diffusionPotential a (u p) ^ 2)
      upperHalfPlanePi volume := by
    simp only [hA, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _
  have hid : ∀ (k : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2) (p : ℝ × ℝ),
      |u p - k| * dt f p + Real.sign (u p - k) *
          ((advectiveFlux v (u p) - advectiveFlux v k) * dx f p +
            p.1 * (diffusionPotential a (u p) - diffusionPotential a k) * dxx f p) =
        TauCeti.PDE.kruzkovEntropy k (u p) * dt f p +
          TauCeti.PDE.kruzkovFlux (advectiveFlux v) k (u p) * dx f p := fun k f p ↦ by
    rw [hA, hA, sub_self, mul_zero, zero_mul, add_zero, TauCeti.PDE.kruzkovEntropy_apply,
      ← mul_assoc, real_sign_mul_sub_eq_kruzkovFlux]
  simp only [isParabolicEntropySolution_iff, isKruzkovParabolicReduction_iff, hloc, true_and, hid]

/-- Exact Kružkov specialization when $a \equiv 0$ everywhere. -/
theorem isParabolicEntropySolution_zero_iff_isKruzkovParabolicReduction {v : ℝ → ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ} :
    IsParabolicEntropySolution v (fun _ ↦ 0) u₀ u ↔ IsKruzkovParabolicReduction v u₀ u :=
  isParabolicEntropySolution_iff_isKruzkovParabolicReduction (Filter.EventuallyEq.rfl)

end KruzkovReduction

/-! ### Section 5: Classical PDE on $C^2$ Domains and Scaling Invariance -/

section ClassicalPDEAndScaling

private lemma continuousOn_le_zero_of_integral_mul_testFunction_eq_zero {U : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ))) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g U)
    (horth : ∀ f : TestFunction upperHalfPlanePi ℝ 2, tsupport (f : ℝ × ℝ → ℝ) ⊆ U →
      ∫ p in U, g p * f p = 0) :
    ∀ p ∈ U, g p ≤ 0 := by
  intro p₀ hp₀; by_contra! hpos
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem
    (hU_open.mem_nhds hp₀) ((hg.continuousAt (hU_open.mem_nhds hp₀)).preimage_mem_nhds
      (Ioi_mem_nhds (half_lt_self hpos))))
  let r : ℝ := R / 4; have hr_pos : 0 < r := by positivity
  have hcb_sub : Metric.closedBall p₀ (2 * r) ⊆ U ∩ {p : ℝ × ℝ | g p₀ / 2 < g p} :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hR_sub
  let f : TestFunction upperHalfPlanePi ℝ 2 :=
    ⟨prodBump p₀ hr_pos, prodBump_contDiff p₀ hr_pos, prodBump_hasCompactSupport p₀ hr_pos,
      fun q hq ↦ hU_sub (hcb_sub (prodBump_tsupport_subset p₀ _ hq)).1⟩
  have hts : tsupport (f : ℝ × ℝ → ℝ) ⊆ U :=
    fun q hq ↦ (hcb_sub (prodBump_tsupport_subset p₀ _ hq)).1
  have hint_U : IntegrableOn (fun p ↦ g p * f p) U volume :=
    ((f.continuous.integrable_mul_of_continuousOn f.hasCompactSupport hts hg).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).integrableOn
  have hball_sub : Metric.ball p₀ r ⊆ U := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith)).trans fun _ hq ↦ (hcb_sub hq).1)
  have hnn : ∀ p ∈ U, 0 ≤ g p * f p := fun p _ ↦ by
    by_cases hp : p ∈ Metric.closedBall p₀ (2 * r)
    · exact mul_nonneg (by linarith [show g p₀ / 2 < g p from (hcb_sub hp).2])
        (prodBump_nonneg p₀ _ p)
    · rw [show (f : ℝ × ℝ → ℝ) p = prodBump p₀ hr_pos p from rfl,
        prodBump_zero_of_notMem_closedBall p₀ _ hp, mul_zero]
  have hmono1 := setIntegral_mono_set hint_U (ae_restrict_of_forall_mem hU_open.measurableSet hnn)
    (Filter.Eventually.of_forall fun _ h ↦ hball_sub h)
  have hmono2 : ∫ p in Metric.ball p₀ r, (g p₀ / 2) ≤ ∫ p in Metric.ball p₀ r, g p * f p :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hint_U.mono_set hball_sub) measurableSet_ball fun p hp ↦ by
      rw [show f p = 1 from prodBump_one_of_mem_closedBall p₀ _ (Metric.ball_subset_closedBall hp),
        mul_one]
      exact (hcb_sub (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.ball_subset_closedBall hp))).2.le
  have hvol : 0 < volume.real (Metric.ball p₀ r) := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨p₀, Metric.mem_ball_self hr_pos⟩).ne'
    measure_ball_lt_top.ne
  rw [setIntegral_const, smul_eq_mul] at hmono2
  linarith [horth f hts, mul_pos hvol (half_pos hpos)]

/-- Variational fundamental lemma on an open subset $U \subseteq \Pi$: a continuous function
orthogonal to every $C_0^2(U)$ test function vanishes identically on $U$. -/
theorem continuousOn_eq_zero_of_integral_mul_testFunction_eq_zero {U : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ))) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g U)
    (horth : ∀ f : TestFunction upperHalfPlanePi ℝ 2, tsupport (f : ℝ × ℝ → ℝ) ⊆ U →
      ∫ p in U, g p * f p = 0) :
    ∀ p ∈ U, g p = 0 := fun p hp ↦ le_antisymm
  (continuousOn_le_zero_of_integral_mul_testFunction_eq_zero hU_open hU_sub hg horth p hp)
  (neg_nonpos.mp (continuousOn_le_zero_of_integral_mul_testFunction_eq_zero hU_open hU_sub hg.neg
    (fun f hf ↦ by
      rw [show (fun q ↦ (-g) q * f q) = fun q ↦ -(g q * f q) from funext fun q ↦ neg_mul _ _,
        integral_neg, horth f hf, neg_zero]) p hp))

private lemma deriv_mul_zero_of_contDiffAt_on {U : Set (ℝ × ℝ)} {h w : ℝ × ℝ → ℝ}
    (hh : ∀ p ∈ U, ContDiffAt ℝ 1 h p) (hw_cd : ContDiff ℝ 1 w)
    (hw_cs : HasCompactSupport w) (hw_ts : tsupport w ⊆ U) :
    (Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ h (s, p.2) * w (s, p.2)) p.1) volume ∧
      ∫ p : ℝ × ℝ, deriv (fun s ↦ h (s, p.2) * w (s, p.2)) p.1 = 0) ∧
    (Integrable (fun p : ℝ × ℝ ↦ deriv (fun y ↦ h (p.1, y) * w (p.1, y)) p.2) volume ∧
      ∫ p : ℝ × ℝ, deriv (fun y ↦ h (p.1, y) * w (p.1, y)) p.2 = 0) := by
  have hcd : ContDiff ℝ 1 (fun p ↦ h p * w p) := contDiff_iff_contDiffAt.mpr fun p ↦ by
    by_cases hp : p ∈ U
    · exact (hh p hp).mul hw_cd.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hp (hw_ts hm)] with q hq
      dsimp only [Pi.zero_apply] at hq; rw [hq, mul_zero]
  have hcs : HasCompactSupport (fun p ↦ h p * w p) := hw_cs.mul_left
  exact ⟨⟨integrable_deriv_fst_of_contDiff hcd hcs, integral_deriv_fst_eq_zero hcd hcs⟩,
    ⟨integrable_deriv_snd_of_contDiff hcd hcs, integral_deriv_snd_eq_zero hcd hcs⟩⟩

/-- On any open subdomain $U \subseteq \Pi$ where $u$ is $C^2$, $v(u)$ is continuous, and
$a^2(u)$ is $C^1$, every parabolic weak solution satisfies the classical PDE
$\partial_t u + v(u)\,\partial_x u - t\,\partial_x(a^2(u)\,\partial_x u) = 0$ pointwise on $U$. -/
theorem IsParabolicWeakSolution.classical_pde_on {v a : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsParabolicWeakSolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    (hu_cd : ContDiffOn ℝ 2 u U)
    (hv_cont : ∀ p ∈ U, ContinuousAt v (u p))
    (ha_cd : ∀ p ∈ U, ContDiffAt ℝ 1 (fun s ↦ a s ^ 2) (u p)) :
    ∀ p ∈ U,
      deriv (fun s ↦ u (s, p.2)) p.1 + v (u p) * deriv (fun y ↦ u (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ a (u (p.1, y)) ^ 2 * deriv (fun z ↦ u (p.1, z)) y) p.2 = 0 := by
  classical
  have hu_at : ∀ p ∈ U, ContDiffAt ℝ 2 u p := fun p hp ↦ hu_cd.contDiffAt (hU_open.mem_nhds hp)
  have hdu_cont : ∀ p ∈ U, ContinuousAt (fderiv ℝ u) p := fun p hp ↦
    ((hu_at p hp).fderiv_right (m := 0) (by norm_num)).continuousAt
  let ux : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ u p (0, 1)
  let fluxDiff : ℝ × ℝ → ℝ := fun p ↦ a (u p) ^ 2 * ux p
  have hux_cd : ∀ p ∈ U, ContDiffAt ℝ 1 ux p := fun p hp ↦
    ((hu_at p hp).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have ha2_cd : ∀ p ∈ U, ContDiffAt ℝ 1 (fun q ↦ a (u q) ^ 2) p := fun p hp ↦
    (ha_cd p hp).comp p ((hu_at p hp).of_le (by norm_num))
  have hflux_cd : ∀ p ∈ U, ContDiffAt ℝ 1 fluxDiff p := fun p hp ↦ (ha2_cd p hp).mul (hux_cd p hp)
  let g : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u (s, p.2)) p.1 +
    v (u p) * deriv (fun y ↦ u (p.1, y)) p.2 -
    p.1 * deriv (fun y ↦ a (u (p.1, y)) ^ 2 * deriv (fun z ↦ u (p.1, z)) y) p.2
  have hfl_eq : ∀ p ∈ U, deriv (fun y ↦ a (u (p.1, y)) ^ 2 *
      deriv (fun z ↦ u (p.1, z)) y) p.2 = fderiv ℝ fluxDiff p (0, 1) := fun p hp ↦ by
    have hev : (fun y ↦ a (u (p.1, y)) ^ 2 * deriv (fun z ↦ u (p.1, z)) y) =ᶠ[𝓝 p.2]
        fun y ↦ fluxDiff (p.1, y) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hU_open.mem_nhds hp)] with y hy
      have hd := (hasDerivAt_snd_of_contDiffAt ((hu_at (p.1, y) hy).of_le (by norm_num))).deriv
      dsimp only at hd; simp [fluxDiff, ux, hd]
    rw [hev.deriv_eq]; exact (hasDerivAt_snd_of_contDiffAt (hflux_cd p hp)).deriv
  have hg_eq : ∀ p ∈ U, g p = fderiv ℝ u p (1, 0) + v (u p) * ux p -
      p.1 * fderiv ℝ fluxDiff p (0, 1) := fun p hp ↦ by
    simp [g, ux, (hasDerivAt_fst_of_contDiffAt ((hu_at p hp).of_le (by norm_num))).deriv,
      (hasDerivAt_snd_of_contDiffAt ((hu_at p hp).of_le (by norm_num))).deriv, hfl_eq p hp]
  have hg_cont : ContinuousOn g U := fun p hp ↦ by
    have hc1 := (hdu_cont p hp).clm_apply (continuousAt_const (y := ((1, 0) : ℝ × ℝ)))
    have hc2 := ((hv_cont p hp).comp (hu_at p hp).continuousAt).fun_mul (hux_cd p hp).continuousAt
    have hc3 := continuousAt_fst.fun_mul
      ((((hflux_cd p hp).fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply
        (continuousAt_const (y := ((0, 1) : ℝ × ℝ))))
    exact ((hc1.fun_add hc2).fun_sub hc3).continuousWithinAt.congr
      (fun q hq ↦ hg_eq q hq) (hg_eq p hp)
  refine continuousOn_eq_zero_of_integral_mul_testFunction_eq_zero hU_open hU_sub hg_cont ?_
  intro f hf_sub
  have hphi_cd : ∀ p ∈ U, ContDiffAt ℝ 1 (fun q ↦ advectiveFlux v (u q)) p := fun p hp ↦
    contDiffAt_one_iff.mpr ⟨fun q ↦ v (u q) • fderiv ℝ u q, U, hU_open.mem_nhds hp,
      fun q hq ↦ (((hv_cont q hq).comp (hu_at q hq).continuousAt).smul
        (hdu_cont q hq)).continuousWithinAt,
      fun q hq ↦ (hasDerivAt_advectiveFlux hv_loc (hv_cont q hq)).comp_hasFDerivAt q
        (((hu_at q hq).of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt⟩
  have hA_cd : ∀ p ∈ U, ContDiffAt ℝ 1 (fun q ↦ diffusionPotential a (u q)) p := fun p hp ↦
    contDiffAt_one_iff.mpr ⟨fun q ↦ a (u q) ^ 2 • fderiv ℝ u q, U, hU_open.mem_nhds hp,
      fun q hq ↦ ((ha2_cd q hq).continuousAt.smul (hdu_cont q hq)).continuousWithinAt,
      fun q hq ↦ (hasDerivAt_diffusionPotential_of_sq ha_loc
        (ha_cd q hq).continuousAt).comp_hasFDerivAt q
        (((hu_at q hq).of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt⟩
  have hf1_cd : ContDiff ℝ 1 (f : ℝ × ℝ → ℝ) := f.contDiff.of_le (by norm_num)
  obtain ⟨⟨hi1, hz1⟩, _⟩ := deriv_mul_zero_of_contDiffAt_on
    (fun p hp ↦ (hu_at p hp).of_le (by norm_num)) hf1_cd f.hasCompactSupport hf_sub
  obtain ⟨_, ⟨hi2, hz2⟩⟩ :=
    deriv_mul_zero_of_contDiffAt_on hphi_cd hf1_cd f.hasCompactSupport hf_sub
  obtain ⟨_, ⟨hi3, hz3⟩⟩ := deriv_mul_zero_of_contDiffAt_on
    (fun p hp ↦ contDiffAt_fst.mul (hA_cd p hp)) (contDiff_dx f) (hasCompactSupport_dx f)
    ((tsupport_dx_subset f).trans hf_sub)
  obtain ⟨_, ⟨hi4, hz4⟩⟩ := deriv_mul_zero_of_contDiffAt_on
    (fun p hp ↦ contDiffAt_fst.mul (hflux_cd p hp)) hf1_cd f.hasCompactSupport hf_sub
  have hs1 := integral_sub ((hi1.add hi2).add hi3) hi4
  have hs2 := integral_add (hi1.add hi2) hi3; have hs3 := integral_add hi1 hi2
  dsimp only [Pi.sub_apply, Pi.add_apply] at hs1 hs2 hs3
  have hsum : ∫ p : ℝ × ℝ, (deriv (fun s ↦ u (s, p.2) * f (s, p.2)) p.1 +
      deriv (fun y ↦ advectiveFlux v (u (p.1, y)) * f (p.1, y)) p.2 +
      deriv (fun y ↦ p.1 * diffusionPotential a (u (p.1, y)) * dx f (p.1, y)) p.2 -
      deriv (fun y ↦ p.1 * fluxDiff (p.1, y) * f (p.1, y)) p.2) = 0 := by
    rw [hs1, hs2, hs3, hz1, hz2, hz3, hz4]; ring
  let W : ℝ × ℝ → ℝ := fun p ↦ u p * dt f p + advectiveFlux v (u p) * dx f p +
    p.1 * diffusionPotential a (u p) * dxx f p
  have hpoint : ∀ p : ℝ × ℝ,
      deriv (fun s ↦ u (s, p.2) * f (s, p.2)) p.1 +
        deriv (fun y ↦ advectiveFlux v (u (p.1, y)) * f (p.1, y)) p.2 +
        deriv (fun y ↦ p.1 * diffusionPotential a (u (p.1, y)) * dx f (p.1, y)) p.2 -
        deriv (fun y ↦ p.1 * fluxDiff (p.1, y) * f (p.1, y)) p.2 =
      (if p ∈ U then g p * f p else 0) + W p := fun p ↦ by
    by_cases hp : p ∈ U
    · have h1 := hasDerivAt_fst_of_contDiffAt ((hu_at p hp).of_le (by norm_num))
      have hdu := hasDerivAt_snd_of_contDiffAt ((hu_at p hp).of_le (by norm_num))
      have hf2 := hasDerivAt_snd_of_contDiffAt (hf1_cd.contDiffAt (x := p))
      have h2d := ((hasDerivAt_advectiveFlux hv_loc (hv_cont p hp)).comp p.2 hdu |>.fun_mul
        hf2).deriv
      have h3d := (((hasDerivAt_diffusionPotential_of_sq ha_loc
        (ha_cd p hp).continuousAt).comp p.2 hdu |>.const_mul p.1).fun_mul
          (hasDerivAt_snd_of_contDiffAt (contDiff_dx f).contDiffAt (p := p))).deriv
      have h4d := ((hasDerivAt_snd_of_contDiffAt (hflux_cd p hp)).const_mul p.1 |>.fun_mul
        hf2).deriv
      dsimp only [Function.comp_apply] at h2d h3d
      rw [(h1.fun_mul (hasDerivAt_fst_of_contDiffAt (hf1_cd.contDiffAt (x := p)))).deriv,
        h2d, h3d, h4d, ← dt_eq_fderiv f p, ← dx_eq_fderiv f p, ← dxx_eq_fderiv_dx f p,
        ← hfl_eq p hp]
      simp only [hp, ↓reduceIte, W, g, fluxDiff, ux, h1.deriv.symm, hdu.deriv.symm]; ring
    · have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hp (hf_sub hm)
      have h0f : (f : ℝ × ℝ → ℝ) =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
      have h0dx : dx f =ᶠ[𝓝 p] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hnt (tsupport_dx_subset f hm)
      have hfst : (fun s ↦ f (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually h0f
      have hsnd : (fun y ↦ f (p.1, y)) =ᶠ[𝓝 p.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually h0f
      have hsnd_dx : (fun y ↦ dx f (p.1, y)) =ᶠ[𝓝 p.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually h0dx
      have hdz : ∀ (a : ℝ → ℝ) {b : ℝ → ℝ} {x : ℝ}, b =ᶠ[𝓝 x] 0 →
          deriv (fun y ↦ a y * b y) x = 0 := fun a {b x} hb ↦
        ((by filter_upwards [hb] with y hy; simp [hy] :
          (fun y ↦ a y * b y) =ᶠ[𝓝 x] 0).deriv_eq).trans (by simp)
      dsimp only [W]
      rw [hdz (fun s ↦ u (s, p.2)) hfst, hdz (fun y ↦ advectiveFlux v (u (p.1, y))) hsnd,
        hdz (fun y ↦ p.1 * diffusionPotential a (u (p.1, y))) hsnd_dx,
        hdz (fun y ↦ p.1 * fluxDiff (p.1, y)) hsnd, dt_eq_zero_of_notMem_tsupport f hnt,
        dx_eq_zero_of_notMem_tsupport f hnt, dxx_eq_zero_of_notMem_tsupport f hnt]; simp [hp]
  simp_rw [hpoint] at hsum
  have hint_gf : Integrable (fun p ↦ if p ∈ U then g p * f p else 0) volume :=
    (f.continuous.integrable_mul_of_continuousOn f.hasCompactSupport hf_sub hg_cont).congr
      (Filter.Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ U
        · simp [hp, mul_comm]
        · simp [hp, image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hf_sub hm)])
  have hW0 : ∀ p ∉ (upperHalfPlanePi : Set (ℝ × ℝ)), W p = 0 := fun p hp ↦ by
    have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hp (f.tsupport_subset hm)
    simp only [W, dt_eq_zero_of_notMem_tsupport f hnt, dx_eq_zero_of_notMem_tsupport f hnt,
      dxx_eq_zero_of_notMem_tsupport f hnt, mul_zero, add_zero]
  have hint_w : Integrable W volume := by
    obtain ⟨w1, w2, w3⟩ := integrableOn_weak_terms hu.memLp_top hv_loc ha_loc f
    refine ((w1.add w2).add w3).integrable_indicator upperHalfPlanePi.isOpen.measurableSet
      |>.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ (upperHalfPlanePi : Set (ℝ × ℝ))
    · simp only [W, Pi.add_apply, Set.indicator_of_mem hp]
    · simp only [Set.indicator_of_notMem hp, hW0 p hp]
  rw [integral_add hint_gf hint_w,
    (by rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hW0]; exact hu.weak_eq f :
      ∫ p : ℝ × ℝ, W p = 0), add_zero,
    show (fun p ↦ if p ∈ U then g p * f p else 0) = U.indicator (fun p ↦ g p * f p) from
      funext fun p ↦ by by_cases hp : p ∈ U <;> simp [hp],
    integral_indicator hU_open.measurableSet] at hsum
  exact hsum

/-- Every parabolic entropy solution satisfies the classical PDE on smooth $C^2$ subdomains. -/
theorem IsParabolicEntropySolution.classical_pde_on {v a : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    (hu_cd : ContDiffOn ℝ 2 u U)
    (hv_cont : ∀ p ∈ U, ContinuousAt v (u p))
    (ha_cd : ∀ p ∈ U, ContDiffAt ℝ 1 (fun s ↦ a s ^ 2) (u p)) :
    ∀ p ∈ U,
      deriv (fun s ↦ u (s, p.2)) p.1 + v (u p) * deriv (fun y ↦ u (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ a (u (p.1, y)) ^ 2 * deriv (fun z ↦ u (p.1, z)) y) p.2 = 0 :=
  (hu.isParabolicWeakSolution hv_loc ha_loc).classical_pde_on hv_loc ha_loc hU_open hU_sub
    hu_cd hv_cont ha_cd

/-- Scaling invariance of parabolic entropy solutions under $(t, x) \mapsto (\lambda t, \lambda x)$
for $\lambda > 0$ when $u_0(\lambda x) = u_0(x)$ (Panov L132--134). -/
theorem IsParabolicEntropySolution.scale {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u) {lam : ℝ} (hlam : 0 < lam)
    (hu₀ : ∀ x, u₀ (lam * x) = u₀ x) :
    IsParabolicEntropySolution v a u₀ (fun p ↦ u (lam * p.1, lam * p.2)) := by
  let eHom : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.smul (Units.mk0 lam hlam.ne')
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := eHom.toMeasurableEquiv
  have he_apply : ∀ p : ℝ × ℝ, e p = (lam * p.1, lam * p.2) := fun p ↦
    Prod.ext (by simp [e, eHom, Units.smul_def]) (by simp [e, eHom, Units.smul_def])
  have hm1 : Measurable (lam • · : ℝ → ℝ) := (continuous_const_smul lam).measurable
  have hmap_vol : Measure.map (fun p : ℝ × ℝ ↦ lam • p) volume =
      ENNReal.ofReal (lam⁻¹ * lam⁻¹) • volume := by
    have h1 : Measure.map (lam • · : ℝ → ℝ) (volume : Measure ℝ) =
        ENNReal.ofReal |lam⁻¹| • volume := by
      simpa [Module.finrank_self, pow_one] using
        Measure.map_addHaar_smul (volume : Measure ℝ) hlam.ne'
    rw [Measure.volume_eq_prod, show (fun p : ℝ × ℝ ↦ lam • p) = Prod.map (lam • ·) (lam • ·) from
        rfl, ← Measure.map_prod_map _ _ hm1 hm1, h1, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, abs_of_pos (inv_pos.mpr hlam),
      ← ENNReal.ofReal_mul (inv_pos.mpr hlam).le]
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ lam • p) upperHalfPlanePi upperHalfPlanePi :=
    fun p hp ↦ mul_pos hlam ((mem_coe_upperHalfPlanePi p).mp hp)
  have hqmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ lam • p)
      (volume.restrict upperHalfPlanePi) (volume.restrict upperHalfPlanePi) := by
    have h1 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hlam.ne'
    exact (by rw [Measure.volume_eq_prod]; exact h1.prodMap h1 :
      QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ lam • p) volume volume).restrict hmaps
  have hloc_diff : LocallyIntegrableOn
      (fun p : ℝ × ℝ ↦ diffusionPotential a (u (lam * p.1, lam * p.2)) ^ 2)
      upperHalfPlanePi volume := fun p hp ↦ by
    obtain ⟨t, ht_nhds, ht_int⟩ := hu.locallyIntegrableOn_diffusion_sq (e p) (hmaps hp)
    refine ⟨e ⁻¹' t, eHom.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps ht_nhds, ?_⟩
    have hsmul_int : IntegrableOn (fun q ↦ diffusionPotential a (u q) ^ 2)
        (e '' (e ⁻¹' t)) (ENNReal.ofReal (lam⁻¹ * lam⁻¹) • volume) := by
      rw [e.surjective.image_preimage t, IntegrableOn, Measure.restrict_smul]
      exact ht_int.smul_measure ENNReal.ofReal_ne_top
    exact (MeasurePreserving.integrableOn_image ⟨e.measurable, hmap_vol⟩
      e.measurableEmbedding |>.mp hsmul_int).congr
      (Filter.Eventually.of_forall fun q ↦ by simp [he_apply])
  refine ⟨hu.memLp_top.comp_quasiMeasurePreserving_top hqmp, hloc_diff, ?_, ?_⟩
  · intro k f hf
    let g : TestFunction upperHalfPlanePi ℝ 2 :=
      ⟨fun q ↦ f (lam⁻¹ * q.1, lam⁻¹ * q.2),
        f.contDiff.comp ((contDiff_const.mul contDiff_fst).prodMk
          (contDiff_const.mul contDiff_snd)),
        f.hasCompactSupport.comp_homeomorph
          (Homeomorph.smul (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne'))),
        fun q hq ↦ by
          have hm := f.tsupport_subset (tsupport_comp_subset_preimage (f : ℝ × ℝ → ℝ)
            (f := fun q : ℝ × ℝ ↦ (lam⁻¹ * q.1, lam⁻¹ * q.2))
            ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))
            hq)
          rw [mem_coe_upperHalfPlanePi] at hm ⊢
          exact pos_of_mul_pos_right hm (inv_pos.mpr hlam).le⟩
    have hg_apply : ∀ q : ℝ × ℝ, g q = f (lam⁻¹ * q.1, lam⁻¹ * q.2) := fun _ ↦ rfl
    have hdt : ∀ p : ℝ × ℝ, dt f p = lam * dt g (lam * p.1, lam * p.2) := fun p ↦ by
      have h0 := (hasDerivAt_fst_of_contDiffAt (g.contDiff.contDiffAt.of_le (by norm_num))
        (p := (lam * p.1, lam * p.2))).comp p.1 ((hasDerivAt_id p.1).const_mul lam)
      rw [dt_apply, show (fun t ↦ f (t, p.2)) = fun t ↦ g (lam * t, lam * p.2) from
          funext fun t ↦ by rw [hg_apply]; simp [inv_mul_cancel_left₀ hlam.ne'],
        dt_eq_fderiv, show deriv (fun t ↦ g (lam * t, lam * p.2)) p.1 =
          fderiv ℝ (g : ℝ × ℝ → ℝ) (lam * p.1, lam * p.2) (1, 0) * (lam * 1) from h0.deriv]; ring
    have hdx : ∀ p : ℝ × ℝ, dx f p = lam * dx g (lam * p.1, lam * p.2) := fun p ↦ by
      have h0 := (hasDerivAt_snd_of_contDiffAt (g.contDiff.contDiffAt.of_le (by norm_num))
        (p := (lam * p.1, lam * p.2))).comp p.2 ((hasDerivAt_id p.2).const_mul lam)
      rw [dx_apply, show (fun x ↦ f (p.1, x)) = fun x ↦ g (lam * p.1, lam * x) from
          funext fun x ↦ by rw [hg_apply]; simp [inv_mul_cancel_left₀ hlam.ne'],
        dx_eq_fderiv, show deriv (fun x ↦ g (lam * p.1, lam * x)) p.2 =
          fderiv ℝ (g : ℝ × ℝ → ℝ) (lam * p.1, lam * p.2) (0, 1) * (lam * 1) from h0.deriv]; ring
    have hdxx : ∀ p : ℝ × ℝ, dxx f p = lam ^ 2 * dxx g (lam * p.1, lam * p.2) := fun p ↦ by
      have h0 := ((hasDerivAt_snd_of_contDiffAt (contDiff_dx g).contDiffAt
        (p := (lam * p.1, lam * p.2))).comp p.2 ((hasDerivAt_id p.2).const_mul lam)).const_mul lam
      rw [dxx_apply, show (fun x ↦ deriv (fun y ↦ f (p.1, y)) x) =
          fun x ↦ lam * dx g (lam * p.1, lam * x) from
          funext fun x ↦ by rw [← dx_apply f (p.1, x), hdx (p.1, x)],
        dxx_eq_fderiv_dx, show deriv (fun x ↦ lam * dx g (lam * p.1, lam * x)) p.2 =
          lam * (fderiv ℝ (dx g) (lam * p.1, lam * p.2) (0, 1) * (lam * 1)) from h0.deriv]; ring
    let H : ℝ × ℝ → ℝ := fun q ↦ |u q - k| * dt g q + Real.sign (u q - k) *
      ((advectiveFlux v (u q) - advectiveFlux v k) * dx g q +
        q.1 * (diffusionPotential a (u q) - diffusionPotential a k) * dxx g q)
    simp_rw [show ∀ p : ℝ × ℝ,
        |u (lam * p.1, lam * p.2) - k| * dt f p + Real.sign (u (lam * p.1, lam * p.2) - k) *
            ((advectiveFlux v (u (lam * p.1, lam * p.2)) - advectiveFlux v k) * dx f p +
              p.1 * (diffusionPotential a (u (lam * p.1, lam * p.2)) -
                diffusionPotential a k) * dxx f p) = lam * H (e p) from fun p ↦ by
      simp only [H, he_apply, hdt p, hdx p, hdxx p]; ring, integral_const_mul]
    have hcv : ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)), H (e p) =
        (lam⁻¹ * lam⁻¹) * ∫ q in (upperHalfPlanePi : Set (ℝ × ℝ)), H q := by
      have h1 := setIntegral_map_equiv (μ := volume) e H (upperHalfPlanePi : Set (ℝ × ℝ))
      rw [show e ⁻¹' (upperHalfPlanePi : Set (ℝ × ℝ)) = upperHalfPlanePi from by
          ext p; simp [e, eHom, Units.smul_def, mul_pos_iff_of_pos_left hlam],
        show (e : ℝ × ℝ → ℝ × ℝ) = fun p ↦ lam • p from rfl, hmap_vol, Measure.restrict_smul,
        integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
      exact h1.symm
    rw [hcv]; exact mul_nonneg hlam.le (mul_nonneg (by positivity) (hu.entropy_ineq k fun q ↦ hf _))
  · intro c₁ c₂
    have hsmul_icc : lam • Set.Icc c₁ c₂ = Set.Icc (lam * c₁) (lam * c₂) := by
      ext y; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hlam.ne', inv_mul_le_iff₀ hlam,
        le_inv_mul_iff₀ hlam]
    simp_rw [show ∀ t : ℝ, ∫ x in Set.Icc c₁ c₂, |u (lam * t, lam * x) - u₀ x| =
        lam⁻¹ * ∫ y in Set.Icc (lam * c₁) (lam * c₂), |u (lam * t, y) - u₀ y| from fun t ↦ by
      rw [show (fun x ↦ |u (lam * t, lam * x) - u₀ x|) = fun x ↦
        |u (lam * t, lam • x) - u₀ (lam • x)| from funext fun x ↦ by simp [smul_eq_mul, hu₀ x]]
      simpa [Module.finrank_self, pow_one, smul_eq_mul, hsmul_icc] using
        Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ |u (lam * t, y) - u₀ y|)
          (Set.Icc c₁ c₂) hlam]
    simpa [mul_zero] using tendsto_const_nhds.mul ((hu.trace (lam * c₁) (lam * c₂)).comp
      (tendsto_inf.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const_mul lam).continuousAt.tendsto.mono_left
          (inf_le_left.trans nhdsWithin_le_nhds)).trans_eq (by simp))
        (Filter.mem_inf_of_left (eventually_nhdsWithin_of_forall fun _ ht ↦ mul_pos hlam ht)),
        ((Measure.quasiMeasurePreserving_smul volume hlam.ne').tendsto_ae).mono_left
          inf_le_right⟩))

/-- Self-similarity identity $u(t, x) = u(1, x / t)$ for any scale-invariant function on $\Pi$
(Panov L133). -/
theorem eq_div_of_scale_invariant {u : ℝ × ℝ → ℝ}
    (hscale : ∀ lam : ℝ, 0 < lam → ∀ p ∈ upperHalfPlanePi, u (lam * p.1, lam * p.2) = u p)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : u (t, x) = u (1, x / t) := by
  have h := hscale t ht (1, x / t) (by simp [mem_upperHalfPlanePi])
  rw [mul_one, mul_div_cancel₀ x ht.ne'] at h; exact h

end ClassicalPDEAndScaling

/-! ### Section 6: Non-Vacuity and Selectivity Witnesses -/

section Witnesses

/-- Non-triviality of the essential-limit filter
$\mathcal{N}_{0^+} \sqcap \mathrm{ae}(\mathrm{vol})$. -/
lemma neBot_nhdsWithin_Ioi_zero_inf_ae : (𝓝[>] (0 : ℝ) ⊓ ae volume).NeBot := by
  rw [Filter.neBot_iff]; intro hbot
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_inf_iff.mp
    ((by rw [hbot]; exact Filter.mem_bot : (∅ : Set ℝ) ∈ 𝓝[>] (0 : ℝ) ⊓ ae volume))
  obtain ⟨ε, _, hball⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hs
  have hvol0 : volume (Set.Ioo 0 ε) = 0 := measure_mono_null (fun x hx ↦ fun hxt ↦
    Set.notMem_empty x (hst ▸ ⟨hball ⟨by simp [Metric.mem_ball, abs_of_pos hx.1, hx.2],
      hx.1⟩, hxt⟩)) (ae_iff.mp ht)
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hvol0; linarith

/-- Unconditional non-vacuity: every constant state $c \in \mathbb{R}$ is a parabolic entropy
solution for $u_0 \equiv c$ and arbitrary coefficients $v, a$. -/
theorem isParabolicEntropySolution_const (v a : ℝ → ℝ) (c : ℝ) :
    IsParabolicEntropySolution v a (fun _ ↦ c) (fun _ ↦ c) := by
  refine ⟨memLp_top_const c, (locallyIntegrable_const _).locallyIntegrableOn _, fun k f _ ↦ ?_,
    fun c₁ c₂ ↦ by simpa [sub_self] using tendsto_const_nhds⟩
  have hz := (integral_const_mul_test_terms f |c - k|
    (Real.sign (c - k) * (advectiveFlux v c - advectiveFlux v k))
    (Real.sign (c - k) * (diffusionPotential a c - diffusionPotential a k))).2
  rw [← hz]; exact le_of_eq (congr_arg _ (funext fun p ↦ by ring))

/-- Selectivity witness: the bounded step function $u(t, x) = \mathbf{1}_{t \ge 1}$ satisfies
$u \in L^\infty(\Pi)$, $A(u) \in L^2_{\mathrm{loc}}(\Pi)$, and exact initial trace
$u(0, \cdot) = 0$, yet fails to be a parabolic entropy solution for $v = 0, a = 0$. -/
theorem not_isParabolicEntropySolution_step :
    ¬ IsParabolicEntropySolution (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun p ↦ if p.1 < 1 then 0 else 1) := by
  intro hu
  have hw := hu.isParabolicWeakSolution (locallyIntegrable_const 0)
    (by simpa using locallyIntegrable_const (0 : ℝ))
  let f : TestFunction upperHalfPlanePi ℝ 2 :=
    ⟨prodBump (1, 0) (by norm_num : (0 : ℝ) < 1 / 4),
      prodBump_contDiff _ _, prodBump_hasCompactSupport _ _, fun p hp ↦ by
      have hcb := prodBump_tsupport_subset (1, (0 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4) hp
      rw [Metric.mem_closedBall, Prod.dist_eq] at hcb
      rw [mem_coe_upperHalfPlanePi]; linarith [(abs_le.mp ((le_max_left _ _).trans hcb)).1]⟩
  have h0 := hw.weak_eq f
  simp only [advectiveFlux_apply, diffusionPotential_apply, zero_pow two_ne_zero,
    intervalIntegral.integral_zero, zero_mul, mul_zero, add_zero] at h0
  have hint : Integrable (fun p : ℝ × ℝ ↦ (if p.1 < 1 then (0 : ℝ) else 1) * dt f p) volume :=
    (integrable_dt f).mono (((Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const).aestronglyMeasurable).mul
      (continuous_dt f).aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ by
        split_ifs <;> simp)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [dt_eq_zero_of_notMem_tsupport f fun hm ↦ hp (f.tsupport_subset hm), mul_zero],
    Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])] at h0
  have hslice : ∀ x : ℝ, ∫ t : ℝ, (if t < 1 then (0 : ℝ) else 1) * dt f (t, x) = -f (1, x) := by
    intro x
    have hae : (fun t : ℝ ↦ (if t < 1 then (0 : ℝ) else 1) * dt f (t, x)) =ᵐ[volume]
        (Set.Ioc (1 : ℝ) 2).indicator (fun t ↦ deriv (fun s ↦ f (s, x)) t) := by
      filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ 1} = 0)] with t ht
      by_cases hlt : t < 1
      · simp [hlt, Set.indicator_of_notMem fun hm : t ∈ Set.Ioc (1 : ℝ) 2 ↦ hlt.not_gt hm.1]
      · have hgt : 1 < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm ht)
        by_cases hle2 : t ≤ 2
        · simp [hlt, hgt, hle2, dt_apply]
        · have hnt : (t, x) ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ by
            have hcb := prodBump_tsupport_subset (1, (0 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4) hm
            linarith [(abs_le.mp ((le_max_left _ _).trans (Metric.mem_closedBall.mp hcb))).2]
          rw [dt_eq_zero_of_notMem_tsupport f hnt, mul_zero]
          simp [Set.indicator_of_notMem (fun hm : t ∈ Set.Ioc (1 : ℝ) 2 ↦ hle2 hm.2)]
    have hf1 : ContDiff ℝ 1 (fun s : ℝ ↦ f (s, x)) :=
      (f.contDiff.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    have hf2 : f (2, x) = 0 := prodBump_zero_of_notMem_closedBall (1, 0) _ fun hm ↦ by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] at hm
      linarith [(le_max_left _ _).trans hm]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hf1.differentiable one_ne_zero s)
        ((hf1.continuous_deriv le_rfl).intervalIntegrable 1 2), hf2, zero_sub]
  dsimp only at h0; simp_rw [hslice] at h0; rw [integral_neg, neg_eq_zero] at h0
  have hint_x : Integrable (fun x : ℝ ↦ f (1, x)) volume :=
    (f.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.isCompact.image
        continuous_snd) fun x hx ↦ ⟨(1, x), subset_tsupport _ hx, rfl⟩)
  have hmono : ∫ x in Metric.ball (0 : ℝ) (1 / 4), (1 : ℝ) ≤ ∫ x : ℝ, f (1, x) :=
    (setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hint_x.integrableOn measurableSet_ball fun x hx ↦
      (prodBump_one_of_mem_closedBall (1, 0) _ (Metric.mem_closedBall.mpr
        (by rw [Prod.dist_eq]; exact max_le (by simp) (Metric.mem_ball.mp hx).le))).ge).trans
      (setIntegral_le_integral hint_x (Filter.Eventually.of_forall fun _ ↦ prodBump_nonneg _ _ _))
  have hvol : 0 < volume.real (Metric.ball (0 : ℝ) (1 / 4)) := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩).ne'
    measure_ball_lt_top.ne
  rw [setIntegral_const, smul_eq_mul, mul_one] at hmono; linarith

end Witnesses

end Papers.arxiv_2301_13292
