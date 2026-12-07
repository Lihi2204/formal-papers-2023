module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gutiérrez, Adrián Canella-Ortiz,
   Carlos Pérez-Espigares, "Finding the effective dynamics to make rare events typical in
   chaotic maps", arXiv:2304.13754 (v3), https://arxiv.org/abs/2304.13754v3, DOI:
   https://doi.org/10.1103/PhysRevLett.131.227201. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.MarkovOperator
public import Papers.arxiv_2304_13754.DoobEffectiveMap
public import Papers.arxiv_2304_13754.FrobeniusPerron
public import Papers.arxiv_2304_13754.LargeDeviationRate

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Generalized Doob Operator, Markov Probability Conservation, Tilted SCGF Shift, and Rigidity

Formalizes the generalized Doob operator $L_{s_0}^D$, its observable adjoint
$(L_{s_0}^D)^\dagger$, stationary density $\rho_{s_0}^D = l_{s_0} r_{s_0}$, probability
conservation, tilted Doob SCGF and rate-function shift, Hellmann–Feynman stationary expectation,
and deterministic coboundary rigidity from Ricardo Gutiérrez, Adrián Canella-Ortiz, and Carlos
Pérez-Espigares, *Finding the effective dynamics to make rare events typical in chaotic maps*
(`arXiv:2304.13754v3`), under standard Lean axioms:

1. **Generalized Doob operator, adjoint, and stationary density**: Density operator
   `doobOperator`, observable adjoint `doobAdjoint`, deterministic pullback formula
   `doobAdjoint_tiltedKoopmanOp`, unconditional bridge `doobAdjoint_eq_doobTransform` to
   `MeasureTheory.doobTransform`, stationary product density `doobStationaryDensity`, pointwise
   and a.e. eigenfunction stationarity (`doobOperator_stationary`,
   `doobOperator_tiltedFPOp_ae_stationary`), and duality pairing `integral_mul_doobOperator`.
2. **Property 1 (probability conservation and Markov characterization)**: Unit preservation
   `doobAdjoint_one` (contrasted with `tiltedKoopmanOp_one_ne_one` for $s \ne 0$), Markov-operator
   characterization `isMarkovOperatorOn_doobAdjoint_iff` and `isMarkovOperatorOn_doobAdjoint` via
   `MeasureTheory.isMarkovOperatorOn_doobTransform_iff`, and total mass conservation
   `integral_doobOperator_eq`.
3. **Property 2 (tilted Doob operator, shifted SCGF, Hellmann–Feynman mean, and effective-map
   time average)**: Tilted Doob operator `tiltedDoobOperator`, tilt-shift identity
   `tiltedDoobOperator_eq_shift`, right eigenfunction `doobStationaryDensity l₀ r_{s₀+s}` with
   eigenvalue $e^{\theta(s_0+s)-\theta_0}$ (`tiltedDoobOperator_rightEigenfunction`,
   `tiltedDoobOperator_ae_rightEigenfunction`), Doob SCGF `doobScgf` with cumulant-shift
   derivative equivalence `hasDerivAt_doobScgf` / `hasDerivAt_doobScgf_zero`, Legendre rate shift
   `rateFunction_doobScgf` ($I^D(a) = I(a) + \theta(s_0) + s_0 a$) making the biased mean typical
   (`rateFunction_doobScgf_eq_zero_of_hasDerivAt`), spectral finite-difference identity
   `exp_sub_scgf_mul_integral_eq`, Hellmann–Feynman stationary expectation
   `hasDerivAt_scgf_neg_integral_doobStationaryDensity` ($-\theta'(s_0) = \int g \rho_{s_0}^D$),
   effective-map stationary trajectory average `doobEffectiveMap_stationary_timeAvg`, and
   pointwise ergodic trajectory convergence `ae_tendsto_timeAvgObservable_doobEffectiveMap`.
4. **Deterministic coboundary rigidity and finite-state Markov witness**: Pointwise deterministic
   left-eigenfunction rigidity `deterministic_leftEigenfunction_coboundary` together with periodic
   orbit obstruction `deterministic_leftEigenfunction_periodic_sum` and
   `not_exists_pos_leftEigenfunction_of_fixedPts_ne`, contrasted with an explicit two-state
   stochastic witness `exists_noncoboundary_doobOperator_witness` where the Doob adjoint is a
   genuine Markov operator strictly distinct from the unbiased transition operator.

## Main declarations

* `Papers.arxiv_2304_13754.doobOperator`, `Papers.arxiv_2304_13754.doobAdjoint`,
  `Papers.arxiv_2304_13754.doobAdjoint_eq_doobTransform`,
  `Papers.arxiv_2304_13754.doobStationaryDensity`,
  `Papers.arxiv_2304_13754.doobOperator_stationary`,
  `Papers.arxiv_2304_13754.integral_mul_doobOperator`
* `Papers.arxiv_2304_13754.doobAdjoint_one`,
  `Papers.arxiv_2304_13754.isMarkovOperatorOn_doobAdjoint`,
  `Papers.arxiv_2304_13754.integral_doobOperator_eq`
* `Papers.arxiv_2304_13754.tiltedDoobOperator`,
  `Papers.arxiv_2304_13754.tiltedDoobOperator_eq_shift`,
  `Papers.arxiv_2304_13754.tiltedDoobOperator_rightEigenfunction`,
  `Papers.arxiv_2304_13754.tiltedDoobOperator_ae_rightEigenfunction`,
  `Papers.arxiv_2304_13754.doobScgf`, `Papers.arxiv_2304_13754.hasDerivAt_doobScgf`,
  `Papers.arxiv_2304_13754.rateFunction_doobScgf`,
  `Papers.arxiv_2304_13754.exp_sub_scgf_mul_integral_eq`,
  `Papers.arxiv_2304_13754.hasDerivAt_scgf_neg_integral_doobStationaryDensity`,
  `Papers.arxiv_2304_13754.doobEffectiveMap_stationary_timeAvg`,
  `Papers.arxiv_2304_13754.ae_tendsto_timeAvgObservable_doobEffectiveMap`
* `Papers.arxiv_2304_13754.deterministic_leftEigenfunction_coboundary`,
  `Papers.arxiv_2304_13754.exists_noncoboundary_doobOperator_witness`

## Source correspondence

* Main text lines 88–93 (Eq. 2) and SM §S1.3 Eqs. (S15)–(S17) (lines 925–948): `doobOperator`,
  `doobAdjoint`, `doobAdjoint_tiltedKoopmanOp`, `doobAdjoint_eq_doobTransform`,
  `doobStationaryDensity`, `doobOperator_stationary`, `doobOperator_tiltedFPOp_ae_stationary`,
  `integral_mul_doobOperator`.
* Main text line 94 (Property i) and SM §S1.3 lines 940–950 (Eqs. S16–S17): `doobAdjoint_one`,
  `tiltedKoopmanOp_one_ne_one`, `isMarkovOperatorOn_doobAdjoint_iff`,
  `isMarkovOperatorOn_doobAdjoint`, `integral_doobOperator_eq`.
* Main text lines 94–105 (Property ii, Eq. 3), SM §S1.3–S1.4 Eqs. (S18)–(S21) (lines 952–996),
  and SM §S2 line 1058: `tiltedDoobOperator`, `tiltedDoobOperator_eq_shift`,
  `tiltedDoobOperator_rightEigenfunction`, `tiltedDoobOperator_ae_rightEigenfunction`, `doobScgf`,
  `hasDerivAt_doobScgf`, `hasDerivAt_doobScgf_zero`, `convexOn_doobScgf`, `rateFunction_doobScgf`,
  `rateFunction_doobScgf_nonneg`, `rateFunction_doobScgf_eq_zero_of_hasDerivAt`,
  `exp_sub_scgf_mul_integral_eq`, `hasDerivAt_scgf_neg_integral_doobStationaryDensity`,
  `doobEffectiveMap_stationary_timeAvg`, `ae_tendsto_timeAvgObservable_doobEffectiveMap`.

## Formalization Notes

* SM §S1.2–S1.3 (lines 912–949) writes the deterministic tilted Koopman eigenvalue equation
  $L_{s_0}^\dagger[l_{s_0}](x) = e^{-s_0 g(x)} l_{s_0}(f(x)) = e^{\theta(s_0)} l_{s_0}(x)$ as a
  pointwise identity for a positive function $l_{s_0} > 0$. Taking logarithms forces the
  cohomological coboundary relation $-s_0 g(x) = \theta(s_0) + \ln l_{s_0}(x) - \ln l_{s_0}(f(x))$
  (`deterministic_leftEigenfunction_coboundary`), which collapses the deterministic Doob adjoint
  $(L_{s_0}^D)^\dagger$ identically back to the original Koopman operator $L^\dagger$ and cannot
  hold whenever two fixed points or periodic orbits carry distinct time averages of $g$ at
  $s_0 \ne 0$ (`deterministic_leftEigenfunction_periodic_sum`,
  `not_exists_pos_leftEigenfunction_of_fixedPts_ne`). In contrast, for genuinely stochastic or
  coarse-grained Markov transition operators (such as the finite-bin Ulam discretizations used in
  SM §S2), positive left eigenfunctions exist for non-coboundary observables and yield nontrivial
  Doob Markov operators (`exists_noncoboundary_doobOperator_witness`), which is why the paper
  subsequently constructs the deterministic effective chaotic map $f_{s_0}^D$ via cumulative
  distribution conjugacy from $\rho_{s_0}^D = l_{s_0} r_{s_0}$ rather than directly from the
  operator $L_{s_0}^D$.
-/

public section

namespace Papers.arxiv_2304_13754

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Generalized Doob operator, adjoint, and stationary density -/

/-- The generalized Doob density operator
$L_{s_0}^D[\alpha](x) = e^{-\theta_0} l_0(x)\, L[y \mapsto l_0(y)^{-1} \alpha(y)](x)$ associated
with a tilted transfer operator $L$, log-eigenvalue $\theta_0$, and left eigenfunction $l_0$. -/
noncomputable def doobOperator {X : Type*} (L : (X → ℝ) → (X → ℝ)) (θ₀ : ℝ) (l₀ α : X → ℝ)
    (x : X) : ℝ :=
  Real.exp (-θ₀) * l₀ x * L (fun y ↦ (l₀ y)⁻¹ * α y) x

/-- Unapplied definitional equation for `doobOperator`. -/
theorem doobOperator_def {X : Type*} (L : (X → ℝ) → (X → ℝ)) (θ₀ : ℝ) (l₀ α : X → ℝ) :
    doobOperator L θ₀ l₀ α = fun x ↦ Real.exp (-θ₀) * l₀ x * L (fun y ↦ (l₀ y)⁻¹ * α y) x := by rfl

/-- Pointwise evaluation of `doobOperator`. -/
@[simp] theorem doobOperator_apply {X : Type*} (L : (X → ℝ) → (X → ℝ)) (θ₀ : ℝ) (l₀ α : X → ℝ)
    (x : X) :
    doobOperator L θ₀ l₀ α x = Real.exp (-θ₀) * l₀ x * L (fun y ↦ (l₀ y)⁻¹ * α y) x := by rfl

/-- At zero log-eigenvalue $\theta_0 = 0$ and unit left weight $l_0 = 1$, `doobOperator` reduces
to the underlying operator $L$. -/
theorem doobOperator_zero_one {X : Type*} (L : (X → ℝ) → (X → ℝ)) (α : X → ℝ) :
    doobOperator L 0 1 α = L α := by ext x; simp

/-- The adjoint Doob operator
$(L_{s_0}^D)^\dagger[\beta](x) = e^{-\theta_0} l_0(x)^{-1} K[y \mapsto l_0(y) \beta(y)](x)$
acting on observables $\beta$ via an adjoint operator $K$. -/
noncomputable def doobAdjoint {X : Type*} (K : (X → ℝ) → (X → ℝ)) (θ₀ : ℝ) (l₀ β : X → ℝ)
    (x : X) : ℝ :=
  Real.exp (-θ₀) * (l₀ x)⁻¹ * K (fun y ↦ l₀ y * β y) x

/-- Unapplied definitional equation for `doobAdjoint`. -/
theorem doobAdjoint_def {X : Type*} (K : (X → ℝ) → (X → ℝ)) (θ₀ : ℝ) (l₀ β : X → ℝ) :
    doobAdjoint K θ₀ l₀ β = fun x ↦ Real.exp (-θ₀) * (l₀ x)⁻¹ * K (fun y ↦ l₀ y * β y) x := by rfl

/-- Pointwise evaluation of `doobAdjoint`. -/
@[simp] theorem doobAdjoint_apply {X : Type*} (K : (X → ℝ) → (X → ℝ)) (θ₀ : ℝ) (l₀ β : X → ℝ)
    (x : X) :
    doobAdjoint K θ₀ l₀ β x = Real.exp (-θ₀) * (l₀ x)⁻¹ * K (fun y ↦ l₀ y * β y) x := by rfl

/-- Explicit deterministic pullback formula for `doobAdjoint` specialized to `tiltedKoopmanOp`:
$(L_{s_0}^D)^\dagger[\beta](x) = e^{-(\theta_0 + s_0 g(x))} l_0(x)^{-1} l_0(f(x)) \beta(f(x))$. -/
theorem doobAdjoint_tiltedKoopmanOp {X : Type*} (f : X → X) (g : X → ℝ) (s₀ θ₀ : ℝ)
    (l₀ β : X → ℝ) (x : X) :
    doobAdjoint (tiltedKoopmanOp f g s₀) θ₀ l₀ β x =
      Real.exp (-(θ₀ + s₀ * g x)) * (l₀ x)⁻¹ * l₀ (f x) * β (f x) := by
  rw [doobAdjoint_apply, tiltedKoopmanOp_apply]
  have hexp : Real.exp (-(θ₀ + s₀ * g x)) = Real.exp (-θ₀) * Real.exp (-s₀ * g x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Exact identity bridging `doobAdjoint K θ₀ l₀` to `MeasureTheory.doobTransform` applied to the
rescaled operator $u \mapsto e^{-\theta_0} K u$ with weight $l_0$. -/
theorem doobAdjoint_eq_doobTransform {X : Type*} (K : (X → ℝ) → (X → ℝ)) (θ₀ : ℝ) (l₀ : X → ℝ) :
    doobAdjoint K θ₀ l₀ = MeasureTheory.doobTransform (fun u y ↦ Real.exp (-θ₀) * K u y) l₀ := by
  ext β x
  rw [doobAdjoint_apply, MeasureTheory.doobTransform_apply]
  have hcomm : (fun y ↦ l₀ y * β y) = fun y ↦ β y * l₀ y := funext fun y ↦ mul_comm (l₀ y) (β y)
  rw [hcomm, div_eq_mul_inv]; ring

/-- Stationary density $\rho_{s_0}^D(x) = l_0(x)\, r_0(x)$ of the Doob operator formed as the
pointwise product of the left and right eigenfunctions. -/
def doobStationaryDensity {X : Type*} (l₀ r₀ : X → ℝ) (x : X) : ℝ := l₀ x * r₀ x

/-- Unapplied definitional equation for `doobStationaryDensity`. -/
theorem doobStationaryDensity_def {X : Type*} (l₀ r₀ : X → ℝ) :
    doobStationaryDensity l₀ r₀ = fun x ↦ l₀ x * r₀ x := by rfl

/-- Pointwise evaluation of `doobStationaryDensity`. -/
@[simp] theorem doobStationaryDensity_apply {X : Type*} (l₀ r₀ : X → ℝ) (x : X) :
    doobStationaryDensity l₀ r₀ x = l₀ x * r₀ x := by rfl

/-- Strict positivity of `doobStationaryDensity` from strict positivity of $l_0$ and $r_0$. -/
theorem doobStationaryDensity_pos {X : Type*} {l₀ r₀ : X → ℝ} {x : X}
    (hl₀ : 0 < l₀ x) (hr₀ : 0 < r₀ x) :
    0 < doobStationaryDensity l₀ r₀ x := mul_pos hl₀ hr₀

/-- Pointwise stationarity of `doobStationaryDensity`: if $l_0$ is everywhere nonvanishing and
$L[r_0](x) = e^{\theta_0} r_0(x)$, then $L_{s_0}^D[\rho_{s_0}^D](x) = \rho_{s_0}^D(x)$. -/
theorem doobOperator_stationary {X : Type*} {L : (X → ℝ) → (X → ℝ)} {θ₀ : ℝ} {l₀ r₀ : X → ℝ}
    {x : X} (hl₀ : ∀ y, l₀ y ≠ 0) (hr₀ : L r₀ x = Real.exp θ₀ * r₀ x) :
    doobOperator L θ₀ l₀ (doobStationaryDensity l₀ r₀) x = doobStationaryDensity l₀ r₀ x := by
  have hcancel : (fun y ↦ (l₀ y)⁻¹ * doobStationaryDensity l₀ r₀ y) = r₀ :=
    funext fun y ↦ by rw [doobStationaryDensity_apply, inv_mul_cancel_left₀ (hl₀ y)]
  rw [doobOperator_apply, doobStationaryDensity_apply, hcancel, hr₀]
  have hexp : Real.exp (-θ₀) * Real.exp θ₀ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-θ₀) * l₀ x * (Real.exp θ₀ * r₀ x)
      = (Real.exp (-θ₀) * Real.exp θ₀) * (l₀ x * r₀ x) := by ring
    _ = l₀ x * r₀ x := by rw [hexp, one_mul]

private lemma memLp_top_exp_neg_mul_local {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : MemLp g ∞ μ) (s : ℝ) :
    MemLp (fun y ↦ Real.exp (-s * g y)) ∞ μ := by
  have hmeas : AEStronglyMeasurable (fun y ↦ Real.exp (-s * g y)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hg.aestronglyMeasurable
  have hlt : eLpNormEssSup g μ < ∞ := by
    have h := hg.eLpNorm_lt_top; rwa [eLpNorm_exponent_top hg.aestronglyMeasurable] at h
  refine memLp_top_of_bound hmeas (Real.exp (|s| * (eLpNormEssSup g μ).toReal)) ?_
  filter_upwards [eNorm_ae_le_eLpNormEssSup g μ] with y hy
  have hgy : |g y| ≤ (eLpNormEssSup g μ).toReal := by
    rwa [← ENNReal.ofReal_le_iff_le_toReal hlt.ne, ← Real.eNorm_eq_ofReal_abs]
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr ?_
  calc -s * g y ≤ |-s * g y| := le_abs_self _
    _ = |s| * |g y| := by rw [abs_mul, abs_neg]
    _ ≤ |s| * (eLpNormEssSup g μ).toReal := mul_le_mul_of_nonneg_left hgy (abs_nonneg s)

/-- Almost-everywhere stationarity of `doobStationaryDensity` under `tiltedFPOp` on a finite
measure space when $l_0$ is a.e. nonvanishing and $L_{s_0}[r_0] = e^{\theta_0} r_0$ a.e. -/
theorem doobOperator_tiltedFPOp_ae_stationary {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g l₀ r₀ : X → ℝ}
    {s₀ θ₀ : ℝ} (hg : MemLp g ∞ μ) (hr₀_int : Integrable r₀ μ) (hl₀ : ∀ᵐ y ∂μ, l₀ y ≠ 0)
    (hr₀_eig : tiltedFPOp f μ g s₀ r₀ =ᵐ[μ] Real.exp θ₀ • r₀) :
    doobOperator (tiltedFPOp f μ g s₀) θ₀ l₀ (doobStationaryDensity l₀ r₀) =ᵐ[μ]
      doobStationaryDensity l₀ r₀ := by
  have hprod_int : Integrable (fun y ↦ Real.exp (-s₀ * g y) * r₀ y) μ :=
    memLp_one_iff_integrable.mp
      ((memLp_top_exp_neg_mul_local hg s₀).mul (memLp_one_iff_integrable.mpr hr₀_int))
  have hae_in : (fun y ↦ Real.exp (-s₀ * g y) * r₀ y) =ᵐ[μ]
      fun y ↦ Real.exp (-s₀ * g y) * ((l₀ y)⁻¹ * doobStationaryDensity l₀ r₀ y) := by
    filter_upwards [hl₀] with y hy
    rw [doobStationaryDensity_apply, inv_mul_cancel_left₀ hy]
  have hae_fp : tiltedFPOp f μ g s₀ r₀ =ᵐ[μ]
      tiltedFPOp f μ g s₀ (fun y ↦ (l₀ y)⁻¹ * doobStationaryDensity l₀ r₀ y) := by
    simpa only [tiltedFPOp_def] using
      (isTransferOperator_fpOp_of_qmp hqmp).ae_eq_of_ae_eq hprod_int hae_in
  filter_upwards [hae_fp.symm.trans hr₀_eig] with x hx
  simp only [Pi.smul_apply, smul_eq_mul] at hx
  rw [doobOperator_apply, doobStationaryDensity_apply, hx]
  have hexp : Real.exp (-θ₀) * Real.exp θ₀ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-θ₀) * l₀ x * (Real.exp θ₀ * r₀ x)
      = (Real.exp (-θ₀) * Real.exp θ₀) * (l₀ x * r₀ x) := by ring
    _ = l₀ x * r₀ x := by rw [hexp, one_mul]

/-- Duality pairing $\langle \beta, L_{s_0}^D[\alpha] \rangle =
\langle (L_{s_0}^D)^\dagger[\beta], \alpha \rangle$ between `doobOperator` and `doobAdjoint` from
duality of $(L, K)$ on the rescaled pair $u = \beta l_0$, $v = l_0^{-1} \alpha$. -/
theorem integral_mul_doobOperator {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L K : (X → ℝ) → (X → ℝ)} {θ₀ : ℝ} {l₀ α β : X → ℝ} (hl₀ : ∀ x, l₀ x ≠ 0)
    (hdual : ∫ x, (β x * l₀ x) * L (fun y ↦ (l₀ y)⁻¹ * α y) x ∂μ =
      ∫ x, K (fun y ↦ β y * l₀ y) x * ((l₀ x)⁻¹ * α x) ∂μ) :
    ∫ x, β x * doobOperator L θ₀ l₀ α x ∂μ = ∫ x, doobAdjoint K θ₀ l₀ β x * α x ∂μ := by
  have hlhs : (fun x ↦ β x * doobOperator L θ₀ l₀ α x) =
      fun x ↦ Real.exp (-θ₀) * ((β x * l₀ x) * L (fun y ↦ (l₀ y)⁻¹ * α y) x) :=
    funext fun x ↦ by rw [doobOperator_apply]; ring
  have hrhs : (fun x ↦ doobAdjoint K θ₀ l₀ β x * α x) =
      fun x ↦ Real.exp (-θ₀) * (K (fun y ↦ β y * l₀ y) x * ((l₀ x)⁻¹ * α x)) :=
    funext fun x ↦ by
      have hmul := MeasureTheory.doobTransform_mul_self
        (L := fun u y ↦ Real.exp (-θ₀) * K u y) β (hl₀ x)
      rw [← doobAdjoint_eq_doobTransform] at hmul
      calc doobAdjoint K θ₀ l₀ β x * α x
          = (doobAdjoint K θ₀ l₀ β x * l₀ x) * ((l₀ x)⁻¹ * α x) := by
              rw [mul_assoc, ← mul_assoc (l₀ x), mul_inv_cancel₀ (hl₀ x), one_mul]
        _ = Real.exp (-θ₀) * K (fun y ↦ β y * l₀ y) x * ((l₀ x)⁻¹ * α x) := by rw [hmul]
        _ = Real.exp (-θ₀) * (K (fun y ↦ β y * l₀ y) x * ((l₀ x)⁻¹ * α x)) := by ring
  rw [hlhs, hrhs, integral_const_mul, integral_const_mul, hdual]

/-! ### Section 2: Property 1 — Probability conservation and Markov operator characterization -/

/-- Unit preservation $(L_{s_0}^D)^\dagger[\mathbf{1}](x) = 1$ at any point where $l_0(x) \ne 0$
and $K[l_0](x) = e^{\theta_0} l_0(x)$. -/
theorem doobAdjoint_one {X : Type*} {K : (X → ℝ) → (X → ℝ)} {θ₀ : ℝ} {l₀ : X → ℝ} {x : X}
    (hl₀ : l₀ x ≠ 0) (hKl₀ : K l₀ x = Real.exp θ₀ * l₀ x) :
    doobAdjoint K θ₀ l₀ 1 x = 1 := by
  have h1 : (fun y ↦ l₀ y * (1 : X → ℝ) y) = l₀ := funext fun y ↦ mul_one (l₀ y)
  rw [doobAdjoint_apply, h1, hKl₀]
  have hexp : Real.exp (-θ₀) * Real.exp θ₀ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-θ₀) * (l₀ x)⁻¹ * (Real.exp θ₀ * l₀ x)
      = (Real.exp (-θ₀) * Real.exp θ₀) * ((l₀ x)⁻¹ * l₀ x) := by ring
    _ = 1 := by rw [hexp, inv_mul_cancel₀ hl₀, mul_one]

/-- Unlike `doobAdjoint`, the untilted adjoint `tiltedKoopmanOp` fails to preserve the unit
observable whenever $s \ne 0$ and $g(x) \ne 0$. -/
theorem tiltedKoopmanOp_one_ne_one {X : Type*} (f : X → X) {g : X → ℝ} {s : ℝ} {x : X}
    (hs : s ≠ 0) (hg : g x ≠ 0) :
    tiltedKoopmanOp f g s 1 x ≠ 1 := by
  rw [tiltedKoopmanOp_apply, Pi.one_apply, mul_one, ne_eq, Real.exp_eq_one_iff]
  exact mul_ne_zero (neg_ne_zero.mpr hs) hg

/-- Necessary and sufficient eigenfunction criterion for `doobAdjoint K θ₀ l₀` to be a Markov
operator on $s$, proved via `MeasureTheory.isMarkovOperatorOn_doobTransform_iff`. -/
theorem isMarkovOperatorOn_doobAdjoint_iff {X : Type*} {s : Set X} {K : (X → ℝ) → (X → ℝ)}
    {θ₀ : ℝ} {l₀ : X → ℝ}
    (hK_add : ∀ u v : X → ℝ, ∀ x ∈ s, K (u + v) x = K u x + K v x)
    (hK_smul : ∀ (c : ℝ) (u : X → ℝ), ∀ x ∈ s, K (c • u) x = c * K u x)
    (hK_mono : ∀ ⦃u v : X → ℝ⦄, (∀ y ∈ s, u y ≤ v y) → ∀ x ∈ s, K u x ≤ K v x)
    (hl₀_pos : ∀ x ∈ s, 0 < l₀ x) :
    MeasureTheory.IsMarkovOperatorOn s (doobAdjoint K θ₀ l₀) ↔
      ∀ x ∈ s, K l₀ x = Real.exp θ₀ * l₀ x := by
  rw [doobAdjoint_eq_doobTransform]
  have h_iff := MeasureTheory.isMarkovOperatorOn_doobTransform_iff
    (L := fun u y ↦ Real.exp (-θ₀) * K u y) (h := l₀) (s := s)
    (fun u v x hx ↦ by rw [hK_add u v x hx, mul_add])
    (fun c u x hx ↦ by rw [hK_smul c u x hx]; ring)
    (fun u v huv x hx ↦ mul_le_mul_of_nonneg_left (hK_mono huv x hx) (Real.exp_nonneg _))
    hl₀_pos
  rw [h_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hmul : Real.exp θ₀ * (Real.exp (-θ₀) * K l₀ x) = Real.exp θ₀ * l₀ x :=
      congrArg (Real.exp θ₀ * ·) (h x hx)
    have hexp : Real.exp θ₀ * Real.exp (-θ₀) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show Real.exp θ₀ * (Real.exp (-θ₀) * K l₀ x) = K l₀ x by
      rw [← mul_assoc, hexp, one_mul]]
  · rw [h x hx, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- When $K$ is additive, real-homogeneous, and monotone on $s$, and $l_0$ is a strictly positive
eigenfunction of $K$ on $s$ with eigenvalue $e^{\theta_0}$, `doobAdjoint K θ₀ l₀` is a Markov
operator on $s$. -/
theorem isMarkovOperatorOn_doobAdjoint {X : Type*} {s : Set X} {K : (X → ℝ) → (X → ℝ)}
    {θ₀ : ℝ} {l₀ : X → ℝ}
    (hK_add : ∀ u v : X → ℝ, ∀ x ∈ s, K (u + v) x = K u x + K v x)
    (hK_smul : ∀ (c : ℝ) (u : X → ℝ), ∀ x ∈ s, K (c • u) x = c * K u x)
    (hK_mono : ∀ ⦃u v : X → ℝ⦄, (∀ y ∈ s, u y ≤ v y) → ∀ x ∈ s, K u x ≤ K v x)
    (hl₀_pos : ∀ x ∈ s, 0 < l₀ x) (hKl₀ : ∀ x ∈ s, K l₀ x = Real.exp θ₀ * l₀ x) :
    MeasureTheory.IsMarkovOperatorOn s (doobAdjoint K θ₀ l₀) :=
  (isMarkovOperatorOn_doobAdjoint_iff hK_add hK_smul hK_mono hl₀_pos).mpr hKl₀

/-- Conservation of total probability mass $\int L_{s_0}^D[\alpha]\, d\mu = \int \alpha\, d\mu$
when $l_0$ is an everywhere nonvanishing eigenfunction satisfying $K[l_0] = e^{\theta_0} l_0$. -/
theorem integral_doobOperator_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L K : (X → ℝ) → (X → ℝ)} {θ₀ : ℝ} {l₀ α : X → ℝ}
    (hdual : ∫ x, l₀ x * L (fun y ↦ (l₀ y)⁻¹ * α y) x ∂μ =
      ∫ x, K l₀ x * ((l₀ x)⁻¹ * α x) ∂μ)
    (hl₀ : ∀ x, l₀ x ≠ 0) (hKl₀ : ∀ x, K l₀ x = Real.exp θ₀ * l₀ x) :
    ∫ x, doobOperator L θ₀ l₀ α x ∂μ = ∫ x, α x ∂μ := by
  calc ∫ x, doobOperator L θ₀ l₀ α x ∂μ
      = ∫ x, (1 : X → ℝ) x * doobOperator L θ₀ l₀ α x ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (one_mul _).symm)
    _ = ∫ x, doobAdjoint K θ₀ l₀ 1 x * α x ∂μ :=
        integral_mul_doobOperator hl₀ (by simpa only [Pi.one_apply, one_mul] using hdual)
    _ = ∫ x, α x ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [doobAdjoint_one (hl₀ x) (hKl₀ x), one_mul])

/-! ### Section 3: Property 2 — Tilted Doob operator, shifted SCGF, and shifted rate function -/

/-- The $s$-tilted Doob operator
$L_{s_0, s}^D[\alpha](x) = L_{s_0}^D[y \mapsto e^{-s g(y)} \alpha(y)](x)$. -/
noncomputable def tiltedDoobOperator {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (s₀ θ₀ : ℝ) (l₀ : X → ℝ) (s : ℝ) (α : X → ℝ) (x : X) : ℝ :=
  doobOperator (tiltedFPOp f μ g s₀) θ₀ l₀ (fun y ↦ Real.exp (-s * g y) * α y) x

/-- Unapplied definitional equation for `tiltedDoobOperator`. -/
theorem tiltedDoobOperator_def {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (s₀ θ₀ : ℝ) (l₀ : X → ℝ) (s : ℝ) (α : X → ℝ) :
    tiltedDoobOperator f μ g s₀ θ₀ l₀ s α =
      doobOperator (tiltedFPOp f μ g s₀) θ₀ l₀ (fun y ↦ Real.exp (-s * g y) * α y) := by rfl

/-- Pointwise evaluation of `tiltedDoobOperator`. -/
@[simp] theorem tiltedDoobOperator_apply {X : Type*} [MeasurableSpace X] (f : X → X)
    (μ : Measure X) (g : X → ℝ) (s₀ θ₀ : ℝ) (l₀ : X → ℝ) (s : ℝ) (α : X → ℝ) (x : X) :
    tiltedDoobOperator f μ g s₀ θ₀ l₀ s α x =
      doobOperator (tiltedFPOp f μ g s₀) θ₀ l₀ (fun y ↦ Real.exp (-s * g y) * α y) x := by rfl

/-- At zero secondary tilt $s = 0$, `tiltedDoobOperator` reduces to `doobOperator`. -/
theorem tiltedDoobOperator_zero {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (s₀ θ₀ : ℝ) (l₀ α : X → ℝ) :
    tiltedDoobOperator f μ g s₀ θ₀ l₀ 0 α =
      doobOperator (tiltedFPOp f μ g s₀) θ₀ l₀ α := by ext x; simp

/-- Shift identity
$L_{s_0, s}^D[\alpha](x) = e^{-\theta_0} l_0(x)\, L_{s_0 + s}[l_0^{-1} \alpha](x)$ absorbing the
secondary exponential tilt $e^{-s g}$ into `tiltedFPOp` at parameter $s_0 + s$. -/
theorem tiltedDoobOperator_eq_shift {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (s₀ θ₀ : ℝ) (l₀ : X → ℝ) (s : ℝ) (α : X → ℝ) (x : X) :
    tiltedDoobOperator f μ g s₀ θ₀ l₀ s α x =
      Real.exp (-θ₀) * l₀ x * tiltedFPOp f μ g (s₀ + s) (fun y ↦ (l₀ y)⁻¹ * α y) x := by
  have hfun : (fun y ↦ Real.exp (-s₀ * g y) * ((l₀ y)⁻¹ * (Real.exp (-s * g y) * α y))) =
      fun y ↦ Real.exp (-(s₀ + s) * g y) * ((l₀ y)⁻¹ * α y) := by
    ext y
    have hexp : -s₀ * g y + -s * g y = -(s₀ + s) * g y := by ring
    calc Real.exp (-s₀ * g y) * ((l₀ y)⁻¹ * (Real.exp (-s * g y) * α y))
        = (Real.exp (-s₀ * g y) * Real.exp (-s * g y)) * ((l₀ y)⁻¹ * α y) := by ring
      _ = Real.exp (-s₀ * g y + -s * g y) * ((l₀ y)⁻¹ * α y) := by rw [← Real.exp_add]
      _ = Real.exp (-(s₀ + s) * g y) * ((l₀ y)⁻¹ * α y) := by rw [hexp]
  rw [tiltedDoobOperator_apply, doobOperator_apply, tiltedFPOp_apply, tiltedFPOp_apply, hfun]

/-- Right-eigenfunction identity for `tiltedDoobOperator`: if $l_0$ is everywhere nonvanishing and
$L_{s_0 + s}[r_{s_0+s}](x) = e^{\theta(s_0 + s)} r_{s_0+s}(x)$, then $l_0 r_{s_0+s}$ is a right
eigenfunction of $L_{s_0, s}^D$ with eigenvalue $e^{\theta(s_0 + s) - \theta_0}$. -/
theorem tiltedDoobOperator_rightEigenfunction {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} {g l₀ r_s : X → ℝ} {θ : ℝ → ℝ} {s₀ θ₀ s : ℝ} {x : X}
    (hl₀ : ∀ y, l₀ y ≠ 0)
    (hr_eig : tiltedFPOp f μ g (s₀ + s) r_s x = Real.exp (θ (s₀ + s)) * r_s x) :
    tiltedDoobOperator f μ g s₀ θ₀ l₀ s (doobStationaryDensity l₀ r_s) x =
      Real.exp (θ (s₀ + s) - θ₀) * doobStationaryDensity l₀ r_s x := by
  have hcancel : (fun y ↦ (l₀ y)⁻¹ * doobStationaryDensity l₀ r_s y) = r_s :=
    funext fun y ↦ by rw [doobStationaryDensity_apply, inv_mul_cancel_left₀ (hl₀ y)]
  rw [tiltedDoobOperator_eq_shift, doobStationaryDensity_apply, hcancel, hr_eig]
  have hexp : Real.exp (-θ₀) * Real.exp (θ (s₀ + s)) = Real.exp (θ (s₀ + s) - θ₀) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-θ₀) * l₀ x * (Real.exp (θ (s₀ + s)) * r_s x)
      = (Real.exp (-θ₀) * Real.exp (θ (s₀ + s))) * (l₀ x * r_s x) := by ring
    _ = Real.exp (θ (s₀ + s) - θ₀) * (l₀ x * r_s x) := by rw [hexp]

/-- Almost-everywhere right-eigenfunction identity for `tiltedDoobOperator` on a finite measure
space: when $l_0$ is a.e. nonvanishing and $L_{s_0 + s}[r_s] = e^{\theta(s_0 + s)} r_s$ a.e.,
`doobStationaryDensity l₀ r_s` is an a.e. right eigenfunction of `tiltedDoobOperator` with
eigenvalue $e^{\theta(s_0 + s) - \theta_0}$. -/
theorem tiltedDoobOperator_ae_rightEigenfunction {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ)
    {g l₀ r_s : X → ℝ} {θ : ℝ → ℝ} {s₀ θ₀ s : ℝ} (hg : MemLp g ∞ μ) (hr_int : Integrable r_s μ)
    (hl₀ : ∀ᵐ y ∂μ, l₀ y ≠ 0)
    (hr_eig : tiltedFPOp f μ g (s₀ + s) r_s =ᵐ[μ] Real.exp (θ (s₀ + s)) • r_s) :
    tiltedDoobOperator f μ g s₀ θ₀ l₀ s (doobStationaryDensity l₀ r_s) =ᵐ[μ]
      Real.exp (θ (s₀ + s) - θ₀) • doobStationaryDensity l₀ r_s := by
  have hae_in : r_s =ᵐ[μ] fun y ↦ (l₀ y)⁻¹ * doobStationaryDensity l₀ r_s y :=
    hl₀.mono fun y hy ↦ by dsimp only; rw [doobStationaryDensity_apply, inv_mul_cancel_left₀ hy]
  have hae_fp : tiltedFPOp f μ g (s₀ + s) r_s =ᵐ[μ]
      tiltedFPOp f μ g (s₀ + s) (fun y ↦ (l₀ y)⁻¹ * doobStationaryDensity l₀ r_s y) :=
    tiltedFPOp_ae_eq_of_ae_eq hqmp hg hr_int hae_in (s₀ + s)
  filter_upwards [hae_fp.symm.trans hr_eig] with x hx
  simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
  rw [tiltedDoobOperator_eq_shift, hx, doobStationaryDensity_apply]
  have hexp : Real.exp (-θ₀) * Real.exp (θ (s₀ + s)) = Real.exp (θ (s₀ + s) - θ₀) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-θ₀) * l₀ x * (Real.exp (θ (s₀ + s)) * r_s x)
      = (Real.exp (-θ₀) * Real.exp (θ (s₀ + s))) * (l₀ x * r_s x) := by ring
    _ = Real.exp (θ (s₀ + s) - θ₀) * (l₀ x * r_s x) := by rw [hexp]

/-- The Doob-transformed scaled cumulant-generating function
$\theta^D(s) = \theta(s_0 + s) - \theta(s_0)$, translating the origin of $\theta$ to
$(s_0, \theta(s_0))$. -/
def doobScgf (θ : ℝ → ℝ) (s₀ s : ℝ) : ℝ := θ (s₀ + s) - θ s₀

/-- Unapplied definitional equation for `doobScgf`. -/
theorem doobScgf_def (θ : ℝ → ℝ) (s₀ : ℝ) : doobScgf θ s₀ = fun s ↦ θ (s₀ + s) - θ s₀ := by rfl

/-- Pointwise evaluation of `doobScgf`. -/
@[simp] theorem doobScgf_apply (θ : ℝ → ℝ) (s₀ s : ℝ) :
    doobScgf θ s₀ s = θ (s₀ + s) - θ s₀ := by rfl

/-- Normalization $\theta^D(0) = 0$ of the Doob SCGF. -/
theorem doobScgf_zero (θ : ℝ → ℝ) (s₀ : ℝ) : doobScgf θ s₀ 0 = 0 := by simp

/-- Specialization of `tiltedDoobOperator_rightEigenfunction` at $\theta_0 = \theta(s_0)$,
identifying the log-eigenvalue with `doobScgf θ s₀ s`. -/
theorem tiltedDoobOperator_rightEigenfunction_doobScgf {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ : Measure X} {g l₀ r_s : X → ℝ} {θ : ℝ → ℝ} {s₀ s : ℝ} {x : X}
    (hl₀ : ∀ y, l₀ y ≠ 0)
    (hr_eig : tiltedFPOp f μ g (s₀ + s) r_s x = Real.exp (θ (s₀ + s)) * r_s x) :
    tiltedDoobOperator f μ g s₀ (θ s₀) l₀ s (doobStationaryDensity l₀ r_s) x =
      Real.exp (doobScgf θ s₀ s) * doobStationaryDensity l₀ r_s x :=
  tiltedDoobOperator_rightEigenfunction hl₀ hr_eig

/-- Translation equivalence for first derivatives of `doobScgf`:
$(\theta^D)'(s) = d \iff \theta'(s_0 + s) = d$. -/
theorem hasDerivAt_doobScgf {θ : ℝ → ℝ} {s₀ s d : ℝ} :
    HasDerivAt (doobScgf θ s₀) d s ↔ HasDerivAt θ d (s₀ + s) := by
  rw [doobScgf_def]
  constructor
  · intro h
    have hshift : HasDerivAt (fun u : ℝ ↦ u - s₀) 1 (s₀ + s) := by
      simpa using (hasDerivAt_id (s₀ + s)).sub_const s₀
    have hpt : HasDerivAt (fun t ↦ θ (s₀ + t) - θ s₀) d ((s₀ + s) - s₀) := by simpa using h
    have hcomp := ((hpt.comp (s₀ + s) hshift).add_const (θ s₀))
    have hfun : (((fun t ↦ θ (s₀ + t) - θ s₀) ∘ fun u : ℝ ↦ u - s₀) + fun _ ↦ θ s₀) = θ := by
      ext u; simp [Function.comp_apply]
    simpa [hfun] using hcomp
  · intro h
    have hshift : HasDerivAt (fun t : ℝ ↦ s₀ + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add s₀
    have hcomp : HasDerivAt (θ ∘ fun t : ℝ ↦ s₀ + t) d s := by simpa using h.comp s hshift
    exact hcomp.sub_const (θ s₀)

/-- Cumulant-shift identity at $s = 0$: the derivative of `doobScgf θ s₀` at $0$ equals the
derivative of $\theta$ at $s_0$. -/
theorem hasDerivAt_doobScgf_zero {θ : ℝ → ℝ} {s₀ d : ℝ} :
    HasDerivAt (doobScgf θ s₀) d 0 ↔ HasDerivAt θ d s₀ := by
  simpa using hasDerivAt_doobScgf (θ := θ) (s₀ := s₀) (s := 0) (d := d)

/-- Convexity of `doobScgf θ s₀` inherited from convexity of $\theta$. -/
theorem convexOn_doobScgf {θ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ θ) (s₀ : ℝ) :
    ConvexOn ℝ Set.univ (doobScgf θ s₀) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, doobScgf_apply]
  have hcomb : s₀ + (a * x + b * y) = a • (s₀ + x) + b • (s₀ + y) := by
    simp only [smul_eq_mul]; linear_combination s₀ * hab.symm
  have hle := hconv.2 trivial trivial ha hb hab (x := s₀ + x) (y := s₀ + y)
  rw [← hcomb] at hle
  simp only [smul_eq_mul] at hle
  linear_combination hle + θ s₀ * hab

private lemma ereal_add_sub_cancel_coe (M : EReal) (c : ℝ) :
    (M + ((-c : ℝ) : EReal)) + (c : EReal) = M := by
  induction M using EReal.rec with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

/-- Shifted Legendre rate function of the Doob SCGF:
$I^D(a) = I(a) + \theta(s_0) + s_0 a$ in `EReal`. -/
theorem rateFunction_doobScgf (θ : ℝ → ℝ) (s₀ a : ℝ) :
    rateFunction (doobScgf θ s₀) a = rateFunction θ a + ((θ s₀ + s₀ * a : ℝ) : EReal) := by
  let c : ℝ := θ s₀ + s₀ * a
  rw [rateFunction_eq_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun s ↦ ?_
    have hrew : (-s * a - doobScgf θ s₀ s : ℝ) = (-(s₀ + s) * a - θ (s₀ + s)) + c := by
      simp only [doobScgf_apply, c]; ring
    rw [hrew, EReal.coe_add]
    refine add_le_add ?_ le_rfl
    rw [rateFunction_eq_iSup]
    exact le_iSup (fun t : ℝ ↦ ((-t * a - θ t : ℝ) : EReal)) (s₀ + s)
  · let M : EReal := ⨆ s : ℝ, ((-s * a - doobScgf θ s₀ s : ℝ) : EReal)
    have hle : rateFunction θ a ≤ M + ((-c : ℝ) : EReal) := by
      rw [rateFunction_eq_iSup]
      refine iSup_le fun t ↦ ?_
      have hrew : (-t * a - θ t : ℝ) = (-(t - s₀) * a - doobScgf θ s₀ (t - s₀)) + -c := by
        simp only [doobScgf_apply, add_sub_cancel, c]; ring
      rw [hrew, EReal.coe_add]
      exact add_le_add
        (le_iSup (fun s : ℝ ↦ ((-s * a - doobScgf θ s₀ s : ℝ) : EReal)) (t - s₀)) le_rfl
    calc rateFunction θ a + (c : EReal)
        ≤ (M + ((-c : ℝ) : EReal)) + (c : EReal) := add_le_add hle le_rfl
      _ = M := ereal_add_sub_cancel_coe M c

/-- Nonnegativity $I^D(a) \ge 0$ of the Doob rate function for all $a \in \mathbb{R}$. -/
theorem rateFunction_doobScgf_nonneg (θ : ℝ → ℝ) (s₀ a : ℝ) :
    0 ≤ rateFunction (doobScgf θ s₀) a :=
  rateFunction_nonneg_of_map_zero (doobScgf_zero θ s₀) a

/-- Making rare events typical: if $\theta$ is convex and $-\theta'(s_0) = a_0$, then the Doob
rate function vanishes at the biased mean $a_0$ ($I^D(a_0) = 0$). -/
theorem rateFunction_doobScgf_eq_zero_of_hasDerivAt {θ : ℝ → ℝ} {s₀ a₀ : ℝ}
    (hconv : ConvexOn ℝ Set.univ θ) (hderiv : HasDerivAt θ (-a₀) s₀) :
    rateFunction (doobScgf θ s₀) a₀ = 0 := by
  rw [rateFunction_doobScgf, rateFunction_eq_of_hasDerivAt hconv hderiv, ← EReal.coe_add]
  have hzero : (-s₀ * a₀ - θ s₀) + (θ s₀ + s₀ * a₀) = 0 := by ring
  rw [hzero, EReal.coe_zero]

/-- Exact spectral finite-difference identity relating the SCGF increment $\theta(s) - \theta(s_0)$
to the exponentially tilted expectation against `doobStationaryDensity l₀ (r s)`. -/
theorem exp_sub_scgf_mul_integral_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L : ℝ → (X → ℝ) → (X → ℝ)} {K₀ : (X → ℝ) → (X → ℝ)} {g l₀ : X → ℝ}
    {r : ℝ → X → ℝ} {θ : ℝ → ℝ} {s₀ s : ℝ}
    (hdual : ∫ x, l₀ x * L s (r s) x ∂μ = ∫ x, (Real.exp (-s * g x) * K₀ l₀ x) * r s x ∂μ)
    (hr_eig : L s (r s) =ᵐ[μ] Real.exp (θ s) • r s)
    (hl₀_eig : ∀ x, Real.exp (-s₀ * g x) * K₀ l₀ x = Real.exp (θ s₀) * l₀ x) :
    Real.exp (θ s - θ s₀) * ∫ x, doobStationaryDensity l₀ (r s) x ∂μ =
      ∫ x, Real.exp (-(s - s₀) * g x) * doobStationaryDensity l₀ (r s) x ∂μ := by
  let ρD := doobStationaryDensity l₀ (r s)
  have hlhs : ∫ x, l₀ x * L s (r s) x ∂μ = Real.exp (θ s) * ∫ x, ρD x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hr_eig.mono fun x hx ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    dsimp only [ρD]; rw [hx, doobStationaryDensity_apply]; ring
  have hrhs : ∫ x, (Real.exp (-s * g x) * K₀ l₀ x) * r s x ∂μ =
      Real.exp (θ s₀) * ∫ x, Real.exp (-(s - s₀) * g x) * ρD x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hexp : Real.exp (-s * g x) = Real.exp (-(s - s₀) * g x) * Real.exp (-s₀ * g x) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [ρD]
    calc (Real.exp (-s * g x) * K₀ l₀ x) * r s x
        = Real.exp (-(s - s₀) * g x) * (Real.exp (-s₀ * g x) * K₀ l₀ x) * r s x := by
            rw [hexp]; ring
      _ = Real.exp (θ s₀) * (Real.exp (-(s - s₀) * g x) * doobStationaryDensity l₀ (r s) x) := by
            rw [hl₀_eig x, doobStationaryDensity_apply]; ring
  have hmul := congrArg (Real.exp (-θ s₀) * ·) (hlhs.symm.trans (hdual.trans hrhs))
  have hexp_diff : Real.exp (-θ s₀) * Real.exp (θ s) = Real.exp (θ s - θ s₀) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_cancel : Real.exp (-θ s₀) * Real.exp (θ s₀) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (θ s - θ s₀) * ∫ x, ρD x ∂μ
      = Real.exp (-θ s₀) * (Real.exp (θ s) * ∫ x, ρD x ∂μ) := by rw [← mul_assoc, hexp_diff]
    _ = Real.exp (-θ s₀) * (Real.exp (θ s₀) * ∫ x, Real.exp (-(s - s₀) * g x) * ρD x ∂μ) := hmul
    _ = ∫ x, Real.exp (-(s - s₀) * g x) * ρD x ∂μ := by rw [← mul_assoc, hexp_cancel, one_mul]

/-- Hellmann–Feynman stationary expectation theorem for the SCGF: under spectral duality, right and
left eigenfunction equations, local $L^1$ boundedness and normalization of
`doobStationaryDensity l₀ (r s)`, and continuity of the tilted observable pairing at $s_0$, the
biased cumulant slope satisfies $-\theta'(s_0) = \int g\, \rho_{s_0}^D\, d\mu$. -/
theorem hasDerivAt_scgf_neg_integral_doobStationaryDensity {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {L : ℝ → (X → ℝ) → (X → ℝ)} {K₀ : (X → ℝ) → (X → ℝ)} {g l₀ : X → ℝ}
    {r : ℝ → X → ℝ} {θ : ℝ → ℝ} {s₀ C : ℝ} (hg : MemLp g ∞ μ)
    (hdual : ∀ᶠ s in 𝓝 s₀,
      ∫ x, l₀ x * L s (r s) x ∂μ = ∫ x, (Real.exp (-s * g x) * K₀ l₀ x) * r s x ∂μ)
    (hr_eig : ∀ᶠ s in 𝓝 s₀, L s (r s) =ᵐ[μ] Real.exp (θ s) • r s)
    (hl₀_eig : ∀ x, Real.exp (-s₀ * g x) * K₀ l₀ x = Real.exp (θ s₀) * l₀ x)
    (hbdd : ∀ᶠ s in 𝓝 s₀,
      Integrable (doobStationaryDensity l₀ (r s)) μ ∧
        ∫ x, |doobStationaryDensity l₀ (r s) x| ∂μ ≤ C)
    (hF : Tendsto (fun s ↦ ∫ x, doobStationaryDensity l₀ (r s) x ∂μ) (𝓝 s₀) (𝓝 1))
    (hg_tend : Tendsto (fun s ↦ ∫ x, g x * doobStationaryDensity l₀ (r s) x ∂μ) (𝓝 s₀)
      (𝓝 (∫ x, g x * doobStationaryDensity l₀ (r s₀) x ∂μ))) :
    HasDerivAt θ (-∫ x, g x * doobStationaryDensity l₀ (r s₀) x ∂μ) s₀ := by
  let M : ℝ := (eLpNormEssSup g μ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hlt : eLpNormEssSup g μ < ∞ := by
    have h := hg.eLpNorm_lt_top; rwa [eLpNorm_exponent_top hg.aestronglyMeasurable] at h
  have hg_ae : ∀ᵐ x ∂μ, |g x| ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup g μ] with x hx
    rwa [← ENNReal.ofReal_le_iff_le_toReal hlt.ne, ← Real.eNorm_eq_ofReal_abs]
  let ρD : ℝ → X → ℝ := fun s ↦ doobStationaryDensity l₀ (r s)
  let F : ℝ → ℝ := fun s ↦ ∫ x, ρD s x ∂μ
  let I : ℝ → ℝ := fun s ↦ ∫ x, g x * ρD s x ∂μ
  let R : ℝ → ℝ := fun s ↦ ∫ x, (Real.exp (-(s - s₀) * g x) - 1 - (-(s - s₀) * g x)) * ρD s x ∂μ
  have hsmall : ∀ᶠ s in 𝓝 s₀, |s - s₀| * M ≤ 1 :=
    (((continuous_id.sub continuous_const).abs.mul continuous_const).continuousAt
      (x := s₀)).eventually (ge_mem_nhds (by simp : |s₀ - s₀| * M < 1))
  have hev : ∀ᶠ s in 𝓝 s₀, (Real.exp (θ s - θ s₀) - 1) * F s = R s - (s - s₀) * I s ∧
      ‖R s‖ ≤ (s - s₀) ^ 2 * M ^ 2 * C ∧ F s ≠ 0 := by
    filter_upwards [hdual, hr_eig, hbdd, hsmall, hF.eventually_ne one_ne_zero] with
      s hdual_s hr_s ⟨hρ_int, hρ_C⟩ hsm hFs
    have hspec := exp_sub_scgf_mul_integral_eq hdual_s hr_s hl₀_eig
    have h1 : Integrable (fun x ↦ Real.exp (-(s - s₀) * g x) * ρD s x) μ :=
      memLp_one_iff_integrable.mp
        ((memLp_top_exp_neg_mul_local hg (s - s₀)).mul (memLp_one_iff_integrable.mpr hρ_int))
    have h3 : Integrable (fun x ↦ g x * ρD s x) μ :=
      memLp_one_iff_integrable.mp (hg.mul (memLp_one_iff_integrable.mpr hρ_int))
    have hlin : Integrable (fun x ↦ (-(s - s₀) * g x) * ρD s x) μ := by
      simpa only [mul_assoc] using h3.const_mul (-(s - s₀))
    have heq_sub : (fun x ↦ (Real.exp (-(s - s₀) * g x) - 1) * ρD s x) =
        fun x ↦ Real.exp (-(s - s₀) * g x) * ρD s x - ρD s x := funext fun _ ↦ by ring
    have hsub1 : Integrable (fun x ↦ (Real.exp (-(s - s₀) * g x) - 1) * ρD s x) μ := by
      rw [heq_sub]; exact h1.sub hρ_int
    have hid : (Real.exp (θ s - θ s₀) - 1) * F s = R s - (s - s₀) * I s := by
      have hl : (Real.exp (θ s - θ s₀) - 1) * F s =
          ∫ x, (Real.exp (-(s - s₀) * g x) - 1) * ρD s x ∂μ := by
        rw [sub_mul, one_mul, hspec, heq_sub, integral_sub h1 hρ_int]
      have hR_eq : R s = ∫ x, ((Real.exp (-(s - s₀) * g x) - 1) * ρD s x -
          (-(s - s₀) * g x) * ρD s x) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
      have hlin_int : ∫ x, (-(s - s₀) * g x) * ρD s x ∂μ = -(s - s₀) * I s := by
        rw [show (fun x ↦ (-(s - s₀) * g x) * ρD s x) = fun x ↦ -(s - s₀) * (g x * ρD s x) from
          funext fun _ ↦ by ring, integral_const_mul]
      rw [hl, hR_eq, integral_sub hsub1 hlin, hlin_int]; ring
    have hRbnd : ‖R s‖ ≤ (s - s₀) ^ 2 * M ^ 2 * C := by
      have hae_bnd : ∀ᵐ x ∂μ,
          ‖(Real.exp (-(s - s₀) * g x) - 1 - (-(s - s₀) * g x)) * ρD s x‖ ≤
            ((s - s₀) ^ 2 * M ^ 2) * |ρD s x| := by
        filter_upwards [hg_ae] with x hgx
        have hu : |-(s - s₀) * g x| ≤ 1 := by
          rw [abs_mul, abs_neg]; exact (mul_le_mul_of_nonneg_left hgx (abs_nonneg _)).trans hsm
        have hsq : (-(s - s₀) * g x) ^ 2 ≤ (s - s₀) ^ 2 * M ^ 2 := by
          have hsq_g : (g x) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nn])
          calc (-(s - s₀) * g x) ^ 2 = (s - s₀) ^ 2 * (g x) ^ 2 := by ring
            _ ≤ (s - s₀) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hsq_g (sq_nonneg _)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((Real.abs_exp_sub_one_sub_id_le hu).trans hsq)
          (abs_nonneg _)
      calc ‖R s‖ ≤ ∫ x, ((s - s₀) ^ 2 * M ^ 2) * |ρD s x| ∂μ :=
            norm_integral_le_of_norm_le (hρ_int.abs.const_mul _) hae_bnd
        _ = (s - s₀) ^ 2 * M ^ 2 * ∫ x, |ρD s x| ∂μ := integral_const_mul _ _
        _ ≤ (s - s₀) ^ 2 * M ^ 2 * C := mul_le_mul_of_nonneg_left hρ_C (by positivity)
    exact ⟨hid, hRbnd, hFs⟩
  have hR_div : Tendsto (fun s ↦ R s / (s - s₀)) (𝓝[≠] s₀) (𝓝 0) := by
    have hupper : Tendsto (fun s : ℝ ↦ |s - s₀| * (M ^ 2 * C)) (𝓝[≠] s₀) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ |s - s₀| * (M ^ 2 * C)) s₀ :=
        ((continuous_id.sub continuous_const).abs.mul continuous_const).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs_ne
    have hpos : 0 < |s - s₀| := abs_pos.mpr (sub_ne_zero.mpr hs_ne)
    rw [norm_div, Real.norm_eq_abs]
    calc ‖R s‖ / |s - s₀| ≤ ((s - s₀) ^ 2 * M ^ 2 * C) / |s - s₀| :=
          div_le_div_of_nonneg_right hs.2.1 hpos.le
      _ = (|s - s₀| * |s - s₀| * (M ^ 2 * C)) / |s - s₀| := by rw [← sq_abs]; ring
      _ = |s - s₀| * (M ^ 2 * C) := by field_simp [hpos.ne']
  have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (θ s - θ s₀)) (-I s₀) s₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hdiv : Tendsto (fun s ↦ (R s / (s - s₀) - I s) / F s) (𝓝[≠] s₀) (𝓝 ((0 - I s₀) / 1)) :=
      (hR_div.sub (hg_tend.mono_left nhdsWithin_le_nhds)).div
        (hF.mono_left nhdsWithin_le_nhds) one_ne_zero
    rw [show (0 - I s₀) / 1 = -I s₀ by ring] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs_ne
    have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    rw [slope_def_field]; simp only [sub_self, Real.exp_zero]
    have hid := hs.1; have hFs := hs.2.2; field_simp [hsub_ne, hFs]; linarith
  have hlog_deriv : HasDerivAt (fun s ↦ θ s - θ s₀) (-I s₀) s₀ := by
    have h := hexp_deriv.log (by simp : Real.exp (θ s₀ - θ s₀) ≠ 0)
    have hfn : (fun s ↦ Real.log (Real.exp (θ s - θ s₀))) = fun s ↦ θ s - θ s₀ :=
      funext fun s ↦ Real.log_exp (θ s - θ s₀)
    have hd : -I s₀ / Real.exp (θ s₀ - θ s₀) = -I s₀ := by simp
    rwa [hfn, hd] at h
  have hadd := hlog_deriv.add_const (θ s₀)
  rwa [show (fun s ↦ (θ s - θ s₀) + θ s₀) = θ from funext fun s ↦ sub_add_cancel (θ s) (θ s₀)]
    at hadd

/-- Stationary trajectory expectation under `doobEffectiveMap`: when `ρ` and
`doobStationaryDensity l₀ r₀` are interval probability densities and `f` preserves
`densityMeasure a b ρ`, the Doob effective map preserves the Doob stationary measure and its
finite-horizon `timeAvgObservable` expectation ($N \ne 0$) equals
$\int_{a_D}^{b_D} g(y)\, \rho^D(y)\, dy$. -/
theorem doobEffectiveMap_stationary_timeAvg {f g l₀ r₀ ρ : ℝ → ℝ} {a b aD bD : ℝ} {N : ℕ}
    (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD (doobStationaryDensity l₀ r₀))
    (hf : MeasurePreserving f (densityMeasure a b ρ) (densityMeasure a b ρ))
    (hg : Integrable g (densityMeasure aD bD (doobStationaryDensity l₀ r₀))) (hN : N ≠ 0) :
    MeasurePreserving (doobEffectiveMap f a b aD bD ρ (doobStationaryDensity l₀ r₀))
        (densityMeasure aD bD (doobStationaryDensity l₀ r₀))
        (densityMeasure aD bD (doobStationaryDensity l₀ r₀)) ∧
      ∫ y, timeAvgObservable (doobEffectiveMap f a b aD bD ρ (doobStationaryDensity l₀ r₀)) g N y
          ∂densityMeasure aD bD (doobStationaryDensity l₀ r₀) =
        ∫ y in aD..bD, g y * doobStationaryDensity l₀ r₀ y := by
  let ρD := doobStationaryDensity l₀ r₀
  have hfD_mp := measurePreserving_doobEffectiveMap hρ hρD hf
  refine ⟨hfD_mp, ?_⟩
  rw [integral_timeAvgObservable_eq hfD_mp hg hN, densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      hρD.integrableOn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le hρD.le, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hnn_Ioo : ∀ᵐ y ∂volume.restrict (Set.Ioo aD bD), 0 ≤ ρD y :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hy ↦ (hρD.pos hy).le
  have hnn_Icc : ∀ᵐ y ∂volume.restrict (Set.Icc aD bD), 0 ≤ ρD y := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hnn_Ioo
  refine integral_congr_ae (hnn_Icc.mono fun y hy ↦ ?_)
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hy, mul_comm]

/-- Pointwise ergodic convergence of long trajectories under `doobEffectiveMap` (SM §S1.4
line 994): when `f` is ergodic with respect to `densityMeasure a b ρ` and `f` maps `[a, b]` into
`[a, b]`, almost every trajectory of `doobEffectiveMap` under `densityMeasure aD bD ρD` has
time-averaged observable converging to $\int_{a_D}^{b_D} g(y)\,\rho^D(y)\,dy$. -/
theorem ae_tendsto_timeAvgObservable_doobEffectiveMap {f g l₀ r₀ ρ : ℝ → ℝ} {a b aD bD : ℝ}
    (hρ : IsIntervalProbDensity a b ρ)
    (hρD : IsIntervalProbDensity aD bD (doobStationaryDensity l₀ r₀))
    (hf_maps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hf_erg : Ergodic f (densityMeasure a b ρ))
    (hg : Integrable g (densityMeasure aD bD (doobStationaryDensity l₀ r₀))) :
    ∀ᵐ y₀ ∂densityMeasure aD bD (doobStationaryDensity l₀ r₀),
      Tendsto (fun N : ℕ ↦
        timeAvgObservable (doobEffectiveMap f a b aD bD ρ (doobStationaryDensity l₀ r₀)) g N y₀)
        atTop (𝓝 (∫ y in aD..bD, g y * doobStationaryDensity l₀ r₀ y)) := by
  let ρD := doobStationaryDensity l₀ r₀
  have := hρD.isProbabilityMeasure
  have hfD_erg : Ergodic (doobEffectiveMap f a b aD bD ρ ρD) (densityMeasure aD bD ρD) :=
    (ergodic_doobEffectiveMap_iff hρ hρD hf_maps hf_erg.measurable).mpr hf_erg
  have hint : ∫ y, g y ∂densityMeasure aD bD ρD = ∫ y in aD..bD, g y * ρD y := by
    have h1 := (doobEffectiveMap_stationary_timeAvg hρ hρD hf_erg.toMeasurePreserving hg
      one_ne_zero).2
    rwa [integral_timeAvgObservable_eq
      (measurePreserving_doobEffectiveMap hρ hρD hf_erg.toMeasurePreserving) hg one_ne_zero] at h1
  have h := hfD_erg.ae_tendsto_birkhoffAverage_integral hg
  simp only [timeAvgObservable_apply]
  rwa [hint] at h

/-! ### Section 4: Coboundary rigidity and non-vacuous finite-state Markov witness -/

/-- Deterministic coboundary rigidity: if $l_0 > 0$ satisfies the pointwise deterministic left
eigenfunction equation $e^{-s_0 g(x)} l_0(f(x)) = e^{\theta_0} l_0(x)$ everywhere, then $-s_0 g$
is cohomologous to the constant $\theta_0$ via the transfer coboundary
$\ln l_0 - \ln (l_0 \circ f)$, and `doobAdjoint (tiltedKoopmanOp f g s₀) θ₀ l₀` collapses
identically to the original Koopman operator `koopmanOp f`. -/
theorem deterministic_leftEigenfunction_coboundary {X : Type*} {f : X → X} {g l₀ : X → ℝ}
    {s₀ θ₀ : ℝ} (hl₀ : ∀ x, 0 < l₀ x)
    (heig : ∀ x, tiltedKoopmanOp f g s₀ l₀ x = Real.exp θ₀ * l₀ x) :
    (∀ x, -s₀ * g x = θ₀ + Real.log (l₀ x) - Real.log (l₀ (f x))) ∧
      ∀ (β : X → ℝ) (x : X),
        doobAdjoint (tiltedKoopmanOp f g s₀) θ₀ l₀ β x = koopmanOp f β x := by
  refine ⟨fun x ↦ ?_, fun β x ↦ ?_⟩
  · have hx := heig x
    rw [tiltedKoopmanOp_apply] at hx
    have hlog := congrArg Real.log hx
    rw [Real.log_mul (Real.exp_ne_zero _) (hl₀ (f x)).ne',
      Real.log_mul (Real.exp_ne_zero _) (hl₀ x).ne', Real.log_exp, Real.log_exp] at hlog
    linarith
  · have hx := heig x
    rw [tiltedKoopmanOp_apply] at hx
    rw [doobAdjoint_apply, tiltedKoopmanOp_apply, koopmanOp_apply]
    have hmul : Real.exp (-s₀ * g x) * (l₀ (f x) * β (f x)) =
        (Real.exp (-s₀ * g x) * l₀ (f x)) * β (f x) := by ring
    have hexp : Real.exp (-θ₀) * Real.exp θ₀ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hmul, hx]
    calc Real.exp (-θ₀) * (l₀ x)⁻¹ * (Real.exp θ₀ * l₀ x * β (f x))
        = (Real.exp (-θ₀) * Real.exp θ₀) * ((l₀ x)⁻¹ * l₀ x) * β (f x) := by ring
      _ = β (f x) := by rw [hexp, inv_mul_cancel₀ (hl₀ x).ne', one_mul, one_mul]

/-- Periodic-orbit obstruction from coboundary rigidity: along any periodic point
$(f^{[n]})(x) = x$, a positive pointwise deterministic left eigenfunction forces
$-s_0 \sum_{k < n} g(f^k(x)) = n \theta_0$. -/
theorem deterministic_leftEigenfunction_periodic_sum {X : Type*} {f : X → X} {g l₀ : X → ℝ}
    {s₀ θ₀ : ℝ} (hl₀ : ∀ x, 0 < l₀ x)
    (heig : ∀ x, tiltedKoopmanOp f g s₀ l₀ x = Real.exp θ₀ * l₀ x)
    {n : ℕ} {x : X} (hper : (f^[n]) x = x) :
    -s₀ * ∑ k ∈ Finset.range n, g ((f^[k]) x) = (n : ℝ) * θ₀ := by
  have hcob := (deterministic_leftEigenfunction_coboundary hl₀ heig).1
  have htel : ∀ m : ℕ, -s₀ * ∑ k ∈ Finset.range m, g ((f^[k]) x) =
      (m : ℝ) * θ₀ + Real.log (l₀ x) - Real.log (l₀ ((f^[m]) x)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, hcob ((f^[m]) x), Function.iterate_succ_apply']
      push_cast; ring
  have hn := htel n
  rw [hper] at hn
  linarith

/-- Non-existence of a positive pointwise deterministic left eigenfunction at $s_0 \ne 0$ whenever
two fixed points of $f$ carry distinct values of the observable $g$. -/
theorem not_exists_pos_leftEigenfunction_of_fixedPts_ne {X : Type*} {f : X → X} {g : X → ℝ}
    {s₀ : ℝ} {x₁ x₂ : X} (hs₀ : s₀ ≠ 0) (hx₁ : f x₁ = x₁) (hx₂ : f x₂ = x₂)
    (hne : g x₁ ≠ g x₂) :
    ¬ ∃ (θ₀ : ℝ) (l₀ : X → ℝ),
        (∀ x, 0 < l₀ x) ∧ ∀ x, tiltedKoopmanOp f g s₀ l₀ x = Real.exp θ₀ * l₀ x := by
  rintro ⟨θ₀, l₀, hl₀, heig⟩
  have h1 := deterministic_leftEigenfunction_periodic_sum hl₀ heig (n := 1) (x := x₁)
    (by simpa using hx₁)
  have h2 := deterministic_leftEigenfunction_periodic_sum hl₀ heig (n := 1) (x := x₂)
    (by simpa using hx₂)
  simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero_apply,
    Nat.cast_one, one_mul] at h1 h2
  exact hne (mul_left_cancel₀ (neg_ne_zero.mpr hs₀) (h1.trans h2.symm))

/-- Non-vacuous finite-state stochastic witness: for the two-state positive transition operator
$K[u](i) = (u(0) + u(1)) / 2$ with non-constant observable $g(0) = 0$, $g(1) = \ln 3$, tilt
$s_0 = -1$, log-eigenvalue $\theta_0 = \ln 2$, and strictly positive left eigenfunction
$l_0(0) = 1/2$, $l_0(1) = 3/2$, the tilted operator $K_{s_0}[u](i) = e^{-s_0 g(i)} K[u](i)$
satisfies $K_{s_0}[l_0] = e^{\theta_0} l_0$, its Doob adjoint `doobAdjoint K_{s₀} θ₀ l₀` is a
genuine Markov operator on `Set.univ`, and `doobAdjoint K_{s₀} θ₀ l₀ ≠ K`. -/
theorem exists_noncoboundary_doobOperator_witness :
    ∃ (K : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (g l₀ : Fin 2 → ℝ) (s₀ θ₀ : ℝ),
      MeasureTheory.IsMarkovOperatorOn Set.univ K ∧
      (∀ i : Fin 2, 0 < l₀ i) ∧
      ((fun u i ↦ Real.exp (-s₀ * g i) * K u i) l₀ = Real.exp θ₀ • l₀) ∧
      MeasureTheory.IsMarkovOperatorOn Set.univ
        (doobAdjoint (fun u i ↦ Real.exp (-s₀ * g i) * K u i) θ₀ l₀) ∧
      doobAdjoint (fun u i ↦ Real.exp (-s₀ * g i) * K u i) θ₀ l₀ ≠ K := by
  let K : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u _ ↦ (u 0 + u 1) / 2
  let g : Fin 2 → ℝ := ![0, Real.log 3]
  let l₀ : Fin 2 → ℝ := ![1 / 2, 3 / 2]
  let s₀ : ℝ := -1
  let θ₀ : ℝ := Real.log 2
  let K_tilt : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i ↦ Real.exp (-s₀ * g i) * K u i
  have hK_markov : MeasureTheory.IsMarkovOperatorOn Set.univ K := by
    rw [MeasureTheory.isMarkovOperatorOn_iff]
    refine ⟨fun u v _ _ ↦ by dsimp [K]; ring,
      fun c u _ _ ↦ by dsimp [K]; ring,
      fun u v huv _ _ ↦ by
        dsimp [K]
        linarith [huv 0 (Set.mem_univ 0), huv 1 (Set.mem_univ 1)],
      fun _ _ ↦ by dsimp [K]; norm_num⟩
  have hl₀_pos : ∀ i : Fin 2, 0 < l₀ i := by
    intro i; fin_cases i <;> simp [l₀]
  have hexp_θ₀ : Real.exp θ₀ = 2 := Real.exp_log (by positivity)
  have heig : K_tilt l₀ = Real.exp θ₀ • l₀ := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, hexp_θ₀]
    fin_cases i
    · simp [K_tilt, K, s₀, g, l₀]; norm_num
    · have hexp3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by positivity)
      simp [K_tilt, K, s₀, g, l₀, hexp3]; norm_num
  have hdoob_markov : MeasureTheory.IsMarkovOperatorOn Set.univ (doobAdjoint K_tilt θ₀ l₀) := by
    refine isMarkovOperatorOn_doobAdjoint
      (fun u v i _ ↦ by dsimp [K_tilt, K]; ring)
      (fun c u i _ ↦ by dsimp [K_tilt, K]; ring)
      (fun u v huv i _ ↦ ?_)
      (fun i _ ↦ hl₀_pos i)
      (fun i _ ↦ congr_fun heig i)
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    dsimp [K]
    linarith [huv 0 (Set.mem_univ 0), huv 1 (Set.mem_univ 1)]
  have hne : doobAdjoint K_tilt θ₀ l₀ ≠ K := by
    intro heq
    let u₀ : Fin 2 → ℝ := ![1, 0]
    have hval := congr_fun (congr_fun heq u₀) 0
    have hexp_neg_θ₀ : Real.exp (-θ₀) = 2⁻¹ := by
      rw [Real.exp_neg, hexp_θ₀]
    simp only [doobAdjoint_apply, K_tilt, K, s₀, g, l₀, u₀, hexp_neg_θ₀] at hval
    norm_num at hval
  exact ⟨K, g, l₀, s₀, θ₀, hK_markov, hl₀_pos, heig, hdoob_markov, hne⟩

end Papers.arxiv_2304_13754
