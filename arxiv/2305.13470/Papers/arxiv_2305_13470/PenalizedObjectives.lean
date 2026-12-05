module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Coeurjolly, Ismaïla Ba, and
   Achmad Choiruddin, "Regularization techniques for inhomogeneous (spatial) point processes
   intensity and conditional intensity estimation", arXiv:2305.13470 (v1, 2023-05-22),
   https://arxiv.org/abs/2305.13470v1. Original paper copyright (c) 2023 Jean-François Coeurjolly,
   Ismaïla Ba, and Achmad Choiruddin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2305_13470.LowDimInference
public import Papers.arxiv_2305_13470.RegularizedCalculus
public import Papers.arxiv_2305_13470.SpatialPointProcesses

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Penalized Objectives, Moment Suprema, and Composite Information Criteria

This module formalizes Sections 4.1 (`\eqref{eq:mun}`, `\eqref{eq:Qbullet}`) and 4.3 of
Coeurjolly, Ba, and Choiruddin (2023):

1. **Expected counts and $\ell_1$-penalized objectives**: expected window counts
   (`expectedWindowCount_eq_integral_expIntensity`,
   `expectedWindowCount_eq_integral_expCondIntensity`), penalized criteria `penalizedPoissonObj`
   and `penalizedPseudoObj`, active/inactive penalty extrema (`maxActiveWeight`,
   `minInactiveWeight`), and uniform quadratic/moment functionals (`symmQuadSup`, `cubicIntSup`,
   `crossIntSup`).
2. **Composite information criteria**: `scoreCovMatrix`, `sandwichCov`, `effectiveDOF`, `cBIC`,
   `cERIC`, the Poisson score covariance equality `poissonScore_cov_eq_poissonHessian`, and the
   effective-dimension reduction `effectiveDOF_eq_dim_of_eq`.

## Main declarations

* `Papers.arxiv_2305_13470.expectedWindowCount_eq_integral_expIntensity`,
  `Papers.arxiv_2305_13470.expectedWindowCount_eq_integral_expCondIntensity`
* `Papers.arxiv_2305_13470.penalizedPoissonObj`,
  `Papers.arxiv_2305_13470.penalizedPoissonObj_def`,
  `Papers.arxiv_2305_13470.penalizedPoissonObj_apply`,
  `Papers.arxiv_2305_13470.continuous_penalizedPoissonObj`,
  `Papers.arxiv_2305_13470.concaveOn_penalizedPoissonObj`
* `Papers.arxiv_2305_13470.penalizedPseudoObj`,
  `Papers.arxiv_2305_13470.penalizedPseudoObj_def`,
  `Papers.arxiv_2305_13470.penalizedPseudoObj_apply`,
  `Papers.arxiv_2305_13470.continuous_penalizedPseudoObj`,
  `Papers.arxiv_2305_13470.concaveOn_penalizedPseudoObj`
* `Papers.arxiv_2305_13470.maxActiveWeight`, `Papers.arxiv_2305_13470.maxActiveWeight_nonneg`,
  `Papers.arxiv_2305_13470.le_maxActiveWeight`,
  `Papers.arxiv_2305_13470.maxActiveWeight_le_of_forall`,
  `Papers.arxiv_2305_13470.maxActiveWeight_zero`
* `Papers.arxiv_2305_13470.minInactiveWeight`,
  `Papers.arxiv_2305_13470.minInactiveWeight_nonneg`,
  `Papers.arxiv_2305_13470.minInactiveWeight_le`,
  `Papers.arxiv_2305_13470.minInactiveWeight_pos_of_forall`,
  `Papers.arxiv_2305_13470.exists_eq_minInactiveWeight`,
  `Papers.arxiv_2305_13470.minInactiveWeight_eq_zero_of_le`
* `Papers.arxiv_2305_13470.symmQuadSup`, `Papers.arxiv_2305_13470.symmQuadSup_zero`,
  `Papers.arxiv_2305_13470.symmQuadSup_nonneg`,
  `Papers.arxiv_2305_13470.abs_dotProduct_mulVec_le_symmQuadSup`
* `Papers.arxiv_2305_13470.cubicIntSup`, `Papers.arxiv_2305_13470.cubicIntSup_nonneg`,
  `Papers.arxiv_2305_13470.le_cubicIntSup`
* `Papers.arxiv_2305_13470.crossIntSup`, `Papers.arxiv_2305_13470.crossIntSup_nonneg`,
  `Papers.arxiv_2305_13470.le_crossIntSup`
* `Papers.arxiv_2305_13470.scoreCovMatrix`, `Papers.arxiv_2305_13470.sandwichCov`,
  `Papers.arxiv_2305_13470.effectiveDOF`, `Papers.arxiv_2305_13470.cBIC`,
  `Papers.arxiv_2305_13470.cERIC`,
  `Papers.arxiv_2305_13470.poissonScore_cov_eq_poissonHessian`,
  `Papers.arxiv_2305_13470.effectiveDOF_eq_dim_of_eq`,
  `Papers.arxiv_2305_13470.effectiveDOF_eq_dim_of_posDef`

## Source correspondence

Formalizes Section 4.1 (`\eqref{eq:mun}`, `\eqref{eq:Qbullet}`), repaired Condition
`(\mathcal{C}.6)` (`\ref{C:zcube}`), repaired Condition `(\mathcal{C}.4)` (`\ref{C:cov}`), and
Section 4.3 (`\label{sec:numAL}`, `cBIC`, `cERIC`, `d_\bullet(\tau)`) of
`main.tex` (`arXiv:2305.13470v1`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2305_13470/Counterexamples.lean`
regarding Conditions `(\mathcal{C}.4)` and `(\mathcal{C}.6)`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2305_13470

open ProbabilityTheory

/-! ### 1. Expected Counts (`\eqref{eq:mun}`) and Penalized Objectives (`\eqref{eq:Qbullet}`) -/

private lemma isFiniteMeasure_restrict_bounded {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) :
    IsFiniteMeasure (volume.restrict W) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  by_cases hne : Nonempty (EuclideanSpace ℝ (Fin d))
  · obtain ⟨x₀⟩ := hne
    obtain ⟨r, hr⟩ := hWb.subset_closedBall x₀
    exact (measure_mono hr).trans_lt (isCompact_closedBall x₀ r).measure_lt_top
  · have : IsEmpty (EuclideanSpace ℝ (Fin d)) := not_nonempty_iff.mp hne
    rw [eq_empty_of_isEmpty W, measure_empty]
    exact ENNReal.zero_lt_top

private lemma integrable_exp_smul_bounded {d p : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun u ↦ Real.exp ⟪β, z u⟫_ℝ • z u) (volume.restrict W) := by
  have := isFiniteMeasure_restrict_bounded hWb
  obtain ⟨B, _, hzB⟩ := hz_bdd
  have hm : AEStronglyMeasurable (fun u ↦ Real.exp ⟪β, z u⟫_ℝ • z u) (volume.restrict W) :=
    (Real.continuous_exp.measurable.comp
      ((continuous_const.inner continuous_id).measurable.comp
        hz_meas)).aestronglyMeasurable.smul hz_meas.aestronglyMeasurable
  refine Integrable.of_bound hm (Real.exp (‖β‖ * B) * B) ?_
  filter_upwards [ae_restrict_mem hWm] with u hu
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr ((real_inner_le_norm β (z u)).trans
    (mul_le_mul_of_nonneg_left (hzB u hu) (norm_nonneg β))))
    (hzB u hu) (norm_nonneg _) (Real.exp_pos _).le

section ObjectivesAndSuprema

variable {d p : ℕ}

private lemma windowCount_eq_tsum_one (D : Set (EuclideanSpace ℝ (Fin d)))
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) :
    (windowCount D ω : ℝ) = ∑' _ : ↑(ω.pts ∩ D), (1 : ℝ) := by
  have := (ω.finite_inter hDb).fintype
  rw [windowCount_apply, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Set.ncard_def, ← Set.coe_fintypeCard (ω.pts ∩ D), ENat.toNat_natCast]

/-- Expected count identity `\mathbb{E}[N(D)] = \int_D \rho(u; \beta_0)\,\mathrm{d}u`
(`\eqref{eq:mun}`) for an exponential-family intensity model. -/
theorem expectedWindowCount_eq_integral_expIntensity
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    {β₀ : EuclideanSpace ℝ (Fin p)}
    (hP : HasIntensityFun P 1 (fun v ↦ ENNReal.ofReal (expIntensity z β₀ (v 0)))) :
    ∫ ω, (windowCount D ω : ℝ) ∂P = ∫ u in D, expIntensity z β₀ u := by
  have := isFiniteMeasure_restrict_bounded hDb
  obtain ⟨B, _, hzB⟩ := hz_bdd
  have hint : Integrable (fun u ↦ (1 : ℝ) * expIntensity z β₀ u) (volume.restrict D) := by
    refine Integrable.of_bound
      ((measurable_const.mul (measurable_expIntensity hz_meas β₀)).aestronglyMeasurable)
      (Real.exp (‖β₀‖ * B)) ?_
    filter_upwards [ae_restrict_mem hDm] with u hu
    rw [one_mul, Real.norm_of_nonneg (expIntensity_nonneg z β₀ u), expIntensity_apply]
    exact Real.exp_le_exp.mpr ((real_inner_le_norm β₀ (z u)).trans
      (mul_le_mul_of_nonneg_left (hzB u hu) (norm_nonneg β₀)))
  have hcamp := (hP.integral_tsum_one_eq (expIntensity_nonneg z β₀) hDb hDm
    (f := fun _ ↦ (1 : ℝ)) measurable_const hint).2
  simp_rw [windowCount_eq_tsum_one D hDb, hcamp, one_mul]

/-- Expected count identity
`\mathbb{E}[N(D)] = \int_D \mathbb{E}[\lambda(u, \mathbf{X}; \beta_0)]\,\mathrm{d}u`
(`\eqref{eq:mun}`) for an exponential-family locally stable Papangelou conditional intensity. -/
theorem expectedWindowCount_eq_integral_expCondIntensity
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable (Function.uncurry z))
    {β₀ : EuclideanSpace ℝ (Fin p)} {lamBar : ℝ}
    (hstab : IsLocallyStable (expCondIntensity z β₀) lamBar)
    (hP : HasPapangelouIntensity P 1
      (fun v ω ↦ ENNReal.ofReal (expCondIntensity z β₀ (v 0) ω))) :
    ∫ ω, (windowCount D ω : ℝ) ∂P = ∫ u in D, ∫ ω, expCondIntensity z β₀ u ω ∂P := by
  have := hP.isProbabilityMeasure
  have := isFiniteMeasure_restrict_bounded hDb
  have hlam_m := measurable_expCondIntensity hz_meas β₀
  have hint_prod : Integrable
      (fun q : PointConfig (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        (1 : ℝ) * expCondIntensity z β₀ q.2 q.1)
      (P.prod (volume.restrict D)) := by
    refine Integrable.of_bound
      ((measurable_const.mul (hlam_m.comp measurable_swap)).aestronglyMeasurable)
      (max lamBar 0) (Eventually.of_forall fun q ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (expCondIntensity_nonneg z β₀ q.2 q.1)]
    exact (isLocallyStable_iff.mp hstab q.2 q.1).trans (le_max_left _ _)
  have hgnz := (hP.integral_tsum_one_eq hlam_m (expCondIntensity_nonneg z β₀) hDb hDm
    (f := fun _ _ ↦ (1 : ℝ)) measurable_const hint_prod).2
  simp_rw [windowCount_eq_tsum_one D hDb]
  rw [hgnz]
  have hint' : Integrable
      (fun q : PointConfig (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        expCondIntensity z β₀ q.2 q.1)
      (P.prod (volume.restrict D)) := by
    simpa only [one_mul] using hint_prod
  simp_rw [one_mul]
  exact integral_prod_symm _ hint'

/-- Penalized Poisson log-likelihood objective
`Q_\rho(\beta; \mathbf{x}) = \mu^{-1} \ell_\rho(\beta; \mathbf{x}) - \sum_j \tau_j |\beta_j|`
(`\eqref{eq:Qbullet}`). -/
@[expose]
def penalizedPoissonObj (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)) (μ : ℝ) (τ : Fin p → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
  μ⁻¹ * poissonLogLik D z β ω - weightedL1Penalty τ β

theorem penalizedPoissonObj_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)) (μ : ℝ) (τ : Fin p → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    penalizedPoissonObj D z μ τ β ω = μ⁻¹ * poissonLogLik D z β ω - weightedL1Penalty τ β :=
  rfl

@[simp, grind =]
theorem penalizedPoissonObj_apply (D : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)) (μ : ℝ) (τ : Fin p → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    penalizedPoissonObj D z μ τ β ω = μ⁻¹ * poissonLogLik D z β ω - weightedL1Penalty τ β :=
  rfl

/-- Penalized log-pseudolikelihood objective
`Q_\lambda(\beta; \mathbf{x}) = \mu^{-1} \ell_\lambda(\beta; \mathbf{x}) - \sum_j \tau_j |\beta_j|`
(`\eqref{eq:Qbullet}`). -/
@[expose]
def penalizedPseudoObj (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (τ : Fin p → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
  μ⁻¹ * pseudoLogLik D R z β ω - weightedL1Penalty τ β

theorem penalizedPseudoObj_def (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (τ : Fin p → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    penalizedPseudoObj D R z μ τ β ω =
      μ⁻¹ * pseudoLogLik D R z β ω - weightedL1Penalty τ β :=
  rfl

@[simp, grind =]
theorem penalizedPseudoObj_apply (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (τ : Fin p → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    penalizedPseudoObj D R z μ τ β ω =
      μ⁻¹ * pseudoLogLik D R z β ω - weightedL1Penalty τ β :=
  rfl

/-- Continuity of `β ↦ penalizedPoissonObj D z μ τ β ω`. -/
theorem continuous_penalizedPoissonObj
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    (μ : ℝ) (τ : Fin p → ℝ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    Continuous (fun β ↦ penalizedPoissonObj D z μ τ β ω) :=
  (continuous_const.mul (continuous_poissonLogLik hDb hDm hz_meas hz_bdd ω)).sub
    (continuous_weightedL1Penalty τ)

/-- Global concavity of `β ↦ penalizedPoissonObj D z μ τ β ω` for `μ ≥ 0` and `τ ≥ 0`. -/
theorem concaveOn_penalizedPoissonObj
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    {μ : ℝ} (hμ : 0 ≤ μ) {τ : Fin p → ℝ} (hτ : ∀ j, 0 ≤ τ j)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    ConcaveOn ℝ univ (fun β ↦ penalizedPoissonObj D z μ τ β ω) := by
  have hconc := concaveOn_poissonLogLik hDb hDm hz_meas hz_bdd ω
  have hconv := convexOn_weightedL1Penalty hτ
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  simp only [penalizedPoissonObj_apply, smul_eq_mul]
  have hc1 := hconc.2 (mem_univ β₁) (mem_univ β₂) ha hb hab
  have hc2 := hconv.2 (mem_univ β₁) (mem_univ β₂) ha hb hab
  simp only [smul_eq_mul] at hc1 hc2
  have hμinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ
  nlinarith [mul_le_mul_of_nonneg_left hc1 hμinv]

/-- Continuity of `β ↦ penalizedPseudoObj D R z μ τ β ω`. -/
theorem continuous_penalizedPseudoObj
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hWb : IsBounded (erodedDomain D R)) (hWm : MeasurableSet (erodedDomain D R))
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (hz_meas : Measurable fun u ↦ z u ω)
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ erodedDomain D R, ‖z u ω‖ ≤ B)
    (μ : ℝ) (τ : Fin p → ℝ) :
    Continuous (fun β ↦ penalizedPseudoObj D R z μ τ β ω) :=
  (continuous_const.mul (continuous_pseudoLogLik hWb hWm ω hz_meas hz_bdd)).sub
    (continuous_weightedL1Penalty τ)

/-- Global concavity of `β ↦ penalizedPseudoObj D R z μ τ β ω` for `μ ≥ 0` and `τ ≥ 0`. -/
theorem concaveOn_penalizedPseudoObj
    {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hWb : IsBounded (erodedDomain D R)) (hWm : MeasurableSet (erodedDomain D R))
    {z : EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin p)}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (hz_meas : Measurable fun u ↦ z u ω)
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ erodedDomain D R, ‖z u ω‖ ≤ B)
    {μ : ℝ} (hμ : 0 ≤ μ) {τ : Fin p → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    ConcaveOn ℝ univ (fun β ↦ penalizedPseudoObj D R z μ τ β ω) := by
  have hconc := concaveOn_pseudoLogLik hWb hWm ω hz_meas hz_bdd
  have hconv := convexOn_weightedL1Penalty hτ
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  simp only [penalizedPseudoObj_apply, smul_eq_mul]
  have hc1 := hconc.2 (mem_univ β₁) (mem_univ β₂) ha hb hab
  have hc2 := hconv.2 (mem_univ β₁) (mem_univ β₂) ha hb hab
  simp only [smul_eq_mul] at hc1 hc2
  have hμinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ
  nlinarith [mul_le_mul_of_nonneg_left hc1 hμinv]

/-- Maximum active-coordinate penalty weight `a_n = \max_{j \ge p - s} \tau_j` (Condition
`(\mathcal{C}.7)`, returning `0` when `s = 0`). -/
@[expose]
def maxActiveWeight (p s : ℕ) (τ : Fin p → ℝ) : ℝ :=
  let A : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ p - s ≤ j.1
  if hA : A.Nonempty then A.sup' hA τ else 0

theorem maxActiveWeight_def (p s : ℕ) (τ : Fin p → ℝ) :
    maxActiveWeight p s τ =
      let A : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ p - s ≤ j.1
      if hA : A.Nonempty then A.sup' hA τ else 0 :=
  rfl

theorem maxActiveWeight_nonneg {p s : ℕ} {τ : Fin p → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    0 ≤ maxActiveWeight p s τ := by
  dsimp only [maxActiveWeight]
  split_ifs with hA
  · obtain ⟨j, hj⟩ := hA
    exact (hτ j).trans (Finset.le_sup' τ hj)
  · exact le_rfl

theorem le_maxActiveWeight {p s : ℕ} (τ : Fin p → ℝ) {j : Fin p} (hj : p - s ≤ j.1) :
    τ j ≤ maxActiveWeight p s τ := by
  dsimp only [maxActiveWeight]
  have hmem : j ∈ Finset.univ.filter fun k : Fin p ↦ p - s ≤ k.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  split_ifs with hne
  · exact Finset.le_sup' τ hmem
  · exact False.elim (hne ⟨j, hmem⟩)

theorem maxActiveWeight_le_of_forall {p s : ℕ} {τ : Fin p → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hτ : ∀ j : Fin p, p - s ≤ j.1 → τ j ≤ C) :
    maxActiveWeight p s τ ≤ C := by
  dsimp only [maxActiveWeight]
  split_ifs with hA
  · exact Finset.sup'_le hA _ fun j hj ↦ hτ j (Finset.mem_filter.mp hj).2
  · exact hC

@[simp]
theorem maxActiveWeight_zero (p s : ℕ) : maxActiveWeight p s 0 = 0 :=
  le_antisymm (maxActiveWeight_le_of_forall le_rfl fun _ _ ↦ le_rfl)
    (maxActiveWeight_nonneg fun _ ↦ le_rfl)

/-- Minimum inactive-coordinate penalty weight `b_n = \min_{j < p - s} \tau_j` (Condition
`(\mathcal{C}.7)`, returning `0` when `p ≤ s`). -/
@[expose]
def minInactiveWeight (p s : ℕ) (τ : Fin p → ℝ) : ℝ :=
  let I : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ j.1 < p - s
  if hI : I.Nonempty then I.inf' hI τ else 0

theorem minInactiveWeight_def (p s : ℕ) (τ : Fin p → ℝ) :
    minInactiveWeight p s τ =
      let I : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ j.1 < p - s
      if hI : I.Nonempty then I.inf' hI τ else 0 :=
  rfl

theorem minInactiveWeight_nonneg {p s : ℕ} {τ : Fin p → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    0 ≤ minInactiveWeight p s τ := by
  dsimp only [minInactiveWeight]
  split_ifs with hI
  · exact Finset.le_inf' hI _ fun j _ ↦ hτ j
  · exact le_rfl

theorem minInactiveWeight_le {p s : ℕ} (τ : Fin p → ℝ) {j : Fin p} (hj : j.1 < p - s) :
    minInactiveWeight p s τ ≤ τ j := by
  dsimp only [minInactiveWeight]
  have hmem : j ∈ Finset.univ.filter fun k : Fin p ↦ k.1 < p - s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  split_ifs with hne
  · exact Finset.inf'_le τ hmem
  · exact False.elim (hne ⟨j, hmem⟩)

theorem minInactiveWeight_pos_of_forall {p s : ℕ} {τ : Fin p → ℝ} (hsp : s < p)
    (hτ : ∀ j : Fin p, j.1 < p - s → 0 < τ j) :
    0 < minInactiveWeight p s τ := by
  dsimp only [minInactiveWeight]
  have hp : 0 < p := by omega
  have hI : (Finset.univ.filter fun j : Fin p ↦ j.1 < p - s).Nonempty :=
    ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_pos_of_lt hsp⟩⟩
  split_ifs
  exact (Finset.lt_inf'_iff hI).mpr fun j hj ↦ hτ j (Finset.mem_filter.mp hj).2

theorem exists_eq_minInactiveWeight {p s : ℕ} (τ : Fin p → ℝ) (hsp : s < p) :
    ∃ j : Fin p, j.1 < p - s ∧ minInactiveWeight p s τ = τ j := by
  dsimp only [minInactiveWeight]
  have hp : 0 < p := by omega
  have hI : (Finset.univ.filter fun j : Fin p ↦ j.1 < p - s).Nonempty :=
    ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_pos_of_lt hsp⟩⟩
  split_ifs
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' hI τ
  exact ⟨j, (Finset.mem_filter.mp hj).2, hmin⟩

theorem minInactiveWeight_eq_zero_of_le {p s : ℕ} (τ : Fin p → ℝ) (hps : p ≤ s) :
    minInactiveWeight p s τ = 0 := by
  dsimp only [minInactiveWeight]
  have hemp : (Finset.univ.filter fun j : Fin p ↦ j.1 < p - s) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
    omega
  split_ifs with hne
  · simp [hemp] at hne
  · rfl

/-- Symmetric quadratic form supremum `\sup_{\|\phi\|=1} |\phi^\top A \phi|` on the unit sphere of
`EuclideanSpace ℝ (Fin p)` (`0` when `p = 0`). -/
@[expose]
def symmQuadSup (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup ((fun ϕ : EuclideanSpace ℝ (Fin p) ↦ |ϕ.ofLp ⬝ᵥ A.mulVec ϕ.ofLp|) '' Metric.sphere 0 1)

theorem symmQuadSup_def (A : Matrix (Fin p) (Fin p) ℝ) :
    symmQuadSup A =
      sSup ((fun ϕ : EuclideanSpace ℝ (Fin p) ↦ |ϕ.ofLp ⬝ᵥ A.mulVec ϕ.ofLp|) ''
        Metric.sphere 0 1) :=
  rfl

private lemma bddAbove_symmQuadSup (A : Matrix (Fin p) (Fin p) ℝ) :
    BddAbove ((fun ϕ : EuclideanSpace ℝ (Fin p) ↦ |ϕ.ofLp ⬝ᵥ A.mulVec ϕ.ofLp|) ''
      Metric.sphere 0 1) := by
  have hcont : Continuous fun ϕ : EuclideanSpace ℝ (Fin p) ↦ |ϕ.ofLp ⬝ᵥ A.mulVec ϕ.ofLp| := by
    have heq : (fun ϕ : EuclideanSpace ℝ (Fin p) ↦ ϕ.ofLp ⬝ᵥ A.mulVec ϕ.ofLp) =
        fun ϕ ↦ ∑ i : Fin p, ϕ i * ∑ j : Fin p, A i j * ϕ j := by
      ext ϕ
      simp [dotProduct, Matrix.mulVec]
    rw [show (fun ϕ : EuclideanSpace ℝ (Fin p) ↦ |ϕ.ofLp ⬝ᵥ A.mulVec ϕ.ofLp|) =
        fun ϕ ↦ |∑ i : Fin p, ϕ i * ∑ j : Fin p, A i j * ϕ j| from congrArg (abs ∘ ·) heq]
    refine continuous_abs.comp (continuous_finsetSum _ fun i _ ↦ ?_)
    exact (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).mul
      (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j))
  exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).image hcont |>.bddAbove

@[simp]
theorem symmQuadSup_zero : symmQuadSup (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  rw [symmQuadSup_def]
  rcases Set.eq_empty_or_nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) with he | hne
  · simp [he]
  · have himg : ((fun ϕ : EuclideanSpace ℝ (Fin p) ↦
        |ϕ.ofLp ⬝ᵥ (0 : Matrix (Fin p) (Fin p) ℝ).mulVec ϕ.ofLp|) '' Metric.sphere 0 1) = {0} := by
      ext r
      simp only [Matrix.zero_mulVec, dotProduct_zero, abs_zero, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨ϕ, hϕ⟩ := hne; exact ⟨ϕ, hϕ, rfl⟩
    rw [himg, csSup_singleton]

theorem symmQuadSup_nonneg (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ symmQuadSup A := by
  rw [symmQuadSup_def]
  rcases Set.eq_empty_or_nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) with he | hne
  · simp [he]
  · obtain ⟨ϕ, hϕ⟩ := hne
    exact (abs_nonneg _).trans (le_csSup (bddAbove_symmQuadSup A) ⟨ϕ, hϕ, rfl⟩)

/-- Scaling identity for matrix quadratic forms on `EuclideanSpace ℝ (Fin p)` with respect to the
unit-sphere vector `‖ϕ‖⁻¹ • ϕ`. -/
theorem quadForm_eq_norm_sq_mul_unit (A : Matrix (Fin p) (Fin p) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin p)} (hϕ : ϕ ≠ 0) :
    ϕ.ofLp ⬝ᵥ A.mulVec ϕ.ofLp =
      ‖ϕ‖ ^ 2 * ((‖ϕ‖⁻¹ • ϕ).ofLp ⬝ᵥ A.mulVec (‖ϕ‖⁻¹ • ϕ).ofLp) := by
  have hpos : 0 < ‖ϕ‖ := norm_pos_iff.mpr hϕ
  have hof : (‖ϕ‖⁻¹ • ϕ).ofLp = ‖ϕ‖⁻¹ • ϕ.ofLp := rfl
  rw [hof, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  field_simp [hpos.ne']

theorem abs_dotProduct_mulVec_le_symmQuadSup (A : Matrix (Fin p) (Fin p) ℝ)
    (ϕ : EuclideanSpace ℝ (Fin p)) :
    |ϕ.ofLp ⬝ᵥ A.mulVec ϕ.ofLp| ≤ symmQuadSup A * ‖ϕ‖ ^ 2 := by
  by_cases hϕ : ϕ = 0
  · subst hϕ; simp
  · have hpos : 0 < ‖ϕ‖ := norm_pos_iff.mpr hϕ
    let u : EuclideanSpace ℝ (Fin p) := ‖ϕ‖⁻¹ • ϕ
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hsup : |u.ofLp ⬝ᵥ A.mulVec u.ofLp| ≤ symmQuadSup A :=
      le_csSup (bddAbove_symmQuadSup A) ⟨u, hu, rfl⟩
    rw [quadForm_eq_norm_sq_mul_unit A hϕ, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hsup (sq_nonneg _)

/-- Uniform supremum of the cubic covariate-moment integral
`\sup_{\|\beta - \beta_0\| \le r} \int_W \|z(u)\|^3 \exp(\beta^\top z(u))\,\mathrm{d}u`
over `Metric.closedBall β₀ r` (repaired Condition `(\mathcal{C}.6)`). -/
@[expose]
def cubicIntSup (W : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β₀ : EuclideanSpace ℝ (Fin p)) (r : ℝ) : ℝ :=
  sSup ((fun β ↦ ∫ u in W, ‖z u‖ ^ 3 * expIntensity z β u) '' Metric.closedBall β₀ r)

theorem cubicIntSup_def (W : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β₀ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    cubicIntSup W z β₀ r =
      sSup ((fun β ↦ ∫ u in W, ‖z u‖ ^ 3 * expIntensity z β u) '' Metric.closedBall β₀ r) :=
  rfl

private lemma bddAbove_cubicIntSup {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (β₀ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    BddAbove ((fun β ↦ ∫ u in W, ‖z u‖ ^ 3 * expIntensity z β u) '' Metric.closedBall β₀ r) := by
  have := isFiniteMeasure_restrict_bounded hWb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  refine ⟨(B ^ 3 * Real.exp ((‖β₀‖ + max r 0) * B)) * (volume.restrict W).real univ, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  dsimp only
  by_cases hint : Integrable (fun u ↦ ‖z u‖ ^ 3 * expIntensity z β u) (volume.restrict W)
  · have hnorm_β : ‖β‖ ≤ ‖β₀‖ + max r 0 := by
      have hd : ‖β - β₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hβ
      calc
        ‖β‖ = ‖(β - β₀) + β₀‖ := by simp
        _ ≤ ‖β - β₀‖ + ‖β₀‖ := norm_add_le _ _
        _ ≤ r + ‖β₀‖ := by linarith
        _ ≤ ‖β₀‖ + max r 0 := by linarith [le_max_left r 0]
    have hle : ∫ u in W, ‖z u‖ ^ 3 * expIntensity z β u ∂volume ≤
        ∫ _ in W, B ^ 3 * Real.exp ((‖β₀‖ + max r 0) * B) ∂volume := by
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [ae_restrict_mem hWm] with u hu
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hzB u hu) 3)
        (Real.exp_le_exp.mpr ((real_inner_le_norm β (z u)).trans
          (mul_le_mul hnorm_β (hzB u hu) (norm_nonneg _) (by positivity))))
        (expIntensity_nonneg _ _ _) (pow_nonneg hB 3)
    simpa only [integral_const, smul_eq_mul, mul_comm] using hle
  · rw [integral_undef hint]
    positivity

theorem cubicIntSup_nonneg {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (β₀ : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ cubicIntSup W z β₀ r := by
  rw [cubicIntSup_def]
  have hle : 0 ≤ ∫ u in W, ‖z u‖ ^ 3 * expIntensity z β₀ u :=
    integral_nonneg fun u ↦ mul_nonneg (pow_nonneg (norm_nonneg _) 3) (expIntensity_nonneg _ _ _)
  exact hle.trans (le_csSup (bddAbove_cubicIntSup hWb hWm hz_bdd β₀ r)
    ⟨β₀, Metric.mem_closedBall_self hr, rfl⟩)

theorem le_cubicIntSup {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    {β₀ β : EuclideanSpace ℝ (Fin p)} {r : ℝ} (hβ : β ∈ Metric.closedBall β₀ r) :
    (∫ u in W, ‖z u‖ ^ 3 * expIntensity z β u) ≤ cubicIntSup W z β₀ r :=
  le_csSup (bddAbove_cubicIntSup hWb hWm hz_bdd β₀ r) ⟨β, hβ, rfl⟩

/-- Uniform supremum of the cross covariate-moment integral
`\sup_{j < p - s,\; \|\beta - \beta_0\| \le r}
\int_W |z_j(u)| \|z(u)\| \exp(\beta^\top z(u))\,\mathrm{d}u`
over inactive coordinates and `Metric.closedBall β₀ r` (repaired Condition `(\mathcal{C}.6)`). -/
@[expose]
def crossIntSup (W : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β₀ : EuclideanSpace ℝ (Fin p)) (r : ℝ) (s : ℕ) : ℝ :=
  sSup ((fun q : {j : Fin p // j.1 < p - s} × EuclideanSpace ℝ (Fin p) ↦
    ∫ u in W, |z u q.1.1| * ‖z u‖ * expIntensity z q.2 u) '' (univ ×ˢ Metric.closedBall β₀ r))

theorem crossIntSup_def (W : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (β₀ : EuclideanSpace ℝ (Fin p)) (r : ℝ) (s : ℕ) :
    crossIntSup W z β₀ r s =
      sSup ((fun q : {j : Fin p // j.1 < p - s} × EuclideanSpace ℝ (Fin p) ↦
        ∫ u in W, |z u q.1.1| * ‖z u‖ * expIntensity z q.2 u) ''
          (univ ×ˢ Metric.closedBall β₀ r)) :=
  rfl

private lemma bddAbove_crossIntSup {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (β₀ : EuclideanSpace ℝ (Fin p)) (r : ℝ) (s : ℕ) :
    BddAbove ((fun q : {j : Fin p // j.1 < p - s} × EuclideanSpace ℝ (Fin p) ↦
      ∫ u in W, |z u q.1.1| * ‖z u‖ * expIntensity z q.2 u) ''
        (univ ×ˢ Metric.closedBall β₀ r)) := by
  have := isFiniteMeasure_restrict_bounded hWb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  refine ⟨(B * B * Real.exp ((‖β₀‖ + max r 0) * B)) * (volume.restrict W).real univ, ?_⟩
  rintro _ ⟨⟨j, β⟩, ⟨_, hβ⟩, rfl⟩
  dsimp only
  by_cases hint : Integrable (fun u ↦ |z u j.1| * ‖z u‖ * expIntensity z β u) (volume.restrict W)
  · have hnorm_β : ‖β‖ ≤ ‖β₀‖ + max r 0 := by
      have hd : ‖β - β₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hβ
      calc
        ‖β‖ = ‖(β - β₀) + β₀‖ := by simp
        _ ≤ ‖β - β₀‖ + ‖β₀‖ := norm_add_le _ _
        _ ≤ r + ‖β₀‖ := by linarith
        _ ≤ ‖β₀‖ + max r 0 := by linarith [le_max_left r 0]
    have hle : ∫ u in W, |z u j.1| * ‖z u‖ * expIntensity z β u ∂volume ≤
        ∫ _ in W, B * B * Real.exp ((‖β₀‖ + max r 0) * B) ∂volume := by
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [ae_restrict_mem hWm] with u hu
      have hj : |z u j.1| ≤ B :=
        (show |z u j.1| ≤ ‖z u‖ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z u) j.1).trans (hzB u hu)
      exact mul_le_mul (mul_le_mul hj (hzB u hu) (norm_nonneg _) hB)
        (Real.exp_le_exp.mpr ((real_inner_le_norm β (z u)).trans
          (mul_le_mul hnorm_β (hzB u hu) (norm_nonneg _) (by positivity))))
        (expIntensity_nonneg _ _ _) (mul_nonneg hB hB)
    simpa only [integral_const, smul_eq_mul, mul_comm] using hle
  · rw [integral_undef hint]
    positivity

theorem crossIntSup_nonneg {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    (β₀ : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 ≤ r) (s : ℕ) :
    0 ≤ crossIntSup W z β₀ r s := by
  rw [crossIntSup_def]
  by_cases hne : Nonempty {j : Fin p // j.1 < p - s}
  · obtain ⟨j⟩ := hne
    have hle : 0 ≤ ∫ u in W, |z u j.1| * ‖z u‖ * expIntensity z β₀ u :=
      integral_nonneg fun u ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (expIntensity_nonneg _ _ _)
    exact hle.trans (le_csSup (bddAbove_crossIntSup hWb hWm hz_bdd β₀ r s)
      ⟨(j, β₀), ⟨mem_univ j, Metric.mem_closedBall_self hr⟩, rfl⟩)
  · have : IsEmpty ({j : Fin p // j.1 < p - s} × EuclideanSpace ℝ (Fin p)) :=
      ⟨fun q ↦ hne ⟨q.1⟩⟩
    rw [eq_empty_of_isEmpty (univ ×ˢ Metric.closedBall β₀ r), image_empty, Real.sSup_empty]

theorem le_crossIntSup {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWb : IsBounded W) (hWm : MeasurableSet W)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ W, ‖z u‖ ≤ B)
    {β₀ β : EuclideanSpace ℝ (Fin p)} {r : ℝ} (hβ : β ∈ Metric.closedBall β₀ r)
    {s : ℕ} {j : Fin p} (hj : j.1 < p - s) :
    (∫ u in W, |z u j| * ‖z u‖ * expIntensity z β u) ≤ crossIntSup W z β₀ r s :=
  le_csSup (bddAbove_crossIntSup hWb hWm hz_bdd β₀ r s)
    ⟨(⟨j, hj⟩, β), ⟨mem_univ _, hβ⟩, rfl⟩

end ObjectivesAndSuprema

/-! ### 2. Composite Information Criteria (`cBIC`, `cERIC`, `d_\bullet(\tau)`) -/

section InformationCriteria

open TauCeti.Probability

variable {d p : ℕ}

/-- Score covariance matrix `\mathbf{V}_\bullet(\beta) = \mathrm{Var}(\ell_\bullet^{(1)}(\beta))`
(Section 4.3). -/
@[expose]
def scoreCovMatrix (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))))
    (score : PointConfig (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ score ω i, fun ω ↦ score ω j; P]

theorem scoreCovMatrix_def (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))))
    (score : PointConfig (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin p)) :
    scoreCovMatrix P score = Matrix.of fun i j ↦ cov[fun ω ↦ score ω i, fun ω ↦ score ω j; P] :=
  rfl

@[simp, grind =]
theorem scoreCovMatrix_apply (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))))
    (score : PointConfig (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    scoreCovMatrix P score i j = cov[fun ω ↦ score ω i, fun ω ↦ score ω j; P] :=
  rfl

/-- Sandwich covariance matrix `\boldsymbol{\Sigma}_\bullet = \mathbf{H}_\bullet^{-1}
\mathbf{V}_\bullet \mathbf{H}_\bullet^{-1}` (Section 4.3). -/
@[expose]
def sandwichCov (H V : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  H⁻¹ * V * H⁻¹

theorem sandwichCov_def (H V : Matrix (Fin p) (Fin p) ℝ) :
    sandwichCov H V = H⁻¹ * V * H⁻¹ :=
  rfl

@[simp, grind =]
theorem sandwichCov_apply (H V : Matrix (Fin p) (Fin p) ℝ) :
    sandwichCov H V = H⁻¹ * V * H⁻¹ :=
  rfl

/-- Effective number of parameters `d_\bullet(\tau) = \mathrm{trace}(\hat{\mathbf{H}}_\bullet
\hat{\boldsymbol{\Sigma}}_\bullet)` (Section 4.3). -/
@[expose]
def effectiveDOF (H Sig : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Matrix.trace (H * Sig)

theorem effectiveDOF_def (H Sig : Matrix (Fin p) (Fin p) ℝ) :
    effectiveDOF H Sig = Matrix.trace (H * Sig) :=
  rfl

/-- Composite Bayesian information criterion `\mathrm{cBIC}_\bullet(\tau) = -2 \ell_\bullet +
\log(N)\, d_\bullet(\tau)` (Section 4.3). -/
@[expose]
def cBIC (ll : ℝ) (N : ℕ) (dof : ℝ) : ℝ :=
  -2 * ll + Real.log (N : ℝ) * dof

theorem cBIC_def (ll : ℝ) (N : ℕ) (dof : ℝ) :
    cBIC ll N dof = -2 * ll + Real.log (N : ℝ) * dof :=
  rfl

/-- Composite extended regularized information criterion `\mathrm{cERIC}_\bullet(\tau) =
-2 \ell_\bullet + \log(N / (|D|\tau))\, d_\bullet(\tau)` (Section 4.3). -/
@[expose]
def cERIC (ll : ℝ) (N : ℕ) (volD τ dof : ℝ) : ℝ :=
  -2 * ll + Real.log ((N : ℝ) / (volD * τ)) * dof

theorem cERIC_def (ll : ℝ) (N : ℕ) (volD τ dof : ℝ) :
    cERIC ll N volD τ dof = -2 * ll + Real.log ((N : ℝ) / (volD * τ)) * dof :=
  rfl

private lemma isLocallyFinite_withDensity_expIntensity
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)} {β₀ : EuclideanSpace ℝ (Fin p)}
    (hρ_loc : LocallyIntegrable (expIntensity z β₀) volume) :
    IsLocallyFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        fun u ↦ ENNReal.ofReal (expIntensity z β₀ u)) := by
  refine ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
  refine (measure_mono Metric.ball_subset_closedBall).trans_lt ?_
  rw [withDensity_apply _ measurableSet_closedBall]
  have hint := hρ_loc.integrableOn_isCompact (isCompact_closedBall x 1)
  have hle : (∫⁻ u in Metric.closedBall x 1, ENNReal.ofReal (expIntensity z β₀ u)) ≤
      ∫⁻ u in Metric.closedBall x 1, ‖expIntensity z β₀ u‖ₑ :=
    lintegral_mono fun u ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact hle.trans_lt hint.2

private lemma nullSingleton_withDensity_volume [NeZero d]
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    NullSingletonClass ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity g) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, WithLp.toLp 2 fun _ ↦ 1, fun h ↦ by
      have h0 := congrArg
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) h
      simp at h0⟩⟩
  refine ⟨fun x ↦ ?_⟩
  rw [withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]

/-- Bartlett / Poisson score covariance identity: for an inhomogeneous Poisson point process with
exponential intensity `\rho(u; \beta_0) = \exp(\beta_0^\top z(u))`, the score covariance matrix
equals the Poisson Fisher information Hessian
`\mathbf{V}_\rho(\beta) = \mathbf{H}_\rho(\beta_0)`. -/
theorem poissonScore_cov_eq_poissonHessian [NeZero d]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D, ‖z u‖ ≤ B)
    (β₀ β : EuclideanSpace ℝ (Fin p))
    (hρ_loc : LocallyIntegrable (expIntensity z β₀) volume) :
    scoreCovMatrix
        (poissonConfigMeasure 1
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
            fun u ↦ ENNReal.ofReal (expIntensity z β₀ u)))
        (poissonScore D z β) =
      poissonHessian D z β₀ := by
  let Λ : Measure (EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      fun u ↦ ENNReal.ofReal (expIntensity z β₀ u)
  let P := poissonConfigMeasure 1 Λ
  have : IsLocallyFiniteMeasure Λ := isLocallyFinite_withDensity_expIntensity hρ_loc
  have : NullSingletonClass Λ := nullSingleton_withDensity_volume _
  have hprm : IsPoissonRandomMeasure P PointConfig.toMeasure Λ := by
    simpa [one_smul] using isPoissonRandomMeasure_toMeasure_poissonConfigMeasure 1 Λ
  have : IsProbabilityMeasure P := hprm.isProbabilityMeasure
  have := isFiniteMeasure_restrict_bounded hDb
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hρ_meas : Measurable (expIntensity z β₀) := measurable_expIntensity hz_meas β₀
  have hvol_D : volume D < ∞ := by
    have : (volume.restrict D) univ < ∞ := measure_lt_top _ univ
    simpa [Measure.restrict_apply_univ] using this
  ext i j
  rw [scoreCovMatrix_apply, poissonHessian_apply]
  let f : Fin p → EuclideanSpace ℝ (Fin d) → ℝ := fun k u ↦ D.indicator (fun x ↦ z x k) u
  have hf_m (k : Fin p) : Measurable (f k) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) k).measurable.comp hz_meas).indicator hDm
  have hf_int (k : Fin p) : Integrable (f k) Λ := by
    refine ⟨(hf_m k).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_withDensity_eq_lintegral_mul _ hρ_meas.ennreal_ofReal (hf_m k).eNorm]
    have hpt (u : EuclideanSpace ℝ (Fin d)) :
        ENNReal.ofReal (expIntensity z β₀ u) * ‖f k u‖ₑ ≤
          D.indicator (fun _ ↦ ENNReal.ofReal (B * Real.exp (‖β₀‖ * B))) u := by
      by_cases hu : u ∈ D
      · rw [indicator_of_mem hu]
        simp only [f, indicator_of_mem hu]
        have hk : |z u k| ≤ B :=
          (show |z u k| ≤ ‖z u‖ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z u) k).trans (hzB u hu)
        have hexp : expIntensity z β₀ u ≤ Real.exp (‖β₀‖ * B) :=
          Real.exp_le_exp.mpr ((real_inner_le_norm β₀ (z u)).trans
            (mul_le_mul_of_nonneg_left (hzB u hu) (norm_nonneg β₀)))
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (expIntensity_nonneg _ _ _)]
        exact ENNReal.ofReal_le_ofReal (by
          rw [mul_comm]; exact mul_le_mul hk hexp (expIntensity_nonneg _ _ _) hB)
      · simp [f, hu]
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_indicator hDm, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_D
  have hf2_int (k : Fin p) : Integrable (fun u ↦ f k u ^ 2) Λ := by
    refine ⟨((hf_m k).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_withDensity_eq_lintegral_mul _ hρ_meas.ennreal_ofReal ((hf_m k).pow_const 2).eNorm]
    have hpt (u : EuclideanSpace ℝ (Fin d)) :
        ENNReal.ofReal (expIntensity z β₀ u) * ‖f k u ^ 2‖ₑ ≤
          D.indicator (fun _ ↦ ENNReal.ofReal (B ^ 2 * Real.exp (‖β₀‖ * B))) u := by
      by_cases hu : u ∈ D
      · rw [indicator_of_mem hu]
        simp only [f, indicator_of_mem hu]
        have hk : (z u k) ^ 2 ≤ B ^ 2 := by
          have ha : |z u k| ≤ B :=
            (show |z u k| ≤ ‖z u‖ by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z u) k).trans (hzB u hu)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        have hexp : expIntensity z β₀ u ≤ Real.exp (‖β₀‖ * B) :=
          Real.exp_le_exp.mpr ((real_inner_le_norm β₀ (z u)).trans
            (mul_le_mul_of_nonneg_left (hzB u hu) (norm_nonneg β₀)))
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
          ← ENNReal.ofReal_mul (expIntensity_nonneg _ _ _)]
        exact ENNReal.ofReal_le_ofReal (by
          rw [mul_comm]; exact mul_le_mul hk hexp (expIntensity_nonneg _ _ _) (sq_nonneg B))
      · simp [f, hu]
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_indicator hDm, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_D
  have hscore_k (k : Fin p) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      poissonScore D z β ω k =
        (∫ x, f k x ∂ω.toMeasure) - ∫ u in D, Real.exp ⟪β, z u⟫_ℝ * z u k := by
    have hω_fin : ω.toMeasure D < ∞ := by
      rw [ω.toMeasure_apply hDm]
      exact ENat.toENNReal_lt_top.mpr (encard_lt_top_iff.mpr (ω.finite_inter hDb))
    have hω_int : Integrable (f k) ω.toMeasure := by
      refine ⟨(hf_m k).aestronglyMeasurable, ?_⟩
      have hpt (u : EuclideanSpace ℝ (Fin d)) :
          ‖f k u‖ₑ ≤ D.indicator (fun _ ↦ ENNReal.ofReal B) u := by
        by_cases hu : u ∈ D
        · simp only [f, indicator_of_mem hu]
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((show |z u k| ≤ ‖z u‖ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z u) k).trans (hzB u hu))
        · simp [f, hu]
      refine (lintegral_mono hpt).trans_lt ?_
      rw [lintegral_indicator hDm, setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω_fin
    have hto := ω.integral_toMeasure (hf_m k) hω_int
    have htsum_eq : ∑' x : ω.pts, f k x.1 = ∑' u : ↑(ω.pts ∩ D), z u.1 k := by
      have heq_f : (fun x : ω.pts ↦ f k x.1) =
          {x : ω.pts | x.1 ∈ D}.indicator (fun x : ω.pts ↦ z x.1 k) := by
        ext x; by_cases hx : x.1 ∈ D <;> simp [f, hx]
      rw [heq_f, ← tsum_subtype {x : ω.pts | x.1 ∈ D} (fun x : ω.pts ↦ z x.1 k)]
      let e : {x : ω.pts | x.1 ∈ D} ≃ ↑(ω.pts ∩ D) :=
        { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact e.tsum_eq (fun u : ↑(ω.pts ∩ D) ↦ z u.1 k)
    have hsmul_eq : (∫ u in D, Real.exp ⟪β, z u⟫_ℝ • z u) k =
        ∫ u in D, Real.exp ⟪β, z u⟫_ℝ * z u k := by
      have hint_smul := integrable_exp_smul_bounded hDb hDm hz_meas ⟨B, hB, hzB⟩ β
      let pk : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) k
      have hpk := pk.integral_comp_comm hint_smul
      simp only [pk, PiLp.proj_apply] at hpk
      rw [← hpk]
      exact setIntegral_congr_fun hDm fun u _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
    have hsum_k : (∑' u : ↑(ω.pts ∩ D), z u.1) k = ∑' u : ↑(ω.pts ∩ D), z u.1 k := by
      have := (ω.finite_inter hDb).fintype
      let pk : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) k
      rw [tsum_fintype, tsum_fintype]
      simpa only [pk, PiLp.proj_apply] using map_sum pk (fun b : ↑(ω.pts ∩ D) ↦ z b.1) Finset.univ
    rw [poissonScore_apply, PiLp.sub_apply, hsum_k, hsmul_eq, hto, htsum_eq]
  simp_rw [hscore_k]
  rw [covariance_sub_const_left (hprm.integrable_integral (hf_m i) (hf_int i)),
    covariance_sub_const_right (hprm.integrable_integral (hf_m j) (hf_int j)),
    hprm.covariance_integral (hf_m i) (hf_m j) (hf_int i) (hf_int j) (hf2_int i) (hf2_int j)]
  rw [integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq_integrand : (fun u ↦ (ENNReal.ofReal (expIntensity z β₀ u)).toReal • (f i u * f j u)) =
      D.indicator (fun u ↦ z u i * z u j * expIntensity z β₀ u) := by
    ext u
    by_cases hu : u ∈ D
    · simp only [f, indicator_of_mem hu, smul_eq_mul,
        ENNReal.toReal_ofReal (expIntensity_nonneg z β₀ u)]
      ring
    · simp [f, hu]
  rw [heq_integrand, integral_indicator hDm]

/-- Reduction of the effective degrees of freedom `effectiveDOF H (sandwichCov H V) = p` whenever
`H` is invertible (`IsUnit H.det`, in particular whenever `H.PosDef`) and `V = H` (Section 4.3). -/
theorem effectiveDOF_eq_dim_of_eq {H V : Matrix (Fin p) (Fin p) ℝ}
    (hH : IsUnit H.det) (hVH : V = H) :
    effectiveDOF H (sandwichCov H V) = (p : ℝ) := by
  rw [hVH, effectiveDOF_def, sandwichCov_apply, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv H hH, Matrix.mul_one, Matrix.mul_nonsing_inv H hH,
    Matrix.trace_one, Fintype.card_fin]

/-- Specialization of `effectiveDOF_eq_dim_of_eq` for positive-definite `H` (`H.PosDef`), showing
`cBIC ll N (effectiveDOF H (sandwichCov H H)) = cBIC ll N p` (Section 4.3). -/
theorem effectiveDOF_eq_dim_of_posDef {H V : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosDef) (hVH : V = H) :
    effectiveDOF H (sandwichCov H V) = (p : ℝ) :=
  effectiveDOF_eq_dim_of_eq ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit) hVH

end InformationCriteria

end Papers.arxiv_2305_13470

end
