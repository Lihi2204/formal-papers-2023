module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Giri, Aleksandra Grzesiek,
   Wojciech Żuławiński, S. Sundar, Agnieszka Wyłomańska, "The modified Yule-Walker method for
   multidimensional infinite-variance periodic autoregressive model of order 1",
   arXiv:2308.11293 (v1), https://arxiv.org/abs/2308.11293, DOI:
   https://doi.org/10.1007/s42952-022-00191-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11293.Model
public import PaperLib.Probability.Distributions.MultivariateStable.CovariationProperties

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Modified Yule-Walker Equations and Covariation Estimators for Multivariate $S\alpha S$ PAR(1)

This module formalizes Section 2.2, Section 4, and Appendix B of Giri, Grzesiek, Żuławiński,
Sundar, and Wyłomańska (`arXiv:2308.11293v1`) in Lean with standard Lean axioms. It defines the
stationary empirical normalized auto- and cross-covariation estimators, the discrete spectral
covariation estimator and its identity with spectral covariation for symmetric Dirac spectral
measures, the population normalized covariation matrix and modified Yule-Walker system for causal
multivariate $S\alpha S$ `PAR(1)` processes, the empirical periodic subsample estimators
(`Y-W-CV` and `Y-W-T`), the transpose columnwise linear solver (`SOLUTION_1`), and a concrete
non-degenerate 2D period-2 $S\alpha S$ `PAR(1)` witness.

## Main declarations

- `Papers.arxiv_2308_11293.sampleNormAutoCovariation`,
  `Papers.arxiv_2308_11293.sampleNormCrossCovariation`,
  `Papers.arxiv_2308_11293.sampleNormCrossCovariation_self`,
  `Papers.arxiv_2308_11293.spectralCovariationEstimator`,
  `Papers.arxiv_2308_11293.spectralCovariationEstimator_eq_spectralCovariation`: stationary
  empirical normalized covariations and discrete spectral covariation estimator.
- `Papers.arxiv_2308_11293.popNormCovariationMatrix`,
  `Papers.arxiv_2308_11293.indepFun_noise_par1CausalSolution_past`,
  `Papers.arxiv_2308_11293.integral_noise_mul_sign_par1CausalSolution_eq_zero`,
  `Papers.arxiv_2308_11293.expectation_par1CausalSolution_mul_sign_eq`,
  `Papers.arxiv_2308_11293.popNormCovariationMatrix_yuleWalker`,
  `Papers.arxiv_2308_11293.popTheta_eq_mul_inv_of_isUnit`: population modified Yule-Walker
  equations for causal multivariate $S\alpha S$ `PAR(1)` processes.
- `Papers.arxiv_2308_11293.subsampleStartIndex`,
  `Papers.arxiv_2308_11293.parSampleNormCovariation`,
  `Papers.arxiv_2308_11293.parSampleNormCovariationMatrix`,
  `Papers.arxiv_2308_11293.parSampleNormCovariationMatrix_zero_diag`,
  `Papers.arxiv_2308_11293.ywCovariationEstimator`,
  `Papers.arxiv_2308_11293.ywSpectralEstimator`,
  `Papers.arxiv_2308_11293.ywCovariationEstimator_solves_system`,
  `Papers.arxiv_2308_11293.ywSpectralEstimator_solves_system`,
  `Papers.arxiv_2308_11293.solveTransposeLinearSystem`,
  `Papers.arxiv_2308_11293.solveTransposeLinearSystem_mul_iff`: periodic subsample estimators and
  transpose columnwise linear solver.
- `Papers.arxiv_2308_11293.exists_yule_walker_nondegenerate_witness`: concrete non-degenerate 2D
  period-2 $S\alpha S$ `PAR(1)` witness with strictly positive coordinate scale powers.

## Source correspondence

- `main.tex` (`arXiv:2308.11293v1`): Section 2.2 (lines 198–215,
  Eqs. `(NCV1)`, `(NCV_par)`, `(theo_est_CV)`), Section 4 (lines 327–436, Eqs. `(PAR_eq)`–
  `(system_est1)`), and Appendix B (lines 711–724, Algorithm `SOLUTION_1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology Matrix

namespace Papers.arxiv_2308_11293

/-! ### 1. Stationary Empirical Normalized Covariation and Spectral Estimators -/

section StationaryEstimators

/-- Stationary empirical normalized auto-covariation estimator $\widehat{\mathrm{NCV}}(h)$ at
lag $h \in \mathbb{Z}$ from a trajectory $x(1), \ldots, x(L)$ of length $L$, where
$r = \max(1, 1 + h)$ and $l = \min(L, L + h)$. -/
def sampleNormAutoCovariation (L : ℕ) (x : ℤ → ℝ) (h : ℤ) : ℝ :=
  let r : ℤ := max 1 (1 + h)
  let l : ℤ := min (L : ℤ) ((L : ℤ) + h)
  (∑ t ∈ Finset.Icc r l, x t * Real.sign (x (t - h))) / ∑ t ∈ Finset.Icc r (L : ℤ), |x t|

/-- Definitional expansion of `sampleNormAutoCovariation`. -/
theorem sampleNormAutoCovariation_def (L : ℕ) (x : ℤ → ℝ) (h : ℤ) :
    sampleNormAutoCovariation L x h =
      (∑ t ∈ Finset.Icc (max (1 : ℤ) (1 + h)) (min (L : ℤ) ((L : ℤ) + h)),
        x t * Real.sign (x (t - h))) /
        ∑ t ∈ Finset.Icc (max (1 : ℤ) (1 + h)) (L : ℤ), |x t| := by
  rw [sampleNormAutoCovariation]

/-- Stationary empirical normalized cross-covariation estimator $\widehat{\mathrm{NCV}}_{i,j}(h)$
at lag $h \in \mathbb{Z}$ between components $i$ and $j$ of an $m$-dimensional trajectory
$\mathbf{x}(1), \ldots, \mathbf{x}(L)$ of length $L$. -/
def sampleNormCrossCovariation {m : ℕ} (L : ℕ) (x : Fin m → ℤ → ℝ) (i j : Fin m) (h : ℤ) : ℝ :=
  let r : ℤ := max 1 (1 + h)
  let l : ℤ := min (L : ℤ) ((L : ℤ) + h)
  (∑ t ∈ Finset.Icc r l, x i t * Real.sign (x j (t - h))) / ∑ t ∈ Finset.Icc r (L : ℤ), |x j t|

/-- Definitional expansion of `sampleNormCrossCovariation`. -/
theorem sampleNormCrossCovariation_def {m : ℕ} (L : ℕ) (x : Fin m → ℤ → ℝ)
    (i j : Fin m) (h : ℤ) :
    sampleNormCrossCovariation L x i j h =
      (∑ t ∈ Finset.Icc (max (1 : ℤ) (1 + h)) (min (L : ℤ) ((L : ℤ) + h)),
        x i t * Real.sign (x j (t - h))) /
        ∑ t ∈ Finset.Icc (max (1 : ℤ) (1 + h)) (L : ℤ), |x j t| := by
  rw [sampleNormCrossCovariation]

/-- On identical components `i = j`, `sampleNormCrossCovariation` reduces to
`sampleNormAutoCovariation`. -/
@[simp, grind =]
theorem sampleNormCrossCovariation_self {m : ℕ} (L : ℕ) (x : Fin m → ℤ → ℝ)
    (i : Fin m) (h : ℤ) :
    sampleNormCrossCovariation L x i i h = sampleNormAutoCovariation L (x i) h := by
  rw [sampleNormCrossCovariation_def, sampleNormAutoCovariation_def]

/-- Discrete spectral covariation estimator
$\widehat{\mathrm{CV}}(X_1, X_2) = \sum_{j} s_{1,j} s_{2,j}^{\langle \alpha - 1 \rangle} w_j$
associated with unit-sphere projections `s₁, s₂` and point masses `w`. -/
def spectralCovariationEstimator {κ : Type*} [Fintype κ] (α : ℝ)
    (s₁ s₂ : κ → ℝ) (w : κ → ℝ) : ℝ :=
  ∑ j : κ, s₁ j * signedPower (s₂ j) (α - 1) * w j

/-- Definitional expansion of `spectralCovariationEstimator`. -/
theorem spectralCovariationEstimator_def {κ : Type*} [Fintype κ] (α : ℝ)
    (s₁ s₂ : κ → ℝ) (w : κ → ℝ) :
    spectralCovariationEstimator α s₁ s₂ w =
      ∑ j : κ, s₁ j * signedPower (s₂ j) (α - 1) * w j := by
  rw [spectralCovariationEstimator]

/-- For a symmetric Dirac spectral measure `symmDiracSpectralMeasure w d` placing equal masses
`w j` at antipodal pairs `±d j`, `spectralCovariationEstimator` with antipodal weights
`j ↦ 2 * (w j : ℝ)` equals `spectralCovariation α (symmDiracSpectralMeasure w d) u v`. -/
theorem spectralCovariationEstimator_eq_spectralCovariation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (α : ℝ) (w : κ → ℝ≥0) (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    (u v : EuclideanSpace ℝ ι) :
    spectralCovariationEstimator α (fun j ↦ ⟪u, (d j).1⟫) (fun j ↦ ⟪v, (d j).1⟫)
        (fun j ↦ 2 * (w j : ℝ)) =
      spectralCovariation α (symmDiracSpectralMeasure w d) u v := by
  rw [spectralCovariationEstimator_def, spectralCovariation_def,
    integral_symmDiracSpectralMeasure]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [unitSphereNeg_coe, inner_neg_right, signedPower_neg_left, smul_eq_mul]
  ring

end StationaryEstimators

/-! ### 2. Population Modified Yule-Walker System for Causal PAR(1) Processes -/

section PopulationYuleWalker

/-- Population normalized covariation matrix $\mathbf{NCV}^v(h)$ at season $v \in \mathbb{N}$
and lag $h \in \mathbb{Z}$, with $(r, l)$ entry
$\mathrm{NCV}(X_r(nT + v), X_l(nT + v - h))$. -/
def popNormCovariationMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Measure Ω)
    (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (T : ℕ) (n : ℤ) (v : ℕ) (h : ℤ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r l ↦
    normCovariation P (fun ω ↦ X (n * (T : ℤ) + (v : ℤ)) ω r)
      (fun ω ↦ X (n * (T : ℤ) + (v : ℤ) - h) ω l)

/-- Definitional expansion of `popNormCovariationMatrix`. -/
theorem popNormCovariationMatrix_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Measure Ω)
    (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (T : ℕ) (n : ℤ) (v : ℕ) (h : ℤ) :
    popNormCovariationMatrix P X T n v h =
      Matrix.of fun r l ↦
        normCovariation P (fun ω ↦ X (n * (T : ℤ) + (v : ℤ)) ω r)
          (fun ω ↦ X (n * (T : ℤ) + (v : ℤ) - h) ω l) := by
  rw [popNormCovariationMatrix]

/-- Entrywise evaluation of `popNormCovariationMatrix`. -/
@[simp, grind =]
theorem popNormCovariationMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Measure Ω)
    (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (T : ℕ) (n : ℤ) (v : ℕ) (h : ℤ) (r l : Fin m) :
    popNormCovariationMatrix P X T n v h r l =
      normCovariation P (fun ω ↦ X (n * (T : ℤ) + (v : ℤ)) ω r)
        (fun ω ↦ X (n * (T : ℤ) + (v : ℤ) - h) ω l) := by
  rw [popNormCovariationMatrix_def, Matrix.of_apply]

/-- Independence between the innovation vector $\mathbf{Z}(t)$ and the causal moving-average
state $\mathbf{X}(t - 1) = \sum_{j=0}^\infty g(t - 1, t - j)\mathbf{Z}(t - 1 - j)$. -/
theorem indepFun_noise_par1CausalSolution_past {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z)
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) :
    IndepFun (Z t) (par1CausalSolution Θ Z (t - 1)) P := by
  let _ := (hZ.isMultivariateSAS 0).isProbabilityMeasure
  let Z' : ℤ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ (hZ.isMultivariateSAS k).aemeasurable.mk (Z k)
  have hZ'_meas : ∀ k : ℤ, Measurable (Z' k) :=
    fun k ↦ (hZ.isMultivariateSAS k).aemeasurable.measurable_mk
  have hZ'_ae : ∀ k : ℤ, Z k =ᵐ[P] Z' k :=
    fun k ↦ (hZ.isMultivariateSAS k).aemeasurable.ae_eq_mk
  have hZ'_indep : iIndepFun Z' P := hZ.iIndepFun.congr hZ'_ae
  let S : Set ℤ := {t}
  let Tset : Set ℤ := {k : ℤ | k ≤ t - 1}
  have hdisj : Disjoint S Tset := Set.disjoint_singleton_left.mpr (by simp [Tset])
  have hindep_set :
      IndepFun (fun ω (i : S) ↦ Z' i.1 ω) (fun ω (i : Tset) ↦ Z' i.1 ω) P :=
    hZ'_indep.indepFun_set S Tset hdisj hZ'_meas
  let evalCurr : (S → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) :=
    fun f ↦ f ⟨t, rfl⟩
  let pastSeries : (Tset → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) :=
    fun f ↦ ∑' j : ℕ,
      applyMatrix (parTransition Θ (t - 1) j) (f ⟨t - 1 - (j : ℤ), by simp [Tset]; omega⟩)
  have heval_meas : Measurable evalCurr := measurable_pi_apply (⟨t, rfl⟩ : S)
  have hpast_meas : Measurable pastSeries := by
    refine Measurable.tsum fun j ↦ ?_
    exact (measurable_applyMatrix (parTransition Θ (t - 1) j)).comp
      (measurable_pi_apply (⟨t - 1 - (j : ℤ), by simp [Tset]; omega⟩ : Tset))
  have hindep_Z' : IndepFun (Z' t) (par1CausalSolution Θ Z' (t - 1)) P :=
    hindep_set.comp heval_meas hpast_meas
  have hpast_ae : par1CausalSolution Θ Z' (t - 1) =ᵐ[P] par1CausalSolution Θ Z (t - 1) := by
    have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, Z (t - 1 - (j : ℤ)) ω = Z' (t - 1 - (j : ℤ)) ω :=
      ae_all_iff.mpr fun j ↦ hZ'_ae (t - 1 - (j : ℤ))
    filter_upwards [hall] with ω hω
    simp only [par1CausalSolution_apply]
    exact tsum_congr fun j ↦ by rw [hω j]
  exact hindep_Z'.congr (hZ'_ae t).symm hpast_ae

private lemma integrable_coord_sas {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {W : Ω → EuclideanSpace ℝ (Fin m)} (hW : IsMultivariateSAS P α Γ W)
    (hα : 1 < α) (r : Fin m) :
    Integrable (fun ω ↦ W ω r) P := by
  classical
  exact (hW.integrable_inner hα (EuclideanSpace.single r 1)).congr
    (ae_of_all P fun ω ↦ by simp [EuclideanSpace.inner_single_left])

private lemma integrable_coord_par1CausalSolution {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ)
    (t : ℤ) (r : Fin m) :
    Integrable (fun ω ↦ par1CausalSolution Θ Z t ω r) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ par1CausalSolution Θ Z t ω r) P :=
    ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) r).measurable.comp_aemeasurable
      (aemeasurable_par1CausalSolution P hZ hα habs t)).aestronglyMeasurable
  refine (integrable_par1CausalSolution_norm P hZ hα habs t).mono' hmeas
    (ae_of_all P fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (par1CausalSolution Θ Z t ω) r

private lemma aestronglyMeasurable_sign_par1CausalSolution {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ)
    (t : ℤ) (l : Fin m) :
    AEStronglyMeasurable (fun ω ↦ Real.sign (par1CausalSolution Θ Z t ω l)) P := by
  have hsign : Measurable Real.sign := by
    simpa [signedPower_zero_right] using measurable_signedPower 0
  exact ((hsign.comp (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) l).measurable).comp_aemeasurable
    (aemeasurable_par1CausalSolution P hZ hα habs t)).aestronglyMeasurable

private lemma integrable_mul_sign_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : AEStronglyMeasurable Y P) :
    Integrable (fun ω ↦ X ω * Real.sign (Y ω)) P := by
  have hsign : Measurable Real.sign := by
    simpa [signedPower_zero_right] using measurable_signedPower 0
  have hmeas : AEStronglyMeasurable (fun ω ↦ X ω * Real.sign (Y ω)) P :=
    hX.aestronglyMeasurable.mul
      (hsign.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
  refine hX.abs.mono' hmeas (ae_of_all P fun ω ↦ ?_)
  have hs : |Real.sign (Y ω)| ≤ 1 := by
    rcases Real.sign_apply_eq (Y ω) with h | h | h <;> simp [h]
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hs

/-- Zero cross-moment $\mathbb{E}[Z_r(t)\,\mathrm{sign}(X_l(t - 1))] = 0$ between current
innovation coordinates and past causal signs when $1 < \alpha$. -/
theorem integral_noise_mul_sign_par1CausalSolution_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {P : Measure Ω} {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ)
    (t : ℤ) (r l : Fin m) :
    ∫ ω, Z t ω r * Real.sign (par1CausalSolution Θ Z (t - 1) ω l) ∂P = 0 := by
  classical
  let _ := (hZ.isMultivariateSAS 0).isProbabilityMeasure
  have hsign : Measurable Real.sign := by
    simpa [signedPower_zero_right] using measurable_signedPower 0
  have hindep_coord :
      IndepFun (fun ω ↦ Z t ω r)
        (fun ω ↦ Real.sign (par1CausalSolution Θ Z (t - 1) ω l)) P :=
    (indepFun_noise_par1CausalSolution_past hZ Θ t).comp
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) r).measurable
      (hsign.comp (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) l).measurable)
  have hZr_meas : AEStronglyMeasurable (fun ω ↦ Z t ω r) P :=
    (integrable_coord_sas (hZ.isMultivariateSAS t) hα r).aestronglyMeasurable
  have hS_meas :
      AEStronglyMeasurable (fun ω ↦ Real.sign (par1CausalSolution Θ Z (t - 1) ω l)) P :=
    aestronglyMeasurable_sign_par1CausalSolution P hZ hα habs (t - 1) l
  rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hindep_coord hZr_meas hS_meas]
  have hZr_zero : ∫ ω, Z t ω r ∂P = 0 := by
    have hinner : (fun ω ↦ Z t ω r) = fun ω ↦ ⟪EuclideanSpace.single r 1, Z t ω⟫ :=
      funext fun ω ↦ by simp [EuclideanSpace.inner_single_left]
    rw [hinner, (hZ.isMultivariateSAS t).integral_inner_eq_zero hα (EuclideanSpace.single r 1)]
  rw [hZr_zero, zero_mul]

/-- Preliminary Yule-Walker signed-moment identity (Eq. `(\ref{preliminary_eq})`):
$\mathbb{E}[X_r(nT + v)\,\mathrm{sign}(X_l(nT + v - 1))] =
\sum_{k=1}^m \Theta_{rk}(v)\,\mathbb{E}[X_k(nT + v - 1)\,\mathrm{sign}(X_l(nT + v - 1))]$. -/
theorem expectation_par1CausalSolution_mul_sign_eq {Ω : Type*} [MeasurableSpace Ω] {m T : ℕ}
    {P : Measure Ω} {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (habs : IsAbsSummableTransition Θ) (n : ℤ) (v : ℕ) (r l : Fin m) :
    ∫ ω, par1CausalSolution Θ Z (n * (T : ℤ) + (v : ℤ)) ω r *
        Real.sign (par1CausalSolution Θ Z (n * (T : ℤ) + (v : ℤ) - 1) ω l) ∂P =
      ∑ k : Fin m, Θ (v : ℤ) r k *
        ∫ ω, par1CausalSolution Θ Z (n * (T : ℤ) + (v : ℤ) - 1) ω k *
          Real.sign (par1CausalSolution Θ Z (n * (T : ℤ) + (v : ℤ) - 1) ω l) ∂P := by
  let _ := (hZ.isMultivariateSAS 0).isProbabilityMeasure
  let t : ℤ := n * (T : ℤ) + (v : ℤ)
  have hmodel := isMultivariatePAR1Model_par1CausalSolution P hZ hα hΘ habs
  have hΘv : Θ t = Θ (v : ℤ) := by
    dsimp only [t]; rw [add_comm]; exact hΘ.add_int_mul (v : ℤ) n
  have hXl_meas :
      AEStronglyMeasurable (fun ω ↦ par1CausalSolution Θ Z (t - 1) ω l) P :=
    (integrable_coord_par1CausalSolution P hZ hα habs (t - 1) l).aestronglyMeasurable
  have hterm_int : ∀ k : Fin m,
      Integrable (fun ω ↦ Θ (v : ℤ) r k *
        (par1CausalSolution Θ Z (t - 1) ω k *
          Real.sign (par1CausalSolution Θ Z (t - 1) ω l))) P := fun k ↦
    (integrable_mul_sign_of_integrable
      (integrable_coord_par1CausalSolution P hZ hα habs (t - 1) k) hXl_meas).const_mul _
  have hnoise_int :
      Integrable (fun ω ↦ Z t ω r * Real.sign (par1CausalSolution Θ Z (t - 1) ω l)) P :=
    integrable_mul_sign_of_integrable
      (integrable_coord_sas (hZ.isMultivariateSAS t) hα r) hXl_meas
  have hae :
      (fun ω ↦ par1CausalSolution Θ Z t ω r *
        Real.sign (par1CausalSolution Θ Z (t - 1) ω l)) =ᵐ[P]
      fun ω ↦ (∑ k : Fin m, Θ (v : ℤ) r k *
        (par1CausalSolution Θ Z (t - 1) ω k *
          Real.sign (par1CausalSolution Θ Z (t - 1) ω l))) +
        Z t ω r * Real.sign (par1CausalSolution Θ Z (t - 1) ω l) := by
    filter_upwards [hmodel.2.2.2 t] with ω hω
    have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u r) hω
    simp only [PiLp.add_apply, applyMatrix_apply, hΘv] at hcoord
    rw [hcoord, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  calc
    ∫ ω, par1CausalSolution Θ Z t ω r * Real.sign (par1CausalSolution Θ Z (t - 1) ω l) ∂P
        = ∫ ω, ((∑ k : Fin m, Θ (v : ℤ) r k *
            (par1CausalSolution Θ Z (t - 1) ω k *
              Real.sign (par1CausalSolution Θ Z (t - 1) ω l))) +
            Z t ω r * Real.sign (par1CausalSolution Θ Z (t - 1) ω l)) ∂P :=
          integral_congr_ae hae
    _ = (∫ ω, ∑ k : Fin m, Θ (v : ℤ) r k *
          (par1CausalSolution Θ Z (t - 1) ω k *
            Real.sign (par1CausalSolution Θ Z (t - 1) ω l)) ∂P) +
          ∫ ω, Z t ω r * Real.sign (par1CausalSolution Θ Z (t - 1) ω l) ∂P :=
        integral_add (integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k) hnoise_int
    _ = ∑ k : Fin m, ∫ ω, Θ (v : ℤ) r k *
          (par1CausalSolution Θ Z (t - 1) ω k *
            Real.sign (par1CausalSolution Θ Z (t - 1) ω l)) ∂P := by
        rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k,
          integral_noise_mul_sign_par1CausalSolution_eq_zero hZ hα habs t r l, add_zero]
    _ = ∑ k : Fin m, Θ (v : ℤ) r k *
          ∫ ω, par1CausalSolution Θ Z (t - 1) ω k *
            Real.sign (par1CausalSolution Θ Z (t - 1) ω l) ∂P :=
        Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- **Population modified Yule-Walker matrix equation** (Eq. `(\ref{system})`):
$\mathbf{NCV}^v(1) = \mathbf{\Theta}(v)\,\mathbf{NCV}^{(v-1)}(0)$ for $1 \le v$ whenever the
coordinate scale powers at season $v - 1$ are nonzero. -/
theorem popNormCovariationMatrix_yuleWalker {Ω : Type*} [MeasurableSpace Ω] {m T : ℕ}
    {P : Measure Ω} {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (habs : IsAbsSummableTransition Θ) (n : ℤ) {v : ℕ} (hv : 1 ≤ v)
    (hscale : ∀ l : Fin m,
      stableScalePow P (fun ω ↦ par1CausalSolution Θ Z (n * (T : ℤ) + (v : ℤ) - 1) ω l) ≠ 0) :
    popNormCovariationMatrix P (par1CausalSolution Θ Z) T n v 1 =
      Θ (v : ℤ) * popNormCovariationMatrix P (par1CausalSolution Θ Z) T n (v - 1) 0 := by
  ext r l
  have hv_cast : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := Nat.cast_sub hv
  have hshift : n * (T : ℤ) + ((v - 1 : ℕ) : ℤ) - 0 = n * (T : ℤ) + (v : ℤ) - 1 := by
    rw [hv_cast, sub_zero]; ring
  have hshift0 : n * (T : ℤ) + ((v - 1 : ℕ) : ℤ) = n * (T : ℤ) + (v : ℤ) - 1 := by
    rw [hv_cast]; ring
  have hscale_shift :
      stableScalePow P
        (fun ω ↦ par1CausalSolution Θ Z (n * (T : ℤ) + ((v - 1 : ℕ) : ℤ) - 0) ω l) ≠ 0 := by
    simpa only [hshift] using hscale l
  rw [popNormCovariationMatrix_apply, normCovariation_eq_div_integral_abs (hscale l),
    Matrix.mul_apply, expectation_par1CausalSolution_mul_sign_eq hZ hα hΘ habs n v r l,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [popNormCovariationMatrix_apply, normCovariation_eq_div_integral_abs hscale_shift,
    hshift, hshift0, mul_div_assoc]

/-- Unique matrix recovery $\mathbf{\Theta}(v) = \mathbf{NCV}^v(1)\,(\mathbf{NCV}^{(v-1)}(0))^{-1}$
when $\mathbf{NCV}^{(v-1)}(0)$ is nonsingular. -/
theorem popTheta_eq_mul_inv_of_isUnit {Ω : Type*} [MeasurableSpace Ω] {m T : ℕ}
    {P : Measure Ω} {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (habs : IsAbsSummableTransition Θ) (n : ℤ) {v : ℕ} (hv : 1 ≤ v)
    (hscale : ∀ l : Fin m,
      stableScalePow P (fun ω ↦ par1CausalSolution Θ Z (n * (T : ℤ) + (v : ℤ) - 1) ω l) ≠ 0)
    (hdet : IsUnit (popNormCovariationMatrix P (par1CausalSolution Θ Z) T n (v - 1) 0).det) :
    Θ (v : ℤ) =
      popNormCovariationMatrix P (par1CausalSolution Θ Z) T n v 1 *
        (popNormCovariationMatrix P (par1CausalSolution Θ Z) T n (v - 1) 0)⁻¹ := by
  rw [popNormCovariationMatrix_yuleWalker hZ hα hΘ habs n hv hscale, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

end PopulationYuleWalker

/-! ### 3. Empirical Periodic Subsample Estimators and Transpose Linear Solver -/

section EmpiricalEstimators

/-- Starting period index $n_0$ (Eq. `(\ref{r})`) ensuring $nT + v \ge 1$ and
$nT + v - h \ge 1$: equal to `0` when $v > 0$ and $v - h > 0$, and `1` otherwise. -/
def subsampleStartIndex (v : ℕ) (h : ℤ) : ℕ :=
  if 0 < (v : ℤ) ∧ 0 < (v : ℤ) - h then 0 else 1

/-- Definitional expansion of `subsampleStartIndex`. -/
theorem subsampleStartIndex_def (v : ℕ) (h : ℤ) :
    subsampleStartIndex v h = if 0 < (v : ℤ) ∧ 0 < (v : ℤ) - h then 0 else 1 := by
  rw [subsampleStartIndex]

/-- For `1 ≤ v`, the starting period index for `(v - 1, 0)` coincides with that for `(v, 1)`. -/
theorem subsampleStartIndex_sub_one_zero {v : ℕ} (hv : 1 ≤ v) :
    subsampleStartIndex (v - 1) 0 = subsampleStartIndex v 1 := by
  simp only [subsampleStartIndex_def]
  have hv_cast : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := Nat.cast_sub hv
  have hiff : (0 < ((v - 1 : ℕ) : ℤ) ∧ 0 < ((v - 1 : ℕ) : ℤ) - 0) ↔
      (0 < (v : ℤ) ∧ 0 < (v : ℤ) - 1) := by
    rw [hv_cast]; omega
  by_cases h : 0 < (v : ℤ) ∧ 0 < (v : ℤ) - 1
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hiff.mpr h)),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h (hiff.mp hp)),
      ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)]

/-- Empirical periodic subsample normalized covariation $\widehat{\mathrm{NCV}}_{r,l}^v(h)$
(Eq. `(\ref{NCV_PARm})`) across $N = \lfloor L / T \rfloor$ periods starting from
$n_0 = \mathrm{subsampleStartIndex}(v, h)$. -/
def parSampleNormCovariation {m : ℕ} (L T : ℕ) (x : Fin m → ℤ → ℝ)
    (v : ℕ) (r l : Fin m) (h : ℤ) : ℝ :=
  let n₀ := subsampleStartIndex v h
  (∑ n ∈ Finset.Ico n₀ (L / T),
    x r ((n : ℤ) * (T : ℤ) + (v : ℤ)) *
      Real.sign (x l ((n : ℤ) * (T : ℤ) + (v : ℤ) - h))) /
    ∑ n ∈ Finset.Ico n₀ (L / T), |x l ((n : ℤ) * (T : ℤ) + (v : ℤ) - h)|

/-- Definitional expansion of `parSampleNormCovariation`. -/
theorem parSampleNormCovariation_def {m : ℕ} (L T : ℕ) (x : Fin m → ℤ → ℝ)
    (v : ℕ) (r l : Fin m) (h : ℤ) :
    parSampleNormCovariation L T x v r l h =
      (∑ n ∈ Finset.Ico (subsampleStartIndex v h) (L / T),
        x r ((n : ℤ) * (T : ℤ) + (v : ℤ)) *
          Real.sign (x l ((n : ℤ) * (T : ℤ) + (v : ℤ) - h))) /
        ∑ n ∈ Finset.Ico (subsampleStartIndex v h) (L / T),
          |x l ((n : ℤ) * (T : ℤ) + (v : ℤ) - h)| := by
  rw [parSampleNormCovariation]

/-- Empirical periodic subsample normalized covariation matrix $\widehat{\mathbf{NCV}}^v(h)$
(Eqs. `(\ref{NCV_1})`–`(\ref{NCV_0})`). -/
def parSampleNormCovariationMatrix {m : ℕ} (L T : ℕ) (x : Fin m → ℤ → ℝ)
    (v : ℕ) (h : ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r l ↦ parSampleNormCovariation L T x v r l h

/-- Definitional expansion of `parSampleNormCovariationMatrix`. -/
theorem parSampleNormCovariationMatrix_def {m : ℕ} (L T : ℕ) (x : Fin m → ℤ → ℝ)
    (v : ℕ) (h : ℤ) :
    parSampleNormCovariationMatrix L T x v h =
      Matrix.of fun r l ↦ parSampleNormCovariation L T x v r l h := by
  rw [parSampleNormCovariationMatrix]

/-- Entrywise evaluation of `parSampleNormCovariationMatrix`. -/
@[simp, grind =]
theorem parSampleNormCovariationMatrix_apply {m : ℕ} (L T : ℕ) (x : Fin m → ℤ → ℝ)
    (v : ℕ) (h : ℤ) (r l : Fin m) :
    parSampleNormCovariationMatrix L T x v h r l =
      parSampleNormCovariation L T x v r l h := by
  rw [parSampleNormCovariationMatrix_def, Matrix.of_apply]

/-- Every diagonal entry `(r, r)` of the lag-zero matrix $\widehat{\mathbf{NCV}}^{(v-1)}(0)$
equals `1` whenever its sample denominator is nonzero (Eq. `(\ref{NCV_0})`). -/
theorem parSampleNormCovariationMatrix_zero_diag {m : ℕ} (L T : ℕ) (x : Fin m → ℤ → ℝ)
    (v : ℕ) (r : Fin m)
    (hdenom : ∑ n ∈ Finset.Ico (subsampleStartIndex (v - 1) 0) (L / T),
      |x r ((n : ℤ) * (T : ℤ) + ((v - 1 : ℕ) : ℤ) - 0)| ≠ 0) :
    parSampleNormCovariationMatrix L T x (v - 1) 0 r r = 1 := by
  rw [parSampleNormCovariationMatrix_apply, parSampleNormCovariation_def]
  have hnum :
      (∑ n ∈ Finset.Ico (subsampleStartIndex (v - 1) 0) (L / T),
        x r ((n : ℤ) * (T : ℤ) + ((v - 1 : ℕ) : ℤ)) *
          Real.sign (x r ((n : ℤ) * (T : ℤ) + ((v - 1 : ℕ) : ℤ) - 0))) =
      ∑ n ∈ Finset.Ico (subsampleStartIndex (v - 1) 0) (L / T),
        |x r ((n : ℤ) * (T : ℤ) + ((v - 1 : ℕ) : ℤ) - 0)| := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sub_zero]
    simpa [signedPower_zero_right] using
      mul_signedPower_sub_one one_pos (x r ((n : ℤ) * (T : ℤ) + ((v - 1 : ℕ) : ℤ)))
  rw [hnum, div_self hdenom]

/-- Moment-based Yule-Walker estimator (`Y-W-CV`, Eq. (391)):
$\widehat{\Theta}(v) = \widehat{\mathbf{NCV}}^v(1)\,(\widehat{\mathbf{NCV}}^{(v-1)}(0))^{-1}$. -/
def ywCovariationEstimator {m : ℕ} (L T : ℕ) (x : Fin m → ℤ → ℝ) (v : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  parSampleNormCovariationMatrix L T x v 1 *
    (parSampleNormCovariationMatrix L T x (v - 1) 0)⁻¹

/-- Definitional expansion of `ywCovariationEstimator`. -/
theorem ywCovariationEstimator_def {m : ℕ} (L T : ℕ) (x : Fin m → ℤ → ℝ) (v : ℕ) :
    ywCovariationEstimator L T x v =
      parSampleNormCovariationMatrix L T x v 1 *
        (parSampleNormCovariationMatrix L T x (v - 1) 0)⁻¹ := by
  rw [ywCovariationEstimator]

/-- Spectral-measure-based Yule-Walker estimator (`Y-W-T`, Eq. (429)):
$\widehat{\Theta}(v) = \widehat{\mathbf{CV}}^v(1)\,(\widehat{\mathbf{CV}}^{(v-1)}(0))^{-1}$. -/
def ywSpectralEstimator {m : ℕ}
    (cvLag1 cvLag0 : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  cvLag1 * cvLag0⁻¹

/-- Definitional expansion of `ywSpectralEstimator`. -/
theorem ywSpectralEstimator_def {m : ℕ}
    (cvLag1 cvLag0 : Matrix (Fin m) (Fin m) ℝ) :
    ywSpectralEstimator cvLag1 cvLag0 = cvLag1 * cvLag0⁻¹ := by
  rw [ywSpectralEstimator]

/-- When $\widehat{\mathbf{NCV}}^{(v-1)}(0)$ is nonsingular, `ywCovariationEstimator` solves
the empirical Yule-Walker system $\widehat{\Theta}(v)\,\widehat{\mathbf{NCV}}^{(v-1)}(0) =
\widehat{\mathbf{NCV}}^v(1)$ (Eq. `(\ref{system_est})`). -/
theorem ywCovariationEstimator_solves_system {m : ℕ} (L T : ℕ) (x : Fin m → ℤ → ℝ) (v : ℕ)
    (hdet : IsUnit (parSampleNormCovariationMatrix L T x (v - 1) 0).det) :
    ywCovariationEstimator L T x v * parSampleNormCovariationMatrix L T x (v - 1) 0 =
      parSampleNormCovariationMatrix L T x v 1 := by
  rw [ywCovariationEstimator_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- When $\widehat{\mathbf{CV}}^{(v-1)}(0)$ is nonsingular, `ywSpectralEstimator` solves
the spectral Yule-Walker system $\widehat{\Theta}(v)\,\widehat{\mathbf{CV}}^{(v-1)}(0) =
\widehat{\mathbf{CV}}^v(1)$ (Eq. `(\ref{system_est1})`). -/
theorem ywSpectralEstimator_solves_system {m : ℕ}
    (cvLag1 cvLag0 : Matrix (Fin m) (Fin m) ℝ) (hdet : IsUnit cvLag0.det) :
    ywSpectralEstimator cvLag1 cvLag0 * cvLag0 = cvLag1 := by
  rw [ywSpectralEstimator_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Transpose columnwise matrix reconstruction (`SOLUTION_1`, Algorithm `\ref{alg:BICGSTAB}`):
assembles a matrix whose `j`-th column is `solCol · j` and returns its transpose
`Matrix.of fun i j ↦ solCol j i`. -/
def solveTransposeLinearSystem {m : ℕ} (solCol : Fin m → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ solCol j i

/-- Definitional expansion of `solveTransposeLinearSystem`. -/
theorem solveTransposeLinearSystem_def {m : ℕ} (solCol : Fin m → Fin m → ℝ) :
    solveTransposeLinearSystem solCol = Matrix.of fun i j ↦ solCol j i := by
  rw [solveTransposeLinearSystem]

/-- Entrywise evaluation of `solveTransposeLinearSystem`. -/
@[simp, grind =]
theorem solveTransposeLinearSystem_apply {m : ℕ} (solCol : Fin m → Fin m → ℝ) (i j : Fin m) :
    solveTransposeLinearSystem solCol i j = solCol j i := by
  rw [solveTransposeLinearSystem_def, Matrix.of_apply]

/-- Characterization of `SOLUTION_1` (Algorithm `\ref{alg:BICGSTAB}`): for any matrices `A, B`
(singular or nonsingular), `solveTransposeLinearSystem solCol * A = B` holds if and only if each
column `fun i ↦ solCol i j` solves the transposed system `Aᵀ *ᵥ (fun i ↦ solCol i j) =
fun i ↦ Bᵀ i j`. -/
theorem solveTransposeLinearSystem_mul_iff {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (solCol : Fin m → Fin m → ℝ) :
    solveTransposeLinearSystem solCol * A = B ↔
      ∀ j : Fin m, Aᵀ *ᵥ (fun i ↦ solCol i j) = fun i ↦ Bᵀ i j := by
  constructor
  · intro hmul j
    ext l
    have hij := congrFun (congrFun hmul j) l
    simpa only [Matrix.mul_apply, solveTransposeLinearSystem_apply, Matrix.mulVec,
      Matrix.transpose_apply, dotProduct, mul_comm] using hij
  · intro hcol
    ext j l
    have hj := congrFun (hcol j) l
    simpa only [Matrix.mul_apply, solveTransposeLinearSystem_apply, Matrix.mulVec,
      Matrix.transpose_apply, dotProduct, mul_comm] using hj

end EmpiricalEstimators

/-! ### 4. Concrete Non-Degenerate Yule-Walker Witness -/

section Witness

private noncomputable def witnessDiagTheta : ℤ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.diagonal ![1 / 2, 1 / 3]

private lemma isPeriodicFn_witnessDiagTheta : IsPeriodicFn 2 witnessDiagTheta :=
  ⟨by norm_num, fun _ ↦ rfl⟩

private lemma witnessDiagTheta_offDiag (s : ℤ) (r l : Fin 2) (hrl : r ≠ l) :
    witnessDiagTheta s r l = 0 := by
  simp [witnessDiagTheta, Matrix.diagonal_apply_ne _ hrl]

private lemma isAbsSummableTransition_witnessDiagTheta :
    IsAbsSummableTransition witnessDiagTheta := by
  rw [isAbsSummableTransition_diagonal_iff isPeriodicFn_witnessDiagTheta witnessDiagTheta_offDiag]
  intro r
  fin_cases r <;>
    norm_num [diagPeriodProd_def, Fin.prod_univ_two, witnessDiagTheta, Matrix.diagonal_apply_eq]

private lemma witnessDiagTheta_parTransition_coord (t : ℤ) (j : ℕ)
    (v : EuclideanSpace ℝ (Fin 2)) (l : Fin 2) :
    applyMatrix (parTransition witnessDiagTheta t j) v l =
      ((![(1 / 2 : ℝ), 1 / 3] l) ^ j) * v l := by
  rw [applyMatrix_apply, Finset.sum_eq_single l]
  · rw [parTransition_diagonal_eq witnessDiagTheta_offDiag t j l]
    simp [witnessDiagTheta, Matrix.diagonal_apply_eq, Finset.prod_const]
  · intro k _ hkl
    rw [parTransition_diagonal_ne witnessDiagTheta_offDiag t j hkl.symm, zero_mul]
  · intro hl; exact False.elim (hl (Finset.mem_univ l))

/-- Concrete 2-dimensional period-2 $S\alpha S$ `PAR(1)` witness ($\alpha = 3 / 2$,
$\Theta(t) = \mathrm{diag}(1/2, 1/3)$) establishing that the causal solution has strictly positive
coordinate scale powers `0 < stableScalePow P (fun ω ↦ X (n * 2 + v - 1) ω l)` at every time
and satisfies the population modified Yule-Walker equation `popNormCovariationMatrix_yuleWalker`
with non-degenerate denominators. -/
theorem exists_yule_walker_nondegenerate_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (Z X : ℤ → Ω → EuclideanSpace ℝ (Fin 2)) (Θ : ℤ → Matrix (Fin 2) (Fin 2) ℝ),
      IsPeriodicFn 2 Θ ∧ IsAbsSummableTransition Θ ∧
      IsMultivariatePAR1Model P (3 / 2) Γ Z 2 Θ X ∧
      (∀ (n : ℤ) (v : ℕ) (l : Fin 2),
        0 < stableScalePow P (fun ω ↦ X (n * 2 + (v : ℤ) - 1) ω l)) ∧
      (∀ (n : ℤ) (v : ℕ), 1 ≤ v →
        popNormCovariationMatrix P X 2 n v 1 =
          Θ (v : ℤ) * popNormCovariationMatrix P X 2 n (v - 1) 0) := by
  classical
  let α : ℝ := 3 / 2
  have hα0 : 0 < α := by norm_num
  have hα1 : 1 < α := by norm_num
  have hα2 : α ≤ 2 := by norm_num
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]; simp [e₀]
  have he₁ : e₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]; simp [e₁]
  let d : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ![⟨e₀, he₀⟩, ⟨e₁, he₁⟩]
  let w : Fin 2 → ℝ≥0 := fun _ ↦ 1
  let Γ := symmDiracSpectralMeasure w d
  let μ : Measure (Fin 2 → ℝ) := symmDiracStableProductMeasure α w
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_symmDiracStableProductMeasure hα0 hα2 w
  let P : Measure (ℤ → Fin 2 → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ μ)
  let Z : ℤ → (ℤ → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ symmDiracStableVector d (ω t)
  have hIndep : iIndepFun Z P := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℤ ↦ μ) (X := fun _ : ℤ ↦ symmDiracStableVector d)
    fun _ ↦ measurable_symmDiracStableVector d
  have hLaw : ∀ t : ℤ, IsMultivariateSAS P α Γ (Z t) := fun t ↦ by
    have hμ := isMultivariateSAS_symmDirac hα0 hα2 w d
    rw [isMultivariateSAS_iff]
    refine ⟨inferInstance, hα0, hα2, hμ.isSymmetricSpectralMeasure,
      ((measurable_symmDiracStableVector d).comp (measurable_pi_apply t)).aemeasurable, fun θ ↦ ?_⟩
    have hmap : P.map (Z t) = μ.map (symmDiracStableVector d) := by
      have hcomp : Z t = symmDiracStableVector d ∘ fun ω : ℤ → Fin 2 → ℝ ↦ ω t := rfl
      rw [hcomp, ← Measure.map_map (measurable_symmDiracStableVector d) (measurable_pi_apply t),
        Measure.infinitePi_map_eval]
    rw [hmap, hμ.charFun_eq]
  have hNoise : IsMultivariatePARNoise P α Γ Z :=
    ⟨hα0, hα2, isSymmetricSpectralMeasure_symmDiracSpectralMeasure w d, hIndep, hLaw⟩
  let X := par1CausalSolution witnessDiagTheta Z
  have hModel : IsMultivariatePAR1Model P α Γ Z 2 witnessDiagTheta X :=
    isMultivariatePAR1Model_par1CausalSolution P hNoise hα1
      isPeriodicFn_witnessDiagTheta isAbsSummableTransition_witnessDiagTheta
  have hscale_all : ∀ (t : ℤ) (l : Fin 2), 0 < stableScalePow P (fun ω ↦ X t ω l) := by
    intro t l
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    have hr_pos : 0 < r l := by fin_cases l <;> norm_num [r]
    have hr_lt_one : r l < 1 := by fin_cases l <;> norm_num [r]
    let q : ℝ := (r l) ^ α
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hr_pos α
    have hq_lt_one : q < 1 := Real.rpow_lt_one hr_pos.le hr_lt_one hα0
    let Y : ℕ → (ℤ → Fin 2 → ℝ) → ℝ := fun j ω ↦ (r l) ^ j * Z (t - (j : ℤ)) ω l
    have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦
      measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) l).measurable.comp
        ((measurable_symmDiracStableVector d).comp (measurable_pi_apply (t - (j : ℤ)))))
    have hY_indep : iIndepFun Y P := by
      have hinj : Function.Injective (fun j : ℕ ↦ t - (j : ℤ)) :=
        fun _ _ hab ↦ Nat.cast_injective (sub_right_injective hab)
      exact (hIndep.precomp hinj).comp
        (fun j (v : EuclideanSpace ℝ (Fin 2)) ↦ (r l) ^ j * v l)
        fun j ↦ measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) l).measurable
    have hspec_e : spectralScaleExponent α Γ (EuclideanSpace.single l 1) = 2 := by
      rw [spectralScaleExponent_symmDiracSpectralMeasure, Fin.sum_univ_two]
      fin_cases l <;>
        simp [w, d, e₀, e₁, EuclideanSpace.inner_single_left, Real.zero_rpow hα0.ne']
    have hY_cf : ∀ j : ℕ,
        charFun (P.map (Y j)) 1 = ((Real.exp (-(2 * q ^ j)) : ℝ) : ℂ) := fun j ↦ by
      have hinner : Y j = fun ω ↦ ⟪((r l) ^ j) • EuclideanSpace.single l 1, Z (t - (j : ℤ)) ω⟫ :=
        funext fun ω ↦ by
          simp [Y, inner_smul_left, EuclideanSpace.inner_single_left]
      rw [hinner, (hLaw (t - (j : ℤ))).charFun_inner _ 1]
      congr 2
      rw [spectralScaleExponent_smul, hspec_e, abs_one, Real.one_rpow, one_mul,
        abs_of_nonneg (pow_nonneg hr_pos.le j), ← Real.rpow_natCast (r l) j,
        ← Real.rpow_mul hr_pos.le, mul_comm (j : ℝ) α, Real.rpow_mul hr_pos.le,
        Real.rpow_natCast]
      dsimp only [q]; ring
    let SN : ℕ → (ℤ → Fin 2 → ℝ) → ℝ := fun N ω ↦ ∑ j ∈ Finset.range N, Y j ω
    have hSN_cf : ∀ N : ℕ,
        charFun (P.map (SN N)) 1 =
          ((Real.exp (-(2 * ∑ j ∈ Finset.range N, q ^ j)) : ℝ) : ℂ) := fun N ↦ by
      have hprod := congrFun
        ((hY_indep.restrict (Finset.range N)).charFun_map_fun_finsetSum_eq_prod
          fun j _ ↦ (hY_meas j).aemeasurable) 1
      simp only [Finset.prod_apply] at hprod
      rw [hprod]
      simp_rw [hY_cf]
      rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hSN_lim : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ SN N ω) atTop (𝓝 (X t ω l)) := by
      filter_upwards [ae_summable_par1CausalSolution P hNoise hα1
        isAbsSummableTransition_witnessDiagTheta t] with ω hω
      have hcoord_tend : Tendsto
          (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
            applyMatrix (parTransition witnessDiagTheta t j) (Z (t - (j : ℤ)) ω)) l)
          atTop (𝓝 (X t ω l)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) l).tendsto (X t ω)).comp
          hω.of_norm.hasSum.tendsto_sum_nat
      refine hcoord_tend.congr fun N ↦ ?_
      dsimp only [SN, Y]
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, PiLp.add_apply, ih,
          witnessDiagTheta_parTransition_coord]
    have hcf_tend : Tendsto (fun N : ℕ ↦ charFun (P.map (SN N)) 1) atTop
        (𝓝 (charFun (P.map (fun ω ↦ X t ω l)) 1)) := by
      have hX_meas : AEMeasurable (fun ω ↦ X t ω l) P :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) l).measurable.comp_aemeasurable
          (aemeasurable_par1CausalSolution P hNoise hα1
            isAbsSummableTransition_witnessDiagTheta t)
      have hSN_meas : ∀ N : ℕ, AEMeasurable (SN N) P := fun N ↦
        (Finset.measurable_sum (Finset.range N) fun j _ ↦ hY_meas j).aemeasurable
      have hlim_exp : ∀ᵐ ω ∂P,
          Tendsto (fun N : ℕ ↦ Complex.exp ((SN N ω : ℂ) * Complex.I)) atTop
            (𝓝 (Complex.exp ((X t ω l : ℂ) * Complex.I))) := by
        filter_upwards [hSN_lim] with ω hω
        exact ((Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).tendsto (X t ω l)).comp hω
      have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ ((Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).measurable.comp_aemeasurable
          (hSN_meas N)).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun N ↦ ae_of_all P fun ω ↦ by
          dsimp only [Function.comp_def, Pi.mul_apply]
          rw [Complex.norm_exp_ofReal_mul_I])
        hlim_exp
      have h1 : (fun N : ℕ ↦ ∫ ω, Complex.exp ((SN N ω : ℂ) * Complex.I) ∂P) =
          fun N : ℕ ↦ charFun (P.map (SN N)) 1 := funext fun N ↦ by
        rw [charFun_apply_real, integral_map (hSN_meas N) (by fun_prop)]
        simp [mul_comm]
      have h2 : (∫ ω, Complex.exp ((X t ω l : ℂ) * Complex.I) ∂P) =
          charFun (P.map (fun ω ↦ X t ω l)) 1 := by
        rw [charFun_apply_real, integral_map hX_meas (by fun_prop)]
        simp [mul_comm]
      simpa only [Function.comp_def, Pi.mul_apply, h1, h2] using hdom
    have hre_tend : Tendsto
        (fun N : ℕ ↦ Real.exp (-(2 * ∑ j ∈ Finset.range N, q ^ j))) atTop
        (𝓝 ((charFun (P.map (fun ω ↦ X t ω l)) 1).re)) := by
      have hre := (Complex.continuous_re.tendsto _).comp hcf_tend
      refine hre.congr fun N ↦ ?_
      dsimp only [Function.comp_def]
      rw [hSN_cf N, Complex.ofReal_re]
    have hlow : Real.exp (-(2 * (1 - q)⁻¹)) ≤ (charFun (P.map (fun ω ↦ X t ω l)) 1).re := by
      refine ge_of_tendsto hre_tend (Eventually.of_forall fun N ↦ ?_)
      refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ zero_le_two))
      rw [← tsum_geometric_of_lt_one hq_pos.le hq_lt_one]
      exact (summable_geometric_of_lt_one hq_pos.le hq_lt_one).sum_le_tsum (Finset.range N)
        fun _ _ ↦ pow_nonneg hq_pos.le _
    have hhigh : (charFun (P.map (fun ω ↦ X t ω l)) 1).re ≤ Real.exp (-2) := by
      refine le_of_tendsto hre_tend (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range N, q ^ j := by
        have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
        simpa using Finset.single_le_sum (f := fun j : ℕ ↦ q ^ j)
          (fun _ _ ↦ pow_nonneg hq_pos.le _) hmem
      linarith
    have hre_pos : 0 < (charFun (P.map (fun ω ↦ X t ω l)) 1).re :=
      lt_of_lt_of_le (Real.exp_pos _) hlow
    have hre_lt_one : (charFun (P.map (fun ω ↦ X t ω l)) 1).re < 1 :=
      lt_of_le_of_lt hhigh (Real.exp_lt_one_iff.mpr (by norm_num))
    rw [stableScalePow_def, Left.neg_pos_iff]
    exact Real.log_neg hre_pos hre_lt_one
  refine ⟨ℤ → Fin 2 → ℝ, inferInstance, P, Γ, Z, X, witnessDiagTheta,
    isPeriodicFn_witnessDiagTheta, isAbsSummableTransition_witnessDiagTheta, hModel,
    fun n v l ↦ hscale_all (n * 2 + (v : ℤ) - 1) l,
    fun n v hv ↦ popNormCovariationMatrix_yuleWalker hNoise hα1
      isPeriodicFn_witnessDiagTheta isAbsSummableTransition_witnessDiagTheta n hv
      fun l ↦ (hscale_all (n * 2 + (v : ℤ) - 1) l).ne'⟩

end Witness

end Papers.arxiv_2308_11293
