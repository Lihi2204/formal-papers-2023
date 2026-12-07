module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Detection in
   Human-sensor Systems under Quantum Prospect Theory using Bayesian Persuasion Frameworks",
   arXiv:2303.11566 (v2), https://arxiv.org/abs/2303.11566. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11566.Model
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real Hilbert Space Formalization of the Quantum Prospect Theory Model

This module formalizes Sections 2–3 of Hu and Zhu (`arXiv:2303.11566v2`) directly over **real**
Hilbert spaces (`InnerProductSpace ℝ H` and `H_C ⊗[ℝ] H_I`) with real perception coefficients
`a : S → K → ℝ`, matching the literal scalar-field specification in `main.tex:176`
("$\mathcal{H}$: the Hilbert space (over the set of real numbers $\mathbb{R}$)") and `main.tex:287`
("$a^1_{sk} \in \mathbb{R}$"). See `Papers/arxiv_2303_11566/RealExamples.lean` for Section 4
real-Hilbert witnesses, Gaussian mixed prospect states, and Proposition 1 counterexamples.

## Main declarations

- Real prospect states and discrete/continuous mixed density operators: `prospectStateReal`,
  `prospectStateReal_eq_tmul_sum`, `norm_prospectStateReal_eq_one`, `mixedProspectStateReal`,
  `isPositive_mixedProspectStateReal`, `trace_mixedProspectStateReal_eq_one`,
  `integralMixedProspectStateReal`, `isPositive_integralMixedProspectStateReal`,
  `trace_integralMixedProspectStateReal_eq_one`.
- Real posteriors, Born rates, interference, and weighted risk: `posteriorNormalReal`,
  `posteriorAbnormalReal`, `falseAlarmRateReal`, `detectionRateReal`, `falseAlarmRateReal_mem_Icc`,
  `detectionRateReal_mem_Icc`, `falseAlarmRateReal_integralMixedProspectStateReal`,
  `detectionRateReal_integralMixedProspectStateReal`, `decisionProbReal`, `utilityFactorReal`,
  `attractionFactorReal`, `attractionFactorReal_eq_sum_offDiag`,
  `sure_thing_principle_of_attractionFactorReal_eq_zero`,
  `decisionProbReal_mem_Icc_of_attractionFactorReal_eq_zero`,
  `attractionFactorReal_ne_zero_of_notMem_Icc`, `humanWeightedRiskReal`,
  `IsOptimalReceiverMeasurementReal`, `IsBayesianPersuasionSolutionReal`.
- Real QLRT projector and Proposition 1 optimality: `likelihoodDiffReal`, `qlrtSubspaceReal`,
  `qlrtProjectorReal`, `qlrtProjectorReal_eq_sum_rankOne`, `quantum_neyman_pearson_ineq_real`,
  `helstrom_bayes_risk_le_real`, `qlrt_optimal_matched_detection_real`,
  `qlrt_optimal_power_weight_real`, `linearOptimalThresholdReal`,
  `qlrt_optimal_linear_weight_real`, `isOptimalReceiverMeasurementReal_qlrtProjectorReal_linear`,
  `isOptimalReceiverMeasurementReal_zero_linear`, `antitone_falseAlarmRateReal_qlrtProjectorReal`,
  `antitoneOn_detectionRateReal_qlrtProjectorReal`.
-/

public section

namespace Papers.arxiv_2303_11566

open scoped InnerProductSpace TensorProduct

section RealProspectStates

variable {H_C H_I : Type*} [NormedAddCommGroup H_C] [InnerProductSpace ℝ H_C]
  [NormedAddCommGroup H_I] [InnerProductSpace ℝ H_I]

/-- Real-Hilbert-space entangled composite prospect state
$|\Phi_s\rangle = \sum_k a_{sk} (|\psi^s\rangle \otimes |\varphi_k\rangle)$ with
$a_{sk} \in \mathbb{R}$ (`main.tex:176, 203, 287`). -/
noncomputable def prospectStateReal {S K : Type*} [Fintype K]
    (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℝ) (s : S) : H_C ⊗[ℝ] H_I :=
  ∑ k, a s k • (ψ s ⊗ₜ[ℝ] φ k)

/-- Unfolding identity for `prospectStateReal`. -/
lemma prospectStateReal_def {S K : Type*} [Fintype K]
    (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℝ) (s : S) :
    prospectStateReal ψ φ a s = ∑ k, a s k • (ψ s ⊗ₜ[ℝ] φ k) := (rfl)

/-- Tensor-factorized form $|\Phi_s\rangle = |\psi^s\rangle \otimes \sum_k a_{sk} |\varphi_k\rangle$
over $\mathbb{R}$. -/
theorem prospectStateReal_eq_tmul_sum {S K : Type*} [Fintype K]
    (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℝ) (s : S) :
    prospectStateReal ψ φ a s = ψ s ⊗ₜ[ℝ] (∑ k, a s k • φ k) := by
  rw [prospectStateReal_def, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (TensorProduct.tmul_smul _ _ _).symm

/-- A real prospect state $|\Phi_s\rangle$ has unit norm when $\|\psi^s\| = 1$,
$\{|\varphi_k\rangle\}$ is orthonormal, and $\sum_k a_{sk}^2 = 1$. -/
theorem norm_prospectStateReal_eq_one {S K : Type*} [Fintype K]
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℝ} (s : S)
    (hψ : ‖ψ s‖ = 1) (hφ : Orthonormal ℝ φ) (ha : ∑ k, (a s k) ^ 2 = 1) :
    ‖prospectStateReal ψ φ a s‖ = 1 := by
  have hnorm_sq : ‖prospectStateReal ψ φ a s‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, prospectStateReal_eq_tmul_sum, TensorProduct.inner_tmul,
      real_inner_self_eq_norm_sq, hψ, one_pow, one_mul, hφ.inner_sum]
    simpa [sq] using ha
  nlinarith [norm_nonneg (prospectStateReal ψ φ a s)]

/-- Real-Hilbert-space discrete mixed prospect operator
$\tilde{\rho} = \sum_s f(s) |\Phi_s\rangle\langle\Phi_s|$. -/
noncomputable def mixedProspectStateReal {S K : Type*} [Fintype S] [Fintype K]
    (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℝ) :
    (H_C ⊗[ℝ] H_I) →ₗ[ℝ] (H_C ⊗[ℝ] H_I) :=
  ∑ s, f s • (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
    (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →ₗ[ℝ] (H_C ⊗[ℝ] H_I))

/-- Unfolding identity for `mixedProspectStateReal`. -/
lemma mixedProspectStateReal_def {S K : Type*} [Fintype S] [Fintype K]
    (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℝ) :
    mixedProspectStateReal f ψ φ a = ∑ s, f s • (InnerProductSpace.rankOne ℝ
      (prospectStateReal ψ φ a s) (prospectStateReal ψ φ a s) :
      (H_C ⊗[ℝ] H_I) →ₗ[ℝ] (H_C ⊗[ℝ] H_I)) := (rfl)

private lemma isPositive_smul_rankOne_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) (u : E) :
    (c • (InnerProductSpace.rankOne ℝ u u : E →ₗ[ℝ] E)).IsPositive := by
  have hr : (InnerProductSpace.rankOne ℝ u u : E →ₗ[ℝ] E).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self u)
  refine (LinearMap.isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hr.isSymmetric x y]
  · simp only [LinearMap.smul_apply, real_inner_smul_left]
    exact mul_nonneg hc (hr.inner_nonneg_left x)

private lemma trace_rankOne_self_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E) :
    LinearMap.trace ℝ E (InnerProductSpace.rankOne ℝ u u : E →ₗ[ℝ] E) = ‖u‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, real_inner_smul_right]
  have hsum : ∑ i, ⟪u, b i⟫_ℝ * ⟪b i, u⟫_ℝ = ∑ i, ‖⟪b i, u⟫_ℝ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm u (b i), Real.norm_eq_abs, sq_abs, sq]
  rw [hsum, b.sum_sq_norm_inner_right u]

/-- Positivity of `mixedProspectStateReal` for nonnegative signal distributions. -/
theorem isPositive_mixedProspectStateReal {S K : Type*} [Fintype S] [Fintype K]
    {f : S → ℝ} (hf : IsDiscreteDist f) (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℝ) :
    (mixedProspectStateReal f ψ φ a).IsPositive := by
  rw [mixedProspectStateReal_def]
  refine (LinearMap.isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun s _ ↦
      (isPositive_smul_rankOne_real (hf.nonneg s) (prospectStateReal ψ φ a s)).isSymmetric x y
  · rw [LinearMap.sum_apply, sum_inner]
    exact Finset.sum_nonneg fun s _ ↦
      (isPositive_smul_rankOne_real (hf.nonneg s) (prospectStateReal ψ φ a s)).inner_nonneg_left x

/-- Unit trace of `mixedProspectStateReal` under normalized component states. -/
theorem trace_mixedProspectStateReal_eq_one [FiniteDimensional ℝ H_C] [FiniteDimensional ℝ H_I]
    {S K : Type*} [Fintype S] [Fintype K]
    {f : S → ℝ} {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℝ}
    (hf : IsDiscreteDist f) (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℝ φ)
    (ha : ∀ s, ∑ k, (a s k) ^ 2 = 1) :
    LinearMap.trace ℝ (H_C ⊗[ℝ] H_I) (mixedProspectStateReal f ψ φ a) = 1 := by
  rw [mixedProspectStateReal_def, map_sum]
  simp_rw [map_smul, trace_rankOne_self_real,
    norm_prospectStateReal_eq_one _ (hψ _) hφ (ha _), one_pow, smul_eq_mul, mul_one,
    hf.sum_eq_one]

/-- Real-Hilbert-space continuous-signal mixed prospect density operator
$\tilde{\rho} = \int f(s) |\Phi_s\rangle\langle\Phi_s| \, d\mu(s)$. -/
noncomputable def integralMixedProspectStateReal
    {S K : Type*} [MeasurableSpace S] [Fintype K] (μ : MeasureTheory.Measure S)
    (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℝ) :
    (H_C ⊗[ℝ] H_I) →ₗ[ℝ] (H_C ⊗[ℝ] H_I) :=
  (∫ s, f s • (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
    (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I)) ∂μ).toLinearMap

/-- Unfolding identity for `integralMixedProspectStateReal`. -/
lemma integralMixedProspectStateReal_def
    {S K : Type*} [MeasurableSpace S] [Fintype K] (μ : MeasureTheory.Measure S)
    (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℝ) :
    integralMixedProspectStateReal μ f ψ φ a =
      (∫ s, f s • (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
        (prospectStateReal ψ φ a s) :
        (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I)) ∂μ).toLinearMap := (rfl)

private noncomputable def realProspectIntegrand
    {S K : Type*} [Fintype K] (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℝ) :
    S → (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I) :=
  fun s ↦ f s •
    InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s) (prospectStateReal ψ φ a s)

private lemma integrable_smul_rankOne_prospectStateReal
    {S K : Type*} [MeasurableSpace S] [Fintype K] {μ : MeasureTheory.Measure S} {f : S → ℝ}
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℝ}
    (hf : IsProbDensity μ f)
    (hR_meas : MeasureTheory.AEStronglyMeasurable
      (fun s ↦ (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
        (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I))) μ)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℝ φ) (ha : ∀ s, ∑ k, (a s k) ^ 2 = 1) :
    MeasureTheory.Integrable (realProspectIntegrand f ψ φ a) μ := by
  have hf_int : MeasureTheory.Integrable f μ := by
    by_contra hnot
    have h0 := MeasureTheory.integral_undef hnot
    linarith [hf.integral_eq_one]
  refine hf_int.mono (hf_int.aestronglyMeasurable.smul hR_meas)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hu := norm_prospectStateReal_eq_one s (hψ s) hφ (ha s)
  have hR : ‖(InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
      (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      change ‖⟪prospectStateReal ψ φ a s, x⟫_ℝ • prospectStateReal ψ φ a s‖ ≤ 1 * ‖x‖
      rw [norm_smul, hu, mul_one]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hu, one_mul])
  simpa [realProspectIntegrand, norm_smul] using mul_le_mul_of_nonneg_left hR (norm_nonneg (f s))

/-- Positivity of `integralMixedProspectStateReal`. -/
theorem isPositive_integralMixedProspectStateReal
    [FiniteDimensional ℝ H_C] [FiniteDimensional ℝ H_I]
    {S K : Type*} [MeasurableSpace S] [Fintype K] {μ : MeasureTheory.Measure S} {f : S → ℝ}
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℝ}
    (hf : IsProbDensity μ f)
    (hR_meas : MeasureTheory.AEStronglyMeasurable
      (fun s ↦ (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
        (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I))) μ)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℝ φ) (ha : ∀ s, ∑ k, (a s k) ^ 2 = 1) :
    (integralMixedProspectStateReal μ f ψ φ a).IsPositive := by
  have : CompleteSpace (H_C ⊗[ℝ] H_I) := FiniteDimensional.completeSpace ℝ _
  have hG_int : MeasureTheory.Integrable (realProspectIntegrand f ψ φ a) μ :=
    integrable_smul_rankOne_prospectStateReal hf hR_meas hψ hφ ha
  have hGx : ∀ x, MeasureTheory.Integrable (fun s ↦ realProspectIntegrand f ψ φ a s x) μ :=
    fun x ↦ (ContinuousLinearMap.apply ℝ (H_C ⊗[ℝ] H_I) x).integrable_comp hG_int
  have hsym : (∫ s, realProspectIntegrand f ψ φ a s ∂μ).toLinearMap.IsSymmetric := fun x y ↦ by
    change ⟪(∫ s, realProspectIntegrand f ψ φ a s ∂μ) x, y⟫_ℝ =
      ⟪x, (∫ s, realProspectIntegrand f ψ φ a s ∂μ) y⟫_ℝ
    rw [ContinuousLinearMap.integral_apply hG_int x, ContinuousLinearMap.integral_apply hG_int y,
      real_inner_comm y _, ← integral_inner (hGx x) y, ← integral_inner (hGx y) x]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [real_inner_comm (realProspectIntegrand f ψ φ a s x) y]
    simp only [realProspectIntegrand, FunLike.coe_smul, Pi.smul_apply,
      InnerProductSpace.rankOne_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x (prospectStateReal ψ φ a s)]
    ring
  rw [integralMixedProspectStateReal_def]
  change ((∫ s, realProspectIntegrand f ψ φ a s ∂μ).toLinearMap).IsPositive
  refine (LinearMap.isPositive_iff _).mpr ⟨hsym, fun x ↦ ?_⟩
  rw [hsym x x]
  change 0 ≤ ⟪x, (∫ s, realProspectIntegrand f ψ φ a s ∂μ) x⟫_ℝ
  rw [ContinuousLinearMap.integral_apply hG_int x, ← integral_inner (hGx x) x]
  have hint : (fun s ↦ ⟪x, realProspectIntegrand f ψ φ a s x⟫_ℝ) =
      fun s ↦ f s * (⟪prospectStateReal ψ φ a s, x⟫_ℝ) ^ 2 := by
    ext s
    simp only [realProspectIntegrand, FunLike.coe_smul, Pi.smul_apply,
      InnerProductSpace.rankOne_apply, real_inner_smul_right,
      real_inner_comm x (prospectStateReal ψ φ a s)]
    ring
  rw [hint]
  exact MeasureTheory.integral_nonneg_of_ae
    (hf.ae_nonneg.mono fun s hs ↦ mul_nonneg hs (sq_nonneg _))

/-- Unit trace of `integralMixedProspectStateReal` under normalized component states. -/
theorem trace_integralMixedProspectStateReal_eq_one
    [FiniteDimensional ℝ H_C] [FiniteDimensional ℝ H_I]
    {S K : Type*} [MeasurableSpace S] [Fintype K] {μ : MeasureTheory.Measure S} {f : S → ℝ}
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℝ}
    (hf : IsProbDensity μ f)
    (hR_meas : MeasureTheory.AEStronglyMeasurable
      (fun s ↦ (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
        (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I))) μ)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℝ φ) (ha : ∀ s, ∑ k, (a s k) ^ 2 = 1) :
    LinearMap.trace ℝ (H_C ⊗[ℝ] H_I) (integralMixedProspectStateReal μ f ψ φ a) = 1 := by
  have : CompleteSpace (H_C ⊗[ℝ] H_I) := FiniteDimensional.completeSpace ℝ _
  have hG_int : MeasureTheory.Integrable (realProspectIntegrand f ψ φ a) μ :=
    integrable_smul_rankOne_prospectStateReal hf hR_meas hψ hφ ha
  have hGx : ∀ x, MeasureTheory.Integrable (fun s ↦ realProspectIntegrand f ψ φ a s x) μ :=
    fun x ↦ (ContinuousLinearMap.apply ℝ (H_C ⊗[ℝ] H_I) x).integrable_comp hG_int
  let b := stdOrthonormalBasis ℝ (H_C ⊗[ℝ] H_I)
  have hint : ∀ i, MeasureTheory.Integrable
      (fun s ↦ ⟪b i, realProspectIntegrand f ψ φ a s (b i)⟫_ℝ) μ := fun i ↦
    (innerSL ℝ (b i)).integrable_comp (hGx (b i))
  rw [integralMixedProspectStateReal_def, LinearMap.trace_eq_sum_inner _ b,
    Finset.sum_congr rfl fun i _ ↦ by
      change ⟪b i, (∫ s, realProspectIntegrand f ψ φ a s ∂μ) (b i)⟫_ℝ =
        ∫ s, ⟪b i, realProspectIntegrand f ψ φ a s (b i)⟫_ℝ ∂μ
      rw [ContinuousLinearMap.integral_apply hG_int (b i), ← integral_inner (hGx (b i)) (b i)],
    ← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hsum : (fun s ↦ ∑ i, ⟪b i, realProspectIntegrand f ψ φ a s (b i)⟫_ℝ) = f := by
    ext s
    change ∑ i, ⟪b i, (realProspectIntegrand f ψ φ a s).toLinearMap (b i)⟫_ℝ = f s
    rw [← LinearMap.trace_eq_sum_inner (realProspectIntegrand f ψ φ a s).toLinearMap b]
    dsimp [realProspectIntegrand]
    rw [map_smul, trace_rankOne_self_real,
      norm_prospectStateReal_eq_one s (hψ s) hφ (ha s), one_pow, smul_eq_mul, mul_one]
  rw [hsum, hf.integral_eq_one]

end RealProspectStates

section RealPosteriorsAndRisk

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Real quantum Bayes posterior belief $p(H_0 \mid \Phi)$. -/
noncomputable def posteriorNormalReal (ρ₀ ρ₁ : H →ₗ[ℝ] H) (p₀ p₁ : ℝ) (Φ : H) : ℝ :=
  (p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ) / (p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ)

/-- Unfolding identity for `posteriorNormalReal`. -/
lemma posteriorNormalReal_def (ρ₀ ρ₁ : H →ₗ[ℝ] H) (p₀ p₁ : ℝ) (Φ : H) :
    posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ =
      (p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ) / (p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ) := (rfl)

/-- Real quantum Bayes posterior belief $p(H_1 \mid \Phi)$. -/
noncomputable def posteriorAbnormalReal (ρ₀ ρ₁ : H →ₗ[ℝ] H) (p₀ p₁ : ℝ) (Φ : H) : ℝ :=
  (p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ) / (p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ)

/-- Unfolding identity for `posteriorAbnormalReal`. -/
lemma posteriorAbnormalReal_def (ρ₀ ρ₁ : H →ₗ[ℝ] H) (p₀ p₁ : ℝ) (Φ : H) :
    posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ =
      (p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ) / (p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ) := (rfl)

/-- Normalization $p(H_0 \mid \Phi) + p(H_1 \mid \Phi) = 1$ over $\mathbb{R}$. -/
theorem posteriorNormalReal_add_posteriorAbnormalReal_eq_one
    (ρ₀ ρ₁ : H →ₗ[ℝ] H) (p₀ p₁ : ℝ) (Φ : H)
    (hden : p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ ≠ 0) :
    posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ + posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ = 1 := by
  rw [posteriorNormalReal_def, posteriorAbnormalReal_def, ← add_div, div_self hden]

private lemma posteriorNormalReal_mem_Icc {ρ₀ ρ₁ : H →ₗ[ℝ] H}
    (hρ₀ : ρ₀.IsPositive) (hρ₁ : ρ₁.IsPositive) {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (Φ : H) (hden : 0 < p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ) :
    posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ ∈ Set.Icc 0 1 := by
  have h0 : 0 ≤ p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ := mul_nonneg hp₀ (hρ₀.inner_nonneg_right Φ)
  have h1 : 0 ≤ p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ := mul_nonneg hp₁ (hρ₁.inner_nonneg_right Φ)
  exact ⟨div_nonneg h0 hden.le, (div_le_one hden).mpr (by linarith)⟩

private lemma posteriorAbnormalReal_mem_Icc {ρ₀ ρ₁ : H →ₗ[ℝ] H}
    (hρ₀ : ρ₀.IsPositive) (hρ₁ : ρ₁.IsPositive) {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (Φ : H) (hden : 0 < p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ) :
    posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ ∈ Set.Icc 0 1 := by
  have h0 : 0 ≤ p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ := mul_nonneg hp₀ (hρ₀.inner_nonneg_right Φ)
  have h1 : 0 ≤ p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ := mul_nonneg hp₁ (hρ₁.inner_nonneg_right Φ)
  exact ⟨div_nonneg h1 hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- Real false alarm probability $P_F = \mathrm{Tr}(P \rho_0)$ on a finite-dimensional Hilbert
space. -/
noncomputable def falseAlarmRateReal [FiniteDimensional ℝ H] (ρ₀ P : H →ₗ[ℝ] H) : ℝ :=
  ∑ i, ⟪stdOrthonormalBasis ℝ H i, (P * ρ₀) (stdOrthonormalBasis ℝ H i)⟫_ℝ

/-- Unfolding identity for `falseAlarmRateReal`. -/
lemma falseAlarmRateReal_def [FiniteDimensional ℝ H] (ρ₀ P : H →ₗ[ℝ] H) :
    falseAlarmRateReal ρ₀ P = LinearMap.trace ℝ H (P * ρ₀) := by
  rw [falseAlarmRateReal, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ H)]

/-- Real detection probability $P_D = \mathrm{Tr}(P \rho_1)$ on a finite-dimensional Hilbert
space. -/
noncomputable def detectionRateReal [FiniteDimensional ℝ H] (ρ₁ P : H →ₗ[ℝ] H) : ℝ :=
  ∑ i, ⟪stdOrthonormalBasis ℝ H i, (P * ρ₁) (stdOrthonormalBasis ℝ H i)⟫_ℝ

/-- Unfolding identity for `detectionRateReal`. -/
lemma detectionRateReal_def [FiniteDimensional ℝ H] (ρ₁ P : H →ₗ[ℝ] H) :
    detectionRateReal ρ₁ P = LinearMap.trace ℝ H (P * ρ₁) := by
  rw [detectionRateReal, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ H)]

/-- Real conditional action probability
$\mathbb{P}(a = 1 \mid \Phi) = \langle \Phi, P \Phi \rangle$. -/
noncomputable def decisionProbReal (P : H →ₗ[ℝ] H) (Φ : H) : ℝ := ⟪Φ, P Φ⟫_ℝ

/-- Unfolding identity for `decisionProbReal`. -/
lemma decisionProbReal_def (P : H →ₗ[ℝ] H) (Φ : H) : decisionProbReal P Φ = ⟪Φ, P Φ⟫_ℝ := (rfl)

/-- Real classical utility factor $g = \sum_k \langle \Phi_k, P \Phi_k \rangle$. -/
noncomputable def utilityFactorReal {K : Type*} [Fintype K] (P : H →ₗ[ℝ] H) (Φk : K → H) : ℝ :=
  ∑ k, ⟪Φk k, P (Φk k)⟫_ℝ

/-- Unfolding identity for `utilityFactorReal`. -/
lemma utilityFactorReal_def {K : Type*} [Fintype K] (P : H →ₗ[ℝ] H) (Φk : K → H) :
    utilityFactorReal P Φk = ∑ k, ⟪Φk k, P (Φk k)⟫_ℝ := (rfl)

/-- Real quantum interference / attraction factor $q = \mathbb{P}(a = 1 \mid \Phi) - g$. -/
noncomputable def attractionFactorReal {K : Type*} [Fintype K] (P : H →ₗ[ℝ] H) (Φ : H)
    (Φk : K → H) : ℝ := decisionProbReal P Φ - utilityFactorReal P Φk

/-- Unfolding identity for `attractionFactorReal`. -/
lemma attractionFactorReal_def {K : Type*} [Fintype K] (P : H →ₗ[ℝ] H) (Φ : H) (Φk : K → H) :
    attractionFactorReal P Φ Φk = decisionProbReal P Φ - utilityFactorReal P Φk := (rfl)

/-- Exact real quantum prospect decomposition $\mathbb{P}(a = 1 \mid \Phi) = g + q$. -/
theorem decisionProbReal_eq_utilityFactorReal_add_attractionFactorReal
    {K : Type*} [Fintype K] (P : H →ₗ[ℝ] H) (Φ : H) (Φk : K → H) :
    decisionProbReal P Φ = utilityFactorReal P Φk + attractionFactorReal P Φ Φk := by
  rw [attractionFactorReal_def]; ring

/-- Real sure-thing principle: vanishing attraction factor $q = 0$ yields
$\mathbb{P}(a = 1 \mid \Phi) = g$. -/
theorem sure_thing_principle_of_attractionFactorReal_eq_zero {K : Type*} [Fintype K]
    (P : H →ₗ[ℝ] H) (Φ : H) (Φk : K → H) (hq : attractionFactorReal P Φ Φk = 0) :
    decisionProbReal P Φ = utilityFactorReal P Φk := by
  rw [decisionProbReal_eq_utilityFactorReal_add_attractionFactorReal P Φ Φk, hq, add_zero]

/-- Real off-diagonal cross-coherence formula for `attractionFactorReal P (∑ k, Φk k) Φk`. -/
theorem attractionFactorReal_eq_sum_offDiag {K : Type*} [Fintype K] [DecidableEq K]
    (P : H →ₗ[ℝ] H) (Φk : K → H) :
    attractionFactorReal P (∑ k, Φk k) Φk =
      ∑ k, ∑ j ∈ Finset.univ.erase k, ⟪Φk k, P (Φk j)⟫_ℝ := by
  rw [attractionFactorReal_def, decisionProbReal_def, utilityFactorReal_def, map_sum, sum_inner]
  have hrow : ∀ k : K, ⟪Φk k, ∑ j, P (Φk j)⟫_ℝ = ⟪Φk k, P (Φk k)⟫_ℝ +
      ∑ j ∈ Finset.univ.erase k, ⟪Φk k, P (Φk j)⟫_ℝ := fun k ↦ by
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp_rw [hrow, Finset.sum_add_distrib]
  ring

/-- Real classical utility factor of scaled components $c_k |e_k\rangle$:
$g = \sum_k c_k^2 \, \mathbb{P}(a = 1 \mid e_k)$. -/
theorem utilityFactorReal_eq_sum_sq_mul_decisionProbReal {K : Type*} [Fintype K]
    (P : H →ₗ[ℝ] H) (c : K → ℝ) (e : K → H) :
    utilityFactorReal P (fun k ↦ c k • e k) = ∑ k, (c k) ^ 2 * decisionProbReal P (e k) := by
  rw [utilityFactorReal_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
    decisionProbReal_def]

/-- Convex combination bound for `utilityFactorReal`: when $\sum_k c_k^2 = 1$ and each component
decision probability lies in $[a, b]$, the utility factor also lies in $[a, b]$. -/
theorem utilityFactorReal_mem_Icc_of_sq_sum_eq_one {K : Type*} [Fintype K]
    (P : H →ₗ[ℝ] H) {c : K → ℝ} {e : K → H} {a b : ℝ}
    (hc : ∑ k, (c k) ^ 2 = 1) (hmem : ∀ k, decisionProbReal P (e k) ∈ Set.Icc a b) :
    utilityFactorReal P (fun k ↦ c k • e k) ∈ Set.Icc a b := by
  rw [utilityFactorReal_eq_sum_sq_mul_decisionProbReal]
  constructor
  · calc
      a = (∑ k, (c k) ^ 2) * a := by rw [hc, one_mul]
      _ = ∑ k, (c k) ^ 2 * a := Finset.sum_mul _ _ _
      _ ≤ ∑ k, (c k) ^ 2 * decisionProbReal P (e k) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hmem k).1 (sq_nonneg _)
  · calc
      ∑ k, (c k) ^ 2 * decisionProbReal P (e k) ≤ ∑ k, (c k) ^ 2 * b :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hmem k).2 (sq_nonneg _)
      _ = (∑ k, (c k) ^ 2) * b := (Finset.sum_mul _ _ _).symm
      _ = b := by rw [hc, one_mul]

/-- When the real attraction factor vanishes and $\sum_k c_k^2 = 1$, $\mathbb{P}(a = 1 \mid \Phi)$
lies in $[a, b]$ whenever each $\mathbb{P}(a = 1 \mid e_k) \in [a, b]$. -/
theorem decisionProbReal_mem_Icc_of_attractionFactorReal_eq_zero {K : Type*} [Fintype K]
    {P : H →ₗ[ℝ] H} {Φ : H} {c : K → ℝ} {e : K → H} {a b : ℝ}
    (hq : attractionFactorReal P Φ (fun k ↦ c k • e k) = 0)
    (hc : ∑ k, (c k) ^ 2 = 1) (hmem : ∀ k, decisionProbReal P (e k) ∈ Set.Icc a b) :
    decisionProbReal P Φ ∈ Set.Icc a b := by
  rw [sure_thing_principle_of_attractionFactorReal_eq_zero P Φ _ hq]
  exact utilityFactorReal_mem_Icc_of_sq_sum_eq_one P hc hmem

/-- Contrapositive real sure-thing violation: if $\mathbb{P}(a = 1 \mid \Phi) \notin [a, b]$ while
$\sum_k c_k^2 = 1$ and each $\mathbb{P}(a = 1 \mid e_k) \in [a, b]$, then the attraction factor is
nonzero. -/
theorem attractionFactorReal_ne_zero_of_notMem_Icc {K : Type*} [Fintype K]
    {P : H →ₗ[ℝ] H} {Φ : H} {c : K → ℝ} {e : K → H} {a b : ℝ}
    (hc : ∑ k, (c k) ^ 2 = 1) (hmem : ∀ k, decisionProbReal P (e k) ∈ Set.Icc a b)
    (hnot : decisionProbReal P Φ ∉ Set.Icc a b) :
    attractionFactorReal P Φ (fun k ↦ c k • e k) ≠ 0 := fun hq ↦
  hnot (decisionProbReal_mem_Icc_of_attractionFactorReal_eq_zero hq hc hmem)

private lemma trace_mul_nonneg_of_isPositive_real [FiniteDimensional ℝ H]
    {A B : H →ₗ[ℝ] H} (hA : A.IsPositive) (hB : B.IsPositive) :
    0 ≤ LinearMap.trace ℝ H (A * B) := by
  let b := hB.isSymmetric.eigenvectorBasis rfl
  let η := hB.isSymmetric.eigenvalues rfl
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [mul_apply_eq_comp, hB.isSymmetric.apply_eigenvectorBasis rfl i, map_smul,
    real_inner_smul_right]
  have hη : 0 ≤ η i := by
    have h0 := hB.inner_nonneg_right (b i)
    rw [hB.isSymmetric.apply_eigenvectorBasis rfl i, real_inner_smul_right,
      b.inner_eq_ite i i] at h0
    simpa using h0
  exact mul_nonneg hη (hA.inner_nonneg_right (b i))

/-- Boundedness $P_F \in [0, 1]$ for any real density operator and quantum effect. -/
theorem falseAlarmRateReal_mem_Icc [FiniteDimensional ℝ H] {ρ₀ P : H →ₗ[ℝ] H}
    (hρ₀ : ρ₀.IsPositive) (htr₀ : LinearMap.trace ℝ H ρ₀ = 1)
    (hP₀ : P.IsPositive) (hP₁ : (1 - P).IsPositive) :
    falseAlarmRateReal ρ₀ P ∈ Set.Icc 0 1 := by
  rw [falseAlarmRateReal_def]
  refine ⟨trace_mul_nonneg_of_isPositive_real hP₀ hρ₀, ?_⟩
  have hnonneg := trace_mul_nonneg_of_isPositive_real hP₁ hρ₀
  rw [sub_mul, one_mul, map_sub, htr₀] at hnonneg
  linarith

/-- Boundedness $P_D \in [0, 1]$ for any real density operator and quantum effect. -/
theorem detectionRateReal_mem_Icc [FiniteDimensional ℝ H] {ρ₁ P : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsPositive) (htr₁ : LinearMap.trace ℝ H ρ₁ = 1)
    (hP₀ : P.IsPositive) (hP₁ : (1 - P).IsPositive) :
    detectionRateReal ρ₁ P ∈ Set.Icc 0 1 :=
  falseAlarmRateReal_mem_Icc hρ₁ htr₁ hP₀ hP₁

/-- Real-Hilbert-space prospect-weighted risk objective (`main.tex`, Eq. (5)) on a
finite-dimensional Hilbert space. -/
noncomputable def humanWeightedRiskReal [FiniteDimensional ℝ H] (w : ℝ → ℝ)
    (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ) (ρ₁ ρ₀ P : H →ₗ[ℝ] H) (p₀ p₁ : ℝ) (Φ : H) : ℝ :=
  w (posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ * falseAlarmRateReal ρ₀ P) * u₀₁ +
    w (posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ * detectionRateReal ρ₁ P) * u₁₁ +
    w (posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ * (1 - falseAlarmRateReal ρ₀ P)) * u₀₀ +
    w (posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ * (1 - detectionRateReal ρ₁ P)) * u₁₀

/-- Unfolding identity for `humanWeightedRiskReal`. -/
lemma humanWeightedRiskReal_def [FiniteDimensional ℝ H] (w : ℝ → ℝ) (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ)
    (ρ₁ ρ₀ P : H →ₗ[ℝ] H) (p₀ p₁ : ℝ) (Φ : H) :
    humanWeightedRiskReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P p₀ p₁ Φ =
      w (posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ * falseAlarmRateReal ρ₀ P) * u₀₁ +
        w (posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ * detectionRateReal ρ₁ P) * u₁₁ +
        w (posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ * (1 - falseAlarmRateReal ρ₀ P)) * u₀₀ +
        w (posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ * (1 - detectionRateReal ρ₁ P)) * u₁₀ := (rfl)

private lemma mul_mem_Icc_real {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    a * b ∈ Set.Icc 0 1 := ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

private lemma one_sub_mem_Icc_real {a : ℝ} (ha : a ∈ Set.Icc 0 1) : 1 - a ∈ Set.Icc 0 1 :=
  ⟨by linarith [ha.2], by linarith [ha.1]⟩

/-- Dominance monotonicity of `humanWeightedRiskReal`. -/
theorem humanWeightedRiskReal_mono [FiniteDimensional ℝ H] {w : ℝ → ℝ}
    (hw : MonotoneOn w (Set.Icc 0 1))
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {ρ₁ ρ₀ P₁ P₂ : H →ₗ[ℝ] H} {p₀ p₁ : ℝ} {Φ : H}
    (hq₀ : posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ ∈ Set.Icc 0 1)
    (hq₁ : posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ ∈ Set.Icc 0 1)
    (hPF₁ : falseAlarmRateReal ρ₀ P₁ ∈ Set.Icc 0 1)
    (hPF₂ : falseAlarmRateReal ρ₀ P₂ ∈ Set.Icc 0 1)
    (hPD₁ : detectionRateReal ρ₁ P₁ ∈ Set.Icc 0 1)
    (hPD₂ : detectionRateReal ρ₁ P₂ ∈ Set.Icc 0 1)
    (hPF : falseAlarmRateReal ρ₀ P₁ ≤ falseAlarmRateReal ρ₀ P₂)
    (hPD : detectionRateReal ρ₁ P₂ ≤ detectionRateReal ρ₁ P₁) :
    humanWeightedRiskReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P₁ p₀ p₁ Φ ≤
      humanWeightedRiskReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P₂ p₀ p₁ Φ := by
  set q₀ := posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ
  set q₁ := posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ
  rw [humanWeightedRiskReal_def, humanWeightedRiskReal_def]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (hw (mul_mem_Icc_real hq₀ hPF₁) (mul_mem_Icc_real hq₀ hPF₂)
      (mul_le_mul_of_nonneg_left hPF hq₀.1)) hu₀₁.le)
    (mul_le_mul_of_nonpos_right (hw (mul_mem_Icc_real hq₁ hPD₂) (mul_mem_Icc_real hq₁ hPD₁)
      (mul_le_mul_of_nonneg_left hPD hq₁.1)) hu₁₁.le))
    (mul_le_mul_of_nonpos_right (hw (mul_mem_Icc_real hq₀ (one_sub_mem_Icc_real hPF₂))
      (mul_mem_Icc_real hq₀ (one_sub_mem_Icc_real hPF₁))
      (mul_le_mul_of_nonneg_left (by linarith) hq₀.1)) hu₀₀.le))
    (mul_le_mul_of_nonneg_right (hw (mul_mem_Icc_real hq₁ (one_sub_mem_Icc_real hPD₁))
      (mul_mem_Icc_real hq₁ (one_sub_mem_Icc_real hPD₂))
      (mul_le_mul_of_nonneg_left (by linarith) hq₁.1)) hu₁₀.le)

/-- Real-Hilbert-space follower optimality predicate for the human receiver on a
finite-dimensional Hilbert space, requiring strictly positive Bayes evidence
$p_0 \langle\Phi, \rho_0 \Phi\rangle + p_1 \langle\Phi, \rho_1 \Phi\rangle > 0$. -/
@[expose] def IsOptimalReceiverMeasurementReal [FiniteDimensional ℝ H] (w : ℝ → ℝ)
    (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ) (ρ₁ ρ₀ P_star : H →ₗ[ℝ] H) (p₀ p₁ : ℝ) (Φ : H) : Prop :=
  0 < p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ ∧
    P_star.IsPositive ∧ (1 - P_star).IsPositive ∧ ∀ P : H →ₗ[ℝ] H, P.IsPositive →
      (1 - P).IsPositive → humanWeightedRiskReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P_star p₀ p₁ Φ ≤
        humanWeightedRiskReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P p₀ p₁ Φ

/-- Unfolding characterization of `IsOptimalReceiverMeasurementReal`. -/
@[grind =] lemma isOptimalReceiverMeasurementReal_iff [FiniteDimensional ℝ H] (w : ℝ → ℝ)
    (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ) (ρ₁ ρ₀ P_star : H →ₗ[ℝ] H) (p₀ p₁ : ℝ) (Φ : H) :
    IsOptimalReceiverMeasurementReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P_star p₀ p₁ Φ ↔
      0 < p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ ∧
        P_star.IsPositive ∧ (1 - P_star).IsPositive ∧ ∀ P : H →ₗ[ℝ] H, P.IsPositive →
          (1 - P).IsPositive → humanWeightedRiskReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P_star p₀ p₁ Φ ≤
            humanWeightedRiskReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P p₀ p₁ Φ := Iff.rfl

/-- Real-Hilbert-space sender–receiver Bayesian persuasion Stackelberg equilibrium on a
finite-dimensional Hilbert space. -/
@[expose] def IsBayesianPersuasionSolutionReal [FiniteDimensional ℝ H]
    (V : (H →ₗ[ℝ] H) → (H →ₗ[ℝ] H) → (H →ₗ[ℝ] H) → ℝ) (w : ℝ → ℝ)
    (u₀₀ u₀₁ u₁₀ u₁₁ p₀ p₁ : ℝ) (Φ : H) (ρ₁_star ρ₀_star P_star : H →ₗ[ℝ] H) : Prop :=
  (ρ₁_star.IsPositive ∧ LinearMap.trace ℝ H ρ₁_star = 1) ∧
    (ρ₀_star.IsPositive ∧ LinearMap.trace ℝ H ρ₀_star = 1) ∧
    IsOptimalReceiverMeasurementReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁_star ρ₀_star P_star p₀ p₁ Φ ∧
    ∀ ρ₁ ρ₀ P : H →ₗ[ℝ] H, (ρ₁.IsPositive ∧ LinearMap.trace ℝ H ρ₁ = 1) →
      (ρ₀.IsPositive ∧ LinearMap.trace ℝ H ρ₀ = 1) →
      IsOptimalReceiverMeasurementReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P p₀ p₁ Φ →
      V ρ₁ ρ₀ P ≤ V ρ₁_star ρ₀_star P_star

/-- Unfolding characterization of `IsBayesianPersuasionSolutionReal`. -/
@[grind =] lemma isBayesianPersuasionSolutionReal_iff [FiniteDimensional ℝ H]
    (V : (H →ₗ[ℝ] H) → (H →ₗ[ℝ] H) → (H →ₗ[ℝ] H) → ℝ) (w : ℝ → ℝ)
    (u₀₀ u₀₁ u₁₀ u₁₁ p₀ p₁ : ℝ) (Φ : H) (ρ₁_star ρ₀_star P_star : H →ₗ[ℝ] H) :
    IsBayesianPersuasionSolutionReal V w u₀₀ u₀₁ u₁₀ u₁₁ p₀ p₁ Φ ρ₁_star ρ₀_star P_star ↔
      (ρ₁_star.IsPositive ∧ LinearMap.trace ℝ H ρ₁_star = 1) ∧
        (ρ₀_star.IsPositive ∧ LinearMap.trace ℝ H ρ₀_star = 1) ∧
        IsOptimalReceiverMeasurementReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁_star ρ₀_star P_star p₀ p₁ Φ ∧
        ∀ ρ₁ ρ₀ P : H →ₗ[ℝ] H, (ρ₁.IsPositive ∧ LinearMap.trace ℝ H ρ₁ = 1) →
          (ρ₀.IsPositive ∧ LinearMap.trace ℝ H ρ₀ = 1) →
          IsOptimalReceiverMeasurementReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P p₀ p₁ Φ →
          V ρ₁ ρ₀ P ≤ V ρ₁_star ρ₀_star P_star := Iff.rfl

end RealPosteriorsAndRisk

section RealTensorRates

variable {H_C H_I : Type*} [NormedAddCommGroup H_C] [InnerProductSpace ℝ H_C]
  [NormedAddCommGroup H_I] [InnerProductSpace ℝ H_I]

/-- False alarm rate of a real continuous-signal mixed prospect state. -/
theorem falseAlarmRateReal_integralMixedProspectStateReal
    [FiniteDimensional ℝ H_C] [FiniteDimensional ℝ H_I]
    {S K : Type*} [MeasurableSpace S] [Fintype K] {μ : MeasureTheory.Measure S} {f : S → ℝ}
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℝ}
    (hf : IsProbDensity μ f)
    (hR_meas : MeasureTheory.AEStronglyMeasurable
      (fun s ↦ (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
        (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I))) μ)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℝ φ) (ha : ∀ s, ∑ k, (a s k) ^ 2 = 1)
    (P : (H_C ⊗[ℝ] H_I) →ₗ[ℝ] (H_C ⊗[ℝ] H_I)) :
    falseAlarmRateReal (integralMixedProspectStateReal μ f ψ φ a) P =
      ∫ s, f s * decisionProbReal P (prospectStateReal ψ φ a s) ∂μ := by
  have : CompleteSpace (H_C ⊗[ℝ] H_I) := FiniteDimensional.completeSpace ℝ _
  have : CompleteSpace ((H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I)) := FiniteDimensional.completeSpace ℝ _
  have hG_int : MeasureTheory.Integrable (realProspectIntegrand f ψ φ a) μ :=
    integrable_smul_rankOne_prospectStateReal hf hR_meas hψ hφ ha
  let Llin : ((H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I)) →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ LinearMap.trace ℝ (H_C ⊗[ℝ] H_I) (P * A.toLinearMap)
      map_add' := fun A B ↦ by
        simp only [ContinuousLinearMap.toLinearMap_add, mul_add, map_add]
      map_smul' := fun c A ↦ by
        simp only [ContinuousLinearMap.toLinearMap_smul, mul_smul_comm, map_smul,
          RingHom.id_apply] }
  let L : ((H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap Llin
  rw [falseAlarmRateReal_def, integralMixedProspectStateReal_def]
  change L (∫ s, realProspectIntegrand f ψ φ a s ∂μ) =
    ∫ s, f s * decisionProbReal P (prospectStateReal ψ φ a s) ∂μ
  rw [← L.integral_comp_comm hG_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  change LinearMap.trace ℝ (H_C ⊗[ℝ] H_I)
    (P * (realProspectIntegrand f ψ φ a s : (H_C ⊗[ℝ] H_I) →ₗ[ℝ] (H_C ⊗[ℝ] H_I))) =
    f s * decisionProbReal P (prospectStateReal ψ φ a s)
  rw [show (realProspectIntegrand f ψ φ a s : (H_C ⊗[ℝ] H_I) →ₗ[ℝ] (H_C ⊗[ℝ] H_I)) =
      f s • (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
        (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →ₗ[ℝ] (H_C ⊗[ℝ] H_I)) from rfl,
    mul_smul_comm, map_smul, smul_eq_mul]
  congr 1
  let u := prospectStateReal ψ φ a s
  have htr : LinearMap.trace ℝ (H_C ⊗[ℝ] H_I)
      (P * (InnerProductSpace.rankOne ℝ u u : (H_C ⊗[ℝ] H_I) →ₗ[ℝ] (H_C ⊗[ℝ] H_I))) =
      ⟪u, P u⟫_ℝ := by
    let b := stdOrthonormalBasis ℝ (H_C ⊗[ℝ] H_I)
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      map_smul, real_inner_smul_right]
    have hsum : ∑ i, ⟪u, b i⟫_ℝ * ⟪b i, P u⟫_ℝ = ⟪∑ i, ⟪b i, u⟫_ℝ • b i, P u⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm u (b i)]
    rw [hsum, b.sum_repr' u]
  exact htr

/-- Detection rate of a real continuous-signal mixed prospect state. -/
theorem detectionRateReal_integralMixedProspectStateReal
    [FiniteDimensional ℝ H_C] [FiniteDimensional ℝ H_I]
    {S K : Type*} [MeasurableSpace S] [Fintype K] {μ : MeasureTheory.Measure S} {f : S → ℝ}
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℝ}
    (hf : IsProbDensity μ f)
    (hR_meas : MeasureTheory.AEStronglyMeasurable
      (fun s ↦ (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
        (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I))) μ)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℝ φ) (ha : ∀ s, ∑ k, (a s k) ^ 2 = 1)
    (P : (H_C ⊗[ℝ] H_I) →ₗ[ℝ] (H_C ⊗[ℝ] H_I)) :
    detectionRateReal (integralMixedProspectStateReal μ f ψ φ a) P =
      ∫ s, f s * decisionProbReal P (prospectStateReal ψ φ a s) ∂μ :=
  falseAlarmRateReal_integralMixedProspectStateReal hf hR_meas hψ hφ ha P

end RealTensorRates

section RealQLRT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Real likelihood difference operator $D(\tau) = \rho_1 - \tau \rho_0$. -/
noncomputable def likelihoodDiffReal (ρ₁ ρ₀ : H →ₗ[ℝ] H) (τ : ℝ) : H →ₗ[ℝ] H :=
  ρ₁ - τ • ρ₀

/-- Unfolding identity for `likelihoodDiffReal`. -/
lemma likelihoodDiffReal_def (ρ₁ ρ₀ : H →ₗ[ℝ] H) (τ : ℝ) :
    likelihoodDiffReal ρ₁ ρ₀ τ = ρ₁ - τ • ρ₀ := (rfl)

/-- `likelihoodDiffReal ρ₁ ρ₀ τ` is symmetric whenever `ρ₁` and `ρ₀` are symmetric. -/
theorem isSymmetric_likelihoodDiffReal {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    (likelihoodDiffReal ρ₁ ρ₀ τ).IsSymmetric := by
  intro x y
  rw [likelihoodDiffReal_def, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, hρ₁ x y, hρ₀ x y]

variable [FiniteDimensional ℝ H]

/-- Real positive spectral subspace
$\mathcal{H}_+(\tau) = \mathrm{span}\{|\eta_j\rangle : \eta_j > 0\}$ of $\rho_1 - \tau \rho_0$. -/
noncomputable def qlrtSubspaceReal {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) : Submodule ℝ H :=
  (isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ).positiveSpectralSubspace rfl

/-- Unfolding identity for `qlrtSubspaceReal`. -/
lemma qlrtSubspaceReal_def {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    qlrtSubspaceReal hρ₁ hρ₀ τ =
      (isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ).positiveSpectralSubspace rfl := (rfl)

/-- Real QLRT orthogonal projection $P^*_\tau = \sum_{\eta_j > 0} |\eta_j\rangle\langle\eta_j|$. -/
noncomputable def qlrtProjectorReal {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) : H →ₗ[ℝ] H :=
  (qlrtSubspaceReal hρ₁ hρ₀ τ).starProjection.toLinearMap

/-- Unfolding identity for `qlrtProjectorReal`. -/
lemma qlrtProjectorReal_def {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    qlrtProjectorReal hρ₁ hρ₀ τ = (qlrtSubspaceReal hρ₁ hρ₀ τ).starProjection.toLinearMap := (rfl)

/-- `qlrtProjectorReal` is a self-adjoint idempotent (`IsStarProjection`). -/
theorem isStarProjection_qlrtProjectorReal {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    IsStarProjection (qlrtProjectorReal hρ₁ hρ₀ τ) := by
  rw [qlrtProjectorReal_def, LinearMap.isStarProjection_iff_isSymmetricProjection]
  refine ⟨?_, Submodule.starProjection_isSymmetric (K := qlrtSubspaceReal hρ₁ hρ₀ τ)⟩
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (qlrtSubspaceReal hρ₁ hρ₀ τ) x)

/-- `qlrtProjectorReal` is positive. -/
theorem isPositive_qlrtProjectorReal {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    (qlrtProjectorReal hρ₁ hρ₀ τ).IsPositive :=
  (LinearMap.isStarProjection_iff_isSymmetricProjection.mp
    (isStarProjection_qlrtProjectorReal hρ₁ hρ₀ τ)).isPositive

/-- `1 - qlrtProjectorReal` is positive. -/
theorem isPositive_one_sub_qlrtProjectorReal {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    (1 - qlrtProjectorReal hρ₁ hρ₀ τ).IsPositive := by
  have hcomp :
      1 - qlrtProjectorReal hρ₁ hρ₀ τ =
        (qlrtSubspaceReal hρ₁ hρ₀ τ)ᗮ.starProjection.toLinearMap := by
    rw [qlrtProjectorReal_def, Submodule.starProjection_orthogonal']
    rfl
  rw [hcomp]
  have hstar :
      IsStarProjection ((qlrtSubspaceReal hρ₁ hρ₀ τ)ᗮ.starProjection.toLinearMap) := by
    rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
    refine ⟨?_,
      Submodule.starProjection_isSymmetric (K := (qlrtSubspaceReal hρ₁ hρ₀ τ)ᗮ)⟩
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem (qlrtSubspaceReal hρ₁ hρ₀ τ)ᗮ x)
  exact (LinearMap.isStarProjection_iff_isSymmetricProjection.mp hstar).isPositive

/-- Action of `qlrtProjectorReal` on eigenvectors with strictly positive eigenvalue. -/
theorem qlrtProjectorReal_apply_eigenvectorBasis_of_pos {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    (i : Fin (Module.finrank ℝ H))
    (hi : 0 < (isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ).eigenvalues rfl i) :
    qlrtProjectorReal hρ₁ hρ₀ τ
      ((isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ).eigenvectorBasis rfl i) =
      (isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ).eigenvectorBasis rfl i := by
  set hD := isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  rw [qlrtProjectorReal_def, ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff,
    qlrtSubspaceReal_def, hD.mem_positiveSpectralSubspace_iff rfl]
  intro j hj
  have hji : j = i := by
    by_contra hne
    have hcoeff : b.toBasis.repr (b i) j = 0 := by
      change b.repr (b i) j = 0
      rw [b.repr_apply_apply]
      exact orthonormal_iff_ite.mp b.orthonormal j i |> fun h ↦ by simp [h, hne]
    exact Finsupp.mem_support_iff.mp hj hcoeff
  simpa [hji] using hi

/-- Action of `qlrtProjectorReal` on eigenvectors with nonpositive eigenvalue. -/
theorem qlrtProjectorReal_apply_eigenvectorBasis_of_nonpos {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    (i : Fin (Module.finrank ℝ H))
    (hi : (isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ).eigenvalues rfl i ≤ 0) :
    qlrtProjectorReal hρ₁ hρ₀ τ
      ((isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ).eigenvectorBasis rfl i) = 0 := by
  set hD := isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  rw [qlrtProjectorReal_def, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
  intro u hu
  rw [qlrtSubspaceReal_def, hD.mem_positiveSpectralSubspace_iff rfl] at hu
  rw [← b.sum_repr u, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [real_inner_smul_right]
  by_cases hj : b.repr u j = 0
  · simp [hj]
  · have hmem : j ∈ (b.toBasis.repr u).support := Finsupp.mem_support_iff.mpr hj
    have hpos : 0 < hD.eigenvalues rfl j := hu j hmem
    have hij : i ≠ j := fun h ↦ by subst h; linarith
    have horth : ⟪b i, b j⟫_ℝ = 0 := by
      simp [orthonormal_iff_ite.mp b.orthonormal i j, hij]
    simp [horth]

/-- Spectral outer-product representation
$P^*_\tau = \sum_{\eta_i > 0} |\eta_i\rangle\langle\eta_i|$ of `qlrtProjectorReal` in the
orthonormal eigenbasis of $\rho_1 - \tau \rho_0$ (`main.tex`, Eq. (7)). -/
theorem qlrtProjectorReal_eq_sum_rankOne {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    qlrtProjectorReal hρ₁ hρ₀ τ =
      ∑ i ∈ Finset.univ.filter
        (fun i ↦ 0 < (isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ).eigenvalues rfl i),
        (InnerProductSpace.rankOne ℝ
          ((isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ).eigenvectorBasis rfl i)
          ((isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ).eigenvectorBasis rfl i) : H →ₗ[ℝ] H) := by
  set hD := isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  apply b.toBasis.ext
  intro j
  change qlrtProjectorReal hρ₁ hρ₀ τ (b j) =
    (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < η i),
      (InnerProductSpace.rankOne ℝ (b i) (b i) : H →ₗ[ℝ] H)) (b j)
  rw [LinearMap.sum_apply]
  by_cases hpos : 0 < η j
  · rw [qlrtProjectorReal_apply_eigenvectorBasis_of_pos hρ₁ hρ₀ τ j hpos]
    symm
    rw [Finset.sum_eq_single j]
    · simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
      rw [orthonormal_iff_ite.mp b.orthonormal j j]
      simp
      rfl
    · intro i _ hij
      simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
      rw [orthonormal_iff_ite.mp b.orthonormal i j]
      simp [hij]
    · intro hj
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩) hj
  · push Not at hpos
    rw [qlrtProjectorReal_apply_eigenvectorBasis_of_nonpos hρ₁ hρ₀ τ j hpos]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_pos : 0 < η i := (Finset.mem_filter.mp hi).2
    have hij : i ≠ j := fun h ↦ by subst h; linarith
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    rw [orthonormal_iff_ite.mp b.orthonormal i j]
    simp [hij]

/-- Any eigenvector $v$ of $\rho_1 - \tau \rho_0$ with strictly positive eigenvalue $c > 0$
satisfies $P^*_\tau v = v$. -/
theorem qlrtProjectorReal_apply_of_eigenvector_pos {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    {v : H} {c : ℝ} (hc : 0 < c) (hv : likelihoodDiffReal ρ₁ ρ₀ τ v = c • v) :
    qlrtProjectorReal hρ₁ hρ₀ τ v = v := by
  set hD := isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  rw [qlrtProjectorReal_def, ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff,
    qlrtSubspaceReal_def, hD.mem_positiveSpectralSubspace_iff rfl]
  intro i hi
  have hne : b.toBasis.repr v i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hinner_ne : ⟪b i, v⟫_ℝ ≠ 0 := by
    change b.repr v i ≠ 0 at hne
    rwa [b.repr_apply_apply] at hne
  have hbi : likelihoodDiffReal ρ₁ ρ₀ τ (b i) = η i • b i := hD.apply_eigenvectorBasis rfl i
  have heq : η i * ⟪b i, v⟫_ℝ = c * ⟪b i, v⟫_ℝ := by
    calc
      η i * ⟪b i, v⟫_ℝ = ⟪η i • b i, v⟫_ℝ := by rw [real_inner_smul_left]
      _ = ⟪likelihoodDiffReal ρ₁ ρ₀ τ (b i), v⟫_ℝ := by rw [← hbi]
      _ = ⟪b i, likelihoodDiffReal ρ₁ ρ₀ τ v⟫_ℝ := hD (b i) v
      _ = c * ⟪b i, v⟫_ℝ := by rw [hv, real_inner_smul_right]
  have hη_eq : η i = c := mul_right_cancel₀ hinner_ne heq
  dsimp [η] at hη_eq
  rwa [hη_eq]

/-- Any eigenvector $v$ of $\rho_1 - \tau \rho_0$ with nonpositive eigenvalue $c \le 0$
satisfies $P^*_\tau v = 0$. -/
theorem qlrtProjectorReal_apply_of_eigenvector_nonpos {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    {v : H} {c : ℝ} (hc : c ≤ 0) (hv : likelihoodDiffReal ρ₁ ρ₀ τ v = c • v) :
    qlrtProjectorReal hρ₁ hρ₀ τ v = 0 := by
  set hD := isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  rw [qlrtProjectorReal_def, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_apply_eq_zero_iff, qlrtSubspaceReal_def, Submodule.mem_orthogonal']
  intro u hu
  rw [hD.mem_positiveSpectralSubspace_iff rfl] at hu
  rw [← b.sum_repr u, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [real_inner_smul_right]
  by_cases hri : b.repr u i = 0
  · simp [hri]
  · have hmem : i ∈ (b.toBasis.repr u).support := Finsupp.mem_support_iff.mpr hri
    have hpos : 0 < η i := hu i hmem
    have hne_c : η i ≠ c := fun h ↦ by linarith
    have hbi : likelihoodDiffReal ρ₁ ρ₀ τ (b i) = η i • b i := hD.apply_eigenvectorBasis rfl i
    have heq : η i * ⟪b i, v⟫_ℝ = c * ⟪b i, v⟫_ℝ := by
      calc
        η i * ⟪b i, v⟫_ℝ = ⟪η i • b i, v⟫_ℝ := by rw [real_inner_smul_left]
        _ = ⟪likelihoodDiffReal ρ₁ ρ₀ τ (b i), v⟫_ℝ := by rw [← hbi]
        _ = ⟪b i, likelihoodDiffReal ρ₁ ρ₀ τ v⟫_ℝ := hD (b i) v
        _ = c * ⟪b i, v⟫_ℝ := by rw [hv, real_inner_smul_right]
    have hsub : (η i - c) * ⟪b i, v⟫_ℝ = 0 := by linear_combination heq
    have hzero : ⟪b i, v⟫_ℝ = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne_c)
    rw [real_inner_comm] at hzero
    simp [hzero]

/-- Real Quantum Neyman–Pearson / Helstrom Dominance Inequality. -/
theorem quantum_neyman_pearson_ineq_real {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    {P' : H →ₗ[ℝ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive) :
    τ * (falseAlarmRateReal ρ₀ (qlrtProjectorReal hρ₁ hρ₀ τ) - falseAlarmRateReal ρ₀ P') ≤
      detectionRateReal ρ₁ (qlrtProjectorReal hρ₁ hρ₀ τ) - detectionRateReal ρ₁ P' := by
  set hD := isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ
  set P_star := qlrtProjectorReal hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  have htrace_nonneg : 0 ≤ LinearMap.trace ℝ H ((P_star - P') * likelihoodDiffReal ρ₁ ρ₀ τ) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [mul_apply_eq_comp, hD.apply_eigenvectorBasis rfl i, map_smul, real_inner_smul_right]
    by_cases hpos : 0 < η i
    · have hPs : P_star (b i) = b i :=
        qlrtProjectorReal_apply_eigenvectorBasis_of_pos hρ₁ hρ₀ τ i hpos
      have hsub : (P_star - P') (b i) = (1 - P') (b i) := by
        simp [LinearMap.sub_apply, hPs]
      rw [hsub]
      exact mul_nonneg hpos.le (hP'₁.inner_nonneg_right (b i))
    · push Not at hpos
      have hPs : P_star (b i) = 0 :=
        qlrtProjectorReal_apply_eigenvectorBasis_of_nonpos hρ₁ hρ₀ τ i hpos
      have hsub : (P_star - P') (b i) = -(P' (b i)) := by
        simp [LinearMap.sub_apply, hPs]
      rw [hsub, inner_neg_right]
      have hnonneg : 0 ≤ ⟪b i, P' (b i)⟫_ℝ := hP'₀.inner_nonneg_right (b i)
      change 0 ≤ η i * (-⟪b i, P' (b i)⟫_ℝ)
      nlinarith
  have hexpand :
      LinearMap.trace ℝ H ((P_star - P') * likelihoodDiffReal ρ₁ ρ₀ τ) =
        (detectionRateReal ρ₁ P_star - detectionRateReal ρ₁ P') -
          τ * (falseAlarmRateReal ρ₀ P_star - falseAlarmRateReal ρ₀ P') := by
    rw [likelihoodDiffReal_def, mul_sub, sub_mul, sub_mul, map_sub, map_sub, map_sub]
    simp only [mul_smul_comm, map_smul, smul_eq_mul, detectionRateReal_def, falseAlarmRateReal_def]
    ring
  linarith

/-- Real Helstrom Bayes-risk optimality of $P^*_\tau$. -/
theorem helstrom_bayes_risk_le_real {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    {P' : H →ₗ[ℝ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive) :
    τ * falseAlarmRateReal ρ₀ (qlrtProjectorReal hρ₁ hρ₀ τ) +
        (1 - detectionRateReal ρ₁ (qlrtProjectorReal hρ₁ hρ₀ τ)) ≤
      τ * falseAlarmRateReal ρ₀ P' + (1 - detectionRateReal ρ₁ P') := by
  linarith [quantum_neyman_pearson_ineq_real hρ₁ hρ₀ τ hP'₀ hP'₁]

omit [FiniteDimensional ℝ H] in
private lemma apply_eq_zero_of_isPositive_of_inner_eq_zero_real {T : H →ₗ[ℝ] H}
    (hT : T.IsPositive) (v : H) (hv : ⟪v, T v⟫_ℝ = 0) : T v = 0 := by
  by_contra hne
  set w := T v
  set a := ⟪w, T w⟫_ℝ
  have ha : 0 ≤ a := hT.inner_nonneg_right w
  have hvw : ⟪v, T w⟫_ℝ = ‖w‖ ^ 2 := by
    rw [← hT.isSymmetric v w]
    exact real_inner_self_eq_norm_sq w
  have hwv : ⟪w, T v⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  set t : ℝ := -(‖w‖ ^ 2) / (1 + a)
  have hexpand : ⟪v + t • w, T (v + t • w)⟫_ℝ = 2 * t * ‖w‖ ^ 2 + t ^ 2 * a := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      hvw, hwv, hv]
    change 0 + t * ‖w‖ ^ 2 + (t * ‖w‖ ^ 2 + t * (t * a)) = 2 * t * ‖w‖ ^ 2 + t ^ 2 * a
    ring
  have hneg : 2 * t * ‖w‖ ^ 2 + t ^ 2 * a < 0 := by
    have hden : 1 + a ≠ 0 := by linarith
    have hcalc : 2 * t * ‖w‖ ^ 2 + t ^ 2 * a = -(‖w‖ ^ 4 * (2 + a)) / (1 + a) ^ 2 := by
      dsimp [t]
      field_simp [hden]
      ring
    rw [hcalc]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hne
    have hnum : 0 < ‖w‖ ^ 4 * (2 + a) := mul_pos (pow_pos hw_pos 4) (by linarith)
    have hden2 : 0 < (1 + a) ^ 2 := sq_pos_of_pos (by linarith)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden2
  have hnonneg : 0 ≤ ⟪v + t • w, T (v + t • w)⟫_ℝ := hT.inner_nonneg_right (v + t • w)
  linarith

/-- Real false-alarm dominance at matched detection rate for all $\tau \ge 0$. -/
theorem qlrt_falseAlarmRateReal_le_of_detectionRateReal_eq_of_nonneg {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsPositive) (hρ₀ : ρ₀.IsPositive) {τ : ℝ} (hτ : 0 ≤ τ)
    {P' : H →ₗ[ℝ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive)
    (hPD : detectionRateReal ρ₁ P' =
      detectionRateReal ρ₁ (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ)) :
    falseAlarmRateReal ρ₀ (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ) ≤
      falseAlarmRateReal ρ₀ P' := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · set hD := isSymmetric_likelihoodDiffReal hρ₁.isSymmetric hρ₀.isSymmetric 0
    set P_star := qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric 0
    set b := hD.eigenvectorBasis rfl
    set η := hD.eigenvalues rfl
    have hD_eq : likelihoodDiffReal ρ₁ ρ₀ 0 = ρ₁ := by simp [likelihoodDiffReal_def]
    have hη_nonneg : ∀ i, 0 ≤ η i := fun i ↦ by
      have hre := hρ₁.inner_nonneg_right (b i)
      rw [← hD_eq, hD.apply_eigenvectorBasis rfl i, real_inner_smul_right,
        b.inner_eq_ite i i] at hre
      simpa using hre
    have hsum_zero : ∑ i, η i * ⟪b i, (P_star - P') (b i)⟫_ℝ = 0 := by
      have htr0 : LinearMap.trace ℝ H ((P_star - P') * likelihoodDiffReal ρ₁ ρ₀ 0) = 0 := by
        rw [hD_eq, sub_mul, map_sub, ← detectionRateReal_def, ← detectionRateReal_def]
        linarith [hPD]
      rw [LinearMap.trace_eq_sum_inner _ b] at htr0
      rw [← htr0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_apply_eq_comp, hD.apply_eigenvectorBasis rfl i, map_smul, real_inner_smul_right]
      rfl
    have hterm_nonneg : ∀ i ∈ Finset.univ, 0 ≤ η i * ⟪b i, (P_star - P') (b i)⟫_ℝ := by
      intro i _
      by_cases hpos : 0 < η i
      · have hPs : P_star (b i) = b i :=
          qlrtProjectorReal_apply_eigenvectorBasis_of_pos hρ₁.isSymmetric hρ₀.isSymmetric 0 i hpos
        have hsub : (P_star - P') (b i) = (1 - P') (b i) := by simp [LinearMap.sub_apply, hPs]
        rw [hsub]
        exact mul_nonneg hpos.le (hP'₁.inner_nonneg_right (b i))
      · push Not at hpos
        have hη0 : η i = 0 := le_antisymm hpos (hη_nonneg i)
        simp [hη0]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    have hP'_basis : ∀ i, 0 < η i → P' (b i) = b i := fun i hpos ↦ by
      have hre0 : ⟪b i, (P_star - P') (b i)⟫_ℝ = 0 :=
        (mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i))).resolve_left hpos.ne'
      have hPs : P_star (b i) = b i :=
        qlrtProjectorReal_apply_eigenvectorBasis_of_pos hρ₁.isSymmetric hρ₀.isSymmetric 0 i hpos
      rw [show (P_star - P') (b i) = (1 - P') (b i) by simp [LinearMap.sub_apply, hPs]] at hre0
      have hzero := apply_eq_zero_of_isPositive_of_inner_eq_zero_real hP'₁ (b i) hre0
      rw [LinearMap.sub_apply, sub_eq_zero] at hzero
      exact hzero.symm
    have hP'_subspace :
        ∀ u ∈ qlrtSubspaceReal hρ₁.isSymmetric hρ₀.isSymmetric 0, P' u = u := by
      intro u hu
      rw [qlrtSubspaceReal_def, hD.mem_positiveSpectralSubspace_iff rfl] at hu
      conv_lhs => rw [← b.sum_repr u]
      conv_rhs => rw [← b.sum_repr u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      by_cases hri : b.repr u i = 0
      · simp [hri]
      · rw [hP'_basis i (hu i (Finsupp.mem_support_iff.mpr hri))]
    have hP'_Pstar : ∀ x : H, P' (P_star x) = P_star x := fun x ↦
      hP'_subspace (P_star x)
        (Submodule.starProjection_apply_mem (qlrtSubspaceReal hρ₁.isSymmetric hρ₀.isSymmetric 0) x)
    have hPstar_idem : ∀ x : H, P_star (P_star x) = P_star x := fun x ↦
      Submodule.starProjection_eq_self_iff.mpr
        (Submodule.starProjection_apply_mem (qlrtSubspaceReal hρ₁.isSymmetric hρ₀.isSymmetric 0) x)
    have hPstar_sym : P_star.IsSymmetric :=
      (isPositive_qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric 0).isSymmetric
    have hdiff_sym : (P' - P_star).IsSymmetric := fun u v ↦ by
      simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right]
      rw [hP'₀.isSymmetric u v, hPstar_sym u v]
    have hdiff_pos : (P' - P_star).IsPositive := by
      refine ⟨hdiff_sym, fun x ↦ ?_⟩
      set y := P_star x
      set z := x - P_star x
      have hyz : x = y + z := by simp [y, z]
      have hPstar_z : P_star z = 0 := by simp [z, map_sub, hPstar_idem x]
      have hinner_yz : ⟪y, z⟫_ℝ = 0 := by
        change ⟪P_star x, z⟫_ℝ = 0
        rw [hPstar_sym x z, hPstar_z, inner_zero_right]
      have hinner_yP'z : ⟪y, P' z⟫_ℝ = 0 := by
        rw [← hP'₀.isSymmetric y z, hP'_Pstar x, hinner_yz]
      have hdiff_x : (P' - P_star) x = P' z := by
        rw [LinearMap.sub_apply, show x = y + z from hyz, map_add, map_add,
          hP'_Pstar x, hPstar_idem x, hPstar_z]
        change y + P' z - (y + 0) = P' z
        abel
      have hinner_x : ⟪x, P' z⟫_ℝ = ⟪z, P' z⟫_ℝ := by
        conv_lhs => rw [hyz]
        rw [inner_add_left, hinner_yP'z, zero_add]
      rw [hdiff_sym x x, hdiff_x, hinner_x]
      exact hP'₀.inner_nonneg_right z
    have htr_nonneg := trace_mul_nonneg_of_isPositive_real hdiff_pos hρ₀
    rw [sub_mul, map_sub] at htr_nonneg
    rw [falseAlarmRateReal_def, falseAlarmRateReal_def]
    linarith
  · have hnp := quantum_neyman_pearson_ineq_real
      hρ₁.isSymmetric hρ₀.isSymmetric τ hP'₀ hP'₁
    rw [hPD, sub_self] at hnp
    nlinarith

/-- Sharp repaired Proposition 1 over real Hilbert spaces: matched-detection-rate optimality for
any increasing weight function $w$ on $[0, 1]$ and any threshold $\tau \ge 0$. -/
theorem qlrt_optimal_matched_detection_real
    {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsPositive) (htr₁ : LinearMap.trace ℝ H ρ₁ = 1)
    (hρ₀ : ρ₀.IsPositive) (htr₀ : LinearMap.trace ℝ H ρ₀ = 1)
    {w : ℝ → ℝ} (hw : MonotoneOn w (Set.Icc 0 1))
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) {Φ : H}
    (hden : 0 < p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    {P' : H →ₗ[ℝ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive)
    (hPD : detectionRateReal ρ₁ P' =
      detectionRateReal ρ₁ (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ)) :
    humanWeightedRiskReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀
        (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ) p₀ p₁ Φ ≤
      humanWeightedRiskReal w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P' p₀ p₁ Φ := by
  set P_star := qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ
  have hPF : falseAlarmRateReal ρ₀ P_star ≤ falseAlarmRateReal ρ₀ P' :=
    qlrt_falseAlarmRateReal_le_of_detectionRateReal_eq_of_nonneg
      hρ₁ hρ₀ hτ hP'₀ hP'₁ hPD
  exact humanWeightedRiskReal_mono hw hu₀₀ hu₁₁ hu₀₁ hu₁₀
    (posteriorNormalReal_mem_Icc hρ₀ hρ₁ hp.p₀_nonneg hp.p₁_nonneg Φ hden)
    (posteriorAbnormalReal_mem_Icc hρ₀ hρ₁ hp.p₀_nonneg hp.p₁_nonneg Φ hden)
    (falseAlarmRateReal_mem_Icc hρ₀ htr₀
      (isPositive_qlrtProjectorReal _ _ _) (isPositive_one_sub_qlrtProjectorReal _ _ _))
    (falseAlarmRateReal_mem_Icc hρ₀ htr₀ hP'₀ hP'₁)
    (detectionRateReal_mem_Icc hρ₁ htr₁
      (isPositive_qlrtProjectorReal _ _ _) (isPositive_one_sub_qlrtProjectorReal _ _ _))
    (detectionRateReal_mem_Icc hρ₁ htr₁ hP'₀ hP'₁)
    hPF (le_of_eq hPD)

/-- Real power-weight specialization of `qlrt_optimal_matched_detection_real`. -/
theorem qlrt_optimal_power_weight_real
    {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsPositive) (htr₁ : LinearMap.trace ℝ H ρ₁ = 1)
    (hρ₀ : ρ₀.IsPositive) (htr₀ : LinearMap.trace ℝ H ρ₀ = 1)
    {ε : ℝ} (hε : 0 < ε)
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) {Φ : H}
    (hden : 0 < p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    {P' : H →ₗ[ℝ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive)
    (hPD : detectionRateReal ρ₁ P' =
      detectionRateReal ρ₁ (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ)) :
    humanWeightedRiskReal (prospectWeight ε) u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀
        (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ) p₀ p₁ Φ ≤
      humanWeightedRiskReal (prospectWeight ε) u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P' p₀ p₁ Φ :=
  qlrt_optimal_matched_detection_real hρ₁ htr₁ hρ₀ htr₀ (monotoneOn_prospectWeight hε)
    hu₀₀ hu₁₁ hu₀₁ hu₁₀ hp hden hτ hP'₀ hP'₁ hPD

/-- Real-Hilbert-space Bayes-optimal linear-weight likelihood-ratio threshold
$\tau^* = \frac{p_0 \langle\Phi, \rho_0 \Phi\rangle (u_{01} - u_{00})}
{p_1 \langle\Phi, \rho_1 \Phi\rangle (u_{10} - u_{11})}$. -/
@[expose] noncomputable def linearOptimalThresholdReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ) (ρ₁ ρ₀ : E →ₗ[ℝ] E)
    (p₀ p₁ : ℝ) (Φ : E) : ℝ :=
  (p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ * (u₀₁ - u₀₀)) / (p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ * (u₁₀ - u₁₁))

/-- Unfolding identity for `linearOptimalThresholdReal`. -/
lemma linearOptimalThresholdReal_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ) (ρ₁ ρ₀ : E →ₗ[ℝ] E)
    (p₀ p₁ : ℝ) (Φ : E) :
    linearOptimalThresholdReal u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ p₀ p₁ Φ =
      (p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ * (u₀₁ - u₀₀)) / (p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ * (u₁₀ - u₁₁)) := (rfl)

/-- Global optimality of real QLRT under linear probability weighting ($\epsilon = 1$). -/
theorem qlrt_optimal_linear_weight_real
    {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsPositive) (hρ₀ : ρ₀.IsPositive)
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) {Φ : H}
    (hpos₁ : 0 < p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ)
    {P' : H →ₗ[ℝ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive) :
    humanWeightedRiskReal (prospectWeight 1) u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀
        (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric
          (linearOptimalThresholdReal u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ p₀ p₁ Φ))
        p₀ p₁ Φ ≤
      humanWeightedRiskReal (prospectWeight 1) u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P' p₀ p₁ Φ := by
  set τ := linearOptimalThresholdReal u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ p₀ p₁ Φ
  set P_star := qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ
  set e₀ := p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ
  set e₁ := p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ
  have he₀ : 0 ≤ e₀ := mul_nonneg hp.p₀_nonneg (hρ₀.inner_nonneg_right Φ)
  have hden : 0 < e₀ + e₁ := by linarith
  have hdiff₀ : 0 < u₀₁ - u₀₀ := by linarith
  have hdiff₁ : 0 < u₁₀ - u₁₁ := by linarith
  have hnp := quantum_neyman_pearson_ineq_real hρ₁.isSymmetric hρ₀.isSymmetric τ hP'₀ hP'₁
  set q₀ := posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ
  set q₁ := posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ
  have hq₁ : 0 < q₁ := div_pos hpos₁ hden
  have hcoeff : 0 < q₁ * (u₁₀ - u₁₁) := mul_pos hq₁ hdiff₁
  have hrel : τ * (q₁ * (u₁₀ - u₁₁)) = q₀ * (u₀₁ - u₀₀) := by
    dsimp [τ, q₀, q₁]
    rw [linearOptimalThresholdReal_def, posteriorNormalReal_def, posteriorAbnormalReal_def]
    have he₁_ne : e₁ ≠ 0 := hpos₁.ne'
    have hden_ne : e₀ + e₁ ≠ 0 := hden.ne'
    have hd₁_ne : u₁₀ - u₁₁ ≠ 0 := hdiff₁.ne'
    change (e₀ * (u₀₁ - u₀₀)) / (e₁ * (u₁₀ - u₁₁)) * (e₁ / (e₀ + e₁) * (u₁₀ - u₁₁)) =
      e₀ / (e₀ + e₁) * (u₀₁ - u₀₀)
    field_simp [he₁_ne, hden_ne, hd₁_ne]
  have hmul :
      (τ * (falseAlarmRateReal ρ₀ P_star - falseAlarmRateReal ρ₀ P')) * (q₁ * (u₁₀ - u₁₁)) ≤
        (detectionRateReal ρ₁ P_star - detectionRateReal ρ₁ P') * (q₁ * (u₁₀ - u₁₁)) :=
    mul_le_mul_of_nonneg_right hnp hcoeff.le
  have hmul' :
      q₀ * (u₀₁ - u₀₀) * (falseAlarmRateReal ρ₀ P_star - falseAlarmRateReal ρ₀ P') ≤
        q₁ * (u₁₀ - u₁₁) * (detectionRateReal ρ₁ P_star - detectionRateReal ρ₁ P') := by
    calc
      q₀ * (u₀₁ - u₀₀) * (falseAlarmRateReal ρ₀ P_star - falseAlarmRateReal ρ₀ P')
          = (τ * (q₁ * (u₁₀ - u₁₁))) *
              (falseAlarmRateReal ρ₀ P_star - falseAlarmRateReal ρ₀ P') := by rw [hrel]
      _ = (τ * (falseAlarmRateReal ρ₀ P_star - falseAlarmRateReal ρ₀ P')) *
            (q₁ * (u₁₀ - u₁₁)) := by ring
      _ ≤ (detectionRateReal ρ₁ P_star - detectionRateReal ρ₁ P') * (q₁ * (u₁₀ - u₁₁)) := hmul
      _ = q₁ * (u₁₀ - u₁₁) * (detectionRateReal ρ₁ P_star - detectionRateReal ρ₁ P') := by ring
  simp only [humanWeightedRiskReal_def, prospectWeight_one_exp]
  change q₀ * falseAlarmRateReal ρ₀ P_star * u₀₁ + q₁ * detectionRateReal ρ₁ P_star * u₁₁ +
      q₀ * (1 - falseAlarmRateReal ρ₀ P_star) * u₀₀ +
      q₁ * (1 - detectionRateReal ρ₁ P_star) * u₁₀ ≤
    q₀ * falseAlarmRateReal ρ₀ P' * u₀₁ + q₁ * detectionRateReal ρ₁ P' * u₁₁ +
      q₀ * (1 - falseAlarmRateReal ρ₀ P') * u₀₀ +
      q₁ * (1 - detectionRateReal ρ₁ P') * u₁₀
  linarith

/-- Real receiver optimality of $P^*_{\tau^*}$ under linear probability weighting
($\epsilon = 1$). -/
theorem isOptimalReceiverMeasurementReal_qlrtProjectorReal_linear
    {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsPositive) (hρ₀ : ρ₀.IsPositive)
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) {Φ : H}
    (hpos₁ : 0 < p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ) :
    IsOptimalReceiverMeasurementReal (prospectWeight 1) u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀
      (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric
        (linearOptimalThresholdReal u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ p₀ p₁ Φ))
      p₀ p₁ Φ := by
  have he₀ : 0 ≤ p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ := mul_nonneg hp.p₀_nonneg (hρ₀.inner_nonneg_right Φ)
  refine ⟨by linarith, isPositive_qlrtProjectorReal _ _ _,
    isPositive_one_sub_qlrtProjectorReal _ _ _, fun P hP₀ hP₁ ↦ ?_⟩
  exact qlrt_optimal_linear_weight_real hρ₁ hρ₀ hu₀₀ hu₁₁ hu₀₁ hu₁₀ hp hpos₁ hP₀ hP₁

/-- Real boundary receiver optimality under linear probability weighting ($\epsilon = 1$) when the
abnormal evidence vanishes ($p_1 \langle\Phi, \rho_1 \Phi\rangle = 0$) and the normal evidence is
positive ($p_0 \langle\Phi, \rho_0 \Phi\rangle > 0$): the zero projector $P^* = 0$ achieves
`IsOptimalReceiverMeasurementReal`. -/
theorem isOptimalReceiverMeasurementReal_zero_linear
    {ρ₁ ρ₀ : H →ₗ[ℝ] H} (hρ₀ : ρ₀.IsPositive)
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₀₁ : 0 < u₀₁)
    {p₀ p₁ : ℝ} {Φ : H}
    (hzero₁ : p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ = 0)
    (hpos₀ : 0 < p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ) :
    IsOptimalReceiverMeasurementReal (prospectWeight 1) u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ 0 p₀ p₁ Φ := by
  refine ⟨by linarith, LinearMap.isPositive_zero, ?_, fun P hP₀ _ ↦ ?_⟩
  · simpa only [sub_zero] using LinearMap.isPositive_one
  · have hq₀ : posteriorNormalReal ρ₀ ρ₁ p₀ p₁ Φ = 1 := by
      rw [posteriorNormalReal_def, hzero₁, add_zero, div_self hpos₀.ne']
    have hq₁ : posteriorAbnormalReal ρ₀ ρ₁ p₀ p₁ Φ = 0 := by
      rw [posteriorAbnormalReal_def, hzero₁, zero_div]
    have hPF0 : falseAlarmRateReal ρ₀ 0 = 0 := by
      simp [falseAlarmRateReal_def]
    have hPF_nonneg : 0 ≤ falseAlarmRateReal ρ₀ P := by
      rw [falseAlarmRateReal_def]
      exact trace_mul_nonneg_of_isPositive_real hP₀ hρ₀
    simp only [humanWeightedRiskReal_def, prospectWeight_one_exp, hq₀, hq₁, hPF0]
    nlinarith

/-- Real ROC false-alarm threshold monotonicity: for symmetric operators $\rho_1, \rho_0$, the
QLRT false-alarm rate $\tau \mapsto P_F(P^*_\tau)$ is antitone on $\mathbb{R}$. -/
theorem antitone_falseAlarmRateReal_qlrtProjectorReal {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) :
    Antitone fun τ : ℝ ↦ falseAlarmRateReal ρ₀ (qlrtProjectorReal hρ₁ hρ₀ τ) := by
  intro τ₁ τ₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hnp₁ := quantum_neyman_pearson_ineq_real hρ₁ hρ₀ τ₁
      (isPositive_qlrtProjectorReal hρ₁ hρ₀ τ₂)
      (isPositive_one_sub_qlrtProjectorReal hρ₁ hρ₀ τ₂)
    have hnp₂ := quantum_neyman_pearson_ineq_real hρ₁ hρ₀ τ₂
      (isPositive_qlrtProjectorReal hρ₁ hρ₀ τ₁)
      (isPositive_one_sub_qlrtProjectorReal hρ₁ hρ₀ τ₁)
    nlinarith

/-- Real ROC detection-rate threshold monotonicity: for symmetric operators $\rho_1, \rho_0$, the
QLRT detection rate $\tau \mapsto P_D(P^*_\tau)$ is antitone on $[0, \infty)$. -/
theorem antitoneOn_detectionRateReal_qlrtProjectorReal {ρ₁ ρ₀ : H →ₗ[ℝ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) :
    AntitoneOn (fun τ : ℝ ↦ detectionRateReal ρ₁ (qlrtProjectorReal hρ₁ hρ₀ τ)) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ _ hle
  have hPF : falseAlarmRateReal ρ₀ (qlrtProjectorReal hρ₁ hρ₀ τ₂) ≤
      falseAlarmRateReal ρ₀ (qlrtProjectorReal hρ₁ hρ₀ τ₁) :=
    antitone_falseAlarmRateReal_qlrtProjectorReal hρ₁ hρ₀ hle
  have hnp₁ := quantum_neyman_pearson_ineq_real hρ₁ hρ₀ τ₁
    (isPositive_qlrtProjectorReal hρ₁ hρ₀ τ₂)
    (isPositive_one_sub_qlrtProjectorReal hρ₁ hρ₀ τ₂)
  have hτ₁_nn : 0 ≤ τ₁ := hτ₁
  nlinarith

end RealQLRT

end Papers.arxiv_2303_11566
