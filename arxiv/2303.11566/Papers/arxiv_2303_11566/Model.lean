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

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Quantum Prospect Theory Detection Model in Human–Sensor Systems

Formalization of Section 2 of Hu and Zhu (`arXiv:2303.11566v2`):
priors, discrete/continuous signal densities, entangled prospect states and mixed density
operators, quantum Bayes posteriors, Born-rule detection metrics and interference, probability
weighting, human receiver weighted risk, and Stackelberg Bayesian persuasion equilibrium.

## Main declarations

- States and density operators: `prospectState`, `mixedProspectState`,
  `integralMixedProspectState`, `isDensityOperator_mixedProspectState`,
  `isDensityOperator_integralMixedProspectState`.
- Posteriors, symmetry, and interference bounds: `posteriorNormal`, `posteriorAbnormal`,
  `im_inner_self_eq_zero_of_isSymmetric`, `coe_re_inner_self_eq_inner_of_isSymmetric`,
  `decisionProb`, `decisionProb_mem_Icc`, `utilityFactor`, `attractionFactor`,
  `utilityFactor_eq_sum_norm_sq_mul_decisionProb`, `sum_norm_sq_eq_one_of_orthonormal`,
  `utilityFactor_mem_Icc_of_norm_sq_sum_eq_one`,
  `decisionProb_mem_Icc_of_attractionFactor_eq_zero`,
  `decisionProb_mem_Icc_fin_two_of_attractionFactor_eq_zero`,
  `attractionFactor_ne_zero_of_notMem_Icc`.
- Tensor detection metrics and persuasion: `falseAlarmRate`, `detectionRate`,
  `falseAlarmRate_mixedProspectState`, `detectionRate_mixedProspectState`,
  `falseAlarmRate_integralMixedProspectState`, `detectionRate_integralMixedProspectState`,
  `prospectWeight`, `humanWeightedRisk`, `IsOptimalReceiverMeasurement`,
  `IsBayesianPersuasionSolution`.
-/

public section

namespace Papers.arxiv_2303_11566

open scoped InnerProductSpace ComplexOrder TensorProduct

section PriorsAndDistributions

/-- A valid prior belief `(p₀, p₁)` over `{H₀, H₁}`: nonnegative and summing to `1`. -/
@[expose] def IsValidPrior (p₀ p₁ : ℝ) : Prop := 0 ≤ p₀ ∧ 0 ≤ p₁ ∧ p₀ + p₁ = 1

/-- Unfolding characterization of `IsValidPrior`. -/
@[grind =] lemma isValidPrior_iff (p₀ p₁ : ℝ) :
    IsValidPrior p₀ p₁ ↔ 0 ≤ p₀ ∧ 0 ≤ p₁ ∧ p₀ + p₁ = 1 := Iff.rfl

/-- Nonnegativity of `p₀` in a valid prior. -/
lemma IsValidPrior.p₀_nonneg {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) : 0 ≤ p₀ := hp.1

/-- Nonnegativity of `p₁` in a valid prior. -/
lemma IsValidPrior.p₁_nonneg {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) : 0 ≤ p₁ := hp.2.1

/-- Normalization `p₀ + p₁ = 1` in a valid prior. -/
lemma IsValidPrior.sum_eq_one {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) : p₀ + p₁ = 1 := hp.2.2

/-- Upper bound `p₀ ≤ 1` in a valid prior. -/
lemma IsValidPrior.p₀_le_one {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) :
    p₀ ≤ 1 := by linarith [hp.p₁_nonneg, hp.sum_eq_one]

/-- Upper bound `p₁ ≤ 1` in a valid prior. -/
lemma IsValidPrior.p₁_le_one {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) :
    p₁ ≤ 1 := by linarith [hp.p₀_nonneg, hp.sum_eq_one]

/-- A discrete probability distribution `f : S → ℝ` on a finite signal space `S`. -/
@[expose] def IsDiscreteDist {S : Type*} [Fintype S] (f : S → ℝ) : Prop :=
  (∀ s, 0 ≤ f s) ∧ ∑ s, f s = 1

/-- Unfolding characterization of `IsDiscreteDist`. -/
@[grind =] lemma isDiscreteDist_iff {S : Type*} [Fintype S] (f : S → ℝ) :
    IsDiscreteDist f ↔ (∀ s, 0 ≤ f s) ∧ ∑ s, f s = 1 := Iff.rfl

/-- Nonnegativity of pointwise probabilities in `IsDiscreteDist`. -/
lemma IsDiscreteDist.nonneg {S : Type*} [Fintype S] {f : S → ℝ} (hf : IsDiscreteDist f) (s : S) :
    0 ≤ f s := hf.1 s

/-- Unit total mass in `IsDiscreteDist`. -/
lemma IsDiscreteDist.sum_eq_one {S : Type*} [Fintype S] {f : S → ℝ} (hf : IsDiscreteDist f) :
    ∑ s, f s = 1 := hf.2

/-- A probability density function `f : S → ℝ` with respect to `μ`. -/
@[expose] def IsProbDensity {S : Type*} [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) (f : S → ℝ) : Prop := (∀ᵐ s ∂μ, 0 ≤ f s) ∧ ∫ s, f s ∂μ = 1

/-- Unfolding characterization of `IsProbDensity`. -/
@[grind =] lemma isProbDensity_iff {S : Type*} [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) (f : S → ℝ) :
    IsProbDensity μ f ↔ (∀ᵐ s ∂μ, 0 ≤ f s) ∧ ∫ s, f s ∂μ = 1 := Iff.rfl

/-- Almost-everywhere nonnegativity in `IsProbDensity`. -/
lemma IsProbDensity.ae_nonneg {S : Type*} [MeasurableSpace S] {μ : MeasureTheory.Measure S}
    {f : S → ℝ} (hf : IsProbDensity μ f) : ∀ᵐ s ∂μ, 0 ≤ f s := hf.1

/-- Unit total integral in `IsProbDensity`. -/
lemma IsProbDensity.integral_eq_one {S : Type*} [MeasurableSpace S] {μ : MeasureTheory.Measure S}
    {f : S → ℝ} (hf : IsProbDensity μ f) : ∫ s, f s ∂μ = 1 := hf.2

end PriorsAndDistributions

section ProspectStates

variable {H_C H_I : Type*} [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
  [NormedAddCommGroup H_I] [InnerProductSpace ℂ H_I]

/-- Entangled composite prospect state
$|\Phi_s\rangle = \sum_k a_{sk} (|\psi^s\rangle \otimes |\varphi_k\rangle)$. -/
noncomputable def prospectState {S K : Type*} [Fintype K]
    (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℂ) (s : S) : H_C ⊗[ℂ] H_I :=
  ∑ k, a s k • (ψ s ⊗ₜ[ℂ] φ k)

/-- Unfolding identity for `prospectState`. -/
lemma prospectState_def {S K : Type*} [Fintype K]
    (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℂ) (s : S) :
    prospectState ψ φ a s = ∑ k, a s k • (ψ s ⊗ₜ[ℂ] φ k) := (rfl)

/-- Tensor-factorized form $|\Phi_s\rangle = |\psi^s\rangle \otimes \sum_k a_{sk} |\varphi_k\rangle$
(`main.tex`, Section 2). -/
theorem prospectState_eq_tmul_sum {S K : Type*} [Fintype K]
    (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℂ) (s : S) :
    prospectState ψ φ a s = ψ s ⊗ₜ[ℂ] (∑ k, a s k • φ k) := by
  rw [prospectState_def, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (TensorProduct.tmul_smul _ _ _).symm

/-- A prospect state $|\Phi_s\rangle$ has unit norm when $\|\psi^s\| = 1$, $\{|\varphi_k\rangle\}$
is orthonormal, and $\sum_k \|a_{sk}\|^2 = 1$. -/
theorem norm_prospectState_eq_one {S K : Type*} [Fintype K]
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℂ} (s : S)
    (hψ : ‖ψ s‖ = 1) (hφ : Orthonormal ℂ φ) (ha : ∑ k, ‖a s k‖ ^ 2 = 1) :
    ‖prospectState ψ φ a s‖ = 1 := by
  have hnorm_sq : ‖prospectState ψ φ a s‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]; push_cast
    change (RCLike.ofReal ‖prospectState ψ φ a s‖) ^ 2 = 1
    rw [← inner_self_eq_norm_sq_to_K, prospectState_eq_tmul_sum, TensorProduct.inner_tmul,
      inner_self_eq_norm_sq_to_K, hψ, hφ.inner_sum]
    simp [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ha]
  nlinarith [norm_nonneg (prospectState ψ φ a s)]

/-- Discrete mixed prospect density operator. -/
noncomputable def mixedProspectState {S K : Type*} [Fintype S] [Fintype K]
    (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℂ) :
    (H_C ⊗[ℂ] H_I) →ₗ[ℂ] (H_C ⊗[ℂ] H_I) :=
  ∑ s, (f s : ℂ) • (InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
    (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →ₗ[ℂ] (H_C ⊗[ℂ] H_I))

/-- Unfolding identity for `mixedProspectState`. -/
lemma mixedProspectState_def {S K : Type*} [Fintype S] [Fintype K]
    (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℂ) :
    mixedProspectState f ψ φ a = ∑ s, (f s : ℂ) • (InnerProductSpace.rankOne ℂ
      (prospectState ψ φ a s) (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →ₗ[ℂ] (H_C ⊗[ℂ] H_I)) :=
  (rfl)

private lemma isPositive_smul_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {c : ℝ} (hc : 0 ≤ c) (u : E) :
    ((c : ℂ) • (InnerProductSpace.rankOne ℂ u u : E →ₗ[ℂ] E)).IsPositive := by
  have hr : (InnerProductSpace.rankOne ℂ u u : E →ₗ[ℂ] E).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self u)
  refine (LinearMap.isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hr.isSymmetric x y]
  · simp only [LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hc, rfl⟩) (hr.inner_nonneg_left x)

private lemma trace_smul_rankOne_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (c : ℝ) {u : E} (hu : ‖u‖ = 1) :
    LinearMap.trace ℂ E ((c : ℂ) • (InnerProductSpace.rankOne ℂ u u : E →ₗ[ℂ] E)) =
      (c : ℂ) := by
  rw [map_smul, QuantumInformation.trace_rankOne_self_eq_norm_sq, hu, smul_eq_mul,
    Complex.ofReal_one, one_pow, mul_one]

/-- Every discrete mixed prospect state `mixedProspectState f ψ φ a` is a density operator. -/
theorem isDensityOperator_mixedProspectState [FiniteDimensional ℂ H_C] [FiniteDimensional ℂ H_I]
    {S K : Type*} [Fintype S] [Fintype K]
    {f : S → ℝ} {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℂ}
    (hf : IsDiscreteDist f) (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℂ φ)
    (ha : ∀ s, ∑ k, ‖a s k‖ ^ 2 = 1) :
    QuantumInformation.IsDensityOperator (mixedProspectState f ψ φ a) := by
  rw [QuantumInformation.isDensityOperator_iff, mixedProspectState_def]
  refine ⟨(LinearMap.isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · simp only [LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun s _ ↦
      (isPositive_smul_rankOne (hf.nonneg s) (prospectState ψ φ a s)).isSymmetric x y
  · rw [LinearMap.sum_apply, sum_inner]
    exact Finset.sum_nonneg fun s _ ↦
      (isPositive_smul_rankOne (hf.nonneg s) (prospectState ψ φ a s)).inner_nonneg_left x
  · rw [map_sum]
    simp_rw [trace_smul_rankOne_eq _ (norm_prospectState_eq_one _ (hψ _) hφ (ha _)),
      ← Complex.ofReal_sum, hf.sum_eq_one, Complex.ofReal_one]

/-- Continuous-signal mixed prospect density operator. -/
noncomputable def integralMixedProspectState
    {S K : Type*} [MeasurableSpace S] [Fintype K] (μ : MeasureTheory.Measure S)
    (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℂ) :
    (H_C ⊗[ℂ] H_I) →ₗ[ℂ] (H_C ⊗[ℂ] H_I) :=
  (∫ s, (f s : ℂ) • (InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
    (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I)) ∂μ).toLinearMap

/-- Unfolding identity for `integralMixedProspectState`. -/
lemma integralMixedProspectState_def
    {S K : Type*} [MeasurableSpace S] [Fintype K] (μ : MeasureTheory.Measure S)
    (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℂ) :
    integralMixedProspectState μ f ψ φ a =
      (∫ s, (f s : ℂ) • (InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
        (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I)) ∂μ).toLinearMap := (rfl)

private lemma integrable_smul_rankOne_prospectState
    {S K : Type*} [MeasurableSpace S] [Fintype K] {μ : MeasureTheory.Measure S} {f : S → ℝ}
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℂ}
    (hf : IsProbDensity μ f)
    (hR_meas : MeasureTheory.AEStronglyMeasurable
      (fun s ↦ (InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
        (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I))) μ)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℂ φ) (ha : ∀ s, ∑ k, ‖a s k‖ ^ 2 = 1) :
    MeasureTheory.Integrable
      (fun s ↦ (f s : ℂ) • (InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
        (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I))) μ := by
  have hf_int : MeasureTheory.Integrable f μ := by
    by_contra hnot
    have h0 := MeasureTheory.integral_undef hnot
    linarith [hf.integral_eq_one]
  refine hf_int.mono
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).smul hR_meas)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hu := norm_prospectState_eq_one s (hψ s) hφ (ha s)
  have hR : ‖(InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
      (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      change ‖⟪prospectState ψ φ a s, x⟫_ℂ • prospectState ψ φ a s‖ ≤ 1 * ‖x‖
      rw [norm_smul, hu, mul_one]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hu, one_mul])
  simpa [norm_smul, Complex.norm_real] using mul_le_mul_of_nonneg_left hR (norm_nonneg (f s))

/-- Every continuous-signal mixed prospect state is a density operator. -/
theorem isDensityOperator_integralMixedProspectState
    [FiniteDimensional ℂ H_C] [FiniteDimensional ℂ H_I]
    {S K : Type*} [MeasurableSpace S] [Fintype K] {μ : MeasureTheory.Measure S} {f : S → ℝ}
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℂ}
    (hf : IsProbDensity μ f)
    (hR_meas : MeasureTheory.AEStronglyMeasurable
      (fun s ↦ (InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
        (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I))) μ)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℂ φ) (ha : ∀ s, ∑ k, ‖a s k‖ ^ 2 = 1) :
    QuantumInformation.IsDensityOperator (integralMixedProspectState μ f ψ φ a) := by
  have : CompleteSpace (H_C ⊗[ℂ] H_I) := FiniteDimensional.completeSpace ℂ _
  let R : S → (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I) := fun s ↦
    InnerProductSpace.rankOne ℂ (prospectState ψ φ a s) (prospectState ψ φ a s)
  let G : S → (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I) := fun s ↦ (f s : ℂ) • R s
  have hG_int : MeasureTheory.Integrable G μ :=
    integrable_smul_rankOne_prospectState hf hR_meas hψ hφ ha
  have hGx : ∀ x, MeasureTheory.Integrable (fun s ↦ G s x) μ := fun x ↦
    (ContinuousLinearMap.apply ℂ (H_C ⊗[ℂ] H_I) x).integrable_comp hG_int
  have hsym : (∫ s, G s ∂μ).toLinearMap.IsSymmetric := fun x y ↦ by
    change ⟪(∫ s, G s ∂μ) x, y⟫_ℂ = ⟪x, (∫ s, G s ∂μ) y⟫_ℂ
    rw [ContinuousLinearMap.integral_apply hG_int x, ContinuousLinearMap.integral_apply hG_int y,
      ← inner_conj_symm (∫ s, G s x ∂μ) y, ← integral_inner (hGx x) y, ← integral_conj,
      ← integral_inner (hGx y) x]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [inner_conj_symm (G s x) y]
    simp only [G, R, FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.rankOne_apply,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [inner_conj_symm x (prospectState ψ φ a s)]; ring
  rw [QuantumInformation.isDensityOperator_iff, integralMixedProspectState_def]
  refine ⟨(LinearMap.isPositive_iff _).mpr ⟨hsym, fun x ↦ ?_⟩, ?_⟩
  · rw [hsym x x]; change 0 ≤ ⟪x, (∫ s, G s ∂μ) x⟫_ℂ
    rw [ContinuousLinearMap.integral_apply hG_int x, ← integral_inner (hGx x) x]
    have hint : (fun s ↦ ⟪x, G s x⟫_ℂ) =
        fun s ↦ ((f s * ‖⟪prospectState ψ φ a s, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      ext s
      simp only [G, R, FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.rankOne_apply,
        inner_smul_right]
      rw [← inner_conj_symm x (prospectState ψ φ a s), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hint, integral_complex_ofReal]
    exact Complex.nonneg_iff.mpr ⟨MeasureTheory.integral_nonneg_of_ae
      (hf.ae_nonneg.mono fun s hs ↦ mul_nonneg hs (sq_nonneg _)), rfl⟩
  · let b := stdOrthonormalBasis ℂ (H_C ⊗[ℂ] H_I)
    have hint : ∀ i, MeasureTheory.Integrable (fun s ↦ ⟪b i, G s (b i)⟫_ℂ) μ := fun i ↦
      (innerSL ℂ (b i)).integrable_comp (hGx (b i))
    rw [LinearMap.trace_eq_sum_inner _ b, Finset.sum_congr rfl fun i _ ↦ by
      change ⟪b i, (∫ s, G s ∂μ) (b i)⟫_ℂ = ∫ s, ⟪b i, G s (b i)⟫_ℂ ∂μ
      rw [ContinuousLinearMap.integral_apply hG_int (b i), ← integral_inner (hGx (b i)) (b i)],
      ← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i]
    have hsum : (fun s ↦ ∑ i, ⟪b i, G s (b i)⟫_ℂ) = fun s ↦ (f s : ℂ) := by
      ext s
      change ∑ i, ⟪b i, (G s).toLinearMap (b i)⟫_ℂ = (f s : ℂ)
      rw [← LinearMap.trace_eq_sum_inner (G s).toLinearMap b]
      exact trace_smul_rankOne_eq (f s) (norm_prospectState_eq_one s (hψ s) hφ (ha s))
    rw [hsum, integral_complex_ofReal, hf.integral_eq_one, Complex.ofReal_one]

end ProspectStates

section PosteriorsAndRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Quantum Bayes posterior belief $p(H_0 \mid \Phi)$ under normal hypothesis $H_0$. -/
noncomputable def posteriorNormal (ρ₀ ρ₁ : H →ₗ[ℂ] H) (p₀ p₁ : ℝ) (Φ : H) : ℝ :=
  (p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re) / (p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re)

/-- Unfolding identity for `posteriorNormal`. -/
lemma posteriorNormal_def (ρ₀ ρ₁ : H →ₗ[ℂ] H) (p₀ p₁ : ℝ) (Φ : H) :
    posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ =
      (p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re) / (p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re) := (rfl)

/-- Quantum Bayes posterior belief $p(H_1 \mid \Phi)$ under abnormal hypothesis $H_1$. -/
noncomputable def posteriorAbnormal (ρ₀ ρ₁ : H →ₗ[ℂ] H) (p₀ p₁ : ℝ) (Φ : H) : ℝ :=
  (p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re) / (p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re)

/-- Unfolding identity for `posteriorAbnormal`. -/
lemma posteriorAbnormal_def (ρ₀ ρ₁ : H →ₗ[ℂ] H) (p₀ p₁ : ℝ) (Φ : H) :
    posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ =
      (p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re) / (p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re) := (rfl)

/-- Nonnegativity of `posteriorNormal` for positive operators and nonnegative priors. -/
lemma posteriorNormal_nonneg {ρ₀ ρ₁ : H →ₗ[ℂ] H} (hρ₀ : ρ₀.IsPositive) (hρ₁ : ρ₁.IsPositive)
    {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (Φ : H) : 0 ≤ posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ :=
  div_nonneg (mul_nonneg hp₀ (hρ₀.re_inner_nonneg_right Φ)) (add_nonneg (mul_nonneg hp₀
    (hρ₀.re_inner_nonneg_right Φ)) (mul_nonneg hp₁ (hρ₁.re_inner_nonneg_right Φ)))

/-- Nonnegativity of `posteriorAbnormal` for positive operators and nonnegative priors. -/
lemma posteriorAbnormal_nonneg {ρ₀ ρ₁ : H →ₗ[ℂ] H} (hρ₀ : ρ₀.IsPositive) (hρ₁ : ρ₁.IsPositive)
    {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (Φ : H) : 0 ≤ posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ :=
  div_nonneg (mul_nonneg hp₁ (hρ₁.re_inner_nonneg_right Φ)) (add_nonneg (mul_nonneg hp₀
    (hρ₀.re_inner_nonneg_right Φ)) (mul_nonneg hp₁ (hρ₁.re_inner_nonneg_right Φ)))

/-- Normalization $p(H_0 \mid \Phi) + p(H_1 \mid \Phi) = 1$ for nonzero denominator. -/
theorem posteriorNormal_add_posteriorAbnormal_eq_one (ρ₀ ρ₁ : H →ₗ[ℂ] H) (p₀ p₁ : ℝ) (Φ : H)
    (hden : p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re ≠ 0) :
    posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ + posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ = 1 := by
  rw [posteriorNormal_def, posteriorAbnormal_def, ← add_div, div_self hden]

/-- Upper bound $p(H_0 \mid \Phi) \le 1$ when the normalizing denominator is positive. -/
lemma posteriorNormal_le_one {ρ₀ ρ₁ : H →ₗ[ℂ] H} (hρ₀ : ρ₀.IsPositive) (hρ₁ : ρ₁.IsPositive)
    {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (Φ : H)
    (hden : 0 < p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re) :
    posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ ≤ 1 := by
  linarith [posteriorAbnormal_nonneg hρ₀ hρ₁ hp₀ hp₁ Φ,
    posteriorNormal_add_posteriorAbnormal_eq_one ρ₀ ρ₁ p₀ p₁ Φ hden.ne']

/-- Upper bound $p(H_1 \mid \Phi) \le 1$ when the normalizing denominator is positive. -/
lemma posteriorAbnormal_le_one {ρ₀ ρ₁ : H →ₗ[ℂ] H} (hρ₀ : ρ₀.IsPositive) (hρ₁ : ρ₁.IsPositive)
    {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (Φ : H)
    (hden : 0 < p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re) :
    posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ ≤ 1 := by
  linarith [posteriorNormal_nonneg hρ₀ hρ₁ hp₀ hp₁ Φ,
    posteriorNormal_add_posteriorAbnormal_eq_one ρ₀ ρ₁ p₀ p₁ Φ hden.ne']

/-- False alarm probability $P_F = \mathrm{Re}\,\mathrm{Tr}(P \rho_0)$ under hypothesis $H_0$ on a
finite-dimensional Hilbert space. -/
noncomputable def falseAlarmRate [FiniteDimensional ℂ H] (ρ₀ P : H →ₗ[ℂ] H) : ℝ :=
  ∑ i, (⟪stdOrthonormalBasis ℂ H i, (P * ρ₀) (stdOrthonormalBasis ℂ H i)⟫_ℂ).re

/-- Unfolding identity for `falseAlarmRate`. -/
lemma falseAlarmRate_def [FiniteDimensional ℂ H] (ρ₀ P : H →ₗ[ℂ] H) :
    falseAlarmRate ρ₀ P = (LinearMap.trace ℂ H (P * ρ₀)).re := by
  rw [falseAlarmRate, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H), Complex.re_sum]

/-- Detection probability $P_D = \mathrm{Re}\,\mathrm{Tr}(P \rho_1)$ under hypothesis $H_1$ on a
finite-dimensional Hilbert space. -/
noncomputable def detectionRate [FiniteDimensional ℂ H] (ρ₁ P : H →ₗ[ℂ] H) : ℝ :=
  ∑ i, (⟪stdOrthonormalBasis ℂ H i, (P * ρ₁) (stdOrthonormalBasis ℂ H i)⟫_ℂ).re

/-- Unfolding identity for `detectionRate`. -/
lemma detectionRate_def [FiniteDimensional ℂ H] (ρ₁ P : H →ₗ[ℂ] H) :
    detectionRate ρ₁ P = (LinearMap.trace ℂ H (P * ρ₁)).re := by
  rw [detectionRate, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H), Complex.re_sum]

/-- Conditional action probability
$\mathbb{P}(a = 1 \mid \Phi) = \mathrm{Re}\langle \Phi, P \Phi \rangle$. -/
noncomputable def decisionProb (P : H →ₗ[ℂ] H) (Φ : H) : ℝ := (⟪Φ, P Φ⟫_ℂ).re

/-- Unfolding identity for `decisionProb`. -/
lemma decisionProb_def (P : H →ₗ[ℂ] H) (Φ : H) : decisionProb P Φ = (⟪Φ, P Φ⟫_ℂ).re := (rfl)

/-- Classical utility factor $g = \sum_k \mathrm{Re}\langle \Phi_k, P \Phi_k \rangle$. -/
noncomputable def utilityFactor {K : Type*} [Fintype K] (P : H →ₗ[ℂ] H) (Φk : K → H) : ℝ :=
  ∑ k, (⟪Φk k, P (Φk k)⟫_ℂ).re

/-- Unfolding identity for `utilityFactor`. -/
lemma utilityFactor_def {K : Type*} [Fintype K] (P : H →ₗ[ℂ] H) (Φk : K → H) :
    utilityFactor P Φk = ∑ k, (⟪Φk k, P (Φk k)⟫_ℂ).re := (rfl)

/-- Quantum interference / attraction factor $q = \mathbb{P}(a = 1 \mid \Phi) - g$. -/
noncomputable def attractionFactor {K : Type*} [Fintype K] (P : H →ₗ[ℂ] H) (Φ : H)
    (Φk : K → H) : ℝ := decisionProb P Φ - utilityFactor P Φk

/-- Unfolding identity for `attractionFactor`. -/
lemma attractionFactor_def {K : Type*} [Fintype K] (P : H →ₗ[ℂ] H) (Φ : H) (Φk : K → H) :
    attractionFactor P Φ Φk = decisionProb P Φ - utilityFactor P Φk := (rfl)

/-- Exact quantum prospect decomposition $\mathbb{P}(a = 1 \mid \Phi) = g + q$. -/
theorem decisionProb_eq_utilityFactor_add_attractionFactor {K : Type*} [Fintype K]
    (P : H →ₗ[ℂ] H) (Φ : H) (Φk : K → H) :
    decisionProb P Φ = utilityFactor P Φk + attractionFactor P Φ Φk := by
      rw [attractionFactor_def]; ring

/-- Sure-thing principle: vanishing attraction factor $q = 0$ yields
$\mathbb{P}(a = 1 \mid \Phi) = g$. -/
theorem sure_thing_principle_of_attractionFactor_eq_zero {K : Type*} [Fintype K]
    (P : H →ₗ[ℂ] H) (Φ : H) (Φk : K → H) (hq : attractionFactor P Φ Φk = 0) :
    decisionProb P Φ = utilityFactor P Φk := by
  rw [decisionProb_eq_utilityFactor_add_attractionFactor P Φ Φk, hq, add_zero]

/-- Off-diagonal cross-coherence formula for `attractionFactor P (∑ k, Φk k) Φk`. -/
theorem attractionFactor_eq_sum_offDiag {K : Type*} [Fintype K] [DecidableEq K]
    (P : H →ₗ[ℂ] H) (Φk : K → H) :
    attractionFactor P (∑ k, Φk k) Φk =
      ∑ k, ∑ j ∈ Finset.univ.erase k, (⟪Φk k, P (Φk j)⟫_ℂ).re := by
  rw [attractionFactor_def, decisionProb_def, utilityFactor_def, map_sum, sum_inner, Complex.re_sum]
  have hrow : ∀ k : K, (⟪Φk k, ∑ j, P (Φk j)⟫_ℂ).re = (⟪Φk k, P (Φk k)⟫_ℂ).re +
      ∑ j ∈ Finset.univ.erase k, (⟪Φk k, P (Φk j)⟫_ℂ).re := fun k ↦ by
    rw [inner_sum, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp_rw [hrow, Finset.sum_add_distrib]; ring

/-- For a symmetric operator $A$ on a complex inner product space,
$\langle \Phi, A \Phi \rangle$ has zero imaginary part. -/
theorem im_inner_self_eq_zero_of_isSymmetric {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (Φ : H) :
    (⟪Φ, A Φ⟫_ℂ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, inner_conj_symm, hA Φ Φ]

/-- For a symmetric operator $A$ on a complex inner product space,
$\langle \Phi, A \Phi \rangle$ equals its real part coerced to $\mathbb{C}$. -/
theorem coe_re_inner_self_eq_inner_of_isSymmetric {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (Φ : H) :
    ((⟪Φ, A Φ⟫_ℂ).re : ℂ) = ⟪Φ, A Φ⟫_ℂ := by
  apply Complex.ext
  · simp
  · simp [im_inner_self_eq_zero_of_isSymmetric hA Φ]

/-- For a unit state $\|\Phi\| = 1$ and quantum effect $0 \le P \le \mathbf{1}$,
$\mathbb{P}(a = 1 \mid \Phi) \in [0, 1]$. -/
theorem decisionProb_mem_Icc {P : H →ₗ[ℂ] H} {Φ : H} (hΦ : ‖Φ‖ = 1)
    (hP₀ : P.IsPositive) (hP₁ : (1 - P).IsPositive) : decisionProb P Φ ∈ Set.Icc 0 1 := by
  refine ⟨hP₀.re_inner_nonneg_right Φ, ?_⟩
  have hnonneg : 0 ≤ (⟪Φ, (1 - P) Φ⟫_ℂ).re := hP₁.re_inner_nonneg_right Φ
  rw [show (1 - P) Φ = Φ - P Φ from rfl, inner_sub_right, Complex.sub_re] at hnonneg
  have hself : (⟪Φ, Φ⟫_ℂ).re = 1 := by simp [hΦ]
  rw [decisionProb_def]
  linarith

/-- Classical utility factor of scaled components $c_k |e_k\rangle$:
$g = \sum_k |c_k|^2 \, \mathbb{P}(a = 1 \mid e_k)$. -/
theorem utilityFactor_eq_sum_norm_sq_mul_decisionProb {K : Type*} [Fintype K]
    (P : H →ₗ[ℂ] H) (c : K → ℂ) (e : K → H) :
    utilityFactor P (fun k ↦ c k • e k) = ∑ k, ‖c k‖ ^ 2 * decisionProb P (e k) := by
  rw [utilityFactor_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    decisionProb_def]

/-- Squared-coefficient normalization $\sum_k \|c_k\|^2 = 1$ for a unit linear combination of
orthonormal vectors. -/
theorem sum_norm_sq_eq_one_of_orthonormal {K : Type*} [Fintype K]
    {e : K → H} (he : Orthonormal ℂ e) {c : K → ℂ} (hnorm : ‖∑ k, c k • e k‖ = 1) :
    ∑ k, ‖c k‖ ^ 2 = 1 := by
  rw [← Complex.ofReal_inj]
  push_cast
  calc
    (∑ k, (‖c k‖ : ℂ) ^ 2) = ∑ k, starRingEnd ℂ (c k) * c k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.conj_mul']
    _ = ⟪∑ k, c k • e k, ∑ k, c k • e k⟫_ℂ := (he.inner_sum c c Finset.univ).symm
    _ = (‖∑ k, c k • e k‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
    _ = 1 := by rw [hnorm, Complex.ofReal_one, one_pow]

/-- Convex combination bound for `utilityFactor`: when $\sum_k \|c_k\|^2 = 1$ and each component
decision probability lies in $[a, b]$, the utility factor also lies in $[a, b]$. -/
theorem utilityFactor_mem_Icc_of_norm_sq_sum_eq_one {K : Type*} [Fintype K]
    (P : H →ₗ[ℂ] H) {c : K → ℂ} {e : K → H} {a b : ℝ}
    (hc : ∑ k, ‖c k‖ ^ 2 = 1) (hmem : ∀ k, decisionProb P (e k) ∈ Set.Icc a b) :
    utilityFactor P (fun k ↦ c k • e k) ∈ Set.Icc a b := by
  rw [utilityFactor_eq_sum_norm_sq_mul_decisionProb]
  constructor
  · calc
      a = (∑ k, ‖c k‖ ^ 2) * a := by rw [hc, one_mul]
      _ = ∑ k, ‖c k‖ ^ 2 * a := Finset.sum_mul _ _ _
      _ ≤ ∑ k, ‖c k‖ ^ 2 * decisionProb P (e k) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hmem k).1 (sq_nonneg _)
  · calc
      ∑ k, ‖c k‖ ^ 2 * decisionProb P (e k) ≤ ∑ k, ‖c k‖ ^ 2 * b :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hmem k).2 (sq_nonneg _)
      _ = (∑ k, ‖c k‖ ^ 2) * b := (Finset.sum_mul _ _ _).symm
      _ = b := by rw [hc, one_mul]

/-- When the attraction factor vanishes and $\sum_k \|c_k\|^2 = 1$, $\mathbb{P}(a = 1 \mid \Phi)$
lies in $[a, b]$ whenever each $\mathbb{P}(a = 1 \mid e_k) \in [a, b]$. -/
theorem decisionProb_mem_Icc_of_attractionFactor_eq_zero {K : Type*} [Fintype K]
    {P : H →ₗ[ℂ] H} {Φ : H} {c : K → ℂ} {e : K → H} {a b : ℝ}
    (hq : attractionFactor P Φ (fun k ↦ c k • e k) = 0)
    (hc : ∑ k, ‖c k‖ ^ 2 = 1) (hmem : ∀ k, decisionProb P (e k) ∈ Set.Icc a b) :
    decisionProb P Φ ∈ Set.Icc a b := by
  rw [sure_thing_principle_of_attractionFactor_eq_zero P Φ _ hq]
  exact utilityFactor_mem_Icc_of_norm_sq_sum_eq_one P hc hmem

/-- Two-component (`Fin 2`) specialization of `decisionProb_mem_Icc_of_attractionFactor_eq_zero`
into the interval between the two component decision probabilities. -/
theorem decisionProb_mem_Icc_fin_two_of_attractionFactor_eq_zero
    {P : H →ₗ[ℂ] H} {Φ : H} {c : Fin 2 → ℂ} {e : Fin 2 → H}
    (hq : attractionFactor P Φ (fun k ↦ c k • e k) = 0) (hc : ∑ k, ‖c k‖ ^ 2 = 1) :
    decisionProb P Φ ∈
      Set.Icc (min (decisionProb P (e 0)) (decisionProb P (e 1)))
        (max (decisionProb P (e 0)) (decisionProb P (e 1))) := by
  refine decisionProb_mem_Icc_of_attractionFactor_eq_zero hq hc fun k ↦ ?_
  fin_cases k
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- Contrapositive sure-thing violation: if $\mathbb{P}(a = 1 \mid \Phi) \notin [a, b]$ while
$\sum_k \|c_k\|^2 = 1$ and each $\mathbb{P}(a = 1 \mid e_k) \in [a, b]$, then the attraction
factor is nonzero. -/
theorem attractionFactor_ne_zero_of_notMem_Icc {K : Type*} [Fintype K]
    {P : H →ₗ[ℂ] H} {Φ : H} {c : K → ℂ} {e : K → H} {a b : ℝ}
    (hnot : decisionProb P Φ ∉ Set.Icc a b)
    (hc : ∑ k, ‖c k‖ ^ 2 = 1) (hmem : ∀ k, decisionProb P (e k) ∈ Set.Icc a b) :
    attractionFactor P Φ (fun k ↦ c k • e k) ≠ 0 :=
  fun hq ↦ hnot (decisionProb_mem_Icc_of_attractionFactor_eq_zero hq hc hmem)

section FiniteDimRates

variable [FiniteDimensional ℂ H]

/-- Complex trace identity $(P_F : \mathbb{C}) = \mathrm{Tr}(P \rho_0)$ for positive operators. -/
theorem coe_falseAlarmRate_eq_trace {ρ₀ P : H →ₗ[ℂ] H}
    (hρ₀ : ρ₀.IsPositive) (hP : P.IsPositive) :
    (falseAlarmRate ρ₀ P : ℂ) = LinearMap.trace ℂ H (P * ρ₀) := by
  rw [falseAlarmRate_def, ← Complex.re_add_im (LinearMap.trace ℂ H (P * ρ₀)),
    QuantumInformation.im_trace_mul_eq_zero_of_isPositive hP hρ₀]
  simp

/-- Complex trace identity $(P_D : \mathbb{C}) = \mathrm{Tr}(P \rho_1)$ for positive operators. -/
theorem coe_detectionRate_eq_trace {ρ₁ P : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsPositive) (hP : P.IsPositive) :
    (detectionRate ρ₁ P : ℂ) = LinearMap.trace ℂ H (P * ρ₁) :=
  coe_falseAlarmRate_eq_trace hρ₁ hP

/-- Every self-adjoint projection (`IsStarProjection`) is a positive operator. -/
theorem IsStarProjection.isPositive {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) : P.IsPositive :=
  (LinearMap.isStarProjection_iff_isSymmetricProjection.mp hP).isPositive

/-- For every self-adjoint projection $P$, the complementary projection $\mathbf{1} - P$ is
positive. -/
theorem IsStarProjection.isPositive_one_sub {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) :
    (1 - P).IsPositive :=
  (LinearMap.isStarProjection_iff_isSymmetricProjection.mp hP.one_sub).isPositive

/-- For a density operator $\rho_0$ and effect $0 \le P \le \mathbf{1}$, $P_F \in [0, 1]$. -/
theorem falseAlarmRate_mem_Icc {ρ₀ P : H →ₗ[ℂ] H}
    (hρ₀ : QuantumInformation.IsDensityOperator ρ₀)
    (hP₀ : P.IsPositive) (hP₁ : (1 - P).IsPositive) : falseAlarmRate ρ₀ P ∈ Set.Icc 0 1 := by
  rw [falseAlarmRate_def]
  refine ⟨QuantumInformation.re_trace_mul_nonneg_of_isPositive hP₀ hρ₀.isPositive, ?_⟩
  have hnonneg := QuantumInformation.re_trace_mul_nonneg_of_isPositive hP₁ hρ₀.isPositive
  rw [sub_mul, one_mul, map_sub, Complex.sub_re, hρ₀.trace_eq_one, Complex.one_re] at hnonneg
  linarith

/-- For a density operator $\rho_1$ and effect $0 \le P \le \mathbf{1}$, $P_D \in [0, 1]$. -/
theorem detectionRate_mem_Icc {ρ₁ P : H →ₗ[ℂ] H}
    (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
    (hP₀ : P.IsPositive) (hP₁ : (1 - P).IsPositive) : detectionRate ρ₁ P ∈ Set.Icc 0 1 :=
  falseAlarmRate_mem_Icc hρ₁ hP₀ hP₁

end FiniteDimRates

end PosteriorsAndRates

section TensorRates

variable {H_C H_I : Type*} [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
  [NormedAddCommGroup H_I] [InnerProductSpace ℂ H_I]

/-- Classical utility factor decomposition for a prospect state's perception components. -/
theorem utilityFactor_prospectState {S K : Type*} [Fintype K]
    (P : (H_C ⊗[ℂ] H_I) →ₗ[ℂ] (H_C ⊗[ℂ] H_I))
    (ψ : S → H_C) (φ : K → H_I) (a : S → K → ℂ) (s : S) :
    utilityFactor P (fun k ↦ a s k • (ψ s ⊗ₜ[ℂ] φ k)) =
      ∑ k, ‖a s k‖ ^ 2 * decisionProb P (ψ s ⊗ₜ[ℂ] φ k) := by
  rw [utilityFactor_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    decisionProb_def]

/-- False alarm rate of a discrete mixed prospect state. -/
theorem falseAlarmRate_mixedProspectState [FiniteDimensional ℂ H_C] [FiniteDimensional ℂ H_I]
    {S K : Type*} [Fintype S] [Fintype K] (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I)
    (a : S → K → ℂ) (P : (H_C ⊗[ℂ] H_I) →ₗ[ℂ] (H_C ⊗[ℂ] H_I)) :
    falseAlarmRate (mixedProspectState f ψ φ a) P =
      ∑ s, f s * decisionProb P (prospectState ψ φ a s) := by
  rw [falseAlarmRate_def, mixedProspectState_def, Finset.mul_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_smul_comm, map_smul, QuantumInformation.trace_mul_rankOne_self, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, decisionProb_def]

/-- Detection rate of a discrete mixed prospect state. -/
theorem detectionRate_mixedProspectState [FiniteDimensional ℂ H_C] [FiniteDimensional ℂ H_I]
    {S K : Type*} [Fintype S] [Fintype K] (f : S → ℝ) (ψ : S → H_C) (φ : K → H_I)
    (a : S → K → ℂ) (P : (H_C ⊗[ℂ] H_I) →ₗ[ℂ] (H_C ⊗[ℂ] H_I)) :
    detectionRate (mixedProspectState f ψ φ a) P =
      ∑ s, f s * decisionProb P (prospectState ψ φ a s) :=
  falseAlarmRate_mixedProspectState f ψ φ a P

/-- False alarm rate of a continuous-signal mixed prospect state. -/
theorem falseAlarmRate_integralMixedProspectState
    [FiniteDimensional ℂ H_C] [FiniteDimensional ℂ H_I]
    {S K : Type*} [MeasurableSpace S] [Fintype K] {μ : MeasureTheory.Measure S} {f : S → ℝ}
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℂ}
    (hf : IsProbDensity μ f)
    (hR_meas : MeasureTheory.AEStronglyMeasurable
      (fun s ↦ (InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
        (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I))) μ)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℂ φ) (ha : ∀ s, ∑ k, ‖a s k‖ ^ 2 = 1)
    (P : (H_C ⊗[ℂ] H_I) →ₗ[ℂ] (H_C ⊗[ℂ] H_I)) :
    falseAlarmRate (integralMixedProspectState μ f ψ φ a) P =
      ∫ s, f s * decisionProb P (prospectState ψ φ a s) ∂μ := by
  have : CompleteSpace (H_C ⊗[ℂ] H_I) := FiniteDimensional.completeSpace ℂ _
  have : CompleteSpace ((H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I)) := FiniteDimensional.completeSpace ℂ _
  let R : S → (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I) := fun s ↦
    InnerProductSpace.rankOne ℂ (prospectState ψ φ a s) (prospectState ψ φ a s)
  let G : S → (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I) := fun s ↦ (f s : ℂ) • R s
  have hG_int : MeasureTheory.Integrable G μ :=
    integrable_smul_rankOne_prospectState hf hR_meas hψ hφ ha
  let Llin : ((H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I)) →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ LinearMap.trace ℂ (H_C ⊗[ℂ] H_I) (P * A.toLinearMap)
      map_add' := fun A B ↦ by
        simp only [ContinuousLinearMap.toLinearMap_add, mul_add, map_add]
      map_smul' := fun c A ↦ by
        simp only [ContinuousLinearMap.toLinearMap_smul, mul_smul_comm, map_smul,
          RingHom.id_apply] }
  let L : ((H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I)) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((LinearMap.toContinuousLinearMap Llin).restrictScalars ℝ)
  rw [falseAlarmRate_def, integralMixedProspectState_def]
  change L (∫ s, G s ∂μ) = ∫ s, f s * decisionProb P (prospectState ψ φ a s) ∂μ
  rw [← L.integral_comp_comm hG_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  change (LinearMap.trace ℂ (H_C ⊗[ℂ] H_I)
    (P * ((f s : ℂ) • (R s : (H_C ⊗[ℂ] H_I) →ₗ[ℂ] (H_C ⊗[ℂ] H_I))))).re =
    f s * decisionProb P (prospectState ψ φ a s)
  rw [mul_smul_comm, map_smul, QuantumInformation.trace_mul_rankOne_self, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, decisionProb_def]

/-- Detection rate of a continuous-signal mixed prospect state. -/
theorem detectionRate_integralMixedProspectState
    [FiniteDimensional ℂ H_C] [FiniteDimensional ℂ H_I]
    {S K : Type*} [MeasurableSpace S] [Fintype K] {μ : MeasureTheory.Measure S} {f : S → ℝ}
    {ψ : S → H_C} {φ : K → H_I} {a : S → K → ℂ}
    (hf : IsProbDensity μ f)
    (hR_meas : MeasureTheory.AEStronglyMeasurable
      (fun s ↦ (InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
        (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I))) μ)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℂ φ) (ha : ∀ s, ∑ k, ‖a s k‖ ^ 2 = 1)
    (P : (H_C ⊗[ℂ] H_I) →ₗ[ℂ] (H_C ⊗[ℂ] H_I)) :
    detectionRate (integralMixedProspectState μ f ψ φ a) P =
      ∫ s, f s * decisionProb P (prospectState ψ φ a s) ∂μ :=
  falseAlarmRate_integralMixedProspectState hf hR_meas hψ hφ ha P

end TensorRates

section RiskAndPersuasion

/-- Prospect-theory probability weighting function $w(z; \epsilon) = z^\epsilon$. -/
noncomputable def prospectWeight (ε z : ℝ) : ℝ := z ^ ε

/-- Unfolding identity for `prospectWeight`. -/
lemma prospectWeight_def (ε z : ℝ) : prospectWeight ε z = z ^ ε := (rfl)

/-- Boundary value $w(0; \epsilon) = 0$ for $\epsilon > 0$. -/
@[simp, grind =] lemma prospectWeight_zero {ε : ℝ} (hε : 0 < ε) :
    prospectWeight ε 0 = 0 := Real.zero_rpow hε.ne'

/-- Boundary value $w(1; \epsilon) = 1$. -/
@[simp, grind =] lemma prospectWeight_one (ε : ℝ) : prospectWeight ε 1 = 1 := Real.one_rpow ε

/-- Linear exponent specialization $w(z; 1) = z$. -/
@[simp, grind =] lemma prospectWeight_one_exp (z : ℝ) :
    prospectWeight 1 z = z := Real.rpow_one z

/-- Linear exponent specialization $w(\cdot; 1) = \mathrm{id}$. -/
lemma prospectWeight_one_eq_id : prospectWeight 1 = id := funext Real.rpow_one

/-- Nonnegativity of $w(z; \epsilon)$ for $z \ge 0$. -/
lemma prospectWeight_nonneg (ε : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ prospectWeight ε z := Real.rpow_nonneg hz ε

/-- Strict monotonicity of $z \mapsto w(z; \epsilon)$ on $[0, \infty)$ for $\epsilon > 0$. -/
theorem strictMonoOn_prospectWeight {ε : ℝ} (hε : 0 < ε) :
    StrictMonoOn (prospectWeight ε) (Set.Ici 0) := fun _ hx _ _ hxy ↦ Real.rpow_lt_rpow hx hxy hε

/-- Weak monotonicity of $z \mapsto w(z; \epsilon)$ on $[0, 1]$ for $\epsilon > 0$. -/
theorem monotoneOn_prospectWeight {ε : ℝ} (hε : 0 < ε) :
    MonotoneOn (prospectWeight ε) (Set.Icc 0 1) :=
  (strictMonoOn_prospectWeight hε).monotoneOn.mono Set.Icc_subset_Ici_self

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Human receiver's prospect-weighted risk objective on a finite-dimensional Hilbert space. -/
noncomputable def humanWeightedRisk [FiniteDimensional ℂ H] (w : ℝ → ℝ) (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ)
    (ρ₁ ρ₀ P : H →ₗ[ℂ] H) (p₀ p₁ : ℝ) (Φ : H) : ℝ :=
  w (posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ * falseAlarmRate ρ₀ P) * u₀₁ +
    w (posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ * detectionRate ρ₁ P) * u₁₁ +
    w (posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ * (1 - falseAlarmRate ρ₀ P)) * u₀₀ +
    w (posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ * (1 - detectionRate ρ₁ P)) * u₁₀

/-- Unfolding identity for `humanWeightedRisk`. -/
lemma humanWeightedRisk_def [FiniteDimensional ℂ H] (w : ℝ → ℝ) (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ)
    (ρ₁ ρ₀ P : H →ₗ[ℂ] H) (p₀ p₁ : ℝ) (Φ : H) :
    humanWeightedRisk w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P p₀ p₁ Φ =
      w (posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ * falseAlarmRate ρ₀ P) * u₀₁ +
        w (posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ * detectionRate ρ₁ P) * u₁₁ +
        w (posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ * (1 - falseAlarmRate ρ₀ P)) * u₀₀ +
        w (posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ * (1 - detectionRate ρ₁ P)) * u₁₀ := (rfl)

private lemma mul_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    a * b ∈ Set.Icc 0 1 := ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

private lemma one_sub_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc 0 1) : 1 - a ∈ Set.Icc 0 1 :=
  ⟨by linarith [ha.2], by linarith [ha.1]⟩

/-- Dominance monotonicity of `humanWeightedRisk` under $u_{00}, u_{11} < 0$, $u_{01}, u_{10} > 0$,
and monotone $w$ on $[0, 1]$ when $P_F^* \le P_F'$ and $P_D' \le P_D^*$. -/
theorem humanWeightedRisk_mono [FiniteDimensional ℂ H] {w : ℝ → ℝ} (hw : MonotoneOn w (Set.Icc 0 1))
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {ρ₁ ρ₀ P₁ P₂ : H →ₗ[ℂ] H} {p₀ p₁ : ℝ} {Φ : H}
    (hq₀ : posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ ∈ Set.Icc 0 1)
    (hq₁ : posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ ∈ Set.Icc 0 1)
    (hPF₁ : falseAlarmRate ρ₀ P₁ ∈ Set.Icc 0 1) (hPF₂ : falseAlarmRate ρ₀ P₂ ∈ Set.Icc 0 1)
    (hPD₁ : detectionRate ρ₁ P₁ ∈ Set.Icc 0 1) (hPD₂ : detectionRate ρ₁ P₂ ∈ Set.Icc 0 1)
    (hPF : falseAlarmRate ρ₀ P₁ ≤ falseAlarmRate ρ₀ P₂)
    (hPD : detectionRate ρ₁ P₂ ≤ detectionRate ρ₁ P₁) :
    humanWeightedRisk w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P₁ p₀ p₁ Φ ≤
      humanWeightedRisk w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P₂ p₀ p₁ Φ := by
  set q₀ := posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ
  set q₁ := posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ
  rw [humanWeightedRisk_def, humanWeightedRisk_def]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (hw (mul_mem_Icc hq₀ hPF₁) (mul_mem_Icc hq₀ hPF₂)
      (mul_le_mul_of_nonneg_left hPF hq₀.1)) hu₀₁.le)
    (mul_le_mul_of_nonpos_right (hw (mul_mem_Icc hq₁ hPD₂) (mul_mem_Icc hq₁ hPD₁)
      (mul_le_mul_of_nonneg_left hPD hq₁.1)) hu₁₁.le))
    (mul_le_mul_of_nonpos_right (hw (mul_mem_Icc hq₀ (one_sub_mem_Icc hPF₂))
      (mul_mem_Icc hq₀ (one_sub_mem_Icc hPF₁))
      (mul_le_mul_of_nonneg_left (by linarith) hq₀.1)) hu₀₀.le))
    (mul_le_mul_of_nonneg_right (hw (mul_mem_Icc hq₁ (one_sub_mem_Icc hPD₁))
      (mul_mem_Icc hq₁ (one_sub_mem_Icc hPD₂))
      (mul_le_mul_of_nonneg_left (by linarith) hq₁.1)) hu₁₀.le)

/-- Follower optimality predicate for the human receiver on a finite-dimensional Hilbert space,
requiring strictly positive Bayes evidence $p_0 \mathrm{Re}\langle\Phi, \rho_0 \Phi\rangle +
p_1 \mathrm{Re}\langle\Phi, \rho_1 \Phi\rangle > 0$ so the quantum Bayes posteriors are
well-defined. -/
@[expose] def IsOptimalReceiverMeasurement [FiniteDimensional ℂ H] (w : ℝ → ℝ)
    (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ) (ρ₁ ρ₀ P_star : H →ₗ[ℂ] H) (p₀ p₁ : ℝ) (Φ : H) : Prop :=
  0 < p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re ∧
    P_star.IsPositive ∧ (1 - P_star).IsPositive ∧ ∀ P : H →ₗ[ℂ] H, P.IsPositive →
      (1 - P).IsPositive → humanWeightedRisk w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P_star p₀ p₁ Φ ≤
        humanWeightedRisk w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P p₀ p₁ Φ

/-- Unfolding characterization of `IsOptimalReceiverMeasurement`. -/
@[grind =] lemma isOptimalReceiverMeasurement_iff [FiniteDimensional ℂ H] (w : ℝ → ℝ)
    (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ) (ρ₁ ρ₀ P_star : H →ₗ[ℂ] H) (p₀ p₁ : ℝ) (Φ : H) :
    IsOptimalReceiverMeasurement w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P_star p₀ p₁ Φ ↔
      0 < p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re ∧
        P_star.IsPositive ∧ (1 - P_star).IsPositive ∧ ∀ P : H →ₗ[ℂ] H, P.IsPositive →
          (1 - P).IsPositive → humanWeightedRisk w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P_star p₀ p₁ Φ ≤
            humanWeightedRisk w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P p₀ p₁ Φ := Iff.rfl

/-- Sender–receiver Bayesian persuasion Stackelberg equilibrium on a finite-dimensional
Hilbert space. -/
@[expose] def IsBayesianPersuasionSolution [FiniteDimensional ℂ H]
    (V : (H →ₗ[ℂ] H) → (H →ₗ[ℂ] H) → (H →ₗ[ℂ] H) → ℝ) (w : ℝ → ℝ)
    (u₀₀ u₀₁ u₁₀ u₁₁ p₀ p₁ : ℝ) (Φ : H) (ρ₁_star ρ₀_star P_star : H →ₗ[ℂ] H) : Prop :=
  QuantumInformation.IsDensityOperator ρ₁_star ∧ QuantumInformation.IsDensityOperator ρ₀_star ∧
    IsOptimalReceiverMeasurement w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁_star ρ₀_star P_star p₀ p₁ Φ ∧
    ∀ ρ₁ ρ₀ P : H →ₗ[ℂ] H, QuantumInformation.IsDensityOperator ρ₁ →
      QuantumInformation.IsDensityOperator ρ₀ →
      IsOptimalReceiverMeasurement w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P p₀ p₁ Φ →
      V ρ₁ ρ₀ P ≤ V ρ₁_star ρ₀_star P_star

/-- Unfolding characterization of `IsBayesianPersuasionSolution`. -/
@[grind =] lemma isBayesianPersuasionSolution_iff [FiniteDimensional ℂ H]
    (V : (H →ₗ[ℂ] H) → (H →ₗ[ℂ] H) → (H →ₗ[ℂ] H) → ℝ) (w : ℝ → ℝ)
    (u₀₀ u₀₁ u₁₀ u₁₁ p₀ p₁ : ℝ) (Φ : H) (ρ₁_star ρ₀_star P_star : H →ₗ[ℂ] H) :
    IsBayesianPersuasionSolution V w u₀₀ u₀₁ u₁₀ u₁₁ p₀ p₁ Φ ρ₁_star ρ₀_star P_star ↔
      QuantumInformation.IsDensityOperator ρ₁_star ∧ QuantumInformation.IsDensityOperator ρ₀_star ∧
        IsOptimalReceiverMeasurement w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁_star ρ₀_star P_star p₀ p₁ Φ ∧
        ∀ ρ₁ ρ₀ P : H →ₗ[ℂ] H, QuantumInformation.IsDensityOperator ρ₁ →
          QuantumInformation.IsDensityOperator ρ₀ →
          IsOptimalReceiverMeasurement w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P p₀ p₁ Φ →
          V ρ₁ ρ₀ P ≤ V ρ₁_star ρ₀_star P_star := Iff.rfl

end RiskAndPersuasion

end Papers.arxiv_2303_11566
