module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2303_08431.DesignMatrixSubgaussian

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Whitened Sub-Gaussianity and High-Probability Parameter Recovery

This file formalizes the whitening analysis for the augmented covariate vector under the
Gaussian-Dirac exploration law (`isSubgaussianTailVec_whitened_regFeature`) and the sharp repaired
high-probability design-matrix invertibility and exact `(A, B, C)` and `K^{lin}` recovery theorem
(`prop_inv_design_matrix_repaired`) from `arXiv:2303.08431v1`.

## Main declarations

* `Papers.arxiv_2303_08431.alg2WhitenedSubgParam`, `prop41D1`, `prop41D2`, `prop41D1_pos`,
  `prop41D2_pos`: explicit sub-Gaussian whitening and sample-complexity constants.
* `Papers.arxiv_2303_08431.isSubgaussianTailVec_whitened_regFeature`: spectral lower bound on
  the population second moment `Σ`, spectral-norm bound on `Σ^{-1/2}`, and sub-Gaussianity and
  isotropicity of `Σ^{-1/2} φ_reg(x₀, u₀)`.
* `Papers.arxiv_2303_08431.prop_inv_design_matrix_repaired`: high-probability design-matrix
  invertibility and exact recovery of `Θ`, `(A, B, C)`, `P`, `K₁^{lin}`, `K₂^{lin}`, and
  `K^{lin}` above the additive sample-complexity threshold.

## Source correspondence

* `arxiv.tex`, Sections 4.1 and 6.1.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### 5a. Whitened Sub-Gaussianity and Repaired High-Probability Recovery -/

/-- Explicit sub-Gaussian tail parameter of the whitened covariate `Σ^{-1/2} φ_reg(x₀, u₀)` under
the Gaussian-Dirac exploration control law. -/
def alg2WhitenedSubgParam (ℓ D₀ σ_x : ℝ) : ℝ :=
  (Real.sqrt (min σ_x (1 / 2)))⁻¹ * max (4 * Real.sqrt (1 + ℓ ^ 2) * D₀) (2 * Real.sqrt 2)

/-- Explicit sample-complexity constant `d₁(ℓ, D₀, σ_x) > 0` for high-probability design-matrix
invertibility. -/
def prop41D1 (ℓ D₀ σ_x : ℝ) : ℝ := vershyninD1 (alg2WhitenedSubgParam ℓ D₀ σ_x)

/-- Explicit sample-complexity constant `d₂(ℓ, D₀, σ_x) > 0` for high-probability design-matrix
invertibility. -/
def prop41D2 (ℓ D₀ σ_x : ℝ) : ℝ := vershyninD2 (alg2WhitenedSubgParam ℓ D₀ σ_x)

theorem alg2WhitenedSubgParam_def (ℓ D₀ σ_x : ℝ) :
    alg2WhitenedSubgParam ℓ D₀ σ_x =
      (Real.sqrt (min σ_x (1 / 2)))⁻¹ *
        max (4 * Real.sqrt (1 + ℓ ^ 2) * D₀) (2 * Real.sqrt 2) := by rfl

theorem prop41D1_def (ℓ D₀ σ_x : ℝ) :
    prop41D1 ℓ D₀ σ_x = vershyninD1 (alg2WhitenedSubgParam ℓ D₀ σ_x) := by rfl

theorem prop41D2_def (ℓ D₀ σ_x : ℝ) :
    prop41D2 ℓ D₀ σ_x = vershyninD2 (alg2WhitenedSubgParam ℓ D₀ σ_x) := by rfl

/-- Strict positivity of `prop41D1`. -/
theorem prop41D1_pos (ℓ D₀ σ_x : ℝ) : 0 < prop41D1 ℓ D₀ σ_x := vershyninD1_pos _

/-- Strict positivity of `prop41D2`. -/
theorem prop41D2_pos (ℓ D₀ σ_x : ℝ) : 0 < prop41D2 ℓ D₀ σ_x := vershyninD2_pos _

private lemma memLp_alg2ControlLaw {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {u₀ : Ω → EuclideanSpace ℝ (Fin p)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hu₀_meas : Measurable u₀) (hu₀ : HasLaw u₀ (alg2ControlLaw p) P) : MemLp u₀ 2 P := by
  have hsubg := isSubgaussianTailVec_alg2ControlLaw hu₀
  rw [memLp_two_iff_integrable_sq_norm hu₀_meas.aestronglyMeasurable]
  have heq : (fun ω ↦ ‖u₀ ω‖ ^ 2) =
      fun ω ↦ ∑ j : Fin p, ⟪u₀ ω, EuclideanSpace.single j 1⟫_ℝ ^ 2 := by
    ext ω; simp [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_single_right]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun j _ ↦ hsubg.integrable_sq_inner (by simp)
    (((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable).comp
      hu₀_meas).aestronglyMeasurable

private lemma moments_inner_alg2ControlLaw {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {u₀ : Ω → EuclideanSpace ℝ (Fin p)} {P : Measure Ω}
    (hu₀_meas : Measurable u₀) (hu₀ : HasLaw u₀ (alg2ControlLaw p) P)
    (w : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ⟪w, u₀ ω⟫_ℝ ∂P = 0 ∧ ∫ ω, ⟪w, u₀ ω⟫_ℝ ^ 2 ∂P = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  let γ : Measure (EuclideanSpace ℝ (Fin p)) :=
    multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)
  let L : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ ⟪w, u⟫_ℝ
  have hL_meas : Measurable L :=
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable
  have hmap_γ : γ.map L = gaussianReal 0 (‖w‖ ^ 2).toNNReal := by
    have h := TauCeti.Probability.map_inner_multivariateGaussian 0 w Matrix.PosDef.one.posSemidef
    have h1 : ⟪w, (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin w⟫_ℝ = ‖w‖ ^ 2 := by
      have heq : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin w = w := by simp
      rw [heq, real_inner_self_eq_norm_sq]
    rwa [inner_zero_right, h1] at h
  have hInt_γ1 : Integrable L γ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := (‖w‖ ^ 2).toNNReal) 1).integrable le_rfl
    rw [← hmap_γ] at h
    exact (integrable_map_measure h.aestronglyMeasurable hL_meas.aemeasurable).mp h
  have hInt_γ2 : Integrable (fun u ↦ L u ^ 2) γ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := (‖w‖ ^ 2).toNNReal) 2).integrable_norm_pow
      two_ne_zero
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (γ.map L) := by rw [hmap_γ]; simpa using h
    exact (integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable
      hL_meas.aemeasurable).mp h2
  have hmean_γ : ∫ u, L u ∂γ = 0 := by
    have h := integral_map hL_meas.aemeasurable (f := fun x : ℝ ↦ x)
      measurable_id.aestronglyMeasurable (μ := γ)
    rw [hmap_γ, integral_id_gaussianReal] at h; exact h.symm
  have hsq_γ : ∫ u, L u ^ 2 ∂γ = ‖w‖ ^ 2 := by
    have h := integral_map hL_meas.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).measurable.aestronglyMeasurable (μ := γ)
    have hvar : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (‖w‖ ^ 2).toNNReal = ‖w‖ ^ 2 := by
      change ∫ x : ℝ, id x ^ 2 ∂gaussianReal 0 (‖w‖ ^ 2).toNNReal = ‖w‖ ^ 2
      rw [← variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_gaussianReal,
        variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg ‖w‖)]
    rw [hmap_γ, hvar] at h; exact h.symm
  have hdir1 : Integrable L (Measure.dirac 0) := integrable_dirac (by simp [L])
  have hdir2 : Integrable (fun u ↦ L u ^ 2) (Measure.dirac 0) := integrable_dirac (by simp [L])
  have hc_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  constructor
  · change ∫ ω, L (u₀ ω) ∂P = 0
    rw [← integral_map hu₀_meas.aemeasurable hL_meas.aestronglyMeasurable, hu₀.map_eq,
      alg2ControlLaw_def, integral_add_measure (hInt_γ1.smul_measure hc_ne)
        (hdir1.smul_measure hc_ne),
      integral_smul_measure, integral_smul_measure, hmean_γ,
      integral_dirac' L 0 hL_meas.stronglyMeasurable]
    simp [L]
  · have hL2_meas : Measurable (fun u ↦ L u ^ 2) := (continuous_pow 2).measurable.comp hL_meas
    have hpull : ∫ ω, L (u₀ ω) ^ 2 ∂P = ∫ u, L u ^ 2 ∂(P.map u₀) :=
      (integral_map hu₀_meas.aemeasurable (f := fun u ↦ L u ^ 2)
        hL2_meas.aestronglyMeasurable).symm
    change ∫ ω, L (u₀ ω) ^ 2 ∂P = (1 / 2 : ℝ) * ‖w‖ ^ 2
    rw [hpull, hu₀.map_eq, alg2ControlLaw_def,
      integral_add_measure (hInt_γ2.smul_measure hc_ne) (hdir2.smul_measure hc_ne),
      integral_smul_measure, integral_smul_measure, hsq_γ,
      integral_dirac' (fun u ↦ L u ^ 2) 0 hL2_meas.stronglyMeasurable, ENNReal.toReal_inv]
    simp only [L, inner_zero_right, zero_pow two_ne_zero, smul_eq_mul]
    norm_num

private lemma continuous_regFeature {n p d : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} (hφ : Continuous φ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      regFeature φ z.1 z.2) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦ regFeature φ z.1 z.2) =
      (WithLp.toLp 2) ∘ fun z k ↦ regFeature φ z.1 z.2 k := rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + p + d) ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  obtain ⟨s, rfl⟩ := (regIdxEquiv n p d).surjective k
  rcases s with (i | j) | l
  · simp only [regFeature_state]
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_fst
  · simp only [regFeature_control]
    exact (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp continuous_snd
  · simp only [regFeature_feat]
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).comp (hφ.comp continuous_fst)

private lemma isSubgaussianTailVec_regFeature {Ω : Type*} [MeasurableSpace Ω] {n p d : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ℓ ℓ' D₀ σ_x : ℝ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u₀ : Ω → EuclideanSpace ℝ (Fin p)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hx₀ : HasLaw x₀ μ₀ P) (hu₀ : HasLaw u₀ (alg2ControlLaw p) P) :
    IsSubgaussianTailVec (fun ω ↦ regFeature φ (x₀ ω) (u₀ ω))
      (max (4 * Real.sqrt (1 + ℓ ^ 2) * D₀) (2 * Real.sqrt 2)) P := by
  rw [initDistrAssump_iff] at hμ₀
  let B_x := Real.sqrt (1 + ℓ ^ 2) * D₀
  let K₀ := max (4 * Real.sqrt (1 + ℓ ^ 2) * D₀) (2 * Real.sqrt 2)
  have hBx_pos : 0 < B_x := mul_pos (Real.sqrt_pos.mpr (by positivity)) hμ₀.2.1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨hK₀_pos, fun v hv t ht ↦ ?_⟩
  by_cases htB : t ≤ 2 * B_x
  · have h4B : 4 * B_x ≤ K₀ := by simp only [K₀, B_x, ← mul_assoc]; exact le_max_left _ _
    have hdiv : (t / K₀) ^ 2 ≤ 1 / 4 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hK₀_pos)]
      have h1 : t ^ 2 ≤ (2 * B_x) ^ 2 := pow_le_pow_left₀ ht htB 2
      have h2 : (4 * B_x) ^ 2 ≤ K₀ ^ 2 := pow_le_pow_left₀ (by positivity) h4B 2
      linarith
    have hexp : 3 / 4 ≤ Real.exp (-(t / K₀) ^ 2) := by
      linarith [Real.add_one_le_exp (-(t / K₀) ^ 2)]
    have hprob : P.real {ω | t < |⟪regFeature φ (x₀ ω) (u₀ ω), v⟫_ℝ|} ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := P) (Set.subset_univ _)
    linarith
  · push Not at htB
    have hP_bad : P {ω | D₀ < ‖x₀ ω‖} = 0 := by
      have hae := ae_norm_le_of_hasLaw hx₀ hμ₀.2.2.2.1
      rw [ae_iff] at hae; convert hae using 2; ext ω; simp
    have hnorm_v : ‖projPsi v‖ ^ 2 + ‖projCtrl v‖ ^ 2 = 1 := by
      rw [← norm_sq_eq_projPsi_add_projCtrl, hv, one_pow]
    have hnorm_psi_v : ‖projPsi v‖ ≤ 1 :=
      (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith [sq_nonneg ‖projCtrl v‖])
    have hnorm_ctrl_v : ‖projCtrl v‖ ≤ 1 :=
      (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith [sq_nonneg ‖projPsi v‖])
    have hpsi_bd : ∀ ω, ‖x₀ ω‖ ≤ D₀ → |⟪projPsi v, psi φ (x₀ ω)⟫_ℝ| ≤ B_x := fun ω hω ↦
      (abs_real_inner_le_norm _ _).trans <| by
        calc ‖projPsi v‖ * ‖psi φ (x₀ ω)‖
            ≤ 1 * (Real.sqrt (1 + ℓ ^ 2) * D₀) :=
              mul_le_mul hnorm_psi_v
                ((norm_psi_le hφ (x₀ ω)).trans (mul_le_mul_of_nonneg_left hω (by positivity)))
                (norm_nonneg _) zero_le_one
          _ = B_x := one_mul _
    by_cases hc : projCtrl v = 0
    · have hsub : {ω | t < |⟪regFeature φ (x₀ ω) (u₀ ω), v⟫_ℝ|} ⊆ {ω | D₀ < ‖x₀ ω‖} :=
        fun ω hω ↦ by
          by_contra hle; simp only [Set.mem_ofPred_eq, not_lt] at hle hω
          rw [real_inner_comm, inner_regFeature_eq, hc, inner_zero_left, add_zero] at hω
          linarith [hpsi_bd ω hle]
      have h0 : P {ω | t < |⟪regFeature φ (x₀ ω) (u₀ ω), v⟫_ℝ|} = 0 :=
        measure_mono_null hsub hP_bad
      rw [Measure.real, h0, ENNReal.toReal_zero]; positivity
    · have hc_pos : 0 < ‖projCtrl v‖ := norm_pos_iff.mpr hc
      let w : EuclideanSpace ℝ (Fin p) := ‖projCtrl v‖⁻¹ • projCtrl v
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
          inv_mul_cancel₀ hc_pos.ne']
      let T : Set Ω := {ω | t / 2 < |⟪u₀ ω, w⟫_ℝ|}
      have hsub : {ω | t < |⟪regFeature φ (x₀ ω) (u₀ ω), v⟫_ℝ|} ⊆ {ω | D₀ < ‖x₀ ω‖} ∪ T :=
        fun ω hω ↦ by
          by_cases hle : D₀ < ‖x₀ ω‖
          · exact Or.inl hle
          · refine Or.inr ?_
            simp only [Set.mem_ofPred_eq, not_lt, T] at hle hω ⊢
            rw [real_inner_comm, inner_regFeature_eq] at hω
            have htri := abs_add_le ⟪projPsi v, psi φ (x₀ ω)⟫_ℝ ⟪projCtrl v, u₀ ω⟫_ℝ
            have hctrl_gt : t / 2 < |⟪projCtrl v, u₀ ω⟫_ℝ| := by linarith [hpsi_bd ω hle]
            have hrel : |⟪projCtrl v, u₀ ω⟫_ℝ| = ‖projCtrl v‖ * |⟪u₀ ω, w⟫_ℝ| := by
              have h1 : ⟪u₀ ω, w⟫_ℝ = ‖projCtrl v‖⁻¹ * ⟪projCtrl v, u₀ ω⟫_ℝ := by
                simp [w, inner_smul_right, real_inner_comm]
              rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hc_pos), ← mul_assoc,
                mul_inv_cancel₀ hc_pos.ne', one_mul]
            nlinarith [abs_nonneg ⟪u₀ ω, w⟫_ℝ]
      have hP_le : P.real {ω | t < |⟪regFeature φ (x₀ ω) (u₀ ω), v⟫_ℝ|} ≤ P.real T := by
        refine ENNReal.toReal_mono (measure_ne_top P T) ?_
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hP_bad, zero_add]))
      have htail_u := (isSubgaussianTailVec_alg2ControlLaw hu₀).2 w hw (t / 2) (by linarith)
      have hexp_le : -(t / 2 / Real.sqrt 2) ^ 2 ≤ -(t / K₀) ^ 2 := by
        have hK8 : (2 * Real.sqrt 2) ^ 2 ≤ K₀ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        have hsq8 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, hsq2]; norm_num
        have hdiv_le : (t / K₀) ^ 2 ≤ t ^ 2 / 8 := by
          rw [div_pow]
          exact div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) (by linarith)
        have hlhs : (t / 2 / Real.sqrt 2) ^ 2 = t ^ 2 / 8 := by
          rw [div_pow, div_pow, hsq2]; ring
        linarith
      exact hP_le.trans
        (htail_u.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two))

/-- Quantitative positive-definiteness lower bound on `Σ`, spectral-norm bound on `Σ^{-1/2}`, and
isotropicity and sub-Gaussianity of the whitened covariate `Σ^{-1/2} φ_reg(x₀, u₀)` under the
Gaussian-Dirac exploration control law. -/
theorem isSubgaussianTailVec_whitened_regFeature {Ω : Type*} [MeasurableSpace Ω] {n p d : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ℓ ℓ' D₀ σ_x : ℝ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u₀ : Ω → EuclideanSpace ℝ (Fin p)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hx₀_meas : Measurable x₀) (hu₀_meas : Measurable u₀)
    (hx₀ : HasLaw x₀ μ₀ P) (hu₀ : HasLaw u₀ (alg2ControlLaw p) P) (hindep : IndepFun x₀ u₀ P) :
    let S_reg := popRegSecondMoment φ x₀ u₀ P
    let W := Matrix.posDefInvSqrt S_reg
    S_reg.PosDef ∧
      (∀ s : EuclideanSpace ℝ (Fin (n + p + d)),
        min σ_x (1 / 2) * ‖s‖ ^ 2 ≤ ⟪s, S_reg.toEuclideanLin s⟫_ℝ) ∧
      Matrix.spectralNorm W ≤ (Real.sqrt (min σ_x (1 / 2)))⁻¹ ∧
      IsSubgaussianTailVec (fun ω ↦ W.toEuclideanLin (regFeature φ (x₀ ω) (u₀ ω)))
        (alg2WhitenedSubgParam ℓ D₀ σ_x) P ∧
      ∫ ω, Matrix.vecMulVec (W.toEuclideanLin (regFeature φ (x₀ ω) (u₀ ω))).ofLp
          (W.toEuclideanLin (regFeature φ (x₀ ω) (u₀ ω))).ofLp ∂P = 1 := by
  dsimp only
  let S_reg := popRegSecondMoment φ x₀ u₀ P
  let W := Matrix.posDefInvSqrt S_reg
  have hu₀_sq : MemLp u₀ 2 P := memLp_alg2ControlLaw hu₀_meas hu₀
  have hPosDef : S_reg.PosDef := posDef_popRegSecondMoment hφ hμ₀ hx₀ hindep hu₀_sq hu₀_meas
    fun w hw ↦ (measureReal_inner_pos_alg2ControlLaw hu₀ hw).2
  have hInt : ∀ i j, Integrable
      (fun ω ↦ Matrix.vecMulVec (regFeature φ (x₀ ω) (u₀ ω)).ofLp
        (regFeature φ (x₀ ω) (u₀ ω)).ofLp i j) P :=
    fun i j ↦ (memLp_regFeature_coord hφ hμ₀ hx₀ hu₀_sq i).integrable_mul
      (memLp_regFeature_coord hφ hμ₀ hx₀ hu₀_sq j)
  have hμ₀' := initDistrAssump_iff.mp hμ₀
  have _ : IsProbabilityMeasure μ₀ := hμ₀'.1
  have hQuad : ∀ s : EuclideanSpace ℝ (Fin (n + p + d)),
      min σ_x (1 / 2) * ‖s‖ ^ 2 ≤ ⟪s, S_reg.toEuclideanLin s⟫_ℝ := by
    intro s
    obtain ⟨hquad_eq, _⟩ := dotProduct_integral_vecMulVec hInt s
    have hinner_eq :
        ⟪s, S_reg.toEuclideanLin s⟫_ℝ = ∫ ω, ⟪s, regFeature φ (x₀ ω) (u₀ ω)⟫_ℝ ^ 2 ∂P := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change s.ofLp ⬝ᵥ (S_reg *ᵥ s.ofLp) = _
      rw [show S_reg = popRegSecondMoment φ x₀ u₀ P from rfl, popRegSecondMoment_def]
      exact hquad_eq
    let f_x : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪projPsi s, psi φ x⟫_ℝ
    let f_u : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ ⟪projCtrl s, u⟫_ℝ
    have hfx_meas : Measurable f_x :=
      (Continuous.inner (𝕜 := ℝ) continuous_const (continuous_psi hφ.continuous)).measurable
    have hfu_meas : Measurable f_u :=
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable
    let X : Ω → ℝ := f_x ∘ x₀
    let U : Ω → ℝ := f_u ∘ u₀
    have hae_x : ∀ᵐ ω ∂P, ‖x₀ ω‖ ≤ D₀ := ae_norm_le_of_hasLaw hx₀ hμ₀'.2.2.2.1
    have hX_lp : MemLp X 2 P := by
      refine MemLp.of_bound (hfx_meas.comp hx₀_meas).aestronglyMeasurable
        (‖projPsi s‖ * (Real.sqrt (1 + ℓ ^ 2) * D₀)) (hae_x.mono fun ω hω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left
          ((norm_psi_le hφ (x₀ ω)).trans (mul_le_mul_of_nonneg_left hω (by positivity)))
          (norm_nonneg _))
    let Lu : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := f_u
          map_add' := fun a b ↦ inner_add_right _ a b
          map_smul' := fun c a ↦ inner_smul_right _ a c }
    have hU_lp : MemLp U 2 P := Lu.comp_memLp' hu₀_sq
    have hInt_X2 : Integrable (fun ω ↦ X ω ^ 2) P := hX_lp.integrable_sq
    have hInt_U2 : Integrable (fun ω ↦ U ω ^ 2) P := hU_lp.integrable_sq
    have hInt_XU : Integrable (fun ω ↦ X ω * U ω) P := hX_lp.integrable_mul hU_lp
    have hXU_indep : IndepFun X U P := hindep.comp hfx_meas hfu_meas
    obtain ⟨hU_mean, hU_sq⟩ := moments_inner_alg2ControlLaw hu₀_meas hu₀ (projCtrl s)
    have hcross_zero : ∫ ω, X ω * U ω ∂P = 0 := by
      change ∫ ω, (X * U) ω ∂P = 0
      rw [hXU_indep.integral_mul_eq_mul_integral (hfx_meas.comp hx₀_meas).aestronglyMeasurable
        (hfu_meas.comp hu₀_meas).aestronglyMeasurable]
      change (∫ ω, X ω ∂P) * (∫ ω, ⟪projCtrl s, u₀ ω⟫_ℝ ∂P) = 0
      rw [hU_mean, mul_zero]
    have hInt_X2_2XU : Integrable (fun ω ↦ X ω ^ 2 + 2 * (X ω * U ω)) P :=
      hInt_X2.add (hInt_XU.const_mul 2)
    have hexpand : ∫ ω, ⟪s, regFeature φ (x₀ ω) (u₀ ω)⟫_ℝ ^ 2 ∂P =
        ∫ ω, X ω ^ 2 ∂P + (1 / 2 : ℝ) * ‖projCtrl s‖ ^ 2 := by
      calc ∫ ω, ⟪s, regFeature φ (x₀ ω) (u₀ ω)⟫_ℝ ^ 2 ∂P
          = ∫ ω, (X ω ^ 2 + 2 * (X ω * U ω)) + U ω ^ 2 ∂P :=
            integral_congr_ae (ae_of_all _ fun ω ↦ by
              simp only [X, U, f_x, f_u, Function.comp_apply, inner_regFeature_eq]; ring)
        _ = (∫ ω, X ω ^ 2 ∂P + 2 * ∫ ω, X ω * U ω ∂P) + ∫ ω, U ω ^ 2 ∂P := by
            rw [integral_add hInt_X2_2XU hInt_U2,
              integral_add hInt_X2 (hInt_XU.const_mul 2), integral_const_mul]
        _ = ∫ ω, X ω ^ 2 ∂P + (1 / 2 : ℝ) * ‖projCtrl s‖ ^ 2 := by
            rw [hcross_zero, mul_zero, add_zero]; exact congrArg (_ + ·) hU_sq
    have hX_ge : σ_x * ‖projPsi s‖ ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P := by
      have hmap : ∫ ω, X ω ^ 2 ∂P = ∫ x, f_x x ^ 2 ∂μ₀ := by
        rw [← hx₀.map_eq]
        exact (integral_map hx₀_meas.aemeasurable (f := fun x ↦ f_x x ^ 2)
          ((continuous_pow 2).measurable.comp hfx_meas).aestronglyMeasurable).symm
      rw [hmap]
      exact (psi_quad_ge hφ hμ₀ (projPsi s)).1
    rw [hinner_eq, hexpand, norm_sq_eq_projPsi_add_projCtrl]
    have h1 : min σ_x (1 / 2) * ‖projPsi s‖ ^ 2 ≤ σ_x * ‖projPsi s‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min σ_x (1 / 2) * ‖projCtrl s‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖projCtrl s‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  have hc_pos : 0 < min σ_x (1 / 2) := lt_min hμ₀'.2.2.1 (by norm_num)
  have hsqrt_c_pos : 0 < Real.sqrt (min σ_x (1 / 2)) := Real.sqrt_pos.mpr hc_pos
  have hSpecW : Matrix.spectralNorm W ≤ (Real.sqrt (min σ_x (1 / 2)))⁻¹ := by
    refine (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hsqrt_c_pos.le)).mpr fun y ↦ ?_
    let s := W.toEuclideanLin y
    have hcov_s : (Matrix.covSqrt S_reg).toEuclideanLin s = y := by
      change (Matrix.covSqrt S_reg).toEuclideanLin (W.toEuclideanLin y) = y
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hPosDef.covSqrt_mul_posDefInvSqrt]
      simp
    have hgram_s : ⟪s, S_reg.toEuclideanLin s⟫_ℝ = ‖y‖ ^ 2 := by
      have hS_eq : S_reg = (Matrix.covSqrt S_reg)ᵀ * Matrix.covSqrt S_reg := by
        rw [(Matrix.isSymm_covSqrt S_reg).eq, hPosDef.posSemidef.covSqrt_mul_self]
      rw [hS_eq, inner_gram_toEuclideanLin, hcov_s]
    have hq := hQuad s
    rw [hgram_s] at hq
    have hsq : (Real.sqrt (min σ_x (1 / 2)) * ‖s‖) ^ 2 ≤ ‖y‖ ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hc_pos.le]
    have hle : Real.sqrt (min σ_x (1 / 2)) * ‖s‖ ≤ ‖y‖ :=
      (sq_le_sq₀ (mul_nonneg hsqrt_c_pos.le (norm_nonneg s)) (norm_nonneg y)).mp hsq
    calc ‖W.toEuclideanLin y‖ = (Real.sqrt (min σ_x (1 / 2)))⁻¹ *
          (Real.sqrt (min σ_x (1 / 2)) * ‖s‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsqrt_c_pos.ne', one_mul]
      _ ≤ (Real.sqrt (min σ_x (1 / 2)))⁻¹ * ‖y‖ :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsqrt_c_pos.le)
  have hSubgY : IsSubgaussianTailVec
      (fun ω ↦ W.toEuclideanLin (regFeature φ (x₀ ω) (u₀ ω)))
      (alg2WhitenedSubgParam ℓ D₀ σ_x) P := by
    rw [alg2WhitenedSubgParam_def]
    exact (isSubgaussianTailVec_regFeature hφ hμ₀ hx₀ hu₀).comp_toEuclideanLin W
      (inv_pos.mpr hsqrt_c_pos) hSpecW
  have hIsoY : ∫ ω, Matrix.vecMulVec (W.toEuclideanLin (regFeature φ (x₀ ω) (u₀ ω))).ofLp
      (W.toEuclideanLin (regFeature φ (x₀ ω) (u₀ ω))).ofLp ∂P = 1 := by
    let Y : Ω → EuclideanSpace ℝ (Fin (n + p + d)) :=
      fun ω ↦ W.toEuclideanLin (regFeature φ (x₀ ω) (u₀ ω))
    have hY_meas : Measurable Y :=
      (LinearMap.toContinuousLinearMap W.toEuclideanLin).continuous.measurable.comp
        ((continuous_regFeature hφ.continuous).measurable.comp (hx₀_meas.prodMk hu₀_meas))
    have hIntY : ∀ i j, Integrable (fun ω ↦ Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp i j) P := by
      intro i j
      let e₁ : EuclideanSpace ℝ (Fin (n + p + d)) := EuclideanSpace.single i 1
      let e₂ : EuclideanSpace ℝ (Fin (n + p + d)) := EuclideanSpace.single j 1
      have hm₁ : AEStronglyMeasurable (fun ω ↦ ⟪Y ω, e₁⟫_ℝ) P :=
        ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable.comp
          hY_meas).aestronglyMeasurable
      have hm₂ : AEStronglyMeasurable (fun ω ↦ ⟪Y ω, e₂⟫_ℝ) P :=
        ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable.comp
          hY_meas).aestronglyMeasurable
      refine (hSubgY.integrable_inner_mul_inner hSubgY e₁ e₂ hm₁ hm₂).congr (ae_of_all _ fun ω ↦ ?_)
      simp only [e₁, e₂, EuclideanSpace.inner_single_right, Matrix.vecMulVec_apply, one_mul,
        starRingEnd_apply, star_trivial]
      rfl
    have hS_sqrt : S_reg = Matrix.covSqrt S_reg * Matrix.covSqrt S_reg :=
      hPosDef.posSemidef.covSqrt_mul_self.symm
    have hW_S_W : W * S_reg * Wᵀ = 1 := by
      calc W * S_reg * Wᵀ
          = (W * (Matrix.covSqrt S_reg * Matrix.covSqrt S_reg)) * W := by
            rw [hPosDef.isSymm_posDefInvSqrt.eq]
            exact congrArg (· * W) (congrArg (W * ·) hS_sqrt)
        _ = (W * Matrix.covSqrt S_reg) * (Matrix.covSqrt S_reg * W) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by
            rw [hPosDef.posDefInvSqrt_mul_covSqrt, hPosDef.covSqrt_mul_posDefInvSqrt]
        _ = 1 := Matrix.mul_one 1
    ext i j
    change (∫ ω, Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp ∂P) i j = (1 : Matrix _ _ ℝ) i j
    rw [matrix_integral_apply hIntY i j, ← hW_S_W]
    have hfn : (fun ω ↦ Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp i j) =
        fun ω ↦ ∑ s, ∑ r, W i r * (Matrix.vecMulVec (regFeature φ (x₀ ω) (u₀ ω)).ofLp
          (regFeature φ (x₀ ω) (u₀ ω)).ofLp r s * W j s) := by
      ext ω
      simp only [Y, Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfn, integral_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum Finset.univ fun r _ ↦ ((hInt r s).mul_const _).const_mul _]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun r _ ↦ ((hInt r s).mul_const _).const_mul _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, integral_mul_const]
    have hentry : S_reg r s = ∫ ω, Matrix.vecMulVec (regFeature φ (x₀ ω) (u₀ ω)).ofLp
        (regFeature φ (x₀ ω) (u₀ ω)).ofLp r s ∂P := by
      change (popRegSecondMoment φ x₀ u₀ P) r s = _
      rw [popRegSecondMoment_def, matrix_integral_apply hInt r s]
    rw [← hentry, mul_assoc]
  exact ⟨hPosDef, hQuad, hSpecW, hSubgY, hIsoY⟩

/-- High-probability design-matrix invertibility and exact recovery of `Θ`, `(A, B, C)`, `P`,
`K₁^{lin}`, `K₂^{lin}`, and `K^{lin}` whenever the sample size satisfies
`(prop41D1 ℓ D₀ σ_x √(n + p + d) + √((1 / prop41D2 ℓ D₀ σ_x) log(2 / ν)))^2 < N`. -/
theorem prop_inv_design_matrix_repaired {Ω : Type*} [MeasurableSpace Ω] {N n p d : ℕ}
    (hk : 1 ≤ n + p + d) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ℓ ℓ' D₀ σ_x ν : ℝ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {x₀ : Fin N → Ω → EuclideanSpace ℝ (Fin n)} {u₀ : Fin N → Ω → EuclideanSpace ℝ (Fin p)}
    {P : Measure Ω} (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hSample : IsAlg2Sample μ₀ x₀ u₀ P) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hN : (prop41D1 ℓ D₀ σ_x * Real.sqrt (n + p + d : ℕ) +
      Real.sqrt ((1 / prop41D2 ℓ D₀ σ_x) * Real.log (2 / ν))) ^ 2 < (N : ℝ)) :
    1 - ν ≤ P.real {ω |
      let Φ_N := designMat φ (fun i ↦ x₀ i ω) (fun i ↦ u₀ i ω)
      let X_N := respMat A B C φ (fun i ↦ x₀ i ω) (fun i ↦ u₀ i ω)
      IsUnit (Φ_Nᵀ * Φ_N) ∧
        olsTheta Φ_N X_N = trueTheta A B C ∧
        olsA Φ_N X_N = A ∧ olsB Φ_N X_N = B ∧ olsC Φ_N X_N = C ∧
        olsDareP Φ_N X_N Q R = dareP A B Q R ∧
        olsLinK1 Φ_N X_N Q R = linK1 A B Q R ∧
        olsLinK2 Φ_N X_N Q R = linK2 A B C Q R ∧
        olsLinK Φ_N X_N Q R = linK A B C Q R} := by
  obtain ⟨hP_prob, h_indep_xu, hx_meas, hu_meas, hx_law, hu_law, hxu_indep⟩ :=
    (isAlg2Sample_def μ₀ x₀ u₀ P).mp hSample
  have _ : IsProbabilityMeasure P := hP_prob
  have _ : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hμ₀).1
  have hN_pos_real : (0 : ℝ) < N := lt_of_le_of_lt (sq_nonneg _) hN
  have hN1 : 1 ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (by intro h0; simp [h0] at hN_pos_real)
  let Qprod := μ₀.prod (alg2ControlLaw p)
  have hProd_fst : HasLaw (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → _)
      μ₀ Qprod := measurePreserving_fst.hasLaw
  have hProd_snd : HasLaw (Prod.snd : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → _)
      (alg2ControlLaw p) Qprod := measurePreserving_snd.hasLaw
  have hProd_indep : IndepFun
      (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → _) Prod.snd Qprod :=
    indepFun_prod measurable_id measurable_id
  let S_reg := popRegSecondMoment φ Prod.fst Prod.snd Qprod
  let W := Matrix.posDefInvSqrt S_reg
  have hWhiteProd := isSubgaussianTailVec_whitened_regFeature hφ hμ₀ measurable_fst measurable_snd
    hProd_fst hProd_snd hProd_indep
  have hS_posDef : S_reg.PosDef := hWhiteProd.1
  have hS_eq : ∀ i : Fin N, popRegSecondMoment φ (x₀ i) (u₀ i) P = S_reg := by
    intro i
    have hmap_eq : P.map (fun ω ↦ (x₀ i ω, u₀ i ω)) = Qprod := by
      rw [(hxu_indep i).map_prod_eq_prod_map_map (hx_meas i).aemeasurable (hu_meas i).aemeasurable,
        (hx_law i).map_eq, (hu_law i).map_eq]
    have hu_sq_i : MemLp (u₀ i) 2 P := memLp_alg2ControlLaw (hu_meas i) (hu_law i)
    have hu_sq_prod : MemLp Prod.snd 2 Qprod := memLp_alg2ControlLaw measurable_snd hProd_snd
    have hInt_i : ∀ r s, Integrable (fun ω ↦ Matrix.vecMulVec
        (regFeature φ (x₀ i ω) (u₀ i ω)).ofLp (regFeature φ (x₀ i ω) (u₀ i ω)).ofLp r s) P :=
      fun r s ↦ (memLp_regFeature_coord hφ hμ₀ (hx_law i) hu_sq_i r).integrable_mul
        (memLp_regFeature_coord hφ hμ₀ (hx_law i) hu_sq_i s)
    have hInt_prod : ∀ r s, Integrable
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
          Matrix.vecMulVec (regFeature φ z.1 z.2).ofLp (regFeature φ z.1 z.2).ofLp r s) Qprod :=
      fun r s ↦ (memLp_regFeature_coord hφ hμ₀ hProd_fst hu_sq_prod r).integrable_mul
        (memLp_regFeature_coord hφ hμ₀ hProd_fst hu_sq_prod s)
    ext r s
    change (popRegSecondMoment φ (x₀ i) (u₀ i) P) r s =
      (popRegSecondMoment φ Prod.fst Prod.snd Qprod) r s
    rw [popRegSecondMoment_def, popRegSecondMoment_def,
      matrix_integral_apply hInt_i r s, matrix_integral_apply hInt_prod r s, ← hmap_eq]
    let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → ℝ :=
      fun z ↦ Matrix.vecMulVec (regFeature φ z.1 z.2).ofLp (regFeature φ z.1 z.2).ofLp r s
    have hf_cont : Continuous f :=
      ((PiLp.continuous_apply 2 _ r).comp (continuous_regFeature hφ.continuous)).mul
        ((PiLp.continuous_apply 2 _ s).comp (continuous_regFeature hφ.continuous))
    exact (integral_map ((hx_meas i).prodMk (hu_meas i)).aemeasurable
      hf_cont.measurable.aestronglyMeasurable).symm
  let g_white : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) →
      EuclideanSpace ℝ (Fin (n + p + d)) :=
    fun z ↦ W.toEuclideanLin (regFeature φ z.1 z.2)
  have hg_meas : Measurable g_white :=
    (LinearMap.toContinuousLinearMap W.toEuclideanLin).continuous.measurable.comp
      (continuous_regFeature hφ.continuous).measurable
  let Y : Fin N → Ω → EuclideanSpace ℝ (Fin (n + p + d)) :=
    fun i ↦ g_white ∘ fun ω ↦ (x₀ i ω, u₀ i ω)
  have hY_indep : iIndepFun Y P := h_indep_xu.comp (fun _ ↦ g_white) (fun _ ↦ hg_meas)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hg_meas.comp ((hx_meas i).prodMk (hu_meas i))
  have hY_subg : ∀ i, IsSubgaussianTailVec (Y i) (alg2WhitenedSubgParam ℓ D₀ σ_x) P := by
    intro i
    have hWi := (isSubgaussianTailVec_whitened_regFeature hφ hμ₀ (hx_meas i) (hu_meas i)
      (hx_law i) (hu_law i) (hxu_indep i)).2.2.2.1
    simpa only [Y, g_white, Function.comp_def, W, hS_eq i] using hWi
  have hY_iso : ∀ i, ∫ ω, Matrix.vecMulVec (Y i ω).ofLp (Y i ω).ofLp ∂P = 1 := by
    intro i
    have hIi := (isSubgaussianTailVec_whitened_regFeature hφ hμ₀ (hx_meas i) (hu_meas i)
      (hx_law i) (hu_law i) (hxu_indep i)).2.2.2.2
    simpa only [Y, g_white, Function.comp_def, W, hS_eq i] using hIi
  have hSing := subgaussian_rows_min_singularValue hN1 hk hν hY_indep hY_meas hY_subg hY_iso
  let b := Real.sqrt N - prop41D1 ℓ D₀ σ_x * Real.sqrt (n + p + d : ℕ) -
    Real.sqrt ((1 / prop41D2 ℓ D₀ σ_x) * Real.log (2 / ν))
  have hb_pos : 0 < b := by
    have hsum_nn : 0 ≤ prop41D1 ℓ D₀ σ_x * Real.sqrt (n + p + d : ℕ) +
        Real.sqrt ((1 / prop41D2 ℓ D₀ σ_x) * Real.log (2 / ν)) :=
      add_nonneg (mul_nonneg (prop41D1_pos ℓ D₀ σ_x).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hsqN : (prop41D1 ℓ D₀ σ_x * Real.sqrt (n + p + d : ℕ) +
        Real.sqrt ((1 / prop41D2 ℓ D₀ σ_x) * Real.log (2 / ν))) ^ 2 < Real.sqrt N ^ 2 := by
      rwa [Real.sq_sqrt (Nat.cast_nonneg N)]
    have hlt := (sq_lt_sq₀ hsum_nn (Real.sqrt_nonneg N)).mp hsqN
    linarith
  refine hSing.trans (measureReal_mono (μ := P) fun ω hω ↦ ?_)
  dsimp only at hω ⊢
  have hquad_Y : ∀ v : EuclideanSpace ℝ (Fin (n + p + d)),
      b ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, ((rowMat Y ω)ᵀ * rowMat Y ω).toEuclideanLin v⟫_ℝ := by
    intro v
    have hv := hω.2 v
    rw [← prop41D1_def, ← prop41D2_def] at hv
    rwa [show Real.sqrt N - prop41D1 ℓ D₀ σ_x * Real.sqrt (n + p + d : ℕ) -
        Real.sqrt ((1 / prop41D2 ℓ D₀ σ_x) * Real.log (2 / ν)) = b from rfl,
      max_eq_right hb_pos.le] at hv
  have hUnitY : IsUnit ((rowMat Y ω)ᵀ * rowMat Y ω) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let v : EuclideanSpace ℝ (Fin (n + p + d)) := WithLp.toLp 2 u
    have hv_ne : v ≠ 0 := fun h0 ↦
      hu_ne (by ext j; exact congrArg (fun z : EuclideanSpace ℝ _ ↦ z j) h0)
    have hinner0 : ⟪v, ((rowMat Y ω)ᵀ * rowMat Y ω).toEuclideanLin v⟫_ℝ = 0 := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change v.ofLp ⬝ᵥ (((rowMat Y ω)ᵀ * rowMat Y ω) *ᵥ u) = 0
      rw [hu0, dotProduct_zero]
    have hpos : 0 < b ^ 2 * ‖v‖ ^ 2 :=
      mul_pos (sq_pos_of_pos hb_pos) (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))
    linarith [hquad_Y v]
  let Φ_N := designMat φ (fun i ↦ x₀ i ω) (fun i ↦ u₀ i ω)
  have hΦ_eq : Φ_N = rowMat Y ω * Matrix.covSqrt S_reg := by
    have hYW : rowMat Y ω = Φ_N * W := by
      ext i j
      simp only [rowMat_apply, Y, g_white, Function.comp_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, Φ_N, designMat_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsymm : W r j = W j r := by
        simpa only [Matrix.transpose_apply] using
          congrArg (fun M : Matrix _ _ ℝ ↦ M j r) hS_posDef.isSymm_posDefInvSqrt.eq
      rw [← hsymm, mul_comm]
    rw [hYW, Matrix.mul_assoc, hS_posDef.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]
  have hUnitΦ : IsUnit (Φ_Nᵀ * Φ_N) := by
    have hgram : Φ_Nᵀ * Φ_N =
        (Matrix.covSqrt S_reg)ᵀ * ((rowMat Y ω)ᵀ * rowMat Y ω) * Matrix.covSqrt S_reg := by
      rw [hΦ_eq, Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hUnitSqrt : IsUnit (Matrix.covSqrt S_reg) := hS_posDef.posDef_covSqrt.isUnit
    have hUnitSqrtT : IsUnit (Matrix.covSqrt S_reg)ᵀ := by
      rwa [(Matrix.isSymm_covSqrt S_reg).eq]
    rw [hgram]
    exact (hUnitSqrtT.mul hUnitY).mul hUnitSqrt
  exact ⟨hUnitΦ, ols_exact_recovery_of_isUnit A B C Q R φ (fun i ↦ x₀ i ω) (fun i ↦ u₀ i ω) hUnitΦ⟩

end Papers.arxiv_2303_08431

end
end
