module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysios S. Kalogerias, "Model-Free Learning of Two-Stage Beamformers for Passive IRS-Aided
   Network Design", arXiv:2304.11464 (v2), https://arxiv.org/abs/2304.11464. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11464.ZoSGAMomentBias

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence Analysis of ZoSGA on the Moreau Envelope (Theorem 2)

Formalization of Theorem 2 in Section III of Hashmi–Pougkakiotis–Kalogerias (`arXiv:2304.11464`
v1):

1. `moreauEnvPhi_step_descent`: one-step conditional expected Moreau-envelope descent over
   `P ⊗ N(0, I_S)` using projection non-expansiveness, Lemma 4 (`C₂`), weak concavity of `-f`,
   and Lemma 5 (`C₁`).
2. `zosga_moreau_convergence`: full-trajectory Eq. `(380)` weighted expected squared Moreau-envelope
   gradient bound for arbitrary positive-sum stepsizes `{η_t}`.
3. `zosga_moreau_convergence_const_step`: Eq. `(389)` `O((T + 1)^{-1/2} + μ)` bound for
   `barRho = 2 * rho` and constant stepsize `η_t = √(Δ_f / (2 * C₂ * rho * (T + 1)))`.

All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section III: Convergence of ZoSGA on the Moreau Envelope (Theorem 2) -/

section Theorem2

variable {S M_U : ℕ} {Ξ Ω : Type*}

/-- **Theorem 2 (One-step expected Moreau-envelope descent)**: at any fixed `θ ∈ Θ` with `0 ≤ η`,
`0 < μ`, and `0 < rho < barRho`, integrating `moreauEnvPhi (Real.toNNReal barRho⁻¹)` after one
`zoSGAStep` over `P ⊗ N(0, I_S)` yields the expected descent inequality. -/
theorem moreauEnvPhi_step_descent [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hAE : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde)
    (hB : AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F)
    {rho barRho : ℝ} (hrho : 0 < rho) (hbar : rho < barRho)
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) {μ η : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η) :
    ∫ q : Ξ × EuclideanSpace ℝ (Fin S),
        moreauEnvPhi P ω F Wset Θ H (Real.toNNReal barRho⁻¹)
          (zoSGAStep F μ H Θ ω θ η q.1 q.2 (WOracle θ (ω q.1)))
        ∂(P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) ≤
      moreauEnvPhi P ω F Wset Θ H (Real.toNNReal barRho⁻¹) θ -
        (η * (barRho - rho) / barRho) *
          ‖∇ (moreauEnvPhi P ω F Wset Θ H (Real.toNNReal barRho⁻¹)) θ‖ ^ 2 +
        zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ * η +
        zosgaC2 B_F L_H0 S * barRho * η ^ 2 := by
  have hA := hAE.toAssumptionA
  have hB' := hB; rw [assumptionB_iff] at hB'
  rcases hB' with ⟨_, hAZO, _, hW_meas⟩
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨hF, ⟨hΘcomp, hΘconv, hΘne, _, _⟩, _, _, _⟩
  have hAZO' := hAZO; rw [assumptionAZO_iff] at hAZO'
  have hH_meas := hAZO'.2.2.1
  have hbar_pos : 0 < barRho := hrho.trans hbar
  set lam : ℝ≥0 := Real.toNNReal barRho⁻¹
  have hlam : 0 < lam := Real.toNNReal_pos.2 (inv_pos.2 hbar_pos)
  have hlam_coe : (lam : ℝ) = barRho⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hbar_pos).le
  have hρl : 0 < 1 - rho * (lam : ℝ) := by
    rw [hlam_coe, show 1 - rho * barRho⁻¹ = (barRho - rho) / barRho by field_simp]
    exact div_pos (sub_pos.2 hbar) hbar_pos
  set ν := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))
  set θ_hat := proxMapPhi P ω F Wset Θ H lam θ
  have hθ_hat : θ_hat ∈ Θ := proxMapPhi_mem hA hwconc hlam hρl θ
  let D : Ξ × EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S) :=
    fun q ↦ zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))
  let θ_next : Ξ × EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S) :=
    fun q ↦ zoSGAStep F μ H Θ ω θ η q.1 q.2 (WOracle θ (ω q.1))
  have hθ_next_mem : ∀ q, θ_next q ∈ Θ := fun q ↦
    zoSGAStep_mem hΘne hΘcomp.isClosed hΘconv _ _ _ _ _
  have hcont_env : Continuous (moreauEnvPhi P ω F Wset Θ H lam) :=
    continuous_iff_continuousAt.2 fun x ↦
      (hasGradientAt_moreauEnvPhi hA hwconc hlam hρl x).differentiableAt.continuousAt
  obtain ⟨M_env, hM_env⟩ := (hΘcomp.image_of_continuousOn hcont_env.norm.continuousOn).bddAbove
  have hmeas_next : Measurable θ_next :=
    (measurable_zoSGAStep (hF.of_le (by norm_num)) μ Θ η hH_meas hW_meas).comp
      ((measurable_const : Measurable fun _ : Ξ × EuclideanSpace ℝ (Fin S) ↦ θ).prodMk
        measurable_id)
  have hint_next : Integrable (fun q ↦ moreauEnvPhi P ω F Wset Θ H lam (θ_next q))
      (P.prod ν) := by
    refine Integrable.of_bound (hcont_env.measurable.comp hmeas_next).aestronglyMeasurable
      M_env (ae_of_all _ fun q ↦ ?_)
    exact hM_env ⟨θ_next q, hθ_next_mem q, rfl⟩
  have hint_D := integrable_zoSampleGradEst_prod hB hBF hθ μ
  obtain ⟨hint_D_sq, hD_sq_bd⟩ := integrable_norm_zoSampleGradEst_sq_prod hB hBF hθ μ
  have hproj_hat : Optimization.metricProj Θ θ_hat = θ_hat :=
    Optimization.metricProj_eq_self hθ_hat
  have hpt : ∀ q, moreauEnvPhi P ω F Wset Θ H lam (θ_next q) ≤
      (-firstStageObj P ω F Wset H θ_hat + (barRho / 2) * ‖θ - θ_hat‖ ^ 2) +
        (barRho * η) * ⟪θ_hat - θ, -D q⟫ + ((barRho / 2) * η ^ 2) * ‖D q‖ ^ 2 := by
    intro q
    have hadd := moreauEnvPhi_add_le hA hwconc hlam hρl (θ_next q) hθ_hat
    have hdrop : 0 ≤ ((1 - rho * (lam : ℝ)) / (2 * (lam : ℝ))) *
        ‖θ_hat - proxMapPhi P ω F Wset Θ H lam (θ_next q)‖ ^ 2 := by positivity
    have henv_le : moreauEnvPhi P ω F Wset Θ H lam (θ_next q) ≤
        -firstStageObj P ω F Wset H θ_hat + (barRho / 2) * ‖θ_next q - θ_hat‖ ^ 2 := by
      have hdiv : ‖θ_next q - θ_hat‖ ^ 2 / (2 * (lam : ℝ)) =
          (barRho / 2) * ‖θ_next q - θ_hat‖ ^ 2 := by
        rw [hlam_coe]; field_simp
      linarith
    have hnonexp : ‖θ_next q - θ_hat‖ ≤ ‖(θ - θ_hat) + η • D q‖ := by
      have hdist := (Optimization.lipschitzWith_one_metricProj Θ).dist_le_mul
        (θ + η • D q) θ_hat
      rw [NNReal.coe_one, one_mul, hproj_hat, dist_eq_norm, dist_eq_norm] at hdist
      calc ‖θ_next q - θ_hat‖ = ‖Optimization.metricProj Θ (θ + η • D q) - θ_hat‖ := by
            dsimp only [θ_next, D]; rw [zoSGAStep_apply]
        _ ≤ ‖(θ + η • D q) - θ_hat‖ := hdist
        _ = ‖(θ - θ_hat) + η • D q‖ := by congr 1; abel
    have hsq_le : ‖θ_next q - θ_hat‖ ^ 2 ≤
        ‖θ - θ_hat‖ ^ 2 + 2 * η * ⟪θ_hat - θ, -D q⟫ + η ^ 2 * ‖D q‖ ^ 2 := by
      have h1 : ‖θ_next q - θ_hat‖ ^ 2 ≤ ‖(θ - θ_hat) + η • D q‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, mul_pow,
        real_inner_smul_right] at h1
      have hneg : ⟪θ - θ_hat, D q⟫ = ⟪θ_hat - θ, -D q⟫ := by
        rw [← inner_neg_neg, neg_sub]
      rw [hneg, ← mul_assoc] at h1
      exact h1
    have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ barRho / 2)
    linarith
  have hint_inn : Integrable (fun q ↦ ⟪θ_hat - θ, -D q⟫) (P.prod ν) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S)) (θ_hat - θ)).integrable_comp
      hint_D.neg
  have hint_c0 : Integrable (fun _ : Ξ × EuclideanSpace ℝ (Fin S) ↦
      -firstStageObj P ω F Wset H θ_hat + (barRho / 2) * ‖θ - θ_hat‖ ^ 2) (P.prod ν) :=
    integrable_const _
  have hint_lin : Integrable (fun q ↦ (barRho * η) * ⟪θ_hat - θ, -D q⟫) (P.prod ν) :=
    hint_inn.const_mul _
  have hint_quad : Integrable (fun q ↦ ((barRho / 2) * η ^ 2) * ‖D q‖ ^ 2) (P.prod ν) :=
    hint_D_sq.const_mul _
  have hint_12 : Integrable (fun q ↦
      (-firstStageObj P ω F Wset H θ_hat + (barRho / 2) * ‖θ - θ_hat‖ ^ 2) +
        (barRho * η) * ⟪θ_hat - θ, -D q⟫) (P.prod ν) :=
    hint_c0.add hint_lin
  have hint_rhs : Integrable (fun q ↦
      (-firstStageObj P ω F Wset H θ_hat + (barRho / 2) * ‖θ - θ_hat‖ ^ 2) +
        (barRho * η) * ⟪θ_hat - θ, -D q⟫ +
        ((barRho / 2) * η ^ 2) * ‖D q‖ ^ 2) (P.prod ν) :=
    hint_12.add hint_quad
  have hint_mono : ∫ q, moreauEnvPhi P ω F Wset Θ H lam (θ_next q) ∂(P.prod ν) ≤
      (-firstStageObj P ω F Wset H θ_hat + (barRho / 2) * ‖θ - θ_hat‖ ^ 2) +
        (barRho * η) * ⟪θ_hat - θ, -(∫ q, D q ∂(P.prod ν))⟫ +
        ((barRho / 2) * η ^ 2) * ∫ q, ‖D q‖ ^ 2 ∂(P.prod ν) := by
    refine (integral_mono hint_next hint_rhs hpt).trans_eq ?_
    rw [integral_add hint_12 hint_quad, integral_add hint_c0 hint_lin, integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_const_mul, integral_const_mul]
    have hcomm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S)) (θ_hat - θ)).integral_comp_comm hint_D
    simp only [InnerProductSpace.toDual_apply_apply] at hcomm
    have hneg_int : ∫ q, ⟪θ_hat - θ, -D q⟫ ∂(P.prod ν) =
        ⟪θ_hat - θ, -(∫ q, D q ∂(P.prod ν))⟫ := by
      simp_rw [inner_neg_right]
      rw [integral_neg, ← hcomm]
    rw [hneg_int]
  have hC2_term : ((barRho / 2) * η ^ 2) * ∫ q, ‖D q‖ ^ 2 ∂(P.prod ν) ≤
      zosgaC2 B_F L_H0 S * barRho * η ^ 2 := by
    have h2 : ∫ q, ‖D q‖ ^ 2 ∂(P.prod ν) ≤ 2 * zosgaC2 B_F L_H0 S := by
      rw [zosgaC2_apply]; linarith [hD_sq_bd]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (barRho / 2) * η ^ 2)]
  have hsplit_inn : ⟪θ_hat - θ, -(∫ q, D q ∂(P.prod ν))⟫ =
      ⟪θ_hat - θ, -∇ (firstStageObj P ω F Wset H) θ⟫ +
        ⟪θ_hat - θ, ∇ (firstStageObj P ω F Wset H) θ - ∫ q, D q ∂(P.prod ν)⟫ := by
    rw [← inner_add_right]; congr 1; abel
  have hbias_term : ⟪θ_hat - θ, ∇ (firstStageObj P ω F Wset H) θ - ∫ q, D q ∂(P.prod ν)⟫ ≤
      zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * μ := by
    have hcs := real_inner_le_norm (θ_hat - θ)
      (∇ (firstStageObj P ω F Wset H) θ - ∫ q, D q ∂(P.prod ν))
    have hdiam : ‖θ_hat - θ‖ ≤ Metric.diam Θ := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hΘcomp.isBounded hθ_hat hθ
    have hlem5 := norm_integral_zoSampleGradEst_sub_grad_le hAE hB hBF hθ hμ.ne'
    rw [norm_sub_rev, abs_of_pos hμ] at hlem5
    have hB'2 := hB; rw [assumptionB_iff] at hB'2
    have hBF0 := nonneg_of_wirtingerCograd_bound hA hBF
    have hL1 := (assumptionAZO_iff.1 hB'2.2.1).2.1
    rw [zosgaC1_apply]
    calc ⟪θ_hat - θ, ∇ (firstStageObj P ω F Wset H) θ - ∫ q, D q ∂(P.prod ν)⟫
        ≤ ‖θ_hat - θ‖ * ‖∇ (firstStageObj P ω F Wset H) θ - ∫ q, D q ∂(P.prod ν)‖ := hcs
      _ ≤ Metric.diam Θ * (2 * μ * B_F * L_H1 * Real.sqrt ((M_U : ℝ) * (S : ℝ))) :=
          mul_le_mul hdiam hlem5 (norm_nonneg _) Metric.diam_nonneg
      _ = 2 * Metric.diam Θ * B_F * L_H1 * Real.sqrt ((M_U : ℝ) * (S : ℝ)) * μ := by ring
  obtain ⟨_, _, _, _, _, _, _, _, _, hcd, _⟩ :=
    firstStageObj_regularity_and_gradient_of_assumptionAExtended hAE
  have hAE' := hAE; rw [assumptionAExtended_iff] at hAE'
  have hθΘ' : θ ∈ Θ' := hAE'.2.2.1.2.2.2.1 hθ
  have hdiff_f : DifferentiableAt ℝ (firstStageObj P ω F Wset H) θ :=
    (hcd.contDiffAt (hAE'.2.2.1.1.mem_nhds hθΘ')).differentiableAt one_ne_zero
  have hfd_neg : HasFDerivAt (fun z ↦ -firstStageObj P ω F Wset H z)
      (innerSL ℝ (-∇ (firstStageObj P ω F Wset H) θ)) θ := by
    have hg : HasFDerivAt (firstStageObj P ω F Wset H)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))
          (∇ (firstStageObj P ω F Wset H) θ)) θ :=
      hasGradientAt_iff_hasFDerivAt.1 hdiff_f.hasGradientAt
    refine hg.neg.congr_fderiv ?_
    ext v; simp
  have hwc_tau :
      PaperLib.Optimization.IsWeaklyConvexOn rho (fun z ↦ -firstStageObj P ω F Wset H z) Θ :=
    (NonsmoothOptimization.isWeaklyConvexOn_iff_tauCeti hrho.le).1 hwconc
  have hquad_neg := hwc_tau.add_inner_sub_half_le_of_hasFDerivAt
    (g := fun z ↦ -∇ (firstStageObj P ω F Wset H) z) hθ hθ_hat hfd_neg
  have heq_env : moreauEnvPhi P ω F Wset Θ H lam θ =
      -firstStageObj P ω F Wset H θ_hat + (barRho / 2) * ‖θ - θ_hat‖ ^ 2 := by
    rw [moreauEnvPhi_eq_add_div hA hwconc hlam hρl θ, hlam_coe]
    congr 1
    change ‖θ - θ_hat‖ ^ 2 / (2 * barRho⁻¹) = (barRho / 2) * ‖θ - θ_hat‖ ^ 2
    field_simp
  have hself_env : moreauEnvPhi P ω F Wset Θ H lam θ +
      ((barRho - rho) / 2) * ‖θ - θ_hat‖ ^ 2 ≤ -firstStageObj P ω F Wset H θ := by
    have hs := moreauEnvPhi_add_le_self hA hwconc hlam hρl hθ
    rw [hlam_coe, show (1 - rho * barRho⁻¹) / (2 * barRho⁻¹) = (barRho - rho) / 2 by field_simp]
      at hs
    exact hs
  have hdesc_inn : ⟪θ_hat - θ, -∇ (firstStageObj P ω F Wset H) θ⟫ ≤
      -(barRho - rho) * ‖θ - θ_hat‖ ^ 2 := by
    rw [real_inner_comm] at hquad_neg
    rw [norm_sub_rev θ_hat θ] at hquad_neg
    linarith
  have hgrad_sq : ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) θ‖ ^ 2 =
      barRho ^ 2 * ‖θ - θ_hat‖ ^ 2 := by
    rw [gradient_moreauEnvPhi hA hwconc hlam hρl θ, hlam_coe, inv_inv, norm_smul,
      Real.norm_eq_abs, abs_of_pos hbar_pos, mul_pow]
  have hdesc_scaled : (barRho * η) * ⟪θ_hat - θ, -∇ (firstStageObj P ω F Wset H) θ⟫ ≤
      -(η * (barRho - rho) / barRho) * ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) θ‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hdesc_inn (mul_nonneg hbar_pos.le hη)
    rw [hgrad_sq]
    have hcoeff : (barRho * η) * (-(barRho - rho) * ‖θ - θ_hat‖ ^ 2) =
        -(η * (barRho - rho) / barRho) * (barRho ^ 2 * ‖θ - θ_hat‖ ^ 2) := by
      field_simp
    linarith
  have hbias_scaled : (barRho * η) *
      ⟪θ_hat - θ, ∇ (firstStageObj P ω F Wset H) θ - ∫ q, D q ∂(P.prod ν)⟫ ≤
      zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ * η := by
    have hm := mul_le_mul_of_nonneg_left hbias_term (mul_nonneg hbar_pos.le hη)
    linarith
  rw [hsplit_inn, mul_add, ← heq_env] at hint_mono
  linarith

/-- **Theorem 2 (Eq. (380), expected Moreau-envelope gradient convergence of ZoSGA)**:
for any horizon `T : ℕ`, `θ₀ ∈ Θ`, nonnegative stepsizes `η` with `0 < ∑ t ≤ T, η t`, `0 < μ`,
and `0 < rho < barRho`, the weighted expected squared Moreau-envelope gradient norm satisfies
Eq. `(380)`. -/
theorem zosga_moreau_convergence [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hAE : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde)
    (hB : AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F)
    {rho barRho : ℝ} (hrho : 0 < rho) (hbar : rho < barRho)
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {T : ℕ} {θ₀ : EuclideanSpace ℝ (Fin S)} (hθ₀ : θ₀ ∈ Θ)
    {η : ℕ → ℝ} (hη_nonneg : ∀ t ≤ T, 0 ≤ η t)
    (hη_sum : 0 < ∑ t ∈ Finset.range (T + 1), η t)
    {μ : ℝ} (hμ : 0 < μ) :
    let lam := Real.toNNReal barRho⁻¹
    let μStep := P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))
    let μTraj := Measure.pi (fun _ : Fin (T + 1) ↦ μStep)
    let phiMin := sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ)
    (∑ t : Fin (T + 1), η t *
        ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
          (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂μTraj) /
        (∑ t : Fin (T + 1), η t) ≤
      (barRho / (barRho - rho)) *
        ((moreauEnvPhi P ω F Wset Θ H lam θ₀ - phiMin +
            zosgaC2 B_F L_H0 S * barRho * ∑ t : Fin (T + 1), η t ^ 2) /
          (∑ t : Fin (T + 1), η t) +
        zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ) := by
  dsimp only
  have hA := hAE.toAssumptionA
  have hB' := hB; rw [assumptionB_iff] at hB'
  rcases hB' with ⟨_, hAZO, _, hW_meas⟩
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨hF, ⟨hΘcomp, hΘconv, _, _, _⟩, _, _, _⟩
  have hH_meas := (assumptionAZO_iff.1 hAZO).2.2.1
  have hbar_pos : 0 < barRho := hrho.trans hbar
  set lam : ℝ≥0 := Real.toNNReal barRho⁻¹
  have hlam : 0 < lam := Real.toNNReal_pos.2 (inv_pos.2 hbar_pos)
  have hlam_coe : (lam : ℝ) = barRho⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hbar_pos).le
  have hρl : 0 < 1 - rho * (lam : ℝ) := by
    rw [hlam_coe, show 1 - rho * barRho⁻¹ = (barRho - rho) / barRho by field_simp]
    exact div_pos (sub_pos.2 hbar) hbar_pos
  let ν := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))
  let μStep := P.prod ν
  let μTraj := Measure.pi (fun _ : Fin (T + 1) ↦ μStep)
  let phiMin := sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ)
  have hcont_env : Continuous (moreauEnvPhi P ω F Wset Θ H lam) :=
    continuous_iff_continuousAt.2 fun x ↦
      (hasGradientAt_moreauEnvPhi hA hwconc hlam hρl x).differentiableAt.continuousAt
  have hcont_grad : Continuous (fun x ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) x‖ ^ 2) :=
    ((lipschitzWith_gradient_moreauEnvPhi hA hwconc hlam hρl).continuous.norm).pow 2
  obtain ⟨M_env, hM_env⟩ := (hΘcomp.image_of_continuousOn hcont_env.norm.continuousOn).bddAbove
  obtain ⟨M_grad, hM_grad⟩ :=
    (hΘcomp.image_of_continuousOn hcont_grad.norm.continuousOn).bddAbove
  have htraj_meas : ∀ k : ℕ, Measurable (fun samples : Fin (T + 1) → Ξ × EuclideanSpace ℝ (Fin S) ↦
      zoSGATraj T F μ H Θ ω η WOracle θ₀ samples k) := fun k ↦
    measurable_zoSGATraj T (hF.of_le (by norm_num)) μ Θ η hH_meas hW_meas θ₀ k
  have htraj_mem : ∀ samples k, zoSGATraj T F μ H Θ ω η WOracle θ₀ samples k ∈ Θ :=
    fun samples k ↦ zoSGATraj_mem hΘcomp.isClosed hΘconv hθ₀ samples k
  obtain ⟨ξ₀, _⟩ := nonempty_of_measure_ne_zero (by simp : P Set.univ ≠ 0)
  let q₀ : Ξ × EuclideanSpace ℝ (Fin S) := (ξ₀, 0)
  let EPhi : ℕ → ℝ := fun k ↦
    ∫ samples, moreauEnvPhi P ω F Wset Θ H lam
      (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples k) ∂μTraj
  let ENormSq : ℕ → ℝ := fun k ↦
    ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
      (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples k)‖ ^ 2 ∂μTraj
  have hstep : ∀ t : Fin (T + 1),
      (η t * (barRho - rho) / barRho) * ENormSq t ≤
        EPhi t - EPhi (t + 1) +
          zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ * η t +
          zosgaC2 B_F L_H0 S * barRho * η t ^ 2 := by
    intro idx
    let μRest := Measure.pi (fun _ : Fin T ↦ μStep)
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (T + 1) ↦ Ξ × EuclideanSpace ℝ (Fin S)) idx
    have he : MeasurePreserving e.symm (μStep.prod μRest) μTraj :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ μStep) idx).symm
    let θ_of_rest : (Fin T → Ξ × EuclideanSpace ℝ (Fin S)) → EuclideanSpace ℝ (Fin S) :=
      fun rest ↦ zoSGATraj T F μ H Θ ω η WOracle θ₀ (idx.insertNth q₀ rest) idx
    have hpref_eq : ∀ q rest,
        zoSGATraj T F μ H Θ ω η WOracle θ₀ (e.symm (q, rest)) idx = θ_of_rest rest := by
      intro q rest
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine zoSGATraj_eq_of_prefix_eq F μ H Θ ω η WOracle θ₀ fun i hi ↦ ?_
      have hne : i ≠ idx := Fin.ne_of_lt hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      simp [Fin.insertNth_apply_succAbove]
    have hsucc_eq : ∀ q rest,
        zoSGATraj T F μ H Θ ω η WOracle θ₀ (e.symm (q, rest)) (idx + 1) =
          zoSGAStep F μ H Θ ω (θ_of_rest rest) (η idx) q.1 q.2
            (WOracle (θ_of_rest rest) (ω q.1)) := by
      intro q rest
      rw [zoSGATraj_succ_of_lt F μ H Θ ω η WOracle θ₀ _ idx.2, hpref_eq q rest]
      have hfin : (⟨(idx : ℕ), idx.2⟩ : Fin (T + 1)) = idx := Fin.ext rfl
      rw [hfin]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hint_next_prod : Integrable (fun p : (Ξ × EuclideanSpace ℝ (Fin S)) ×
        (Fin T → Ξ × EuclideanSpace ℝ (Fin S)) ↦
        moreauEnvPhi P ω F Wset Θ H lam
          (zoSGATraj T F μ H Θ ω η WOracle θ₀ (e.symm p) (idx + 1))) (μStep.prod μRest) := by
      refine Integrable.of_bound
        ((hcont_env.measurable.comp (htraj_meas (idx + 1))).comp
          e.symm.measurable).aestronglyMeasurable M_env (ae_of_all _ fun p ↦ ?_)
      exact hM_env ⟨_, htraj_mem (e.symm p) (idx + 1), rfl⟩
    have hint_curr_prod : Integrable (fun p : (Ξ × EuclideanSpace ℝ (Fin S)) ×
        (Fin T → Ξ × EuclideanSpace ℝ (Fin S)) ↦
        moreauEnvPhi P ω F Wset Θ H lam (θ_of_rest p.2)) (μStep.prod μRest) := by
      have heq : (fun p : (Ξ × EuclideanSpace ℝ (Fin S)) ×
          (Fin T → Ξ × EuclideanSpace ℝ (Fin S)) ↦
          moreauEnvPhi P ω F Wset Θ H lam (θ_of_rest p.2)) =
          fun p ↦ moreauEnvPhi P ω F Wset Θ H lam
            (zoSGATraj T F μ H Θ ω η WOracle θ₀ (e.symm p) idx) := by
        ext p; exact congrArg _ (hpref_eq p.1 p.2).symm
      rw [heq]
      refine Integrable.of_bound
        ((hcont_env.measurable.comp (htraj_meas idx)).comp
          e.symm.measurable).aestronglyMeasurable M_env (ae_of_all _ fun p ↦ ?_)
      exact hM_env ⟨_, htraj_mem (e.symm p) idx, rfl⟩
    have hint_grad_prod : Integrable (fun p : (Ξ × EuclideanSpace ℝ (Fin S)) ×
        (Fin T → Ξ × EuclideanSpace ℝ (Fin S)) ↦
        ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) (θ_of_rest p.2)‖ ^ 2) (μStep.prod μRest) := by
      have heq : (fun p : (Ξ × EuclideanSpace ℝ (Fin S)) ×
          (Fin T → Ξ × EuclideanSpace ℝ (Fin S)) ↦
          ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) (θ_of_rest p.2)‖ ^ 2) =
          fun p ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
            (zoSGATraj T F μ H Θ ω η WOracle θ₀ (e.symm p) idx)‖ ^ 2 := by
        ext p; exact congrArg (fun z ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) z‖ ^ 2)
          (hpref_eq p.1 p.2).symm
      rw [heq]
      refine Integrable.of_bound
        ((hcont_grad.measurable.comp (htraj_meas idx)).comp
          e.symm.measurable).aestronglyMeasurable M_grad (ae_of_all _ fun p ↦ ?_)
      exact hM_grad ⟨_, htraj_mem (e.symm p) idx, rfl⟩
    have hEPhi_succ : EPhi (idx + 1) = ∫ rest, ∫ q, moreauEnvPhi P ω F Wset Θ H lam
        (zoSGAStep F μ H Θ ω (θ_of_rest rest) (η idx) q.1 q.2
          (WOracle (θ_of_rest rest) (ω q.1))) ∂μStep ∂μRest := by
      dsimp only [EPhi]
      rw [← he.integral_comp' (g := fun s ↦ moreauEnvPhi P ω F Wset Θ H lam
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ s (idx + 1))),
        integral_prod_symm _ hint_next_prod]
      refine integral_congr_ae (ae_of_all _ fun rest ↦ integral_congr_ae (ae_of_all _ fun q ↦ ?_))
      dsimp only; rw [hsucc_eq q rest]
    have hEPhi_curr : EPhi idx = ∫ rest, moreauEnvPhi P ω F Wset Θ H lam
        (θ_of_rest rest) ∂μRest := by
      dsimp only [EPhi]
      rw [← he.integral_comp' (g := fun s ↦ moreauEnvPhi P ω F Wset Θ H lam
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ s idx))]
      have heq : (fun p : (Ξ × EuclideanSpace ℝ (Fin S)) ×
          (Fin T → Ξ × EuclideanSpace ℝ (Fin S)) ↦
          moreauEnvPhi P ω F Wset Θ H lam
            (zoSGATraj T F μ H Θ ω η WOracle θ₀ (e.symm p) idx)) =
          fun p ↦ moreauEnvPhi P ω F Wset Θ H lam (θ_of_rest p.2) := by
        ext p; exact congrArg _ (hpref_eq p.1 p.2)
      rw [heq, integral_prod_symm _ hint_curr_prod]
      simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hENorm_curr : ENormSq idx = ∫ rest, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (θ_of_rest rest)‖ ^ 2 ∂μRest := by
      dsimp only [ENormSq]
      rw [← he.integral_comp' (g := fun s ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ s idx)‖ ^ 2)]
      have heq : (fun p : (Ξ × EuclideanSpace ℝ (Fin S)) ×
          (Fin T → Ξ × EuclideanSpace ℝ (Fin S)) ↦
          ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
            (zoSGATraj T F μ H Θ ω η WOracle θ₀ (e.symm p) idx)‖ ^ 2) =
          fun p ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) (θ_of_rest p.2)‖ ^ 2 := by
        ext p; exact congrArg (fun z ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) z‖ ^ 2)
          (hpref_eq p.1 p.2)
      rw [heq, integral_prod_symm _ hint_grad_prod]
      simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hpt_rest : ∀ rest,
        (∫ q, moreauEnvPhi P ω F Wset Θ H lam (zoSGAStep F μ H Θ ω (θ_of_rest rest)
          (η idx) q.1 q.2 (WOracle (θ_of_rest rest) (ω q.1))) ∂μStep) ≤
          moreauEnvPhi P ω F Wset Θ H lam (θ_of_rest rest) -
            (η idx * (barRho - rho) / barRho) *
              ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) (θ_of_rest rest)‖ ^ 2 +
            zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ * η idx +
            zosgaC2 B_F L_H0 S * barRho * η idx ^ 2 := fun rest ↦
      moreauEnvPhi_step_descent hAE hB hBF hrho hbar hwconc
        (htraj_mem (idx.insertNth q₀ rest) idx) hμ
        (hη_nonneg idx (Nat.lt_succ_iff.1 idx.2))
    have hint_lhs_rest : Integrable (fun rest ↦ ∫ q, moreauEnvPhi P ω F Wset Θ H lam
        (zoSGAStep F μ H Θ ω (θ_of_rest rest) (η idx) q.1 q.2
          (WOracle (θ_of_rest rest) (ω q.1))) ∂μStep) μRest := by
      have heq : (fun rest ↦ ∫ q, moreauEnvPhi P ω F Wset Θ H lam
          (zoSGAStep F μ H Θ ω (θ_of_rest rest) (η idx) q.1 q.2
            (WOracle (θ_of_rest rest) (ω q.1))) ∂μStep) =
          fun rest ↦ ∫ q, moreauEnvPhi P ω F Wset Θ H lam
            (zoSGATraj T F μ H Θ ω η WOracle θ₀ (e.symm (q, rest)) (idx + 1)) ∂μStep := by
        ext rest; refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only; rw [← hsucc_eq q rest]
      rw [heq]
      exact hint_next_prod.integral_prod_right
    have hmeas_rest : Measurable θ_of_rest := by
      refine (htraj_meas idx).comp (Measurable.of_eval fun i ↦ ?_)
      by_cases h : i = idx
      · subst h; simp only [Fin.insertNth_apply_same]; exact measurable_const
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
        simp only [Fin.insertNth_apply_succAbove]; exact measurable_pi_apply j
    have hint_curr_rest : Integrable (fun rest ↦ moreauEnvPhi P ω F Wset Θ H lam
        (θ_of_rest rest)) μRest :=
      Integrable.of_bound (hcont_env.measurable.comp hmeas_rest).aestronglyMeasurable
        M_env (ae_of_all _ fun rest ↦ hM_env ⟨_, htraj_mem (idx.insertNth q₀ rest) idx, rfl⟩)
    have hint_grad_rest : Integrable (fun rest ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (θ_of_rest rest)‖ ^ 2) μRest :=
      Integrable.of_bound (hcont_grad.measurable.comp hmeas_rest).aestronglyMeasurable
        M_grad (ae_of_all _ fun rest ↦ hM_grad ⟨_, htraj_mem (idx.insertNth q₀ rest) idx, rfl⟩)
    have hint_scaled_grad : Integrable (fun rest ↦ (η idx * (barRho - rho) / barRho) *
        ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) (θ_of_rest rest)‖ ^ 2) μRest :=
      hint_grad_rest.const_mul _
    have hint_sub : Integrable (fun rest ↦
        moreauEnvPhi P ω F Wset Θ H lam (θ_of_rest rest) -
          (η idx * (barRho - rho) / barRho) *
            ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) (θ_of_rest rest)‖ ^ 2) μRest :=
      hint_curr_rest.sub hint_scaled_grad
    have hint_c1 : Integrable (fun _ : Fin T → Ξ × EuclideanSpace ℝ (Fin S) ↦
        zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ * η idx) μRest :=
      integrable_const _
    have hint_sub_c1 : Integrable (fun rest ↦
        moreauEnvPhi P ω F Wset Θ H lam (θ_of_rest rest) -
          (η idx * (barRho - rho) / barRho) *
            ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) (θ_of_rest rest)‖ ^ 2 +
          zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ * η idx) μRest :=
      hint_sub.add hint_c1
    have hint_c2 : Integrable (fun _ : Fin T → Ξ × EuclideanSpace ℝ (Fin S) ↦
        zosgaC2 B_F L_H0 S * barRho * η idx ^ 2) μRest :=
      integrable_const _
    have hint_rhs_rest : Integrable (fun rest ↦
        moreauEnvPhi P ω F Wset Θ H lam (θ_of_rest rest) -
          (η idx * (barRho - rho) / barRho) *
            ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) (θ_of_rest rest)‖ ^ 2 +
          zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ * η idx +
          zosgaC2 B_F L_H0 S * barRho * η idx ^ 2) μRest :=
      hint_sub_c1.add hint_c2
    have hsum_int := integral_mono hint_lhs_rest hint_rhs_rest hpt_rest
    rw [integral_add hint_sub_c1 hint_c2, integral_add hint_sub hint_c1,
      integral_sub hint_curr_rest hint_scaled_grad, integral_const_mul, integral_const,
      integral_const, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul, one_mul,
      ← hEPhi_succ, ← hEPhi_curr, ← hENorm_curr] at hsum_int
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T + 1))))
    (fun t _ ↦ hstep t)
  have hsum_range_eq : ∀ f : ℕ → ℝ, ∑ t : Fin (T + 1), f t = ∑ t ∈ Finset.range (T + 1), f t :=
    fun f ↦ Fin.sum_univ_eq_sum_range f (T + 1)
  have htele : ∑ t : Fin (T + 1), (EPhi t - EPhi (t + 1)) = EPhi 0 - EPhi (T + 1) := by
    rw [hsum_range_eq (fun t ↦ EPhi t - EPhi (t + 1)), Finset.sum_range_sub' EPhi (T + 1)]
  have hEPhi0 : EPhi 0 = moreauEnvPhi P ω F Wset Θ H lam θ₀ := by
    simp only [EPhi, zoSGATraj_zero, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hEPhi_last : phiMin ≤ EPhi (T + 1) := by
    have hint_last : Integrable (fun samples ↦ moreauEnvPhi P ω F Wset Θ H lam
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples (T + 1))) μTraj := by
      refine Integrable.of_bound
        (hcont_env.measurable.comp (htraj_meas (T + 1))).aestronglyMeasurable
        M_env (ae_of_all _ fun s ↦ hM_env ⟨_, htraj_mem s (T + 1), rfl⟩)
    calc phiMin = ∫ _ : Fin (T + 1) → Ξ × EuclideanSpace ℝ (Fin S), phiMin ∂μTraj := by simp
      _ ≤ EPhi (T + 1) := integral_mono (integrable_const _) hint_last fun s ↦
          le_moreauEnvPhi hA hwconc hlam hρl _
  have hfactor : ∑ t : Fin (T + 1), (η t * (barRho - rho) / barRho) * ENormSq t =
      ((barRho - rho) / barRho) * ∑ t : Fin (T + 1), η t * ENormSq t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hsum_add : ∑ t : Fin (T + 1),
      (EPhi t - EPhi (t + 1) + zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ * η t +
        zosgaC2 B_F L_H0 S * barRho * η t ^ 2) =
      (EPhi 0 - EPhi (T + 1)) +
        zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ * (∑ t : Fin (T + 1), η t) +
        zosgaC2 B_F L_H0 S * barRho * (∑ t : Fin (T + 1), η t ^ 2) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htele]
  rw [hfactor, hsum_add, hEPhi0] at hsum
  have hη_sum_fin : 0 < ∑ t : Fin (T + 1), η t := by
    rwa [hsum_range_eq η]
  have hlin : ((barRho - rho) / barRho) * ∑ t : Fin (T + 1), η t * ENormSq t ≤
      (moreauEnvPhi P ω F Wset Θ H lam θ₀ - phiMin +
          zosgaC2 B_F L_H0 S * barRho * ∑ t : Fin (T + 1), η t ^ 2) +
        (zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * barRho * μ) * ∑ t : Fin (T + 1), η t := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hlin hη_sum_fin.le
  rw [mul_div_assoc, add_div, mul_div_cancel_right₀ _ hη_sum_fin.ne'] at hdiv
  have hfin := mul_le_mul_of_nonneg_left hdiv (div_pos hbar_pos (sub_pos.2 hbar)).le
  have hcancel : barRho / (barRho - rho) * ((barRho - rho) / barRho) = 1 := by
    field_simp [hbar_pos.ne', (sub_pos.2 hbar).ne']
  rwa [← mul_assoc, hcancel, one_mul] at hfin

/-- **Theorem 2 (Eq. (389), constant-stepsize convergence bound)**: setting `barRho = 2 * rho` and
`η_t = √(Δ_f / (2 * C₂ * rho * (T + 1)))` yields
`E[‖∇ ϕ^{1/(2ρ)}(θ_{t*})‖^2] ≤ 8 * (√(Δ_f * rho * C₂ / (2 * (T + 1))) + C₁ * rho * μ)`. -/
theorem zosga_moreau_convergence_const_step [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hAE : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde)
    (hB : AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F)
    {rho : ℝ} (hrho : 0 < rho)
    (hwconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H))
    {T : ℕ} {θ₀ : EuclideanSpace ℝ (Fin S)} (hθ₀ : θ₀ ∈ Θ)
    {Δ_f : ℝ} (hΔf : 0 < Δ_f) (hC2 : 0 < zosgaC2 B_F L_H0 S)
    (hΔf_le : moreauEnvPhi P ω F Wset Θ H (Real.toNNReal (2 * rho)⁻¹) θ₀ -
        sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) ≤ Δ_f)
    {μ : ℝ} (hμ : 0 < μ) :
    let lam := Real.toNNReal (2 * rho)⁻¹
    let η : ℕ → ℝ := fun _ ↦ Real.sqrt (Δ_f / (2 * zosgaC2 B_F L_H0 S * rho * ((T : ℝ) + 1)))
    let μTraj := Measure.pi (fun _ : Fin (T + 1) ↦
      P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))))
    (∑ t : Fin (T + 1), η t *
        ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
          (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂μTraj) /
        (∑ t : Fin (T + 1), η t) ≤
      8 * (Real.sqrt (Δ_f * rho * zosgaC2 B_F L_H0 S / (2 * ((T : ℝ) + 1))) +
        zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * rho * μ) := by
  dsimp only
  set C1 := zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S
  set C2 := zosgaC2 B_F L_H0 S
  set Tp1 : ℝ := (T : ℝ) + 1
  have hTp1 : 0 < Tp1 := by positivity
  set c : ℝ := Real.sqrt (Δ_f / (2 * C2 * rho * Tp1))
  have hc_pos : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc_sq : c ^ 2 = Δ_f / (2 * C2 * rho * Tp1) := Real.sq_sqrt (by positivity)
  let η : ℕ → ℝ := fun _ ↦ c
  have hη_sum_range : ∑ t ∈ Finset.range (T + 1), η t = Tp1 * c := by
    simp [η, Tp1]
  have hη_sum_fin : ∑ _t : Fin (T + 1), c = Tp1 * c := by
    simp [Tp1]
  have hη_sq_sum : ∑ _t : Fin (T + 1), c ^ 2 = Δ_f / (2 * C2 * rho) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change Tp1 * c ^ 2 = _
    rw [hc_sq]
    field_simp [hTp1.ne', hC2.ne', hrho.ne']
  have hconv := zosga_moreau_convergence hAE hB hBF hrho (by linarith : rho < 2 * rho) hwconc hθ₀
    (fun _ _ ↦ hc_pos.le) (by rw [hη_sum_range]; positivity) hμ
  dsimp only at hconv
  rw [hη_sum_fin, hη_sq_sum] at hconv
  have hC2_cancel : C2 * (2 * rho) * (Δ_f / (2 * C2 * rho)) = Δ_f := by
    field_simp [hC2.ne', hrho.ne']
  have hratio : (2 * rho) / (2 * rho - rho) = 2 := by
    rw [show 2 * rho - rho = rho by ring]; field_simp [hrho.ne']
  have hfirst_eq : (2 * Δ_f) / (Tp1 * c) = 4 * Real.sqrt (Δ_f * rho * C2 / (2 * Tp1)) := by
    have hsq : ((2 * Δ_f) / (Tp1 * c)) ^ 2 =
        (4 * Real.sqrt (Δ_f * rho * C2 / (2 * Tp1))) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, hc_sq, Real.sq_sqrt (by positivity)]
      field_simp [hTp1.ne', hC2.ne', hrho.ne', hΔf.ne']
      ring
    have h1 : 0 ≤ (2 * Δ_f) / (Tp1 * c) := by positivity
    have h2 : 0 ≤ 4 * Real.sqrt (Δ_f * rho * C2 / (2 * Tp1)) := by positivity
    nlinarith
  have hC1_nn : 0 ≤ C1 := by
    have hA := hAE.toAssumptionA
    have hB' := hB; rw [assumptionB_iff] at hB'
    have hBF0 := nonneg_of_wirtingerCograd_bound hA hBF
    have hL1 := (assumptionAZO_iff.1 hB'.2.1).2.1
    exact zosgaC1_nonneg Metric.diam_nonneg hBF0 hL1 M_U S
  have hnum_le : moreauEnvPhi P ω F Wset Θ H (Real.toNNReal (2 * rho)⁻¹) θ₀ -
      sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) +
      C2 * (2 * rho) * (Δ_f / (2 * C2 * rho)) ≤ 2 * Δ_f := by
    rw [hC2_cancel]; linarith
  have hstep1 : ((moreauEnvPhi P ω F Wset Θ H (Real.toNNReal (2 * rho)⁻¹) θ₀ -
      sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) +
      C2 * (2 * rho) * (Δ_f / (2 * C2 * rho))) / (Tp1 * c) +
      C1 * (2 * rho) * μ) ≤
      4 * Real.sqrt (Δ_f * rho * C2 / (2 * Tp1)) + 2 * C1 * rho * μ := by
    have hdiv := div_le_div_of_nonneg_right hnum_le (mul_pos hTp1 hc_pos).le
    rw [hfirst_eq] at hdiv
    linarith
  have hstep2 : (∑ t : Fin (T + 1), c *
      ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H (Real.toNNReal (2 * rho)⁻¹))
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂
          Measure.pi (fun _ : Fin (T + 1) ↦
            P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))))) /
      (Tp1 * c) ≤
      2 * (4 * Real.sqrt (Δ_f * rho * C2 / (2 * Tp1)) + 2 * C1 * rho * μ) := by
    calc (∑ t : Fin (T + 1), c *
          ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H (Real.toNNReal (2 * rho)⁻¹))
            (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂
              Measure.pi (fun _ : Fin (T + 1) ↦
                P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))))) /
          (Tp1 * c)
        ≤ (2 * rho) / (2 * rho - rho) *
            ((moreauEnvPhi P ω F Wset Θ H (Real.toNNReal (2 * rho)⁻¹) θ₀ -
                sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) +
                C2 * (2 * rho) * (Δ_f / (2 * C2 * rho))) / (Tp1 * c) +
              C1 * (2 * rho) * μ) := hconv
      _ = 2 * ((moreauEnvPhi P ω F Wset Θ H (Real.toNNReal (2 * rho)⁻¹) θ₀ -
                sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) +
                C2 * (2 * rho) * (Δ_f / (2 * C2 * rho))) / (Tp1 * c) +
              C1 * (2 * rho) * μ) := by rw [hratio]
      _ ≤ 2 * (4 * Real.sqrt (Δ_f * rho * C2 / (2 * Tp1)) + 2 * C1 * rho * μ) :=
          mul_le_mul_of_nonneg_left hstep1 (by norm_num)
  have hbias_le : 4 * C1 * rho * μ ≤ 8 * (C1 * rho * μ) := by
    nlinarith [mul_nonneg (mul_nonneg hC1_nn hrho.le) hμ.le]
  rw [hη_sum_fin]
  linarith [hstep2, hbias_le]

end Theorem2

end Papers.arxiv_2304_11464

end
