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

public import Papers.arxiv_2304_11464.MoreauMcShaneBridge

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sample Gradient Second-Moment and Approximation Bias Bounds (Lemmas 4–5)

Formalization of Lemmas 4 and 5 in Section III of Hashmi–Pougkakiotis–Kalogerias
(`arXiv:2304.11464` v1):

1. **Lemma 4 (`norm_zoSampleGradEst_le`, `integrable_norm_zoSampleGradEst_sq_prod`,
   `integral_norm_zoSampleGradEst_sq_le`, `integral_norm_zoSampleGradEst_sq_le_two_mul_zosgaC2`)**:
   pointwise bound and joint `P ⊗ N(0, I_S)` second-moment bound `4 B_F^2 L_{H,0}^2 (S^2 + 2S)`.
2. **Lemma 5 (`integrable_zoSampleGradEst_prod`,
   `integral_zoSampleGradEst_eq_expected_zoCompGradApprox`, `integrable_zoCompGradApprox`,
   `norm_expected_zoCompGradApprox_sub_grad_le_sharp`, `norm_expected_zoCompGradApprox_sub_grad_le`,
   `norm_integral_zoSampleGradEst_sub_grad_le`)**: Fubini expectation bridge and `O(|μ|)`
   approximation bias bounds against `∇ f(θ)`.

All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section III: Sample Gradient Second-Moment Bound (Lemma 4) -/

section Lemma4

variable {S M_U : ℕ} {Ξ Ω : Type*}

/-- **Lemma 4 (Pointwise sample gradient bound)**: valid for all `μ : ℝ` (including `μ = 0`). -/
theorem norm_zoSampleGradEst_le
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ} (μ : ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω} {u : EuclideanSpace ℝ (Fin S)}
    {W : EuclideanSpace ℂ (Fin M_U)} {B_F L_H0 : ℝ}
    (hL0 : 0 ≤ L_H0)
    (hBF : ‖wirtingerCograd F W (H θ w₀)‖ ≤ B_F)
    (hΔ : ‖H (θ + μ • u) w₀ - H (θ - μ • u) w₀‖ ≤ 2 * |μ| * L_H0 * ‖u‖) :
    ‖zoSampleGradEst F μ H θ w₀ u W‖ ≤ 2 * B_F * L_H0 * ‖u‖ ^ 2 := by
  have hB0 : 0 ≤ B_F := (norm_nonneg _).trans hBF
  by_cases hμ : μ = 0
  · subst hμ
    have hzero : zoSampleGradEst F 0 H θ w₀ u W = 0 := by simp [zoSampleGradEst_apply]
    rw [hzero, norm_zero]
    positivity
  rw [zoSampleGradEst_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv]
  have hc : |cogradPairing (wirtingerCograd F W (H θ w₀)) (zoChannelDelta H θ w₀ μ u)| ≤
      (2 * |μ| * L_H0 * ‖u‖) * B_F := by
    rw [zoChannelDelta_apply]
    exact (abs_cogradPairing_le _ _).trans
      (mul_le_mul hΔ hBF (norm_nonneg _) (by positivity))
  calc |μ|⁻¹ * |cogradPairing (wirtingerCograd F W (H θ w₀)) (zoChannelDelta H θ w₀ μ u)| * ‖u‖
      ≤ |μ|⁻¹ * ((2 * |μ| * L_H0 * ‖u‖) * B_F) * ‖u‖ := by gcongr
    _ = 2 * B_F * L_H0 * ‖u‖ ^ 2 := by field_simp [abs_ne_zero.2 hμ]

/-- Integrability and joint `P ⊗ N(0, I_S)` second-moment bound for the sample gradient
estimator `zoSampleGradEst` at a fixed `θ ∈ Θ`. -/
theorem integrable_norm_zoSampleGradEst_sq_prod [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hB : AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F)
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) (μ : ℝ) :
    Integrable (fun q : Ξ × EuclideanSpace ℝ (Fin S) ↦
        ‖zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))‖ ^ 2)
      (P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) ∧
    ∫ q : Ξ × EuclideanSpace ℝ (Fin S),
        ‖zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))‖ ^ 2
        ∂(P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) ≤
      4 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ)) := by
  have hB' := hB; rw [assumptionB_iff] at hB'
  rcases hB' with ⟨hA, hAZO, hW_arg, hW_meas⟩
  have _ := nonneg_of_wirtingerCograd_bound hA hBF
  have hae_BF := ae_forall_mem_wirtingerCograd_le hA hBF
  have hA' := hA; rw [assumptionA_iff] at hA'
  have hF := hA'.1
  have hAZO' := hAZO; rw [assumptionAZO_iff] at hAZO'
  rcases hAZO' with ⟨hL0, _, hH_meas, hae_AZO⟩
  let ν := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))
  have hmeas_est : Measurable (fun q : Ξ × EuclideanSpace ℝ (Fin S) ↦
      zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))) :=
    (measurable_zoSampleGradEst (hF.of_le (by norm_num)) μ hH_meas hW_meas).comp
      ((measurable_const : Measurable fun _ : Ξ × EuclideanSpace ℝ (Fin S) ↦ θ).prodMk
        measurable_id)
  have hae_ξ_BF : ∀ᵐ ξ ∂P,
      ‖wirtingerCograd F (WOracle θ (ω ξ)) (H θ (ω ξ))‖ ≤ B_F := by
    filter_upwards [hae_BF, hW_arg θ hθ] with ξ hBFξ hWξ
    exact hBFξ θ hθ _ (mem_secondStageArgmax_iff.1 hWξ).1
  have hae_q_BF : ∀ᵐ q ∂(P.prod ν),
      ‖wirtingerCograd F (WOracle θ (ω q.1)) (H θ (ω q.1))‖ ≤ B_F :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hae_ξ_BF
  have hae_q_Lip0 : ∀ᵐ q ∂(P.prod ν),
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin S), ‖H z₁ (ω q.1) - H z₂ (ω q.1)‖ ≤ L_H0 * ‖z₁ - z₂‖ :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae (hae_AZO.mono fun _ h ↦ h.2.1)
  have hae_bd : ∀ᵐ q ∂(P.prod ν),
      ‖zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))‖ ^ 2 ≤
        (4 * B_F ^ 2 * L_H0 ^ 2) * ‖q.2‖ ^ 4 := by
    filter_upwards [hae_q_BF, hae_q_Lip0] with q hqBF hqLip
    have hΔ : ‖H (θ + μ • q.2) (ω q.1) - H (θ - μ • q.2) (ω q.1)‖ ≤
        2 * |μ| * L_H0 * ‖q.2‖ := by
      have hsub : ‖(θ + μ • q.2) - (θ - μ • q.2)‖ = 2 * |μ| * ‖q.2‖ := by
        rw [show (θ + μ • q.2) - (θ - μ • q.2) = (2 * μ) • q.2 by rw [two_mul, add_smul]; abel,
          norm_smul, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
      calc ‖H (θ + μ • q.2) (ω q.1) - H (θ - μ • q.2) (ω q.1)‖
          ≤ L_H0 * ‖(θ + μ • q.2) - (θ - μ • q.2)‖ := hqLip _ _
        _ = 2 * |μ| * L_H0 * ‖q.2‖ := by rw [hsub]; ring
    have hpt := norm_zoSampleGradEst_le μ hL0 hqBF hΔ
    calc ‖zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))‖ ^ 2
        ≤ (2 * B_F * L_H0 * ‖q.2‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
      _ = (4 * B_F ^ 2 * L_H0 ^ 2) * ‖q.2‖ ^ 4 := by ring
  have hint_u4_base :
      Integrable (fun q : Ξ × EuclideanSpace ℝ (Fin S) ↦ ‖q.2‖ ^ 4) (P.prod ν) :=
    (measurePreserving_snd (μ := P) (ν := ν)).integrable_comp_of_integrable
      (NonsmoothOptimization.integrable_pow_norm_stdGaussian (E := EuclideanSpace ℝ (Fin S)) 4)
  have hint_u4 : Integrable (fun q : Ξ × EuclideanSpace ℝ (Fin S) ↦
      (4 * B_F ^ 2 * L_H0 ^ 2) * ‖q.2‖ ^ 4) (P.prod ν) :=
    hint_u4_base.const_mul _
  have hint_sq : Integrable (fun q : Ξ × EuclideanSpace ℝ (Fin S) ↦
      ‖zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))‖ ^ 2) (P.prod ν) :=
    hint_u4.mono' (hmeas_est.norm.pow_const 2).aestronglyMeasurable
      (hae_bd.mono fun q hq ↦ by simpa [Real.norm_eq_abs] using hq)
  refine ⟨hint_sq, ?_⟩
  calc ∫ q, ‖zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))‖ ^ 2 ∂(P.prod ν)
      ≤ ∫ q : Ξ × EuclideanSpace ℝ (Fin S), (4 * B_F ^ 2 * L_H0 ^ 2) * ‖q.2‖ ^ 4 ∂(P.prod ν) :=
        integral_mono_ae hint_sq hint_u4 hae_bd
    _ = (4 * B_F ^ 2 * L_H0 ^ 2) * ∫ u : EuclideanSpace ℝ (Fin S), ‖u‖ ^ 4 ∂ν := by
        rw [integral_const_mul, integral_prod _ hint_u4_base]
        simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
    _ = 4 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ)) := by
        rw [NonsmoothOptimization.integral_norm_pow_four_stdGaussian, finrank_euclideanSpace_fin]

/-- **Lemma 4 (Eq. (11), sample gradient second-moment bound)**: under `AssumptionB`,
`[IsProbabilityMeasure P]`, and a `P`-a.e. Wirtinger cogradient bound `B_F` on `Θ × Wset`,
for any `θ ∈ Θ` and `μ : ℝ`, the second moment of `zoSampleGradEst` under `P ⊗ N(0, I_S)` is at
most `4 * B_F ^ 2 * L_H0 ^ 2 * (S ^ 2 + 2 * S) = 2 * zosgaC2 B_F L_H0 S`. -/
theorem integral_norm_zoSampleGradEst_sq_le [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hB : AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F)
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) (μ : ℝ) :
    ∫ q : Ξ × EuclideanSpace ℝ (Fin S),
        ‖zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))‖ ^ 2
        ∂(P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) ≤
      4 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ)) :=
  (integrable_norm_zoSampleGradEst_sq_prod hB hBF hθ μ).2

/-- Eq. (11) expressed via `zosgaC2`: the second moment of `zoSampleGradEst` is at most
`2 * zosgaC2 B_F L_H0 S`. -/
theorem integral_norm_zoSampleGradEst_sq_le_two_mul_zosgaC2 [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hB : AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F)
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) (μ : ℝ) :
    ∫ q : Ξ × EuclideanSpace ℝ (Fin S),
        ‖zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))‖ ^ 2
        ∂(P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) ≤
      2 * zosgaC2 B_F L_H0 S := by
  rw [zosgaC2_apply]
  linarith [integral_norm_zoSampleGradEst_sq_le hB hBF hθ μ]

end Lemma4

/-! ### Section III: Unbiasedness Bridge and Approximation Bias (Lemma 5) -/

section Lemma5

variable {S M_U : ℕ} {Ξ Ω : Type*}

/-- Integrability of `zoSampleGradEst` under `P ⊗ N(0, I_S)` for any `θ ∈ Θ` and `μ : ℝ`. -/
theorem integrable_zoSampleGradEst_prod [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hB : AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F)
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) (μ : ℝ) :
    Integrable (fun q : Ξ × EuclideanSpace ℝ (Fin S) ↦
        zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1)))
      (P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) := by
  have hB' := hB; rw [assumptionB_iff] at hB'
  rcases hB' with ⟨hA, hAZO, hW_arg, hW_meas⟩
  have _ := nonneg_of_wirtingerCograd_bound hA hBF
  have hae_BF := ae_forall_mem_wirtingerCograd_le hA hBF
  have hA' := hA; rw [assumptionA_iff] at hA'
  have hF := hA'.1
  have hAZO' := hAZO; rw [assumptionAZO_iff] at hAZO'
  rcases hAZO' with ⟨hL0, _, hH_meas, hae_AZO⟩
  let ν := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))
  have hmeas_est : Measurable (fun q : Ξ × EuclideanSpace ℝ (Fin S) ↦
      zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))) :=
    (measurable_zoSampleGradEst (hF.of_le (by norm_num)) μ hH_meas hW_meas).comp
      ((measurable_const : Measurable fun _ : Ξ × EuclideanSpace ℝ (Fin S) ↦ θ).prodMk
        measurable_id)
  have hae_ξ_BF : ∀ᵐ ξ ∂P,
      ‖wirtingerCograd F (WOracle θ (ω ξ)) (H θ (ω ξ))‖ ≤ B_F := by
    filter_upwards [hae_BF, hW_arg θ hθ] with ξ hBFξ hWξ
    exact hBFξ θ hθ _ (mem_secondStageArgmax_iff.1 hWξ).1
  have hae_q_BF : ∀ᵐ q ∂(P.prod ν),
      ‖wirtingerCograd F (WOracle θ (ω q.1)) (H θ (ω q.1))‖ ≤ B_F :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hae_ξ_BF
  have hae_q_Lip0 : ∀ᵐ q ∂(P.prod ν),
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin S), ‖H z₁ (ω q.1) - H z₂ (ω q.1)‖ ≤ L_H0 * ‖z₁ - z₂‖ :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae (hae_AZO.mono fun _ h ↦ h.2.1)
  have hint_u2 : Integrable (fun q : Ξ × EuclideanSpace ℝ (Fin S) ↦
      (2 * B_F * L_H0) * ‖q.2‖ ^ 2) (P.prod ν) :=
    ((measurePreserving_snd (μ := P) (ν := ν)).integrable_comp_of_integrable
      (NonsmoothOptimization.integrable_pow_norm_stdGaussian
        (E := EuclideanSpace ℝ (Fin S)) 2)).const_mul _
  refine hint_u2.mono' hmeas_est.aestronglyMeasurable ?_
  filter_upwards [hae_q_BF, hae_q_Lip0] with q hqBF hqLip
  have hΔ : ‖H (θ + μ • q.2) (ω q.1) - H (θ - μ • q.2) (ω q.1)‖ ≤
      2 * |μ| * L_H0 * ‖q.2‖ := by
    have hsub : ‖(θ + μ • q.2) - (θ - μ • q.2)‖ = 2 * |μ| * ‖q.2‖ := by
      rw [show (θ + μ • q.2) - (θ - μ • q.2) = (2 * μ) • q.2 by rw [two_mul, add_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
    calc ‖H (θ + μ • q.2) (ω q.1) - H (θ - μ • q.2) (ω q.1)‖
        ≤ L_H0 * ‖(θ + μ • q.2) - (θ - μ • q.2)‖ := hqLip _ _
      _ = 2 * |μ| * L_H0 * ‖q.2‖ := by rw [hsub]; ring
  exact norm_zoSampleGradEst_le μ hL0 hqBF hΔ

/-- **Lemma 5 (Fubini identity)**: the joint expectation of `zoSampleGradEst` under `P ⊗ N(0, I_S)`
equals the `P`-expectation of `zoCompGradApprox`. -/
theorem integral_zoSampleGradEst_eq_expected_zoCompGradApprox [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hB : AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F)
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) (μ : ℝ) :
    ∫ q : Ξ × EuclideanSpace ℝ (Fin S),
        zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))
        ∂(P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) =
      ∫ ξ, zoCompGradApprox F μ H θ (ω ξ) (WOracle θ (ω ξ)) ∂P := by
  have hint := integrable_zoSampleGradEst_prod hB hBF hθ μ
  rw [integral_prod _ hint]
  have hB' := hB; rw [assumptionB_iff] at hB'
  have hAZO' := hB'.2.1; rw [assumptionAZO_iff] at hAZO'
  refine integral_congr_ae ?_
  filter_upwards [hAZO'.2.2.2] with ξ ⟨_, hLip0, _⟩
  exact zoCompGradApprox_eq_integral_zoSampleGradEst_of_lipschitz F μ θ (ω ξ)
    (WOracle θ (ω ξ)) hLip0

/-- Integrability of `ξ ↦ zoCompGradApprox F μ H θ (ω ξ) (WOracle θ (ω ξ))` under `P`. -/
theorem integrable_zoCompGradApprox [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hB : AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle)
    {B_F : ℝ}
    (hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F)
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) (μ : ℝ) :
    Integrable (fun ξ ↦ zoCompGradApprox F μ H θ (ω ξ) (WOracle θ (ω ξ))) P := by
  have hint_left := (integrable_zoSampleGradEst_prod hB hBF hθ μ).integral_prod_left
  have hB' := hB; rw [assumptionB_iff] at hB'
  have hAZO' := hB'.2.1; rw [assumptionAZO_iff] at hAZO'
  refine hint_left.congr ?_
  filter_upwards [hAZO'.2.2.2] with ξ ⟨_, hLip0, _⟩
  exact zoCompGradApprox_eq_integral_zoSampleGradEst_of_lipschitz F μ θ (ω ξ)
    (WOracle θ (ω ξ)) hLip0

/-- **Lemma 5 (Sharp `√S` approximation bias bound)**:
`‖E[∇_θ^μ F(W_θ, H(θ, ω))] - ∇ f(θ)‖ ≤ 2 * |μ| * B_F * L_H1 * √S`. -/
theorem norm_expected_zoCompGradApprox_sub_grad_le_sharp [MeasurableSpace Ξ]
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
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) {μ : ℝ} (hμ : μ ≠ 0) :
    ‖(∫ ξ, zoCompGradApprox F μ H θ (ω ξ) (WOracle θ (ω ξ)) ∂P) -
        ∇ (firstStageObj P ω F Wset H) θ‖ ≤
      2 * |μ| * B_F * L_H1 * Real.sqrt (S : ℝ) := by
  have hB' := hB; rw [assumptionB_iff] at hB'
  rcases hB' with ⟨hA, hAZO, hW_arg, _⟩
  have hae_BF := ae_forall_mem_wirtingerCograd_le hA hBF
  have hAZO' := hAZO; rw [assumptionAZO_iff] at hAZO'
  rcases hAZO' with ⟨_, _, _, hae_AZO⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hgrad⟩ :=
    firstStageObj_regularity_and_gradient_of_assumptionAExtended hAE
  have hAE' := hAE; rw [assumptionAExtended_iff] at hAE'
  have hθΘ' : θ ∈ Θ' := hAE'.2.2.1.2.2.2.1 hθ
  obtain ⟨hint_comp, hgrad_f⟩ := hgrad θ hθΘ' (fun ξ ↦ WOracle θ (ω ξ)) (hW_arg θ hθ)
  have hint_zo := integrable_zoCompGradApprox hB hBF hθ μ
  rw [hgrad_f.gradient, ← integral_sub hint_zo hint_comp]
  calc ‖∫ ξ, (zoCompGradApprox F μ H θ (ω ξ) (WOracle θ (ω ξ)) -
        compWirtingerGrad F H θ (ω ξ) (WOracle θ (ω ξ))) ∂P‖
      ≤ ∫ ξ, ‖zoCompGradApprox F μ H θ (ω ξ) (WOracle θ (ω ξ)) -
          compWirtingerGrad F H θ (ω ξ) (WOracle θ (ω ξ))‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ξ, 2 * |μ| * B_F * L_H1 * Real.sqrt (S : ℝ) ∂P := by
        refine integral_mono_ae (hint_zo.sub hint_comp).norm (integrable_const _) ?_
        filter_upwards [hae_BF, hW_arg θ hθ, hae_AZO] with ξ hBFξ hWξ ⟨hHcd, _, hLip1⟩
        have hW_mem := (mem_secondStageArgmax_iff.1 hWξ).1
        exact norm_zoCompGradApprox_sub_compWirtingerGrad_le hμ (hBFξ θ hθ _ hW_mem)
          (fun z ↦ (hHcd.differentiable (by norm_num) z)) hLip1
    _ = 2 * |μ| * B_F * L_H1 * Real.sqrt (S : ℝ) := by simp

/-- **Lemma 5 (Paper-matched `√(M_U * S)` approximation bias bound)**:
`‖E[∇_θ^μ F(W_θ, H(θ, ω))] - ∇ f(θ)‖ ≤ 2 * |μ| * B_F * L_H1 * √(M_U * S)`. -/
theorem norm_expected_zoCompGradApprox_sub_grad_le [MeasurableSpace Ξ]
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
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) {μ : ℝ} (hμ : μ ≠ 0) :
    ‖(∫ ξ, zoCompGradApprox F μ H θ (ω ξ) (WOracle θ (ω ξ)) ∂P) -
        ∇ (firstStageObj P ω F Wset H) θ‖ ≤
      2 * |μ| * B_F * L_H1 * Real.sqrt ((M_U : ℝ) * (S : ℝ)) := by
  have hsharp := norm_expected_zoCompGradApprox_sub_grad_le_sharp hAE hB hBF hθ hμ
  rcases eq_or_ne M_U 0 with rfl | hMU
  · have hB' := hB; rw [assumptionB_iff] at hB'
    rcases hB' with ⟨hA, _, hW_arg, _⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hgrad⟩ :=
      firstStageObj_regularity_and_gradient_of_assumptionAExtended hAE
    have hAE' := hAE; rw [assumptionAExtended_iff] at hAE'
    obtain ⟨_, hgrad_f⟩ :=
      hgrad θ (hAE'.2.2.1.2.2.2.1 hθ) (fun ξ ↦ WOracle θ (ω ξ)) (hW_arg θ hθ)
    have hzo_fn : ∀ ξ, zoCompGradApprox F μ H θ (ω ξ) (WOracle θ (ω ξ)) = 0 := fun ξ ↦ by
      ext s; simp [zoCompGradApprox_apply, cogradPairing_apply]
    have hcg_fn : ∀ ξ, compWirtingerGrad F H θ (ω ξ) (WOracle θ (ω ξ)) = 0 := fun ξ ↦ by
      ext s; simp [compWirtingerGrad_apply, cogradPairing_apply]
    have hzero_zo : ∫ ξ, zoCompGradApprox F μ H θ (ω ξ) (WOracle θ (ω ξ)) ∂P = 0 := by
      simp [hzo_fn]
    have hzero_gr : ∇ (firstStageObj P ω F Wset H) θ = 0 := by
      rw [hgrad_f.gradient]; simp [hcg_fn]
    rw [hzero_zo, hzero_gr, sub_zero, norm_zero]; simp
  have hB' := hB; rw [assumptionB_iff] at hB'
  have hBF0 : 0 ≤ B_F := nonneg_of_wirtingerCograd_bound hB'.1 hBF
  have hAZO' := hB'.2.1; rw [assumptionAZO_iff] at hAZO'
  have hL1 : 0 ≤ L_H1 := hAZO'.2.1
  have hMU_ge : (1 : ℝ) ≤ (M_U : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hMU)
  have hsqrt_le : Real.sqrt (S : ℝ) ≤ Real.sqrt ((M_U : ℝ) * (S : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) S])
  exact hsharp.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))

/-- Combined Lemma 5 bound on the joint expectation of `zoSampleGradEst` against `∇ f(θ)`. -/
theorem norm_integral_zoSampleGradEst_sub_grad_le [MeasurableSpace Ξ]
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
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ) {μ : ℝ} (hμ : μ ≠ 0) :
    ‖(∫ q : Ξ × EuclideanSpace ℝ (Fin S),
          zoSampleGradEst F μ H θ (ω q.1) q.2 (WOracle θ (ω q.1))
          ∂(P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))))) -
        ∇ (firstStageObj P ω F Wset H) θ‖ ≤
      2 * |μ| * B_F * L_H1 * Real.sqrt ((M_U : ℝ) * (S : ℝ)) := by
  rw [integral_zoSampleGradEst_eq_expected_zoCompGradApprox hB hBF hθ μ]
  exact norm_expected_zoCompGradApprox_sub_grad_le hAE hB hBF hθ hμ

end Lemma5

end Papers.arxiv_2304_11464

end
