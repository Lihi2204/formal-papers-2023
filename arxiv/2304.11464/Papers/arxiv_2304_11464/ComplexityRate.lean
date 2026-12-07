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

public import Papers.arxiv_2304_11464.ConvergenceAnalysis

/-!
# Complexity and ε-Stationarity Rate for ZoSGA (Remark 3)

Formalization and dimension-uniform complexity bounds for Remark 3 in Section III of
Hashmi–Pougkakiotis–Kalogerias (`arXiv:2304.11464` v1):

1. `zosga_eps_stationarity_of_params`: explicit `O(S^2 ε^{-4})` iteration threshold and
   `O(√(M_U S) ε^{-2})` smoothing scale guaranteeing `E[‖∇ ϕ^{1/(2ρ)}(θ_{t*})‖] ≤ ε`.
2. `zosga_complexity_uniform_dims`: dimension-uniform `O(S^2 ε^{-4})` corollary with
   `μ = (M_U (T + 1))^{-1/2}` (correcting the `O(√S ε^{-4})` `S`-scaling claim refuted in
   `erratum4_remark2_sqrtS_scaling_counterexample`).

All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section III: Complexity and ε-Stationarity (Remark 3) -/

section Remark2

variable {S M_U : ℕ} {Ξ Ω : Type*}

private lemma sq_integral_le_integral_sq_prob {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {X : α → ℝ} (hX : Integrable X ν)
    (hX2 : Integrable (fun a ↦ X a ^ 2) ν) :
    (∫ a, X a ∂ν) ^ 2 ≤ ∫ a, X a ^ 2 ∂ν := by
  set m : ℝ := ∫ a, X a ∂ν
  have h12 : Integrable (fun a ↦ X a ^ 2 - 2 * m * X a) ν := hX2.sub (hX.const_mul (2 * m))
  have hc : Integrable (fun _ : α ↦ m ^ 2) ν := integrable_const _
  have hnn : 0 ≤ ∫ a, (X a - m) ^ 2 ∂ν := integral_nonneg fun a ↦ sq_nonneg _
  have heq : (fun a ↦ (X a - m) ^ 2) = fun a ↦ X a ^ 2 - 2 * m * X a + m ^ 2 := by
    ext a; ring
  rw [heq, integral_add h12 hc, integral_sub hX2 (hX.const_mul (2 * m)), integral_const_mul,
    integral_const, smul_eq_mul, probReal_univ, one_mul] at hnn
  have hm : 2 * m * ∫ a, X a ∂ν = 2 * m ^ 2 := by change 2 * m * m = 2 * m ^ 2; ring
  linarith

/-- **Remark 3 (Explicit `O(S^2 ε^{-4})` stationarity threshold)**: if `T + 1 ≥ 128 Δ_f ρ C₂ / ε^4`
and `16 C₁ ρ μ ≤ ε^2`, then both the square-root expected squared Moreau-envelope gradient norm and
the expected Moreau-envelope gradient norm `E[‖∇ ϕ^{1/(2ρ)}(θ_{t*})‖]` are at most `ε`. -/
theorem zosga_eps_stationarity_of_params [MeasurableSpace Ξ]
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
    {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hT_ge : 128 * Δ_f * rho * zosgaC2 B_F L_H0 S / ε ^ 4 ≤ (T : ℝ) + 1)
    (hμ_le : 16 * zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * rho * μ ≤ ε ^ 2) :
    let lam := Real.toNNReal (2 * rho)⁻¹
    let η : ℕ → ℝ := fun _ ↦ Real.sqrt (Δ_f / (2 * zosgaC2 B_F L_H0 S * rho * ((T : ℝ) + 1)))
    let μTraj := Measure.pi (fun _ : Fin (T + 1) ↦
      P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))))
    ((∑ t : Fin (T + 1), η t *
        ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
          (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂μTraj) /
        (∑ t : Fin (T + 1), η t)) ^ (1 / 2 : ℝ) ≤ ε ∧
    (∑ t : Fin (T + 1), η t *
        ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
          (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ∂μTraj) /
        (∑ t : Fin (T + 1), η t) ≤ ε := by
  dsimp only
  set lam : ℝ≥0 := Real.toNNReal (2 * rho)⁻¹
  set Tp1 : ℝ := (T : ℝ) + 1
  have hTp1 : 0 < Tp1 := by positivity
  set c : ℝ := Real.sqrt (Δ_f / (2 * zosgaC2 B_F L_H0 S * rho * Tp1))
  have hc_pos : 0 < c := Real.sqrt_pos.2 (by positivity)
  let η : ℕ → ℝ := fun _ ↦ c
  let μTraj := Measure.pi (fun _ : Fin (T + 1) ↦
    P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))))
  have hconv := zosga_moreau_convergence_const_step (T := T) hAE hB hBF hrho hwconc hθ₀ hΔf hC2
    hΔf_le hμ
  dsimp only at hconv
  have hrad_le : Δ_f * rho * zosgaC2 B_F L_H0 S / (2 * Tp1) ≤ ε ^ 4 / 256 := by
    have hmul : 128 * Δ_f * rho * zosgaC2 B_F L_H0 S ≤ Tp1 * ε ^ 4 :=
      (div_le_iff₀ (by positivity : 0 < ε ^ 4)).1 hT_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsqrt_le : 8 * Real.sqrt (Δ_f * rho * zosgaC2 B_F L_H0 S / (2 * Tp1)) ≤ ε ^ 2 / 2 := by
    have hs : Real.sqrt (Δ_f * rho * zosgaC2 B_F L_H0 S / (2 * Tp1)) ≤ ε ^ 2 / 16 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc Δ_f * rho * zosgaC2 B_F L_H0 S / (2 * Tp1) ≤ ε ^ 4 / 256 := hrad_le
        _ = (ε ^ 2 / 16) ^ 2 := by ring
    linarith
  have hbias_le : 8 * (zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * rho * μ) ≤ ε ^ 2 / 2 := by
    linarith
  have hEsq_le : (∑ t : Fin (T + 1), c *
      ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂μTraj) /
      (∑ _t : Fin (T + 1), c) ≤ ε ^ 2 :=
    hconv.trans (by linarith)
  have hEsq_nn : 0 ≤ (∑ t : Fin (T + 1), c *
      ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂μTraj) /
      (∑ _t : Fin (T + 1), c) := by
    refine div_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg hc_pos.le
      (integral_nonneg fun _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ hc_pos.le)
  have hrpow : ((∑ t : Fin (T + 1), c *
      ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂μTraj) /
      (∑ _t : Fin (T + 1), c)) ^ (1 / 2 : ℝ) ≤ ε := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    exact ⟨hε.le, hEsq_le⟩
  refine ⟨hrpow, ?_⟩
  have hA := hAE.toAssumptionA
  have hB' := hB; rw [assumptionB_iff] at hB'
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨hF, ⟨hΘcomp, hΘconv, _, _, _⟩, _, _, _⟩
  have hH_meas := (assumptionAZO_iff.1 hB'.2.1).2.2.1
  have hW_meas := hB'.2.2.2
  have hlam : 0 < lam := Real.toNNReal_pos.2 (inv_pos.2 (by positivity : 0 < 2 * rho))
  have hlam_coe : (lam : ℝ) = (2 * rho)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hρl : 0 < 1 - rho * (lam : ℝ) := by rw [hlam_coe]; field_simp; norm_num
  have hcont_grad1 : Continuous (fun x ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) x‖) :=
    (lipschitzWith_gradient_moreauEnvPhi hA hwconc hlam hρl).continuous.norm
  have hcont_grad2 : Continuous (fun x ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) x‖ ^ 2) :=
    hcont_grad1.pow 2
  obtain ⟨M1, hM1⟩ := (hΘcomp.image_of_continuousOn hcont_grad1.norm.continuousOn).bddAbove
  obtain ⟨M2, hM2⟩ := (hΘcomp.image_of_continuousOn hcont_grad2.norm.continuousOn).bddAbove
  have hvar_le : ∀ t : Fin (T + 1),
      (∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
          (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ∂μTraj) ^ 2 ≤
        ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
          (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂μTraj := by
    intro t
    have htm := measurable_zoSGATraj T (hF.of_le (by norm_num)) μ Θ η hH_meas hW_meas θ₀ t
    have hmem : ∀ s, zoSGATraj T F μ H Θ ω η WOracle θ₀ s t ∈ Θ := fun s ↦
      zoSGATraj_mem hΘcomp.isClosed hΘconv hθ₀ s t
    have hint1 : Integrable (fun s ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ s t)‖) μTraj :=
      Integrable.of_bound (hcont_grad1.measurable.comp htm).aestronglyMeasurable M1
        (ae_of_all _ fun s ↦ hM1 ⟨_, hmem s, rfl⟩)
    have hint2 : Integrable (fun s ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ s t)‖ ^ 2) μTraj :=
      Integrable.of_bound (hcont_grad2.measurable.comp htm).aestronglyMeasurable M2
        (ae_of_all _ fun s ↦ hM2 ⟨_, hmem s, rfl⟩)
    exact sq_integral_le_integral_sq_prob μTraj hint1 hint2
  set denom : ℝ := ∑ _t : Fin (T + 1), c
  have hdenom : 0 < denom := by
    change 0 < ∑ _t : Fin (T + 1), c
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; positivity
  set g : Fin (T + 1) → ℝ := fun t ↦ ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
    (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ∂μTraj
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (T + 1)))
    (fun _ ↦ Real.sqrt c) (fun t ↦ Real.sqrt c * g t)
  have hcs1 : (∑ t : Fin (T + 1), Real.sqrt c * (Real.sqrt c * g t)) =
      ∑ t : Fin (T + 1), c * g t := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt hc_pos.le]
  have hcs2 : (∑ _t : Fin (T + 1), Real.sqrt c ^ 2) = denom := by
    refine Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt hc_pos.le
  have hcs3 : (∑ t : Fin (T + 1), (Real.sqrt c * g t) ^ 2) ≤
      ∑ t : Fin (T + 1), c * ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂μTraj := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt hc_pos.le]
    exact mul_le_mul_of_nonneg_left (hvar_le t) hc_pos.le
  rw [hcs1, hcs2] at hcs
  have hsq_lin : ((∑ t : Fin (T + 1), c * g t) / denom) ^ 2 ≤ ε ^ 2 := by
    rw [div_pow]
    calc (∑ t : Fin (T + 1), c * g t) ^ 2 / denom ^ 2
        ≤ (denom * ∑ t : Fin (T + 1), (Real.sqrt c * g t) ^ 2) / denom ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg denom)
      _ = (∑ t : Fin (T + 1), (Real.sqrt c * g t) ^ 2) / denom := by
          field_simp [hdenom.ne']
      _ ≤ (∑ t : Fin (T + 1), c * ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
            (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂μTraj) / denom :=
          div_le_div_of_nonneg_right hcs3 hdenom.le
      _ ≤ ε ^ 2 := hEsq_le
  have hlin_nn : 0 ≤ (∑ t : Fin (T + 1), c * g t) / denom :=
    div_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg hc_pos.le
      (integral_nonneg fun _ ↦ norm_nonneg _)) hdenom.le
  nlinarith

/-- **Corrected Remark 3 (Dimension-uniform `O(S^2 ε^{-4})` stationarity corollary)**: given
uniform scalar bounds `(B_F, L_H0, L_H1, rho, Δ_f, Δ_Θ)`, there exists a universal constant
`C > 0` independent of `(S, M_U, P, ω, F, H, Θ, Wset, ε, T)` such that for every `S ≥ 1`, `M_U ≥ 1`,
any two-stage problem satisfying `AssumptionAExtended`, `AssumptionB`, `Metric.diam Θ ≤ Δ_Θ`,
and `hΔf_le`, taking `T + 1 ≥ C * S^2 / ε^4` and `μ = 1 / √(M_U * (T + 1))` guarantees both the
RMS and expected Moreau-envelope gradient norm `≤ ε`. This corrects the preprint's false
`O(√S ε^{-4})` `S`-scaling claim (`erratum4_remark2_sqrtS_scaling_counterexample`). -/
theorem zosga_complexity_uniform_dims {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {B_F L_H0 L_H1 rho Δ_f Δ_Θ : ℝ}
    (hBF_pos : 0 < B_F) (hLH0_pos : 0 < L_H0) (hLH1_nn : 0 ≤ L_H1)
    (hrho : 0 < rho) (hΔf : 0 < Δ_f) (hΔΘ : 0 ≤ Δ_Θ) :
    ∃ C > 0, ∀ {S M_U : ℕ}, 0 < S → 0 < M_U →
      ∀ {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
        {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
        {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
        {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
        {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
        {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H : ℝ}
        {rho_tilde : Ξ → ℝ}
        {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)},
        AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde →
        AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle →
        (∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P,
          ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F) →
        NonsmoothOptimization.IsWeaklyConcaveOn rho Θ
          (firstStageObj P ω F Wset H) →
        Metric.diam Θ ≤ Δ_Θ →
        ∀ {θ₀ : EuclideanSpace ℝ (Fin S)}, θ₀ ∈ Θ →
          moreauEnvPhi P ω F Wset Θ H (Real.toNNReal (2 * rho)⁻¹) θ₀ -
              sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) ≤ Δ_f →
          ∀ {ε : ℝ}, 0 < ε → ∀ {T : ℕ},
            C * (S : ℝ) ^ 2 / ε ^ 4 ≤ (T : ℝ) + 1 →
            let μ := 1 / Real.sqrt ((M_U : ℝ) * ((T : ℝ) + 1))
            let lam := Real.toNNReal (2 * rho)⁻¹
            let η : ℕ → ℝ := fun _ ↦
              Real.sqrt (Δ_f / (2 * zosgaC2 B_F L_H0 S * rho * ((T : ℝ) + 1)))
            let μTraj := Measure.pi (fun _ : Fin (T + 1) ↦
              P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))))
            ((∑ t : Fin (T + 1), η t *
                ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
                  (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ^ 2 ∂μTraj) /
                (∑ t : Fin (T + 1), η t)) ^ (1 / 2 : ℝ) ≤ ε ∧
            (∑ t : Fin (T + 1), η t *
                ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
                  (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)‖ ∂μTraj) /
                (∑ t : Fin (T + 1), η t) ≤ ε := by
  set C_var : ℝ := 768 * Δ_f * rho * B_F ^ 2 * L_H0 ^ 2
  set C_bias : ℝ := (32 * Δ_Θ * B_F * L_H1 * rho) ^ 2
  refine ⟨max C_var C_bias, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro S M_U hS hMU P _ ω F Wset Θ Θ' H 𝒰 B_H rho_tilde WOracle
    hAE hB hBF hwconc hdiam θ₀ hθ₀ hΔf_le ε hε T hT
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have hS_ge_one : (1 : ℝ) ≤ S := Nat.one_le_cast.2 hS
  have hS_le_sq : (S : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
  have hMU_pos : (0 : ℝ) < M_U := Nat.cast_pos.2 hMU
  set Tp1 : ℝ := (T : ℝ) + 1
  have hTp1 : 0 < Tp1 := by positivity
  set μ : ℝ := 1 / Real.sqrt ((M_U : ℝ) * Tp1)
  have hμ_pos : 0 < μ := div_pos zero_lt_one (Real.sqrt_pos.2 (mul_pos hMU_pos hTp1))
  have hC2_pos : 0 < zosgaC2 B_F L_H0 S := by
    rw [zosgaC2_apply]
    have hdim : (0 : ℝ) < (S : ℝ) ^ 2 + 2 * (S : ℝ) := by positivity
    positivity
  have hC2_le : zosgaC2 B_F L_H0 S ≤ 6 * B_F ^ 2 * L_H0 ^ 2 * (S : ℝ) ^ 2 := by
    rw [zosgaC2_apply]
    have hmul : (S : ℝ) ^ 2 + 2 * (S : ℝ) ≤ 3 * (S : ℝ) ^ 2 := by linarith
    have hfac : 0 ≤ 2 * B_F ^ 2 * L_H0 ^ 2 := by positivity
    calc 2 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ))
        ≤ 2 * B_F ^ 2 * L_H0 ^ 2 * (3 * (S : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul hfac
      _ = 6 * B_F ^ 2 * L_H0 ^ 2 * (S : ℝ) ^ 2 := by ring
  have hT1 : 128 * Δ_f * rho * zosgaC2 B_F L_H0 S / ε ^ 4 ≤ Tp1 := by
    have hnum : 128 * Δ_f * rho * zosgaC2 B_F L_H0 S ≤ C_var * (S : ℝ) ^ 2 := by
      have hfac : 0 ≤ 128 * Δ_f * rho := by positivity
      calc 128 * Δ_f * rho * zosgaC2 B_F L_H0 S
          ≤ 128 * Δ_f * rho * (6 * B_F ^ 2 * L_H0 ^ 2 * (S : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hC2_le hfac
        _ = C_var * (S : ℝ) ^ 2 := by simp only [C_var]; ring
    have h1 : 128 * Δ_f * rho * zosgaC2 B_F L_H0 S / ε ^ 4 ≤
        C_var * (S : ℝ) ^ 2 / ε ^ 4 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have h2 : C_var * (S : ℝ) ^ 2 / ε ^ 4 ≤ max C_var C_bias * (S : ℝ) ^ 2 / ε ^ 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (by positivity)
    exact h1.trans (h2.trans hT)
  have hT2 : C_bias * (S : ℝ) ≤ Tp1 * ε ^ 4 := by
    have h1 : C_bias * (S : ℝ) / ε ^ 4 ≤ C_bias * (S : ℝ) ^ 2 / ε ^ 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS_le_sq (by simp only [C_bias]; positivity))
        (by positivity)
    have h2 : C_bias * (S : ℝ) ^ 2 / ε ^ 4 ≤ max C_var C_bias * (S : ℝ) ^ 2 / ε ^ 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by positivity)
    exact (div_le_iff₀ (by positivity : 0 < ε ^ 4)).1 (h1.trans (h2.trans hT))
  have hμ_le : 16 * zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * rho * μ ≤ ε ^ 2 := by
    have heq : 16 * zosgaC1 (Metric.diam Θ) B_F L_H1 M_U S * rho * μ =
        (32 * Metric.diam Θ * B_F * L_H1 * rho * Real.sqrt (S : ℝ)) / Real.sqrt Tp1 := by
      rw [zosgaC1_apply]
      simp only [μ]
      rw [Real.sqrt_mul hMU_pos.le, Real.sqrt_mul hMU_pos.le]
      have hsqrtMU : Real.sqrt (M_U : ℝ) ≠ 0 := (Real.sqrt_pos.2 hMU_pos).ne'
      field_simp [hsqrtMU]; ring
    have hle_diam :
        32 * Metric.diam Θ * B_F * L_H1 * rho * Real.sqrt (S : ℝ) ≤
          32 * Δ_Θ * B_F * L_H1 * rho * Real.sqrt (S : ℝ) := by
      gcongr
    rw [heq, div_le_iff₀ (Real.sqrt_pos.2 hTp1)]
    have hsq : (32 * Δ_Θ * B_F * L_H1 * rho * Real.sqrt (S : ℝ)) ^ 2 ≤
        (ε ^ 2 * Real.sqrt Tp1) ^ 2 := by
      have hL : (32 * Δ_Θ * B_F * L_H1 * rho * Real.sqrt (S : ℝ)) ^ 2 =
          C_bias * (S : ℝ) := by
        simp only [C_bias]
        rw [mul_pow, Real.sq_sqrt hS_pos.le]
      have hR : (ε ^ 2 * Real.sqrt Tp1) ^ 2 = Tp1 * ε ^ 4 := by
        rw [mul_pow, Real.sq_sqrt hTp1.le]; ring
      rw [hL, hR]
      exact hT2
    have h1 : 0 ≤ 32 * Δ_Θ * B_F * L_H1 * rho * Real.sqrt (S : ℝ) := by positivity
    have h2 : 0 ≤ ε ^ 2 * Real.sqrt Tp1 := by positivity
    have h3 : 32 * Δ_Θ * B_F * L_H1 * rho * Real.sqrt (S : ℝ) ≤ ε ^ 2 * Real.sqrt Tp1 := by
      nlinarith
    exact hle_diam.trans h3
  exact zosga_eps_stationarity_of_params hAE hB hBF hrho hwconc hθ₀ hΔf hC2_pos hΔf_le hε
    hμ_pos hT1 hμ_le

end Remark2

end Papers.arxiv_2304_11464

end
