module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Hao Sun, Liang Ding,
   Dacheng Tao, "Efficient Federated Learning via Local Adaptive Amended Optimizer with Linear
   Speedup", arXiv:2308.00522 (v1), https://arxiv.org/abs/2308.00522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00522.StochasticMeasurability

import Mathlib.Tactic.Positivity

/-!
# Single-Round Noise Expectations and Martingale Variance Bounds for FedLADA

Single-round stochastic noise expectations over `roundNoiseMeasure m cfg.K μ` for
`arXiv:2308.00522v1`:

1. **Unbiased EMA replacement inside `R₂`**: `integral_roundNoiseMeasure_inner_m_eq_mBar`.
2. **Zero cross-step martingale variance bound**:
   `integral_roundNoiseMeasure_martingale_variance_le`.
3. **Single local step variance bound**: `integral_roundNoiseMeasure_s_k_step_le`.
4. **Repaired expected squared update norm bound (`constGc_repaired`)**:
   `integral_roundNoiseMeasure_roundAdaptiveDirection_sq_le`.

## Main declarations

- `Papers.arxiv_2308_00522.integral_roundNoiseMeasure_inner_m_eq_mBar`,
  `Papers.arxiv_2308_00522.integral_roundNoiseMeasure_martingale_variance_le`,
  `Papers.arxiv_2308_00522.integral_roundNoiseMeasure_s_k_step_le`,
  `Papers.arxiv_2308_00522.integral_roundNoiseMeasure_roundAdaptiveDirection_sq_le`

## Source correspondence

- `src/appendix.tex:216-256, 294-305, 376-388, 518-522`: conditional expectations over
  `roundNoiseMeasure`, unbiasedness inside `R₂`, martingale variance, and `G_c`.
-/

@[expose] public section

namespace Papers.arxiv_2308_00522

open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

section RoundExpectations

private lemma measurable_inner {α : Type*} {d : ℕ} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ ⟪f a, g a⟫) :=
  (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp (hf.prodMk hg)

private lemma norm_hadamard_le_norm_mul_linfNorm {d : ℕ}
    (x w : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard x w‖ ≤ ‖x‖ * linfNorm w := by
  have h1 := norm_hadamard_sq_le x w
  calc
    ‖hadamard x w‖ = √(‖hadamard x w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((‖x‖ * linfNorm w) ^ 2) := Real.sqrt_le_sqrt (by rw [mul_pow]; exact h1)
    _ = ‖x‖ * linfNorm w := Real.sqrt_sq (mul_nonneg (norm_nonneg _) (linfNorm_nonneg _))

private lemma norm_ema_hadamard_le {d : ℕ} (β₁ B_norm B_w : ℝ)
    (f u : ℕ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (hf0 : f 0 = 0)
    (hf_succ : ∀ k, f (k + 1) = β₁ • f k + (1 - β₁) • u (k + 1))
    (hu : ∀ k, ‖u (k + 1)‖ ≤ B_norm) (hw : linfNorm w ≤ B_w) (τ : ℕ) :
    ‖hadamard (f τ) w‖ ≤ (1 + 2 * |β₁|) ^ τ * B_norm * B_w := by
  have hB_norm : 0 ≤ B_norm := (norm_nonneg (u 1)).trans (hu 0)
  have hnorm_f : ‖f τ‖ ≤ (1 + 2 * |β₁|) ^ τ * B_norm := by
    induction τ with
    | zero =>
      rw [hf0, norm_zero]
      positivity
    | succ k ih =>
      rw [hf_succ k]
      calc
        ‖β₁ • f k + (1 - β₁) • u (k + 1)‖
          ≤ |β₁| * ‖f k‖ + |1 - β₁| * ‖u (k + 1)‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |β₁| * ((1 + 2 * |β₁|) ^ k * B_norm) + (1 + |β₁|) * B_norm := by
            refine add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg _))
              (mul_le_mul (abs_sub_le_iff.mpr ⟨by linarith [neg_abs_le β₁],
                by linarith [le_abs_self β₁]⟩) (hu k) (norm_nonneg _) (by positivity))
        _ ≤ |β₁| * ((1 + 2 * |β₁|) ^ k * B_norm) +
              (1 + |β₁|) * ((1 + 2 * |β₁|) ^ k * B_norm) := by
            have h1pow : (1 : ℝ) ≤ (1 + 2 * |β₁|) ^ k :=
              one_le_pow₀ (by linarith [abs_nonneg β₁])
            have hB_pow : B_norm ≤ (1 + 2 * |β₁|) ^ k * B_norm := by
              calc
                B_norm = 1 * B_norm := (one_mul B_norm).symm
                _ ≤ (1 + 2 * |β₁|) ^ k * B_norm := mul_le_mul_of_nonneg_right h1pow hB_norm
            exact add_le_add (le_refl _)
              (mul_le_mul_of_nonneg_left hB_pow (add_nonneg zero_le_one (abs_nonneg β₁)))
        _ = (1 + 2 * |β₁|) ^ (k + 1) * B_norm := by
            rw [pow_succ']
            ring
  calc
    ‖hadamard (f τ) w‖ ≤ ‖f τ‖ * linfNorm w := norm_hadamard_le_norm_mul_linfNorm (f τ) w
    _ ≤ ((1 + 2 * |β₁|) ^ τ * B_norm) * B_w :=
        mul_le_mul hnorm_f hw (linfNorm_nonneg _) (by positivity)
    _ = (1 + 2 * |β₁|) ^ τ * B_norm * B_w := by ring

/-- Unbiased local-momentum inner-product replacement inside `R₂`:
under `AssumptionBoundedStochGrad1`, integrating over `roundNoiseMeasure m cfg.K μ` replaces
each stochastic local momentum `m_{i,τ}` in `⟪v_vec, ...⟫` with the deterministic-gradient EMA
`roundDetEMA` along the stochastic path. -/
theorem integral_roundNoiseMeasure_inner_m_eq_mBar {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams) (hm : 0 < m) (hK : 0 < cfg.K)
    (st : FedLADAGlobalState d)
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {σ_l G_g : ℝ}
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (v_vec ϑ₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, ⟪v_vec, (1 / ((m : ℝ) * (cfg.K : ℝ))) •
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ϑ₀⟫
        ∂roundNoiseMeasure m cfg.K μ =
      ∫ ξ, ⟪v_vec, (1 / ((m : ℝ) * (cfg.K : ℝ))) •
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀⟫
        ∂roundNoiseMeasure m cfg.K μ := by
  have hν_prob : IsProbabilityMeasure (roundNoiseMeasure m cfg.K μ) :=
    isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  have hGg_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hm_eq_sum : ∀ ξ (i : Fin m) (τ : ℕ),
      (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m =
        (1 - cfg.β₁) • ∑ s ∈ Finset.Icc 1 τ,
          cfg.β₁ ^ (τ - s) • roundLocalGrad cfg st gradF_loc g_est ξ i s := fun ξ i τ ↦ by
    rw [roundLocalRollout_eq_fedLADALocalRollout]
    exact fedLADALocalRollout_m_eq_sum cfg st.x st.v st.g_a _ τ
  have hmBar_eq_sum : ∀ ξ (i : Fin m) (τ : ℕ),
      roundDetEMA cfg st gradF_loc g_est ξ i τ =
        (1 - cfg.β₁) • ∑ s ∈ Finset.Icc 1 τ,
          cfg.β₁ ^ (τ - s) •
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x := by
    intro ξ i τ
    induction τ with
    | zero => simp
    | succ k ih =>
      rw [roundDetEMA_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.sub_self,
        pow_zero, one_smul, smul_add, smul_comm cfg.β₁ (1 - cfg.β₁), Finset.smul_sum]
      congr 2
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ k := (Finset.mem_Icc.mp hs).2
      rw [Nat.succ_sub hs_le, pow_succ', smul_smul]
  have hdiff_eq : ∀ ξ,
      ⟪v_vec, (1 / ((m : ℝ) * (cfg.K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
            hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ϑ₀⟫ -
        ⟪v_vec, (1 / ((m : ℝ) * (cfg.K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
            hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀⟫ =
      ∑ τ ∈ Finset.Icc 1 cfg.K, ∑ i : Fin m, ∑ s ∈ Finset.Icc 1 τ,
        let c := (1 / ((m : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁) * cfg.β₁ ^ (τ - s)
        let V := c • hadamard v_vec ϑ₀
        ⟪V, roundLocalGrad cfg st gradF_loc g_est ξ i s -
          gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x⟫ := by
    intro ξ
    have hinner_had : ∀ x y ϑ : EuclideanSpace ℝ (Fin d),
        ⟪x, hadamard y ϑ⟫ = ⟪hadamard x ϑ, y⟫ := fun x y ϑ ↦ by
      rw [inner_eq_sum, inner_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hadamard_apply]; ring
    rw [← inner_sub_right, ← smul_sub, inner_smul_right, ← Finset.sum_sub_distrib, inner_sum]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← hadamard_sub_left, hm_eq_sum, hmBar_eq_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    rw [hadamard_smul_left, inner_smul_right, hinner_had, inner_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [real_inner_smul_right, real_inner_smul_left]
    ring
  have hterm_zero : ∀ τ ∈ Finset.Icc 1 cfg.K, ∀ i : Fin m, ∀ s ∈ Finset.Icc 1 τ,
      ∫ ξ, ⟪((1 / ((m : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) •
            hadamard v_vec ϑ₀,
          roundLocalGrad cfg st gradF_loc g_est ξ i s -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x⟫
        ∂roundNoiseMeasure m cfg.K μ = 0 := by
    intro τ hτ i s hs
    have hτK : τ ≤ cfg.K := (Finset.mem_Icc.mp hτ).2
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsτ : s ≤ τ := (Finset.mem_Icc.mp hs).2
    have hsK : s ≤ cfg.K := hsτ.trans hτK
    let r : Fin cfg.K := ⟨s - 1, by omega⟩
    let idx : Fin m × Fin cfg.K := (i, r)
    have hgrad_eq : ∀ ξ',
        roundLocalGrad cfg st gradF_loc g_est ξ' i s =
          g_est i (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x (ξ' idx) := fun ξ' ↦ by
      rw [roundLocalGrad_def]
      exact roundClientOracle_apply_of_mem cfg gradF_loc g_est ξ' i hs1 hsK _
    simp_rw [hgrad_eq]
    have hmeas_loc : Measurable (fun ξ' : RoundNoise m cfg.K Ω ↦
        (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x) :=
      (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
        (fun _ ↦ st) measurable_const measurable_const measurable_const
        id measurable_id i (s - 1)).1
    have hmeas_int : Measurable (fun ξ' : RoundNoise m cfg.K Ω ↦
        ⟪((1 / ((m : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) •
            hadamard v_vec ϑ₀,
          g_est i (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x (ξ' idx) -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x⟫) := by
      have hg1 : Measurable (fun ξ' : RoundNoise m cfg.K Ω ↦
          g_est i (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x (ξ' idx)) :=
        (h1.meas i).comp (hmeas_loc.prodMk (measurable_pi_apply idx))
      have hg2 : Measurable (fun ξ' : RoundNoise m cfg.K Ω ↦
          gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x) :=
        (hGrad_meas i).comp hmeas_loc
      exact measurable_inner measurable_const (hg1.sub hg2)
    have hbound : ∀ ξ' : RoundNoise m cfg.K Ω,
        ‖⟪((1 / ((m : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) •
            hadamard v_vec ϑ₀,
          g_est i (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x (ξ' idx) -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x⟫‖ ≤
        ‖((1 / ((m : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) •
            hadamard v_vec ϑ₀‖ * (2 * √(d : ℝ) * G_g) := by
      intro ξ'
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have h1_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
        (h2.stoch_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x (ξ' idx))
      have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
        (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x)
      calc
        ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ √(d : ℝ) * G_g + √(d : ℝ) * G_g := add_le_add h1_le h2_le
        _ = 2 * √(d : ℝ) * G_g := by ring
    have hInt : Integrable _ (roundNoiseMeasure m cfg.K μ) :=
      Integrable.of_bound hmeas_int.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
    exact integral_pi_update_inner_eq_zero (fun _ ↦ μ) idx _ _ (g_est i) (gradF_loc i)
      (fun _ _ ↦ rfl)
      (fun ξ' x' ↦ congrArg FedLADALocalState.x
        (roundLocalRollout_update_eq_of_le cfg st gradF_loc g_est ξ' i i r x'
          (Or.inr (Nat.le_refl _))))
      hInt (h1.integrable i) (h1.unbiased i)
  have hLHS_int : Integrable (fun ξ ↦ ⟪v_vec, (1 / ((m : ℝ) * (cfg.K : ℝ))) •
      ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
        hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ϑ₀⟫)
      (roundNoiseMeasure m cfg.K μ) := by
    have hm_meas : Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ϑ₀) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum (Finset.Icc 1 cfg.K)
        fun τ _ ↦ measurable_hadamard
          (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
            (fun _ ↦ st) measurable_const measurable_const measurable_const
            id measurable_id i τ).2.1 measurable_const
    have hmeas_full := measurable_inner (measurable_const (a := v_vec))
      (hm_meas.const_smul (1 / ((m : ℝ) * (cfg.K : ℝ))))
    have hm_pt : ∀ ξ (i : Fin m) (τ : ℕ),
        ‖hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ϑ₀‖ ≤
          (1 + 2 * |cfg.β₁|) ^ τ * (√(d : ℝ) * G_g) * linfNorm ϑ₀ := by
      intro ξ i τ
      refine norm_ema_hadamard_le cfg.β₁ (√(d : ℝ) * G_g) (linfNorm ϑ₀)
        (fun k ↦ (roundLocalRollout cfg st gradF_loc g_est ξ i k).m)
        (fun k ↦ roundClientOracle cfg gradF_loc g_est ξ i k
          (roundLocalRollout cfg st gradF_loc g_est ξ i (k - 1)).x)
        ϑ₀ (by rw [roundLocalRollout_zero, fedLADALocalInit_m])
        (fun k ↦ by rw [roundLocalRollout_succ, fedLADALocalStep_m, Nat.add_sub_cancel])
        (fun k ↦ norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
          (linfNorm_roundClientOracle_le cfg h2 ξ i (k + 1) _))
        le_rfl τ
    refine Integrable.of_bound hmeas_full.aestronglyMeasurable
      (‖v_vec‖ * (1 / ((m : ℝ) * (cfg.K : ℝ))) *
        ((m : ℝ) * (cfg.K : ℝ) * ((1 + 2 * |cfg.β₁|) ^ cfg.K * (√(d : ℝ) * G_g) * linfNorm ϑ₀)))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_assoc (‖v_vec‖)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i : Fin m, ‖∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ϑ₀‖
        ≤ ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
            ‖hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ϑ₀‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, ∑ _τ ∈ Finset.Icc 1 cfg.K,
            ((1 + 2 * |cfg.β₁|) ^ cfg.K * (√(d : ℝ) * G_g) * linfNorm ϑ₀) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ hτ ↦ ?_
          have hτK : τ ≤ cfg.K := (Finset.mem_Icc.mp hτ).2
          have hpow := pow_le_pow_right₀
            (by linarith [abs_nonneg cfg.β₁] : 1 ≤ 1 + 2 * |cfg.β₁|) hτK
          exact (hm_pt ξ i τ).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow (by positivity)) (linfNorm_nonneg ϑ₀))
      _ = (m : ℝ) * (cfg.K : ℝ) *
            ((1 + 2 * |cfg.β₁|) ^ cfg.K * (√(d : ℝ) * G_g) * linfNorm ϑ₀) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
  have hRHS_int : Integrable (fun ξ ↦ ⟪v_vec, (1 / ((m : ℝ) * (cfg.K : ℝ))) •
      ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
        hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀⟫)
      (roundNoiseMeasure m cfg.K μ) := by
    have hmBar_meas : Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum (Finset.Icc 1 cfg.K)
        fun τ _ ↦ measurable_hadamard
          (measurable_roundDetEMA cfg gradF_loc g_est hGrad_meas h1.meas
            (fun _ ↦ st) measurable_const measurable_const measurable_const
            id measurable_id i τ) measurable_const
    have hmeas_full := measurable_inner (measurable_const (a := v_vec))
      (hmBar_meas.const_smul (1 / ((m : ℝ) * (cfg.K : ℝ))))
    have hmBar_pt : ∀ ξ (i : Fin m) (τ : ℕ),
        ‖hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀‖ ≤
          (1 + 2 * |cfg.β₁|) ^ τ * (√(d : ℝ) * G_g) * linfNorm ϑ₀ := fun ξ i τ ↦
      norm_ema_hadamard_le cfg.β₁ (√(d : ℝ) * G_g) (linfNorm ϑ₀)
        (roundDetEMA cfg st gradF_loc g_est ξ i)
        (fun k ↦ gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (k - 1)).x)
        ϑ₀ (roundDetEMA_zero _ _ _ _ _ _)
        (fun k ↦ by rw [roundDetEMA_succ, Nat.add_sub_cancel])
        (fun k ↦ norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg (h2.local_linf_le i _))
        le_rfl τ
    refine Integrable.of_bound hmeas_full.aestronglyMeasurable
      (‖v_vec‖ * (1 / ((m : ℝ) * (cfg.K : ℝ))) *
        ((m : ℝ) * (cfg.K : ℝ) * ((1 + 2 * |cfg.β₁|) ^ cfg.K * (√(d : ℝ) * G_g) * linfNorm ϑ₀)))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_assoc (‖v_vec‖)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i : Fin m, ‖∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀‖
        ≤ ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
            ‖hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, ∑ _τ ∈ Finset.Icc 1 cfg.K,
            ((1 + 2 * |cfg.β₁|) ^ cfg.K * (√(d : ℝ) * G_g) * linfNorm ϑ₀) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ hτ ↦ ?_
          have hτK : τ ≤ cfg.K := (Finset.mem_Icc.mp hτ).2
          have hpow := pow_le_pow_right₀
            (by linarith [abs_nonneg cfg.β₁] : 1 ≤ 1 + 2 * |cfg.β₁|) hτK
          exact (hmBar_pt ξ i τ).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow (by positivity)) (linfNorm_nonneg ϑ₀))
      _ = (m : ℝ) * (cfg.K : ℝ) *
            ((1 + 2 * |cfg.β₁|) ^ cfg.K * (√(d : ℝ) * G_g) * linfNorm ϑ₀) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
  have hsub_zero :
      (∫ ξ, (⟪v_vec, (1 / ((m : ℝ) * (cfg.K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
            hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ϑ₀⟫ -
        ⟪v_vec, (1 / ((m : ℝ) * (cfg.K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
            hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀⟫)
        ∂roundNoiseMeasure m cfg.K μ) = 0 := by
    simp_rw [hdiff_eq]
    have hint_term : ∀ τ ∈ Finset.Icc 1 cfg.K, ∀ i : Fin m, ∀ s ∈ Finset.Icc 1 τ,
        Integrable (fun ξ ↦
          ⟪((1 / ((m : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) •
              hadamard v_vec ϑ₀,
            roundLocalGrad cfg st gradF_loc g_est ξ i s -
              gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x⟫)
          (roundNoiseMeasure m cfg.K μ) := by
      intro τ hτ i s hs
      have hmeas_g := measurable_roundLocalGrad cfg gradF_loc g_est hGrad_meas h1.meas
        (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i s
      have hmeas_loc := measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
        (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i (s - 1)
      have hmeas_int := measurable_inner
        (measurable_const (a :=
          ((1 / ((m : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) • hadamard v_vec ϑ₀))
        (hmeas_g.sub ((hGrad_meas i).comp hmeas_loc.1))
      refine Integrable.of_bound hmeas_int.aestronglyMeasurable
        (‖((1 / ((m : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) •
            hadamard v_vec ϑ₀‖ * (2 * √(d : ℝ) * G_g))
        (Filter.Eventually.of_forall fun ξ' ↦ ?_)
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [roundLocalGrad_def]
      have h1_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
        (linfNorm_roundClientOracle_le cfg h2 ξ' i s
          (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x)
      have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
        (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ' i (s - 1)).x)
      calc
        ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ √(d : ℝ) * G_g + √(d : ℝ) * G_g := add_le_add h1_le h2_le
        _ = 2 * √(d : ℝ) * G_g := by ring
    rw [integral_finsetSum (Finset.Icc 1 cfg.K) fun τ hτ ↦
        integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum (Finset.Icc 1 τ) fun s hs ↦ hint_term τ hτ i s hs]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum (Finset.Icc 1 τ) fun s hs ↦ hint_term τ hτ i s hs]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum (Finset.Icc 1 τ) fun s hs ↦ hint_term τ hτ i s hs]
    exact Finset.sum_eq_zero fun s hs ↦ hterm_zero τ hτ i s hs
  rw [integral_sub hLHS_int hRHS_int] at hsub_zero
  linarith

/-- Martingale variance bound over `roundNoiseMeasure`: for `0 ≤ β₁ ≤ 1`,
`𝔼_ξ ‖∑_{i ∈ S_t} ∑_{s=1}^K (1 - β₁^{K - s + 1}) (g_{i,s} - ∇F_i(x_{i,s-1}))‖^2 ≤ |S_t| K σ_l^2`. -/
theorem integral_roundNoiseMeasure_martingale_variance_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (st : FedLADAGlobalState d) (S_t : Finset (Fin m))
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {σ_l G_g : ℝ}
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    ∫ ξ, ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
        (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
          (roundLocalGrad cfg st gradF_loc g_est ξ i s -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)‖ ^ 2
        ∂roundNoiseMeasure m cfg.K μ ≤
      (S_t.card : ℝ) * (cfg.K : ℝ) * σ_l ^ 2 := by
  have hν_prob : IsProbabilityMeasure (roundNoiseMeasure m cfg.K μ) :=
    isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  let idxSet : Finset (Fin m × ℕ) := S_t ×ˢ Finset.Icc 1 cfg.K
  let X : (Fin m × ℕ) → RoundNoise m cfg.K Ω → EuclideanSpace ℝ (Fin d) := fun p ξ ↦
    (1 - cfg.β₁ ^ (cfg.K - p.2 + 1)) •
      (roundLocalGrad cfg st gradF_loc g_est ξ p.1 p.2 -
        gradF_loc p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x)
  have hsum_eq : ∀ ξ,
      (∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
        (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
          (roundLocalGrad cfg st gradF_loc g_est ξ i s -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)) =
      ∑ p ∈ idxSet, X p ξ := fun ξ ↦
    (Finset.sum_product S_t (Finset.Icc 1 cfg.K) (fun p ↦ X p ξ)).symm
  simp_rw [hsum_eq]
  have hX_meas : ∀ p ∈ idxSet, Measurable (X p) := fun p _ ↦
    ((measurable_roundLocalGrad cfg gradF_loc g_est hGrad_meas h1.meas (fun _ ↦ st)
      measurable_const measurable_const measurable_const id measurable_id p.1 p.2).sub
      ((hGrad_meas p.1).comp (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
        (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id p.1
        (p.2 - 1)).1)).const_smul (1 - cfg.β₁ ^ (cfg.K - p.2 + 1))
  have hX_bound : ∀ p ∈ idxSet, ∀ ξ, ‖X p ξ‖ ≤ 2 * √(d : ℝ) * G_g := by
    intro p _ ξ
    dsimp only [X]
    rw [norm_smul, Real.norm_eq_abs]
    have hcoeff : |1 - cfg.β₁ ^ (cfg.K - p.2 + 1)| ≤ 1 := by
      have h0 : 0 ≤ cfg.β₁ ^ (cfg.K - p.2 + 1) := pow_nonneg hβ₁0 _
      have h1' : cfg.β₁ ^ (cfg.K - p.2 + 1) ≤ 1 := pow_le_one₀ hβ₁0 hβ₁1
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hdiff : ‖roundLocalGrad cfg st gradF_loc g_est ξ p.1 p.2 -
        gradF_loc p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x‖ ≤
        2 * √(d : ℝ) * G_g := by
      rw [roundLocalGrad_def]
      have h1_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
        (linfNorm_roundClientOracle_le cfg h2 ξ p.1 p.2
          (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x)
      have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
        (h2.local_linf_le p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x)
      calc
        ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ √(d : ℝ) * G_g + √(d : ℝ) * G_g := add_le_add h1_le h2_le
        _ = 2 * √(d : ℝ) * G_g := by ring
    calc
      |1 - cfg.β₁ ^ (cfg.K - p.2 + 1)| * ‖_‖ ≤ 1 * (2 * √(d : ℝ) * G_g) :=
        mul_le_mul hcoeff hdiff (norm_nonneg _) zero_le_one
      _ = 2 * √(d : ℝ) * G_g := one_mul _
  have hGg_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hint : ∀ p ∈ idxSet, ∀ q ∈ idxSet,
      Integrable (fun ξ ↦ ⟪X p ξ, X q ξ⟫) (roundNoiseMeasure m cfg.K μ) := by
    intro p hp q hq
    refine Integrable.of_bound
      ((measurable_inner (hX_meas p hp) (hX_meas q hq)).aestronglyMeasurable)
      ((2 * √(d : ℝ) * G_g) * (2 * √(d : ℝ) * G_g)) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hX_bound p hp ξ) (hX_bound q hq ξ) (norm_nonneg _) (by positivity))
  have horth_lt : ∀ p ∈ idxSet, ∀ q ∈ idxSet, (p.1 ≠ q.1 ∨ p.2 < q.2) →
      ∫ ξ, ⟪X p ξ, X q ξ⟫ ∂roundNoiseMeasure m cfg.K μ = 0 := by
    intro p hp q hq hord
    have hq_mem := (Finset.mem_product.mp hq).2
    have hq1 : 1 ≤ q.2 := (Finset.mem_Icc.mp hq_mem).1
    have hqK : q.2 ≤ cfg.K := (Finset.mem_Icc.mp hq_mem).2
    let r₀ : Fin cfg.K := ⟨q.2 - 1, by omega⟩
    let idx : Fin m × Fin cfg.K := (q.1, r₀)
    have hrewrite : ∀ ξ,
        ⟪X p ξ, X q ξ⟫ =
          ⟪(1 - cfg.β₁ ^ (cfg.K - q.2 + 1)) • X p ξ,
            g_est q.1 (roundLocalRollout cfg st gradF_loc g_est ξ q.1 (q.2 - 1)).x (ξ idx) -
              gradF_loc q.1 (roundLocalRollout cfg st gradF_loc g_est ξ q.1 (q.2 - 1)).x⟫ := by
      intro ξ
      dsimp only [X]
      rw [real_inner_smul_right, ← real_inner_smul_left]
      congr 2
      rw [roundLocalGrad_def]
      exact roundClientOracle_apply_of_mem cfg gradF_loc g_est ξ q.1 hq1 hqK _
    simp_rw [hrewrite]
    have hInt : Integrable (fun ξ ↦ ⟪(1 - cfg.β₁ ^ (cfg.K - q.2 + 1)) • X p ξ,
        g_est q.1 (roundLocalRollout cfg st gradF_loc g_est ξ q.1 (q.2 - 1)).x (ξ idx) -
          gradF_loc q.1 (roundLocalRollout cfg st gradF_loc g_est ξ q.1 (q.2 - 1)).x⟫)
        (roundNoiseMeasure m cfg.K μ) := by
      simpa only [← hrewrite] using hint p hp q hq
    refine integral_pi_update_inner_eq_zero (fun _ ↦ μ) idx _ _ (g_est q.1) (gradF_loc q.1)
      (fun ξ x ↦ ?_) (fun ξ x ↦ ?_) hInt (h1.integrable q.1) (h1.unbiased q.1)
    · have hp_ind : q.1 ≠ p.1 ∨ p.2 ≤ r₀.1 := by
        rcases hord with hne | hlt
        · exact Or.inl hne.symm
        · exact Or.inr (by dsimp only [r₀]; omega)
      have hgrad := roundLocalGrad_update_eq_of_le cfg st gradF_loc g_est ξ p.1 q.1 r₀ x hp_ind
      have hloc := roundLocalRollout_update_eq_of_le cfg st gradF_loc g_est ξ p.1 q.1 r₀ x
        (hp_ind.imp id fun h ↦ (Nat.sub_le p.2 1).trans h)
      dsimp only [X]
      rw [hgrad, hloc]
    · exact congrArg FedLADALocalState.x
        (roundLocalRollout_update_eq_of_le cfg st gradF_loc g_est ξ q.1 q.1 r₀ x
          (Or.inr (Nat.le_refl _)))
  have horth : ∀ p ∈ idxSet, ∀ q ∈ idxSet, p ≠ q →
      ∫ ξ, ⟪X p ξ, X q ξ⟫ ∂roundNoiseMeasure m cfg.K μ = 0 := by
    intro p hp q hq hpq
    by_cases hij : p.1 ≠ q.1
    · exact horth_lt p hp q hq (Or.inl hij)
    · have heq_i : p.1 = q.1 := not_ne_iff.mp hij
      have hne_s : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext heq_i h)
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · exact horth_lt p hp q hq (Or.inr hlt)
      · have hcomm := horth_lt q hq p hp (Or.inr hgt)
        simp_rw [real_inner_comm] at hcomm
        exact hcomm
  rw [integral_norm_sum_sq_eq_sum idxSet X hint horth]
  have hterm_le : ∀ p ∈ idxSet, ∫ ξ, ‖X p ξ‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ ≤ σ_l ^ 2 := by
    intro p hp
    have hp_mem := (Finset.mem_product.mp hp).2
    have hp1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp_mem).1
    have hpK : p.2 ≤ cfg.K := (Finset.mem_Icc.mp hp_mem).2
    let r₀ : Fin cfg.K := ⟨p.2 - 1, by omega⟩
    let idx : Fin m × Fin cfg.K := (p.1, r₀)
    have hcoeff_sq : (1 - cfg.β₁ ^ (cfg.K - p.2 + 1)) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ cfg.β₁ ^ (cfg.K - p.2 + 1) := pow_nonneg hβ₁0 _
      have h1' : cfg.β₁ ^ (cfg.K - p.2 + 1) ≤ 1 := pow_le_one₀ hβ₁0 hβ₁1
      nlinarith
    have hX_sq : ∀ ξ, ‖X p ξ‖ ^ 2 ≤
        ‖g_est p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x (ξ idx) -
          gradF_loc p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x‖ ^ 2 := by
      intro ξ
      dsimp only [X]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hrew : roundLocalGrad cfg st gradF_loc g_est ξ p.1 p.2 =
          g_est p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x (ξ idx) := by
        rw [roundLocalGrad_def]
        exact roundClientOracle_apply_of_mem cfg gradF_loc g_est ξ p.1 hp1 hpK _
      rw [hrew]
      nlinarith [sq_nonneg ‖g_est p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x
        (ξ idx) - gradF_loc p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x‖]
    have hmeas_g : Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
        ‖g_est p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x (ξ idx) -
          gradF_loc p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x‖ ^ 2) := by
      have hloc := measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
        (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id p.1
        (p.2 - 1)
      exact (((h1.meas p.1).comp (hloc.1.prodMk (measurable_pi_apply idx))).sub
        ((hGrad_meas p.1).comp hloc.1)).norm.pow_const 2
    have hInt_norm : Integrable (fun ξ : RoundNoise m cfg.K Ω ↦
        ‖g_est p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x (ξ idx) -
          gradF_loc p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x‖ ^ 2)
        (roundNoiseMeasure m cfg.K μ) := by
      refine Integrable.of_bound hmeas_g.aestronglyMeasurable ((2 * √(d : ℝ) * G_g) ^ 2)
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
        (h2.stoch_linf_le p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x
          (ξ idx))
      have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
        (h2.local_linf_le p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x)
      have hsub := norm_sub_le
        (g_est p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x (ξ idx))
        (gradF_loc p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x)
      exact pow_le_pow_left₀ (norm_nonneg _) (hsub.trans (by linarith)) 2
    have hX_int : Integrable (fun ξ ↦ ‖X p ξ‖ ^ 2) (roundNoiseMeasure m cfg.K μ) := by
      simpa only [← real_inner_self_eq_norm_sq] using hint p hp p hp
    have hmono : ∫ ξ, ‖X p ξ‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ ≤
        ∫ ξ, ‖g_est p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x (ξ idx) -
          gradF_loc p.1 (roundLocalRollout cfg st gradF_loc g_est ξ p.1 (p.2 - 1)).x‖ ^ 2
          ∂roundNoiseMeasure m cfg.K μ :=
      integral_mono hX_int hInt_norm hX_sq
    refine hmono.trans ?_
    exact integral_pi_update_norm_sq_le (fun _ ↦ μ) idx _ (g_est p.1) (gradF_loc p.1)
      (fun ξ x ↦ congrArg FedLADALocalState.x
        (roundLocalRollout_update_eq_of_le cfg st gradF_loc g_est ξ p.1 p.1 r₀ x
          (Or.inr (Nat.le_refl _))))
      hInt_norm (h1.variance_le p.1)
  calc
    ∑ p ∈ idxSet, ∫ ξ, ‖X p ξ‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ
      ≤ ∑ _p ∈ idxSet, σ_l ^ 2 := Finset.sum_le_sum hterm_le
    _ = (S_t.card : ℝ) * (cfg.K : ℝ) * σ_l ^ 2 := by
        simp only [idxSet, Finset.sum_const, Finset.card_product, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul]

/-- Conditional variance bound for a single local step `s < cfg.K` on `roundNoiseMeasure`:
`∫ ξ, ‖roundLocalGrad ... (s + 1) - gradF_loc i (roundLocalRollout ... s).x‖^2 ∂ν ≤ σ_l^2`. -/
theorem integral_roundNoiseMeasure_s_k_step_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {σ_l G_g : ℝ}
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (i : Fin m) {s : ℕ} (hs : s < cfg.K) :
    ∫ ξ, ‖roundLocalGrad cfg st gradF_loc g_est ξ i (s + 1) -
        gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i s).x‖ ^ 2
        ∂roundNoiseMeasure m cfg.K μ ≤
      σ_l ^ 2 := by
  have hν_prob : IsProbabilityMeasure (roundNoiseMeasure m cfg.K μ) :=
    isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  let r₀ : Fin cfg.K := ⟨s, hs⟩
  let idx : Fin m × Fin cfg.K := (i, r₀)
  have hrew : ∀ ξ,
      roundLocalGrad cfg st gradF_loc g_est ξ i (s + 1) =
        g_est i (roundLocalRollout cfg st gradF_loc g_est ξ i s).x (ξ idx) := fun ξ ↦ by
    rw [roundLocalGrad_def]
    exact roundClientOracle_apply_of_mem cfg gradF_loc g_est ξ i (Nat.succ_pos s) hs _
  simp_rw [hrew]
  have hloc := measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
    (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i s
  have hmeas : Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
      ‖g_est i (roundLocalRollout cfg st gradF_loc g_est ξ i s).x (ξ idx) -
        gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i s).x‖ ^ 2) :=
    (((h1.meas i).comp (hloc.1.prodMk (measurable_pi_apply idx))).sub
      ((hGrad_meas i).comp hloc.1)).norm.pow_const 2
  have hInt : Integrable (fun ξ : RoundNoise m cfg.K Ω ↦
      ‖g_est i (roundLocalRollout cfg st gradF_loc g_est ξ i s).x (ξ idx) -
        gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i s).x‖ ^ 2)
      (roundNoiseMeasure m cfg.K μ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 * √(d : ℝ) * G_g) ^ 2)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
      (h2.stoch_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ i s).x (ξ idx))
    have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
      (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ i s).x)
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  exact integral_pi_update_norm_sq_le (fun _ ↦ μ) idx _ (g_est i) (gradF_loc i)
    (fun ξ x ↦ congrArg FedLADALocalState.x
      (roundLocalRollout_update_eq_of_le cfg st gradF_loc g_est ξ i i r₀ x
        (Or.inr (Nat.le_refl _))))
    hInt (h1.variance_le i)

/-- Repaired single-round expected squared direction norm bound on `roundNoiseMeasure`
(`constGc_repaired`, fixing the `β₁^2`, `d`, and factor-`2` bugs in `src/appendix.tex:518-522`). -/
theorem integral_roundNoiseMeasure_roundAdaptiveDirection_sq_le {d m S : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (cfg : FedLADAParams) (hK : 0 < cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    {G_g G_ϑ σ_l σ_g σ_u : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    {S_t : Finset (Fin m)} (hS : S_t.Nonempty) (hScard : S_t.card = S)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) :
    ∫ ξ, ‖roundAdaptiveDirection cfg S_t st
        (roundLocalGrad cfg st gradF_loc g_est ξ)‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ ≤
      constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u := by
  have hν_prob : IsProbabilityMeasure (roundNoiseMeasure m cfg.K μ) :=
    isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  have hK_pos : (0 : ℝ) < cfg.K := Nat.cast_pos.mpr hK
  have hS_pos : 0 < S := hScard ▸ hS.card_pos
  have hS_real : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
  have hpt : ∀ ξ : RoundNoise m cfg.K Ω,
      ‖roundAdaptiveDirection cfg S_t st (roundLocalGrad cfg st gradF_loc g_est ξ)‖ ^ 2 ≤
        2 * (d : ℝ) * G_g ^ 4 / cfg.ε_v ^ 4 +
          4 * G_ϑ ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) ^ 2 *
            ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
              (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
                (roundLocalGrad cfg st gradF_loc g_est ξ i s -
                  gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)‖ ^ 2 +
          8 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) := by
    intro ξ
    have hnorm := norm_roundAdaptiveDirection_sq_le cfg hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hGϑ
      hS st hv_low hv_high (roundLocalGrad cfg st gradF_loc g_est ξ)
      (fun i _ s _ ↦ linfNorm_roundClientOracle_le cfg h2 _ i s _)
      (roundDetEMA cfg st gradF_loc g_est ξ)
      (fun i k ↦ gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (k - 1)).x)
      (fun i ↦ rfl)
      (fun i n ↦ by rw [roundDetEMA_succ, Nat.add_sub_cancel])
      (fun i _ k ↦ norm_gradF_loc_sq_le_two_mul hHet (hGlob _) i)
    simpa [hScard] using hnorm
  have hdir_meas : Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
      roundAdaptiveDirection cfg S_t st (roundLocalGrad cfg st gradF_loc g_est ξ)) := by
    have hrew : (fun ξ ↦ roundAdaptiveDirection cfg S_t st
        (roundLocalGrad cfg st gradF_loc g_est ξ)) =
        fun ξ ↦ (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) •
          ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
            hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m
              (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vartheta := by
      ext ξ j
      simp [roundAdaptiveDirection_def, roundLocalRollout_eq_fedLADALocalRollout]
    rw [hrew]
    refine (Finset.measurable_sum S_t fun i _ ↦ Finset.measurable_sum (Finset.Icc 1 cfg.K)
      fun τ _ ↦ ?_).const_smul (1 / ((S_t.card : ℝ) * (cfg.K : ℝ)))
    have hm := measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i τ
    simp_rw [FedLADALocalState.vartheta_def]
    exact measurable_hadamard hm.2.1 (measurable_invSqrt hm.2.2.2)
  have hdir_int : Integrable (fun ξ : RoundNoise m cfg.K Ω ↦
      ‖roundAdaptiveDirection cfg S_t st (roundLocalGrad cfg st gradF_loc g_est ξ)‖ ^ 2)
      (roundNoiseMeasure m cfg.K μ) := by
    refine Integrable.of_bound (hdir_meas.norm.pow_const 2).aestronglyMeasurable
      ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), roundAdaptiveDirection_def]
    have hcard_Icc : (Finset.Icc 1 cfg.K).card = cfg.K := by simp
    have hnorm := norm_sum_sq_le_card_mul_sum (S_t ×ˢ Finset.Icc 1 cfg.K)
      (fun p ↦ hadamard (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).m
        (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).vartheta)
    have hterm : ∀ p ∈ S_t ×ˢ Finset.Icc 1 cfg.K,
        ‖hadamard (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).m
          (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).vartheta‖ ^ 2 ≤
          (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by
      intro p _
      have hm_linf : linfNorm (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).m ≤ G_g := by
        rw [roundLocalRollout_eq_fedLADALocalRollout]
        exact (linfNorm_fedLADALocalRollout_m_le cfg hβ₁0 hβ₁1 _ _ _ _
          (hε.le.trans hεG) p.2 fun s _ ↦ linfNorm_roundClientOracle_le cfg h2 _ p.1 s _).2
      have hlow : ∀ j : Fin d, cfg.ε_v ^ 2 ≤
          (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).vHat j := fun j ↦ by
        rw [roundLocalRollout_eq_fedLADALocalRollout]
        exact fedLADALocalRollout_vHat_ge_of_init cfg _ _ _ _ (cfg.ε_v ^ 2) (hv_low j) p.2
      have hhigh : ∀ j : Fin d,
          (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).vHat j ≤ G_g ^ 2 := fun j ↦ by
        rw [roundLocalRollout_eq_fedLADALocalRollout]
        exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 _ _ _ _ (hv_high j) p.2
          fun s _ ↦ (sq_apply_le_linfNorm_sq _ j).trans (pow_le_pow_left₀ (linfNorm_nonneg _)
            (linfNorm_roundClientOracle_le cfg h2 _ p.1 s _) 2)).2
      have hϑ_linf : linfNorm
          (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).vartheta ≤ G_ϑ :=
        (fedLADALocalRollout_vartheta_bounds hε hεG hlow hhigh).2.trans hGϑ
      have hm2 := (norm_sq_le_dim_mul_linfNorm_sq _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfNorm_nonneg _) hm_linf 2)
          (Nat.cast_nonneg d))
      calc
        ‖hadamard _ _‖ ^ 2 ≤ ‖_‖ ^ 2 * linfNorm _ ^ 2 := norm_hadamard_sq_le _ _
        _ ≤ ((d : ℝ) * G_g ^ 2) * G_ϑ ^ 2 :=
            mul_le_mul hm2 (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ_linf 2)
              (sq_nonneg _) (by positivity)
        _ = (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by ring
    have hprod_sum :
        (∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (fedLADALocalRollout cfg st.x st.v st.g_a
              (roundLocalGrad cfg st gradF_loc g_est ξ i) τ).m
            (fedLADALocalRollout cfg st.x st.v st.g_a
              (roundLocalGrad cfg st gradF_loc g_est ξ i) τ).vartheta) =
        ∑ p ∈ S_t ×ˢ Finset.Icc 1 cfg.K,
          hadamard (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).m
            (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).vartheta := by
      simp_rw [← roundLocalRollout_eq_fedLADALocalRollout]
      exact (Finset.sum_product' S_t (Finset.Icc 1 cfg.K)
        (fun i τ ↦ hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m
          (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vartheta)).symm
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hprod_sum]
    have hcard_prod : ((S_t ×ˢ Finset.Icc 1 cfg.K).card : ℝ) =
        (S_t.card : ℝ) * (cfg.K : ℝ) := by
      rw [Finset.card_product, hcard_Icc, Nat.cast_mul]
    have hpos_prod : 0 < (S_t.card : ℝ) * (cfg.K : ℝ) := by
      have : (0 : ℝ) < S_t.card := Nat.cast_pos.mpr hS.card_pos
      positivity
    have hsum_le :
        (∑ p ∈ S_t ×ˢ Finset.Icc 1 cfg.K,
          ‖hadamard (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).m
            (roundLocalRollout cfg st gradF_loc g_est ξ p.1 p.2).vartheta‖ ^ 2) ≤
          (S_t.card : ℝ) * (cfg.K : ℝ) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) := by
      calc
        ∑ p ∈ S_t ×ˢ Finset.Icc 1 cfg.K, ‖_‖ ^ 2
          ≤ ∑ _p ∈ S_t ×ˢ Finset.Icc 1 cfg.K, ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) :=
            Finset.sum_le_sum hterm
        _ = (S_t.card : ℝ) * (cfg.K : ℝ) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_prod]
    rw [hcard_prod] at hnorm
    calc
      (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) ^ 2 * ‖∑ p ∈ S_t ×ˢ Finset.Icc 1 cfg.K, _‖ ^ 2
        ≤ (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) ^ 2 *
            ((S_t.card : ℝ) * (cfg.K : ℝ) *
              ((S_t.card : ℝ) * (cfg.K : ℝ) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (hnorm.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))) (sq_nonneg _)
      _ = (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by field_simp [hpos_prod.ne']
  let f_mart : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
    ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
      (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
        (roundLocalGrad cfg st gradF_loc g_est ξ i s -
          gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)‖ ^ 2
  have hmart_meas : Measurable f_mart := by
    refine (Finset.measurable_sum S_t fun i _ ↦ Finset.measurable_sum (Finset.Icc 1 cfg.K)
      fun s _ ↦ ?_).norm.pow_const 2
    have h1m := measurable_roundLocalGrad cfg gradF_loc g_est hGrad_meas h1.meas (fun _ ↦ st)
      measurable_const measurable_const measurable_const id measurable_id i s
    have h2m := (hGrad_meas i).comp (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas
      h1.meas (fun _ ↦ st) measurable_const measurable_const measurable_const
      id measurable_id i (s - 1)).1
    have hfun : (fun ξ : RoundNoise m cfg.K Ω ↦
        (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
          (roundLocalGrad cfg st gradF_loc g_est ξ i s -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)) =
        (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
          ((fun ξ ↦ roundLocalGrad cfg st gradF_loc g_est ξ i s) -
            (fun ξ ↦ gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)) :=
      rfl
    rw [hfun]
    exact (h1m.sub h2m).const_smul (1 - cfg.β₁ ^ (cfg.K - s + 1))
  have hmart_int : Integrable f_mart (roundNoiseMeasure m cfg.K μ) := by
    refine Integrable.of_bound hmart_meas.aestronglyMeasurable
      (((S_t.card : ℝ) * (cfg.K : ℝ) * (2 * √(d : ℝ) * G_g)) ^ 2)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbound_pt : ∀ i ∈ S_t, ∀ s ∈ Finset.Icc 1 cfg.K,
        ‖(1 - cfg.β₁ ^ (cfg.K - s + 1)) •
          (roundLocalGrad cfg st gradF_loc g_est ξ i s -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)‖ ≤
          2 * √(d : ℝ) * G_g := by
      intro i _ s _
      rw [norm_smul, Real.norm_eq_abs, roundLocalGrad_def]
      have h0 : 0 ≤ cfg.β₁ ^ (cfg.K - s + 1) := pow_nonneg hβ₁0 _
      have h1' : cfg.β₁ ^ (cfg.K - s + 1) ≤ 1 := pow_le_one₀ hβ₁0 hβ₁1
      have hcoeff : |1 - cfg.β₁ ^ (cfg.K - s + 1)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have h1_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
        (linfNorm_roundClientOracle_le cfg h2 ξ i s
          (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)
      have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le h2.G_g_nonneg
        (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)
      calc
        |1 - cfg.β₁ ^ (cfg.K - s + 1)| * ‖_‖ ≤ 1 * (2 * √(d : ℝ) * G_g) :=
          mul_le_mul hcoeff ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) zero_le_one
        _ = 2 * √(d : ℝ) * G_g := one_mul _
    have hnorm_sum :
        ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
          (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
            (roundLocalGrad cfg st gradF_loc g_est ξ i s -
              gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)‖ ≤
          (S_t.card : ℝ) * (cfg.K : ℝ) * (2 * √(d : ℝ) * G_g) := by
      calc
        ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K, _‖
          ≤ ∑ i ∈ S_t, ‖∑ s ∈ Finset.Icc 1 cfg.K, _‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K, ‖_‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ ≤ ∑ _i ∈ S_t, ∑ _s ∈ Finset.Icc 1 cfg.K, (2 * √(d : ℝ) * G_g) :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun s hs ↦ hbound_pt i hi s hs
        _ = (S_t.card : ℝ) * (cfg.K : ℝ) * (2 * √(d : ℝ) * G_g) := by
            simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
  let c₁ : ℝ := 2 * (d : ℝ) * G_g ^ 4 / cfg.ε_v ^ 4
  let c₂ : ℝ := 4 * G_ϑ ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) ^ 2
  let c₃ : ℝ := 8 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2)
  have hc₁_int : Integrable (fun _ : RoundNoise m cfg.K Ω ↦ c₁) (roundNoiseMeasure m cfg.K μ) :=
    integrable_const c₁
  have hc₂_int : Integrable (fun ξ : RoundNoise m cfg.K Ω ↦ c₂ * f_mart ξ)
      (roundNoiseMeasure m cfg.K μ) :=
    hmart_int.const_mul c₂
  have hc₁₂_int : Integrable (fun ξ : RoundNoise m cfg.K Ω ↦ c₁ + c₂ * f_mart ξ)
      (roundNoiseMeasure m cfg.K μ) :=
    hc₁_int.add hc₂_int
  have hc₃_int : Integrable (fun _ : RoundNoise m cfg.K Ω ↦ c₃) (roundNoiseMeasure m cfg.K μ) :=
    integrable_const c₃
  have hrhs_int : Integrable (fun ξ ↦ (c₁ + c₂ * f_mart ξ) + c₃)
      (roundNoiseMeasure m cfg.K μ) :=
    hc₁₂_int.add hc₃_int
  have hmono :
      ∫ ξ, ‖roundAdaptiveDirection cfg S_t st
          (roundLocalGrad cfg st gradF_loc g_est ξ)‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ ≤
        ∫ ξ, ((c₁ + c₂ * f_mart ξ) + c₃) ∂roundNoiseMeasure m cfg.K μ :=
    integral_mono hdir_int hrhs_int hpt
  have hint_eq :
      ∫ ξ, ((c₁ + c₂ * f_mart ξ) + c₃) ∂roundNoiseMeasure m cfg.K μ =
        c₁ + c₂ * (∫ ξ, f_mart ξ ∂roundNoiseMeasure m cfg.K μ) + c₃ := by
    rw [integral_add hc₁₂_int hc₃_int, integral_add hc₁_int hc₂_int,
      integral_const_mul, integral_const, integral_const, probReal_univ, one_smul]
    simp [smul_eq_mul]
  rw [hint_eq] at hmono
  have hmart_le := integral_roundNoiseMeasure_martingale_variance_le μ cfg hβ₁0 hβ₁1 st S_t
    hGrad_meas h1 h2
  rw [hScard] at hmart_le
  have hcoeff_nonneg : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  calc
    ∫ ξ, ‖roundAdaptiveDirection cfg S_t st
        (roundLocalGrad cfg st gradF_loc g_est ξ)‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ
      ≤ c₁ + c₂ * ((S : ℝ) * (cfg.K : ℝ) * σ_l ^ 2) + c₃ := by
        linarith [mul_le_mul_of_nonneg_left hmart_le hcoeff_nonneg]
    _ = constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u := by
        dsimp only [c₁, c₂, c₃]
        rw [constGc_repaired_def]
        field_simp [hS_real.ne', hK_pos.ne']

end RoundExpectations

end

end Papers.arxiv_2308_00522
