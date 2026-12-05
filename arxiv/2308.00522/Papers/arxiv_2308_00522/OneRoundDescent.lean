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

public import Papers.arxiv_2308_00522.RoundMomentBounds

import Mathlib.Tactic.Positivity

/-!
# One-Round Expected Smooth Descent Over `roundMeasure` for FedLADA

Single-round expected descent over `roundMeasure m S cfg.K μ = (uniformSubsetMeasure m S).prod
(roundNoiseMeasure m cfg.K μ)` for `arXiv:2308.00522v1`, assembling the noise and EMA moment
bounds from `RoundMomentBounds.lean` with `R₁`, `Δ^t`, and `R₃`:

- `round_expected_descent_partial_le` (`1 ≤ S ≤ m`),
- `round_expected_descent_le` (`S = m`).

## Main declarations

- `Papers.arxiv_2308_00522.round_expected_descent_partial_le`
- `Papers.arxiv_2308_00522.round_expected_descent_le`

## Source correspondence

- `src/appendix.tex:218-308, 535-595`: One-round conditional expectation of `F(z^{t+1}) - F(z^t)`
  combining `R₁`, `R₂`, `R₂.a`, `R₂.b`, and `R₃`.
-/

@[expose] public section

namespace Papers.arxiv_2308_00522

open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

section Helpers

private lemma sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma measurable_inner {α : Type*} {d : ℕ} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ ⟪f a, g a⟫) :=
  (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp (hf.prodMk hg)

private lemma integrable_roundStep_obj_diff {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hSm : S ≤ m) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1) (hα0 : 0 < cfg.α)
    {G_g G_ϑ L : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    let step := fun p : RoundSample m cfg.K Ω ↦
      fedLADARoundStep cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)
    Integrable (fun p : RoundSample m cfg.K Ω ↦
      globalObj F_loc ((step p).z cfg) - globalObj F_loc (st.z cfg))
      (roundMeasure m S cfg.K μ) := by
  intro step
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hL : 0 ≤ L := hSmooth.L_nonneg
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hMeas_F := measurable_of_assumptionSmoothness hSmooth
  have hstep_meas := measurable_roundStep cfg gradF_loc g_est hMeas_F.1 hGest_meas
    (fun p : RoundSample m cfg.K Ω ↦ p.1) measurable_fst (fun _ ↦ st)
    measurable_const measurable_const measurable_const (fun p : RoundSample m cfg.K Ω ↦ p.2)
    measurable_snd
  have hz_meas : Measurable (fun p : RoundSample m cfg.K Ω ↦ (step p).z cfg) := by
    have hfun : (fun p : RoundSample m cfg.K Ω ↦ (step p).z cfg) =
        fun p ↦ (1 / cfg.α) • (step p).x - ((1 - cfg.α) / cfg.α) • (step p).xPrev :=
      funext fun p ↦ FedLADAGlobalState.z_def _ _
    rw [hfun]
    exact (hstep_meas.1.const_smul (1 / cfg.α)).sub
      (hstep_meas.2.2.2.const_smul ((1 - cfg.α) / cfg.α))
  have hloc_x_step : ∀ (ξ : RoundNoise m cfg.K Ω) (i : Fin m),
      ‖st.x - (roundLocalRollout cfg st gradF_loc g_est ξ i cfg.K).x‖ ≤
        (cfg.K : ℝ) * |cfg.η_l| *
          (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖) := fun ξ i ↦ by
    rw [norm_sub_rev]
    exact norm_roundLocalRollout_sub_x_le cfg hβ₁0 hβ₁1 st gradF_loc g_est hε hεG hGϑ
      hv_low hv_high hβ₂0 hβ₂1 h2 ξ i cfg.K
  let B_z : ℝ := |1 / cfg.α| * (|cfg.η_g| * ((cfg.K : ℝ) * |cfg.η_l| *
    (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖))) + ‖st.x - st.z cfg‖
  have hz_bound : ∀ p : RoundSample m cfg.K Ω, ‖(step p).z cfg - st.z cfg‖ ≤ B_z := by
    intro p
    have hx_bd : ‖(step p).x - st.x‖ ≤ |cfg.η_g| * ((cfg.K : ℝ) * |cfg.η_l| *
        (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖)) := by
      have hdiff_x : (step p).x - st.x = (-cfg.η_g) • serverAverage p.1 fun i ↦
          st.x - (roundLocalRollout cfg st gradF_loc g_est p.2 i cfg.K).x := by
        dsimp only [step]
        rw [fedLADARoundStep_x]
        simp_rw [roundLocalRollout_eq_fedLADALocalRollout]
        rw [neg_smul]
        abel
      rw [hdiff_x, norm_smul, Real.norm_eq_abs, abs_neg]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hS_ne : p.1.Nonempty
      · have hS_pos' : (0 : ℝ) < p.1.card := Nat.cast_pos.mpr hS_ne.card_pos
        rw [serverAverage_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          1 / (p.1.card : ℝ) * ‖∑ i ∈ p.1,
              (st.x - (roundLocalRollout cfg st gradF_loc g_est p.2 i cfg.K).x)‖
            ≤ 1 / (p.1.card : ℝ) * ∑ i ∈ p.1,
                ‖st.x - (roundLocalRollout cfg st gradF_loc g_est p.2 i cfg.K).x‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ 1 / (p.1.card : ℝ) * ∑ _i ∈ p.1,
                ((cfg.K : ℝ) * |cfg.η_l| *
                  (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hloc_x_step p.2 i)
                (by positivity)
          _ = _ := by simp [inv_mul_cancel_left₀ hS_pos'.ne']
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, serverAverage_def]
        simp only [Finset.card_empty, Nat.cast_zero, div_zero, zero_smul, norm_zero]
        positivity
    have hzx : (step p).z cfg - st.x = (1 / cfg.α) • ((step p).x - st.x) := by
      rw [FedLADAGlobalState.z_def]
      have hxP : (step p).xPrev = st.x := by dsimp only [step]; rw [fedLADARoundStep_xPrev]
      rw [hxP]
      ext j
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hα0.ne']
      ring
    calc
      ‖(step p).z cfg - st.z cfg‖
        = ‖((step p).z cfg - st.x) + (st.x - st.z cfg)‖ := by congr 1; abel
      _ ≤ ‖(step p).z cfg - st.x‖ + ‖st.x - st.z cfg‖ := norm_add_le _ _
      _ = |1 / cfg.α| * ‖(step p).x - st.x‖ + ‖st.x - st.z cfg‖ := by
          rw [hzx, norm_smul, Real.norm_eq_abs]
      _ ≤ B_z := add_le_add (mul_le_mul_of_nonneg_left hx_bd (abs_nonneg _)) le_rfl
  refine Integrable.of_bound
    ((hMeas_F.2.1.comp hz_meas).sub measurable_const).aestronglyMeasurable
    (√(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2) (Filter.Eventually.of_forall fun p ↦ ?_)
  have h1_ub := hSmooth.global_descent_le hm (st.z cfg) ((step p).z cfg)
  have h2_ub := hSmooth.global_descent_le hm ((step p).z cfg) (st.z cfg)
  have hg1 : ‖globalGrad gradF_loc (st.z cfg)‖ ≤ √(d : ℝ) * G_g :=
    norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn (h2.globalGrad_bounds hm (st.z cfg)).1
  have hg2 : ‖globalGrad gradF_loc ((step p).z cfg)‖ ≤ √(d : ℝ) * G_g :=
    norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn (h2.globalGrad_bounds hm ((step p).z cfg)).1
  have hB_nn : 0 ≤ B_z := by dsimp only [B_z]; positivity
  have hdz := hz_bound p
  have hupper : globalObj F_loc ((step p).z cfg) - globalObj F_loc (st.z cfg) ≤
      √(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2 := by
    have hin := (norm_inner_le_norm (𝕜 := ℝ) (globalGrad gradF_loc (st.z cfg))
      ((step p).z cfg - st.z cfg)).trans (mul_le_mul hg1 hdz (norm_nonneg _) (by positivity))
    have hsq : (L / 2) * ‖(step p).z cfg - st.z cfg‖ ^ 2 ≤ (L / 2) * B_z ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdz 2) (by positivity)
    linarith [(le_abs_self _).trans hin]
  have hlower : -(√(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2) ≤
      globalObj F_loc ((step p).z cfg) - globalObj F_loc (st.z cfg) := by
    have hrev : ‖st.z cfg - (step p).z cfg‖ ≤ B_z := by rwa [norm_sub_rev]
    have hin := (norm_inner_le_norm (𝕜 := ℝ) (globalGrad gradF_loc ((step p).z cfg))
      (st.z cfg - (step p).z cfg)).trans (mul_le_mul hg2 hrev (norm_nonneg _) (by positivity))
    have hsq : (L / 2) * ‖st.z cfg - (step p).z cfg‖ ^ 2 ≤ (L / 2) * B_z ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrev 2) (by positivity)
    linarith [(le_abs_self _).trans hin]
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hlower, hupper⟩

private lemma integrable_roundStep_v_diff {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hSm : S ≤ m) (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1) {G_g : ℝ} (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    let step := fun p : RoundSample m cfg.K Ω ↦
      fedLADARoundStep cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)
    Integrable (fun p : RoundSample m cfg.K Ω ↦ ∑ j : Fin d, ((step p).v j - st.v j))
      (roundMeasure m S cfg.K μ) := by
  intro step
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hstep_meas := measurable_roundStep cfg gradF_loc g_est hGrad_meas hGest_meas
    (fun p : RoundSample m cfg.K Ω ↦ p.1) measurable_fst (fun _ ↦ st)
    measurable_const measurable_const measurable_const (fun p : RoundSample m cfg.K Ω ↦ p.2)
    measurable_snd
  have hmeas : Measurable (fun p : RoundSample m cfg.K Ω ↦
      ∑ j : Fin d, ((step p).v j - st.v j)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp
        hstep_meas.2.1)).sub measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((d : ℝ) * (G_g ^ 2 + ‖st.v‖)) (Filter.Eventually.of_forall fun p ↦ ?_)
  have hv_bd : ∀ j : Fin d, |(step p).v j - st.v j| ≤ G_g ^ 2 + ‖st.v‖ := fun j ↦ by
    have hv_eq : (step p).v = serverAverage p.1 fun i ↦
        (fedLADALocalRollout cfg st.x st.v st.g_a
          (roundLocalGrad cfg st gradF_loc g_est p.2 i) cfg.K).vHat := by
      dsimp only [step]; rw [fedLADARoundStep_v]
    have h1_le : |(step p).v j| ≤ G_g ^ 2 := by
      by_cases hS_ne : p.1.Nonempty
      · have hv0 : 0 ≤ (step p).v j := by
          rw [hv_eq, serverAverage_def, PiLp.smul_apply, smul_eq_mul, sum_apply]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
            (sq_nonneg cfg.ε_v).trans (fedLADALocalRollout_vHat_ge_of_init cfg _ _ _ _
              (cfg.ε_v ^ 2) (hv_low j) cfg.K))
        have hvu : (step p).v j ≤ G_g ^ 2 := by
          rw [hv_eq, serverAverage_def, PiLp.smul_apply, smul_eq_mul, sum_apply]
          have hS_pos' : (0 : ℝ) < p.1.card := Nat.cast_pos.mpr hS_ne.card_pos
          calc
            1 / (p.1.card : ℝ) * ∑ i ∈ p.1,
                (fedLADALocalRollout cfg st.x st.v st.g_a
                  (roundLocalGrad cfg st gradF_loc g_est p.2 i) cfg.K).vHat j
              ≤ 1 / (p.1.card : ℝ) * ∑ _i ∈ p.1, G_g ^ 2 := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                  (by positivity)
                exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 st.x st.v st.g_a _
                  (hv_high j) cfg.K fun s _ ↦ (sq_apply_le_linfNorm_sq _ j).trans
                    (pow_le_pow_left₀ (linfNorm_nonneg _)
                      (linfNorm_roundClientOracle_le cfg h2 p.2 i s _) 2)).2
            _ = G_g ^ 2 := by simp [inv_mul_cancel_left₀ hS_pos'.ne']
        rw [abs_of_nonneg hv0]; exact hvu
      · rw [hv_eq, Finset.not_nonempty_iff_eq_empty.mp hS_ne, serverAverage_def]
        simp only [Finset.card_empty, Nat.cast_zero, div_zero, zero_smul, PiLp.zero_apply,
          abs_zero]
        exact sq_nonneg G_g
    have h2_le : |st.v j| ≤ ‖st.v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le st.v j
    exact (abs_sub _ _).trans (add_le_add h1_le h2_le)
  rw [Real.norm_eq_abs]
  calc
    |∑ j : Fin d, ((step p).v j - st.v j)|
      ≤ ∑ j : Fin d, |(step p).v j - st.v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, (G_g ^ 2 + ‖st.v‖) := Finset.sum_le_sum fun j _ ↦ hv_bd j
    _ = (d : ℝ) * (G_g ^ 2 + ‖st.v‖) := by simp; ring

private lemma integrable_round_dir_terms {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hSm : S ≤ m) (hK : 0 < cfg.K) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (η_eff : ℝ) (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    let rm := roundMeasure m S cfg.K μ
    let d_noise := roundNoiseVec cfg st gradF_loc g_est
    let d_mBar := roundDetEMAVec cfg st gradF_loc g_est
    Integrable (fun p : RoundSample m cfg.K Ω ↦
        ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_noise p)⟫) rm ∧
      Integrable (fun p : RoundSample m cfg.K Ω ↦
        ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_mBar p)⟫) rm ∧
      Integrable (fun p : RoundSample m cfg.K Ω ↦ ‖d_noise p‖ ^ 2) rm ∧
      Integrable (fun p : RoundSample m cfg.K Ω ↦ ‖d_mBar p‖ ^ 2) rm := by
  intro rm d_noise d_mBar
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have h1m := measurable_roundNoiseVec cfg st gradF_loc g_est hGrad_meas hGest_meas
  have h2m := measurable_roundDetEMAVec cfg st gradF_loc g_est hGrad_meas hGest_meas
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Integrable.of_bound
      (measurable_inner measurable_const (h1m.const_smul η_eff).neg).aestronglyMeasurable
      (‖globalGrad gradF_loc (st.z cfg)‖ * (|η_eff| * (2 * (√(d : ℝ) * G_g * G_ϑ))))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_roundNoiseVec_le cfg hK hβ₁0 hβ₁1 hε hεG hGϑ st hv_low hv_high gradF_loc g_est h2 p)
      (abs_nonneg _)
  · refine Integrable.of_bound
      (measurable_inner measurable_const (h2m.const_smul η_eff).neg).aestronglyMeasurable
      (‖globalGrad gradF_loc (st.z cfg)‖ * (|η_eff| * (√(d : ℝ) * G_g * G_ϑ)))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_roundDetEMAVec_le cfg hK hβ₁0 hβ₁1 hε hεG hGϑ st hv_low hv_high
        gradF_loc g_est h2 p)
      (abs_nonneg _)
  · refine Integrable.of_bound (h1m.norm.pow_const 2).aestronglyMeasurable
      ((2 * (√(d : ℝ) * G_g * G_ϑ)) ^ 2) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_roundNoiseVec_le cfg hK hβ₁0 hβ₁1 hε hεG hGϑ st hv_low hv_high gradF_loc g_est h2 p)
      2
  · refine Integrable.of_bound (h2m.norm.pow_const 2).aestronglyMeasurable
      ((√(d : ℝ) * G_g * G_ϑ) ^ 2) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_roundDetEMAVec_le cfg hK hβ₁0 hβ₁1 hε hεG hGϑ st hv_low hv_high
        gradF_loc g_est h2 p)
      2

private lemma ptwise_round_descent_le {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (hm : 0 < m) (hK : 0 < cfg.K) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hα0 : 0 < cfg.α) (hη_eff_nn : 0 ≤ cfg.effLR * cfg.η_l)
    {G_g L : ℝ} (hε : 0 < cfg.ε_v)
    (st : FedLADAGlobalState d)
    (hprev : st.x - st.xPrev = -(cfg.effLR * cfg.η_l) • st.g_a)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (p : RoundSample m cfg.K Ω) (hp_ne : p.1.Nonempty) :
    let step := fedLADARoundStep cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)
    let η_eff := cfg.effLR * cfg.η_l
    let d_noise := roundNoiseVec cfg st gradF_loc g_est p
    let d_mBar := roundDetEMAVec cfg st gradF_loc g_est p
    let c_v := η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
      η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))
    globalObj F_loc (step.z cfg) - globalObj F_loc (st.z cfg) ≤
      ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_noise)⟫ +
        ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_mBar)⟫ +
        (2 * L * η_eff ^ 2) * ‖d_noise‖ ^ 2 +
        (2 * L * η_eff ^ 2) * ‖d_mBar‖ ^ 2 +
        c_v * ∑ j : Fin d, (step.v j - st.v j) := by
  intro step η_eff d_noise d_mBar c_v
  have hL : 0 ≤ L := hSmooth.L_nonneg
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  let loc := fun i τ ↦ fedLADALocalRollout cfg st.x st.v st.g_a
    (roundLocalGrad cfg st gradF_loc g_est p.2 i) τ
  let ϑ₀ := invSqrt st.v
  let δ_ϑ := (1 / ((p.1.card : ℝ) * (cfg.K : ℝ))) •
    ∑ i ∈ p.1, ∑ τ ∈ Finset.Icc 1 cfg.K,
      hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)
  let d₀ := (1 / ((p.1.card : ℝ) * (cfg.K : ℝ))) •
    ∑ i ∈ p.1, ∑ τ ∈ Finset.Icc 1 cfg.K, hadamard (loc i τ).m ϑ₀
  have hloc_eq : ∀ i τ, loc i τ = roundLocalRollout cfg st gradF_loc g_est p.2 i τ :=
    fun i τ ↦ (roundLocalRollout_eq_fedLADALocalRollout cfg st gradF_loc g_est p.2 i τ).symm
  have hsplit_dir :
      roundAdaptiveDirection cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2) = d₀ + δ_ϑ := by
    rw [roundAdaptiveDirection_def]
    dsimp only [d₀, δ_ϑ, ϑ₀]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← hadamard_add_right]
    congr 1
    change (loc i τ).vartheta = invSqrt st.v + ((loc i τ).vartheta - (loc i 0).vartheta)
    have h0 : (loc i 0).vartheta = invSqrt st.v := rfl
    rw [h0]
    abel
  have hsplit_d0 : d₀ = d_noise + d_mBar := by
    dsimp only [d₀, d_noise, d_mBar, ϑ₀]
    rw [roundNoiseVec_def, roundDetEMAVec_def]
    simp_rw [hloc_eq]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← hadamard_add_left]
    simp
  have hz_diff : step.z cfg - st.z cfg = -(η_eff • (d₀ + δ_ϑ)) := by
    dsimp only [step, η_eff]
    rw [fedLADARoundStep_z_eq cfg hα0.ne' hp_ne st hprev, hsplit_dir]
    abel
  have hdesc := hSmooth.global_descent_le hm (st.z cfg) (step.z cfg)
  have hr1 : ‖-(η_eff • (d₀ + δ_ϑ))‖ ^ 2 ≤
      2 * η_eff ^ 2 * ‖d₀‖ ^ 2 + 2 * η_eff ^ 2 * ‖δ_ϑ‖ ^ 2 :=
    r1_decomposition_le η_eff d₀ δ_ϑ
  have hd0_sq : ‖d₀‖ ^ 2 ≤ 2 * ‖d_noise‖ ^ 2 + 2 * ‖d_mBar‖ ^ 2 := by
    rw [hsplit_d0]
    exact norm_add_sq_le_two_mul _ _
  have hm_bd : ∀ i ∈ p.1, ∀ τ ∈ Finset.Icc 1 cfg.K, linfNorm (loc i τ).m ≤ G_g :=
    fun i _ τ _ ↦ by
      rw [hloc_eq, roundLocalRollout_eq_fedLADALocalRollout]
      exact (linfNorm_fedLADALocalRollout_m_le cfg hβ₁0 hβ₁1 st.x st.v st.g_a _
        hG_nn τ fun s _ ↦ linfNorm_roundClientOracle_le cfg h2 p.2 i s _).2
  have hδ_sq : ‖δ_ϑ‖ ^ 2 ≤ (G_g ^ 2 / cfg.ε_v ^ 4) * ∑ j : Fin d, (step.v j - st.v j) :=
    delta_t_bound cfg hK hε hp_ne st hv_low (roundLocalGrad cfg st gradF_loc g_est p.2) hm_bd
  have hr3 : ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • δ_ϑ)⟫ ≤
      (η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))) * ∑ j : Fin d, (step.v j - st.v j) := by
    dsimp only [step, η_eff, δ_ϑ, loc]
    rw [← neg_smul, ← mul_div_assoc]
    exact r3_bound cfg hK hε hη_eff_nn hp_ne st hv_low (roundLocalGrad cfg st gradF_loc g_est p.2)
      (globalGrad gradF_loc (st.z cfg)) hG_nn (h2.globalGrad_bounds hm (st.z cfg)).1 hm_bd
  have hinner_split :
      ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • (d₀ + δ_ϑ))⟫ =
        ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_noise)⟫ +
          ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_mBar)⟫ +
          ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • δ_ϑ)⟫ := by
    rw [hsplit_d0, smul_add, smul_add, neg_add, neg_add, inner_add_right, inner_add_right]
  rw [hz_diff, hinner_split] at hdesc
  have hr1_L : (L / 2) * ‖-(η_eff • (d₀ + δ_ϑ))‖ ^ 2 ≤
      (2 * L * η_eff ^ 2) * ‖d_noise‖ ^ 2 + (2 * L * η_eff ^ 2) * ‖d_mBar‖ ^ 2 +
        (η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4)) * ∑ j : Fin d, (step.v j - st.v j) := by
    have hL_nn : 0 ≤ L / 2 := by positivity
    have hLη_nn : 0 ≤ L * η_eff ^ 2 := by positivity
    calc
      (L / 2) * ‖-(η_eff • (d₀ + δ_ϑ))‖ ^ 2
        ≤ (L / 2) * (2 * η_eff ^ 2 * ‖d₀‖ ^ 2 + 2 * η_eff ^ 2 * ‖δ_ϑ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hr1 hL_nn
      _ = (L * η_eff ^ 2) * ‖d₀‖ ^ 2 + (L * η_eff ^ 2) * ‖δ_ϑ‖ ^ 2 := by ring
      _ ≤ (L * η_eff ^ 2) * (2 * ‖d_noise‖ ^ 2 + 2 * ‖d_mBar‖ ^ 2) +
            (L * η_eff ^ 2) * ((G_g ^ 2 / cfg.ε_v ^ 4) * ∑ j : Fin d, (step.v j - st.v j)) :=
          add_le_add (mul_le_mul_of_nonneg_left hd0_sq hLη_nn)
            (mul_le_mul_of_nonneg_left hδ_sq hLη_nn)
      _ = _ := by ring
  dsimp only [c_v]
  linarith

end Helpers

section OneRoundDescent

/-- **One-Round Expected Smooth Descent under Partial Participation (`1 ≤ S ≤ m`)**
(`src/appendix.tex:218-308, 535-595`):
for any global state `st` satisfying `st.x - st.xPrev = -(effLR * η_l) • st.g_a`,
`‖st.x - st.z cfg‖^2 = ((1-α)/α)^2 * (effLR * η_l)^2 * ‖st.g_a‖^2`, `ε_v^2 ≤ st.v j ≤ G_g^2`,
and `ϑ_min ≤ (invSqrt st.v) j`, integrating `F((step p).z) - F(st.z)` over
`roundMeasure m S cfg.K μ` yields the repaired per-round descent inequality. -/
theorem round_expected_descent_partial_le {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hη_g : 0 ≤ cfg.η_g) (hη_l : 0 ≤ cfg.η_l)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    (hC : 0 < constC cfg.β₁ cfg.K)
    {G_g G_ϑ ϑ_min L σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ) (hϑ_min_nn : 0 ≤ ϑ_min) (hμ : 0 < μ_y)
    (st : FedLADAGlobalState d)
    (hprev : st.x - st.xPrev = -(cfg.effLR * cfg.η_l) • st.g_a)
    (hxz : ‖st.x - st.z cfg‖ ^ 2 =
      ((1 - cfg.α) / cfg.α) ^ 2 * (cfg.effLR * cfg.η_l) ^ 2 * ‖st.g_a‖ ^ 2)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (hϑ_min : ∀ j : Fin d, ϑ_min ≤ invSqrt st.v j)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hη_drift : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1)
    (hη_L : 4 * L * G_ϑ * (cfg.effLR * cfg.η_l) ≤ 1)
    (hη_part : 36 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m S ≤ constC cfg.β₁ cfg.K) :
    let step := fun p : RoundSample m cfg.K Ω ↦
      fedLADARoundStep cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)
    let η_eff := cfg.effLR * cfg.η_l
    let pRatio := partialRatio m S
    let C_eff := constC_eff cfg.β₁ cfg.K m S
    ∫ p : RoundSample m cfg.K Ω,
        (globalObj F_loc ((step p).z cfg) - globalObj F_loc (st.z cfg))
        ∂roundMeasure m S cfg.K μ ≤
      -(η_eff * C_eff * ϑ_min) * ‖globalGrad gradF_loc (st.z cfg)‖ ^ 2 +
        η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ))) +
        (η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
          η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))) *
          ∫ p : RoundSample m cfg.K Ω, ∑ j : Fin d, ((step p).v j - st.v j)
            ∂roundMeasure m S cfg.K μ +
        η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) *
          roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u +
        18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * σ_g ^ 2 := by
  intro step η_eff pRatio C_eff
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hL : 0 ≤ L := hSmooth.L_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hη_eff_nn : 0 ≤ η_eff := by
    dsimp only [η_eff]
    rw [FedLADAParams.effLR_def]
    positivity
  have hMeas_F := measurable_of_assumptionSmoothness hSmooth
  have hGrad_meas : ∀ i, Measurable (gradF_loc i) := hMeas_F.1
  let rm := roundMeasure m S cfg.K μ
  let d_noise := roundNoiseVec cfg st gradF_loc g_est
  let d_mBar := roundDetEMAVec cfg st gradF_loc g_est
  let dBar_sqrt := roundDetEMASqrtVec cfg st gradF_loc g_est
  have hF_int := integrable_roundStep_obj_diff μ cfg hm hSm hβ₁0 hβ₁1.le hβ₂0 hβ₂1 hα0
    hε hεG hGϑ st hv_low hv_high F_loc gradF_loc g_est hSmooth h1.meas h2
  have hV_int := integrable_roundStep_v_diff μ cfg hSm hβ₂0 hβ₂1 st hv_low hv_high
    gradF_loc g_est hGrad_meas h1.meas h2
  obtain ⟨h1_int, h2_int, h3_int, h4_int⟩ := integrable_round_dir_terms μ cfg hSm hK
    hβ₁0 hβ₁1.le hε hεG hGϑ η_eff st hv_low hv_high gradF_loc g_est hGrad_meas h1.meas h2
  let c_v : ℝ := η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
    η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))
  have hae_pt : ∀ᵐ p : RoundSample m cfg.K Ω ∂rm,
      globalObj F_loc ((step p).z cfg) - globalObj F_loc (st.z cfg) ≤
        ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_noise p)⟫ +
          ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_mBar p)⟫ +
          (2 * L * η_eff ^ 2) * ‖d_noise p‖ ^ 2 +
          (2 * L * η_eff ^ 2) * ‖d_mBar p‖ ^ 2 +
          c_v * ∑ j : Fin d, ((step p).v j - st.v j) :=
    (ae_roundMeasure_nonempty hS μ).mono fun p hp_ne ↦
      ptwise_round_descent_le cfg hm hK hβ₁0 hβ₁1.le hα0 hη_eff_nn hε st hprev hv_low
        F_loc gradF_loc g_est hSmooth h2 p hp_ne
  have h12_int : Integrable (fun p ↦
      ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_noise p)⟫ +
        ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_mBar p)⟫) rm :=
    h1_int.add h2_int
  have h3s_int : Integrable (fun p ↦ (2 * L * η_eff ^ 2) * ‖d_noise p‖ ^ 2) rm :=
    h3_int.const_mul (2 * L * η_eff ^ 2)
  have h4s_int : Integrable (fun p ↦ (2 * L * η_eff ^ 2) * ‖d_mBar p‖ ^ 2) rm :=
    h4_int.const_mul (2 * L * η_eff ^ 2)
  have hVs_int : Integrable (fun p ↦ c_v * ∑ j : Fin d, ((step p).v j - st.v j)) rm :=
    hV_int.const_mul c_v
  have h123_int : Integrable (fun p ↦
      ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_noise p)⟫ +
        ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_mBar p)⟫ +
        (2 * L * η_eff ^ 2) * ‖d_noise p‖ ^ 2) rm :=
    h12_int.add h3s_int
  have h1234_int : Integrable (fun p ↦
      ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_noise p)⟫ +
        ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_mBar p)⟫ +
        (2 * L * η_eff ^ 2) * ‖d_noise p‖ ^ 2 +
        (2 * L * η_eff ^ 2) * ‖d_mBar p‖ ^ 2) rm :=
    h123_int.add h4s_int
  have hrhs_int : Integrable (fun p ↦
      ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_noise p)⟫ +
        ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • d_mBar p)⟫ +
        (2 * L * η_eff ^ 2) * ‖d_noise p‖ ^ 2 +
        (2 * L * η_eff ^ 2) * ‖d_mBar p‖ ^ 2 +
        c_v * ∑ j : Fin d, ((step p).v j - st.v j)) rm :=
    h1234_int.add hVs_int
  have hmono := integral_mono_ae hF_int hrhs_int hae_pt
  rw [integral_add h1234_int hVs_int, integral_add h123_int h4s_int,
    integral_add h12_int h3s_int, integral_add h1_int h2_int,
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hnoise_in := integral_roundMeasure_noise_inner_eq_zero μ cfg hSm hK hβ₁0 hβ₁1.le
    hε hεG hGϑ η_eff st hv_low hv_high gradF_loc g_est hGrad_meas h1 h2
  have hnoise_sq := integral_roundMeasure_noise_sq_le μ cfg hS hSm hK hβ₁0 hβ₁1.le
    hε hεG hGϑ st hv_low hv_high gradF_loc g_est hGrad_meas h1 h2
  have hmBar_in := integral_roundMeasure_mBar_inner_le μ cfg hm hS hSm hK hη_eff_nn hβ₁0 hβ₁1
    hβ₂0 hβ₂1 hα0.le hα1 hε hεG hGϑ hμ st hv_low hv_high hxz gradF_loc g_est
    hGrad_meas hSmooth.lipschitz h1 h2 hHet hGlob hη_drift
  have hmBar_sq := integral_roundMeasure_mBar_sq_le μ cfg hm hS hSm hK hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hα0.le hα1 hC hε hεG hGϑ hμ st hv_low hv_high hxz gradF_loc g_est
    hGrad_meas hSmooth.lipschitz h1 h2 hHet hGlob hη_drift
  have hnoise_scaled :
      (2 * L * η_eff ^ 2) * (∫ p, ‖d_noise p‖ ^ 2 ∂rm) ≤
        η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hnoise_sq (by positivity : 0 ≤ 2 * L * η_eff ^ 2)
    refine hmul.trans_eq ?_
    ring
  have hmBar_sq_scaled :
      (2 * L * η_eff ^ 2) * (∫ p, ‖d_mBar p‖ ^ 2 ∂rm) ≤
        (2 * L * G_ϑ * η_eff ^ 2) *
            (∫ ξ, ‖dBar_sqrt ξ‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ) +
          6 * L * G_ϑ * η_eff ^ 2 * pRatio *
            roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u +
          18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * σ_g ^ 2 +
          18 * L * G_ϑ * η_eff ^ 2 * pRatio *
            ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt (invSqrt st.v))‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hmBar_sq (by positivity : 0 ≤ 2 * L * η_eff ^ 2)
    refine hmul.trans_eq ?_
    dsimp only [pRatio]
    ring
  have hdBar_cancel :
      (2 * L * G_ϑ * η_eff ^ 2 - η_eff / 2) *
          (∫ ξ, ‖dBar_sqrt ξ‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ) ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    nlinarith
  have hgrad_coeff :
      (-(η_eff * constC cfg.β₁ cfg.K) + 18 * L * G_ϑ * η_eff ^ 2 * pRatio) *
          ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt (invSqrt st.v))‖ ^ 2 ≤
        -(η_eff * C_eff * ϑ_min) * ‖globalGrad gradF_loc (st.z cfg)‖ ^ 2 := by
    have hhad_ge : ϑ_min * ‖globalGrad gradF_loc (st.z cfg)‖ ^ 2 ≤
        ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt (invSqrt st.v))‖ ^ 2 :=
      mul_norm_sq_le_norm_hadamard_vecSqrt_sq hϑ_min_nn hϑ_min
    have hcoeff_ceff :
        -(η_eff * constC cfg.β₁ cfg.K) + 18 * L * G_ϑ * η_eff ^ 2 * pRatio ≤
          -(η_eff * C_eff) := by
      by_cases hSm_eq : S = m
      · subst hSm_eq
        simp [C_eff, pRatio, constC_eff_self, partialRatio_self]
      · have hp_ineq : 18 * L * G_ϑ * η_eff ^ 2 * pRatio ≤
            η_eff * (constC cfg.β₁ cfg.K / 2) := by
          have h18 : 18 * L * G_ϑ * η_eff * pRatio ≤ constC cfg.β₁ cfg.K / 2 := by linarith
          calc
            18 * L * G_ϑ * η_eff ^ 2 * pRatio
              = η_eff * (18 * L * G_ϑ * η_eff * pRatio) := by ring
            _ ≤ η_eff * (constC cfg.β₁ cfg.K / 2) := mul_le_mul_of_nonneg_left h18 hη_eff_nn
        have hCeff_eq : C_eff = constC cfg.β₁ cfg.K / 2 := by
          dsimp only [C_eff]
          rw [constC_eff_def]
          split_ifs
          rfl
        rw [hCeff_eq]
        linarith
    have hCeff_nn : 0 ≤ η_eff * C_eff := mul_nonneg hη_eff_nn (constC_eff_pos hC).le
    calc
      (-(η_eff * constC cfg.β₁ cfg.K) + 18 * L * G_ϑ * η_eff ^ 2 * pRatio) *
          ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt (invSqrt st.v))‖ ^ 2
        ≤ -(η_eff * C_eff) *
            ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt (invSqrt st.v))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff_ceff (sq_nonneg _)
      _ ≤ -(η_eff * C_eff) * (ϑ_min * ‖globalGrad gradF_loc (st.z cfg)‖ ^ 2) := by
          rw [neg_mul, neg_mul, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left hhad_ge hCeff_nn
      _ = -(η_eff * C_eff * ϑ_min) * ‖globalGrad gradF_loc (st.z cfg)‖ ^ 2 := by ring
  rw [sub_mul] at hdBar_cancel
  rw [add_mul] at hgrad_coeff
  have hW_eq :
      η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) *
          roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u =
        η_eff / 2 * roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u +
          6 * L * G_ϑ * η_eff ^ 2 * pRatio *
            roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u := by
    ring
  rw [hW_eq]
  dsimp only [rm, step, η_eff, pRatio, C_eff, c_v, d_noise, d_mBar, dBar_sqrt] at hmono hnoise_in
  dsimp only [rm, step, η_eff, pRatio, C_eff, c_v, d_noise, d_mBar, dBar_sqrt] at hnoise_scaled
  dsimp only [rm, step, η_eff, pRatio, C_eff, c_v, d_noise, d_mBar, dBar_sqrt] at hmBar_in
  dsimp only [rm, step, η_eff, pRatio, C_eff, c_v, d_noise, d_mBar, dBar_sqrt] at hmBar_sq_scaled
  dsimp only [rm, step, η_eff, pRatio, C_eff, c_v, d_noise, d_mBar, dBar_sqrt] at hdBar_cancel
  dsimp only [rm, step, η_eff, pRatio, C_eff, c_v, d_noise, d_mBar, dBar_sqrt] at hgrad_coeff ⊢
  linarith

/-- **One-Round Expected Smooth Descent under Full Participation (`S = m`)**
(`src/appendix.tex:218-308, 535-595`): specialization of `round_expected_descent_partial_le`
at `S = m`, where `partialRatio m m = 0` and `constC_eff cfg.β₁ cfg.K m m = constC cfg.β₁ cfg.K`. -/
theorem round_expected_descent_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hK : 0 < cfg.K)
    (hη_g : 0 ≤ cfg.η_g) (hη_l : 0 ≤ cfg.η_l)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    (hC : 0 < constC cfg.β₁ cfg.K)
    {G_g G_ϑ ϑ_min L σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ) (hϑ_min_nn : 0 ≤ ϑ_min) (hμ : 0 < μ_y)
    (st : FedLADAGlobalState d)
    (hprev : st.x - st.xPrev = -(cfg.effLR * cfg.η_l) • st.g_a)
    (hxz : ‖st.x - st.z cfg‖ ^ 2 =
      ((1 - cfg.α) / cfg.α) ^ 2 * (cfg.effLR * cfg.η_l) ^ 2 * ‖st.g_a‖ ^ 2)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (hϑ_min : ∀ j : Fin d, ϑ_min ≤ invSqrt st.v j)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hη_drift : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1)
    (hη_L : 4 * L * G_ϑ * (cfg.effLR * cfg.η_l) ≤ 1) :
    let step := fun p : RoundSample m cfg.K Ω ↦
      fedLADARoundStep cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)
    let η_eff := cfg.effLR * cfg.η_l
    ∫ p : RoundSample m cfg.K Ω,
        (globalObj F_loc ((step p).z cfg) - globalObj F_loc (st.z cfg))
        ∂roundMeasure m m cfg.K μ ≤
      -(η_eff * constC cfg.β₁ cfg.K * ϑ_min) * ‖globalGrad gradF_loc (st.z cfg)‖ ^ 2 +
        η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((m : ℝ) * (cfg.K : ℝ))) +
        (η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
          η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))) *
          ∫ p : RoundSample m cfg.K Ω, ∑ j : Fin d, ((step p).v j - st.v j)
            ∂roundMeasure m m cfg.K μ +
        (η_eff / 2) * roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u := by
  have hpart :
      36 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m m ≤ constC cfg.β₁ cfg.K := by
    rw [partialRatio_self, mul_zero]
    exact hC.le
  have hdesc := round_expected_descent_partial_le μ cfg hm hm le_rfl hK hη_g hη_l
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hC hε hεG hGϑ hϑ_min_nn hμ st hprev hxz hv_low hv_high
    hϑ_min F_loc gradF_loc g_est hSmooth h1 h2 hHet hGlob hη_drift hη_L hpart
  simpa only [constC_eff_self, partialRatio_self, mul_zero, add_zero, zero_mul, div_eq_mul_inv,
    one_mul] using hdesc

end OneRoundDescent

end

end Papers.arxiv_2308_00522
