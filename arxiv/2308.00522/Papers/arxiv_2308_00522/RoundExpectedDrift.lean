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

public import Papers.arxiv_2308_00522.StochasticRound

import Mathlib.Tactic.Positivity

/-!
# Expected Local Drift Recursion Over Single-Round Noise for FedLADA

Pointwise uniform local-rollout bounds, window-average measurability, and the expected coupled
client-drift bound `roundLocalRollout_expected_drift_le` on `roundNoiseMeasure m cfg.K μ` for
`arXiv:2308.00522v1`.

## Main declarations

- `Papers.arxiv_2308_00522.norm_roundLocalRollout_sub_x_le`
- `Papers.arxiv_2308_00522.roundLocalRollout_hadamard_sq_le`
- `Papers.arxiv_2308_00522.norm_roundDetEMA_le`
- `Papers.arxiv_2308_00522.measurable_windowAvg`
- `Papers.arxiv_2308_00522.measurable_clientWindowVec`
- `Papers.arxiv_2308_00522.roundLocalRollout_expected_drift_le`

## Source correspondence

- `src/appendix.tex:362-453`: Expected coupled local drift `ε_k^t` and `S_k^t` recursion
  over `roundNoiseMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2308_00522

open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

section HelperBounds

/-- Uniform pointwise bound on local iterate displacement `‖x_{i,k}^t - x^t‖`. -/
theorem norm_roundLocalRollout_sub_x_le {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (k : ℕ) :
    ‖(roundLocalRollout cfg st gradF_loc g_est ξ i k).x - st.x‖ ≤
      (k : ℝ) * |cfg.η_l| * (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖) := by
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  induction k with
  | zero => simp
  | succ n ih =>
    let loc := roundLocalRollout cfg st gradF_loc g_est ξ i n
    let loc' := roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)
    have hm_linf : linfNorm loc'.m ≤ G_g := by
      change linfNorm (roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)).m ≤ G_g
      rw [roundLocalRollout_eq_fedLADALocalRollout]
      exact (linfNorm_fedLADALocalRollout_m_le cfg hβ₁0 hβ₁1 st.x st.v st.g_a _
        (hε.le.trans hεG) (n + 1) fun s _ ↦ linfNorm_roundClientOracle_le cfg h2 ξ i s _).2
    have hlow : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ loc'.vHat j := fun j ↦ by
      change cfg.ε_v ^ 2 ≤ (roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)).vHat j
      rw [roundLocalRollout_eq_fedLADALocalRollout]
      exact fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.g_a _ _ (hv_low j) (n + 1)
    have hhigh : ∀ j : Fin d, loc'.vHat j ≤ G_g ^ 2 := fun j ↦ by
      change (roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)).vHat j ≤ G_g ^ 2
      rw [roundLocalRollout_eq_fedLADALocalRollout]
      exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 st.x st.v st.g_a _
        (hv_high j) (n + 1) fun s _ ↦ (sq_apply_le_linfNorm_sq _ j).trans
          (pow_le_pow_left₀ (linfNorm_nonneg _) (linfNorm_roundClientOracle_le cfg h2 ξ i s _)
            2)).2
    have hϑ_linf : linfNorm loc'.vartheta ≤ G_ϑ :=
      (fedLADALocalRollout_vartheta_bounds hε hεG hlow hhigh).2.trans hGϑ
    have hmϑ_norm : ‖hadamard loc'.m loc'.vartheta‖ ≤ √(d : ℝ) * G_g * G_ϑ := by
      have hm2 := (norm_sq_le_dim_mul_linfNorm_sq loc'.m).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfNorm_nonneg _) hm_linf 2)
          (Nat.cast_nonneg d))
      have hsq : ‖hadamard loc'.m loc'.vartheta‖ ^ 2 ≤ (√(d : ℝ) * G_g * G_ϑ) ^ 2 := by
        calc
          ‖hadamard loc'.m loc'.vartheta‖ ^ 2
            ≤ ‖loc'.m‖ ^ 2 * linfNorm loc'.vartheta ^ 2 := norm_hadamard_sq_le _ _
          _ ≤ ((d : ℝ) * G_g ^ 2) * G_ϑ ^ 2 :=
              mul_le_mul hm2 (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ_linf 2)
                (sq_nonneg _) (by positivity)
          _ = (√(d : ℝ) * G_g * G_ϑ) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc
        ‖hadamard loc'.m loc'.vartheta‖
          = √(‖hadamard loc'.m loc'.vartheta‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √((√(d : ℝ) * G_g * G_ϑ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(d : ℝ) * G_g * G_ϑ := Real.sqrt_sq (by positivity)
    have hstep_norm : ‖loc'.x - loc.x‖ ≤
        |cfg.η_l| * (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖) := by
      have hsub : loc'.x - loc.x =
          -(cfg.η_l • (cfg.α • hadamard loc'.m loc'.vartheta + (1 - cfg.α) • st.g_a)) := by
        change (roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)).x - loc.x = _
        rw [roundLocalRollout_succ, fedLADALocalStep_x]
        abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have htri1 := norm_add_le (cfg.α • hadamard loc'.m loc'.vartheta) ((1 - cfg.α) • st.g_a)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htri1
      have hm_mul := mul_le_mul_of_nonneg_left hmϑ_norm (abs_nonneg cfg.α)
      linarith
    have htri : ‖loc'.x - st.x‖ ≤ ‖loc'.x - loc.x‖ + ‖loc.x - st.x‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (loc'.x - loc.x) (loc.x - st.x)
    push_cast
    linarith

/-- Uniform pointwise bound on `‖m_{i,τ}^t ⊙ ϑ_{i,τ}^t‖^2`. -/
theorem roundLocalRollout_hadamard_sq_le {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) :
    ‖hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m
        (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vartheta‖ ^ 2 ≤
      (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by
  have hm_linf : linfNorm (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ≤ G_g := by
    rw [roundLocalRollout_eq_fedLADALocalRollout]
    exact (linfNorm_fedLADALocalRollout_m_le cfg hβ₁0 hβ₁1 st.x st.v st.g_a _
      (hε.le.trans hεG) τ fun s _ ↦ linfNorm_roundClientOracle_le cfg h2 ξ i s _).2
  have hlow : ∀ j : Fin d,
      cfg.ε_v ^ 2 ≤ (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vHat j := fun j ↦ by
    rw [roundLocalRollout_eq_fedLADALocalRollout]
    exact fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.g_a _ _ (hv_low j) τ
  have hhigh : ∀ j : Fin d,
      (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vHat j ≤ G_g ^ 2 := fun j ↦ by
    rw [roundLocalRollout_eq_fedLADALocalRollout]
    exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 st.x st.v st.g_a _
      (hv_high j) τ fun s _ ↦ (sq_apply_le_linfNorm_sq _ j).trans
        (pow_le_pow_left₀ (linfNorm_nonneg _) (linfNorm_roundClientOracle_le cfg h2 ξ i s _) 2)).2
  have hϑ_linf :
      linfNorm (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vartheta ≤ G_ϑ :=
    (fedLADALocalRollout_vartheta_bounds hε hεG hlow hhigh).2.trans hGϑ
  have hm2 := (norm_sq_le_dim_mul_linfNorm_sq
      (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfNorm_nonneg _) hm_linf 2)
      (Nat.cast_nonneg d))
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  calc
    ‖hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m
        (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vartheta‖ ^ 2
      ≤ ‖(roundLocalRollout cfg st gradF_loc g_est ξ i τ).m‖ ^ 2 *
          linfNorm (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vartheta ^ 2 :=
        norm_hadamard_sq_le _ _
    _ ≤ ((d : ℝ) * G_g ^ 2) * G_ϑ ^ 2 :=
        mul_le_mul hm2 (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ_linf 2)
          (sq_nonneg _) (by positivity)
    _ = (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by ring

/-- Uniform pointwise norm bound on the deterministic-gradient EMA `roundDetEMA`. -/
theorem norm_roundDetEMA_le {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    {G_g : ℝ} (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) :
    ‖roundDetEMA cfg st gradF_loc g_est ξ i τ‖ ≤ √(d : ℝ) * G_g := by
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  induction τ with
  | zero =>
    rw [roundDetEMA_zero, norm_zero]
    positivity
  | succ n ih =>
    rw [roundDetEMA_succ]
    have hg : ‖gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i n).x‖ ≤
        √(d : ℝ) * G_g :=
      norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn (h2.local_linf_le i _)
    calc
      ‖cfg.β₁ • roundDetEMA cfg st gradF_loc g_est ξ i n +
          (1 - cfg.β₁) • gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i n).x‖
        ≤ cfg.β₁ * ‖roundDetEMA cfg st gradF_loc g_est ξ i n‖ +
            (1 - cfg.β₁) * ‖gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i n).x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₁0,
            Real.norm_of_nonneg (sub_nonneg.mpr hβ₁1)]
      _ ≤ cfg.β₁ * (√(d : ℝ) * G_g) + (1 - cfg.β₁) * (√(d : ℝ) * G_g) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hβ₁0)
            (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hβ₁1))
      _ = √(d : ℝ) * G_g := by ring

/-- Measurability of the multi-client sliding window `windowAvg m K (f ξ) c w k`. -/
theorem measurable_windowAvg {m d K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : RoundNoise m K Ω → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hf : ∀ i τ, Measurable (fun ξ ↦ f ξ i τ))
    (c : Fin m → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (fun ξ : RoundNoise m K Ω ↦ windowAvg m K (f ξ) c w k) := by
  have hfun : (fun ξ : RoundNoise m K Ω ↦ windowAvg m K (f ξ) c w k) =
      fun ξ ↦ (1 / ((m : ℝ) * (K : ℝ))) •
        ∑ i : Fin m, ∑ s ∈ Finset.range K,
          hadamard (padZero (f ξ i) ((k : ℤ) - s) - c i) w :=
    funext fun ξ ↦ windowAvg_def m K (f ξ) c w k
  rw [hfun]
  have hinner : ∀ i : Fin m, Measurable (fun ξ : RoundNoise m K Ω ↦
      ∑ s ∈ Finset.range K, hadamard (padZero (f ξ i) ((k : ℤ) - s) - c i) w) := by
    intro i
    refine Finset.measurable_sum (Finset.range K) fun s _ ↦ ?_
    by_cases hz : (1 : ℤ) ≤ (k : ℤ) - s
    · obtain ⟨n, hn1, hzn⟩ : ∃ n : ℕ, 1 ≤ n ∧ (k : ℤ) - s = (n : ℤ) :=
        ⟨((k : ℤ) - s).toNat, by omega, by omega⟩
      have hterm : (fun ξ : RoundNoise m K Ω ↦
            hadamard (padZero (f ξ i) ((k : ℤ) - s) - c i) w) =
          fun ξ ↦ hadamard (f ξ i n - c i) w := by
        ext ξ j
        rw [hzn, padZero_nat _ hn1]
      rw [hterm]
      exact measurable_hadamard ((hf i n).sub measurable_const) measurable_const
    · have hz0 : (k : ℤ) - s ≤ 0 := by omega
      have hterm : (fun ξ : RoundNoise m K Ω ↦
            hadamard (padZero (f ξ i) ((k : ℤ) - s) - c i) w) =
          fun _ ↦ hadamard (-c i) w := by
        ext ξ j
        rw [padZero_of_le_zero _ hz0, zero_sub]
      rw [hterm]
      exact measurable_const
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ hinner i).const_smul
    (1 / ((m : ℝ) * (K : ℝ)))

/-- Measurability of the per-client sliding window `clientWindowVec K (f_i ξ) c_i w k`. -/
theorem measurable_clientWindowVec {d K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} (f_i : RoundNoise m K Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (hf : ∀ τ, Measurable (fun ξ ↦ f_i ξ τ))
    (c_i w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (fun ξ : RoundNoise m K Ω ↦ clientWindowVec K (f_i ξ) c_i w k) := by
  have hfun : (fun ξ : RoundNoise m K Ω ↦ clientWindowVec K (f_i ξ) c_i w k) =
      fun ξ ↦ (1 / (K : ℝ)) •
        ∑ s ∈ Finset.range K, hadamard (padZero (f_i ξ) ((k : ℤ) - s) - c_i) w :=
    funext fun ξ ↦ clientWindowVec_def K (f_i ξ) c_i w k
  rw [hfun]
  have hinner : Measurable (fun ξ : RoundNoise m K Ω ↦
      ∑ s ∈ Finset.range K, hadamard (padZero (f_i ξ) ((k : ℤ) - s) - c_i) w) := by
    refine Finset.measurable_sum (Finset.range K) fun s _ ↦ ?_
    by_cases hz : (1 : ℤ) ≤ (k : ℤ) - s
    · obtain ⟨n, hn1, hzn⟩ : ∃ n : ℕ, 1 ≤ n ∧ (k : ℤ) - s = (n : ℤ) :=
        ⟨((k : ℤ) - s).toNat, by omega, by omega⟩
      have hterm : (fun ξ : RoundNoise m K Ω ↦
            hadamard (padZero (f_i ξ) ((k : ℤ) - s) - c_i) w) =
          fun ξ ↦ hadamard (f_i ξ n - c_i) w := by
        ext ξ j
        rw [hzn, padZero_nat _ hn1]
      rw [hterm]
      exact measurable_hadamard ((hf n).sub measurable_const) measurable_const
    · have hz0 : (k : ℤ) - s ≤ 0 := by omega
      have hterm : (fun ξ : RoundNoise m K Ω ↦
            hadamard (padZero (f_i ξ) ((k : ℤ) - s) - c_i) w) =
          fun _ ↦ hadamard (-c_i) w := by
        ext ξ j
        rw [padZero_of_le_zero _ hz0, zero_sub]
      rw [hterm]
      exact measurable_const
  exact hinner.const_smul (1 / (K : ℝ))

end HelperBounds

section RoundExpectedDrift

/-- Expected local drift recursion bound over `roundNoiseMeasure m cfg.K μ`
(`src/appendix.tex:362-453`): for `k ≤ cfg.K` (`2 ≤ cfg.K`),
`𝔼_ξ[∑_{i, n < k} ‖x_{i, n+1}^t - x^t‖^2] ≤ m * K * (C₂' η_l^2 ‖g_a^t‖^2 + C₃ η_l^2 σ^2)`. -/
theorem roundLocalRollout_expected_drift_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hK : 2 ≤ cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ L σ_l σ_g σ_u a γ : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (ha : 0 < a) (hγ : 0 ≤ γ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hLip : ∀ i x y, ‖gradF_loc i x - gradF_loc i y‖ ≤ L * ‖x - y‖)
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hden : 1 / 2 ≤ 1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2)
    (hp : (1 + a) / (1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2) ≤
      1 + 1 / ((cfg.K : ℝ) - 1))
    (hcond : conditionEquation cfg.β₁ G_ϑ L a cfg.α cfg.η_l γ)
    {k : ℕ} (hk : k ≤ cfg.K) :
    ∫ ξ, (∑ i : Fin m, ∑ n ∈ Finset.range k,
        ‖(roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)).x - st.x‖ ^ 2)
        ∂roundNoiseMeasure m cfg.K μ ≤
      (m : ℝ) * (cfg.K : ℝ) *
        (constC2_repaired cfg.α a cfg.K * cfg.η_l ^ 2 * ‖st.g_a‖ ^ 2 +
          constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * cfg.η_l ^ 2 * constSigmaSq σ_l σ_g σ_u) := by
  let ν := roundNoiseMeasure m cfg.K μ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  let loc := fun ξ i τ ↦ roundLocalRollout cfg st gradF_loc g_est ξ i τ
  let locXSq : (Fin m) → ℕ → RoundNoise m cfg.K Ω → ℝ := fun i s ξ ↦
    ‖(loc ξ i s).x - st.x‖ ^ 2
  let locMV : (Fin m) → ℕ → RoundNoise m cfg.K Ω → ℝ := fun i s ξ ↦
    ‖hadamard (loc ξ i s).m (loc ξ i s).vartheta‖ ^ 2
  have hlocX_int : ∀ i s, Integrable (locXSq i s) ν := fun i s ↦ by
    have hmeas := (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i s).1
    let C_x := (s : ℝ) * |cfg.η_l| * (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖)
    have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
    have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
    refine Integrable.of_bound ((hmeas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (C_x ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_roundLocalRollout_sub_x_le cfg hβ₁0 hβ₁1 st gradF_loc g_est hε hεG hGϑ hv_low hv_high
        hβ₂0 hβ₂1 h2 ξ i s) 2
  have hlocMV_int : ∀ i s, Integrable (locMV i s) ν := fun i s ↦ by
    have hm := measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i s
    have hϑ : Measurable (fun ξ : RoundNoise m cfg.K Ω ↦ (loc ξ i s).vartheta) := by
      have hfun : (fun ξ : RoundNoise m cfg.K Ω ↦ (loc ξ i s).vartheta) =
          fun ξ ↦ invSqrt (loc ξ i s).vHat := funext fun _ ↦ FedLADALocalState.vartheta_def _
      rw [hfun]
      exact measurable_invSqrt hm.2.2.2
    refine Integrable.of_bound
      ((measurable_hadamard hm.2.1 hϑ).norm.pow_const 2).aestronglyMeasurable
      ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact roundLocalRollout_hadamard_sq_le cfg hβ₁0 hβ₁1 st gradF_loc g_est hε hεG hGϑ
      hv_low hv_high hβ₂0 hβ₂1 h2 ξ i s
  let ε : ℕ → ℝ := fun n ↦ ∫ ξ, ∑ i : Fin m, ∑ s ∈ Finset.range n, locXSq i (s + 1) ξ ∂ν
  let S_mom : ℕ → ℝ := fun n ↦ ∫ ξ, ∑ i : Fin m, ∑ s ∈ Finset.range n, locMV i (s + 1) ξ ∂ν
  have hε_eq : ∀ n, ε n = ∑ i : Fin m, ∑ s ∈ Finset.range n, ∫ ξ, locXSq i (s + 1) ξ ∂ν :=
    fun n ↦ by
      dsimp only [ε]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum (Finset.range n) fun s _ ↦ hlocX_int i (s + 1)]
      refine Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum (Finset.range n) fun s _ ↦ hlocX_int i (s + 1)
  have hS_eq : ∀ n, S_mom n = ∑ i : Fin m, ∑ s ∈ Finset.range n, ∫ ξ, locMV i (s + 1) ξ ∂ν :=
    fun n ↦ by
      dsimp only [S_mom]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum (Finset.range n) fun s _ ↦ hlocMV_int i (s + 1)]
      refine Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum (Finset.range n) fun s _ ↦ hlocMV_int i (s + 1)
  have hε_nonneg : ∀ n, 0 ≤ ε n := fun n ↦ by
    rw [hε_eq]
    refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hS_nonneg : ∀ n, 0 ≤ S_mom n := fun n ↦ by
    rw [hS_eq]
    refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hε0 : ε 0 = 0 := by simp [ε]
  have hS0 : S_mom 0 = 0 := by simp [S_mom]
  have hε_shift : ∀ n,
      (∑ i : Fin m, ∑ s ∈ Finset.range (n + 1), ∫ ξ, locXSq i s ξ ∂ν) = ε n := fun n ↦ by
    rw [hε_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_range_succ']
    have hz : (fun ξ ↦ locXSq i 0 ξ) = fun _ ↦ (0 : ℝ) := by
      ext ξ
      simp [locXSq, loc]
    rw [hz, integral_zero, add_zero]
  have hS_shift : ∀ n,
      (∑ i : Fin m, ∑ s ∈ Finset.range (n + 1), ∫ ξ, locMV i s ξ ∂ν) = S_mom n := fun n ↦ by
    rw [hS_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_range_succ']
    have hz : (fun ξ ↦ locMV i 0 ξ) = fun _ ↦ (0 : ℝ) := by
      ext ξ
      simp [locMV, loc]
    rw [hz, integral_zero, add_zero]
  have hε_mono : ∀ n, ε n ≤ ε (n + 1) := fun n ↦ by
    rw [hε_eq, hε_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_range_succ]
    linarith [integral_nonneg (μ := ν) fun ξ ↦ sq_nonneg ‖(loc ξ i (n + 1)).x - st.x‖]
  let D₁ := (1 - cfg.α) * (1 + 1 / a) * cfg.η_l ^ 2 * ‖st.g_a‖ ^ 2
  let D₂ := 4 * (1 - cfg.β₁) * G_ϑ ^ 2 * constSigmaSq σ_l σ_g σ_u
  have hstep_ε : ∀ τ : ℕ, τ < k →
      ε (τ + 1) ≤ (1 + a) * ε τ + cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * S_mom (τ + 1) +
        ((m : ℝ) * ((τ + 1 : ℕ) : ℝ)) * D₁ := by
    intro τ _
    have hpt_int : ∀ (i : Fin m) (s : ℕ),
        ∫ ξ, locXSq i (s + 1) ξ ∂ν ≤
          (1 + a) * (∫ ξ, locXSq i s ξ ∂ν) +
            cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * (∫ ξ, locMV i (s + 1) ξ ∂ν) + D₁ := by
      intro i s
      have hpt : ∀ ξ, locXSq i (s + 1) ξ ≤
          (1 + a) * locXSq i s ξ +
            cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * locMV i (s + 1) ξ + D₁ := fun ξ ↦
        eps_k_step_le cfg ha hα0 hα1 st.x st.g_a
          (roundClientOracle cfg gradF_loc g_est ξ i (s + 1) (loc ξ i s).x) (loc ξ i s)
      let rhsFun : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
        (1 + a) * locXSq i s ξ + cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * locMV i (s + 1) ξ + D₁
      have hInt_1 : Integrable (fun ξ ↦ (1 + a) * locXSq i s ξ) ν :=
        (hlocX_int i s).const_mul _
      have hInt_2 : Integrable
          (fun ξ ↦ cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * locMV i (s + 1) ξ) ν :=
        (hlocMV_int i (s + 1)).const_mul _
      have hInt_12 : Integrable (fun ξ ↦
          (1 + a) * locXSq i s ξ +
            cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * locMV i (s + 1) ξ) ν := hInt_1.add hInt_2
      have hInt_rhs : Integrable rhsFun ν := hInt_12.add (integrable_const D₁)
      refine (integral_mono (hlocX_int i (s + 1)) hInt_rhs hpt).trans_eq ?_
      dsimp only [rhsFun]
      rw [integral_add hInt_12 (integrable_const D₁), integral_add hInt_1 hInt_2,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [hε_eq (τ + 1), hS_eq (τ + 1)]
    calc
      ∑ i : Fin m, ∑ s ∈ Finset.range (τ + 1), ∫ ξ, locXSq i (s + 1) ξ ∂ν
        ≤ ∑ i : Fin m, ∑ s ∈ Finset.range (τ + 1),
            ((1 + a) * (∫ ξ, locXSq i s ξ ∂ν) +
              cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * (∫ ξ, locMV i (s + 1) ξ ∂ν) + D₁) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ hpt_int i s
      _ = (1 + a) * ε τ + cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 *
            (∑ i : Fin m, ∑ s ∈ Finset.range (τ + 1), ∫ ξ, locMV i (s + 1) ξ ∂ν) +
            ((m : ℝ) * ((τ + 1 : ℕ) : ℝ)) * D₁ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
          rw [hε_shift τ]
          ring
  have hstep_S : ∀ τ : ℕ, τ < k →
      S_mom (τ + 1) ≤ cfg.β₁ * S_mom τ + 4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 * ε (τ + 1) +
        ((m : ℝ) * ((τ + 1 : ℕ) : ℝ)) * D₂ := by
    intro τ hτ
    have hpt_int : ∀ (i : Fin m) (s : ℕ), s < τ + 1 →
        ∫ ξ, locMV i (s + 1) ξ ∂ν ≤
          cfg.β₁ * (∫ ξ, locMV i s ξ ∂ν) +
            4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 * (∫ ξ, locXSq i s ξ ∂ν) + D₂ := by
      intro i s hs
      have hsK : s < cfg.K := by omega
      let noiseSq : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
        ‖roundLocalGrad cfg st gradF_loc g_est ξ i (s + 1) - gradF_loc i (loc ξ i s).x‖ ^ 2
      have hnoise_int : Integrable noiseSq ν := by
        have h1m := measurable_roundLocalGrad cfg gradF_loc g_est hGrad_meas h1.meas
          (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i (s + 1)
        have h2m := (hGrad_meas i).comp (measurable_roundLocalRollout cfg gradF_loc g_est
          hGrad_meas h1.meas (fun _ ↦ st) measurable_const measurable_const measurable_const
          id measurable_id i s).1
        have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
        refine Integrable.of_bound ((h1m.sub h2m).norm.pow_const 2).aestronglyMeasurable
          ((2 * √(d : ℝ) * G_g) ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [noiseSq]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), roundLocalGrad_def, Nat.add_sub_cancel]
        have h1_le := norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
          (linfNorm_roundClientOracle_le cfg h2 ξ i (s + 1) (loc ξ i s).x)
        have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
          (h2.local_linf_le i (loc ξ i s).x)
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
      have hpt : ∀ ξ, locMV i (s + 1) ξ ≤
          cfg.β₁ * locMV i s ξ +
            4 * (1 - cfg.β₁) * G_ϑ ^ 2 * (noiseSq ξ + L ^ 2 * locXSq i s ξ +
              σ_g ^ 2 + σ_u ^ 2) := fun ξ ↦ by
        have hv_pos : ∀ j : Fin d, 0 < (loc ξ i s).vHat j := fun j ↦ by
          refine (sq_pos_of_pos hε).trans_le ?_
          change cfg.ε_v ^ 2 ≤ (roundLocalRollout cfg st gradF_loc g_est ξ i s).vHat j
          rw [roundLocalRollout_eq_fedLADALocalRollout]
          exact fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.g_a _ _ (hv_low j) s
        have hlow_s : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ (loc ξ i (s + 1)).vHat j := fun j ↦ by
          change cfg.ε_v ^ 2 ≤ (roundLocalRollout cfg st gradF_loc g_est ξ i (s + 1)).vHat j
          rw [roundLocalRollout_eq_fedLADALocalRollout]
          exact fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.g_a _ _ (hv_low j) (s + 1)
        have hhigh_s : ∀ j : Fin d, (loc ξ i (s + 1)).vHat j ≤ G_g ^ 2 := fun j ↦ by
          change (roundLocalRollout cfg st gradF_loc g_est ξ i (s + 1)).vHat j ≤ G_g ^ 2
          rw [roundLocalRollout_eq_fedLADALocalRollout]
          exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 st.x st.v st.g_a _
            (hv_high j) (s + 1) fun r _ ↦ (sq_apply_le_linfNorm_sq _ j).trans
              (pow_le_pow_left₀ (linfNorm_nonneg _)
                (linfNorm_roundClientOracle_le cfg h2 ξ i r _) 2)).2
        have hϑ_succ : linfNorm (fedLADALocalStep cfg st.g_a (loc ξ i s)
            (roundLocalGrad cfg st gradF_loc g_est ξ i (s + 1))).vartheta ≤ G_ϑ := by
          have hstep_eq : fedLADALocalStep cfg st.g_a (loc ξ i s)
              (roundLocalGrad cfg st gradF_loc g_est ξ i (s + 1)) = loc ξ i (s + 1) := by
            dsimp only [loc]
            rw [roundLocalRollout_succ, roundLocalGrad_def, Nat.add_sub_cancel]
          rw [hstep_eq]
          exact (fedLADALocalRollout_vartheta_bounds hε hεG hlow_s hhigh_s).2.trans hGϑ
        have hs1 := s_k_step_le cfg hβ₁0 hβ₁1 st.g_a
          (roundLocalGrad cfg st gradF_loc g_est ξ i (s + 1))
          (gradF_loc i (loc ξ i s).x) (gradF_loc i st.x) (globalGrad gradF_loc st.x)
          (loc ξ i s).x st.x (loc ξ i s) hv_pos hϑ_succ
          (hLip i (loc ξ i s).x st.x) (hHet.heterogeneity_le i st.x) (hGlob st.x)
        have hstep_eq : fedLADALocalStep cfg st.g_a (loc ξ i s)
            (roundLocalGrad cfg st gradF_loc g_est ξ i (s + 1)) = loc ξ i (s + 1) := by
          dsimp only [loc]
          rw [roundLocalRollout_succ, roundLocalGrad_def, Nat.add_sub_cancel]
        rw [hstep_eq] at hs1
        exact hs1
      let c := 4 * (1 - cfg.β₁) * G_ϑ ^ 2
      have hc_nn : 0 ≤ c := by
        dsimp only [c]
        have : 0 ≤ 1 - cfg.β₁ := sub_nonneg.mpr hβ₁1
        positivity
      have hpt_rw : ∀ ξ, locMV i (s + 1) ξ ≤
          cfg.β₁ * locMV i s ξ + c * noiseSq ξ + c * L ^ 2 * locXSq i s ξ +
            c * (σ_g ^ 2 + σ_u ^ 2) := fun ξ ↦ by
        have := hpt ξ
        dsimp only [c]
        linarith
      have hInt_1 : Integrable (fun ξ ↦ cfg.β₁ * locMV i s ξ) ν := (hlocMV_int i s).const_mul _
      have hInt_2 : Integrable (fun ξ ↦ c * noiseSq ξ) ν := hnoise_int.const_mul _
      have hInt_3 : Integrable (fun ξ ↦ c * L ^ 2 * locXSq i s ξ) ν := (hlocX_int i s).const_mul _
      have hInt_12 : Integrable (fun ξ ↦ cfg.β₁ * locMV i s ξ + c * noiseSq ξ) ν :=
        hInt_1.add hInt_2
      have hInt_123 : Integrable
          (fun ξ ↦ cfg.β₁ * locMV i s ξ + c * noiseSq ξ + c * L ^ 2 * locXSq i s ξ) ν :=
        hInt_12.add hInt_3
      have hInt_rhs : Integrable (fun ξ ↦ cfg.β₁ * locMV i s ξ + c * noiseSq ξ +
          c * L ^ 2 * locXSq i s ξ + c * (σ_g ^ 2 + σ_u ^ 2)) ν :=
        hInt_123.add (integrable_const _)
      have hmono := integral_mono (hlocMV_int i (s + 1)) hInt_rhs hpt_rw
      rw [integral_add hInt_123 (integrable_const _), integral_add hInt_12 hInt_3,
        integral_add hInt_1 hInt_2, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul] at hmono
      have hvar := integral_roundNoiseMeasure_s_k_step_le μ cfg st hGrad_meas h1 h2 i hsK
      have hnoise_le : ∫ ξ, noiseSq ξ ∂ν ≤ σ_l ^ 2 := hvar
      dsimp only [D₂]
      rw [constSigmaSq_def]
      dsimp only [c] at hmono
      nlinarith [mul_le_mul_of_nonneg_left hnoise_le hc_nn]
    rw [hS_eq (τ + 1)]
    calc
      ∑ i : Fin m, ∑ s ∈ Finset.range (τ + 1), ∫ ξ, locMV i (s + 1) ξ ∂ν
        ≤ ∑ i : Fin m, ∑ s ∈ Finset.range (τ + 1),
            (cfg.β₁ * (∫ ξ, locMV i s ξ ∂ν) +
              4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 * (∫ ξ, locXSq i s ξ ∂ν) + D₂) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
          exact hpt_int i s (Finset.mem_range.mp hs)
      _ = cfg.β₁ * S_mom τ + 4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 * ε τ +
            ((m : ℝ) * ((τ + 1 : ℕ) : ℝ)) * D₂ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
          rw [hS_shift τ, hε_shift τ]
          ring
      _ ≤ cfg.β₁ * S_mom τ + 4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 * ε (τ + 1) +
            ((m : ℝ) * ((τ + 1 : ℕ) : ℝ)) * D₂ := by
          have : 0 ≤ 4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 := by
            have : 0 ≤ 1 - cfg.β₁ := sub_nonneg.mpr hβ₁1
            positivity
          nlinarith [hε_mono τ]
  exact drift_bound_of_abstract_recursions cfg hK hβ₁0 hβ₁1 hα1 (Nat.cast_nonneg m) ha hγ
    (sq_nonneg _) hden hp hcond ε S_mom hε0 hS0 hε_nonneg hS_nonneg hk hstep_ε hstep_S

end RoundExpectedDrift

end

end Papers.arxiv_2308_00522
