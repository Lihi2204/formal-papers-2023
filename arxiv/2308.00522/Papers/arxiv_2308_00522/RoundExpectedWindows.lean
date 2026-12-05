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

public import Papers.arxiv_2308_00522.RoundExpectedDrift

import Mathlib.Tactic.Positivity

/-!
# Expected `R₂.a` Sliding-Window Bounds Over Single-Round Noise for FedLADA

Expected `B_k^t` bound and expected multi-client and per-client `R₂.a` sliding-window bounds over
`roundNoiseMeasure m cfg.K μ` for `arXiv:2308.00522v1`.

## Main declarations

- `Papers.arxiv_2308_00522.expected_bk_bound`
- `Papers.arxiv_2308_00522.integral_roundNoiseMeasure_r2a_le`
- `Papers.arxiv_2308_00522.integral_roundNoiseMeasure_r2a_client_le`

## Source correspondence

- `src/appendix.tex:266, 309-358, 465-475`: Expected `B_k^t` and `A_K^t` (`R₂.a`) bounds.
-/

@[expose] public section

namespace Papers.arxiv_2308_00522

open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

section Helpers

private lemma integrable_windowAvg_sq {d m K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure (RoundNoise m K Ω)) [IsProbabilityMeasure ν]
    (hm : 0 < m) (hK : 0 < K)
    (f : RoundNoise m K Ω → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hf_meas : ∀ i τ, Measurable (fun ξ ↦ f ξ i τ))
    {G_g G_ϑ : ℝ} (hG : 0 ≤ G_g)
    (hf_bd : ∀ ξ i τ, 1 ≤ τ → ‖f ξ i τ‖ ≤ √(d : ℝ) * G_g)
    (c : Fin m → EuclideanSpace ℝ (Fin d))
    (hc_bd : ∀ i, ‖c i‖ ≤ √(d : ℝ) * G_g)
    (w : EuclideanSpace ℝ (Fin d)) (hw : linfNorm w ^ 2 ≤ G_ϑ) (k : ℕ) :
    Integrable (fun ξ ↦ ‖windowAvg m K (f ξ) c w k‖ ^ 2) ν := by
  have hm_win := measurable_windowAvg f hf_meas c w k
  refine Integrable.of_bound (hm_win.norm.pow_const 2).aestronglyMeasurable
    (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), windowAvg_def]
  have hnorm := norm_sum_sq_le_card_mul_sum
    ((Finset.univ : Finset (Fin m)) ×ˢ Finset.range K)
    (fun p : Fin m × ℕ ↦ hadamard (padZero (f ξ p.1) ((k : ℤ) - p.2) - c p.1) w)
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ Finset.range K,
      ‖hadamard (padZero (f ξ p.1) ((k : ℤ) - p.2) - c p.1) w‖ ^ 2 ≤
        G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2 := by
    intro p _
    have hpad : ‖padZero (f ξ p.1) ((k : ℤ) - p.2)‖ ≤ √(d : ℝ) * G_g := by
      by_cases hz : (1 : ℤ) ≤ (k : ℤ) - p.2
      · obtain ⟨n, hn1, hzn⟩ : ∃ n : ℕ, 1 ≤ n ∧ (k : ℤ) - p.2 = (n : ℤ) :=
          ⟨((k : ℤ) - p.2).toNat, by omega, by omega⟩
        rw [hzn, padZero_nat _ hn1]
        exact hf_bd ξ p.1 n hn1
      · have hz0 : (k : ℤ) - p.2 ≤ 0 := by omega
        rw [padZero_of_le_zero _ hz0, norm_zero]
        positivity
    have hc_le := hc_bd p.1
    calc
      ‖hadamard _ w‖ ^ 2
        ≤ ‖padZero (f ξ p.1) ((k : ℤ) - p.2) - c p.1‖ ^ 2 * linfNorm w ^ 2 :=
          norm_hadamard_sq_le _ _
      _ ≤ (2 * √(d : ℝ) * G_g) ^ 2 * G_ϑ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
            hw (sq_nonneg _) (by positivity)
      _ = G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2 := mul_comm _ _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hprod_sum :
      (∑ i : Fin m, ∑ s ∈ Finset.range K,
        ‖hadamard (padZero (f ξ i) ((k : ℤ) - s) - c i) w‖ ^ 2) ≤
          (m : ℝ) * (K : ℝ) * (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2) := by
    calc
      ∑ i : Fin m, ∑ s ∈ Finset.range K,
          ‖hadamard (padZero (f ξ i) ((k : ℤ) - s) - c i) w‖ ^ 2
        ≤ ∑ _i : Fin m, ∑ _s ∈ Finset.range K, (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s hs ↦
            hterm (i, s) (Finset.mem_product.mpr ⟨Finset.mem_univ i, hs⟩)
      _ = (m : ℝ) * (K : ℝ) * (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hsum_eq :
      (∑ i : Fin m, ∑ s ∈ Finset.range K,
        hadamard (padZero (f ξ i) ((k : ℤ) - s) - c i) w) =
      ∑ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ Finset.range K,
        hadamard (padZero (f ξ p.1) ((k : ℤ) - p.2) - c p.1) w :=
    (Finset.sum_product' (Finset.univ : Finset (Fin m)) (Finset.range K)
      (fun i s ↦ hadamard (padZero (f ξ i) ((k : ℤ) - s) - c i) w)).symm
  have hsum_sq :
      (∑ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ Finset.range K,
        ‖hadamard (padZero (f ξ p.1) ((k : ℤ) - p.2) - c p.1) w‖ ^ 2) =
      ∑ i : Fin m, ∑ s ∈ Finset.range K,
        ‖hadamard (padZero (f ξ i) ((k : ℤ) - s) - c i) w‖ ^ 2 :=
    Finset.sum_product' (Finset.univ : Finset (Fin m)) (Finset.range K)
      (fun i s ↦ ‖hadamard (padZero (f ξ i) ((k : ℤ) - s) - c i) w‖ ^ 2)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsum_eq]
  have hcard_prod : (((Finset.univ : Finset (Fin m)) ×ˢ Finset.range K).card : ℝ) =
      (m : ℝ) * (K : ℝ) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range, Nat.cast_mul]
  rw [hcard_prod, hsum_sq] at hnorm
  calc
    (1 / ((m : ℝ) * (K : ℝ))) ^ 2 * ‖∑ p ∈ _, _‖ ^ 2
      ≤ (1 / ((m : ℝ) * (K : ℝ))) ^ 2 *
          ((m : ℝ) * (K : ℝ) * ((m : ℝ) * (K : ℝ) * (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (hnorm.trans (mul_le_mul_of_nonneg_left hprod_sum (by positivity))) (sq_nonneg _)
    _ = G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2 := by field_simp [hm_pos.ne', hK_pos.ne']

private lemma integrable_clientWindowVec_sq {d m K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure (RoundNoise m K Ω)) [IsProbabilityMeasure ν] (hK : 0 < K)
    (f_i : RoundNoise m K Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (hf_meas : ∀ τ, Measurable (fun ξ ↦ f_i ξ τ))
    {G_g G_ϑ : ℝ} (hG : 0 ≤ G_g)
    (hf_bd : ∀ ξ τ, 1 ≤ τ → ‖f_i ξ τ‖ ≤ √(d : ℝ) * G_g)
    (c_i : EuclideanSpace ℝ (Fin d)) (hc_bd : ‖c_i‖ ≤ √(d : ℝ) * G_g)
    (w : EuclideanSpace ℝ (Fin d)) (hw : linfNorm w ^ 2 ≤ G_ϑ) (k : ℕ) :
    Integrable (fun ξ ↦ ‖clientWindowVec K (f_i ξ) c_i w k‖ ^ 2) ν := by
  have hm_win := measurable_clientWindowVec f_i hf_meas c_i w k
  refine Integrable.of_bound (hm_win.norm.pow_const 2).aestronglyMeasurable
    (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), clientWindowVec_def]
  have hnorm := norm_sum_sq_le_card_mul_sum (Finset.range K)
    (fun s ↦ hadamard (padZero (f_i ξ) ((k : ℤ) - s) - c_i) w)
  have hterm : ∀ s ∈ Finset.range K,
      ‖hadamard (padZero (f_i ξ) ((k : ℤ) - s) - c_i) w‖ ^ 2 ≤
        G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2 := by
    intro s _
    have hpad : ‖padZero (f_i ξ) ((k : ℤ) - s)‖ ≤ √(d : ℝ) * G_g := by
      by_cases hz : (1 : ℤ) ≤ (k : ℤ) - s
      · obtain ⟨n, hn1, hzn⟩ : ∃ n : ℕ, 1 ≤ n ∧ (k : ℤ) - s = (n : ℤ) :=
          ⟨((k : ℤ) - s).toNat, by omega, by omega⟩
        rw [hzn, padZero_nat _ hn1]
        exact hf_bd ξ n hn1
      · have hz0 : (k : ℤ) - s ≤ 0 := by omega
        rw [padZero_of_le_zero _ hz0, norm_zero]
        positivity
    calc
      ‖hadamard _ w‖ ^ 2
        ≤ ‖padZero (f_i ξ) ((k : ℤ) - s) - c_i‖ ^ 2 * linfNorm w ^ 2 := norm_hadamard_sq_le _ _
      _ ≤ (2 * √(d : ℝ) * G_g) ^ 2 * G_ϑ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
            hw (sq_nonneg _) (by positivity)
      _ = G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2 := mul_comm _ _
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsum_le :
      (∑ s ∈ Finset.range K, ‖hadamard (padZero (f_i ξ) ((k : ℤ) - s) - c_i) w‖ ^ 2) ≤
        (K : ℝ) * (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2) := by
    calc
      ∑ s ∈ Finset.range K, _
        ≤ ∑ _s ∈ Finset.range K, (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2) := Finset.sum_le_sum hterm
      _ = (K : ℝ) * (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [Finset.card_range] at hnorm
  calc
    (1 / (K : ℝ)) ^ 2 * ‖∑ s ∈ Finset.range K, _‖ ^ 2
      ≤ (1 / (K : ℝ)) ^ 2 * ((K : ℝ) * ((K : ℝ) * (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (hnorm.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))) (sq_nonneg _)
    _ = G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2 := by field_simp [hK_pos.ne']

private lemma integrable_bk_grad_diff_sum {d m K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure (RoundNoise m K Ω)) [IsProbabilityMeasure ν] (hm : 0 < m) (hK : 0 < K)
    (u : RoundNoise m K Ω → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hu_meas : ∀ i τ, Measurable (fun ξ ↦ u ξ i τ))
    {G_g G_ϑ : ℝ}
    (hu_bd : ∀ ξ i τ, ‖u ξ i τ‖ ≤ √(d : ℝ) * G_g)
    (c : Fin m → EuclideanSpace ℝ (Fin d)) (hc_bd : ∀ i, ‖c i‖ ≤ √(d : ℝ) * G_g)
    (w : EuclideanSpace ℝ (Fin d)) (hw : linfNorm w ^ 2 ≤ G_ϑ) (k : ℕ) :
    Integrable (fun ξ ↦ (1 / ((m : ℝ) * (K : ℝ))) *
      ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u ξ i τ - c i) w‖ ^ 2) ν := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmeas : Measurable (fun ξ ↦ (1 / ((m : ℝ) * (K : ℝ))) *
      ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u ξ i τ - c i) w‖ ^ 2) := by
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum (Finset.Icc 1 k)
      fun τ _ ↦ ?_).const_mul _
    exact (measurable_hadamard ((hu_meas i τ).sub measurable_const) measurable_const).norm.pow_const
      2
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((1 / ((m : ℝ) * (K : ℝ))) * ((m : ℝ) * (k : ℝ) * (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2)))
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u ξ i τ - c i) w‖ ^ 2
      ≤ ∑ _i : Fin m, ∑ _τ ∈ Finset.Icc 1 k, (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_
        have h1_le := hu_bd ξ i τ
        have h2_le := hc_bd i
        calc
          ‖hadamard (u ξ i τ - c i) w‖ ^ 2
            ≤ ‖u ξ i τ - c i‖ ^ 2 * linfNorm w ^ 2 := norm_hadamard_sq_le _ _
          _ ≤ (2 * √(d : ℝ) * G_g) ^ 2 * G_ϑ :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
                ((norm_sub_le _ _).trans (by linarith)) 2) hw (sq_nonneg _) (by positivity)
          _ = G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2 := mul_comm _ _
    _ = (m : ℝ) * (k : ℝ) * (G_ϑ * (2 * √(d : ℝ) * G_g) ^ 2) := by
        simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        ring

/-- Window drift residual `B_ga` entering the `B_k^t` and `R₂.a` sliding-window bounds. -/
def roundWindowBga (cfg : FedLADAParams) (L G_ϑ μ_y ga_norm σ_l σ_g σ_u : ℝ) : ℝ :=
  let a := 1 / (2 * (cfg.K : ℝ) - 1)
  cfg.η_l ^ 2 * ((1 + μ_y) * G_ϑ * L ^ 2 *
      (constC2_repaired cfg.α a cfg.K * ga_norm ^ 2 +
        constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * constSigmaSq σ_l σ_g σ_u)) +
    (cfg.effLR * cfg.η_l) ^ 2 *
      ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * ga_norm ^ 2)

/-- Definitional unfolding of `roundWindowBga`. -/
theorem roundWindowBga_def (cfg : FedLADAParams) (L G_ϑ μ_y ga_norm σ_l σ_g σ_u : ℝ) :
    roundWindowBga cfg L G_ϑ μ_y ga_norm σ_l σ_g σ_u =
      let a := 1 / (2 * (cfg.K : ℝ) - 1)
      cfg.η_l ^ 2 * ((1 + μ_y) * G_ϑ * L ^ 2 *
          (constC2_repaired cfg.α a cfg.K * ga_norm ^ 2 +
            constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * constSigmaSq σ_l σ_g σ_u)) +
        (cfg.effLR * cfg.η_l) ^ 2 *
          ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * ga_norm ^ 2) := rfl

private lemma nonneg_B_ga (cfg : FedLADAParams) (hK : 0 < cfg.K)
    (hβ₁1 : cfg.β₁ < 1) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    {G_ϑ L σ_l σ_g σ_u μ_y : ℝ} (hGϑ : 0 ≤ G_ϑ) (hμ : 0 < μ_y)
    (ga_norm : ℝ) :
    0 ≤ roundWindowBga cfg L G_ϑ μ_y ga_norm σ_l σ_g σ_u := by
  rw [roundWindowBga_def]
  dsimp only
  have hK1 : (1 : ℝ) ≤ cfg.K := Nat.one_le_cast.mpr hK
  have ha_pos : 0 < 1 / (2 * (cfg.K : ℝ) - 1) := div_pos one_pos (by linarith)
  have hC2_nn : 0 ≤ constC2_repaired cfg.α (1 / (2 * (cfg.K : ℝ) - 1)) cfg.K := by
    rw [constC2_repaired_def]
    have : 0 ≤ 1 - cfg.α := sub_nonneg.mpr hα1
    positivity
  have hC3_nn : 0 ≤ constC3 cfg.α cfg.β₁ (1 / (2 * (cfg.K : ℝ) - 1)) cfg.K G_ϑ := by
    rw [constC3_def, constC1_def]
    have h1_sub : 0 ≤ 1 - cfg.β₁ := sub_nonneg.mpr hβ₁1.le
    have hden : 0 < 1 + 1 / (2 * (cfg.K : ℝ) - 1) - cfg.β₁ := by linarith
    positivity
  rw [constSigmaSq_def]
  positivity

end Helpers

section ExpectedWindows

/-- Expected `B_k^t` bound over `roundNoiseMeasure m cfg.K μ` (`src/appendix.tex:350-358`). -/
theorem expected_bk_bound {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hK : 0 < cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ L σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ) (hμ : 0 < μ_y)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (hxz : ‖st.x - st.z cfg‖ ^ 2 =
      ((1 - cfg.α) / cfg.α) ^ 2 * (cfg.effLR * cfg.η_l) ^ 2 * ‖st.g_a‖ ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hLip : ∀ i x y, ‖gradF_loc i x - gradF_loc i y‖ ≤ L * ‖x - y‖)
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hη_drift : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1)
    {k : ℕ} (hk : k ≤ cfg.K) :
    let ϑ₀ := invSqrt st.v
    let u := fun (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) ↦
      gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (τ - 1)).x
    ∫ ξ, (1 / ((m : ℝ) * (cfg.K : ℝ))) * ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k,
        ‖hadamard (u ξ i τ - gradF_loc i (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2
        ∂roundNoiseMeasure m cfg.K μ ≤
      roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u := by
  intro ϑ₀ u
  let a := 1 / (2 * (cfg.K : ℝ) - 1)
  let ν := roundNoiseMeasure m cfg.K μ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hϑ_linf : linfNorm (vecSqrt ϑ₀) ^ 2 ≤ G_ϑ := by
    rw [linfNorm_vecSqrt_sq (invSqrt_apply_nonneg st.v)]
    exact (fedLADALocalRollout_vartheta_bounds (st := fedLADALocalInit st.x st.v)
      hε hεG hv_low hv_high).2.trans hGϑ
  let x_loc := fun (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) ↦
    (roundLocalRollout cfg st gradF_loc g_est ξ i (τ - 1)).x
  have hpt : ∀ ξ : RoundNoise m cfg.K Ω,
      (1 / ((m : ℝ) * (cfg.K : ℝ))) * ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k,
          ‖hadamard (u ξ i τ - gradF_loc i (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 ≤
        (1 + μ_y) * G_ϑ * L ^ 2 * (1 / ((m : ℝ) * (cfg.K : ℝ))) *
            (∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2) +
          (1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 *
            (cfg.effLR * cfg.η_l) ^ 2 * ((k : ℝ) / (cfg.K : ℝ)) * ‖st.g_a‖ ^ 2 :=
    fun ξ ↦ bk_bound hμ hGϑ_nn hm hK gradF_loc hLip (x_loc ξ) st.x (st.z cfg) st.g_a
      hxz hϑ_linf
  have hk_ratio : (k : ℝ) / (cfg.K : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hK)).mpr (Nat.cast_le.mpr hk)
  have h2_le : (1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 *
      (cfg.effLR * cfg.η_l) ^ 2 * ((k : ℝ) / (cfg.K : ℝ)) * ‖st.g_a‖ ^ 2 ≤
      (cfg.effLR * cfg.η_l) ^ 2 *
        ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * ‖st.g_a‖ ^ 2) := by
    have hcoeff : 0 ≤ (1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 *
        (cfg.effLR * cfg.η_l) ^ 2 * ‖st.g_a‖ ^ 2 := by positivity
    calc
      (1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 *
          (cfg.effLR * cfg.η_l) ^ 2 * ((k : ℝ) / (cfg.K : ℝ)) * ‖st.g_a‖ ^ 2
        = ((k : ℝ) / (cfg.K : ℝ)) *
            ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 *
              (cfg.effLR * cfg.η_l) ^ 2 * ‖st.g_a‖ ^ 2) := by ring
      _ ≤ 1 * ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 *
            (cfg.effLR * cfg.η_l) ^ 2 * ‖st.g_a‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hk_ratio hcoeff
      _ = (cfg.effLR * cfg.η_l) ^ 2 *
            ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * ‖st.g_a‖ ^ 2) := by ring
  have hu_meas : ∀ i τ, Measurable (fun ξ ↦ u ξ i τ) := fun i τ ↦
    (hGrad_meas i).comp (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i (τ - 1)).1
  have hLHS_int : Integrable (fun ξ : RoundNoise m cfg.K Ω ↦
      (1 / ((m : ℝ) * (cfg.K : ℝ))) * ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k,
        ‖hadamard (u ξ i τ - gradF_loc i (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2) ν :=
    integrable_bk_grad_diff_sum ν hm hK u hu_meas
      (fun ξ i τ ↦ norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
        (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ i (τ - 1)).x))
      (fun i ↦ gradF_loc i (st.z cfg))
      (fun i ↦ norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn (h2.local_linf_le i (st.z cfg)))
      (vecSqrt ϑ₀) hϑ_linf k
  have hx_sum_le : ∀ ξ (i : Fin m),
      ∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2 ≤
        ∑ n ∈ Finset.range k, ‖(roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)).x -
          st.x‖ ^ 2 := by
    intro ξ i
    have hbij :
        (∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2) =
          ∑ n ∈ Finset.range k,
            ‖(roundLocalRollout cfg st gradF_loc g_est ξ i n).x - st.x‖ ^ 2 := by
      refine Finset.sum_bij (fun τ _ ↦ τ - 1) ?_ ?_ ?_ ?_
      · intro τ hτ; rw [Finset.mem_Icc] at hτ; rw [Finset.mem_range]; omega
      · intro τ₁ hτ₁ τ₂ hτ₂ h; rw [Finset.mem_Icc] at hτ₁ hτ₂; omega
      · intro n hn; rw [Finset.mem_range] at hn
        exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro τ _; rfl
    rw [hbij]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · simp
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      rw [Finset.sum_range_succ']
      have hz : ‖(roundLocalRollout cfg st gradF_loc g_est ξ i 0).x - st.x‖ ^ 2 = 0 := by simp
      rw [hz, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ n)) fun _ _ _ ↦ sq_nonneg _
  have hdx_meas : Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
      ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum (Finset.Icc 1 k)
      fun τ _ ↦ ?_
    have hx := (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i
      (τ - 1)).1
    exact ((hx.sub measurable_const).norm.pow_const 2)
  let C_x := (k : ℝ) * |cfg.η_l| *
    (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖)
  have hdx_bound : ∀ ξ : RoundNoise m cfg.K Ω,
      ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2 ≤
        (m : ℝ) * (k : ℝ) * C_x ^ 2 := fun ξ ↦ by
    calc
      ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2
        ≤ ∑ _i : Fin m, ∑ _τ ∈ Finset.Icc 1 k, C_x ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ hτ ↦ ?_
          have hτk : τ - 1 ≤ k := by have := (Finset.mem_Icc.mp hτ).2; omega
          have hnb := norm_roundLocalRollout_sub_x_le cfg hβ₁0 hβ₁1.le st gradF_loc g_est
            hε hεG hGϑ hv_low hv_high hβ₂0 hβ₂1 h2 ξ i (τ - 1)
          have hcast : ((τ - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hτk
          have hC_nn : 0 ≤ |cfg.η_l| *
              (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖) := by positivity
          have hle : ‖x_loc ξ i τ - st.x‖ ≤ C_x := by
            refine hnb.trans ?_
            have hmul := mul_le_mul_of_nonneg_right hcast hC_nn
            nlinarith [show C_x = (k : ℝ) * (|cfg.η_l| *
              (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖)) by
              dsimp only [C_x]; ring]
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (m : ℝ) * (k : ℝ) * C_x ^ 2 := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          ring
  have hx_int : Integrable (fun ξ : RoundNoise m cfg.K Ω ↦
      ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2) ν := by
    refine Integrable.of_bound hdx_meas.aestronglyMeasurable
      ((m : ℝ) * (k : ℝ) * C_x ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hdx_bound ξ
  have hRHS_drift :
      ∫ ξ, (1 / ((m : ℝ) * (cfg.K : ℝ))) *
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2 ∂ν ≤
        constC2_repaired cfg.α a cfg.K * cfg.η_l ^ 2 * ‖st.g_a‖ ^ 2 +
          constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * cfg.η_l ^ 2 * constSigmaSq σ_l σ_g σ_u := by
    by_cases hK2 : 2 ≤ cfg.K
    · obtain ⟨ha_pos, γ, hγ_nn, hcond, hden, hp⟩ :=
        exists_a_gamma_of_eta_l_le cfg hK2 hβ₁0 hβ₁1 hα0 hη_drift
      have hdrift := roundLocalRollout_expected_drift_le μ cfg hK2 hβ₁0 hβ₁1.le hβ₂0 hβ₂1
        hα0 hα1 hε hεG hGϑ ha_pos hγ_nn st hv_low hv_high gradF_loc g_est hGrad_meas hLip
        h1 h2 hHet hGlob hden hp hcond hk
      have hx2_int : Integrable (fun ξ : RoundNoise m cfg.K Ω ↦
          ∑ i : Fin m, ∑ n ∈ Finset.range k,
            ‖(roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)).x - st.x‖ ^ 2) ν := by
        have hmeas : Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
            ∑ i : Fin m, ∑ n ∈ Finset.range k,
              ‖(roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)).x - st.x‖ ^ 2) := by
          refine Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum (Finset.range k)
            fun n _ ↦ ?_
          have hx := (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
            (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i
            (n + 1)).1
          exact ((hx.sub measurable_const).norm.pow_const 2)
        refine Integrable.of_bound hmeas.aestronglyMeasurable
          ((m : ℝ) * (k : ℝ) * C_x ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc
          ∑ i : Fin m, ∑ n ∈ Finset.range k,
              ‖(roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)).x - st.x‖ ^ 2
            ≤ ∑ _i : Fin m, ∑ _n ∈ Finset.range k, C_x ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun n hn ↦ ?_
              have hnk : n + 1 ≤ k := Finset.mem_range.mp hn
              have hnb := norm_roundLocalRollout_sub_x_le cfg hβ₁0 hβ₁1.le st gradF_loc g_est
                hε hεG hGϑ hv_low hv_high hβ₂0 hβ₂1 h2 ξ i (n + 1)
              have hcast : ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
              have hC_nn : 0 ≤ |cfg.η_l| *
                  (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖) := by positivity
              have hle : ‖(roundLocalRollout cfg st gradF_loc g_est ξ i (n + 1)).x - st.x‖ ≤
                  C_x := by
                refine hnb.trans ?_
                have hmul := mul_le_mul_of_nonneg_right hcast hC_nn
                nlinarith [show C_x = (k : ℝ) * (|cfg.η_l| *
                  (|cfg.α| * (√(d : ℝ) * G_g * G_ϑ) + |1 - cfg.α| * ‖st.g_a‖)) by
                  dsimp only [C_x]; ring]
              exact pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = (m : ℝ) * (k : ℝ) * C_x ^ 2 := by
              simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
      have hmono := integral_mono hx_int hx2_int
        fun ξ ↦ Finset.sum_le_sum fun i _ ↦ hx_sum_le ξ i
      rw [integral_const_mul]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hK_pos : (0 : ℝ) < cfg.K := Nat.cast_pos.mpr hK
      have hmK_pos : 0 < (m : ℝ) * (cfg.K : ℝ) := mul_pos hm_pos hK_pos
      calc
        1 / ((m : ℝ) * (cfg.K : ℝ)) *
            ∫ ξ, ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2 ∂ν
          ≤ 1 / ((m : ℝ) * (cfg.K : ℝ)) *
              ((m : ℝ) * (cfg.K : ℝ) *
                (constC2_repaired cfg.α a cfg.K * cfg.η_l ^ 2 * ‖st.g_a‖ ^ 2 +
                  constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * cfg.η_l ^ 2 *
                    constSigmaSq σ_l σ_g σ_u)) :=
            mul_le_mul_of_nonneg_left (hmono.trans hdrift) (by positivity)
        _ = constC2_repaired cfg.α a cfg.K * cfg.η_l ^ 2 * ‖st.g_a‖ ^ 2 +
              constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * cfg.η_l ^ 2 * constSigmaSq σ_l σ_g σ_u := by
            field_simp [hmK_pos.ne']
    · have hK1 : cfg.K = 1 := by omega
      have hzero : ∀ ξ : RoundNoise m cfg.K Ω,
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2 = 0 := by
        intro ξ
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun τ hτ ↦ ?_
        have hτ_le : τ ≤ 1 := (Finset.mem_Icc.mp hτ).2.trans (hk.trans hK1.le)
        have hτ1 : 1 ≤ τ := (Finset.mem_Icc.mp hτ).1
        have hτeq : τ = 1 := by omega
        simp [x_loc, hτeq]
      simp_rw [hzero]
      rw [mul_zero, integral_zero]
      have ha_eq : a = 1 := by
        dsimp only [a]
        rw [hK1]
        norm_num
      have hC2_nn : 0 ≤ constC2_repaired cfg.α a cfg.K := by
        rw [constC2_repaired_def, ha_eq]
        have : 0 ≤ 1 - cfg.α := sub_nonneg.mpr hα1
        positivity
      have hC3_nn : 0 ≤ constC3 cfg.α cfg.β₁ a cfg.K G_ϑ := by
        rw [constC3_def, constC1_def, ha_eq]
        have h1 : 0 ≤ 1 - cfg.β₁ := sub_nonneg.mpr hβ₁1.le
        have h2' : 0 < 1 + (1 : ℝ) - cfg.β₁ := by linarith
        positivity
      rw [constSigmaSq_def]
      positivity
  have hcoeff_nn : 0 ≤ (1 + μ_y) * G_ϑ * L ^ 2 := by positivity
  let c₂ : ℝ := (1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 *
    (cfg.effLR * cfg.η_l) ^ 2 * ((k : ℝ) / (cfg.K : ℝ)) * ‖st.g_a‖ ^ 2
  let f_dx : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
    (1 / ((m : ℝ) * (cfg.K : ℝ))) *
      ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc ξ i τ - st.x‖ ^ 2
  have h1_int : Integrable (fun ξ ↦ (1 + μ_y) * G_ϑ * L ^ 2 * f_dx ξ) ν :=
    (hx_int.const_mul (1 / ((m : ℝ) * (cfg.K : ℝ)))).const_mul _
  have h2_int : Integrable (fun _ : RoundNoise m cfg.K Ω ↦ c₂) ν := integrable_const c₂
  have hsum_int : Integrable (fun ξ ↦ (1 + μ_y) * G_ϑ * L ^ 2 * f_dx ξ + c₂) ν :=
    h1_int.add h2_int
  have hmono := integral_mono hLHS_int hsum_int
    fun ξ ↦ (hpt ξ).trans_eq (by dsimp only [f_dx, c₂]; ring)
  rw [integral_add h1_int h2_int, integral_const, probReal_univ, one_smul] at hmono
  conv at hmono =>
    rhs
    rw [integral_const_mul]
  calc
    ∫ ξ, (1 / ((m : ℝ) * (cfg.K : ℝ))) * ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k,
        ‖hadamard (u ξ i τ - gradF_loc i (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 ∂ν
      ≤ (1 + μ_y) * G_ϑ * L ^ 2 * (∫ ξ, f_dx ξ ∂ν) + c₂ := hmono
    _ ≤ (1 + μ_y) * G_ϑ * L ^ 2 *
          (constC2_repaired cfg.α a cfg.K * cfg.η_l ^ 2 * ‖st.g_a‖ ^ 2 +
            constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * cfg.η_l ^ 2 * constSigmaSq σ_l σ_g σ_u) +
          (cfg.effLR * cfg.η_l) ^ 2 *
            ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * ‖st.g_a‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hRHS_drift hcoeff_nn) h2_le
    _ = roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u := by
        rw [roundWindowBga_def]
        dsimp only [a]
        ring

/-- Expected `R₂.a` sliding-window bound over `roundNoiseMeasure m cfg.K μ`
(`src/appendix.tex:309-358, 465-475`). -/
theorem integral_roundNoiseMeasure_r2a_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hK : 0 < cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ L σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ) (hμ : 0 < μ_y)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (hxz : ‖st.x - st.z cfg‖ ^ 2 =
      ((1 - cfg.α) / cfg.α) ^ 2 * (cfg.effLR * cfg.η_l) ^ 2 * ‖st.g_a‖ ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hLip : ∀ i x y, ‖gradF_loc i x - gradF_loc i y‖ ≤ L * ‖x - y‖)
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hη_drift : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1) :
    let ϑ₀ := invSqrt st.v
    ∫ ξ, ‖(1 / ((m : ℝ) * (cfg.K : ℝ))) •
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
            (vecSqrt ϑ₀)‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ ≤
      (cfg.β₁ / ((1 - cfg.β₁) * (cfg.K : ℝ))) *
          ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 +
        roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u := by
  intro ϑ₀
  let B_ga := roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u
  let ν := roundNoiseMeasure m cfg.K μ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  let u := fun (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) ↦
    gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (τ - 1)).x
  let c := fun i : Fin m ↦ gradF_loc i (st.z cfg)
  let w := vecSqrt ϑ₀
  have hϑ_linf : linfNorm w ^ 2 ≤ G_ϑ := by
    rw [linfNorm_vecSqrt_sq (invSqrt_apply_nonneg st.v)]
    exact (fedLADALocalRollout_vartheta_bounds (st := fedLADALocalInit st.x st.v)
      hε hεG hv_low hv_high).2.trans hGϑ
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hmBar_meas : ∀ i τ, Measurable (fun ξ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ) :=
    measurable_roundDetEMA cfg gradF_loc g_est hGrad_meas h1.meas (fun _ ↦ st)
      measurable_const measurable_const measurable_const id measurable_id
  have hu_meas : ∀ i τ, Measurable (fun ξ ↦ u ξ i τ) := fun i τ ↦
    (hGrad_meas i).comp (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i (τ - 1)).1
  have hc_bd : ∀ i : Fin m, ‖c i‖ ≤ √(d : ℝ) * G_g := fun i ↦
    norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn (h2.local_linf_le i (st.z cfg))
  have hWinM_int : ∀ k,
      Integrable (fun ξ ↦ ‖windowAvg m cfg.K (roundDetEMA cfg st gradF_loc g_est ξ) c w k‖ ^ 2)
        ν := fun k ↦
    integrable_windowAvg_sq ν hm hK (fun ξ ↦ roundDetEMA cfg st gradF_loc g_est ξ) hmBar_meas
      hG_nn
      (fun ξ i τ _ ↦ norm_roundDetEMA_le cfg hβ₁0 hβ₁1.le st gradF_loc g_est h2 ξ i τ)
      c hc_bd w hϑ_linf k
  have hWinU_int : ∀ k, Integrable (fun ξ ↦ ‖windowAvg m cfg.K (u ξ) c w k‖ ^ 2) ν := fun k ↦
    integrable_windowAvg_sq ν hm hK u hu_meas hG_nn
      (fun ξ i τ _ ↦ norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
        (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ i (τ - 1)).x))
      c hc_bd w hϑ_linf k
  let A : ℕ → ℝ := fun k ↦
    ∫ ξ, ‖windowAvg m cfg.K (roundDetEMA cfg st gradF_loc g_est ξ) c w k‖ ^ 2 ∂ν
  let B : ℕ → ℝ := fun k ↦ ∫ ξ, ‖windowAvg m cfg.K (u ξ) c w k‖ ^ 2 ∂ν
  have hA0 : A 0 = ‖hadamard (globalGrad gradF_loc (st.z cfg)) w‖ ^ 2 := by
    have hrew : (fun ξ ↦ ‖windowAvg m cfg.K (roundDetEMA cfg st gradF_loc g_est ξ) c w 0‖ ^ 2) =
        fun _ ↦ ‖hadamard ((1 / (m : ℝ)) • ∑ i : Fin m, c i) w‖ ^ 2 :=
      funext fun ξ ↦ windowAvg_zero_norm_sq hm hK (roundDetEMA cfg st gradF_loc g_est ξ) c w
    dsimp only [A]
    rw [hrew, integral_const, probReal_univ, one_smul]
    simp only [c]
    rw [← globalGrad_def]
  have hstep : ∀ k < cfg.K, A (k + 1) ≤ cfg.β₁ * A k + (1 - cfg.β₁) * B (k + 1) := by
    intro k _
    have hpt : ∀ ξ, ‖windowAvg m cfg.K (roundDetEMA cfg st gradF_loc g_est ξ) c w (k + 1)‖ ^ 2 ≤
        cfg.β₁ * ‖windowAvg m cfg.K (roundDetEMA cfg st gradF_loc g_est ξ) c w k‖ ^ 2 +
          (1 - cfg.β₁) * ‖windowAvg m cfg.K (u ξ) c w (k + 1)‖ ^ 2 := fun ξ ↦ by
      dsimp only [u]
      exact norm_windowAvg_succ_sq_le hβ₁0 hβ₁1.le m cfg.K
        (roundDetEMA cfg st gradF_loc g_est ξ) (u ξ)
        (fun i ↦ roundDetEMA_zero cfg st gradF_loc g_est ξ i)
        (fun i n ↦ by
          dsimp only [u]
          rw [roundDetEMA_succ, Nat.add_sub_cancel])
        c w k
    have hInt1 := (hWinM_int k).const_mul cfg.β₁
    have hInt2 := (hWinU_int (k + 1)).const_mul (1 - cfg.β₁)
    have hInt_sum : Integrable (fun ξ ↦
        cfg.β₁ * ‖windowAvg m cfg.K (roundDetEMA cfg st gradF_loc g_est ξ) c w k‖ ^ 2 +
          (1 - cfg.β₁) * ‖windowAvg m cfg.K (u ξ) c w (k + 1)‖ ^ 2) ν := hInt1.add hInt2
    have hmono := integral_mono (hWinM_int (k + 1)) hInt_sum hpt
    rw [integral_add hInt1 hInt2, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hB_bound : ∀ k ∈ Finset.Icc 1 cfg.K,
      B k ≤ B_ga + (1 - (k : ℝ) / (cfg.K : ℝ)) * A 0 := by
    intro k hk
    have hk_le : k ≤ cfg.K := (Finset.mem_Icc.mp hk).2
    have hbk := expected_bk_bound μ cfg hm hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ
      hμ st hv_low hv_high hxz gradF_loc g_est hGrad_meas hLip h1 h2 hHet hGlob hη_drift hk_le
    let f1 : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
      (1 / ((m : ℝ) * (cfg.K : ℝ))) * ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k,
        ‖hadamard (u ξ i τ - c i) w‖ ^ 2
    have hf1_int : Integrable f1 ν :=
      integrable_bk_grad_diff_sum ν hm hK u hu_meas
        (fun ξ i τ ↦ norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
          (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ i (τ - 1)).x))
        c hc_bd w hϑ_linf k
    have hpt : ∀ ξ, ‖windowAvg m cfg.K (u ξ) c w k‖ ^ 2 ≤
        f1 ξ + (1 - (k : ℝ) / (cfg.K : ℝ)) * A 0 := fun ξ ↦ by
      have hsq := norm_windowAvg_sq_le hK hk_le m hm (u ξ) c w
      rw [hA0, globalGrad_def]
      exact hsq
    have hsum_int : Integrable (fun ξ ↦ f1 ξ + (1 - (k : ℝ) / (cfg.K : ℝ)) * A 0) ν :=
      hf1_int.add (integrable_const _)
    have hmono := integral_mono (hWinU_int k) hsum_int hpt
    rw [integral_add hf1_int (integrable_const _), integral_const, probReal_univ, one_smul]
      at hmono
    exact hmono.trans (add_le_add_left (by dsimp only [B_ga, f1, c, w]; exact hbk) _)
  have hB_nn : 0 ≤ B_ga :=
    nonneg_B_ga cfg hK hβ₁1 hα0 hα1 hGϑ_nn hμ ‖st.g_a‖
  have hA0_nn : 0 ≤ A 0 := by
    rw [hA0]
    exact sq_nonneg _
  have hfinal := ak_bound_of_bk hβ₁0 hβ₁1 hK hA0_nn hB_nn B hB_bound
  have hrec := ak_recursion_le hβ₁0 A B cfg.K hstep
  have hAK_eq : A cfg.K =
      ∫ ξ, ‖(1 / ((m : ℝ) * (cfg.K : ℝ))) •
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg)) w‖ ^ 2
        ∂ν := by
    simp only [A, windowAvg_K, c]
  rw [hA0] at hrec hfinal
  rw [← hAK_eq]
  exact hrec.trans hfinal

/-- Per-client average expected `R₂.a` bound over `roundNoiseMeasure m cfg.K μ` for partial
participation (`src/appendix.tex:266, 309-358, 465-475`). -/
theorem integral_roundNoiseMeasure_r2a_client_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hK : 0 < cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ L σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ) (hμ : 0 < μ_y)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (hxz : ‖st.x - st.z cfg‖ ^ 2 =
      ((1 - cfg.α) / cfg.α) ^ 2 * (cfg.effLR * cfg.η_l) ^ 2 * ‖st.g_a‖ ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hLip : ∀ i x y, ‖gradF_loc i x - gradF_loc i y‖ ≤ L * ‖x - y‖)
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hη_drift : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1) :
    let ϑ₀ := invSqrt st.v
    ∫ ξ, (1 / (m : ℝ)) * ∑ i : Fin m,
        ‖(1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
            (vecSqrt ϑ₀)‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ ≤
      (cfg.β₁ / ((1 - cfg.β₁) * (cfg.K : ℝ))) *
          ((1 / (m : ℝ)) * ∑ i : Fin m, ‖hadamard (gradF_loc i (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2) +
        roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u := by
  intro ϑ₀
  let B_ga := roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u
  let ν := roundNoiseMeasure m cfg.K μ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  let u := fun (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) ↦
    gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (τ - 1)).x
  let c := fun i : Fin m ↦ gradF_loc i (st.z cfg)
  let w := vecSqrt ϑ₀
  have hϑ_linf : linfNorm w ^ 2 ≤ G_ϑ := by
    rw [linfNorm_vecSqrt_sq (invSqrt_apply_nonneg st.v)]
    exact (fedLADALocalRollout_vartheta_bounds (st := fedLADALocalInit st.x st.v)
      hε hεG hv_low hv_high).2.trans hGϑ
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hmBar_meas : ∀ i τ, Measurable (fun ξ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ) :=
    measurable_roundDetEMA cfg gradF_loc g_est hGrad_meas h1.meas (fun _ ↦ st)
      measurable_const measurable_const measurable_const id measurable_id
  have hu_meas : ∀ i τ, Measurable (fun ξ ↦ u ξ i τ) := fun i τ ↦
    (hGrad_meas i).comp (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i (τ - 1)).1
  have hc_bd : ∀ i : Fin m, ‖c i‖ ≤ √(d : ℝ) * G_g := fun i ↦
    norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn (h2.local_linf_le i (st.z cfg))
  have hCM_int : ∀ (i : Fin m) (k : ℕ),
      Integrable (fun ξ ↦
        ‖clientWindowVec cfg.K (fun τ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ) (c i) w k‖ ^ 2)
        ν := fun i k ↦
    integrable_clientWindowVec_sq ν hK (fun ξ τ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ)
      (hmBar_meas i) hG_nn
      (fun ξ τ _ ↦ norm_roundDetEMA_le cfg hβ₁0 hβ₁1.le st gradF_loc g_est h2 ξ i τ)
      (c i) (hc_bd i) w hϑ_linf k
  have hCU_int : ∀ (i : Fin m) (k : ℕ),
      Integrable (fun ξ ↦ ‖clientWindowVec cfg.K (u ξ i) (c i) w k‖ ^ 2) ν := fun i k ↦
    integrable_clientWindowVec_sq ν hK (fun ξ τ ↦ u ξ i τ) (hu_meas i) hG_nn
      (fun ξ τ _ ↦ norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
        (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ i (τ - 1)).x))
      (c i) (hc_bd i) w hϑ_linf k
  let A : ℕ → ℝ := fun k ↦ ∫ ξ, (1 / (m : ℝ)) * ∑ i : Fin m,
    ‖clientWindowVec cfg.K (fun τ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ) (c i) w k‖ ^ 2 ∂ν
  let B : ℕ → ℝ := fun k ↦ ∫ ξ, (1 / (m : ℝ)) * ∑ i : Fin m,
    ‖clientWindowVec cfg.K (u ξ i) (c i) w k‖ ^ 2 ∂ν
  have hA_eq : ∀ k, A k = (1 / (m : ℝ)) * ∑ i : Fin m,
      ∫ ξ, ‖clientWindowVec cfg.K (fun τ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ) (c i) w k‖ ^ 2
        ∂ν := fun k ↦ by
    dsimp only [A]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hCM_int i k]
  have hB_eq : ∀ k, B k = (1 / (m : ℝ)) * ∑ i : Fin m,
      ∫ ξ, ‖clientWindowVec cfg.K (u ξ i) (c i) w k‖ ^ 2 ∂ν := fun k ↦ by
    dsimp only [B]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hCU_int i k]
  have hA0 : A 0 = (1 / (m : ℝ)) * ∑ i : Fin m, ‖hadamard (c i) w‖ ^ 2 := by
    have hrew : (fun ξ ↦ (1 / (m : ℝ)) * ∑ i : Fin m,
        ‖clientWindowVec cfg.K (fun τ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ)
          (c i) w 0‖ ^ 2) = fun _ ↦ (1 / (m : ℝ)) * ∑ i : Fin m, ‖hadamard (c i) w‖ ^ 2 := by
      ext ξ
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact clientWindowVec_zero_norm_sq hK (roundDetEMA cfg st gradF_loc g_est ξ i) (c i) w
    dsimp only [A]
    rw [hrew, integral_const, probReal_univ, one_smul]
  have hstep : ∀ k < cfg.K, A (k + 1) ≤ cfg.β₁ * A k + (1 - cfg.β₁) * B (k + 1) := by
    intro k _
    have hm_nn : 0 ≤ 1 / (m : ℝ) := by positivity
    rw [hA_eq (k + 1), hA_eq k, hB_eq (k + 1)]
    calc
      (1 / (m : ℝ)) * ∑ i : Fin m,
          ∫ ξ, ‖clientWindowVec cfg.K (roundDetEMA cfg st gradF_loc g_est ξ i) (c i) w (k + 1)‖ ^
            2 ∂ν
        ≤ (1 / (m : ℝ)) * ∑ i : Fin m,
            (cfg.β₁ * ∫ ξ, ‖clientWindowVec cfg.K (roundDetEMA cfg st gradF_loc g_est ξ i) (c i)
                w k‖ ^ 2 ∂ν +
              (1 - cfg.β₁) * ∫ ξ, ‖clientWindowVec cfg.K (u ξ i) (c i) w (k + 1)‖ ^ 2 ∂ν) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hm_nn
          have hpt : ∀ ξ, ‖clientWindowVec cfg.K (roundDetEMA cfg st gradF_loc g_est ξ i)
                (c i) w (k + 1)‖ ^ 2 ≤
              cfg.β₁ * ‖clientWindowVec cfg.K (roundDetEMA cfg st gradF_loc g_est ξ i) (c i)
                w k‖ ^ 2 +
              (1 - cfg.β₁) * ‖clientWindowVec cfg.K (u ξ i) (c i) w (k + 1)‖ ^ 2 := fun ξ ↦ by
            dsimp only [u]
            exact norm_clientWindowVec_succ_sq_le hβ₁0 hβ₁1.le cfg.K
              (roundDetEMA cfg st gradF_loc g_est ξ i) (u ξ i)
              (roundDetEMA_zero cfg st gradF_loc g_est ξ i)
              (fun n ↦ by
                dsimp only [u]
                rw [roundDetEMA_succ, Nat.add_sub_cancel])
              (c i) w k
          have hInt1 := (hCM_int i k).const_mul cfg.β₁
          have hInt2 := (hCU_int i (k + 1)).const_mul (1 - cfg.β₁)
          have hInt_sum : Integrable (fun ξ ↦
              cfg.β₁ * ‖clientWindowVec cfg.K
                  (fun τ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ) (c i) w k‖ ^ 2 +
                (1 - cfg.β₁) * ‖clientWindowVec cfg.K (u ξ i) (c i) w (k + 1)‖ ^ 2) ν :=
            hInt1.add hInt2
          have hmono := integral_mono (hCM_int i (k + 1)) hInt_sum hpt
          rw [integral_add hInt1 hInt2, integral_const_mul, integral_const_mul] at hmono
          exact hmono
      _ = cfg.β₁ * ((1 / (m : ℝ)) * ∑ i : Fin m,
              ∫ ξ, ‖clientWindowVec cfg.K (roundDetEMA cfg st gradF_loc g_est ξ i) (c i) w k‖ ^ 2
                ∂ν) +
            (1 - cfg.β₁) * ((1 / (m : ℝ)) * ∑ i : Fin m,
              ∫ ξ, ‖clientWindowVec cfg.K (u ξ i) (c i) w (k + 1)‖ ^ 2 ∂ν) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  have hB_bound : ∀ k ∈ Finset.Icc 1 cfg.K,
      B k ≤ B_ga + (1 - (k : ℝ) / (cfg.K : ℝ)) * A 0 := by
    intro k hk
    have hk_le : k ≤ cfg.K := (Finset.mem_Icc.mp hk).2
    have hbk := expected_bk_bound μ cfg hm hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ
      hμ st hv_low hv_high hxz gradF_loc g_est hGrad_meas hLip h1 h2 hHet hGlob hη_drift hk_le
    let f1 : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
      (1 / ((m : ℝ) * (cfg.K : ℝ))) * ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k,
        ‖hadamard (u ξ i τ - c i) w‖ ^ 2
    have hf1_int : Integrable f1 ν :=
      integrable_bk_grad_diff_sum ν hm hK u hu_meas
        (fun ξ i τ ↦ norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
          (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ i (τ - 1)).x))
        c hc_bd w hϑ_linf k
    have hpt : ∀ ξ,
        (1 / (m : ℝ)) * ∑ i : Fin m, ‖clientWindowVec cfg.K (u ξ i) (c i) w k‖ ^ 2 ≤
          f1 ξ + (1 - (k : ℝ) / (cfg.K : ℝ)) * A 0 := fun ξ ↦ by
      calc
        (1 / (m : ℝ)) * ∑ i : Fin m, ‖clientWindowVec cfg.K (u ξ i) (c i) w k‖ ^ 2
          ≤ (1 / (m : ℝ)) * ∑ i : Fin m,
              ((1 / (cfg.K : ℝ)) * ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u ξ i τ - c i) w‖ ^ 2 +
                (1 - (k : ℝ) / (cfg.K : ℝ)) * ‖hadamard (c i) w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ norm_clientWindowVec_sq_le hK hk_le (u ξ i) (c i) w)
              (by positivity)
        _ = f1 ξ + (1 - (k : ℝ) / (cfg.K : ℝ)) * A 0 := by
            simp only [f1, hA0, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
    have hB_int : Integrable (fun ξ ↦
        (1 / (m : ℝ)) * ∑ i : Fin m, ‖clientWindowVec cfg.K (u ξ i) (c i) w k‖ ^ 2) ν :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hCU_int i k).const_mul _
    have hsum_int : Integrable (fun ξ ↦ f1 ξ + (1 - (k : ℝ) / (cfg.K : ℝ)) * A 0) ν :=
      hf1_int.add (integrable_const _)
    have hmono := integral_mono hB_int hsum_int hpt
    rw [integral_add hf1_int (integrable_const _), integral_const, probReal_univ, one_smul]
      at hmono
    exact hmono.trans (add_le_add_left (by dsimp only [B_ga, f1, c, w]; exact hbk) _)
  have hB_nn : 0 ≤ B_ga :=
    nonneg_B_ga cfg hK hβ₁1 hα0 hα1 hGϑ_nn hμ ‖st.g_a‖
  have hA0_nn : 0 ≤ A 0 := by
    rw [hA0]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hfinal := ak_bound_of_bk hβ₁0 hβ₁1 hK hA0_nn hB_nn B hB_bound
  have hrec := ak_recursion_le hβ₁0 A B cfg.K hstep
  have hAK_eq : A cfg.K = ∫ ξ, (1 / (m : ℝ)) * ∑ i : Fin m,
      ‖(1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
        hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg)) w‖ ^ 2
        ∂ν := by
    simp only [A, clientWindowVec_K, c]
  rw [hA0] at hrec hfinal
  rw [← hAK_eq]
  exact hrec.trans hfinal

end ExpectedWindows

end

end Papers.arxiv_2308_00522
