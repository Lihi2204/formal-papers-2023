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

public import Papers.arxiv_2308_00522.RoundExpectedWindows

import Mathlib.Tactic.Positivity

/-!
# Single-Round Noise and Deterministic-EMA Moment Bounds for FedLADA

Single-round moment and inner-product bounds over
`roundMeasure m S cfg.K μ = (uniformSubsetMeasure m S).prod (roundNoiseMeasure m cfg.K μ)`
for `arXiv:2308.00522v1`:

1. Zero-mean stochastic noise inner-product cancellation
   (`integral_roundMeasure_noise_inner_eq_zero`) and martingale variance bound
   (`integral_roundMeasure_noise_sq_le`) for `roundNoiseVec`.
2. Partial-participation first- and second-moment bounds (`uniformSubsetMeasure`) for the
   deterministic-EMA direction `roundDetEMAVec` paired with `integral_roundNoiseMeasure_r2a_le`
   and `integral_roundNoiseMeasure_r2a_client_le` (`integral_roundMeasure_mBar_inner_le` and
   `integral_roundMeasure_mBar_sq_le`).

## Main declarations

- `Papers.arxiv_2308_00522.roundNoiseVec`, `Papers.arxiv_2308_00522.roundDetEMAVec`,
  `Papers.arxiv_2308_00522.roundDetEMASqrtVec`
- `Papers.arxiv_2308_00522.integral_roundMeasure_noise_inner_eq_zero`
- `Papers.arxiv_2308_00522.integral_roundMeasure_noise_sq_le`
- `Papers.arxiv_2308_00522.integral_roundMeasure_mBar_inner_le`
- `Papers.arxiv_2308_00522.integral_roundMeasure_mBar_sq_le`

## Source correspondence

- `src/appendix.tex:225-358, 465-475, 535-580`: `R₁` and `R₂` conditional expectation bounds
  splitting `m_{i,τ}^t = (m_{i,τ}^t - \bar{m}_{i,τ}^t) + \bar{m}_{i,τ}^t`.
-/

@[expose] public section

namespace Papers.arxiv_2308_00522

open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

section MomentDefs

/-- Noise part `(1 / (|S_t| * K)) • ∑_{i ∈ S_t, τ} (m_{i,τ}^t - m̄_{i,τ}^t) ⊙ ϑ₀` of `d₀`. -/
def roundNoiseVec {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams) (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (p : RoundSample m cfg.K Ω) : EuclideanSpace ℝ (Fin d) :=
  (1 / ((p.1.card : ℝ) * (cfg.K : ℝ))) •
    ∑ i ∈ p.1, ∑ τ ∈ Finset.Icc 1 cfg.K,
      hadamard ((roundLocalRollout cfg st gradF_loc g_est p.2 i τ).m -
        roundDetEMA cfg st gradF_loc g_est p.2 i τ) (invSqrt st.v)

/-- Definitional unfolding of `roundNoiseVec`. -/
theorem roundNoiseVec_def {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (p : RoundSample m cfg.K Ω) :
    roundNoiseVec cfg st gradF_loc g_est p =
      (1 / ((p.1.card : ℝ) * (cfg.K : ℝ))) •
        ∑ i ∈ p.1, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard ((roundLocalRollout cfg st gradF_loc g_est p.2 i τ).m -
            roundDetEMA cfg st gradF_loc g_est p.2 i τ) (invSqrt st.v) := rfl

/-- Deterministic-EMA part `(1 / (|S_t| * K)) • ∑_{i ∈ S_t, τ} m̄_{i,τ}^t ⊙ ϑ₀` of `d₀`. -/
def roundDetEMAVec {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams) (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (p : RoundSample m cfg.K Ω) : EuclideanSpace ℝ (Fin d) :=
  (1 / ((p.1.card : ℝ) * (cfg.K : ℝ))) •
    ∑ i ∈ p.1, ∑ τ ∈ Finset.Icc 1 cfg.K,
      hadamard (roundDetEMA cfg st gradF_loc g_est p.2 i τ) (invSqrt st.v)

/-- Definitional unfolding of `roundDetEMAVec`. -/
theorem roundDetEMAVec_def {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (p : RoundSample m cfg.K Ω) :
    roundDetEMAVec cfg st gradF_loc g_est p =
      (1 / ((p.1.card : ℝ) * (cfg.K : ℝ))) •
        ∑ i ∈ p.1, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est p.2 i τ) (invSqrt st.v) := rfl

/-- Full-client √ϑ₀-preconditioned deterministic EMA direction `(1 / (m * K)) • ∑ m̄ ⊙ √ϑ₀`. -/
def roundDetEMASqrtVec {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams) (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) : EuclideanSpace ℝ (Fin d) :=
  (1 / ((m : ℝ) * (cfg.K : ℝ))) •
    ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
      hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (vecSqrt (invSqrt st.v))

/-- Definitional unfolding of `roundDetEMASqrtVec`. -/
theorem roundDetEMASqrtVec_def {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) :
    roundDetEMASqrtVec cfg st gradF_loc g_est ξ =
      (1 / ((m : ℝ) * (cfg.K : ℝ))) •
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (vecSqrt (invSqrt st.v)) := rfl

end MomentDefs

section Helpers

private lemma sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma beta1_div_lt_one_of_constC_pos {β₁ : ℝ} {K : ℕ} (hC : 0 < constC β₁ K) :
    β₁ / ((1 - β₁) * (K : ℝ)) < 1 := by
  rw [constC_def] at hC
  linarith

private lemma roundMeasure_probs (m S K : ℕ) (hSm : S ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (uniformSubsetMeasure m S) ∧
      IsProbabilityMeasure (roundNoiseMeasure m K μ) ∧
      IsProbabilityMeasure (roundMeasure m S K μ) :=
  ⟨isProbabilityMeasure_uniformSubsetMeasure hSm,
    isProbabilityMeasure_roundNoiseMeasure m K μ,
    isProbabilityMeasure_roundMeasure hSm μ⟩

private lemma measurable_inner {α : Type*} {d : ℕ} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ ⟪f a, g a⟫) :=
  (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp (hf.prodMk hg)

private lemma inner_hadamard_eq_inner {d : ℕ} (x y w : EuclideanSpace ℝ (Fin d)) :
    ⟪x, hadamard y w⟫ = ⟪hadamard x w, y⟫ := by
  rw [inner_eq_sum, inner_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hadamard_apply]
  ring

private lemma measurable_round_avg {d m K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (h : RoundNoise m K Ω → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hh : ∀ i τ, Measurable (fun ξ ↦ h ξ i τ)) :
    Measurable (fun p : RoundSample m K Ω ↦
      (1 / ((p.1.card : ℝ) * (K : ℝ))) •
        ∑ i ∈ p.1, ∑ τ ∈ Finset.Icc 1 K, h p.2 i τ) := by
  have hterm : ∀ i : Fin m, Measurable (fun p : RoundSample m K Ω ↦
      ∑ τ ∈ Finset.Icc 1 K, h p.2 i τ) := fun i ↦
    Finset.measurable_sum (Finset.Icc 1 K) fun τ _ ↦ (hh i τ).comp measurable_snd
  have hsum : Measurable (fun p : RoundSample m K Ω ↦
      ∑ i ∈ p.1, ∑ τ ∈ Finset.Icc 1 K, h p.2 i τ) := by
    have hrew : (fun p : RoundSample m K Ω ↦ ∑ i ∈ p.1, ∑ τ ∈ Finset.Icc 1 K, h p.2 i τ) =
        fun p ↦ ∑ i : Fin m, if i ∈ p.1 then ∑ τ ∈ Finset.Icc 1 K, h p.2 i τ else 0 := by
      funext p
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [hrew]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hmem : MeasurableSet {p : RoundSample m K Ω | i ∈ p.1} :=
      MeasurableSet.preimage
        (MeasurableSet.of_discrete : MeasurableSet {s : Finset (Fin m) | i ∈ s}) measurable_fst
    exact Measurable.ite hmem (hterm i) measurable_const
  have hcard : Measurable (fun p : RoundSample m K Ω ↦ 1 / ((p.1.card : ℝ) * (K : ℝ))) :=
    measurable_const.div
      (((Measurable.of_discrete (f := fun s : Finset (Fin m) ↦ (s.card : ℝ))).comp
        measurable_fst).mul measurable_const)
  exact hcard.smul hsum

theorem measurable_roundNoiseVec {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : FedLADAParams) (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i))) :
    Measurable (roundNoiseVec cfg st gradF_loc g_est) := by
  let f : RoundNoise m cfg.K Ω → Fin m → ℕ → EuclideanSpace ℝ (Fin d) := fun ξ i τ ↦
    hadamard ((roundLocalRollout cfg st gradF_loc g_est ξ i τ).m -
      roundDetEMA cfg st gradF_loc g_est ξ i τ) (invSqrt st.v)
  have hf : ∀ i τ, Measurable (fun ξ ↦ f ξ i τ) := fun i τ ↦ by
    have hm := (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas hGest_meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i τ).2.1
    have hmBar := measurable_roundDetEMA cfg gradF_loc g_est hGrad_meas hGest_meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i τ
    exact measurable_hadamard (hm.sub hmBar) measurable_const
  exact measurable_round_avg f hf

theorem measurable_roundDetEMAVec {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : FedLADAParams) (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i))) :
    Measurable (roundDetEMAVec cfg st gradF_loc g_est) := by
  let f : RoundNoise m cfg.K Ω → Fin m → ℕ → EuclideanSpace ℝ (Fin d) := fun ξ i τ ↦
    hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (invSqrt st.v)
  have hf : ∀ i τ, Measurable (fun ξ ↦ f ξ i τ) := fun i τ ↦ by
    have hmBar := measurable_roundDetEMA cfg gradF_loc g_est hGrad_meas hGest_meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i τ
    exact measurable_hadamard hmBar measurable_const
  exact measurable_round_avg f hf

private lemma norm_round_avg_bound {d m K : ℕ} (hK : 0 < K) (S_t : Finset (Fin m))
    (f : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i τ, ‖f i τ‖ ≤ B) :
    ‖(1 / ((S_t.card : ℝ) * (K : ℝ))) • ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 K, f i τ‖ ≤ B := by
  by_cases hS : S_t.Nonempty
  · have hS_pos : (0 : ℝ) < S_t.card := Nat.cast_pos.mpr hS.card_pos
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      1 / ((S_t.card : ℝ) * (K : ℝ)) * ‖∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 K, f i τ‖
        ≤ 1 / ((S_t.card : ℝ) * (K : ℝ)) *
            ∑ i ∈ S_t, ‖∑ τ ∈ Finset.Icc 1 K, f i τ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ 1 / ((S_t.card : ℝ) * (K : ℝ)) *
            ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 K, ‖f i τ‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _) (by positivity)
      _ ≤ 1 / ((S_t.card : ℝ) * (K : ℝ)) *
            ∑ _i ∈ S_t, ∑ _τ ∈ Finset.Icc 1 K, B :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ _ ↦ hf i τ) (by positivity)
      _ = B := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          field_simp [hS_pos.ne', hK_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [hB]

private lemma norm_hadamard_invSqrt_le {d : ℕ} {v x : EuclideanSpace ℝ (Fin d)}
    {ε_v G_g G_ϑ B : ℝ} (hε : 0 < ε_v) (hεG : ε_v ≤ G_g) (hGϑ : 1 / ε_v ≤ G_ϑ)
    (hv_low : ∀ j : Fin d, ε_v ^ 2 ≤ v j) (hv_high : ∀ j : Fin d, v j ≤ G_g ^ 2)
    (hB : 0 ≤ B) (hx : ‖x‖ ≤ B) :
    ‖hadamard x (invSqrt v)‖ ≤ B * G_ϑ := by
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hϑ_linf : linfNorm (invSqrt v) ≤ G_ϑ :=
    (fedLADALocalRollout_vartheta_bounds (st := fedLADALocalInit 0 v)
      hε hεG hv_low hv_high).2.trans hGϑ
  have hsq : ‖hadamard x (invSqrt v)‖ ^ 2 ≤ (B * G_ϑ) ^ 2 := by
    calc
      ‖hadamard x (invSqrt v)‖ ^ 2
        ≤ ‖x‖ ^ 2 * linfNorm (invSqrt v) ^ 2 := norm_hadamard_sq_le _ _
      _ ≤ B ^ 2 * G_ϑ ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx 2)
            (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ_linf 2) (sq_nonneg _) (by positivity)
      _ = (B * G_ϑ) ^ 2 := by ring
  calc
    ‖hadamard x (invSqrt v)‖ = √(‖hadamard x (invSqrt v)‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((B * G_ϑ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = B * G_ϑ := Real.sqrt_sq (mul_nonneg hB hGϑ_nn)

private lemma norm_roundLocalRollout_m_hadamard_le {d m : ℕ} {Ω : Type*}
    (cfg : FedLADAParams) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) :
    ‖hadamard (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m (invSqrt st.v)‖ ≤
      √(d : ℝ) * G_g * G_ϑ := by
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hm_linf : linfNorm (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ≤ G_g := by
    rw [roundLocalRollout_eq_fedLADALocalRollout]
    exact (linfNorm_fedLADALocalRollout_m_le cfg hβ₁0 hβ₁1 st.x st.v st.g_a _
      hG_nn τ fun s _ ↦ linfNorm_roundClientOracle_le cfg h2 ξ i s _).2
  exact norm_hadamard_invSqrt_le hε hεG hGϑ hv_low hv_high (by positivity)
    (norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn hm_linf)

private lemma norm_roundDetEMA_hadamard_le {d m : ℕ} {Ω : Type*}
    (cfg : FedLADAParams) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) :
    ‖hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (invSqrt st.v)‖ ≤
      √(d : ℝ) * G_g * G_ϑ := by
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  exact norm_hadamard_invSqrt_le hε hεG hGϑ hv_low hv_high (by positivity)
    (norm_roundDetEMA_le cfg hβ₁0 hβ₁1 st gradF_loc g_est h2 ξ i τ)

theorem norm_roundNoiseVec_le {d m : ℕ} {Ω : Type*}
    (cfg : FedLADAParams) (hK : 0 < cfg.K) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (p : RoundSample m cfg.K Ω) :
    ‖roundNoiseVec cfg st gradF_loc g_est p‖ ≤ 2 * (√(d : ℝ) * G_g * G_ϑ) := by
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  rw [roundNoiseVec_def]
  refine norm_round_avg_bound hK p.1 _ (by positivity) fun i τ ↦ ?_
  rw [hadamard_sub_left]
  have h1_le := norm_roundLocalRollout_m_hadamard_le cfg hβ₁0 hβ₁1 hε hεG hGϑ st
    hv_low hv_high gradF_loc g_est h2 p.2 i τ
  have h2_le := norm_roundDetEMA_hadamard_le cfg hβ₁0 hβ₁1 hε hεG hGϑ st
    hv_low hv_high gradF_loc g_est h2 p.2 i τ
  exact (norm_sub_le _ _).trans (by linarith)

theorem norm_roundDetEMAVec_le {d m : ℕ} {Ω : Type*}
    (cfg : FedLADAParams) (hK : 0 < cfg.K) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (p : RoundSample m cfg.K Ω) :
    ‖roundDetEMAVec cfg st gradF_loc g_est p‖ ≤ √(d : ℝ) * G_g * G_ϑ := by
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  rw [roundDetEMAVec_def]
  exact norm_round_avg_bound hK p.1 _ (by positivity) fun i τ ↦
    norm_roundDetEMA_hadamard_le cfg hβ₁0 hβ₁1 hε hεG hGϑ st hv_low hv_high
      gradF_loc g_est h2 p.2 i τ

private lemma sum_Icc_roundLocalRollout_m_sub_eq {d m : ℕ} {Ω : Type*}
    (cfg : FedLADAParams) (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) :
    (∑ τ ∈ Finset.Icc 1 cfg.K,
      ((roundLocalRollout cfg st gradF_loc g_est ξ i τ).m -
        roundDetEMA cfg st gradF_loc g_est ξ i τ)) =
      ∑ s ∈ Finset.Icc 1 cfg.K,
        (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
          (roundLocalGrad cfg st gradF_loc g_est ξ i s -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x) := by
  have hloc_eq : ∀ τ, (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m =
      (fedLADALocalRollout cfg st.x st.v st.g_a
        (roundLocalGrad cfg st gradF_loc g_est ξ i) τ).m := fun τ ↦ by
    rw [roundLocalRollout_eq_fedLADALocalRollout]
  simp_rw [hloc_eq]
  exact sum_Icc_fedLADALocalRollout_m_sub_eq cfg st.x st.v st.g_a
    (roundLocalGrad cfg st gradF_loc g_est ξ i) (roundDetEMA cfg st gradF_loc g_est ξ i)
    (fun s ↦ gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)
    (roundDetEMA_zero _ _ _ _ _ _)
    (fun n ↦ by rw [roundDetEMA_succ, Nat.add_sub_cancel]) cfg.K

private lemma norm_round_martingale_sum_le {d m : ℕ} {Ω : Type*}
    (cfg : FedLADAParams) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    {G_g : ℝ} (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (S_t : Finset (Fin m)) (ξ : RoundNoise m cfg.K Ω) :
    ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
      (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
        (roundLocalGrad cfg st gradF_loc g_est ξ i s -
          gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)‖ ≤
      (S_t.card : ℝ) * (cfg.K : ℝ) * (2 * √(d : ℝ) * G_g) := by
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hbd : ∀ i ∈ S_t, ∀ s ∈ Finset.Icc 1 cfg.K,
      ‖(1 - cfg.β₁ ^ (cfg.K - s + 1)) •
        (roundLocalGrad cfg st gradF_loc g_est ξ i s -
          gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)‖ ≤
        2 * √(d : ℝ) * G_g := fun i _ s _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, roundLocalGrad_def]
    have h0 : 0 ≤ cfg.β₁ ^ (cfg.K - s + 1) := pow_nonneg hβ₁0 _
    have h1' : cfg.β₁ ^ (cfg.K - s + 1) ≤ 1 := pow_le_one₀ hβ₁0 hβ₁1
    have hcoeff : |1 - cfg.β₁ ^ (cfg.K - s + 1)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h1_le := norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
      (linfNorm_roundClientOracle_le cfg h2 ξ i s
        (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)
    have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
      (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)
    calc
      |1 - cfg.β₁ ^ (cfg.K - s + 1)| *
          ‖roundClientOracle cfg gradF_loc g_est ξ i s
              (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x‖
        ≤ 1 * (2 * √(d : ℝ) * G_g) :=
          mul_le_mul hcoeff ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) zero_le_one
      _ = 2 * √(d : ℝ) * G_g := one_mul _
  calc
    ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K, _‖
      ≤ ∑ i ∈ S_t, ‖∑ s ∈ Finset.Icc 1 cfg.K, _‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K, ‖_‖ :=
        Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ _i ∈ S_t, ∑ _s ∈ Finset.Icc 1 cfg.K, (2 * √(d : ℝ) * G_g) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun s hs ↦ hbd i hi s hs
    _ = (S_t.card : ℝ) * (cfg.K : ℝ) * (2 * √(d : ℝ) * G_g) := by
        simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring

private lemma measurable_round_martingale_sum {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : FedLADAParams) (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (S_t : Finset (Fin m)) :
    Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
      ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
        (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
          (roundLocalGrad cfg st gradF_loc g_est ξ i s -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)‖ ^ 2) := by
  refine (Finset.measurable_sum S_t fun i _ ↦ Finset.measurable_sum (Finset.Icc 1 cfg.K)
    fun s _ ↦ ?_).norm.pow_const 2
  have h1m := measurable_roundLocalGrad cfg gradF_loc g_est hGrad_meas hGest_meas
    (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i s
  have h2m := (hGrad_meas i).comp (measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas
    hGest_meas (fun _ ↦ st) measurable_const measurable_const measurable_const
    id measurable_id i (s - 1)).1
  exact (h1m.sub h2m).const_smul (1 - cfg.β₁ ^ (cfg.K - s + 1))

private lemma linfNorm_vecSqrt_invSqrt_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    {ε_v G_g G_ϑ : ℝ} (hε : 0 < ε_v) (hεG : ε_v ≤ G_g) (hGϑ : 1 / ε_v ≤ G_ϑ)
    (hv_low : ∀ j : Fin d, ε_v ^ 2 ≤ v j) (hv_high : ∀ j : Fin d, v j ≤ G_g ^ 2) :
    linfNorm (vecSqrt (invSqrt v)) ≤ √G_ϑ := by
  have hsq : linfNorm (vecSqrt (invSqrt v)) ^ 2 ≤ G_ϑ := by
    rw [linfNorm_vecSqrt_sq (invSqrt_apply_nonneg v)]
    exact (fedLADALocalRollout_vartheta_bounds (st := fedLADALocalInit 0 v)
      hε hεG hv_low hv_high).2.trans hGϑ
  calc
    linfNorm (vecSqrt (invSqrt v)) = √(linfNorm (vecSqrt (invSqrt v)) ^ 2) :=
      (Real.sqrt_sq (linfNorm_nonneg _)).symm
    _ ≤ √G_ϑ := Real.sqrt_le_sqrt hsq

private lemma integrable_roundDetEMASqrtVec_sq {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hK : 0 < cfg.K) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    Integrable (fun ξ : RoundNoise m cfg.K Ω ↦
      ‖roundDetEMASqrtVec cfg st gradF_loc g_est ξ‖ ^ 2) (roundNoiseMeasure m cfg.K μ) := by
  have hν_prob := isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hϑ_sqrt := linfNorm_vecSqrt_invSqrt_le hε hεG hGϑ hv_low hv_high
  have hmBar_meas : ∀ i τ, Measurable (fun ξ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ) :=
    measurable_roundDetEMA cfg gradF_loc g_est hGrad_meas hGest_meas (fun _ ↦ st)
      measurable_const measurable_const measurable_const id measurable_id
  have hmeas : Measurable (roundDetEMASqrtVec cfg st gradF_loc g_est) := by
    have hfun : roundDetEMASqrtVec cfg st gradF_loc g_est =
        fun ξ : RoundNoise m cfg.K Ω ↦
          (1 / ((m : ℝ) * (cfg.K : ℝ))) • ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
            hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (vecSqrt (invSqrt st.v)) :=
      funext (roundDetEMASqrtVec_def cfg st gradF_loc g_est)
    rw [hfun]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum (Finset.Icc 1 cfg.K)
      fun τ _ ↦ measurable_hadamard (hmBar_meas i τ) measurable_const).const_smul
        (1 / ((m : ℝ) * (cfg.K : ℝ)))
  refine Integrable.of_bound (hmeas.norm.pow_const 2).aestronglyMeasurable
    ((√(d : ℝ) * G_g * √G_ϑ) ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), roundDetEMASqrtVec_def]
  have hnb : ‖(1 / (((Finset.univ : Finset (Fin m)).card : ℝ) * (cfg.K : ℝ))) •
      ∑ i ∈ (Finset.univ : Finset (Fin m)), ∑ τ ∈ Finset.Icc 1 cfg.K,
        hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (vecSqrt (invSqrt st.v))‖ ≤
      √(d : ℝ) * G_g * √G_ϑ := by
    refine norm_round_avg_bound hK Finset.univ _ (by positivity) fun i τ ↦ ?_
    have h1_le := norm_roundDetEMA_le cfg hβ₁0 hβ₁1 st gradF_loc g_est h2 ξ i τ
    have hsq : ‖hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ)
        (vecSqrt (invSqrt st.v))‖ ^ 2 ≤ (√(d : ℝ) * G_g * √G_ϑ) ^ 2 := by
      calc
        ‖hadamard _ (vecSqrt (invSqrt st.v))‖ ^ 2
          ≤ ‖roundDetEMA cfg st gradF_loc g_est ξ i τ‖ ^ 2 *
              linfNorm (vecSqrt (invSqrt st.v)) ^ 2 := norm_hadamard_sq_le _ _
        _ ≤ (√(d : ℝ) * G_g) ^ 2 * (√G_ϑ) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1_le 2)
              (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ_sqrt 2) (sq_nonneg _) (by positivity)
        _ = (√(d : ℝ) * G_g * √G_ϑ) ^ 2 := by ring
    calc
      ‖hadamard _ _‖ = √(‖hadamard _ _‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((√(d : ℝ) * G_g * √G_ϑ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √(d : ℝ) * G_g * √G_ϑ := Real.sqrt_sq (by positivity)
  simpa only [Finset.card_univ, Fintype.card_fin] using pow_le_pow_left₀ (norm_nonneg _) hnb 2

private lemma integrable_roundDetEMAClientErr {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hK : 0 < cfg.K) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    Integrable (fun ξ : RoundNoise m cfg.K Ω ↦
      (1 / (m : ℝ)) * ∑ i : Fin m,
        ‖(1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
            (vecSqrt (invSqrt st.v))‖ ^ 2) (roundNoiseMeasure m cfg.K μ) := by
  have hν_prob := isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hϑ_sqrt := linfNorm_vecSqrt_invSqrt_le hε hεG hGϑ hv_low hv_high
  have hmBar_meas : ∀ i τ, Measurable (fun ξ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ) :=
    measurable_roundDetEMA cfg gradF_loc g_est hGrad_meas hGest_meas (fun _ ↦ st)
      measurable_const measurable_const measurable_const id measurable_id
  have hmeas_i : ∀ i : Fin m, Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
      ‖(1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
        hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
          (vecSqrt (invSqrt st.v))‖ ^ 2) := fun i ↦
    ((Finset.measurable_sum (Finset.Icc 1 cfg.K) fun τ _ ↦
      measurable_hadamard ((hmBar_meas i τ).sub measurable_const) measurable_const).const_smul
        (1 / (cfg.K : ℝ))).norm.pow_const 2
  refine Integrable.of_bound
    ((Finset.measurable_sum Finset.univ fun i _ ↦ hmeas_i i).const_mul
      (1 / (m : ℝ))).aestronglyMeasurable
    ((2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have hbd_i : ∀ i : Fin m, ‖(1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
      hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
        (vecSqrt (invSqrt st.v))‖ ^ 2 ≤ (2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2 := fun i ↦ by
    have hnb : ‖(1 / (({i} : Finset (Fin m)).card * (cfg.K : ℝ))) •
        ∑ j ∈ ({i} : Finset (Fin m)), ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ j τ - gradF_loc j (st.z cfg))
            (vecSqrt (invSqrt st.v))‖ ≤ 2 * √(d : ℝ) * G_g * √G_ϑ := by
      refine norm_round_avg_bound hK {i} _ (by positivity) fun j τ ↦ ?_
      have h1_le := norm_roundDetEMA_le cfg hβ₁0 hβ₁1 st gradF_loc g_est h2 ξ j τ
      have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn (h2.local_linf_le j (st.z cfg))
      have hsq : ‖hadamard (roundDetEMA cfg st gradF_loc g_est ξ j τ - gradF_loc j (st.z cfg))
          (vecSqrt (invSqrt st.v))‖ ^ 2 ≤ (2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2 := by
        calc
          ‖hadamard _ (vecSqrt (invSqrt st.v))‖ ^ 2
            ≤ ‖roundDetEMA cfg st gradF_loc g_est ξ j τ - gradF_loc j (st.z cfg)‖ ^ 2 *
                linfNorm (vecSqrt (invSqrt st.v)) ^ 2 := norm_hadamard_sq_le _ _
          _ ≤ (2 * √(d : ℝ) * G_g) ^ 2 * (√G_ϑ) ^ 2 :=
              mul_le_mul
                (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
                (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ_sqrt 2) (sq_nonneg _) (by positivity)
          _ = (2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2 := by ring
      calc
        ‖hadamard _ _‖ = √(‖hadamard _ _‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √((2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * √(d : ℝ) * G_g * √G_ϑ := Real.sqrt_sq (by positivity)
    simp only [Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_singleton] at hnb
    exact pow_le_pow_left₀ (norm_nonneg _) hnb 2
  calc
    (1 / (m : ℝ)) * ∑ i : Fin m, ‖_‖ ^ 2
      ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, (2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbd_i i) (by positivity)
    _ = (2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2 := by simp [inv_mul_cancel_left₀ hm_pos.ne']

end Helpers

section RoundMoments

/-- Zero-mean cancellation of the stochastic noise inner product over `roundMeasure`:
`∫ p, ⟪∇F(z^t), -η_eff • roundNoiseVec p⟫ ∂roundMeasure = 0`. -/
theorem integral_roundMeasure_noise_inner_eq_zero {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hSm : S ≤ m) (hK : 0 < cfg.K) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    {G_g G_ϑ σ_l : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (η_eff : ℝ) (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    ∫ p : RoundSample m cfg.K Ω,
        ⟪globalGrad gradF_loc (st.z cfg),
          -(η_eff • roundNoiseVec cfg st gradF_loc g_est p)⟫
        ∂roundMeasure m S cfg.K μ = 0 := by
  have ⟨hUS_prob, hν_prob, hrm_prob⟩ := roundMeasure_probs m S cfg.K hSm μ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hmeas_d : Measurable (roundNoiseVec cfg st gradF_loc g_est) :=
    measurable_roundNoiseVec cfg st gradF_loc g_est hGrad_meas h1.meas
  have hmeas_int : Measurable (fun p : RoundSample m cfg.K Ω ↦
      ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • roundNoiseVec cfg st gradF_loc g_est p)⟫) :=
    measurable_inner measurable_const (hmeas_d.const_smul η_eff).neg
  have hbound : ∀ p : RoundSample m cfg.K Ω,
      ‖⟪globalGrad gradF_loc (st.z cfg), -(η_eff • roundNoiseVec cfg st gradF_loc g_est p)⟫‖ ≤
        ‖globalGrad gradF_loc (st.z cfg)‖ * (|η_eff| * (2 * (√(d : ℝ) * G_g * G_ϑ))) := by
    intro p
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_roundNoiseVec_le cfg hK hβ₁0 hβ₁1 hε hεG hGϑ st hv_low hv_high gradF_loc g_est h2 p)
      (abs_nonneg _)
  have hInt : Integrable (fun p : RoundSample m cfg.K Ω ↦
      ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • roundNoiseVec cfg st gradF_loc g_est p)⟫)
      (roundMeasure m S cfg.K μ) :=
    Integrable.of_bound hmeas_int.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  rw [roundMeasure_def, integral_prod _ hInt]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun S_t ↦ ?_)
  have hdiff_eq : ∀ ξ : RoundNoise m cfg.K Ω,
      ⟪globalGrad gradF_loc (st.z cfg),
          -(η_eff • roundNoiseVec cfg st gradF_loc g_est (S_t, ξ))⟫ =
        ∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
          ⟪((-η_eff * (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁ ^ (cfg.K - s + 1))) •
              hadamard (globalGrad gradF_loc (st.z cfg)) (invSqrt st.v)),
            roundLocalGrad cfg st gradF_loc g_est ξ i s -
              gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x⟫ := by
    intro ξ
    rw [roundNoiseVec_def, inner_neg_right, inner_smul_right, inner_smul_right, inner_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_hadamard, sum_Icc_roundLocalRollout_m_sub_eq, inner_hadamard_eq_inner,
      inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [real_inner_smul_right, real_inner_smul_left]
    ring
  simp_rw [hdiff_eq]
  have hint_term : ∀ i ∈ S_t, ∀ s ∈ Finset.Icc 1 cfg.K,
      Integrable (fun ξ : RoundNoise m cfg.K Ω ↦
        ⟪((-η_eff * (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁ ^ (cfg.K - s + 1))) •
            hadamard (globalGrad gradF_loc (st.z cfg)) (invSqrt st.v)),
          roundLocalGrad cfg st gradF_loc g_est ξ i s -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x⟫)
        (roundNoiseMeasure m cfg.K μ) := by
    intro i _ s _
    have hmeas_g := measurable_roundLocalGrad cfg gradF_loc g_est hGrad_meas h1.meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i s
    have hmeas_loc := measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas h1.meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const id measurable_id i (s - 1)
    have hmeas_term : Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
        ⟪((-η_eff * (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁ ^ (cfg.K - s + 1))) •
            hadamard (globalGrad gradF_loc (st.z cfg)) (invSqrt st.v)),
          roundLocalGrad cfg st gradF_loc g_est ξ i s -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x⟫) :=
      measurable_inner measurable_const (hmeas_g.sub ((hGrad_meas i).comp hmeas_loc.1))
    refine Integrable.of_bound hmeas_term.aestronglyMeasurable
      (‖((-η_eff * (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁ ^ (cfg.K - s + 1))) •
          hadamard (globalGrad gradF_loc (st.z cfg)) (invSqrt st.v))‖ * (2 * √(d : ℝ) * G_g))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [roundLocalGrad_def]
    have h1_le := norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
      (linfNorm_roundClientOracle_le cfg h2 ξ i s
        (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)
    have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn
      (h2.local_linf_le i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)
    exact (norm_sub_le _ _).trans (by linarith)
  rw [integral_finsetSum S_t fun i hi ↦
      integrable_finsetSum (Finset.Icc 1 cfg.K) fun s hs ↦ hint_term i hi s hs]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [integral_finsetSum (Finset.Icc 1 cfg.K) fun s hs ↦ hint_term i hi s hs]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hsK : s ≤ cfg.K := (Finset.mem_Icc.mp hs).2
  let r : Fin cfg.K := ⟨s - 1, by omega⟩
  let idx : Fin m × Fin cfg.K := (i, r)
  have hgrad_eq : ∀ ξ : RoundNoise m cfg.K Ω,
      roundLocalGrad cfg st gradF_loc g_est ξ i s =
        g_est i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x (ξ idx) := fun ξ ↦ by
    rw [roundLocalGrad_def]
    exact roundClientOracle_apply_of_mem cfg gradF_loc g_est ξ i hs1 hsK _
  simp_rw [hgrad_eq]
  have hInt_upd : Integrable (fun ξ : RoundNoise m cfg.K Ω ↦
      ⟪((-η_eff * (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) * (1 - cfg.β₁ ^ (cfg.K - s + 1))) •
          hadamard (globalGrad gradF_loc (st.z cfg)) (invSqrt st.v)),
        g_est i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x (ξ idx) -
          gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x⟫)
      (roundNoiseMeasure m cfg.K μ) := by
    simpa only [← hgrad_eq] using hint_term i hi s hs
  exact integral_pi_update_inner_eq_zero (fun _ ↦ μ) idx _ _ (g_est i) (gradF_loc i)
    (fun _ _ ↦ rfl)
    (fun ξ x ↦ congrArg FedLADALocalState.x
      (roundLocalRollout_update_eq_of_le cfg st gradF_loc g_est ξ i i r x (Or.inr (Nat.le_refl _))))
    hInt_upd (h1.integrable i) (h1.unbiased i)

/-- Single-round variance bound on `roundNoiseVec`:
`∫ p, ‖roundNoiseVec p‖^2 ∂roundMeasure ≤ G_ϑ^2 * σ_l^2 / (S * K)`. -/
theorem integral_roundMeasure_noise_sq_le {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    {G_g G_ϑ σ_l : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    ∫ p : RoundSample m cfg.K Ω,
        ‖roundNoiseVec cfg st gradF_loc g_est p‖ ^ 2 ∂roundMeasure m S cfg.K μ ≤
      G_ϑ ^ 2 * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) := by
  have ⟨hUS_prob, hν_prob, hrm_prob⟩ := roundMeasure_probs m S cfg.K hSm μ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hK_pos : (0 : ℝ) < cfg.K := Nat.cast_pos.mpr hK
  have hmeas_d : Measurable (roundNoiseVec cfg st gradF_loc g_est) :=
    measurable_roundNoiseVec cfg st gradF_loc g_est hGrad_meas h1.meas
  have hInt : Integrable (fun p : RoundSample m cfg.K Ω ↦
      ‖roundNoiseVec cfg st gradF_loc g_est p‖ ^ 2) (roundMeasure m S cfg.K μ) := by
    refine Integrable.of_bound (hmeas_d.norm.pow_const 2).aestronglyMeasurable
      ((2 * (√(d : ℝ) * G_g * G_ϑ)) ^ 2) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_roundNoiseVec_le cfg hK hβ₁0 hβ₁1 hε hεG hGϑ st hv_low hv_high gradF_loc g_est h2 p)
      2
  rw [roundMeasure_def, integral_prod _ hInt]
  have hϑ₀_linf : linfNorm (invSqrt st.v) ≤ G_ϑ :=
    (fedLADALocalRollout_vartheta_bounds (st := fedLADALocalInit st.x st.v)
      hε hεG hv_low hv_high).2.trans hGϑ
  have hae_le : ∀ᵐ S_t ∂uniformSubsetMeasure m S,
      (∫ ξ, ‖roundNoiseVec cfg st gradF_loc g_est (S_t, ξ)‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ) ≤
        G_ϑ ^ 2 * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) := by
    refine (ae_card_uniformSubsetMeasure m S).mono fun S_t hcard ↦ ?_
    let f_mart : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
      ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
        (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
          (roundLocalGrad cfg st gradF_loc g_est ξ i s -
            gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)‖ ^ 2
    have hpt : ∀ ξ : RoundNoise m cfg.K Ω,
        ‖roundNoiseVec cfg st gradF_loc g_est (S_t, ξ)‖ ^ 2 ≤
          G_ϑ ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) ^ 2 * f_mart ξ := by
      intro ξ
      have hin : (∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard ((roundLocalRollout cfg st gradF_loc g_est ξ i τ).m -
            roundDetEMA cfg st gradF_loc g_est ξ i τ) (invSqrt st.v)) =
          ∑ i ∈ S_t, hadamard (∑ s ∈ Finset.Icc 1 cfg.K,
            (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
              (roundLocalGrad cfg st gradF_loc g_est ξ i s -
                gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x))
            (invSqrt st.v) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_hadamard, sum_Icc_roundLocalRollout_m_sub_eq]
      have heq : roundNoiseVec cfg st gradF_loc g_est (S_t, ξ) =
          hadamard ((1 / ((S : ℝ) * (cfg.K : ℝ))) •
            ∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
              (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
                (roundLocalGrad cfg st gradF_loc g_est ξ i s -
                  gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x))
            (invSqrt st.v) := by
        rw [roundNoiseVec_def, hcard, hin, sum_hadamard, hadamard_smul_left]
      rw [heq]
      have hsq1 : ‖(1 / ((S : ℝ) * (cfg.K : ℝ))) •
          ∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
            (1 - cfg.β₁ ^ (cfg.K - s + 1)) •
              (roundLocalGrad cfg st gradF_loc g_est ξ i s -
                gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i (s - 1)).x)‖ ^ 2 =
          (1 / ((S : ℝ) * (cfg.K : ℝ))) ^ 2 * f_mart ξ := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      calc
        ‖hadamard ((1 / ((S : ℝ) * (cfg.K : ℝ))) • _) (invSqrt st.v)‖ ^ 2
          ≤ ‖(1 / ((S : ℝ) * (cfg.K : ℝ))) • _‖ ^ 2 * linfNorm (invSqrt st.v) ^ 2 :=
            norm_hadamard_sq_le _ _
        _ ≤ ((1 / ((S : ℝ) * (cfg.K : ℝ))) ^ 2 * f_mart ξ) * G_ϑ ^ 2 := by
            rw [hsq1]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ₀_linf 2) (by positivity)
        _ = G_ϑ ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) ^ 2 * f_mart ξ := by ring
    have hmart_meas := measurable_round_martingale_sum cfg st gradF_loc g_est hGrad_meas h1.meas S_t
    have hmart_int : Integrable f_mart (roundNoiseMeasure m cfg.K μ) := by
      refine Integrable.of_bound hmart_meas.aestronglyMeasurable
        (((S_t.card : ℝ) * (cfg.K : ℝ) * (2 * √(d : ℝ) * G_g)) ^ 2)
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_round_martingale_sum_le cfg hβ₁0 hβ₁1 st gradF_loc g_est h2 S_t ξ) 2
    have hξ_int : Integrable (fun ξ ↦ ‖roundNoiseVec cfg st gradF_loc g_est (S_t, ξ)‖ ^ 2)
        (roundNoiseMeasure m cfg.K μ) := by
      refine Integrable.of_bound
        ((hmeas_d.comp (measurable_const.prodMk measurable_id)).norm.pow_const
          2).aestronglyMeasurable
        ((2 * (√(d : ℝ) * G_g * G_ϑ)) ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_roundNoiseVec_le cfg hK hβ₁0 hβ₁1 hε hεG hGϑ st hv_low hv_high
          gradF_loc g_est h2 (S_t, ξ))
        2
    have hInt_rhs : Integrable (fun ξ ↦ G_ϑ ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) ^ 2 * f_mart ξ)
        (roundNoiseMeasure m cfg.K μ) :=
      hmart_int.const_mul _
    have hmono' := integral_mono hξ_int hInt_rhs hpt
    rw [integral_const_mul] at hmono'
    have hmart := integral_roundNoiseMeasure_martingale_variance_le μ cfg hβ₁0 hβ₁1 st S_t
      hGrad_meas h1 h2
    rw [hcard] at hmart
    have hcoeff : 0 ≤ G_ϑ ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) ^ 2 := by positivity
    calc
      ∫ ξ, ‖roundNoiseVec cfg st gradF_loc g_est (S_t, ξ)‖ ^ 2 ∂roundNoiseMeasure m cfg.K μ
        ≤ G_ϑ ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) ^ 2 *
            ∫ ξ, f_mart ξ ∂roundNoiseMeasure m cfg.K μ := hmono'
      _ ≤ G_ϑ ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) ^ 2 * ((S : ℝ) * (cfg.K : ℝ) * σ_l ^ 2) :=
          mul_le_mul_of_nonneg_left hmart hcoeff
      _ = G_ϑ ^ 2 * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) := by
          field_simp [hS_pos.ne', hK_pos.ne']
  have houter := integral_mono_ae hInt.integral_prod_left (integrable_const _) hae_le
  rwa [integral_const, probReal_univ, one_smul] at houter

/-- Deterministic-EMA inner product bound over `roundMeasure`:
`∫ p, ⟪∇F(z^t), -η_eff • roundDetEMAVec p⟫ ∂roundMeasure` reduces via `uniformSubsetMeasure`
expectation and `r2_inner_decomposition` + `integral_roundNoiseMeasure_r2a_le`. -/
theorem integral_roundMeasure_mBar_inner_le {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    {η_eff : ℝ} (hη : 0 ≤ η_eff)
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
    ∫ p : RoundSample m cfg.K Ω,
        ⟪globalGrad gradF_loc (st.z cfg),
          -(η_eff • roundDetEMAVec cfg st gradF_loc g_est p)⟫ ∂roundMeasure m S cfg.K μ ≤
      -(η_eff * constC cfg.β₁ cfg.K) *
          ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt (invSqrt st.v))‖ ^ 2 +
        (η_eff / 2) * roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u -
        (η_eff / 2) * ∫ ξ, ‖roundDetEMASqrtVec cfg st gradF_loc g_est ξ‖ ^ 2
          ∂roundNoiseMeasure m cfg.K μ := by
  have ⟨hUS_prob, hν_prob, hrm_prob⟩ := roundMeasure_probs m S cfg.K hSm μ
  have hUS_fin : IsFiniteMeasure (uniformSubsetMeasure m S) :=
    isFiniteMeasure_uniformSubsetMeasure m S
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hmeas_d : Measurable (roundDetEMAVec cfg st gradF_loc g_est) :=
    measurable_roundDetEMAVec cfg st gradF_loc g_est hGrad_meas h1.meas
  have hmeas_int : Measurable (fun p : RoundSample m cfg.K Ω ↦
      ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • roundDetEMAVec cfg st gradF_loc g_est p)⟫) :=
    measurable_inner measurable_const (hmeas_d.const_smul η_eff).neg
  have hInt : Integrable (fun p : RoundSample m cfg.K Ω ↦
      ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • roundDetEMAVec cfg st gradF_loc g_est p)⟫)
      (roundMeasure m S cfg.K μ) := by
    refine Integrable.of_bound hmeas_int.aestronglyMeasurable
      (‖globalGrad gradF_loc (st.z cfg)‖ * (|η_eff| * (√(d : ℝ) * G_g * G_ϑ)))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_roundDetEMAVec_le cfg hK hβ₁0 hβ₁1.le hε hεG hGϑ st hv_low hv_high
        gradF_loc g_est h2 p)
      (abs_nonneg _)
  rw [roundMeasure_def, integral_prod_symm _ hInt]
  let u_bar := fun (ξ : RoundNoise m cfg.K Ω) (i : Fin m) ↦
    (1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
      hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (invSqrt st.v)
  have hd_eq : ∀ (S_t : Finset (Fin m)) (ξ : RoundNoise m cfg.K Ω),
      roundDetEMAVec cfg st gradF_loc g_est (S_t, ξ) = serverAverage S_t (u_bar ξ) := fun S_t ξ ↦ by
    ext j
    rw [roundDetEMAVec_def, serverAverage_def]
    simp only [PiLp.smul_apply, smul_eq_mul, sum_apply, u_bar, ← Finset.mul_sum]
    ring
  have hS_eval : ∀ ξ : RoundNoise m cfg.K Ω,
      (∫ S_t, ⟪globalGrad gradF_loc (st.z cfg),
          -(η_eff • roundDetEMAVec cfg st gradF_loc g_est (S_t, ξ))⟫
          ∂uniformSubsetMeasure m S) =
        ⟪globalGrad gradF_loc (st.z cfg),
          -(η_eff • ((1 / ((m : ℝ) * (cfg.K : ℝ))) •
            ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
              hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (invSqrt st.v)))⟫ := fun ξ ↦ by
    simp_rw [hd_eq _ ξ]
    let T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (-η_eff) • innerSL ℝ (globalGrad gradF_loc (st.z cfg))
    have hT_int : Integrable (fun S_t : Finset (Fin m) ↦ serverAverage S_t (u_bar ξ))
        (uniformSubsetMeasure m S) :=
      @Integrable.of_finite _ _ _ _ _ _ _ hUS_fin _
    have hcomm := T.integral_comp_comm hT_int
    have hT_apply : ∀ v, T v = ⟪globalGrad gradF_loc (st.z cfg), -(η_eff • v)⟫ := fun v ↦ by
      change (-η_eff) * ⟪globalGrad gradF_loc (st.z cfg), v⟫ = _
      rw [inner_neg_right, inner_smul_right]
      ring
    simp_rw [← hT_apply]
    rw [hcomm, integral_uniformSubsetMeasure_serverAverage hS hSm (u_bar ξ), serverAverage_univ]
    have heq : (1 / (m : ℝ)) • ∑ i : Fin m, u_bar ξ i =
        (1 / ((m : ℝ) * (cfg.K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
            hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (invSqrt st.v) := by
      ext j
      simp only [u_bar, PiLp.smul_apply, smul_eq_mul, sum_apply, ← Finset.mul_sum]
      ring
    rw [heq]
  simp_rw [hS_eval]
  let ν := roundNoiseMeasure m cfg.K μ
  have hmBar_meas : ∀ i τ, Measurable (fun ξ ↦ roundDetEMA cfg st gradF_loc g_est ξ i τ) :=
    measurable_roundDetEMA cfg gradF_loc g_est hGrad_meas h1.meas (fun _ ↦ st)
      measurable_const measurable_const measurable_const id measurable_id
  let f_r2a : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
    ‖(1 / ((m : ℝ) * (cfg.K : ℝ))) • ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
      hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
        (vecSqrt (invSqrt st.v))‖ ^ 2
  let f0 : RoundNoise m cfg.K Ω → ℝ := fun _ ↦
    -(η_eff / 2) * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt (invSqrt st.v))‖ ^ 2
  let f1 : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦ (η_eff / 2) * f_r2a ξ
  let f2 : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
    (η_eff / 2) * ‖roundDetEMASqrtVec cfg st gradF_loc g_est ξ‖ ^ 2
  have hsplit : ∀ ξ : RoundNoise m cfg.K Ω,
      ⟪globalGrad gradF_loc (st.z cfg),
          -(η_eff • ((1 / ((m : ℝ) * (cfg.K : ℝ))) •
            ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
              hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (invSqrt st.v)))⟫ =
        f0 ξ + f1 ξ - f2 ξ := fun ξ ↦ by
    dsimp only [f0, f1, f2, f_r2a]
    rw [roundDetEMASqrtVec_def, ← neg_smul]
    exact r2_inner_decomposition hm hK η_eff gradF_loc (st.z cfg)
      (roundDetEMA cfg st gradF_loc g_est ξ) (invSqrt_apply_nonneg st.v)
  simp_rw [hsplit]
  have hϑ_sqrt := linfNorm_vecSqrt_invSqrt_le hε hεG hGϑ hv_low hv_high
  have hf_r2a_int : Integrable f_r2a ν := by
    have hmeas : Measurable (fun ξ : RoundNoise m cfg.K Ω ↦
        (1 / ((m : ℝ) * (cfg.K : ℝ))) • ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
            (vecSqrt (invSqrt st.v))) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum (Finset.Icc 1 cfg.K)
        fun τ _ ↦ measurable_hadamard ((hmBar_meas i τ).sub measurable_const)
          measurable_const).const_smul (1 / ((m : ℝ) * (cfg.K : ℝ)))
    refine Integrable.of_bound (hmeas.norm.pow_const 2).aestronglyMeasurable
      ((2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnb : ‖(1 / (((Finset.univ : Finset (Fin m)).card : ℝ) * (cfg.K : ℝ))) •
        ∑ i ∈ (Finset.univ : Finset (Fin m)), ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
            (vecSqrt (invSqrt st.v))‖ ≤ 2 * √(d : ℝ) * G_g * √G_ϑ := by
      refine norm_round_avg_bound hK Finset.univ _ (by positivity) fun i τ ↦ ?_
      have h1_le := norm_roundDetEMA_le cfg hβ₁0 hβ₁1.le st gradF_loc g_est h2 ξ i τ
      have h2_le := norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn (h2.local_linf_le i (st.z cfg))
      have hsq : ‖hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
          (vecSqrt (invSqrt st.v))‖ ^ 2 ≤ (2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2 := by
        calc
          ‖hadamard _ (vecSqrt (invSqrt st.v))‖ ^ 2
            ≤ ‖roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg)‖ ^ 2 *
                linfNorm (vecSqrt (invSqrt st.v)) ^ 2 := norm_hadamard_sq_le _ _
          _ ≤ (2 * √(d : ℝ) * G_g) ^ 2 * (√G_ϑ) ^ 2 :=
              mul_le_mul
                (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
                (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ_sqrt 2) (sq_nonneg _) (by positivity)
          _ = (2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2 := by ring
      calc
        ‖hadamard _ _‖ = √(‖hadamard _ _‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √((2 * √(d : ℝ) * G_g * √G_ϑ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * √(d : ℝ) * G_g * √G_ϑ := Real.sqrt_sq (by positivity)
    simpa only [Finset.card_univ, Fintype.card_fin] using pow_le_pow_left₀ (norm_nonneg _) hnb 2
  have hf_dBar_int := integrable_roundDetEMASqrtVec_sq μ cfg hK hβ₁0 hβ₁1.le
    hε hεG hGϑ st hv_low hv_high gradF_loc g_est hGrad_meas h1.meas h2
  have hc_int : Integrable f0 ν := integrable_const _
  have h1_int : Integrable f1 ν := hf_r2a_int.const_mul _
  have h2_int : Integrable f2 ν := hf_dBar_int.const_mul _
  have hf01 : Integrable (fun ξ ↦ f0 ξ + f1 ξ) ν := hc_int.add h1_int
  rw [integral_sub hf01 h2_int, integral_add hc_int h1_int]
  dsimp only [f0, f1, f2]
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  have hr2a := integral_roundNoiseMeasure_r2a_le μ cfg hm hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1
    hε hεG hGϑ hμ st hv_low hv_high hxz gradF_loc g_est hGrad_meas hLip h1 h2 hHet hGlob
    hη_drift
  have hC_eq : -(η_eff / 2) + (η_eff / 2) * (cfg.β₁ / ((1 - cfg.β₁) * (cfg.K : ℝ))) =
      -(η_eff * constC cfg.β₁ cfg.K) := by
    rw [constC_def]; ring
  nlinarith [mul_le_mul_of_nonneg_left hr2a (by positivity : 0 ≤ η_eff / 2)]

/-- Partial-participation second-moment bound on `roundDetEMAVec` over `roundMeasure`:
splits into `G_ϑ * 𝔼‖roundDetEMASqrtVec‖^2` plus the `partialRatio m S` heterogeneity and
client-drift residual bounded by `integral_roundNoiseMeasure_r2a_client_le`. -/
theorem integral_roundMeasure_mBar_sq_le {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1) (hC : 0 < constC cfg.β₁ cfg.K)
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
    ∫ p : RoundSample m cfg.K Ω,
        ‖roundDetEMAVec cfg st gradF_loc g_est p‖ ^ 2 ∂roundMeasure m S cfg.K μ ≤
      G_ϑ * (∫ ξ, ‖roundDetEMASqrtVec cfg st gradF_loc g_est ξ‖ ^ 2
          ∂roundNoiseMeasure m cfg.K μ) +
        partialRatio m S * (3 * G_ϑ * roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u +
          9 * G_ϑ ^ 2 * σ_g ^ 2 +
          9 * G_ϑ * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt (invSqrt st.v))‖ ^ 2) := by
  have ⟨hUS_prob, hν_prob, hrm_prob⟩ := roundMeasure_probs m S cfg.K hSm μ
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmeas_d : Measurable (roundDetEMAVec cfg st gradF_loc g_est) :=
    measurable_roundDetEMAVec cfg st gradF_loc g_est hGrad_meas h1.meas
  have hInt : Integrable (fun p : RoundSample m cfg.K Ω ↦
      ‖roundDetEMAVec cfg st gradF_loc g_est p‖ ^ 2) (roundMeasure m S cfg.K μ) := by
    refine Integrable.of_bound (hmeas_d.norm.pow_const 2).aestronglyMeasurable
      ((√(d : ℝ) * G_g * G_ϑ) ^ 2) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_roundDetEMAVec_le cfg hK hβ₁0 hβ₁1.le hε hεG hGϑ st hv_low hv_high
        gradF_loc g_est h2 p)
      2
  rw [roundMeasure_def, integral_prod_symm _ hInt]
  let ϑ₀ := invSqrt st.v
  let u_bar := fun (ξ : RoundNoise m cfg.K Ω) (i : Fin m) ↦
    (1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
      hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀
  have hd_eq : ∀ (S_t : Finset (Fin m)) (ξ : RoundNoise m cfg.K Ω),
      roundDetEMAVec cfg st gradF_loc g_est (S_t, ξ) = serverAverage S_t (u_bar ξ) := fun S_t ξ ↦ by
    ext j
    rw [roundDetEMAVec_def, serverAverage_def]
    simp only [PiLp.smul_apply, smul_eq_mul, sum_apply, u_bar, ← Finset.mul_sum]
    ring
  simp_rw [hd_eq]
  have hϑ₀_nn : ∀ j, 0 ≤ ϑ₀ j := invSqrt_apply_nonneg st.v
  have hϑ₀_linf : linfNorm ϑ₀ ≤ G_ϑ :=
    (fedLADALocalRollout_vartheta_bounds (st := fedLADALocalInit st.x st.v)
      hε hεG hv_low hv_high).2.trans hGϑ
  let err_c : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
    (1 / (m : ℝ)) * ∑ i : Fin m,
      ‖(1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
        hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
          (vecSqrt ϑ₀)‖ ^ 2
  let dBar_sq : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦
    ‖roundDetEMASqrtVec cfg st gradF_loc g_est ξ‖ ^ 2
  have hpt_ξ : ∀ ξ : RoundNoise m cfg.K Ω,
      ∫ S_t, ‖serverAverage S_t (u_bar ξ)‖ ^ 2 ∂uniformSubsetMeasure m S ≤
        G_ϑ * dBar_sq ξ +
          partialRatio m S * (3 * G_ϑ * err_c ξ + 3 * G_ϑ ^ 2 * σ_g ^ 2 +
            3 * G_ϑ * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2) := by
    intro ξ
    have hS_bd := integral_uniformSubsetMeasure_norm_serverAverage_sq_le hS hSm (u_bar ξ)
    have huniv_eq : serverAverage Finset.univ (u_bar ξ) =
        hadamard ((1 / ((m : ℝ) * (cfg.K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
            roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀ := by
      rw [serverAverage_univ]
      ext j
      simp only [u_bar, PiLp.smul_apply, smul_eq_mul, sum_apply, hadamard_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    have huniv_le : ‖serverAverage Finset.univ (u_bar ξ)‖ ^ 2 ≤ G_ϑ * dBar_sq ξ := by
      rw [huniv_eq]
      have hdir :
          hadamard ((1 / ((m : ℝ) * (cfg.K : ℝ))) •
              ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 cfg.K,
                roundDetEMA cfg st gradF_loc g_est ξ i τ) (vecSqrt ϑ₀) =
            roundDetEMASqrtVec cfg st gradF_loc g_est ξ := by
        rw [roundDetEMASqrtVec_def]
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, sum_apply, hadamard_apply,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
      refine (norm_hadamard_sq_le_vecSqrt hϑ₀_nn hϑ₀_linf).trans_eq ?_
      rw [hdir]
    have hi_le : ∀ i : Fin m,
        ‖u_bar ξ i‖ ^ 2 ≤
          G_ϑ * (3 * ‖(1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
              hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
                (vecSqrt ϑ₀)‖ ^ 2 +
            3 * G_ϑ * σ_g ^ 2 +
            3 * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2) := by
      intro i
      have ui_eq : u_bar ξ i =
          hadamard ((1 / (cfg.K : ℝ)) •
            ∑ τ ∈ Finset.Icc 1 cfg.K, roundDetEMA cfg st gradF_loc g_est ξ i τ) ϑ₀ := by
        ext j
        simp only [u_bar, PiLp.smul_apply, smul_eq_mul, sum_apply, hadamard_apply,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ ↦ by ring
      have hsqrt_le : ‖u_bar ξ i‖ ^ 2 ≤
          G_ϑ * ‖(1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
            hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (vecSqrt ϑ₀)‖ ^ 2 := by
        rw [ui_eq]
        have hdir :
            hadamard ((1 / (cfg.K : ℝ)) •
                ∑ τ ∈ Finset.Icc 1 cfg.K, roundDetEMA cfg st gradF_loc g_est ξ i τ) (vecSqrt ϑ₀) =
              (1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
                hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (vecSqrt ϑ₀) := by
          ext j
          simp only [PiLp.smul_apply, smul_eq_mul, sum_apply, hadamard_apply,
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ by ring
        refine (norm_hadamard_sq_le_vecSqrt hϑ₀_nn hϑ₀_linf).trans_eq ?_
        rw [hdir]
      have hK_ne : (cfg.K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
      have hsplit_i :
          (1 / (cfg.K : ℝ)) •
              ∑ τ ∈ Finset.Icc 1 cfg.K,
                hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ) (vecSqrt ϑ₀) =
            ((1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
              hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
                (vecSqrt ϑ₀)) +
            hadamard (gradF_loc i (st.z cfg) - globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀) +
            hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀) := by
        ext j
        have hsub :
            (∑ τ ∈ Finset.Icc 1 cfg.K,
              (roundDetEMA cfg st gradF_loc g_est ξ i τ j - gradF_loc i (st.z cfg) j) *
                (vecSqrt ϑ₀) j) =
              (∑ τ ∈ Finset.Icc 1 cfg.K,
                roundDetEMA cfg st gradF_loc g_est ξ i τ j * (vecSqrt ϑ₀) j) -
                (cfg.K : ℝ) * (gradF_loc i (st.z cfg) j * (vecSqrt ϑ₀) j) := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_apply, hadamard_apply,
          PiLp.sub_apply]
        rw [hsub]
        field_simp [hK_ne]
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      have h3 := norm_add_three_sq_le
        ((1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
            (vecSqrt ϑ₀))
        (hadamard (gradF_loc i (st.z cfg) - globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀))
        (hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀))
      rw [← hsplit_i] at h3
      have hhet_had :
          ‖hadamard (gradF_loc i (st.z cfg) - globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 ≤
            G_ϑ * σ_g ^ 2 :=
        (norm_hadamard_vecSqrt_sq_le hϑ₀_nn hϑ₀_linf).trans
          (mul_le_mul_of_nonneg_left (hHet.heterogeneity_le i (st.z cfg)) hGϑ_nn)
      refine hsqrt_le.trans (mul_le_mul_of_nonneg_left ?_ hGϑ_nn)
      linarith
    have hsum_i :
        (1 / (m : ℝ)) * ∑ i : Fin m, ‖u_bar ξ i‖ ^ 2 ≤
          3 * G_ϑ * err_c ξ + 3 * G_ϑ ^ 2 * σ_g ^ 2 +
            3 * G_ϑ * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 := by
      calc
        (1 / (m : ℝ)) * ∑ i : Fin m, ‖u_bar ξ i‖ ^ 2
          ≤ (1 / (m : ℝ)) * ∑ i : Fin m,
              (G_ϑ * (3 * ‖(1 / (cfg.K : ℝ)) • ∑ τ ∈ Finset.Icc 1 cfg.K,
                  hadamard (roundDetEMA cfg st gradF_loc g_est ξ i τ - gradF_loc i (st.z cfg))
                    (vecSqrt ϑ₀)‖ ^ 2 +
                3 * G_ϑ * σ_g ^ 2 +
                3 * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi_le i) (by positivity)
        _ = 3 * G_ϑ * err_c ξ + 3 * G_ϑ ^ 2 * σ_g ^ 2 +
              3 * G_ϑ * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, err_c]
            simp only [← Finset.mul_sum]
            field_simp [hm_pos.ne']
    have hpRatio_nn : 0 ≤ partialRatio m S := partialRatio_nonneg hSm
    calc
      ∫ S_t, ‖serverAverage S_t (u_bar ξ)‖ ^ 2 ∂uniformSubsetMeasure m S
        ≤ ‖serverAverage Finset.univ (u_bar ξ)‖ ^ 2 +
            partialRatio m S * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖u_bar ξ i‖ ^ 2) := hS_bd
      _ ≤ G_ϑ * dBar_sq ξ +
            partialRatio m S * (3 * G_ϑ * err_c ξ + 3 * G_ϑ ^ 2 * σ_g ^ 2 +
              3 * G_ϑ * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2) :=
          add_le_add huniv_le (mul_le_mul_of_nonneg_left hsum_i hpRatio_nn)
  let ν := roundNoiseMeasure m cfg.K μ
  have hdBar_int : Integrable dBar_sq ν :=
    integrable_roundDetEMASqrtVec_sq μ cfg hK hβ₁0 hβ₁1.le hε hεG hGϑ st hv_low hv_high
      gradF_loc g_est hGrad_meas h1.meas h2
  have herr_int : Integrable err_c ν :=
    integrable_roundDetEMAClientErr μ cfg hm hK hβ₁0 hβ₁1.le hε hεG hGϑ st hv_low hv_high
      gradF_loc g_est hGrad_meas h1.meas h2
  let c₀ := partialRatio m S * (3 * G_ϑ ^ 2 * σ_g ^ 2 +
    3 * G_ϑ * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2)
  let g1 : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦ G_ϑ * dBar_sq ξ
  let g2 : RoundNoise m cfg.K Ω → ℝ := fun ξ ↦ partialRatio m S * (3 * G_ϑ) * err_c ξ
  let g3 : RoundNoise m cfg.K Ω → ℝ := fun _ ↦ c₀
  have hInt_prod : Integrable (fun ξ ↦
      ∫ S_t, ‖serverAverage S_t (u_bar ξ)‖ ^ 2 ∂uniformSubsetMeasure m S) ν := by
    simpa only [hd_eq] using hInt.integral_prod_right
  have hInt_1 : Integrable g1 ν := hdBar_int.const_mul _
  have hInt_2 : Integrable g2 ν := herr_int.const_mul _
  have hInt_3 : Integrable g3 ν := integrable_const _
  have hpt_rw : ∀ ξ,
      (∫ S_t, ‖serverAverage S_t (u_bar ξ)‖ ^ 2 ∂uniformSubsetMeasure m S) ≤
        g1 ξ + g2 ξ + g3 ξ := fun ξ ↦
    (hpt_ξ ξ).trans_eq (by dsimp only [g1, g2, g3, c₀]; ring)
  have hg12 : Integrable (fun ξ ↦ g1 ξ + g2 ξ) ν := hInt_1.add hInt_2
  have hg123 : Integrable (fun ξ ↦ g1 ξ + g2 ξ + g3 ξ) ν := hg12.add hInt_3
  have hmono := integral_mono hInt_prod hg123 hpt_rw
  rw [integral_add hg12 hInt_3, integral_add hInt_1 hInt_2] at hmono
  dsimp only [g1, g2, g3] at hmono
  rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  have hr2a_c := integral_roundNoiseMeasure_r2a_client_le μ cfg hm hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1
    hε hεG hGϑ hμ st hv_low hv_high hxz gradF_loc g_est hGrad_meas hLip h1 h2 hHet hGlob
    hη_drift
  have havg_grad :
      (1 / (m : ℝ)) * ∑ i : Fin m, ‖hadamard (gradF_loc i (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 ≤
        2 * G_ϑ * σ_g ^ 2 +
          2 * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 := by
    have hi_grad : ∀ i : Fin m,
        ‖hadamard (gradF_loc i (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 ≤
          2 * G_ϑ * σ_g ^ 2 +
            2 * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 := fun i ↦ by
      have hid : hadamard (gradF_loc i (st.z cfg)) (vecSqrt ϑ₀) =
          hadamard (gradF_loc i (st.z cfg) - globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀) +
            hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀) := by
        rw [← hadamard_add_left, sub_add_cancel]
      rw [hid]
      have h2m := norm_add_sq_le_two_mul
        (hadamard (gradF_loc i (st.z cfg) - globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀))
        (hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀))
      have hhet_had :
          ‖hadamard (gradF_loc i (st.z cfg) - globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 ≤
            G_ϑ * σ_g ^ 2 :=
        (norm_hadamard_vecSqrt_sq_le hϑ₀_nn hϑ₀_linf).trans
          (mul_le_mul_of_nonneg_left (hHet.heterogeneity_le i (st.z cfg)) hGϑ_nn)
      linarith
    calc
      (1 / (m : ℝ)) * ∑ i : Fin m, ‖hadamard (gradF_loc i (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2
        ≤ (1 / (m : ℝ)) * ∑ _i : Fin m,
            (2 * G_ϑ * σ_g ^ 2 +
              2 * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi_grad i) (by positivity)
      _ = 2 * G_ϑ * σ_g ^ 2 +
            2 * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  have hβ_lt : cfg.β₁ / ((1 - cfg.β₁) * (cfg.K : ℝ)) < 1 :=
    beta1_div_lt_one_of_constC_pos hC
  have hβ_nn : 0 ≤ cfg.β₁ / ((1 - cfg.β₁) * (cfg.K : ℝ)) := by
    have : 0 ≤ 1 - cfg.β₁ := sub_nonneg.mpr hβ₁1.le
    positivity
  have herr_le :
      ∫ ξ, err_c ξ ∂ν ≤
        2 * G_ϑ * σ_g ^ 2 +
          2 * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 +
          roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u := by
    dsimp only at hr2a_c
    have hgrad_nn :
        0 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ‖hadamard (gradF_loc i (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmul := mul_le_mul hβ_lt.le havg_grad hgrad_nn zero_le_one
    rw [one_mul] at hmul
    exact hr2a_c.trans (add_le_add hmul le_rfl)
  have hpRatio_nn : 0 ≤ partialRatio m S := partialRatio_nonneg hSm
  have hcoeff_nn : 0 ≤ partialRatio m S * (3 * G_ϑ) := by positivity
  calc
    ∫ ξ, ∫ S_t, ‖serverAverage S_t (u_bar ξ)‖ ^ 2 ∂uniformSubsetMeasure m S ∂ν
      ≤ G_ϑ * (∫ ξ, dBar_sq ξ ∂ν) + partialRatio m S * (3 * G_ϑ) * (∫ ξ, err_c ξ ∂ν) + c₀ :=
        hmono
    _ ≤ G_ϑ * (∫ ξ, dBar_sq ξ ∂ν) +
          partialRatio m S * (3 * G_ϑ) *
            (2 * G_ϑ * σ_g ^ 2 +
              2 * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2 +
              roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u) +
          c₀ := by
        linarith [mul_le_mul_of_nonneg_left herr_le hcoeff_nn]
    _ = G_ϑ * (∫ ξ, dBar_sq ξ ∂ν) +
          partialRatio m S * (3 * G_ϑ * roundWindowBga cfg L G_ϑ μ_y ‖st.g_a‖ σ_l σ_g σ_u +
            9 * G_ϑ ^ 2 * σ_g ^ 2 +
            9 * G_ϑ * ‖hadamard (globalGrad gradF_loc (st.z cfg)) (vecSqrt ϑ₀)‖ ^ 2) := by
        dsimp only [c₀, smul_eq_mul]
        ring

end RoundMoments

end

end Papers.arxiv_2308_00522
