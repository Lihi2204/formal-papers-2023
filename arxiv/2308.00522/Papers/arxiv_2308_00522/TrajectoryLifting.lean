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

public import Papers.arxiv_2308_00522.OneRoundDescent

import Mathlib.Tactic.Positivity

/-!
# Multi-Round Trajectory Fubini Lifting Over `trajMeasure` for FedLADA

Lifts the single-round bounds over `roundMeasure m S cfg.K μ` to the full infinite product
trajectory probability space `(TrajSample m cfg.K Ω, trajMeasure m S cfg.K μ)` via finite-prefix
disintegration (`traj_step_cond_le_ae`) for `arXiv:2308.00522v1`:

1. `integral_roundMeasure_roundAdaptiveDirection_sq_le`: single-round expected squared direction
   norm bound over `roundMeasure` (`≤ constGc_repaired`).
2. `traj_g_a_norm_sq_le`: multi-round uniform bound `𝔼‖g_a^t‖^2 ≤ constGc_repaired` across every
   round `t : ℕ` on `trajMeasure`.
3. `traj_round_expected_descent_partial_le` & `traj_round_expected_descent_le`: multi-round
   expected smooth descent inequalities on `trajMeasure` for `1 ≤ S ≤ m` and `S = m`.
4. `trajRollout_v_sum_sub_le`: expected second-order momentum telescoping bound `≤ d * G_g^2`.

## Main declarations

- `Papers.arxiv_2308_00522.traj_step_cond_le_ae`
- `Papers.arxiv_2308_00522.integral_roundMeasure_roundAdaptiveDirection_sq_le`
- `Papers.arxiv_2308_00522.traj_g_a_norm_sq_le`
- `Papers.arxiv_2308_00522.integrable_trajRollout_obj`
- `Papers.arxiv_2308_00522.traj_round_expected_descent_partial_le`
- `Papers.arxiv_2308_00522.traj_round_expected_descent_le`
- `Papers.arxiv_2308_00522.trajRollout_v_sum_sub_le`

## Source correspondence

- `src/appendix.tex:518-532, 562-595`: Full expectation recursion for `‖g_a^t‖^2` and Fubini
  lifting of per-round conditional descent `𝔼_{K|t}[F(z^{t+1}) - F(z^t)]` across rounds `t`.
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

private def PrefixGood (m S t : ℕ) {K : ℕ} {Ω : Type*}
    (hist : Fin t → RoundSample m K Ω) : Prop :=
  ∀ r : Fin t, (hist r).1.Nonempty ∧ (hist r).1.card = S

private lemma ae_prefixGood {m S K t : ℕ} (hS : 0 < S) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ᵐ hist : Fin t → RoundSample m K Ω ∂(Measure.pi fun _ ↦ roundMeasure m S K μ),
      PrefixGood m S t hist :=
  ae_pi_roundMeasure_nonempty hS μ

private lemma fedLADARoundStep_x_sub_xPrev {d m : ℕ} (cfg : FedLADAParams)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0) (hK : cfg.K ≠ 0)
    (S_t : Finset (Fin m)) (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    let step := fedLADARoundStep cfg S_t st g_t
    step.x - step.xPrev = -(cfg.effLR * cfg.η_l) • step.g_a := by
  have hprod_ne : cfg.η_g * cfg.η_l * (cfg.K : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hηg hηl) (Nat.cast_ne_zero.mpr hK)
  dsimp only
  rw [fedLADARoundStep_xPrev, fedLADARoundStep_g_a, smul_smul, FedLADAParams.effLR_def]
  have h1 :
      -((cfg.K : ℝ) * cfg.η_g * cfg.η_l) * (1 / (cfg.η_g * cfg.η_l * (cfg.K : ℝ))) = -1 := by
    field_simp [hprod_ne]
  rw [h1, neg_one_smul, neg_sub]

private lemma z_sub_x_sq_of_x_sub_xPrev {d : ℕ} (cfg : FedLADAParams) (hα : cfg.α ≠ 0)
    (st : FedLADAGlobalState d)
    (hprev : st.x - st.xPrev = -(cfg.effLR * cfg.η_l) • st.g_a) :
    ‖st.x - st.z cfg‖ ^ 2 =
      ((1 - cfg.α) / cfg.α) ^ 2 * (cfg.effLR * cfg.η_l) ^ 2 * ‖st.g_a‖ ^ 2 := by
  have hdiff : st.x - st.z cfg = -((1 - cfg.α) / cfg.α) • (st.x - st.xPrev) := by
    rw [FedLADAGlobalState.z_def]
    ext j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hα]
    ring
  have hvec : st.x - st.z cfg = (((1 - cfg.α) / cfg.α) * (cfg.effLR * cfg.η_l)) • st.g_a := by
    rw [hdiff, hprev, smul_smul]
    congr 1
    ring
  rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]

private lemma norm_roundAdaptiveDirection_sq_uniform {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (hK : 0 < cfg.K) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    {S_t : Finset (Fin m)} (hS : S_t.Nonempty)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (ξ : RoundNoise m cfg.K Ω) :
    ‖roundAdaptiveDirection cfg S_t st (roundLocalGrad cfg st gradF_loc g_est ξ)‖ ^ 2 ≤
      (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  rw [roundAdaptiveDirection_def]
  have hcard_Icc : (Finset.Icc 1 cfg.K).card = cfg.K := by simp
  let f_avg := fun i τ ↦
    hadamard (fedLADALocalRollout cfg st.x st.v st.g_a
        (roundLocalGrad cfg st gradF_loc g_est ξ i) τ).m
      (fedLADALocalRollout cfg st.x st.v st.g_a
        (roundLocalGrad cfg st gradF_loc g_est ξ i) τ).vartheta
  have hterm : ∀ i ∈ S_t, ∀ τ ∈ Finset.Icc 1 cfg.K,
      ‖f_avg i τ‖ ^ 2 ≤ (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := fun i _ τ _ ↦ by
    dsimp only [f_avg]
    rw [← roundLocalRollout_eq_fedLADALocalRollout]
    have hm_linf : linfNorm (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m ≤ G_g := by
      rw [roundLocalRollout_eq_fedLADALocalRollout]
      exact (linfNorm_fedLADALocalRollout_m_le cfg hβ₁0 hβ₁1 _ _ _ _ (hε.le.trans hεG) τ
        fun s _ ↦ linfNorm_roundClientOracle_le cfg h2 ξ i s _).2
    have hlow : ∀ j : Fin d,
        cfg.ε_v ^ 2 ≤ (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vHat j := fun j ↦ by
      rw [roundLocalRollout_eq_fedLADALocalRollout]
      exact fedLADALocalRollout_vHat_ge_of_init cfg _ _ _ _ (cfg.ε_v ^ 2) (hv_low j) τ
    have hhigh : ∀ j : Fin d,
        (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vHat j ≤ G_g ^ 2 := fun j ↦ by
      rw [roundLocalRollout_eq_fedLADALocalRollout]
      exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 _ _ _ _ (hv_high j) τ fun s _ ↦
        (sq_apply_le_linfNorm_sq _ j).trans (pow_le_pow_left₀ (linfNorm_nonneg _)
          (linfNorm_roundClientOracle_le cfg h2 ξ i s _) 2)).2
    have hϑ_linf : linfNorm (roundLocalRollout cfg st gradF_loc g_est ξ i τ).vartheta ≤ G_ϑ :=
      (fedLADALocalRollout_vartheta_bounds hε hεG hlow hhigh).2.trans hGϑ
    have hm2 := (norm_sq_le_dim_mul_linfNorm_sq
        (roundLocalRollout cfg st gradF_loc g_est ξ i τ).m).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfNorm_nonneg _) hm_linf 2)
        (Nat.cast_nonneg d))
    calc
      ‖hadamard _ _‖ ^ 2 ≤ ‖_‖ ^ 2 * linfNorm _ ^ 2 := norm_hadamard_sq_le _ _
      _ ≤ ((d : ℝ) * G_g ^ 2) * G_ϑ ^ 2 :=
          mul_le_mul hm2 (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ_linf 2)
            (sq_nonneg _) (by positivity)
      _ = (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by ring
  have hbd := norm_sum_sq_le_card_mul_sum (S_t ×ˢ Finset.Icc 1 cfg.K) (fun p ↦ f_avg p.1 p.2)
  have hcard_prod : ((S_t ×ˢ Finset.Icc 1 cfg.K).card : ℝ) = (S_t.card : ℝ) * (cfg.K : ℝ) := by
    rw [Finset.card_product, hcard_Icc, Nat.cast_mul]
  have hpos_prod : 0 < (S_t.card : ℝ) * (cfg.K : ℝ) := by
    have h1 : (0 : ℝ) < S_t.card := Nat.cast_pos.mpr hS.card_pos
    have h2' : (0 : ℝ) < cfg.K := Nat.cast_pos.mpr hK
    positivity
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsum_eq :
      (∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K, f_avg i τ) =
        ∑ p ∈ S_t ×ˢ Finset.Icc 1 cfg.K, f_avg p.1 p.2 :=
    (Finset.sum_product S_t (Finset.Icc 1 cfg.K) (fun p ↦ f_avg p.1 p.2)).symm
  have hsum_le :
      (∑ p ∈ S_t ×ˢ Finset.Icc 1 cfg.K, ‖f_avg p.1 p.2‖ ^ 2) ≤
        (S_t.card : ℝ) * (cfg.K : ℝ) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) := by
    calc
      ∑ p ∈ S_t ×ˢ Finset.Icc 1 cfg.K, ‖f_avg p.1 p.2‖ ^ 2
        ≤ ∑ _p ∈ S_t ×ˢ Finset.Icc 1 cfg.K, ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) :=
          Finset.sum_le_sum fun p hp ↦
            hterm p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
      _ = (S_t.card : ℝ) * (cfg.K : ℝ) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_prod]
  rw [hsum_eq]
  calc
    (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) ^ 2 * ‖∑ p ∈ S_t ×ˢ Finset.Icc 1 cfg.K, f_avg p.1 p.2‖ ^ 2
      ≤ (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) ^ 2 *
          ((S_t.card : ℝ) * (cfg.K : ℝ) *
            ((S_t.card : ℝ) * (cfg.K : ℝ) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [hcard_prod] at hbd
          exact hbd.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by field_simp [hpos_prod.ne']

private lemma prefixRollout_invariants {d m S : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (hK : 0 < cfg.K) (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (hist : Fin t → RoundSample m cfg.K Ω)
    (hgood : PrefixGood m S t hist) :
    let st := prefixRollout cfg gradF_loc g_est x₀ t hist
    (st.x - st.xPrev = -(cfg.effLR * cfg.η_l) • st.g_a) ∧
      (‖st.x - st.z cfg‖ ^ 2 =
        ((1 - cfg.α) / cfg.α) ^ 2 * (cfg.effLR * cfg.η_l) ^ 2 * ‖st.g_a‖ ^ 2) ∧
      (∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j ∧ st.v j ≤ G_g ^ 2) ∧
      (‖st.g_a‖ ^ 2 ≤ (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) ∧
      (‖st.x - x₀‖ ≤ (t : ℝ) * (|cfg.effLR * cfg.η_l| * (√(d : ℝ) * G_g * G_ϑ))) := by
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  induction t with
  | zero =>
    refine ⟨by simp, by simp [fedLADAGlobalInit_z hα0.ne' x₀], fun j ↦ ?_, ?_, by simp⟩
    · simp only [prefixRollout_zero, fedLADAGlobalInit_v, constVec_apply]
      exact ⟨le_rfl, pow_le_pow_left₀ hε.le hεG 2⟩
    · simp only [prefixRollout_zero, fedLADAGlobalInit_g_a, norm_zero, sq, mul_zero]
      positivity
  | succ n ih =>
    have hgood' : PrefixGood m S n (Fin.init hist) := fun r ↦ hgood r.castSucc
    obtain ⟨ih_prev, _, ih_v, ih_ga, ih_x⟩ := ih (Fin.init hist) hgood'
    let prev := prefixRollout cfg gradF_loc g_est x₀ n (Fin.init hist)
    let sample := hist (Fin.last n)
    let st := fedLADARoundStep cfg sample.1 prev (roundLocalGrad cfg prev gradF_loc g_est sample.2)
    have hst_eq : prefixRollout cfg gradF_loc g_est x₀ (n + 1) hist = st := rfl
    rw [hst_eq]
    have hne : sample.1.Nonempty := (hgood (Fin.last n)).1
    have hprev : st.x - st.xPrev = -(cfg.effLR * cfg.η_l) • st.g_a :=
      fedLADARoundStep_x_sub_xPrev cfg hηg hηl hK.ne' sample.1 prev _
    have hxz := z_sub_x_sq_of_x_sub_xPrev cfg hα0.ne' st hprev
    have hv : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j ∧ st.v j ≤ G_g ^ 2 := by
      intro j
      dsimp only [st]
      rw [fedLADARoundStep_v, serverAverage_def, PiLp.smul_apply, smul_eq_mul, sum_apply]
      have hcard_pos : (0 : ℝ) < sample.1.card := Nat.cast_pos.mpr hne.card_pos
      refine ⟨?_, ?_⟩
      · calc
          cfg.ε_v ^ 2 = 1 / (sample.1.card : ℝ) * ∑ _i ∈ sample.1, cfg.ε_v ^ 2 := by
            simp [inv_mul_cancel_left₀ hcard_pos.ne']
          _ ≤ 1 / (sample.1.card : ℝ) * ∑ i ∈ sample.1,
                (fedLADALocalRollout cfg prev.x prev.v prev.g_a
                  (roundLocalGrad cfg prev gradF_loc g_est sample.2 i) cfg.K).vHat j :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                fedLADALocalRollout_vHat_ge_of_init cfg _ _ _ _ _ (ih_v j).1 cfg.K)
                (by positivity)
      · calc
          1 / (sample.1.card : ℝ) * ∑ i ∈ sample.1,
              (fedLADALocalRollout cfg prev.x prev.v prev.g_a
                (roundLocalGrad cfg prev gradF_loc g_est sample.2 i) cfg.K).vHat j
            ≤ 1 / (sample.1.card : ℝ) * ∑ _i ∈ sample.1, G_g ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
              exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 _ _ _ _ (ih_v j).2 cfg.K
                fun s _ ↦ (sq_apply_le_linfNorm_sq _ j).trans (pow_le_pow_left₀
                  (linfNorm_nonneg _) (linfNorm_roundClientOracle_le cfg h2 _ i s _) 2)).2
          _ = G_g ^ 2 := by simp [inv_mul_cancel_left₀ hcard_pos.ne']
    have hdir := norm_roundAdaptiveDirection_sq_uniform cfg hK hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hε hεG hGϑ hne prev (fun j ↦ (ih_v j).1) (fun j ↦ (ih_v j).2) gradF_loc g_est h2 sample.2
    have hga : ‖st.g_a‖ ^ 2 ≤ (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by
      have hconv := norm_fedLADARoundStep_g_a_sq_le cfg hηg hηl hK.ne' hα0.le hα1 hne prev
        (roundLocalGrad cfg prev gradF_loc g_est sample.2)
      have h1 : cfg.α * ‖roundAdaptiveDirection cfg sample.1 prev
            (roundLocalGrad cfg prev gradF_loc g_est sample.2)‖ ^ 2 ≤
          cfg.α * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) :=
        mul_le_mul_of_nonneg_left hdir hα0.le
      have h2' : (1 - cfg.α) * ‖prev.g_a‖ ^ 2 ≤ (1 - cfg.α) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) :=
        mul_le_mul_of_nonneg_left ih_ga (sub_nonneg.mpr hα1)
      calc
        ‖st.g_a‖ ^ 2 ≤ cfg.α * _ + (1 - cfg.α) * ‖prev.g_a‖ ^ 2 := hconv
        _ ≤ cfg.α * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) +
              (1 - cfg.α) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) := add_le_add h1 h2'
        _ = (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by ring
    have hx_bd : ‖st.x - x₀‖ ≤
        ((n + 1 : ℕ) : ℝ) * (|cfg.effLR * cfg.η_l| * (√(d : ℝ) * G_g * G_ϑ)) := by
      have hga_norm : ‖st.g_a‖ ≤ √(d : ℝ) * G_g * G_ϑ := by
        have hsq : ‖st.g_a‖ ^ 2 ≤ (√(d : ℝ) * G_g * G_ϑ) ^ 2 := by
          refine hga.trans_eq ?_
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        calc
          ‖st.g_a‖ = √(‖st.g_a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ √((√(d : ℝ) * G_g * G_ϑ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = √(d : ℝ) * G_g * G_ϑ := Real.sqrt_sq (by positivity)
      have hstep_norm : ‖st.x - prev.x‖ ≤ |cfg.effLR * cfg.η_l| * (√(d : ℝ) * G_g * G_ϑ) := by
        have hxP : st.xPrev = prev.x := fedLADARoundStep_xPrev _ _ _ _
        rw [← hxP, hprev, norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_mul_of_nonneg_left hga_norm (abs_nonneg _)
      have htri : ‖st.x - x₀‖ ≤ ‖st.x - prev.x‖ + ‖prev.x - x₀‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le (st.x - prev.x) (prev.x - x₀)
      push_cast
      linarith
    exact ⟨hprev, hxz, hv, hga, hx_bd⟩

private lemma integrable_roundStep_obj {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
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
    Integrable (fun p : RoundSample m cfg.K Ω ↦ globalObj F_loc ((step p).z cfg))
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
  refine Integrable.of_bound (hMeas_F.2.1.comp hz_meas).aestronglyMeasurable
    (|globalObj F_loc (st.z cfg)| + √(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2)
    (Filter.Eventually.of_forall fun p ↦ ?_)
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
  have habs_diff : |globalObj F_loc ((step p).z cfg) - globalObj F_loc (st.z cfg)| ≤
      √(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2 :=
    abs_le.mpr ⟨hlower, hupper⟩
  rw [Real.norm_eq_abs]
  calc
    |globalObj F_loc ((step p).z cfg)|
      = |(globalObj F_loc ((step p).z cfg) - globalObj F_loc (st.z cfg)) +
          globalObj F_loc (st.z cfg)| := by ring_nf
    _ ≤ |globalObj F_loc ((step p).z cfg) - globalObj F_loc (st.z cfg)| +
          |globalObj F_loc (st.z cfg)| := abs_add_le _ _
    _ ≤ |globalObj F_loc (st.z cfg)| + √(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2 := by
        linarith

private lemma integrable_roundStep_v_sum {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hSm : S ≤ m) (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1) {G_g : ℝ}
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    let step := fun p : RoundSample m cfg.K Ω ↦
      fedLADARoundStep cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)
    Integrable (fun p : RoundSample m cfg.K Ω ↦ ∑ j : Fin d, (step p).v j)
      (roundMeasure m S cfg.K μ) := by
  intro step
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hstep_meas := measurable_roundStep cfg gradF_loc g_est hGrad_meas hGest_meas
    (fun p : RoundSample m cfg.K Ω ↦ p.1) measurable_fst (fun _ ↦ st)
    measurable_const measurable_const measurable_const (fun p : RoundSample m cfg.K Ω ↦ p.2)
    measurable_snd
  have hmeas : Measurable (fun p : RoundSample m cfg.K Ω ↦ ∑ j : Fin d, (step p).v j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp hstep_meas.2.1)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((d : ℝ) * G_g ^ 2)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hv_bd : ∀ j : Fin d, |(step p).v j| ≤ G_g ^ 2 := fun j ↦ by
    have hv_eq : (step p).v = serverAverage p.1 fun i ↦
        (fedLADALocalRollout cfg st.x st.v st.g_a
          (roundLocalGrad cfg st gradF_loc g_est p.2 i) cfg.K).vHat := by
      dsimp only [step]; rw [fedLADARoundStep_v]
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
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
              exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 st.x st.v st.g_a _
                (hv_high j) cfg.K fun s _ ↦ (sq_apply_le_linfNorm_sq _ j).trans
                  (pow_le_pow_left₀ (linfNorm_nonneg _)
                    (linfNorm_roundClientOracle_le cfg h2 p.2 i s _) 2)).2
          _ = G_g ^ 2 := by simp [inv_mul_cancel_left₀ hS_pos'.ne']
      rw [abs_of_nonneg hv0]; exact hvu
    · rw [hv_eq, Finset.not_nonempty_iff_eq_empty.mp hS_ne, serverAverage_def]
      simp only [Finset.card_empty, Nat.cast_zero, div_zero, zero_smul, PiLp.zero_apply, abs_zero]
      exact sq_nonneg G_g
  rw [Real.norm_eq_abs]
  calc
    |∑ j : Fin d, (step p).v j|
      ≤ ∑ j : Fin d, |(step p).v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, G_g ^ 2 := Finset.sum_le_sum fun j _ ↦ hv_bd j
    _ = (d : ℝ) * G_g ^ 2 := by simp

private lemma roundWindowBga_eq_linear (cfg : FedLADAParams)
    (L G_ϑ μ_y ga_norm σ_l σ_g σ_u : ℝ) :
    let a := 1 / (2 * (cfg.K : ℝ) - 1)
    let η_eff := cfg.effLR * cfg.η_l
    let w_ga :=
      cfg.η_l ^ 2 * ((1 + μ_y) * G_ϑ * L ^ 2 * constC2_repaired cfg.α a cfg.K) +
        η_eff ^ 2 * ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2)
    let w_0 :=
      cfg.η_l ^ 2 *
        ((1 + μ_y) * G_ϑ * L ^ 2 *
          (constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * constSigmaSq σ_l σ_g σ_u))
    roundWindowBga cfg L G_ϑ μ_y ga_norm σ_l σ_g σ_u = w_ga * ga_norm ^ 2 + w_0 := by
  rw [roundWindowBga_def]
  dsimp only
  ring

private lemma integrable_roundAdaptiveDirection_sq {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    Integrable (fun p : RoundSample m cfg.K Ω ↦
        ‖roundAdaptiveDirection cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)‖ ^ 2)
      (roundMeasure m S cfg.K μ) := by
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hdir : Measurable (fun p : RoundSample m cfg.K Ω ↦
      roundAdaptiveDirection cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)) := by
    have hrew : (fun p : RoundSample m cfg.K Ω ↦
        roundAdaptiveDirection cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)) =
        fun p ↦ (1 / ((p.1.card : ℝ) * (cfg.K : ℝ))) •
          ∑ i : Fin m, if i ∈ p.1 then ∑ τ ∈ Finset.Icc 1 cfg.K,
            hadamard (roundLocalRollout cfg st gradF_loc g_est p.2 i τ).m
              (roundLocalRollout cfg st gradF_loc g_est p.2 i τ).vartheta else 0 := by
      funext p
      rw [roundAdaptiveDirection_def, Finset.sum_ite_mem, Finset.univ_inter]
      simp_rw [roundLocalRollout_eq_fedLADALocalRollout]
    rw [hrew]
    have hcard : Measurable (fun p : RoundSample m cfg.K Ω ↦
        1 / ((p.1.card : ℝ) * (cfg.K : ℝ))) :=
      measurable_const.div
        (((Measurable.of_discrete (f := fun s : Finset (Fin m) ↦ (s.card : ℝ))).comp
          measurable_fst).mul measurable_const)
    refine hcard.smul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hmem : MeasurableSet {p : RoundSample m cfg.K Ω | i ∈ p.1} :=
      MeasurableSet.preimage
        (MeasurableSet.of_discrete : MeasurableSet {s : Finset (Fin m) | i ∈ s}) measurable_fst
    refine Measurable.ite hmem (Finset.measurable_sum (Finset.Icc 1 cfg.K) fun τ _ ↦ ?_)
      measurable_const
    have hloc := measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas hGest_meas
      (fun _ ↦ st) measurable_const measurable_const measurable_const
      (fun p : RoundSample m cfg.K Ω ↦ p.2) measurable_snd i τ
    simp_rw [FedLADALocalState.vartheta_def]
    exact measurable_hadamard hloc.2.1 (measurable_invSqrt hloc.2.2.2)
  refine Integrable.of_bound (hdir.norm.pow_const 2).aestronglyMeasurable
    ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) ?_
  filter_upwards [ae_roundMeasure_nonempty hS μ] with p hp_ne
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_roundAdaptiveDirection_sq_uniform cfg hK hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hεG hGϑ hp_ne st hv_low hv_high gradF_loc g_est h2 p.2

private lemma integrable_roundStep_ga_sq {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (hga_st : ‖st.g_a‖ ^ 2 ≤ (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g) :
    Integrable (fun p : RoundSample m cfg.K Ω ↦
        ‖(fedLADARoundStep cfg p.1 st
          (roundLocalGrad cfg st gradF_loc g_est p.2)).g_a‖ ^ 2)
      (roundMeasure m S cfg.K μ) := by
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hga_step_meas : Measurable (fun p : RoundSample m cfg.K Ω ↦
      (fedLADARoundStep cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)).g_a) :=
    (measurable_roundStep cfg gradF_loc g_est hGrad_meas hGest_meas
      (fun p : RoundSample m cfg.K Ω ↦ p.1) measurable_fst (fun _ ↦ st)
      measurable_const measurable_const measurable_const (fun p : RoundSample m cfg.K Ω ↦ p.2)
      measurable_snd).2.2.1
  refine Integrable.of_bound (hga_step_meas.norm.pow_const 2).aestronglyMeasurable
    ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) ?_
  filter_upwards [ae_roundMeasure_nonempty hS μ] with p hp_ne
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hconv := norm_fedLADARoundStep_g_a_sq_le cfg hηg hηl hK.ne' hα0.le hα1 hp_ne st
    (roundLocalGrad cfg st gradF_loc g_est p.2)
  have hd := norm_roundAdaptiveDirection_sq_uniform cfg hK hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hGϑ
    hp_ne st hv_low hv_high gradF_loc g_est h2 p.2
  have h1' : cfg.α * ‖roundAdaptiveDirection cfg p.1 st
        (roundLocalGrad cfg st gradF_loc g_est p.2)‖ ^ 2 ≤
      cfg.α * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) :=
    mul_le_mul_of_nonneg_left hd hα0.le
  have h2'' : (1 - cfg.α) * ‖st.g_a‖ ^ 2 ≤ (1 - cfg.α) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) :=
    mul_le_mul_of_nonneg_left hga_st (sub_nonneg.mpr hα1)
  calc
    ‖(fedLADARoundStep cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)).g_a‖ ^ 2
      ≤ cfg.α * ‖roundAdaptiveDirection cfg p.1 st
          (roundLocalGrad cfg st gradF_loc g_est p.2)‖ ^ 2 + (1 - cfg.α) * ‖st.g_a‖ ^ 2 := hconv
    _ ≤ cfg.α * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) +
          (1 - cfg.α) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) := add_le_add h1' h2''
    _ = (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by ring

end Helpers

section TrajectoryLifting

/-- Almost-everywhere Fubini expectation step on the canonical infinite product measure:
if `∫ x_t, Φ (Fin.snoc hist x_t) ∂ν ≤ Ψ hist` holds `∀ᵐ hist` under `Measure.pi`, then
`∫ ω, Φ (prefixRestrict (t + 1) ω) ∂infinitePi ≤ ∫ ω, Ψ (prefixRestrict t ω) ∂infinitePi`. -/
theorem traj_step_cond_le_ae {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (t : ℕ)
    (Φ : (Fin (t + 1) → α) → ℝ) (Ψ : (Fin t → α) → ℝ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin (t + 1) ↦ ν))
    (hΨ_int : Integrable Ψ (Measure.pi fun _ : Fin t ↦ ν))
    (hstep : ∀ᵐ hist ∂(Measure.pi fun _ : Fin t ↦ ν),
      ∫ x_t, Φ (Fin.snoc hist x_t) ∂ν ≤ Ψ hist) :
    ∫ ω, Φ (prefixRestrict (t + 1) ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) ≤
      ∫ ω, Ψ (prefixRestrict t ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) := by
  have hmp1 := measurePreserving_prefixRestrict ν (t + 1)
  have hmp0 := measurePreserving_prefixRestrict ν t
  have hΦ_aesm : AEStronglyMeasurable Φ
      (Measure.map (prefixRestrict (α := α) (t + 1)) (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
    rw [hmp1.map_eq]; exact hΦ_int.aestronglyMeasurable
  have hΨ_aesm : AEStronglyMeasurable Ψ
      (Measure.map (prefixRestrict (α := α) t) (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
    rw [hmp0.map_eq]; exact hΨ_int.aestronglyMeasurable
  have hLHS :
      ∫ ω, Φ (prefixRestrict (t + 1) ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
        ∫ y, Φ y ∂(Measure.pi fun _ : Fin (t + 1) ↦ ν) := by
    rw [← hmp1.map_eq, ← integral_map (measurable_prefixRestrict _).aemeasurable hΦ_aesm]
  have hRHS :
      ∫ ω, Ψ (prefixRestrict t ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
        ∫ y, Ψ y ∂(Measure.pi fun _ : Fin t ↦ ν) := by
    rw [← hmp0.map_eq, ← integral_map (measurable_prefixRestrict _).aemeasurable hΨ_aesm]
  rw [hLHS, hRHS]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ α) (Fin.last t)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (t + 1) ↦ ν)
      (ν.prod (Measure.pi fun _ : Fin t ↦ ν)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ ν) (Fin.last t)
  have hsnoc : ∀ p : α × (Fin t → α), e.symm p = Fin.snoc p.2 p.1 := by
    rintro ⟨x_t, hist⟩
    ext i
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    change (Fin.insertNth (α := fun _ ↦ α) (Fin.last t) x_t hist) i =
      (Fin.snoc (α := fun _ ↦ α) hist x_t) i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.insertNth_apply_same, Fin.snoc_last]
    · have hcast : (Fin.last t).succAbove j = j.castSucc := by rw [Fin.succAbove_last]
      calc
        Fin.insertNth (α := fun _ ↦ α) (Fin.last t) x_t hist j.castSucc
          = Fin.insertNth (α := fun _ ↦ α) (Fin.last t) x_t hist ((Fin.last t).succAbove j) := by
            rw [hcast]
        _ = hist j := Fin.insertNth_apply_succAbove _ _ _ _
        _ = Fin.snoc (α := fun _ ↦ α) hist x_t j.castSucc := by rw [Fin.snoc_castSucc]
  have hfun : (fun p : α × (Fin t → α) ↦ Φ (Fin.snoc p.2 p.1)) = Φ ∘ e.symm :=
    funext fun p ↦ congrArg Φ (hsnoc p).symm
  have hΦ_prod : Integrable (fun p : α × (Fin t → α) ↦ Φ (Fin.snoc p.2 p.1))
      (ν.prod (Measure.pi fun _ : Fin t ↦ ν)) := by
    rw [hfun]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hΦ_int
  rw [← he.symm.integral_comp e.symm.measurableEmbedding Φ]
  simp_rw [hsnoc]
  rw [integral_prod_symm (fun p : α × (Fin t → α) ↦ Φ (Fin.snoc p.2 p.1)) hΦ_prod]
  exact integral_mono_ae hΦ_prod.integral_prod_right hΨ_int hstep

/-- Single-round `roundMeasure` bound on `‖roundAdaptiveDirection‖^2`, lifting
`integral_roundNoiseMeasure_roundAdaptiveDirection_sq_le` over the sampled active subset
`S_t ~ uniformSubsetMeasure m S`. -/
theorem integral_roundMeasure_roundAdaptiveDirection_sq_le {d m S : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    {G_g G_ϑ σ_l σ_g σ_u : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2) :
    ∫ p : RoundSample m cfg.K Ω,
        ‖roundAdaptiveDirection cfg p.1 st (roundLocalGrad cfg st gradF_loc g_est p.2)‖ ^ 2
        ∂roundMeasure m S cfg.K μ ≤
      constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u := by
  have hUS_prob := isProbabilityMeasure_uniformSubsetMeasure (m := m) (S := S) hSm
  have hν_prob := isProbabilityMeasure_roundNoiseMeasure m cfg.K μ
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hInt := integrable_roundAdaptiveDirection_sq μ cfg hS hSm hK hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hεG hGϑ st hv_low hv_high gradF_loc g_est hGrad_meas h1.meas h2
  rw [roundMeasure_def, integral_prod _ hInt]
  have hae : ∀ᵐ S_t ∂uniformSubsetMeasure m S,
      ∫ ξ, ‖roundAdaptiveDirection cfg S_t st (roundLocalGrad cfg st gradF_loc g_est ξ)‖ ^ 2
          ∂roundNoiseMeasure m cfg.K μ ≤
        constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u := by
    filter_upwards [ae_card_uniformSubsetMeasure m S] with S_t hcard
    have hne : S_t.Nonempty := Finset.card_pos.mp (hcard ▸ hS)
    exact integral_roundNoiseMeasure_roundAdaptiveDirection_sq_le μ cfg hK hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hε hεG hGϑ hne hcard st hv_low hv_high hGrad_meas h1 h2 hHet hGlob
  have hmono := integral_mono_ae hInt.integral_prod_left (integrable_const _) hae
  rwa [integral_const, probReal_univ, one_smul] at hmono

private lemma integrable_prefixRollout_ga_sq {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun hist : Fin t → RoundSample m cfg.K Ω ↦
        ‖(prefixRollout cfg gradF_loc g_est x₀ t hist).g_a‖ ^ 2)
      (Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ) := by
  have _ : ∀ _ : Fin t, IsProbabilityMeasure (roundMeasure m S cfg.K μ) :=
    fun _ ↦ isProbabilityMeasure_roundMeasure hSm μ
  have hm := (measurable_prefixRollout cfg gradF_loc g_est hGrad_meas hGest_meas x₀ t).2.2.1
  refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable
    ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) ?_
  filter_upwards [ae_prefixGood hS μ] with hist hgood
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (prefixRollout_invariants cfg hK hηg hηl hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ
    gradF_loc g_est h2 x₀ t hist hgood).2.2.2.1

private lemma integrable_prefixRollout_obj {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ L : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun hist : Fin t → RoundSample m cfg.K Ω ↦
        globalObj F_loc ((prefixRollout cfg gradF_loc g_est x₀ t hist).z cfg))
      (Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ) := by
  have _ : ∀ _ : Fin t, IsProbabilityMeasure (roundMeasure m S cfg.K μ) :=
    fun _ ↦ isProbabilityMeasure_roundMeasure hSm μ
  have hL : 0 ≤ L := hSmooth.L_nonneg
  have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hMeas_F := measurable_of_assumptionSmoothness hSmooth
  have hz_meas := measurable_prefixRollout_z cfg gradF_loc g_est hMeas_F.1 hGest_meas x₀ t
  let B_z : ℝ := ((t : ℝ) + |(1 - cfg.α) / cfg.α|) *
    (|cfg.effLR * cfg.η_l| * (√(d : ℝ) * G_g * G_ϑ))
  refine Integrable.of_bound (hMeas_F.2.1.comp hz_meas).aestronglyMeasurable
    (|globalObj F_loc x₀| + √(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2) ?_
  filter_upwards [ae_prefixGood hS μ] with hist hgood
  obtain ⟨_, hxz, _, hga, hx_bd⟩ := prefixRollout_invariants cfg hK hηg hηl hβ₁0 hβ₁1
    hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ gradF_loc g_est h2 x₀ t hist hgood
  set st := prefixRollout cfg gradF_loc g_est x₀ t hist
  have hga_norm : ‖st.g_a‖ ≤ √(d : ℝ) * G_g * G_ϑ := by
    have hsq : ‖st.g_a‖ ^ 2 ≤ (√(d : ℝ) * G_g * G_ϑ) ^ 2 := by
      refine hga.trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ‖st.g_a‖ = √(‖st.g_a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((√(d : ℝ) * G_g * G_ϑ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √(d : ℝ) * G_g * G_ϑ := Real.sqrt_sq (by positivity)
  have hzx_bd : ‖st.x - st.z cfg‖ ≤
      |(1 - cfg.α) / cfg.α| * (|cfg.effLR * cfg.η_l| * (√(d : ℝ) * G_g * G_ϑ)) := by
    have hsq : ‖st.x - st.z cfg‖ ^ 2 ≤
        (|(1 - cfg.α) / cfg.α| * (|cfg.effLR * cfg.η_l| * (√(d : ℝ) * G_g * G_ϑ))) ^ 2 := by
      have heq_rhs :
          (|(1 - cfg.α) / cfg.α| * (|cfg.effLR * cfg.η_l| * (√(d : ℝ) * G_g * G_ϑ))) ^ 2 =
            ((1 - cfg.α) / cfg.α) ^ 2 * (cfg.effLR * cfg.η_l) ^ 2 *
              ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) := by
        rw [mul_pow, sq_abs, mul_pow, sq_abs, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg d)]
        ring
      rw [hxz, heq_rhs]
      exact mul_le_mul_of_nonneg_left hga (by positivity)
    calc
      ‖st.x - st.z cfg‖ = √(‖st.x - st.z cfg‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((|(1 - cfg.α) / cfg.α| * (|cfg.effLR * cfg.η_l| * (√(d : ℝ) * G_g * G_ϑ))) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq (by positivity)
  have hz_bd : ‖st.z cfg - x₀‖ ≤ B_z := by
    have htri : ‖st.z cfg - x₀‖ ≤ ‖st.x - st.z cfg‖ + ‖st.x - x₀‖ := by
      calc
        ‖st.z cfg - x₀‖ = ‖-(st.x - st.z cfg) + (st.x - x₀)‖ := by congr 1; abel
        _ ≤ ‖-(st.x - st.z cfg)‖ + ‖st.x - x₀‖ := norm_add_le _ _
        _ = ‖st.x - st.z cfg‖ + ‖st.x - x₀‖ := by rw [norm_neg]
    dsimp only [B_z]
    linarith
  have h1_ub := hSmooth.global_descent_le hm x₀ (st.z cfg)
  have h2_ub := hSmooth.global_descent_le hm (st.z cfg) x₀
  have hg1 : ‖globalGrad gradF_loc x₀‖ ≤ √(d : ℝ) * G_g :=
    norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn (h2.globalGrad_bounds hm x₀).1
  have hg2 : ‖globalGrad gradF_loc (st.z cfg)‖ ≤ √(d : ℝ) * G_g :=
    norm_le_sqrt_dim_mul_of_linfNorm_le hG_nn (h2.globalGrad_bounds hm (st.z cfg)).1
  have hB_nn : 0 ≤ B_z := by dsimp only [B_z]; positivity
  have hupper : globalObj F_loc (st.z cfg) - globalObj F_loc x₀ ≤
      √(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2 := by
    have hin := (norm_inner_le_norm (𝕜 := ℝ) (globalGrad gradF_loc x₀)
      (st.z cfg - x₀)).trans (mul_le_mul hg1 hz_bd (norm_nonneg _) (by positivity))
    have hsq : (L / 2) * ‖st.z cfg - x₀‖ ^ 2 ≤ (L / 2) * B_z ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_bd 2) (by positivity)
    linarith [(le_abs_self _).trans hin]
  have hlower : -(√(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2) ≤
      globalObj F_loc (st.z cfg) - globalObj F_loc x₀ := by
    have hrev : ‖x₀ - st.z cfg‖ ≤ B_z := by rwa [norm_sub_rev]
    have hin := (norm_inner_le_norm (𝕜 := ℝ) (globalGrad gradF_loc (st.z cfg))
      (x₀ - st.z cfg)).trans (mul_le_mul hg2 hrev (norm_nonneg _) (by positivity))
    have hsq : (L / 2) * ‖x₀ - st.z cfg‖ ^ 2 ≤ (L / 2) * B_z ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrev 2) (by positivity)
    linarith [(le_abs_self _).trans hin]
  have habs_diff : |globalObj F_loc (st.z cfg) - globalObj F_loc x₀| ≤
      √(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2 :=
    abs_le.mpr ⟨hlower, hupper⟩
  rw [Real.norm_eq_abs]
  calc
    |globalObj F_loc (st.z cfg)|
      = |(globalObj F_loc (st.z cfg) - globalObj F_loc x₀) + globalObj F_loc x₀| := by ring_nf
    _ ≤ |globalObj F_loc (st.z cfg) - globalObj F_loc x₀| + |globalObj F_loc x₀| :=
        abs_add_le _ _
    _ ≤ |globalObj F_loc x₀| + √(d : ℝ) * G_g * B_z + (L / 2) * B_z ^ 2 := by linarith

private lemma integrable_prefixRollout_v_sum {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun hist : Fin t → RoundSample m cfg.K Ω ↦
        ∑ j : Fin d, (prefixRollout cfg gradF_loc g_est x₀ t hist).v j)
      (Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ) := by
  have _ : ∀ _ : Fin t, IsProbabilityMeasure (roundMeasure m S cfg.K μ) :=
    fun _ ↦ isProbabilityMeasure_roundMeasure hSm μ
  have hv_meas := (measurable_prefixRollout cfg gradF_loc g_est hGrad_meas hGest_meas x₀ t).2.1
  have hmeas : Measurable (fun hist : Fin t → RoundSample m cfg.K Ω ↦
      ∑ j : Fin d, (prefixRollout cfg gradF_loc g_est x₀ t hist).v j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp hv_meas)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((d : ℝ) * G_g ^ 2) ?_
  filter_upwards [ae_prefixGood hS μ] with hist hgood
  have hv := (prefixRollout_invariants cfg hK hηg hηl hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ
    gradF_loc g_est h2 x₀ t hist hgood).2.2.1
  rw [Real.norm_eq_abs]
  calc
    |∑ j : Fin d, (prefixRollout cfg gradF_loc g_est x₀ t hist).v j|
      ≤ ∑ j : Fin d, |(prefixRollout cfg gradF_loc g_est x₀ t hist).v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, G_g ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_of_nonneg ((sq_nonneg cfg.ε_v).trans (hv j).1)]
        exact (hv j).2
    _ = (d : ℝ) * G_g ^ 2 := by simp

private lemma integrable_prefixRollout_grad_sq {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hSm : S ≤ m)
    {G_g : ℝ}
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun hist : Fin t → RoundSample m cfg.K Ω ↦
        ‖globalGrad gradF_loc ((prefixRollout cfg gradF_loc g_est x₀ t hist).z cfg)‖ ^ 2)
      (Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ) := by
  have _ : ∀ _ : Fin t, IsProbabilityMeasure (roundMeasure m S cfg.K μ) :=
    fun _ ↦ isProbabilityMeasure_roundMeasure hSm μ
  have hz_meas := measurable_prefixRollout_z cfg gradF_loc g_est hGrad_meas hGest_meas x₀ t
  have hGlob_meas : Measurable (globalGrad gradF_loc) := by
    have hrew : globalGrad gradF_loc = fun x ↦ (1 / (m : ℝ)) • ∑ i : Fin m, gradF_loc i x :=
      funext (globalGrad_def gradF_loc)
    rw [hrew]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ hGrad_meas i).const_smul (1 / (m : ℝ))
  refine Integrable.of_bound ((hGlob_meas.comp hz_meas).norm.pow_const 2).aestronglyMeasurable
    ((d : ℝ) * G_g ^ 2) (Filter.Eventually.of_forall fun hist ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (h2.globalGrad_bounds hm _).2

/-- Integrability of `globalObj F_loc ((trajRollout ... t ω).z cfg)` over `trajMeasure`. -/
theorem integrable_trajRollout_obj {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ L : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hSmooth : AssumptionSmoothness F_loc gradF_loc L)
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω : TrajSample m cfg.K Ω ↦
        globalObj F_loc ((trajRollout cfg gradF_loc g_est x₀ ω t).z cfg))
      (trajMeasure m S cfg.K μ) := by
  have _ : IsProbabilityMeasure (roundMeasure m S cfg.K μ) :=
    isProbabilityMeasure_roundMeasure hSm μ
  have hpi := integrable_prefixRollout_obj μ cfg hm hS hSm hK hηg hηl hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hα0 hα1 hε hεG hGϑ F_loc gradF_loc g_est hSmooth hGest_meas h2 x₀ t
  have hmp := measurePreserving_prefixRestrict (roundMeasure m S cfg.K μ) t
  have hcomp := (hmp.integrable_comp hpi.aestronglyMeasurable).mpr hpi
  simpa only [Function.comp_def, ← trajRollout_eq_prefixRollout, trajMeasure_def] using hcomp

/-- Uniform multi-round bound on `𝔼‖g_a^t‖^2` over `trajMeasure m S cfg.K μ`
(`src/appendix.tex:525-532`, repaired with `constGc_repaired`). -/
theorem traj_g_a_norm_sq_le {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ σ_l σ_g σ_u : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω : TrajSample m cfg.K Ω,
        ‖(trajRollout cfg gradF_loc g_est x₀ ω t).g_a‖ ^ 2 ∂trajMeasure m S cfg.K μ ≤
      constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u := by
  have _ : IsProbabilityMeasure (roundMeasure m S cfg.K μ) :=
    isProbabilityMeasure_roundMeasure hSm μ
  have _ : IsProbabilityMeasure (trajMeasure m S cfg.K μ) :=
    isProbabilityMeasure_trajMeasure hSm μ
  let Gc := constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
  have hGc_nn : 0 ≤ Gc := by
    dsimp only [Gc]
    rw [constGc_repaired_def]
    have hG_nn : 0 ≤ G_g := h2.G_g_nonneg
    positivity
  have hinit : ∫ ω : TrajSample m cfg.K Ω,
      ‖(trajRollout cfg gradF_loc g_est x₀ ω 0).g_a‖ ^ 2 ∂trajMeasure m S cfg.K μ = 0 := by
    simp
  refine (ga_norm_sq_recursion_le hα1 hGc_nn
    (fun n ↦ ∫ ω : TrajSample m cfg.K Ω,
      ‖(trajRollout cfg gradF_loc g_est x₀ ω n).g_a‖ ^ 2 ∂trajMeasure m S cfg.K μ)
    hinit (fun n ↦ ?_) t).2
  let Φ : (Fin (n + 1) → RoundSample m cfg.K Ω) → ℝ := fun h ↦
    ‖(prefixRollout cfg gradF_loc g_est x₀ (n + 1) h).g_a‖ ^ 2
  let Ψ : (Fin n → RoundSample m cfg.K Ω) → ℝ := fun hist ↦
    cfg.α * Gc + (1 - cfg.α) * ‖(prefixRollout cfg gradF_loc g_est x₀ n hist).g_a‖ ^ 2
  have hΦ_int := integrable_prefixRollout_ga_sq μ cfg hS hSm hK hηg hηl hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hα0 hα1 hε hεG hGϑ gradF_loc g_est hGrad_meas h1.meas h2 x₀ (n + 1)
  have hga_n_int := integrable_prefixRollout_ga_sq μ cfg hS hSm hK hηg hηl hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hα0 hα1 hε hεG hGϑ gradF_loc g_est hGrad_meas h1.meas h2 x₀ n
  have hΨ_int : Integrable Ψ (Measure.pi fun _ : Fin n ↦ roundMeasure m S cfg.K μ) :=
    (integrable_const _).add (hga_n_int.const_mul _)
  have hstep : ∀ᵐ hist ∂(Measure.pi fun _ : Fin n ↦ roundMeasure m S cfg.K μ),
      ∫ p, Φ (Fin.snoc hist p) ∂roundMeasure m S cfg.K μ ≤ Ψ hist := by
    filter_upwards [ae_prefixGood hS μ] with hist hgood
    obtain ⟨_, _, hv, hga_pst, _⟩ := prefixRollout_invariants cfg hK hηg hηl hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hα0 hα1 hε hεG hGϑ gradF_loc g_est h2 x₀ n hist hgood
    let pst := prefixRollout cfg gradF_loc g_est x₀ n hist
    have hdir := integral_roundMeasure_roundAdaptiveDirection_sq_le μ cfg hS hSm hK hβ₁0 hβ₁1
      hβ₂0 hβ₂1 hε hεG hGϑ pst (fun j ↦ (hv j).1) (fun j ↦ (hv j).2) gradF_loc g_est
      hGrad_meas h1 h2 hHet hGlob
    have hLHS_int := integrable_roundStep_ga_sq μ cfg hS hSm hK hηg hηl hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hα0 hα1 hε hεG hGϑ pst (fun j ↦ (hv j).1) (fun j ↦ (hv j).2) hga_pst gradF_loc g_est
      hGrad_meas h1.meas h2
    have hdir_int := integrable_roundAdaptiveDirection_sq μ cfg hS hSm hK hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hε hεG hGϑ pst (fun j ↦ (hv j).1) (fun j ↦ (hv j).2) gradF_loc g_est hGrad_meas h1.meas h2
    have hRHS_int : Integrable (fun p : RoundSample m cfg.K Ω ↦
        cfg.α * ‖roundAdaptiveDirection cfg p.1 pst
          (roundLocalGrad cfg pst gradF_loc g_est p.2)‖ ^ 2 + (1 - cfg.α) * ‖pst.g_a‖ ^ 2)
        (roundMeasure m S cfg.K μ) :=
      (hdir_int.const_mul _).add (integrable_const _)
    have hae_pt : ∀ᵐ p ∂roundMeasure m S cfg.K μ,
        Φ (Fin.snoc hist p) ≤
          cfg.α * ‖roundAdaptiveDirection cfg p.1 pst
            (roundLocalGrad cfg pst gradF_loc g_est p.2)‖ ^ 2 + (1 - cfg.α) * ‖pst.g_a‖ ^ 2 := by
      filter_upwards [ae_roundMeasure_nonempty hS μ] with p hp_ne
      dsimp only [Φ, pst]
      rw [prefixRollout_snoc]
      exact norm_fedLADARoundStep_g_a_sq_le cfg hηg hηl hK.ne' hα0.le hα1 hp_ne pst
        (roundLocalGrad cfg pst gradF_loc g_est p.2)
    have hrew_snoc : (fun p : RoundSample m cfg.K Ω ↦ Φ (Fin.snoc hist p)) =
        fun p ↦ ‖(fedLADARoundStep cfg p.1 pst
          (roundLocalGrad cfg pst gradF_loc g_est p.2)).g_a‖ ^ 2 := by
      ext p; dsimp only [Φ, pst]; rw [prefixRollout_snoc]
    have hmono := integral_mono_ae (by rwa [hrew_snoc]) hRHS_int hae_pt
    rw [integral_add (hdir_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    dsimp only [Ψ, pst]
    linarith [mul_le_mul_of_nonneg_left hdir hα0.le]
  have hlift := traj_step_cond_le_ae (roundMeasure m S cfg.K μ) n Φ Ψ hΦ_int hΨ_int hstep
  have htraj_ga : Integrable (fun ω : TrajSample m cfg.K Ω ↦
      ‖(trajRollout cfg gradF_loc g_est x₀ ω n).g_a‖ ^ 2) (trajMeasure m S cfg.K μ) := by
    have hmp := measurePreserving_prefixRestrict (roundMeasure m S cfg.K μ) n
    have hcomp := (hmp.integrable_comp hga_n_int.aestronglyMeasurable).mpr hga_n_int
    simpa only [Function.comp_def, ← trajRollout_eq_prefixRollout, trajMeasure_def] using hcomp
  have hLHS_eq :
      ∫ ω, Φ (prefixRestrict (n + 1) ω) ∂(Measure.infinitePi fun _ ↦ roundMeasure m S cfg.K μ) =
        ∫ ω, ‖(trajRollout cfg gradF_loc g_est x₀ ω (n + 1)).g_a‖ ^ 2
          ∂trajMeasure m S cfg.K μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Φ]
    rw [← trajRollout_eq_prefixRollout]
  have hRHS_eq :
      ∫ ω, Ψ (prefixRestrict n ω) ∂(Measure.infinitePi fun _ ↦ roundMeasure m S cfg.K μ) =
        cfg.α * Gc + (1 - cfg.α) *
          ∫ ω, ‖(trajRollout cfg gradF_loc g_est x₀ ω n).g_a‖ ^ 2
            ∂trajMeasure m S cfg.K μ := by
    have hrew : (fun ω ↦ Ψ (prefixRestrict n ω)) = fun ω ↦
        cfg.α * Gc + (1 - cfg.α) * ‖(trajRollout cfg gradF_loc g_est x₀ ω n).g_a‖ ^ 2 := by
      ext ω
      dsimp only [Ψ]
      rw [← trajRollout_eq_prefixRollout]
    rw [hrew, ← trajMeasure_def, integral_add (integrable_const _) (htraj_ga.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [hLHS_eq, hRHS_eq] at hlift
  exact hlift

/-- **Multi-Round Expected Smooth Descent over `trajMeasure` (`1 ≤ S ≤ m`)**
(`src/appendix.tex:562-595`): integrates `round_expected_descent_partial_le` against the history
distribution on rounds `0..t-1` via `traj_step_cond_le_ae` and eliminates `‖g_a^t‖^2` via
`traj_g_a_norm_sq_le`. -/
theorem traj_round_expected_descent_partial_le {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hη_g : 0 < cfg.η_g) (hη_l : 0 < cfg.η_l)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    (hC : 0 < constC cfg.β₁ cfg.K)
    {G_g G_ϑ ϑ_min L σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (hϑ_min_nn : 0 ≤ ϑ_min) (hϑ_min_le : ϑ_min ≤ 1 / G_g) (hμ : 0 < μ_y)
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
    (hη_part : 36 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m S ≤ constC cfg.β₁ cfg.K)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let τM := trajMeasure m S cfg.K μ
    let st := trajRollout cfg gradF_loc g_est x₀
    let η_eff := cfg.effLR * cfg.η_l
    let pRatio := partialRatio m S
    let C_eff := constC_eff cfg.β₁ cfg.K m S
    let a := 1 / (2 * (cfg.K : ℝ) - 1)
    let Gc := constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
    let B_coef :=
      cfg.η_l ^ 2 * ((1 + μ_y) * G_ϑ * L ^ 2 *
          (constC2_repaired cfg.α a cfg.K * Gc +
            constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * constSigmaSq σ_l σ_g σ_u)) +
        η_eff ^ 2 * ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc)
    ∫ ω, globalObj F_loc ((st ω (t + 1)).z cfg) ∂τM -
        ∫ ω, globalObj F_loc ((st ω t).z cfg) ∂τM ≤
      -(η_eff * C_eff * ϑ_min) *
          ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM +
        η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ))) +
        (η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
          η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))) *
          (∫ ω, ∑ j : Fin d, (st ω (t + 1)).v j ∂τM -
            ∫ ω, ∑ j : Fin d, (st ω t).v j ∂τM) +
        η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) * B_coef +
        18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * σ_g ^ 2 := by
  intro τM st η_eff pRatio C_eff a Gc B_coef
  have hrm_prob := isProbabilityMeasure_roundMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hτ_prob := isProbabilityMeasure_trajMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hL : 0 ≤ L := hSmooth.L_nonneg
  have hGϑ_nn : 0 ≤ G_ϑ := le_trans (by positivity) hGϑ
  have hMeas_F := measurable_of_assumptionSmoothness hSmooth
  have hGrad_meas := hMeas_F.1
  let c_v : ℝ := η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
    η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))
  let Φ : (Fin (t + 1) → RoundSample m cfg.K Ω) → ℝ := fun h ↦
    globalObj F_loc ((prefixRollout cfg gradF_loc g_est x₀ (t + 1) h).z cfg) -
      c_v * ∑ j : Fin d, (prefixRollout cfg gradF_loc g_est x₀ (t + 1) h).v j
  let Ψ : (Fin t → RoundSample m cfg.K Ω) → ℝ := fun hist ↦
    let pst := prefixRollout cfg gradF_loc g_est x₀ t hist
    globalObj F_loc (pst.z cfg) - c_v * ∑ j : Fin d, pst.v j -
      (η_eff * C_eff * ϑ_min) * ‖globalGrad gradF_loc (pst.z cfg)‖ ^ 2 +
      η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ))) +
      η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) *
        roundWindowBga cfg L G_ϑ μ_y ‖pst.g_a‖ σ_l σ_g σ_u +
      18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * σ_g ^ 2
  have hObj_t1 := integrable_prefixRollout_obj μ cfg hm hS hSm hK hη_g.ne' hη_l.ne' hβ₁0 hβ₁1.le
    hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ F_loc gradF_loc g_est hSmooth h1.meas h2 x₀ (t + 1)
  have hObj_t := integrable_prefixRollout_obj μ cfg hm hS hSm hK hη_g.ne' hη_l.ne' hβ₁0 hβ₁1.le
    hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ F_loc gradF_loc g_est hSmooth h1.meas h2 x₀ t
  have hV_t1 := integrable_prefixRollout_v_sum μ cfg hS hSm hK hη_g.ne' hη_l.ne' hβ₁0 hβ₁1.le
    hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ gradF_loc g_est hGrad_meas h1.meas h2 x₀ (t + 1)
  have hV_t := integrable_prefixRollout_v_sum μ cfg hS hSm hK hη_g.ne' hη_l.ne' hβ₁0 hβ₁1.le
    hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ gradF_loc g_est hGrad_meas h1.meas h2 x₀ t
  have hG_t := integrable_prefixRollout_grad_sq μ cfg hm hSm gradF_loc g_est hGrad_meas h1.meas
    h2 x₀ t
  have hGa_t := integrable_prefixRollout_ga_sq μ cfg hS hSm hK hη_g.ne' hη_l.ne' hβ₁0 hβ₁1.le
    hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ gradF_loc g_est hGrad_meas h1.meas h2 x₀ t
  have hΦ_int : Integrable Φ (Measure.pi fun _ : Fin (t + 1) ↦ roundMeasure m S cfg.K μ) :=
    hObj_t1.sub (hV_t1.const_mul c_v)
  let w_ga :=
    cfg.η_l ^ 2 * ((1 + μ_y) * G_ϑ * L ^ 2 * constC2_repaired cfg.α a cfg.K) +
      η_eff ^ 2 * ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2)
  let w_0 :=
    cfg.η_l ^ 2 *
      ((1 + μ_y) * G_ϑ * L ^ 2 *
        (constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * constSigmaSq σ_l σ_g σ_u))
  have hBga_lin : ∀ n, roundWindowBga cfg L G_ϑ μ_y n σ_l σ_g σ_u = w_ga * n ^ 2 + w_0 := fun n ↦
    roundWindowBga_eq_linear cfg L G_ϑ μ_y n σ_l σ_g σ_u
  have hΨ_int : Integrable Ψ (Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ) := by
    have h1_int : Integrable (fun hist : Fin t → RoundSample m cfg.K Ω ↦
        globalObj F_loc ((prefixRollout cfg gradF_loc g_est x₀ t hist).z cfg) -
          c_v * ∑ j : Fin d, (prefixRollout cfg gradF_loc g_est x₀ t hist).v j)
        (Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ) :=
      hObj_t.sub (hV_t.const_mul c_v)
    have h2_int : Integrable (fun hist : Fin t → RoundSample m cfg.K Ω ↦
        globalObj F_loc ((prefixRollout cfg gradF_loc g_est x₀ t hist).z cfg) -
          c_v * ∑ j : Fin d, (prefixRollout cfg gradF_loc g_est x₀ t hist).v j -
          (η_eff * C_eff * ϑ_min) *
            ‖globalGrad gradF_loc ((prefixRollout cfg gradF_loc g_est x₀ t hist).z cfg)‖ ^ 2)
        (Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ) :=
      h1_int.sub (hG_t.const_mul (η_eff * C_eff * ϑ_min))
    have h3_int : Integrable (fun hist : Fin t → RoundSample m cfg.K Ω ↦
        globalObj F_loc ((prefixRollout cfg gradF_loc g_est x₀ t hist).z cfg) -
          c_v * ∑ j : Fin d, (prefixRollout cfg gradF_loc g_est x₀ t hist).v j -
          (η_eff * C_eff * ϑ_min) *
            ‖globalGrad gradF_loc ((prefixRollout cfg gradF_loc g_est x₀ t hist).z cfg)‖ ^ 2 +
          η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ))))
        (Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ) :=
      h2_int.add (integrable_const _)
    have hBga_int : Integrable (fun hist : Fin t → RoundSample m cfg.K Ω ↦
        roundWindowBga cfg L G_ϑ μ_y
          ‖(prefixRollout cfg gradF_loc g_est x₀ t hist).g_a‖ σ_l σ_g σ_u)
        (Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ) := by
      simp_rw [hBga_lin]
      exact (hGa_t.const_mul w_ga).add (integrable_const w_0)
    exact (h3_int.add (hBga_int.const_mul _)).add
      (integrable_const (18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * σ_g ^ 2))
  have hstep : ∀ᵐ hist ∂(Measure.pi fun _ : Fin t ↦ roundMeasure m S cfg.K μ),
      ∫ p, Φ (Fin.snoc hist p) ∂roundMeasure m S cfg.K μ ≤ Ψ hist := by
    filter_upwards [ae_prefixGood hS μ] with hist hgood
    obtain ⟨hprev, hxz, hv, _, _⟩ := prefixRollout_invariants cfg hK hη_g.ne' hη_l.ne' hβ₁0
      hβ₁1.le hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ gradF_loc g_est h2 x₀ t hist hgood
    let pst := prefixRollout cfg gradF_loc g_est x₀ t hist
    have hϑ_min : ∀ j : Fin d, ϑ_min ≤ invSqrt pst.v j := fun j ↦ by
      have hb := fedLADALocalRollout_vartheta_bounds (st := fedLADALocalInit pst.x pst.v)
        hε hεG (fun i ↦ (hv i).1) (fun i ↦ (hv i).2)
      exact hϑ_min_le.trans (hb.1 j).1
    have hdesc := round_expected_descent_partial_le μ cfg hm hS hSm hK hη_g.le hη_l.le
      hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hC hε hεG hGϑ hϑ_min_nn hμ pst hprev hxz
      (fun j ↦ (hv j).1) (fun j ↦ (hv j).2) hϑ_min F_loc gradF_loc g_est
      hSmooth h1 h2 hHet hGlob hη_drift hη_L hη_part
    have hStepObj := integrable_roundStep_obj μ cfg hm hSm hβ₁0 hβ₁1.le hβ₂0 hβ₂1 hα0
      hε hεG hGϑ pst (fun j ↦ (hv j).1) (fun j ↦ (hv j).2) F_loc gradF_loc g_est hSmooth h1.meas
      h2
    have hStepV := integrable_roundStep_v_sum μ cfg hSm hβ₂0 hβ₂1 pst (fun j ↦ (hv j).1)
      (fun j ↦ (hv j).2) gradF_loc g_est hGrad_meas h1.meas h2
    have hrew_Φ : (fun p : RoundSample m cfg.K Ω ↦ Φ (Fin.snoc hist p)) = fun p ↦
        globalObj F_loc ((fedLADARoundStep cfg p.1 pst
            (roundLocalGrad cfg pst gradF_loc g_est p.2)).z cfg) -
          c_v * ∑ j : Fin d, (fedLADARoundStep cfg p.1 pst
            (roundLocalGrad cfg pst gradF_loc g_est p.2)).v j := by
      ext p
      dsimp only [Φ, pst]
      rw [prefixRollout_snoc]
    dsimp only at hdesc
    simp_rw [Finset.sum_sub_distrib] at hdesc
    rw [hrew_Φ, integral_sub hStepObj (hStepV.const_mul c_v), integral_const_mul]
    rw [integral_sub hStepObj (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_sub hStepV (integrable_const _), integral_const, probReal_univ, one_smul] at hdesc
    dsimp only [Ψ, pst, c_v, η_eff, pRatio, C_eff] at hdesc ⊢
    linarith
  have hlift := traj_step_cond_le_ae (roundMeasure m S cfg.K μ) t Φ Ψ hΦ_int hΨ_int hstep
  have hmp_t1 := measurePreserving_prefixRestrict (roundMeasure m S cfg.K μ) (t + 1)
  have hmp_t := measurePreserving_prefixRestrict (roundMeasure m S cfg.K μ) t
  have hT_obj1 : Integrable (fun ω ↦ globalObj F_loc ((st ω (t + 1)).z cfg)) τM := by
    have hc := (hmp_t1.integrable_comp hObj_t1.aestronglyMeasurable).mpr hObj_t1
    simpa only [Function.comp_def, ← trajRollout_eq_prefixRollout, st, τM, trajMeasure_def] using hc
  have hT_obj0 : Integrable (fun ω ↦ globalObj F_loc ((st ω t).z cfg)) τM := by
    have hc := (hmp_t.integrable_comp hObj_t.aestronglyMeasurable).mpr hObj_t
    simpa only [Function.comp_def, ← trajRollout_eq_prefixRollout, st, τM, trajMeasure_def] using hc
  have hT_v1 : Integrable (fun ω ↦ ∑ j : Fin d, (st ω (t + 1)).v j) τM := by
    have hc := (hmp_t1.integrable_comp hV_t1.aestronglyMeasurable).mpr hV_t1
    simpa only [Function.comp_def, ← trajRollout_eq_prefixRollout, st, τM, trajMeasure_def] using hc
  have hT_v0 : Integrable (fun ω ↦ ∑ j : Fin d, (st ω t).v j) τM := by
    have hc := (hmp_t.integrable_comp hV_t.aestronglyMeasurable).mpr hV_t
    simpa only [Function.comp_def, ← trajRollout_eq_prefixRollout, st, τM, trajMeasure_def] using hc
  have hT_grad : Integrable (fun ω ↦ ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2) τM := by
    have hc := (hmp_t.integrable_comp hG_t.aestronglyMeasurable).mpr hG_t
    simpa only [Function.comp_def, ← trajRollout_eq_prefixRollout, st, τM, trajMeasure_def] using hc
  have hT_ga : Integrable (fun ω ↦ ‖(st ω t).g_a‖ ^ 2) τM := by
    have hc := (hmp_t.integrable_comp hGa_t.aestronglyMeasurable).mpr hGa_t
    simpa only [Function.comp_def, ← trajRollout_eq_prefixRollout, st, τM, trajMeasure_def] using hc
  have hLHS_eq :
      ∫ ω, Φ (prefixRestrict (t + 1) ω) ∂(Measure.infinitePi fun _ ↦ roundMeasure m S cfg.K μ) =
        ∫ ω, globalObj F_loc ((st ω (t + 1)).z cfg) ∂τM -
          c_v * ∫ ω, ∑ j : Fin d, (st ω (t + 1)).v j ∂τM := by
    have hrew : (fun ω ↦ Φ (prefixRestrict (t + 1) ω)) = fun ω ↦
        globalObj F_loc ((st ω (t + 1)).z cfg) - c_v * ∑ j : Fin d, (st ω (t + 1)).v j := by
      ext ω; dsimp only [Φ, st]; rw [← trajRollout_eq_prefixRollout]
    rw [hrew, ← trajMeasure_def, integral_sub hT_obj1 (hT_v1.const_mul c_v), integral_const_mul]
  have hRHS_eq :
      ∫ ω, Ψ (prefixRestrict t ω) ∂(Measure.infinitePi fun _ ↦ roundMeasure m S cfg.K μ) =
        ∫ ω, globalObj F_loc ((st ω t).z cfg) ∂τM -
          c_v * ∫ ω, ∑ j : Fin d, (st ω t).v j ∂τM -
          (η_eff * C_eff * ϑ_min) * ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM +
          η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ))) +
          η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) *
            (w_ga * ∫ ω, ‖(st ω t).g_a‖ ^ 2 ∂τM + w_0) +
          18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * σ_g ^ 2 := by
    have hrew : (fun ω ↦ Ψ (prefixRestrict t ω)) = fun ω ↦
        globalObj F_loc ((st ω t).z cfg) - c_v * ∑ j : Fin d, (st ω t).v j -
          (η_eff * C_eff * ϑ_min) * ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 +
          η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ))) +
          η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) *
            (w_ga * ‖(st ω t).g_a‖ ^ 2 + w_0) +
          18 * L * G_ϑ ^ 2 * η_eff ^ 2 * pRatio * σ_g ^ 2 := by
      ext ω; dsimp only [Ψ, st]; rw [← trajRollout_eq_prefixRollout, hBga_lin]
    have h1' : Integrable (fun ω ↦ globalObj F_loc ((st ω t).z cfg) -
        c_v * ∑ j : Fin d, (st ω t).v j) τM :=
      hT_obj0.sub (hT_v0.const_mul c_v)
    have h2' : Integrable (fun ω ↦ globalObj F_loc ((st ω t).z cfg) -
        c_v * ∑ j : Fin d, (st ω t).v j -
        (η_eff * C_eff * ϑ_min) * ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2) τM :=
      h1'.sub (hT_grad.const_mul (η_eff * C_eff * ϑ_min))
    have h3' : Integrable (fun ω ↦ globalObj F_loc ((st ω t).z cfg) -
        c_v * ∑ j : Fin d, (st ω t).v j -
        (η_eff * C_eff * ϑ_min) * ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 +
        η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ)))) τM :=
      h2'.add (integrable_const _)
    have hBga_T : Integrable (fun ω ↦
        η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) *
          (w_ga * ‖(st ω t).g_a‖ ^ 2 + w_0)) τM :=
      ((hT_ga.const_mul w_ga).add (integrable_const w_0)).const_mul _
    have h4' : Integrable (fun ω ↦ globalObj F_loc ((st ω t).z cfg) -
        c_v * ∑ j : Fin d, (st ω t).v j -
        (η_eff * C_eff * ϑ_min) * ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 +
        η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ))) +
        η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) *
          (w_ga * ‖(st ω t).g_a‖ ^ 2 + w_0)) τM :=
      h3'.add hBga_T
    rw [hrew, ← trajMeasure_def, integral_add h4' (integrable_const _),
      integral_add h3' hBga_T, integral_add h2' (integrable_const _),
      integral_sub h1' (hT_grad.const_mul _), integral_sub hT_obj0 (hT_v0.const_mul c_v),
      integral_const_mul c_v, integral_const_mul (η_eff * C_eff * ϑ_min),
      integral_const_mul (η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio)),
      integral_add (hT_ga.const_mul w_ga) (integrable_const w_0), integral_const_mul w_ga,
      integral_const, integral_const, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [hLHS_eq, hRHS_eq] at hlift
  have hga_bound := traj_g_a_norm_sq_le μ cfg hS hSm hK hη_g.ne' hη_l.ne' hβ₁0 hβ₁1.le
    hβ₂0 hβ₂1 hα0 hα1 hε hεG hGϑ gradF_loc g_est hGrad_meas h1 h2 hHet hGlob x₀ t
  have hw_ga_nn : 0 ≤ w_ga := by
    dsimp only [w_ga, a, η_eff]
    have hK1 : (1 : ℝ) ≤ cfg.K := Nat.one_le_cast.mpr hK
    have ha_pos : 0 < 1 / (2 * (cfg.K : ℝ) - 1) := div_pos one_pos (by linarith)
    have hC2_nn : 0 ≤ constC2_repaired cfg.α (1 / (2 * (cfg.K : ℝ) - 1)) cfg.K := by
      rw [constC2_repaired_def]
      have : 0 ≤ 1 - cfg.α := sub_nonneg.mpr hα1
      positivity
    positivity
  have hB_eq : w_ga * Gc + w_0 = B_coef := by
    dsimp only [w_ga, w_0, B_coef, a, Gc]
    ring
  have hpRatio_nn : 0 ≤ pRatio := partialRatio_nonneg hSm
  have hη_eff_nn : 0 ≤ η_eff := by
    dsimp only [η_eff]; rw [FedLADAParams.effLR_def]; positivity
  have hcoeff_nn : 0 ≤ η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) := by positivity
  have hBga_le :
      η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) *
          (w_ga * ∫ ω, ‖(st ω t).g_a‖ ^ 2 ∂τM + w_0) ≤
        η_eff * (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) * B_coef := by
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
    rw [← hB_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hga_bound hw_ga_nn) le_rfl
  have hcv_eq :
      c_v * (∫ ω, ∑ j : Fin d, (st ω (t + 1)).v j ∂τM -
          ∫ ω, ∑ j : Fin d, (st ω t).v j ∂τM) =
        c_v * ∫ ω, ∑ j : Fin d, (st ω (t + 1)).v j ∂τM -
          c_v * ∫ ω, ∑ j : Fin d, (st ω t).v j ∂τM := by
    ring
  dsimp only [τM, st, η_eff, pRatio, C_eff, a, Gc, B_coef, c_v] at hlift hBga_le hcv_eq ⊢
  linarith

/-- **Multi-Round Expected Smooth Descent over `trajMeasure` under Full Participation (`S = m`)**
(`src/appendix.tex:562-595`): specialization of `traj_round_expected_descent_partial_le`
at `S = m`. -/
theorem traj_round_expected_descent_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hm : 0 < m) (hK : 0 < cfg.K)
    (hη_g : 0 < cfg.η_g) (hη_l : 0 < cfg.η_l)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ < 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1)
    (hC : 0 < constC cfg.β₁ cfg.K)
    {G_g G_ϑ ϑ_min L σ_l σ_g σ_u μ_y : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (hϑ_min_nn : 0 ≤ ϑ_min) (hϑ_min_le : ϑ_min ≤ 1 / G_g) (hμ : 0 < μ_y)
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
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let τM := trajMeasure m m cfg.K μ
    let st := trajRollout cfg gradF_loc g_est x₀
    let η_eff := cfg.effLR * cfg.η_l
    let a := 1 / (2 * (cfg.K : ℝ) - 1)
    let Gc := constGc_repaired d m cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
    let B_coef :=
      cfg.η_l ^ 2 * ((1 + μ_y) * G_ϑ * L ^ 2 *
          (constC2_repaired cfg.α a cfg.K * Gc +
            constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * constSigmaSq σ_l σ_g σ_u)) +
        η_eff ^ 2 * ((1 + 1 / μ_y) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc)
    ∫ ω, globalObj F_loc ((st ω (t + 1)).z cfg) ∂τM -
        ∫ ω, globalObj F_loc ((st ω t).z cfg) ∂τM ≤
      -(η_eff * constC cfg.β₁ cfg.K * ϑ_min) *
          ∫ ω, ‖globalGrad gradF_loc ((st ω t).z cfg)‖ ^ 2 ∂τM +
        η_eff ^ 2 * (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / ((m : ℝ) * (cfg.K : ℝ))) +
        (η_eff ^ 2 * (G_g ^ 2 * L / cfg.ε_v ^ 4) +
          η_eff * (G_g ^ 2 / (2 * cfg.ε_v ^ 3))) *
          (∫ ω, ∑ j : Fin d, (st ω (t + 1)).v j ∂τM -
            ∫ ω, ∑ j : Fin d, (st ω t).v j ∂τM) +
        (η_eff / 2) * B_coef := by
  have hpart :
      36 * L * G_ϑ * (cfg.effLR * cfg.η_l) * partialRatio m m ≤ constC cfg.β₁ cfg.K := by
    rw [partialRatio_self, mul_zero]
    exact hC.le
  have hdesc := traj_round_expected_descent_partial_le μ cfg hm hm le_rfl hK hη_g hη_l
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα0 hα1 hC hε hεG hGϑ hϑ_min_nn hϑ_min_le hμ
    F_loc gradF_loc g_est hSmooth h1 h2 hHet hGlob hη_drift hη_L hpart x₀ t
  simpa only [constC_eff_self, partialRatio_self, mul_zero, add_zero, zero_mul, div_eq_mul_inv,
    one_mul] using hdesc

/-- Expected second-order momentum telescoping bound along `trajRollout`:
`𝔼[∑_j (v^T)_j] - 𝔼[∑_j (v^0)_j] ≤ d * G_g^2` (`src/appendix.tex:599-601`). -/
theorem trajRollout_v_sum_sub_le {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cfg : FedLADAParams)
    (hS : 0 < S) (hSm : S ≤ m) (hK : 0 < cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    {G_g G_ϑ σ_l : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (h1 : AssumptionBoundedStochGrad1 μ gradF_loc g_est σ_l)
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ω, ∑ j : Fin d, (trajRollout cfg gradF_loc g_est x₀ ω T).v j ∂trajMeasure m S cfg.K μ -
        ∫ ω, ∑ j : Fin d, (trajRollout cfg gradF_loc g_est x₀ ω 0).v j ∂trajMeasure m S cfg.K μ ≤
      (d : ℝ) * G_g ^ 2 := by
  have hτ_prob := isProbabilityMeasure_trajMeasure (m := m) (S := S) (K := cfg.K) hSm μ
  have hv_meas := (measurable_trajRollout cfg gradF_loc g_est hGrad_meas h1.meas x₀ T).2.1
  have hT_meas : Measurable (fun ω : TrajSample m cfg.K Ω ↦
      ∑ j : Fin d, (trajRollout cfg gradF_loc g_est x₀ ω T).v j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp hv_meas)
  have hT_int : Integrable (fun ω : TrajSample m cfg.K Ω ↦
      ∑ j : Fin d, (trajRollout cfg gradF_loc g_est x₀ ω T).v j) (trajMeasure m S cfg.K μ) := by
    refine Integrable.of_bound hT_meas.aestronglyMeasurable ((d : ℝ) * G_g ^ 2) ?_
    filter_upwards [ae_trajRollout_uniform_bounds μ hS hSm cfg hK hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hε hεG hGϑ gradF_loc g_est h2 x₀] with ω hω
    have hv := (hω T).2.2.1
    rw [Real.norm_eq_abs]
    calc
      |∑ j : Fin d, (trajRollout cfg gradF_loc g_est x₀ ω T).v j|
        ≤ ∑ j : Fin d, |(trajRollout cfg gradF_loc g_est x₀ ω T).v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, G_g ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_of_nonneg ((sq_nonneg cfg.ε_v).trans (hv j).1)]
          exact (hv j).2
      _ = (d : ℝ) * G_g ^ 2 := by simp
  have hT_le :
      ∫ ω, ∑ j : Fin d, (trajRollout cfg gradF_loc g_est x₀ ω T).v j
          ∂trajMeasure m S cfg.K μ ≤ (d : ℝ) * G_g ^ 2 := by
    have hae : ∀ᵐ ω ∂trajMeasure m S cfg.K μ,
        ∑ j : Fin d, (trajRollout cfg gradF_loc g_est x₀ ω T).v j ≤ (d : ℝ) * G_g ^ 2 := by
      filter_upwards [ae_trajRollout_uniform_bounds μ hS hSm cfg hK hβ₁0 hβ₁1 hβ₂0 hβ₂1
        hε hεG hGϑ gradF_loc g_est h2 x₀] with ω hω
      calc
        ∑ j : Fin d, (trajRollout cfg gradF_loc g_est x₀ ω T).v j
          ≤ ∑ _j : Fin d, G_g ^ 2 := Finset.sum_le_sum fun j _ ↦ ((hω T).2.2.1 j).2
        _ = (d : ℝ) * G_g ^ 2 := by simp
    have hmono := integral_mono_ae hT_int (integrable_const _) hae
    rwa [integral_const, probReal_univ, one_smul] at hmono
  have h0_nn :
      0 ≤ ∫ ω, ∑ j : Fin d, (trajRollout cfg gradF_loc g_est x₀ ω 0).v j
          ∂trajMeasure m S cfg.K μ :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun j _ ↦ by simp [sq_nonneg]
  linarith

end TrajectoryLifting

end

end Papers.arxiv_2308_00522
