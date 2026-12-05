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

public import Papers.arxiv_2308_00522.WindowBounds

import Mathlib.Tactic.Positivity

/-!
# Deterministic Appendix B.2 Bounds and Rollout Estimates for FedLADA

Deterministic Appendix B.2 bounds and recursions for `arXiv:2308.00522v1` built atop
`DriftRecursions` and `WindowBounds`: Hadamard preconditioner lower/upper comparisons,
`R₁` decomposition, `Δ^t` preconditioner drift bound, `R₂` inner-product polarization,
`B_k^t` bound, local momentum and `g_a^t` exponential recursions, `R₃` bound, noise-separated
per-round `roundAdaptiveDirection` bound, rollout `‖g_a^t‖^2` bound, and closed-loop client drift
`fedLADALocalRollout_drift_le`.

## Main declarations

- `Papers.arxiv_2308_00522.mul_norm_sq_le_norm_hadamard_vecSqrt_sq`,
  `Papers.arxiv_2308_00522.norm_hadamard_vecSqrt_sq_le`,
  `Papers.arxiv_2308_00522.norm_hadamard_sq_le_vecSqrt`
- `Papers.arxiv_2308_00522.r1_decomposition_le`,
  `Papers.arxiv_2308_00522.delta_t_bound`,
  `Papers.arxiv_2308_00522.r2_inner_decomposition`,
  `Papers.arxiv_2308_00522.bk_bound`
- `Papers.arxiv_2308_00522.mBar_norm_sq_recursion_le`,
  `Papers.arxiv_2308_00522.ga_norm_sq_recursion_le`,
  `Papers.arxiv_2308_00522.r3_bound`
- `Papers.arxiv_2308_00522.fedLADALocalRollout_m_norm_sq_le`,
  `Papers.arxiv_2308_00522.sum_Icc_fedLADALocalRollout_m_sub_eq`,
  `Papers.arxiv_2308_00522.norm_roundAdaptiveDirection_sq_le`,
  `Papers.arxiv_2308_00522.fedLADARollout_g_a_norm_sq_le`,
  `Papers.arxiv_2308_00522.fedLADALocalRollout_drift_le`

## Source correspondence

- `src/appendix.tex:218-560`: Appendix B.2 bounds on `R₁`, `Δ^t`, `R₂`, `B_k^t`, `ε_k^t`,
  `g_a^t`, and `R₃`.

## Formalization Notes

See `README.md#formalization-notes` for `mul_norm_sq_le_norm_hadamard_vecSqrt_sq`, the
repaired noise-sum coefficient in `sum_Icc_fedLADALocalRollout_m_sub_eq`, and the repaired
constant `constC2_repaired` (without the spurious `G_ϑ^2` factor) in
`fedLADALocalRollout_drift_le`.
-/

@[expose] public section

namespace Papers.arxiv_2308_00522

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

noncomputable section

section AppendixBounds

variable {d m : ℕ}

private lemma sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma sum_vHat_sub_eq_roundStep_v (cfg : FedLADAParams)
    {S_t : Finset (Fin m)} (hS : S_t.Nonempty) (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    (1 / (S_t.card : ℝ)) *
        (∑ i ∈ S_t, ∑ j : Fin d,
          ((fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) cfg.K).vHat j - st.v j)) =
      ∑ j : Fin d, ((fedLADARoundStep cfg S_t st g_t).v j - st.v j) := by
  have hS_pos : (0 : ℝ) < S_t.card := Nat.cast_pos.mpr hS.card_pos
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fedLADARoundStep_v, serverAverage_def, PiLp.smul_apply, smul_eq_mul,
    sum_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp [hS_pos.ne']

private lemma norm_average_double_sum_sq_le {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (f : ι₁ → ι₂ → EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hf : ∀ i ∈ s₁, ∀ j ∈ s₂, ‖f i j‖ ^ 2 ≤ M) :
    ‖(1 / ((s₁.card : ℝ) * (s₂.card : ℝ))) • ∑ i ∈ s₁, ∑ j ∈ s₂, f i j‖ ^ 2 ≤ M := by
  have hs₁_pos : (0 : ℝ) < s₁.card := Nat.cast_pos.mpr hs₁.card_pos
  have hs₂_pos : (0 : ℝ) < s₂.card := Nat.cast_pos.mpr hs₂.card_pos
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have houter :
      ‖∑ i ∈ s₁, ∑ j ∈ s₂, f i j‖ ^ 2 ≤
        (s₁.card : ℝ) * (s₂.card : ℝ) * ∑ i ∈ s₁, ∑ j ∈ s₂, ‖f i j‖ ^ 2 := by
    calc
      ‖∑ i ∈ s₁, ∑ j ∈ s₂, f i j‖ ^ 2
        ≤ (s₁.card : ℝ) * ∑ i ∈ s₁, ‖∑ j ∈ s₂, f i j‖ ^ 2 :=
          norm_sum_sq_le_card_mul_sum s₁ _
      _ ≤ (s₁.card : ℝ) * ∑ i ∈ s₁, ((s₂.card : ℝ) * ∑ j ∈ s₂, ‖f i j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ norm_sum_sq_le_card_mul_sum s₂ _) hs₁_pos.le
      _ = (s₁.card : ℝ) * (s₂.card : ℝ) * ∑ i ∈ s₁, ∑ j ∈ s₂, ‖f i j‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]
  have hsum :
      (∑ i ∈ s₁, ∑ j ∈ s₂, ‖f i j‖ ^ 2) ≤ (s₁.card : ℝ) * (s₂.card : ℝ) * M := by
    calc
      (∑ i ∈ s₁, ∑ j ∈ s₂, ‖f i j‖ ^ 2)
        ≤ ∑ _i ∈ s₁, ∑ _j ∈ s₂, M :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hf i hi j hj
      _ = (s₁.card : ℝ) * (s₂.card : ℝ) * M := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  calc
    (1 / ((s₁.card : ℝ) * (s₂.card : ℝ))) ^ 2 * ‖∑ i ∈ s₁, ∑ j ∈ s₂, f i j‖ ^ 2
      ≤ (1 / ((s₁.card : ℝ) * (s₂.card : ℝ))) ^ 2 *
          ((s₁.card : ℝ) * (s₂.card : ℝ) * ((s₁.card : ℝ) * (s₂.card : ℝ) * M)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact houter.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = M := by field_simp [hs₁_pos.ne', hs₂_pos.ne']

private lemma sum_range_one_sub_mul_pow (β : ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range n, (1 - β) * β ^ r = 1 - β ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    ring

/-- **Repaired Preconditioned Gradient Lower Bound (`src/appendix.tex:306, 569`)**:
if `0 ≤ ϑ_min` and `ϑ_min ≤ ϑ_0 j` for all `j : Fin d`, then
`ϑ_min * ‖x‖^2 ≤ ‖hadamard x (vecSqrt ϑ_0)‖^2`. -/
theorem mul_norm_sq_le_norm_hadamard_vecSqrt_sq
    {x ϑ_0 : EuclideanSpace ℝ (Fin d)} {ϑ_min : ℝ}
    (hϑ_min : 0 ≤ ϑ_min) (hϑ : ∀ j : Fin d, ϑ_min ≤ ϑ_0 j) :
    ϑ_min * ‖x‖ ^ 2 ≤ ‖hadamard x (vecSqrt ϑ_0)‖ ^ 2 := by
  have h1 := mul_norm_sq_le_norm_hadamard_sq (x := x) (y := vecSqrt ϑ_0)
    (Real.sqrt_nonneg ϑ_min) fun j ↦ by
      rw [vecSqrt_apply, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hϑ j)
  rwa [Real.sq_sqrt hϑ_min] at h1

/-- Upper bound `‖hadamard x (vecSqrt ϑ_0)‖^2 ≤ G_ϑ * ‖x‖^2` when `0 ≤ ϑ_0 j` and
`linfNorm ϑ_0 ≤ G_ϑ`. -/
theorem norm_hadamard_vecSqrt_sq_le {x ϑ_0 : EuclideanSpace ℝ (Fin d)} {G_ϑ : ℝ}
    (hϑ0 : ∀ j : Fin d, 0 ≤ ϑ_0 j) (hGϑ : linfNorm ϑ_0 ≤ G_ϑ) :
    ‖hadamard x (vecSqrt ϑ_0)‖ ^ 2 ≤ G_ϑ * ‖x‖ ^ 2 := by
  calc
    ‖hadamard x (vecSqrt ϑ_0)‖ ^ 2
      ≤ ‖x‖ ^ 2 * linfNorm (vecSqrt ϑ_0) ^ 2 := norm_hadamard_sq_le _ _
    _ = ‖x‖ ^ 2 * linfNorm ϑ_0 := by rw [linfNorm_vecSqrt_sq hϑ0]
    _ ≤ ‖x‖ ^ 2 * G_ϑ := mul_le_mul_of_nonneg_left hGϑ (sq_nonneg _)
    _ = G_ϑ * ‖x‖ ^ 2 := mul_comm _ _

/-- Comparison `‖hadamard x ϑ_0‖^2 ≤ G_ϑ * ‖hadamard x (vecSqrt ϑ_0)‖^2` when
`0 ≤ ϑ_0 j` and `linfNorm ϑ_0 ≤ G_ϑ`. -/
theorem norm_hadamard_sq_le_vecSqrt {x ϑ_0 : EuclideanSpace ℝ (Fin d)} {G_ϑ : ℝ}
    (hϑ0 : ∀ j : Fin d, 0 ≤ ϑ_0 j) (hGϑ : linfNorm ϑ_0 ≤ G_ϑ) :
    ‖hadamard x ϑ_0‖ ^ 2 ≤ G_ϑ * ‖hadamard x (vecSqrt ϑ_0)‖ ^ 2 := by
  have hid : hadamard x ϑ_0 = hadamard (hadamard x (vecSqrt ϑ_0)) (vecSqrt ϑ_0) := by
    rw [hadamard_assoc, hadamard_vecSqrt_self hϑ0]
  rw [hid]
  exact norm_hadamard_vecSqrt_sq_le hϑ0 hGϑ

/-- **Appendix B.2.1 (`R₁` decomposition, `src/appendix.tex:237-242`)**:
`‖-(η_eff • (d_0 + δ_ϑ))‖^2 ≤ 2 * η_eff^2 * ‖d_0‖^2 + 2 * η_eff^2 * ‖δ_ϑ‖^2`. -/
theorem r1_decomposition_le (η_eff : ℝ) (d_0 δ_ϑ : EuclideanSpace ℝ (Fin d)) :
    ‖-(η_eff • (d_0 + δ_ϑ))‖ ^ 2 ≤
      2 * η_eff ^ 2 * ‖d_0‖ ^ 2 + 2 * η_eff ^ 2 * ‖δ_ϑ‖ ^ 2 := by
  rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h := norm_add_sq_le_two_mul d_0 δ_ϑ
  nlinarith

/-- **Appendix B.2.1 (`Δ^t` bound, `src/appendix.tex:272-283`)**:
bounds the squared norm of the preconditioner drift
`(1 / (|S_t| * K)) • ∑_{i ∈ S_t} ∑_{τ=1}^K m_{i,τ}^t ⊙ (ϑ_{i,τ}^t - ϑ_{i,0}^t)` by
`(G_g^2 / ε_v^4) * ∑ j, ((v^{t+1})_j - (v^t)_j)`. -/
theorem delta_t_bound (cfg : FedLADAParams) (hK : 0 < cfg.K) (hε : 0 < cfg.ε_v)
    {S_t : Finset (Fin m)} (hS : S_t.Nonempty)
    (st : FedLADAGlobalState d)
    (hv : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    {G_g : ℝ}
    (hm_bound : ∀ i ∈ S_t, ∀ τ ∈ Finset.Icc 1 cfg.K,
      linfNorm (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).m ≤ G_g) :
    ‖(1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) •
        ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).m
            ((fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).vartheta -
              (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) 0).vartheta)‖ ^ 2 ≤
      G_g ^ 2 / cfg.ε_v ^ 4 *
        ∑ j : Fin d, ((fedLADARoundStep cfg S_t st g_t).v j - st.v j) := by
  have hS_pos : (0 : ℝ) < S_t.card := Nat.cast_pos.mpr hS.card_pos
  have hK_pos : (0 : ℝ) < cfg.K := Nat.cast_pos.mpr hK
  let loc := fun i τ ↦ fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ
  have hterm : ∀ i ∈ S_t, ∀ τ ∈ Finset.Icc 1 cfg.K,
      ‖hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2 ≤
        G_g ^ 2 / cfg.ε_v ^ 4 * ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j) := by
    intro i hi τ hτ
    have hτ_le : τ ≤ cfg.K := (Finset.mem_Icc.mp hτ).2
    have h1 : ‖hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2 ≤
        G_g ^ 2 * ‖(loc i τ).vartheta - (loc i 0).vartheta‖ ^ 2 := by
      rw [hadamard_comm (loc i τ).m]
      calc
        ‖hadamard ((loc i τ).vartheta - (loc i 0).vartheta) (loc i τ).m‖ ^ 2
          ≤ ‖(loc i τ).vartheta - (loc i 0).vartheta‖ ^ 2 * linfNorm (loc i τ).m ^ 2 :=
            norm_hadamard_sq_le _ _
        _ ≤ ‖(loc i τ).vartheta - (loc i 0).vartheta‖ ^ 2 * G_g ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (linfNorm_nonneg _) (hm_bound i hi τ hτ) 2) (sq_nonneg _)
        _ = G_g ^ 2 * ‖(loc i τ).vartheta - (loc i 0).vartheta‖ ^ 2 := mul_comm _ _
    have h2 : ‖(loc i τ).vartheta - (loc i 0).vartheta‖ ^ 2 ≤
        ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j) / cfg.ε_v ^ 4 := by
      rw [norm_sq_eq_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [PiLp.sub_apply, FedLADALocalState.vartheta_apply]
      have hv0 : (loc i 0).vHat j = st.v j := rfl
      rw [hv0]
      have hmono_τ : st.v j ≤ (loc i τ).vHat j :=
        fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.g_a (g_t i) (st.v j) le_rfl τ
      have hmono_K : (loc i τ).vHat j ≤ (loc i cfg.K).vHat j :=
        fedLADALocalRollout_vHat_mono cfg st.x st.v st.g_a (g_t i) hτ_le j
      exact (inv_sqrt_sub_sq_le_div_pow_four hε (hv j) hmono_τ).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity))
    rw [← Finset.sum_div] at h2
    calc
      ‖hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2
        ≤ G_g ^ 2 * ((∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j)) / cfg.ε_v ^ 4) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg G_g))
      _ = G_g ^ 2 / cfg.ε_v ^ 4 * ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j) := by ring
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have houter :
      ‖∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2 ≤
        (S_t.card : ℝ) * (cfg.K : ℝ) *
          ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
            ‖hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2 := by
    calc
      ‖∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2
        ≤ (S_t.card : ℝ) *
            ∑ i ∈ S_t,
              ‖∑ τ ∈ Finset.Icc 1 cfg.K,
                hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2 :=
          norm_sum_sq_le_card_mul_sum S_t _
      _ ≤ (S_t.card : ℝ) *
            ∑ i ∈ S_t, ((cfg.K : ℝ) *
              ∑ τ ∈ Finset.Icc 1 cfg.K,
                ‖hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hS_pos.le
          have hcard_Icc : ((Finset.Icc 1 cfg.K).card : ℝ) = (cfg.K : ℝ) := by simp
          rw [← hcard_Icc]
          exact norm_sum_sq_le_card_mul_sum (Finset.Icc 1 cfg.K) _
      _ = (S_t.card : ℝ) * (cfg.K : ℝ) *
            ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
              ‖hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]
  have hsum_le :
      (∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          ‖hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2) ≤
        (cfg.K : ℝ) * (G_g ^ 2 / cfg.ε_v ^ 4) *
          ∑ i ∈ S_t, ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j) := by
    calc
      (∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          ‖hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2)
        ≤ ∑ i ∈ S_t, ∑ _τ ∈ Finset.Icc 1 cfg.K,
            (G_g ^ 2 / cfg.ε_v ^ 4 * ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j)) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun τ hτ ↦ hterm i hi τ hτ
      _ = (cfg.K : ℝ) * (G_g ^ 2 / cfg.ε_v ^ 4) *
            ∑ i ∈ S_t, ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
  calc
    (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) ^ 2 *
        ‖∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)‖ ^ 2
      ≤ (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) ^ 2 *
          ((S_t.card : ℝ) * (cfg.K : ℝ) *
            ((cfg.K : ℝ) * (G_g ^ 2 / cfg.ε_v ^ 4) *
              ∑ i ∈ S_t, ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact houter.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = (G_g ^ 2 / cfg.ε_v ^ 4) *
          ((1 / (S_t.card : ℝ)) * ∑ i ∈ S_t, ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j)) := by
        field_simp [hS_pos.ne', hK_pos.ne']
    _ = G_g ^ 2 / cfg.ε_v ^ 4 *
          ∑ j : Fin d, ((fedLADARoundStep cfg S_t st g_t).v j - st.v j) := by
        rw [sum_vHat_sub_eq_roundStep_v cfg hS st g_t]

/-- **Appendix B.2.2 (`R₂` inner-product decomposition, `src/appendix.tex:296-304`)**. -/
theorem r2_inner_decomposition (hm : 0 < m) {K : ℕ} (hK : 0 < K) (η_eff : ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d))
    (mBar : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    {ϑ_0 : EuclideanSpace ℝ (Fin d)} (hϑ : ∀ j : Fin d, 0 ≤ ϑ_0 j) :
    ⟪globalGrad gradF_loc z,
        -η_eff • ((1 / ((m : ℝ) * (K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K, hadamard (mBar i τ) ϑ_0)⟫ =
      -(η_eff / 2) * ‖hadamard (globalGrad gradF_loc z) (vecSqrt ϑ_0)‖ ^ 2 +
        (η_eff / 2) *
          ‖(1 / ((m : ℝ) * (K : ℝ))) •
            ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K,
              hadamard (mBar i τ - gradF_loc i z) (vecSqrt ϑ_0)‖ ^ 2 -
        (η_eff / 2) *
          ‖(1 / ((m : ℝ) * (K : ℝ))) •
            ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K,
              hadamard (mBar i τ) (vecSqrt ϑ_0)‖ ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum_had :
      ((1 / ((m : ℝ) * (K : ℝ))) •
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K, hadamard (mBar i τ) ϑ_0) =
        hadamard ((1 / ((m : ℝ) * (K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K, mBar i τ) ϑ_0 := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, hadamard_apply, sum_apply,
      ← Finset.sum_mul, mul_assoc]
  have hsqrt_pull : ∀ (f : Fin m → ℕ → EuclideanSpace ℝ (Fin d)),
      hadamard ((1 / ((m : ℝ) * (K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K, f i τ) (vecSqrt ϑ_0) =
        (1 / ((m : ℝ) * (K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K, hadamard (f i τ) (vecSqrt ϑ_0) := by
    intro f
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, hadamard_apply, sum_apply,
      ← Finset.sum_mul, mul_assoc]
  have hdiff_eq :
      ((1 / ((m : ℝ) * (K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K,
            hadamard (mBar i τ) (vecSqrt ϑ_0)) -
        hadamard (globalGrad gradF_loc z) (vecSqrt ϑ_0) =
      (1 / ((m : ℝ) * (K : ℝ))) •
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K,
          hadamard (mBar i τ - gradF_loc i z) (vecSqrt ϑ_0) := by
    ext j
    rw [globalGrad_def]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hadamard_apply, sum_apply,
      sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, ← Finset.sum_mul]
    field_simp [hm_ne, hK_ne]
    rw [← Finset.mul_sum]
    ring
  rw [inner_smul_right, hsum_had,
    inner_hadamard_eq_inner_vecSqrt hϑ, hsqrt_pull,
    inner_eq_half_norm_sq_add_sub]
  rw [← norm_neg (hadamard (globalGrad gradF_loc z) (vecSqrt ϑ_0) - _), neg_sub, hdiff_eq]
  ring

/-- **Appendix B.2.2 (`B_k^t` bound, `src/appendix.tex:350-358`)**. -/
theorem bk_bound {μ G_ϑ L α η_eff : ℝ} (hμ : 0 < μ) (hGϑ : 0 ≤ G_ϑ)
    (hm : 0 < m) {K k : ℕ} (hK : 0 < K)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hLip : ∀ (i : Fin m) (x y : EuclideanSpace ℝ (Fin d)),
      ‖gradF_loc i x - gradF_loc i y‖ ≤ L * ‖x - y‖)
    (x_loc : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (x_t z_t g_a_t : EuclideanSpace ℝ (Fin d))
    (hxz : ‖x_t - z_t‖ ^ 2 = ((1 - α) / α) ^ 2 * η_eff ^ 2 * ‖g_a_t‖ ^ 2)
    {ϑ_0 : EuclideanSpace ℝ (Fin d)} (hϑ : linfNorm (vecSqrt ϑ_0) ^ 2 ≤ G_ϑ) :
    (1 / ((m : ℝ) * (K : ℝ))) *
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k,
          ‖hadamard (gradF_loc i (x_loc i τ) - gradF_loc i z_t) (vecSqrt ϑ_0)‖ ^ 2 ≤
      (1 + μ) * G_ϑ * L ^ 2 * (1 / ((m : ℝ) * (K : ℝ))) *
          (∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc i τ - x_t‖ ^ 2) +
        (1 + 1 / μ) * ((1 - α) / α) ^ 2 * G_ϑ * L ^ 2 * η_eff ^ 2 *
          ((k : ℝ) / (K : ℝ)) * ‖g_a_t‖ ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hpoint : ∀ (i : Fin m) (τ : ℕ),
      ‖hadamard (gradF_loc i (x_loc i τ) - gradF_loc i z_t) (vecSqrt ϑ_0)‖ ^ 2 ≤
        (1 + μ) * G_ϑ * L ^ 2 * ‖x_loc i τ - x_t‖ ^ 2 +
          (1 + 1 / μ) * ((1 - α) / α) ^ 2 * G_ϑ * L ^ 2 * η_eff ^ 2 * ‖g_a_t‖ ^ 2 := by
    intro i τ
    have h1 :
        ‖hadamard (gradF_loc i (x_loc i τ) - gradF_loc i z_t) (vecSqrt ϑ_0)‖ ^ 2 ≤
          G_ϑ * ‖gradF_loc i (x_loc i τ) - gradF_loc i z_t‖ ^ 2 := by
      calc
        ‖hadamard (gradF_loc i (x_loc i τ) - gradF_loc i z_t) (vecSqrt ϑ_0)‖ ^ 2
          ≤ ‖gradF_loc i (x_loc i τ) - gradF_loc i z_t‖ ^ 2 * linfNorm (vecSqrt ϑ_0) ^ 2 :=
            norm_hadamard_sq_le _ _
        _ ≤ ‖gradF_loc i (x_loc i τ) - gradF_loc i z_t‖ ^ 2 * G_ϑ :=
            mul_le_mul_of_nonneg_left hϑ (sq_nonneg _)
        _ = G_ϑ * ‖gradF_loc i (x_loc i τ) - gradF_loc i z_t‖ ^ 2 := mul_comm _ _
    have hdecomp :
        gradF_loc i (x_loc i τ) - gradF_loc i z_t =
          (gradF_loc i (x_loc i τ) - gradF_loc i x_t) +
            (gradF_loc i x_t - gradF_loc i z_t) := by abel
    have h2 :
        ‖gradF_loc i (x_loc i τ) - gradF_loc i z_t‖ ^ 2 ≤
          (1 + μ) * (L ^ 2 * ‖x_loc i τ - x_t‖ ^ 2) +
            (1 + 1 / μ) * (L ^ 2 * ‖x_t - z_t‖ ^ 2) := by
      rw [hdecomp]
      refine (norm_add_sq_le_of_pos hμ).trans ?_
      have hlip1 : ‖gradF_loc i (x_loc i τ) - gradF_loc i x_t‖ ^ 2 ≤
          L ^ 2 * ‖x_loc i τ - x_t‖ ^ 2 := by
        calc
          ‖gradF_loc i (x_loc i τ) - gradF_loc i x_t‖ ^ 2
            ≤ (L * ‖x_loc i τ - x_t‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hLip i (x_loc i τ) x_t) 2
          _ = L ^ 2 * ‖x_loc i τ - x_t‖ ^ 2 := by ring
      have hlip2 : ‖gradF_loc i x_t - gradF_loc i z_t‖ ^ 2 ≤ L ^ 2 * ‖x_t - z_t‖ ^ 2 := by
        calc
          ‖gradF_loc i x_t - gradF_loc i z_t‖ ^ 2
            ≤ (L * ‖x_t - z_t‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hLip i x_t z_t) 2
          _ = L ^ 2 * ‖x_t - z_t‖ ^ 2 := by ring
      exact add_le_add
        (mul_le_mul_of_nonneg_left hlip1 (by positivity))
        (mul_le_mul_of_nonneg_left hlip2 (by positivity))
    rw [hxz] at h2
    calc
      ‖hadamard (gradF_loc i (x_loc i τ) - gradF_loc i z_t) (vecSqrt ϑ_0)‖ ^ 2
        ≤ G_ϑ * ((1 + μ) * (L ^ 2 * ‖x_loc i τ - x_t‖ ^ 2) +
            (1 + 1 / μ) * (L ^ 2 * (((1 - α) / α) ^ 2 * η_eff ^ 2 * ‖g_a_t‖ ^ 2))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hGϑ)
      _ = (1 + μ) * G_ϑ * L ^ 2 * ‖x_loc i τ - x_t‖ ^ 2 +
            (1 + 1 / μ) * ((1 - α) / α) ^ 2 * G_ϑ * L ^ 2 * η_eff ^ 2 * ‖g_a_t‖ ^ 2 := by
          ring
  calc
    (1 / ((m : ℝ) * (K : ℝ))) *
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k,
          ‖hadamard (gradF_loc i (x_loc i τ) - gradF_loc i z_t) (vecSqrt ϑ_0)‖ ^ 2
      ≤ (1 / ((m : ℝ) * (K : ℝ))) *
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k,
            ((1 + μ) * G_ϑ * L ^ 2 * ‖x_loc i τ - x_t‖ ^ 2 +
              (1 + 1 / μ) * ((1 - α) / α) ^ 2 * G_ϑ * L ^ 2 * η_eff ^ 2 * ‖g_a_t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ _ ↦ hpoint i τ)
          (by positivity)
    _ = (1 + μ) * G_ϑ * L ^ 2 * (1 / ((m : ℝ) * (K : ℝ))) *
          (∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖x_loc i τ - x_t‖ ^ 2) +
        (1 + 1 / μ) * ((1 - α) / α) ^ 2 * G_ϑ * L ^ 2 * η_eff ^ 2 *
          ((k : ℝ) / (K : ℝ)) * ‖g_a_t‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hm_ne, hK_ne]

/-- **Appendix B.2.2 (Bound on `‖mBar k‖^2`, `src/appendix.tex:506-513`)**:
if `0 ≤ β₁ ≤ 1`, `mBar 0 = 0`, `mBar (k + 1) = β₁ • mBar k + (1 - β₁) • u (k + 1)`, and
`‖u k‖^2 ≤ 2 * (σ_g^2 + σ_u^2)`, then
`‖mBar k‖^2 ≤ 2 * (1 - β₁^k) * (σ_g^2 + σ_u^2) ≤ 2 * (σ_g^2 + σ_u^2)`. -/
theorem mBar_norm_sq_recursion_le {β₁ σ_g σ_u : ℝ}
    (hβ0 : 0 ≤ β₁) (hβ1 : β₁ ≤ 1)
    (mBar u : ℕ → EuclideanSpace ℝ (Fin d))
    (h0 : mBar 0 = 0)
    (hstep : ∀ k, mBar (k + 1) = β₁ • mBar k + (1 - β₁) • u (k + 1))
    (hu : ∀ k, ‖u k‖ ^ 2 ≤ 2 * (σ_g ^ 2 + σ_u ^ 2)) (k : ℕ) :
    ‖mBar k‖ ^ 2 ≤ 2 * (1 - β₁ ^ k) * (σ_g ^ 2 + σ_u ^ 2) ∧
      ‖mBar k‖ ^ 2 ≤ 2 * (σ_g ^ 2 + σ_u ^ 2) := by
  have h1 : ‖mBar k‖ ^ 2 ≤ 2 * (1 - β₁ ^ k) * (σ_g ^ 2 + σ_u ^ 2) := by
    induction k with
    | zero => simp [h0]
    | succ n ih =>
      rw [hstep n]
      calc
        ‖β₁ • mBar n + (1 - β₁) • u (n + 1)‖ ^ 2
          ≤ β₁ * ‖mBar n‖ ^ 2 + (1 - β₁) * ‖u (n + 1)‖ ^ 2 :=
            norm_convex_comb_sq_le hβ0 hβ1
        _ ≤ β₁ * (2 * (1 - β₁ ^ n) * (σ_g ^ 2 + σ_u ^ 2)) +
              (1 - β₁) * (2 * (σ_g ^ 2 + σ_u ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left ih hβ0)
              (mul_le_mul_of_nonneg_left (hu (n + 1)) (sub_nonneg.mpr hβ1))
        _ = 2 * (1 - β₁ ^ (n + 1)) * (σ_g ^ 2 + σ_u ^ 2) := by
            rw [pow_succ']
            ring
  refine ⟨h1, h1.trans ?_⟩
  have hpow : 0 ≤ β₁ ^ k := pow_nonneg hβ0 k
  have hσ : 0 ≤ σ_g ^ 2 + σ_u ^ 2 := by positivity
  nlinarith

/-- **Appendix B.2.2 (Bound on `‖g_a^t‖^2`, `src/appendix.tex:526-532`)**:
if `α ≤ 1`, `ga_sq 0 = 0`, and `ga_sq (t + 1) ≤ α * Gc + (1 - α) * ga_sq t`, then
`ga_sq t ≤ (1 - (1 - α)^t) * Gc ≤ Gc` for all `t`. -/
theorem ga_norm_sq_recursion_le {α Gc : ℝ}
    (hα1 : α ≤ 1) (hGc : 0 ≤ Gc)
    (ga_sq : ℕ → ℝ) (h0 : ga_sq 0 = 0)
    (hstep : ∀ t, ga_sq (t + 1) ≤ α * Gc + (1 - α) * ga_sq t) (t : ℕ) :
    ga_sq t ≤ (1 - (1 - α) ^ t) * Gc ∧ ga_sq t ≤ Gc := by
  have h1 : ga_sq t ≤ (1 - (1 - α) ^ t) * Gc := by
    induction t with
    | zero => simp [h0]
    | succ n ih =>
      calc
        ga_sq (n + 1) ≤ α * Gc + (1 - α) * ga_sq n := hstep n
        _ ≤ α * Gc + (1 - α) * ((1 - (1 - α) ^ n) * Gc) :=
            add_le_add_right (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα1)) _
        _ = (1 - (1 - α) ^ (n + 1)) * Gc := by
            rw [pow_succ']
            ring
  refine ⟨h1, h1.trans ?_⟩
  have hpow : 0 ≤ (1 - α) ^ t := pow_nonneg (sub_nonneg.mpr hα1) t
  nlinarith

/-- **Appendix B.2.3 (`R₃` bound, `src/appendix.tex:548-559`)**. -/
theorem r3_bound (cfg : FedLADAParams) (hK : 0 < cfg.K) (hε : 0 < cfg.ε_v)
    {η_eff : ℝ} (hη : 0 ≤ η_eff)
    {S_t : Finset (Fin m)} (hS : S_t.Nonempty)
    (st : FedLADAGlobalState d)
    (hv : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (grad_z : EuclideanSpace ℝ (Fin d))
    {G_g : ℝ} (hG : 0 ≤ G_g)
    (hgrad : linfNorm grad_z ≤ G_g)
    (hm_bound : ∀ i ∈ S_t, ∀ τ ∈ Finset.Icc 1 cfg.K,
      linfNorm (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).m ≤ G_g) :
    ⟪grad_z,
        -η_eff •
          ((1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) •
            ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
              hadamard (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).m
                ((fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).vartheta -
                  (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) 0).vartheta))⟫ ≤
      (η_eff * G_g ^ 2 / (2 * cfg.ε_v ^ 3)) *
        ∑ j : Fin d, ((fedLADARoundStep cfg S_t st g_t).v j - st.v j) := by
  have hS_pos : (0 : ℝ) < S_t.card := Nat.cast_pos.mpr hS.card_pos
  have hK_pos : (0 : ℝ) < cfg.K := Nat.cast_pos.mpr hK
  let loc := fun i τ ↦ fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ
  have hterm : ∀ i ∈ S_t, ∀ τ ∈ Finset.Icc 1 cfg.K,
      -⟪grad_z, hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)⟫ ≤
        G_g ^ 2 / (2 * cfg.ε_v ^ 3) * ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j) := by
    intro i hi τ hτ
    have hτ_le : τ ≤ cfg.K := (Finset.mem_Icc.mp hτ).2
    rw [inner_eq_sum, ← Finset.sum_neg_distrib]
    calc
      (∑ j : Fin d, -(grad_z j * hadamard (loc i τ).m
          ((loc i τ).vartheta - (loc i 0).vartheta) j))
        ≤ ∑ j : Fin d,
            G_g ^ 2 * (((loc i cfg.K).vHat j - st.v j) / (2 * cfg.ε_v ^ 3)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [hadamard_apply, PiLp.sub_apply]
          have habs1 : |grad_z j| ≤ G_g := (abs_apply_le_linfNorm grad_z j).trans hgrad
          have habs2 : |(loc i τ).m j| ≤ G_g :=
            (abs_apply_le_linfNorm (loc i τ).m j).trans (hm_bound i hi τ hτ)
          have hv0 : (loc i 0).vHat j = st.v j := rfl
          have hmono_τ : st.v j ≤ (loc i τ).vHat j :=
            fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.g_a (g_t i) (st.v j) le_rfl τ
          have hmono_K : (loc i τ).vHat j ≤ (loc i cfg.K).vHat j :=
            fedLADALocalRollout_vHat_mono cfg st.x st.v st.g_a (g_t i) hτ_le j
          have habs3 : |(loc i τ).vartheta j - (loc i 0).vartheta j| ≤
              ((loc i cfg.K).vHat j - st.v j) / (2 * cfg.ε_v ^ 3) := by
            simp only [FedLADALocalState.vartheta_apply, hv0]
            exact (abs_inv_sqrt_sub_le_div_two_mul_pow_three hε (hv j) hmono_τ).trans
              (div_le_div_of_nonneg_right (by linarith) (by positivity))
          have hle_abs :
              -(grad_z j * ((loc i τ).m j * ((loc i τ).vartheta j - (loc i 0).vartheta j))) ≤
                |grad_z j| * |(loc i τ).m j| *
                  |(loc i τ).vartheta j - (loc i 0).vartheta j| := by
            calc
              -(grad_z j * ((loc i τ).m j * ((loc i τ).vartheta j - (loc i 0).vartheta j)))
                ≤ |grad_z j * ((loc i τ).m j * ((loc i τ).vartheta j - (loc i 0).vartheta j))| :=
                  neg_le_abs _
              _ = |grad_z j| * |(loc i τ).m j| *
                    |(loc i τ).vartheta j - (loc i 0).vartheta j| := by
                  rw [abs_mul, abs_mul, mul_assoc]
          have hprod12 : |grad_z j| * |(loc i τ).m j| ≤ G_g ^ 2 := by
            rw [sq]
            exact mul_le_mul habs1 habs2 (abs_nonneg _) hG
          exact hle_abs.trans
            (mul_le_mul hprod12 habs3 (abs_nonneg _) (sq_nonneg G_g))
      _ = G_g ^ 2 / (2 * cfg.ε_v ^ 3) * ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
          ring
  rw [inner_smul_right, inner_smul_right, inner_sum]
  simp_rw [inner_sum]
  have hsum_neg :
      -η_eff * ((1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) *
          ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
            ⟪grad_z, hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)⟫) =
        (η_eff / ((S_t.card : ℝ) * (cfg.K : ℝ))) *
          ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
            -⟪grad_z, hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)⟫ := by
    simp_rw [Finset.sum_neg_distrib]
    ring
  rw [hsum_neg]
  calc
    (η_eff / ((S_t.card : ℝ) * (cfg.K : ℝ))) *
        ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          -⟪grad_z, hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)⟫
      ≤ (η_eff / ((S_t.card : ℝ) * (cfg.K : ℝ))) *
          ∑ i ∈ S_t, ∑ _τ ∈ Finset.Icc 1 cfg.K,
            (G_g ^ 2 / (2 * cfg.ε_v ^ 3) *
              ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun τ hτ ↦ hterm i hi τ hτ)
          (by positivity)
    _ = (η_eff * G_g ^ 2 / (2 * cfg.ε_v ^ 3)) *
          ((1 / (S_t.card : ℝ)) * ∑ i ∈ S_t, ∑ j : Fin d, ((loc i cfg.K).vHat j - st.v j)) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ← Finset.mul_sum]
        field_simp [hS_pos.ne', hK_pos.ne']
    _ = (η_eff * G_g ^ 2 / (2 * cfg.ε_v ^ 3)) *
          ∑ j : Fin d, ((fedLADARoundStep cfg S_t st g_t).v j - st.v j) := by
        rw [sum_vHat_sub_eq_roundStep_v cfg hS st g_t]

/-- Local momentum squared Euclidean norm bound along `fedLADALocalRollout`
(`src/appendix.tex:506-513`). -/
theorem fedLADALocalRollout_m_norm_sq_le (cfg : FedLADAParams)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (x_0 v_0 g_a : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d))
    {σ_g σ_u : ℝ}
    (hg_norm : ∀ k, ‖g_i k‖ ^ 2 ≤ 2 * (σ_g ^ 2 + σ_u ^ 2)) (τ : ℕ) :
    ‖(fedLADALocalRollout cfg x_0 v_0 g_a g_i τ).m‖ ^ 2 ≤ 2 * (σ_g ^ 2 + σ_u ^ 2) :=
  (mBar_norm_sq_recursion_le hβ₁0 hβ₁1
    (fun k ↦ (fedLADALocalRollout cfg x_0 v_0 g_a g_i k).m) g_i
    (by rw [fedLADALocalRollout_zero, fedLADALocalInit_m])
    (fun k ↦ by rw [fedLADALocalRollout_succ, fedLADALocalStep_m])
    hg_norm τ).2

/-- Exact triangular-sum reorganization for EMA momentum differences over `τ ∈ Icc 1 K`:
`∑_{τ=1}^K (m_τ - mBar_τ) = ∑_{s=1}^K (1 - β₁^{K - s + 1}) • (g_s - u_s)`. -/
theorem sum_Icc_fedLADALocalRollout_m_sub_eq (cfg : FedLADAParams)
    (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i mBar u : ℕ → EuclideanSpace ℝ (Fin d))
    (hm0 : mBar 0 = 0)
    (hmStep : ∀ n : ℕ, mBar (n + 1) = cfg.β₁ • mBar n + (1 - cfg.β₁) • u (n + 1))
    (K : ℕ) :
    (∑ τ ∈ Finset.Icc 1 K,
        ((fedLADALocalRollout cfg x_t v_t g_a_t g_i τ).m - mBar τ)) =
      ∑ s ∈ Finset.Icc 1 K,
        (1 - cfg.β₁ ^ (K - s + 1)) • (g_i s - u s) := by
  have hmBar_eq : ∀ k : ℕ,
      mBar k = (1 - cfg.β₁) • ∑ s ∈ Finset.Icc 1 k, cfg.β₁ ^ (k - s) • u s := by
    intro k
    induction k with
    | zero => simp [hm0]
    | succ k ih =>
      rw [hmStep k, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.sub_self,
        pow_zero, one_smul, smul_add, smul_comm cfg.β₁ (1 - cfg.β₁), Finset.smul_sum]
      congr 2
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ k := (Finset.mem_Icc.mp hs).2
      rw [Nat.succ_sub hs_le, pow_succ', smul_smul]
  have hdiff_pt : ∀ τ : ℕ,
      (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ).m - mBar τ =
        ∑ s ∈ Finset.Icc 1 τ, ((1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) • (g_i s - u s) := by
    intro τ
    rw [fedLADALocalRollout_m_eq_sum, hmBar_eq τ, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul, smul_smul, smul_sub]
  simp_rw [hdiff_pt]
  have hfilt_inner : ∀ τ ∈ Finset.Icc 1 K,
      (∑ s ∈ Finset.Icc 1 τ, ((1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) • (g_i s - u s)) =
        ∑ s ∈ Finset.Icc 1 K,
          if s ≤ τ then ((1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) • (g_i s - u s) else 0 := by
    intro τ hτ
    have hτ_le : τ ≤ K := (Finset.mem_Icc.mp hτ).2
    have hfilt : (Finset.Icc 1 K).filter (fun s ↦ s ≤ τ) = Finset.Icc 1 τ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hfilt]
  rw [Finset.sum_congr rfl hfilt_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hsK : s ≤ K := (Finset.mem_Icc.mp hs).2
  have hfilt_outer :
      (∑ τ ∈ Finset.Icc 1 K,
          if s ≤ τ then ((1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) • (g_i s - u s) else 0) =
        ∑ τ ∈ Finset.Icc s K, ((1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) • (g_i s - u s) := by
    have hfilt : (Finset.Icc 1 K).filter (fun τ ↦ s ≤ τ) = Finset.Icc s K := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hfilt]
  rw [hfilt_outer, ← Finset.sum_smul]
  congr 1
  have hbij :
      (∑ τ ∈ Finset.Icc s K, (1 - cfg.β₁) * cfg.β₁ ^ (τ - s)) =
        ∑ r ∈ Finset.range (K - s + 1), (1 - cfg.β₁) * cfg.β₁ ^ r := by
    refine Finset.sum_bij (fun τ _ ↦ τ - s) ?_ ?_ ?_ ?_
    · intro τ hτ; rw [Finset.mem_Icc] at hτ; rw [Finset.mem_range]; omega
    · intro τ₁ hτ₁ τ₂ hτ₂ h; rw [Finset.mem_Icc] at hτ₁ hτ₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨s + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hbij, sum_range_one_sub_mul_pow]

/-- **Per-round `roundAdaptiveDirection` bound with explicit noise-martingale separation
(`src/appendix.tex:518-522`, repaired)**: splits `‖roundAdaptiveDirection‖^2` into the
dimension-scaled AMSGrad preconditioner variance `2 * d * G_g^4 / ε_v^4`, the EMA stochastic
noise term `4 * G_ϑ^2 / (|S_t| * K)^2 * ‖∑_{i ∈ S_t} ∑_{s=1}^K (1 - β₁^{K-s+1}) (g - u)‖^2`,
and `8 * G_ϑ^2 * (σ_g^2 + σ_u^2)`. -/
theorem norm_roundAdaptiveDirection_sq_le (cfg : FedLADAParams)
    (hK : 0 < cfg.K) (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    {G_g G_ϑ σ_g σ_u : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    {S_t : Finset (Fin m)} (hS : S_t.Nonempty) (st : FedLADAGlobalState d)
    (hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j)
    (hv_high : ∀ j : Fin d, st.v j ≤ G_g ^ 2)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hg_linf : ∀ i ∈ S_t, ∀ s ∈ Finset.Icc 1 cfg.K, linfNorm (g_t i s) ≤ G_g)
    (mBar u : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hm0 : ∀ i, mBar i 0 = 0)
    (hmStep : ∀ i n, mBar i (n + 1) = cfg.β₁ • mBar i n + (1 - cfg.β₁) • u i (n + 1))
    (hu_norm : ∀ i ∈ S_t, ∀ k, ‖u i k‖ ^ 2 ≤ 2 * (σ_g ^ 2 + σ_u ^ 2)) :
    ‖roundAdaptiveDirection cfg S_t st g_t‖ ^ 2 ≤
      2 * (d : ℝ) * G_g ^ 4 / cfg.ε_v ^ 4 +
        4 * G_ϑ ^ 2 / ((S_t.card : ℝ) * (cfg.K : ℝ)) ^ 2 *
          ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
            (1 - cfg.β₁ ^ (cfg.K - s + 1)) • (g_t i s - u i s)‖ ^ 2 +
        8 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) := by
  let loc := fun i τ ↦ fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ
  let ϑ₀ := invSqrt st.v
  let d₀ := (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) •
    ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K, hadamard (loc i τ).m ϑ₀
  let δ_ϑ := (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) •
    ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
      hadamard (loc i τ).m ((loc i τ).vartheta - (loc i 0).vartheta)
  let d_noise := (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) •
    ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K, hadamard ((loc i τ).m - mBar i τ) ϑ₀
  let d_mBar := (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) •
    ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K, hadamard (mBar i τ) ϑ₀
  have hϑ₀_eq : ∀ i, (loc i 0).vartheta = ϑ₀ := fun _ ↦ rfl
  have hsplit_dir : roundAdaptiveDirection cfg S_t st g_t = d₀ + δ_ϑ := by
    rw [roundAdaptiveDirection_def]
    dsimp only [d₀, δ_ϑ, loc, ϑ₀]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← hadamard_add_right]
    congr 1
    rw [hϑ₀_eq i]
    abel
  have hsplit_d0 : d₀ = d_noise + d_mBar := by
    dsimp only [d₀, d_noise, d_mBar]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← hadamard_add_left]
    simp
  have hm_linf : ∀ i ∈ S_t, ∀ τ ∈ Finset.Icc 1 cfg.K, linfNorm (loc i τ).m ≤ G_g := by
    intro i hi τ hτ
    refine (linfNorm_fedLADALocalRollout_m_le cfg hβ₁0 hβ₁1 st.x st.v st.g_a (g_t i)
      (hε.le.trans hεG) τ fun s hs ↦ hg_linf i hi s ?_).2
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
      (Finset.mem_Icc.mp hs).2.trans (Finset.mem_Icc.mp hτ).2⟩
  have hδ : ‖δ_ϑ‖ ^ 2 ≤ (d : ℝ) * G_g ^ 4 / cfg.ε_v ^ 4 := by
    have h1 := delta_t_bound cfg hK hε hS st hv_low g_t hm_linf
    have hv_next_le : ∀ j : Fin d, (fedLADARoundStep cfg S_t st g_t).v j ≤ G_g ^ 2 := by
      intro j
      rw [fedLADARoundStep_v, serverAverage_def, PiLp.smul_apply, smul_eq_mul, sum_apply]
      have hcard_pos : (0 : ℝ) < S_t.card := Nat.cast_pos.mpr hS.card_pos
      calc
        1 / (S_t.card : ℝ) * ∑ i ∈ S_t, (loc i cfg.K).vHat j
          ≤ 1 / (S_t.card : ℝ) * ∑ _i ∈ S_t, G_g ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
            exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 st.x st.v st.g_a (g_t i)
              (hv_high j) cfg.K fun s hs ↦
                (sq_apply_le_linfNorm_sq (g_t i s) j).trans
                  (pow_le_pow_left₀ (linfNorm_nonneg _) (hg_linf i hi s hs) 2)).2
        _ = G_g ^ 2 := by simp [inv_mul_cancel_left₀ hcard_pos.ne']
    have hv_sum : ∑ j : Fin d, ((fedLADARoundStep cfg S_t st g_t).v j - st.v j) ≤
        (d : ℝ) * G_g ^ 2 := by
      calc
        ∑ j : Fin d, ((fedLADARoundStep cfg S_t st g_t).v j - st.v j)
          ≤ ∑ _j : Fin d, G_g ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by linarith [hv_next_le j, sq_nonneg cfg.ε_v, hv_low j]
        _ = (d : ℝ) * G_g ^ 2 := by simp
    calc
      ‖δ_ϑ‖ ^ 2
        ≤ G_g ^ 2 / cfg.ε_v ^ 4 *
            ∑ j : Fin d, ((fedLADARoundStep cfg S_t st g_t).v j - st.v j) := h1
      _ ≤ G_g ^ 2 / cfg.ε_v ^ 4 * ((d : ℝ) * G_g ^ 2) :=
          mul_le_mul_of_nonneg_left hv_sum (by positivity)
      _ = (d : ℝ) * G_g ^ 4 / cfg.ε_v ^ 4 := by ring
  have hϑ₀_linf : linfNorm ϑ₀ ≤ G_ϑ := by
    have h0 := fedLADALocalRollout_vartheta_bounds
      (st := fedLADALocalInit st.x st.v) hε hεG hv_low hv_high
    exact h0.2.trans hGϑ
  have hmBar_bound : ‖d_mBar‖ ^ 2 ≤ 2 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) := by
    have hIcc_ne : (Finset.Icc 1 cfg.K).Nonempty := Finset.nonempty_Icc.mpr hK
    have hcard_Icc : (Finset.Icc 1 cfg.K).card = cfg.K := by simp
    have hnorm := norm_average_double_sum_sq_le S_t (Finset.Icc 1 cfg.K) hS hIcc_ne
      (fun i τ ↦ hadamard (mBar i τ) ϑ₀) fun i hi τ _ ↦ by
        have hm_sq := (mBar_norm_sq_recursion_le hβ₁0 hβ₁1 (mBar i) (u i) (hm0 i) (hmStep i)
          (hu_norm i hi) τ).2
        calc
          ‖hadamard (mBar i τ) ϑ₀‖ ^ 2
            ≤ ‖mBar i τ‖ ^ 2 * linfNorm ϑ₀ ^ 2 := norm_hadamard_sq_le _ _
          _ ≤ (2 * (σ_g ^ 2 + σ_u ^ 2)) * G_ϑ ^ 2 :=
              mul_le_mul hm_sq (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ₀_linf 2)
                (sq_nonneg _) (by positivity)
          _ = 2 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) := by ring
    simpa [d_mBar, hcard_Icc] using hnorm
  have hnoise_eq :
      d_noise =
        hadamard ((1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) •
          ∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
            (1 - cfg.β₁ ^ (cfg.K - s + 1)) • (g_t i s - u i s)) ϑ₀ := by
    dsimp only [d_noise]
    have hinner :
        (∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K, hadamard ((loc i τ).m - mBar i τ) ϑ₀) =
          hadamard (∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
            (1 - cfg.β₁ ^ (cfg.K - s + 1)) • (g_t i s - u i s)) ϑ₀ := by
      rw [← sum_hadamard]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_hadamard, sum_Icc_fedLADALocalRollout_m_sub_eq cfg st.x st.v st.g_a
        (g_t i) (mBar i) (u i) (hm0 i) (hmStep i) cfg.K]
    rw [hinner, hadamard_smul_left]
  have hnoise_bound :
      ‖d_noise‖ ^ 2 ≤
        G_ϑ ^ 2 / ((S_t.card : ℝ) * (cfg.K : ℝ)) ^ 2 *
          ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
            (1 - cfg.β₁ ^ (cfg.K - s + 1)) • (g_t i s - u i s)‖ ^ 2 := by
    rw [hnoise_eq]
    let v_sum := ∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
      (1 - cfg.β₁ ^ (cfg.K - s + 1)) • (g_t i s - u i s)
    let v_noise := (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) • v_sum
    change ‖hadamard v_noise ϑ₀‖ ^ 2 ≤
      G_ϑ ^ 2 / ((S_t.card : ℝ) * (cfg.K : ℝ)) ^ 2 * ‖v_sum‖ ^ 2
    calc
      ‖hadamard v_noise ϑ₀‖ ^ 2
        ≤ ‖v_noise‖ ^ 2 * linfNorm ϑ₀ ^ 2 := norm_hadamard_sq_le _ _
      _ ≤ ((1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) ^ 2 * ‖v_sum‖ ^ 2) * G_ϑ ^ 2 := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ₀_linf 2)
            (sq_nonneg _) (by positivity)
          dsimp only [v_noise]
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ = G_ϑ ^ 2 / ((S_t.card : ℝ) * (cfg.K : ℝ)) ^ 2 * ‖v_sum‖ ^ 2 := by ring
  calc
    ‖roundAdaptiveDirection cfg S_t st g_t‖ ^ 2
      = ‖d₀ + δ_ϑ‖ ^ 2 := by rw [hsplit_dir]
    _ ≤ 2 * ‖d₀‖ ^ 2 + 2 * ‖δ_ϑ‖ ^ 2 := norm_add_sq_le_two_mul d₀ δ_ϑ
    _ ≤ 2 * (2 * ‖d_noise‖ ^ 2 + 2 * ‖d_mBar‖ ^ 2) + 2 * ‖δ_ϑ‖ ^ 2 := by
        rw [hsplit_d0]
        have h2 := norm_add_sq_le_two_mul d_noise d_mBar
        linarith
    _ ≤ 2 * (2 * (G_ϑ ^ 2 / ((S_t.card : ℝ) * (cfg.K : ℝ)) ^ 2 *
            ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
              (1 - cfg.β₁ ^ (cfg.K - s + 1)) • (g_t i s - u i s)‖ ^ 2) +
          2 * (2 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2))) +
        2 * ((d : ℝ) * G_g ^ 4 / cfg.ε_v ^ 4) := by
        linarith [hnoise_bound, hmBar_bound, hδ]
    _ = 2 * (d : ℝ) * G_g ^ 4 / cfg.ε_v ^ 4 +
          4 * G_ϑ ^ 2 / ((S_t.card : ℝ) * (cfg.K : ℝ)) ^ 2 *
            ‖∑ i ∈ S_t, ∑ s ∈ Finset.Icc 1 cfg.K,
              (1 - cfg.β₁ ^ (cfg.K - s + 1)) • (g_t i s - u i s)‖ ^ 2 +
          8 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) := by ring

/-- **Rollout-level uniform bound on `‖g_a^t‖^2`** (`src/appendix.tex:506-532`). -/
theorem fedLADARollout_g_a_norm_sq_le (cfg : FedLADAParams)
    {S : ℕ} (hS_pos : 0 < S) (hK : 0 < cfg.K)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    {G_g G_ϑ σ_l σ_g σ_u : ℝ}
    (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (S_seq : ℕ → Finset (Fin m)) (hS_ne : ∀ t, (S_seq t).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hg_linf : ∀ t i k, linfNorm (g t i k) ≤ G_g)
    (hg_norm : ∀ t i k, ‖g t i k‖ ^ 2 ≤ 2 * (σ_g ^ 2 + σ_u ^ 2)) (t : ℕ) :
    ‖(fedLADARollout cfg S_seq x₀ g t).g_a‖ ^ 2 ≤
      constGc_appendix d S cfg.K cfg.β₁ G_g cfg.ε_v G_ϑ σ_l σ_g σ_u := by
  let Gc := constGc_appendix d S cfg.K cfg.β₁ G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
  have hS_real : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
  have hK_real : (0 : ℝ) < cfg.K := Nat.cast_pos.mpr hK
  have hGc_ge : 4 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) ≤ Gc := by
    dsimp only [Gc]
    rw [constGc_appendix_def]
    have h1 : 0 ≤ 2 * (d : ℝ) * G_g ^ 4 / cfg.ε_v ^ 4 := by positivity
    have h2 : 0 ≤ 2 * cfg.β₁ ^ 2 * G_ϑ ^ 2 * σ_l ^ 2 / ((S : ℝ) * (cfg.K : ℝ)) := by positivity
    linarith
  have hGc_nonneg : 0 ≤ Gc := le_trans (by positivity) hGc_ge
  have hinit_zero : ‖(fedLADARollout cfg S_seq x₀ g 0).g_a‖ ^ 2 = 0 := by
    rw [fedLADARollout_zero, fedLADAGlobalInit_g_a, norm_zero, sq, mul_zero]
  refine (ga_norm_sq_recursion_le hα1 hGc_nonneg
    (fun n ↦ ‖(fedLADARollout cfg S_seq x₀ g n).g_a‖ ^ 2) hinit_zero (fun n ↦ ?_) t).2
  rw [fedLADARollout_succ]
  refine (norm_fedLADARoundStep_g_a_sq_le cfg hηg hηl hK.ne' hα0 hα1 (hS_ne n) _ _).trans ?_
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hα0) _
  rw [roundAdaptiveDirection_def]
  have hIcc_ne : (Finset.Icc 1 cfg.K).Nonempty := Finset.nonempty_Icc.mpr hK
  have hcard_Icc : (Finset.Icc 1 cfg.K).card = cfg.K := by simp
  let st_n := fedLADARollout cfg S_seq x₀ g n
  have hnorm := norm_average_double_sum_sq_le (S_seq n) (Finset.Icc 1 cfg.K) (hS_ne n) hIcc_ne
    (fun i τ ↦ hadamard (fedLADALocalRollout cfg st_n.x st_n.v st_n.g_a (g n i) τ).m
      (fedLADALocalRollout cfg st_n.x st_n.v st_n.g_a (g n i) τ).vartheta)
    fun i _ τ _ ↦ by
      let loc_i := fedLADALocalRollout cfg st_n.x st_n.v st_n.g_a (g n i) τ
      have hm_sq : ‖loc_i.m‖ ^ 2 ≤ 2 * (σ_g ^ 2 + σ_u ^ 2) :=
        fedLADALocalRollout_m_norm_sq_le cfg hβ₁0 hβ₁1 st_n.x st_n.v st_n.g_a (g n i)
          (hg_norm n i) τ
      have hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ loc_i.vHat j := fun j ↦
        fedLADALocalRollout_vHat_ge_of_init cfg st_n.x st_n.v st_n.g_a (g n i) (cfg.ε_v ^ 2)
          (fedLADARollout_v_ge_eps_sq cfg S_seq hS_ne x₀ g n j) τ
      have hv_high : ∀ j : Fin d, loc_i.vHat j ≤ G_g ^ 2 := fun j ↦
        (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 st_n.x st_n.v st_n.g_a (g n i)
          (fedLADARollout_v_le_sq cfg hβ₂0 hβ₂1 hε.le hεG S_seq hS_ne x₀ g hg_linf n j) τ
          fun s _ ↦ (sq_apply_le_linfNorm_sq (g n i s) j).trans
            (pow_le_pow_left₀ (linfNorm_nonneg _) (hg_linf n i s) 2)).2
      have hϑ_linf : linfNorm loc_i.vartheta ≤ G_ϑ :=
        (fedLADALocalRollout_vartheta_bounds hε hεG hv_low hv_high).2.trans hGϑ
      calc
        ‖hadamard loc_i.m loc_i.vartheta‖ ^ 2
          ≤ ‖loc_i.m‖ ^ 2 * linfNorm loc_i.vartheta ^ 2 := norm_hadamard_sq_le _ _
        _ ≤ (2 * (σ_g ^ 2 + σ_u ^ 2)) * G_ϑ ^ 2 :=
            mul_le_mul hm_sq (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ_linf 2)
              (sq_nonneg _) (by positivity)
        _ ≤ 4 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) := by
            have : 0 ≤ G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) := by positivity
            linarith
        _ ≤ Gc := hGc_ge
  simpa [st_n, hcard_Icc] using hnorm

/-- **Rollout-level local drift bound `ε_k^t ≤ m K (C₂' η_l^2 ‖g_a^t‖^2 + C₃ η_l^2 σ^2)`**
(`src/appendix.tex:362-453`): deterministic closed-loop version using
`drift_bound_of_abstract_recursions` and `constC2_repaired` (without requiring `1 ≤ G_ϑ`). -/
theorem fedLADALocalRollout_drift_le (cfg : FedLADAParams)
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
    (hlinf : ∀ i x, linfNorm (gradF_loc i x) ≤ G_g)
    (hLip : ∀ i x y, ‖gradF_loc i x - gradF_loc i y‖ ≤ L * ‖x - y‖)
    (hHet : ∀ i x, ‖gradF_loc i x - globalGrad gradF_loc x‖ ^ 2 ≤ σ_g ^ 2)
    (hGlob : ∀ x, ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (hden : 1 / 2 ≤ 1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2)
    (hp : (1 + a) / (1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2) ≤
      1 + 1 / ((cfg.K : ℝ) - 1))
    (hcond : conditionEquation cfg.β₁ G_ϑ L a cfg.α cfg.η_l γ)
    {k : ℕ} (hk : k ≤ cfg.K) :
    let g_i := fun i : Fin m ↦
      closedLoopFeedback cfg st.x st.v st.g_a (fun _ x ↦ gradF_loc i x)
    let loc := fun (i : Fin m) (τ : ℕ) ↦
      fedLADALocalRollout cfg st.x st.v st.g_a (g_i i) τ
    (∑ i : Fin m, ∑ n ∈ Finset.range k, ‖(loc i (n + 1)).x - st.x‖ ^ 2) ≤
      (m : ℝ) * (cfg.K : ℝ) *
        (constC2_repaired cfg.α a cfg.K * cfg.η_l ^ 2 * ‖st.g_a‖ ^ 2 +
          constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * cfg.η_l ^ 2 * constSigmaSq σ_l σ_g σ_u) := by
  intro g_i loc
  have hloc_zero : ∀ i : Fin m, loc i 0 = fedLADALocalInit st.x st.v := fun i ↦
    fedLADALocalRollout_zero cfg st.x st.v st.g_a (g_i i)
  have hloc_succ : ∀ (i : Fin m) (s : ℕ),
      loc i (s + 1) = fedLADALocalStep cfg st.g_a (loc i s) (g_i i (s + 1)) := fun i s ↦
    fedLADALocalRollout_succ cfg st.x st.v st.g_a (g_i i) s
  have hg_eq : ∀ (i : Fin m) (n : ℕ), g_i i (n + 1) = gradF_loc i (loc i n).x := by
    intro i n
    dsimp only [g_i, loc]
    rw [fedLADALocalRollout_closedLoopFeedback]
    rfl
  let ε : ℕ → ℝ := fun n ↦
    ∑ i : Fin m, ∑ s ∈ Finset.range n, ‖(loc i (s + 1)).x - st.x‖ ^ 2
  let S_mom : ℕ → ℝ := fun n ↦
    ∑ i : Fin m, ∑ s ∈ Finset.range n,
      ‖hadamard (loc i (s + 1)).m (loc i (s + 1)).vartheta‖ ^ 2
  have hε_nonneg : ∀ n, 0 ≤ ε n := fun n ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_nonneg : ∀ n, 0 ≤ S_mom n := fun n ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hε_shift : ∀ n,
      (∑ i : Fin m, ∑ s ∈ Finset.range (n + 1), ‖(loc i s).x - st.x‖ ^ 2) = ε n := by
    intro n
    dsimp only [ε]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_range_succ', hloc_zero i, fedLADALocalInit_x, sub_self, norm_zero,
      sq, zero_mul, add_zero]
  have hS_shift : ∀ n,
      (∑ i : Fin m, ∑ s ∈ Finset.range (n + 1),
        ‖hadamard (loc i s).m (loc i s).vartheta‖ ^ 2) = S_mom n := by
    intro n
    dsimp only [S_mom]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_range_succ', hloc_zero i, fedLADALocalInit_m, hadamard_zero_left,
      norm_zero, sq, zero_mul, add_zero]
  have hε_mono : ∀ n, ε n ≤ ε (n + 1) := fun n ↦ by
    dsimp only [ε]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg ‖(loc i (n + 1)).x - st.x‖]
  let D₁ := (1 - cfg.α) * (1 + 1 / a) * cfg.η_l ^ 2 * ‖st.g_a‖ ^ 2
  let D₂ := 4 * (1 - cfg.β₁) * G_ϑ ^ 2 * constSigmaSq σ_l σ_g σ_u
  have hstep_ε : ∀ τ : ℕ, τ < k →
      ε (τ + 1) ≤ (1 + a) * ε τ +
        cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * S_mom (τ + 1) +
        ((m : ℝ) * ((τ + 1 : ℕ) : ℝ)) * D₁ := by
    intro τ _
    have hpoint : ∀ (i : Fin m) (s : ℕ),
        ‖(loc i (s + 1)).x - st.x‖ ^ 2 ≤
          (1 + a) * ‖(loc i s).x - st.x‖ ^ 2 +
            cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 *
              ‖hadamard (loc i (s + 1)).m (loc i (s + 1)).vartheta‖ ^ 2 + D₁ := by
      intro i s
      rw [hloc_succ i s]
      exact eps_k_step_le cfg ha hα0 hα1 st.x st.g_a (g_i i (s + 1)) (loc i s)
    calc
      ε (τ + 1)
        ≤ ∑ i : Fin m, ∑ s ∈ Finset.range (τ + 1),
            ((1 + a) * ‖(loc i s).x - st.x‖ ^ 2 +
              cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 *
                ‖hadamard (loc i (s + 1)).m (loc i (s + 1)).vartheta‖ ^ 2 + D₁) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ hpoint i s
      _ = (1 + a) * ε τ + cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * S_mom (τ + 1) +
            ((m : ℝ) * ((τ + 1 : ℕ) : ℝ)) * D₁ := by
          simp only [S_mom, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
          rw [hε_shift τ]
          ring
  have hstep_S : ∀ τ : ℕ, τ < k →
      S_mom (τ + 1) ≤ cfg.β₁ * S_mom τ +
        4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 * ε (τ + 1) +
        ((m : ℝ) * ((τ + 1 : ℕ) : ℝ)) * D₂ := by
    intro τ _
    have hpoint : ∀ (i : Fin m) (s : ℕ),
        ‖hadamard (loc i (s + 1)).m (loc i (s + 1)).vartheta‖ ^ 2 ≤
          cfg.β₁ * ‖hadamard (loc i s).m (loc i s).vartheta‖ ^ 2 +
            4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 * ‖(loc i s).x - st.x‖ ^ 2 + D₂ := by
      intro i s
      have hv_pos : ∀ j : Fin d, 0 < (loc i s).vHat j := fun j ↦
        (sq_pos_of_pos hε).trans_le
          (fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.g_a (g_i i) _ (hv_low j) s)
      have hv_low_succ : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ (loc i (s + 1)).vHat j := fun j ↦
        fedLADALocalRollout_vHat_ge_of_init cfg st.x st.v st.g_a (g_i i) _ (hv_low j) (s + 1)
      have hv_high_succ : ∀ j : Fin d, (loc i (s + 1)).vHat j ≤ G_g ^ 2 := fun j ↦
        (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 st.x st.v st.g_a (g_i i)
          (hv_high j) (s + 1) fun r _ ↦ (sq_apply_le_linfNorm_sq (g_i i r) j).trans
            (pow_le_pow_left₀ (linfNorm_nonneg _) (hlinf i _) 2)).2
      have hϑ_succ :
          linfNorm (fedLADALocalStep cfg st.g_a (loc i s) (g_i i (s + 1))).vartheta ≤ G_ϑ := by
        rw [← hloc_succ i s]
        exact (fedLADALocalRollout_vartheta_bounds hε hεG hv_low_succ hv_high_succ).2.trans hGϑ
      have h1 := s_k_step_le cfg hβ₁0 hβ₁1 st.g_a (g_i i (s + 1))
        (gradF_loc i (loc i s).x) (gradF_loc i st.x) (globalGrad gradF_loc st.x)
        (loc i s).x st.x (loc i s) hv_pos hϑ_succ
        (hLip i (loc i s).x st.x) (hHet i st.x) (hGlob st.x)
      have hg_sub : ‖g_i i (s + 1) - gradF_loc i (loc i s).x‖ ^ 2 ≤ σ_l ^ 2 := by
        rw [hg_eq i s, sub_self, norm_zero, sq, zero_mul]
        exact sq_nonneg σ_l
      rw [hloc_succ i s]
      refine h1.trans ?_
      dsimp only [D₂]
      rw [constSigmaSq_def]
      have : 0 ≤ 4 * (1 - cfg.β₁) * G_ϑ ^ 2 := by
        have : 0 ≤ 1 - cfg.β₁ := sub_nonneg.mpr hβ₁1
        positivity
      nlinarith
    calc
      S_mom (τ + 1)
        ≤ ∑ i : Fin m, ∑ s ∈ Finset.range (τ + 1),
            (cfg.β₁ * ‖hadamard (loc i s).m (loc i s).vartheta‖ ^ 2 +
              4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 * ‖(loc i s).x - st.x‖ ^ 2 + D₂) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ hpoint i s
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
    (sq_nonneg _) hden hp hcond ε S_mom
    (by simp only [ε, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero])
    (by simp only [S_mom, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero])
    hε_nonneg hS_nonneg hk hstep_ε hstep_S

end AppendixBounds

end

end Papers.arxiv_2308_00522
