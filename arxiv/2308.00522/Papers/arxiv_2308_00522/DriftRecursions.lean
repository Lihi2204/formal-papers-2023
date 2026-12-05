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

public import Papers.arxiv_2308_00522.Algorithms

import Mathlib.Tactic.Positivity

/-!
# Appendix B.2 Scalar Recursions, Coupled Drift System, and Condition Equation

Scalar and coupled-sequence recursions for the Appendix B.2 analysis of `arXiv:2308.00522v1`:
`A_k^t` exponential-decay telescoping (`ak_recursion_le`, `sum_pow_mul_s_ge`, `ak_bound_of_bk`),
one-step local drift (`eps_k_step_le`) and adaptive momentum norm (`s_k_step_le`) inequalities,
the quadratic condition equation `\label{condition_equation}` (`conditionEquation`), the coupled
drift recursion (`coupled_drift_step_of_conditionEquation`, `eps_k_bound_of_coupled_drift`,
`drift_bound_of_abstract_recursions`), and explicit root construction under the repaired local
step-size condition (`exists_a_gamma_of_eta_l_le`).

## Main declarations

- `Papers.arxiv_2308_00522.ak_recursion_le`,
  `Papers.arxiv_2308_00522.sum_pow_mul_s_ge`,
  `Papers.arxiv_2308_00522.ak_bound_of_bk`
- `Papers.arxiv_2308_00522.eps_k_step_le`,
  `Papers.arxiv_2308_00522.s_k_step_le`
- `Papers.arxiv_2308_00522.conditionEquation`,
  `Papers.arxiv_2308_00522.conditionEquation_def`,
  `Papers.arxiv_2308_00522.q_eq_of_conditionEquation`,
  `Papers.arxiv_2308_00522.coupled_drift_step_of_conditionEquation`,
  `Papers.arxiv_2308_00522.gamma_pos_le_constC1_mul_sq`,
  `Papers.arxiv_2308_00522.eps_k_bound_of_coupled_drift`,
  `Papers.arxiv_2308_00522.drift_bound_of_abstract_recursions`,
  `Papers.arxiv_2308_00522.exists_a_gamma_of_eta_l_le`

## Source correspondence

- `src/appendix.tex:325-334, 465-485`: Eq. (7) and `A_K^t` / `A` bounds.
- `src/appendix.tex:362-453`: `ε_k^t` and `S_k^t` coupled recursions,
  Eq. (9), and positive root construction.
-/

@[expose] public section

namespace Papers.arxiv_2308_00522

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

noncomputable section

section DriftRecursions

variable {d : ℕ}

/-- **Appendix B.2.2 (Eq. (7) `\label{ak}`, `src/appendix.tex:325-334`)**:
if `0 ≤ β₁` and `A (k + 1) ≤ β₁ * A k + (1 - β₁) * B (k + 1)` for all `k < K`, then
`A K ≤ β₁^K * A 0 + (1 - β₁) * ∑_{τ=1}^K β₁^{K - τ} * B τ`. -/
theorem ak_recursion_le {β₁ : ℝ} (hβ0 : 0 ≤ β₁)
    (A B : ℕ → ℝ) (K : ℕ)
    (hstep : ∀ k < K, A (k + 1) ≤ β₁ * A k + (1 - β₁) * B (k + 1)) :
    A K ≤ β₁ ^ K * A 0 + (1 - β₁) * ∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * B τ := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hk := ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    have hlast := hstep k (Nat.lt_succ_self k)
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.sub_self, pow_zero, one_mul]
    have hsum_scale :
        β₁ * ∑ τ ∈ Finset.Icc 1 k, β₁ ^ (k - τ) * B τ =
          ∑ τ ∈ Finset.Icc 1 k, β₁ ^ (k + 1 - τ) * B τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hτle : τ ≤ k := (Finset.mem_Icc.mp hτ).2
      rw [Nat.succ_sub hτle, pow_succ']
      ring
    calc
      A (k + 1) ≤ β₁ * A k + (1 - β₁) * B (k + 1) := hlast
      _ ≤ β₁ * (β₁ ^ k * A 0 + (1 - β₁) * ∑ τ ∈ Finset.Icc 1 k, β₁ ^ (k - τ) * B τ) +
            (1 - β₁) * B (k + 1) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hk hβ0) _
      _ = β₁ ^ (k + 1) * A 0 +
            (1 - β₁) *
              ((∑ τ ∈ Finset.Icc 1 k, β₁ ^ (k + 1 - τ) * B τ) + B (k + 1)) := by
          rw [pow_succ', ← hsum_scale]
          ring

/-- **Appendix B.2.2 (Lower bound on `A`, `src/appendix.tex:478-485`)**:
if `0 ≤ β₁` and `s τ ≥ 0` for all `τ`, then
`∑_{τ=1}^K s τ ≤ ∑_{τ=1}^K β₁^{K - τ} * ∑_{τ'=1}^τ s τ'`. -/
theorem sum_pow_mul_s_ge {β₁ : ℝ} (hβ0 : 0 ≤ β₁)
    (s : ℕ → ℝ) (hs : ∀ τ, 0 ≤ s τ) (K : ℕ) :
    (∑ τ ∈ Finset.Icc 1 K, s τ) ≤
      ∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * ∑ τ' ∈ Finset.Icc 1 τ, s τ' := by
  cases K with
  | zero => simp
  | succ k =>
    have hrhs :=
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)
        (fun τ ↦ β₁ ^ (k + 1 - τ) * ∑ τ' ∈ Finset.Icc 1 τ, s τ')
    rw [hrhs, Nat.sub_self, pow_zero, one_mul]
    have hnonneg :
        0 ≤ ∑ τ ∈ Finset.Icc 1 k, β₁ ^ (k + 1 - τ) * ∑ τ' ∈ Finset.Icc 1 τ, s τ' :=
      Finset.sum_nonneg fun τ _ ↦
        mul_nonneg (pow_nonneg hβ0 _) (Finset.sum_nonneg fun τ' _ ↦ hs τ')
    linarith

/-- **Appendix B.2.2 (Combined `A_K^t` / `R_{2.a}` bound, `src/appendix.tex:465-475`)**:
if `0 ≤ β₁ < 1`, `0 < K`, `0 ≤ B_const`, `0 ≤ A_0`, and `B τ ≤ B_const + (1 - τ / K) * A_0`
for all `1 ≤ τ ≤ K`, then
`β₁^K * A_0 + (1 - β₁) * ∑_{τ=1}^K β₁^{K - τ} * B τ ≤
(β₁ / ((1 - β₁) * K)) * A_0 + B_const`. -/
theorem ak_bound_of_bk {β₁ A_0 B_const : ℝ} {K : ℕ}
    (hβ0 : 0 ≤ β₁) (hβ1 : β₁ < 1) (hK : 0 < K)
    (hA0 : 0 ≤ A_0) (hB_const : 0 ≤ B_const)
    (B : ℕ → ℝ)
    (hB : ∀ τ ∈ Finset.Icc 1 K, B τ ≤ B_const + (1 - (τ : ℝ) / (K : ℝ)) * A_0) :
    β₁ ^ K * A_0 + (1 - β₁) * ∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * B τ ≤
      (β₁ / ((1 - β₁) * (K : ℝ))) * A_0 + B_const := by
  have h1_sub_pos : 0 ≤ 1 - β₁ := (sub_pos.mpr hβ1).le
  have hsum_le :
      (∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * B τ) ≤
        (∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ)) * B_const +
          (∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * (1 - (τ : ℝ) / (K : ℝ))) * A_0 := by
    calc
      (∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * B τ)
        ≤ ∑ τ ∈ Finset.Icc 1 K,
            β₁ ^ (K - τ) * (B_const + (1 - (τ : ℝ) / (K : ℝ)) * A_0) :=
          Finset.sum_le_sum fun τ hτ ↦
            mul_le_mul_of_nonneg_left (hB τ hτ) (pow_nonneg hβ0 _)
      _ = (∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ)) * B_const +
            (∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * (1 - (τ : ℝ) / (K : ℝ))) * A_0 := by
          simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  have hgeom_one : ∀ n : ℕ,
      (1 - β₁) * ∑ τ ∈ Finset.Icc 1 n, β₁ ^ (n - τ) = 1 - β₁ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.sub_self, pow_zero]
      have hscale :
          (∑ τ ∈ Finset.Icc 1 k, β₁ ^ (k + 1 - τ)) =
            β₁ * ∑ τ ∈ Finset.Icc 1 k, β₁ ^ (k - τ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        rw [Nat.succ_sub (Finset.mem_Icc.mp hτ).2, pow_succ']
      rw [hscale, mul_add]
      have hmul :
          (1 - β₁) * (β₁ * ∑ τ ∈ Finset.Icc 1 k, β₁ ^ (k - τ)) =
            β₁ * ((1 - β₁) * ∑ τ ∈ Finset.Icc 1 k, β₁ ^ (k - τ)) := by ring
      rw [hmul, ih, pow_succ']
      ring
  have hgeom_B :
      (1 - β₁) * (∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ)) * B_const ≤ B_const := by
    rw [hgeom_one K]
    have : 0 ≤ β₁ ^ K := pow_nonneg hβ0 K
    nlinarith
  have hA0_coeff :
      β₁ ^ K +
        (1 - β₁) * ∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * (1 - (τ : ℝ) / (K : ℝ)) ≤
      β₁ / ((1 - β₁) * (K : ℝ)) := by
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hreindex :
        (∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * (1 - (τ : ℝ) / (K : ℝ))) =
          ∑ u ∈ Finset.range K, (u : ℝ) * β₁ ^ u / (K : ℝ) := by
      refine Finset.sum_bij (fun τ _ ↦ K - τ) ?_ ?_ ?_ ?_
      · intro τ hτ
        have := Finset.mem_Icc.mp hτ
        rw [Finset.mem_range]
        omega
      · intro τ₁ hτ₁ τ₂ hτ₂ heq
        have := Finset.mem_Icc.mp hτ₁
        have := Finset.mem_Icc.mp hτ₂
        omega
      · intro u hu
        rw [Finset.mem_range] at hu
        exact ⟨K - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro τ hτ
        have hτ_le : τ ≤ K := (Finset.mem_Icc.mp hτ).2
        rw [Nat.cast_sub hτ_le]
        field_simp [hK_ne]
    rw [hreindex]
    rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · rw [zero_pow hK.ne', zero_add, sub_zero, one_mul, zero_div]
      refine le_of_eq (Finset.sum_eq_zero fun u _ ↦ ?_)
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · rw [zero_pow hu, mul_zero, zero_div]
    · exact pow_add_one_sub_mul_sum_le_div hβ_pos hβ1 hK
  calc
    β₁ ^ K * A_0 + (1 - β₁) * ∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * B τ
      ≤ β₁ ^ K * A_0 +
          (1 - β₁) *
            ((∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ)) * B_const +
              (∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * (1 - (τ : ℝ) / (K : ℝ))) * A_0) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsum_le h1_sub_pos) _
    _ = (β₁ ^ K +
          (1 - β₁) * ∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ) * (1 - (τ : ℝ) / (K : ℝ))) * A_0 +
        (1 - β₁) * (∑ τ ∈ Finset.Icc 1 K, β₁ ^ (K - τ)) * B_const := by ring
    _ ≤ (β₁ / ((1 - β₁) * (K : ℝ))) * A_0 + B_const :=
        add_le_add (mul_le_mul_of_nonneg_right hA0_coeff hA0) hgeom_B

/-- **Appendix B.2.2 (One-step local drift inequality for `ε_k^t`, `src/appendix.tex:362-372`)**:
for `0 < a` and `0 ≤ α ≤ 1`,
`‖(fedLADALocalStep cfg g_a_t st g_curr).x - x_t‖^2 ≤ (1 + a) * ‖st.x - x_t‖^2 +
α * (1 + 1 / a) * η_l^2 * ‖st'.m ⊙ st'.ϑ‖^2 + (1 - α) * (1 + 1 / a) * η_l^2 * ‖g_a_t‖^2`. -/
theorem eps_k_step_le (cfg : FedLADAParams) {a : ℝ}
    (ha : 0 < a) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    (x_t g_a_t g_curr : EuclideanSpace ℝ (Fin d))
    (st : FedLADALocalState d) :
    ‖(fedLADALocalStep cfg g_a_t st g_curr).x - x_t‖ ^ 2 ≤
      (1 + a) * ‖st.x - x_t‖ ^ 2 +
        cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 *
          ‖hadamard (fedLADALocalStep cfg g_a_t st g_curr).m
            (fedLADALocalStep cfg g_a_t st g_curr).vartheta‖ ^ 2 +
        (1 - cfg.α) * (1 + 1 / a) * cfg.η_l ^ 2 * ‖g_a_t‖ ^ 2 := by
  let st' := fedLADALocalStep cfg g_a_t st g_curr
  have hdiff :
      st'.x - x_t =
        (st.x - x_t) -
          cfg.η_l • (cfg.α • hadamard st'.m st'.vartheta + (1 - cfg.α) • g_a_t) := by
    change (st.x - cfg.η_l • (cfg.α • hadamard st'.m st'.vartheta + (1 - cfg.α) • g_a_t)) - x_t = _
    abel
  rw [hdiff]
  have h1 :
      ‖(st.x - x_t) - cfg.η_l • (cfg.α • hadamard st'.m st'.vartheta + (1 - cfg.α) • g_a_t)‖ ^ 2 ≤
        (1 + a) * ‖st.x - x_t‖ ^ 2 +
          (1 + 1 / a) *
            ‖cfg.η_l • (cfg.α • hadamard st'.m st'.vartheta + (1 - cfg.α) • g_a_t)‖ ^ 2 :=
    norm_sub_sq_le_of_pos ha
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
  have h2 :
      ‖cfg.α • hadamard st'.m st'.vartheta + (1 - cfg.α) • g_a_t‖ ^ 2 ≤
        cfg.α * ‖hadamard st'.m st'.vartheta‖ ^ 2 + (1 - cfg.α) * ‖g_a_t‖ ^ 2 :=
    norm_convex_comb_sq_le hα0 hα1
  have hcoeff_pos : 0 ≤ (1 + 1 / a) * cfg.η_l ^ 2 := by positivity
  calc
    ‖(st.x - x_t) - cfg.η_l • (cfg.α • hadamard st'.m st'.vartheta + (1 - cfg.α) • g_a_t)‖ ^ 2
      ≤ (1 + a) * ‖st.x - x_t‖ ^ 2 +
          (1 + 1 / a) *
            (cfg.η_l ^ 2 *
              ‖cfg.α • hadamard st'.m st'.vartheta + (1 - cfg.α) • g_a_t‖ ^ 2) := h1
    _ ≤ (1 + a) * ‖st.x - x_t‖ ^ 2 +
          (1 + 1 / a) *
            (cfg.η_l ^ 2 *
              (cfg.α * ‖hadamard st'.m st'.vartheta‖ ^ 2 + (1 - cfg.α) * ‖g_a_t‖ ^ 2)) := by
        refine add_le_add_right ?_ _
        have hmul := mul_le_mul_of_nonneg_left h2 hcoeff_pos
        linarith
    _ = (1 + a) * ‖st.x - x_t‖ ^ 2 +
          cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * ‖hadamard st'.m st'.vartheta‖ ^ 2 +
          (1 - cfg.α) * (1 + 1 / a) * cfg.η_l ^ 2 * ‖g_a_t‖ ^ 2 := by ring

/-- **Appendix B.2.2 (One-step adaptive gradient inequality for `S_k^t`,
`src/appendix.tex:376-387`)**. -/
theorem s_k_step_le (cfg : FedLADAParams)
    (hβ0 : 0 ≤ cfg.β₁) (hβ1 : cfg.β₁ ≤ 1)
    {G_ϑ L σ_g σ_u : ℝ}
    (g_a_t g_curr grad_loc_curr grad_loc_xt grad_glob_xt x_curr x_t :
      EuclideanSpace ℝ (Fin d))
    (st : FedLADALocalState d)
    (hv : ∀ j : Fin d, 0 < st.vHat j)
    (hϑ : linfNorm (fedLADALocalStep cfg g_a_t st g_curr).vartheta ≤ G_ϑ)
    (hLip : ‖grad_loc_curr - grad_loc_xt‖ ≤ L * ‖x_curr - x_t‖)
    (hHet : ‖grad_loc_xt - grad_glob_xt‖ ^ 2 ≤ σ_g ^ 2)
    (hGlob : ‖grad_glob_xt‖ ^ 2 ≤ σ_u ^ 2) :
    ‖hadamard (fedLADALocalStep cfg g_a_t st g_curr).m
        (fedLADALocalStep cfg g_a_t st g_curr).vartheta‖ ^ 2 ≤
      cfg.β₁ * ‖hadamard st.m st.vartheta‖ ^ 2 +
        4 * (1 - cfg.β₁) * G_ϑ ^ 2 *
          (‖g_curr - grad_loc_curr‖ ^ 2 + L ^ 2 * ‖x_curr - x_t‖ ^ 2 +
            σ_g ^ 2 + σ_u ^ 2) := by
  let st' := fedLADALocalStep cfg g_a_t st g_curr
  have hm_eq :
      hadamard st'.m st'.vartheta =
        cfg.β₁ • hadamard st.m st'.vartheta +
          (1 - cfg.β₁) • hadamard g_curr st'.vartheta := by
    ext j
    simp only [st', fedLADALocalStep_m, PiLp.add_apply, PiLp.smul_apply,
      hadamard_apply, smul_eq_mul]
    ring
  have h1 :
      ‖hadamard st'.m st'.vartheta‖ ^ 2 ≤
        cfg.β₁ * ‖hadamard st.m st'.vartheta‖ ^ 2 +
          (1 - cfg.β₁) * ‖hadamard g_curr st'.vartheta‖ ^ 2 := by
    rw [hm_eq]
    exact norm_convex_comb_sq_le hβ0 hβ1
  have hmono : ‖hadamard st.m st'.vartheta‖ ^ 2 ≤ ‖hadamard st.m st.vartheta‖ ^ 2 := by
    refine norm_hadamard_sq_le_of_coord_le
      (fun j ↦ invSqrt_apply_nonneg st'.vHat j) fun j ↦ ?_
    simp only [FedLADALocalState.vartheta_apply]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hv j))
      (Real.sqrt_le_sqrt (le_vecMax_right _ _ j))
  have hg_bound :
      ‖hadamard g_curr st'.vartheta‖ ^ 2 ≤
        4 * G_ϑ ^ 2 *
          (‖g_curr - grad_loc_curr‖ ^ 2 + L ^ 2 * ‖x_curr - x_t‖ ^ 2 +
            σ_g ^ 2 + σ_u ^ 2) := by
    have hhad : ‖hadamard g_curr st'.vartheta‖ ^ 2 ≤ G_ϑ ^ 2 * ‖g_curr‖ ^ 2 := by
      calc
        ‖hadamard g_curr st'.vartheta‖ ^ 2
          ≤ ‖g_curr‖ ^ 2 * linfNorm st'.vartheta ^ 2 := norm_hadamard_sq_le _ _
        _ ≤ ‖g_curr‖ ^ 2 * G_ϑ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (linfNorm_nonneg _) hϑ 2) (sq_nonneg _)
        _ = G_ϑ ^ 2 * ‖g_curr‖ ^ 2 := mul_comm _ _
    have hfour :
        ‖g_curr‖ ^ 2 ≤
          4 * (‖g_curr - grad_loc_curr‖ ^ 2 + ‖grad_loc_curr - grad_loc_xt‖ ^ 2 +
            ‖grad_loc_xt - grad_glob_xt‖ ^ 2 + ‖grad_glob_xt‖ ^ 2) := by
      calc
        ‖g_curr‖ ^ 2
          = ‖(g_curr - grad_loc_curr) + (grad_loc_curr - grad_loc_xt) +
              (grad_loc_xt - grad_glob_xt) + grad_glob_xt‖ ^ 2 := by
            congr 2; abel
        _ ≤ 4 * (‖g_curr - grad_loc_curr‖ ^ 2 + ‖grad_loc_curr - grad_loc_xt‖ ^ 2 +
              ‖grad_loc_xt - grad_glob_xt‖ ^ 2 + ‖grad_glob_xt‖ ^ 2) :=
            norm_add_four_sq_le _ _ _ _
    have hlip_sq : ‖grad_loc_curr - grad_loc_xt‖ ^ 2 ≤ L ^ 2 * ‖x_curr - x_t‖ ^ 2 := by
      calc
        ‖grad_loc_curr - grad_loc_xt‖ ^ 2
          ≤ (L * ‖x_curr - x_t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hLip 2
        _ = L ^ 2 * ‖x_curr - x_t‖ ^ 2 := by ring
    calc
      ‖hadamard g_curr st'.vartheta‖ ^ 2
        ≤ G_ϑ ^ 2 * ‖g_curr‖ ^ 2 := hhad
      _ ≤ G_ϑ ^ 2 *
            (4 * (‖g_curr - grad_loc_curr‖ ^ 2 +
              (L ^ 2 * ‖x_curr - x_t‖ ^ 2) + σ_g ^ 2 + σ_u ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (hfour.trans ?_) (sq_nonneg G_ϑ)
          linarith
      _ = 4 * G_ϑ ^ 2 *
            (‖g_curr - grad_loc_curr‖ ^ 2 + L ^ 2 * ‖x_curr - x_t‖ ^ 2 +
              σ_g ^ 2 + σ_u ^ 2) := by ring
  calc
    ‖hadamard st'.m st'.vartheta‖ ^ 2
      ≤ cfg.β₁ * ‖hadamard st.m st'.vartheta‖ ^ 2 +
          (1 - cfg.β₁) * ‖hadamard g_curr st'.vartheta‖ ^ 2 := h1
    _ ≤ cfg.β₁ * ‖hadamard st.m st.vartheta‖ ^ 2 +
          (1 - cfg.β₁) *
            (4 * G_ϑ ^ 2 *
              (‖g_curr - grad_loc_curr‖ ^ 2 + L ^ 2 * ‖x_curr - x_t‖ ^ 2 +
                σ_g ^ 2 + σ_u ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hmono hβ0)
          (mul_le_mul_of_nonneg_left hg_bound (sub_nonneg.mpr hβ1))
    _ = cfg.β₁ * ‖hadamard st.m st.vartheta‖ ^ 2 +
          4 * (1 - cfg.β₁) * G_ϑ ^ 2 *
            (‖g_curr - grad_loc_curr‖ ^ 2 + L ^ 2 * ‖x_curr - x_t‖ ^ 2 +
              σ_g ^ 2 + σ_u ^ 2) := by ring

/-- **Condition Equation (Eq. (8), `src/appendix.tex:398`)**:
`4 β₁(1-β₁) G_ϑ^2 L^2 γ^2 + (1+a-β₁) γ - α (1+a)(1+1/a) η_l^2 = 0`. -/
def conditionEquation (β₁ G_ϑ L a α η_l γ : ℝ) : Prop :=
  4 * β₁ * (1 - β₁) * G_ϑ ^ 2 * L ^ 2 * γ ^ 2 + (1 + a - β₁) * γ -
    α * (1 + a) * (1 + 1 / a) * η_l ^ 2 = 0

/-- Definitional characterization of `conditionEquation`. -/
theorem conditionEquation_def (β₁ G_ϑ L a α η_l γ : ℝ) :
    conditionEquation β₁ G_ϑ L a α η_l γ ↔
      4 * β₁ * (1 - β₁) * G_ϑ ^ 2 * L ^ 2 * γ ^ 2 + (1 + a - β₁) * γ -
        α * (1 + a) * (1 + 1 / a) * η_l ^ 2 = 0 := Iff.rfl

/-- Equivalence between `conditionEquation` and the identity for `q`:
`(γ - α * (1 + 1 / a) * η_l^2) / (1 - 4 * γ * (1 - β₁) * G_ϑ^2 * L^2) = γ * β₁ / (1 + a)`
(`src/appendix.tex:407`). -/
theorem q_eq_of_conditionEquation {β₁ G_ϑ L a α η_l γ : ℝ}
    (ha : 1 + a ≠ 0)
    (hden : 1 - 4 * γ * (1 - β₁) * G_ϑ ^ 2 * L ^ 2 ≠ 0)
    (hcond : conditionEquation β₁ G_ϑ L a α η_l γ) :
    (γ - α * (1 + 1 / a) * η_l ^ 2) / (1 - 4 * γ * (1 - β₁) * G_ϑ ^ 2 * L ^ 2) =
      γ * β₁ / (1 + a) := by
  unfold conditionEquation at hcond
  rw [div_eq_div_iff hden ha]
  linarith

/-- **Coupled Drift Recursion (`src/appendix.tex:390-410`, Eq. (9))**. -/
theorem coupled_drift_step_of_conditionEquation
    {β₁ G_ϑ L a α η_l γ ε_prev ε_curr S_prev S_curr mk D₁ D₂ : ℝ}
    (ha : 0 < 1 + a) (hγ : 0 ≤ γ)
    (hden : 0 < 1 - 4 * γ * (1 - β₁) * G_ϑ ^ 2 * L ^ 2)
    (hcond : conditionEquation β₁ G_ϑ L a α η_l γ)
    (hε : ε_curr ≤ (1 + a) * ε_prev + α * (1 + 1 / a) * η_l ^ 2 * S_curr + mk * D₁)
    (hS : S_curr ≤ β₁ * S_prev + 4 * (1 - β₁) * G_ϑ ^ 2 * L ^ 2 * ε_curr + mk * D₂) :
    let den := 1 - 4 * γ * (1 - β₁) * G_ϑ ^ 2 * L ^ 2
    let p := (1 + a) / den
    let q := γ * β₁ / (1 + a)
    let C := (D₁ + γ * D₂) / den
    ε_curr + q * S_curr ≤ p * (ε_prev + q * S_prev) + mk * C := by
  intro den p q C
  have hcomb :
      den * ε_curr + (γ - α * (1 + 1 / a) * η_l ^ 2) * S_curr ≤
        (1 + a) * ε_prev + γ * β₁ * S_prev + mk * (D₁ + γ * D₂) := by
    have hγS := mul_le_mul_of_nonneg_left hS hγ
    dsimp [den]
    linarith
  have hq_eq : (γ - α * (1 + 1 / a) * η_l ^ 2) / den = q :=
    q_eq_of_conditionEquation ha.ne' hden.ne' hcond
  have hdiv := (div_le_div_iff_of_pos_right hden).mpr hcomb
  have hleft :
      (den * ε_curr + (γ - α * (1 + 1 / a) * η_l ^ 2) * S_curr) / den =
        ε_curr + q * S_curr := by
    rw [add_div, mul_div_cancel_left₀ ε_curr hden.ne', mul_comm _ S_curr,
      mul_div_assoc, hq_eq, mul_comm]
  have hright :
      ((1 + a) * ε_prev + γ * β₁ * S_prev + mk * (D₁ + γ * D₂)) / den =
        p * (ε_prev + q * S_prev) + mk * C := by
    dsimp [p, q, C]
    field_simp [hden.ne', ha.ne']
  linarith

/-- **Upper bound on the positive root `γ^+ ≤ γ_{++} = C₁ η_l^2`** (`src/appendix.tex:437-443`). -/
theorem gamma_pos_le_constC1_mul_sq {β₁ G_ϑ L a α η_l γ : ℝ}
    (hβ0 : 0 ≤ β₁) (hβ1 : β₁ ≤ 1) (ha : 0 < a)
    (hcond : conditionEquation β₁ G_ϑ L a α η_l γ) :
    γ ≤ constC1 α β₁ a * η_l ^ 2 := by
  unfold conditionEquation at hcond
  rw [constC1_def]
  have h1a_β : 0 < 1 + a - β₁ := by linarith
  have hquad_nonneg : 0 ≤ 4 * β₁ * (1 - β₁) * G_ϑ ^ 2 * L ^ 2 * γ ^ 2 := by
    have : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ1
    positivity
  have hlin : (1 + a - β₁) * γ ≤ α * (1 + a) * (1 + 1 / a) * η_l ^ 2 := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1a_β]
  linarith

/-- **Telescoped bound on `ε_k^t` from the coupled drift recursion**
(`src/appendix.tex:419-452`). -/
theorem eps_k_bound_of_coupled_drift
    (ε S : ℕ → ℝ) {K k : ℕ} (hK : 2 ≤ K) (hk : k ≤ K)
    {p q m_real C : ℝ} (hm : 0 ≤ m_real) (hC : 0 ≤ C)
    (hp : p = 1 + 1 / ((K : ℝ) - 1))
    (hε0 : ε 0 = 0) (hS0 : S 0 = 0)
    (hstep : ∀ τ : ℕ, τ < k →
      ε (τ + 1) + q * S (τ + 1) ≤ p * (ε τ + q * S τ) + m_real * ((τ + 1 : ℕ) : ℝ) * C) :
    ε k ≤ 3 * m_real * (K : ℝ) ^ 2 * C - q * S k := by
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
    linarith
  have hp_gt : 1 < p := by
    rw [hp]
    have : 0 < 1 / ((K : ℝ) - 1) := one_div_pos.mpr hK1_pos
    linarith
  have hp_pos : 0 ≤ p := by linarith
  have hind :
      ∀ n ≤ k,
        ε n + q * S n ≤ m_real * C * ∑ τ ∈ Finset.Icc 1 n, (τ : ℝ) * p ^ (n - τ) := by
    intro n hn
    induction n with
    | zero => simp [hε0, hS0]
    | succ n ih =>
      have hn_lt : n < k := Nat.lt_of_succ_le hn
      have hprev := ih (Nat.le_of_lt hn_lt)
      have hcurr := hstep n hn_lt
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.sub_self, pow_zero, mul_one]
      have hscale :
          p * ∑ τ ∈ Finset.Icc 1 n, (τ : ℝ) * p ^ (n - τ) =
            ∑ τ ∈ Finset.Icc 1 n, (τ : ℝ) * p ^ (n + 1 - τ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hτle : τ ≤ n := (Finset.mem_Icc.mp hτ).2
        rw [Nat.succ_sub hτle, pow_succ']
        ring
      calc
        ε (n + 1) + q * S (n + 1)
          ≤ p * (ε n + q * S n) + m_real * ((n + 1 : ℕ) : ℝ) * C := hcurr
        _ ≤ p * (m_real * C * ∑ τ ∈ Finset.Icc 1 n, (τ : ℝ) * p ^ (n - τ)) +
              m_real * ((n + 1 : ℕ) : ℝ) * C :=
            add_le_add_left (mul_le_mul_of_nonneg_left hprev hp_pos) _
        _ = m_real * C *
              ((∑ τ ∈ Finset.Icc 1 n, (τ : ℝ) * p ^ (n + 1 - τ)) + ((n + 1 : ℕ) : ℝ)) := by
            rw [← hscale]
            ring
  have hsum_k := hind k le_rfl
  have hgeom :
      (∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * p ^ (k - τ)) ≤ 3 * (K : ℝ) ^ 2 :=
    geom_weighted_sum_le_three_mul_sq hK hk p hp_gt.le (le_of_eq hp)
  have hbound : ε k + q * S k ≤ 3 * m_real * (K : ℝ) ^ 2 * C := by
    calc
      ε k + q * S k
        ≤ m_real * C * ∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * p ^ (k - τ) := hsum_k
      _ ≤ m_real * C * (3 * (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hm hC)
      _ = 3 * m_real * (K : ℝ) ^ 2 * C := by ring
  linarith

/-- **Abstract Coupled Drift Solution (`src/appendix.tex:390-453`)**:
converts abstract scalar recursions for `ε` and `S_mom` into the explicit `C₂ / C₃` drift bound
for any `k ≤ K` (shared by both deterministic closed-loop rollouts and integrated stochastic
rollouts). -/
theorem drift_bound_of_abstract_recursions (cfg : FedLADAParams)
    (hK : 2 ≤ cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hα1 : cfg.α ≤ 1)
    {m_real G_ϑ L σ_l σ_g σ_u a γ ga_sq : ℝ}
    (hm : 0 ≤ m_real) (ha : 0 < a) (hγ : 0 ≤ γ) (hga : 0 ≤ ga_sq)
    (hden : 1 / 2 ≤ 1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2)
    (hp : (1 + a) / (1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2) ≤
      1 + 1 / ((cfg.K : ℝ) - 1))
    (hcond : conditionEquation cfg.β₁ G_ϑ L a cfg.α cfg.η_l γ)
    (ε S_mom : ℕ → ℝ) (hε0 : ε 0 = 0) (hS0 : S_mom 0 = 0)
    (hε_nonneg : ∀ n, 0 ≤ ε n) (hS_nonneg : ∀ n, 0 ≤ S_mom n)
    {k : ℕ} (hk : k ≤ cfg.K)
    (hstep_ε : ∀ τ : ℕ, τ < k →
      ε (τ + 1) ≤ (1 + a) * ε τ + cfg.α * (1 + 1 / a) * cfg.η_l ^ 2 * S_mom (τ + 1) +
        (m_real * ((τ + 1 : ℕ) : ℝ)) *
          ((1 - cfg.α) * (1 + 1 / a) * cfg.η_l ^ 2 * ga_sq))
    (hstep_S : ∀ τ : ℕ, τ < k →
      S_mom (τ + 1) ≤ cfg.β₁ * S_mom τ + 4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 * ε (τ + 1) +
        (m_real * ((τ + 1 : ℕ) : ℝ)) * (4 * (1 - cfg.β₁) * G_ϑ ^ 2 * constSigmaSq σ_l σ_g σ_u)) :
    ε k ≤ m_real * (cfg.K : ℝ) *
      (constC2_repaired cfg.α a cfg.K * cfg.η_l ^ 2 * ga_sq +
        constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * cfg.η_l ^ 2 * constSigmaSq σ_l σ_g σ_u) := by
  let D₁ := (1 - cfg.α) * (1 + 1 / a) * cfg.η_l ^ 2 * ga_sq
  let D₂ := 4 * (1 - cfg.β₁) * G_ϑ ^ 2 * constSigmaSq σ_l σ_g σ_u
  let den := 1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2
  let q := γ * cfg.β₁ / (1 + a)
  let C := (D₁ + γ * D₂) / den
  have hden_pos : 0 < den := by dsimp only [den]; linarith
  have hq_nonneg : 0 ≤ q := by dsimp only [q]; positivity
  have hD₁_nonneg : 0 ≤ D₁ := by
    dsimp only [D₁]
    have : 0 ≤ 1 - cfg.α := sub_nonneg.mpr hα1
    positivity
  have hD₂_nonneg : 0 ≤ D₂ := by
    dsimp only [D₂]
    rw [constSigmaSq_def]
    have : 0 ≤ 1 - cfg.β₁ := sub_nonneg.mpr hβ₁1
    positivity
  have hC_nonneg : 0 ≤ C := by dsimp only [C]; positivity
  have hcoupled : ∀ τ : ℕ, τ < k →
      ε (τ + 1) + q * S_mom (τ + 1) ≤
        (1 + 1 / ((cfg.K : ℝ) - 1)) * (ε τ + q * S_mom τ) +
          m_real * ((τ + 1 : ℕ) : ℝ) * C := by
    intro τ hτ
    have hstep := coupled_drift_step_of_conditionEquation
      (by linarith : 0 < 1 + a) hγ hden_pos hcond (hstep_ε τ hτ) (hstep_S τ hτ)
    have hnonneg : 0 ≤ ε τ + q * S_mom τ :=
      add_nonneg (hε_nonneg τ) (mul_nonneg hq_nonneg (hS_nonneg τ))
    exact hstep.trans (add_le_add_left (mul_le_mul_of_nonneg_right hp hnonneg) _)
  have hbound := eps_k_bound_of_coupled_drift ε S_mom hK hk hm hC_nonneg rfl
    hε0 hS0 hcoupled
  have hqS_nonneg : 0 ≤ q * S_mom k := mul_nonneg hq_nonneg (hS_nonneg k)
  have hC_le : C ≤ 2 * (D₁ + γ * D₂) := by
    dsimp only [C]
    rw [div_le_iff₀ hden_pos]
    have hD_nonneg : 0 ≤ D₁ + γ * D₂ := add_nonneg hD₁_nonneg (mul_nonneg hγ hD₂_nonneg)
    nlinarith
  have hγ_le : γ ≤ constC1 cfg.α cfg.β₁ a * cfg.η_l ^ 2 :=
    gamma_pos_le_constC1_mul_sq hβ₁0 hβ₁1 ha hcond
  calc
    ε k ≤ 3 * m_real * (cfg.K : ℝ) ^ 2 * C := by linarith
    _ ≤ 3 * m_real * (cfg.K : ℝ) ^ 2 * (2 * (D₁ + γ * D₂)) :=
        mul_le_mul_of_nonneg_left hC_le (by positivity)
    _ ≤ 3 * m_real * (cfg.K : ℝ) ^ 2 *
          (2 * (D₁ + (constC1 cfg.α cfg.β₁ a * cfg.η_l ^ 2) * D₂)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hγ_le hD₂_nonneg]
    _ = m_real * (cfg.K : ℝ) *
          (constC2_repaired cfg.α a cfg.K * cfg.η_l ^ 2 * ga_sq +
            constC3 cfg.α cfg.β₁ a cfg.K G_ϑ * cfg.η_l ^ 2 * constSigmaSq σ_l σ_g σ_u) := by
        dsimp only [D₁, D₂]
        rw [constC2_repaired_def, constC3_def]
        ring

/-- **Existence of `(a, γ)` solving `\label{condition_equation}` (`src/appendix.tex:398-443`)**:
with `a = 1 / (2 * K - 1)` (`K ≥ 2`) and the repaired local step-size condition
`16 * α * K^2 * G_ϑ^2 * L^2 * η_l^2 ≤ 1`, the rationalized positive root
`γ = 2 * C / (B + √(B^2 + 4 * A * C))` solves `conditionEquation` with `1 / 2 ≤ den` and
`(1 + a) / den ≤ 1 + 1 / (K - 1)`. -/
theorem exists_a_gamma_of_eta_l_le (cfg : FedLADAParams)
    (hK : 2 ≤ cfg.K)
    (hβ0 : 0 ≤ cfg.β₁) (hβ1 : cfg.β₁ < 1)
    (hα0 : 0 ≤ cfg.α)
    {G_ϑ L : ℝ}
    (hη : 16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2 ≤ 1) :
    let a : ℝ := 1 / (2 * (cfg.K : ℝ) - 1)
    0 < a ∧ ∃ γ ≥ 0,
      conditionEquation cfg.β₁ G_ϑ L a cfg.α cfg.η_l γ ∧
      1 / 2 ≤ 1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 ∧
      (1 + a) / (1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2) ≤ 1 + 1 / ((cfg.K : ℝ) - 1) := by
  intro a
  have hK2 : (2 : ℝ) ≤ (cfg.K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have h2Km1_ge : (3 : ℝ) ≤ 2 * (cfg.K : ℝ) - 1 := by linarith
  have h2Km1_pos : (0 : ℝ) < 2 * (cfg.K : ℝ) - 1 := by linarith
  have hKm1_pos : (0 : ℝ) < (cfg.K : ℝ) - 1 := by linarith
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  refine ⟨ha_pos, ?_⟩
  let A : ℝ := 4 * cfg.β₁ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2
  let B : ℝ := 1 + a - cfg.β₁
  let C : ℝ := cfg.α * (1 + a) * (1 + 1 / a) * cfg.η_l ^ 2
  have h1β_pos : 0 < 1 - cfg.β₁ := sub_pos.mpr hβ1
  have hA_nonneg : 0 ≤ A := by dsimp only [A]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hC_nonneg : 0 ≤ C := by dsimp only [C]; positivity
  let disc : ℝ := B ^ 2 + 4 * A * C
  have hdisc_ge : B ^ 2 ≤ disc := by
    dsimp only [disc]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA_nonneg) hC_nonneg]
  have hdisc_nonneg : 0 ≤ disc := le_trans (sq_nonneg B) hdisc_ge
  have hsqrt_ge : B ≤ √disc := by
    have h1 := Real.sqrt_le_sqrt hdisc_ge
    rwa [Real.sqrt_sq hB_pos.le] at h1
  let S : ℝ := B + √disc
  have hS_ge : 2 * B ≤ S := by dsimp only [S]; linarith
  have hS_pos : 0 < S := by linarith
  let γ : ℝ := 2 * C / S
  have hγ_nonneg : 0 ≤ γ := by dsimp only [γ]; positivity
  have hcond : conditionEquation cfg.β₁ G_ϑ L a cfg.α cfg.η_l γ := by
    rw [conditionEquation_def]
    change A * γ ^ 2 + B * γ - C = 0
    dsimp only [γ]
    have hsq : √disc ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    have halg : 4 * A * C ^ 2 + 2 * B * C * S - C * S ^ 2 = 0 := by
      have : 4 * A * C + 2 * B * S - S ^ 2 = 0 := by
        dsimp only [S]
        nlinarith [hsq]
      calc
        4 * A * C ^ 2 + 2 * B * C * S - C * S ^ 2
          = C * (4 * A * C + 2 * B * S - S ^ 2) := by ring
        _ = 0 := by rw [this, mul_zero]
    calc
      A * (2 * C / S) ^ 2 + B * (2 * C / S) - C
        = (4 * A * C ^ 2 + 2 * B * C * S - C * S ^ 2) / S ^ 2 := by
          field_simp [hS_pos.ne']
          ring
      _ = 0 := by rw [halg, zero_div]
  have hγ_le_CB : γ ≤ C / B := by
    dsimp only [γ]
    have hdiv := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 2 * C) (by positivity : 0 < 2 * B) hS_ge
    calc
      2 * C / S ≤ 2 * C / (2 * B) := hdiv
      _ = C / B := by field_simp [hB_pos.ne']
  have h1a_val : 1 + a = 2 * (cfg.K : ℝ) / (2 * (cfg.K : ℝ) - 1) := by
    dsimp only [a]
    field_simp [h2Km1_pos.ne']
    ring
  have h1inva_val : 1 + 1 / a = 2 * (cfg.K : ℝ) := by
    dsimp only [a]
    rw [one_div_one_div]
    ring
  have hC_eq : C = 4 * cfg.α * (cfg.K : ℝ) ^ 2 * cfg.η_l ^ 2 / (2 * (cfg.K : ℝ) - 1) := by
    dsimp only [C]
    rw [h1a_val, h1inva_val]
    ring
  have hratio_le_one : (1 - cfg.β₁) / B ≤ 1 :=
    (div_le_one hB_pos).mpr (by dsimp only [B]; linarith)
  have hx_le : 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 ≤ 1 / (2 * (cfg.K : ℝ) - 1) := by
    have hcoeff_nonneg : 0 ≤ 4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 := by positivity
    calc
      4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2
        = (4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2) * γ := by ring
      _ ≤ (4 * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2) * (C / B) :=
          mul_le_mul_of_nonneg_left hγ_le_CB hcoeff_nonneg
      _ = (4 * G_ϑ ^ 2 * L ^ 2 * C) * ((1 - cfg.β₁) / B) := by ring
      _ ≤ (4 * G_ϑ ^ 2 * L ^ 2 * C) * 1 := by
          refine mul_le_mul_of_nonneg_left hratio_le_one ?_
          positivity
      _ = (16 * cfg.α * (cfg.K : ℝ) ^ 2 * G_ϑ ^ 2 * L ^ 2 * cfg.η_l ^ 2) /
            (2 * (cfg.K : ℝ) - 1) := by
          rw [mul_one, hC_eq]
          ring
      _ ≤ 1 / (2 * (cfg.K : ℝ) - 1) :=
          div_le_div_of_nonneg_right hη h2Km1_pos.le
  have hden_ge_frac :
      (2 * (cfg.K : ℝ) - 2) / (2 * (cfg.K : ℝ) - 1) ≤
        1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 := by
    have h1 : 1 - 1 / (2 * (cfg.K : ℝ) - 1) = (2 * (cfg.K : ℝ) - 2) / (2 * (cfg.K : ℝ) - 1) := by
      field_simp [h2Km1_pos.ne']
      ring
    linarith
  have hden_ge_half : (1 : ℝ) / 2 ≤ 1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 := by
    have hhalf : (1 : ℝ) / 2 ≤ (2 * (cfg.K : ℝ) - 2) / (2 * (cfg.K : ℝ) - 1) := by
      rw [div_le_div_iff₀ zero_lt_two h2Km1_pos]
      linarith
    exact hhalf.trans hden_ge_frac
  have hden_pos : 0 < 1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2 := by linarith
  have hp_le :
      (1 + a) / (1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2) ≤ 1 + 1 / ((cfg.K : ℝ) - 1) := by
    have hp_rhs : 1 + 1 / ((cfg.K : ℝ) - 1) = (cfg.K : ℝ) / ((cfg.K : ℝ) - 1) := by
      field_simp [hKm1_pos.ne']
      ring
    have hden_pos_frac : 0 < (2 * (cfg.K : ℝ) - 2) / (2 * (cfg.K : ℝ) - 1) := by
      apply div_pos <;> linarith
    have hdiv :
        (1 + a) / (1 - 4 * γ * (1 - cfg.β₁) * G_ϑ ^ 2 * L ^ 2) ≤
          (1 + a) / ((2 * (cfg.K : ℝ) - 2) / (2 * (cfg.K : ℝ) - 1)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos_frac hden_ge_frac
    have hquot :
        (1 + a) / ((2 * (cfg.K : ℝ) - 2) / (2 * (cfg.K : ℝ) - 1)) =
          (cfg.K : ℝ) / ((cfg.K : ℝ) - 1) := by
      rw [h1a_val]
      have h2Km2_ne : 2 * (cfg.K : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h2Km1_pos.ne', hKm1_pos.ne', h2Km2_ne]
    linarith
  exact ⟨γ, hγ_nonneg, hcond, hden_ge_half, hp_le⟩

end DriftRecursions

end

end Papers.arxiv_2308_00522
