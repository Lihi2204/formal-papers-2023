module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Provable Accelerated Convergence of Nesterov's Momentum for Deep ReLU Neural Networks",
   arXiv:2306.08109 (v1), https://arxiv.org/abs/2306.08109. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08109.NesterovBounds

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Accelerated Convergence of Nesterov's Momentum via Moving-Minimizer Lyapunov Analysis

One-step Lyapunov inequality (`nesterov_lyapunov_one_step`, `\label{lem:lyapunov_conv_raw}` /
`\label{lem:lyapunov_conv_ext}`), explicit universal constants (`nesterovConstC`,
`nesterovConstC₁`, `nesterovConstC₂`), Theorem 3 (`nesterov_accelerated_convergence_explicit`,
`nesterov_accelerated_convergence`), and generalized second-block
update map variants (`nesterovGen_lyapunov_one_step`,
`nesterovGen_accelerated_convergence_explicit`) under standard Lean axioms.

## Formalization Notes

1. `nesterov_lyapunov_one_step` formalizes the Appendix Lemma `\label{lem:lyapunov_conv_ext}`
   (`main.tex` line 1245), which supplies the `1/γ` (`~ √κ / c`) factor omitted in the main-text
   proof sketch `\label{lem:lyapunov_conv_raw}` (line 485). Applying `\label{lem:minimum_moving}`
   (line 1360) needs a slice minimizer in `paramBall x₀ Rx`, which Theorem 3 maintains inductively
   with zero extra hypothesis.
-/

@[expose] public section

namespace Papers.arxiv_2306_08109

open Filter Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

local notation "Euc" d:max => EuclideanSpace ℝ (Fin d)

/-! ### Private algebraic and Lyapunov helpers -/

private lemma norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  linarith [norm_sub_sq_real a b, norm_add_sq_real a b, sq_nonneg ‖a + b‖]

private lemma norm_add_sq_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (a b : E) : (1 - t) * ‖a‖ ^ 2 - t⁻¹ * ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  have hcs := (neg_le_neg (abs_real_inner_le_norm a b)).trans (neg_abs_le ⟪a, b⟫_ℝ)
  have hy : 2 * (‖a‖ * ‖b‖) ≤ t * ‖a‖ ^ 2 + t⁻¹ * ‖b‖ ^ 2 :=
    (mul_le_mul_iff_right₀ ht).mp <| by
      have h := sq_nonneg (t * ‖a‖ - ‖b‖); field_simp [ht.ne']; nlinarith
  linarith [norm_add_sq_real a b, hcs, hy, sq_nonneg ‖b‖]

private lemma quad_nonpos_of_disc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C : ℝ} (hA : 0 < A) (hD : B ^ 2 ≤ A * C) (x y : E) :
    -A * ‖x‖ ^ 2 + 2 * B * ⟪x, y⟫_ℝ - C * ‖y‖ ^ 2 ≤ 0 := by
  have hcs : B * ⟪x, y⟫_ℝ ≤ |B| * (‖x‖ * ‖y‖) :=
    (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (abs_nonneg B)
  have hmul : A * (-A * ‖x‖ ^ 2 + 2 * B * ⟪x, y⟫_ℝ - C * ‖y‖ ^ 2) ≤ 0 := by
    have hsq := sq_nonneg (A * ‖x‖ - |B| * ‖y‖)
    have habs : |B| ^ 2 = B ^ 2 := sq_abs B
    nlinarith [mul_le_mul_of_nonneg_left hcs hA.le, mul_le_mul_of_nonneg_right hD (sq_nonneg ‖y‖)]
  exact nonpos_of_mul_nonpos_right hmul hA

private lemma nesterovGenZ_succ_eq {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) {η β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    (hbl : 1 - β * lam ≠ 0) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovGenZ f g₂ η β lam x₀ u₀ (k + 1) =
      (β / (1 - β * lam)) • nesterovGenZ f g₂ η β lam x₀ u₀ k +
        ((1 - β * lam - β) / (1 - β * lam)) • nesterovGenY f g₂ η β x₀ u₀ k -
        (η * (1 + lam) / lam) •
          grad₁ f (nesterovGenY f g₂ η β x₀ u₀ k) (nesterovGenV f g₂ η β x₀ u₀ k) := by
  rw [nesterovGenZ_def, nesterovGenZ_def, nesterovGenY_succ, nesterovGenX_succ]
  apply ext_inner_right ℝ; intro w
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left]; field_simp; ring

private lemma nesterov_E1_nonpos {d₁ : ℕ} {μ η c κ : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hκ : 1 ≤ κ)
    (hc_pos : 0 < c) (hc_le : Real.sqrt c ≤ 1 / 400) (hη_eq : η * μ = c / κ) (dz dy : Euc d₁) :
    let γ := nesterovGamma κ c; let lam := nesterovLambda κ c
    let Q₁ := nesterovQ₁ η κ c; let β := nesterovBeta κ c
    Q₁ * (β ^ 2 * (1 + γ) / (1 - β * lam) ^ 2 - (2 + γ) / (2 + 2 * γ)) * ‖dz‖ ^ 2 +
      2 * Q₁ * (1 + γ) * β * (1 - β * lam - β) / (1 - β * lam) ^ 2 * ⟪dz, dy⟫_ℝ +
      (Q₁ * (1 + γ) * ((1 - β * lam - β) / (1 - β * lam)) ^ 2 -
        μ * lam / (2 * (1 + γ))) * ‖dy‖ ^ 2 ≤ 0 := by
  intro γ lam Q₁ β
  have hsc_pos := Real.sqrt_pos.mpr hc_pos
  have hsc_sq := Real.sq_sqrt hc_pos.le
  have hc_lt1 : c ≤ 1 := by nlinarith only [hsc_pos, hsc_sq, hc_le]
  have hc_70 : 70 * c ≤ Real.sqrt c := by nlinarith only [hsc_pos, hsc_sq, hc_le]
  obtain ⟨hγ_pos, _, hγ_le, _, _, hlam_lo, hlam_hi, _, _, _⟩ :=
    gamma_lambda_Q₁_bounds_of_κ hμ hκ hc_pos hc_lt1 hη_eq
  obtain ⟨hβ_ge, hβ_lt, _, _, _, h1mb_le', _, _⟩ :=
    nesterovBeta_bounds hκ hc_pos (hc_le.trans (by norm_num))
  have h1mb_ge := one_sub_nesterovBeta_ge_8_5 hκ hc_pos hc_le
  have h1mb_le : 1 - β ≤ 2 * (Real.sqrt c / Real.sqrt κ) := h1mb_le'.trans_eq (by ring)
  have hsk_ge := Real.one_le_sqrt.mpr hκ
  have hsk_pos : 0 < Real.sqrt κ := by linarith
  have hlam_pos : 0 < lam := by linarith only [hγ_pos, hlam_lo]
  have hr0_pos : 0 < Real.sqrt c / Real.sqrt κ := div_pos hsc_pos hsk_pos
  have hr0_le : Real.sqrt c / Real.sqrt κ ≤ 1 / 400 := (div_le_self hsc_pos.le hsk_ge).trans hc_le
  have hbl_tiny : β * lam ≤ 1 / 10 * (Real.sqrt c / Real.sqrt κ) :=
    ((mul_le_of_le_one_left hlam_pos.le hβ_lt.le).trans (hlam_hi.trans <|
      ((mul_le_mul_of_nonneg_left hγ_le (by norm_num)).trans_eq (by ring)).trans <|
        div_le_div_of_nonneg_right (by linarith only [hc_70] : 7 * c ≤ Real.sqrt c / 10)
          hsk_pos.le)).trans_eq (by ring)
  have h1bl_pos : 0 < 1 - β * lam := by linarith only [hbl_tiny, hr0_le]
  have hbl_nn : 0 ≤ β * lam := mul_nonneg (by linarith only [hβ_ge]) hlam_pos.le
  set b := β / (1 - β * lam)
  set denom := (2 + γ) / (2 * (1 + γ) ^ 2) - b ^ 2
  have hb_ge : β ≤ b := (le_div_iff₀ h1bl_pos).mpr
    (mul_le_of_le_one_right (by linarith only [hβ_ge]) (by linarith only [hbl_nn]))
  have hb_lt : b < 1 := (div_lt_one h1bl_pos).mpr (by linarith only [h1mb_ge, hbl_tiny, hr0_pos])
  have h1mb_lo : 3 / 2 * (Real.sqrt c / Real.sqrt κ) ≤ 1 - b := by
    dsimp only [b]; rw [one_sub_div h1bl_pos.ne', le_div_iff₀ h1bl_pos]
    have h1bl_le : 1 - β * lam ≤ 1 := by linarith only [hbl_nn]
    have hm := mul_le_of_le_one_right
      (by positivity : 0 ≤ 3 / 2 * (Real.sqrt c / Real.sqrt κ)) h1bl_le
    linarith only [h1mb_ge, hbl_tiny, hm]
  have h1mb_hi : 1 - b ≤ 2 * (Real.sqrt c / Real.sqrt κ) := by
    dsimp only [b]; rw [one_sub_div h1bl_pos.ne', div_le_iff₀ h1bl_pos]
    linarith only [h1mb_le, mul_nonneg (by linarith only [hr0_le] :
      0 ≤ 1 - 2 * (Real.sqrt c / Real.sqrt κ)) hbl_nn]
  have hgam_tiny : 1 - (2 + γ) / (2 * (1 + γ) ^ 2) ≤ 1 / 4 * (Real.sqrt c / Real.sqrt κ) := by
    have h1 : 1 - (2 + γ) / (2 * (1 + γ) ^ 2) ≤ 2 * γ := by
      rw [one_sub_div (by positivity), div_le_iff₀ (by positivity)]
      linarith only [hγ_pos, sq_nonneg γ, pow_nonneg hγ_pos.le 3, show 2 * γ * (2 * (1 + γ) ^ 2) -
        (2 * (1 + γ) ^ 2 - (2 + γ)) = γ + 6 * γ ^ 2 + 4 * γ ^ 3 by ring]
    have h2 : 2 * γ ≤ 1 / 4 * (Real.sqrt c / Real.sqrt κ) :=
      (mul_le_mul_of_nonneg_left hγ_le zero_le_two).trans ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith only [hc_70, hc_pos] : c ≤ Real.sqrt c / 8)
          hsk_pos.le) zero_le_two).trans_eq (by ring))
    linarith only [h1, h2]
  have hden_ge : 2 * (Real.sqrt c / Real.sqrt κ) ≤ denom := by
    have hm := mul_le_mul (by linarith only [hβ_ge, hb_ge] : (3 : ℝ) / 2 ≤ 1 + b) h1mb_lo
      (by positivity) (by linarith only [hβ_ge, hb_ge])
    dsimp only [denom]; linarith only [hm, hgam_tiny, show (1 + b) * (1 - b) = 1 - b ^ 2 by ring]
  have hden_pos : 0 < denom := lt_of_lt_of_le (by positivity) hden_ge
  have hcoef_bd : (1 - b) ^ 2 / denom ≤ 2 * (Real.sqrt c / Real.sqrt κ) :=
    (div_le_iff₀ hden_pos).mpr <|
      ((sq_le_sq₀ (sub_nonneg.mpr hb_lt.le) (by positivity)).mpr h1mb_hi).trans <|
        (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hden_ge (by positivity))
  have hQ₁_pos : 0 < Q₁ := by dsimp only [Q₁]; rw [nesterovQ₁_def]; positivity
  have hμlam_ge : 2 * (Real.sqrt c / Real.sqrt κ) ≤ μ * lam / (2 * Q₁ * (1 + γ) ^ 2) := by
    have hid : μ * lam / (2 * Q₁ * (1 + γ) ^ 2) = η * μ * (1 + γ) ^ 3 / lam := by
      rw [show Q₁ = lam ^ 2 / (2 * η * (1 + γ) ^ 5) from nesterovQ₁_def η κ c]; field_simp
    have h1 : c / (7 * κ * γ) ≤ η * μ * (1 + γ) ^ 3 / lam := by
      rw [hη_eq, show c / (7 * κ * γ) = (c / κ) / (7 * γ) by ring]
      exact div_le_div₀ (by positivity) (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by linarith only [hγ_pos]))) hlam_pos hlam_hi
    have h2 : 1 / (7 * Real.sqrt κ) ≤ c / (7 * κ * γ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [(mul_le_mul_of_nonneg_left hγ_le (by linarith only [hκ])).trans_eq
        (by field_simp; rw [Real.sq_sqrt (by linarith only [hκ])] : κ * (c / Real.sqrt κ) =
          c * Real.sqrt κ)]
    have h3 : 2 * (Real.sqrt c / Real.sqrt κ) ≤ 1 / (7 * Real.sqrt κ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hsk_pos (by positivity)]; nlinarith only [hc_le, hsk_pos]
    linarith only [hid, h1, h2, h3]
  have h1g : 1 + γ ≠ 0 := by linarith only [hγ_pos]
  have h2g : 2 + 2 * γ ≠ 0 := by linarith only [hγ_pos]
  set A := Q₁ * (1 + γ) * denom
  set B := Q₁ * (1 + γ) * b * (1 - b)
  set C := μ * lam / (2 * (1 + γ)) - Q₁ * (1 + γ) * (1 - b) ^ 2
  have hA_pos : 0 < A := by positivity
  have hdisc : B ^ 2 ≤ A * C := by
    have hb2d : b ^ 2 + denom ≤ 1 := by
      rw [show b ^ 2 + denom = (2 + γ) / (2 * (1 + γ) ^ 2) by dsimp only [denom]; ring,
        div_le_one (by positivity)]
      linarith only [hγ_pos, sq_nonneg γ,
        show 2 * (1 + γ) ^ 2 - (2 + γ) = 3 * γ + 2 * γ ^ 2 by ring]
    have hle : Q₁ * (1 + γ) * ((1 - b) ^ 2 / denom * (b ^ 2 + denom)) ≤ μ * lam / (2 * (1 + γ)) :=
      (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity) hb2d).trans
        (hcoef_bd.trans hμlam_ge)) (by positivity)).trans_eq (by field_simp [hQ₁_pos.ne', h1g])
    have hD : A * C - B ^ 2 = A * (μ * lam / (2 * (1 + γ)) -
        Q₁ * (1 + γ) * ((1 - b) ^ 2 / denom * (b ^ 2 + denom))) := by
      dsimp only [A, B, C]; field_simp [hden_pos.ne']; ring
    nlinarith only [hA_pos, hle, hD]
  have hrew : Q₁ * (β ^ 2 * (1 + γ) / (1 - β * lam) ^ 2 - (2 + γ) / (2 + 2 * γ)) * ‖dz‖ ^ 2 +
      2 * Q₁ * (1 + γ) * β * (1 - β * lam - β) / (1 - β * lam) ^ 2 * ⟪dz, dy⟫_ℝ +
      (Q₁ * (1 + γ) * ((1 - β * lam - β) / (1 - β * lam)) ^ 2 - μ * lam / (2 * (1 + γ))) *
        ‖dy‖ ^ 2 = -A * ‖dz‖ ^ 2 + 2 * B * ⟪dz, dy⟫_ℝ - C * ‖dy‖ ^ 2 := by
    dsimp only [A, B, C, denom, b]; field_simp [h1bl_pos.ne', h1g, h2g]; ring
  exact hrew.trans_le (quad_nonpos_of_disc hA_pos hdisc dz dy)

/-! ### One-step Lyapunov contraction (Lemmas 6 and 10) -/

/-- Generalized one-step Lyapunov contraction for any second-block update map
`g₂ : Euc d₁ → Euc d₂ → Euc d₂` satisfying
`‖g₂ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar)` on `paramBall x₀ Rx × paramBall u₀ Ru`. -/
theorem nesterovGen_lyapunov_one_step {d₁ d₂ dHat : ℕ} (hd₁ : 0 < d₁) {f : Euc d₁ × Euc d₂ → ℝ}
    {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat}
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) {x₀ : Euc d₁} {Rx : ℝ≥0∞}
    {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ L₂ G₁ G₂ fStar c : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hGradLip : IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar)
    (hg₂ : ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru,
      ‖g₂ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar))
    (hc_pos : 0 < c) (hc_le : Real.sqrt c ≤ 1 / 400) {k : ℕ} :
    let κ := conditionNumber L₁ μ; let η := c / L₁; let β := nesterovBeta κ c
    let γ := nesterovGamma κ c; let Q₁ := nesterovQ₁ η κ c
    G₁ ^ 4 ≤ μ * γ / (2 * η * L₂ ^ 2) →
    4 * η * Q₁ * G₁ ^ 2 * G₂ ^ 2 * L₂ * (1 + γ) / (γ * μ ^ 3) ≤ 1 / 8 →
    nesterovGenX f g₂ η β x₀ u₀ (k + 1) ∈ paramBall x₀ Rx →
    nesterovGenX f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx →
    nesterovGenY f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx →
    nesterovGenPrevY f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx →
    nesterovGenU f g₂ η β x₀ u₀ (k + 1) ∈ paramBall u₀ Ru →
    nesterovGenU f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru →
    nesterovGenV f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru →
    nesterovGenPrevV f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru →
    (partialMinimizer f (nesterovGenV f g₂ η β x₀ u₀ k) ∈ paramBall x₀ Rx ∨
      partialMinimizer f (nesterovGenPrevV f g₂ η β x₀ u₀ k) ∈ paramBall x₀ Rx) →
    (1 + γ) * lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ (k + 1) ≤
      lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ k +
        (G₁ ^ 2 * L₂ / (2 * γ) + 4 * Q₁ * G₂ ^ 2 / (γ * μ ^ 2) * (1 + γ)) *
          β ^ 2 * ‖nesterovGenU f g₂ η β x₀ u₀ k - nesterovGenPrevU f g₂ η β x₀ u₀ k‖ ^ 2 := by
  intro κ η β γ Q₁ hG₁_gap hG₁₂_gap hx_succ hx_k hy_k hy_prev hu_succ hu_k hv_k hv_prev hmin_mem
  obtain ⟨_, hL₁, hκ⟩ := hStrong.mu_le_and_one_le_conditionNumber hd₁ hSmooth
  have hsk_ge := Real.one_le_sqrt.mpr hκ
  have hμ := (isPartialStronglyConvex_iff.mp hStrong).1
  have hL₂_pos := hLoss.L₂_pos_of_partialStronglyConvex hd₁ hStrong
  have hG₂_nn := (isFirstGradSecondLipschitz_iff.mp hGradLip).1
  have hsc_pos := Real.sqrt_pos.mpr hc_pos
  have hsc_sq := Real.sq_sqrt hc_pos.le
  have hc_lt1 : c ≤ 1 := by nlinarith only [hsc_pos, hsc_sq, hc_le]
  have hη_eq : η * μ = c / κ := eta_mul_mu_eq hμ hL₁
  set lam := nesterovLambda κ c
  obtain ⟨hγ_pos, _, hγ_le, _, _, hlam_lo, hlam_hi, hQ₁_nn, _, _⟩ :=
    gamma_lambda_Q₁_bounds_of_κ hμ hκ hc_pos hc_lt1 hη_eq
  change 0 < γ at hγ_pos; change γ ≤ c / Real.sqrt κ at hγ_le
  change 3 * γ ≤ lam at hlam_lo; change lam ≤ 7 * γ at hlam_hi; change 0 ≤ Q₁ at hQ₁_nn
  obtain ⟨hβ_ge, hβ_lt, _, _, _, _, _, _⟩ :=
    nesterovBeta_bounds hκ hc_pos (hc_le.trans (by norm_num))
  have hη_pos : 0 < η := div_pos hc_pos hL₁
  have hlam_pos : 0 < lam := by linarith only [hγ_pos, hlam_lo]
  have hβ_pos : 0 < β := by linarith only [hβ_ge]
  have h1g_pos : 0 < 1 + γ := by linarith only [hγ_pos]
  have hbl_lt1 : β * lam < 1 := by
    have hl : lam ≤ 7 * c :=
      hlam_hi.trans (by linarith only [hγ_le.trans (div_le_self hc_pos.le hsk_ge)])
    exact (mul_le_of_le_one_left hlam_pos.le hβ_lt.le).trans_lt
      (by nlinarith only [hl, hsc_pos, hsc_sq, hc_le])
  have h1bl_ne : 1 - β * lam ≠ 0 := (sub_pos.mpr hbl_lt1).ne'
  set yk := nesterovGenY f g₂ η β x₀ u₀ k; set xk := nesterovGenX f g₂ η β x₀ u₀ k
  set uk := nesterovGenU f g₂ η β x₀ u₀ k; set vk := nesterovGenV f g₂ η β x₀ u₀ k
  set x1 := nesterovGenX f g₂ η β x₀ u₀ (k + 1)
  set u1 := nesterovGenU f g₂ η β x₀ u₀ (k + 1)
  set yp := nesterovGenPrevY f g₂ η β x₀ u₀ k; set vp := nesterovGenPrevV f g₂ η β x₀ u₀ k
  set up := nesterovGenPrevU f g₂ η β x₀ u₀ k; set g1 := grad₁ f yk vk; set gp := grad₁ f yp vp
  set xst := partialMinimizer f vk; set xstp := partialMinimizer f vp
  set dy := yk - xst; set dz := nesterovGenZ f g₂ η β lam x₀ u₀ k - xst
  have hfx1_u1 : f (x1, u1) - fStar ≤
      (1 + γ) * (f (x1, vk) - fStar) + η / 4 * (1 + γ) * ‖g1‖ ^ 2 := by
    have hp1 := sub_second_le_gamma hLoss hLip hγ_pos hx_succ hu_succ hv_k
    have hu1_vk : ‖u1 - vk‖ ^ 2 = η ^ 2 * ‖g₂ yk vk‖ ^ 2 := by
      rw [show u1 - vk = -(η • g₂ yk vk) by dsimp only [u1, vk, yk]; rw [nesterovGenU_succ]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
    have h2 : G₁ ^ 2 * L₂ / (2 * γ) * η ^ 2 * (G₁ ^ 2 * L₂ / μ) ≤ η / 4 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 4)).mpr <|
        ((by field_simp [hγ_pos.ne']; ring : _ =
          (G₁ ^ 4 * (2 * η * L₂ ^ 2)) * (η / (γ * μ))).trans_le
          (mul_le_mul_of_nonneg_right
            ((le_div_iff₀ (by positivity)).mp hG₁_gap) (by positivity))).trans_eq
          (by field_simp [hγ_pos.ne'])
    have hG₁_m : G₁ ^ 2 * L₂ / (2 * γ) * (1 + γ) * ‖u1 - vk‖ ^ 2 ≤
        η / 4 * (1 + γ) * ‖g1‖ ^ 2 := by
      rw [hu1_vk]
      have hgdom := norm_sq_le_grad₁_sq_of_partial hStrong hUniv hL₂_pos.le hv_k
        (hg₂ yk hy_k vk hv_k)
      calc G₁ ^ 2 * L₂ / (2 * γ) * (1 + γ) * (η ^ 2 * ‖g₂ yk vk‖ ^ 2)
          ≤ G₁ ^ 2 * L₂ / (2 * γ) * (1 + γ) * (η ^ 2 * (G₁ ^ 2 * L₂ / μ * ‖g1‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgdom (sq_nonneg η))
              (by positivity)
        _ = (G₁ ^ 2 * L₂ / (2 * γ) * η ^ 2 * (G₁ ^ 2 * L₂ / μ)) * ((1 + γ) * ‖g1‖ ^ 2) := by
            ring
        _ ≤ (η / 4) * ((1 + γ) * ‖g1‖ ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = η / 4 * (1 + γ) * ‖g1‖ ^ 2 := by ring
    linarith only [hp1, hG₁_m]
  have hfx1_vk : f (x1, vk) - fStar ≤ f (yk, vk) - fStar - η * (1 - c / 2) * ‖g1‖ ^ 2 := by
    have hsm := (isPartialSmooth_iff.mp hSmooth).2 vk hv_k yk x1
    rw [show grad₁ f yk vk = g1 from rfl, show x1 - yk = -(η • g1) by
        dsimp only [x1, yk, vk, g1]; rw [nesterovGenX_succ]; abel,
      inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le,
      mul_pow, real_inner_self_eq_norm_sq] at hsm
    linarith only [hsm, show L₁ / 2 * (η ^ 2 * ‖g1‖ ^ 2) = c / 2 * η * ‖g1‖ ^ 2 by
      dsimp only [η]; field_simp]
  have hfxk_uk : 1 / (1 + γ) * (f (xk, vk) - fStar) - G₁ ^ 2 * L₂ / (2 * γ) * ‖uk - vk‖ ^ 2 ≤
      f (xk, uk) - fStar := by
    have hp2 := sub_second_le_gamma hLoss hLip hγ_pos hx_k hv_k hu_k
    rw [norm_sub_rev] at hp2
    have hstep : f (xk, vk) - fStar ≤
        (1 + γ) * (f (xk, uk) - fStar + G₁ ^ 2 * L₂ / (2 * γ) * ‖uk - vk‖ ^ 2) := by
      have hid : (1 + γ) * (f (xk, uk) - fStar + G₁ ^ 2 * L₂ / (2 * γ) * ‖uk - vk‖ ^ 2) =
          (1 + γ) * (f (xk, uk) - fStar) + G₁ ^ 2 * L₂ / (2 * γ) * (1 + γ) * ‖uk - vk‖ ^ 2 := by
        ring
      linarith only [hp2, hid]
    have hdiv := mul_le_mul_of_nonneg_left hstep (inv_pos.mpr h1g_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ h1g_pos.ne', one_mul, ← one_div] at hdiv
    linarith only [hdiv]
  have hΔ₁ : (1 + γ) * (f (x1, u1) - fStar) - (f (xk, uk) - fStar) ≤
      lam / ((1 + γ) * (1 - β * lam)) * ⟪g1, β • dz + (1 - β * lam - β) • dy⟫_ℝ -
        μ * lam / (2 * (1 + γ)) * ‖dy‖ ^ 2 - η * (1 + γ) ^ 2 * (3 / 4 - c / 2) * ‖g1‖ ^ 2 +
        G₁ ^ 2 * L₂ / (2 * γ) * ‖uk - vk‖ ^ 2 := by
    have hsc_x : f (yk, vk) - f (xk, vk) ≤ ⟪g1, yk - xk⟫_ℝ := by
      have h := (isPartialStronglyConvex_iff.mp hStrong).2 vk hv_k yk xk
      rw [show grad₁ f yk vk = g1 from rfl, show xk - yk = -(yk - xk) by abel,
        inner_neg_right, norm_neg] at h
      linarith only [h, show 0 ≤ μ / 2 * ‖yk - xk‖ ^ 2 by positivity]
    have hsc_st : f (yk, vk) - fStar ≤ ⟪g1, dy⟫_ℝ - μ / 2 * ‖dy‖ ^ 2 := by
      have h := (isPartialStronglyConvex_iff.mp hStrong).2 vk hv_k yk xst
      rw [show grad₁ f yk vk = g1 from rfl, show xst - yk = -dy by dsimp only [dy]; abel,
        inner_neg_right, norm_neg, hUniv.apply_partialMinimizer_eq hStrong hv_k] at h
      linarith only [h]
    have hvec_id : (1 / (1 + γ)) • (yk - xk) + (lam / (1 + γ)) • dy =
        (lam / ((1 + γ) * (1 - β * lam))) • (β • dz + (1 - β * lam - β) • dy) := by
      have hzk_eq : yk - xk = ((β * lam) / (1 - β * lam)) • (dz - dy) := by
        rw [show dz - dy = nesterovGenZ f g₂ η β lam x₀ u₀ k - yk by dsimp only [dz, dy]; abel]
        dsimp only [yk, xk]; rw [nesterovGenZ_def]; apply ext_inner_right ℝ; intro w
        simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
        field_simp [h1bl_ne, hβ_pos.ne', hlam_pos.ne']; ring
      rw [hzk_eq]; apply ext_inner_right ℝ; intro w
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
      field_simp [h1g_pos.ne', h1bl_ne]; ring
    have hin_eq : 1 / (1 + γ) * ⟪g1, yk - xk⟫_ℝ + lam / (1 + γ) * ⟪g1, dy⟫_ℝ =
        lam / ((1 + γ) * (1 - β * lam)) * ⟪g1, β • dz + (1 - β * lam - β) • dy⟫_ℝ := by
      simpa only [inner_add_right, real_inner_smul_right] using congrArg (⟪g1, ·⟫_ℝ) hvec_id
    have hid_f : ((1 + γ) ^ 2 - 1 / (1 + γ)) * (f (yk, vk) - fStar) =
        lam / (1 + γ) * (f (yk, vk) - fStar) := by
      congr 1; dsimp only [lam]; rw [nesterovLambda_def]; field_simp [h1g_pos.ne']; ring
    have h12 : lam / (1 + γ) * (f (yk, vk) - fStar) ≤
        lam / (1 + γ) * ⟪g1, dy⟫_ℝ - μ * lam / (2 * (1 + γ)) * ‖dy‖ ^ 2 := by
      calc lam / (1 + γ) * (f (yk, vk) - fStar)
          ≤ lam / (1 + γ) * (⟪g1, dy⟫_ℝ - μ / 2 * ‖dy‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsc_st (by positivity)
        _ = lam / (1 + γ) * ⟪g1, dy⟫_ℝ - μ * lam / (2 * (1 + γ)) * ‖dy‖ ^ 2 := by
            field_simp [h1g_pos.ne']
    have h1g_id : (1 + γ) * (f (x1, vk) - fStar) =
        (1 + γ) * ((f (x1, vk) - fStar) - (f (yk, vk) - fStar)) +
          (1 + γ) * (f (yk, vk) - fStar) := by ring
    linarith only [mul_le_mul_of_nonneg_left hfx1_vk (sq_nonneg (1 + γ)),
      mul_le_mul_of_nonneg_left hfx1_u1 h1g_pos.le, hfxk_uk, hid_f, hin_eq, h12, h1g_id,
      mul_le_mul_of_nonneg_left hsc_x (by positivity : 0 ≤ 1 / (1 + γ))]
  have hz_prev : (2 + γ) / (2 + 2 * γ) * ‖dz‖ ^ 2 - 2 / γ * (1 + γ) * ‖xst - xstp‖ ^ 2 ≤
      ‖nesterovGenZ f g₂ η β lam x₀ u₀ k - xstp‖ ^ 2 := by
    rw [show nesterovGenZ f g₂ η β lam x₀ u₀ k - xstp = dz + (xst - xstp) by
      dsimp only [dz]; abel]
    exact (norm_add_sq_young (by positivity : 0 < γ / (2 * (1 + γ))) dz (xst - xstp)).trans_eq'
      (by field_simp [h1g_pos.ne', hγ_pos.ne']; ring)
  have hz_succ : ‖nesterovGenZ f g₂ η β lam x₀ u₀ (k + 1) - xst‖ ^ 2 =
      (β / (1 - β * lam)) ^ 2 * ‖dz‖ ^ 2 + ((1 - β * lam - β) / (1 - β * lam)) ^ 2 * ‖dy‖ ^ 2 -
        2 * η * (1 + lam) / (lam * (1 - β * lam)) * ⟪g1, β • dz + (1 - β * lam - β) • dy⟫_ℝ +
        2 * β * (1 - β * lam - β) / (1 - β * lam) ^ 2 * ⟪dz, dy⟫_ℝ +
        (η * (1 + lam) / lam) ^ 2 * ‖g1‖ ^ 2 := by
    have hrew : nesterovGenZ f g₂ η β lam x₀ u₀ (k + 1) - xst =
        ((β / (1 - β * lam)) • dz + ((1 - β * lam - β) / (1 - β * lam)) • dy) -
          (η * (1 + lam) / lam) • g1 := by
      rw [nesterovGenZ_succ_eq f g₂ hβ_pos.ne' hlam_pos.ne' h1bl_ne]
      dsimp only [dz, dy, g1, yk, vk]
      apply ext_inner_right ℝ; intro w
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]; field_simp [h1bl_ne]; ring
    rw [hrew, norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow,
      sq_abs, sq_abs, sq_abs]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm _ g1]
    field_simp [h1bl_ne, hlam_pos.ne']; ring
  have h1l : 1 + lam = (1 + γ) ^ 3 := by dsimp only [lam]; rw [nesterovLambda_def]; ring
  have hQ₁d : Q₁ = lam ^ 2 / (2 * η * (1 + γ) ^ 5) := nesterovQ₁_def η κ c
  have hQ₁_lam : 2 * Q₁ * (1 + γ) * η * (1 + lam) / (lam * (1 - β * lam)) =
      lam / ((1 + γ) * (1 - β * lam)) := by rw [hQ₁d, h1l]; field_simp
  have hQ₁_g : Q₁ * (1 + γ) * (η * (1 + lam) / lam) ^ 2 = η / 2 * (1 + γ) ^ 2 := by
    rw [hQ₁d, h1l]; field_simp
  have hΔ₂ : Q₁ * ((1 + γ) * ‖nesterovGenZ f g₂ η β lam x₀ u₀ (k + 1) - xst‖ ^ 2 -
        ‖nesterovGenZ f g₂ η β lam x₀ u₀ k - xstp‖ ^ 2) ≤
      (Q₁ * (β ^ 2 * (1 + γ) / (1 - β * lam) ^ 2 - (2 + γ) / (2 + 2 * γ)) * ‖dz‖ ^ 2 +
        2 * Q₁ * (1 + γ) * β * (1 - β * lam - β) / (1 - β * lam) ^ 2 * ⟪dz, dy⟫_ℝ +
        Q₁ * (1 + γ) * ((1 - β * lam - β) / (1 - β * lam)) ^ 2 * ‖dy‖ ^ 2) -
        lam / ((1 + γ) * (1 - β * lam)) * ⟪g1, β • dz + (1 - β * lam - β) • dy⟫_ℝ +
        η / 2 * (1 + γ) ^ 2 * ‖g1‖ ^ 2 + 2 * Q₁ / γ * (1 + γ) * ‖xst - xstp‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hz_prev ((1 + γ) * ‖nesterovGenZ f g₂ η β lam x₀ u₀ (k + 1) - xst‖ ^ 2))
      hQ₁_nn).trans_eq ?_
    rw [hz_succ, ← hQ₁_lam, ← hQ₁_g]; field_simp [h1bl_ne, h1g_pos.ne', hγ_pos.ne']; ring
  have hΔ₁₂ : ((1 + γ) * (f (x1, u1) - fStar) - (f (xk, uk) - fStar)) +
      Q₁ * ((1 + γ) * ‖nesterovGenZ f g₂ η β lam x₀ u₀ (k + 1) - xst‖ ^ 2 -
        ‖nesterovGenZ f g₂ η β lam x₀ u₀ k - xstp‖ ^ 2) ≤
      G₁ ^ 2 * L₂ / (2 * γ) * ‖uk - vk‖ ^ 2 + 2 * Q₁ / γ * (1 + γ) * ‖xst - xstp‖ ^ 2 -
        (η * (1 + γ) ^ 2 * (3 / 4 - c / 2) - η / 2 * (1 + γ) ^ 2) * ‖g1‖ ^ 2 :=
    by linarith only [hΔ₁, hΔ₂, nesterov_E1_nonpos hμ hη_pos hκ hc_pos hc_le hη_eq dz dy]
  have hmin_bound : 2 * Q₁ / γ * (1 + γ) * ‖xst - xstp‖ ^ 2 ≤
      4 * Q₁ * G₂ ^ 2 / (γ * μ ^ 2) * (1 + γ) * β ^ 2 * ‖uk - up‖ ^ 2 + η / 8 * ‖gp‖ ^ 2 := by
    have hmin_sq : ‖xst - xstp‖ ^ 2 ≤ G₂ ^ 2 / μ ^ 2 * ‖vk - vp‖ ^ 2 :=
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (norm_partialMinimizer_sub_le_of_mem hStrong hGradLip hv_k hv_prev hmin_mem)).trans_eq
        (by ring)
    have hvk_vp : ‖vk - vp‖ ^ 2 ≤ 2 * η ^ 2 * (G₁ ^ 2 * L₂ / μ * ‖gp‖ ^ 2) +
        2 * β ^ 2 * ‖uk - up‖ ^ 2 := by
      set w := if k = 0 then (0 : Euc d₂) else g₂ yp vp
      have h1 : ‖vk - vp‖ ^ 2 ≤ 2 * (β ^ 2 * ‖uk - up‖ ^ 2) + 2 * (η ^ 2 * ‖w‖ ^ 2) := by
        rw [show vk - vp = β • (uk - up) - η • w from nesterovGenV_sub_prevV f g₂ η β x₀ u₀ k]
        exact (norm_sub_sq_le_two _ _).trans_eq <| by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ_pos.le, Real.norm_of_nonneg hη_pos.le,
            mul_pow, mul_pow]
      have hw : ‖w‖ ^ 2 ≤ G₁ ^ 2 * L₂ / μ * ‖gp‖ ^ 2 := by
        dsimp only [w]; split_ifs with hk0
        · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
        · exact norm_sq_le_grad₁_sq_of_partial hStrong hUniv hL₂_pos.le hv_prev
            (hg₂ yp hy_prev vp hv_prev)
      linarith only [h1, mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * η ^ 2)]
    have hgp_c : 2 * Q₁ / γ * (1 + γ) * (G₂ ^ 2 / μ ^ 2) *
        (2 * η ^ 2 * (G₁ ^ 2 * L₂ / μ * ‖gp‖ ^ 2)) ≤ η / 8 * ‖gp‖ ^ 2 := by
      rw [show 2 * Q₁ / γ * (1 + γ) * (G₂ ^ 2 / μ ^ 2) *
          (2 * η ^ 2 * (G₁ ^ 2 * L₂ / μ * ‖gp‖ ^ 2)) =
        (4 * η * Q₁ * G₁ ^ 2 * G₂ ^ 2 * L₂ * (1 + γ) / (γ * μ ^ 3)) * η * ‖gp‖ ^ 2 by
        field_simp; ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG₁₂_gap hη_pos.le)
        (sq_nonneg ‖gp‖)).trans_eq (by ring)
    have hm := mul_le_mul_of_nonneg_left
      (hmin_sq.trans (mul_le_mul_of_nonneg_left hvk_vp (by positivity)))
      (by positivity : 0 ≤ 2 * Q₁ / γ * (1 + γ))
    linarith only [hm, hgp_c, show 2 * Q₁ / γ * (1 + γ) * (G₂ ^ 2 / μ ^ 2 *
        (2 * β ^ 2 * ‖uk - up‖ ^ 2)) =
      4 * Q₁ * G₂ ^ 2 / (γ * μ ^ 2) * (1 + γ) * β ^ 2 * ‖uk - up‖ ^ 2 by
      simp only [div_eq_mul_inv, mul_inv]; ring,
      show 2 * Q₁ / γ * (1 + γ) * (G₂ ^ 2 / μ ^ 2 * (2 * η ^ 2 * (G₁ ^ 2 * L₂ / μ * ‖gp‖ ^ 2))) =
        2 * Q₁ / γ * (1 + γ) * (G₂ ^ 2 / μ ^ 2) * (2 * η ^ 2 * (G₁ ^ 2 * L₂ / μ * ‖gp‖ ^ 2)) by
        ring]
  have hphi_split : (1 + γ) * lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ (k + 1) -
      lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ k =
      ((1 + γ) * (f (x1, u1) - fStar) - (f (xk, uk) - fStar)) +
        Q₁ * ((1 + γ) * ‖nesterovGenZ f g₂ η β lam x₀ u₀ (k + 1) - xst‖ ^ 2 -
          ‖nesterovGenZ f g₂ η β lam x₀ u₀ k - xstp‖ ^ 2) +
        η / 8 * (1 + γ) * ‖g1‖ ^ 2 - η / 8 * ‖gp‖ ^ 2 := by
    rw [lyapunovGenPhi_def, lyapunovGenPhi_def]
    simp only [nesterovGenPrevV_succ, nesterovGenPrevY_succ]
    dsimp only [x1, u1, xk, uk, xst, xstp, g1, gp, yk, vk, yp, vp, lam, Q₁]; ring
  have hg1_drop : η / 8 * (1 + γ) * ‖g1‖ ^ 2 ≤
      (η * (1 + γ) ^ 2 * (3 / 4 - c / 2) - η / 2 * (1 + γ) ^ 2) * ‖g1‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hc_le_q : c ≤ 1 / 4 := by nlinarith only [hsc_pos, hsc_sq, hc_le]
    have h18 : (1 : ℝ) / 8 * (1 + γ) ≤ 1 / 8 * (1 + γ) ^ 2 := by nlinarith only [hγ_pos]
    have hc2 : 1 / 8 * (1 + γ) ^ 2 ≤ ((3 / 4 - c / 2) - 1 / 2) * (1 + γ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hc_le_q]) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (h18.trans hc2) hη_pos.le]
  have hk_step : G₁ ^ 2 * L₂ / (2 * γ) * ‖uk - vk‖ ^ 2 =
      G₁ ^ 2 * L₂ / (2 * γ) * β ^ 2 * ‖uk - up‖ ^ 2 := by
    rw [show uk - vk = -(β • (uk - up)) by
        dsimp only [uk, vk, up]; rw [← neg_sub, nesterovGenV_sub_nesterovGenU_prev],
      norm_neg, norm_smul, Real.norm_of_nonneg hβ_pos.le, mul_pow]; ring
  dsimp only [uk, up] at hmin_bound hk_step
  linarith only [hphi_split, hΔ₁₂, hk_step, hmin_bound, hg1_drop]

/-- Lemma 6 / Lemma 10 (`\label{lem:lyapunov_conv_raw}` / `\label{lem:lyapunov_conv_ext}`). -/
theorem nesterov_lyapunov_one_step {d₁ d₂ dHat : ℕ} (hd₁ : 0 < d₁) {f : Euc d₁ × Euc d₂ → ℝ}
    {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat} {x₀ : Euc d₁} {Rx : ℝ≥0∞}
    {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ L₂ G₁ G₂ fStar c : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hGradLip : IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (hRu : 0 < Ru ∨ d₂ = 0)
    (hc_pos : 0 < c) (hc_le : Real.sqrt c ≤ 1 / 400) {k : ℕ} :
    let κ := conditionNumber L₁ μ; let η := c / L₁; let β := nesterovBeta κ c
    let γ := nesterovGamma κ c; let Q₁ := nesterovQ₁ η κ c
    G₁ ^ 4 ≤ μ * γ / (2 * η * L₂ ^ 2) →
    4 * η * Q₁ * G₁ ^ 2 * G₂ ^ 2 * L₂ * (1 + γ) / (γ * μ ^ 3) ≤ 1 / 8 →
    nesterovX f η β x₀ u₀ (k + 1) ∈ paramBall x₀ Rx →
    nesterovX f η β x₀ u₀ k ∈ paramBall x₀ Rx → nesterovY f η β x₀ u₀ k ∈ paramBall x₀ Rx →
    nesterovPrevY f η β x₀ u₀ k ∈ paramBall x₀ Rx →
    nesterovU f η β x₀ u₀ (k + 1) ∈ paramBall u₀ Ru →
    nesterovU f η β x₀ u₀ k ∈ paramBall u₀ Ru → nesterovV f η β x₀ u₀ k ∈ paramBall u₀ Ru →
    nesterovPrevV f η β x₀ u₀ k ∈ paramBall u₀ Ru →
    (partialMinimizer f (nesterovV f η β x₀ u₀ k) ∈ paramBall x₀ Rx ∨
      partialMinimizer f (nesterovPrevV f η β x₀ u₀ k) ∈ paramBall x₀ Rx) →
    (1 + γ) * lyapunovPhi f η β κ c fStar x₀ u₀ (k + 1) ≤
      lyapunovPhi f η β κ c fStar x₀ u₀ k +
        (G₁ ^ 2 * L₂ / (2 * γ) + 4 * Q₁ * G₂ ^ 2 / (γ * μ ^ 2) * (1 + γ)) *
          β ^ 2 * ‖nesterovU f η β x₀ u₀ k - nesterovPrevU f η β x₀ u₀ k‖ ^ 2 := by
  simpa only [nesterovGenX_grad₂_eq, nesterovGenY_grad₂_eq, nesterovGenPrevY_grad₂_eq,
    nesterovGenU_grad₂_eq, nesterovGenV_grad₂_eq, nesterovGenPrevV_grad₂_eq,
    nesterovGenPrevU_grad₂_eq, lyapunovGenPhi_grad₂_eq] using
    nesterovGen_lyapunov_one_step hd₁ (grad₂ f) hStrong hSmooth hLoss hLip hGradLip hUniv
      (fun x hx u hu ↦ norm_grad₂_sq_le hLoss hLip hRu hx hu) hc_pos hc_le

private lemma shifted_quad_setup_conv (G₁ : ℝ) (x₀ : Euc 1) :
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + G₁ • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    (∀ x u, grad₁ f x u = x + G₁ • u) ∧ (∀ x u, grad₂ f x u = G₁ • (x + G₁ • u)) ∧
      IsPartialStronglyConvex f 0 ⊤ 1 ∧ IsPartialSmooth f 0 ⊤ 1 ∧
      IsLossSmoothMatch f g h 1 0 ∧ IsSecondLipschitz h x₀ ⊤ 0 ⊤ |G₁| ∧
      IsFirstGradSecondLipschitz f x₀ ⊤ 0 ⊤ |G₁| ∧ HasUniversalPartialMin f 0 ⊤ 0 := by
  intro g h f
  have hsm := TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc 1)
  have hgrad_g : gradient g = id := funext fun s ↦ HasGradientAt.gradient <|
    hasGradientAt_iff_hasFDerivAt.mpr <| (hsm.hasFDerivAt s).congr_fderiv
      (by ext v; rfl : innerSL ℝ s = InnerProductSpace.toDual ℝ (Euc 1) s)
  have hg₁ : ∀ x u, grad₁ f x u = x + G₁ • u := fun x u ↦ by
    have haff : HasFDerivAt (fun x' : Euc 1 ↦ x' + G₁ • u)
        (ContinuousLinearMap.id ℝ (Euc 1)) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).add_const (G₁ • u)
    have hcomp := (hsm.hasFDerivAt (x + G₁ • u)).comp x haff
    exact grad₁_eq_of_hasFDerivAt (hcomp.congr_fderiv (by ext v; simp))
  have hg₂ : ∀ x u, grad₂ f x u = G₁ • (x + G₁ • u) := fun x u ↦ by
    have haff : HasFDerivAt (fun u' : Euc 1 ↦ x + G₁ • u')
        (G₁ • ContinuousLinearMap.id ℝ (Euc 1)) u :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul G₁).const_add x
    have hcomp := (hsm.hasFDerivAt (x + G₁ • u)).comp u haff
    exact grad₂_eq_of_hasFDerivAt (hcomp.congr_fderiv (by ext v; simp))
  have hquad : ∀ x y u, f (y, u) = f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + 1 / 2 * ‖y - x‖ ^ 2 :=
    fun x y u ↦ by
      rw [hg₁ x u]; dsimp only [f, g, h]
      rw [show y + G₁ • u = (x + G₁ • u) + (y - x) by abel, norm_add_sq_real]; ring
  have hsub_lip : ∀ x u v : Euc 1, ‖(x + G₁ • u) - (x + G₁ • v)‖ ≤ |G₁| * ‖u - v‖ := fun x u v ↦ by
    rw [show (x + G₁ • u) - (x + G₁ • v) = G₁ • (u - v) by rw [smul_sub]; abel,
      norm_smul, Real.norm_eq_abs]
  refine ⟨hg₁, hg₂, isPartialStronglyConvex_iff.mpr ⟨zero_lt_one, fun u _ x y ↦ (hquad x y u).ge⟩,
    isPartialSmooth_iff.mpr ⟨zero_le_one, fun u _ x y ↦ (hquad x y u).le⟩,
    isLossSmoothMatch_iff.mpr ⟨fun _ _ ↦ rfl, hgrad_g ▸ hsm,
      ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ by dsimp [g]; positivity, fun b hb ↦ by simpa [g] using hb ⟨0, rfl⟩⟩,
      ⟨fun _ ⟨p, hp⟩ ↦ hp ▸ by dsimp [f, g]; positivity,
        fun b hb ↦ by simpa [f, g, h] using hb ⟨(0, 0), rfl⟩⟩⟩,
    isSecondLipschitz_iff.mpr ⟨abs_nonneg G₁, fun x _ u _ v _ ↦ hsub_lip x u v⟩,
    isFirstGradSecondLipschitz_iff.mpr
      ⟨abs_nonneg G₁, fun x _ u _ v _ ↦ by rw [hg₁ x u, hg₁ x v]; exact hsub_lip x u v⟩,
    hasUniversalPartialMin_of_eq_fStar (fun _ _ ↦ by dsimp [f, g]; positivity)
      (fun u _ ↦ ⟨-(G₁ • u), by simp [f, g, h]⟩)⟩

/-! ### Accelerated convergence of Nesterov's momentum (Theorem 3) -/

/-- Step-size constant `c = (1 / 20)⁴ = 1 / 160000` for Nesterov's momentum. -/
noncomputable def nesterovConstC : ℝ := (1 / 20 : ℝ) ^ 4

/-- Definitional expansion of `nesterovConstC`. -/
theorem nesterovConstC_def : nesterovConstC = (1 / 20 : ℝ) ^ 4 := rfl

/-- Positivity of `nesterovConstC`. -/
theorem nesterovConstC_pos : 0 < nesterovConstC := by rw [nesterovConstC_def]; positivity

/-- First smoothness-coupling constant `C₁ = (1 / 10)⁸` in Theorem 3. -/
noncomputable def nesterovConstC₁ : ℝ := (1 / 10 : ℝ) ^ 8

/-- Definitional expansion of `nesterovConstC₁`. -/
theorem nesterovConstC₁_def : nesterovConstC₁ = (1 / 10 : ℝ) ^ 8 := rfl

/-- Positivity of `nesterovConstC₁`. -/
theorem nesterovConstC₁_pos : 0 < nesterovConstC₁ := by rw [nesterovConstC₁_def]; positivity

/-- Second smoothness-coupling constant `C₂ = (1 / 10)¹⁰` in Theorem 3. -/
noncomputable def nesterovConstC₂ : ℝ := (1 / 10 : ℝ) ^ 10

/-- Definitional expansion of `nesterovConstC₂`. -/
theorem nesterovConstC₂_def : nesterovConstC₂ = (1 / 10 : ℝ) ^ 10 := rfl

/-- Positivity of `nesterovConstC₂`. -/
theorem nesterovConstC₂_pos : 0 < nesterovConstC₂ := by rw [nesterovConstC₂_def]; positivity

private lemma nesterov_thm3_scalar_bounds {μ L₁ L₂ G₁ G₂ : ℝ} (hμ : 0 < μ) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (hκ : 1 ≤ conditionNumber L₁ μ) :
    let c := nesterovConstC; let κ := conditionNumber L₁ μ; let η := c / L₁
    let β := nesterovBeta κ c; let γ := nesterovGamma κ c; let Q₁ := nesterovQ₁ η κ c
    G₁ ^ 4 ≤ nesterovConstC₁ * μ ^ 2 / (L₂ * (L₂ + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 →
    G₁ ^ 2 * G₂ ^ 2 ≤
      nesterovConstC₂ * μ ^ 3 / (L₂ * (L₂ + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 →
    G₁ ^ 4 ≤ μ * γ / (2 * η * L₂ ^ 2) ∧
      4 * η * Q₁ * G₁ ^ 2 * G₂ ^ 2 * L₂ * (1 + γ) / (γ * μ ^ 3) ≤ 1 / 8 ∧
      (G₁ ^ 2 * L₂ / (2 * γ) + 4 * Q₁ * G₂ ^ 2 / (γ * μ ^ 2) * (1 + γ)) *
        β ^ 2 * (G₁ ^ 2 * nesterovQ₃ η μ L₂ β) ≤ c / (4 * Real.sqrt κ) := by
  intro c κ η β γ Q₁ hG₁ hG₁₂
  have hc_pos : 0 < c := nesterovConstC_pos
  have hC₁_pos : 0 < nesterovConstC₁ := nesterovConstC₁_pos
  have hC₂_pos : 0 < nesterovConstC₂ := nesterovConstC₂_pos
  have hsc_eq : Real.sqrt c = 1 / 400 := by
    dsimp only [c]; rw [nesterovConstC_def, show (1 / 20 : ℝ) ^ 4 = (1 / 400 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsc_sq := Real.sq_sqrt hc_pos.le
  have hc_lt1 : c ≤ 1 := by dsimp only [c]; rw [nesterovConstC_def]; norm_num
  have hsk_ge := Real.one_le_sqrt.mpr hκ
  have hsk_pos : 0 < Real.sqrt κ := by linarith
  have hκ_pos : 0 < κ := by linarith
  have hκ_sq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ_pos.le
  have hη_pos : 0 < η := div_pos hc_pos hL₁
  have hη_eq : η * μ = c / κ := eta_mul_mu_eq hμ hL₁
  obtain ⟨hγ_pos, hγ_ge, hγ_le, _, _, _, _, _, hQ₁_1γ, _⟩ :=
    gamma_lambda_Q₁_bounds_of_κ hμ hκ hc_pos hc_lt1 hη_eq
  change 0 < γ at hγ_pos; change c / (2 * Real.sqrt κ) ≤ γ at hγ_ge
  change γ ≤ c / Real.sqrt κ at hγ_le; change Q₁ * (1 + γ) ≤ 25 * γ ^ 2 / η at hQ₁_1γ
  obtain ⟨hβ_ge, hβ_lt, _, _, h1mb_pos, _, _, _⟩ :=
    nesterovBeta_bounds hκ hc_pos (by rw [hsc_eq]; norm_num)
  change 1 / 2 ≤ β at hβ_ge; change β < 1 at hβ_lt; change 0 < 1 - β at h1mb_pos
  have h1mb_ge := one_sub_nesterovBeta_ge_8_5 hκ hc_pos (by rw [hsc_eq])
  have hβ_pos : 0 < β := by linarith only [hβ_ge]
  have hrat_le1 : (1 - β) / (1 + β) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith only [hβ_pos])
  have hG₁_cl : G₁ ^ 4 * (L₂ * (L₂ + 1) ^ 2 * (1 + β) ^ 3) ≤
      nesterovConstC₁ * μ ^ 2 * (1 - β) ^ 3 :=
    (mul_le_mul_of_nonneg_right hG₁ (by positivity)).trans_eq
      (by field_simp [(by positivity : 1 + β ≠ 0)])
  have hG₁₂_cl : G₁ ^ 2 * G₂ ^ 2 * (L₂ * (L₂ + 1) * Real.sqrt κ * (1 + β) ^ 2) ≤
      nesterovConstC₂ * μ ^ 3 * (1 - β) ^ 2 :=
    (mul_le_mul_of_nonneg_right hG₁₂ (by positivity)).trans_eq
      (by field_simp [(by positivity : 1 + β ≠ 0)])
  have hQ₁_γ : η * (Q₁ * (1 + γ)) / γ ≤ 25 * c / Real.sqrt κ := by
    have h1 : η * (Q₁ * (1 + γ)) / γ ≤ η * (25 * γ ^ 2 / η) / γ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ₁_1γ hη_pos.le) hγ_pos.le
    have h2 : η * (25 * γ ^ 2 / η) / γ = 25 * γ := by field_simp [hη_pos.ne', hγ_pos.ne']
    exact h1.trans ((h2 ▸ mul_le_mul_of_nonneg_left hγ_le (by norm_num)).trans_eq (by ring))
  refine ⟨?_, ?_, ?_⟩
  · have hC₁_le1 : nesterovConstC₁ ≤ 1 := by rw [nesterovConstC₁_def]; norm_num
    have h4L₂ : 4 * L₂ ^ 2 ≤ L₂ * (L₂ + 1) ^ 2 := by nlinarith only [hL₂, sq_nonneg (L₂ - 1)]
    have hstep1 : G₁ ^ 4 ≤ μ ^ 2 / (4 * L₂ ^ 2) := by
      refine (hG₁.trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hrat_le1))).trans ?_
      have hnum : nesterovConstC₁ * μ ^ 2 ≤ μ ^ 2 :=
        (mul_le_mul_of_nonneg_right hC₁_le1 (sq_nonneg μ)).trans_eq (one_mul _)
      exact div_le_div₀ (sq_nonneg μ) hnum (by positivity) h4L₂
    have hstep2 : μ ^ 2 / (4 * L₂ ^ 2) ≤ μ * (c / (2 * Real.sqrt κ)) / (2 * η * L₂ ^ 2) := by
      have hratio : L₁ / (μ * Real.sqrt κ) = Real.sqrt κ := by
        rw [show L₁ / (μ * Real.sqrt κ) = (L₁ / μ) / Real.sqrt κ by ring,
          ← conditionNumber_def L₁ μ, (div_eq_iff hsk_pos.ne').mpr (by rw [← sq, hκ_sq])]
      calc μ ^ 2 / (4 * L₂ ^ 2)
          ≤ (μ ^ 2 / (4 * L₂ ^ 2)) * Real.sqrt κ := le_mul_of_one_le_right (by positivity) hsk_ge
        _ = (L₁ / (μ * Real.sqrt κ)) * (μ ^ 2 / (4 * L₂ ^ 2)) := by rw [hratio]; ring
        _ = μ * (c / (2 * Real.sqrt κ)) / (2 * η * L₂ ^ 2) := by
            dsimp only [η]; field_simp [hsk_pos.ne', hc_pos.ne', hμ.ne', hL₁.ne']; ring
    exact hstep1.trans (hstep2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_ge hμ.le) (by positivity)))
  · have hg12_le : G₁ ^ 2 * G₂ ^ 2 * L₂ / μ ^ 3 ≤ nesterovConstC₂ := by
      have hg12_1 : G₁ ^ 2 * G₂ ^ 2 ≤
          nesterovConstC₂ * μ ^ 3 / (L₂ * (L₂ + 1) * Real.sqrt κ) :=
        hG₁₂.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hrat_le1))
      have hm1 : G₁ ^ 2 * G₂ ^ 2 * L₂ ≤ nesterovConstC₂ * μ ^ 3 / ((L₂ + 1) * Real.sqrt κ) :=
        (mul_le_mul_of_nonneg_right hg12_1 hL₂.le).trans_eq <| by
          field_simp [hL₂.ne', hsk_pos.ne']
      have hden1 : 1 ≤ (L₂ + 1) * Real.sqrt κ := by nlinarith only [hL₂, hsk_ge]
      exact (div_le_iff₀ (by positivity)).mpr
        ((hm1.trans (div_le_self (by positivity) hden1)).trans_eq (by ring))
    have hq_c : 4 * (η * (Q₁ * (1 + γ)) / γ) ≤ 100 * c := by
      linarith only [hQ₁_γ, div_le_self (by positivity : 0 ≤ 25 * c) hsk_ge]
    exact (by field_simp : 4 * η * Q₁ * G₁ ^ 2 * G₂ ^ 2 * L₂ * (1 + γ) / (γ * μ ^ 3) =
      (4 * (η * (Q₁ * (1 + γ)) / γ)) * (G₁ ^ 2 * G₂ ^ 2 * L₂ / μ ^ 3)).trans_le <|
      (mul_le_mul hq_c hg12_le (by positivity) (by positivity)).trans
        (by dsimp only [c]; rw [nesterovConstC_def, nesterovConstC₂_def]; norm_num)
  · have hs1 : G₁ ^ 2 * L₂ / (2 * γ) * β ^ 2 * (G₁ ^ 2 * nesterovQ₃ η μ L₂ β) ≤
        c / (8 * Real.sqrt κ) := by
      have hfac1 : G₁ ^ 4 * L₂ ^ 2 * (L₂ + 1) * (1 + β) ^ 3 / (μ ^ 2 * (1 - β) ^ 3) ≤
          nesterovConstC₁ := by
        refine (div_le_iff₀ (by positivity)).mpr ?_
        have hL2_bd : L₂ ^ 2 * (L₂ + 1) ≤ L₂ * (L₂ + 1) ^ 2 := by nlinarith only [hL₂, sq_nonneg L₂]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL2_bd (by positivity : 0 ≤ G₁ ^ 4))
          (by positivity : 0 ≤ (1 + β) ^ 3)
        exact ((by ring : G₁ ^ 4 * L₂ ^ 2 * (L₂ + 1) * (1 + β) ^ 3 =
          G₁ ^ 4 * (L₂ ^ 2 * (L₂ + 1)) * (1 + β) ^ 3).trans_le hmul).trans
          ((by ring : G₁ ^ 4 * (L₂ * (L₂ + 1) ^ 2) * (1 + β) ^ 3 =
            G₁ ^ 4 * (L₂ * (L₂ + 1) ^ 2 * (1 + β) ^ 3)).trans_le (hG₁_cl.trans_eq (by ring)))
      have hfac2 : 3 * (η * μ) * β / γ ≤ 6 / Real.sqrt κ := by
        rw [hη_eq]
        exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hβ_lt.le (by positivity))
          (by positivity) hγ_ge).trans_eq (by field_simp [hκ_pos.ne']; rw [hκ_sq]; ring)
      exact ((by rw [nesterovQ₃_def]; field_simp [h1mb_pos.ne']; ring :
        _ = (3 * (η * μ) * β / γ) *
          (G₁ ^ 4 * L₂ ^ 2 * (L₂ + 1) * (1 + β) ^ 3 / (μ ^ 2 * (1 - β) ^ 3))).trans_le
        (mul_le_mul hfac2 hfac1 (by positivity) (by positivity))).trans <| by
        rw [div_mul_eq_mul_div, show c / (8 * Real.sqrt κ) = (c / 8) / Real.sqrt κ by ring]
        exact div_le_div_of_nonneg_right
          (by dsimp only [c]; rw [nesterovConstC_def, nesterovConstC₁_def]; norm_num) hsk_pos.le
    have hs2 : 4 * Q₁ * G₂ ^ 2 / (γ * μ ^ 2) * (1 + γ) * β ^ 2 * (G₁ ^ 2 * nesterovQ₃ η μ L₂ β) ≤
        c / (8 * Real.sqrt κ) := by
      have hsc_ne : Real.sqrt c ≠ 0 := by rw [hsc_eq]; norm_num
      have hb_part : β * (1 + β) / (1 - β) ≤ 5 * Real.sqrt κ / (4 * Real.sqrt c) :=
        (div_le_div₀ (by norm_num) (by nlinarith only [hβ_pos, hβ_lt] : β * (1 + β) ≤ 2)
          (by rw [hsc_eq]; positivity) h1mb_ge).trans_eq (by field_simp; ring)
      have hg_part : G₁ ^ 2 * G₂ ^ 2 * (L₂ * (L₂ + 1) * Real.sqrt κ * (1 + β) ^ 2) /
          (μ ^ 3 * Real.sqrt κ * (1 - β) ^ 2) ≤ nesterovConstC₂ / Real.sqrt κ :=
        (div_le_div_iff₀ (by positivity) hsk_pos).mpr
          ((mul_le_mul_of_nonneg_right hG₁₂_cl hsk_pos.le).trans_eq (by ring))
      have h750 : 750 * Real.sqrt c * nesterovConstC₂ ≤ c / 8 := by
        rw [hsc_eq, nesterovConstC₂_def]; dsimp only [c]; rw [nesterovConstC_def]; norm_num
      refine ((by rw [nesterovQ₃_def]; field_simp [h1mb_pos.ne', hsk_pos.ne']; ring :
        _ = 24 * (η * (Q₁ * (1 + γ)) / γ) * (β * (1 + β) / (1 - β)) *
          (G₁ ^ 2 * G₂ ^ 2 * (L₂ * (L₂ + 1) * Real.sqrt κ * (1 + β) ^ 2) /
            (μ ^ 3 * Real.sqrt κ * (1 - β) ^ 2))).trans_le ?_).trans
        (((div_le_div_of_nonneg_right h750 hsk_pos.le).trans_eq (by ring)))
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hQ₁_γ (by norm_num)) hb_part
        (by positivity) (by positivity)) hg_part (by positivity)
        (by rw [hsc_eq]; positivity)).trans_eq
        (by field_simp [hsc_ne, hsk_pos.ne']; rw [hsc_sq]; ring)
    linarith only [hs1, hs2,
      show (G₁ ^ 2 * L₂ / (2 * γ) + 4 * Q₁ * G₂ ^ 2 / (γ * μ ^ 2) * (1 + γ)) *
        β ^ 2 * (G₁ ^ 2 * nesterovQ₃ η μ L₂ β) = G₁ ^ 2 * L₂ / (2 * γ) * β ^ 2 *
        (G₁ ^ 2 * nesterovQ₃ η μ L₂ β) + 4 * Q₁ * G₂ ^ 2 / (γ * μ ^ 2) * (1 + γ) * β ^ 2 *
        (G₁ ^ 2 * nesterovQ₃ η μ L₂ β) by ring,
      show c / (8 * Real.sqrt κ) + c / (8 * Real.sqrt κ) = c / (4 * Real.sqrt κ) by ring]

private lemma nesterovGen_partialMinimizer_mem_ball {d₁ d₂ dHat : ℕ} (hd₁ : 0 < d₁)
    {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat}
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂)
    {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ L₂ G₁ G₂ fStar : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar)
    (hGradLip : IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) {m : ℕ} :
    let c := nesterovConstC; let κ := conditionNumber L₁ μ; let η := c / L₁
    let β := nesterovBeta κ c; let r := c / (4 * Real.sqrt κ)
    let ϕ₀ := lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀ 0
    G₁ ^ 2 * G₂ ^ 2 ≤
      nesterovConstC₂ * μ ^ 3 / (L₂ * (L₂ + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 →
    ENNReal.ofReal (36 / c * Real.sqrt κ * Real.sqrt (η * (L₂ + 1) / (1 - β)) *
      Real.sqrt (f (x₀, u₀) - fStar)) ≤ Rx →
    (∀ t ≤ m, nesterovGenV f g₂ η β x₀ u₀ t ∈ paramBall u₀ Ru) →
    (∀ t ≤ m, ‖nesterovGenU f g₂ η β x₀ u₀ t - nesterovGenPrevU f g₂ η β x₀ u₀ t‖ ^ 2 ≤
      G₁ ^ 2 * nesterovQ₃ η μ L₂ β * (1 - r) ^ t * ϕ₀) →
    partialMinimizer f (nesterovGenV f g₂ η β x₀ u₀ m) ∈ paramBall x₀ Rx := by
  intro c κ η β r ϕ₀ hG₁₂ hRx hv_all hdu_all
  set gap := f (x₀, u₀) - fStar; set u := nesterovGenU f g₂ η β x₀ u₀
  set pu := nesterovGenPrevU f g₂ η β x₀ u₀; set v := nesterovGenV f g₂ η β x₀ u₀
  obtain ⟨_, hL₁, hκ⟩ := hStrong.mu_le_and_one_le_conditionNumber hd₁ hSmooth
  have hμ := (isPartialStronglyConvex_iff.mp hStrong).1
  have hL₂ := hLoss.L₂_pos_of_partialStronglyConvex hd₁ hStrong
  have hG₂_nn := (isFirstGradSecondLipschitz_iff.mp hGradLip).1
  have hc_pos := nesterovConstC_pos
  have hc_le51 : c ≤ 1 / 51 := by dsimp only [c]; rw [nesterovConstC_def]; norm_num
  have hsc_le : Real.sqrt c ≤ 4 / 11 := Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  obtain ⟨hβ_ge, hβ_lt, _, hr_le, h1mb_pos, _, _, _⟩ := nesterovBeta_bounds hκ hc_pos hsc_le
  change 1 / 2 ≤ β at hβ_ge; change β < 1 at hβ_lt; change r ≤ 1 / 4 at hr_le
  change 0 < 1 - β at h1mb_pos
  have hβ_pos : 0 < β := by linarith only [hβ_ge]
  have hη_pos : 0 < η := div_pos hc_pos hL₁
  have hgap0 : 0 ≤ gap := sub_nonneg.mpr (hUniv.fStar_le x₀ u₀)
  have hϕ₀_le := lyapunovGenPhi_zero_le hd₁ g₂ hStrong hSmooth hUniv hc_pos hc_le51 x₀
  have hϕ₀_nn := lyapunovGenPhi_zero_nonneg hd₁ g₂ hStrong hSmooth hUniv hc_pos (by linarith) x₀
  obtain ⟨hs_lt, hgeom_c⟩ := geom_inv_sqrt_one_sub_le hκ hc_pos (by linarith)
  set s := Real.sqrt (1 - r); set Ax := Real.sqrt (η * (L₂ + 1) / (1 - β))
  change s < 1 at hs_lt; change 1 / (1 - s) ≤ 8 / c * Real.sqrt κ at hgeom_c
  set Rx_u := Real.sqrt κ * Ax * Real.sqrt gap / c; have hs_nn := Real.sqrt_nonneg (1 - r)
  have hsk_ge := Real.one_le_sqrt.mpr hκ; have hsk_pos : 0 < Real.sqrt κ := by linarith
  have h0Rx_u : 0 ≤ Rx_u := by dsimp only [Rx_u]; positivity
  have hbase : ‖partialMinimizer f u₀ - x₀‖ ≤ 9 * Rx_u := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hquad := norm_sub_partialMinimizer_sq_le hStrong (center_mem_paramBall u₀ Ru) x₀
    rw [hUniv.apply_partialMinimizer_eq hStrong (center_mem_paramBall u₀ Ru), norm_sub_rev] at hquad
    have hdist : ‖partialMinimizer f u₀ - x₀‖ ^ 2 ≤ 2 / μ * gap := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith only [hquad]
    have hsq_rhs : (9 * Rx_u) ^ 2 = (81 * (L₂ + 1) / (c * (1 - β))) / μ * gap := by
      dsimp only [Rx_u, Ax]; rw [mul_pow, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by linarith only [hκ]), Real.sq_sqrt (by positivity), Real.sq_sqrt hgap0,
        show (9 : ℝ) ^ 2 = 81 by norm_num]
      dsimp only [κ, η]; rw [conditionNumber_def]; field_simp [hc_pos.ne', h1mb_pos.ne']
    have h81 : (2 : ℝ) ≤ 81 * (L₂ + 1) / (c * (1 - β)) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hc_pos, hc_le51, h1mb_pos, hβ_pos, hL₂])
    exact hdist.trans ((mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h81 hμ.le) hgap0).trans_eq hsq_rhs.symm)
  have hQ₃_nn : 0 ≤ nesterovQ₃ η μ L₂ β := by rw [nesterovQ₃_def]; positivity
  set Cu := Real.sqrt (G₁ ^ 2 * nesterovQ₃ η μ L₂ β * ϕ₀); set B := 3 * (G₂ / μ) * Cu
  have hB_le : B ≤ Ax * Real.sqrt gap / 8 := by
    have hG₁₂_cl : G₁ ^ 2 * G₂ ^ 2 * (L₂ * (L₂ + 1) * Real.sqrt κ * (1 + β) ^ 2) /
        (μ ^ 3 * Real.sqrt κ * (1 - β) ^ 2) ≤ nesterovConstC₂ := by
      have hC₂_pos := nesterovConstC₂_pos
      have h1 : G₁ ^ 2 * G₂ ^ 2 * (L₂ * (L₂ + 1) * Real.sqrt κ * (1 + β) ^ 2) ≤
          nesterovConstC₂ * μ ^ 3 * (1 - β) ^ 2 :=
        (mul_le_mul_of_nonneg_right hG₁₂ (by positivity)).trans_eq
          (by field_simp [(by positivity : 1 + β ≠ 0)])
      have h2 : nesterovConstC₂ * μ ^ 3 * (1 - β) ^ 2 ≤
          nesterovConstC₂ * (μ ^ 3 * Real.sqrt κ * (1 - β) ^ 2) :=
        (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hC₂_pos.le (pow_nonneg hμ.le 3))
          (sq_nonneg (1 - β))) hsk_ge).trans_eq (by ring)
      exact (div_le_iff₀ (mul_pos (mul_pos (pow_pos hμ 3) hsk_pos) (sq_pos_of_pos h1mb_pos))).mpr
        (h1.trans h2)
    have hb_ax : η * ((1 + β) / (β * (1 - β))) ≤ 4 * Ax ^ 2 := by
      have h1b4 : (1 + β) / (β * (1 - β)) ≤ 4 / (1 - β) :=
        (div_le_div_iff₀ (by positivity) h1mb_pos).mpr (by nlinarith only [hβ_ge, hβ_lt, h1mb_pos])
      have hAx_sq : Ax ^ 2 = η * (L₂ + 1) / (1 - β) := Real.sq_sqrt (by positivity)
      calc η * ((1 + β) / (β * (1 - β))) ≤ η * (4 / (1 - β)) :=
            mul_le_mul_of_nonneg_left h1b4 hη_pos.le
        _ = 4 * η / (1 - β) := by ring
        _ ≤ 4 * (L₂ + 1) * η / (1 - β) := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hL₂]) hη_pos.le) h1mb_pos.le
        _ = 4 * Ax ^ 2 := by rw [hAx_sq]; ring
    have hrew : ((G₂ / μ) * Cu) ^ 2 = 6 * (η * ((1 + β) / (β * (1 - β)))) *
        (G₁ ^ 2 * G₂ ^ 2 * (L₂ * (L₂ + 1) * Real.sqrt κ * (1 + β) ^ 2) /
          (μ ^ 3 * Real.sqrt κ * (1 - β) ^ 2)) * ϕ₀ := by
      dsimp only [Cu]; rw [mul_pow, Real.sq_sqrt (by positivity), nesterovQ₃_def]
      field_simp [h1mb_pos.ne', hsk_pos.ne']
    have hmul_c2 : 6 * (4 * Ax ^ 2) * nesterovConstC₂ * (2 * gap) ≤
        (Ax * Real.sqrt gap / 24) ^ 2 := by
      have hc2_bd : 48 * nesterovConstC₂ ≤ 1 / 576 := by rw [nesterovConstC₂_def]; norm_num
      calc 6 * (4 * Ax ^ 2) * nesterovConstC₂ * (2 * gap)
          = (48 * nesterovConstC₂) * (Ax ^ 2 * gap) := by ring
        _ ≤ (1 / 576) * (Ax ^ 2 * gap) := mul_le_mul_of_nonneg_right hc2_bd (by positivity)
        _ = (Ax * Real.sqrt gap / 24) ^ 2 := by rw [div_pow, mul_pow, Real.sq_sqrt hgap0]; ring
    have hg_frac_nn : 0 ≤ G₁ ^ 2 * G₂ ^ 2 * (L₂ * (L₂ + 1) * Real.sqrt κ * (1 + β) ^ 2) /
        (μ ^ 3 * Real.sqrt κ * (1 - β) ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg G₁) (sq_nonneg G₂))
        (mul_nonneg (mul_nonneg (mul_nonneg hL₂.le (by positivity)) hsk_pos.le)
          (sq_nonneg (1 + β))))
        (mul_nonneg (mul_nonneg (pow_nonneg hμ.le 3) hsk_pos.le) (sq_nonneg (1 - β)))
    have hC₂_pos := nesterovConstC₂_pos
    have hsq_b : ((G₂ / μ) * Cu) ^ 2 ≤ (Ax * Real.sqrt gap / 24) ^ 2 :=
      (hrew ▸ mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb_ax (by norm_num)) hG₁₂_cl
        hg_frac_nn (by positivity)) hϕ₀_le hϕ₀_nn (by positivity)).trans hmul_c2
    have h1 := (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_b
    dsimp only [B]; linarith only [h1]
  have hsum_le_Rx : ∀ j : ℕ, ∑ t ∈ Finset.range j, B * s ^ t ≤ Rx_u := fun j ↦ by
    have hgeom : ∑ t ∈ Finset.range j, B * s ^ t ≤ B * (1 / (1 - s)) := by
      rw [← Finset.mul_sum, geom_sum_eq hs_lt.ne j, ← neg_sub 1 (s ^ j),
        ← neg_sub 1 s, neg_div_neg_eq]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hs_nn j))
          (sub_pos.mpr hs_lt).le) (by dsimp only [B, Cu]; positivity)
    exact hgeom.trans <| (mul_le_mul hB_le hgeom_c (by positivity) (by positivity)).trans_eq
      (by dsimp only [Rx_u]; field_simp [hc_pos.ne'])
  have hdu_norm : ∀ t ≤ m, ‖u t - pu t‖ ≤ Cu * s ^ t := fun t ht ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| (hdu_all t ht).trans_eq <| by
      dsimp only [Cu, s]; rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm t 2,
        pow_mul, Real.sq_sqrt (by linarith only [hr_le])]; ring
  have h36_eq : 36 * Rx_u = 36 / c * Real.sqrt κ * Ax * Real.sqrt gap := by dsimp only [Rx_u]; ring
  have hind : ∀ j ≤ m, ‖partialMinimizer f (v j) - x₀‖ ≤
      9 * Rx_u + ∑ t ∈ Finset.range j, B * s ^ t := fun j hj ↦ by
    induction j with
    | zero =>
      simpa only [v, nesterovGenV_zero, Finset.range_zero, Finset.sum_empty, add_zero] using hbase
    | succ j ih =>
      have hj_le := Nat.le_of_succ_le hj; have hij := ih hj_le
      have hmem_j : partialMinimizer f (v j) ∈ paramBall x₀ Rx := ((mem_paramBall_ofReal_iff
        (by positivity)).mpr
        ((by linarith only [hij, hsum_le_Rx j, h0Rx_u] : _ ≤ 36 * Rx_u).trans_eq
          h36_eq)).trans hRx
      have hstep_pm := norm_partialMinimizer_sub_le_of_mem hStrong hGradLip
        (hv_all (j + 1) hj) (hv_all j hj_le) (Or.inr hmem_j)
      have hv_diff : v (j + 1) - v j = (1 + β) • (u (j + 1) - u j) - β • (u j - pu j) := by
        dsimp only [v, u, pu]
        rw [← nesterovGenV_sub_nesterovGenU_prev, nesterovGenV_succ, add_smul, one_smul]
        abel
      have hdu1' : ‖u (j + 1) - u j‖ ≤ Cu * s ^ j := (show ‖u (j + 1) - u j‖ ≤ Cu * s ^ (j + 1) by
        simpa only [pu, nesterovGenPrevU_succ] using hdu_norm (j + 1) hj).trans <| by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg hs_nn j) hs_lt.le)
            (Real.sqrt_nonneg _)
      have hv_norm : ‖v (j + 1) - v j‖ ≤ 3 * Cu * s ^ j := by
        have h1 : ‖v (j + 1) - v j‖ ≤ (1 + β) * ‖u (j + 1) - u j‖ + β * ‖u j - pu j‖ := by
          rw [hv_diff]; exact (norm_sub_le _ _).trans_eq <| by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg hβ_pos.le]
        have h2 := add_le_add (mul_le_mul_of_nonneg_left hdu1' (by positivity : 0 ≤ 1 + β))
          (mul_le_mul_of_nonneg_left (hdu_norm j hj_le) hβ_pos.le)
        linarith only [h1, h2, mul_le_mul_of_nonneg_right
          (by linarith only [hβ_lt] : 1 + 2 * β ≤ 3) (by positivity : 0 ≤ Cu * s ^ j)]
      have hpm_step : ‖partialMinimizer f (v (j + 1)) - partialMinimizer f (v j)‖ ≤ B * s ^ j :=
        (hstep_pm.trans (mul_le_mul_of_nonneg_left hv_norm (by positivity))).trans_eq
          (by dsimp only [B]; ring)
      rw [Finset.sum_range_succ, show partialMinimizer f (v (j + 1)) - x₀ =
        (partialMinimizer f (v j) - x₀) +
          (partialMinimizer f (v (j + 1)) - partialMinimizer f (v j)) by abel]
      exact ((norm_add_le _ _).trans (add_le_add hij hpm_step)).trans_eq (by ring)
  exact ((mem_paramBall_ofReal_iff (by positivity)).mpr
    (by linarith only [hind m le_rfl, hsum_le_Rx m, h0Rx_u, h36_eq])).trans hRx

/-- Generalized Theorem 3 with explicit universal constants
`c = nesterovConstC`, `C₁ = nesterovConstC₁`, `C₂ = nesterovConstC₂`, for any second-block
update map `g₂ : Euc d₁ → Euc d₂ → Euc d₂` satisfying
`‖g₂ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar)` on `paramBall x₀ Rx × paramBall u₀ Ru`. -/
theorem nesterovGen_accelerated_convergence_explicit {d₁ d₂ dHat : ℕ} (hd₁ : 0 < d₁)
    {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat}
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂)
    {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ L₂ G₁ G₂ fStar : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hGradLip : IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar)
    (hg₂ : ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru,
      ‖g₂ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar)) :
    let κ := conditionNumber L₁ μ; let η := nesterovConstC / L₁
    let β := nesterovBeta κ nesterovConstC
    G₁ ^ 4 ≤ nesterovConstC₁ * μ ^ 2 / (L₂ * (L₂ + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 →
    G₁ ^ 2 * G₂ ^ 2 ≤
      nesterovConstC₂ * μ ^ 3 / (L₂ * (L₂ + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 →
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ * Real.sqrt (η * (L₂ + 1) / (1 - β)) *
      Real.sqrt (f (x₀, u₀) - fStar)) ≤ Rx →
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * L₂ * (L₂ + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt (f (x₀, u₀) - fStar)) ≤ Ru →
    ∀ k : ℕ, nesterovGenX f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
      nesterovGenY f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
      nesterovGenU f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
      nesterovGenV f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
      f (nesterovGenX f g₂ η β x₀ u₀ k, nesterovGenU f g₂ η β x₀ u₀ k) - fStar ≤
        2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * (f (x₀, u₀) - fStar) := by
  intro κ η β hG₁ hG₁₂ hRx hRu_rad
  set c := nesterovConstC; set r := c / (4 * Real.sqrt κ)
  set ϕ := lyapunovGenPhi f g₂ η β κ c fStar x₀ u₀
  set γ := nesterovGamma κ c; set Q₁ := nesterovQ₁ η κ c
  obtain ⟨_, hL₁, hκ⟩ := hStrong.mu_le_and_one_le_conditionNumber hd₁ hSmooth
  have hμ := (isPartialStronglyConvex_iff.mp hStrong).1
  have hL₂ := hLoss.L₂_pos_of_partialStronglyConvex hd₁ hStrong
  have hc_pos := nesterovConstC_pos
  have hc_le51 : c ≤ 1 / 51 := by dsimp only [c]; rw [nesterovConstC_def]; norm_num
  have hsc_le400 : Real.sqrt c ≤ 1 / 400 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by dsimp only [c]; rw [nesterovConstC_def]; norm_num⟩
  have hC₁_bd : 6 * nesterovConstC₁ * c ≤ 2 := by
    dsimp only [c]; rw [nesterovConstC₁_def, nesterovConstC_def]; norm_num
  obtain ⟨hγ_pos, _, _, _, h1γ_eq, _, _, hQ₁_nn, _, _⟩ :=
    gamma_lambda_Q₁_bounds_of_κ hμ hκ hc_pos (by linarith only [hc_le51]) (eta_mul_mu_eq hμ hL₁)
  change 0 < γ at hγ_pos; change 1 + γ = (1 - c / (2 * Real.sqrt κ))⁻¹ at h1γ_eq
  change 0 ≤ Q₁ at hQ₁_nn
  obtain ⟨hG₁_gap, hG₁₂_gap, hK_err⟩ := nesterov_thm3_scalar_bounds hμ hL₁ hL₂ hκ hG₁ hG₁₂
  have hη_pos : 0 < η := div_pos hc_pos hL₁
  have hϕ₀_le := lyapunovGenPhi_zero_le hd₁ g₂ hStrong hSmooth hUniv hc_pos hc_le51 x₀
  have hϕ₀_nn := lyapunovGenPhi_zero_nonneg hd₁ g₂ hStrong hSmooth hUniv hc_pos (by linarith) x₀
  have hr_le : r ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr <| by
    linarith only [hc_le51, Real.one_le_sqrt.mpr hκ]
  have hphi_all : ∀ kHat : ℕ, ∀ t ≤ kHat, ϕ t ≤ (1 - r) ^ t * ϕ 0 := fun kHat ↦ by
    induction kHat with
    | zero => intro t ht; obtain rfl := Nat.le_zero.mp ht; simp
    | succ m ih =>
      have hgap_ih : ∀ t ≤ m,
          f (nesterovGenX f g₂ η β x₀ u₀ t, nesterovGenU f g₂ η β x₀ u₀ t) - fStar ≤
            (1 - r) ^ t * ϕ 0 :=
        fun t ht ↦ (sub_fStar_le_lyapunovGenPhi f g₂ β x₀ u₀ hη_pos.le hQ₁_nn t).trans (ih t ht)
      have hballs := nesterovGen_iter_diff_and_ball_bounds hd₁ g₂ hStrong hSmooth hLoss hLip hUniv
        hg₂ hc_pos hc_le51 nesterovConstC₁_pos.le hC₁_bd hG₁ hgap_ih hRx hRu_rad
      have hmin_m := nesterovGen_partialMinimizer_mem_ball hd₁ g₂ hStrong hSmooth hLoss hGradLip
        hUniv hG₁₂ hRx (fun t ht ↦ (hballs t (ht.trans (Nat.le_succ m))).2.2.2.1)
        (fun t ht ↦ (hballs t (ht.trans (Nat.le_succ m))).2.2.2.2.2)
      have hy_prev_m : nesterovGenPrevY f g₂ η β x₀ u₀ m ∈ paramBall x₀ Rx := by
        cases m with
        | zero => simpa only [nesterovGenPrevY_zero] using center_mem_paramBall x₀ Rx
        | succ m' => simpa only [nesterovGenPrevY_succ] using (hballs m' (by omega)).2.1
      have hv_prev_m : nesterovGenPrevV f g₂ η β x₀ u₀ m ∈ paramBall u₀ Ru := by
        cases m with
        | zero => simpa only [nesterovGenPrevV_zero] using center_mem_paramBall u₀ Ru
        | succ m' => simpa only [nesterovGenPrevV_succ] using (hballs m' (by omega)).2.2.2.1
      have hone := nesterovGen_lyapunov_one_step hd₁ g₂ hStrong hSmooth hLoss hLip hGradLip hUniv
        hg₂ hc_pos hsc_le400 hG₁_gap hG₁₂_gap (hballs (m + 1) le_rfl).1
        (hballs m (Nat.le_succ m)).1 (hballs m (Nat.le_succ m)).2.1 hy_prev_m
        (hballs (m + 1) le_rfl).2.2.1 (hballs m (Nat.le_succ m)).2.2.1
        (hballs m (Nat.le_succ m)).2.2.2.1 hv_prev_m (Or.inl hmin_m)
      have hpow_nn : 0 ≤ (1 - r) ^ m * ϕ 0 :=
        mul_nonneg (pow_nonneg (by linarith only [hr_le]) m) hϕ₀_nn
      have herr_m : (G₁ ^ 2 * L₂ / (2 * γ) + 4 * Q₁ * G₂ ^ 2 / (γ * μ ^ 2) * (1 + γ)) *
          β ^ 2 * ‖nesterovGenU f g₂ η β x₀ u₀ m - nesterovGenPrevU f g₂ η β x₀ u₀ m‖ ^ 2 ≤
          r * ((1 - r) ^ m * ϕ 0) :=
        ((mul_le_mul_of_nonneg_left (hballs m (Nat.le_succ m)).2.2.2.2.2 (by positivity)).trans_eq
          (by ring)).trans (mul_le_mul_of_nonneg_right hK_err hpow_nn)
      have h1g_phi : (1 + γ) * ϕ (m + 1) ≤ (1 + r) * ((1 - r) ^ m * ϕ 0) := by
        linarith only [hone, ih m le_rfl, herr_m]
      have h12r_pos : 0 < 1 - 2 * r := by linarith only [hr_le]
      have h1g_inv : (1 - 2 * r) * (1 + γ) = 1 := by
        rw [h1γ_eq, show 1 - c / (2 * Real.sqrt κ) = 1 - 2 * r by dsimp only [r]; ring,
          mul_inv_cancel₀ h12r_pos.ne']
      have h1r2 : 1 - r - 2 * r ^ 2 ≤ 1 - r := by linarith only [sq_nonneg r]
      have hstep_m1 : ϕ (m + 1) ≤ (1 - r) ^ (m + 1) * ϕ 0 :=
        ((by rw [← mul_assoc, h1g_inv, one_mul] :
            ϕ (m + 1) = (1 - 2 * r) * ((1 + γ) * ϕ (m + 1))).trans_le
          (mul_le_mul_of_nonneg_left h1g_phi h12r_pos.le)).trans
          (((by ring : (1 - 2 * r) * ((1 + r) * ((1 - r) ^ m * ϕ 0)) =
            (1 - r - 2 * r ^ 2) * ((1 - r) ^ m * ϕ 0)).trans_le
            (mul_le_mul_of_nonneg_right h1r2 hpow_nn)).trans_eq
            (by rw [pow_succ']; ring))
      exact fun t ht ↦ (Nat.lt_or_eq_of_le ht).elim
        (fun h ↦ ih t (Nat.lt_succ_iff.mp h)) (fun h ↦ h ▸ hstep_m1)
  intro k
  have hgap_k : ∀ t ≤ k,
      f (nesterovGenX f g₂ η β x₀ u₀ t, nesterovGenU f g₂ η β x₀ u₀ t) - fStar ≤
        (1 - r) ^ t * ϕ 0 :=
    fun t ht ↦ (sub_fStar_le_lyapunovGenPhi f g₂ β x₀ u₀ hη_pos.le hQ₁_nn t).trans (hphi_all k t ht)
  have hb_k := nesterovGen_iter_diff_and_ball_bounds hd₁ g₂ hStrong hSmooth hLoss hLip hUniv hg₂
    hc_pos hc_le51 nesterovConstC₁_pos.le hC₁_bd hG₁ hgap_k hRx hRu_rad k (Nat.le_succ k)
  exact ⟨hb_k.1, hb_k.2.1, hb_k.2.2.1, hb_k.2.2.2.1, (hgap_k k le_rfl).trans
    ((mul_le_mul_of_nonneg_left hϕ₀_le
      (pow_nonneg (by linarith only [hr_le]) k)).trans_eq (by ring))⟩

/-- Theorem 3 with explicit universal constants
`c = nesterovConstC`, `C₁ = nesterovConstC₁`, `C₂ = nesterovConstC₂`. -/
theorem nesterov_accelerated_convergence_explicit {d₁ d₂ dHat : ℕ} (hd₁ : 0 < d₁)
    {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat}
    {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ L₂ G₁ G₂ fStar : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hGradLip : IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (hRu : 0 < Ru ∨ d₂ = 0) :
    let κ := conditionNumber L₁ μ; let η := nesterovConstC / L₁
    let β := nesterovBeta κ nesterovConstC
    G₁ ^ 4 ≤ nesterovConstC₁ * μ ^ 2 / (L₂ * (L₂ + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 →
    G₁ ^ 2 * G₂ ^ 2 ≤
      nesterovConstC₂ * μ ^ 3 / (L₂ * (L₂ + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 →
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ * Real.sqrt (η * (L₂ + 1) / (1 - β)) *
      Real.sqrt (f (x₀, u₀) - fStar)) ≤ Rx →
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * L₂ * (L₂ + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt (f (x₀, u₀) - fStar)) ≤ Ru →
    ∀ k : ℕ, nesterovX f η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
      nesterovY f η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
      nesterovU f η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
      nesterovV f η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
      f (nesterovX f η β x₀ u₀ k, nesterovU f η β x₀ u₀ k) - fStar ≤
        2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * (f (x₀, u₀) - fStar) := by
  simpa only [nesterovGenX_grad₂_eq, nesterovGenY_grad₂_eq, nesterovGenU_grad₂_eq,
    nesterovGenV_grad₂_eq] using
    nesterovGen_accelerated_convergence_explicit hd₁ (grad₂ f) hStrong hSmooth hLoss hLip
      hGradLip hUniv (fun x hx u hu ↦ norm_grad₂_sq_le hLoss hLip hRu hx hu)

/-- Generalized Theorem 3: accelerated
`O((1 - c / (4 √κ))^k)` convergence and trajectory ball invariance for any second-block update
map `g₂` satisfying `‖g₂ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar)` on
`paramBall x₀ Rx × paramBall u₀ Ru`. -/
theorem nesterovGen_accelerated_convergence :
    ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {d₁ d₂ dHat : ℕ}, 0 < d₁ → ∀ {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
        {h : Euc d₁ × Euc d₂ → Euc dHat} (g₂ : Euc d₁ → Euc d₂ → Euc d₂)
        {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ L₂ G₁ G₂ fStar : ℝ},
        IsPartialStronglyConvex f u₀ Ru μ → IsPartialSmooth f u₀ Ru L₁ →
        IsLossSmoothMatch f g h L₂ fStar → IsSecondLipschitz h x₀ Rx u₀ Ru G₁ →
        IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂ → HasUniversalPartialMin f u₀ Ru fStar →
        (∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru,
          ‖g₂ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar)) →
        let κ := conditionNumber L₁ μ; let η := c / L₁; let β := nesterovBeta κ c
        G₁ ^ 4 ≤ C₁ * μ ^ 2 / (L₂ * (L₂ + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 →
        G₁ ^ 2 * G₂ ^ 2 ≤ C₂ * μ ^ 3 / (L₂ * (L₂ + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 →
        ENNReal.ofReal (36 / c * Real.sqrt κ * Real.sqrt (η * (L₂ + 1) / (1 - β)) *
          Real.sqrt (f (x₀, u₀) - fStar)) ≤ Rx →
        ENNReal.ofReal (36 / c * Real.sqrt κ *
          Real.sqrt (η * G₁ ^ 2 * L₂ * (L₂ + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
          Real.sqrt (f (x₀, u₀) - fStar)) ≤ Ru →
        ∀ k : ℕ, nesterovGenX f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
          nesterovGenY f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
          nesterovGenU f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
          nesterovGenV f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
          f (nesterovGenX f g₂ η β x₀ u₀ k, nesterovGenU f g₂ η β x₀ u₀ k) - fStar ≤
            2 * (1 - c / (4 * Real.sqrt κ)) ^ k * (f (x₀, u₀) - fStar) :=
  ⟨nesterovConstC, nesterovConstC₁, nesterovConstC₂, nesterovConstC_pos, nesterovConstC₁_pos,
    nesterovConstC₂_pos,
    fun {_ _ _} hd₁ {_ _ _} g₂ ↦ nesterovGen_accelerated_convergence_explicit hd₁ g₂⟩

/-- Theorem 3: accelerated `O((1 - c / (4 √κ))^k)` convergence and
trajectory ball invariance of Nesterov's momentum under partial strong convexity. -/
theorem nesterov_accelerated_convergence :
    ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {d₁ d₂ dHat : ℕ}, 0 < d₁ → ∀ {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
        {h : Euc d₁ × Euc d₂ → Euc dHat} {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
        {μ L₁ L₂ G₁ G₂ fStar : ℝ},
        IsPartialStronglyConvex f u₀ Ru μ → IsPartialSmooth f u₀ Ru L₁ →
        IsLossSmoothMatch f g h L₂ fStar → IsSecondLipschitz h x₀ Rx u₀ Ru G₁ →
        IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂ → HasUniversalPartialMin f u₀ Ru fStar →
        (0 < Ru ∨ d₂ = 0) →
        let κ := conditionNumber L₁ μ; let η := c / L₁; let β := nesterovBeta κ c
        G₁ ^ 4 ≤ C₁ * μ ^ 2 / (L₂ * (L₂ + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 →
        G₁ ^ 2 * G₂ ^ 2 ≤ C₂ * μ ^ 3 / (L₂ * (L₂ + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 →
        ENNReal.ofReal (36 / c * Real.sqrt κ * Real.sqrt (η * (L₂ + 1) / (1 - β)) *
          Real.sqrt (f (x₀, u₀) - fStar)) ≤ Rx →
        ENNReal.ofReal (36 / c * Real.sqrt κ *
          Real.sqrt (η * G₁ ^ 2 * L₂ * (L₂ + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
          Real.sqrt (f (x₀, u₀) - fStar)) ≤ Ru →
        ∀ k : ℕ, nesterovX f η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
          nesterovY f η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
          nesterovU f η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
          nesterovV f η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
          f (nesterovX f η β x₀ u₀ k, nesterovU f η β x₀ u₀ k) - fStar ≤
            2 * (1 - c / (4 * Real.sqrt κ)) ^ k * (f (x₀, u₀) - fStar) :=
  ⟨nesterovConstC, nesterovConstC₁, nesterovConstC₂, nesterovConstC_pos, nesterovConstC₁_pos,
    nesterovConstC₂_pos, fun hd₁ ↦ nesterov_accelerated_convergence_explicit hd₁⟩

/-- Non-degenerate joint-hypothesis witness (`G₁ > 0`, `x₀ ≠ 0`, `0 < f(x₀, u₀)`) verifying that
all standing and coupling hypotheses of `nesterov_accelerated_convergence_explicit` are
simultaneously satisfiable. -/
theorem exists_nesterov_accelerated_convergence_witness :
    let G₁ : ℝ := (1 / 10 : ℝ) ^ 5
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + G₁ • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    let x₀ : Euc 1 := EuclideanSpace.single 0 1
    let u₀ : Euc 1 := 0
    let κ := conditionNumber 1 1
    let η := nesterovConstC / 1
    let β := nesterovBeta κ nesterovConstC
    0 < G₁ ∧ x₀ ≠ 0 ∧ 0 < f (x₀, u₀) - 0 ∧
      IsPartialStronglyConvex f u₀ ⊤ 1 ∧ IsPartialSmooth f u₀ ⊤ 1 ∧
      IsLossSmoothMatch f g h 1 0 ∧ IsSecondLipschitz h x₀ ⊤ u₀ ⊤ G₁ ∧
      IsFirstGradSecondLipschitz f x₀ ⊤ u₀ ⊤ G₁ ∧ HasUniversalPartialMin f u₀ ⊤ 0 ∧
      G₁ ^ 4 ≤ nesterovConstC₁ * 1 ^ 2 / (1 * (1 + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 ∧
      G₁ ^ 2 * G₁ ^ 2 ≤
        nesterovConstC₂ * 1 ^ 3 / (1 * (1 + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 ∧
      ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ * Real.sqrt (η * (1 + 1) / (1 - β)) *
        Real.sqrt (f (x₀, u₀) - 0)) ≤ ⊤ ∧
      ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ *
        Real.sqrt (η * G₁ ^ 2 * 1 * (1 + 1) * (1 + β) ^ 3 / (1 * β * (1 - β) ^ 3)) *
        Real.sqrt (f (x₀, u₀) - 0)) ≤ ⊤ := by
  intro G₁ g h f x₀ u₀ κ η β
  obtain ⟨_, _, hS, hSm, hL, hLip, hGLip, hU⟩ := shifted_quad_setup_conv G₁ x₀
  rw [abs_of_pos (by positivity : 0 < G₁)] at hLip hGLip
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : Euc 1 ↦ v.ofLp 0) h0
    simp [x₀] at this
  have hf₀_pos : 0 < f (x₀, u₀) - 0 := by
    dsimp only [f, g, h, u₀]
    rw [smul_zero, add_zero, sub_zero, show ‖x₀‖ = 1 by simp [x₀]]
    norm_num
  have hκ1 : κ = 1 := by dsimp only [κ]; rw [conditionNumber_def]; norm_num
  have hsc : Real.sqrt nesterovConstC = 1 / 400 := by
    rw [nesterovConstC_def, show (1 / 20 : ℝ) ^ 4 = (1 / 400 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hβ_val : β = 1599 / 1607 := by
    dsimp only [β]; rw [nesterovBeta_def, hκ1, Real.sqrt_one, hsc]; norm_num
  have hG₁_pos : 0 < G₁ := by norm_num [G₁]
  refine ⟨hG₁_pos, hx₀_ne, hf₀_pos, hS, hSm, hL, hLip, hGLip, hU, ?_, ?_, le_top, le_top⟩
  · rw [hβ_val, nesterovConstC₁_def]; norm_num [G₁]
  · rw [hκ1, Real.sqrt_one, hβ_val, nesterovConstC₂_def]; norm_num [G₁]

end Papers.arxiv_2306_08109
