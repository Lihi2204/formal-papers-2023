/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, Daodao Yang, "Extreme
   values of Dirichlet polynomials with multiplicative coefficients", arXiv:2303.06739 (v1),
   https://arxiv.org/abs/2303.06739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06739.DiagonalRankin
public import Papers.arxiv_2303_06739.HoughRatio
public import Papers.arxiv_2303_06739.Moments

/-!
# Extreme Values of Multiplicative Dirichlet Polynomials: Main Theorems

Completes the formalization of Max Wenqiang Xu and Daodao Yang,
*Extreme values of Dirichlet polynomials with multiplicative coefficients*
(`main.tex`), assembling the resonance moment bounds, diagonal
Rankin decomposition, and Hough's quadratic-form and ratio lemmas into the diagonal ratio bound,
Theorem 1.1, the Steinhaus $\log\log N$ bound,
and a joint intended-domain non-vacuity witness.

## Main declarations

- **Diagonal ratio lower bound**:
  `Papers.arxiv_2303_06739.diagonal_ratio_ge_exp_of_lt`,
  `Papers.arxiv_2303_06739.diagonal_ratio_parametric_ge_exp`.
- **Main theorem**:
  `Papers.arxiv_2303_06739.exists_mem_Icc_steinhaus_dirichletPoly_norm_ge`,
  `Papers.arxiv_2303_06739.steinhaus_dirichletPoly_sup_ge`,
  `Papers.arxiv_2303_06739.steinhaus_dirichletPoly_sup_ge_log_log`.
- **Intended-domain non-vacuity witness**:
  `Papers.arxiv_2303_06739.steinhaus_dirichletPoly_nonvacuity_witness`.

## Source correspondence

- `main.tex` (Sections 1–2):
  - `lines 117–121`:
    `Papers.arxiv_2303_06739.exists_mem_Icc_steinhaus_dirichletPoly_norm_ge`,
    `Papers.arxiv_2303_06739.steinhaus_dirichletPoly_sup_ge`.
  - `lines 125–126` (Steinhaus $\log\log N$ form):
    `Papers.arxiv_2303_06739.steinhaus_dirichletPoly_sup_ge_log_log`.
  - `lines 198–200`, `247–253`:
    `Papers.arxiv_2303_06739.diagonal_ratio_ge_exp_of_lt`,
    `Papers.arxiv_2303_06739.diagonal_ratio_parametric_ge_exp`.

## Formalization notes

See `Papers/arxiv_2303_06739/README.md` (`## Formalization Notes`) for the resonator sign
correction (`n^{it}` vs `n^{-it}` in $R(t)$, repaired in
`Papers.arxiv_2303_06739.resonatorPoly`) and the small-$z$ boundary refinement for Lemma 2.2
(`\label{lem: main}` at $z = 1$ and $z = 2$, repaired in
`Papers.arxiv_2303_06739.sum_coprime_tilted_max_cube_inv_ge_universal` and
`Papers.arxiv_2303_06739.sum_coprime_tilted_max_cube_inv_ge_inv_log`).
-/

public section

namespace Papers.arxiv_2303_06739

open AnalyticNumberTheory Filter
open scoped Topology

/-! ### Auxiliary Asymptotic and Algebraic Helpers -/

section Helpers

private lemma diagonalMainTerm_min_right (X y : ℝ) :
    diagonalMainTerm X (min X y) = diagonalMainTerm X y := by
  rw [diagonalMainTerm_def, diagonalMainTerm_def, ← min_assoc, min_self]

private lemma diagonalErrorTerm_min_right (X y α : ℝ) :
    diagonalErrorTerm X (min X y) α = diagonalErrorTerm X y α := by
  rw [diagonalErrorTerm_def, diagonalErrorTerm_def, ← min_assoc, min_self]

private lemma eventually_log_le_rpow_param {r : ℝ} (hr : 0 < r) :
    ∀ᶠ u : ℝ in atTop, Real.log u ≤ u ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound one_pos,
    eventually_gt_atTop (1 : ℝ)] with u hu hu1
  have h1 : 0 ≤ Real.log u := Real.log_nonneg hu1.le
  have h2 : 0 ≤ u ^ r := Real.rpow_nonneg (zero_le_one.trans hu1.le) _
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2, one_mul] at hu

private lemma tendsto_sqrt_log_div_log_log_atTop :
    Tendsto (fun X : ℝ ↦ Real.sqrt (Real.log X / Real.log (Real.log X))) atTop atTop := by
  have h_rpow : Tendsto (fun X : ℝ ↦ (Real.log X) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop
  refine tendsto_atTop_mono' atTop ?_ h_rpow
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_log_le_rpow_param (r := 1 / 2)
      (by norm_num)), Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0] with
    X hle hu1 hlog_u_pos
  dsimp only [Function.comp_apply] at hlog_u_pos
  set u := Real.log X
  have hu_pos : 0 < u := zero_lt_one.trans hu1
  have hdiv : u ^ (1 / 2 : ℝ) ≤ u / Real.log u := by
    rw [le_div_iff₀ hlog_u_pos]
    calc u ^ (1 / 2 : ℝ) * Real.log u ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by gcongr
      _ = u := by rw [← Real.rpow_add hu_pos]; norm_num
  have hsq : u ^ (1 / 4 : ℝ) = Real.sqrt (u ^ (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le]; norm_num
  exact hsq.trans_le (Real.sqrt_le_sqrt hdiv)

private lemma three_mul_lambda_mul_log_log_le_rpow
    {X r : ℝ} (h_e2 : Real.exp 2 ≤ Real.log X)
    (h_log : Real.log (Real.log X) ≤ (Real.log X) ^ r) :
    3 * lambdaParam X * Real.log (Real.log (lambdaParam X)) ≤
      3 * (Real.log X) ^ ((1 + 3 * r) / 2) := by
  set uX : ℝ := Real.log X
  have huX_pos : 0 < uX := lt_of_lt_of_le (Real.exp_pos 2) h_e2
  have hlog_uX_ge2 : 2 ≤ Real.log uX := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) h_e2
  have hlog_uX_pos : 0 < Real.log uX := by linarith
  have he1_sq_lt : (Real.exp 1) ^ 2 < uX * Real.log uX := by
    have he1_lo : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he1_hi : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have he2_ge : (7.29 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have huX_ge_729 : (7.29 : ℝ) ≤ uX := he2_ge.trans h_e2
    have hmul : (14.58 : ℝ) ≤ uX * Real.log uX := by nlinarith
    have he1_sq : (Real.exp 1) ^ 2 ≤ 7.3984 := by nlinarith [Real.exp_pos 1]
    linarith
  have hL_gt_e : Real.exp 1 < lambdaParam X := by
    rw [lambdaParam_def]; exact Real.lt_sqrt_of_sq_lt he1_sq_lt
  have hL_pos : 0 < lambdaParam X := (Real.exp_pos 1).trans hL_gt_e
  have hlogL_gt1 : 1 < Real.log (lambdaParam X) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hL_gt_e
  have hlogL_pos : 0 < Real.log (lambdaParam X) := zero_lt_one.trans hlogL_gt1
  have hL_le_uX : lambdaParam X ≤ uX := by
    rw [lambdaParam_def]
    have hlog_le : Real.log uX ≤ uX := (Real.log_le_sub_one_of_pos huX_pos).trans (by linarith)
    calc Real.sqrt (uX * Real.log uX) ≤ Real.sqrt (uX * uX) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le huX_pos.le)
      _ = uX := by rw [← sq, Real.sqrt_sq huX_pos.le]
  have hloglogL_le : Real.log (Real.log (lambdaParam X)) ≤ uX ^ r := by
    have h1 : Real.log (lambdaParam X) ≤ Real.log uX := Real.log_le_log hL_pos hL_le_uX
    have h2 : Real.log (Real.log (lambdaParam X)) ≤ Real.log (Real.log uX) :=
      Real.log_le_log hlogL_pos h1
    have h3 : Real.log (Real.log uX) ≤ Real.log uX :=
      (Real.log_le_sub_one_of_pos hlog_uX_pos).trans (by linarith)
    exact h2.trans (h3.trans h_log)
  have hL_le_rpow : lambdaParam X ≤ uX ^ ((1 + r) / 2) := by
    rw [lambdaParam_def, Real.sqrt_eq_rpow]
    have h1 : uX * Real.log uX ≤ uX * uX ^ r := mul_le_mul_of_nonneg_left h_log huX_pos.le
    have h2 : uX * uX ^ r = uX ^ (1 + r) := by
      conv_lhs => lhs; rw [← Real.rpow_one uX]
      rw [← Real.rpow_add huX_pos]
    calc (uX * Real.log uX) ^ (1 / 2 : ℝ) ≤ (uX ^ (1 + r)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg huX_pos.le hlog_uX_pos.le) (h2 ▸ h1) (by positivity)
      _ = uX ^ ((1 + r) / 2) := by rw [← Real.rpow_mul huX_pos.le]; congr 1; ring
  have hloglogL_nn : 0 ≤ Real.log (Real.log (lambdaParam X)) := Real.log_nonneg hlogL_gt1.le
  have hmul : lambdaParam X * Real.log (Real.log (lambdaParam X)) ≤
      uX ^ ((1 + r) / 2) * uX ^ r :=
    mul_le_mul hL_le_rpow hloglogL_le hloglogL_nn (Real.rpow_nonneg huX_pos.le _)
  have hrpow_add : uX ^ ((1 + r) / 2) * uX ^ r = uX ^ ((1 + 3 * r) / 2) := by
    rw [← Real.rpow_add huX_pos]; congr 1; ring
  rw [hrpow_add] at hmul
  linarith

private lemma eventually_parametric_setup
    {δ γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ1 : γ < 1)
    {C : ℕ → ℝ}
    (hC : ∀ᶠ N : ℕ in atTop, 2 / δ ≤ C N ∧ C N ≤ (Real.log (N : ℝ)) ^ γ)
    (X₀ T₀ : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧
      Real.exp 1 < (N : ℝ) ∧
      2 / δ ≤ C N ∧ C N ≤ (Real.log (N : ℝ)) ^ γ ∧
      T₀ ≤ (N : ℝ) ^ (C N) ∧
      (N : ℝ) ^ (2 / δ) ≤ (N : ℝ) ^ (C N) ∧
      Real.exp (Real.exp 1) < (N : ℝ) ^ (C N) ∧
      X₀ ≤ ((N : ℝ) ^ (C N)) ^ (1 - 2 * δ / 3) ∧
      Real.exp (3 * lambdaParam (((N : ℝ) ^ (C N)) ^ (1 - 2 * δ / 3)) *
        Real.log (Real.log (lambdaParam (((N : ℝ) ^ (C N)) ^ (1 - 2 * δ / 3))))) < (N : ℝ) := by
  let r : ℝ := (1 - γ) / 6
  have hr_pos : 0 < r := by dsimp [r]; linarith
  obtain ⟨M_log, hM_log⟩ := eventually_atTop.mp (eventually_log_le_rpow_param hr_pos)
  let u_min : ℝ := max 2 ((3 / 2 : ℝ) * max M_log (Real.exp 2))
  have hlogN_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, hlogN_atTop.eventually_ge_atTop u_min,
    ((tendsto_rpow_atTop (by positivity : 0 < (1 - γ) ^ 2 / 4)).comp
      hlogN_atTop).eventually_gt_atTop 3,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 X₀),
    ((tendsto_rpow_atTop (by positivity : 0 < 2 / δ)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (max T₀ (Real.exp (Real.exp 1) + 1))] with
    N ⟨hCN_lb, hCN_ub⟩ huN_ge huN_pow hN_two_thirds hN_two_delta
  dsimp only [Function.comp_apply] at huN_pow hN_two_thirds hN_two_delta
  have huN_gt1 : 1 < Real.log (N : ℝ) := by
    linarith [le_max_left 2 ((3 / 2 : ℝ) * max M_log (Real.exp 2))]
  have huN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans huN_gt1
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    by_contra! hle
    have : Real.log (N : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg N) hle
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_gt1
  have hN1 : 1 ≤ N := by exact_mod_cast hN_gt1.le
  have hN_gt_e : Real.exp 1 < (N : ℝ) :=
    (Real.exp_lt_exp.mpr huN_gt1).trans_eq (Real.exp_log hN_pos)
  set T : ℝ := (N : ℝ) ^ (C N)
  set X : ℝ := T ^ (1 - 2 * δ / 3)
  have hT_ge_rpow : (N : ℝ) ^ (2 / δ) ≤ T := Real.rpow_le_rpow_of_exponent_le hN_gt1.le hCN_lb
  have hT₀_le : T₀ ≤ T := (le_max_left _ _).trans (hN_two_delta.trans hT_ge_rpow)
  have hT_gt_ee : Real.exp (Real.exp 1) < T := by
    have : Real.exp (Real.exp 1) < Real.exp (Real.exp 1) + 1 := by linarith
    exact this.trans_le ((le_max_right _ _).trans (hN_two_delta.trans hT_ge_rpow))
  have hθ_pos : 0 < 1 - 2 * δ / 3 := by linarith
  have hθ_le1 : 1 - 2 * δ / 3 ≤ 1 := by linarith
  have h23_le : (2 / 3 : ℝ) ≤ C N * (1 - 2 * δ / 3) := by
    have hmul : (2 / δ) * (1 - 2 * δ / 3) ≤ C N * (1 - 2 * δ / 3) :=
      mul_le_mul_of_nonneg_right hCN_lb hθ_pos.le
    have h23_lt : (2 / 3 : ℝ) ≤ (2 / δ) * (1 - 2 * δ / 3) := by
      have h1 : (2 / δ) * (1 - 2 * δ / 3) = 2 / δ - 4 / 3 := by field_simp; ring
      have h2 : (2 : ℝ) < 2 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
      linarith
    exact h23_lt.trans hmul
  have hX_eq : X = (N : ℝ) ^ (C N * (1 - 2 * δ / 3)) := by
    dsimp only [X, T]; rw [← Real.rpow_mul hN_pos.le]
  have hX_ge_rpow : (N : ℝ) ^ (2 / 3 : ℝ) ≤ X := by
    rw [hX_eq]; exact Real.rpow_le_rpow_of_exponent_le hN_gt1.le h23_le
  have hX₁ : 1 ≤ X := (le_max_left _ _).trans (hN_two_thirds.trans hX_ge_rpow)
  have hX₀_le : X₀ ≤ X := (le_max_right _ _).trans (hN_two_thirds.trans hX_ge_rpow)
  have hX_pos : 0 < X := zero_lt_one.trans_le hX₁
  set uN : ℝ := Real.log (N : ℝ)
  set uX : ℝ := Real.log X
  have huX_eq : uX = C N * (1 - 2 * δ / 3) * uN := by
    dsimp only [uX, uN]; rw [hX_eq, Real.log_rpow hN_pos]
  have huX_lb : (2 / 3 : ℝ) * uN ≤ uX := by
    rw [huX_eq]; exact mul_le_mul_of_nonneg_right h23_le huN_pos.le
  have huX_ge_max : max M_log (Real.exp 2) ≤ uX := by
    have : (3 / 2 : ℝ) * max M_log (Real.exp 2) ≤ uN := (le_max_right _ _).trans huN_ge
    linarith
  have huX_ge_M : M_log ≤ uX := (le_max_left _ _).trans huX_ge_max
  have huX_ge_e2 : Real.exp 2 ≤ uX := (le_max_right _ _).trans huX_ge_max
  have huX_pos : 0 < uX := lt_of_lt_of_le (Real.exp_pos 2) huX_ge_e2
  have hprod_le_uX := three_mul_lambda_mul_log_log_le_rpow huX_ge_e2 (hM_log uX huX_ge_M)
  have huX_ub : uX ≤ uN ^ (1 + γ) := by
    rw [huX_eq]
    have hCN_nn : 0 ≤ C N := le_trans (by positivity) hCN_lb
    have h1 : C N * (1 - 2 * δ / 3) ≤ C N := mul_le_of_le_one_right hCN_nn hθ_le1
    have h2 : C N * (1 - 2 * δ / 3) * uN ≤ uN ^ γ * uN :=
      mul_le_mul_of_nonneg_right (h1.trans hCN_ub) huN_pos.le
    have h3 : uN ^ γ * uN = uN ^ (1 + γ) := by
      conv_lhs => rhs; rw [← Real.rpow_one uN]
      rw [← Real.rpow_add huN_pos, add_comm]
    exact h3 ▸ h2
  have hexp_eq : (1 + γ) * ((1 + 3 * r) / 2) + (1 - γ) ^ 2 / 4 = 1 := by
    dsimp [r]; ring
  have h3L_lt_uN : 3 * lambdaParam X * Real.log (Real.log (lambdaParam X)) < uN := by
    have hrpow1 : uX ^ ((1 + 3 * r) / 2) ≤ (uN ^ (1 + γ)) ^ ((1 + 3 * r) / 2) :=
      Real.rpow_le_rpow huX_pos.le huX_ub (by positivity)
    have hrpow2 : (uN ^ (1 + γ)) ^ ((1 + 3 * r) / 2) = uN ^ ((1 + γ) * ((1 + 3 * r) / 2)) := by
      rw [← Real.rpow_mul huN_pos.le]
    have hmul_lt : 3 * uN ^ ((1 + γ) * ((1 + 3 * r) / 2)) <
        uN ^ ((1 - γ) ^ 2 / 4) * uN ^ ((1 + γ) * ((1 + 3 * r) / 2)) :=
      mul_lt_mul_of_pos_right huN_pow (Real.rpow_pos_of_pos huN_pos _)
    have hrpow3 : uN ^ ((1 - γ) ^ 2 / 4) * uN ^ ((1 + γ) * ((1 + 3 * r) / 2)) = uN := by
      rw [← Real.rpow_add huN_pos, add_comm, hexp_eq, Real.rpow_one]
    have h3uX : 3 * uX ^ ((1 + 3 * r) / 2) ≤ 3 * uN ^ ((1 + γ) * ((1 + 3 * r) / 2)) := by
      linarith [hrpow1.trans_eq hrpow2]
    exact hprod_le_uX.trans_lt (h3uX.trans_lt (hmul_lt.trans_eq hrpow3))
  have hexp_lt_N : Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) < (N : ℝ) :=
    (Real.exp_lt_exp.mpr h3L_lt_uN).trans_eq (Real.exp_log hN_pos)
  exact ⟨hN1, hN_gt_e, hCN_lb, hCN_ub, hT₀_le, hT_ge_rpow, hT_gt_ee, hX₀_le, hexp_lt_N⟩

private lemma exp_sqrt_log_T_ge_exp_sqrt_log_N {δ γ : ℝ} (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ)
    {N : ℕ} (hN : Real.exp 1 < (N : ℝ)) {C_N : ℝ} (hCN1 : 1 ≤ C_N)
    (hCN_ub : C_N ≤ (Real.log (N : ℝ)) ^ γ) :
    let T : ℝ := (N : ℝ) ^ C_N
    Real.exp (Real.sqrt (((1 - δ) / (1 + γ)) *
        (C_N * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))))) ≤
      Real.exp (Real.sqrt ((1 - δ) * (Real.log T / Real.log (Real.log T)))) := by
  dsimp only
  set uN : ℝ := Real.log (N : ℝ)
  have huN_gt1 : 1 < uN := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hN
  have huN_pos : 0 < uN := zero_lt_one.trans huN_gt1
  have hlog_uN_pos : 0 < Real.log uN := Real.log_pos huN_gt1
  have hN_pos : (0 : ℝ) < (N : ℝ) := (Real.exp_pos 1).trans hN
  have hCN_pos : 0 < C_N := zero_lt_one.trans_le hCN1
  have hlogT_eq : Real.log ((N : ℝ) ^ C_N) = C_N * uN := Real.log_rpow hN_pos C_N
  have hlogT_gt1 : 1 < Real.log ((N : ℝ) ^ C_N) := by
    rw [hlogT_eq]; nlinarith
  have hloglogT_pos : 0 < Real.log (Real.log ((N : ℝ) ^ C_N)) := Real.log_pos hlogT_gt1
  have hlogCN_le : Real.log C_N ≤ γ * Real.log uN := by
    have h1 := Real.log_le_log hCN_pos hCN_ub
    rwa [Real.log_rpow huN_pos] at h1
  have hloglogT_le : Real.log (Real.log ((N : ℝ) ^ C_N)) ≤ (1 + γ) * Real.log uN := by
    rw [hlogT_eq, Real.log_mul hCN_pos.ne' huN_pos.ne']
    linarith
  have hdiv_ge : C_N * uN / ((1 + γ) * Real.log uN) ≤
      Real.log ((N : ℝ) ^ C_N) / Real.log (Real.log ((N : ℝ) ^ C_N)) := by
    rw [hlogT_eq] at hloglogT_pos hloglogT_le ⊢
    exact div_le_div_of_nonneg_left (mul_nonneg hCN_pos.le huN_pos.le) hloglogT_pos hloglogT_le
  have h1γ_pos : 0 < 1 + γ := by linarith
  have h_arg : ((1 - δ) / (1 + γ)) * (C_N * uN / Real.log uN) ≤
      (1 - δ) * (Real.log ((N : ℝ) ^ C_N) / Real.log (Real.log ((N : ℝ) ^ C_N))) := by
    have h_eq : ((1 - δ) / (1 + γ)) * (C_N * uN / Real.log uN) =
        (1 - δ) * (C_N * uN / ((1 + γ) * Real.log uN)) := by
      field_simp [h1γ_pos.ne', hlog_uN_pos.ne']
    rw [h_eq]
    exact mul_le_mul_of_nonneg_left hdiv_ge (sub_nonneg.mpr hδ1)
  exact Real.exp_le_exp.mpr (Real.sqrt_le_sqrt h_arg)

end Helpers

/-! ### Diagonal Ratio Lower Bound -/

section DiagonalRatio

/-- General diagonal ratio lower bound: for any $\varepsilon > 0$,
eventually as $X \to \infty$, uniformly for all $N \in \mathbb{N}$ satisfying
$N > \exp(3 \lambda(X) \log\log \lambda(X))$,
$$\exp\Bigl((2 - \varepsilon) \sqrt{\frac{\log X}{\log\log X}}\Bigr) \le
  \frac{1}{N} \sum_{\substack{m, n \le N \\ a, b \le X \\ ma = nb}} r_X(a) r_X(b) \Big/
  \sum_{n \le X} r_X(n)^2.$$ -/
theorem diagonal_ratio_ge_exp_of_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {N : ℕ},
      Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) < (N : ℝ) →
      Real.exp ((2 - ε) * Real.sqrt (Real.log X / Real.log (Real.log X))) ≤
        ((1 / (N : ℝ)) *
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ∑ a ∈ Finset.Icc 1 ⌊X⌋₊, ∑ b ∈ Finset.Icc 1 ⌊X⌋₊,
              if m * a = n * b then resonatorCoeff X a * resonatorCoeff X b else 0) /
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (resonatorCoeff X n) ^ 2 := by
  have hlogL_atTop : Tendsto (fun X : ℝ ↦ Real.log (lambdaParam X)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_sqrt_log_mul_log_log_atTop.congr fun X ↦ (lambdaParam_def X).symm)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (0 : ℝ),
    hlogL_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hlogL_atTop).eventually_ge_atTop 0,
    eventually_three_mul_lambda_mul_log_log_lt_log,
    diagonalErrorTerm_le_mul_diagonalMainTerm (ε := 1 / 2) (by norm_num),
    diagonalMainTerm_ge_exp (ε := ε / 2) (by positivity),
    tendsto_sqrt_log_div_log_log_atTop.eventually_ge_atTop (Real.log 4 / (ε / 2))] with
    X hX1 hX_pos hlogL_pos hloglogL_nn h3L hE_dom hM_exp hs_ge
  dsimp only [Function.comp_apply] at hloglogL_nn
  intro N hN_exp
  rw [← lambdaParam_def X] at h3L
  have h_exp_lt_X : Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) < X :=
    (Real.exp_lt_exp.mpr h3L).trans_eq (Real.exp_log hX_pos)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) :=
    (Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) (lambdaParam_nonneg X))
      hloglogL_nn)).trans_lt hN_exp
  have hN1 : 1 ≤ N := by exact_mod_cast hN_gt1.le
  let z : ℝ := min X (N : ℝ)
  have hz_exp : Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) < z :=
    lt_min h_exp_lt_X hN_exp
  obtain ⟨_, hE_le⟩ := hE_dom hz_exp (min_le_left X (N : ℝ))
  have hM_ge := hM_exp hz_exp
  have hα_pos : 0 < (Real.log (lambdaParam X)) ^ (-3 : ℝ) :=
    Real.rpow_pos_of_pos hlogL_pos (-3)
  have hrankin := half_diagonalMainTerm_sub_diagonalErrorTerm_le_ratio hX1 hα_pos hN1
  rw [← diagonalMainTerm_min_right X (N : ℝ),
    ← diagonalErrorTerm_min_right X (N : ℝ) _] at hrankin
  have hquarter_M : (1 / 4 : ℝ) * diagonalMainTerm X z ≤
      (1 / 2 : ℝ) * (diagonalMainTerm X z -
        diagonalErrorTerm X z ((Real.log (lambdaParam X)) ^ (-3 : ℝ))) := by
    linarith
  have hlog4_le : Real.log 4 ≤ (ε / 2) * Real.sqrt (Real.log X / Real.log (Real.log X)) :=
    (div_le_iff₀' (by positivity : 0 < ε / 2)).mp hs_ge
  have h_exp_cmp : Real.exp ((2 - ε) * Real.sqrt (Real.log X / Real.log (Real.log X))) ≤
      (1 / 4 : ℝ) * Real.exp ((2 - ε / 2) * Real.sqrt (Real.log X / Real.log (Real.log X))) := by
    have h4_eq : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
    have h4_mul : 4 * Real.exp ((2 - ε) * Real.sqrt (Real.log X / Real.log (Real.log X))) ≤
        Real.exp ((2 - ε / 2) * Real.sqrt (Real.log X / Real.log (Real.log X))) := by
      rw [h4_eq, ← Real.exp_add, Real.exp_le_exp]
      linarith
    linarith
  calc Real.exp ((2 - ε) * Real.sqrt (Real.log X / Real.log (Real.log X)))
      ≤ (1 / 4 : ℝ) * Real.exp ((2 - ε / 2) * Real.sqrt (Real.log X / Real.log (Real.log X))) :=
        h_exp_cmp
    _ ≤ (1 / 4 : ℝ) * diagonalMainTerm X z := by linarith
    _ ≤ _ := hquarter_M.trans hrankin

/-- Parametric diagonal ratio bound: for fixed $\delta \in (0, 1)$ and
$\gamma < 1$ (generalizing $\gamma \in (0, 1)$ since $2/\delta \le C(N) \le (\log N)^\gamma$
eventually forces $\gamma > 0$), $T = N^{C(N)}$, and $X = T^{1 - 2\delta/3}$, for every
$\varepsilon > 0$ and all sufficiently large $N$,
$$\exp\Bigl((2 - \varepsilon) \sqrt{\frac{\log X}{\log\log X}}\Bigr) \le
  \frac{1}{N} \sum_{\substack{m, n \le N \\ a, b \le X \\ ma = nb}} r_X(a) r_X(b) \Big/
  \sum_{n \le X} r_X(n)^2.$$ -/
theorem diagonal_ratio_parametric_ge_exp
    {δ γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ1 : γ < 1)
    {C : ℕ → ℝ}
    (hC : ∀ᶠ N : ℕ in atTop, 2 / δ ≤ C N ∧ C N ≤ (Real.log (N : ℝ)) ^ γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let T : ℝ := (N : ℝ) ^ (C N)
      let X : ℝ := T ^ (1 - 2 * δ / 3)
      Real.exp ((2 - ε) * Real.sqrt (Real.log X / Real.log (Real.log X))) ≤
        ((1 / (N : ℝ)) *
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ∑ a ∈ Finset.Icc 1 ⌊X⌋₊, ∑ b ∈ Finset.Icc 1 ⌊X⌋₊,
              if m * a = n * b then resonatorCoeff X a * resonatorCoeff X b else 0) /
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (resonatorCoeff X n) ^ 2 := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (diagonal_ratio_ge_exp_of_lt hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_parametric_setup hδ0 hδ1 hγ1 hC X₀ 1)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hX_ge, hexp_lt⟩ := hN₀ N hN
  exact hX₀ _ hX_ge hexp_lt

end DiagonalRatio

/-! ### Main Theorem and Steinhaus Lower Bounds -/

section MainTheorems

/-- Attained extreme-value bound for multiplicative Dirichlet polynomials:
for fixed $\delta \in (0, 1)$, $\gamma < 1$, and $C(N)$ eventually in $[2/\delta, (\log N)^\gamma]$,
setting $T = N^{C(N)}$, for all sufficiently large $N$ and uniformly for all
$f \in \mathscr{F}$ (`steinhausFamily`), there exists $t \in [-T, T]$ with
$$\exp\Bigl(\sqrt{(1 - \delta) \frac{\log T}{\log\log T}}\Bigr) \le |D_{f, N}(t)|.$$ -/
theorem exists_mem_Icc_steinhaus_dirichletPoly_norm_ge
    {δ γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ1 : γ < 1)
    {C : ℕ → ℝ}
    (hC : ∀ᶠ N : ℕ in atTop, 2 / δ ≤ C N ∧ C N ≤ (Real.log (N : ℝ)) ^ γ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f ∈ steinhausFamily,
      let T : ℝ := (N : ℝ) ^ (C N)
      ∃ t ∈ Set.Icc (-T) T,
        Real.exp (Real.sqrt ((1 - δ) * (Real.log T / Real.log (Real.log T)))) ≤
          ‖multDirichletPoly f N t‖ := by
  let θ : ℝ := 1 - 2 * δ / 3
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  have h1δ_lt_θ : 1 - δ < θ := by dsimp [θ]; linarith
  let κ : ℝ := (1 - δ) / θ
  have hκ_pos : 0 < κ := div_pos (by linarith) hθ_pos
  have hκ_lt1 : κ < 1 := (div_lt_one hθ_pos).mpr h1δ_lt_θ
  have hsqrtκ_lt1 : Real.sqrt κ < 1 :=
    (Real.sqrt_lt_sqrt hκ_pos.le hκ_lt1).trans_eq Real.sqrt_one
  let c_s : ℝ := (1 + Real.sqrt κ) / 2
  have hc_gt : Real.sqrt κ < c_s := by dsimp [c_s]; linarith
  have hc_lt1 : c_s < 1 := by dsimp [c_s]; linarith
  let η : ℝ := 1 - c_s
  have hη_pos : 0 < 2 * η := by dsimp [η]; linarith
  obtain ⟨T₀, hT₀_ge1, C_M, hCM_pos, hM_ratio⟩ :=
    abs_momentTwo_div_momentOne_sub_diag_ratio_le hδ0 hδ1
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (diagonal_ratio_ge_exp_of_lt hη_pos)
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    (tendsto_sqrt_log_div_log_log_atTop.eventually_ge_atTop
      (Real.log 2 / (2 * (c_s - Real.sqrt κ))))
  obtain ⟨X₃, hX₃⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0)
  let X_req : ℝ := max 1 (max X₁ (max X₂ X₃))
  let T_req : ℝ := max T₀ (2 * C_M)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_parametric_setup hδ0 hδ1 hγ1 hC X_req T_req)
  refine ⟨N₀, fun N hN f hf ↦ ?_⟩
  dsimp only
  obtain ⟨hN1, _, _, _, hT_req, hT_pow, hT_ee, hX_req, hexp_lt⟩ := hN₀ N hN
  set T : ℝ := (N : ℝ) ^ (C N)
  set X : ℝ := T ^ θ
  have hT_pos : 0 < T := (Real.exp_pos (Real.exp 1)).trans hT_ee
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans hT_req
  have h2CM : 2 * C_M ≤ T := (le_max_right _ _).trans hT_req
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX_req
  have hX_ge1 : X₁ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX_req)
  have hX_ge2 : X₂ ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX_req))
  have hX_ge3 : X₃ ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX_req))
  have h_diag_ge := hX₁ X hX_ge1 hexp_lt
  have hs_ge := hX₂ X hX_ge2
  have hloglogX_pos : 0 < Real.log (Real.log X) := hX₃ X hX_ge3
  have hS_pos : 0 < ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (resonatorCoeff X n) ^ 2 :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_Icc_resonatorCoeff_sq hX1)
  have hmom := hM_ratio hf hN1 hT₀ hT_pow (resonatorCoeff X) (resonatorCoeff_nonneg X) hS_pos
  dsimp only at hmom
  obtain ⟨hm1_pos, hmom_err⟩ := hmom
  let a : ℕ → ℂ := fun n ↦ star (f n) * (resonatorCoeff X n : ℂ)
  obtain ⟨t, ht_mem, ht_ge⟩ :=
    exists_mem_Icc_sqrt_momentTwo_div_momentOne_le_norm f N a X hT_pos hm1_pos
  refine ⟨t, ht_mem, ?_⟩
  set sX : ℝ := Real.sqrt (Real.log X / Real.log (Real.log X))
  have hc_eq : (2 - 2 * η) = 2 * c_s := by dsimp [η]; ring
  rw [hc_eq] at h_diag_ge
  have h_diag_ge1 : 1 ≤ ((1 / (N : ℝ)) *
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
          if m * p = n * q then resonatorCoeff X p * resonatorCoeff X q else 0) /
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (resonatorCoeff X n) ^ 2 := by
    have h2cs_nn : 0 ≤ 2 * c_s * sX :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [Real.sqrt_nonneg κ])) (Real.sqrt_nonneg _)
    exact (Real.one_le_exp h2cs_nn).trans h_diag_ge
  have hCM_half : C_M / T ≤ 1 / 2 := (div_le_iff₀ hT_pos).mpr (by linarith)
  have h_ratio_lb : Real.exp (2 * c_s * sX) / 2 ≤ momentTwo f N a X T / momentOne a X T := by
    have h1 := (abs_sub_le_iff.mp hmom_err).2
    have h_half_le : Real.exp (2 * c_s * sX) / 2 ≤ ((1 / (N : ℝ)) *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
            if m * p = n * q then resonatorCoeff X p * resonatorCoeff X q else 0) /
        (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (resonatorCoeff X n) ^ 2) - 1 / 2 := by
      linarith [h_diag_ge, h_diag_ge1]
    linarith
  have hlog2_le : Real.log 2 ≤ 2 * (c_s - Real.sqrt κ) * sX := by
    have := (div_le_iff₀' (by positivity : 0 < 2 * (c_s - Real.sqrt κ))).mp hs_ge
    linarith
  have h_exp_half : Real.exp (2 * Real.sqrt κ * sX) ≤ Real.exp (2 * c_s * sX) / 2 := by
    have h2_eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    have hmul : 2 * Real.exp (2 * Real.sqrt κ * sX) ≤ Real.exp (2 * c_s * sX) := by
      conv_lhs => lhs; rw [h2_eq]
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    linarith
  have h_sqrt_lb :
      Real.exp (Real.sqrt κ * sX) ≤ Real.sqrt (momentTwo f N a X T / momentOne a X T) := by
    have h_sq_eq : Real.exp (2 * Real.sqrt κ * sX) = (Real.exp (Real.sqrt κ * sX)) ^ 2 := by
      rw [show 2 * Real.sqrt κ * sX = ((2 : ℕ) : ℝ) * (Real.sqrt κ * sX) by norm_num; ring,
        Real.exp_nat_mul]
    rw [← Real.sqrt_sq (Real.exp_pos (Real.sqrt κ * sX)).le, ← h_sq_eq]
    exact Real.sqrt_le_sqrt (h_exp_half.trans h_ratio_lb)
  have hlogT_gt1 : 1 < Real.log T :=
    (Real.one_lt_exp_iff.mpr one_pos).trans
      (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (Real.exp 1)) hT_ee)
  have hlogT_pos : 0 < Real.log T := zero_lt_one.trans hlogT_gt1
  have hloglogT_pos : 0 < Real.log (Real.log T) := Real.log_pos hlogT_gt1
  have hlogX_eq : Real.log X = θ * Real.log T := Real.log_rpow hT_pos θ
  have hloglogX_lt : Real.log (Real.log X) ≤ Real.log (Real.log T) := by
    rw [hlogX_eq, Real.log_mul hθ_pos.ne' hlogT_pos.ne']
    linarith [Real.log_neg hθ_pos hθ_lt1]
  have h_final_arg : (1 - δ) * (Real.log T / Real.log (Real.log T)) ≤ (Real.sqrt κ * sX) ^ 2 := by
    have hsX_sq : sX ^ 2 = Real.log X / Real.log (Real.log X) :=
      Real.sq_sqrt (div_nonneg (Real.log_nonneg hX1) hloglogX_pos.le)
    have h_quot : Real.log T / Real.log (Real.log T) ≤
        Real.log T / Real.log (Real.log X) :=
      div_le_div_of_nonneg_left hlogT_pos.le hloglogX_pos hloglogX_lt
    have hκθ_eq : κ * θ = 1 - δ := by dsimp [κ]; field_simp [hθ_pos.ne']
    rw [mul_pow, Real.sq_sqrt hκ_pos.le, hsX_sq]
    calc (1 - δ) * (Real.log T / Real.log (Real.log T))
        ≤ (1 - δ) * (Real.log T / Real.log (Real.log X)) :=
          mul_le_mul_of_nonneg_left h_quot (by linarith)
      _ = κ * (θ * Real.log T / Real.log (Real.log X)) := by rw [← hκθ_eq]; ring
      _ = κ * (Real.log X / Real.log (Real.log X)) := by congr 2; exact hlogX_eq.symm
  have h_exp_final : Real.exp (Real.sqrt ((1 - δ) * (Real.log T / Real.log (Real.log T)))) ≤
      Real.exp (Real.sqrt κ * sX) := by
    refine Real.exp_le_exp.mpr (Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _), h_final_arg⟩)
  exact h_exp_final.trans (h_sqrt_lb.trans ht_ge)

/-- Main theorem (`\label{thm: main}`, lines 117–121): for fixed $\delta \in (0, 1)$, $\gamma < 1$
(generalizing $\gamma \in (0, 1)$ since $2/\delta \le C(N) \le (\log N)^\gamma$ eventually forces
$\gamma > 0$), and $C(N)$ satisfying $2/\delta \le C(N) \le (\log N)^\gamma$ eventually, setting
$T = N^{C(N)}$, for all sufficiently large $N$ we have
$$\sup_{|t| \le T} |D_{f, N}(t)| \ge \exp\Bigl(\sqrt{(1 - \delta)
\frac{\log T}{\log\log T}}\Bigr),$$
uniformly for all $f \in \mathscr{F}$ (`steinhausFamily`). -/
theorem steinhaus_dirichletPoly_sup_ge
    {δ γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ1 : γ < 1)
    {C : ℕ → ℝ}
    (hC : ∀ᶠ N : ℕ in atTop, 2 / δ ≤ C N ∧ C N ≤ (Real.log (N : ℝ)) ^ γ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f ∈ steinhausFamily,
      let T : ℝ := (N : ℝ) ^ (C N)
      Real.exp (Real.sqrt ((1 - δ) * (Real.log T / Real.log (Real.log T)))) ≤
        sSup ((fun t : ℝ ↦ ‖multDirichletPoly f N t‖) '' Set.Icc (-T) T) := by
  obtain ⟨N₀, hN₀⟩ := exists_mem_Icc_steinhaus_dirichletPoly_norm_ge hδ0 hδ1 hγ1 hC
  refine ⟨N₀, fun N hN f hf ↦ ?_⟩
  obtain ⟨t, ht, hnorm⟩ := hN₀ N hN f hf
  have hbdd : BddAbove ((fun t : ℝ ↦ ‖multDirichletPoly f N t‖) '' Set.Icc (-((N : ℝ) ^ (C N)))
      ((N : ℝ) ^ (C N))) :=
    isCompact_Icc.bddAbove_image (continuous_multDirichletPoly f N).norm.continuousOn
  exact hnorm.trans (le_csSup hbdd (Set.mem_image_of_mem _ ht))

/-- Steinhaus $\log\log N$ extreme-value lower bound (lines 125–126): for fixed
$\delta, \gamma \in (0, 1)$ and $C(N)$ satisfying $2/\delta \le C(N) \le (\log N)^\gamma$
eventually, setting $T = N^{C(N)}$, for all sufficiently large $N$ and uniformly for all
$f \in \mathscr{F}$ (`steinhausFamily`),
$$\sup_{|t| \le N^{C(N)}} \Bigl|\frac{1}{\sqrt{N}} \sum_{n \le N} f(n) n^{it}\Bigr| \ge
  \exp\Bigl(\sqrt{(1 - \delta) \frac{\log T}{\log\log T}}\Bigr) \ge
  \exp\Bigl(\sqrt{\frac{1 - \delta}{1 + \gamma} \frac{C(N) \log N}{\log\log N}}\Bigr).$$ -/
theorem steinhaus_dirichletPoly_sup_ge_log_log
    {δ γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {C : ℕ → ℝ}
    (hC : ∀ᶠ N : ℕ in atTop, 2 / δ ≤ C N ∧ C N ≤ (Real.log (N : ℝ)) ^ γ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f ∈ steinhausFamily,
      let T : ℝ := (N : ℝ) ^ (C N)
      Real.exp (Real.sqrt (((1 - δ) / (1 + γ)) *
          (C N * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))))) ≤
        Real.exp (Real.sqrt ((1 - δ) * (Real.log T / Real.log (Real.log T)))) ∧
      Real.exp (Real.sqrt ((1 - δ) * (Real.log T / Real.log (Real.log T)))) ≤
        sSup ((fun t : ℝ ↦ ‖multDirichletPoly f N t‖) '' Set.Icc (-T) T) := by
  obtain ⟨N₁, hN₁⟩ := steinhaus_dirichletPoly_sup_ge hδ0 hδ1 hγ1 hC
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_parametric_setup hδ0 hδ1 hγ1 hC 1 1)
  refine ⟨max N₁ N₂, fun N hN f hf ↦ ?_⟩
  obtain ⟨_, hN_gt_e, hCN_lb, hCN_ub, _, _, _, _, _⟩ := hN₂ N ((le_max_right N₁ N₂).trans hN)
  have hCN1 : 1 ≤ C N := le_trans (by
    rw [le_div_iff₀ hδ0]; linarith) hCN_lb
  exact ⟨exp_sqrt_log_T_ge_exp_sqrt_log_N hδ1.le hγ0.le hN_gt_e hCN1 hCN_ub,
    hN₁ N ((le_max_left N₁ N₂).trans hN) f hf⟩

end MainTheorems

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness for `steinhaus_dirichletPoly_sup_ge` and
`steinhaus_dirichletPoly_sup_ge_log_log`: taking $\delta = 1 / 2$, $\gamma = 1 / 2$,
$C(N) = (\log N)^{1/2}$, and a genuinely non-real $f \in \mathscr{F}$ with $f(2) = i$, all main
theorem hypotheses hold jointly and yield both exponential lower bounds with strictly positive
$\log\log T$ and $\log\log N$. -/
theorem steinhaus_dirichletPoly_nonvacuity_witness :
    let δ : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let C : ℕ → ℝ := fun N ↦ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)
    0 < δ ∧ δ < 1 ∧ 0 < γ ∧ γ < 1 ∧
    (∀ᶠ N : ℕ in atTop, 2 / δ ≤ C N ∧ C N ≤ (Real.log (N : ℝ)) ^ γ) ∧
    ∃ f ∈ steinhausFamily, f 2 = Complex.I ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        let T : ℝ := (N : ℝ) ^ (C N)
        1 < Real.log T ∧ 0 < Real.log (Real.log T) ∧ 0 < Real.log (Real.log (N : ℝ)) ∧
        ∃ t ∈ Set.Icc (-T) T,
          Real.exp (Real.sqrt (((1 - δ) / (1 + γ)) *
              (C N * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))))) ≤
            ‖multDirichletPoly f N t‖ ∧
          Real.exp (Real.sqrt ((1 - δ) * (Real.log T / Real.log (Real.log T)))) ≤
            ‖multDirichletPoly f N t‖ := by
  let δ : ℝ := 1 / 2
  let γ : ℝ := 1 / 2
  let C : ℕ → ℝ := fun N ↦ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ < 1 := by norm_num [δ]
  have hγ0 : 0 < γ := by norm_num [γ]
  have hγ1 : γ < 1 := by norm_num [γ]
  have hC : ∀ᶠ N : ℕ in atTop, 2 / δ ≤ C N ∧ C N ≤ (Real.log (N : ℝ)) ^ γ := by
    have hlogN_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlogN_atTop.eventually_ge_atTop 16] with N h16
    refine ⟨?_, le_rfl⟩
    dsimp [C, δ]
    calc 2 / (1 / 2 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      _ ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  obtain ⟨f, hf, hf2⟩ := exists_nonreal_mem_steinhausFamily
  obtain ⟨N₁, hN₁⟩ := exists_mem_Icc_steinhaus_dirichletPoly_norm_ge hδ0 hδ1 hγ1 hC
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_parametric_setup hδ0 hδ1 hγ1 hC 1 1)
  refine ⟨hδ0, hδ1, hγ0, hγ1, hC, f, hf, hf2, max N₁ N₂, fun N hN ↦ ?_⟩
  obtain ⟨_, hN_gt_e, hCN_lb, hCN_ub, _, _, hT_ee, _, _⟩ := hN₂ N ((le_max_right N₁ N₂).trans hN)
  obtain ⟨t, ht_mem, ht_ge⟩ := hN₁ N ((le_max_left N₁ N₂).trans hN) f hf
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hN_gt_e
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hlogT_gt1 : 1 < Real.log ((N : ℝ) ^ (C N)) :=
    (Real.one_lt_exp_iff.mpr one_pos).trans
      (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (Real.exp 1)) hT_ee)
  have hloglogT_pos : 0 < Real.log (Real.log ((N : ℝ) ^ (C N))) := Real.log_pos hlogT_gt1
  have hCN1 : 1 ≤ C N := le_trans (by norm_num [δ]) hCN_lb
  have h_cmp := exp_sqrt_log_T_ge_exp_sqrt_log_N hδ1.le hγ0.le hN_gt_e hCN1 hCN_ub
  exact ⟨hlogT_gt1, hloglogT_pos, hloglogN_pos, t, ht_mem, h_cmp.trans ht_ge, ht_ge⟩

end NonVacuityWitness

end Papers.arxiv_2303_06739
