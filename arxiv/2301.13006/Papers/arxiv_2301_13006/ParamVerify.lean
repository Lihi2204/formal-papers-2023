module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yanxi Chen, Yu Huang, Yuejie Chi,
   H. Vincent Poor, Yuxin Chen, "Fast Computation of Optimal Transport via Entropy-Regularized
   Extragradient Methods", arXiv:2301.13006, https://arxiv.org/abs/2301.13006v2, DOI:
   https://doi.org/10.1137/23m1581443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13006.Algorithm

/-!
# Explicit Parameter Verification and Source-Errata Counterexamples

Formal verification under standard Lean axioms of the elementary exponential and logarithmic
bounds, explicit valid parameter
inequalities for `(C₁, C₂, C₃, C₄) = (60, 1 / 200, 1, 12)`, and Lean-verified counterexamples
documenting the parameter/formula errata in Li, Chen, Huang, Chi, Poor, and Chen,
*Fast Computation of Optimal Transport via Entropy-Regularized Extragradient Methods*
(`arXiv:2301.13006`):

1. **Elementary numerical exponential and logarithmic bounds**: rational bounds on `Real.exp 1`,
   `Real.log 2`, `ε * Real.log (1 / ε)`, `Real.log x`, and `1 - Real.exp (-S)`.
2. **Explicit verified parameter suite `(60, 1 / 200, 1, 12)`**: all 15 quantitative parameter
   inequalities required by the convergence analysis for all `n ≥ 2` and `0 < ε < 1`, plus the
   bundled helper `explicitParams_valid_of_ge_two`.
3. **Source-errata counterexamples**:
   - Failure of the constant choice `(124, 3 / 125, 1, 2)` (`main_result.tex:32-35`) in
     `analysis.tex:204` (`exists_remark_one_first_term_gt_sq_eps`);
   - Simultaneous failure of `analysis.tex:136` (`K_trunc ≤ 1`) and `analysis_part2.tex:192`
     at `(n, ε) = (2, 99 / 100)` (`exists_remark_one_tau0_ratio_lt_two_mul_B`);
   - Impossibility of jointly satisfying `analysis.tex:136`, `analysis.tex:486`, and
     `analysis_part2.tex:192` at `(n, ε) = (2, 99 / 100)` for any `(C₁, C₂, C₃)`
     (`not_exists_params_trunc_and_tau0_ratio`);
   - Unnormalized domain breakdown and `‖W‖ / η` scaling discrepancy in `main_result.tex:25`
     (`exists_main_result_tMax_threshold_counterexample`);
   - Row-marginal vs. column-marginal residual discrepancy in `analysis.tex:261–270` under all
     standing and local regularization bounds
     (`exists_regGame_saddle_rowSum_l1_ne_penalizedObj`).

## Main declarations

* `Papers.arxiv_2301_13006.exp_one_gt_eight_thirds`,
  `Papers.arxiv_2301_13006.two_thirds_lt_log_two`,
  `Papers.arxiv_2301_13006.mul_log_inv_le_three_eighths`,
  `Papers.arxiv_2301_13006.log_le_three_eighths_mul`,
  `Papers.arxiv_2301_13006.one_sub_exp_neg_ge`
* `Papers.arxiv_2301_13006.explicit_six_lt_sqrt_B`,
  `Papers.arxiv_2301_13006.explicit_eps_mul_sqrt_B_div_log_lt`,
  `Papers.arxiv_2301_13006.explicit_eps_mul_B_div_log_le`,
  `Papers.arxiv_2301_13006.explicit_eta_le_half`,
  `Papers.arxiv_2301_13006.explicit_C_eta_le`,
  `Papers.arxiv_2301_13006.explicit_S_lt`,
  `Papers.arxiv_2301_13006.explicit_S_le_log_two`,
  `Papers.arxiv_2301_13006.explicit_B_exp_le`,
  `Papers.arxiv_2301_13006.explicit_Madj_le`,
  `Papers.arxiv_2301_13006.explicit_geom_le`,
  `Papers.arxiv_2301_13006.explicit_Delta_nonneg`,
  `Papers.arxiv_2301_13006.explicit_tau0_mul_Delta_ge`,
  `Papers.arxiv_2301_13006.explicit_B_ge_init`,
  `Papers.arxiv_2301_13006.explicit_first_term_le`,
  `Papers.arxiv_2301_13006.explicit_second_term_le`,
  `Papers.arxiv_2301_13006.explicit_pinsker_le`,
  `Papers.arxiv_2301_13006.explicit_tauSum_le`,
  `Papers.arxiv_2301_13006.explicitParams_valid_of_ge_two`
* `Papers.arxiv_2301_13006.exists_remark_one_first_term_gt_sq_eps`,
  `Papers.arxiv_2301_13006.exists_remark_one_tau0_ratio_lt_two_mul_B`,
  `Papers.arxiv_2301_13006.not_exists_params_trunc_and_tau0_ratio`,
  `Papers.arxiv_2301_13006.exists_main_result_tMax_threshold_counterexample`,
  `Papers.arxiv_2301_13006.exists_regGame_saddle_rowSum_l1_ne_penalizedObj`

## Source correspondence

Anchored to `arXiv:2301.13006`:
* `algorithm.tex` (, , lines 565–595):
  `explicit_tauSum_le`.
* `analysis.tex` (, , lines 135–143,
  198–221, 235, 256–271, 486, 562, 575–576): `explicit_six_lt_sqrt_B`, `explicit_C_eta_le`,
  `explicit_S_le_log_two`, `explicit_B_exp_le`, `explicit_B_ge_init`, `explicit_first_term_le`,
  `explicit_second_term_le`, `explicit_pinsker_le`,
  `exists_regGame_saddle_rowSum_l1_ne_penalizedObj`.
* `analysis_part2.tex` (lines 25–34, 80–96, 135, 153–194):
  `explicit_eps_mul_sqrt_B_div_log_lt`, `explicit_eps_mul_B_div_log_le`,
  `explicit_eta_le_half`, `explicit_S_lt`, `explicit_Madj_le`, `explicit_geom_le`,
  `explicit_Delta_nonneg`, `explicit_tau0_mul_Delta_ge`, `explicitParams_valid_of_ge_two`.
* `main_result.tex` (lines 11–35): `exists_remark_one_first_term_gt_sq_eps`,
  `exists_main_result_tMax_threshold_counterexample`.

## Formalization Notes

* `main_result.tex`, lines 32–35, and `analysis.tex`, line 204:
  the constants `C₁ = 124, C₂ = 0.024, C₃ = 1, C₄ = 2` fail the initialization contraction
  estimate `(1 - η)^{t_max} (2 √B log n / C₂) ≤ ε²` at `n = 2, ε = 1 / 2`
  (`exists_remark_one_first_term_gt_sq_eps`). Replacing `(C₁, C₂, C₃, C₄)` by
  `(60, 1 / 200, 1, 12)` repairs all parameter inequalities unconditionally for `n ≥ 2` and
  `0 < ε < 1`.
* `analysis.tex`, line 136 (`K_trunc ≤ 1`), line 486
  (`15 C₂² / C₃ ≤ 1 / (40 e)`), and `analysis_part2.tex`, line 192 (`τ₀` ratio `> 2 B`):
  no constants `(C₁, C₂, C₃)` with `0 < C₃ ≤ 1` satisfy these three bounds simultaneously at
  `n = 2, ε = 99 / 100` (`not_exists_params_trunc_and_tau0_ratio`, and concrete failure of
  `(124, 3 / 125, 1)` in `exists_remark_one_tau0_ratio_lt_two_mul_B`). In
  `explicitParams_valid_of_ge_two`, `K_trunc = 4 / (15 C₂ √B)` enters directly in
  `(8 n + K_trunc) e^{-B} / η ≤ ε²` without assuming `K_trunc ≤ 1`, and `τ₀ Δ ≥ 2 B` is verified
  directly from `ε B / log n ≤ 95`.
* `main_result.tex`, lines 24–26: unnormalized `otParamB C₁ 2 ε`
  is negative for `‖W‖ = 100, ε = 50 < ‖W‖`, and even with normalized `ε / ‖W‖` in `otParam*`,
  for every tuple `C₁ > 0, C₂ > 0, C₃ ∈ (0, 1], C₄ > 0`, the threshold
  `C₄ (‖W‖ / η) log(n ‖W‖ / ε)` allows `tMax = 1` for sufficiently small `‖W‖` where `otPHat`
  fails `ε`-optimality (`exists_main_result_tMax_threshold_counterexample`).
* `analysis.tex`, lines 261–270:
  replaces `‖(P^{★,reg})ᵀ 1 - c‖₁` by `‖P^{★,reg} 1 - c‖₁`, which fails both the equality with
  `f(p^{★,reg}, μ̄^★)` and the upper bound `(1 / 2) ⟨W, P^★⟩ + ε / 4` under all standing and local
  regularization hypotheses (`exists_regGame_saddle_rowSum_l1_ne_penalizedObj`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2301_13006

/-! ### 1. Elementary exponential and logarithmic numerical bounds -/

section ElementaryNumericalBounds

private lemma exp_one_le_331_div_120 : Real.exp 1 ≤ 331 / 120 := by
  have hb := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : 0 < 5)
  have hsum : ∑ m ∈ Finset.range 5, (1 : ℝ) ^ m / m.factorial = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hsum, abs_of_pos zero_lt_one] at hb
  have hsub : Real.exp 1 - 65 / 24 ≤ (1 : ℝ) ^ 5 * ((5 : ℕ).succ / ((5 : ℕ).factorial * 5)) :=
    (abs_le.mp hb).2
  norm_num at hsub
  linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 :=
  exp_one_le_331_div_120.trans_lt (by norm_num)

/-- Lower bound `8 / 3 < Real.exp 1` from the 5-term Taylor partial sum of `Real.exp 1`. -/
theorem exp_one_gt_eight_thirds : (8 / 3 : ℝ) < Real.exp 1 := by
  have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
  have hsum : ∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / i.factorial = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hsum] at hs
  linarith

/-- Lower bound `2 / 3 < Real.log 2`, derived from `Real.exp 2 = (Real.exp 1) ^ 2 < 2 ^ 3`. -/
theorem two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [hsq]
    nlinarith [exp_one_le_331_div_120, Real.exp_pos 1]
  have hlt : (2 : ℝ) < Real.log ((2 : ℝ) ^ 3) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  rw [Real.log_pow] at hlt
  push_cast at hlt
  linarith

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
  have hsum : ∑ i ∈ Finset.range 3, (3 / 4 : ℝ) ^ i / i.factorial = 65 / 32 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hsum] at hs
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_of_lt_of_le (by norm_num) hs)

/-- Uniform upper bound `ε * Real.log (1 / ε) ≤ 3 / 8` for all `0 < ε`. -/
theorem mul_log_inv_le_three_eighths {ε : ℝ} (hε : 0 < ε) : ε * Real.log (1 / ε) ≤ 3 / 8 := by
  have hpos : 0 < (Real.exp 1 * ε)⁻¹ := inv_pos.mpr (mul_pos (Real.exp_pos 1) hε)
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_inv, Real.log_mul (Real.exp_ne_zero 1) hε.ne', Real.log_exp] at hlog
  have hinv_log : Real.log (1 / ε) ≤ (Real.exp 1 * ε)⁻¹ := by
    rw [one_div, Real.log_inv]; linarith
  have hmul : ε * Real.log (1 / ε) ≤ ε * (Real.exp 1 * ε)⁻¹ :=
    mul_le_mul_of_nonneg_left hinv_log hε.le
  have hcancel : ε * (Real.exp 1 * ε)⁻¹ = (Real.exp 1)⁻¹ := by
    field_simp [(Real.exp_pos 1).ne', hε.ne']
  have hexp_inv : (Real.exp 1)⁻¹ ≤ 3 / 8 := by
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [exp_one_gt_eight_thirds]
  exact hmul.trans (hcancel.le.trans hexp_inv)

/-- Linear upper bound `Real.log x ≤ (3 / 8) * x` for all `0 < x`. -/
theorem log_le_three_eighths_mul {x : ℝ} (hx : 0 < x) : Real.log x ≤ (3 / 8) * x := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_ne_zero 1), Real.log_exp] at hlog
  have hle : Real.log x ≤ (Real.exp 1)⁻¹ * x := by
    rw [inv_mul_eq_div]; linarith
  have hexp_inv : (Real.exp 1)⁻¹ ≤ 3 / 8 := by
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [exp_one_gt_eight_thirds]
  exact hle.trans (mul_le_mul_of_nonneg_right hexp_inv hx.le)

/-- Lower bound `S / 2 ≤ 1 - Real.exp (-S)` for `0 ≤ S ≤ 1`. -/
theorem one_sub_exp_neg_ge {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    S / 2 ≤ 1 - Real.exp (-S) := by
  have hexp : 1 + S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
  have hinv : Real.exp (-S) ≤ (1 + S)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp
  have hsub : S / (1 + S) ≤ 1 - Real.exp (-S) := by
    have h1 : S / (1 + S) = 1 - (1 + S)⁻¹ := by
      field_simp [show (1 + S) ≠ 0 by linarith]; ring
    linarith
  have hdiv : S / 2 ≤ S / (1 + S) :=
    div_le_div_of_nonneg_left hS0 (by linarith) (by linarith)
  exact hdiv.trans hsub

end ElementaryNumericalBounds

/-! ### 2. Verified parameter inequalities for `(60, 1 / 200, 1, 12)` -/

section ExplicitParameterVerification

private lemma explicit_two_thirds_lt_log_n {n : ℕ} (hn : 2 ≤ n) : (2 / 3 : ℝ) < Real.log n :=
  two_thirds_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma explicit_log_div_gt_two_thirds {n : ℕ} {ε : ℝ} (hn : 2 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) : (2 / 3 : ℝ) < Real.log ((n : ℝ) / ε) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hgt : (2 : ℝ) < (n : ℝ) / ε := (lt_div_iff₀ hε0).mpr (by nlinarith)
  exact two_thirds_lt_log_two.trans (Real.log_lt_log (by norm_num) hgt)

private lemma explicit_exp_neg_B_eq {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) :
    Real.exp (-otParamB 60 n ε) = (ε / (n : ℝ)) ^ 60 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [otParamB_def, Real.exp_neg,
    show (60 : ℝ) * Real.log ((n : ℝ) / ε) = ((60 : ℕ) : ℝ) * Real.log ((n : ℝ) / ε) by norm_num,
    Real.exp_nat_mul, Real.exp_log (div_pos hn_pos hε0), ← inv_pow, inv_div]

private lemma explicit_eps_pow_ten_mul_sqrt_B_le {n : ℕ} {ε : ℝ} (hn : 2 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε ^ 10 * Real.sqrt (otParamB 60 n ε) ≤ 6 * (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_div : Real.log ((n : ℝ) / ε) = Real.log n + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul hn_pos.ne' (one_div_pos.mpr hε0).ne']
  have hlogn_pos : 0 < Real.log n := (explicit_two_thirds_lt_log_n hn).trans' (by norm_num)
  have hloginv_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have heps20_le_one : ε ^ 20 ≤ 1 := pow_le_one₀ hε0.le hε1.le
  have heps20_le_eps : ε ^ 20 ≤ ε := by
    simpa [pow_one] using pow_le_pow_of_le_one hε0.le hε1.le (by omega : 1 ≤ 20)
  have hB_eq : otParamB 60 n ε = 60 * Real.log n + 60 * Real.log (1 / ε) := by
    rw [otParamB_def, hlog_div]; ring
  have hB_prod_le : ε ^ 20 * otParamB 60 n ε ≤ (6 * (n : ℝ)) ^ 2 := by
    have h1 : ε ^ 20 * (60 * Real.log n) ≤ 60 * Real.log n :=
      mul_le_of_le_one_left (by positivity) heps20_le_one
    have h2 : ε ^ 20 * (60 * Real.log (1 / ε)) ≤ 60 * (ε * Real.log (1 / ε)) := by
      have hmul := mul_le_mul_of_nonneg_right heps20_le_eps
        (by positivity : 0 ≤ 60 * Real.log (1 / ε))
      nlinarith
    have h3 := log_le_three_eighths_mul hn_pos
    have h4 := mul_log_inv_le_three_eighths hε0
    have hlin : 60 * ((3 / 8 : ℝ) * n) + 60 * (3 / 8 : ℝ) ≤ 36 * (n : ℝ) ^ 2 := by nlinarith
    rw [hB_eq, mul_add]
    nlinarith
  have hsq : ε ^ 10 * Real.sqrt (otParamB 60 n ε) = Real.sqrt (ε ^ 20 * otParamB 60 n ε) := by
    rw [Real.sqrt_mul (pow_nonneg hε0.le 20),
      show ε ^ 20 = (ε ^ 10) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hε0.le 10)]
  rw [hsq]
  exact (Real.sqrt_le_sqrt hB_prod_le).trans_eq (Real.sqrt_sq (by positivity))

/-- Lower bound `6 < Real.sqrt (otParamB 60 n ε)` for `2 ≤ n` and `0 < ε < 1`. -/
theorem explicit_six_lt_sqrt_B {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    6 < Real.sqrt (otParamB 60 n ε) := by
  have hlog := explicit_log_div_gt_two_thirds hn hε0 hε1
  have hB : (36 : ℝ) < otParamB 60 n ε := by rw [otParamB_def]; linarith
  rw [show (6 : ℝ) = Real.sqrt 36 by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) hB

/-- Bound `ε * Real.sqrt (otParamB 60 n ε) / Real.log n < 12` for `2 ≤ n` and `0 < ε < 1`. -/
theorem explicit_eps_mul_sqrt_B_div_log_lt {n : ℕ} {ε : ℝ} (hn : 2 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε * Real.sqrt (otParamB 60 n ε) / Real.log n < 12 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt := explicit_two_thirds_lt_log_n hn
  have hlogn_pos : 0 < Real.log n := lt_trans (by norm_num) hlogn_gt
  have hB_pos : 0 < otParamB 60 n ε :=
    otParamB_pos (by norm_num) hε0 (hε1.trans (by exact_mod_cast (by omega : 1 < n)))
  have hlog_div : Real.log ((n : ℝ) / ε) = Real.log n + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul hn_pos.ne' (one_div_pos.mpr hε0).ne']
  have heps_sq_log : ε ^ 2 * Real.log (1 / ε) ≤ 1 / 4 := by
    have hlog_inv : Real.log (1 / ε) ≤ 1 / ε - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hε0)
    have h1 : ε ^ 2 * Real.log (1 / ε) ≤ ε * (1 - ε) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_inv (sq_nonneg ε)
      have heq : ε ^ 2 * (1 / ε - 1) = ε * (1 - ε) := by field_simp [hε0.ne']
      linarith
    have h2 : ε * (1 - ε) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * ε - 1)]
    exact h1.trans h2
  have heps_sq_le : ε ^ 2 ≤ 1 := by nlinarith
  have hinv1 : (Real.log n)⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ hlogn_pos (by norm_num)]; linarith
  have hinv2 : (Real.log n ^ 2)⁻¹ < 9 / 4 := by
    rw [inv_lt_comm₀ (sq_pos_of_pos hlogn_pos) (by norm_num)]; nlinarith
  have hsq_eq : (ε * Real.sqrt (otParamB 60 n ε) / Real.log n) ^ 2 =
      60 * (ε ^ 2 * (Real.log n)⁻¹ + ε ^ 2 * Real.log (1 / ε) * (Real.log n ^ 2)⁻¹) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hB_pos.le, otParamB_def, hlog_div]
    field_simp [hlogn_pos.ne']
  have hterm1 : ε ^ 2 * (Real.log n)⁻¹ ≤ 3 / 2 :=
    (mul_le_mul heps_sq_le hinv1.le (inv_pos.mpr hlogn_pos).le zero_le_one).trans (by norm_num)
  have hterm2 : ε ^ 2 * Real.log (1 / ε) * (Real.log n ^ 2)⁻¹ ≤ (1 / 4) * (9 / 4) := by
    have hnn : 0 ≤ ε ^ 2 * Real.log (1 / ε) :=
      mul_nonneg (sq_nonneg ε) (Real.log_nonneg ((one_lt_div hε0).mpr hε1).le)
    exact mul_le_mul heps_sq_log hinv2.le (inv_pos.mpr (sq_pos_of_pos hlogn_pos)).le (by norm_num)
  have hsq_lt : (ε * Real.sqrt (otParamB 60 n ε) / Real.log n) ^ 2 < 12 ^ 2 := by
    rw [hsq_eq]; linarith
  have hnonneg : 0 ≤ ε * Real.sqrt (otParamB 60 n ε) / Real.log n := by positivity
  nlinarith

/-- Bound `ε * otParamB 60 n ε / Real.log n ≤ 95` for `2 ≤ n` and `0 < ε < 1`. -/
theorem explicit_eps_mul_B_div_log_le {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε * otParamB 60 n ε / Real.log n ≤ 95 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt := explicit_two_thirds_lt_log_n hn
  have hlogn_pos : 0 < Real.log n := lt_trans (by norm_num) hlogn_gt
  have hlog_div : Real.log ((n : ℝ) / ε) = Real.log n + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul hn_pos.ne' (one_div_pos.mpr hε0).ne']
  have hsplit : ε * otParamB 60 n ε / Real.log n =
      60 * (ε + (ε * Real.log (1 / ε)) / Real.log n) := by
    rw [otParamB_def, hlog_div]; field_simp [hlogn_pos.ne']
  have hdiv_le : ε * Real.log (1 / ε) / Real.log n ≤ (3 / 8) / (2 / 3) :=
    div_le_div₀ (by norm_num) (mul_log_inv_le_three_eighths hε0) (by norm_num) hlogn_gt.le
  rw [hsplit]
  linarith

/-- Bound `otParamEta 60 (1 / 200) n ε ≤ 1 / 2` for `2 ≤ n` and `0 < ε < 1`. -/
theorem explicit_eta_le_half {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    otParamEta 60 (1 / 200) n ε ≤ 1 / 2 := by
  have hsqrt := explicit_six_lt_sqrt_B hn hε0 hε1
  have hlogn := explicit_two_thirds_lt_log_n hn
  have hden : (4 : ℝ) < Real.sqrt (otParamB 60 n ε) * Real.log n := by nlinarith
  rw [otParamEta_def, div_le_iff₀ (by linarith)]
  nlinarith

/-- Verification of the dual-primal condition `15 * (1 / 200) ^ 2 / 1 ≤ 1 / (40 * e)`. -/
theorem explicit_C_eta_le : 15 * (1 / 200 : ℝ) ^ 2 / 1 ≤ 1 / (40 * Real.exp 1) := by
  have h1 : (1 / 120 : ℝ) ≤ 1 / (40 * Real.exp 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [exp_one_lt_three])
  linarith

/-- Strict bound `3 * otParamEtaPR + otParamEta * otParamB < 1 / 300` for `(60, 1 / 200)`. -/
theorem explicit_S_lt {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    3 * otParamEtaPR 60 (1 / 200) n ε +
      otParamEta 60 (1 / 200) n ε * otParamB 60 n ε < 1 / 300 := by
  have hB_pos : 0 < otParamB 60 n ε :=
    otParamB_pos (by norm_num) hε0 (hε1.trans (by exact_mod_cast (by omega : 1 < n)))
  have hsqrt := explicit_six_lt_sqrt_B hn hε0 hε1
  have hlogn_pos : 0 < Real.log n := lt_trans (by norm_num) (explicit_two_thirds_lt_log_n hn)
  have hterm1 : 3 * otParamEtaPR 60 (1 / 200) n ε < 1 / 400 := by
    rw [otParamEtaPR_def, mul_div_assoc', div_lt_iff₀ (by linarith)]
    linarith
  have hterm2_eq : otParamEta 60 (1 / 200) n ε * otParamB 60 n ε =
      (1 / 40000 : ℝ) * (ε * Real.sqrt (otParamB 60 n ε) / Real.log n) := by
    rw [otParamEta_def]
    have hsq : Real.sqrt (otParamB 60 n ε) * Real.sqrt (otParamB 60 n ε) = otParamB 60 n ε :=
      Real.mul_self_sqrt hB_pos.le
    field_simp [(Real.sqrt_pos.mpr hB_pos).ne', hlogn_pos.ne']
    rw [Real.sq_sqrt hB_pos.le]
    ring
  have hterm2 : otParamEta 60 (1 / 200) n ε * otParamB 60 n ε < 3 / 10000 := by
    rw [hterm2_eq]
    nlinarith [explicit_eps_mul_sqrt_B_div_log_lt hn hε0 hε1]
  linarith

/-- Step-factor upper bound `3 * otParamEtaPR + otParamEta * otParamB ≤ Real.log 2`. -/
theorem explicit_S_le_log_two {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    3 * otParamEtaPR 60 (1 / 200) n ε +
      otParamEta 60 (1 / 200) n ε * otParamB 60 n ε ≤ Real.log 2 :=
  (explicit_S_lt hn hε0 hε1).le.trans (by linarith [two_thirds_lt_log_two])

/-- Truncation exponential bound `2 * Real.exp (-otParamB 60 n ε) ≤ Real.exp 1 * (n : ℝ)⁻¹`. -/
theorem explicit_B_exp_le {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 * Real.exp (-otParamB 60 n ε) ≤ Real.exp 1 * (n : ℝ)⁻¹ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_le : 2 * Real.log n ≤ otParamB 60 n ε := by
    rw [otParamB_def]
    have h1 : Real.log n ≤ Real.log ((n : ℝ) / ε) :=
      Real.log_le_log hn_pos (le_div_iff₀ hε0 |>.mpr (by nlinarith))
    have hnn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    linarith
  have hexp_le : Real.exp (-otParamB 60 n ε) ≤ (2 * (n : ℝ))⁻¹ := by
    have h1 : Real.exp (-otParamB 60 n ε) ≤ Real.exp (-(2 * Real.log n)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(2 * Real.log n)) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    have h3 : ((n : ℝ) ^ 2)⁻¹ ≤ (2 * (n : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    exact h1.trans (h2.le.trans h3)
  have h2_le : 2 * Real.exp (-otParamB 60 n ε) ≤ (n : ℝ)⁻¹ := by
    calc 2 * Real.exp (-otParamB 60 n ε)
        ≤ 2 * (2 * (n : ℝ))⁻¹ := by linarith
      _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_eight_thirds]
  exact h2_le.trans (le_mul_of_one_le_left (inv_nonneg.mpr hn_pos.le) hexp1)

/-- Adjusted midpoint ratio bound `(1 + n * exp (-B)) * exp S ≤ exp (1 / 2)`. -/
theorem explicit_Madj_le {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 + (n : ℝ) * Real.exp (-otParamB 60 n ε)) *
      Real.exp (3 * otParamEtaPR 60 (1 / 200) n ε +
        otParamEta 60 (1 / 200) n ε * otParamB 60 n ε) ≤
      Real.exp (1 / 2) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_le : 10 * Real.log n ≤ otParamB 60 n ε := by
    rw [otParamB_def]
    have h1 : Real.log n ≤ Real.log ((n : ℝ) / ε) :=
      Real.log_le_log hn_pos ((le_div_iff₀ hε0).mpr (by nlinarith))
    have hnn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    linarith
  have hn_exp_le : (n : ℝ) * Real.exp (-otParamB 60 n ε) ≤ 1 / 100 := by
    have h1 : Real.exp (-otParamB 60 n ε) ≤ ((n : ℝ) ^ 10)⁻¹ := by
      have h := Real.exp_le_exp.mpr (show -otParamB 60 n ε ≤ -(10 * Real.log n) by linarith)
      have h2 : Real.exp (-(10 * Real.log n)) = ((n : ℝ) ^ 10)⁻¹ := by
        rw [Real.exp_neg, show (10 : ℝ) * Real.log n = ((10 : ℕ) : ℝ) * Real.log n by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
      exact h.trans_eq h2
    have h2 : (n : ℝ) * ((n : ℝ) ^ 10)⁻¹ = ((n : ℝ) ^ 9)⁻¹ := by
      rw [show (n : ℝ) ^ 10 = (n : ℝ) * (n : ℝ) ^ 9 by ring, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hn_pos.ne', one_mul]
    have h3 : ((n : ℝ) ^ 9)⁻¹ ≤ 1 / 100 := by
      rw [inv_le_comm₀ (pow_pos hn_pos 9) (by norm_num), one_div, inv_inv]
      calc (100 : ℝ) ≤ 2 ^ 9 := by norm_num
        _ ≤ (n : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hn2 9
    exact (mul_le_mul_of_nonneg_left h1 hn_pos.le).trans (h2.le.trans h3)
  have hS_lt := explicit_S_lt hn hε0 hε1
  have hexpS_le : Real.exp (3 * otParamEtaPR 60 (1 / 200) n ε +
      otParamEta 60 (1 / 200) n ε * otParamB 60 n ε) ≤ 300 / 299 := by
    set S := 3 * otParamEtaPR 60 (1 / 200) n ε + otParamEta 60 (1 / 200) n ε * otParamB 60 n ε
    have h1 : 1 - S ≤ Real.exp (-S) := by linarith [Real.add_one_le_exp (-S)]
    have h2 : Real.exp S ≤ (1 - S)⁻¹ := by
      rw [← inv_inv (Real.exp S), ← Real.exp_neg]
      exact inv_anti₀ (by linarith) h1
    have h3 : (1 - S)⁻¹ ≤ 300 / 299 := by
      rw [show (300 / 299 : ℝ) = (1 - 1 / 300 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by linarith) (by linarith)
    exact h2.trans h3
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hprod : (1 + (n : ℝ) * Real.exp (-otParamB 60 n ε)) *
      Real.exp (3 * otParamEtaPR 60 (1 / 200) n ε +
        otParamEta 60 (1 / 200) n ε * otParamB 60 n ε) ≤ (1 + 1 / 100) * (300 / 299) :=
    mul_le_mul (by linarith) hexpS_le (Real.exp_pos _).le (by norm_num)
  exact hprod.trans (by linarith)

/-- Geometric series tail bound `exp (-B) / (1 - exp (-S)) ≤ 2⁻¹ * n⁻¹` for `(60, 1 / 200)`. -/
theorem explicit_geom_le {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.exp (-otParamB 60 n ε) /
        (1 - Real.exp (-(3 * otParamEtaPR 60 (1 / 200) n ε +
          otParamEta 60 (1 / 200) n ε * otParamB 60 n ε))) ≤
      (2 : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnε : ε < n := hε1.trans (by linarith)
  have hB_pos : 0 < otParamB 60 n ε := otParamB_pos (by norm_num) hε0 hnε
  have hsqrt_pos : 0 < Real.sqrt (otParamB 60 n ε) := Real.sqrt_pos.mpr hB_pos
  have hη_pos : 0 < otParamEta 60 (1 / 200) n ε :=
    otParamEta_pos (by norm_num) (by norm_num) hn hε0 hnε
  have hηPR_pos : 0 < otParamEtaPR 60 (1 / 200) n ε :=
    otParamEtaPR_pos (by norm_num) (by norm_num) hε0 hnε
  set B := otParamB 60 n ε
  set S := 3 * otParamEtaPR 60 (1 / 200) n ε + otParamEta 60 (1 / 200) n ε * B
  have hS_pos : 0 < S := add_pos (by positivity) (mul_pos hη_pos hB_pos)
  have hS_lt := explicit_S_lt hn hε0 hε1
  have h1_sub_ge : 3 / (400 * Real.sqrt B) ≤ 1 - Real.exp (-S) := by
    have hge := one_sub_exp_neg_ge hS_pos.le (hS_lt.le.trans (by norm_num))
    have hpr : 3 * otParamEtaPR 60 (1 / 200) n ε = 3 / (200 * Real.sqrt B) := by
      rw [otParamEtaPR_def]; ring
    have hS_ge : 3 / (200 * Real.sqrt B) ≤ S := by
      rw [show S = 3 * otParamEtaPR 60 (1 / 200) n ε + otParamEta 60 (1 / 200) n ε * B from rfl,
        hpr]
      linarith [mul_pos hη_pos hB_pos]
    have hhalf : 3 / (400 * Real.sqrt B) ≤ S / 2 := by
      rw [show 3 / (400 * Real.sqrt B) = (3 / (200 * Real.sqrt B)) / 2 by ring]
      linarith
    exact hhalf.trans hge
  have hden_pos : 0 < 3 / (400 * Real.sqrt B) := by positivity
  have hdiv_le : Real.exp (-B) / (1 - Real.exp (-S)) ≤
      (400 / 3 : ℝ) * Real.sqrt B * Real.exp (-B) := by
    have h1 := div_le_div_of_nonneg_left (Real.exp_pos (-B)).le hden_pos h1_sub_ge
    have h2 : Real.exp (-B) / (3 / (400 * Real.sqrt B)) =
        (400 / 3 : ℝ) * Real.sqrt B * Real.exp (-B) := by
      field_simp
    exact h1.trans_eq h2
  set X : ℝ := (n : ℝ) / ε
  have hX_gt : 2 < X := (lt_div_iff₀ hε0).mpr (by nlinarith)
  have hn_le_X : (n : ℝ) ≤ X := (le_div_iff₀ hε0).mpr (by nlinarith)
  have hB_gt : 1 ≤ B := by nlinarith [explicit_six_lt_sqrt_B hn hε0 hε1, Real.sq_sqrt hB_pos.le]
  have hsqrtB_le_B : Real.sqrt B ≤ B := by nlinarith [Real.sq_sqrt hB_pos.le, hsqrt_pos]
  have hB_le_60X : B ≤ 60 * X := by
    rw [show B = 60 * Real.log X from otParamB_def 60 n ε]
    have hlog_le : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < X)]
    linarith
  have hexpB : Real.exp (-B) = (X ^ 60)⁻¹ := by
    simp only [B, X, explicit_exp_neg_B_eq hn hε0, inv_div, div_pow]
  have hprod_le : (n : ℝ) * ((400 / 3 : ℝ) * Real.sqrt B * Real.exp (-B)) ≤ 1 / 2 := by
    have hmul : (n : ℝ) * Real.sqrt B * Real.exp (-B) ≤ 60 * (X ^ 58)⁻¹ := by
      calc (n : ℝ) * Real.sqrt B * Real.exp (-B)
          ≤ X * (60 * X) * (X ^ 60)⁻¹ := by
            rw [← hexpB]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hn_le_X (hsqrtB_le_B.trans hB_le_60X) hsqrt_pos.le (by linarith))
              (Real.exp_pos (-B)).le
        _ = 60 * (X ^ 58)⁻¹ := by
            rw [show X ^ 60 = X * X * X ^ 58 by ring]
            field_simp [(by linarith : 0 < X).ne']
    have hX58 : (X ^ 58)⁻¹ ≤ (2 ^ 58)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hX_gt.le 58)
    calc (n : ℝ) * ((400 / 3 : ℝ) * Real.sqrt B * Real.exp (-B))
        = (400 / 3 : ℝ) * ((n : ℝ) * Real.sqrt B * Real.exp (-B)) := by ring
      _ ≤ (400 / 3 : ℝ) * (60 * (2 ^ 58)⁻¹) := by nlinarith
      _ ≤ 1 / 2 := by norm_num
  have hmain : (n : ℝ) * (Real.exp (-B) / (1 - Real.exp (-S))) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hdiv_le hn_pos.le).trans hprod_le
  rw [le_mul_inv_iff₀ hn_pos]
  linarith

/-- Nonnegativity of the dual drift `Δ = 30 * (1 / 200) * √B - η * B` for `2 ≤ n, 0 < ε < 1`. -/
theorem explicit_Delta_nonneg {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 ≤ 30 * (1 / 200 : ℝ) * Real.sqrt (otParamB 60 n ε) -
      otParamEta 60 (1 / 200) n ε * otParamB 60 n ε := by
  have hsqrt := explicit_six_lt_sqrt_B hn hε0 hε1
  have hnε : ε < n := hε1.trans (by exact_mod_cast (by omega : 1 < n))
  have hηPR_pos := otParamEtaPR_pos (C₁ := 60) (C₂ := 1 / 200) (by norm_num) (by norm_num) hε0 hnε
  have hS_lt := explicit_S_lt hn hε0 hε1
  linarith

/-- Saturation window bound `2 * B ≤ τ₀ * Δ` for `τ₀ = Nat.floor (1 / (4 * S))`. -/
theorem explicit_tau0_mul_Delta_ge {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 * otParamB 60 n ε ≤
      (Nat.floor (1 / (4 * (3 * otParamEtaPR 60 (1 / 200) n ε +
          otParamEta 60 (1 / 200) n ε * otParamB 60 n ε))) : ℝ) *
        (30 * (1 / 200 : ℝ) * Real.sqrt (otParamB 60 n ε) -
          otParamEta 60 (1 / 200) n ε * otParamB 60 n ε) := by
  have hnε : ε < n := hε1.trans (by exact_mod_cast (by omega : 1 < n))
  have hB_pos := otParamB_pos (C₁ := 60) (by norm_num) hε0 hnε
  have hsqrt_pos := Real.sqrt_pos.mpr hB_pos
  have hη_pos := otParamEta_pos (C₁ := 60) (C₂ := 1 / 200) (by norm_num) (by norm_num) hn hε0 hnε
  have hηPR_pos := otParamEtaPR_pos (C₁ := 60) (C₂ := 1 / 200) (by norm_num) (by norm_num) hε0 hnε
  set B := otParamB 60 n ε
  set η := otParamEta 60 (1 / 200) n ε
  set ηPR := otParamEtaPR 60 (1 / 200) n ε
  set S := 3 * ηPR + η * B
  set Δ := 30 * (1 / 200 : ℝ) * Real.sqrt B - η * B
  set τ₀ := Nat.floor (1 / (4 * S))
  have hS_pos : 0 < S := add_pos (by positivity) (mul_pos hη_pos hB_pos)
  have hS_lt : S < 1 / 300 := explicit_S_lt hn hε0 hε1
  have h75 : (75 : ℝ) < 1 / (4 * S) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hτ₀_gt : 1 / ((41 / 10 : ℝ) * S) ≤ (τ₀ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (1 / (4 * S))
    have h1 : (74 / 75 : ℝ) * (1 / (4 * S)) ≤ 1 / (4 * S) - 1 := by linarith
    have h2 : 1 / ((41 / 10 : ℝ) * S) ≤ (74 / 75 : ℝ) * (1 / (4 * S)) := by
      have hconst : (10 / 41 : ℝ) ≤ 74 / 300 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hconst (inv_pos.mpr hS_pos).le
      have hL : 1 / ((41 / 10 : ℝ) * S) = (10 / 41 : ℝ) * S⁻¹ := by field_simp [hS_pos.ne']
      have hR : (74 / 300 : ℝ) * S⁻¹ = (74 / 75 : ℝ) * (1 / (4 * S)) := by
        field_simp [hS_pos.ne']; ring
      linarith
    linarith
  have hτ₀S_ge : (1 : ℝ) ≤ (τ₀ : ℝ) * ((41 / 10 : ℝ) * S) :=
    (div_le_iff₀ (by positivity)).mp hτ₀_gt
  have hlogn_gt := explicit_two_thirds_lt_log_n hn
  have hlogn_pos : 0 < Real.log n := lt_trans (by norm_num) hlogn_gt
  have heps_div_log : ε / Real.log n ≤ 3 / 2 := by
    rw [div_le_iff₀ hlogn_pos]; nlinarith
  have heps_B_div_log : ε * B / Real.log n ≤ 95 := explicit_eps_mul_B_div_log_le hn hε0 hε1
  have hηB_sq : η * B ^ 2 = (1 / 200 : ℝ) ^ 2 * Real.sqrt B * (ε * B / Real.log n) := by
    have hη_eq : η = (1 / 200 : ℝ) ^ 2 * ε / (Real.sqrt B * Real.log n) :=
      otParamEta_def 60 (1 / 200) n ε
    rw [hη_eq]
    have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
    calc ((1 / 200 : ℝ) ^ 2 * ε / (Real.sqrt B * Real.log n)) * B ^ 2
        = ((1 / 200 : ℝ) ^ 2 * ε / (Real.sqrt B * Real.log n)) * (Real.sqrt B ^ 2 * B) := by
          rw [hsq]; ring
      _ = (1 / 200 : ℝ) ^ 2 * Real.sqrt B * (ε * B / Real.log n) := by
          field_simp [hsqrt_pos.ne', hlogn_pos.ne']
  have hηB : η * B = (1 / 200 : ℝ) ^ 2 * Real.sqrt B * (ε / Real.log n) := by
    have hη_eq : η = (1 / 200 : ℝ) ^ 2 * ε / (Real.sqrt B * Real.log n) :=
      otParamEta_def 60 (1 / 200) n ε
    rw [hη_eq]
    have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
    calc ((1 / 200 : ℝ) ^ 2 * ε / (Real.sqrt B * Real.log n)) * B
        = ((1 / 200 : ℝ) ^ 2 * ε / (Real.sqrt B * Real.log n)) * Real.sqrt B ^ 2 := by
          rw [hsq]
      _ = (1 / 200 : ℝ) ^ 2 * Real.sqrt B * (ε / Real.log n) := by
          field_simp [hsqrt_pos.ne', hlogn_pos.ne']
  have hPR_B : ηPR * B = (1 / 200 : ℝ) * Real.sqrt B := by
    have hpr_eq : ηPR = (1 / 200 : ℝ) / Real.sqrt B := otParamEtaPR_def 60 (1 / 200) n ε
    rw [hpr_eq]
    have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
    calc ((1 / 200 : ℝ) / Real.sqrt B) * B = ((1 / 200 : ℝ) / Real.sqrt B) * Real.sqrt B ^ 2 := by
          rw [hsq]
      _ = (1 / 200 : ℝ) * Real.sqrt B := by field_simp [hsqrt_pos.ne']
  have hΔ_ge : (41 / 5 : ℝ) * S * B ≤ Δ := by
    have hdiff : Δ - (41 / 5 : ℝ) * S * B = (1 / 200 : ℝ) * Real.sqrt B *
        ((27 / 5 : ℝ) -
          (1 / 200 : ℝ) * ((41 / 5 : ℝ) * (ε * B / Real.log n) + ε / Real.log n)) := by
      have hSB : S * B = 3 * (ηPR * B) + η * B ^ 2 := by simp only [S]; ring
      simp only [Δ]
      rw [show (41 / 5 : ℝ) * S * B = (41 / 5 : ℝ) * (S * B) by ring, hSB, hPR_B, hηB_sq, hηB]
      ring
    have hinner : 0 ≤ (27 / 5 : ℝ) -
        (1 / 200 : ℝ) * ((41 / 5 : ℝ) * (ε * B / Real.log n) + ε / Real.log n) := by linarith
    have hpos_diff : 0 ≤ Δ - (41 / 5 : ℝ) * S * B := by
      rw [hdiff]; exact mul_nonneg (by positivity) hinner
    linarith
  have hτ₀_nn : (0 : ℝ) ≤ τ₀ := Nat.cast_nonneg _
  have hstep1 : 2 * B ≤ 2 * B * ((τ₀ : ℝ) * ((41 / 10 : ℝ) * S)) :=
    le_mul_of_one_le_right (by positivity) hτ₀S_ge
  have hstep2 : 2 * B * ((τ₀ : ℝ) * ((41 / 10 : ℝ) * S)) = (τ₀ : ℝ) * ((41 / 5 : ℝ) * S * B) := by
    ring
  have hstep3 : (τ₀ : ℝ) * ((41 / 5 : ℝ) * S * B) ≤ (τ₀ : ℝ) * Δ :=
    mul_le_mul_of_nonneg_left hΔ_ge hτ₀_nn
  exact hstep1.trans (hstep2.le.trans hstep3)

/-- Initialization threshold bound `2 / 15 ≤ otParamB 60 n ε` for `2 ≤ n` and `0 < ε < 1`. -/
theorem explicit_B_ge_init {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 / 15 ≤ otParamB 60 n ε := by
  have hsqrt := explicit_six_lt_sqrt_B hn hε0 hε1
  have hB_pos := otParamB_pos (C₁ := 60) (by norm_num) hε0
    (hε1.trans (by exact_mod_cast (by omega : 1 < n)))
  nlinarith [Real.sq_sqrt hB_pos.le]

/-- First KL contraction term bound `exp (-12 * log (n / ε)) * (2 * √B * log n / C₂) ≤ ε ^ 2`. -/
theorem explicit_first_term_le {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.exp (-12 * Real.log ((n : ℝ) / ε)) *
        (2 * Real.sqrt (otParamB 60 n ε) * Real.log n / (1 / 200)) ≤ ε ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hexp : Real.exp (-12 * Real.log ((n : ℝ) / ε)) = ε ^ 12 / (n : ℝ) ^ 12 := by
    rw [show (-12 : ℝ) * Real.log ((n : ℝ) / ε) =
        -(((12 : ℕ) : ℝ) * Real.log ((n : ℝ) / ε)) by norm_num,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (div_pos hn_pos hε0), ← inv_pow, inv_div,
      div_pow]
  have hmul_le : 400 * (ε ^ 10 * Real.sqrt (otParamB 60 n ε)) * Real.log n ≤ (n : ℝ) ^ 12 := by
    have h1 := explicit_eps_pow_ten_mul_sqrt_B_le hn hε0 hε1
    have h2 := log_le_three_eighths_mul hn_pos
    have h3 : 400 * (6 * (n : ℝ)) * ((3 / 8 : ℝ) * n) = 900 * (n : ℝ) ^ 2 := by ring
    have h4 : (900 : ℝ) ≤ (n : ℝ) ^ 10 := by
      calc (900 : ℝ) ≤ 2 ^ 10 := by norm_num
        _ ≤ (n : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hn2 10
    have hlogn_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    calc 400 * (ε ^ 10 * Real.sqrt (otParamB 60 n ε)) * Real.log n
        ≤ 400 * (6 * (n : ℝ)) * ((3 / 8 : ℝ) * n) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 hlogn_nn (by positivity)
      _ = 900 * (n : ℝ) ^ 2 := h3
      _ ≤ (n : ℝ) ^ 10 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = (n : ℝ) ^ 12 := by ring
  rw [hexp, show 2 * Real.sqrt (otParamB 60 n ε) * Real.log n / (1 / 200 : ℝ) =
      400 * Real.sqrt (otParamB 60 n ε) * Real.log n by ring]
  calc (ε ^ 12 / (n : ℝ) ^ 12) * (400 * Real.sqrt (otParamB 60 n ε) * Real.log n)
      = ε ^ 2 * ((400 * (ε ^ 10 * Real.sqrt (otParamB 60 n ε)) * Real.log n) / (n : ℝ) ^ 12) := by
        ring
    _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (pow_pos hn_pos 12)).mpr hmul_le) (sq_nonneg ε)
    _ = ε ^ 2 := mul_one _

/-- Second KL error term bound `(8 * n + K) * exp (-B) / η ≤ ε ^ 2` for `(60, 1 / 200, 1)`. -/
theorem explicit_second_term_le {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (8 * (n : ℝ) + 2 * (1 + 1) / (15 * (1 / 200) * Real.sqrt (otParamB 60 n ε))) *
        Real.exp (-otParamB 60 n ε) / otParamEta 60 (1 / 200) n ε ≤ ε ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt := explicit_six_lt_sqrt_B hn hε0 hε1
  have hlogn_pos : 0 < Real.log n := lt_trans (by norm_num) (explicit_two_thirds_lt_log_n hn)
  have hK_lt : 2 * (1 + 1) / (15 * (1 / 200 : ℝ) * Real.sqrt (otParamB 60 n ε)) < 9 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have h8n_le : 8 * (n : ℝ) + 2 * (1 + 1) / (15 * (1 / 200 : ℝ) * Real.sqrt (otParamB 60 n ε)) ≤
      13 * (n : ℝ) := by linarith
  have heps57_le : ε ^ 57 ≤ ε ^ 10 :=
    pow_le_pow_of_le_one hε0.le hε1.le (by omega : 10 ≤ 57)
  have hnum_le : 520000 * (ε ^ 57 * Real.sqrt (otParamB 60 n ε) * Real.log n) ≤
      (n : ℝ) ^ 59 := by
    have h1 : ε ^ 57 * Real.sqrt (otParamB 60 n ε) ≤ 6 * (n : ℝ) :=
      (mul_le_mul_of_nonneg_right heps57_le (Real.sqrt_nonneg _)).trans
        (explicit_eps_pow_ten_mul_sqrt_B_le hn hε0 hε1)
    have h2 := log_le_three_eighths_mul hn_pos
    have h3 : 520000 * (6 * (n : ℝ)) * ((3 / 8 : ℝ) * n) = 1170000 * (n : ℝ) ^ 2 := by ring
    have h4 : (1170000 : ℝ) ≤ (n : ℝ) ^ 57 := by
      calc (1170000 : ℝ) ≤ 2 ^ 21 := by norm_num
        _ ≤ 2 ^ 57 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (n : ℝ) ^ 57 := pow_le_pow_left₀ (by norm_num) hn2 57
    calc 520000 * (ε ^ 57 * Real.sqrt (otParamB 60 n ε) * Real.log n)
        ≤ 520000 * (6 * (n : ℝ)) * ((3 / 8 : ℝ) * n) := by
          rw [← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 hlogn_pos.le
            (by positivity)
      _ = 1170000 * (n : ℝ) ^ 2 := h3
      _ ≤ (n : ℝ) ^ 57 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = (n : ℝ) ^ 59 := by ring
  have hfac_pos : 0 ≤ Real.exp (-otParamB 60 n ε) / otParamEta 60 (1 / 200) n ε :=
    div_nonneg (Real.exp_pos _).le
      (otParamEta_pos (C₁ := 60) (C₂ := 1 / 200) (by norm_num) (by norm_num) hn hε0
        (hε1.trans (by linarith))).le
  have hstep1 := mul_le_mul_of_nonneg_right h8n_le hfac_pos
  have heq : 13 * (n : ℝ) * (Real.exp (-otParamB 60 n ε) / otParamEta 60 (1 / 200) n ε) =
      ε ^ 2 * (520000 * (ε ^ 57 * Real.sqrt (otParamB 60 n ε) * Real.log n) / (n : ℝ) ^ 59) := by
    rw [explicit_exp_neg_B_eq hn hε0, otParamEta_def]
    field_simp [hε0.ne', hn_pos.ne']
    ring
  calc (8 * (n : ℝ) + 2 * (1 + 1) / (15 * (1 / 200 : ℝ) * Real.sqrt (otParamB 60 n ε))) *
        Real.exp (-otParamB 60 n ε) / otParamEta 60 (1 / 200) n ε
      = (8 * (n : ℝ) + 2 * (1 + 1) / (15 * (1 / 200 : ℝ) * Real.sqrt (otParamB 60 n ε))) *
          (Real.exp (-otParamB 60 n ε) / otParamEta 60 (1 / 200) n ε) := by ring
    _ ≤ 13 * (n : ℝ) * (Real.exp (-otParamB 60 n ε) / otParamEta 60 (1 / 200) n ε) := hstep1
    _ = ε ^ 2 * (520000 * (ε ^ 57 * Real.sqrt (otParamB 60 n ε) * Real.log n) / (n : ℝ) ^ 59) :=
        heq
    _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (pow_pos hn_pos 59)).mpr hnum_le) (sq_nonneg ε)
    _ = ε ^ 2 := mul_one _

/-- Pinsker constant bound `144 * (1 / 200) ≤ Real.sqrt (otParamB 60 n ε)`. -/
theorem explicit_pinsker_le {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    144 * (1 / 200 : ℝ) ≤ Real.sqrt (otParamB 60 n ε) :=
  (by norm_num : (144 * (1 / 200 : ℝ)) ≤ 6).trans (explicit_six_lt_sqrt_B hn hε0 hε1).le

/-- Regularization parameter sum bound `4 * (1 / 200) / (15 * 60) + (1 / 200) ≤ 1 / 4`. -/
theorem explicit_tauSum_le : 4 * (1 / 200 : ℝ) / (15 * 60) + (1 / 200 : ℝ) ≤ 1 / 4 := by
  norm_num

/-- Combined parameter validity bundle for `(C₁, C₂, C₃, C₄) = (60, 1 / 200, 1, 12)` whenever
`2 ≤ n` and `0 < ε < 1`. -/
theorem explicitParams_valid_of_ge_two {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < otParamB 60 n ε ∧
    2 / 15 ≤ otParamB 60 n ε ∧
    6 < Real.sqrt (otParamB 60 n ε) ∧
    0 < otParamEta 60 (1 / 200) n ε ∧
    otParamEta 60 (1 / 200) n ε ≤ 1 / 2 ∧
    0 < otParamEtaPR 60 (1 / 200) n ε ∧
    0 < 3 * otParamEtaPR 60 (1 / 200) n ε + otParamEta 60 (1 / 200) n ε * otParamB 60 n ε ∧
    3 * otParamEtaPR 60 (1 / 200) n ε + otParamEta 60 (1 / 200) n ε * otParamB 60 n ε ≤
      Real.log 2 ∧
    15 * (1 / 200 : ℝ) ^ 2 / 1 ≤ 1 / (40 * Real.exp 1) ∧
    2 * Real.exp (-otParamB 60 n ε) ≤ Real.exp 1 * (n : ℝ)⁻¹ ∧
    (1 + (n : ℝ) * Real.exp (-otParamB 60 n ε)) *
        Real.exp (3 * otParamEtaPR 60 (1 / 200) n ε +
          otParamEta 60 (1 / 200) n ε * otParamB 60 n ε) ≤
      Real.exp (1 / 2) ∧
    Real.exp (-otParamB 60 n ε) /
        (1 - Real.exp (-(3 * otParamEtaPR 60 (1 / 200) n ε +
          otParamEta 60 (1 / 200) n ε * otParamB 60 n ε))) ≤
      (2 : ℝ)⁻¹ * (n : ℝ)⁻¹ ∧
    0 ≤ 30 * (1 / 200 : ℝ) * Real.sqrt (otParamB 60 n ε) -
      otParamEta 60 (1 / 200) n ε * otParamB 60 n ε ∧
    (Nat.floor (1 / (4 * (3 * otParamEtaPR 60 (1 / 200) n ε +
        otParamEta 60 (1 / 200) n ε * otParamB 60 n ε))) : ℝ) *
        (3 * otParamEtaPR 60 (1 / 200) n ε + otParamEta 60 (1 / 200) n ε * otParamB 60 n ε) ≤
      1 / 2 ∧
    2 * otParamB 60 n ε ≤
      (Nat.floor (1 / (4 * (3 * otParamEtaPR 60 (1 / 200) n ε +
          otParamEta 60 (1 / 200) n ε * otParamB 60 n ε))) : ℝ) *
        (30 * (1 / 200 : ℝ) * Real.sqrt (otParamB 60 n ε) -
          otParamEta 60 (1 / 200) n ε * otParamB 60 n ε) ∧
    Real.exp (-12 * Real.log ((n : ℝ) / ε)) *
        (2 * Real.sqrt (otParamB 60 n ε) * Real.log n / (1 / 200)) ≤ ε ^ 2 ∧
    (8 * (n : ℝ) + 2 * (1 + 1) / (15 * (1 / 200) * Real.sqrt (otParamB 60 n ε))) *
        Real.exp (-otParamB 60 n ε) / otParamEta 60 (1 / 200) n ε ≤ ε ^ 2 ∧
    144 * (1 / 200 : ℝ) ≤ Real.sqrt (otParamB 60 n ε) ∧
    4 * (1 / 200 : ℝ) / (15 * 60) + (1 / 200 : ℝ) ≤ 1 / 4 := by
  have hnε : ε < n := hε1.trans (by exact_mod_cast (by omega : 1 < n))
  have hB_pos : 0 < otParamB 60 n ε := otParamB_pos (by norm_num) hε0 hnε
  have hη_pos : 0 < otParamEta 60 (1 / 200) n ε :=
    otParamEta_pos (by norm_num) (by norm_num) hn hε0 hnε
  have hηPR_pos : 0 < otParamEtaPR 60 (1 / 200) n ε :=
    otParamEtaPR_pos (by norm_num) (by norm_num) hε0 hnε
  have hS_pos : 0 < 3 * otParamEtaPR 60 (1 / 200) n ε +
      otParamEta 60 (1 / 200) n ε * otParamB 60 n ε :=
    add_pos (by positivity) (mul_pos hη_pos hB_pos)
  have hτ₀S : (Nat.floor (1 / (4 * (3 * otParamEtaPR 60 (1 / 200) n ε +
        otParamEta 60 (1 / 200) n ε * otParamB 60 n ε))) : ℝ) *
      (3 * otParamEtaPR 60 (1 / 200) n ε + otParamEta 60 (1 / 200) n ε * otParamB 60 n ε) ≤
      1 / 2 := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ 1 / (4 * (3 * otParamEtaPR 60 (1 / 200) n ε +
      otParamEta 60 (1 / 200) n ε * otParamB 60 n ε)))
    have hmul := mul_le_mul_of_nonneg_right hfl hS_pos.le
    have heq : 1 / (4 * (3 * otParamEtaPR 60 (1 / 200) n ε +
        otParamEta 60 (1 / 200) n ε * otParamB 60 n ε)) *
        (3 * otParamEtaPR 60 (1 / 200) n ε + otParamEta 60 (1 / 200) n ε * otParamB 60 n ε) =
        1 / 4 := by
      field_simp [hS_pos.ne']
    linarith
  exact ⟨hB_pos, explicit_B_ge_init hn hε0 hε1, explicit_six_lt_sqrt_B hn hε0 hε1,
    hη_pos, explicit_eta_le_half hn hε0 hε1, hηPR_pos, hS_pos,
    explicit_S_le_log_two hn hε0 hε1, explicit_C_eta_le, explicit_B_exp_le hn hε0 hε1,
    explicit_Madj_le hn hε0 hε1, explicit_geom_le hn hε0 hε1,
    explicit_Delta_nonneg hn hε0 hε1, hτ₀S, explicit_tau0_mul_Delta_ge hn hε0 hε1,
    explicit_first_term_le hn hε0 hε1, explicit_second_term_le hn hε0 hε1,
    explicit_pinsker_le hn hε0 hε1, explicit_tauSum_le⟩

end ExplicitParameterVerification

/-! ### 3. Compiling source-errata counterexamples -/

section SourceErrataCounterexamples

/-- Counterexample refuting the paper's `C₄ = 2` initialization bound at `(124, 3 / 125, 1, 2)`:
for `n = 2` and `ε = 1 / 2`, all side conditions on `η, C₁, C₂, C₃` hold, yet
`(1 - η) ^ tMax * (2 * Real.sqrt B * Real.log n / C₂) > ε ^ 2` for
`tMax = Nat.ceil (C₄ / η * Real.log (n / ε))`. -/
theorem exists_remark_one_first_term_gt_sq_eps :
    ∃ (n : ℕ) (ε C₁ C₂ C₃ C₄ : ℝ),
      2 ≤ n ∧ 0 < ε ∧ ε < 1 ∧
      C₁ = 124 ∧ C₂ = 3 / 125 ∧ C₃ = 1 ∧ C₄ = 2 ∧
      0 < otParamEta C₁ C₂ n ε ∧ otParamEta C₁ C₂ n ε ≤ 1 / 2 ∧
      15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1) ∧
      4 * C₂ / (15 * C₁) + C₂ ≤ 1 / 4 ∧
      let tMax := Nat.ceil (C₄ / otParamEta C₁ C₂ n ε * Real.log ((n : ℝ) / ε))
      ε ^ 2 < (1 - otParamEta C₁ C₂ n ε) ^ tMax *
        (2 * Real.sqrt (otParamB C₁ n ε) * Real.log n / C₂) := by
  let ε : ℝ := 1 / 2; let C₁ : ℝ := 124; let C₂ : ℝ := 3 / 125
  let C₃ : ℝ := 1; let C₄ : ℝ := 2
  set B := otParamB C₁ 2 ε
  set η := otParamEta C₁ C₂ 2 ε
  set tMax := Nat.ceil (C₄ / η * Real.log ((2 : ℝ) / ε))
  have hlog2 := two_thirds_lt_log_two
  have hlog4 : Real.log ((2 : ℝ) / ε) = 2 * Real.log 2 := by
    rw [show (2 : ℝ) / ε = (2 : ℝ) ^ 2 by norm_num [ε], Real.log_pow]
    norm_num
  have hB_gt : (144 : ℝ) < B := by
    rw [show B = C₁ * Real.log ((2 : ℝ) / ε) from otParamB_def C₁ 2 ε, hlog4]
    norm_num [C₁]; linarith
  have hsqrtB_gt : (12 : ℝ) < Real.sqrt B := by
    rw [show (12 : ℝ) = Real.sqrt 144 by
      rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) hB_gt
  have hη_pos : 0 < η :=
    otParamEta_pos (by norm_num [C₁]) (by norm_num [C₂]) le_rfl (by norm_num [ε]) (by norm_num [ε])
  have hη_lt : η < 1 / 1000 := by
    rw [show η = C₂ ^ 2 * ε / (Real.sqrt B * Real.log 2) from otParamEta_def C₁ C₂ 2 ε,
      div_lt_iff₀ (mul_pos (by linarith) (by linarith))]
    have hden : 8 < Real.sqrt B * Real.log 2 := by nlinarith
    norm_num [C₂, ε]; nlinarith
  have hη_le : η ≤ 1 / 2 := hη_lt.le.trans (by norm_num)
  have hC_eta : 15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1) := by
    have h1 : (3 / 331 : ℝ) ≤ 1 / (40 * Real.exp 1) := by
      rw [show (3 / 331 : ℝ) = 1 / (40 * (331 / 120)) by norm_num]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [exp_one_le_331_div_120])
    have h2 : 15 * C₂ ^ 2 / C₃ ≤ 3 / 331 := by norm_num [C₂, C₃]
    exact h2.trans h1
  have hexp_neg : Real.exp (-2 * η) ≤ 1 - η := by
    have h1 : 1 / (1 - η) ≤ 1 + 2 * η := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg η]
    have h2 : 1 / (1 - η) ≤ Real.exp (2 * η) :=
      h1.trans (by linarith [Real.add_one_le_exp (2 * η)])
    have h3 := inv_anti₀ (div_pos one_pos (by linarith : 0 < 1 - η)) h2
    rw [one_div, inv_inv, ← Real.exp_neg, show -(2 * η) = -2 * η by ring] at h3
    exact h3
  have hpow_ge : Real.exp (-2 * (tMax : ℝ) * η) ≤ (1 - η) ^ tMax := by
    have h1 : Real.exp (-2 * (tMax : ℝ) * η) = (Real.exp (-2 * η)) ^ tMax := by
      rw [← Real.exp_nat_mul]; ring_nf
    exact h1.le.trans (pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg tMax)
  have htMax_lt : (tMax : ℝ) < C₄ / η * Real.log ((2 : ℝ) / ε) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmul_lt : (tMax : ℝ) * η < 4 * Real.log 2 + η := by
    have h1 := mul_lt_mul_of_pos_right htMax_lt hη_pos
    have h2 : (C₄ / η * Real.log ((2 : ℝ) / ε) + 1) * η = 4 * Real.log 2 + η := by
      rw [hlog4]; field_simp [hη_pos.ne']; norm_num [C₄]; ring
    linarith
  have hpow_gt : (1 / 300 : ℝ) < (1 - η) ^ tMax := by
    have harg : -8 * Real.log 2 - 2 * η < -2 * (tMax : ℝ) * η := by linarith
    have hexp_split : Real.exp (-8 * Real.log 2 - 2 * η) =
        (1 / 256 : ℝ) * Real.exp (-2 * η) := by
      rw [sub_eq_add_neg, Real.exp_add, show (-8 : ℝ) * Real.log 2 = -(((8 : ℕ) : ℝ) * Real.log 2)
        by norm_num, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    have hexp_small : (499 / 500 : ℝ) ≤ Real.exp (-2 * η) := by
      linarith [Real.add_one_le_exp (-2 * η)]
    have h1 : (1 / 300 : ℝ) < Real.exp (-8 * Real.log 2 - 2 * η) := by
      rw [hexp_split]; nlinarith
    exact h1.trans ((Real.exp_lt_exp.mpr harg).trans_le hpow_ge)
  have hinit_gt : (600 : ℝ) < 2 * Real.sqrt B * Real.log 2 / C₂ := by
    rw [lt_div_iff₀ (by norm_num [C₂])]
    norm_num [C₂]; nlinarith
  refine ⟨2, ε, C₁, C₂, C₃, C₄, le_rfl, by norm_num [ε], by norm_num [ε], rfl, rfl, rfl, rfl,
    hη_pos, hη_le, hC_eta, by norm_num [C₁, C₂], ?_⟩
  have hprod_gt : (1 / 300 : ℝ) * 600 < (1 - η) ^ tMax * (2 * Real.sqrt B * Real.log 2 / C₂) :=
    mul_lt_mul hpow_gt hinit_gt.le (by norm_num) (by linarith)
  have hfin : ε ^ 2 < (1 / 300 : ℝ) * 600 := by norm_num [ε]
  simpa [B, η, tMax] using hfin.trans hprod_gt

/-- Simultaneous failure of `2 * (1 + C₃) / (15 * C₂ * √B) ≤ 1` and the `τ₀` step-ratio bound
`> 2 * B` for `(C₁, C₂, C₃) = (124, 3 / 125, 1)` at `(n, ε) = (2, 99 / 100)`. -/
theorem exists_remark_one_tau0_ratio_lt_two_mul_B :
    ∃ (n : ℕ) (ε C₁ C₂ C₃ : ℝ),
      2 ≤ n ∧ 0 < ε ∧ ε < 1 ∧
      C₁ = 124 ∧ C₂ = 3 / 125 ∧ C₃ = 1 ∧
      let B := otParamB C₁ n ε
      let η := otParamEta C₁ C₂ n ε
      1 < 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B) ∧
      (30 * C₂ * Real.sqrt B - η * B) / (12 * C₂ / Real.sqrt B + 4 * η * B) < 2 * B := by
  let ε : ℝ := 99 / 100; let C₁ : ℝ := 124; let C₂ : ℝ := 3 / 125; let C₃ : ℝ := 1
  set B := otParamB C₁ 2 ε
  set η := otParamEta C₁ C₂ 2 ε
  have hB_pos : 0 < B := otParamB_pos (by norm_num [C₁]) (by norm_num [ε]) (by norm_num [ε])
  have hsqrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hlog2 := two_thirds_lt_log_two
  have hlog2_ub := log_two_lt_three_fourths
  have hB_gt : (82 : ℝ) < B := by
    rw [show B = C₁ * Real.log ((2 : ℝ) / ε) from otParamB_def C₁ 2 ε]
    have hlog_gt : Real.log 2 < Real.log ((2 : ℝ) / ε) :=
      Real.log_lt_log (by norm_num) (by norm_num [ε])
    norm_num [C₁]; linarith
  have hB_lt : B < 95 := by
    rw [show B = C₁ * Real.log ((2 : ℝ) / ε) from otParamB_def C₁ 2 ε]
    have hsplit : Real.log ((2 : ℝ) / ε) = Real.log 2 + Real.log (100 / 99) := by
      rw [show (2 : ℝ) / ε = 2 * (100 / 99) by norm_num [ε],
        Real.log_mul (by norm_num) (by norm_num)]
    have hlog99 : Real.log (100 / 99 : ℝ) ≤ 1 / 99 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)]
    rw [hsplit]; norm_num [C₁]; linarith
  have hK_gt : 1 < 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B) := by
    rw [one_lt_div (by positivity)]
    have hsq : (15 * C₂ * Real.sqrt B) ^ 2 < (2 * (1 + C₃)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB_pos.le]; norm_num [C₂, C₃]; linarith
    nlinarith
  have hηB_eq : η * B = C₂ ^ 2 * ε * Real.sqrt B / Real.log 2 := by
    rw [show η = C₂ ^ 2 * ε / (Real.sqrt B * Real.log 2) from otParamEta_def C₁ C₂ 2 ε]
    field_simp [hsqrt_pos.ne', hlog2.ne']
    rw [Real.sq_sqrt hB_pos.le]
  have hη_pos : 0 < η :=
    otParamEta_pos (by norm_num [C₁]) (by norm_num [C₂]) le_rfl (by norm_num [ε]) (by norm_num [ε])
  have hden_pos : 0 < 12 * C₂ / Real.sqrt B + 4 * η * B := by positivity
  have hratio_lt : (30 * C₂ * Real.sqrt B - η * B) / (12 * C₂ / Real.sqrt B + 4 * η * B) <
      2 * B := by
    rw [div_lt_iff₀ hden_pos]
    have hprod_gt : 6 < (8 * B + 1) * C₂ * ε / Real.log 2 := by
      rw [lt_div_iff₀ (by linarith)]
      norm_num [C₂, ε]; linarith
    have hmul := mul_lt_mul_of_pos_right hprod_gt (mul_pos (by norm_num [C₂] : 0 < C₂) hsqrt_pos)
    have hid1 : ((8 * B + 1) * C₂ * ε / Real.log 2) * (C₂ * Real.sqrt B) =
        (8 * B + 1) * (η * B) := by rw [hηB_eq]; ring
    have hid2 : 2 * B * (12 * C₂ / Real.sqrt B) = 24 * C₂ * Real.sqrt B := by
      have hsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
      calc 2 * B * (12 * C₂ / Real.sqrt B)
          = 2 * (Real.sqrt B * Real.sqrt B) * (12 * C₂ / Real.sqrt B) := by rw [hsq]
        _ = 24 * C₂ * Real.sqrt B := by field_simp [hsqrt_pos.ne']; ring
    have hid3 : 2 * B * (12 * C₂ / Real.sqrt B + 4 * η * B) =
        24 * C₂ * Real.sqrt B + 8 * B * (η * B) := by
      rw [mul_add, hid2]; ring
    rw [hid1] at hmul
    have h8 : (8 * B + 1) * (η * B) = 8 * B * (η * B) + η * B := by ring
    calc 30 * C₂ * Real.sqrt B - η * B
        = 24 * C₂ * Real.sqrt B + (6 * (C₂ * Real.sqrt B) - η * B) := by ring
      _ < 24 * C₂ * Real.sqrt B + 8 * B * (η * B) := by linarith [hmul, h8]
      _ = 2 * B * (12 * C₂ / Real.sqrt B + 4 * η * B) := hid3.symm
  exact ⟨2, ε, C₁, C₂, C₃, le_rfl, by norm_num [ε], by norm_num [ε], rfl, rfl, rfl,
    hK_gt, hratio_lt⟩

/-- Joint impossibility of `15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1)`,
`2 / (15 * C₂ * √B) ≤ 1`, and the `τ₀` step-ratio bound `> 2 * B` at `(n, ε) = (2, 99 / 100)`
for any `C₁, C₂ > 0` and `0 < C₃ ≤ 1`. -/
theorem not_exists_params_trunc_and_tau0_ratio :
    ¬ ∃ C₁ C₂ C₃ : ℝ,
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ C₃ ≤ 1 ∧
      15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1) ∧
      2 / (15 * C₂ * Real.sqrt (otParamB C₁ 2 (99 / 100))) ≤ 1 ∧
      2 * otParamB C₁ 2 (99 / 100) <
        (30 * C₂ * Real.sqrt (otParamB C₁ 2 (99 / 100)) -
          otParamEta C₁ C₂ 2 (99 / 100) * otParamB C₁ 2 (99 / 100)) /
        (12 * C₂ / Real.sqrt (otParamB C₁ 2 (99 / 100)) +
          4 * otParamEta C₁ C₂ 2 (99 / 100) * otParamB C₁ 2 (99 / 100)) := by
  rintro ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hC₃_le, hC_eta, hK_le, hratio_gt⟩
  set B := otParamB C₁ 2 (99 / 100)
  set η := otParamEta C₁ C₂ 2 (99 / 100)
  have hB_pos : 0 < B := otParamB_pos hC₁ (by norm_num) (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hη_pos : 0 < η := otParamEta_pos hC₁ hC₂ le_rfl (by norm_num) (by norm_num)
  have hC₂_lt : C₂ < 1 / 40 := by
    have h1 : 15 * C₂ ^ 2 ≤ 15 * C₂ ^ 2 / C₃ := le_div_self (by positivity) hC₃ hC₃_le
    have h2 : 1 / (40 * Real.exp 1) < 3 / 320 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [exp_one_gt_eight_thirds]
    have hsq : C₂ ^ 2 < (1 / 40 : ℝ) ^ 2 := by linarith
    nlinarith
  have hBC₂_ge : 4 / (225 * C₂) ≤ B * C₂ := by
    have h1 : 2 / 15 ≤ C₂ * Real.sqrt B := by
      rw [div_le_one (by positivity)] at hK_le; linarith
    have hsq : (2 / 15 : ℝ) ^ 2 ≤ (C₂ * Real.sqrt B) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hB_pos.le] at hsq
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hBC₂_gt : 32 / 45 < B * C₂ := by
    have h1 : (32 / 45 : ℝ) < 4 / (225 * C₂) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    exact h1.trans_le hBC₂_ge
  have hden_pos : 0 < 12 * C₂ / Real.sqrt B + 4 * η * B := by positivity
  rw [lt_div_iff₀ hden_pos] at hratio_gt
  have hid_div : 2 * B * (12 * C₂ / Real.sqrt B) = 24 * C₂ * Real.sqrt B := by
    have hsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
    calc 2 * B * (12 * C₂ / Real.sqrt B)
        = 2 * (Real.sqrt B * Real.sqrt B) * (12 * C₂ / Real.sqrt B) := by rw [hsq]
      _ = 24 * C₂ * Real.sqrt B := by field_simp [hsqrt_pos.ne']; ring
  have hbound : 8 * B * (η * B) < 6 * C₂ * Real.sqrt B := by
    have hηB_pos : 0 < η * B := mul_pos hη_pos hB_pos
    linarith [hid_div]
  have hηB_eq : η * B = C₂ ^ 2 * (99 / 100 : ℝ) * Real.sqrt B / Real.log 2 := by
    rw [show η = C₂ ^ 2 * (99 / 100 : ℝ) / (Real.sqrt B * Real.log 2) from
      otParamEta_def C₁ C₂ 2 (99 / 100)]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp [hsqrt_pos.ne', hlog2_pos.ne']
    rw [Real.sq_sqrt hB_pos.le]
  rw [hηB_eq] at hbound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound' : 8 * (B * C₂) * (99 / 100 : ℝ) / Real.log 2 * (C₂ * Real.sqrt B) <
      6 * (C₂ * Real.sqrt B) := by
    have heq : 8 * (B * C₂) * (99 / 100 : ℝ) / Real.log 2 * (C₂ * Real.sqrt B) =
        8 * B * (C₂ ^ 2 * (99 / 100 : ℝ) * Real.sqrt B / Real.log 2) := by ring
    linarith
  have hdiv := (div_lt_div_iff_of_pos_right (mul_pos hC₂ hsqrt_pos)).mpr hbound'
  have hcontr : 8 * (B * C₂) * (99 / 100 : ℝ) / Real.log 2 < 6 := by
    calc 8 * (B * C₂) * (99 / 100 : ℝ) / Real.log 2
        = 8 * (B * C₂) * (99 / 100 : ℝ) / Real.log 2 * (C₂ * Real.sqrt B) /
            (C₂ * Real.sqrt B) := by field_simp [hC₂.ne', hsqrt_pos.ne']
      _ < 6 * (C₂ * Real.sqrt B) / (C₂ * Real.sqrt B) := hdiv
      _ = 6 := by field_simp [hC₂.ne', hsqrt_pos.ne']
  rw [div_lt_iff₀ hlog2_pos] at hcontr
  linarith [log_two_lt_three_fourths]

private lemma otPHat_fin_two_off_diag_step_one
    (W : Matrix (Fin 2) (Fin 2) ℝ) (a B η ηPR : ℝ) (ημ : Fin 2 → ℝ)
    (hW : W = Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else a)
    (ha : 0 ≤ a) (hηPR0 : 0 ≤ ηPR) (hηPRa : ηPR * a ≤ 1) :
    let r : Fin 2 → ℝ := fun _ ↦ 2⁻¹
    let c : Fin 2 → ℝ := fun _ ↦ 2⁻¹
    let P := otPHat W r c B η ημ ηPR 1
    P ∈ Matrix.transportPolytope r c ∧
    ((1 / 4 : ℝ) ≤ P 0 1 + P 1 0) := by
  intro r c P
  let u : ℝ := Real.exp (-(ηPR * ((1 / 2 : ℝ) * a)))
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hu_ge : 1 / 2 ≤ u := by
    have h1 := Real.add_one_le_exp (-(ηPR * ((1 / 2 : ℝ) * a)))
    linarith
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 :=
    fun x ↦ match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  have hμMid_eq : ∀ k : Fin 2,
      otMuMid W r c B η ημ ηPR 1 k true = otMuMid W r c B η ημ ηPR 1 k false := by
    intro k
    have hgrad : (∑ i : Fin 2, r i * otPInit i k) - c k = 0 := by
      simp [r, c, otPInit_apply]
    simp only [otMuMid_succ, otP_zero, otMuAdj_zero, otMuUpdateStep_apply,
      normalizeProb_apply, otMuInit_apply, hgrad, mul_zero]
  have hp_formula : ∀ i j : Fin 2,
      otP W r c B η ημ ηPR 1 i j =
        (if i = j then 1 else u) / (1 + u) := by
    intro i j
    have hμ0 : ∀ k : Fin 2,
        otMuMid W r c B η ημ ηPR 1 k true - otMuMid W r c B η ημ ηPR 1 k false = 0 :=
      fun k ↦ sub_eq_zero.mpr (hμMid_eq k)
    have hw_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (1 - η) := Real.rpow_pos_of_pos (by norm_num) _
    rw [otP_succ, otP_zero, otPUpdateStep_apply, normalizeProb_apply]
    simp only [otPInit_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, hμ0, add_zero]
    rw [hW]
    simp only [Matrix.of_apply]
    rcases hfin2 i with rfl | rfl <;>
      rcases hfin2 j with rfl | rfl <;>
      simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, neg_zero,
        Real.exp_zero, mul_one]
    · have hden : (2 : ℝ)⁻¹ ^ (1 - η) + (2 : ℝ)⁻¹ ^ (1 - η) * u =
          (2 : ℝ)⁻¹ ^ (1 - η) * (1 + u) := by ring
      rw [hden]; field_simp [hw_pos.ne']
    · have hden : (2 : ℝ)⁻¹ ^ (1 - η) + (2 : ℝ)⁻¹ ^ (1 - η) * u =
          (2 : ℝ)⁻¹ ^ (1 - η) * (1 + u) := by ring
      rw [hden]; change _ * u / _ = u / (1 + u); field_simp [hw_pos.ne']
    · have hden : (2 : ℝ)⁻¹ ^ (1 - η) * u + (2 : ℝ)⁻¹ ^ (1 - η) =
          (2 : ℝ)⁻¹ ^ (1 - η) * (1 + u) := by ring
      rw [hden]; change _ * u / _ = u / (1 + u); field_simp [hw_pos.ne']
    · have hden : (2 : ℝ)⁻¹ ^ (1 - η) * u + (2 : ℝ)⁻¹ ^ (1 - η) =
          (2 : ℝ)⁻¹ ^ (1 - η) * (1 + u) := by ring
      rw [hden]; field_simp [hw_pos.ne']
  have hmem : P ∈ Matrix.transportPolytope r c := by
    dsimp only [P]
    rw [otPHat_def, mem_transportPolytope_rowScaledMatrix (fun _ ↦ by norm_num [r])
      (isProbDist_otP W r c B η ημ ηPR 1)]
    intro j
    rcases hfin2 j with rfl | rfl
    · simp only [Fin.sum_univ_two, hp_formula, r, c, Fin.isValue, ↓reduceIte, one_ne_zero]
      field_simp [(by linarith : 0 < 1 + u).ne']
    · simp only [Fin.sum_univ_two, hp_formula, r, c, Fin.isValue, ↓reduceIte, zero_ne_one]
      field_simp [(by linarith : 0 < 1 + u).ne']; ring
  have hsum_ge : (1 / 4 : ℝ) ≤ P 0 1 + P 1 0 := by
    simp only [P, otPHat_apply, hp_formula, r]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
    have hu_div : 1 / 4 ≤ u / (1 + u) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  exact ⟨hmem, hsum_ge⟩

/-- Domain and `‖W‖`-scaling counterexamples for the iteration threshold:
1. Unnormalized `otParamB C₁ 2 50` is negative for nonnegative `W` with `‖W‖ = 100` and
   `ε = 50 < ‖W‖`;
2. Even with normalized `ε / ‖W‖`, for every choice of universal constants
   `C₁ > 0, C₂ > 0, C₃ ∈ Set.Ioc 0 1, C₄ > 0`, the threshold
   `C₄ * (‖W‖ / η) * Real.log (2 * ‖W‖ / ε)` allows `tMax = 1` for sufficiently small `‖W‖` on
   entrywise nonnegative `W`, where both `otPHat W ... 1` and `otPHat (‖W‖⁻¹ • W) ... 1` lie in
   `Matrix.transportPolytope r c` yet strictly exceed `otMinCost W r c + ε`. -/
theorem exists_main_result_tMax_threshold_counterexample :
    (∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ),
      (∀ i j, 0 ≤ W i j) ∧ ‖W‖ = 100 ∧ 0 < ε ∧ ε < ‖W‖ ∧
      ∀ C₁ : ℝ, 0 < C₁ → otParamB C₁ 2 ε < 0) ∧
    (∀ C₁ > 0, ∀ C₂ > 0, ∀ C₃ ∈ Set.Ioc (0 : ℝ) 1, ∀ C₄ > 0,
      ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2 → ℝ) (ε : ℝ) (tMax : ℕ),
        (∀ i j, 0 ≤ W i j) ∧ 0 < ε ∧ ε < ‖W‖ ∧
        ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧
        let εNorm := ε / ‖W‖
        let B := otParamB C₁ 2 εNorm
        let η := otParamEta C₁ C₂ 2 εNorm
        let ημ := otParamEtaMu C₁ C₂ C₃ 2 εNorm c
        let ηPR := otParamEtaPR C₁ C₂ 2 εNorm
        let PUnscaled := otPHat W r c B η ημ ηPR tMax
        let PScaled := otPHat (‖W‖⁻¹ • W) r c B η ημ ηPR tMax
        C₄ * (‖W‖ / η) * Real.log (2 * ‖W‖ / ε) ≤ tMax ∧
        PUnscaled ∈ Matrix.transportPolytope r c ∧
        PScaled ∈ Matrix.transportPolytope r c ∧
        otMinCost W r c + ε < otCost W PUnscaled ∧
        otMinCost W r c + ε < otCost W PScaled) := by
  refine ⟨?_, ?_⟩
  · let W0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 100 else 0
    have hW0 : ‖W0‖ = 100 := by
      refine le_antisymm ?_ ?_
      · exact (Matrix.norm_le_iff (by norm_num)).mpr fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [W0]
      · simpa [W0] using (Matrix.norm_apply_le_norm W0 (i := 0) (j := 0))
    have hW0_nn : ∀ i j, 0 ≤ W0 i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W0]
    refine ⟨W0, 50, hW0_nn, hW0, by norm_num, by linarith, fun C₁ hC₁ ↦ ?_⟩
    rw [otParamB_def]
    exact mul_neg_of_pos_of_neg hC₁ (Real.log_neg (by norm_num) (by norm_num))
  · intro C₁ hC₁ C₂ hC₂ C₃ hC₃ C₄ hC₄
    let εNorm : ℝ := min (1 / 10 : ℝ) (Real.exp (-(C₂ ^ 2 / C₁)))
    have hεNorm_pos : 0 < εNorm := lt_min (by norm_num) (Real.exp_pos _)
    have hεNorm_le_tenth : εNorm ≤ 1 / 10 := min_le_left _ _
    have hεNorm_le_exp : εNorm ≤ Real.exp (-(C₂ ^ 2 / C₁)) := min_le_right _ _
    have hεNorm_lt_one : εNorm < 1 := hεNorm_le_tenth.trans_lt (by norm_num)
    have hεNorm_lt_two : εNorm < (2 : ℕ) := hεNorm_lt_one.trans (by norm_num)
    let B : ℝ := otParamB C₁ 2 εNorm
    let η : ℝ := otParamEta C₁ C₂ 2 εNorm
    let ηPR : ℝ := otParamEtaPR C₁ C₂ 2 εNorm
    have hB_pos : 0 < B := otParamB_pos hC₁ hεNorm_pos hεNorm_lt_two
    have hη_pos : 0 < η := otParamEta_pos hC₁ hC₂ le_rfl hεNorm_pos hεNorm_lt_two
    have hηPR_pos : 0 ≤ ηPR := (otParamEtaPR_pos hC₁ hC₂ hεNorm_pos hεNorm_lt_two).le
    have hB_ge : C₂ ^ 2 ≤ B := by
      have hdiv_ge : 2 * Real.exp (C₂ ^ 2 / C₁) ≤ 2 / εNorm := by
        rw [le_div_iff₀ hεNorm_pos]
        calc 2 * Real.exp (C₂ ^ 2 / C₁) * εNorm
            ≤ 2 * Real.exp (C₂ ^ 2 / C₁) * Real.exp (-(C₂ ^ 2 / C₁)) :=
              mul_le_mul_of_nonneg_left hεNorm_le_exp (by positivity)
          _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hlog_ge : C₂ ^ 2 / C₁ ≤ Real.log ((2 : ℝ) / εNorm) := by
        have hexp_le : Real.exp (C₂ ^ 2 / C₁) ≤ 2 / εNorm :=
          (by linarith [Real.exp_pos (C₂ ^ 2 / C₁)] :
            Real.exp (C₂ ^ 2 / C₁) ≤ 2 * Real.exp (C₂ ^ 2 / C₁)).trans hdiv_ge
        exact (Real.le_log_iff_exp_le (div_pos two_pos hεNorm_pos)).mpr hexp_le
      rw [show B = C₁ * Real.log ((2 : ℝ) / εNorm) from otParamB_def C₁ 2 εNorm]
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hC₁.le
      rwa [mul_div_cancel₀ _ hC₁.ne'] at hmul
    have hηPR_le_one : ηPR ≤ 1 := by
      rw [show ηPR = C₂ / Real.sqrt B from otParamEtaPR_def C₁ C₂ 2 εNorm,
        div_le_one (Real.sqrt_pos.mpr hB_pos)]
      calc C₂ = Real.sqrt (C₂ ^ 2) := (Real.sqrt_sq hC₂.le).symm
        _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hB_ge
    let L : ℝ := Real.log (2 / εNorm)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hεNorm_pos).mpr (by linarith))
    let D : ℝ := max (C₄ / η * L) ηPR
    have hD_pos : 0 < D := lt_max_of_lt_left (mul_pos (div_pos hC₄ hη_pos) hL_pos)
    let a : ℝ := min 1 D⁻¹
    have ha_pos : 0 < a := lt_min zero_lt_one (inv_pos.mpr hD_pos)
    have ha_le_one : a ≤ 1 := min_le_left _ _
    have ha_le_invD : a ≤ D⁻¹ := min_le_right _ _
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else a
    let r : Fin 2 → ℝ := fun _ ↦ 2⁻¹
    let c : Fin 2 → ℝ := fun _ ↦ 2⁻¹
    let ε : ℝ := a * εNorm
    have hW_norm : ‖W‖ = a := by
      refine le_antisymm ?_ ?_
      · exact (Matrix.norm_le_iff ha_pos.le).mpr fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [W, abs_of_pos ha_pos, ha_pos.le]
      · simpa [W, abs_of_pos ha_pos] using (Matrix.norm_apply_le_norm W (i := 0) (j := 1))
    have hr : ProbabilityTheory.IsProbDist r := GameTheory.isProbDist_uniform (A := Fin 2)
    have hc : ProbabilityTheory.IsProbDist c := hr
    have hε0 : 0 < ε := mul_pos ha_pos hεNorm_pos
    have hεW : ε < ‖W‖ := by
      rw [hW_norm]; exact mul_lt_of_lt_one_right ha_pos hεNorm_lt_one
    have hε_eq : ε / ‖W‖ = εNorm := by
      rw [hW_norm, show ε = a * εNorm from rfl]; field_simp [ha_pos.ne']
    have hdiv_eq : 2 * ‖W‖ / ε = 2 / εNorm := by
      rw [hW_norm, show ε = a * εNorm from rfl]; field_simp [ha_pos.ne']
    have hthr_le : C₄ * (‖W‖ / η) * Real.log (2 * ‖W‖ / ε) ≤ (1 : ℕ) := by
      rw [hdiv_eq, hW_norm, show C₄ * (a / η) * L = a * (C₄ / η * L) by ring]
      calc a * (C₄ / η * L) ≤ a * D := mul_le_mul_of_nonneg_left (le_max_left _ _) ha_pos.le
        _ ≤ D⁻¹ * D := mul_le_mul_of_nonneg_right ha_le_invD hD_pos.le
        _ = 1 := inv_mul_cancel₀ hD_pos.ne'
        _ = ((1 : ℕ) : ℝ) := Nat.cast_one.symm
    have hηPRa : ηPR * a ≤ 1 := by
      calc ηPR * a ≤ D * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha_pos.le
        _ ≤ D * D⁻¹ := mul_le_mul_of_nonneg_left ha_le_invD hD_pos.le
        _ = 1 := mul_inv_cancel₀ hD_pos.ne'
    have hW_scaled : ‖W‖⁻¹ • W = Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1 := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, W, Matrix.of_apply, hW_norm]
      split_ifs <;> simp [inv_mul_cancel₀ ha_pos.ne']
    have hstep_unsc := otPHat_fin_two_off_diag_step_one W a
      B η ηPR (otParamEtaMu C₁ C₂ C₃ 2 εNorm c) rfl ha_pos.le hηPR_pos hηPRa
    have hstep_sc := otPHat_fin_two_off_diag_step_one (‖W‖⁻¹ • W) 1
      B η ηPR (otParamEtaMu C₁ C₂ C₃ 2 εNorm c) hW_scaled zero_le_one hηPR_pos
      (by linarith)
    have hmin_le : otMinCost W r c ≤ 0 := by
      let PStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ)⁻¹ else 0
      have hPStar : PStar ∈ Matrix.transportPolytope r c := by
        rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
        refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [PStar],
          fun i ↦ by fin_cases i <;> simp [PStar, r],
          fun j ↦ by fin_cases j <;> simp [PStar, c]⟩
      have hcost0 : otCost W PStar = 0 := by simp [otCost_def, W, PStar]
      exact (otMinCost_le_otCost hPStar).trans_eq hcost0
    let PUnsc := otPHat W r c B η (otParamEtaMu C₁ C₂ C₃ 2 εNorm c) ηPR 1
    let PSc := otPHat (‖W‖⁻¹ • W) r c B η (otParamEtaMu C₁ C₂ C₃ 2 εNorm c) ηPR 1
    have ha_eps : ε < a * (1 / 4 : ℝ) := by
      dsimp only [ε]
      exact mul_lt_mul_of_pos_left (hεNorm_le_tenth.trans_lt (by norm_num)) ha_pos
    have hcost_unsc : otMinCost W r c + ε < otCost W PUnsc := by
      have h1 : otCost W PUnsc = a * (PUnsc 0 1 + PUnsc 1 0) := by
        simp [otCost_def, W, Fin.sum_univ_two]; ring
      have h2 : a * (1 / 4 : ℝ) ≤ a * (PUnsc 0 1 + PUnsc 1 0) :=
        mul_le_mul_of_nonneg_left hstep_unsc.2 ha_pos.le
      rw [h1]
      exact (add_lt_add_of_le_of_lt hmin_le ha_eps).trans_le (by simpa using h2)
    have hcost_sc : otMinCost W r c + ε < otCost W PSc := by
      have h1 : otCost W PSc = a * (PSc 0 1 + PSc 1 0) := by
        simp [otCost_def, W, Fin.sum_univ_two]; ring
      have h2 : a * (1 / 4 : ℝ) ≤ a * (PSc 0 1 + PSc 1 0) :=
        mul_le_mul_of_nonneg_left hstep_sc.2 ha_pos.le
      rw [h1]
      exact (add_lt_add_of_le_of_lt hmin_le ha_eps).trans_le (by simpa using h2)
    have hW_nn : ∀ i j, 0 ≤ W i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [W, ha_pos.le]
    refine ⟨W, r, c, ε, 1, hW_nn, hε0, hεW, hr, hc, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hε_eq] using hthr_le
    · simpa only [hε_eq] using hstep_unsc.1
    · simpa only [hε_eq] using hstep_sc.1
    · simpa only [hε_eq] using hcost_unsc
    · simpa only [hε_eq] using hcost_sc

/-- Counterexample on `Fin 2` under all standing and local assumptions (`W ≥ 0`, `‖W‖ = 1`,
strictly positive marginals `r = (3/4, 1/4)` and `c = (1/4, 3/4)`, `ε = 1/2 ∈ (0, 1)`, and
algorithmic regularization weights `τp = otParamTauP (1 / 200) 2 ε r`,
`τμ = otParamTauMu 60 (1 / 200) 1 2 ε c` satisfying
`∑ j, τμ j * log 2 + ∑ i, τp i * log 2 ≤ ε / 4`): at the saddle point `(pStar, μStar)` of
`regGame` with `PStarReg = rowScaledMatrix r pStar`, the row-marginal expression
`(1 / 2) * otCost W PStarReg + ∑ i, |∑ j, PStarReg i j - c i|` strictly exceeds both
`penalizedObj W r c pStar` and `(1 / 2) * otCost W PStar + ε / 4` for every feasible
`PStar ∈ Matrix.transportPolytope r c`. -/
theorem exists_regGame_saddle_rowSum_l1_ne_penalizedObj :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2 → ℝ) (ε : ℝ) (τp τμ : Fin 2 → ℝ)
      (pStar : Fin 2 → Fin 2 → ℝ) (μStar : Fin 2 → Bool → ℝ),
      (∀ i j, 0 ≤ W i j) ∧ ‖W‖ = 1 ∧
      ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧
      (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧
      0 < ε ∧ ε < 1 ∧
      τp = otParamTauP (1 / 200) 2 ε r ∧
      τμ = otParamTauMu 60 (1 / 200) 1 2 ε c ∧
      (∀ i, 0 < τp i) ∧ (∀ j, 0 < τμ j) ∧
      ∑ j, τμ j * Real.log 2 + ∑ i, τp i * Real.log (Fintype.card (Fin 2)) ≤ ε / 4 ∧
      (∀ i, ProbabilityTheory.IsProbDist (pStar i)) ∧
      (∀ j, ProbabilityTheory.IsProbDist (μStar j)) ∧
      IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
        {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)}
        (regGame W r c τp τμ) pStar μStar ∧
      let PStarReg := rowScaledMatrix r pStar
      sSup ((fun μ ↦ bilinearGame W r c pStar μ) ''
          {μ : Fin 2 → Bool → ℝ | ∀ j, ProbabilityTheory.IsProbDist (μ j)}) =
        penalizedObj W r c pStar ∧
      penalizedObj W r c pStar <
        (1 / 2 : ℝ) * otCost W PStarReg + ∑ i, |(∑ j, PStarReg i j) - c i| ∧
      (∀ PStar ∈ Matrix.transportPolytope r c,
        (1 / 2 : ℝ) * otCost W PStar + ε / 4 <
          (1 / 2 : ℝ) * otCost W PStarReg + ∑ i, |(∑ j, PStarReg i j) - c i|) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 4 else 1 / 4
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 4 else 3 / 4
  let ε : ℝ := 1 / 2
  let τp : Fin 2 → ℝ := otParamTauP (1 / 200) 2 ε r
  let τμ : Fin 2 → ℝ := otParamTauMu 60 (1 / 200) 1 2 ε c
  have hW_nn : ∀ i j, 0 ≤ W i j := fun _ _ ↦ zero_le_one
  have hW : ‖W‖ = 1 := le_antisymm
    ((Matrix.norm_le_iff zero_le_one).mpr fun _ _ ↦ by simp [W])
    (by simpa [W] using Matrix.norm_apply_le_norm W (i := 0) (j := 0))
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hc_pos : ∀ j, 0 < c j := fun j ↦ by fin_cases j <;> norm_num [c]
  have hr : ProbabilityTheory.IsProbDist r :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ (hr_pos i).le, by norm_num [Fin.sum_univ_two, r]⟩
  have hc : ProbabilityTheory.IsProbDist c :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun j ↦ (hc_pos j).le, by norm_num [Fin.sum_univ_two, c]⟩
  have hτp_pos : ∀ i, 0 < τp i := fun i ↦
    div_pos (mul_pos (mul_pos (by norm_num) (hr_pos i)) (by norm_num [ε]))
      (by simpa using Real.log_pos one_lt_two)
  have hτμ_pos : ∀ j, 0 < τμ j := fun j ↦
    otParamTauMu_pos (by norm_num) (by norm_num) zero_lt_one le_rfl
      (by norm_num [ε]) (by norm_num [ε]) (hc_pos j).le
  have hsum_tau : ∑ j, τμ j * Real.log 2 + ∑ i, τp i * Real.log (Fintype.card (Fin 2)) ≤ ε / 4 :=
    sum_otParamTau_le (Fintype.card_fin 2) le_rfl (by norm_num [ε]) (by norm_num [ε])
      (by norm_num) (by norm_num) le_rfl hc.sum_eq_one hr.sum_eq_one explicit_tauSum_le
  obtain ⟨pStar, μStar, hpStar, hμStar, hs, -, -, -, -⟩ :=
    exists_isSaddlePointOn_regGame_pos_softmax W r c (τp := τp) (τμ := τμ)
      (fun i ↦ (hτp_pos i).le) hτμ_pos (fun i h ↦ False.elim ((hτp_pos i).ne' h))
  have hlhs : (1 / 2 : ℝ) * otCost W (rowScaledMatrix r pStar) +
      ∑ i, |(∑ j, rowScaledMatrix r pStar i j) - c i| = 3 / 2 := by
    have hcost : otCost W (rowScaledMatrix r pStar) = 1 := by
      rw [otCost_rowScaledMatrix]
      simp only [W, Matrix.of_apply, one_mul, (hpStar _).sum_eq_one, mul_one, hr.sum_eq_one]
    have hrow := sum_rowScaledMatrix_row (r := r) (fun i ↦ (hpStar i).sum_eq_one)
    rw [hcost]; simp only [hrow, Fin.sum_univ_two, r, c]; norm_num
  have hP_cost : ∀ PStar ∈ Matrix.transportPolytope r c, otCost W PStar = 1 := fun PStar hP ↦ by
    have hrow := ((Matrix.hasMarginals_def PStar r c).mp (Matrix.mem_transportPolytope.mp hP).2).1
    simp only [otCost_def, W, Matrix.of_apply, one_mul, hrow, hr.sum_eq_one]
  obtain ⟨P0, hP0, -⟩ := exists_isMinOn_otCost W hr.nonneg hc.nonneg
    (hr.sum_eq_one.trans hc.sum_eq_one.symm)
  have hpen_le : penalizedObj W r c pStar ≤ 5 / 8 := by
    have htr := regGame_saddle_sub_penalizedObj_le
      (fun i ↦ (hτp_pos i).le) (fun j ↦ (hτμ_pos j).le) hpStar hμStar hs hP0
    rw [penalizedObj_def, hW, one_mul]; rw [hP_cost P0 hP0] at htr
    linarith [hsum_tau]
  refine ⟨W, r, c, ε, τp, τμ, pStar, μStar, hW_nn, hW, hr, hc, hr_pos, hc_pos,
    by norm_num [ε], by norm_num [ε], rfl, rfl, hτp_pos, hτμ_pos, hsum_tau, hpStar, hμStar, hs,
    sSup_bilinearGame_eq_penalizedObj hW r c pStar, by linarith, fun PStar hP ↦ ?_⟩
  rw [hP_cost PStar hP, hlhs]; norm_num [ε]

end SourceErrataCounterexamples

end Papers.arxiv_2301_13006
end
