module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raziel Gartsman, Nati Linial, "On the
   Löwner-John Ellipsoids of the Metric Polytope", arXiv:2305.02113,
   https://arxiv.org/abs/2305.02113, DOI: https://doi.org/10.1007/s00454-024-00703-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02113.InnerObjective

/-!
# Exact KKT Solution and Asymptotics for the Inner Ellipsoid of the Metric Polytope

This module constructs the exact Karush–Kuhn–Tucker maximizer (`optAlpha`, `optBeta`, `optGamma`,
`optDelta`), proves global optimality and uniqueness on `IsInnerOptFeasible`, derives the exact
asymptotic expansions as `n → ∞`, and establishes a compiling disproof of the published `γ_n`
asymptotic coefficient from Raziel Gartsman and Nati Linial, *On the Löwner-John Ellipsoids of the
Metric Polytope* (`arXiv:2305.02113`). Everything is proved under standard Lean axioms.

## Main declarations

- **Exact KKT parameters, global optimality & uniqueness**: `optDelta`, `optEig1`, `optEig2`,
  `optEig3`, `optAlpha`, `optBeta`, `optGamma`, `optDelta_gt_half`, `optDelta_lt_two_thirds`,
  `optDelta_lt_one`, `optEig1_pos`, `optEig2_pos`, `optEig3_pos`, `optEig2_le_optEig1`,
  `optEig3_le_optEig2`, `eigVal1_opt`, `eigVal2_opt`, `eigVal3_opt`, `triQuadForm_opt`,
  `diamQuadForm_opt`, `cut_spectral_sum_mono`, `isInnerOptFeasible_opt`, `innerLogDetObj_le_opt`,
  `innerDetProd_le_opt`, `eq_opt_of_innerLogDetObj_eq`, `eq_opt_of_innerDetProd_eq`,
  `eq_opt_three_of_innerLogDetObj_eq`.
- **Asymptotic expansions & `γ_n` coefficient disproof**: `tendsto_optDelta`,
  `tendsto_optDelta_alt`, `tendsto_two_mul_optDelta_sub_one`, `tendsto_optEig1`,
  `tendsto_optEig2`, `tendsto_optEig3`, `tendsto_optAlpha`, `tendsto_mul_optBeta`,
  `tendsto_sq_mul_optGamma`, `isLittleO_optDelta`, `isLittleO_optEig1`, `isLittleO_optEig2`,
  `isLittleO_optEig3`, `isLittleO_optAlpha`, `isLittleO_optBeta`, `isLittleO_optGamma`,
  `not_tendsto_sq_mul_optGamma_paperClaim`, `not_isLittleO_optGamma_paperClaim`.

## Source correspondence

Source paper: `arXiv:2305.02113` (`templateArxiv.tex`).
- Exact KKT solution and asymptotic expansions (`\label{th:inner_main}`,
  `\label{eq:pre_linear_1}`–`\label{eq:almost_there}`, lines 136–141 and 442–508):
  `optDelta`, `optAlpha`, `optBeta`, `optGamma`, `innerLogDetObj_le_opt`,
  `eq_opt_of_innerLogDetObj_eq`, `tendsto_optDelta`, `tendsto_optAlpha`, `tendsto_mul_optBeta`,
  `tendsto_sq_mul_optGamma`, `isLittleO_optAlpha`, `isLittleO_optBeta`, `isLittleO_optGamma`.

## Formalization Notes

- **Theorem 1.3 (`\label{th:inner_main}`, lines 139 and 505)**: The published coefficient of
  `n⁻²` in `γ_n` is `(√3 - 1) / 2 · (4 - 2√(3 - √3))`, whereas solving the linear system
  (`gamma_eq_linear_eigVal`) yields `(√3 - 1) / 2 · (2 · 3^{1/4} + 2 - 4√(3 - √3))`
  (`tendsto_sq_mul_optGamma`, `isLittleO_optGamma`), refuting the published constant
  (`not_tendsto_sq_mul_optGamma_paperClaim`, `not_isLittleO_optGamma_paperClaim`).
-/

public section

namespace Papers.arxiv_2305_02113

/-! ### Exact 1D KKT Solution, Global Optimality, and Uniqueness -/

private noncomputable def kktL1 (n : ℕ) (d : ℝ) : ℝ :=
  1 / (2 * ((1 - d) * tw1 n + d * ew1 n))

private noncomputable def kktL2 (n : ℕ) (d : ℝ) : ℝ :=
  ((n : ℝ) - 1) / (2 * ((1 - d) * tw2 n + d * ew2 n))

private noncomputable def kktL3 (n : ℕ) (d : ℝ) : ℝ :=
  ((n.choose 2 - n : ℕ) : ℝ) / (2 * ((1 - d) * tw3 n + d * ew3 n))

private noncomputable def sumTwL (n : ℕ) (d : ℝ) : ℝ :=
  tw1 n * kktL1 n d + tw2 n * kktL2 n d + tw3 n * kktL3 n d

private noncomputable def sumEwL (n : ℕ) (d : ℝ) : ℝ :=
  ew1 n * kktL1 n d + ew2 n * kktL2 n d + ew3 n * kktL3 n d

private noncomputable def kktGap (n : ℕ) (d : ℝ) : ℝ :=
  (1 - d) ^ 2 * sumTwL n d - d ^ 2 * sumEwL n d

private lemma ew1_pos {n : ℕ} (hn : 3 ≤ n) : 0 < ew1 n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [ew1_def]; exact div_pos (by norm_num) (by nlinarith)

private lemma ew2_pos {n : ℕ} (hn : 3 ≤ n) : 0 < ew2 n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [ew2_def]; exact div_pos (by norm_num) (by linarith)

private lemma ew3_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ ew3 n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [ew3_def]; exact div_nonneg (by linarith) (by linarith)

private lemma tw2_pos {n : ℕ} (hn : 3 ≤ n) : 0 < tw2 n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [tw2_def]; exact div_pos (by linarith) (by nlinarith)

private lemma tw3_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ tw3 n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [tw3_def]; exact div_nonneg (by nlinarith) (by nlinarith)

private lemma denom1_pos {n : ℕ} (hn : 3 ≤ n) (d : ℝ) :
    0 < 2 * ((1 - d) * tw1 n + d * ew1 n) := by
  have h : (1 - d) * tw1 n + d * ew1 n = ew1 n := by rw [tw1_def, ew1_def]; ring
  linarith [ew1_pos hn]

private lemma denom2_pos {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : d ∈ Set.Icc (1 / 2) 1) :
    0 < 2 * ((1 - d) * tw2 n + d * ew2 n) := by
  rcases hd with ⟨hd1, hd2⟩; nlinarith [tw2_pos hn, ew2_pos hn]

private lemma denom3_pos {n : ℕ} (hn : 4 ≤ n) {d : ℝ} (hd : d ∈ Set.Icc (1 / 2) 1) :
    0 < 2 * ((1 - d) * tw3 n + d * ew3 n) := by
  rcases hd with ⟨hd1, hd2⟩
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htw : 0 < tw3 n := by rw [tw3_def]; exact div_pos (by nlinarith) (by nlinarith)
  have hew : 0 < ew3 n := by rw [ew3_def]; exact div_pos (by linarith) (by linarith)
  nlinarith

private lemma kktL1_pos {n : ℕ} (hn : 3 ≤ n) (d : ℝ) : 0 < kktL1 n d :=
  div_pos zero_lt_one (denom1_pos hn d)

private lemma kktL2_pos {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : d ∈ Set.Icc (1 / 2) 1) :
    0 < kktL2 n d := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by linarith) (denom2_pos hn hd)

private lemma kktL3_three (d : ℝ) : kktL3 3 d = 0 := by simp [kktL3]

private lemma kktL3_pos {n : ℕ} (hn : 4 ≤ n) {d : ℝ} (hd : d ∈ Set.Icc (1 / 2) 1) :
    0 < kktL3 n d := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [kktL3, choose_two_sub_self_cast (by omega)]
  exact div_pos (by nlinarith) (denom3_pos hn hd)

private lemma kktL3_nonneg {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : d ∈ Set.Icc (1 / 2) 1) :
    0 ≤ kktL3 n d := by
  obtain rfl | hn4 := eq_or_lt_of_le hn
  · rw [kktL3_three]
  · exact (kktL3_pos hn4 hd).le

private lemma exists_kktGap_eq_zero {n : ℕ} (hn : 3 ≤ n) :
    ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧ kktGap n d = 0 := by
  have hcont1 : ContinuousOn (kktL1 n) (Set.Icc (1 / 2) 1) :=
    continuousOn_const.div (by fun_prop) (fun d _ ↦ (denom1_pos hn d).ne')
  have hcont2 : ContinuousOn (kktL2 n) (Set.Icc (1 / 2) 1) :=
    continuousOn_const.div (by fun_prop) (fun d hd ↦ (denom2_pos hn hd).ne')
  have hcont3 : ContinuousOn (kktL3 n) (Set.Icc (1 / 2) 1) := by
    obtain rfl | hn4 := eq_or_lt_of_le hn
    · rw [show kktL3 3 = fun _ ↦ 0 from funext kktL3_three]; exact continuousOn_const
    · exact continuousOn_const.div (by fun_prop) (fun d hd ↦ (denom3_pos hn4 hd).ne')
  have hcont : ContinuousOn (kktGap n) (Set.Icc (1 / 2) 1) :=
    (((continuousOn_const.sub continuousOn_id).pow 2).mul
      (((continuousOn_const.mul hcont1).add (continuousOn_const.mul hcont2)).add
        (continuousOn_const.mul hcont3))).sub
      ((continuousOn_id.pow 2).mul
        (((continuousOn_const.mul hcont1).add (continuousOn_const.mul hcont2)).add
          (continuousOn_const.mul hcont3)))
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1 := by norm_num
  have hone_mem : (1 : ℝ) ∈ Set.Icc (1 / 2) 1 := by norm_num
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgap_half : 0 < kktGap n (1 / 2) := by
    have htw1 : tw1 n = ew1 n := by rw [tw1_def, ew1_def]
    have htw2 : ew2 n < tw2 n := by
      have hdiff : tw2 n - ew2 n = 2 / ((n : ℝ) - 2) := by
        have h0 : (n : ℝ) ≠ 0 := by linarith
        have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
        rw [tw2_def, ew2_def]; field_simp; ring
      linarith [div_pos (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < (n : ℝ) - 2)]
    have htw3 : ew3 n ≤ tw3 n := by
      have hdiff : tw3 n - ew3 n = 2 * ((n : ℝ) - 3) / ((n : ℝ) - 2) := by
        have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
        rw [tw3_def, ew3_def]; field_simp; ring
      linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 2 * ((n : ℝ) - 3))
        (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2)]
    have hL2 : 0 < kktL2 n (1 / 2) := kktL2_pos hn hhalf_mem
    have hL3 : 0 ≤ kktL3 n (1 / 2) := kktL3_nonneg hn hhalf_mem
    simp only [kktGap, sumTwL, sumEwL, htw1]; nlinarith
  have hgap_one : kktGap n 1 < 0 := by
    have h1 : 0 < ew1 n * kktL1 n 1 := mul_pos (ew1_pos hn) (kktL1_pos hn 1)
    have h2 : 0 < ew2 n * kktL2 n 1 := mul_pos (ew2_pos hn) (kktL2_pos hn hone_mem)
    have h3 : 0 ≤ ew3 n * kktL3 n 1 := mul_nonneg (ew3_nonneg hn) (kktL3_nonneg hn hone_mem)
    simp only [kktGap, sumEwL]; linarith
  rcases intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont
      ⟨hgap_one.le, hgap_half.le⟩ with ⟨d, ⟨hd1, hd2⟩, hgap⟩
  exact ⟨d, lt_of_le_of_ne hd1 (by rintro rfl; linarith),
    lt_of_le_of_ne hd2 (by rintro rfl; linarith), hgap⟩

/-- Optimal center parameter `\delta_n \in (1/2, 1)` solving the 1D KKT balance equation
for `3 \le n` (and `0` for `n < 3`). -/
noncomputable def optDelta (n : ℕ) : ℝ :=
  if hn : 3 ≤ n then Classical.choose (exists_kktGap_eq_zero hn) else 0

/-- Lower bound `1 / 2 < optDelta n` for `3 \le n`. -/
theorem optDelta_gt_half {n : ℕ} (hn : 3 ≤ n) : 1 / 2 < optDelta n := by
  simp only [optDelta, hn, ↓reduceDIte]
  exact (Classical.choose_spec (exists_kktGap_eq_zero hn)).1

/-- Upper bound `optDelta n < 1` for `3 \le n`. -/
theorem optDelta_lt_one {n : ℕ} (hn : 3 ≤ n) : optDelta n < 1 := by
  simp only [optDelta, hn, ↓reduceDIte]
  exact (Classical.choose_spec (exists_kktGap_eq_zero hn)).2.1

private lemma kktGap_optDelta {n : ℕ} (hn : 3 ≤ n) : kktGap n (optDelta n) = 0 := by
  simp only [optDelta, hn, ↓reduceDIte]
  exact (Classical.choose_spec (exists_kktGap_eq_zero hn)).2.2

private lemma optDelta_mem_Icc {n : ℕ} (hn : 3 ≤ n) : optDelta n ∈ Set.Icc (1 / 2) 1 :=
  ⟨(optDelta_gt_half hn).le, (optDelta_lt_one hn).le⟩

private noncomputable def optScale (n : ℕ) : ℝ :=
  sumTwL n (optDelta n) / (optDelta n) ^ 2

private lemma sumTwL_optDelta_pos {n : ℕ} (hn : 3 ≤ n) : 0 < sumTwL n (optDelta n) := by
  have hd := optDelta_mem_Icc hn
  have h1 := mul_pos (ew1_pos hn) (kktL1_pos hn (optDelta n))
  have h2 := mul_pos (tw2_pos hn) (kktL2_pos hn hd)
  have h3 := mul_nonneg (tw3_nonneg hn) (kktL3_nonneg hn hd)
  simp only [sumTwL, show tw1 n = ew1 n from by rw [tw1_def, ew1_def]]; linarith

private lemma sumEwL_optDelta_pos {n : ℕ} (hn : 3 ≤ n) : 0 < sumEwL n (optDelta n) := by
  have hd := optDelta_mem_Icc hn
  have h1 := mul_pos (ew1_pos hn) (kktL1_pos hn (optDelta n))
  have h2 := mul_pos (ew2_pos hn) (kktL2_pos hn hd)
  have h3 := mul_nonneg (ew3_nonneg hn) (kktL3_nonneg hn hd)
  simp only [sumEwL]; linarith

private lemma optScale_pos {n : ℕ} (hn : 3 ≤ n) : 0 < optScale n :=
  div_pos (sumTwL_optDelta_pos hn) (sq_pos_of_pos (by linarith [optDelta_gt_half hn]))

private lemma optScale_eq_ew {n : ℕ} (hn : 3 ≤ n) :
    optScale n = sumEwL n (optDelta n) / (1 - optDelta n) ^ 2 := by
  have hgap := kktGap_optDelta hn
  have hd_ne : (optDelta n) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith [optDelta_gt_half hn])).ne'
  have h1d_ne : (1 - optDelta n) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (by linarith [optDelta_lt_one hn])).ne'
  rw [optScale, div_eq_div_iff hd_ne h1d_ne]
  simp only [kktGap] at hgap; linarith

/-- Optimal first eigenvalue `\lambda_{1, n}^*` for the inner ellipsoid problem. -/
noncomputable def optEig1 (n : ℕ) : ℝ :=
  if 3 ≤ n then √(kktL1 n (optDelta n) / optScale n) else 0

/-- Optimal second eigenvalue `\lambda_{2, n}^*` for the inner ellipsoid problem. -/
noncomputable def optEig2 (n : ℕ) : ℝ :=
  if 3 ≤ n then √(kktL2 n (optDelta n) / optScale n) else 0

/-- Optimal third eigenvalue `\lambda_{3, n}^*` for the inner ellipsoid problem
(chosen equal to `optAlpha 3` at `n = 3`). -/
noncomputable def optEig3 (n : ℕ) : ℝ :=
  if 4 ≤ n then √(kktL3 n (optDelta n) / optScale n)
  else if n = 3 then (optEig1 3 + 2 * optEig2 3) / 3
  else 0

/-- Optimal diagonal matrix parameter `\alpha_n` of the inner Löwner–John ellipsoid. -/
noncomputable def optAlpha (n : ℕ) : ℝ :=
  if 3 ≤ n then ew1 n * optEig1 n + ew2 n * optEig2 n + ew3 n * optEig3 n else 0

/-- Optimal adjacent-pair matrix parameter `\beta_n` of the inner Löwner–John ellipsoid. -/
noncomputable def optBeta (n : ℕ) : ℝ :=
  if 4 ≤ n then
    (2 / ((n : ℝ) * ((n : ℝ) - 1))) * (optEig1 n - optEig3 n) +
      (((n : ℝ) - 4) / ((n : ℝ) * ((n : ℝ) - 2))) * (optEig2 n - optEig3 n)
  else if n = 3 then (optEig1 3 - optEig2 3) / 3
  else 0

/-- Optimal disjoint-pair matrix parameter `\gamma_n` of the inner Löwner–John ellipsoid. -/
noncomputable def optGamma (n : ℕ) : ℝ :=
  if 4 ≤ n then
    (2 / ((n : ℝ) * ((n : ℝ) - 1))) * (optEig1 n - optEig3 n) -
      (4 / ((n : ℝ) * ((n : ℝ) - 2))) * (optEig2 n - optEig3 n)
  else if n = 3 then 2 * optBeta 3
  else 0

/-- Strict positivity of `optEig1` for `3 \le n`. -/
theorem optEig1_pos {n : ℕ} (hn : 3 ≤ n) : 0 < optEig1 n := by
  simp only [optEig1, hn, ↓reduceIte]
  exact Real.sqrt_pos.mpr (div_pos (kktL1_pos hn (optDelta n)) (optScale_pos hn))

/-- Strict positivity of `optEig2` for `3 \le n`. -/
theorem optEig2_pos {n : ℕ} (hn : 3 ≤ n) : 0 < optEig2 n := by
  simp only [optEig2, hn, ↓reduceIte]
  exact Real.sqrt_pos.mpr (div_pos (kktL2_pos hn (optDelta_mem_Icc hn)) (optScale_pos hn))

/-- Strict positivity of `optEig3` for `3 \le n`. -/
theorem optEig3_pos {n : ℕ} (hn : 3 ≤ n) : 0 < optEig3 n := by
  obtain rfl | hn4 := eq_or_lt_of_le hn
  · simp only [optEig3, show ¬ 4 ≤ 3 by omega, ↓reduceIte]
    linarith [optEig1_pos le_rfl, optEig2_pos le_rfl]
  · have hn4' : 4 ≤ n := hn4
    simp only [optEig3, hn4', ↓reduceIte]
    exact Real.sqrt_pos.mpr (div_pos (kktL3_pos hn4' (optDelta_mem_Icc hn)) (optScale_pos hn))

private lemma optEig1_sq {n : ℕ} (hn : 3 ≤ n) :
    (optEig1 n) ^ 2 = kktL1 n (optDelta n) / optScale n := by
  simp only [optEig1, hn, ↓reduceIte]
  exact Real.sq_sqrt (div_pos (kktL1_pos hn (optDelta n)) (optScale_pos hn)).le

private lemma optEig2_sq {n : ℕ} (hn : 3 ≤ n) :
    (optEig2 n) ^ 2 = kktL2 n (optDelta n) / optScale n := by
  simp only [optEig2, hn, ↓reduceIte]
  exact Real.sq_sqrt (div_pos (kktL2_pos hn (optDelta_mem_Icc hn)) (optScale_pos hn)).le

private lemma optEig3_sq_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (optEig3 n) ^ 2 = kktL3 n (optDelta n) / optScale n := by
  simp only [optEig3, hn, ↓reduceIte]
  exact Real.sq_sqrt (div_pos (kktL3_pos hn (optDelta_mem_Icc (by omega)))
    (optScale_pos (by omega))).le

/-- Eigenvalue ordering `optEig2 n ≤ optEig1 n` for `3 ≤ n`. -/
theorem optEig2_le_optEig1 {n : ℕ} (hn : 3 ≤ n) : optEig2 n ≤ optEig1 n := by
  have hd1 : 1 / 2 < optDelta n := optDelta_gt_half hn
  have hd2 : optDelta n < 1 := optDelta_lt_one hn
  have hS : 0 < optScale n := optScale_pos hn
  have hle : kktL2 n (optDelta n) ≤ kktL1 n (optDelta n) := by
    rw [kktL1, kktL2]
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h0 : (n : ℝ) ≠ 0 := by linarith
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hden1 : 0 < 2 * ((1 - optDelta n) * tw1 n + optDelta n * ew1 n) :=
      denom1_pos hn (optDelta n)
    have hden2 : 0 < 2 * ((1 - optDelta n) * tw2 n + optDelta n * ew2 n) :=
      denom2_pos hn ⟨hd1.le, hd2.le⟩
    rw [div_le_div_iff₀ hden2 hden1]
    have hdiff : ((n : ℝ) - 1) * (2 * ((1 - optDelta n) * tw1 n + optDelta n * ew1 n)) -
        1 * (2 * ((1 - optDelta n) * tw2 n + optDelta n * ew2 n)) =
        -4 * (1 - optDelta n) / ((n : ℝ) - 2) := by
      rw [tw1_def, ew1_def, tw2_def, ew2_def]; field_simp; ring
    have hneg : -4 * (1 - optDelta n) / ((n : ℝ) - 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hsq : (optEig2 n) ^ 2 ≤ (optEig1 n) ^ 2 := by
    rw [optEig2_sq hn, optEig1_sq hn]
    exact div_le_div_of_nonneg_right hle hS.le
  nlinarith [optEig1_pos hn, optEig2_pos hn]

/-- Eigenvalue ordering `optEig3 n ≤ optEig2 n` for `4 ≤ n`. -/
theorem optEig3_le_optEig2 {n : ℕ} (hn : 4 ≤ n) : optEig3 n ≤ optEig2 n := by
  have hn3 : 3 ≤ n := by omega
  have hd1 : 1 / 2 < optDelta n := optDelta_gt_half hn3
  have hd2 : optDelta n < 1 := optDelta_lt_one hn3
  have hS : 0 < optScale n := optScale_pos hn3
  have hle : kktL3 n (optDelta n) ≤ kktL2 n (optDelta n) := by
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
    have hden2 : 0 < 2 * ((1 - optDelta n) * tw2 n + optDelta n * ew2 n) :=
      denom2_pos hn3 ⟨hd1.le, hd2.le⟩
    have hden3 : 0 < 2 * ((1 - optDelta n) * tw3 n + optDelta n * ew3 n) :=
      denom3_pos hn ⟨hd1.le, hd2.le⟩
    rw [kktL3, kktL2, choose_two_sub_self_cast (by omega), div_le_div_iff₀ hden3 hden2]
    have hdiff : ((n : ℝ) * ((n : ℝ) - 3) / 2) *
          (2 * ((1 - optDelta n) * tw2 n + optDelta n * ew2 n)) -
        ((n : ℝ) - 1) * (2 * ((1 - optDelta n) * tw3 n + optDelta n * ew3 n)) =
        -2 * ((n : ℝ) - 3) * (1 - optDelta n) := by
      rw [tw2_def, ew2_def, tw3_def, ew3_def]; field_simp; ring
    have hneg : -2 * ((n : ℝ) - 3) * (1 - optDelta n) ≤ 0 := by nlinarith
    linarith
  have hsq : (optEig3 n) ^ 2 ≤ (optEig2 n) ^ 2 := by
    rw [optEig3_sq_of_four_le hn, optEig2_sq hn3]
    exact div_le_div_of_nonneg_right hle hS.le
  nlinarith [optEig2_pos hn3, optEig3_pos hn3]

private lemma eigVal_opt_all {n : ℕ} (hn : 3 ≤ n) :
    eigVal1 n (optAlpha n) (optBeta n) (optGamma n) = optEig1 n ∧
      eigVal2 n (optAlpha n) (optBeta n) (optGamma n) = optEig2 n ∧
      eigVal3 (optAlpha n) (optBeta n) (optGamma n) = optEig3 n := by
  obtain rfl | hn4 := eq_or_lt_of_le hn
  · simp only [eigVal1_def, eigVal2_def, eigVal3_def, optAlpha, optBeta, optGamma, optEig3,
      ew1_def, ew2_def, ew3_def, show (3 : ℕ) ≤ 3 by omega, show ¬ 4 ≤ 3 by omega, ↓reduceIte]
    norm_num
    exact ⟨by ring, by ring, by ring⟩
  · have hn4' : 4 ≤ n := hn4
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4'
    have h0 : (n : ℝ) ≠ 0 := by linarith
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    rw [eigVal1_eq_ratPoly (by omega), eigVal2_def, eigVal3_def]
    simp only [optAlpha, optBeta, optGamma, ew1_def, ew2_def, ew3_def, hn, hn4', ↓reduceIte]
    exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- Evaluation of `eigVal1` at `(optAlpha n, optBeta n, optGamma n)` for `3 \le n`. -/
theorem eigVal1_opt {n : ℕ} (hn : 3 ≤ n) :
    eigVal1 n (optAlpha n) (optBeta n) (optGamma n) = optEig1 n :=
  (eigVal_opt_all hn).1

/-- Evaluation of `eigVal2` at `(optAlpha n, optBeta n, optGamma n)` for `3 \le n`. -/
theorem eigVal2_opt {n : ℕ} (hn : 3 ≤ n) :
    eigVal2 n (optAlpha n) (optBeta n) (optGamma n) = optEig2 n :=
  (eigVal_opt_all hn).2.1

/-- Evaluation of `eigVal3` at `(optAlpha n, optBeta n, optGamma n)` for `3 \le n`. -/
theorem eigVal3_opt {n : ℕ} (hn : 3 ≤ n) :
    eigVal3 (optAlpha n) (optBeta n) (optGamma n) = optEig3 n :=
  (eigVal_opt_all hn).2.2

private lemma tw3_mul_optEig3_sq {n : ℕ} (hn : 3 ≤ n) :
    tw3 n * (optEig3 n) ^ 2 = tw3 n * (kktL3 n (optDelta n) / optScale n) := by
  obtain rfl | hn4 := eq_or_lt_of_le hn
  · simp [tw3_def]
  · rw [optEig3_sq_of_four_le hn4]

private lemma ew3_mul_optEig3_sq {n : ℕ} (hn : 3 ≤ n) :
    ew3 n * (optEig3 n) ^ 2 = ew3 n * (kktL3 n (optDelta n) / optScale n) := by
  obtain rfl | hn4 := eq_or_lt_of_le hn
  · simp [ew3_def]
  · rw [optEig3_sq_of_four_le hn4]

/-- Strict upper bound `optDelta n < 2 / 3` for `3 ≤ n`. -/
theorem optDelta_lt_two_thirds {n : ℕ} (hn : 3 ≤ n) : optDelta n < 2 / 3 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ⟨h0, h1, h2⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 ∧ (n : ℝ) - 2 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  let d := optDelta n
  have hd_lt : d < 1 := optDelta_lt_one hn
  have htw2_le : tw2 n ≤ 4 * ew2 n := by
    have hdiff : 4 * ew2 n - tw2 n = 4 * ((n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) - 2)) := by
      rw [tw2_def, ew2_def]; field_simp; ring
    linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 4 * ((n : ℝ) - 3))
      (by nlinarith : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 2))]
  have htw3_le : tw3 n ≤ 4 * ew3 n := by
    obtain rfl | hn4 := eq_or_lt_of_le hn
    · simp [tw3_def, ew3_def]
    · have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hdiff : 4 * ew3 n - tw3 n =
          ((n : ℝ) - 3) * ((n : ℝ) - 4) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
        rw [tw3_def, ew3_def]; field_simp; ring
      linarith [div_nonneg (by nlinarith : (0 : ℝ) ≤ ((n : ℝ) - 3) * ((n : ℝ) - 4))
        (by nlinarith : (0 : ℝ) ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2))]
  have hsum_lt : sumTwL n d < 4 * sumEwL n d := by
    have hL1 := mul_pos (ew1_pos hn) (kktL1_pos hn d)
    have hL2 := mul_le_mul_of_nonneg_right htw2_le (kktL2_pos hn (optDelta_mem_Icc hn)).le
    have hL3 := mul_le_mul_of_nonneg_right htw3_le (kktL3_nonneg hn (optDelta_mem_Icc hn))
    simp only [sumTwL, sumEwL, show tw1 n = ew1 n from by rw [tw1_def, ew1_def]]; linarith
  have hgap : (1 - d) ^ 2 * sumTwL n d = d ^ 2 * sumEwL n d := by
    have h := kktGap_optDelta hn; simp only [kktGap] at h; linarith
  have h1d_sq : 0 < (1 - d) ^ 2 := sq_pos_of_pos (by linarith)
  have hd_sq : d ^ 2 < 4 * (1 - d) ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_left hsum_lt h1d_sq, sumEwL_optDelta_pos hn]
  nlinarith

/-- Monotonicity of the standardized squared norm of a cut vector in `m = |S|(n - |S|)` (`3 ≤ n`).
-/
theorem cut_spectral_sum_mono {n : ℕ} (hn : 3 ≤ n) {m₁ m₂ : ℝ} (hle : m₁ ≤ m₂)
    (hm₁ : n = 3 → m₁ * (m₁ - 2) = 0) (hm₂ : n = 3 → m₂ * (m₂ - 2) = 0) :
    (optEig1 n)⁻¹ ^ 2 * ((m₁ / (n.choose 2 : ℝ) - optDelta n) ^ 2 * (n.choose 2 : ℝ)) +
        (optEig2 n)⁻¹ ^ 2 * (m₁ * ((n : ℝ) ^ 2 - 4 * m₁) / ((n : ℝ) * ((n : ℝ) - 2))) +
        (optEig3 n)⁻¹ ^ 2 * (2 * m₁ * (m₁ - (n : ℝ) + 1) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) ≤
      (optEig1 n)⁻¹ ^ 2 * ((m₂ / (n.choose 2 : ℝ) - optDelta n) ^ 2 * (n.choose 2 : ℝ)) +
        (optEig2 n)⁻¹ ^ 2 * (m₂ * ((n : ℝ) ^ 2 - 4 * m₂) / ((n : ℝ) * ((n : ℝ) - 2))) +
        (optEig3 n)⁻¹ ^ 2 * (2 * m₂ * (m₂ - (n : ℝ) + 1) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
  let d := optDelta n
  have hd23 : d < 2 / 3 := optDelta_lt_two_thirds hn
  have hS : 0 < optScale n := optScale_pos hn
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ⟨h0, h1, h2⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 ∧ (n : ℝ) - 2 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  have hlin {m : ℝ} (hm : n = 3 → m * (m - 2) = 0) :
      (optEig1 n)⁻¹ ^ 2 * ((m / (n.choose 2 : ℝ) - d) ^ 2 * (n.choose 2 : ℝ)) +
          (optEig2 n)⁻¹ ^ 2 * (m * ((n : ℝ) ^ 2 - 4 * m) / ((n : ℝ) * ((n : ℝ) - 2))) +
          (optEig3 n)⁻¹ ^ 2 * (2 * m * (m - (n : ℝ) + 1) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) =
        optScale n * (2 * d ^ 2 + 4 * (2 - 3 * d) / ((n : ℝ) * ((n : ℝ) - 1)) * m) := by
    have hSne : optScale n ≠ 0 := hS.ne'
    have hL1_ne : kktL1 n d ≠ 0 := (kktL1_pos hn d).ne'
    have hL2_ne : kktL2 n d ≠ 0 := (kktL2_pos hn (optDelta_mem_Icc hn)).ne'
    have hden1 : (1 - d) * tw1 n + d * ew1 n ≠ 0 := by linarith [denom1_pos hn d]
    have hden2 : (1 - d) * tw2 n + d * ew2 n ≠ 0 :=
      by linarith [denom2_pos hn (optDelta_mem_Icc hn)]
    dsimp only [d] at hden1 hden2 ⊢
    rw [inv_pow, inv_pow, inv_pow, optEig1_sq hn, optEig2_sq hn]
    obtain rfl | hn4 := eq_or_lt_of_le hn
    · rw [tw1_def, ew1_def] at hden1
      rw [tw2_def, ew2_def] at hden2
      rcases mul_eq_zero.1 (hm rfl) with rfl | hm2
      · simp only [choose_two_cast, kktL1, kktL2, tw1_def, ew1_def, tw2_def, ew2_def]
        push_cast at hden1 hden2 ⊢
        field_simp; ring
      · have hm_eq : m = 2 := by linarith
        subst hm_eq
        simp only [choose_two_cast, kktL1, kktL2, tw1_def, ew1_def, tw2_def, ew2_def]
        push_cast at hden1 hden2 ⊢
        norm_num; field_simp; ring
    · have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
      have hL3_ne : kktL3 n (optDelta n) ≠ 0 := (kktL3_pos hn4 (optDelta_mem_Icc hn)).ne'
      have hden3 : (1 - optDelta n) * tw3 n + optDelta n * ew3 n ≠ 0 :=
        by linarith [denom3_pos hn4 (optDelta_mem_Icc hn)]
      rw [optEig3_sq_of_four_le hn4, choose_two_cast, kktL1, kktL2, kktL3,
        choose_two_sub_self_cast hn, tw1_def, ew1_def, tw2_def, ew2_def, tw3_def, ew3_def]
      rw [tw1_def, ew1_def] at hden1
      rw [tw2_def, ew2_def] at hden2
      rw [tw3_def, ew3_def] at hden3
      field_simp
      ring
  rw [hlin hm₁, hlin hm₂]
  refine mul_le_mul_of_nonneg_left ?_ hS.le
  have hcoeff : 0 ≤ 4 * (2 - 3 * d) / ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (by linarith) (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left hle hcoeff]

/-- Tightness of the triangle-inequality quadratic constraint at the KKT solution (`3 \le n`). -/
theorem triQuadForm_opt {n : ℕ} (hn : 3 ≤ n) :
    triQuadForm n (optAlpha n) (optBeta n) (optGamma n) = (optDelta n) ^ 2 := by
  have htw_ne : sumTwL n (optDelta n) ≠ 0 := (sumTwL_optDelta_pos hn).ne'
  have hd_ne : (optDelta n) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith [optDelta_gt_half hn])).ne'
  rw [triQuadForm_eq_sum_sq hn, eigVal1_opt hn, eigVal2_opt hn, eigVal3_opt hn,
    optEig1_sq hn, optEig2_sq hn, tw3_mul_optEig3_sq hn,
    show tw1 n * (kktL1 n (optDelta n) / optScale n) +
        tw2 n * (kktL2 n (optDelta n) / optScale n) +
        tw3 n * (kktL3 n (optDelta n) / optScale n) =
      sumTwL n (optDelta n) / optScale n by simp only [sumTwL]; ring, optScale]
  field_simp

/-- Tightness of the diameter quadratic constraint at the KKT solution (`3 \le n`). -/
theorem diamQuadForm_opt {n : ℕ} (hn : 3 ≤ n) :
    diamQuadForm n (optAlpha n) (optBeta n) (optGamma n) = (1 - optDelta n) ^ 2 := by
  have hew_ne : sumEwL n (optDelta n) ≠ 0 := (sumEwL_optDelta_pos hn).ne'
  have h1d_ne : (1 - optDelta n) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (by linarith [optDelta_lt_one hn])).ne'
  rw [diamQuadForm_eq_sum_sq hn, eigVal1_opt hn, eigVal2_opt hn, eigVal3_opt hn,
    optEig1_sq hn, optEig2_sq hn, ew3_mul_optEig3_sq hn,
    show ew1 n * (kktL1 n (optDelta n) / optScale n) +
        ew2 n * (kktL2 n (optDelta n) / optScale n) +
        ew3 n * (kktL3 n (optDelta n) / optScale n) =
      sumEwL n (optDelta n) / optScale n by simp only [sumEwL]; ring, optScale_eq_ew hn]
  field_simp

/-- Feasibility of `(optAlpha n, optBeta n, optGamma n, optDelta n)` for `3 \le n`. -/
theorem isInnerOptFeasible_opt {n : ℕ} (hn : 3 ≤ n) :
    IsInnerOptFeasible n (optAlpha n) (optBeta n) (optGamma n) (optDelta n) := by
  rw [isInnerOptFeasible_iff, isUnrepairedInnerFeasible_iff]
  refine ⟨by linarith [optDelta_gt_half hn], (optDelta_lt_one hn).le, ?_, ?_, ?_,
    (triQuadForm_opt hn).le, (diamQuadForm_opt hn).le⟩
  · rw [eigVal1_opt hn]; exact optEig1_pos hn
  · rw [eigVal2_opt hn]; exact optEig2_pos hn
  · rw [eigVal3_opt hn]; exact optEig3_pos hn

private lemma weighted_three_mul_le {a1 a2 a3 x1 x2 x3 y1 y2 y3 B C : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 = B ^ 2)
    (hy : a1 * y1 ^ 2 + a2 * y2 ^ 2 + a3 * y3 ^ 2 ≤ C ^ 2) :
    a1 * x1 * y1 + a2 * x2 * y2 + a3 * x3 * y3 ≤ B * C := by
  have hdiff :
      (a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2) * (a1 * y1 ^ 2 + a2 * y2 ^ 2 + a3 * y3 ^ 2) -
        (a1 * x1 * y1 + a2 * x2 * y2 + a3 * x3 * y3) ^ 2 =
        a1 * a2 * (x1 * y2 - x2 * y1) ^ 2 + a1 * a3 * (x1 * y3 - x3 * y1) ^ 2 +
          a2 * a3 * (x2 * y3 - x3 * y2) ^ 2 := by ring
  have hnonneg :
      0 ≤ a1 * a2 * (x1 * y2 - x2 * y1) ^ 2 + a1 * a3 * (x1 * y3 - x3 * y1) ^ 2 +
        a2 * a3 * (x2 * y3 - x3 * y2) ^ 2 := by positivity
  have hsq : (a1 * x1 * y1 + a2 * x2 * y2 + a3 * x3 * y3) ^ 2 ≤ (B * C) ^ 2 := by
    calc (a1 * x1 * y1 + a2 * x2 * y2 + a3 * x3 * y3) ^ 2
        ≤ B ^ 2 * (a1 * y1 ^ 2 + a2 * y2 ^ 2 + a3 * y3 ^ 2) := by rw [← hx]; linarith
      _ ≤ B ^ 2 * C ^ 2 := by gcongr
      _ = (B * C) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hB hC)).2

private lemma kkt_linear_bound {n : ℕ} (hn : 3 ≤ n) {α β γ δ : ℝ}
    (hfeas : IsInnerOptFeasible n α β γ δ) :
    eigVal1 n α β γ / optEig1 n +
        ((n - 1 : ℕ) : ℝ) * (eigVal2 n α β γ / optEig2 n) +
        ((n.choose 2 - n : ℕ) : ℝ) * (eigVal3 α β γ / optEig3 n) ≤
      1 + ((n - 1 : ℕ) : ℝ) + ((n.choose 2 - n : ℕ) : ℝ) := by
  rcases (isInnerOptFeasible_iff.1 hfeas) with ⟨hδ0, hδ1, hU⟩
  rcases (isUnrepairedInnerFeasible_iff.1 hU) with ⟨-, -, -, htri, hdiam⟩
  have hd_pos : 0 < optDelta n := by linarith [optDelta_gt_half hn]
  have h1d_pos : 0 < 1 - optDelta n := by linarith [optDelta_lt_one hn]
  have hS_pos : 0 < optScale n := optScale_pos hn
  let μ1 := optScale n * (1 - optDelta n)
  let μ2 := optScale n * optDelta n
  have hμ1 : 0 ≤ μ1 := mul_nonneg hS_pos.le h1d_pos.le
  have hμ2 : 0 ≤ μ2 := mul_nonneg hS_pos.le hd_pos.le
  have hcs_tri :
      tw1 n * optEig1 n * eigVal1 n α β γ + tw2 n * optEig2 n * eigVal2 n α β γ +
          tw3 n * optEig3 n * eigVal3 α β γ ≤ optDelta n * δ := by
    refine weighted_three_mul_le (by rw [tw1_def, ← ew1_def]; exact (ew1_pos hn).le)
      (tw2_pos hn).le (tw3_nonneg hn) hd_pos.le hδ0 ?_
      (by rwa [← triQuadForm_eq_sum_sq hn])
    rw [← eigVal1_opt hn, ← eigVal2_opt hn, ← eigVal3_opt hn, ← triQuadForm_eq_sum_sq hn,
      triQuadForm_opt hn]
  have hcs_diam :
      ew1 n * optEig1 n * eigVal1 n α β γ + ew2 n * optEig2 n * eigVal2 n α β γ +
          ew3 n * optEig3 n * eigVal3 α β γ ≤ (1 - optDelta n) * (1 - δ) := by
    refine weighted_three_mul_le (ew1_pos hn).le (ew2_pos hn).le (ew3_nonneg hn) h1d_pos.le
      (by linarith) ?_ (by rwa [← diamQuadForm_eq_sum_sq hn])
    rw [← eigVal1_opt hn, ← eigVal2_opt hn, ← eigVal3_opt hn, ← diamQuadForm_eq_sum_sq hn,
      diamQuadForm_opt hn]
  have hSne : optScale n ≠ 0 := hS_pos.ne'
  have hstat1 : 2 * (μ1 * tw1 n + μ2 * ew1 n) * (optEig1 n) ^ 2 = 1 := by
    have hden : (1 - optDelta n) * tw1 n + optDelta n * ew1 n ≠ 0 :=
      by linarith [denom1_pos hn (optDelta n)]
    rw [optEig1_sq hn]; simp only [μ1, μ2, kktL1]; field_simp
  have hstat2 : 2 * (μ1 * tw2 n + μ2 * ew2 n) * (optEig2 n) ^ 2 = ((n - 1 : ℕ) : ℝ) := by
    have hden : (1 - optDelta n) * tw2 n + optDelta n * ew2 n ≠ 0 :=
      by linarith [denom2_pos hn (optDelta_mem_Icc hn)]
    rw [optEig2_sq hn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp only [μ1, μ2, kktL2]; field_simp
  have hstat3 : 2 * (μ1 * tw3 n + μ2 * ew3 n) * (optEig3 n) ^ 2 = ((n.choose 2 - n : ℕ) : ℝ) := by
    obtain rfl | hn4 := eq_or_lt_of_le hn
    · simp [tw3_def, ew3_def]
    · have hden : (1 - optDelta n) * tw3 n + optDelta n * ew3 n ≠ 0 :=
        by linarith [denom3_pos hn4 (optDelta_mem_Icc hn)]
      rw [optEig3_sq_of_four_le hn4]; simp only [μ1, μ2, kktL3]; field_simp
  have hc1 : 1 / optEig1 n = 2 * (μ1 * tw1 n + μ2 * ew1 n) * optEig1 n := by
    rw [div_eq_iff (optEig1_pos hn).ne']; linear_combination -hstat1
  have hc2 : ((n - 1 : ℕ) : ℝ) / optEig2 n = 2 * (μ1 * tw2 n + μ2 * ew2 n) * optEig2 n := by
    rw [div_eq_iff (optEig2_pos hn).ne']; linear_combination -hstat2
  have hc3 :
      ((n.choose 2 - n : ℕ) : ℝ) / optEig3 n = 2 * (μ1 * tw3 n + μ2 * ew3 n) * optEig3 n := by
    rw [div_eq_iff (optEig3_pos hn).ne']; linear_combination -hstat3
  have hlhs :
      eigVal1 n α β γ / optEig1 n +
          ((n - 1 : ℕ) : ℝ) * (eigVal2 n α β γ / optEig2 n) +
          ((n.choose 2 - n : ℕ) : ℝ) * (eigVal3 α β γ / optEig3 n) =
        2 * μ1 * (tw1 n * optEig1 n * eigVal1 n α β γ + tw2 n * optEig2 n * eigVal2 n α β γ +
            tw3 n * optEig3 n * eigVal3 α β γ) +
          2 * μ2 * (ew1 n * optEig1 n * eigVal1 n α β γ + ew2 n * optEig2 n * eigVal2 n α β γ +
            ew3 n * optEig3 n * eigVal3 α β γ) := by
    calc eigVal1 n α β γ / optEig1 n +
          ((n - 1 : ℕ) : ℝ) * (eigVal2 n α β γ / optEig2 n) +
          ((n.choose 2 - n : ℕ) : ℝ) * (eigVal3 α β γ / optEig3 n)
        = (1 / optEig1 n) * eigVal1 n α β γ +
            (((n - 1 : ℕ) : ℝ) / optEig2 n) * eigVal2 n α β γ +
            (((n.choose 2 - n : ℕ) : ℝ) / optEig3 n) * eigVal3 α β γ := by ring
      _ = _ := by rw [hc1, hc2, hc3]; ring
  have hrhs :
      1 + ((n - 1 : ℕ) : ℝ) + ((n.choose 2 - n : ℕ) : ℝ) =
        2 * optScale n * optDelta n * (1 - optDelta n) := by
    have hopt_tri : tw1 n * (optEig1 n) ^ 2 + tw2 n * (optEig2 n) ^ 2 +
        tw3 n * (optEig3 n) ^ 2 = (optDelta n) ^ 2 := by
      rw [← eigVal1_opt hn, ← eigVal2_opt hn, ← eigVal3_opt hn, ← triQuadForm_eq_sum_sq hn,
        triQuadForm_opt hn]
    have hopt_diam : ew1 n * (optEig1 n) ^ 2 + ew2 n * (optEig2 n) ^ 2 +
        ew3 n * (optEig3 n) ^ 2 = (1 - optDelta n) ^ 2 := by
      rw [← eigVal1_opt hn, ← eigVal2_opt hn, ← eigVal3_opt hn, ← diamQuadForm_eq_sum_sq hn,
        diamQuadForm_opt hn]
    calc 1 + ((n - 1 : ℕ) : ℝ) + ((n.choose 2 - n : ℕ) : ℝ)
        = 2 * μ1 * (tw1 n * (optEig1 n) ^ 2 + tw2 n * (optEig2 n) ^ 2 +
              tw3 n * (optEig3 n) ^ 2) +
            2 * μ2 * (ew1 n * (optEig1 n) ^ 2 + ew2 n * (optEig2 n) ^ 2 +
              ew3 n * (optEig3 n) ^ 2) := by linear_combination -hstat1 - hstat2 - hstat3
      _ = 2 * μ1 * (optDelta n) ^ 2 + 2 * μ2 * (1 - optDelta n) ^ 2 := by rw [hopt_tri, hopt_diam]
      _ = 2 * optScale n * optDelta n * (1 - optDelta n) := by simp only [μ1, μ2]; ring
  have hcancel :
      2 * μ1 * (optDelta n * δ) + 2 * μ2 * ((1 - optDelta n) * (1 - δ)) =
        2 * optScale n * optDelta n * (1 - optDelta n) := by simp only [μ1, μ2]; ring
  rw [hlhs, hrhs, ← hcancel]; nlinarith

private lemma innerLogDetObj_sub_opt {n : ℕ} (hn : 3 ≤ n) {α β γ δ : ℝ}
    (hfeas : IsInnerOptFeasible n α β γ δ) :
    innerLogDetObj n α β γ - innerLogDetObj n (optAlpha n) (optBeta n) (optGamma n) =
      Real.log (eigVal1 n α β γ / optEig1 n) +
        ((n - 1 : ℕ) : ℝ) * Real.log (eigVal2 n α β γ / optEig2 n) +
        ((n.choose 2 - n : ℕ) : ℝ) * Real.log (eigVal3 α β γ / optEig3 n) := by
  rcases isUnrepairedInnerFeasible_iff.1 (isInnerOptFeasible_iff.1 hfeas).2.2 with
    ⟨h1, h2, h3, -, -⟩
  have ho1 := optEig1_pos hn; have ho2 := optEig2_pos hn; have ho3 := optEig3_pos hn
  rw [innerLogDetObj_def, innerLogDetObj_def, innerDetProd_def, innerDetProd_def,
    eigVal1_opt hn, eigVal2_opt hn, eigVal3_opt hn,
    Real.log_mul (mul_pos h1 (pow_pos h2 _)).ne' (pow_pos h3 _).ne',
    Real.log_mul h1.ne' (pow_pos h2 _).ne', Real.log_pow, Real.log_pow,
    Real.log_mul (mul_pos ho1 (pow_pos ho2 _)).ne' (pow_pos ho3 _).ne',
    Real.log_mul ho1.ne' (pow_pos ho2 _).ne', Real.log_pow, Real.log_pow,
    Real.log_div h1.ne' ho1.ne', Real.log_div h2.ne' ho2.ne', Real.log_div h3.ne' ho3.ne']
  ring

/-- Global optimality of `(optAlpha n, optBeta n, optGamma n)` for `innerLogDetObj` (`3 \le n`). -/
theorem innerLogDetObj_le_opt {n : ℕ} (hn : 3 ≤ n) {α β γ δ : ℝ}
    (hfeas : IsInnerOptFeasible n α β γ δ) :
    innerLogDetObj n α β γ ≤ innerLogDetObj n (optAlpha n) (optBeta n) (optGamma n) := by
  rcases isUnrepairedInnerFeasible_iff.1 (isInnerOptFeasible_iff.1 hfeas).2.2 with
    ⟨h1, h2, h3, -, -⟩
  have hlin := kkt_linear_bound hn hfeas
  have hdiff := innerLogDetObj_sub_opt hn hfeas
  have hlog1 := Real.log_le_sub_one_of_pos (div_pos h1 (optEig1_pos hn))
  have hlog2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos h2 (optEig2_pos hn))) (Nat.cast_nonneg (n - 1))
  have hlog3 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos h3 (optEig3_pos hn))) (Nat.cast_nonneg (n.choose 2 - n))
  linarith

/-- Global optimality of `(optAlpha n, optBeta n, optGamma n)` for `innerDetProd` (`3 \le n`). -/
theorem innerDetProd_le_opt {n : ℕ} (hn : 3 ≤ n) {α β γ δ : ℝ}
    (hfeas : IsInnerOptFeasible n α β γ δ) :
    innerDetProd n α β γ ≤ innerDetProd n (optAlpha n) (optBeta n) (optGamma n) := by
  have hlog := innerLogDetObj_le_opt hn hfeas
  rw [innerLogDetObj_def, innerLogDetObj_def] at hlog
  exact (Real.log_le_log_iff (innerDetProd_pos_of_isInnerOptFeasible hfeas)
    (innerDetProd_pos_of_isInnerOptFeasible (isInnerOptFeasible_opt hn))).mp hlog

private lemma eigVal_eq_opt_of_innerLogDetObj_eq {n : ℕ} (hn : 3 ≤ n) {α β γ δ : ℝ}
    (hfeas : IsInnerOptFeasible n α β γ δ)
    (hobj : innerLogDetObj n α β γ = innerLogDetObj n (optAlpha n) (optBeta n) (optGamma n)) :
    eigVal1 n α β γ = optEig1 n ∧ eigVal2 n α β γ = optEig2 n ∧
      (4 ≤ n → eigVal3 α β γ = optEig3 n) ∧ δ = optDelta n := by
  have hlin := kkt_linear_bound hn hfeas
  have hdiff := innerLogDetObj_sub_opt hn hfeas
  rcases (isInnerOptFeasible_iff.1 hfeas) with ⟨hδ0, hδ1, hU⟩
  rcases (isUnrepairedInnerFeasible_iff.1 hU) with ⟨h1, h2, h3, htri, hdiam⟩
  have ho1 := optEig1_pos hn; have ho2 := optEig2_pos hn; have ho3 := optEig3_pos hn
  have hlog1 := Real.log_le_sub_one_of_pos (div_pos h1 ho1)
  have hm2_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have h2' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h2 ho2)) hm2_pos.le
  have h3' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h3 ho3))
    (Nat.cast_nonneg (n.choose 2 - n))
  have heq1 : eigVal1 n α β γ = optEig1 n := by
    by_contra hne
    linarith [Real.log_lt_sub_one_of_pos (div_pos h1 ho1) ((div_eq_one_iff_eq ho1.ne').not.mpr hne)]
  have heq2 : eigVal2 n α β γ = optEig2 n := by
    by_contra hne
    linarith [mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos h2 ho2) ((div_eq_one_iff_eq ho2.ne').not.mpr hne))
      hm2_pos]
  have heq3 : 4 ≤ n → eigVal3 α β γ = optEig3 n := fun hn4 ↦ by
    have hm3_pos : (0 : ℝ) < ((n.choose 2 - n : ℕ) : ℝ) := by
      rw [choose_two_sub_self_cast hn]
      have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith
    by_contra hne
    linarith [mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos h3 ho3) ((div_eq_one_iff_eq ho3.ne').not.mpr hne))
      hm3_pos]
  have htw3_eq : tw3 n * (eigVal3 α β γ) ^ 2 = tw3 n * (optEig3 n) ^ 2 := by
    obtain rfl | hn4 := eq_or_lt_of_le hn <;> [simp [tw3_def]; rw [heq3 hn4]]
  have hew3_eq : ew3 n * (eigVal3 α β γ) ^ 2 = ew3 n * (optEig3 n) ^ 2 := by
    obtain rfl | hn4 := eq_or_lt_of_le hn <;> [simp [ew3_def]; rw [heq3 hn4]]
  rw [triQuadForm_eq_sum_sq hn, heq1, heq2, htw3_eq, ← eigVal1_opt hn, ← eigVal2_opt hn,
    ← eigVal3_opt hn, ← triQuadForm_eq_sum_sq hn, triQuadForm_opt hn] at htri
  rw [diamQuadForm_eq_sum_sq hn, heq1, heq2, hew3_eq, ← eigVal1_opt hn, ← eigVal2_opt hn,
    ← eigVal3_opt hn, ← diamQuadForm_eq_sum_sq hn, diamQuadForm_opt hn] at hdiam
  have hd_pos : 0 < optDelta n := by linarith [optDelta_gt_half hn]
  have h1d_pos : 0 < 1 - optDelta n := by linarith [optDelta_lt_one hn]
  exact ⟨heq1, heq2, heq3, le_antisymm (by nlinarith) (by nlinarith)⟩

/-- Uniqueness of the optimal tuple `(optAlpha n, optBeta n, optGamma n, optDelta n)` maximizing
`innerLogDetObj` for `4 \le n`. -/
theorem eq_opt_of_innerLogDetObj_eq {n : ℕ} (hn : 4 ≤ n) {α β γ δ : ℝ}
    (hfeas : IsInnerOptFeasible n α β γ δ)
    (hobj : innerLogDetObj n α β γ = innerLogDetObj n (optAlpha n) (optBeta n) (optGamma n)) :
    α = optAlpha n ∧ β = optBeta n ∧ γ = optGamma n ∧ δ = optDelta n := by
  have hn3 : 3 ≤ n := by omega
  rcases eigVal_eq_opt_of_innerLogDetObj_eq hn3 hfeas hobj with ⟨he1, he2, he3_imp, hδ⟩
  have he3 := he3_imp hn
  exact ⟨by rw [alpha_eq_linear_eigVal hn3 α β γ, he1, he2, he3]; simp [optAlpha, hn3],
    by rw [beta_eq_linear_eigVal hn α β γ, he1, he2, he3]; simp [optBeta, hn],
    by rw [gamma_eq_linear_eigVal hn α β γ, he1, he2, he3]; simp [optGamma, hn], hδ⟩

/-- Uniqueness of the optimal tuple maximizing `innerDetProd` for `4 \le n`. -/
theorem eq_opt_of_innerDetProd_eq {n : ℕ} (hn : 4 ≤ n) {α β γ δ : ℝ}
    (hfeas : IsInnerOptFeasible n α β γ δ)
    (hobj : innerDetProd n α β γ = innerDetProd n (optAlpha n) (optBeta n) (optGamma n)) :
    α = optAlpha n ∧ β = optBeta n ∧ γ = optGamma n ∧ δ = optDelta n :=
  eq_opt_of_innerLogDetObj_eq hn hfeas (by rw [innerLogDetObj_def, innerLogDetObj_def, hobj])

/-- Uniqueness of `(optAlpha 3, optBeta 3, optDelta 3)` at `n = 3`. -/
theorem eq_opt_three_of_innerLogDetObj_eq {α β γ δ : ℝ}
    (hfeas : IsInnerOptFeasible 3 α β γ δ)
    (hobj : innerLogDetObj 3 α β γ = innerLogDetObj 3 (optAlpha 3) (optBeta 3) (optGamma 3)) :
    α = optAlpha 3 ∧ β = optBeta 3 ∧ δ = optDelta 3 := by
  have hn3 : (3 : ℕ) ≤ 3 := le_rfl
  rcases eigVal_eq_opt_of_innerLogDetObj_eq hn3 hfeas hobj with ⟨he1, he2, -, hδ⟩
  refine ⟨?_, by rw [beta_eq_eigVal_three α β γ, he1, he2]; simp [optBeta], hδ⟩
  rw [alpha_eq_eigVal_three α β γ, he1, he2]
  simp only [optAlpha, ew1_def, ew2_def, ew3_def, hn3, ↓reduceIte]; norm_num; ring

/-! ### Exact Asymptotic Expansions (`n → ∞`) and Erratum 1 Disproof -/

private noncomputable def deltaLim : ℝ := (√3 - 1) / 2 * √3

private lemma one_lt_sqrt_three : (1 : ℝ) < √3 := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3)
  rwa [Real.sqrt_one] at h

private lemma sqrt_three_lt_two : √3 < (2 : ℝ) := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  rwa [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h

private lemma deltaLim_eq : deltaLim = (3 - √3) / 2 := by
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [deltaLim]; linear_combination hs / 2

private lemma abs_sub_deltaLim_le {d : ℝ} (hd : d ∈ Set.Icc (1 / 2) 1) :
    |d - deltaLim| ≤ |3 * (1 - d) ^ 2 - d ^ 2| := by
  rcases hd with ⟨hd1, hd2⟩
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : (1 : ℝ) < √3 := one_lt_sqrt_three
  have hfac : 3 * (1 - d) ^ 2 - d ^ 2 = -(√3 + 1) * (√3 * (1 - d) + d) * (d - deltaLim) := by
    rw [deltaLim_eq]
    have h1 : -(√3 + 1) * (d - (3 - √3) / 2) = √3 * (1 - d) - d := by linear_combination -hs / 2
    calc 3 * (1 - d) ^ 2 - d ^ 2 = (√3) ^ 2 * (1 - d) ^ 2 - d ^ 2 := by rw [hs]
      _ = (√3 * (1 - d) - d) * (√3 * (1 - d) + d) := by ring
      _ = -(√3 + 1) * (√3 * (1 - d) + d) * (d - (3 - √3) / 2) := by rw [← h1]; ring
  rw [hfac, abs_mul, abs_mul, abs_neg]
  have hA : 2 ≤ |√3 + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
  have hB : 1 / 2 ≤ |√3 * (1 - d) + d| := by rw [abs_of_nonneg (by nlinarith)]; nlinarith
  have hAB : 1 ≤ |√3 + 1| * |√3 * (1 - d) + d| := by nlinarith
  nlinarith [abs_nonneg (d - deltaLim)]

private lemma kktL1_eq {n : ℕ} (hn : 3 ≤ n) (d : ℝ) :
    kktL1 n d = (n : ℝ) * ((n : ℝ) - 1) / 4 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [kktL1, tw1_def, ew1_def]; field_simp; ring

private lemma kktL2_eq {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : d ∈ Set.Icc (1 / 2) 1) :
    kktL2 n d =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
        (4 * ((1 - d) * 2 * ((n : ℝ) - 1) + d * ((n : ℝ) - 2))) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hlin : (1 - d) * 2 * ((n : ℝ) - 1) + d * ((n : ℝ) - 2) ≠ 0 := by
    rcases hd with ⟨hd1, hd2⟩; nlinarith
  have hden_eq : 2 * ((1 - d) * tw2 n + d * ew2 n) =
      4 * ((1 - d) * 2 * ((n : ℝ) - 1) + d * ((n : ℝ) - 2)) / ((n : ℝ) * ((n : ℝ) - 2)) := by
    rw [tw2_def, ew2_def]; field_simp; ring
  rw [kktL2, hden_eq]; field_simp

private lemma kktL3_eq_of_four_le {n : ℕ} (hn : 4 ≤ n) {d : ℝ} (hd : d ∈ Set.Icc (1 / 2) 1) :
    kktL3 n d =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
        (4 * ((1 - d) * (3 * (n : ℝ) - 4) + d * ((n : ℝ) - 2))) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have hlin : (1 - d) * (3 * (n : ℝ) - 4) + d * ((n : ℝ) - 2) ≠ 0 := by
    rcases hd with ⟨hd1, hd2⟩; nlinarith
  have hden_eq : 2 * ((1 - d) * tw3 n + d * ew3 n) =
      2 * ((n : ℝ) - 3) * ((1 - d) * (3 * (n : ℝ) - 4) + d * ((n : ℝ) - 2)) /
        (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    rw [tw3_def, ew3_def]; field_simp
  rw [kktL3, choose_two_sub_self_cast (by omega), hden_eq]; field_simp; ring

private lemma abs_mul_le_of_unit {u x M : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx : |x| ≤ M) :
    |u * x| ≤ M := by
  rw [abs_mul, abs_of_nonneg hu0]
  exact (mul_le_of_le_one_left (abs_nonneg x) hu1).trans hx

/-- Asymptotic limit `\delta_n \to \frac{\sqrt{3} - 1}{2} \cdot \sqrt{3}` as `n \to \infty`. -/
theorem tendsto_optDelta :
    Filter.Tendsto optDelta Filter.atTop (nhds ((√3 - 1) / 2 * √3)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat 140))
  refine Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  let d := optDelta n
  have hdIcc : d ∈ Set.Icc (1 / 2) 1 := optDelta_mem_Icc hn3
  rcases hdIcc with ⟨hd1, hd2⟩
  rw [Real.dist_eq]
  refine (abs_sub_deltaLim_le ⟨hd1, hd2⟩).trans ?_
  let Q : ℝ := 4 * ((1 - d) * (3 * (n : ℝ) - 4) + d * ((n : ℝ) - 2)) / (n : ℝ)
  have hQ_pos : 0 < Q := div_pos (by nlinarith) (by linarith)
  have hQ_le : Q ≤ 16 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hlin_ne : (1 - d) * (3 * (n : ℝ) - 4) + d * ((n : ℝ) - 2) ≠ 0 := by nlinarith
  have htw3_id : Q * (tw3 n * kktL3 n d / (n : ℝ) ^ 2) =
      3 - 13 / (n : ℝ) + 12 / (n : ℝ) ^ 2 := by
    rw [kktL3_eq_of_four_le hn ⟨hd1, hd2⟩, tw3_def]; simp only [Q]; field_simp; ring
  have hew3_id : Q * (ew3 n * kktL3 n d / (n : ℝ) ^ 2) =
      1 - 5 / (n : ℝ) + 6 / (n : ℝ) ^ 2 := by
    rw [kktL3_eq_of_four_le hn ⟨hd1, hd2⟩, ew3_def]; simp only [Q]; field_simp; ring
  have htw1_id : tw1 n * kktL1 n d = 1 / 2 := by rw [kktL1_eq hn3, tw1_def]; field_simp; ring
  have hew1_id : ew1 n * kktL1 n d = 1 / 2 := by rw [kktL1_eq hn3, ew1_def]; field_simp; ring
  have hL2_le : kktL2 n d ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnum0 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hden_ge : 2 * ((n : ℝ) - 2) ≤ 4 * ((1 - d) * 2 * ((n : ℝ) - 1) + d * ((n : ℝ) - 2)) :=
      by nlinarith
    calc kktL2 n d
        ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * ((n : ℝ) - 2)) := by
          rw [kktL2_eq hn3 ⟨hd1, hd2⟩]
          exact div_le_div_of_nonneg_left hnum0 (by linarith) hden_ge
      _ = (n : ℝ) * ((n : ℝ) - 1) / 2 := by field_simp
  have htw2_nonneg : 0 ≤ tw2 n * kktL2 n d :=
    mul_nonneg (tw2_pos hn3).le (kktL2_pos hn3 ⟨hd1, hd2⟩).le
  have htw2_le : tw2 n * kktL2 n d ≤ 4 * (n : ℝ) := by
    calc tw2 n * kktL2 n d ≤ tw2 n * ((n : ℝ) * ((n : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_left hL2_le (tw2_pos hn3).le
      _ = 2 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) - 2) := by rw [tw2_def]; field_simp; ring
      _ ≤ 4 * (n : ℝ) := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hew2_nonneg : 0 ≤ ew2 n * kktL2 n d :=
    mul_nonneg (ew2_pos hn3).le (kktL2_pos hn3 ⟨hd1, hd2⟩).le
  have hew2_le : ew2 n * kktL2 n d ≤ (n : ℝ) := by
    calc ew2 n * kktL2 n d ≤ ew2 n * ((n : ℝ) * ((n : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_left hL2_le (ew2_pos hn3).le
      _ = (n : ℝ) - 1 := by rw [ew2_def]; field_simp
      _ ≤ (n : ℝ) := by linarith
  let A : ℝ := Q * ((1 / 2 + tw2 n * kktL2 n d) / (n : ℝ) ^ 2)
  let B : ℝ := Q * ((1 / 2 + ew2 n * kktL2 n d) / (n : ℝ) ^ 2)
  have hgap0 : Q * (kktGap n d / (n : ℝ) ^ 2) = 0 := by rw [kktGap_optDelta hn3, zero_div, mul_zero]
  have hrel : 3 * (1 - d) ^ 2 - d ^ 2 =
      (1 - d) ^ 2 * (13 * (n : ℝ)⁻¹ - 12 / (n : ℝ) ^ 2 - A) -
        d ^ 2 * (5 * (n : ℝ)⁻¹ - 6 / (n : ℝ) ^ 2 - B) := by
    have hexp : Q * (kktGap n d / (n : ℝ) ^ 2) =
        (1 - d) ^ 2 * (A + (3 - 13 * (n : ℝ)⁻¹ + 12 / (n : ℝ) ^ 2)) -
          d ^ 2 * (B + (1 - 5 * (n : ℝ)⁻¹ + 6 / (n : ℝ) ^ 2)) := by
      calc Q * (kktGap n d / (n : ℝ) ^ 2)
          = (1 - d) ^ 2 * (Q * ((tw1 n * kktL1 n d + tw2 n * kktL2 n d) / (n : ℝ) ^ 2) +
                Q * (tw3 n * kktL3 n d / (n : ℝ) ^ 2)) -
              d ^ 2 * (Q * ((ew1 n * kktL1 n d + ew2 n * kktL2 n d) / (n : ℝ) ^ 2) +
                Q * (ew3 n * kktL3 n d / (n : ℝ) ^ 2)) := by
            simp only [kktGap, sumTwL, sumEwL]; ring
        _ = _ := by rw [htw1_id, hew1_id, htw3_id, hew3_id]; ring
    rw [hexp] at hgap0; linarith
  have hinv0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hA0 : 0 ≤ A := mul_nonneg hQ_pos.le (div_nonneg (by linarith) (sq_nonneg _))
  have hAle : A ≤ 80 * (n : ℝ)⁻¹ := by
    have hmul : Q * (1 / 2 + tw2 n * kktL2 n d) ≤ 80 * (n : ℝ) := by
      calc Q * (1 / 2 + tw2 n * kktL2 n d) ≤ 16 * (5 * (n : ℝ)) :=
            mul_le_mul hQ_le (by linarith) (by linarith) (by norm_num)
        _ = 80 * (n : ℝ) := by ring
    calc A = Q * (1 / 2 + tw2 n * kktL2 n d) / (n : ℝ) ^ 2 := by simp only [A, mul_div_assoc]
      _ ≤ (80 * (n : ℝ)) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hmul (sq_nonneg _)
      _ = 80 * (n : ℝ)⁻¹ := by field_simp
  have hB0 : 0 ≤ B := mul_nonneg hQ_pos.le (div_nonneg (by linarith) (sq_nonneg _))
  have hBle : B ≤ 32 * (n : ℝ)⁻¹ := by
    have hmul : Q * (1 / 2 + ew2 n * kktL2 n d) ≤ 32 * (n : ℝ) := by
      calc Q * (1 / 2 + ew2 n * kktL2 n d) ≤ 16 * (2 * (n : ℝ)) :=
            mul_le_mul hQ_le (by linarith) (by linarith) (by norm_num)
        _ = 32 * (n : ℝ) := by ring
    calc B = Q * (1 / 2 + ew2 n * kktL2 n d) / (n : ℝ) ^ 2 := by simp only [B, mul_div_assoc]
      _ ≤ (32 * (n : ℝ)) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hmul (sq_nonneg _)
      _ = 32 * (n : ℝ)⁻¹ := by field_simp
  have h12_0 : 0 ≤ 12 / (n : ℝ) ^ 2 := by positivity
  have h12_le : 12 / (n : ℝ) ^ 2 ≤ 12 * (n : ℝ)⁻¹ := by
    calc 12 / (n : ℝ) ^ 2 ≤ (12 * (n : ℝ)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 12 * (n : ℝ)⁻¹ := by field_simp
  have h6_0 : 0 ≤ 6 / (n : ℝ) ^ 2 := by positivity
  have h6_le : 6 / (n : ℝ) ^ 2 ≤ 6 * (n : ℝ)⁻¹ := by
    calc 6 / (n : ℝ) ^ 2 ≤ (6 * (n : ℝ)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 6 * (n : ℝ)⁻¹ := by field_simp
  have hb1 : |(1 - d) ^ 2 * (13 * (n : ℝ)⁻¹ - 12 / (n : ℝ) ^ 2 - A)| ≤ 92 * (n : ℝ)⁻¹ :=
    abs_mul_le_of_unit (sq_nonneg _) (by nlinarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hb2 : |d ^ 2 * (5 * (n : ℝ)⁻¹ - 6 / (n : ℝ) ^ 2 - B)| ≤ 38 * (n : ℝ)⁻¹ :=
    abs_mul_le_of_unit (sq_nonneg _) (by nlinarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [hrel, show (140 : ℝ) / (n : ℝ) = 140 * (n : ℝ)⁻¹ by ring]
  linarith [abs_sub ((1 - d) ^ 2 * (13 * (n : ℝ)⁻¹ - 12 / (n : ℝ) ^ 2 - A))
    (d ^ 2 * (5 * (n : ℝ)⁻¹ - 6 / (n : ℝ) ^ 2 - B))]

/-- Equivalent simplified limit `\delta_n \to \frac{3 - \sqrt{3}}{2}` as `n \to \infty`. -/
theorem tendsto_optDelta_alt : Filter.Tendsto optDelta Filter.atTop (nhds ((3 - √3) / 2)) := by
  rw [← deltaLim_eq]; exact tendsto_optDelta

/-- Asymptotic limit `2 \delta_n - 1 \to 2 - \sqrt{3}` as `n \to \infty`. -/
theorem tendsto_two_mul_optDelta_sub_one :
    Filter.Tendsto (fun n : ℕ ↦ 2 * optDelta n - 1) Filter.atTop (nhds (2 - √3)) := by
  rw [show (2 - √3 : ℝ) = 2 * ((3 - √3) / 2) - 1 by ring]
  exact (tendsto_optDelta_alt.const_mul 2).sub_const 1

private lemma tendsto_const_sub_div (a c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ a - c / (n : ℝ)) Filter.atTop (nhds a) := by
  simpa using (tendsto_const_nhds (x := a)).sub (tendsto_const_div_atTop_nhds_zero_nat c)

private lemma tendsto_kktL1_div_sq :
    Filter.Tendsto (fun n : ℕ ↦ kktL1 n (optDelta n) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4)) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) / 4) Filter.atTop (nhds (1 / 4)) := by
    simpa using (tendsto_const_sub_div 1 1).div_const 4
  refine h.congr' (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
  dsimp only
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  rw [kktL1_eq hn]; field_simp

private lemma tendsto_kktL2_div_sq :
    Filter.Tendsto (fun n : ℕ ↦ kktL2 n (optDelta n) / (n : ℝ) ^ 2) Filter.atTop
      (nhds ((√3 - 1) / 4)) := by
  have hnum : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_sub_div 1 1).mul (tendsto_const_sub_div 1 2)
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ 4 * ((1 - optDelta n) * 2 * (1 - 1 / (n : ℝ)) +
        optDelta n * (1 - 2 / (n : ℝ))))
      Filter.atTop (nhds (4 * ((1 - (3 - √3) / 2) * 2 * 1 + (3 - √3) / 2 * 1))) :=
    tendsto_const_nhds.mul
      ((((tendsto_const_nhds.sub tendsto_optDelta_alt).mul tendsto_const_nhds).mul
        (tendsto_const_sub_div 1 1)).add (tendsto_optDelta_alt.mul (tendsto_const_sub_div 1 2)))
  have hden_ne : 4 * ((1 - (3 - √3) / 2) * 2 * 1 + (3 - √3) / 2 * 1) ≠ 0 := by
    linarith [one_lt_sqrt_three]
  have hquot := hnum.div hden hden_ne
  have hval : 1 / (4 * ((1 - (3 - √3) / 2) * 2 * 1 + (3 - √3) / 2 * 1)) = (√3 - 1) / 4 := by
    have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [div_eq_div_iff hden_ne (by norm_num)]; linear_combination -2 * hs
  rw [hval] at hquot
  refine hquot.congr' (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
  dsimp only [Pi.div_apply]
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have hd := optDelta_mem_Icc hn
  have hlin : (1 - optDelta n) * 2 * ((n : ℝ) - 1) + optDelta n * ((n : ℝ) - 2) ≠ 0 := by
    rcases hd with ⟨hd1, hd2⟩; nlinarith
  rw [kktL2_eq hn hd]; field_simp

private lemma tendsto_kktL3_div_sq :
    Filter.Tendsto (fun n : ℕ ↦ kktL3 n (optDelta n) / (n : ℝ) ^ 2) Filter.atTop
      (nhds (1 / (4 * √3))) := by
  have hnum : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_sub_div 1 1).mul (tendsto_const_sub_div 1 2)
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ 4 * ((1 - optDelta n) * (3 - 4 / (n : ℝ)) +
        optDelta n * (1 - 2 / (n : ℝ))))
      Filter.atTop (nhds (4 * ((1 - (3 - √3) / 2) * 3 + (3 - √3) / 2 * 1))) :=
    tendsto_const_nhds.mul
      (((tendsto_const_nhds.sub tendsto_optDelta_alt).mul (tendsto_const_sub_div 3 4)).add
        (tendsto_optDelta_alt.mul (tendsto_const_sub_div 1 2)))
  rw [show 4 * ((1 - (3 - √3) / 2) * 3 + (3 - √3) / 2 * 1) = 4 * √3 by ring] at hden
  have hquot := hnum.div hden (by linarith [one_lt_sqrt_three])
  refine hquot.congr' (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  dsimp only [Pi.div_apply]
  have hn3 : 3 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have hd := optDelta_mem_Icc hn3
  have hlin : (1 - optDelta n) * (3 * (n : ℝ) - 4) + optDelta n * ((n : ℝ) - 2) ≠ 0 := by
    rcases hd with ⟨hd1, hd2⟩; nlinarith
  rw [kktL3_eq_of_four_le hn hd]; field_simp

private lemma tendsto_ew1 : Filter.Tendsto ew1 Filter.atTop (nhds 0) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat 2))
  refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (ew1_pos hn), ew1_def,
    div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

private lemma tendsto_ew2 : Filter.Tendsto ew2 Filter.atTop (nhds 0) := by
  simpa only [funext ew2_def] using tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)

private lemma tendsto_ew3 : Filter.Tendsto ew3 Filter.atTop (nhds 1) := by
  have h := (tendsto_const_sub_div 1 3).div (tendsto_const_sub_div 1 1) one_ne_zero
  rw [div_one] at h
  refine h.congr' (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
  dsimp only [Pi.div_apply]
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [ew3_def]; field_simp

private lemma tendsto_optScale_div_sq :
    Filter.Tendsto (fun n : ℕ ↦ optScale n / (n : ℝ) ^ 2) Filter.atTop
      (nhds (1 / (4 * √3 * ((√3 - 1) / 2) ^ 2))) := by
  have hnum := ((tendsto_ew1.mul tendsto_kktL1_div_sq).add
    (tendsto_ew2.mul tendsto_kktL2_div_sq)).add (tendsto_ew3.mul tendsto_kktL3_div_sq)
  have h1d := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_optDelta_alt).pow 2
  rw [show (1 - (3 - √3) / 2) ^ 2 = ((√3 - 1) / 2) ^ 2 by ring] at h1d
  have h1d_ne : ((√3 - 1) / 2) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (by linarith [one_lt_sqrt_three])).ne'
  have hquot := hnum.div h1d h1d_ne
  have hs3 : 4 * √3 ≠ 0 := by linarith [one_lt_sqrt_three]
  rw [show (0 * (1 / 4) + 0 * ((√3 - 1) / 4) + 1 * (1 / (4 * √3))) / ((√3 - 1) / 2) ^ 2 =
      1 / (4 * √3 * ((√3 - 1) / 2) ^ 2) by field_simp; ring] at hquot
  refine hquot.congr' (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
  dsimp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  rw [optScale_eq_ew hn]; simp only [sumEwL]; ring

private lemma tendsto_sqrt_div_optScale {L : ℕ → ℝ} {f : ℕ → ℝ} {c target : ℝ}
    (hL : Filter.Tendsto (fun n : ℕ ↦ L n / (n : ℝ) ^ 2) Filter.atTop (nhds c))
    (ht0 : 0 ≤ target)
    (htsq : target ^ 2 = c * (4 * √3 * ((√3 - 1) / 2) ^ 2))
    (hf : ∀ᶠ n in Filter.atTop, f n = √(L n / optScale n)) :
    Filter.Tendsto f Filter.atTop (nhds target) := by
  have hpos : 0 < ((√3 - 1) / 2) ^ 2 := sq_pos_of_pos (by linarith [one_lt_sqrt_three])
  have hs3 : 0 < √3 := by linarith [one_lt_sqrt_three]
  have hden_ne : (1 : ℝ) / (4 * √3 * ((√3 - 1) / 2) ^ 2) ≠ 0 :=
    (div_pos one_pos (by positivity)).ne'
  have hquot := (hL.div tendsto_optScale_div_sq hden_ne).sqrt
  have hval : √(c / (1 / (4 * √3 * ((√3 - 1) / 2) ^ 2))) = target := by
    rw [show c / (1 / (4 * √3 * ((√3 - 1) / 2) ^ 2)) = target ^ 2 by rw [htsq]; field_simp,
      Real.sqrt_sq ht0]
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [hf, Filter.eventually_ge_atTop 1] with n hfn hn1
  dsimp only [Pi.div_apply]
  have hsq_ne : (n : ℝ) ^ 2 ≠ 0 := sq_pos_of_pos (by exact_mod_cast hn1 : (0 : ℝ) < n) |>.ne'
  rw [hfn, div_div_div_cancel_right₀ hsq_ne]

/-- Asymptotic limit `\lambda_{1, n}^* \to \frac{\sqrt{3} - 1}{2} \cdot 3^{1/4}`
as `n \to \infty`. -/
theorem tendsto_optEig1 :
    Filter.Tendsto optEig1 Filter.atTop (nhds ((√3 - 1) / 2 * (3 : ℝ) ^ (1 / 4 : ℝ))) := by
  refine tendsto_sqrt_div_optScale tendsto_kktL1_div_sq
    (mul_nonneg (by linarith [one_lt_sqrt_three]) (Real.rpow_nonneg (by norm_num) _)) ?_
    (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ by simp only [optEig1, hn, ↓reduceIte]⟩)
  have hrpow : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow]
    norm_num
  rw [mul_pow, hrpow]; ring

/-- Asymptotic limit `\lambda_{2, n}^* \to \frac{\sqrt{3} - 1}{2} \cdot \sqrt{3 - \sqrt{3}}`
as `n \to \infty`. -/
theorem tendsto_optEig2 :
    Filter.Tendsto optEig2 Filter.atTop (nhds ((√3 - 1) / 2 * √(3 - √3))) := by
  refine tendsto_sqrt_div_optScale tendsto_kktL2_div_sq
    (mul_nonneg (by linarith [one_lt_sqrt_three]) (Real.sqrt_nonneg _)) ?_
    (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ by simp only [optEig2, hn, ↓reduceIte]⟩)
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, Real.sq_sqrt (by linarith [sqrt_three_lt_two])]
  linear_combination -((√3 - 1) / 2) ^ 2 * hs

/-- Asymptotic limit `\lambda_{3, n}^* \to \frac{\sqrt{3} - 1}{2}` as `n \to \infty`. -/
theorem tendsto_optEig3 :
    Filter.Tendsto optEig3 Filter.atTop (nhds ((√3 - 1) / 2)) := by
  refine tendsto_sqrt_div_optScale tendsto_kktL3_div_sq (by linarith [one_lt_sqrt_three]) ?_
    (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ by simp only [optEig3, hn, ↓reduceIte]⟩)
  have hs3 : √3 ≠ 0 := by linarith [one_lt_sqrt_three]
  field_simp

/-- Asymptotic limit `\alpha_n \to \frac{\sqrt{3} - 1}{2}` as `n \to \infty`. -/
theorem tendsto_optAlpha : Filter.Tendsto optAlpha Filter.atTop (nhds ((√3 - 1) / 2)) := by
  have h := ((tendsto_ew1.mul tendsto_optEig1).add (tendsto_ew2.mul tendsto_optEig2)).add
    (tendsto_ew3.mul tendsto_optEig3)
  rw [show 0 * ((√3 - 1) / 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) +
      0 * ((√3 - 1) / 2 * √(3 - √3)) + 1 * ((√3 - 1) / 2) = (√3 - 1) / 2 by ring] at h
  exact h.congr' (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ by simp [optAlpha, hn]⟩)

/-- Asymptotic limit `n \beta_n \to \frac{\sqrt{3} - 1}{2}(\sqrt{3 - \sqrt{3}} - 1)`
as `n \to \infty`. -/
theorem tendsto_mul_optBeta :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * optBeta n) Filter.atTop
      (nhds ((√3 - 1) / 2 * (√(3 - √3) - 1))) := by
  have hc1 := (tendsto_const_div_atTop_nhds_zero_nat 2).div (tendsto_const_sub_div 1 1) one_ne_zero
  have hc2 := (tendsto_const_sub_div 1 4).div (tendsto_const_sub_div 1 2) one_ne_zero
  have h := (hc1.mul (tendsto_optEig1.sub tendsto_optEig3)).add
    (hc2.mul (tendsto_optEig2.sub tendsto_optEig3))
  rw [show (0 / 1) * ((√3 - 1) / 2 * (3 : ℝ) ^ (1 / 4 : ℝ) - (√3 - 1) / 2) +
      (1 / 1) * ((√3 - 1) / 2 * √(3 - √3) - (√3 - 1) / 2) =
      (√3 - 1) / 2 * (√(3 - √3) - 1) by ring] at h
  refine h.congr' (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply]
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  simp only [optBeta, hn, ↓reduceIte]; field_simp

/-- Repaired exact asymptotic limit
`n^2 \gamma_n \to \frac{\sqrt{3} - 1}{2}(2 \cdot 3^{1/4} + 2 - 4\sqrt{3 - \sqrt{3}})`
as `n \to \infty`. -/
theorem tendsto_sq_mul_optGamma :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * optGamma n) Filter.atTop
      (nhds ((√3 - 1) / 2 * (2 * (3 : ℝ) ^ (1 / 4 : ℝ) + 2 - 4 * √(3 - √3)))) := by
  have hc1 := (tendsto_const_nhds (x := (2 : ℝ))).div (tendsto_const_sub_div 1 1) one_ne_zero
  have hc2 := (tendsto_const_nhds (x := (4 : ℝ))).div (tendsto_const_sub_div 1 2) one_ne_zero
  have h := (hc1.mul (tendsto_optEig1.sub tendsto_optEig3)).sub
    (hc2.mul (tendsto_optEig2.sub tendsto_optEig3))
  rw [show (2 / 1) * ((√3 - 1) / 2 * (3 : ℝ) ^ (1 / 4 : ℝ) - (√3 - 1) / 2) -
      (4 / 1) * ((√3 - 1) / 2 * √(3 - √3) - (√3 - 1) / 2) =
      (√3 - 1) / 2 * (2 * (3 : ℝ) ^ (1 / 4 : ℝ) + 2 - 4 * √(3 - √3)) by ring] at h
  refine h.congr' (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  simp only [optGamma, hn, ↓reduceIte]; field_simp

private lemma isLittleO_one_of_tendsto {f : ℕ → ℝ} {c : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds c)) :
    (fun n : ℕ ↦ f n - c) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff]; simpa using hf.sub_const c

private lemma isLittleO_one_div_pow_iff {f : ℕ → ℝ} {c : ℝ} {k : ℕ} :
    (fun n : ℕ ↦ f n - c * (1 / (n : ℝ) ^ k)) =o[Filter.atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ k) ↔
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * f n) Filter.atTop (nhds c) := by
  have hpos : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / (n : ℝ) ^ k ≠ 0 :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
      (div_pos one_pos (pow_pos (by exact_mod_cast hn : (0 : ℝ) < n) k)).ne'⟩
  rw [Asymptotics.isLittleO_iff_tendsto' (hpos.mono fun _ hne h0 ↦ absurd h0 hne)]
  have heq : (fun n : ℕ ↦ (f n - c * (1 / (n : ℝ) ^ k)) / (1 / (n : ℝ) ^ k)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ k * f n - c) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpow_ne : (n : ℝ) ^ k ≠ 0 := (pow_pos (by exact_mod_cast hn : (0 : ℝ) < n) k).ne'
    field_simp
  rw [Filter.tendsto_congr' heq, tendsto_sub_nhds_zero_iff]

/-- Little-`o` asymptotic expansion `\delta_n = \frac{\sqrt{3} - 1}{2}\sqrt{3} + o(1)`. -/
theorem isLittleO_optDelta :
    (fun n : ℕ ↦ optDelta n - (√3 - 1) / 2 * √3) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  isLittleO_one_of_tendsto tendsto_optDelta

/-- Little-`o` asymptotic expansion `\lambda_{1, n}^* = \frac{\sqrt{3} - 1}{2} 3^{1/4} + o(1)`. -/
theorem isLittleO_optEig1 :
    (fun n : ℕ ↦ optEig1 n - (√3 - 1) / 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) =o[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  isLittleO_one_of_tendsto tendsto_optEig1

/-- Little-`o` asymptotic expansion
`\lambda_{2, n}^* = \frac{\sqrt{3} - 1}{2}\sqrt{3 - \sqrt{3}} + o(1)`. -/
theorem isLittleO_optEig2 :
    (fun n : ℕ ↦ optEig2 n - (√3 - 1) / 2 * √(3 - √3)) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  isLittleO_one_of_tendsto tendsto_optEig2

/-- Little-`o` asymptotic expansion `\lambda_{3, n}^* = \frac{\sqrt{3} - 1}{2} + o(1)`. -/
theorem isLittleO_optEig3 :
    (fun n : ℕ ↦ optEig3 n - (√3 - 1) / 2) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  isLittleO_one_of_tendsto tendsto_optEig3

/-- Little-`o` asymptotic expansion `\alpha_n = \frac{\sqrt{3} - 1}{2} + o(1)`. -/
theorem isLittleO_optAlpha :
    (fun n : ℕ ↦ optAlpha n - (√3 - 1) / 2) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  isLittleO_one_of_tendsto tendsto_optAlpha

/-- Little-`o` asymptotic expansion of `\beta_n` at scale `1 / n`. -/
theorem isLittleO_optBeta :
    (fun n : ℕ ↦ optBeta n - (√3 - 1) / 2 * (√(3 - √3) - 1) * (1 / (n : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  simpa only [pow_one] using isLittleO_one_div_pow_iff (k := 1) |>.mpr
    (by simpa only [pow_one] using tendsto_mul_optBeta)

/-- Repaired little-`o` asymptotic expansion of `\gamma_n` at scale `1 / n^2` with leading
coefficient `\frac{\sqrt{3} - 1}{2}(2 \cdot 3^{1/4} + 2 - 4\sqrt{3 - \sqrt{3}})`. -/
theorem isLittleO_optGamma :
    (fun n : ℕ ↦ optGamma n -
        (√3 - 1) / 2 * (2 * (3 : ℝ) ^ (1 / 4 : ℝ) + 2 - 4 * √(3 - √3)) *
          (1 / ((n : ℝ) ^ 2))) =o[Filter.atTop]
      (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
  isLittleO_one_div_pow_iff.mpr tendsto_sq_mul_optGamma

private lemma gamma_true_ne_paperClaim :
    (√3 - 1) / 2 * (2 * (3 : ℝ) ^ (1 / 4 : ℝ) + 2 - 4 * √(3 - √3)) ≠
      (√3 - 1) / 2 * (4 - 2 * √(3 - √3)) := by
  have hpow : (3 : ℝ) ^ (1 / 4 : ℝ) < 3 / 2 := by
    by_contra hge
    push Not at hge
    have hp4 : (3 / 2 : ℝ) ^ 4 ≤ ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    have hr4 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [hr4] at hp4; norm_num at hp4
  have hsqrt : 1 < √(3 - √3) := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith [sqrt_three_lt_two] : (1 : ℝ) < 3 - √3)
    rwa [Real.sqrt_one] at h
  exact (mul_lt_mul_of_pos_left (by linarith)
    (by linarith [one_lt_sqrt_three] : 0 < (√3 - 1) / 2)).ne

/-- Disproof of the paper's claimed limit
`n^2 \gamma_n \to \frac{\sqrt{3} - 1}{2}(4 - 2\sqrt{3 - \sqrt{3}})`. -/
theorem not_tendsto_sq_mul_optGamma_paperClaim :
    ¬ Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2) * optGamma n) Filter.atTop
        (nhds ((√3 - 1) / 2 * (4 - 2 * √(3 - √3)))) :=
  fun hbad ↦ gamma_true_ne_paperClaim (tendsto_nhds_unique tendsto_sq_mul_optGamma hbad)

/-- Disproof of the paper's claimed little-`o` asymptotic expansion of `\gamma_n` at scale
`1 / n^2` with coefficient `\frac{\sqrt{3} - 1}{2}(4 - 2\sqrt{3 - \sqrt{3}})`. -/
theorem not_isLittleO_optGamma_paperClaim :
    ¬ ((fun n : ℕ ↦ optGamma n - (√3 - 1) / 2 * (4 - 2 * √(3 - √3)) * (1 / ((n : ℝ) ^ 2)))
        =o[Filter.atTop] (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2))) :=
  mt isLittleO_one_div_pow_iff.mp not_tendsto_sq_mul_optGamma_paperClaim


end Papers.arxiv_2305_02113

end
