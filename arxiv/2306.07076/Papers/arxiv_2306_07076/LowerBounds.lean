module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.LowerBoundSup

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit $L^p$ and $L^\infty$ Lower Bounds on $T^*_c(n_0)$ and Comparison Remarks

Formalizes Theorem 3.1 (2) (`lowe1` (2)) and the Section 3 remarks in Patrick Maheux,
*"Upper bounds for the blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of
chemotaxis"* (`arXiv:2306.07076`, `main.tex`, `lines 2368–2486`,
`2585–2744`): threshold exponent $p_0 = (\ln(2e/3))^{-1}$, explicit $L^p$ and $L^\infty$ lower
bounds (`\eqref{lowerbd2}`, `\eqref{lowerbd2bis}`, `\eqref{lowerbd3}`), the weak $L^\infty$
bound (`\eqref{lowerbd4}`), $\kappa$-comparison and non-reversibility remarks, $M \to 8\pi^+$
critical-time divergence via $L^p$ bounds, and comparison between the two $L^p$ regimes.

## Main declarations

* `Papers.arxiv_2306_07076.pksThresholdExponent`,
  `Papers.arxiv_2306_07076.pksThresholdExponent_def`,
  `Papers.arxiv_2306_07076.inv_pksThresholdExponent`,
  `Papers.arxiv_2306_07076.one_lt_pksThresholdExponent`,
  `Papers.arxiv_2306_07076.pksThresholdExponent_pos`:
  threshold exponent $p_0 = (\ln(2e/3))^{-1} > 1$.
* `Papers.arxiv_2306_07076.pksCriticalTime_ge_lp_case_le`,
  `Papers.arxiv_2306_07076.pksCriticalTime_ge_linfty`,
  `Papers.arxiv_2306_07076.pksCriticalTime_ge_lp_case_gt`:
  explicit $L^p$ and $L^\infty$ lower bounds around $p_0$.
* `Papers.arxiv_2306_07076.pksCriticalTime_ge_linfty_weak`,
  `Papers.arxiv_2306_07076.pksComparisonKappa`,
  `Papers.arxiv_2306_07076.pksComparisonKappa_def`,
  `Papers.arxiv_2306_07076.pksComparisonKappa_pos`,
  `Papers.arxiv_2306_07076.pksComparisonKappa_lt_one`,
  `Papers.arxiv_2306_07076.one_add_inv_le_kappa_mul_inv_log`,
  `Papers.arxiv_2306_07076.kappa_mul_inv_log_le_inv_log`,
  `Papers.arxiv_2306_07076.ennreal_one_add_inv_le_kappa_mul_inv_log`,
  `Papers.arxiv_2306_07076.not_exists_delta_inv_log_le_one_add_inv`,
  `Papers.arxiv_2306_07076.pksLowerBoundFour_lt_pksLowerBoundTwoBis`,
  `Papers.arxiv_2306_07076.tendsto_pksCriticalTime_atTop_of_memLp`,
  `Papers.arxiv_2306_07076.pksLowerBoundThree_le_pksLowerBoundTwo`,
  `Papers.arxiv_2306_07076.pksLowerBoundThree_lt_pksLowerBoundTwo`:
  weak $L^\infty$ bound, $\kappa$-comparison, $M \to 8\pi^+$ divergence, and Case (a)/(b)
  comparison.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 3, Theorem 3.1 (2)(a)–(b) (`lowe1`, `\eqref{lowerbd2}`, `\eqref{lowerbd2bis}`,
    `\eqref{lowerbd3}` (`lines 2368–2405`, `2585–2713`): `pksThresholdExponent`,
    `pksCriticalTime_ge_lp_case_le`, `pksCriticalTime_ge_linfty`,
    `pksCriticalTime_ge_lp_case_gt`.
  * Section 3, Remarks and `\eqref{lowerbd4}`–`\eqref{lowerbd2}`/`\eqref{lowerbd3}`
    (`lines 2419–2486`, `2717–2744`): `pksCriticalTime_ge_linfty_weak`, `pksComparisonKappa`,
    `one_add_inv_le_kappa_mul_inv_log`, `kappa_mul_inv_log_le_inv_log`,
    `ennreal_one_add_inv_le_kappa_mul_inv_log`, `not_exists_delta_inv_log_le_one_add_inv`,
    `pksLowerBoundFour_lt_pksLowerBoundTwoBis`, `tendsto_pksCriticalTime_atTop_of_memLp`,
    `pksLowerBoundThree_le_pksLowerBoundTwo`, `pksLowerBoundThree_lt_pksLowerBoundTwo` (note that
    `line 2459` treats $e^{-1}/\ln(1) = +\infty$ at $u = 0$, formalized on $(0, 1/2]$ in
    $\mathbb{R}$ via `one_add_inv_le_kappa_mul_inv_log` and on $[0, 1/2]$ in `ℝ≥0∞` via
    `ennreal_one_add_inv_le_kappa_mul_inv_log`; `line 2736` omits `\leq` in proof prose between
    $(M / \|n_0\|_p)^{p'}$ and $e^{-1}/(4\pi \ln(1/a))$, formalized with the intended
    inequality).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped Convolution ENNReal NNReal

/-! ### 1. Threshold Exponent $p_0$ and Explicit $L^p$ / $L^\infty$ Lower Bounds -/

section ExplicitLpBounds

/-- Threshold exponent $p_0 := (\ln(2 e / 3))^{-1} \approx 1.682$. -/
def pksThresholdExponent : ℝ := (Real.log (2 * Real.exp 1 / 3))⁻¹

theorem pksThresholdExponent_def :
    pksThresholdExponent = (Real.log (2 * Real.exp 1 / 3))⁻¹ := by rfl

/-- Reciprocal identity `pksThresholdExponent⁻¹ = Real.log (2 * Real.exp 1 / 3)`. -/
theorem inv_pksThresholdExponent : pksThresholdExponent⁻¹ = Real.log (2 * Real.exp 1 / 3) := by
  rw [pksThresholdExponent_def, inv_inv]

/-- Strict lower bound `1 < pksThresholdExponent`. -/
theorem one_lt_pksThresholdExponent : 1 < pksThresholdExponent := by
  rw [pksThresholdExponent_def]
  have hlog_lt : Real.log (2 * Real.exp 1 / 3) < 1 :=
    (Real.log_lt_log (by positivity) (by linarith [Real.exp_pos 1])).trans_eq (Real.log_exp 1)
  exact (one_lt_inv₀ (Real.log_pos (by linarith [Real.exp_one_gt_two]))).mpr hlog_lt

/-- Positivity `0 < pksThresholdExponent`. -/
theorem pksThresholdExponent_pos : 0 < pksThresholdExponent :=
  zero_lt_one.trans one_lt_pksThresholdExponent

private lemma one_sub_inv_pksThresholdExponent :
    1 - pksThresholdExponent⁻¹ = Real.log (3 / 2) := by
  rw [inv_pksThresholdExponent, Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_div (by norm_num) (by norm_num)]; ring

private lemma exp_mul_log_inv_sub_one {a r : ℝ} (ha0 : 0 < a) :
    Real.exp (r * Real.log a⁻¹ - 1) = (a ^ r)⁻¹ * Real.exp (-1) := by
  rw [sub_eq_add_neg, Real.exp_add, ← Real.rpow_neg ha0.le r, Real.rpow_def_of_pos ha0,
    Real.log_inv]; congr 2; ring

private lemma mul_rpow_le_exp_neg_one_div_log {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) :
    r * a ^ r ≤ Real.exp (-1) / Real.log a⁻¹ := by
  set L : ℝ := Real.log a⁻¹
  have hL_pos : 0 < L := Real.log_pos ((one_lt_inv₀ ha0).mpr ha1)
  have h1 : r * L ≤ (a ^ r)⁻¹ * Real.exp (-1) := by
    linarith [Real.add_one_le_exp (r * L - 1), exp_mul_log_inv_sub_one ha0 (r := r)]
  have ha_pow_pos : 0 < a ^ r := Real.rpow_pos_of_pos ha0 r
  have hL_ne : L ≠ 0 := hL_pos.ne'
  calc r * a ^ r = (r * L) * a ^ r / L := by field_simp
    _ ≤ ((a ^ r)⁻¹ * Real.exp (-1)) * a ^ r / L := by gcongr
    _ = Real.exp (-1) / L := by field_simp

private lemma mul_rpow_lt_exp_neg_one_div_log {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hne : r ≠ (Real.log a⁻¹)⁻¹) :
    r * a ^ r < Real.exp (-1) / Real.log a⁻¹ := by
  set L : ℝ := Real.log a⁻¹
  have hL_pos : 0 < L := Real.log_pos ((one_lt_inv₀ ha0).mpr ha1)
  have h1 : r * L < (a ^ r)⁻¹ * Real.exp (-1) := by
    linarith
      [Real.add_one_lt_exp (fun h0 ↦ hne (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0))),
       exp_mul_log_inv_sub_one ha0 (r := r)]
  have ha_pow_pos : 0 < a ^ r := Real.rpow_pos_of_pos ha0 r
  have hL_ne : L ≠ 0 := hL_pos.ne'
  calc r * a ^ r = (r * L) * a ^ r / L := by field_simp
    _ < ((a ^ r)⁻¹ * Real.exp (-1)) * a ^ r / L := by gcongr
    _ = Real.exp (-1) / L := by field_simp

private lemma mul_rpow_eq_at_opt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (Real.log a⁻¹)⁻¹ * a ^ (Real.log a⁻¹)⁻¹ = Real.exp (-1) / Real.log a⁻¹ := by
  set L : ℝ := Real.log a⁻¹
  have hL_ne : L ≠ 0 := (Real.log_pos ((one_lt_inv₀ ha0).mpr ha1)).ne'
  have harpow : a ^ L⁻¹ = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos ha0,
      show Real.log a = -L by dsimp only [L]; rw [Real.log_inv, neg_neg]]
    congr 1; field_simp
  rw [harpow]; ring

private lemma mul_rpow_anti_on_opt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    AntitoneOn (fun r : ℝ ↦ r * a ^ r) (Set.Ici (Real.log a⁻¹)⁻¹) := by
  set L : ℝ := Real.log a⁻¹
  have hL_pos : 0 < L := Real.log_pos ((one_lt_inv₀ ha0).mpr ha1)
  have hlog_a : Real.log a = -L := by dsimp only [L]; rw [Real.log_inv, neg_neg]
  intro r₁ hr₁ r₂ _ hr₁₂
  rw [Set.mem_Ici] at hr₁
  have hr₁_pos : 0 < r₁ := (inv_pos.mpr hL_pos).trans_le hr₁
  have h1_le : 1 / r₁ ≤ L := by rw [one_div]; exact (inv_le_comm₀ hL_pos hr₁_pos).mp hr₁
  have hr₂_sub : r₂ / r₁ ≤ a ^ r₁ / a ^ r₂ := by
    have hlin : r₂ / r₁ - 1 ≤ (r₂ - r₁) * L := by
      calc r₂ / r₁ - 1 = (r₂ - r₁) * (1 / r₁) := by field_simp
        _ ≤ (r₂ - r₁) * L := mul_le_mul_of_nonneg_left h1_le (sub_nonneg.mpr hr₁₂)
    have hexp : Real.exp ((r₂ - r₁) * L) = a ^ r₁ / a ^ r₂ := by
      rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos ha0, ← Real.exp_sub, hlog_a]
      congr 1; ring
    linarith [Real.add_one_le_exp ((r₂ - r₁) * L)]
  have har₂_pos : 0 < a ^ r₂ := Real.rpow_pos_of_pos ha0 r₂
  calc r₂ * a ^ r₂ = r₁ * ((r₂ / r₁) * a ^ r₂) := by field_simp
    _ ≤ r₁ * ((a ^ r₁ / a ^ r₂) * a ^ r₂) := by gcongr
    _ = r₁ * a ^ r₁ := by field_simp

private lemma sSup_mul_rpow_eq_of_le {a p' : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp' : p' ≤ (Real.log a⁻¹)⁻¹) :
    sSup ((fun r : ℝ ↦ r * a ^ r) '' Set.Ici p') = Real.exp (-1) / Real.log a⁻¹ := by
  have hL_pos : 0 < Real.log a⁻¹ := Real.log_pos ((one_lt_inv₀ ha0).mpr ha1)
  have hbdd : BddAbove ((fun r : ℝ ↦ r * a ^ r) '' Set.Ici p') := by
    refine ⟨max 0 (Real.exp (-1) / Real.log a⁻¹), ?_⟩
    rintro _ ⟨r, _, rfl⟩
    by_cases hr0 : 0 < r
    · exact (mul_rpow_le_exp_neg_one_div_log ha0 ha1 hr0).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hr0)
        (Real.rpow_nonneg ha0.le _)).trans (le_max_left _ _)
  refine le_antisymm (csSup_le ⟨_, (Real.log a⁻¹)⁻¹, hp', rfl⟩ ?_)
    (le_csSup hbdd ⟨_, hp', mul_rpow_eq_at_opt ha0 ha1⟩)
  rintro _ ⟨r, _, rfl⟩
  by_cases hr0 : 0 < r
  · exact mul_rpow_le_exp_neg_one_div_log ha0 ha1 hr0
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hr0)
      (Real.rpow_nonneg ha0.le _)).trans (by positivity)

private lemma sSup_mul_rpow_eq_of_gt {a p' : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp' : (Real.log a⁻¹)⁻¹ < p') :
    sSup ((fun r : ℝ ↦ r * a ^ r) '' Set.Ici p') = p' * a ^ p' := by
  have hmem : p' * a ^ p' ∈ (fun r : ℝ ↦ r * a ^ r) '' Set.Ici p' := ⟨p', le_rfl, rfl⟩
  have hle : ∀ y ∈ (fun r : ℝ ↦ r * a ^ r) '' Set.Ici p', y ≤ p' * a ^ p' := by
    rintro _ ⟨r, hr, rfl⟩; exact mul_rpow_anti_on_opt ha0 ha1 hp'.le (hp'.le.trans hr) hr
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem)

private lemma three_sub_two_exp_lt_one {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    (hp_lt : p.toReal < pksThresholdExponent) :
    0 < 3 - 2 * Real.exp (1 - 1 / p.toReal) ∧ 3 - 2 * Real.exp (1 - 1 / p.toReal) < 1 := by
  have hp_gt1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hinv_gt : pksThresholdExponent⁻¹ < 1 / p.toReal := by
    rw [one_div]; exact inv_strictAnti₀ (zero_lt_one.trans hp_gt1) hp_lt
  have hlog_lt : 1 - 1 / p.toReal < Real.log (3 / 2) := by
    linarith [one_sub_inv_pksThresholdExponent]
  have hexp_lt : Real.exp (1 - 1 / p.toReal) < 3 / 2 :=
    (Real.exp_lt_exp.mpr hlog_lt).trans_eq (Real.exp_log (by norm_num))
  have hexp_gt1 : 1 < Real.exp (1 - 1 / p.toReal) := by
    rw [Real.one_lt_exp_iff, sub_pos, div_lt_one (zero_lt_one.trans hp_gt1)]; exact hp_gt1
  exact ⟨by linarith, by linarith⟩

private lemma pksThresholdRatio_inv_eq_div {M : ℝ} (hM : 8 * π < M) :
    (pksThresholdRatio M)⁻¹ = (3 * M - 8 * π) / (2 * M) := by
  have hM0 : M ≠ 0 := by linarith [pi_pos]
  rw [inv_pksThresholdRatio hM]; field_simp; ring

private lemma pksConjExp_le_inv_log_of_case {p : ℝ≥0∞} (hp1 : 1 < p) {M : ℝ}
    (hM : 8 * π < M)
    (hcase : (p = ⊤ ∨ pksThresholdExponent ≤ p.toReal) ∨
      (1 < p ∧ p ≠ ⊤ ∧ p.toReal < pksThresholdExponent ∧
        M ≤ 8 * π / (3 - 2 * Real.exp (1 - 1 / p.toReal)))) :
    pksConjExp p ≤ (Real.log (pksThresholdRatio M)⁻¹)⁻¹ := by
  have hlog_pos : 0 < Real.log (pksThresholdRatio M)⁻¹ := by
    rw [inv_pksThresholdRatio hM]; exact log_inv_pksThresholdRatio_pos hM
  have hinv_gt1 : 1 < (pksThresholdRatio M)⁻¹ := one_lt_inv_pksThresholdRatio hM
  have hinv_lt_32 : (pksThresholdRatio M)⁻¹ < 3 / 2 :=
    inv_pksThresholdRatio_lt_three_halves hM
  have hfinish : Real.log (pksThresholdRatio M)⁻¹ ≤ 1 - 1 / p.toReal →
      pksConjExp p ≤ (Real.log (pksThresholdRatio M)⁻¹)⁻¹ := fun hlog_le ↦ by
    rw [← inv_le_inv₀ (inv_pos.mpr hlog_pos) (pksConjExp_pos hp1), inv_inv,
      inv_pksConjExp_eq hp1, ENNReal.toReal_inv]
    simpa [one_div] using hlog_le
  rcases hcase with (rfl | hp_ge) | ⟨_, hptop, hp_lt, hM_le⟩
  · rw [pksConjExp_top, one_le_inv₀ hlog_pos]
    have hlog32 : Real.log (3 / 2) < 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact (Real.log_lt_log (zero_lt_one.trans hinv_gt1) hinv_lt_32).le.trans hlog32.le
  · refine hfinish ?_
    have hinv : 1 / p.toReal ≤ pksThresholdExponent⁻¹ := by
      rw [one_div]; exact inv_anti₀ pksThresholdExponent_pos hp_ge
    linarith [one_sub_inv_pksThresholdExponent,
      Real.log_lt_log (zero_lt_one.trans hinv_gt1) hinv_lt_32]
  · refine hfinish ?_
    obtain ⟨hden_pos, _⟩ := three_sub_two_exp_lt_one hp1 hptop hp_lt
    have hMpos : 0 < M := by linarith [pi_pos]
    have hbound1 : 3 - 2 * Real.exp (1 - 1 / p.toReal) ≤ 8 * π / M := by
      rw [le_div_iff₀ hMpos]; linarith [(le_div_iff₀ hden_pos).mp hM_le]
    have hexp_ge : (3 * M - 8 * π) / (2 * M) ≤ Real.exp (1 - 1 / p.toReal) := by
      refine le_trans (le_of_eq ?_) (by linarith : (3 - 8 * π / M) / 2 ≤ _); field_simp
    rw [pksThresholdRatio_inv_eq_div hM]
    exact (Real.log_le_iff_le_exp (by
      rw [← pksThresholdRatio_inv_eq_div hM]; exact zero_lt_one.trans hinv_gt1)).mpr hexp_ge

private lemma inv_log_lt_pksConjExp_of_gt {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    (hp_lt : p.toReal < pksThresholdExponent) {M : ℝ}
    (hM_gt : 8 * π / (3 - 2 * Real.exp (1 - 1 / p.toReal)) < M) :
    (Real.log (pksThresholdRatio M)⁻¹)⁻¹ < pksConjExp p := by
  obtain ⟨hden_pos, _⟩ := three_sub_two_exp_lt_one hp1 hptop hp_lt
  have hM : 8 * π < M :=
    ((lt_div_iff₀ hden_pos).mpr (by nlinarith [pi_pos])).trans hM_gt
  have hMpos : 0 < M := by linarith [pi_pos]
  have hlog_pos : 0 < Real.log (pksThresholdRatio M)⁻¹ := by
    rw [inv_pksThresholdRatio hM]; exact log_inv_pksThresholdRatio_pos hM
  have hbound : 8 * π / M < 3 - 2 * Real.exp (1 - 1 / p.toReal) := by
    rw [div_lt_iff₀ hMpos]; linarith [(div_lt_iff₀ hden_pos).mp hM_gt]
  have hexp_lt : Real.exp (1 - 1 / p.toReal) < (3 * M - 8 * π) / (2 * M) := by
    refine lt_of_lt_of_eq (by linarith : _ < (3 - 8 * π / M) / 2) ?_; field_simp
  have hlog_gt : 1 - 1 / p.toReal < Real.log (pksThresholdRatio M)⁻¹ := by
    rw [pksThresholdRatio_inv_eq_div hM]
    exact (Real.lt_log_iff_exp_lt (by
      rw [← pksThresholdRatio_inv_eq_div hM]
      exact zero_lt_one.trans (one_lt_inv_pksThresholdRatio hM))).mpr hexp_lt
  rw [← inv_lt_inv₀ (pksConjExp_pos hp1) (inv_pos.mpr hlog_pos), inv_inv,
    inv_pksConjExp_eq hp1, ENNReal.toReal_inv]
  simpa [one_div] using hlog_gt

private lemma pksLowerBoundFive_ge_mul_sSup {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hn₀_int : Integrable n₀) (hn₀_p : MemLp n₀ p volume)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    (4 * π)⁻¹ * ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNorm n₀ p volume).toReal) ^
        pksConjExp p *
      sSup ((fun r : ℝ ↦ r * pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ^ r) ''
        Set.Ici (pksConjExp p)) ≤
      pksCriticalTime n₀ := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set a : ℝ := pksThresholdRatio M
  set p' : ℝ := pksConjExp p
  have hM_pos : 0 < M := by linarith [pi_pos]
  have ha_pos : 0 < a := pksThresholdRatio_pos hM
  have hnorm_p_pos : 0 < (eLpNorm n₀ p volume).toReal :=
    eLpNorm_toReal_pos_of_integral_pos hM_pos hp1.le hn₀_p
  have hp'_pos : 0 < p' := pksConjExp_pos hp1
  have hL_pos : 0 < pksThresholdMass M := pksThresholdMass_pos hM
  have hL_eq : pksThresholdMass M = a * M := by
    dsimp only [a]; rw [pksThresholdRatio_eq_div hM_pos.ne', div_mul_cancel₀ _ hM_pos.ne']
  have hpoint : ∀ r ∈ Set.Ici p',
      (4 * π)⁻¹ * (M / (eLpNorm n₀ p volume).toReal) ^ p' * (r * a ^ r) ≤
        pksCriticalTime n₀ := by
    intro r hr
    obtain ⟨q, hq1, hqp, hqr⟩ := exists_pksConjExp_eq_of_le hp1 hr
    have hn₀_q : MemLp n₀ q volume := memLp_of_integrable_of_memLp hn₀_int hn₀_p hq1.le hqp
    have hnorm_q_pos := eLpNorm_toReal_pos_of_integral_pos hM_pos hq1.le hn₀_q
    have hinterp := eLpNorm_le_integral_mul_eLpNorm_rpow hn₀_nn hn₀_int hn₀_p hq1.le hqp
    rw [hqr] at hinterp
    have hr_pos : 0 < r := hp'_pos.trans_le hr
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hrhs_pos :
        0 < M ^ (1 - p' / r) * (eLpNorm n₀ p volume).toReal ^ (p' / r) := by positivity
    have hrpow_le := Real.rpow_le_rpow (div_nonneg hL_pos.le hrhs_pos.le)
      (div_le_div_of_nonneg_left hL_pos.le hnorm_q_pos hinterp) hr_pos.le
    have hM_split : M ^ r = M ^ (r - p') * M ^ p' := by
      rw [← Real.rpow_add hM_pos (r - p') p', sub_add_cancel]
    have hid : (pksThresholdMass M /
          (M ^ (1 - p' / r) * (eLpNorm n₀ p volume).toReal ^ (p' / r))) ^ r =
        a ^ r * (M / (eLpNorm n₀ p volume).toReal) ^ p' := by
      rw [Real.div_rpow hL_pos.le hrhs_pos.le,
        Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg hnorm_p_pos.le _),
        ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hnorm_p_pos.le,
        show (1 - p' / r) * r = r - p' by field_simp, show (p' / r) * r = p' by field_simp,
        hL_eq, Real.mul_rpow ha_pos.le hM_pos.le,
        Real.div_rpow hM_pos.le hnorm_p_pos.le, hM_split]
      have hMr_ne : M ^ (r - p') ≠ 0 := (Real.rpow_pos_of_pos hM_pos (r - p')).ne'
      have hnp_ne : (eLpNorm n₀ p volume).toReal ^ p' ≠ 0 :=
        (Real.rpow_pos_of_pos hnorm_p_pos p').ne'
      field_simp
    have hlow := pksLowerBound_pointwise_le_pksCriticalTime hq1 hn₀_int hn₀_q hn₀_nn hM
    rw [hqr] at hlow
    calc (4 * π)⁻¹ * (M / (eLpNorm n₀ p volume).toReal) ^ p' * (r * a ^ r)
        = (4 * π)⁻¹ * (r * (a ^ r * (M / (eLpNorm n₀ p volume).toReal) ^ p')) := by ring
      _ ≤ (4 * π)⁻¹ * (r * (pksThresholdMass M / (eLpNorm n₀ q volume).toReal) ^ r) := by
          rw [← hid]; gcongr
      _ ≤ pksCriticalTime n₀ := hlow
  set C : ℝ := (4 * π)⁻¹ * (M / (eLpNorm n₀ p volume).toReal) ^ p'
  have hC_pos : 0 < C := by positivity
  have hsup_le : sSup ((fun r : ℝ ↦ r * a ^ r) '' Set.Ici p') ≤ C⁻¹ * pksCriticalTime n₀ :=
    csSup_le ⟨_, p', le_rfl, rfl⟩ fun _ ⟨r, hr, h⟩ ↦ h ▸ by
      calc r * a ^ r = C⁻¹ * (C * (r * a ^ r)) := by field_simp
        _ ≤ C⁻¹ * pksCriticalTime n₀ :=
            mul_le_mul_of_nonneg_left (hpoint r hr) (inv_nonneg.mpr hC_pos.le)
  calc C * sSup ((fun r : ℝ ↦ r * a ^ r) '' Set.Ici p')
      ≤ C * (C⁻¹ * pksCriticalTime n₀) := mul_le_mul_of_nonneg_left hsup_le hC_pos.le
    _ = pksCriticalTime n₀ := by field_simp

/-- **Explicit $L^p$ lower bound (large exponent or small mass):** for $1 < p \le \infty$,
a.e. nonnegative $n_0 \in L^1(\mathbb{R}^2) \cap L^p(\mathbb{R}^2)$ with $M = \int n_0 > 8\pi$,
if $p \ge p_0$ (including $p = \infty$) or $p < p_0$ with
$M \le 8\pi / (3 - 2 e^{1 - 1/p})$, then
$(\pi e)^{-1} / (4 \ln(1 + (M - 8\pi) / (2M))) \cdot (M / \|n_0\|_p)^{p'} \le T^*_c(n_0)$. -/
theorem pksCriticalTime_ge_lp_case_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hn₀_int : Integrable n₀) (hn₀_p : MemLp n₀ p volume)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
    (hcase : (p = ⊤ ∨ pksThresholdExponent ≤ p.toReal) ∨
      (1 < p ∧ p ≠ ⊤ ∧ p.toReal < pksThresholdExponent ∧
        ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ≤
          8 * π / (3 - 2 * Real.exp (1 - 1 / p.toReal)))) :
    (π * Real.exp 1)⁻¹ /
        (4 * Real.log (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
          (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))) *
        ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNorm n₀ p volume).toReal) ^
          pksConjExp p ≤
      pksCriticalTime n₀ := by
  have hsup := sSup_mul_rpow_eq_of_le (pksThresholdRatio_pos hM) (pksThresholdRatio_lt_one hM)
    (pksConjExp_le_inv_log_of_case hp1 hM hcase)
  have hbound := pksLowerBoundFive_ge_mul_sSup hp1 hn₀_int hn₀_p hn₀_nn hM
  rw [hsup, inv_pksThresholdRatio hM] at hbound
  refine le_trans (le_of_eq ?_) hbound
  have hpi : π ≠ 0 := pi_ne_zero
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [Real.exp_neg]; field_simp

/-- **Explicit $L^\infty$ lower bound:** for a.e. nonnegative
$n_0 \in L^1(\mathbb{R}^2) \cap L^\infty(\mathbb{R}^2)$ with $M = \int n_0 > 8\pi$,
$(\pi e)^{-1} / (4 \ln(1 + (M - 8\pi) / (2M))) \cdot (M / \|n_0\|_\infty) \le T^*_c(n_0)$. -/
theorem pksCriticalTime_ge_linfty {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_top : MemLp n₀ ⊤ volume) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    (π * Real.exp 1)⁻¹ /
        (4 * Real.log (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
          (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))) *
        ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNormEssSup n₀ volume).toReal) ≤
      pksCriticalTime n₀ := by
  have h := pksCriticalTime_ge_lp_case_le (p := ⊤) ENNReal.one_lt_top hn₀_int hn₀_top hn₀_nn hM
    (Or.inl (Or.inl rfl))
  rwa [pksConjExp_top, Real.rpow_one, eLpNorm_exponent_top hn₀_top.aestronglyMeasurable] at h

/-- **Explicit $L^p$ lower bound (small exponent and large mass):** for $1 < p < p_0$ and
a.e. nonnegative $n_0 \in L^1(\mathbb{R}^2) \cap L^p(\mathbb{R}^2)$ with
$M = \int n_0 > 8\pi / (3 - 2 e^{1 - 1/p})$,
$(p' / (4\pi)) (L(M) / \|n_0\|_p)^{p'} \le T^*_c(n_0)$. -/
theorem pksCriticalTime_ge_lp_case_gt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ⊤) (hp_lt : p.toReal < pksThresholdExponent)
    (hn₀_int : Integrable n₀) (hn₀_p : MemLp n₀ p volume) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM_gt : 8 * π / (3 - 2 * Real.exp (1 - 1 / p.toReal)) <
      ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    pksConjExp p / (4 * π) *
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
          (eLpNorm n₀ p volume).toReal) ^ pksConjExp p ≤
      pksCriticalTime n₀ := by
  obtain ⟨hden_pos, _⟩ := three_sub_two_exp_lt_one hp1 hptop hp_lt
  have hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x :=
    ((lt_div_iff₀ hden_pos).mpr (by nlinarith [pi_pos])).trans hM_gt
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  have hM_pos : 0 < M := by linarith [pi_pos]
  have ha0 : 0 < pksThresholdRatio M := pksThresholdRatio_pos hM
  have hnorm_pos : 0 < (eLpNorm n₀ p volume).toReal :=
    eLpNorm_toReal_pos_of_integral_pos hM_pos hp1.le hn₀_p
  have hsup := sSup_mul_rpow_eq_of_gt ha0 (pksThresholdRatio_lt_one hM)
    (inv_log_lt_pksConjExp_of_gt hp1 hptop hp_lt hM_gt)
  have hbound := pksLowerBoundFive_ge_mul_sSup hp1 hn₀_int hn₀_p hn₀_nn hM
  rw [hsup] at hbound
  refine le_trans (le_of_eq ?_) hbound
  have hL_eq : pksThresholdMass M = pksThresholdRatio M * M := by
    rw [pksThresholdRatio_eq_div hM_pos.ne', div_mul_cancel₀ _ hM_pos.ne']
  rw [hL_eq, mul_div_assoc, Real.mul_rpow ha0.le (div_nonneg hM_pos.le hnorm_pos.le)]
  ring

end ExplicitLpBounds

/-! ### 2. Weak $L^\infty$ Bound, $\kappa$-Comparison, and $M \to 8\pi^+$ Limit -/

section Remarks

/-- **Weak $L^\infty$-contraction lower bound:** for a.e. nonnegative
$n_0 \in L^1(\mathbb{R}^2) \cap L^\infty(\mathbb{R}^2)$ with $M = \int n_0 > 8\pi$,
$\pi^{-1} / (4 (1 + (M - 8\pi) / (2M))) \cdot (M / \|n_0\|_\infty) \le T^*_c(n_0)$. -/
theorem pksCriticalTime_ge_linfty_weak {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_top : MemLp n₀ ⊤ volume) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    (π⁻¹ / (4 * (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
          (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)))) *
        ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNormEssSup n₀ volume).toReal) ≤
      pksCriticalTime n₀ := by
  have hlow := pksLowerBound_pointwise_le_pksCriticalTime
    ENNReal.one_lt_top hn₀_int hn₀_top hn₀_nn hM
  rw [pksConjExp_top, one_mul, Real.rpow_one,
    eLpNorm_exponent_top hn₀_top.aestronglyMeasurable] at hlow
  refine le_trans (le_of_eq ?_) hlow
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x; have hM_pos : 0 < M := by linarith [pi_pos]
  have hL_eq : pksThresholdMass M = M / (1 + (M - 8 * π) / (2 * M)) := by
    rw [← inv_pksThresholdRatio hM, pksThresholdRatio_eq_div hM_pos.ne']
    have hL0 := (pksThresholdMass_pos hM).ne'; have hM0 := hM_pos.ne'; field_simp
  rw [hL_eq]; have hden : 1 + (M - 8 * π) / (2 * M) ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero; field_simp

/-- Comparison constant $\kappa := \frac{2e}{3}\ln(3/2) < 1$. -/
def pksComparisonKappa : ℝ := (2 * Real.exp 1 / 3) * Real.log (3 / 2)

theorem pksComparisonKappa_def :
    pksComparisonKappa = (2 * Real.exp 1 / 3) * Real.log (3 / 2) := by rfl

/-- Strict positivity `0 < pksComparisonKappa`. -/
theorem pksComparisonKappa_pos : 0 < pksComparisonKappa := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1; rw [pksComparisonKappa_def]; positivity

/-- Sharp upper bound `pksComparisonKappa < 1`. -/
theorem pksComparisonKappa_lt_one : pksComparisonKappa < 1 := by
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (3 / 2) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h1 : 2 * Real.exp 1 / 3 < 2 := by linarith
  rw [pksComparisonKappa_def]; nlinarith

private lemma strictMonoOn_log_div_self_Icc_one_exp :
    StrictMonoOn (fun x : ℝ ↦ Real.log x / x) (Set.Icc 1 (Real.exp 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 (Real.exp 1))
    (ContinuousOn.div (Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans_le hx.1).ne')
      continuousOn_id fun x hx ↦ (zero_lt_one.trans_le hx.1).ne') fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx; have hx_pos : 0 < x := zero_lt_one.trans hx.1
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log t / t) ((1 - Real.log x) / x ^ 2) x := by
    refine
      ((Real.hasDerivAt_log hx_pos.ne').div (hasDerivAt_id x) hx_pos.ne').congr_deriv ?_
    have hxne : x ≠ 0 := hx_pos.ne'; dsimp; field_simp
  rw [hderiv.deriv]
  exact div_pos (sub_pos.mpr ((Real.log_lt_iff_lt_exp hx_pos).mpr hx.2)) (sq_pos_of_pos hx_pos)

/-- **Pointwise comparison ($\kappa$-inequality):** $(1 + u)^{-1} \le \kappa e^{-1} / \ln(1 + u)$
for $u \in (0, 1/2]$. -/
theorem one_add_inv_le_kappa_mul_inv_log {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (1 + u)⁻¹ ≤ pksComparisonKappa * (Real.exp (-1) / Real.log (1 + u)) := by
  have h1u_gt1 : 1 < 1 + u := by linarith [hu.1]
  have h1u_le32 : 1 + u ≤ 3 / 2 := by linarith [hu.2]
  have h32_le_exp : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_two]
  have hle := strictMonoOn_log_div_self_Icc_one_exp.monotoneOn
    ⟨h1u_gt1.le, h1u_le32.trans h32_le_exp⟩ ⟨by norm_num, h32_le_exp⟩ h1u_le32
  have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos h1u_gt1
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1; have h1u_pos : 0 < 1 + u := by positivity
  rw [pksComparisonKappa_def, Real.exp_neg]
  calc (1 + u)⁻¹ = (Real.log (1 + u) / (1 + u)) / Real.log (1 + u) := by field_simp
    _ ≤ (Real.log (3 / 2) / (3 / 2)) / Real.log (1 + u) :=
        div_le_div_of_nonneg_right hle hlog_pos.le
    _ = ((2 * Real.exp 1 / 3) * Real.log (3 / 2)) * ((Real.exp 1)⁻¹ / Real.log (1 + u)) := by
        field_simp

/-- **Upper comparison:** for all $u \in (0, 1/2]$,
$\kappa e^{-1} / \ln(1 + u) \le e^{-1} / \ln(1 + u)$. -/
theorem kappa_mul_inv_log_le_inv_log {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    pksComparisonKappa * (Real.exp (-1) / Real.log (1 + u)) ≤ Real.exp (-1) / Real.log (1 + u) :=
  mul_le_of_le_one_left (div_nonneg (Real.exp_pos (-1)).le
    (Real.log_pos (by linarith [hu.1])).le) pksComparisonKappa_lt_one.le

/-- **Extended-real comparison on $[0, 1/2]$:** in `ℝ≥0∞`, the comparison holds on $[0, 1/2]$. -/
theorem ennreal_one_add_inv_le_kappa_mul_inv_log {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal ((1 + u)⁻¹) ≤ ENNReal.ofReal pksComparisonKappa *
        (ENNReal.ofReal (Real.exp (-1)) / ENNReal.ofReal (Real.log (1 + u))) ∧
      ENNReal.ofReal pksComparisonKappa *
        (ENNReal.ofReal (Real.exp (-1)) / ENNReal.ofReal (Real.log (1 + u))) ≤
        ENNReal.ofReal (Real.exp (-1)) / ENNReal.ofReal (Real.log (1 + u)) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp only [add_zero, Real.log_one, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos (-1))),
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr pksComparisonKappa_pos), le_top, and_self]
  · have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
    have hmul : ENNReal.ofReal pksComparisonKappa *
        (ENNReal.ofReal (Real.exp (-1)) / ENNReal.ofReal (Real.log (1 + u))) =
        ENNReal.ofReal (pksComparisonKappa * (Real.exp (-1) / Real.log (1 + u))) := by
      rw [← ENNReal.ofReal_div_of_pos hlog_pos, ← ENNReal.ofReal_mul pksComparisonKappa_pos.le]
    rw [hmul, ← ENNReal.ofReal_div_of_pos hlog_pos]
    exact ⟨ENNReal.ofReal_le_ofReal (one_add_inv_le_kappa_mul_inv_log ⟨hu_pos, hu.2⟩),
      ENNReal.ofReal_le_ofReal (kappa_mul_inv_log_le_inv_log ⟨hu_pos, hu.2⟩)⟩

/-- **Non-reversibility:** no $\delta > 0$ satisfies $\delta / \ln(1 + u) \le (1 + u)^{-1}$ on
$(0, 1/2]$. -/
theorem not_exists_delta_inv_log_le_one_add_inv :
    ¬ ∃ δ > 0, ∀ u ∈ Set.Ioc (0 : ℝ) (1 / 2), δ / Real.log (1 + u) ≤ (1 + u)⁻¹ := by
  rintro ⟨δ, hδ_pos, hfor⟩; set u : ℝ := min (1 / 2) (δ / 2)
  have hu_pos : 0 < u := lt_min (by norm_num) (half_pos hδ_pos)
  have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hlog_le_u : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
  have hδ_le := (div_le_iff₀ hlog_pos).mp (hfor u ⟨hu_pos, min_le_left _ _⟩)
  have hprod_le := mul_le_mul (inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ 1 + u by linarith))
    hlog_le_u hlog_pos.le zero_le_one
  linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]

/-- **Strict superiority of the improved $L^\infty$ bound** for $n_0 \in L^\infty$ with
$M = \int n_0 > 8\pi$. -/
theorem pksLowerBoundFour_lt_pksLowerBoundTwoBis {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_top : MemLp n₀ ⊤ volume) (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    (π⁻¹ / (4 * (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
          (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)))) *
        ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNormEssSup n₀ volume).toReal) <
      (π * Real.exp 1)⁻¹ /
          (4 * Real.log (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
            (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))) *
          ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNormEssSup n₀ volume).toReal) := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x; set u : ℝ := (M - 8 * π) / (2 * M)
  have hM_pos : 0 < M := by linarith [pi_pos]
  have hnorm_pos := eLpNormEssSup_toReal_pos_of_integral_pos hM_pos hn₀_top
  have hu_pos : 0 < u := div_pos (sub_pos.mpr hM) (by positivity)
  have hu_lt : u < 1 / 2 := by
    have hlt := inv_pksThresholdRatio_lt_three_halves hM
    rw [inv_pksThresholdRatio hM] at hlt; dsimp only [u]; linarith
  have hchain : (1 + u)⁻¹ < Real.exp (-1) / Real.log (1 + u) :=
    (one_add_inv_le_kappa_mul_inv_log ⟨hu_pos, hu_lt.le⟩).trans_lt
      (mul_lt_of_lt_one_left
        (div_pos (Real.exp_pos (-1)) (log_inv_pksThresholdRatio_pos hM))
        pksComparisonKappa_lt_one)
  have hscale_pos : 0 < (π⁻¹ / 4) * (M / (eLpNormEssSup n₀ volume).toReal) := by positivity
  have h1u : 1 + u ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero; have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  calc (π⁻¹ / (4 * (1 + u))) * (M / (eLpNormEssSup n₀ volume).toReal)
      = ((π⁻¹ / 4) * (M / (eLpNormEssSup n₀ volume).toReal)) * (1 + u)⁻¹ := by field_simp
    _ < ((π⁻¹ / 4) * (M / (eLpNormEssSup n₀ volume).toReal)) *
          (Real.exp (-1) / Real.log (1 + u)) :=
        mul_lt_mul_of_pos_left hchain hscale_pos
    _ = (π * Real.exp 1)⁻¹ / (4 * Real.log (1 + u)) *
          (M / (eLpNormEssSup n₀ volume).toReal) := by
        rw [Real.exp_neg]; field_simp

/-- **Alternative $M \to 8\pi^+$ critical-time divergence from $L^p$ lower bounds:** for
$1 < p \le \infty$ and nonnegative $n_0 \in L^1 \cap L^p$ with $\int n_0 > 0$. -/
theorem tendsto_pksCriticalTime_atTop_of_memLp {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hn₀_int : Integrable n₀) (hn₀_p : MemLp n₀ p volume)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM₀ : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    Tendsto (fun M : ℝ ↦ pksCriticalTime ((M / ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) • n₀))
      (𝓝[>] (8 * π)) atTop := by
  set M₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  have hnorm_pos := eLpNorm_toReal_pos_of_integral_pos hM₀ hp1.le hn₀_p
  set K : ℝ := (π * Real.exp 1)⁻¹ / 4 * (M₀ / (eLpNorm n₀ p volume).toReal) ^ pksConjExp p
  have hlog_tend :
      Tendsto (fun M : ℝ ↦ Real.log (1 + (M - 8 * π) / (2 * M))) (𝓝[>] (8 * π)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont :
          ContinuousAt (fun M : ℝ ↦ Real.log (1 + (M - 8 * π) / (2 * M))) (8 * π) := by
        have hden : 2 * (8 * π) ≠ 0 := by positivity
        have harg : 1 + (8 * π - 8 * π) / (2 * (8 * π)) ≠ 0 := by norm_num
        fun_prop (disch := first | exact hden | exact harg)
      have hval : Real.log (1 + (8 * π - 8 * π) / (2 * (8 * π))) = 0 := by simp
      rw [← hval]; exact hcont.continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with M hM; exact log_inv_pksThresholdRatio_pos hM
  have hdiv_tend :
      Tendsto (fun M : ℝ ↦ K / Real.log (1 + (M - 8 * π) / (2 * M))) (𝓝[>] (8 * π)) atTop :=
    Tendsto.const_mul_atTop (by positivity : 0 < K) (tendsto_inv_nhdsGT_zero.comp hlog_tend)
  have hev_cond : ∀ᶠ M : ℝ in 𝓝[>] (8 * π), (p = ⊤ ∨ pksThresholdExponent ≤ p.toReal) ∨
      (1 < p ∧ p ≠ ⊤ ∧ p.toReal < pksThresholdExponent ∧
        M ≤ 8 * π / (3 - 2 * Real.exp (1 - 1 / p.toReal))) := by
    by_cases htop_or_ge : p = ⊤ ∨ pksThresholdExponent ≤ p.toReal
    · exact Eventually.of_forall fun _ ↦ Or.inl htop_or_ge
    · push Not at htop_or_ge; obtain ⟨hptop, hp_lt⟩ := htop_or_ge
      obtain ⟨hden_pos, _⟩ := three_sub_two_exp_lt_one hp1 hptop hp_lt
      have hupper : 8 * π < 8 * π / (3 - 2 * Real.exp (1 - 1 / p.toReal)) :=
        (lt_div_iff₀ hden_pos).mpr (show 8 * π * (3 - 2 * Real.exp (1 - 1 / p.toReal)) < 8 * π by
          nlinarith [pi_pos])
      filter_upwards [Ioo_mem_nhdsGT hupper] with M hM
      exact Or.inr ⟨hp1, hptop, hp_lt, hM.2.le⟩
  refine tendsto_atTop_mono' _ ?_ hdiv_tend
  filter_upwards [self_mem_nhdsWithin, hev_cond] with M hM hcase
  rw [Set.mem_Ioi] at hM; have hMpos : 0 < M := by linarith [pi_pos]
  have hc_pos : 0 < M / M₀ := div_pos hMpos hM₀
  have heq_mass : ∫ x : EuclideanSpace ℝ (Fin 2), ((M / M₀) • n₀) x = M := by
    change ∫ x : EuclideanSpace ℝ (Fin 2), (M / M₀) • n₀ x = M
    rw [integral_smul, smul_eq_mul, div_mul_cancel₀ M hM₀.ne']
  have heq_norm : (eLpNorm ((M / M₀) • n₀) p volume).toReal =
      (M / M₀) * (eLpNorm n₀ p volume).toReal := by
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hc_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
  have hlow := pksCriticalTime_ge_lp_case_le hp1 (hn₀_int.smul (M / M₀))
    (hn₀_p.const_smul (M / M₀)) (hn₀_nn.mono fun x hx ↦ mul_nonneg hc_pos.le hx)
    (by rwa [heq_mass]) (by simp only [heq_mass]; exact hcase)
  simp only [heq_mass, heq_norm] at hlow
  have hratio_eq : M / ((M / M₀) * (eLpNorm n₀ p volume).toReal) =
      M₀ / (eLpNorm n₀ p volume).toReal := by
    have hMne : M ≠ 0 := hMpos.ne'; have hM0ne : M₀ ≠ 0 := hM₀.ne'
    have hnne : (eLpNorm n₀ p volume).toReal ≠ 0 := hnorm_pos.ne'; field_simp
  rw [hratio_eq] at hlow; refine le_trans (le_of_eq ?_) hlow; dsimp only [K]; ring

private lemma pksLowerBoundThree_factor_eq {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    pksConjExp p / (4 * π) *
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
          (eLpNorm n₀ p volume).toReal) ^ pksConjExp p =
      (4 * π)⁻¹ * ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNorm n₀ p volume).toReal) ^
        pksConjExp p *
        (pksConjExp p * pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ^
          pksConjExp p) ∧
    (π * Real.exp 1)⁻¹ /
        (4 * Real.log (1 / pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))) *
        ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNorm n₀ p volume).toReal) ^
          pksConjExp p =
      (4 * π)⁻¹ * ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNorm n₀ p volume).toReal) ^
        pksConjExp p *
        (Real.exp (-1) /
          Real.log (pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))⁻¹) := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x; have hM_pos : 0 < M := by linarith [pi_pos]
  have hL_eq : pksThresholdMass M = pksThresholdRatio M * M := by
    rw [pksThresholdRatio_eq_div hM_pos.ne', div_mul_cancel₀ _ hM_pos.ne']
  constructor
  · rw [hL_eq, mul_div_assoc, Real.mul_rpow (pksThresholdRatio_pos hM).le
      (div_nonneg hM_pos.le ENNReal.toReal_nonneg)]; ring
  · rw [one_div, Real.exp_neg]; ring

/-- **Comparison between the two $L^p$ lower bounds ($\le$):** for all $1 < p \le \infty$ and
$M = \int n_0 > 8\pi$, the Case (b) bound is at most the Case (a) bound. -/
theorem pksLowerBoundThree_le_pksLowerBoundTwo {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    pksConjExp p / (4 * π) *
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
          (eLpNorm n₀ p volume).toReal) ^ pksConjExp p ≤
      (π * Real.exp 1)⁻¹ /
          (4 * Real.log (1 / pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))) *
          ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNorm n₀ p volume).toReal) ^
            pksConjExp p := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x; have hM_pos : 0 < M := by linarith [pi_pos]
  have hle_sup := mul_rpow_le_exp_neg_one_div_log (pksThresholdRatio_pos hM)
    (pksThresholdRatio_lt_one hM) (pksConjExp_pos hp1)
  have hpow_nn : 0 ≤ (M / (eLpNorm n₀ p volume).toReal) ^ pksConjExp p :=
    Real.rpow_nonneg (div_nonneg hM_pos.le ENNReal.toReal_nonneg) _
  obtain ⟨hl, hr⟩ := pksLowerBoundThree_factor_eq (p := p) hM
  rw [hl, hr]; exact mul_le_mul_of_nonneg_left hle_sup (mul_nonneg (by positivity) hpow_nn)

/-- **Strict comparison between the two $L^p$ lower bounds** when $n_0 \in L^p$,
$M = \int n_0 > 8\pi$, and $p' < (\ln(1 / a(M)))^{-1}$. -/
theorem pksLowerBoundThree_lt_pksLowerBoundTwo {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hn₀_p : MemLp n₀ p volume)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
    (hpr : pksConjExp p <
      (Real.log (1 / pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)))⁻¹) :
    pksConjExp p / (4 * π) *
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
          (eLpNorm n₀ p volume).toReal) ^ pksConjExp p <
      (π * Real.exp 1)⁻¹ /
          (4 * Real.log (1 / pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))) *
          ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (eLpNorm n₀ p volume).toReal) ^
            pksConjExp p := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x; have hM_pos : 0 < M := by linarith [pi_pos]
  have hnorm_pos := eLpNorm_toReal_pos_of_integral_pos hM_pos hp1.le hn₀_p
  have hlt := mul_rpow_lt_exp_neg_one_div_log (pksThresholdRatio_pos hM)
    (pksThresholdRatio_lt_one hM) (pksConjExp_pos hp1) (by simpa [one_div] using hpr.ne)
  obtain ⟨hl, hr⟩ := pksLowerBoundThree_factor_eq (p := p) hM
  rw [hl, hr]; exact mul_lt_mul_of_pos_left hlt (by positivity)

end Remarks

end Papers.arxiv_2306_07076

end
