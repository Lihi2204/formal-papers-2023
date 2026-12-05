module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Efficiency of the
   Multisection Method", arXiv:2303.03314, https://arxiv.org/abs/2303.03314v1, DOI:
   https://doi.org/10.1016/j.jcmds.2024.100106. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03314.BenchmarkFunctions
public import Papers.arxiv_2303_03314.EfficiencyModel
public import Papers.arxiv_2303_03314.RelativeEfficiency

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Benchmarks and Table 1 Model Verification (`arXiv:2303.03314`)

This module formalizes the numerical verification and synthesis of Sections 4 and 5 (*Numerical
Calculations* and *Concluding Comments*) of J. S. C. Prentice, *Efficiency of the Multisection
Method* (`arXiv:2303.03314v1`, lines 227–289) in namespace `Papers.arxiv_2303_03314`, proved
under standard Lean axioms:

1. Rigorous enclosures for the Table 1 predictions $N_{\min}(R)$
   (`Papers.arxiv_2303_03314.optimalSections`) and $\mathrm{RelEff}(R)$
   (`Papers.arxiv_2303_03314.relEff`) at each benchmark ratio
   $R \in \{273, 217, 551, 360, 118, 144\}$, discrete integer optimality over
   $N \in \mathbb{N}_{\ge 2}$, and three-significant-figure sensitivity near $R \approx 216.6$
   ($2.17 \times 10^2 \mapsto 67, 0.214$) and $R \approx 143.6$
   ($1.44 \times 10^2 \mapsto 49, 0.236$).
2. Cross-benchmark synthesis (`Papers.arxiv_2303_03314.table1_summary_benchmarks`): $R$ shares
   the same order of magnitude ($100 < R < 600$), optimal section counts far exceed bisection
   ($N_{\min} > 42$), discrete minimizers exist at $N^* \ge 42$, and
   $\mathrm{RelEff}(R) \in (0.17, 0.25)$ across all six cases.

The six Table 1 test functions (`Papers.arxiv_2303_03314.benchSinCos` through
`Papers.arxiv_2303_03314.benchLogSqSubSeven`) and their root and $N$-section convergence
theorems (`*_spec`) are formalized in `Papers.arxiv_2303_03314.BenchmarkFunctions`.

## Main declarations

* Table 1 efficiency enclosures and discrete optimality (in `Papers.arxiv_2303_03314`):
  `Papers.arxiv_2303_03314.table1_sin_cos_efficiency`,
  `Papers.arxiv_2303_03314.table1_exp_sub_efficiency`,
  `Papers.arxiv_2303_03314.table1_exp_sub_rounded_sensitivity`,
  `Papers.arxiv_2303_03314.table1_sq_sub_eight_efficiency`,
  `Papers.arxiv_2303_03314.table1_recip_efficiency`,
  `Papers.arxiv_2303_03314.table1_exp_neg_sin_efficiency`,
  `Papers.arxiv_2303_03314.table1_log_sq_sub_seven_efficiency`,
  `Papers.arxiv_2303_03314.table1_log_sq_sub_seven_rounded_sensitivity`,
  `Papers.arxiv_2303_03314.table1_summary_benchmarks`.

## Source correspondence

All references are to `N_Section_efficiency_arXiv.tex`
(`arXiv:2303.03314v1`), Sections 4 and 5:

* Lines 237–256 (Table 1 Row 1 $\sin x - \cos x$ on $[0, \pi / 2]$, $R = 273$):
  `Papers.arxiv_2303_03314.table1_sin_cos_efficiency`.
* Lines 244–245 (Table 1 Row 2 $e^x - 2 - x$ on $[1, 4]$, $R = 217$ and $R = 216.6$):
  `Papers.arxiv_2303_03314.table1_exp_sub_efficiency`,
  `Papers.arxiv_2303_03314.table1_exp_sub_rounded_sensitivity`.
* Lines 246–247 (Table 1 Row 3 $x^2 - 8$ on $[-5, -2]$, $R = 551$):
  `Papers.arxiv_2303_03314.table1_sq_sub_eight_efficiency`.
* Lines 248–249 (Table 1 Row 4 $\frac{1}{10 - x} - \frac{1}{4}$ on $[-2, 7]$, $R = 360$):
  `Papers.arxiv_2303_03314.table1_recip_efficiency`.
* Lines 250–251 (Table 1 Row 5 $e^{-x} \sin x$ on $[-8, -5]$, $R = 118$):
  `Papers.arxiv_2303_03314.table1_exp_neg_sin_efficiency`.
* Lines 252–253 (Table 1 Row 6 $\ln(x^2) - 7$ on $[20, 40]$, $R = 144$ and $R = 143.6$):
  `Papers.arxiv_2303_03314.table1_log_sq_sub_seven_efficiency`,
  `Papers.arxiv_2303_03314.table1_log_sq_sub_seven_rounded_sensitivity`.
* Lines 261–289 (Sections 4 and 5: $N_{\min} \gg 2$, consistent relative efficiency
  $\mathrm{RelEff} \approx 0.2$, and ~80\% physical-time savings relative to bisection):
  `Papers.arxiv_2303_03314.table1_summary_benchmarks`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_03314

open Filter Set
open scoped Topology

/-! ### Smooth-base enclosures for `optimalSections`, `relEff`, and discrete minimizers -/

private lemma optimalSections_bracket {R B logLo logHi xLo xHi : ℝ}
    (hB : 0 < B) (hxLo : 1 < xLo) (hxHi : 1 < xHi) (hR : 0 < R)
    (hlogLo : logLo < Real.log B) (hlogHi : Real.log B < logHi)
    (hcondLo : xLo * (logHi - 2) + xLo ^ 2 / B ≤ R)
    (hcondHi : R ≤ xHi * logLo - B) :
    xLo < optimalSections R ∧ optimalSections R < xHi := by
  have hxLo_pos : 0 < xLo := zero_lt_one.trans hxLo
  have hxHi_pos : 0 < xHi := zero_lt_one.trans hxHi
  constructor
  · rw [lt_optimalSections_iff hxLo hR]
    have hlog_eq : Real.log xLo = Real.log B + Real.log (xLo / B) := by
      have hmul : B * (xLo / B) = xLo := mul_div_cancel₀ xLo hB.ne'
      conv_lhs => rw [← hmul]
      exact Real.log_mul hB.ne' (div_pos hxLo_pos hB).ne'
    have hle : Real.log (xLo / B) ≤ xLo / B - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hxLo_pos hB)
    have hxsq : xLo * (xLo / B) = xLo ^ 2 / B := by ring
    have hupper : xLo * Real.log xLo - xLo < xLo * (logHi - 2) + xLo ^ 2 / B := by
      rw [hlog_eq]
      nlinarith
    exact hupper.trans_le hcondLo
  · rw [optimalSections_lt_iff hxHi hR]
    have hlog_eq : Real.log xHi = Real.log B + Real.log (xHi / B) := by
      have hmul : B * (xHi / B) = xHi := mul_div_cancel₀ xHi hB.ne'
      conv_lhs => rw [← hmul]
      exact Real.log_mul hB.ne' (div_pos hxHi_pos hB).ne'
    have hle : 1 - B / xHi ≤ Real.log (xHi / B) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hxHi_pos hB)
      simpa [inv_div] using h
    have hlower : xHi * logLo - B < xHi * Real.log xHi - xHi := by
      have hBx : xHi * (B / xHi) = B := mul_div_cancel₀ B hxHi_pos.ne'
      rw [hlog_eq]
      nlinarith
    exact hcondHi.trans_lt hlower

private lemma relEff_bracket_of_optimalSections {R xLo xHi : ℝ}
    (hR : 0 < R) (hoptLo : xLo < optimalSections R)
    (hoptHi : optimalSections R < xHi) :
    xLo * (0.6931471803 : ℝ) / (2 + R) < relEff R ∧
      relEff R < xHi * (0.6931471808 : ℝ) / (2 + R) := by
  have h2R : 0 < 2 + R := by linarith
  have hopt_pos : 0 < optimalSections R := by
    linarith [two_lt_optimalSections hR]
  rw [relEff_eq_optimalSections_mul_log_two_div hR]
  constructor
  · have hmul :
        xLo * (0.6931471803 : ℝ) < optimalSections R * Real.log 2 := by
      nlinarith [Real.log_two_gt_d9]
    exact div_lt_div_of_pos_right hmul h2R
  · have hmul :
        optimalSections R * Real.log 2 < xHi * (0.6931471808 : ℝ) := by
      nlinarith [Real.log_two_lt_d9]
    exact div_lt_div_of_pos_right hmul h2R

private lemma exists_isMinOn_nat_physicalTime_ge_of_floor {m c a b μ : ℝ} {k : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hμ : 0 < μ) (hba : μ < b - a)
    (hk : (k : ℝ) < optimalSections (c / m)) :
    ∃ N_star : ℕ, k ≤ N_star ∧
      IsMinOn (fun N : ℕ ↦ physicalTime m c a b μ (N : ℝ))
        {N : ℕ | 2 ≤ N} N_star ∧
      physicalTime m c a b μ (N_star : ℝ) <
        physicalTime m c a b μ 2 := by
  obtain ⟨N_star, _, hmin, hlt2⟩ :=
    exists_isMinOn_nat_physicalTime hm hc hμ hba
  refine ⟨N_star, ?_, hmin, hlt2⟩
  by_contra hlt_k
  have hN_lt_k : N_star < k := Nat.lt_of_not_ge hlt_k
  have hk_ge2 : 2 ≤ k := by omega
  have hk_mem : k ∈ {N : ℕ | 2 ≤ N} := hk_ge2
  have hle_k : physicalTime m c a b μ (N_star : ℝ) ≤
      physicalTime m c a b μ (k : ℝ) := hmin hk_mem
  have hanti := strictAntiOn_physicalTime hm hc hμ hba
  have hN_gt1 : (1 : ℝ) < (N_star : ℝ) := by exact_mod_cast (by omega : 1 < N_star)
  have hN_lt_real : (N_star : ℝ) < (k : ℝ) := by exact_mod_cast hN_lt_k
  have hN_mem : (N_star : ℝ) ∈ Set.Ioc 1 (optimalSections (c / m)) :=
    ⟨hN_gt1, (hN_lt_real.trans hk).le⟩
  have hk_mem' : (k : ℝ) ∈ Set.Ioc 1 (optimalSections (c / m)) :=
    ⟨hN_gt1.trans hN_lt_real, hk.le⟩
  linarith [hanti hN_mem hk_mem' hN_lt_real]

/-! ### Verified Table 1 model predictions and three-significant-figure sensitivity -/

/-- Row 1 Table 1 verification ($f_1(x) = \sin x - \cos x$, $R = 273$):
$80.55 < N_{\min}(273) < 80.56$ (rounding to $81$) and
$0.2030 < \mathrm{RelEff}(273) < 0.2031$ (rounding to $0.203$). -/
theorem table1_sin_cos_efficiency :
    8055 / 100 < optimalSections 273 ∧
      optimalSections 273 < 8056 / 100 ∧
      0.2030 < relEff 273 ∧
      relEff 273 < 0.2031 := by
  have hlogLo : 4 * (0.6931471803 : ℝ) + 1.6094379123 < Real.log 80 := by
    have hmul : (80 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * 5 := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlogHi : Real.log 80 < 4 * (0.6931471808 : ℝ) + 1.6094379126 := by
    have hmul : (80 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * 5 := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hopt := optimalSections_bracket (R := 273) (B := 80) (xLo := 8055 / 100) (xHi := 8056 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlogLo hlogHi
    (by norm_num) (by norm_num)
  have hre := relEff_bracket_of_optimalSections (by norm_num) hopt.1 hopt.2
  exact ⟨hopt.1, hopt.2, by linarith [hre.1], by linarith [hre.2]⟩

private lemma log_67_5_bounds :
    3 * (1.0986122885 : ℝ) + 1.6094379123 - 0.6931471808 < Real.log (135 / 2) ∧
      Real.log (135 / 2) < 3 * (1.0986122888 : ℝ) + 1.6094379126 - 0.6931471803 := by
  have hfac : (135 / 2 : ℝ) = ((3 : ℝ) ^ (3 : ℕ) * 5) / 2 := by norm_num
  have hlog : Real.log (135 / 2) = 3 * Real.log 3 + Real.log 5 - Real.log 2 := by
    rw [hfac, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hlog]
  constructor
  · linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  · linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

/-- Row 2 Table 1 verification ($f_2(x) = e^x - 2 - x$, $R = 217$):
$67.54 < N_{\min}(217) < 67.55$ and $0.2137 < \mathrm{RelEff}(217) < 0.2139$
(rounding to $0.214$). -/
theorem table1_exp_sub_efficiency :
    6754 / 100 < optimalSections 217 ∧
      optimalSections 217 < 6755 / 100 ∧
      0.2137 < relEff 217 ∧
      relEff 217 < 0.2139 := by
  have hopt := optimalSections_bracket (R := 217) (B := 135 / 2)
    (xLo := 6754 / 100) (xHi := 6755 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) log_67_5_bounds.1 log_67_5_bounds.2 (by norm_num) (by norm_num)
  have hre := relEff_bracket_of_optimalSections (by norm_num) hopt.1 hopt.2
  exact ⟨hopt.1, hopt.2, by linarith [hre.1], by linarith [hre.2]⟩

/-- Row 2 three-significant-figure sensitivity: at $R = 216.6$ (whose three-significant-figure
representation is $2.17 \times 10^2$), $67.44 < N_{\min}(216.6) < 67.45$ (rounding to Table 1's
$67$) and $0.2138 < \mathrm{RelEff}(216.6) < 0.2139$ (rounding to $0.214$). -/
theorem table1_exp_sub_rounded_sensitivity :
    6744 / 100 < optimalSections (2166 / 10) ∧
      optimalSections (2166 / 10) < 6745 / 100 ∧
      0.2138 < relEff (2166 / 10) ∧
      relEff (2166 / 10) < 0.2139 := by
  have hopt := optimalSections_bracket (R := 2166 / 10) (B := 135 / 2)
    (xLo := 6744 / 100) (xHi := 6745 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) log_67_5_bounds.1 log_67_5_bounds.2 (by norm_num) (by norm_num)
  have hre := relEff_bracket_of_optimalSections (by norm_num) hopt.1 hopt.2
  exact ⟨hopt.1, hopt.2, by linarith [hre.1], by linarith [hre.2]⟩

/-- Row 3 Table 1 verification ($f_3(x) = x^2 - 8$, $R = 551$):
$139.81 < N_{\min}(551) < 139.85$ (rounding to $140$) and
$0.1752 < \mathrm{RelEff}(551) < 0.1753$ (rounding to $0.175$). -/
theorem table1_sq_sub_eight_efficiency :
    13981 / 100 < optimalSections 551 ∧
      optimalSections 551 < 13985 / 100 ∧
      0.1752 < relEff 551 ∧
      relEff 551 < 0.1753 := by
  have hlogLo : 4 * (0.6931471803 : ℝ) + 2 * 1.0986122885 < Real.log 144 := by
    have hfac : (144 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * 3 ^ (2 : ℕ) := by norm_num
    rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hlogHi : Real.log 144 < 4 * (0.6931471808 : ℝ) + 2 * 1.0986122888 := by
    have hfac : (144 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * 3 ^ (2 : ℕ) := by norm_num
    rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hopt := optimalSections_bracket (R := 551) (B := 144)
    (xLo := 13981 / 100) (xHi := 13985 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hlogLo hlogHi (by norm_num) (by norm_num)
  have hre := relEff_bracket_of_optimalSections (by norm_num) hopt.1 hopt.2
  exact ⟨hopt.1, hopt.2, by linarith [hre.1], by linarith [hre.2]⟩

/-- Row 4 Table 1 verification ($f_4(x) = \frac{1}{10 - x} - \frac{1}{4}$, $R = 360$):
$99.88 < N_{\min}(360) < 99.89$ (rounding to $100$) and
$0.1912 < \mathrm{RelEff}(360) < 0.1913$ (rounding to $0.191$). -/
theorem table1_recip_efficiency :
    9988 / 100 < optimalSections 360 ∧
      optimalSections 360 < 9989 / 100 ∧
      0.1912 < relEff 360 ∧
      relEff 360 < 0.1913 := by
  have hlogLo : 2 * (0.6931471803 : ℝ) + 2 * 1.6094379123 < Real.log 100 := by
    have hfac : (100 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 5 ^ (2 : ℕ) := by norm_num
    rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlogHi : Real.log 100 < 2 * (0.6931471808 : ℝ) + 2 * 1.6094379126 := by
    have hfac : (100 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 5 ^ (2 : ℕ) := by norm_num
    rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hopt := optimalSections_bracket (R := 360) (B := 100)
    (xLo := 9988 / 100) (xHi := 9989 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hlogLo hlogHi (by norm_num) (by norm_num)
  have hre := relEff_bracket_of_optimalSections (by norm_num) hopt.1 hopt.2
  exact ⟨hopt.1, hopt.2, by linarith [hre.1], by linarith [hre.2]⟩

/-- Row 5 Table 1 verification ($f_5(x) = e^{-x} \sin x$, $R = 118$):
$42.80 < N_{\min}(118) < 42.81$ (rounding to $43$) and
$0.2472 < \mathrm{RelEff}(118) < 0.2473$ (rounding to $0.247$). -/
theorem table1_exp_neg_sin_efficiency :
    4280 / 100 < optimalSections 118 ∧
      optimalSections 118 < 4281 / 100 ∧
      0.2472 < relEff 118 ∧
      relEff 118 < 0.2473 := by
  have hfac : (216 / 5 : ℝ) = ((2 : ℝ) ^ (3 : ℕ) * 3 ^ (3 : ℕ)) / 5 := by norm_num
  have hlog : Real.log (216 / 5) = 3 * Real.log 2 + 3 * Real.log 3 - Real.log 5 := by
    rw [hfac, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlogLo :
      3 * (0.6931471803 : ℝ) + 3 * 1.0986122885 - 1.6094379126 < Real.log (216 / 5) := by
    rw [hlog]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  have hlogHi :
      Real.log (216 / 5) < 3 * (0.6931471808 : ℝ) + 3 * 1.0986122888 - 1.6094379123 := by
    rw [hlog]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
  have hopt := optimalSections_bracket (R := 118) (B := 216 / 5)
    (xLo := 4280 / 100) (xHi := 4281 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hlogLo hlogHi (by norm_num) (by norm_num)
  have hre := relEff_bracket_of_optimalSections (by norm_num) hopt.1 hopt.2
  exact ⟨hopt.1, hopt.2, by linarith [hre.1], by linarith [hre.2]⟩

private lemma log_50_bounds :
    (0.6931471803 : ℝ) + 2 * 1.6094379123 < Real.log 50 ∧
      Real.log 50 < (0.6931471808 : ℝ) + 2 * 1.6094379126 := by
  have hfac : (50 : ℝ) = 2 * (5 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hfac, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  constructor
  · linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  · linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

/-- Row 6 Table 1 verification ($f_6(x) = \ln(x^2) - 7$, $R = 144$):
$49.58 < N_{\min}(144) < 49.60$ and $0.2353 < \mathrm{RelEff}(144) < 0.2355$. -/
theorem table1_log_sq_sub_seven_efficiency :
    4958 / 100 < optimalSections 144 ∧
      optimalSections 144 < 4960 / 100 ∧
      0.2353 < relEff 144 ∧
      relEff 144 < 0.2355 := by
  have hopt := optimalSections_bracket (R := 144) (B := 50)
    (xLo := 4958 / 100) (xHi := 4960 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) log_50_bounds.1 log_50_bounds.2 (by norm_num) (by norm_num)
  have hre := relEff_bracket_of_optimalSections (by norm_num) hopt.1 hopt.2
  exact ⟨hopt.1, hopt.2, by linarith [hre.1], by linarith [hre.2]⟩

/-- Row 6 three-significant-figure sensitivity: at $R = 143.6$ (whose three-significant-figure
representation is $1.44 \times 10^2$), $49.48 < N_{\min}(143.6) < 49.49$ (rounding to Table 1's
$49$) and $0.23555 < \mathrm{RelEff}(143.6) < 0.23561$ (rounding to Table 1's $0.236$). -/
theorem table1_log_sq_sub_seven_rounded_sensitivity :
    4948 / 100 < optimalSections (1436 / 10) ∧
      optimalSections (1436 / 10) < 4949 / 100 ∧
      0.23555 < relEff (1436 / 10) ∧
      relEff (1436 / 10) < 0.23561 := by
  have hopt := optimalSections_bracket (R := 1436 / 10) (B := 50)
    (xLo := 4948 / 100) (xHi := 4949 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) log_50_bounds.1 log_50_bounds.2 (by norm_num) (by norm_num)
  have hre := relEff_bracket_of_optimalSections (by norm_num) hopt.1 hopt.2
  exact ⟨hopt.1, hopt.2, by linarith [hre.1], by linarith [hre.2]⟩

/-- Synthesis of the Sections 4 and 5 findings across all six Table 1 ratios
`R ∈ {273, 217, 551, 360, 118, 144}`:
1. All ratios lie in `(100, 600)` (same order of magnitude);
2. Every optimal section count strictly exceeds `42` (`≫ 2`) and varies by a factor `> 3`;
3. Relative efficiency remains uniformly within `(0.17, 0.25)` (~`75%–82.5%` time reduction
   compared to bisection);
4. Given any loop step cost `m > 0`, fixed overhead `c = R * m`, and tolerance `0 < μ < b - a`,
   the discrete integer minimizer `N_star` over `2 ≤ N` satisfies `42 ≤ N_star` and strictly beats
   bisection (`N = 2`). -/
theorem table1_summary_benchmarks :
    (∀ R ∈ ({273, 217, 551, 360, 118, 144} : Finset ℝ),
      100 < R ∧ R < 600 ∧
        42 < optimalSections R ∧
        0.17 < relEff R ∧ relEff R < 0.25 ∧
        ∀ {m a b μ : ℝ}, 0 < m → 0 < μ → μ < b - a →
          ∃ N_star : ℕ, 42 ≤ N_star ∧
            IsMinOn (fun N : ℕ ↦ physicalTime m (R * m) a b μ (N : ℝ))
              {N : ℕ | 2 ≤ N} N_star ∧
            physicalTime m (R * m) a b μ (N_star : ℝ) <
              physicalTime m (R * m) a b μ 2) ∧
      3 * optimalSections 118 <
        optimalSections 551 := by
  have h1 := table1_sin_cos_efficiency
  have h2 := table1_exp_sub_efficiency
  have h3 := table1_sq_sub_eight_efficiency
  have h4 := table1_recip_efficiency
  have h5 := table1_exp_neg_sin_efficiency
  have h6 := table1_log_sq_sub_seven_efficiency
  refine ⟨fun R hR ↦ ?_, by linarith [h5.2.1, h3.1]⟩
  have hbounds : 100 < R ∧ R < 600 ∧
      42 < optimalSections R ∧
      0.17 < relEff R ∧ relEff R < 0.25 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, by linarith [h1.1], by linarith [h1.2.2.1],
        by linarith [h1.2.2.2]⟩
    · exact ⟨by norm_num, by norm_num, by linarith [h2.1], by linarith [h2.2.2.1],
        by linarith [h2.2.2.2]⟩
    · exact ⟨by norm_num, by norm_num, by linarith [h3.1], by linarith [h3.2.2.1],
        by linarith [h3.2.2.2]⟩
    · exact ⟨by norm_num, by norm_num, by linarith [h4.1], by linarith [h4.2.2.1],
        by linarith [h4.2.2.2]⟩
    · exact ⟨by norm_num, by norm_num, by linarith [h5.1], by linarith [h5.2.2.1],
        by linarith [h5.2.2.2]⟩
    · exact ⟨by norm_num, by norm_num, by linarith [h6.1], by linarith [h6.2.2.1],
        by linarith [h6.2.2.2]⟩
  refine ⟨hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2.1, hbounds.2.2.2.2,
    fun {m a b μ} hm hμ hba ↦ ?_⟩
  have hRpos : 0 < R := by linarith [hbounds.1]
  have hc : 0 < R * m := mul_pos hRpos hm
  have hk : (42 : ℝ) < optimalSections (R * m / m) := by
    simpa [mul_div_cancel_right₀ R hm.ne'] using hbounds.2.2.1
  exact exists_isMinOn_nat_physicalTime_ge_of_floor hm hc hμ hba hk

end Papers.arxiv_2303_03314
