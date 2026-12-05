module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892,
   https://arxiv.org/abs/2303.04892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Wilkinson
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Conjectures
public import Mathlib.Topology.MetricSpace.Bounded

import Papers.arxiv_2303_04892.Constrained
import Papers.arxiv_2303_04892.RestrictDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entry-Restricted Complete Pivoting Universality

Formalization of Theorem `\label{thm:restrict}` (Section `\label{sec:constrain}`) and Theorem
`\label{thm:inform_restrict}` (Section `\label{sec:intro}`) of Edelman and Urschel,
*Some New Results on the Maximum Growth Factor in Gaussian Elimination* (`arXiv:2303.04892`), in
Lean with standard axioms:

1. **`restrict_growth`**: for any bounded nontrivial subset `S : Set ℝ`
   and `m > 4 * n * (3 * n + 1)`,
   `(Metric.diam S / (2 * sSup (abs '' S))) * g[CP_n(ℝ)] ≤ g[CP_m(S)]`.
2. **`inform_restrict`**: for any bounded nontrivial subset
   `S : Set ℝ` and every `n : ℕ`,
   `(Metric.diam S / (2 * sSup (abs '' S))) * g[CP_n(ℝ)] ≤ g[CP_{14 n ^ 2}(S)]` (using the
   repaired denominator `2 * sSup (abs '' S)` in place of `2 * max(S)`).

## Main declarations

* `Papers.arxiv_2303_04892.restrict_growth`
* `Papers.arxiv_2303_04892.inform_restrict`

## Source correspondence

Corresponds to `main.tex`:
* `\label{thm:restrict}` (Section `\label{sec:constrain}`):
  `Papers.arxiv_2303_04892.restrict_growth`.
* `\label{thm:inform_restrict}` (Section `\label{sec:intro}`):
  `Papers.arxiv_2303_04892.inform_restrict`.

## Formalization Notes

* `\label{thm:inform_restrict}` (`main.tex:538-540`) writes `2 * max(S)` instead of
  `2 * max_{s ∈ S} |s|` (`2 * sSup (abs '' S)`); see
  `erratum_thm_inform_restrict_max_without_abs` in `Papers/arxiv_2303_04892/Errata.lean` and
  `Papers/arxiv_2303_04892/README.md` (`## Formalization Notes`). Here `inform_restrict` uses
  `2 * sSup (abs '' S)`.
-/

@[expose] public section

namespace Papers.arxiv_2303_04892

section RestrictProof

/-! ### Section 1: Covering Factor Lower Bound `> 1 / 2` -/

private lemma one_sub_sum_le_prod {m : ℕ} {a : ℕ → ℝ} (ha0 : ∀ j < m, 0 ≤ a j)
    (ha1 : ∀ j < m, a j ≤ 1) :
    1 - ∑ j ∈ Finset.range m, a j ≤ ∏ j ∈ Finset.range m, (1 - a j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hih := ih (fun j hj ↦ ha0 j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ ha1 j (Nat.lt_succ_of_lt hj))
      have hm0 := ha0 m (Nat.lt_succ_self m)
      have hm1 := ha1 m (Nat.lt_succ_self m)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, a j :=
        Finset.sum_nonneg fun j hj ↦ ha0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, (1 - a j) :=
        Finset.prod_nonneg fun j hj ↦
          sub_nonneg.mpr (ha1 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      nlinarith

private lemma log_two_bounds : (9 / 13 : ℝ) < Real.log 2 ∧ Real.log 2 < 7 / 10 := by
  constructor
  · have hexp_lt : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 1 ^ 9 < (2 : ℝ) ^ 13 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by decide)) (by norm_num)
    rw [← Real.exp_nat_mul, mul_one] at hpow
    have hlog := Real.log_lt_log (Real.exp_pos 9) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  · have hexp_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2 : ℝ) ^ 10 < Real.exp 1 ^ 7 :=
      lt_of_le_of_lt (by norm_num) (pow_lt_pow_left₀ hexp_gt (by norm_num) (by decide))
    rw [← Real.exp_nat_mul, mul_one] at hpow
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith

private lemma log_le_sqrt_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : Real.log n ≤ Real.sqrt n := by
  induction n, hn using Nat.le_induction with
  | base =>
      have hcast : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
      rw [hcast]
      have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      have hlog16 : Real.log 16 < 14 / 5 := by
        rw [h16, Real.log_pow]; norm_num; linarith [log_two_bounds.2]
      have hsqrt16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
  | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog_step : Real.log (k + 1 : ℕ) - Real.log k ≤ 1 / (k : ℝ) := by
        have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne', hdiv]
        exact le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      have hsqrt_step : 1 / (k : ℝ) ≤ Real.sqrt (k + 1 : ℕ) - Real.sqrt k := by
        have hpos_sum : 0 < Real.sqrt (k + 1 : ℕ) + Real.sqrt k := by positivity
        have hdiff_mul : (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) *
            (Real.sqrt (k + 1 : ℕ) + Real.sqrt k) = 1 := by
          have hsq1 : Real.sqrt (k + 1 : ℕ) ^ 2 = (k + 1 : ℕ) := Real.sq_sqrt hk1_pos.le
          have hsq2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk_pos.le
          push_cast at hsq1 ⊢
          nlinarith
        have h2sqrt : Real.sqrt (k + 1 : ℕ) + Real.sqrt k ≤ (k : ℝ) := by
          have hk_ge : (16 : ℝ) ≤ k := by exact_mod_cast hk
          have hle1 : Real.sqrt (k + 1 : ℕ) ≤ (k : ℝ) / 2 := by
            rw [Real.sqrt_le_left (by positivity)]
            push_cast
            nlinarith
          have hle2 : Real.sqrt k ≤ (k : ℝ) / 2 := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith
          linarith
        have hinv : 1 / (k : ℝ) ≤ 1 / (Real.sqrt (k + 1 : ℕ) + Real.sqrt k) :=
          one_div_le_one_div_of_le hpos_sum h2sqrt
        have hrew : Real.sqrt (k + 1 : ℕ) - Real.sqrt k =
            1 / (Real.sqrt (k + 1 : ℕ) + Real.sqrt k) := by
          field_simp [hpos_sum.ne']
          linarith [hdiff_mul]
        linarith
      linarith

private lemma covering_factor_gt_half {n : ℕ} (hn : 1 < n) :
    let ε : ℝ := (2 : ℝ) ^ (-(3 * (n : ℤ)))
    (1 / 2 : ℝ) < 1 - ε * (n : ℝ) * (4 : ℝ) ^ (n - 1) *
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) /
      TauCeti.qPochhammer (2 * ε) 4 n := by
  intro ε
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have hε0 : 0 < ε := zpow_pos (by norm_num) _
  have hε1 : ε < (2 : ℝ) ^ (-(2 * (n : ℤ) - 1)) :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨hq_pos, _⟩ := NumericalAnalysis.qPochhammer_two_mul_eps_four_bounds hn0 hε0 hε1
  by_cases hn2 : n = 2
  · subst hn2
    have hq2 : TauCeti.qPochhammer (2 * ((2 : ℝ) ^ (-(3 * ((2 : ℕ) : ℤ))))) 4 2 = 217 / 256 := by
      rw [TauCeti.qPochhammer_def, Finset.prod_range_succ, Finset.prod_range_one]
      norm_num [zpow_neg]
    rw [Matrix.growthFactorSup_completePivotedSet_two]
    dsimp only [ε]
    rw [hq2]
    norm_num [zpow_neg]
  · have hn3 : 3 ≤ n := by omega
    have hq_lb : (7 / 8 : ℝ) ≤ TauCeti.qPochhammer (2 * ε) 4 n := by
      rw [TauCeti.qPochhammer_def]
      have ha0 : ∀ j < n, 0 ≤ 2 * ε * (4 : ℝ) ^ j := fun j _ ↦ by positivity
      have ha1 : ∀ j < n, 2 * ε * (4 : ℝ) ^ j ≤ 1 := fun j hj ↦ by
        have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * (j : ℤ)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← zpow_natCast]
          congr 1
        rw [mul_assoc, h4]
        dsimp only [ε]
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hprod := one_sub_sum_le_prod ha0 ha1
      have hsum : ∑ j ∈ Finset.range n, 2 * ε * (4 : ℝ) ^ j ≤ 1 / 8 := by
        have hgeom : ∑ j ∈ Finset.range n, 2 * ε * (4 : ℝ) ^ j =
            2 * ε * (((4 : ℝ) ^ n - 1) / 3) := by
          rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]
          ring
        rw [hgeom]
        have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * (n : ℤ)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← zpow_natCast]
          congr 1
        have hε_4n : ε * (4 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ)) := by
          dsimp only [ε]
          rw [h4n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        have h2n : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 / 8 := by
          calc (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(3 : ℤ)) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 1 / 8 := by norm_num [zpow_neg]
        nlinarith [hε_4n, h2n, hε0]
      linarith
    have hε_pow : ε * (4 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (-((n : ℤ) + 2)) := by
      have h4 : (4 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (2 * ((n : ℤ) - 1)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← zpow_natCast]
        congr 1; omega
      dsimp only [ε]
      rw [h4, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    suffices hnum : ε * (n : ℝ) * (4 : ℝ) ^ (n - 1) *
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) < 7 / 16 by
      have hdiv : ε * (n : ℝ) * (4 : ℝ) ^ (n - 1) *
          Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) /
          TauCeti.qPochhammer (2 * ε) 4 n < (7 / 16 : ℝ) / (7 / 8 : ℝ) := by
        calc _ < (7 / 16 : ℝ) / TauCeti.qPochhammer (2 * ε) 4 n :=
              div_lt_div_of_pos_right hnum hq_pos
          _ ≤ (7 / 16 : ℝ) / (7 / 8 : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq_lb
      linarith
    have hrew : ε * (n : ℝ) * (4 : ℝ) ^ (n - 1) *
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) =
        (n : ℝ) * Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) /
          (4 * (2 : ℝ) ^ n) := by
      rw [mul_comm ε (n : ℝ), mul_assoc (n : ℝ) ε _, hε_pow]
      have hz : (2 : ℝ) ^ (-((n : ℤ) + 2)) = (4 * (2 : ℝ) ^ n)⁻¹ := by
        rw [zpow_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
        norm_num
        ring
      rw [hz, div_eq_mul_inv]
      ring
    rw [hrew, div_lt_iff₀ (by positivity)]
    have htarget : (7 / 16 : ℝ) * (4 * (2 : ℝ) ^ n) = (7 / 4 : ℝ) * (2 : ℝ) ^ n := by ring
    rw [htarget]
    by_cases hn_eq3 : n = 3
    · subst hn_eq3
      have hlt3 := Matrix.growthFactorSup_completePivotedSet_three_lt_three
      norm_num at hlt3 ⊢
      linarith
    · have hn4 : 4 ≤ n := by omega
      have hwilk := Matrix.growthFactorSup_completePivotedSet_le_wilkinson (K := ℝ) hn0
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      by_cases hn_eq4 : n = 4
      · subst hn_eq4
        have hlog4 : Real.log (4 : ℕ) < 7 / 5 := by
          rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
          norm_num; linarith [log_two_bounds.2]
        have hrpow4 : ((4 : ℕ) : ℝ) ^ (Real.log (4 : ℕ) / 4) ≤ (4 : ℝ) ^ (7 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
          rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hpow_lt : (4 : ℝ) ^ (7 / 20 : ℝ) < 7 / 4 := by
          refine lt_of_pow_lt_pow_left₀ 20 (by norm_num) ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hprod4 : ((4 : ℕ) : ℝ) * (2 * Real.sqrt (4 : ℕ) *
            ((4 : ℕ) : ℝ) ^ (Real.log (4 : ℕ) / 4)) < 28 := by
          rw [hsqrt4]
          calc (4 : ℝ) * (2 * 2 * ((4 : ℕ) : ℝ) ^ (Real.log (4 : ℕ) / 4))
              ≤ 16 * (4 : ℝ) ^ (7 / 20 : ℝ) := by linarith
            _ < 16 * (7 / 4) := by linarith
            _ = 28 := by norm_num
        norm_num at hwilk hprod4 ⊢
        linarith
      · by_cases hn7 : n ≤ 7
        · have hexp2 : (7 : ℝ) < Real.exp 2 := by
            have hexp1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            have hsq : (2.71 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
              pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
            rw [← Real.exp_nat_mul, mul_one] at hsq
            linarith
          have hlog7 : Real.log 7 ≤ 2 :=
            le_of_lt ((Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 7)).mpr hexp2)
          have hlog_le : Real.log n ≤ 2 :=
            le_trans (Real.log_le_log hnpos (by exact_mod_cast hn7)) hlog7
          have hrpow_le : (n : ℝ) ^ (Real.log n / 4) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          have hprod_le : (n : ℝ) * (2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4)) ≤
              2 * (n : ℝ) ^ 2 := by
            have hsqrt : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n
            have hmul : (n : ℝ) * (2 * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) =
                2 * (n : ℝ) ^ 2 := by
              rw [mul_assoc 2, ← Real.rpow_add hnpos]
              norm_num
              ring
            calc (n : ℝ) * (2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4))
                ≤ (n : ℝ) * (2 * Real.sqrt n * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
              _ = 2 * (n : ℝ) ^ 2 := by rw [hsqrt]; exact hmul
          have h2n2 : 2 * (n : ℝ) ^ 2 < (7 / 4 : ℝ) * (2 : ℝ) ^ n := by
            interval_cases n <;> first | contradiction | norm_num
          exact lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hwilk hnpos.le) hprod_le) h2n2
        · by_cases hn15 : n ≤ 15
          · have hexp_hi : (15 : ℝ) < Real.exp (14 / 5 : ℝ) := by
              have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
              have hpow7 : (4 : ℝ) ^ 5 < Real.exp 1 ^ 7 :=
                lt_of_le_of_lt (by norm_num) (pow_lt_pow_left₀ hexp1 (by norm_num) (by decide))
              rw [← Real.exp_nat_mul, mul_one] at hpow7
              have hpow14 : (16 : ℝ) ^ 5 < Real.exp (14 / 5 : ℝ) ^ 5 := by
                calc (16 : ℝ) ^ 5 = ((4 : ℝ) ^ 5) ^ 2 := by norm_num
                  _ < (Real.exp 7) ^ 2 := pow_lt_pow_left₀ hpow7 (by positivity) (by decide)
                  _ = Real.exp ((2 : ℕ) * (7 : ℝ)) := (Real.exp_nat_mul 7 2).symm
                  _ = Real.exp ((5 : ℕ) * (14 / 5 : ℝ)) := by norm_num
                  _ = Real.exp (14 / 5 : ℝ) ^ 5 := Real.exp_nat_mul (14 / 5) 5
              have hlt16 : (16 : ℝ) < Real.exp (14 / 5 : ℝ) :=
                lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hpow14
              linarith
            have hlog15 : Real.log 15 ≤ 14 / 5 :=
              le_of_lt ((Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 15)).mpr hexp_hi)
            have hlog_le : Real.log n ≤ 14 / 5 :=
              le_trans (Real.log_le_log hnpos (by exact_mod_cast hn15)) hlog15
            have hrpow_le : (n : ℝ) ^ (Real.log n / 4) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
            have hprod_le : (n : ℝ) * (2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4)) ≤
                2 * (n : ℝ) ^ 2 * Real.sqrt n := by
              calc (n : ℝ) * (2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4))
                  ≤ (n : ℝ) * (2 * Real.sqrt n * (n : ℝ) ^ (1 : ℝ)) := by gcongr
                _ = 2 * (n : ℝ) ^ 2 * Real.sqrt n := by rw [Real.rpow_one]; ring
            have hsqrt_le : Real.sqrt n ≤ 4 := by
              rw [Real.sqrt_le_left (by norm_num)]
              have : (n : ℝ) ≤ 16 := by exact_mod_cast (by omega : n ≤ 16)
              linarith
            have h8n2 : 2 * (n : ℝ) ^ 2 * Real.sqrt n ≤ 8 * (n : ℝ) ^ 2 := by
              calc 2 * (n : ℝ) ^ 2 * Real.sqrt n ≤ 2 * (n : ℝ) ^ 2 * 4 := by gcongr
                _ = 8 * (n : ℝ) ^ 2 := by ring
            by_cases hn_eq8 : n = 8
            · subst hn_eq8
              have hsqrt8 : Real.sqrt (8 : ℕ) ≤ 3 := by
                rw [Real.sqrt_le_left (by norm_num)]; norm_num
              have hprod8 : ((8 : ℕ) : ℝ) * (2 * Real.sqrt (8 : ℕ) *
                  ((8 : ℕ) : ℝ) ^ (Real.log (8 : ℕ) / 4)) ≤ 384 := by
                calc ((8 : ℕ) : ℝ) * (2 * Real.sqrt (8 : ℕ) *
                      ((8 : ℕ) : ℝ) ^ (Real.log (8 : ℕ) / 4))
                    ≤ 2 * ((8 : ℕ) : ℝ) ^ 2 * Real.sqrt (8 : ℕ) := hprod_le
                  _ ≤ 2 * ((8 : ℕ) : ℝ) ^ 2 * 3 := by gcongr
                  _ = 384 := by norm_num
              norm_num at hwilk hprod8 ⊢
              linarith
            · have h8n2_lt : 8 * (n : ℝ) ^ 2 < (7 / 4 : ℝ) * (2 : ℝ) ^ n := by
                interval_cases n <;> first | contradiction | norm_num
              exact lt_of_le_of_lt
                (le_trans (mul_le_mul_of_nonneg_left hwilk hnpos.le) (le_trans hprod_le h8n2))
                h8n2_lt
          · have hn16 : 16 ≤ n := by omega
            have hlog_sq := log_le_sqrt_of_ge_sixteen hn16
            have h_rpow : (n : ℝ) * (2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4)) =
                2 * Real.exp ((3 / 2) * Real.log n + (Real.log n) ^ 2 / 4) := by
              rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnpos, Real.rpow_def_of_pos hnpos]
              have hmul : (n : ℝ) * (2 * Real.exp (Real.log n * (1 / 2)) *
                  Real.exp (Real.log n * (Real.log n / 4))) =
                  2 * (Real.exp (Real.log n) * Real.exp (Real.log n * (1 / 2)) *
                    Real.exp (Real.log n * (Real.log n / 4))) := by
                rw [Real.exp_log hnpos]; ring
              rw [hmul, ← Real.exp_add, ← Real.exp_add]
              congr 2; ring
            have hexp_arg : (3 / 2) * Real.log n + (Real.log n) ^ 2 / 4 ≤
                (3 / 2) * Real.sqrt n + (n : ℝ) / 4 := by
              have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
              have hsq : (Real.log n) ^ 2 ≤ n := by
                calc (Real.log n) ^ 2 ≤ (Real.sqrt n) ^ 2 :=
                      pow_le_pow_left₀ hlog_nn hlog_sq 2
                  _ = n := Real.sq_sqrt hnpos.le
              linarith
            have hlin_lt : (3 / 2) * Real.sqrt n + (n : ℝ) / 4 <
                Real.log (7 / 8) + (n : ℝ) * (9 / 13) := by
              have hn_ge16 : (16 : ℝ) ≤ n := by exact_mod_cast hn16
              have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 4 := by
                rw [Real.sqrt_le_left (by positivity)]
                nlinarith
              have hlog78 : -(1 / 6 : ℝ) < Real.log (7 / 8) := by
                have h1 : Real.log (7 / 8) = -Real.log (8 / 7) := by
                  rw [← Real.log_inv]; norm_num
                have h2 : Real.log (8 / 7) ≤ 1 / 7 := by
                  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
                  linarith
                linarith
              nlinarith
            have h2n_eq : (7 / 4 : ℝ) * (2 : ℝ) ^ n =
                2 * Real.exp (Real.log (7 / 8) + n * Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_nat_mul,
                Real.exp_log (by norm_num)]
              ring
            have hlog2_mul : (n : ℝ) * (9 / 13) < (n : ℝ) * Real.log 2 :=
              mul_lt_mul_of_pos_left log_two_bounds.1 hnpos
            rw [h2n_eq]
            refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwilk hnpos.le) ?_
            rw [h_rpow]
            exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)

/-! ### Section 2: Entry-Restricted Universality Theorems -/

private lemma restrict_base_one {S : Set ℝ} (hS_bdd : Bornology.IsBounded S)
    (hS_nt : S.Nontrivial) {m : ℕ} (hm : 1 ≤ m) :
    Metric.diam S / (2 * sSup (abs '' S)) *
      Matrix.growthFactorSup (Matrix.completePivotedSet 1 (Set.univ : Set ℝ)) ≤
        Matrix.growthFactorSup (Matrix.completePivotedSet m S) := by
  obtain ⟨C, hC⟩ := hS_bdd.subset_closedBall (0 : ℝ)
  have hAbsBdd : BddAbove (abs '' S) :=
    ⟨C, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ by simpa [Real.dist_eq] using hC hx⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hS_nt
  let M : ℝ := sSup (abs '' S)
  have hM_pos : 0 < M := by
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun h ↦ hxy (hx0.trans h.symm)
      exact lt_of_lt_of_le (abs_pos.mpr hy0) (le_csSup hAbsBdd ⟨y, hy, rfl⟩)
    · exact lt_of_lt_of_le (abs_pos.mpr hx0) (le_csSup hAbsBdd ⟨x, hx, rfl⟩)
  have hdiam_le : Metric.diam S ≤ 2 * M := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_
    have hu_le : |u| ≤ M := le_csSup hAbsBdd ⟨u, hu, rfl⟩
    have hv_le : |v| ≤ M := le_csSup hAbsBdd ⟨v, hv, rfl⟩
    rw [Real.dist_eq]
    linarith [abs_sub u v]
  have hratio_le : Metric.diam S / (2 * M) ≤ 1 :=
    (div_le_one (by positivity)).mpr hdiam_le
  obtain ⟨s₁, hs₁, s₂, hs₂, hs_ne, hs_abs⟩ : ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ ‖s₁‖ ≤ ‖s₂‖ := by
    by_cases hle : ‖x‖ ≤ ‖y‖
    · exact ⟨x, hx, y, hy, hxy, hle⟩
    · exact ⟨y, hy, x, hx, hxy.symm, le_of_not_ge hle⟩
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have hId_01 : ∀ i j : Fin q, IsZeroOne ((1 : Matrix (Fin q) (Fin q) ℝ) i j) := by
    intro i j
    by_cases hij : i = j
    · exact Or.inr (by subst hij; exact Matrix.one_apply_eq i)
    · exact Or.inl (Matrix.one_apply_ne hij)
  have hId_pcp : PartialCP q (1 : Matrix (Fin q) (Fin q) ℝ) := by
    refine ⟨le_rfl, fun k _ ↦ ⟨by simp, fun i j _ _ ↦ ?_⟩⟩
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  obtain ⟨hB_vals, _, hB_pcp, _⟩ := liftTwoValues (Nat.add_zero q) hs_ne hs_abs hId_01 hId_pcp
  let B := Matrix.geLift s₂ (fun _ ↦ s₂) (fun _ ↦ s₂) ((s₁ - s₂) • (1 : Matrix (Fin q) (Fin q) ℝ))
  have hB_S : ∀ i j, B i j ∈ S := fun i j ↦ by
    change Matrix.geLift s₂ (fun _ ↦ s₂) (fun _ ↦ s₂)
      ((s₁ - s₂) • (1 : Matrix (Fin q) (Fin q) ℝ)) i j ∈ S
    rcases hB_vals i j with h1 | h2
    · rw [h1]; exact hs₁
    · rw [h2]; exact hs₂
  have hB_cp : B ∈ Matrix.completePivotedSet (q + 1) S :=
    completePivotedSet_of_partialCP (n := 0) (Nat.add_zero (q + 1)) hB_pcp hB_S
      ⟨by simp, fun i _ ↦ Fin.elim0 i, fun k ↦ Fin.elim0 k⟩
  have hB_ne : B ≠ 0 := by
    intro h0
    have hdet := hB_cp.1
    rw [h0, Matrix.det_zero] at hdet
    exact hdet rfl
  have hbdd : BddAbove (Matrix.growthFactor '' Matrix.completePivotedSet (q + 1) S) :=
    ⟨(2 : ℝ) ^ q, fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸
      Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
        (Matrix.completePivotedSet_subset_partialPivotedSet (q + 1) S hA)⟩
  have h1_le : (1 : ℝ) ≤ Matrix.growthFactorSup (Matrix.completePivotedSet (q + 1) S) :=
    le_trans (Matrix.one_le_growthFactor (Nat.succ_pos q) hB_ne)
      (Matrix.le_growthFactorSup hbdd hB_cp)
  rw [Matrix.growthFactorSup_completePivotedSet_one, mul_one]
  exact le_trans hratio_le h1_le

private lemma restrict_fixed_pair {S : Set ℝ} {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    (hs_ne : s₁ ≠ s₂) (hs_abs : ‖s₁‖ ≤ ‖s₂‖) {n m : ℕ} (hn : 1 < n)
    (hm : 4 * n * (3 * n + 1) < m) :
    ‖s₁ - s₂‖ / (2 * ‖s₂‖) *
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) ≤
        Matrix.growthFactorSup (Matrix.completePivotedSet m S) := by
  have hs₂_ne : s₂ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hs_abs; exact hs_ne ((norm_le_zero_iff.mp hs_abs).trans h0.symm)
  have hs₂_pos : 0 < ‖s₂‖ := norm_pos_iff.mpr hs₂_ne
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  let ε : ℝ := (2 : ℝ) ^ (-(3 * (n : ℤ)))
  have hε0 : 0 < ε := zpow_pos (by norm_num) _
  have hε1 : ε < (2 : ℝ) ^ (-(2 * (n : ℤ) - 1)) :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  let ℓ : ℕ := 3 * n * n + n
  let X : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {A | ∃ R : Fin (3 * n + 1) → Fin n → Fin n → ℝ,
      (∀ b i j, IsZeroOne (R b i j)) ∧
      A = trailingSubmatrix (3 * n * n) n rfl
        (Matrix.geIter (dyadicBlockMatrix n R) (3 * n * n))}
  have hX : ∀ A ∈ Matrix.completePivotedSet n (Set.univ : Set ℝ), ∃ Ã ∈ X,
      ∀ i j, ‖A i j - (‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖ : ℝ) * Ã i j‖ ≤
        ε * ‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖ := by
    intro A hA
    have hA00_pos : 0 < ‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖ :=
      norm_pos_iff.mpr (Matrix.hasNonzeroPivots_of_mem_completePivotedSet hA ⟨0, hn0⟩)
    have hmax : ∀ i j, ‖A i j‖ ≤ ‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖ := fun i j ↦
      hA.2.2 ⟨0, hn0⟩ i j (Fin.le_def.mpr (Nat.zero_le i.val)) (Fin.le_def.mpr (Nat.zero_le j.val))
    have hdigits : ∀ i j : Fin n, ∃ r : Fin (3 * n + 1) → ℝ,
        (∀ s, IsZeroOne (r s)) ∧
        |A i j / ‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖ -
          (r 0 - ∑ s : Fin (3 * n), r s.succ * (1 / 2 : ℝ) ^ (s.val + 1))| ≤
            (1 / 2 : ℝ) ^ (3 * n) := by
      intro i j
      have hdiv_le : |A i j / ‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hA00_pos, div_le_one hA00_pos]
        simpa [Real.norm_eq_abs] using hmax i j
      exact exists_signed_dyadic_digits (3 * n)
        (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2
    choose R_raw hR01 hRerr using fun i j ↦ hdigits i j
    let R : Fin (3 * n + 1) → Fin n → Fin n → ℝ := fun b i j ↦ R_raw i j b
    let Ã : Matrix (Fin n) (Fin n) ℝ :=
      trailingSubmatrix (3 * n * n) n rfl (Matrix.geIter (dyadicBlockMatrix n R) (3 * n * n))
    refine ⟨Ã, ⟨R, fun b i j ↦ hR01 i j b, rfl⟩, fun i j ↦ ?_⟩
    have hÃ_ij : Ã i j = R_raw i j 0 - ∑ s : Fin (3 * n),
        R_raw i j s.succ * (1 / 2 : ℝ) ^ (s.val + 1) := by
      have h := congrFun (congrFun (dyadicBlockMatrix_submatrix_end hn0 R) i) j
      simpa [Ã, R] using h
    rw [hÃ_ij, Real.norm_eq_abs]
    have hmul : A i j - ‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖ *
        (R_raw i j 0 - ∑ s : Fin (3 * n),
          R_raw i j s.succ * (1 / 2 : ℝ) ^ (s.val + 1)) =
        ‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖ * (A i j / ‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖ -
          (R_raw i j 0 - ∑ s : Fin (3 * n),
            R_raw i j s.succ * (1 / 2 : ℝ) ^ (s.val + 1))) := by
      field_simp [hA00_pos.ne']
    rw [hmul, abs_mul, abs_of_pos hA00_pos, mul_comm]
    have hpow_eq : (1 / 2 : ℝ) ^ (3 * n) = ε := by
      dsimp only [ε]
      rw [one_div, inv_pow, ← zpow_natCast, zpow_neg, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (hpow_eq ▸ hRerr i j) hA00_pos.le
  have hcov_pos := covering_factor_gt_half hn
  obtain ⟨Ã, ⟨hÃ_cp, R, hR01, rfl⟩, k₀, hk₀_lb⟩ :=
    cp_eps_cover_unit_scale hn hε0 hε1 X hX (by linarith)
  let E := dyadicBlockMatrix n R
  obtain ⟨C, hC01, hCp, hCsub⟩ := exists_elimHalfMatrix ℓ (n := n) rfl E
    (dyadicBlockMatrix_halfZeroOne hR01)
    ⟨Finset.univ, by dsimp only [ℓ]; simp, fun _ _ h ↦ (h (Finset.mem_univ _)).elim⟩
    (dyadicBlockMatrix_partialCP hn0 hR01)
  have h4l : 4 * ℓ < m := by
    have : 4 * ℓ = 4 * n * (3 * n + 1) := by dsimp only [ℓ]; ring
    omega
  let d : ℕ := m - (4 * ℓ + 1)
  obtain ⟨C', hC'01, hC'p, hC'sub⟩ :=
    exists_padZeroOne d (n := n) (by dsimp only [ℓ]; omega) C hC01 hCp
  let p₀ : ℕ := (3 * n * n + 3 * ℓ) + d
  have hp₀_eq : p₀ + n = (ℓ + 3 * ℓ) + d := by dsimp only [p₀, ℓ]; omega
  obtain ⟨hB_vals, hB_norm, hB_pcp, hB_sub⟩ := liftTwoValues hp₀_eq hs_ne hs_abs hC'01 hC'p
  let B := Matrix.geLift s₂ (fun _ ↦ s₂) (fun _ ↦ s₂) ((s₁ - s₂) • C')
  let p : ℕ := p₀ + 1
  have hm_eq : p + n = ((ℓ + 3 * ℓ) + d) + 1 := by omega
  have hsz_eq : ((ℓ + 3 * ℓ) + d) + 1 = m := by dsimp only [ℓ, d]; omega
  have hB_sub' : trailingSubmatrix p n hm_eq (Matrix.geIter B p) =
      (s₁ - s₂) • trailingSubmatrix (3 * n * n) n rfl (Matrix.geIter E (3 * n * n)) := by
    ext i j
    simp only [B, p, Matrix.smul_apply, smul_eq_mul]
    have h1 := congrFun (congrFun hB_sub i) j
    have h2 := congrFun (congrFun hC'sub i) j
    have h3 := congrFun (congrFun hCsub i) j
    simp only [trailingSubmatrix_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hB_cp : B ∈ Matrix.completePivotedSet (((ℓ + 3 * ℓ) + d) + 1) S := by
    refine completePivotedSet_of_partialCP hm_eq hB_pcp (fun i j ↦ ?_) ?_
    · change Matrix.geLift s₂ (fun _ ↦ s₂) (fun _ ↦ s₂) ((s₁ - s₂) • C') i j ∈ S
      rcases hB_vals i j with h1 | h2
      · rw [h1]; exact hs₁
      · rw [h2]; exact hs₂
    · rw [hB_sub']
      exact Matrix.smul_mem_completePivotedSet (sub_ne_zero.mpr hs_ne)
        (fun _ _ ↦ Set.mem_univ _) hÃ_cp
  have hB_gf : ‖s₁ - s₂‖ / ‖s₂‖ *
      ‖Matrix.geIter (trailingSubmatrix (3 * n * n) n rfl (Matrix.geIter E (3 * n * n)))
        k₀.val k₀ k₀‖ ≤ Matrix.growthFactor B := by
    have hentry := Matrix.le_growthFactor_of_entry B (p + k₀.val)
      ⟨p + k₀.val, by omega⟩ ⟨p + k₀.val, by omega⟩
    have hmax_eq : (⨆ r : Fin (((ℓ + 3 * ℓ) + d) + 1),
        ⨆ s : Fin (((ℓ + 3 * ℓ) + d) + 1), ‖B r s‖) = ‖s₂‖ := by
      simpa [Matrix.geMaxNorm_def, B] using hB_norm
    have hiter_eq := congrFun (congrFun (geIter_trailingSubmatrix p n hm_eq B k₀.val) k₀) k₀
    simp only [trailingSubmatrix_apply, hB_sub', Matrix.geIter_smul, Matrix.smul_apply,
      smul_eq_mul] at hiter_eq
    rw [hiter_eq, norm_mul, hmax_eq, mul_div_right_comm] at hentry
    exact hentry
  have hbdd :
      BddAbove (Matrix.growthFactor '' Matrix.completePivotedSet (((ℓ + 3 * ℓ) + d) + 1) S) :=
    ⟨(2 : ℝ) ^ ((ℓ + 3 * ℓ) + d), fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸
      Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
        (Matrix.completePivotedSet_subset_partialPivotedSet (((ℓ + 3 * ℓ) + d) + 1) S hA)⟩
  have hhalf_g : (1 / 2 : ℝ) *
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) ≤
      ‖Matrix.geIter (trailingSubmatrix (3 * n * n) n rfl (Matrix.geIter E (3 * n * n)))
        k₀.val k₀ k₀‖ :=
    le_trans (mul_le_mul_of_nonneg_right hcov_pos.le (Matrix.growthFactorSup_nonneg _)) hk₀_lb
  have hdiv_rew : ‖s₁ - s₂‖ / (2 * ‖s₂‖) *
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) =
      ‖s₁ - s₂‖ / ‖s₂‖ * ((1 / 2 : ℝ) *
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ))) := by ring
  rw [← hsz_eq, hdiv_rew]
  exact le_trans (mul_le_mul_of_nonneg_left hhalf_g (by positivity))
    (le_trans hB_gf (Matrix.le_growthFactorSup hbdd hB_cp))

/-- Constrained-entry universality (`\label{thm:restrict}`, Section `\label{sec:constrain}`): for
any bounded nontrivial subset `S : Set ℝ` and `m > 4 * n * (3 * n + 1)`,
`g[CP_m(S)] ≥ (diam(S) / (2 * sup_{s ∈ S} |s|)) * g[CP_n(ℝ)]`. -/
theorem restrict_growth {S : Set ℝ} (hS_bdd : Bornology.IsBounded S) (hS_nt : S.Nontrivial)
    {n m : ℕ} (hm : 4 * n * (3 * n + 1) < m) :
    Metric.diam S / (2 * sSup (abs '' S)) *
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) ≤
        Matrix.growthFactorSup (Matrix.completePivotedSet m S) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : Matrix.growthFactorSup (Matrix.completePivotedSet 0 (Set.univ : Set ℝ)) = 0 := by
      refine le_antisymm (Matrix.growthFactorSup_le le_rfl fun A _ ↦ ?_)
        (Matrix.growthFactorSup_nonneg _)
      rw [Subsingleton.elim A 0, Matrix.growthFactor_zero]
    rw [h0, mul_zero]
    exact Matrix.growthFactorSup_nonneg _
  · by_cases hn1 : n = 1
    · subst hn1
      exact restrict_base_one hS_bdd hS_nt (by omega)
    · have hn : 1 < n := by omega
      obtain ⟨C, hC⟩ := hS_bdd.subset_closedBall (0 : ℝ)
      have hAbsBdd : BddAbove (abs '' S) :=
        ⟨C, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ by simpa [Real.dist_eq] using hC hx⟩
      obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hS_nt
      let M : ℝ := sSup (abs '' S)
      have hM_pos : 0 < M := by
        by_cases hx : x₀ = 0
        · exact lt_of_lt_of_le (abs_pos.mpr fun h ↦ hxy₀ (hx.trans h.symm))
            (le_csSup hAbsBdd ⟨y₀, hy₀, rfl⟩)
        · exact lt_of_lt_of_le (abs_pos.mpr hx) (le_csSup hAbsBdd ⟨x₀, hx₀, rfl⟩)
      let gCP : ℝ := Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ))
      let G : ℝ := Matrix.growthFactorSup (Matrix.completePivotedSet m S)
      have hgCP_pos : 0 < gCP :=
        lt_of_lt_of_le (by norm_num) (Matrix.two_le_growthFactorSup_completePivotedSet hn)
      have hG_nn : 0 ≤ G := Matrix.growthFactorSup_nonneg _
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hdiam_le : Metric.diam S ≤ G * (2 * M) / gCP := by
        refine Metric.diam_le_of_forall_dist_le
          (div_nonneg (mul_nonneg hG_nn (mul_nonneg zero_le_two hM_pos.le)) hgCP_pos.le)
          fun x hx y hy ↦ ?_
        rw [le_div_iff₀ hgCP_pos, Real.dist_eq]
        by_cases hxy : x = y
        · subst hxy; simp only [sub_self, abs_zero, zero_mul]
          exact mul_nonneg hG_nn (mul_nonneg zero_le_two hM_pos.le)
        · obtain ⟨s₁, hs₁, s₂, hs₂, hs_ne, hs_abs, hdist⟩ :
              ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ ‖s₁‖ ≤ ‖s₂‖ ∧ |x - y| = ‖s₁ - s₂‖ := by
            by_cases hle : ‖x‖ ≤ ‖y‖
            · exact ⟨x, hx, y, hy, hxy, hle, (Real.norm_eq_abs _).symm⟩
            · exact ⟨y, hy, x, hx, Ne.symm hxy, le_of_not_ge hle,
                by rw [abs_sub_comm, Real.norm_eq_abs]⟩
          have hs₂_ne : s₂ ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hs_abs
            exact hs_ne ((norm_le_zero_iff.mp hs_abs).trans h0.symm)
          have hs₂_pos : 0 < ‖s₂‖ := norm_pos_iff.mpr hs₂_ne
          have hs₂_le : ‖s₂‖ ≤ M := by
            simpa [Real.norm_eq_abs] using le_csSup hAbsBdd ⟨s₂, hs₂, rfl⟩
          have hpair := restrict_fixed_pair hs₁ hs₂ hs_ne hs_abs hn hm
          rw [hdist]
          have hdiv_le : ‖s₁ - s₂‖ / (2 * M) * gCP ≤ ‖s₁ - s₂‖ / (2 * ‖s₂‖) * gCP := by
            gcongr
          have hmul_le : ‖s₁ - s₂‖ / (2 * M) * gCP ≤ G := le_trans hdiv_le hpair
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmul_le
          exact hmul_le
      exact (le_div_iff₀ hgCP_pos).mp hdiam_le

/-- Informal entry-restricted universality (`\label{thm:inform_restrict}`,
Section `\label{sec:intro}`): for any bounded nontrivial subset `S : Set ℝ` and every `n : ℕ`,
`g[CP_{14 n ^ 2}(S)] ≥ (diam(S) / (2 * sup_{s ∈ S} |s|)) * g[CP_n(ℝ)]` (repaired with
`2 * sSup (abs '' S)` in place of `2 * max(S)`). -/
theorem inform_restrict {S : Set ℝ} (hS_bdd : Bornology.IsBounded S) (hS_nt : S.Nontrivial)
    (n : ℕ) :
    Metric.diam S / (2 * sSup (abs '' S)) *
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) ≤
        Matrix.growthFactorSup (Matrix.completePivotedSet (14 * n ^ 2) S) := by
  rcases n with _ | _ | _ | n'
  · have h0 : Matrix.growthFactorSup (Matrix.completePivotedSet 0 (Set.univ : Set ℝ)) = 0 := by
      refine le_antisymm (Matrix.growthFactorSup_le le_rfl fun A _ ↦ ?_)
        (Matrix.growthFactorSup_nonneg _)
      rw [Subsingleton.elim A 0, Matrix.growthFactor_zero]
    rw [h0, mul_zero]
    exact Matrix.growthFactorSup_nonneg _
  · exact restrict_base_one hS_bdd hS_nt (by norm_num)
  · obtain ⟨C, hC⟩ := hS_bdd.subset_closedBall (0 : ℝ)
    have hAbsBdd : BddAbove (abs '' S) :=
      ⟨C, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ by simpa [Real.dist_eq] using hC hx⟩
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hS_nt
    let M : ℝ := sSup (abs '' S)
    have hM_pos : 0 < M := by
      by_cases hx : x₀ = 0
      · exact lt_of_lt_of_le (abs_pos.mpr fun h ↦ hxy₀ (hx.trans h.symm))
          (le_csSup hAbsBdd ⟨y₀, hy₀, rfl⟩)
      · exact lt_of_lt_of_le (abs_pos.mpr hx) (le_csSup hAbsBdd ⟨x₀, hx₀, rfl⟩)
    rw [Matrix.growthFactorSup_completePivotedSet_two]
    let G : ℝ := Matrix.growthFactorSup (Matrix.completePivotedSet (14 * 2 ^ 2) S)
    have hG_nn : 0 ≤ G := Matrix.growthFactorSup_nonneg _
    have hrew : Metric.diam S / (2 * M) * 2 = Metric.diam S / M := by ring
    rw [hrew, div_le_iff₀ hM_pos]
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg hG_nn hM_pos.le) fun x hx y hy ↦ ?_
    rw [Real.dist_eq]
    by_cases hxy : x = y
    · subst hxy; simp only [sub_self, abs_zero]; exact mul_nonneg hG_nn hM_pos.le
    · obtain ⟨s₁, hs₁, s₂, hs₂, hs_ne, hs_abs, hdist⟩ :
          ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ ‖s₁‖ ≤ ‖s₂‖ ∧ |x - y| = ‖s₁ - s₂‖ := by
        by_cases hle : ‖x‖ ≤ ‖y‖
        · exact ⟨x, hx, y, hy, hxy, hle, (Real.norm_eq_abs _).symm⟩
        · exact ⟨y, hy, x, hx, Ne.symm hxy, le_of_not_ge hle,
            by rw [abs_sub_comm, Real.norm_eq_abs]⟩
      have hs₂_ne : s₂ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hs_abs
        exact hs_ne ((norm_le_zero_iff.mp hs_abs).trans h0.symm)
      have hs₂_pos : 0 < ‖s₂‖ := norm_pos_iff.mpr hs₂_ne
      have hs₂_le : ‖s₂‖ ≤ M := by
        simpa [Real.norm_eq_abs] using le_csSup hAbsBdd ⟨s₂, hs₂, rfl⟩
      let C₃ : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i j ↦
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 0 else 1
      have hC₃_01 : ∀ i j, IsZeroOne (C₃ i j) := by
        intro i j; simp only [C₃, Matrix.of_apply]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hC₃_step1 : ∀ i j : Fin 3, Matrix.geIter C₃ 1 i j =
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
          else if i = 2 ∧ j = 2 then -1 else 1 := by
        intro i j; fin_cases i <;> fin_cases j <;>
          simp [C₃, Matrix.geIter_succ, Matrix.geStep_apply]
      have hC₃_step2 : ∀ i j : Fin 3, Matrix.geIter C₃ 2 i j =
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
          else if i = 2 ∧ j = 2 then -2 else 1 := by
        intro i j; fin_cases i <;> fin_cases j <;>
          simp [C₃, Matrix.geIter_succ, Matrix.geStep_apply]; norm_num
      have hC₃_det : C₃.det = -2 := by
        simp [C₃, Matrix.det_fin_three]; norm_num
      have hC₃_cp : C₃ ∈ Matrix.completePivotedSet 3 Set.univ := by
        refine ⟨by rw [hC₃_det]; norm_num, fun _ _ ↦ Set.mem_univ _, fun k i j hik hjk ↦ ?_⟩
        fin_cases k
        · fin_cases i <;> fin_cases j <;> simp [C₃]
        · fin_cases i <;> fin_cases j <;> simp [hC₃_step1]
        · fin_cases i <;> fin_cases j <;> simp [hC₃_step2]
      obtain ⟨C₅₅, hC₅₅_01, hC₅₅_pcp, hC₅₅_sub⟩ :=
        exists_padZeroOne 52 (n := 3) rfl C₃ hC₃_01 (partialCP_zero C₃)
      obtain ⟨hB_vals, hB_norm, hB_pcp, hB_sub⟩ :=
        liftTwoValues (n := 3) rfl hs_ne hs_abs hC₅₅_01 hC₅₅_pcp
      let B : Matrix (Fin (53 + 3)) (Fin (53 + 3)) ℝ :=
        Matrix.geLift s₂ (fun _ ↦ s₂) (fun _ ↦ s₂) ((s₁ - s₂) • C₅₅)
      have hB_sub' : trailingSubmatrix 53 3 rfl (Matrix.geIter B 53) = (s₁ - s₂) • C₃ := by
        ext i j
        have h1 := congrFun (congrFun hB_sub i) j
        have h2 := congrFun (congrFun hC₅₅_sub i) j
        simp only [trailingSubmatrix_apply, Matrix.geIter_zero, Matrix.smul_apply,
          smul_eq_mul, zero_add, B] at h1 h2 ⊢
        rw [h1, h2]
      have hB_cp : B ∈ Matrix.completePivotedSet (53 + 3) S := by
        refine completePivotedSet_of_partialCP (n := 3) rfl hB_pcp (fun i j ↦ ?_) ?_
        · change Matrix.geLift s₂ (fun _ ↦ s₂) (fun _ ↦ s₂) ((s₁ - s₂) • C₅₅) i j ∈ S
          rcases hB_vals i j with h1 | h2
          · rw [h1]; exact hs₁
          · rw [h2]; exact hs₂
        · rw [hB_sub']
          exact Matrix.smul_mem_completePivotedSet (sub_ne_zero.mpr hs_ne)
            (fun _ _ ↦ Set.mem_univ _) hC₃_cp
      have hgf_le : ‖s₁ - s₂‖ / ‖s₂‖ * 2 ≤ Matrix.growthFactor B := by
        have hentry := Matrix.le_growthFactor_of_entry B (53 + 2) ⟨55, by decide⟩ ⟨55, by decide⟩
        have hmax_eq : (⨆ r : Fin (53 + 3), ⨆ s : Fin (53 + 3), ‖B r s‖) = ‖s₂‖ := by
          simpa [Matrix.geMaxNorm_def, B] using hB_norm
        have hiter := congrFun (congrFun (geIter_trailingSubmatrix 53 3 rfl B 2) 2) 2
        simp only [trailingSubmatrix_apply, hB_sub', Matrix.geIter_smul, Matrix.smul_apply,
          smul_eq_mul, hC₃_step2] at hiter
        have hval : ‖Matrix.geIter B (53 + 2) ⟨55, by decide⟩ ⟨55, by decide⟩‖ =
            ‖s₁ - s₂‖ * 2 := by
          have heq : Matrix.geIter B (53 + 2) ⟨55, by decide⟩ ⟨55, by decide⟩ =
              (s₁ - s₂) * (-2) := by simpa using hiter
          rw [heq, norm_mul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hval, hmax_eq, mul_div_right_comm] at hentry
        exact hentry
      have hbdd : BddAbove (Matrix.growthFactor '' Matrix.completePivotedSet (53 + 3) S) :=
        ⟨(2 : ℝ) ^ 55, fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸
          Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
            (Matrix.completePivotedSet_subset_partialPivotedSet (53 + 3) S hA)⟩
      have hle_G : ‖s₁ - s₂‖ / ‖s₂‖ * 2 ≤ G :=
        le_trans hgf_le (Matrix.le_growthFactorSup hbdd hB_cp)
      rw [hdist]
      calc ‖s₁ - s₂‖ ≤ ‖s₁ - s₂‖ * 2 := by linarith [norm_nonneg (s₁ - s₂)]
        _ = (‖s₁ - s₂‖ / ‖s₂‖ * 2) * ‖s₂‖ := by field_simp [hs₂_pos.ne']
        _ ≤ G * M := mul_le_mul hle_G hs₂_le hs₂_pos.le hG_nn
  · refine restrict_growth hS_bdd hS_nt ?_
    have hn_ge3 : 3 ≤ n' + 3 := by omega
    nlinarith

end RestrictProof

end Papers.arxiv_2303_04892
