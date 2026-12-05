module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Kevin Harms, "Half precision
   wave simulation", arXiv:2310.00236, https://arxiv.org/abs/2310.00236. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.CompensatedSum
public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import Papers.arxiv_2310_00236.IEEEFormats

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compensated Summation, Acoustic Update Algorithms, and Mixed-Precision Promotion Analysis

Formalization of Section 4 and Appendix B of *Half precision wave simulation* (Longfei Gao and
Kevin Harms, `arXiv:2310.00236`), built on `PaperLib.NumericalAnalysis.FloatingPoint` and
proved under standard Lean axioms.

## Main declarations

- **Code snippets 1 and 2 (`sum_3op` and `sum_6op`)**: `sum3Op`, `sum6Op`,
  `sum3Op_exact_of_binadeExponent_le`, `sum3Op_exact_of_abs_le`, `sum6Op_exact`, `sum6Op_comm`.
- **Source erratum 2 (line 638 parenthetical)**: `erratum_line638_exp_vs_abs_counterexample`,
  `erratum_line638_not_exp_iff_abs`, `erratum_line638_sum3op_works_when_abs_lt`,
  `fp16_sum3Op_not_exact_witness`.
- **Goldberg Theorem 8 and `fp16` Kahan vs naive summation**: `fp16UnitRoundoff`,
  `fp16UnitRoundoff_eq`, `fp16_fast2SumRound_sub_eq`, `fp16_abs_fast2SumRound_sub_le`,
  `fp16_kahanSum_error_bound`, `fp16_kahanSum_fst_error_bound`, `fp16_flSum_error_bound`,
  `fp16_flSum_linear_growth_witness`, `fp16_kahan_vs_flSum_comparison_1000`,
  `fp16_flSum_60000_growth`.
- **Algorithm 1 vs Algorithm 2, source erratum 1 (`rho != 1` / `beta != 1`), and repaired step**:
  `flDiv`, `alg1UpdateCell`, `alg1PressureUpdateCell`, `alg1UpdateTraj`,
  `alg2LiteralCellStep`, `alg2LiteralPressureStep`, `alg2LiteralTraj`,
  `alg2LiteralCellStepRound`, `alg2LiteralRoundTraj`, `alg2RepairedCellStep`,
  `alg2RepairedPressureStep`, `alg2RepairedTraj`, `alg2RepairedCellStepRound`,
  `alg2RepairedRoundTraj`, `alg2Literal_eq_kahan_of_unit`, `alg2LiteralRoundTraj_eq_kahan_of_unit`,
  `alg2Repaired_eq_alg2Literal_of_unit`, `alg2RepairedTraj_eq_alg2LiteralTraj_of_unit`,
  `erratum_alg2_rho_two_decay_counterexample`, `erratum_alg2_rho_two_zero_flux_decay`,
  `erratum_alg2_beta_half_corruption_counterexample`,
  `erratum_alg2_beta_half_blowup_counterexample`,
  `alg2Repaired_kahan_error_bound`, `alg2RepairedTraj_ieee_error_bound`.
- **Appendix B (`App_promotion`, Eqs. (3)-(5))**: `innerProductPartial`,
  `innerProductPartial_last_eq_flDot`, `appendixB_inner_product_outcome`,
  `appendixB_mul_vs_add_error_decomp`, `fp64UnitRoundoff`, `fp64UnitRoundoff_eq`,
  `appendixB_fp64_mul_fp16_add_vs_kahan`.

## Source correspondence

- `main.tex`:
  - Section 4 (`\label{sec_compensated_sum}`, lines 597-644): Code snippets 1
    and 2 modeled as `sum3Op` and `sum6Op`, EFT exactness, Goldberg
    (1991, Theorem 8) cancellation and Kahan summation bounds specialized to `fp16`.
  - Section 4, Algorithms 1 and 2 (`\label{alg_basic}`,
    lines 660-799): baseline cell update `alg1UpdateCell`, literal compensated update
    `alg2LiteralCellStep`/`alg2LiteralTraj`, agreement at unit medium parameters `rho = beta = 1`,
    and the repaired update `alg2RepairedCellStep`/`alg2RepairedTraj`.
  - Appendix B (`\label{App_promotion}`, lines 1168-1274): Eqs. (3)-(5), multiplicative vs additive
    rounding separation, and `fp64`-multiplication / `fp16`-addition vs `fp16` compensated
    summation comparison.

## Formalization Notes

1. **Line 638 parenthetical (`\label{sec_compensated_sum}`, `arXiv:2310.00236`)**: the text
   states that `sum_3op` works only when `exp(a) >= exp(b)` and adds "(For binary numbers, this
   is equivalent to |a| >= |b|.)" Even for normal finite `fp16` numbers, `binadeExponent b <=
   binadeExponent a` does not imply `|b| <= |a|` (`a = 1`, `b = 3/2`), and `sum3Op 11` remains
   exact at `a = 1`, `b = -(3/2)` where `|a| < |b|` (`erratum_line638_exp_vs_abs_counterexample`,
   `erratum_line638_sum3op_works_when_abs_lt`).
2. **Algorithm 2 (`\label{alg_compensated_sum}`, lines 736-799, `arXiv:2310.00236`)**: lines 1-2
   (velocity) and 7-10 (pressure) add the new forcing into `R` before dividing `R` by `rho` or
   `beta`, dividing the previous step's compensation `t` by `rho` or `beta` at every step. For
   `rho = beta = 1` this reduces to Kahan summation, whereas for `rho = 2` compensation decays
   geometrically and fails to carry (`erratum_alg2_rho_two_decay_counterexample`), and for
   `beta = 1/2` residual compensation doubles each step, corrupting `P` and overflowing `fp16`
   (`erratum_alg2_beta_half_corruption_counterexample`,
   `erratum_alg2_beta_half_blowup_counterexample`). Dividing the forcing by `rho` or `beta`
   before applying compensation (`alg2RepairedCellStep`) restores the `O(u + n u^2)` bound.
-/

@[expose] public section

namespace Papers.arxiv_2310_00236

open FloatingPoint

/-! ### Private `fp16` arithmetic helpers -/

private lemma fp16_normal_of (e m : ℤ) (he1 : -14 ≤ e) (he2 : e ≤ 15)
    (hm1 : 1024 ≤ m.natAbs) (hm2 : m.natAbs < 2048) (x : ℝ)
    (hx : x = (m : ℝ) * (2 : ℝ) ^ (e - 10)) :
    IsFiniteBinaryFloat binary16Format x := by
  refine Or.inr (Or.inl ⟨e, m, ?_, ?_, ?_, ?_, ?_⟩)
  · rw [binary16Format_def, BinaryFormat.minNormalExponent_def]; norm_num; exact he1
  · rw [binary16Format_def, BinaryFormat.maxNormalExponent_def]; norm_num; exact he2
  · rw [binary16Format_def]; dsimp only; norm_num; exact hm1
  · rw [binary16Format_def]; dsimp only; norm_num; exact hm2
  · rw [binary16Format_def]; dsimp only; exact hx

private lemma rnBinade_eleven_of_fp16 {x : ℝ} (hx : IsFiniteBinaryFloat binary16Format x) :
    rnBinade 11 x = x := by
  have hp : binary16Format.precision = 11 := binary16Format_params.1
  rw [← hp]
  exact rnBinade_eq_self_of_isBinaryFloat binary16Format.one_le_precision
    (isBinaryFloat_of_isFiniteBinaryFloat hx)

private lemma isBinaryFloat_eleven_of_fp16 {x : ℝ} (hx : IsFiniteBinaryFloat binary16Format x) :
    IsBinaryFloat 11 x := by
  have hp : binary16Format.precision = 11 := binary16Format_params.1
  rw [← hp]
  exact isBinaryFloat_of_isFiniteBinaryFloat hx

private lemma rnBinade_eleven_one_add_le {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2048) :
    rnBinade 11 (1 + d) = 1 :=
  rnBinade_one_add_eq_one_of_le (by norm_num) hd0
    (by rw [unitRoundoff_def]; norm_num; exact hd)

private lemma fp16_mem_1024 : IsFiniteBinaryFloat binary16Format (1 / 1024 : ℝ) :=
  fp16_normal_of (-10) 1024 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    _ (by norm_num)

private lemma fp16_mem_2048 : IsFiniteBinaryFloat binary16Format (1 / 2048 : ℝ) :=
  fp16_normal_of (-11) 1024 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    _ (by norm_num)

private lemma fp16_mem_4096 : IsFiniteBinaryFloat binary16Format (1 / 4096 : ℝ) :=
  fp16_normal_of (-12) 1024 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    _ (by norm_num)

private lemma fp16_mem_8192 : IsFiniteBinaryFloat binary16Format (1 / 8192 : ℝ) :=
  fp16_normal_of (-13) 1024 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    _ (by norm_num)

private lemma fp16_mem_one_add_1024 : IsFiniteBinaryFloat binary16Format (1 + 1 / 1024 : ℝ) :=
  fp16_normal_of 0 1025 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)

/-! ### 1. Code snippets 1 and 2 (`sum_3op` and `sum_6op`) -/

section SumOperators

/-- Three-operation compensated summation (`Fast2Sum`) returning `(s, t)` in precision `p`. -/
noncomputable def sum3Op (p : ℕ) (a b : ℝ) : ℝ × ℝ :=
  fast2Sum p a b

/-- Definitional expansion of `sum3Op`. -/
theorem sum3Op_def (p : ℕ) (a b : ℝ) : sum3Op p a b = fast2Sum p a b := by rfl

/-- Primary rounded sum component of `sum3Op`. -/
@[simp, grind =] theorem sum3Op_fst (p : ℕ) (a b : ℝ) :
    (sum3Op p a b).1 = rnBinade p (a + b) := by rw [sum3Op_def, fast2Sum_fst]

/-- Error-compensation remainder component of `sum3Op`. -/
@[simp, grind =] theorem sum3Op_snd (p : ℕ) (a b : ℝ) :
    (sum3Op p a b).2 = rnBinade p (b - rnBinade p (rnBinade p (a + b) - a)) := by
  rw [sum3Op_def, fast2Sum_snd]

/-- Six-operation compensated summation (`TwoSum`) returning `(s, t)` in precision `p`. -/
noncomputable def sum6Op (p : ℕ) (a b : ℝ) : ℝ × ℝ :=
  twoSum p a b

/-- Definitional expansion of `sum6Op`. -/
theorem sum6Op_def (p : ℕ) (a b : ℝ) : sum6Op p a b = twoSum p a b := by rfl

/-- Primary rounded sum component of `sum6Op`. -/
@[simp, grind =] theorem sum6Op_fst (p : ℕ) (a b : ℝ) :
    (sum6Op p a b).1 = rnBinade p (a + b) := by rw [sum6Op_def, twoSum_fst]

/-- Error-compensation remainder component of `sum6Op`. -/
@[simp, grind =] theorem sum6Op_snd (p : ℕ) (a b : ℝ) :
    (sum6Op p a b).2 =
      rnBinade p
        (rnBinade p (a - rnBinade p (rnBinade p (a + b) - b)) +
          rnBinade p (b - rnBinade p (rnBinade p (a + b) -
            rnBinade p (rnBinade p (a + b) - b)))) := by
  rw [sum6Op_def, twoSum_snd]

/-- Exactness of `sum3Op` under binade-exponent ordering: for `1 ≤ p` and binary floats `a, b`
satisfying `a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a`, `(s, t) = sum3Op p a b` satisfies
`s + t = a + b`, `t = a + b - s`, and `IsBinaryFloat p t`. -/
theorem sum3Op_exact_of_binadeExponent_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hord : a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a) :
    (sum3Op p a b).1 + (sum3Op p a b).2 = a + b ∧
      (sum3Op p a b).2 = a + b - (sum3Op p a b).1 ∧
      IsBinaryFloat p (sum3Op p a b).2 := by
  rw [sum3Op_def]; exact fast2Sum_exact_of_binadeExponent_le hp ha hb hord

/-- Exactness of `sum3Op` under magnitude ordering `|b| ≤ |a|`. -/
theorem sum3Op_exact_of_abs_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hle : |b| ≤ |a|) :
    (sum3Op p a b).1 + (sum3Op p a b).2 = a + b ∧
      (sum3Op p a b).2 = a + b - (sum3Op p a b).1 ∧
      IsBinaryFloat p (sum3Op p a b).2 := by
  rw [sum3Op_def]; exact fast2Sum_exact hp ha hb hle

/-- Unconditional exactness of `sum6Op` on binary floats for `1 ≤ p`. -/
theorem sum6Op_exact {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    (sum6Op p a b).1 + (sum6Op p a b).2 = a + b ∧
      (sum6Op p a b).2 = a + b - (sum6Op p a b).1 ∧
      IsBinaryFloat p (sum6Op p a b).2 := by
  rw [sum6Op_def]; exact twoSum_exact hp ha hb

/-- Commutativity of `sum6Op` on binary floats for `1 ≤ p`. -/
theorem sum6Op_comm {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    sum6Op p a b = sum6Op p b a := by
  rw [sum6Op_def, sum6Op_def]; exact twoSum_comm hp ha hb

end SumOperators

private lemma sum3Op_eleven_absorb {a b : ℝ} (hs : rnBinade 11 (a + b) = a)
    (hb : rnBinade 11 b = b) :
    sum3Op 11 a b = (a, b) := by
  ext
  · rw [sum3Op_fst, hs]
  · rw [sum3Op_snd, hs, sub_self, rnBinade_zero, sub_zero, hb]

/-! ### 2. Compiled Source Erratum 2: Exponent Ordering vs Magnitude Ordering -/

section ErratumLine638

/-- Counterexample on normal finite `binary16` floats refuting the equivalence between
`binadeExponent b ≤ binadeExponent a` and `|b| ≤ |a|`: `a = 1` and `b = 3 / 2` both have
binade exponent `0`, yet `|a| < |b|`. -/
theorem erratum_line638_exp_vs_abs_counterexample :
    let a : ℝ := 1
    let b : ℝ := 3 / 2
    IsFiniteBinaryFloat binary16Format a ∧ IsFiniteBinaryFloat binary16Format b ∧
      a ≠ 0 ∧ b ≠ 0 ∧ binadeExponent b ≤ binadeExponent a ∧ |a| < |b| := by
  refine ⟨isFiniteBinaryFloat_one (by simp [binary16Format_def]), ?_, by norm_num, by norm_num,
    ?_, by norm_num⟩
  · exact fp16_normal_of 0 1536 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      _ (by norm_num)
  · have hb : binadeExponent (3 / 2 : ℝ) = 0 := by
      rw [binadeExponent_eq_iff (by norm_num)]; norm_num
    rw [hb, binadeExponent_one]

/-- Direct negation of the universal parenthetical claim that `binadeExponent b ≤ binadeExponent a`
is equivalent to `|b| ≤ |a|` on nonzero finite `binary16` floats. -/
theorem erratum_line638_not_exp_iff_abs :
    ¬ (∀ a b : ℝ, IsFiniteBinaryFloat binary16Format a →
        IsFiniteBinaryFloat binary16Format b → a ≠ 0 → b ≠ 0 →
        (binadeExponent b ≤ binadeExponent a ↔ |b| ≤ |a|)) := by
  intro h
  obtain ⟨ha, hb, ha0, hb0, hexp, habs⟩ := erratum_line638_exp_vs_abs_counterexample
  linarith [(h 1 (3 / 2) ha hb ha0 hb0).mp hexp]

/-- Witness showing `sum3Op 11` remains an exact error-free transformation even when `|a| < |b|`:
for normal finite `binary16` floats `a = 1` and `b = -(3 / 2)`, `|a| < |b|` yet
`binadeExponent b ≤ binadeExponent a`, `sum3Op 11 a b = (-(1 / 2), 0)`, `s + t = a + b`, and
`IsFiniteBinaryFloat binary16Format t`. -/
theorem erratum_line638_sum3op_works_when_abs_lt :
    let a : ℝ := 1
    let b : ℝ := -(3 / 2)
    IsFiniteBinaryFloat binary16Format a ∧ IsFiniteBinaryFloat binary16Format b ∧
      smallestNormal binary16Format ≤ |a| ∧ smallestNormal binary16Format ≤ |b| ∧
      |a| < |b| ∧ binadeExponent b ≤ binadeExponent a ∧
      sum3Op 11 a b = (-(1 / 2), 0) ∧ (sum3Op 11 a b).1 + (sum3Op 11 a b).2 = a + b ∧
      (sum3Op 11 a b).2 = a + b - (sum3Op 11 a b).1 ∧
      IsFiniteBinaryFloat binary16Format (sum3Op 11 a b).2 := by
  intro a b
  have ha : IsFiniteBinaryFloat binary16Format a :=
    isFiniteBinaryFloat_one (by simp [binary16Format_def])
  have hb : IsFiniteBinaryFloat binary16Format b :=
    (fp16_normal_of 0 1536 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (3 / 2) (by norm_num)).neg
  have hhalf_fp16 : IsFiniteBinaryFloat binary16Format (-(1 / 2 : ℝ)) :=
    (fp16_normal_of (-1) 1024 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (by norm_num)).neg
  have hexp : binadeExponent b ≤ binadeExponent a := by
    have hbexp : binadeExponent b = 0 := by rw [binadeExponent_eq_iff (by norm_num)]; norm_num
    rw [hbexp, binadeExponent_one]
  have hsum_eval : sum3Op 11 a b = (-(1 / 2), 0) := by
    have hs : rnBinade 11 (a + b) = -(1 / 2) := by
      rw [show a + b = -(1 / 2 : ℝ) by norm_num [a, b]]; exact rnBinade_eleven_of_fp16 hhalf_fp16
    have hz : rnBinade 11 (-(1 / 2 : ℝ) - a) = b := by
      rw [show -(1 / 2 : ℝ) - a = b by norm_num [a, b]]; exact rnBinade_eleven_of_fp16 hb
    ext
    · rw [sum3Op_fst, hs]
    · rw [sum3Op_snd, hs, hz, sub_self, rnBinade_zero]
  refine ⟨ha, hb, ?_, ?_, by norm_num, hexp, hsum_eval, ?_, ?_, ?_⟩
  · rw [fp16_smallestNormal_eq]; norm_num
  · rw [fp16_smallestNormal_eq]; norm_num
  · rw [hsum_eval]; norm_num
  · rw [hsum_eval]; norm_num
  · rw [hsum_eval]; exact isFiniteBinaryFloat_zero binary16Format

/-- Concrete `binary16` failure witness when `binadeExponent a < binadeExponent b`:
for `a = 3 / 2` (`binadeExponent = 0`) and `b = 2048` (`binadeExponent = 11`), `sum3Op 11 a b`
returns `(2050, 0)` with `2050 ≠ 2049.5 = a + b`, whereas `sum6Op 11 a b` remains exact. -/
theorem fp16_sum3Op_not_exact_witness :
    let a : ℝ := 3 / 2
    let b : ℝ := 2048
    IsFiniteBinaryFloat binary16Format a ∧ IsFiniteBinaryFloat binary16Format b ∧
      binadeExponent a = 0 ∧ binadeExponent b = 11 ∧ binadeExponent a < binadeExponent b ∧
      sum3Op 11 a b = (2050, 0) ∧ (sum3Op 11 a b).1 + (sum3Op 11 a b).2 ≠ a + b ∧
      (sum6Op 11 a b).1 + (sum6Op 11 a b).2 = a + b := by
  intro a b
  have ha : IsFiniteBinaryFloat binary16Format a :=
    fp16_normal_of 0 1536 (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by norm_num)
  have hb : IsFiniteBinaryFloat binary16Format b :=
    fp16_normal_of 11 1024 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by norm_num)
  have haexp : binadeExponent a = 0 := by rw [binadeExponent_eq_iff (by norm_num)]; norm_num
  have hbexp : binadeExponent b = 11 := by rw [binadeExponent_eq_iff (by norm_num)]; norm_num
  have hexp_1 : (11 + 1 - ((11 : ℕ) : ℤ) : ℤ) = 1 := by norm_num
  have hs : rnBinade 11 (a + b) = 2050 := by
    have hexp : binadeExponent (a + b) = 11 := by
      rw [binadeExponent_eq_iff (by norm_num)]; norm_num
    rw [rnBinade_of_ne_zero 11 (by norm_num), binadeUlp_of_ne_zero 11 (by norm_num), hexp, hexp_1]
    have hr : roundEven ((a + b) / (2 : ℝ) ^ (1 : ℤ)) = 1025 := by
      apply roundEven_eq_of_abs_sub_lt_half; dsimp [a, b]; norm_num
    rw [hr]; norm_num
  have hz : rnBinade 11 (2050 - a) = 2048 := by
    have hexp : binadeExponent (2050 - a) = 11 := by
      rw [binadeExponent_eq_iff (by norm_num)]; norm_num
    rw [rnBinade_of_ne_zero 11 (by norm_num), binadeUlp_of_ne_zero 11 (by norm_num), hexp, hexp_1]
    have hr : roundEven ((2050 - a) / (2 : ℝ) ^ (1 : ℤ)) = 1024 := by
      apply roundEven_eq_of_abs_sub_lt_half; dsimp [a]; norm_num
    rw [hr]; norm_num
  have h3 : sum3Op 11 a b = (2050, 0) := by
    ext
    · rw [sum3Op_fst, hs]
    · rw [sum3Op_snd, hs, hz, show b - 2048 = 0 by dsimp [b]; norm_num, rnBinade_zero]
  have h6 : (sum6Op 11 a b).1 + (sum6Op 11 a b).2 = a + b :=
    (sum6Op_exact (by norm_num : 1 ≤ 11) (isBinaryFloat_eleven_of_fp16 ha)
      (isBinaryFloat_eleven_of_fp16 hb)).1
  refine ⟨ha, hb, haexp, hbexp, by omega, h3, ?_, h6⟩
  rw [h3]; norm_num

end ErratumLine638

/-! ### 3. Goldberg Cancellation and `fp16` Kahan vs Naive Summation Comparison -/

section GoldbergAndFP16

/-- Unit roundoff `1 / 2048` of IEEE-754 `binary16` (`fp16`). -/
noncomputable def fp16UnitRoundoff : ℝ := formatUnitRoundoff binary16Format

/-- Definitional expansion of `fp16UnitRoundoff`. -/
theorem fp16UnitRoundoff_def : fp16UnitRoundoff = formatUnitRoundoff binary16Format := by rfl

/-- Exact value `fp16UnitRoundoff = 1 / 2048`. -/
theorem fp16UnitRoundoff_eq : fp16UnitRoundoff = 1 / 2048 := by
  rw [fp16UnitRoundoff_def, fp16_unitRoundoff_eq]

/-- Algebraic cancellation identity for `fast2SumRound` under `binary16` rounding bounds:
the linear `δ₁ * (a + b)` term vanishes identically from `s + t`. -/
theorem fp16_fast2SumRound_sub_eq (a b δ₁ δ₂ δ₃ : ℝ) :
    (fast2SumRound a b δ₁ δ₂ δ₃).1 + (fast2SumRound a b δ₁ δ₂ δ₃).2 - (a + b) =
      -(b * δ₂ * (1 + δ₃) + (a + b) * δ₁ * (δ₂ + δ₃ + δ₂ * δ₃)) :=
  fast2SumRound_sub_eq a b δ₁ δ₂ δ₃

/-- Specialization of Goldberg's `fast2SumRound` bound to `fp16UnitRoundoff = 1 / 2048`:
the first-order error is `fp16UnitRoundoff * |b|`, independent of `|a|`. -/
theorem fp16_abs_fast2SumRound_sub_le {a b δ₁ δ₂ δ₃ : ℝ}
    (h1 : |δ₁| ≤ fp16UnitRoundoff) (h2 : |δ₂| ≤ fp16UnitRoundoff)
    (h3 : |δ₃| ≤ fp16UnitRoundoff) :
    |(fast2SumRound a b δ₁ δ₂ δ₃).1 + (fast2SumRound a b δ₁ δ₂ δ₃).2 - (a + b)| ≤
      fp16UnitRoundoff * |b| +
        ((2 + fp16UnitRoundoff) * |a| + (3 + fp16UnitRoundoff) * |b|) *
          fp16UnitRoundoff ^ 2 :=
  abs_fast2SumRound_sub_le (by rw [fp16UnitRoundoff_eq]; norm_num) h1 h2 h3

/-- Specialization of Kahan summation error bound to IEEE-754 `binary16` for any `n ≤ 1024`:
the compensated pair `s + c` achieves first-order error `2 * fp16UnitRoundoff` independent of `n`.
-/
theorem fp16_kahanSum_error_bound {n : ℕ} (hn : n ≤ 1024) (x η δ₁ δ₂ δ₃ : Fin n → ℝ)
    (hη : ∀ i, |η i| ≤ fp16UnitRoundoff) (h1 : ∀ i, |δ₁ i| ≤ fp16UnitRoundoff)
    (h2 : ∀ i, |δ₂ i| ≤ fp16UnitRoundoff) (h3 : ∀ i, |δ₃ i| ≤ fp16UnitRoundoff) :
    |(kahanSum x η δ₁ δ₂ δ₃).1 + (kahanSum x η δ₁ δ₂ δ₃).2 - ∑ i : Fin n, x i| ≤
      (2 * fp16UnitRoundoff + 96 * (n : ℝ) * fp16UnitRoundoff ^ 2) * ∑ i : Fin n, |x i| := by
  have hnu : (n : ℝ) * fp16UnitRoundoff ≤ 1 / 2 := by
    have hn' : (n : ℝ) ≤ 1024 := by exact_mod_cast hn
    rw [fp16UnitRoundoff_eq]; linarith
  exact abs_kahanSum_fst_add_snd_sub_sum_le x η δ₁ δ₂ δ₃
    (by rw [fp16UnitRoundoff_eq]; norm_num) hnu hη h1 h2 h3

/-- Forward error bound for the primary `binary16` Kahan accumulator `(kahanSum ...).1` alone
for `n ≤ 1024`: `(30 * fp16UnitRoundoff + 96 * n * fp16UnitRoundoff ^ 2) * ∑ |x i|`. -/
theorem fp16_kahanSum_fst_error_bound {n : ℕ} (hn : n ≤ 1024) (x η δ₁ δ₂ δ₃ : Fin n → ℝ)
    (hη : ∀ i, |η i| ≤ fp16UnitRoundoff) (h1 : ∀ i, |δ₁ i| ≤ fp16UnitRoundoff)
    (h2 : ∀ i, |δ₂ i| ≤ fp16UnitRoundoff) (h3 : ∀ i, |δ₃ i| ≤ fp16UnitRoundoff) :
    |(kahanSum x η δ₁ δ₂ δ₃).1 - ∑ i : Fin n, x i| ≤
      (30 * fp16UnitRoundoff + 96 * (n : ℝ) * fp16UnitRoundoff ^ 2) * ∑ i : Fin n, |x i| := by
  have hnu : (n : ℝ) * fp16UnitRoundoff ≤ 1 / 2 := by
    have hn' : (n : ℝ) ≤ 1024 := by exact_mod_cast hn
    rw [fp16UnitRoundoff_eq]; linarith
  exact abs_kahanSum_fst_sub_sum_le x η δ₁ δ₂ δ₃
    (by rw [fp16UnitRoundoff_eq]; norm_num) hnu hη h1 h2 h3

/-- Forward error bound for naive left-to-right `binary16` summation `flSum`:
linear coefficient `(n - 1) * fp16UnitRoundoff` grows proportionally to `n`. -/
theorem fp16_flSum_error_bound {n : ℕ} (x η : Fin n → ℝ)
    (hη : ∀ i, |η i| ≤ fp16UnitRoundoff) :
    |∑ i : Fin n, x i - flSum x η| ≤
      (((n - 1 : ℕ) : ℝ) * fp16UnitRoundoff +
        binomQuadRem (n - 1) fp16UnitRoundoff) * ∑ i : Fin n, |x i| :=
  abs_sum_sub_flSum_le x η (by rw [fp16UnitRoundoff_eq]; norm_num) hη

private lemma flSum_basis_zero : ∀ {m : ℕ} (u : ℝ),
    flSum (fun i : Fin (m + 1) ↦ if i.val = 0 then (1 : ℝ) else 0) (fun _ ↦ u) = (1 + u) ^ m
  | 0, _ => by simp [flSum_one]
  | k + 1, u => by
    rw [flSum_succ_succ]
    have hinit_x : Fin.init (fun i : Fin (k + 2) ↦ if i.val = 0 then (1 : ℝ) else 0) =
        fun i : Fin (k + 1) ↦ if i.val = 0 then (1 : ℝ) else 0 := by ext i; rfl
    have hinit_η : Fin.init (fun _ : Fin (k + 2) ↦ u) = fun _ : Fin (k + 1) ↦ u := by ext i; rfl
    rw [hinit_x, hinit_η, flSum_basis_zero u]; simp [pow_succ]

/-- Saturation witness showing naive `flSum` genuinely attains at least `(n - 1) * u` error:
for `x = (1, 0, ..., 0)` and constant perturbation `fp16UnitRoundoff`, `∑ |x i| = 1` and
`((n - 1 : ℕ) : ℝ) * fp16UnitRoundoff ≤ |∑ i, x i - flSum x η|` whenever `1 ≤ n`. -/
theorem fp16_flSum_linear_growth_witness {n : ℕ} (hn : 1 ≤ n) :
    let x : Fin n → ℝ := fun i ↦ if i.val = 0 then 1 else 0
    let η : Fin n → ℝ := fun _ ↦ fp16UnitRoundoff
    (∀ i, |η i| ≤ fp16UnitRoundoff) ∧ ∑ i : Fin n, |x i| = 1 ∧
      ((n - 1 : ℕ) : ℝ) * fp16UnitRoundoff ≤ |∑ i : Fin n, x i - flSum x η| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  intro x η
  have hu : 0 ≤ fp16UnitRoundoff := by rw [fp16UnitRoundoff_eq]; norm_num
  have hsum_x : ∑ i : Fin (m + 1), x i = 1 := by rw [Fin.sum_univ_succ]; simp [x]
  have hsum_abs : ∑ i : Fin (m + 1), |x i| = 1 := by rw [Fin.sum_univ_succ]; simp [x]
  have hge : (m : ℝ) * fp16UnitRoundoff ≤ (1 + fp16UnitRoundoff) ^ m - 1 := by
    rw [one_add_pow_sub_one_eq_add_binomQuadRem]; linarith [binomQuadRem_nonneg m hu]
  have hpow_ge : 1 ≤ (1 + fp16UnitRoundoff) ^ m := one_le_pow₀ (by linarith)
  refine ⟨fun _ ↦ by rw [abs_of_nonneg hu], hsum_abs, ?_⟩
  rw [hsum_x, flSum_basis_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpow_ge)]
  simpa using hge

/-- Quantitative `fp16` error comparison at `n = 1000`: Kahan summation has first-order
coefficient `2 * fp16UnitRoundoff = 1 / 1024 < 1 / 512` and total bound `< 1 / 40`, whereas naive
`flSum` attains at least `999 / 2048 > 499 / 1024` on unit-`L¹` inputs. -/
theorem fp16_kahan_vs_flSum_comparison_1000
    (x η δ₁ δ₂ δ₃ : Fin 1000 → ℝ)
    (hη : ∀ i, |η i| ≤ fp16UnitRoundoff) (h1 : ∀ i, |δ₁ i| ≤ fp16UnitRoundoff)
    (h2 : ∀ i, |δ₂ i| ≤ fp16UnitRoundoff) (h3 : ∀ i, |δ₃ i| ≤ fp16UnitRoundoff) :
    2 * fp16UnitRoundoff < 1 / 512 ∧
      2 * fp16UnitRoundoff + 96 * (1000 : ℝ) * fp16UnitRoundoff ^ 2 < 1 / 40 ∧
      |(kahanSum x η δ₁ δ₂ δ₃).1 + (kahanSum x η δ₁ δ₂ δ₃).2 - ∑ i : Fin 1000, x i| ≤
        (1 / 40 : ℝ) * ∑ i : Fin 1000, |x i| ∧
      ∃ xw ηw : Fin 1000 → ℝ, (∀ i, |ηw i| ≤ fp16UnitRoundoff) ∧
        ∑ i : Fin 1000, |xw i| = 1 ∧ 499 / 1024 < |∑ i : Fin 1000, xw i - flSum xw ηw| := by
  have hk := fp16_kahanSum_error_bound (by norm_num : 1000 ≤ 1024) x η δ₁ δ₂ δ₃ hη h1 h2 h3
  have h1024 : 2 * fp16UnitRoundoff < 1 / 512 := by rw [fp16UnitRoundoff_eq]; norm_num
  have h40 : 2 * fp16UnitRoundoff + 96 * (1000 : ℝ) * fp16UnitRoundoff ^ 2 < 1 / 40 := by
    rw [fp16UnitRoundoff_eq]; norm_num
  have hk' : |(kahanSum x η δ₁ δ₂ δ₃).1 + (kahanSum x η δ₁ δ₂ δ₃).2 -
      ∑ i : Fin 1000, x i| ≤ (1 / 40 : ℝ) * ∑ i : Fin 1000, |x i| :=
    le_trans hk (mul_le_mul_of_nonneg_right h40.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  obtain ⟨hηw, hsum_w, hgrow⟩ := fp16_flSum_linear_growth_witness (by norm_num : 1 ≤ 1000)
  have h499 : (499 / 1024 : ℝ) < ((1000 - 1 : ℕ) : ℝ) * fp16UnitRoundoff := by
    rw [fp16UnitRoundoff_eq]; norm_num
  exact ⟨h1024, h40, hk', _, _, hηw, hsum_w, lt_of_lt_of_le h499 hgrow⟩

/-- At the `60000`-step baseline simulation horizon, naive `flSum` linear error amplification
satisfies `29 < 59999 / 2048 = (60000 - 1) * fp16UnitRoundoff` and is witnessed on unit-`L¹`
inputs. -/
theorem fp16_flSum_60000_growth :
    (29 : ℝ) < ((60000 - 1 : ℕ) : ℝ) * fp16UnitRoundoff ∧
      ((60000 - 1 : ℕ) : ℝ) * fp16UnitRoundoff = 59999 / 2048 ∧
      ∃ xw ηw : Fin 60000 → ℝ, (∀ i, |ηw i| ≤ fp16UnitRoundoff) ∧
        ∑ i : Fin 60000, |xw i| = 1 ∧ (29 : ℝ) < |∑ i : Fin 60000, xw i - flSum xw ηw| := by
  have hval : ((60000 - 1 : ℕ) : ℝ) * fp16UnitRoundoff = 59999 / 2048 := by
    rw [fp16UnitRoundoff_eq]; norm_num
  have hgt : (29 : ℝ) < ((60000 - 1 : ℕ) : ℝ) * fp16UnitRoundoff := by rw [hval]; norm_num
  obtain ⟨hηw, hsum_w, hgrow⟩ := fp16_flSum_linear_growth_witness (by norm_num : 1 ≤ 60000)
  exact ⟨hgt, hval, _, _, hηw, hsum_w, lt_of_lt_of_le hgt hgrow⟩

end GoldbergAndFP16

/-! ### 4. Algorithm 1 vs Algorithm 2, Source Erratum 1, and Repaired Update -/

section AcousticUpdateAlgorithms

/-- Standard relative-error model of floating-point division `fl(x / y) = (x / y) * (1 + δ)`. -/
noncomputable def flDiv (x y δ : ℝ) : ℝ := (x / y) * (1 + δ)

/-- Definitional expansion of `flDiv`. -/
@[simp, grind =] theorem flDiv_def (x y δ : ℝ) : flDiv x y δ = (x / y) * (1 + δ) := by rfl

/-- `flDiv x y δ` satisfies `IsFloatRound u (x / y)` whenever `|δ| ≤ u`. -/
theorem isFloatRound_flDiv {u x y δ : ℝ} (hδ : |δ| ≤ u) :
    IsFloatRound u (x / y) (flDiv x y δ) := by rw [isFloatRound_iff]; exact ⟨δ, hδ, by rfl⟩

/-- Single-cell velocity update of baseline Algorithm 1 in precision-`p` binary arithmetic:
`R := f; R := R / ρ; V := V + R`. -/
noncomputable def alg1UpdateCell (p : ℕ) (ρ V f : ℝ) : ℝ := rnBinade p (V + rnBinade p (f / ρ))

/-- Definitional expansion of `alg1UpdateCell`. -/
@[simp, grind =] theorem alg1UpdateCell_def (p : ℕ) (ρ V f : ℝ) :
    alg1UpdateCell p ρ V f = rnBinade p (V + rnBinade p (f / ρ)) := by rfl

/-- Single-cell pressure update of baseline Algorithm 1 in precision-`p` binary arithmetic:
accumulates spatial derivatives and optional source, divides by `β`, and adds to `P`. -/
noncomputable def alg1PressureUpdateCell (p : ℕ) (β P dx dy : ℝ) (src : Option ℝ) : ℝ :=
  let r1 := rnBinade p (dx + dy)
  let r2 := match src with | none => r1 | some s => rnBinade p (r1 + s)
  rnBinade p (P + rnBinade p (r2 / β))

/-- Definitional expansion of `alg1PressureUpdateCell`. -/
theorem alg1PressureUpdateCell_def (p : ℕ) (β P dx dy : ℝ) (src : Option ℝ) :
    alg1PressureUpdateCell p β P dx dy src =
      let r1 := rnBinade p (dx + dy)
      let r2 := match src with | none => r1 | some s => rnBinade p (r1 + s)
      rnBinade p (P + rnBinade p (r2 / β)) := by rfl

/-- Multi-step scalar trajectory of baseline Algorithm 1 in precision-`p` binary arithmetic. -/
noncomputable def alg1UpdateTraj (p : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => v0
  | k + 1 => alg1UpdateCell p ρ (alg1UpdateTraj p ρ v0 f k) (f k)

/-- Base step of `alg1UpdateTraj`. -/
@[simp, grind =] theorem alg1UpdateTraj_zero (p : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ) :
    alg1UpdateTraj p ρ v0 f 0 = v0 := by rfl

/-- Recursive step of `alg1UpdateTraj`. -/
@[simp, grind =] theorem alg1UpdateTraj_succ (p : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    alg1UpdateTraj p ρ v0 f (k + 1) =
      alg1UpdateCell p ρ (alg1UpdateTraj p ρ v0 f k) (f k) := by rfl

/-- Single-cell velocity update of literal Algorithm 2 in precision-`p` binary arithmetic:
`R := R + f`, `R := R / ρ`, `(V, R) := sum3Op p V R`. -/
noncomputable def alg2LiteralCellStep (p : ℕ) (ρ : ℝ) (vt : ℝ × ℝ) (f : ℝ) : ℝ × ℝ :=
  sum3Op p vt.1 (rnBinade p (rnBinade p (vt.2 + f) / ρ))

/-- Definitional expansion of `alg2LiteralCellStep`. -/
theorem alg2LiteralCellStep_def (p : ℕ) (ρ : ℝ) (vt : ℝ × ℝ) (f : ℝ) :
    alg2LiteralCellStep p ρ vt f =
      sum3Op p vt.1 (rnBinade p (rnBinade p (vt.2 + f) / ρ)) := by rfl

/-- Single-cell pressure update of literal Algorithm 2 in precision-`p` binary arithmetic:
adds spatial derivatives and optional source directly onto compensation `R`, divides `R` by `β`,
and calls `sum3Op p P R`. -/
noncomputable def alg2LiteralPressureStep (p : ℕ) (β : ℝ) (pt : ℝ × ℝ) (dx dy : ℝ)
    (src : Option ℝ) : ℝ × ℝ :=
  let r1 := rnBinade p (pt.2 + dx)
  let r2 := rnBinade p (r1 + dy)
  let r3 := match src with | none => r2 | some s => rnBinade p (r2 + s)
  sum3Op p pt.1 (rnBinade p (r3 / β))

/-- Definitional expansion of `alg2LiteralPressureStep`. -/
theorem alg2LiteralPressureStep_def (p : ℕ) (β : ℝ) (pt : ℝ × ℝ) (dx dy : ℝ)
    (src : Option ℝ) :
    alg2LiteralPressureStep p β pt dx dy src =
      let r1 := rnBinade p (pt.2 + dx)
      let r2 := rnBinade p (r1 + dy)
      let r3 := match src with | none => r2 | some s => rnBinade p (r2 + s)
      sum3Op p pt.1 (rnBinade p (r3 / β)) := by rfl

/-- Multi-step scalar trajectory of literal Algorithm 2 in precision-`p` binary arithmetic,
initialized at `(v0, 0)`. -/
noncomputable def alg2LiteralTraj (p : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (v0, 0)
  | k + 1 => alg2LiteralCellStep p ρ (alg2LiteralTraj p ρ v0 f k) (f k)

/-- Base step of `alg2LiteralTraj`. -/
@[simp, grind =] theorem alg2LiteralTraj_zero (p : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ) :
    alg2LiteralTraj p ρ v0 f 0 = (v0, 0) := by rfl

/-- Recursive step of `alg2LiteralTraj`. -/
@[simp, grind =] theorem alg2LiteralTraj_succ (p : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    alg2LiteralTraj p ρ v0 f (k + 1) =
      alg2LiteralCellStep p ρ (alg2LiteralTraj p ρ v0 f k) (f k) := by rfl

/-- Relative-error model of literal Algorithm 2's single-cell step:
`fast2SumRound vt.1 (flDiv (flAdd vt.2 f η) ρ divErr) δ₁ δ₂ δ₃`. -/
noncomputable def alg2LiteralCellStepRound (ρ : ℝ) (vt : ℝ × ℝ)
    (f η divErr δ₁ δ₂ δ₃ : ℝ) : ℝ × ℝ :=
  fast2SumRound vt.1 (flDiv (flAdd vt.2 f η) ρ divErr) δ₁ δ₂ δ₃

/-- Definitional expansion of `alg2LiteralCellStepRound`. -/
theorem alg2LiteralCellStepRound_def (ρ : ℝ) (vt : ℝ × ℝ) (f η divErr δ₁ δ₂ δ₃ : ℝ) :
    alg2LiteralCellStepRound ρ vt f η divErr δ₁ δ₂ δ₃ =
      fast2SumRound vt.1 (flDiv (flAdd vt.2 f η) ρ divErr) δ₁ δ₂ δ₃ := by rfl

/-- Multi-step trajectory of `alg2LiteralCellStepRound` initialized at `(v0, 0)`. -/
noncomputable def alg2LiteralRoundTraj (ρ v0 : ℝ) (f η divErr δ₁ δ₂ δ₃ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (v0, 0)
  | k + 1 =>
      alg2LiteralCellStepRound ρ (alg2LiteralRoundTraj ρ v0 f η divErr δ₁ δ₂ δ₃ k)
        (f k) (η k) (divErr k) (δ₁ k) (δ₂ k) (δ₃ k)

/-- Base step of `alg2LiteralRoundTraj`. -/
@[simp, grind =] theorem alg2LiteralRoundTraj_zero (ρ v0 : ℝ) (f η divErr δ₁ δ₂ δ₃ : ℕ → ℝ) :
    alg2LiteralRoundTraj ρ v0 f η divErr δ₁ δ₂ δ₃ 0 = (v0, 0) := by rfl

/-- Recursive step of `alg2LiteralRoundTraj`. -/
@[simp, grind =] theorem alg2LiteralRoundTraj_succ
    (ρ v0 : ℝ) (f η divErr δ₁ δ₂ δ₃ : ℕ → ℝ) (k : ℕ) :
    alg2LiteralRoundTraj ρ v0 f η divErr δ₁ δ₂ δ₃ (k + 1) =
      alg2LiteralCellStepRound ρ (alg2LiteralRoundTraj ρ v0 f η divErr δ₁ δ₂ δ₃ k)
        (f k) (η k) (divErr k) (δ₁ k) (δ₂ k) (δ₃ k) := by rfl

/-- Repaired compensated cell step in precision-`p` binary arithmetic: divides the forcing `f` by
`ρ` first (`inc = rnBinade p (f / ρ)`), adds compensation `vt.2`, and runs `sum3Op p vt.1 y`. -/
noncomputable def alg2RepairedCellStep (p : ℕ) (ρ : ℝ) (vt : ℝ × ℝ) (f : ℝ) : ℝ × ℝ :=
  sum3Op p vt.1 (rnBinade p (rnBinade p (f / ρ) + vt.2))

/-- Definitional expansion of `alg2RepairedCellStep`. -/
theorem alg2RepairedCellStep_def (p : ℕ) (ρ : ℝ) (vt : ℝ × ℝ) (f : ℝ) :
    alg2RepairedCellStep p ρ vt f =
      sum3Op p vt.1 (rnBinade p (rnBinade p (f / ρ) + vt.2)) := by rfl

/-- Repaired compensated pressure cell step in precision-`p` binary arithmetic: forms the total
divided pressure increment `inc` first, then compensates `pt.2` and applies `sum3Op p pt.1`. -/
noncomputable def alg2RepairedPressureStep (p : ℕ) (β : ℝ) (pt : ℝ × ℝ) (dx dy : ℝ)
    (src : Option ℝ) : ℝ × ℝ :=
  let r1 := rnBinade p (dx + dy)
  let r2 := match src with | none => r1 | some s => rnBinade p (r1 + s)
  sum3Op p pt.1 (rnBinade p (rnBinade p (r2 / β) + pt.2))

/-- Definitional expansion of `alg2RepairedPressureStep`. -/
theorem alg2RepairedPressureStep_def (p : ℕ) (β : ℝ) (pt : ℝ × ℝ) (dx dy : ℝ)
    (src : Option ℝ) :
    alg2RepairedPressureStep p β pt dx dy src =
      let r1 := rnBinade p (dx + dy)
      let r2 := match src with | none => r1 | some s => rnBinade p (r1 + s)
      sum3Op p pt.1 (rnBinade p (rnBinade p (r2 / β) + pt.2)) := by rfl

/-- Multi-step trajectory of the repaired compensated cell step initialized at `(v0, 0)`. -/
noncomputable def alg2RepairedTraj (p : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (v0, 0)
  | k + 1 => alg2RepairedCellStep p ρ (alg2RepairedTraj p ρ v0 f k) (f k)

/-- Base step of `alg2RepairedTraj`. -/
@[simp, grind =] theorem alg2RepairedTraj_zero (p : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ) :
    alg2RepairedTraj p ρ v0 f 0 = (v0, 0) := by rfl

/-- Recursive step of `alg2RepairedTraj`. -/
@[simp, grind =] theorem alg2RepairedTraj_succ (p : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    alg2RepairedTraj p ρ v0 f (k + 1) =
      alg2RepairedCellStep p ρ (alg2RepairedTraj p ρ v0 f k) (f k) := by rfl

/-- Standard relative-error model of the repaired compensated cell step:
Kahan step applied to the divided increment `flDiv f ρ divErr`. -/
noncomputable def alg2RepairedCellStepRound (ρ : ℝ) (vt : ℝ × ℝ)
    (f divErr η δ₁ δ₂ δ₃ : ℝ) : ℝ × ℝ :=
  kahanSumStep vt (flDiv f ρ divErr) η δ₁ δ₂ δ₃

/-- Definitional expansion of `alg2RepairedCellStepRound`. -/
theorem alg2RepairedCellStepRound_def (ρ : ℝ) (vt : ℝ × ℝ) (f divErr η δ₁ δ₂ δ₃ : ℝ) :
    alg2RepairedCellStepRound ρ vt f divErr η δ₁ δ₂ δ₃ =
      kahanSumStep vt (flDiv f ρ divErr) η δ₁ δ₂ δ₃ := by rfl

/-- Multi-step trajectory of `alg2RepairedCellStepRound` initialized at `(v0, 0)`. -/
noncomputable def alg2RepairedRoundTraj (ρ v0 : ℝ) (f divErr η δ₁ δ₂ δ₃ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (v0, 0)
  | k + 1 =>
      alg2RepairedCellStepRound ρ (alg2RepairedRoundTraj ρ v0 f divErr η δ₁ δ₂ δ₃ k)
        (f k) (divErr k) (η k) (δ₁ k) (δ₂ k) (δ₃ k)

/-- Base step of `alg2RepairedRoundTraj`. -/
@[simp, grind =] theorem alg2RepairedRoundTraj_zero (ρ v0 : ℝ) (f divErr η δ₁ δ₂ δ₃ : ℕ → ℝ) :
    alg2RepairedRoundTraj ρ v0 f divErr η δ₁ δ₂ δ₃ 0 = (v0, 0) := by rfl

/-- Recursive step of `alg2RepairedRoundTraj`. -/
@[simp, grind =] theorem alg2RepairedRoundTraj_succ
    (ρ v0 : ℝ) (f divErr η δ₁ δ₂ δ₃ : ℕ → ℝ) (k : ℕ) :
    alg2RepairedRoundTraj ρ v0 f divErr η δ₁ δ₂ δ₃ (k + 1) =
      alg2RepairedCellStepRound ρ (alg2RepairedRoundTraj ρ v0 f divErr η δ₁ δ₂ δ₃ k)
        (f k) (divErr k) (η k) (δ₁ k) (δ₂ k) (δ₃ k) := by rfl

/-- At `ρ = 1` with exact `/ 1`, literal Algorithm 2's relative-error step coincides identically
with `kahanSumStep`. -/
theorem alg2Literal_eq_kahan_of_unit (vt : ℝ × ℝ) (f η δ₁ δ₂ δ₃ : ℝ) :
    alg2LiteralCellStepRound 1 vt f η 0 δ₁ δ₂ δ₃ = kahanSumStep vt f η δ₁ δ₂ δ₃ := by
  rw [alg2LiteralCellStepRound_def, kahanSumStep_def, flDiv_def, flAdd_def, flAdd_def]
  simp [add_comm]

/-- At `ρ = 1` with exact `/ 1` and initial state `v0 = 0`, `n` steps of literal Algorithm 2
coincide identically with `kahanSum`. -/
theorem alg2LiteralRoundTraj_eq_kahan_of_unit :
    ∀ (n : ℕ) (f η δ₁ δ₂ δ₃ : ℕ → ℝ),
      alg2LiteralRoundTraj 1 0 f η (fun _ ↦ 0) δ₁ δ₂ δ₃ n =
        kahanSum (fun i : Fin n ↦ f i.val) (fun i : Fin n ↦ η i.val)
          (fun i : Fin n ↦ δ₁ i.val) (fun i : Fin n ↦ δ₂ i.val) (fun i : Fin n ↦ δ₃ i.val)
  | 0, _, _, _, _, _ => by simp
  | k + 1, f, η, δ₁, δ₂, δ₃ => by
    rw [alg2LiteralRoundTraj_succ, alg2LiteralRoundTraj_eq_kahan_of_unit k,
      alg2Literal_eq_kahan_of_unit, kahanSum_succ]
    rfl

/-- At `ρ = 1`, for `1 ≤ p` and any binary float `f`, the repaired IEEE step agrees identically
with literal Algorithm 2. -/
theorem alg2Repaired_eq_alg2Literal_of_unit {p : ℕ} (hp : 1 ≤ p) (vt : ℝ × ℝ) {f : ℝ}
    (hf : IsBinaryFloat p f) :
    alg2RepairedCellStep p 1 vt f = alg2LiteralCellStep p 1 vt f := by
  rw [alg2RepairedCellStep_def, alg2LiteralCellStep_def, div_one, div_one,
    rnBinade_eq_self_of_isBinaryFloat hp hf,
    rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_rnBinade hp (vt.2 + f)), add_comm f vt.2]

/-- Multi-step agreement of the repaired and literal IEEE trajectories at `ρ = 1`. -/
theorem alg2RepairedTraj_eq_alg2LiteralTraj_of_unit {p : ℕ} (hp : 1 ≤ p) (v0 : ℝ)
    {f : ℕ → ℝ} (hf : ∀ k, IsBinaryFloat p (f k)) :
    ∀ k : ℕ, alg2RepairedTraj p 1 v0 f k = alg2LiteralTraj p 1 v0 f k
  | 0 => rfl
  | k + 1 => by
    rw [alg2RepairedTraj_succ, alg2LiteralTraj_succ,
      alg2RepairedTraj_eq_alg2LiteralTraj_of_unit hp v0 hf k,
      alg2Repaired_eq_alg2Literal_of_unit hp _ (hf k)]

/-- Disproof of Algorithm 2 for non-unit density `ρ = 2` in `fp16`: with normal `fp16` density
`ρ = 2`, initial `V₀ = 1`, and constant normal `fp16` flux `f_k = 1 / 2048`, literal Algorithm 2
traps `V_k = 1` and `t_k ≤ 1 / 2048` for ALL `k : ℕ` (never carrying into `V`), whereas the exact
accumulation `1 + k / 4096` grows linearly without bound and the repaired Algorithm 2 reaches
`(1 + 1 / 1024, 0)` exactly at step `4`. -/
theorem erratum_alg2_rho_two_decay_counterexample :
    let ρ : ℝ := 2
    let v0 : ℝ := 1
    let f : ℕ → ℝ := fun _ ↦ 1 / 2048
    IsFiniteBinaryFloat binary16Format ρ ∧ IsFiniteBinaryFloat binary16Format v0 ∧
      IsFiniteBinaryFloat binary16Format (1 / 2048) ∧
      (∀ k : ℕ, (alg2LiteralTraj 11 ρ v0 f k).1 = 1 ∧
        0 ≤ (alg2LiteralTraj 11 ρ v0 f k).2 ∧ (alg2LiteralTraj 11 ρ v0 f k).2 ≤ 1 / 2048) ∧
      alg2LiteralTraj 11 ρ v0 f 1 = (1, 1 / 4096) ∧
      (alg2LiteralTraj 11 ρ v0 f 4).1 + (alg2LiteralTraj 11 ρ v0 f 4).2 ≤ 1 + 1 / 2048 ∧
      v0 + ∑ i : Fin 4, f i.val / ρ = 1 + 1 / 1024 ∧
      alg2RepairedTraj 11 ρ v0 f 4 = (1 + 1 / 1024, 0) := by
  intro ρ v0 f
  have hρ : IsFiniteBinaryFloat binary16Format ρ :=
    fp16_normal_of 1 1024 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
  have hv0 : IsFiniteBinaryFloat binary16Format v0 :=
    isFiniteBinaryFloat_one (by simp [binary16Format_def])
  have h3_4096 : IsFiniteBinaryFloat binary16Format (3 / 4096 : ℝ) :=
    fp16_normal_of (-11) 1536 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      _ (by norm_num)
  have htrap : ∀ k : ℕ, (alg2LiteralTraj 11 ρ v0 f k).1 = 1 ∧
      0 ≤ (alg2LiteralTraj 11 ρ v0 f k).2 ∧ (alg2LiteralTraj 11 ρ v0 f k).2 ≤ 1 / 2048 := by
    intro k
    induction k with
    | zero => simp [v0]
    | succ k ih =>
      obtain ⟨hV, ht0, ht_le⟩ := ih
      rw [alg2LiteralTraj_succ, alg2LiteralCellStep_def, hV]
      set r1 := rnBinade 11 ((alg2LiteralTraj 11 ρ v0 f k).2 + f k)
      set r2 := rnBinade 11 (r1 / ρ)
      have hr1_nn : 0 ≤ r1 := by
        dsimp [r1, f]; rw [← rnBinade_zero 11]; exact rnBinade_mono (by norm_num) (by linarith)
      have hr1_le : r1 ≤ 1 / 1024 :=
        le_trans (rnBinade_mono (by norm_num) (by dsimp [f]; linarith))
          (rnBinade_eleven_of_fp16 fp16_mem_1024).le
      have hr2_nn : 0 ≤ r2 := by
        dsimp [r2, ρ]; rw [← rnBinade_zero 11]; exact rnBinade_mono (by norm_num) (by linarith)
      have hr2_le : r2 ≤ 1 / 2048 := by
        have hr12 : r1 / ρ ≤ 1 / 2048 := by dsimp [ρ]; linarith
        calc r2 ≤ rnBinade 11 (1 / 2048) := rnBinade_mono (by norm_num) hr12
          _ = 1 / 2048 := rnBinade_eleven_of_fp16 fp16_mem_2048
      have hgrid : rnBinade 11 r2 = r2 :=
        rnBinade_eq_self_of_isBinaryFloat (by norm_num) (isBinaryFloat_rnBinade (by norm_num) _)
      rw [sum3Op_eleven_absorb (rnBinade_eleven_one_add_le hr2_nn hr2_le) hgrid]
      exact ⟨rfl, hr2_nn, hr2_le⟩
  have hlit1 : alg2LiteralTraj 11 ρ v0 f 1 = (1, 1 / 4096) := by
    rw [alg2LiteralTraj_succ, alg2LiteralTraj_zero, alg2LiteralCellStep_def]
    simp only [v0, f, ρ, zero_add, rnBinade_eleven_of_fp16 fp16_mem_2048]
    rw [show (1 / 2048 : ℝ) / 2 = 1 / 4096 by norm_num, rnBinade_eleven_of_fp16 fp16_mem_4096]
    exact sum3Op_eleven_absorb (rnBinade_eleven_one_add_le (by norm_num) (by norm_num))
      (rnBinade_eleven_of_fp16 fp16_mem_4096)
  have hrep1 : alg2RepairedTraj 11 ρ v0 f 1 = (1, 1 / 4096) := by
    rw [alg2RepairedTraj_succ, alg2RepairedTraj_zero, alg2RepairedCellStep_def]
    simp only [v0, f, ρ, add_zero, show (1 / 2048 : ℝ) / 2 = 1 / 4096 by norm_num,
      rnBinade_eleven_of_fp16 fp16_mem_4096]
    exact sum3Op_eleven_absorb (rnBinade_eleven_one_add_le (by norm_num) (by norm_num))
      (rnBinade_eleven_of_fp16 fp16_mem_4096)
  have hrep2 : alg2RepairedTraj 11 ρ v0 f 2 = (1, 1 / 2048) := by
    rw [alg2RepairedTraj_succ, hrep1, alg2RepairedCellStep_def]
    simp only [f, ρ, show (1 / 2048 : ℝ) / 2 = 1 / 4096 by norm_num,
      rnBinade_eleven_of_fp16 fp16_mem_4096, show (1 / 4096 : ℝ) + 1 / 4096 = 1 / 2048 by norm_num,
      rnBinade_eleven_of_fp16 fp16_mem_2048]
    exact sum3Op_eleven_absorb (rnBinade_eleven_one_add_le (by norm_num) (by norm_num))
      (rnBinade_eleven_of_fp16 fp16_mem_2048)
  have hrep3 : alg2RepairedTraj 11 ρ v0 f 3 = (1 + 1 / 1024, -(1 / 4096)) := by
    rw [alg2RepairedTraj_succ, hrep2, alg2RepairedCellStep_def]
    simp only [f, ρ, show (1 / 2048 : ℝ) / 2 = 1 / 4096 by norm_num,
      rnBinade_eleven_of_fp16 fp16_mem_4096, show (1 / 4096 : ℝ) + 1 / 2048 = 3 / 4096 by norm_num,
      rnBinade_eleven_of_fp16 h3_4096]
    have hexact := sum3Op_exact_of_abs_le (by norm_num : 1 ≤ 11) (isBinaryFloat_one (by norm_num))
      (isBinaryFloat_eleven_of_fp16 h3_4096) (by norm_num)
    have hs : (sum3Op 11 1 (3 / 4096)).1 = 1 + 1 / 1024 := by
      rw [sum3Op_fst]
      have hexp : binadeExponent ((1 : ℝ) + 3 / 4096) = 0 := by
        rw [binadeExponent_eq_iff (by norm_num)]; norm_num
      have he10 : (0 + 1 - ((11 : ℕ) : ℤ) : ℤ) = -10 := by norm_num
      rw [rnBinade_of_ne_zero 11 (by norm_num), binadeUlp_of_ne_zero 11 (by norm_num), hexp, he10]
      have hr : roundEven (((1 : ℝ) + 3 / 4096) / (2 : ℝ) ^ (-10 : ℤ)) = 1025 := by
        apply roundEven_eq_of_abs_sub_lt_half; norm_num
      rw [hr]; norm_num
    ext
    · exact hs
    · linarith [hexact.1, hs]
  have hrep4 : alg2RepairedTraj 11 ρ v0 f 4 = (1 + 1 / 1024, 0) := by
    rw [alg2RepairedTraj_succ, hrep3, alg2RepairedCellStep_def]
    simp only [f, ρ, show (1 / 2048 : ℝ) / 2 = 1 / 4096 by norm_num,
      rnBinade_eleven_of_fp16 fp16_mem_4096, show (1 / 4096 : ℝ) + -(1 / 4096) = 0 by norm_num,
      rnBinade_zero]
    exact sum3Op_eleven_absorb
      (by rw [add_zero]; exact rnBinade_eleven_of_fp16 fp16_mem_one_add_1024) (rnBinade_zero 11)
  have hlit4 : (alg2LiteralTraj 11 ρ v0 f 4).1 + (alg2LiteralTraj 11 ρ v0 f 4).2 ≤
      1 + 1 / 2048 := by obtain ⟨h1, _, h2⟩ := htrap 4; linarith
  have hexact4 : v0 + ∑ i : Fin 4, f i.val / ρ = 1 + 1 / 1024 := by
    dsimp [v0, f, ρ]; rw [Fin.sum_univ_four]; norm_num
  exact ⟨hρ, hv0, fp16_mem_2048, htrap, hlit1, hlit4, hexact4, hrep4⟩

/-- Zero-flux geometric decay witness for literal Algorithm 2 at `ρ = 2`: after an initial
sub-half-ULP impulse `f 0 = 1 / 2048` followed by zero forcing `f (k + 1) = 0`, the compensation
stored in `R` decays geometrically as `2 ^ (-11 - (k : ℤ))` while `V` remains frozen at `1`. -/
theorem erratum_alg2_rho_two_zero_flux_decay :
    let ρ : ℝ := 2
    let v0 : ℝ := 1
    let f : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2048 else 0
    ∀ k : ℕ, 1 ≤ k → alg2LiteralTraj 11 ρ v0 f k = (1, (2 : ℝ) ^ (-11 - (k : ℤ))) := by
  intro ρ v0 f k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rw [alg2LiteralTraj_succ, alg2LiteralTraj_zero, alg2LiteralCellStep_def]
      have hf0_val : f 0 = 1 / 2048 := by simp [f]
      rw [hf0_val, zero_add, rnBinade_eleven_of_fp16 fp16_mem_2048,
        show (1 / 2048 : ℝ) / ρ = 1 / 4096 by dsimp [ρ]; norm_num,
        rnBinade_eleven_of_fp16 fp16_mem_4096,
        sum3Op_eleven_absorb (rnBinade_eleven_one_add_le (by norm_num) (by norm_num))
          (rnBinade_eleven_of_fp16 fp16_mem_4096)]
      norm_num
    · rw [alg2LiteralTraj_succ, ih (by omega), alg2LiteralCellStep_def]
      have hfk : f (m + 1) = 0 := by simp [f]
      have hexp_eq : (-11 - ((m + 1 : ℕ) : ℤ)) = (-11 - ((m + 2 : ℕ) : ℤ)) + 1 := by
        push_cast; ring
      have hdiv : (2 : ℝ) ^ (-11 - ((m + 1 : ℕ) : ℤ)) / ρ =
          (2 : ℝ) ^ (-11 - ((m + 2 : ℕ) : ℤ)) := by
        conv_lhs => rw [hexp_eq]
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; dsimp [ρ]; ring
      have hle : (2 : ℝ) ^ (-11 - ((m + 2 : ℕ) : ℤ)) ≤ 1 / 2048 := by
        rw [show (1 / 2048 : ℝ) = (2 : ℝ) ^ (-11 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      rw [hfk, add_zero, rnBinade_zpow_two (by norm_num), hdiv, rnBinade_zpow_two (by norm_num)]
      exact sum3Op_eleven_absorb (rnBinade_eleven_one_add_le (by positivity) hle)
        (rnBinade_zpow_two (by norm_num) _)

private lemma alg2Repaired_half_const_of_absorb {p0 : ℝ}
    (habs : rnBinade 11 (p0 + 1 / 4096) = p0) :
    ∀ k : ℕ, 1 ≤ k →
      alg2RepairedTraj 11 (1 / 2) p0 (fun m ↦ if m = 0 then 1 / 8192 else 0) k =
        (p0, 1 / 4096) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rw [alg2RepairedTraj_succ, alg2RepairedTraj_zero, alg2RepairedCellStep_def]
      simp only [↓reduceIte, show (1 / 8192 : ℝ) / (1 / 2) = 1 / 4096 by norm_num,
        rnBinade_eleven_of_fp16 fp16_mem_4096, add_zero]
      exact sum3Op_eleven_absorb habs (rnBinade_eleven_of_fp16 fp16_mem_4096)
    · rw [alg2RepairedTraj_succ, ih (by omega), alg2RepairedCellStep_def]
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_div, rnBinade_zero, zero_add,
        rnBinade_eleven_of_fp16 fp16_mem_4096]
      exact sum3Op_eleven_absorb habs (rnBinade_eleven_of_fp16 fp16_mem_4096)

/-- Disproof of Algorithm 2 for compressibility `β = 1 / 2` starting at `P₀ = 1`: after a single
initial impulse `f 0 = 1 / 8192` followed by ZERO flux `f (k + 1) = 0`, the exact pressure for all
`k ≥ 1` is `1 + 1 / 4096` (attained exactly by `alg2RepairedTraj`), whereas literal Algorithm 2
spurious-doubles `t` (`1 / 4096 → 1 / 2048 → 1 / 1024`) and corrupts `P` to `1 + 1 / 1024`. -/
theorem erratum_alg2_beta_half_corruption_counterexample :
    let β : ℝ := 1 / 2
    let p0 : ℝ := 1
    let f : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 8192 else 0
    IsFiniteBinaryFloat binary16Format β ∧ IsFiniteBinaryFloat binary16Format p0 ∧
      IsFiniteBinaryFloat binary16Format (f 0) ∧
      alg2LiteralTraj 11 β p0 f 1 = (1, 1 / 4096) ∧
      alg2LiteralTraj 11 β p0 f 2 = (1, 1 / 2048) ∧
      alg2LiteralTraj 11 β p0 f 3 = (1 + 1 / 1024, 0) ∧
      (alg2LiteralTraj 11 β p0 f 3).1 + (alg2LiteralTraj 11 β p0 f 3).2 -
        (p0 + ∑ i : Fin 3, f i.val / β) = 3 / 4096 ∧
      (∀ k : ℕ, 1 ≤ k → alg2RepairedTraj 11 β p0 f k = (1, 1 / 4096)) := by
  intro β p0 f
  have hβ : IsFiniteBinaryFloat binary16Format β :=
    fp16_normal_of (-1) 1024 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
  have hp0 : IsFiniteBinaryFloat binary16Format p0 :=
    isFiniteBinaryFloat_one (by simp [binary16Format_def])
  have hf0 : IsFiniteBinaryFloat binary16Format (f 0) := by simpa [f] using fp16_mem_8192
  have hlit1 : alg2LiteralTraj 11 β p0 f 1 = (1, 1 / 4096) := by
    rw [alg2LiteralTraj_succ, alg2LiteralTraj_zero, alg2LiteralCellStep_def, zero_add,
      show f 0 = 1 / 8192 by simp [f], rnBinade_eleven_of_fp16 fp16_mem_8192,
      show (1 / 8192 : ℝ) / β = 1 / 4096 by dsimp [β]; norm_num,
      rnBinade_eleven_of_fp16 fp16_mem_4096]
    exact sum3Op_eleven_absorb (rnBinade_eleven_one_add_le (by norm_num) (by norm_num))
      (rnBinade_eleven_of_fp16 fp16_mem_4096)
  have hlit2 : alg2LiteralTraj 11 β p0 f 2 = (1, 1 / 2048) := by
    rw [alg2LiteralTraj_succ, hlit1, alg2LiteralCellStep_def, show f 1 = 0 by simp [f], add_zero,
      rnBinade_eleven_of_fp16 fp16_mem_4096,
      show (1 / 4096 : ℝ) / β = 1 / 2048 by dsimp [β]; norm_num,
      rnBinade_eleven_of_fp16 fp16_mem_2048]
    exact sum3Op_eleven_absorb (rnBinade_eleven_one_add_le (by norm_num) (by norm_num))
      (rnBinade_eleven_of_fp16 fp16_mem_2048)
  have hlit3 : alg2LiteralTraj 11 β p0 f 3 = (1 + 1 / 1024, 0) := by
    rw [alg2LiteralTraj_succ, hlit2, alg2LiteralCellStep_def, show f 2 = 0 by simp [f], add_zero,
      rnBinade_eleven_of_fp16 fp16_mem_2048,
      show (1 / 2048 : ℝ) / β = 1 / 1024 by dsimp [β]; norm_num,
      rnBinade_eleven_of_fp16 fp16_mem_1024]
    have hs : rnBinade 11 ((1 : ℝ) + 1 / 1024) = 1 + 1 / 1024 :=
      rnBinade_eleven_of_fp16 fp16_mem_one_add_1024
    ext
    · rw [sum3Op_fst, hs]
    · rw [sum3Op_snd, hs, show (1 : ℝ) + 1 / 1024 - 1 = 1 / 1024 by norm_num,
        rnBinade_eleven_of_fp16 fp16_mem_1024, sub_self, rnBinade_zero]
  have herr : (alg2LiteralTraj 11 β p0 f 3).1 + (alg2LiteralTraj 11 β p0 f 3).2 -
      (p0 + ∑ i : Fin 3, f i.val / β) = 3 / 4096 := by
    rw [hlit3, Fin.sum_univ_three]; simp [p0, f, β]; norm_num
  exact ⟨hβ, hp0, hf0, hlit1, hlit2, hlit3, herr,
    alg2Repaired_half_const_of_absorb (rnBinade_eleven_one_add_le (by norm_num) (by norm_num))⟩

/-- Overflow blowup witness for literal Algorithm 2 at compressibility `β = 1 / 2`: starting from
the finite normal `fp16` state `P₀ = 65504` with initial impulse `f 0 = 1 / 8192` and ZERO flux
`f (k + 1) = 0`, `alg2RepairedTraj` stays exact at `(65504, 1 / 4096)` (both finite `fp16` floats)
forever, whereas literal Algorithm 2 exponentially amplifies `t_k = 2 ^ (k - 1) / 4096` for
`1 ≤ k ≤ 16` and overflows `largestFinite binary16Format = 65504` at step `17` (`P₁₇ = 65536`). -/
theorem erratum_alg2_beta_half_blowup_counterexample :
    let β : ℝ := 1 / 2
    let p0 : ℝ := 65504
    let f : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 8192 else 0
    IsFiniteBinaryFloat binary16Format β ∧ IsFiniteBinaryFloat binary16Format p0 ∧
      IsFiniteBinaryFloat binary16Format (f 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 16 →
        alg2LiteralTraj 11 β p0 f k = (65504, (2 : ℝ) ^ (k - 1 : ℕ) / 4096)) ∧
      (alg2LiteralTraj 11 β p0 f 17).1 = 65536 ∧
      largestFinite binary16Format < (alg2LiteralTraj 11 β p0 f 17).1 ∧
      ¬ IsFiniteBinaryFloat binary16Format (alg2LiteralTraj 11 β p0 f 17).1 ∧
      (∀ k : ℕ, 1 ≤ k →
        alg2RepairedTraj 11 β p0 f k = (65504, 1 / 4096) ∧
          IsFiniteBinaryFloat binary16Format (alg2RepairedTraj 11 β p0 f k).1 ∧
          IsFiniteBinaryFloat binary16Format (alg2RepairedTraj 11 β p0 f k).2) := by
  intro β p0 f
  have hβ : IsFiniteBinaryFloat binary16Format β :=
    fp16_normal_of (-1) 1024 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
  have hp0 : IsFiniteBinaryFloat binary16Format p0 := binary16_max_isFiniteBinaryFloat
  have hf0 : IsFiniteBinaryFloat binary16Format (f 0) := by simpa [f] using fp16_mem_8192
  have hpow_zpow : ∀ n : ℕ, (2 : ℝ) ^ n / 4096 = (2 : ℝ) ^ ((n : ℤ) - 12) := fun n ↦ by
    rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℤ) by norm_num, div_eq_mul_inv,
      ← zpow_neg, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
  have hstep_absorb : ∀ d : ℝ, 0 ≤ d → d < 16 → rnBinade 11 (65504 + d) = 65504 := by
    intro d hd0 hd16
    exact rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp (by norm_num) 15
      (isBinaryFloat_eleven_of_fp16 hp0) (by norm_num) (by norm_num) hd0
      (by rw [show ((15 : ℤ) - (11 : ℕ) : ℤ) = 4 by norm_num, show (2 : ℝ) ^ (4 : ℤ) = 16 by
        norm_num]; exact hd16)
  have htraj : ∀ k : ℕ, 1 ≤ k → k ≤ 16 →
      alg2LiteralTraj 11 β p0 f k = (65504, (2 : ℝ) ^ (k - 1 : ℕ) / 4096) := by
    intro k hk1 hk16
    induction k with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · rw [alg2LiteralTraj_succ, alg2LiteralTraj_zero, alg2LiteralCellStep_def, zero_add,
          show f 0 = 1 / 8192 by simp [f], rnBinade_eleven_of_fp16 fp16_mem_8192,
          show (1 / 8192 : ℝ) / β = 1 / 4096 by dsimp [β]; norm_num,
          rnBinade_eleven_of_fp16 fp16_mem_4096]
        exact sum3Op_eleven_absorb (hstep_absorb (1 / 4096) (by norm_num) (by norm_num))
          (rnBinade_eleven_of_fp16 fp16_mem_4096)
      · rw [alg2LiteralTraj_succ, ih (by omega) (by omega), alg2LiteralCellStep_def]
        simp only [Nat.add_sub_cancel]
        have hfm : f (m + 1) = 0 := by simp [f]
        have hexp_eq : ((m + 1 : ℕ) : ℤ) - 12 = ((m : ℤ) - 12) + 1 := by push_cast; ring
        have hdiv : (2 : ℝ) ^ ((m : ℤ) - 12) / β = (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 12) := by
          conv_rhs => rw [hexp_eq]
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; dsimp [β]; ring
        have hlt16 : (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 12) < 16 :=
          lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
            (by omega : ((m + 1 : ℕ) : ℤ) - 12 < 4)) (by norm_num)
        rw [hfm, add_zero, hpow_zpow, rnBinade_zpow_two (by norm_num), hdiv,
          rnBinade_zpow_two (by norm_num),
          sum3Op_eleven_absorb (hstep_absorb _ (by positivity) hlt16)
            (rnBinade_zpow_two (by norm_num) _), hpow_zpow]
  have h16 := htraj 16 (by norm_num) (by norm_num)
  have h17_fst : (alg2LiteralTraj 11 β p0 f 17).1 = 65536 := by
    rw [alg2LiteralTraj_succ, h16, alg2LiteralCellStep_def]
    have h8 : rnBinade 11 (8 : ℝ) = 8 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, rnBinade_zpow_two (by norm_num)]
    have h16r : rnBinade 11 ((8 : ℝ) / β) = 16 := by
      rw [show (8 : ℝ) / β = 16 by dsimp [β]; norm_num,
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, rnBinade_zpow_two (by norm_num)]
    rw [show f 16 = 0 by simp [f], add_zero, show (2 : ℝ) ^ (16 - 1 : ℕ) / 4096 = 8 by norm_num,
      h8, h16r, sum3Op_fst]
    dsimp only
    have hexp : binadeExponent ((65504 : ℝ) + 16) = 15 := by
      rw [binadeExponent_eq_iff (by norm_num)]; norm_num
    have he5 : (15 + 1 - ((11 : ℕ) : ℤ) : ℤ) = 5 := by norm_num
    rw [rnBinade_of_ne_zero 11 (by norm_num), binadeUlp_of_ne_zero 11 (by norm_num), hexp, he5]
    have hr : roundEven (((65504 : ℝ) + 16) / (2 : ℝ) ^ (5 : ℤ)) = 2048 := by
      apply roundEven_eq_of_even_of_abs_sub_le_half (⟨1024, by ring⟩ : Even (2048 : ℤ)); norm_num
    rw [hr]; norm_num
  have hgt_max : largestFinite binary16Format < (alg2LiteralTraj 11 β p0 f 17).1 := by
    rw [h17_fst, fp16_largestFinite_eq]; norm_num
  have hnot_fp16 : ¬ IsFiniteBinaryFloat binary16Format (alg2LiteralTraj 11 β p0 f 17).1 := fun h ↦
    by linarith [abs_le_largestFinite_of_isFiniteBinaryFloat h, hgt_max,
      le_abs_self (alg2LiteralTraj 11 β p0 f 17).1]
  have hrep : ∀ k : ℕ, 1 ≤ k →
      alg2RepairedTraj 11 β p0 f k = (65504, 1 / 4096) ∧
        IsFiniteBinaryFloat binary16Format (alg2RepairedTraj 11 β p0 f k).1 ∧
        IsFiniteBinaryFloat binary16Format (alg2RepairedTraj 11 β p0 f k).2 := fun k hk ↦ by
    have hval := alg2Repaired_half_const_of_absorb
      (hstep_absorb (1 / 4096) (by norm_num) (by norm_num)) k hk
    exact ⟨hval, by rw [hval]; exact hp0, by rw [hval]; exact fp16_mem_4096⟩
  exact ⟨hβ, hp0, hf0, htraj, h17_fst, hgt_max, hnot_fp16, hrep⟩

private lemma kahanSum_cons_zero (v0 : ℝ) (x η δ₁ δ₂ δ₃ : ℕ → ℝ) :
    ∀ n : ℕ,
      kahanSum (Fin.cons v0 (fun i : Fin n ↦ x i.val))
          (Fin.cons 0 (fun i : Fin n ↦ η i.val))
          (Fin.cons 0 (fun i : Fin n ↦ δ₁ i.val))
          (Fin.cons 0 (fun i : Fin n ↦ δ₂ i.val))
          (Fin.cons 0 (fun i : Fin n ↦ δ₃ i.val)) =
        Nat.rec (v0, 0) (fun k acc ↦ kahanSumStep acc (x k) (η k) (δ₁ k) (δ₂ k) (δ₃ k)) n
  | 0 => by rw [kahanSum_succ, kahanSum_zero]; simp [kahanSumStep_def]
  | m + 1 => by
    have hinit : ∀ (a : ℝ) (g : ℕ → ℝ),
        Fin.init (Fin.cons a (fun i : Fin (m + 1) ↦ g i.val) : Fin (m + 2) → ℝ) =
          Fin.cons a (fun i : Fin m ↦ g i.val) := fun a g ↦ by
      ext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [kahanSum_succ, hinit, hinit, hinit, hinit, hinit, kahanSum_cons_zero v0 x η δ₁ δ₂ δ₃ m]
    rfl

private lemma alg2RepairedRoundTraj_eq_kahan_cons (ρ v0 : ℝ) (f divErr η δ₁ δ₂ δ₃ : ℕ → ℝ) :
    ∀ n : ℕ,
      alg2RepairedRoundTraj ρ v0 f divErr η δ₁ δ₂ δ₃ n =
        kahanSum (Fin.cons v0 (fun i : Fin n ↦ flDiv (f i.val) ρ (divErr i.val)))
          (Fin.cons 0 (fun i : Fin n ↦ η i.val))
          (Fin.cons 0 (fun i : Fin n ↦ δ₁ i.val))
          (Fin.cons 0 (fun i : Fin n ↦ δ₂ i.val))
          (Fin.cons 0 (fun i : Fin n ↦ δ₃ i.val)) := by
  intro n
  rw [kahanSum_cons_zero v0 (fun k ↦ flDiv (f k) ρ (divErr k)) η δ₁ δ₂ δ₃ n]
  induction n with
  | zero => rfl
  | succ k ih => rw [alg2RepairedRoundTraj_succ, alg2RepairedCellStepRound_def, ih]

/-- **Repaired Algorithm 2 Kahan error bound**: for any medium parameter `ρ` (`ρ ≠ 0` in the
intended domain), initial state `v0`, sequence `f`, and horizon `n` with `(n + 1 : ℝ) * u ≤ 1 / 2`,
the repaired relative-error trajectory `(V_n, t_n)` preserves the exact PDE sum `v0 + ∑ f i / ρ`
with first-order error `2 * u * |v0| + 3 * u * ∑ |f i / ρ|` independent of `n`. -/
theorem alg2Repaired_kahan_error_bound (n : ℕ) (ρ v0 : ℝ) (f divErr η δ₁ δ₂ δ₃ : ℕ → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hnu : ((n + 1 : ℕ) : ℝ) * u ≤ 1 / 2)
    (hdiv : ∀ i : Fin n, |divErr i.val| ≤ u) (hη : ∀ i : Fin n, |η i.val| ≤ u)
    (h1 : ∀ i : Fin n, |δ₁ i.val| ≤ u) (h2 : ∀ i : Fin n, |δ₂ i.val| ≤ u)
    (h3 : ∀ i : Fin n, |δ₃ i.val| ≤ u) :
    let sc := alg2RepairedRoundTraj ρ v0 f divErr η δ₁ δ₂ δ₃ n
    |sc.1 + sc.2 - (v0 + ∑ i : Fin n, f i.val / ρ)| ≤
      (2 * u + 96 * ((n + 1 : ℕ) : ℝ) * u ^ 2) * |v0| +
        (3 * u + (2 + 96 * ((n + 1 : ℕ) : ℝ) * (1 + u)) * u ^ 2) *
          ∑ i : Fin n, |f i.val / ρ| := by
  dsimp only
  rw [alg2RepairedRoundTraj_eq_kahan_cons]
  set inc : Fin n → ℝ := fun i ↦ flDiv (f i.val) ρ (divErr i.val)
  have hk := abs_kahanSum_fst_add_snd_sub_sum_le
    (Fin.cons v0 inc) (Fin.cons 0 (fun i : Fin n ↦ η i.val))
    (Fin.cons 0 (fun i : Fin n ↦ δ₁ i.val)) (Fin.cons 0 (fun i : Fin n ↦ δ₂ i.val))
    (Fin.cons 0 (fun i : Fin n ↦ δ₃ i.val)) hu hnu
    (Fin.cases (by simpa using hu) hη) (Fin.cases (by simpa using hu) h1)
    (Fin.cases (by simpa using hu) h2) (Fin.cases (by simpa using hu) h3)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hk
  simp only [Fin.cons_zero, Fin.cons_succ] at hk
  have hinc_err : |∑ i : Fin n, inc i - ∑ i : Fin n, f i.val / ρ| ≤
      u * ∑ i : Fin n, |f i.val / ρ| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ by
      rw [show inc i - f i.val / ρ = (f i.val / ρ) * divErr i.val by
        dsimp [inc]; rw [flDiv_def]; ring, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiv i) (abs_nonneg _))
  have hinc_abs : ∑ i : Fin n, |inc i| ≤ (1 + u) * ∑ i : Fin n, |f i.val / ρ| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (isFloatRound_flDiv (hdiv i)).abs_le
  set sc := kahanSum (Fin.cons v0 inc) (Fin.cons 0 (fun i : Fin n ↦ η i.val))
    (Fin.cons 0 (fun i : Fin n ↦ δ₁ i.val)) (Fin.cons 0 (fun i : Fin n ↦ δ₂ i.val))
    (Fin.cons 0 (fun i : Fin n ↦ δ₃ i.val))
  have htri : |sc.1 + sc.2 - (v0 + ∑ i : Fin n, f i.val / ρ)| ≤
      |sc.1 + sc.2 - (v0 + ∑ i : Fin n, inc i)| +
        |∑ i : Fin n, inc i - ∑ i : Fin n, f i.val / ρ| := by
    simpa [add_sub_add_left_eq_sub] using
      abs_sub_le (sc.1 + sc.2) (v0 + ∑ i : Fin n, inc i) (v0 + ∑ i : Fin n, f i.val / ρ)
  have hmul_le := mul_le_mul_of_nonneg_left (show |v0| + ∑ i : Fin n, |inc i| ≤
      |v0| + (1 + u) * ∑ i : Fin n, |f i.val / ρ| by linarith)
    (by positivity : 0 ≤ 2 * u + 96 * ((n + 1 : ℕ) : ℝ) * u ^ 2)
  have halg : (2 * u + 96 * ((n + 1 : ℕ) : ℝ) * u ^ 2) *
      (|v0| + (1 + u) * ∑ i : Fin n, |f i.val / ρ|) + u * ∑ i : Fin n, |f i.val / ρ| =
      (2 * u + 96 * ((n + 1 : ℕ) : ℝ) * u ^ 2) * |v0| +
        (3 * u + (2 + 96 * ((n + 1 : ℕ) : ℝ) * (1 + u)) * u ^ 2) *
          ∑ i : Fin n, |f i.val / ρ| := by ring
  linarith

private lemma exists_alg2RepairedRound_step (p : ℕ) (ρ : ℝ) (vt : ℝ × ℝ) (f : ℝ) :
    ∃ divErr η δ₁ δ₂ δ₃ : ℝ,
      |divErr| ≤ unitRoundoff p ∧ |η| ≤ unitRoundoff p ∧
        |δ₁| ≤ unitRoundoff p ∧ |δ₂| ≤ unitRoundoff p ∧ |δ₃| ≤ unitRoundoff p ∧
        alg2RepairedCellStep p ρ vt f = alg2RepairedCellStepRound ρ vt f divErr η δ₁ δ₂ δ₃ := by
  obtain ⟨divErr, hdiv, hinc⟩ := (isFloatRound_iff (unitRoundoff p) (f / ρ)
    (rnBinade p (f / ρ))).mp (isFloatRound_rnBinade p (f / ρ))
  obtain ⟨η, hη, hy⟩ := (isFloatRound_iff (unitRoundoff p) (rnBinade p (f / ρ) + vt.2)
    (rnBinade p (rnBinade p (f / ρ) + vt.2))).mp (isFloatRound_rnBinade p _)
  set y := rnBinade p (rnBinade p (f / ρ) + vt.2)
  obtain ⟨δ₁, h1, hs⟩ := (isFloatRound_iff (unitRoundoff p) (vt.1 + y)
    (rnBinade p (vt.1 + y))).mp (isFloatRound_rnBinade p _)
  set s := rnBinade p (vt.1 + y)
  obtain ⟨δ₂, h2, hz⟩ := (isFloatRound_iff (unitRoundoff p) (s - vt.1)
    (rnBinade p (s - vt.1))).mp (isFloatRound_rnBinade p _)
  set z := rnBinade p (s - vt.1)
  obtain ⟨δ₃, h3, ht⟩ := (isFloatRound_iff (unitRoundoff p) (y - z)
    (rnBinade p (y - z))).mp (isFloatRound_rnBinade p _)
  refine ⟨divErr, η, δ₁, δ₂, δ₃, hdiv, hη, h1, h2, h3, ?_⟩
  rw [alg2RepairedCellStep_def, alg2RepairedCellStepRound_def, kahanSumStep_def,
    fast2SumRound_def]
  ext
  · simp only [sum3Op_fst, flAdd_def, flDiv_def, ← hinc, ← hy, ← hs]; rfl
  · simp only [sum3Op_snd, flSub_def, flAdd_def, flDiv_def, ← hinc, ← hy, ← hs, ← hz, ← ht]
    rfl

private lemma alg2RepairedRoundTraj_congr (ρ v0 : ℝ) (f : ℕ → ℝ)
    {divErr divErr' η η' δ₁ δ₁' δ₂ δ₂' δ₃ δ₃' : ℕ → ℝ} :
    ∀ k : ℕ,
      (∀ i < k, divErr i = divErr' i ∧ η i = η' i ∧
        δ₁ i = δ₁' i ∧ δ₂ i = δ₂' i ∧ δ₃ i = δ₃' i) →
      alg2RepairedRoundTraj ρ v0 f divErr η δ₁ δ₂ δ₃ k =
        alg2RepairedRoundTraj ρ v0 f divErr' η' δ₁' δ₂' δ₃' k
  | 0, _ => rfl
  | k + 1, h => by
    obtain ⟨hd, hη, h1, h2, h3⟩ := h k (Nat.lt_succ_self k)
    rw [alg2RepairedRoundTraj_succ, alg2RepairedRoundTraj_succ,
      alg2RepairedRoundTraj_congr ρ v0 f k (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
      hd, hη, h1, h2, h3]

private lemma exists_alg2RepairedRoundTraj_eq (p : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ) :
    ∀ n : ℕ, ∃ divErr η δ₁ δ₂ δ₃ : ℕ → ℝ,
      (∀ i < n, |divErr i| ≤ unitRoundoff p ∧ |η i| ≤ unitRoundoff p ∧
        |δ₁ i| ≤ unitRoundoff p ∧ |δ₂ i| ≤ unitRoundoff p ∧ |δ₃ i| ≤ unitRoundoff p) ∧
      alg2RepairedTraj p ρ v0 f n = alg2RepairedRoundTraj ρ v0 f divErr η δ₁ δ₂ δ₃ n
  | 0 => ⟨0, 0, 0, 0, 0, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi), rfl⟩
  | n + 1 => by
    obtain ⟨divErr, η, δ₁, δ₂, δ₃, hbound, htraj⟩ := exists_alg2RepairedRoundTraj_eq p ρ v0 f n
    obtain ⟨d, e, s1, s2, s3, hd, he, hs1, hs2, hs3, hstep⟩ :=
      exists_alg2RepairedRound_step p ρ (alg2RepairedTraj p ρ v0 f n) (f n)
    let upd : (ℕ → ℝ) → ℝ → ℕ → ℝ := fun g v i ↦ if i = n then v else g i
    refine ⟨upd divErr d, upd η e, upd δ₁ s1, upd δ₂ s2, upd δ₃ s3, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · simp only [upd, Nat.ne_of_lt hlt, ↓reduceIte]; exact hbound i hlt
      · simp [upd, hd, he, hs1, hs2, hs3]
    · have hcongr : alg2RepairedRoundTraj ρ v0 f divErr η δ₁ δ₂ δ₃ n =
          alg2RepairedRoundTraj ρ v0 f (upd divErr d) (upd η e)
            (upd δ₁ s1) (upd δ₂ s2) (upd δ₃ s3) n :=
        alg2RepairedRoundTraj_congr ρ v0 f n (fun i hi ↦ by simp [upd, Nat.ne_of_lt hi])
      rw [alg2RepairedTraj_succ, alg2RepairedRoundTraj_succ, hstep, htraj, hcongr]
      simp [alg2RepairedCellStepRound_def, upd]

/-- **IEEE-754 Goldberg bound for the repaired Algorithm 2 trajectory**: in radix-2 precision-`p`
arithmetic (`rnBinade p`), whenever `(n + 1 : ℝ) * unitRoundoff p ≤ 1 / 2`, the repaired
trajectory `alg2RepairedTraj p ρ v0 f n` satisfies the `O(u + n u^2)` Kahan forward error bound
relative to the exact PDE update `v0 + ∑ i : Fin n, f i / ρ` for any nonzero `ρ`. -/
theorem alg2RepairedTraj_ieee_error_bound (p n : ℕ) (ρ v0 : ℝ) (f : ℕ → ℝ)
    (hnu : ((n + 1 : ℕ) : ℝ) * unitRoundoff p ≤ 1 / 2) :
    let sc := alg2RepairedTraj p ρ v0 f n
    |sc.1 + sc.2 - (v0 + ∑ i : Fin n, f i.val / ρ)| ≤
      (2 * unitRoundoff p + 96 * ((n + 1 : ℕ) : ℝ) * unitRoundoff p ^ 2) * |v0| +
        (3 * unitRoundoff p +
          (2 + 96 * ((n + 1 : ℕ) : ℝ) * (1 + unitRoundoff p)) * unitRoundoff p ^ 2) *
          ∑ i : Fin n, |f i.val / ρ| := by
  dsimp only
  obtain ⟨divErr, η, δ₁, δ₂, δ₃, hbound, htraj⟩ := exists_alg2RepairedRoundTraj_eq p ρ v0 f n
  rw [htraj]
  exact alg2Repaired_kahan_error_bound n ρ v0 f divErr η δ₁ δ₂ δ₃ (unitRoundoff_pos p).le hnu
    (fun i ↦ (hbound i.val i.isLt).1) (fun i ↦ (hbound i.val i.isLt).2.1)
    (fun i ↦ (hbound i.val i.isLt).2.2.1) (fun i ↦ (hbound i.val i.isLt).2.2.2.1)
    (fun i ↦ (hbound i.val i.isLt).2.2.2.2)

end AcousticUpdateAlgorithms

/-! ### 5. Appendix B: Inner-Product Error Separation and Mixed-Precision Promotion -/

section AppendixBPromotion

/-- Partial inner-product sequence computed by rounding each product `x k * y k` with error
`ε k` and adding left-to-right with addition rounding error `δ (k + 1)`. -/
noncomputable def innerProductPartial {n : ℕ} (x y ε δ : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  Nat.rec (flMul (x 0) (y 0) (ε 0))
    (fun m acc ↦
      if hm : m + 1 < n + 1 then
        flAdd acc (flMul (x ⟨m + 1, hm⟩) (y ⟨m + 1, hm⟩) (ε ⟨m + 1, hm⟩)) (δ ⟨m + 1, hm⟩)
      else acc)
    k.val

/-- Base evaluation of `innerProductPartial` at index `0`. -/
@[simp, grind =] theorem innerProductPartial_zero {n : ℕ} (x y ε δ : Fin (n + 1) → ℝ) :
    innerProductPartial x y ε δ 0 = flMul (x 0) (y 0) (ε 0) := by
  simp [innerProductPartial]

/-- Recursive evaluation step of `innerProductPartial` at index `k + 1`. -/
theorem innerProductPartial_succ {n k : ℕ} (hk : k + 1 < n + 1)
    (x y ε δ : Fin (n + 1) → ℝ) :
    innerProductPartial x y ε δ ⟨k + 1, hk⟩ =
      flAdd (innerProductPartial x y ε δ ⟨k, Nat.lt_of_succ_lt hk⟩)
        (flMul (x ⟨k + 1, hk⟩) (y ⟨k + 1, hk⟩) (ε ⟨k + 1, hk⟩)) (δ ⟨k + 1, hk⟩) := by
  simp [innerProductPartial, hk]

private lemma innerProductPartial_prefix {n : ℕ} (x y ε δ : Fin (n + 2) → ℝ) :
    ∀ (k : ℕ) (hk : k < n + 1),
      innerProductPartial x y ε δ ⟨k, Nat.lt_succ_of_lt hk⟩ =
        innerProductPartial (Fin.init x) (Fin.init y) (Fin.init ε) (Fin.init δ) ⟨k, hk⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [innerProductPartial_succ (Nat.lt_succ_of_lt hk), innerProductPartial_succ hk,
      innerProductPartial_prefix x y ε δ k (Nat.lt_of_succ_lt hk)]
    rfl

/-- Exact identification of the final partial inner product
`innerProductPartial x y ε δ (Fin.last n)` with `FloatingPoint.flDot x y ε δ`. -/
theorem innerProductPartial_last_eq_flDot :
    ∀ {n : ℕ} (x y ε δ : Fin (n + 1) → ℝ),
      innerProductPartial x y ε δ (Fin.last n) = flDot x y ε δ
  | 0, x, y, ε, δ => by
    rw [Fin.last_zero, innerProductPartial_zero, flMul_def, flDot_def, flSum_one]
  | m + 1, x, y, ε, δ => by
    have ih := innerProductPartial_last_eq_flDot (Fin.init x) (Fin.init y)
      (Fin.init ε) (Fin.init δ)
    have hpref := innerProductPartial_prefix x y ε δ m (Nat.lt_succ_self m)
    rw [Fin.last, innerProductPartial_succ (Nat.lt_succ_self (m + 1)),
      flDot_def, flSum_succ_succ, flAdd_def, flMul_def, hpref]
    change (innerProductPartial (Fin.init x) (Fin.init y) (Fin.init ε) (Fin.init δ)
        (Fin.last m) +
        x (Fin.last (m + 1)) * y (Fin.last (m + 1)) * (1 + ε (Fin.last (m + 1)))) *
        (1 + δ (Fin.last (m + 1))) =
      (flSum (fun i ↦ Fin.init x i * Fin.init y i * (1 + Fin.init ε i)) (Fin.init δ) +
        x (Fin.last (m + 1)) * y (Fin.last (m + 1)) * (1 + ε (Fin.last (m + 1)))) *
        (1 + δ (Fin.last (m + 1)))
    rw [ih, flDot_def]

/-- Exact algebraic expansion of `flDot` separating multiplication errors `ε k` from compounding
addition errors `δ i`: both `k = 0` and `k = 1` carry the full product `∏_{i=1}^n (1 + δ_i)`,
while each `k ≥ 1` carries `∏_{i=k}^n (1 + δ_i)`. -/
theorem appendixB_inner_product_outcome :
    ∀ {n : ℕ} (x y ε δ : Fin (n + 1) → ℝ),
      flDot x y ε δ =
        ∑ k : Fin (n + 1), x k * y k * (1 + ε k) *
          ∏ i ∈ Finset.Icc (max 1 k.val) n,
            (1 + if h : i ≤ n then δ ⟨i, Nat.lt_succ_of_le h⟩ else 0)
  | 0, x, y, ε, δ => by rw [Fin.sum_univ_one, flDot_def, flSum_one]; simp
  | m + 1, x, y, ε, δ => by
    have ih := appendixB_inner_product_outcome (Fin.init x) (Fin.init y)
      (Fin.init ε) (Fin.init δ)
    rw [flDot_def, flSum_succ_succ]
    have hinit_sum :
        flSum (Fin.init fun i ↦ x i * y i * (1 + ε i)) (Fin.init δ) =
          flDot (Fin.init x) (Fin.init y) (Fin.init ε) (Fin.init δ) := by
      rw [flDot_def]; rfl
    rw [hinit_sum, ih, add_mul, Finset.sum_mul]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast_term :
        x (Fin.last (m + 1)) * y (Fin.last (m + 1)) * (1 + ε (Fin.last (m + 1))) *
            (1 + δ (Fin.last (m + 1))) =
          x (Fin.last (m + 1)) * y (Fin.last (m + 1)) * (1 + ε (Fin.last (m + 1))) *
            ∏ i ∈ Finset.Icc (max 1 (Fin.last (m + 1)).val) (m + 1),
              (1 + if h : i ≤ m + 1 then δ ⟨i, Nat.lt_succ_of_le h⟩ else 0) := by
      have hmax : max 1 (Fin.last (m + 1)).val = m + 1 := by simp
      rw [hmax, Finset.Icc_self, Finset.prod_singleton]; simp [Fin.last]
    have hcast_terms :
        ∑ k : Fin (m + 1),
            (Fin.init x k * Fin.init y k * (1 + Fin.init ε k) *
              ∏ i ∈ Finset.Icc (max 1 k.val) m,
                (1 + if h : i ≤ m then Fin.init δ ⟨i, Nat.lt_succ_of_le h⟩ else 0)) *
              (1 + δ (Fin.last (m + 1))) =
          ∑ k : Fin (m + 1),
            x k.castSucc * y k.castSucc * (1 + ε k.castSucc) *
              ∏ i ∈ Finset.Icc (max 1 k.castSucc.val) (m + 1),
                (1 + if h : i ≤ m + 1 then δ ⟨i, Nat.lt_succ_of_le h⟩ else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hIcc : Finset.Icc (max 1 k.val) (m + 1) =
          insert (m + 1) (Finset.Icc (max 1 k.val) m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hprod_eq :
          ∏ i ∈ Finset.Icc (max 1 k.val) m,
              (1 + if h : i ≤ m then Fin.init δ ⟨i, Nat.lt_succ_of_le h⟩ else 0) =
            ∏ i ∈ Finset.Icc (max 1 k.val) m,
              (1 + if h : i ≤ m + 1 then δ ⟨i, Nat.lt_succ_of_le h⟩ else 0) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have him : i ≤ m := (Finset.mem_Icc.mp hi).2
          have him1 : i ≤ m + 1 := Nat.le_succ_of_le him
          simp only [him, him1, ↓reduceDIte]; rfl
      have hval_cast : k.castSucc.val = k.val := rfl
      rw [hval_cast, hIcc, Finset.prod_insert (by simp)]
      have hle : m + 1 ≤ m + 1 := le_rfl
      simp only [hle, ↓reduceDIte, ← hprod_eq]
      have hlast_eq : (⟨m + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
      rw [hlast_eq]
      change Fin.init x k * Fin.init y k * (1 + Fin.init ε k) * _ * _ =
        x k.castSucc * y k.castSucc * (1 + ε k.castSucc) * _
      have hx_c : Fin.init x k = x k.castSucc := rfl
      have hy_c : Fin.init y k = y k.castSucc := rfl
      have hε_c : Fin.init ε k = ε k.castSucc := rfl
      rw [hx_c, hy_c, hε_c]; ring
    rw [hcast_terms, hlast_term]

/-- Separation of multiplicative and additive rounding errors in `flDot`: if `|ε k| ≤ u_mul` and
`|δ k| ≤ u_add`, then
`|flDot x y ε δ - ∑ k, x k * y k| ≤ ((1 + u_add)^n * u_mul + ((1 + u_add)^n - 1)) * ∑ |x k||y k|`.
-/
theorem appendixB_mul_vs_add_error_decomp {n : ℕ} (x y ε δ : Fin (n + 1) → ℝ)
    {u_mul u_add : ℝ} (hu_mul : 0 ≤ u_mul) (hu_add : 0 ≤ u_add)
    (hε : ∀ k, |ε k| ≤ u_mul) (hδ : ∀ k, |δ k| ≤ u_add) :
    |flDot x y ε δ - ∑ k : Fin (n + 1), x k * y k| ≤
      (1 + u_add) ^ n * u_mul * ∑ k : Fin (n + 1), |x k| * |y k| +
        ((1 + u_add) ^ n - 1) * ∑ k : Fin (n + 1), |x k| * |y k| := by
  rw [appendixB_inner_product_outcome, ← Finset.sum_sub_distrib]
  set δnat : ℕ → ℝ := fun i ↦ if h : i ≤ n then δ ⟨i, Nat.lt_succ_of_le h⟩ else 0
  have hδnat : ∀ i, |δnat i| ≤ u_add := fun i ↦ by
    dsimp [δnat]; split_ifs with hi
    · exact hδ _
    · simpa using hu_add
  have h1u : 1 ≤ 1 + u_add := by linarith
  have hterm : ∀ k : Fin (n + 1),
      |x k * y k * (1 + ε k) * ∏ i ∈ Finset.Icc (max 1 k.val) n, (1 + δnat i) - x k * y k| ≤
        ((1 + u_add) ^ n * u_mul + ((1 + u_add) ^ n - 1)) * (|x k| * |y k|) := by
    intro k
    set S := Finset.Icc (max 1 k.val) n
    set P := ∏ i ∈ S, (1 + δnat i)
    have hcard : S.card ≤ n := by
      have hsub : S ⊆ Finset.Icc 1 n := fun i hi ↦ by
        simp only [S, Finset.mem_Icc] at hi ⊢; exact ⟨le_trans (le_max_left 1 k.val) hi.1, hi.2⟩
      simpa using le_trans (Finset.card_le_card hsub) (by simp)
    have hP_abs : |P| ≤ (1 + u_add) ^ n :=
      le_trans (abs_prod_one_add_le S δnat hu_add (fun i _ ↦ hδnat i))
        (pow_le_pow_right₀ h1u hcard)
    have hP_sub : |P - 1| ≤ (1 + u_add) ^ n - 1 :=
      le_trans (abs_prod_one_add_sub_one_le S δnat hu_add (fun i _ ↦ hδnat i))
        (sub_le_sub_right (pow_le_pow_right₀ h1u hcard) 1)
    calc |x k * y k * (1 + ε k) * P - x k * y k|
        = |x k * y k * (ε k * P) + x k * y k * (P - 1)| := by ring_nf
      _ ≤ |x k * y k * (ε k * P)| + |x k * y k * (P - 1)| := abs_add_le _ _
      _ = (|x k| * |y k|) * (|ε k| * |P|) + (|x k| * |y k|) * |P - 1| := by simp only [abs_mul]
      _ ≤ (|x k| * |y k|) * (u_mul * (1 + u_add) ^ n) +
            (|x k| * |y k|) * ((1 + u_add) ^ n - 1) := by
          have h1 : |ε k| * |P| ≤ u_mul * (1 + u_add) ^ n :=
            mul_le_mul (hε k) hP_abs (abs_nonneg P) hu_mul
          have ha := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |x k| * |y k|)
          have hb := mul_le_mul_of_nonneg_left hP_sub (by positivity : 0 ≤ |x k| * |y k|)
          linarith
      _ = ((1 + u_add) ^ n * u_mul + ((1 + u_add) ^ n - 1)) * (|x k| * |y k|) := by ring
  calc |∑ k : Fin (n + 1),
        (x k * y k * (1 + ε k) * ∏ i ∈ Finset.Icc (max 1 k.val) n, (1 + δnat i) - x k * y k)|
      ≤ ∑ k : Fin (n + 1),
          |x k * y k * (1 + ε k) * ∏ i ∈ Finset.Icc (max 1 k.val) n, (1 + δnat i) - x k * y k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n + 1),
          ((1 + u_add) ^ n * u_mul + ((1 + u_add) ^ n - 1)) * (|x k| * |y k|) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (1 + u_add) ^ n * u_mul * ∑ k : Fin (n + 1), |x k| * |y k| +
          ((1 + u_add) ^ n - 1) * ∑ k : Fin (n + 1), |x k| * |y k| := by
        rw [← Finset.mul_sum]; ring

/-- Unit roundoff `2 ^ (-53)` of IEEE-754 `binary64` (`fp64`). -/
noncomputable def fp64UnitRoundoff : ℝ := formatUnitRoundoff binary64Format

/-- Definitional expansion of `fp64UnitRoundoff`. -/
theorem fp64UnitRoundoff_def : fp64UnitRoundoff = formatUnitRoundoff binary64Format := by rfl

/-- Exact value `fp64UnitRoundoff = 2 ^ (-53 : ℤ)`. -/
theorem fp64UnitRoundoff_eq : fp64UnitRoundoff = (2 : ℝ) ^ (-53 : ℤ) := by
  rw [fp64UnitRoundoff_def, formatUnitRoundoff_def, unitRoundoff_def, binary64Format_def,
    BinaryFormat.precision_def]
  norm_num

private lemma flDot_basis_zero : ∀ {n : ℕ} (δ : Fin (n + 1) → ℝ),
    flDot (fun k : Fin (n + 1) ↦ if k.val = 0 then (1 : ℝ) else 0)
      (fun k : Fin (n + 1) ↦ if k.val = 0 then (1 : ℝ) else 0) 0 δ =
      ∏ i ∈ Finset.Icc 1 n, (1 + if h : i ≤ n then δ ⟨i, Nat.lt_succ_of_le h⟩ else 0) := by
  intro n δ; rw [appendixB_inner_product_outcome, Fin.sum_univ_succ]; simp

/-- **Appendix B mixed-precision vs compensated-summation comparison**:
1. Promoting multiplications to `fp64` (`u_mul = fp64UnitRoundoff`) while retaining additions in
   `fp16` (`u_add = fp16UnitRoundoff`) shrinks the multiplication error to
   `(1 + fp16UnitRoundoff) ^ n * fp64UnitRoundoff`, yet leaves the full compounding addition error
   `((1 + fp16UnitRoundoff) ^ n - 1) ≥ n * fp16UnitRoundoff` (already `> 1 / 4` at `n = 1000`,
   witnessed even with exact `fp64` multiplications).
2. By contrast, Kahan compensated summation of `fp16` products (with no `fp64` promotion)
   suppresses the first-order error to `3 * fp16UnitRoundoff` independent of `n` (total bound
   `< 1 / 32` at `n = 1000`). -/
theorem appendixB_fp64_mul_fp16_add_vs_kahan {n : ℕ} (hn : n + 1 ≤ 1024)
    (x y : Fin (n + 1) → ℝ) (ε64 ε16 δ η δ₁ δ₂ δ₃ : Fin (n + 1) → ℝ)
    (hε64 : ∀ k, |ε64 k| ≤ fp64UnitRoundoff) (hε16 : ∀ k, |ε16 k| ≤ fp16UnitRoundoff)
    (hδ : ∀ k, |δ k| ≤ fp16UnitRoundoff) (hη : ∀ k, |η k| ≤ fp16UnitRoundoff)
    (h1 : ∀ k, |δ₁ k| ≤ fp16UnitRoundoff) (h2 : ∀ k, |δ₂ k| ≤ fp16UnitRoundoff)
    (h3 : ∀ k, |δ₃ k| ≤ fp16UnitRoundoff) :
    |flDot x y ε64 δ - ∑ k : Fin (n + 1), x k * y k| ≤
        ((1 + fp16UnitRoundoff) ^ n * fp64UnitRoundoff +
          ((1 + fp16UnitRoundoff) ^ n - 1)) * ∑ k : Fin (n + 1), |x k| * |y k| ∧
      |(kahanSum (fun k ↦ flMul (x k) (y k) (ε16 k)) η δ₁ δ₂ δ₃).1 +
          (kahanSum (fun k ↦ flMul (x k) (y k) (ε16 k)) η δ₁ δ₂ δ₃).2 -
          ∑ k : Fin (n + 1), x k * y k| ≤
        (3 * fp16UnitRoundoff +
          (2 + 96 * ((n + 1 : ℕ) : ℝ) * (1 + fp16UnitRoundoff)) * fp16UnitRoundoff ^ 2) *
          ∑ k : Fin (n + 1), |x k| * |y k| ∧
      (∃ xw yw εw δw : Fin (n + 1) → ℝ,
        (∀ k, |εw k| ≤ fp64UnitRoundoff) ∧ (∀ k, |δw k| ≤ fp16UnitRoundoff) ∧
        ∑ k : Fin (n + 1), |xw k| * |yw k| = 1 ∧
        (n : ℝ) * fp16UnitRoundoff ≤ |flDot xw yw εw δw - ∑ k : Fin (n + 1), xw k * yw k|) ∧
      (n = 1000 →
        (3 * fp16UnitRoundoff +
          (2 + 96 * ((n + 1 : ℕ) : ℝ) * (1 + fp16UnitRoundoff)) * fp16UnitRoundoff ^ 2) <
          1 / 32 ∧ 1 / 4 < (n : ℝ) * fp16UnitRoundoff) := by
  have hu64 : 0 ≤ fp64UnitRoundoff := by rw [fp64UnitRoundoff_eq]; positivity
  have hu16 : 0 ≤ fp16UnitRoundoff := by rw [fp16UnitRoundoff_eq]; norm_num
  have hnaive : |flDot x y ε64 δ - ∑ k : Fin (n + 1), x k * y k| ≤
      ((1 + fp16UnitRoundoff) ^ n * fp64UnitRoundoff +
        ((1 + fp16UnitRoundoff) ^ n - 1)) * ∑ k : Fin (n + 1), |x k| * |y k| := by
    linarith [appendixB_mul_vs_add_error_decomp x y ε64 δ hu64 hu16 hε64 hδ]
  set p : Fin (n + 1) → ℝ := fun k ↦ flMul (x k) (y k) (ε16 k)
  have hkahan_p := fp16_kahanSum_error_bound hn p η δ₁ δ₂ δ₃ hη h1 h2 h3
  have hp_abs : ∑ k : Fin (n + 1), |p k| ≤
      (1 + fp16UnitRoundoff) * ∑ k : Fin (n + 1), |x k| * |y k| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ by
      simpa only [p, abs_mul] using (isFloatRound_flMul (hε16 k)).abs_le
  have hp_err : |∑ k : Fin (n + 1), p k - ∑ k : Fin (n + 1), x k * y k| ≤
      fp16UnitRoundoff * ∑ k : Fin (n + 1), |x k| * |y k| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ by
      simpa only [p, abs_mul] using (isFloatRound_flMul (hε16 k)).abs_sub_le)
  have hkahan_tri : |(kahanSum p η δ₁ δ₂ δ₃).1 + (kahanSum p η δ₁ δ₂ δ₃).2 -
      ∑ k : Fin (n + 1), x k * y k| ≤
      |(kahanSum p η δ₁ δ₂ δ₃).1 + (kahanSum p η δ₁ δ₂ δ₃).2 - ∑ k : Fin (n + 1), p k| +
        |∑ k : Fin (n + 1), p k - ∑ k : Fin (n + 1), x k * y k| := abs_sub_le _ _ _
  have hk_scaled := mul_le_mul_of_nonneg_left hp_abs
    (by positivity : 0 ≤ 2 * fp16UnitRoundoff + 96 * ((n + 1 : ℕ) : ℝ) * fp16UnitRoundoff ^ 2)
  have halg : (2 * fp16UnitRoundoff + 96 * ((n + 1 : ℕ) : ℝ) * fp16UnitRoundoff ^ 2) *
      ((1 + fp16UnitRoundoff) * ∑ k : Fin (n + 1), |x k| * |y k|) +
      fp16UnitRoundoff * ∑ k : Fin (n + 1), |x k| * |y k| =
      (3 * fp16UnitRoundoff +
        (2 + 96 * ((n + 1 : ℕ) : ℝ) * (1 + fp16UnitRoundoff)) * fp16UnitRoundoff ^ 2) *
        ∑ k : Fin (n + 1), |x k| * |y k| := by ring
  have hkahan : |(kahanSum p η δ₁ δ₂ δ₃).1 + (kahanSum p η δ₁ δ₂ δ₃).2 -
      ∑ k : Fin (n + 1), x k * y k| ≤
      (3 * fp16UnitRoundoff +
        (2 + 96 * ((n + 1 : ℕ) : ℝ) * (1 + fp16UnitRoundoff)) * fp16UnitRoundoff ^ 2) *
        ∑ k : Fin (n + 1), |x k| * |y k| := by linarith
  have hwitness : ∃ xw yw εw δw : Fin (n + 1) → ℝ,
      (∀ k, |εw k| ≤ fp64UnitRoundoff) ∧ (∀ k, |δw k| ≤ fp16UnitRoundoff) ∧
      ∑ k : Fin (n + 1), |xw k| * |yw k| = 1 ∧
      (n : ℝ) * fp16UnitRoundoff ≤ |flDot xw yw εw δw - ∑ k : Fin (n + 1), xw k * yw k| := by
    let xw : Fin (n + 1) → ℝ := fun k ↦ if k.val = 0 then 1 else 0
    let δw : Fin (n + 1) → ℝ := fun _ ↦ fp16UnitRoundoff
    refine ⟨xw, xw, 0, δw, fun _ ↦ by simpa using hu64, fun _ ↦ by rw [abs_of_nonneg hu16],
      by rw [Fin.sum_univ_succ]; simp [xw], ?_⟩
    have hsum_exact : ∑ k : Fin (n + 1), xw k * xw k = 1 := by rw [Fin.sum_univ_succ]; simp [xw]
    have hdot : flDot xw xw 0 δw = (1 + fp16UnitRoundoff) ^ n := by
      rw [flDot_basis_zero δw]
      have hprod : ∏ i ∈ Finset.Icc 1 n,
          (1 + if h : i ≤ n then δw ⟨i, Nat.lt_succ_of_le h⟩ else 0) =
          ∏ _i ∈ Finset.Icc 1 n, (1 + fp16UnitRoundoff) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_Icc.mp hi).2]; rfl
      rw [hprod, Finset.prod_const, Nat.card_Icc]; simp
    have hge : (n : ℝ) * fp16UnitRoundoff ≤ (1 + fp16UnitRoundoff) ^ n - 1 := by
      rw [one_add_pow_sub_one_eq_add_binomQuadRem]; linarith [binomQuadRem_nonneg n hu16]
    rw [hdot, hsum_exact, abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith)))]; exact hge
  refine ⟨hnaive, hkahan, hwitness, ?_⟩
  rintro rfl; rw [fp16UnitRoundoff_eq]; norm_num

end AppendixBPromotion

end Papers.arxiv_2310_00236
