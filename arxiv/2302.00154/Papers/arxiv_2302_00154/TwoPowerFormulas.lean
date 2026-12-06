module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armengol Gasull, Florian Luca, Juan L.
   Varona, "Three essays on Machin's type formulas", arXiv:2302.00154 (v2),
   https://arxiv.org/abs/2302.00154, DOI: https://doi.org/10.1016/j.indag.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00154.TwoPowerPairs
public import Papers.arxiv_2302_00154.MachinExamples

import Mathlib.RingTheory.Int.Basic

/-!
# Classification of Machin Formulas with Powers of Two and Størmer's Unit-Fraction Corollary

Formalizes Section 2 (`\label{sec:powers2}`, `\label{eq:0}`, `\label{theo:power2}`, Remark
lines 269–272) and Størmer's unit-fraction classification in Section 1 (`\label{eq:1/mk}`,
lines 174–182) of Gasull, Luca, and Varona, *Three essays on Machin's type formulas*
(`arXiv:2302.00154v2`), under standard Lean axioms together with
`LehmerSequence.biluHanrotVoutier_ge_five` (via `LucasSequence.biluHanrotVoutier_defective` and
`Nat.sq_add_two_pow_two_mul_ne_pow_of_mod_four_eq_three` in
`PaperLib.NumberTheory.Diophantine.TwoPowerShift`):
`twoPowerMachinSporadic`, `twoPowerMachinFamilyOne`, `twoPowerMachinFamilyTwo`,
`IsTwoPowerMachinQuadruple`, Remark evaluations at `a₂ = 0`, soundness, weight uniqueness
(`eq_of_arctan_combo_eq_pi_div_four`), the complete `\label{theo:power2}` equivalences
(`two_power_machin_eq_pi_div_four_iff`, `rat_mul_arctan_twoPowerShift_eq_pi_div_four_iff`,
`not_rat_mul_arctan_self_eq_pi_div_four`), and Størmer's unit-fraction classification
(`stormer_two_term_unit_fraction_lt_iff`, `stormer_two_term_unit_fraction_iff`).
-/

public section

namespace Papers.arxiv_2302_00154

open Real

/-! ### 1. Sporadic Quadruples, Parametric Families, and Boundary Remark -/

/-- Set of the ten sporadic rational quadruples `(x₁, z₁, x₂, z₂)` solving
`x₁ * arctan z₁ + x₂ * arctan z₂ = π / 4` with `0 < z₁ < z₂ < 1` of dyadic-shift form. -/
def twoPowerMachinSporadic : Set (ℚ × ℚ × ℚ × ℚ) :=
  {(-1, 1 / 239, 4, 1 / 5), (-1, 1 / 7, 2, 1 / 2), (-1, 2 / 11, 3 / 2, 3 / 4),
   (-1, 2 / 11, 3, 1 / 3), (1 / 3, 1 / 239, 4 / 3, 2 / 3), (1 / 2, 2 / 11, 3 / 2, 1 / 2),
   (1, 1 / 41, 2, 2 / 5), (1, 1 / 7, 2, 1 / 3), (1, 1 / 2, 1 / 2, 3 / 4), (3, 1 / 7, 2, 2 / 11)}

/-- Explicit set-literal equation for `twoPowerMachinSporadic`. -/
theorem twoPowerMachinSporadic_def :
    twoPowerMachinSporadic =
      {(-1, 1 / 239, 4, 1 / 5), (-1, 1 / 7, 2, 1 / 2), (-1, 2 / 11, 3 / 2, 3 / 4),
       (-1, 2 / 11, 3, 1 / 3), (1 / 3, 1 / 239, 4 / 3, 2 / 3), (1 / 2, 2 / 11, 3 / 2, 1 / 2),
       (1, 1 / 41, 2, 2 / 5), (1, 1 / 7, 2, 1 / 3), (1, 1 / 2, 1 / 2, 3 / 4),
       (3, 1 / 7, 2, 2 / 11)} := by rfl

/-- Membership characterization for `twoPowerMachinSporadic`. -/
@[simp, grind =]
theorem mem_twoPowerMachinSporadic_iff {q : ℚ × ℚ × ℚ × ℚ} :
    q ∈ twoPowerMachinSporadic ↔
      q = (-1, 1 / 239, 4, 1 / 5) ∨ q = (-1, 1 / 7, 2, 1 / 2) ∨
      q = (-1, 2 / 11, 3 / 2, 3 / 4) ∨ q = (-1, 2 / 11, 3, 1 / 3) ∨
      q = (1 / 3, 1 / 239, 4 / 3, 2 / 3) ∨ q = (1 / 2, 2 / 11, 3 / 2, 1 / 2) ∨
      q = (1, 1 / 41, 2, 2 / 5) ∨ q = (1, 1 / 7, 2, 1 / 3) ∨
      q = (1, 1 / 2, 1 / 2, 3 / 4) ∨ q = (3, 1 / 7, 2, 2 / 11) := by
  rw [twoPowerMachinSporadic_def]; simp

/-- First parametric family `(1, 1 / (2 ^ (a₂ + 1) + 1), 1, 2 ^ a₂ / (2 ^ a₂ + 1))` of two-term
powers-of-two Machin-like formulas. -/
def twoPowerMachinFamilyOne (a₂ : ℕ) : ℚ × ℚ × ℚ × ℚ :=
  (1, 1 / (2 ^ (a₂ + 1) + 1), 1, 2 ^ a₂ / (2 ^ a₂ + 1))

/-- Function-level definitional equation for `twoPowerMachinFamilyOne`. -/
theorem twoPowerMachinFamilyOne_def :
    twoPowerMachinFamilyOne = fun a₂ : ℕ ↦ (1, 1 / (2 ^ (a₂ + 1) + 1), 1, 2 ^ a₂ / (2 ^ a₂ + 1)) :=
  by rfl

/-- Pointwise evaluation formula for `twoPowerMachinFamilyOne`. -/
@[simp, grind =]
theorem twoPowerMachinFamilyOne_apply (a₂ : ℕ) :
    twoPowerMachinFamilyOne a₂ = (1, 1 / (2 ^ (a₂ + 1) + 1), 1, 2 ^ a₂ / (2 ^ a₂ + 1)) := by rfl

/-- Second parametric family `(1, 1 / (2 ^ (a₂ + 1) - 1), 1, (2 ^ a₂ - 1) / 2 ^ a₂)` of two-term
powers-of-two Machin-like formulas. -/
def twoPowerMachinFamilyTwo (a₂ : ℕ) : ℚ × ℚ × ℚ × ℚ :=
  (1, 1 / (2 ^ (a₂ + 1) - 1), 1, (2 ^ a₂ - 1) / 2 ^ a₂)

/-- Function-level definitional equation for `twoPowerMachinFamilyTwo`. -/
theorem twoPowerMachinFamilyTwo_def :
    twoPowerMachinFamilyTwo = fun a₂ : ℕ ↦ (1, 1 / (2 ^ (a₂ + 1) - 1), 1, (2 ^ a₂ - 1) / 2 ^ a₂) :=
  by rfl

/-- Pointwise evaluation formula for `twoPowerMachinFamilyTwo`. -/
@[simp, grind =]
theorem twoPowerMachinFamilyTwo_apply (a₂ : ℕ) :
    twoPowerMachinFamilyTwo a₂ = (1, 1 / (2 ^ (a₂ + 1) - 1), 1, (2 ^ a₂ - 1) / 2 ^ a₂) := by rfl

/-- Classification predicate characterizing all rational quadruples `(x₁, z₁, x₂, z₂)` solving
`x₁ * arctan z₁ + x₂ * arctan z₂ = π / 4` with `x₁, x₂ ≠ 0`, `0 < z₁ < z₂ < 1`, and dyadic-shift
arguments `z₁, z₂`: either one of the ten sporadic quadruples or one of the two parametric families
indexed by `a₂ ≥ 1`. -/
def IsTwoPowerMachinQuadruple (x₁ z₁ x₂ z₂ : ℚ) : Prop :=
  (x₁, z₁, x₂, z₂) ∈ twoPowerMachinSporadic ∨
    (∃ a₂ : ℕ, 1 ≤ a₂ ∧ (x₁, z₁, x₂, z₂) = twoPowerMachinFamilyOne a₂) ∨
    (∃ a₂ : ℕ, 1 ≤ a₂ ∧ (x₁, z₁, x₂, z₂) = twoPowerMachinFamilyTwo a₂)

/-- Unapplied definitional equation for `IsTwoPowerMachinQuadruple`. -/
theorem isTwoPowerMachinQuadruple_def :
    IsTwoPowerMachinQuadruple = fun x₁ z₁ x₂ z₂ : ℚ ↦
      (x₁, z₁, x₂, z₂) ∈ twoPowerMachinSporadic ∨
        (∃ a₂ : ℕ, 1 ≤ a₂ ∧ (x₁, z₁, x₂, z₂) = twoPowerMachinFamilyOne a₂) ∨
        (∃ a₂ : ℕ, 1 ≤ a₂ ∧ (x₁, z₁, x₂, z₂) = twoPowerMachinFamilyTwo a₂) := by rfl

/-- Pointwise characterization of `IsTwoPowerMachinQuadruple`. -/
@[simp, grind =]
theorem isTwoPowerMachinQuadruple_iff {x₁ z₁ x₂ z₂ : ℚ} :
    IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂ ↔
      ((x₁, z₁, x₂, z₂) = (-1, 1 / 239, 4, 1 / 5) ∨ (x₁, z₁, x₂, z₂) = (-1, 1 / 7, 2, 1 / 2) ∨
       (x₁, z₁, x₂, z₂) = (-1, 2 / 11, 3 / 2, 3 / 4) ∨ (x₁, z₁, x₂, z₂) = (-1, 2 / 11, 3, 1 / 3) ∨
       (x₁, z₁, x₂, z₂) = (1 / 3, 1 / 239, 4 / 3, 2 / 3) ∨
       (x₁, z₁, x₂, z₂) = (1 / 2, 2 / 11, 3 / 2, 1 / 2) ∨
       (x₁, z₁, x₂, z₂) = (1, 1 / 41, 2, 2 / 5) ∨ (x₁, z₁, x₂, z₂) = (1, 1 / 7, 2, 1 / 3) ∨
       (x₁, z₁, x₂, z₂) = (1, 1 / 2, 1 / 2, 3 / 4) ∨ (x₁, z₁, x₂, z₂) = (3, 1 / 7, 2, 2 / 11)) ∨
        (∃ a₂ : ℕ, 1 ≤ a₂ ∧ (x₁, z₁, x₂, z₂) = twoPowerMachinFamilyOne a₂) ∨
        (∃ a₂ : ℕ, 1 ≤ a₂ ∧ (x₁, z₁, x₂, z₂) = twoPowerMachinFamilyTwo a₂) := by
  simp [IsTwoPowerMachinQuadruple]

/-- Evaluating `twoPowerMachinFamilyOne` at `a₂ = 0` yields Euler's quadruple
`(1, 1 / 3, 1, 1 / 2)`, which already appears in `twoPowerMachinFamilyTwo` at `a₂ = 1`. -/
theorem twoPowerMachinFamilyOne_zero_eq_familyTwo_one :
    twoPowerMachinFamilyOne 0 = (1, 1 / 3, 1, 1 / 2) ∧
      twoPowerMachinFamilyTwo 1 = (1, 1 / 3, 1, 1 / 2) ∧
      twoPowerMachinFamilyOne 0 = twoPowerMachinFamilyTwo 1 := by simp; norm_num

/-- Evaluating `twoPowerMachinFamilyTwo` at `a₂ = 0` makes the second arctangent argument `z₂`
vanish, so `a₂ = 0` does not lie in `(0, 1)`. -/
theorem twoPowerMachinFamilyTwo_zero_snd_zero :
    (twoPowerMachinFamilyTwo 0).2.2.2 = 0 := by simp

/-! ### 2. Domain Verification and Soundness of Classified Quadruples -/

private lemma isTwoPowerShiftRat_two_pow_div (a b : ℕ) (hb : 1 ≤ b) :
    IsTwoPowerShiftRat ((2 : ℚ) ^ a / (b : ℚ)) :=
  isTwoPowerShiftRat_iff.mpr ⟨(a : ℤ), b, hb, Or.inl (by simp)⟩

private lemma isTwoPowerShiftRat_div_two_pow (a b : ℕ) (hb : 1 ≤ b) :
    IsTwoPowerShiftRat ((b : ℚ) / (2 : ℚ) ^ a) :=
  isTwoPowerShiftRat_iff.mpr ⟨(a : ℤ), b, hb, Or.inr (by simp)⟩

private lemma arctan_one_sub_div_one_add_add_arctan {t : ℝ} (ht : -1 < t) :
    arctan ((1 - t) / (1 + t)) + arctan t = π / 4 := by
  have hpos : 0 < 1 + t := by linarith
  have hmul : ((1 - t) / (1 + t)) * t < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hpos]; nlinarith [sq_nonneg t]
  rw [arctan_add hmul, show ((1 - t) / (1 + t) + t) / (1 - (1 - t) / (1 + t) * t) = 1 by
    rw [div_eq_iff (by linarith)]; field_simp [hpos.ne']; ring, arctan_one]

/-- Every quadruple satisfying `IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂` satisfies all domain
hypotheses: `x₁ ≠ 0`, `x₂ ≠ 0`, `0 < z₁ < z₂ < 1`, and `IsTwoPowerShiftRat` on both `z₁` and
`z₂`. -/
theorem IsTwoPowerMachinQuadruple.domain {x₁ z₁ x₂ z₂ : ℚ}
    (h : IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂) :
    x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ 0 < z₁ ∧ z₁ < z₂ ∧ z₂ < 1 ∧
      IsTwoPowerShiftRat z₁ ∧ IsTwoPowerShiftRat z₂ := by
  have hs1 (b : ℕ) (hb : 1 ≤ b) : IsTwoPowerShiftRat (1 / (b : ℚ)) := by
    convert isTwoPowerShiftRat_two_pow_div 0 b hb using 1; norm_num
  have hs2 (b : ℕ) (hb : 1 ≤ b) : IsTwoPowerShiftRat (2 / (b : ℚ)) := by
    convert isTwoPowerShiftRat_two_pow_div 1 b hb using 1; norm_num
  have hs34 : IsTwoPowerShiftRat (3 / 4) := by
    convert isTwoPowerShiftRat_div_two_pow 2 3 (by decide) using 1; norm_num
  rcases h with hsp | ⟨a₂, ha₂, heq⟩ | ⟨a₂, ha₂, heq⟩
  · rw [mem_twoPowerMachinSporadic_iff] at hsp
    rcases hsp with h | h | h | h | h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
      first | exact hs1 239 (by decide) | exact hs1 41 (by decide) | exact hs1 7 (by decide)
            | exact hs1 5 (by decide) | exact hs1 3 (by decide) | exact hs1 2 (by decide)
            | exact hs2 11 (by decide) | exact hs2 5 (by decide) | exact hs2 3 (by decide)
            | exact hs34
  · rw [twoPowerMachinFamilyOne_apply] at heq; simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hp : (2 : ℚ) ≤ (2 : ℚ) ^ a₂ := by exact_mod_cast Nat.le_self_pow (by omega) 2
    refine ⟨one_ne_zero, one_ne_zero, by positivity, ?_,
      (div_lt_one (by linarith)).mpr (by linarith), ?_, ?_⟩
    · rw [pow_succ', div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · convert hs1 (2 ^ (a₂ + 1) + 1) (Nat.le_add_left 1 _) using 2; push_cast; rfl
    · convert isTwoPowerShiftRat_two_pow_div a₂ (2 ^ a₂ + 1) (Nat.le_add_left 1 _) using 2
      push_cast; rfl
  · rw [twoPowerMachinFamilyTwo_apply] at heq; simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hp_nat : 2 ≤ 2 ^ a₂ := Nat.le_self_pow (by omega) 2
    have hp1_nat : 4 ≤ 2 ^ (a₂ + 1) := by rw [pow_succ']; omega
    have hp : (2 : ℚ) ≤ (2 : ℚ) ^ a₂ := by exact_mod_cast hp_nat
    refine ⟨one_ne_zero, one_ne_zero, one_div_pos.mpr (by rw [pow_succ']; linarith), ?_,
      (div_lt_one (by linarith)).mpr (by linarith), ?_, ?_⟩
    · rw [pow_succ', div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith [sq_nonneg ((2 : ℚ) ^ a₂ - 1)]
    · convert hs1 (2 ^ (a₂ + 1) - 1) (by omega) using 2
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    · convert isTwoPowerShiftRat_div_two_pow a₂ (2 ^ a₂ - 1) (by omega) using 2
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Soundness: every quadruple satisfying `IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂` solves
`x₁ * arctan z₁ + x₂ * arctan z₂ = π / 4`. -/
theorem IsTwoPowerMachinQuadruple.eq_pi_div_four {x₁ z₁ x₂ z₂ : ℚ}
    (h : IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂) :
    (x₁ : ℝ) * arctan (z₁ : ℝ) + (x₂ : ℝ) * arctan (z₂ : ℝ) = π / 4 := by
  rcases h with hsp | ⟨a₂, _, heq⟩ | ⟨a₂, ha₂, heq⟩
  · rw [mem_twoPowerMachinSporadic_iff] at hsp
    rcases hsp with h | h | h | h | h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;> push_cast <;>
      first | linarith [machin_two_term_formula] | linarith [hermann_two_term_formula]
            | linarith [hutton_two_term_formula] | linarith [machin_example_sporadic_three.2.2.2]
            | linarith [machin_example_sporadic_four.2.2.2]
            | linarith [machin_example_sporadic_five.2.2.2]
            | linarith [machin_example_sporadic_six.2.2.2]
            | linarith [machin_example_sporadic_seven.2.2.2]
            | linarith [machin_example_sporadic_nine.2.2.2]
            | linarith [machin_example_sporadic_ten.2.2.2]
  · rw [twoPowerMachinFamilyOne_apply] at heq; simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; push_cast
    set p : ℝ := (2 : ℝ) ^ a₂
    have hp : 0 < p := by positivity
    have ht : 0 < p / (p + 1) := by positivity
    rw [one_mul, one_mul, show (2 : ℝ) ^ (a₂ + 1) = 2 * p by rw [pow_succ'],
      show 1 / (2 * p + 1) = (1 - p / (p + 1)) / (1 + p / (p + 1)) by field_simp; ring]
    exact arctan_one_sub_div_one_add_add_arctan (by linarith)
  · rw [twoPowerMachinFamilyTwo_apply] at heq; simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; push_cast
    have hp_raw : (2 : ℝ) ≤ (2 : ℝ) ^ a₂ := by
      exact_mod_cast Nat.le_self_pow (by omega : a₂ ≠ 0) 2
    set p : ℝ := (2 : ℝ) ^ a₂
    have ht_pos : 0 < (p - 1) / p := div_pos (by linarith) (by linarith)
    rw [one_mul, one_mul, show (2 : ℝ) ^ (a₂ + 1) = 2 * p by rw [pow_succ'],
      show 1 / (2 * p - 1) = (1 - (p - 1) / p) / (1 + (p - 1) / p) by
        rw [div_eq_div_iff (by linarith) (by linarith)]
        field_simp [show p ≠ 0 by linarith]; ring]
    exact arctan_one_sub_div_one_add_add_arctan (by linarith)

/-! ### 3. Rational-Weight Uniqueness, Odd-Prime Norm Filter, and Complete Classification -/

/-- Rational-weight uniqueness for two-term Machin-like formulas: if `0 < z₁ < 1` and `(z₁, z₂)`
admits a rational weight pair `(x₁₀, x₂₀)` with `x₂₀ ≠ 0` solving
`x₁₀ * arctan z₁ + x₂₀ * arctan z₂ = π / 4`, then any rational pair `(x₁, x₂)` solving
`x₁ * arctan z₁ + x₂ * arctan z₂ = π / 4` satisfies `x₁ = x₁₀ ∧ x₂ = x₂₀`. -/
theorem eq_of_arctan_combo_eq_pi_div_four {x₁ x₂ x₁₀ x₂₀ z₁ z₂ : ℚ}
    (hz0 : 0 < z₁) (hz1 : z₁ < 1) (hx₂₀ : x₂₀ ≠ 0)
    (h : (x₁ : ℝ) * arctan (z₁ : ℝ) + (x₂ : ℝ) * arctan (z₂ : ℝ) = π / 4)
    (h₀ : (x₁₀ : ℝ) * arctan (z₁ : ℝ) + (x₂₀ : ℝ) * arctan (z₂ : ℝ) = π / 4) :
    x₁ = x₁₀ ∧ x₂ = x₂₀ := by
  set A : ℚ := x₁ * x₂₀ - x₂ * x₁₀
  set B : ℚ := (x₂₀ - x₂) / 4
  have hrel : (A : ℝ) * arctan (z₁ : ℝ) = (B : ℝ) * π := by
    simp only [A, B]; push_cast; linear_combination (x₂₀ : ℝ) * h - (x₂ : ℝ) * h₀
  rcases eq_or_ne A 0 with hA0 | hAne
  · rw [hA0, Rat.cast_zero, zero_mul] at hrel
    have hB0 : B = 0 := by exact_mod_cast (mul_eq_zero.mp hrel.symm).resolve_right pi_ne_zero
    have hx₂ : x₂ = x₂₀ := by simp only [B] at hB0; linarith
    refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hx₂₀), hx₂⟩
    calc (x₁ - x₁₀) * x₂₀ = A := by simp only [A, hx₂]; ring
      _ = 0 := hA0
  · exact absurd (by
      rw [Rat.cast_div, div_mul_eq_mul_div, eq_div_iff (Rat.cast_ne_zero.mpr hAne), mul_comm]
      exact hrel) (arctan_rat_ne_rat_mul_pi hz0 hz1 (B / A))

private lemma isTwoPowerMachinQuadruple_of_known {x₁ z₁ x₂ z₂ : ℚ} (x₁₀ x₂₀ : ℚ)
    (h : (x₁ : ℝ) * arctan (z₁ : ℝ) + (x₂ : ℝ) * arctan (z₂ : ℝ) = π / 4)
    (hquad : IsTwoPowerMachinQuadruple x₁₀ z₁ x₂₀ z₂) :
    IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂ := by
  obtain ⟨_, hx₂₀, hz0, hz12, hz2, _, _⟩ := hquad.domain
  obtain ⟨rfl, rfl⟩ :=
    eq_of_arctan_combo_eq_pi_div_four hz0 (hz12.trans hz2) hx₂₀ h hquad.eq_pi_div_four
  exact hquad

private lemma single_weight_ne_pi_div_four {x z : ℚ} (hz0 : 0 < z) (hz1 : z < 1)
    (heq : (x : ℝ) * arctan (z : ℝ) = π / 4) : False := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Rat.cast_zero, zero_mul] at heq; linarith [pi_pos]
  · exact arctan_rat_ne_rat_mul_pi hz0 hz1 (1 / (4 * x)) (by
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, div_mul_eq_mul_div, one_mul,
        eq_div_iff (mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr hx))]
      linear_combination 4 * heq)

private lemma not_arctan_combo_eq_pi_div_four_of_double {x₁ x₂ z₁ z₂ : ℚ}
    (hz0 : 0 < z₁) (hz1 : z₁ < 1) (hdbl : (z₂ : ℝ) = 2 * (z₁ : ℝ) / (1 - (z₁ : ℝ) ^ 2)) :
    (x₁ : ℝ) * arctan (z₁ : ℝ) + (x₂ : ℝ) * arctan (z₂ : ℝ) ≠ π / 4 := fun heq ↦ by
  have hz0R : (0 : ℝ) < (z₁ : ℝ) := Rat.cast_pos.mpr hz0
  have h2 : arctan (z₂ : ℝ) = 2 * arctan (z₁ : ℝ) := by
    rw [hdbl, two_mul_arctan (by linarith) (by exact_mod_cast hz1)]
  exact single_weight_ne_pi_div_four hz0 hz1 (x := x₁ + 2 * x₂)
    (by push_cast; linear_combination heq - (x₂ : ℝ) * h2)

private lemma exists_coprime_int_weights_of_rat_combo {y₁ y₂ q₀ : ℚ} {θ₁ θ₂ : ℝ}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (heq : (y₁ : ℝ) * θ₁ + (y₂ : ℝ) * θ₂ = (q₀ : ℝ) * π) :
    ∃ (u₁ : ℕ) (u₂ : ℤ) (q : ℚ), 1 ≤ u₁ ∧ u₂ ≠ 0 ∧ Nat.Coprime u₁ u₂.natAbs ∧
      (u₁ : ℝ) * θ₁ + (u₂ : ℝ) * θ₂ = (q : ℝ) * π := by
  set σ : ℤ := if 0 ≤ y₁.num then 1 else -1
  have hσ_ne : σ ≠ 0 := by simp only [σ]; split_ifs <;> decide
  have hσ_pos : 0 < σ * y₁.num := by
    have hne := Rat.num_ne_zero.mpr hy₁; simp only [σ]; split_ifs <;> omega
  set U₁ : ℕ := (σ * y₁.num).natAbs * y₂.den
  set U₂ : ℤ := σ * y₂.num * (y₁.den : ℤ)
  have hU₁_pos : 0 < U₁ := Nat.mul_pos (Int.natAbs_pos.mpr hσ_pos.ne') y₂.den_pos
  have hU₂_ne : U₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hσ_ne (Rat.num_ne_zero.mpr hy₂)) (Nat.cast_ne_zero.mpr y₁.den_nz)
  set g : ℕ := Nat.gcd U₁ U₂.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hU₁_pos
  have hu₁_mul : (U₁ / g) * g = U₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hu₂_mul : (U₂ / (g : ℤ)) * (g : ℤ) = U₂ :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_right U₁ U₂.natAbs))
  have hu₂_abs : (U₂ / (g : ℤ)).natAbs = U₂.natAbs / g :=
    Nat.eq_of_mul_eq_mul_right hg_pos <| by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hu₂_mul
  have hU₁_cast : (U₁ : ℝ) = (σ : ℝ) * (y₁.num : ℝ) * (y₂.den : ℝ) := by
    exact_mod_cast (by simp only [U₁, Nat.cast_mul, Int.natAbs_of_nonneg hσ_pos.le] :
      (U₁ : ℤ) = σ * y₁.num * (y₂.den : ℤ))
  have hU_eq : (U₁ : ℝ) * θ₁ + (U₂ : ℝ) * θ₂ =
      (σ : ℝ) * (y₁.den : ℝ) * (y₂.den : ℝ) * ((q₀ : ℝ) * π) := by
    rw [hU₁_cast, show (U₂ : ℝ) = (σ : ℝ) * (y₂.num : ℝ) * (y₁.den : ℝ) by simp [U₂]]
    rw [Rat.cast_def, Rat.cast_def] at heq
    field_simp [Nat.cast_ne_zero.mpr y₁.den_nz, Nat.cast_ne_zero.mpr y₂.den_nz] at heq
    linear_combination (σ : ℝ) * heq
  refine ⟨U₁ / g, U₂ / (g : ℤ), (σ : ℚ) * (y₁.den : ℚ) * (y₂.den : ℚ) * q₀ / (g : ℚ),
    by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hu₁_mul; omega,
    fun h0 ↦ hU₂_ne (by rw [h0, zero_mul] at hu₂_mul; exact hu₂_mul.symm),
    hu₂_abs ▸ Nat.coprime_div_gcd_div_gcd hg_pos, ?_⟩
  push_cast; rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr hg_pos.ne')]
  linear_combination θ₁ * (by exact_mod_cast hu₁_mul : ((U₁ / g : ℕ) : ℝ) * (g : ℝ) = (U₁ : ℝ)) +
    θ₂ * (by exact_mod_cast hu₂_mul : ((U₂ / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (U₂ : ℝ)) + hU_eq

private def gNormNat : GaussianInt →* ℕ where
  toFun z := z.norm.natAbs
  map_one' := by decide
  map_mul' x y := by rw [Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma gNormNat_mk (B C : ℤ) : gNormNat ⟨B, C⟩ = B.natAbs ^ 2 + C.natAbs ^ 2 := by
  change (⟨B, C⟩ : GaussianInt).norm.natAbs = B.natAbs ^ 2 + C.natAbs ^ 2
  rw [show (⟨B, C⟩ : GaussianInt).norm = ((B.natAbs ^ 2 + C.natAbs ^ 2 : ℕ) : ℤ) by
    rw [Zsqrtd.norm_def, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
    simp [sq], Int.natAbs_natCast]

private lemma odd_prime_dvd_sq_add_sq_of_pow_eq {B₁ C₁ B₂ C₂ : ℤ} {m₁ m₂ p : ℕ}
    (hcop₁ : IsCoprime B₁ C₁) (hm₁ : 1 ≤ m₁)
    (heq : (⟨B₁, C₁⟩ : GaussianInt) ^ m₁ * (⟨B₂, C₂⟩ : GaussianInt) ^ m₂ =
      (⟨B₁, -C₁⟩ : GaussianInt) ^ m₁ * (⟨B₂, -C₂⟩ : GaussianInt) ^ m₂)
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ B₁.natAbs ^ 2 + C₁.natAbs ^ 2) :
    p ∣ B₂.natAbs ^ 2 + C₂.natAbs ^ 2 := by
  set α₁ : GaussianInt := ⟨B₁, C₁⟩
  set α₂ : GaussianInt := ⟨B₂, C₂⟩
  have hs₁ : star α₁ = ⟨B₁, -C₁⟩ := rfl
  have hs₂ : star α₂ = ⟨B₂, -C₂⟩ := rfl
  have hα₁_ne : α₁ ≠ 0 := fun h0 ↦ by
    obtain ⟨x, y, hxy⟩ := hcop₁
    have hB : B₁ = 0 := congrArg Zsqrtd.re h0
    have hC : C₁ = 0 := congrArg Zsqrtd.im h0
    simp [hB, hC] at hxy
  set g : GaussianInt := EuclideanDomain.gcd α₁ (star α₁)
  set uA : GaussianInt := EuclideanDomain.gcdA α₁ (star α₁)
  set uB : GaussianInt := EuclideanDomain.gcdB α₁ (star α₁)
  have hab : g = α₁ * uA + star α₁ * uB := EuclideanDomain.gcd_eq_gcd_ab α₁ (star α₁)
  obtain ⟨ξ, hξ⟩ : g ∣ α₁ := EuclideanDomain.gcd_dvd_left α₁ (star α₁)
  obtain ⟨η, hη⟩ : g ∣ star α₁ := EuclideanDomain.gcd_dvd_right α₁ (star α₁)
  have hg_ne : g ≠ 0 := fun h0 ↦ hα₁_ne (by rw [hξ, h0, zero_mul])
  have hcop_ξη : IsCoprime ξ η := ⟨uA, uB, mul_left_cancel₀ hg_ne <| by
    calc g * (uA * ξ + uB * η) = (g * ξ) * uA + (g * η) * uB := by ring
      _ = α₁ * uA + star α₁ * uB := by rw [← hξ, ← hη]
      _ = g * 1 := by rw [← hab, mul_one]⟩
  have hξη : ξ ^ m₁ * α₂ ^ m₂ = η ^ m₁ * (star α₂) ^ m₂ :=
    mul_left_cancel₀ (pow_ne_zero m₁ hg_ne) <| by
      have heq' : (g * ξ) ^ m₁ * α₂ ^ m₂ = (g * η) ^ m₁ * (star α₂) ^ m₂ := by
        rw [← hξ, ← hη, hs₁, hs₂]; exact heq
      linear_combination heq'
  have hdvd_pow : (gNormNat ξ) ^ m₁ ∣ (gNormNat (star α₂)) ^ m₂ := by
    simpa only [map_pow] using
      map_dvd gNormNat ((hcop_ξη.pow).dvd_of_dvd_mul_left ⟨α₂ ^ m₂, hξη.symm⟩)
  obtain ⟨x, y, hxy⟩ := hcop₁
  have htwo : (2 : GaussianInt) = (⟨x, 0⟩ : GaussianInt) * (α₁ + star α₁) -
      (⟨y, 0⟩ : GaussianInt) * ⟨0, 1⟩ * (α₁ - star α₁) := by
    rw [hs₁]; ext
    · simp only [α₁, Zsqrtd.re_ofNat, Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_add,
        Zsqrtd.im_mul, Zsqrtd.im_sub]; linear_combination -2 * hxy
    · simp [α₁]
  have hg4 : gNormNat g ∣ 2 ^ 2 := by
    simpa [show gNormNat 2 = 4 from rfl] using map_dvd gNormNat (htwo ▸ dvd_sub
      (dvd_mul_of_dvd_right (dvd_add ⟨ξ, hξ⟩ ⟨η, hη⟩) _)
      (dvd_mul_of_dvd_right (dvd_sub ⟨ξ, hξ⟩ ⟨η, hη⟩) _) : g ∣ 2)
  rw [← gNormNat_mk B₁ C₁, show (⟨B₁, C₁⟩ : GaussianInt) = g * ξ from hξ, map_mul] at hdvd
  have hp_ξ : p ∣ gNormNat ξ := (hp.dvd_mul.mp hdvd).resolve_left fun hpg ↦
    hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow (hpg.trans hg4)) |>.resolve_left
      hp.ne_one)
  have hp_s₂ : p ∣ gNormNat (star α₂) :=
    hp.dvd_of_dvd_pow ((hp_ξ.trans (dvd_pow_self _ (by omega))).trans hdvd_pow)
  rw [hs₂, gNormNat_mk, Int.natAbs_neg] at hp_s₂; exact hp_s₂

private def testOddPrimes : List ℕ :=
  [5, 13, 17, 29, 41, 53, 61, 137, 337, 457, 1697, 3361]

private lemma testOddPrimes_prime : ∀ p ∈ testOddPrimes, p.Prime ∧ p ≠ 2 := by
  simp only [testOddPrimes, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]; norm_num

private lemma odd_prime_norm_eq_of_canon_combo {a₁ b₁ a₂ b₂ u₁ : ℕ} {u₂ : ℤ} {q : ℚ}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hpar₁ : a₁ = 0 ∨ Odd b₁) (hpar₂ : a₂ = 0 ∨ Odd b₂)
    (hu₁ : 1 ≤ u₁) (hu₂ : u₂ ≠ 0)
    (heq : (u₁ : ℝ) * arctan ((2 : ℝ) ^ a₁ / (b₁ : ℝ)) +
      (u₂ : ℝ) * arctan ((2 : ℝ) ^ a₂ / (b₂ : ℝ)) = (q : ℝ) * π) :
    ∀ p ∈ testOddPrimes, p ∣ b₁ ^ 2 + (2 ^ a₁) ^ 2 ↔ p ∣ b₂ ^ 2 + (2 ^ a₂) ^ 2 := by
  intro p hp_mem
  obtain ⟨hp, hp2⟩ := testOddPrimes_prime p hp_mem
  set sg : ℤ := if 0 ≤ u₂ then 1 else -1
  have hsg : sg = 1 ∨ sg = -1 := by simp only [sg]; split_ifs <;> simp
  have heq4 : (⟨(b₁ : ℤ), (2 : ℤ) ^ a₁⟩ : GaussianInt) ^ (4 * u₁) *
        (⟨(b₂ : ℤ), sg * (2 : ℤ) ^ a₂⟩ : GaussianInt) ^ (4 * u₂.natAbs) =
      (⟨(b₁ : ℤ), -((2 : ℤ) ^ a₁)⟩ : GaussianInt) ^ (4 * u₁) *
        (⟨(b₂ : ℤ), -(sg * (2 : ℤ) ^ a₂)⟩ : GaussianInt) ^ (4 * u₂.natAbs) :=
    gaussianInt_four_pow_eq_of_arctan_eq hb₁ hb₂ heq
  have hcop_of {a b : ℕ} (hp' : a = 0 ∨ Odd b) : IsCoprime (b : ℤ) ((2 : ℤ) ^ a) :=
    Int.isCoprime_iff_nat_coprime.mpr (hp'.elim (fun h0 ↦ h0 ▸ Nat.coprime_one_right b)
      (fun ho ↦ (Nat.coprime_two_right.mpr ho).pow_right a))
  have hc₂ : IsCoprime (b₂ : ℤ) (sg * (2 : ℤ) ^ a₂) := by
    rcases hsg with h1 | hm1
    · simpa [h1] using hcop_of hpar₂
    · simpa [hm1] using (hcop_of hpar₂).neg_right
  have habs₁ : (b₁ : ℤ).natAbs ^ 2 + ((2 : ℤ) ^ a₁).natAbs ^ 2 = b₁ ^ 2 + (2 ^ a₁) ^ 2 := by simp
  have habs₂ : (b₂ : ℤ).natAbs ^ 2 + (sg * (2 : ℤ) ^ a₂).natAbs ^ 2 = b₂ ^ 2 + (2 ^ a₂) ^ 2 := by
    rcases hsg with h1 | h1 <;> simp [h1]
  have hm₂ : 1 ≤ 4 * u₂.natAbs := by have := Int.natAbs_pos.mpr hu₂; omega
  rw [← habs₁, ← habs₂]
  exact ⟨fun hd ↦ odd_prime_dvd_sq_add_sq_of_pow_eq (hcop_of hpar₁) (by omega) heq4 hp hp2 hd,
    fun hd ↦ odd_prime_dvd_sq_add_sq_of_pow_eq (m₂ := 4 * u₁) hc₂ hm₂
      (by linear_combination heq4) hp hp2 hd⟩

private def candNumDen (a b : ℕ) : ℕ × ℕ :=
  if 2 ^ a < b then (2 ^ a, b) else (b, 2 ^ a)

private def sporadicSurvivingPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((1, 239), (1, 5)), ((1, 7), (1, 2)), ((2, 11), (3, 4)), ((2, 11), (1, 3)),
   ((1, 239), (2, 3)), ((2, 11), (1, 2)), ((1, 41), (2, 5)), ((1, 7), (1, 3)),
   ((1, 2), (3, 4)), ((1, 7), (2, 11)), ((1, 5), (2, 3)), ((1, 3), (1, 2)),
   ((1, 7), (3, 4)), ((1, 3), (3, 4))]

private def sporadicPairCheck (a₁ b₁ a₂ b₂ : ℕ) : Bool :=
  !(((a₁ == 0 && decide (3 ≤ b₁)) || (decide (1 ≤ a₁) && b₁ % 2 == 1)) &&
    ((a₂ == 0 && decide (3 ≤ b₂)) || (decide (1 ≤ a₂) && b₂ % 2 == 1)) &&
    decide ((candNumDen a₁ b₁).1 * (candNumDen a₂ b₂).2 <
      (candNumDen a₂ b₂).1 * (candNumDen a₁ b₁).2) &&
    testOddPrimes.all (fun p ↦
      ((b₁ ^ 2 + (2 ^ a₁) ^ 2) % p == 0) == ((b₂ ^ 2 + (2 ^ a₂) ^ 2) % p == 0))) ||
    decide ((candNumDen a₁ b₁, candNumDen a₂ b₂) ∈ sporadicSurvivingPairs)

private lemma sporadic_box_bool_check :
    ([0, 1, 2] : List ℕ).all (fun a₁ ↦
      ([1, 2, 3, 5, 7, 11, 41, 239] : List ℕ).all (fun b₁ ↦
        ([0, 1, 2] : List ℕ).all (fun a₂ ↦
          ([1, 2, 3, 5, 7, 11, 41, 239] : List ℕ).all (fun b₂ ↦
            sporadicPairCheck a₁ b₁ a₂ b₂)))) = true := by decide

private lemma candNumDen_div_eq {a b : ℕ} {z : ℚ} (hb : 1 ≤ b)
    (hrep : (2 ^ a < b ∧ z = (2 : ℚ) ^ a / (b : ℚ)) ∨
      (1 ≤ a ∧ b < 2 ^ a ∧ z = (b : ℚ) / (2 : ℚ) ^ a)) :
    1 ≤ (candNumDen a b).2 ∧ z = ((candNumDen a b).1 : ℚ) / ((candNumDen a b).2 : ℚ) := by
  rcases hrep with ⟨hlt, rfl⟩ | ⟨_, hlt, rfl⟩
  · rw [candNumDen, ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]; exact ⟨hb, by simp⟩
  · rw [candNumDen, ite_eq_right_iff.mpr fun hgt ↦ absurd hgt (by omega)]
    exact ⟨Nat.one_le_two_pow, by simp⟩

private lemma isTwoPowerMachinQuadruple_of_sporadic_box {a₁ b₁ a₂ b₂ : ℕ} {x₁ z₁ x₂ z₂ : ℚ}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hpar₁ : a₁ = 0 ∨ Odd b₁) (hpar₂ : a₂ = 0 ∨ Odd b₂)
    (h0₁ : a₁ = 0 → 3 ≤ b₁ ∧ ∀ k : ℕ, b₁ ≠ 2 ^ k) (h0₂ : a₂ = 0 → 3 ≤ b₂ ∧ ∀ k : ℕ, b₂ ≠ 2 ^ k)
    (ha₁ : a₁ ∈ ({0, 1, 2} : Finset ℕ)) (ha₂ : a₂ ∈ ({0, 1, 2} : Finset ℕ))
    (hb₁_m : b₁ ∈ twoPowerSporadicB) (hb₂_m : b₂ ∈ twoPowerSporadicB)
    (hrep₁ : (2 ^ a₁ < b₁ ∧ z₁ = (2 : ℚ) ^ a₁ / (b₁ : ℚ)) ∨
      (1 ≤ a₁ ∧ b₁ < 2 ^ a₁ ∧ z₁ = (b₁ : ℚ) / (2 : ℚ) ^ a₁))
    (hrep₂ : (2 ^ a₂ < b₂ ∧ z₂ = (2 : ℚ) ^ a₂ / (b₂ : ℚ)) ∨
      (1 ≤ a₂ ∧ b₂ < 2 ^ a₂ ∧ z₂ = (b₂ : ℚ) / (2 : ℚ) ^ a₂))
    (hz₁₂ : z₁ < z₂)
    (hpr : ∀ p ∈ testOddPrimes, p ∣ b₁ ^ 2 + (2 ^ a₁) ^ 2 ↔ p ∣ b₂ ^ 2 + (2 ^ a₂) ^ 2)
    (heq : (x₁ : ℝ) * arctan (z₁ : ℝ) + (x₂ : ℝ) * arctan (z₂ : ℝ) = π / 4) :
    IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂ := by
  have toL3 {a : ℕ} (ha : a ∈ ({0, 1, 2} : Finset ℕ)) : a ∈ ([0, 1, 2] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ha
  have toLB {b : ℕ} (hb : b ∈ twoPowerSporadicB) : b ∈ ([1, 2, 3, 5, 7, 11, 41, 239] : List ℕ) := by
    rw [mem_twoPowerSporadicB] at hb; simp [hb]
  have hval {a b : ℕ} (hp : a = 0 ∨ Odd b) (h0 : a = 0 → 3 ≤ b ∧ ∀ k : ℕ, b ≠ 2 ^ k) :
      ((a == 0 && decide (3 ≤ b)) || (decide (1 ≤ a) && b % 2 == 1)) = true := by
    rcases eq_or_ne a 0 with rfl | hne
    · have := (h0 rfl).1; simp [this]
    · simp [show 1 ≤ a by omega, Nat.odd_iff.mp (hp.resolve_left hne)]
  obtain ⟨hd₁, hz₁_eq⟩ := candNumDen_div_eq hb₁ hrep₁
  obtain ⟨hd₂, hz₂_eq⟩ := candNumDen_div_eq hb₂ hrep₂
  have hlt_nat : (candNumDen a₁ b₁).1 * (candNumDen a₂ b₂).2 <
      (candNumDen a₂ b₂).1 * (candNumDen a₁ b₁).2 := by
    exact_mod_cast (by rwa [hz₁_eq, hz₂_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
      at hz₁₂ : ((candNumDen a₁ b₁).1 : ℚ) * ((candNumDen a₂ b₂).2 : ℚ) <
        ((candNumDen a₂ b₂).1 : ℚ) * ((candNumDen a₁ b₁).2 : ℚ))
  have hall : (testOddPrimes.all fun p ↦
      ((b₁ ^ 2 + (2 ^ a₁) ^ 2) % p == 0) == ((b₂ ^ 2 + (2 ^ a₂) ^ 2) % p == 0)) = true := by
    rw [List.all_eq_true]; intro p hp
    rw [beq_iff_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq,
      ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]; exact hpr p hp
  have hchk : sporadicPairCheck a₁ b₁ a₂ b₂ = true :=
    List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp sporadic_box_bool_check a₁ (toL3 ha₁)) b₁
        (toLB hb₁_m)) a₂ (toL3 ha₂)) b₂ (toLB hb₂_m)
  have hmem : (candNumDen a₁ b₁, candNumDen a₂ b₂) ∈ sporadicSurvivingPairs := by
    simp only [sporadicPairCheck, hval hpar₁ h0₁, hval hpar₂ h0₂, decide_eq_true hlt_nat, hall,
      Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hchk; exact hchk
  simp only [sporadicSurvivingPairs, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hmem
  rcases hmem with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ |
      ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ |
      ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
    rw [hp1] at hz₁_eq <;> rw [hp2] at hz₂_eq <;>
    norm_num at hz₁_eq hz₂_eq <;> subst hz₁_eq hz₂_eq
  · exact isTwoPowerMachinQuadruple_of_known (-1) 4 heq (Or.inl (by simp))
  · exact isTwoPowerMachinQuadruple_of_known (-1) 2 heq (Or.inl (by simp))
  · exact isTwoPowerMachinQuadruple_of_known (-1) (3 / 2) heq (Or.inl (by simp))
  · exact isTwoPowerMachinQuadruple_of_known (-1) 3 heq (Or.inl (by simp))
  · exact isTwoPowerMachinQuadruple_of_known (1 / 3) (4 / 3) heq (Or.inl (by simp))
  · exact isTwoPowerMachinQuadruple_of_known (1 / 2) (3 / 2) heq (Or.inl (by simp))
  · exact isTwoPowerMachinQuadruple_of_known 1 2 heq (Or.inl (by simp))
  · exact isTwoPowerMachinQuadruple_of_known 1 2 heq (Or.inl (by simp))
  · exact isTwoPowerMachinQuadruple_of_known 1 (1 / 2) heq (Or.inl (by simp))
  · exact isTwoPowerMachinQuadruple_of_known 3 2 heq (Or.inl (by simp))
  · exact isTwoPowerMachinQuadruple_of_known 1 1 heq
      (Or.inr (Or.inl ⟨1, le_rfl, by simp; norm_num⟩))
  · exact isTwoPowerMachinQuadruple_of_known 1 1 heq
      (Or.inr (Or.inr ⟨1, le_rfl, by simp; norm_num⟩))
  · exact isTwoPowerMachinQuadruple_of_known 1 1 heq
      (Or.inr (Or.inr ⟨2, by decide, by simp; norm_num⟩))
  · exact absurd heq (not_arctan_combo_eq_pi_div_four_of_double
      (by norm_num) (by norm_num) (by push_cast; norm_num))

private lemma not_arctan_combo_double_two_pow {x₁ x₂ : ℚ} {k : ℕ} (hk : 2 ≤ k) :
    (x₁ : ℝ) * arctan (((1 / 2 ^ k : ℚ)) : ℝ) +
      (x₂ : ℝ) * arctan (((2 ^ (k + 1) / (2 ^ (2 * k) - 1) : ℚ)) : ℝ) ≠ π / 4 := by
  apply not_arctan_combo_eq_pi_div_four_of_double (by positivity)
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.one_lt_two_pow (by omega)))
  push_cast; rw [pow_succ', mul_comm 2 k, pow_mul]
  have hp : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk : 4 ≤ 2 ^ k)
  have hp0 : (2 : ℝ) ^ k ≠ 0 := by linarith
  have hp2 : ((2 : ℝ) ^ k) ^ 2 - 1 ≠ 0 := by nlinarith
  have hd : 1 - (1 / (2 : ℝ) ^ k) ^ 2 ≠ 0 := fun h0 ↦ hp2 <| by
    have h1 : ((2 : ℝ) ^ k) ^ 2 * (1 - (((2 : ℝ) ^ k) ^ 2)⁻¹) = 0 := by
      rw [one_div, inv_pow] at h0; rw [h0, mul_zero]
    rwa [mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero 2 hp0)] at h1
  rw [div_eq_div_iff hp2 hd]; field_simp [hp0]

private lemma canonical_pair_parametric {A₁ B₁ A₂ B₂ : ℕ} {w₁ w₂ : ℚ}
    (hrep₁ : (2 ^ A₁ < B₁ ∧ w₁ = (2 : ℚ) ^ A₁ / (B₁ : ℚ)) ∨
      (1 ≤ A₁ ∧ B₁ < 2 ^ A₁ ∧ w₁ = (B₁ : ℚ) / (2 : ℚ) ^ A₁))
    (hrep₂ : (2 ^ A₂ < B₂ ∧ w₂ = (2 : ℚ) ^ A₂ / (B₂ : ℚ)) ∨
      (1 ≤ A₂ ∧ B₂ < 2 ^ A₂ ∧ w₂ = (B₂ : ℚ) / (2 : ℚ) ^ A₂))
    (hout : (A₁ = 0 ∧ 1 ≤ A₂ ∧ B₁ = 2 ^ (A₂ + 1) + 1 ∧ B₂ = 2 ^ A₂ + 1) ∨
      (A₁ = 0 ∧ 1 ≤ A₂ ∧ B₁ = 2 ^ (A₂ + 1) - 1 ∧ B₂ = 2 ^ A₂ - 1) ∨
      (1 ≤ A₁ ∧ B₁ = 1 ∧ A₂ = A₁ + 1 ∧ B₂ = 2 ^ (2 * A₁) - 1)) :
    w₁ < w₂ ∧ ∀ {x₁ x₂ : ℚ}, (x₁ : ℝ) * arctan (w₁ : ℝ) + (x₂ : ℝ) * arctan (w₂ : ℝ) = π / 4 →
      IsTwoPowerMachinQuadruple x₁ w₁ x₂ w₂ := by
  rcases hout with ⟨rfl, ha₂, rfl, rfl⟩ | ⟨rfl, ha₂, rfl, rfl⟩ | ⟨ha₁, rfl, rfl, rfl⟩
  · have hw₁ : w₁ = 1 / (2 ^ (A₂ + 1) + 1) :=
      hrep₁.elim (fun h ↦ by simpa [Nat.cast_add, Nat.cast_pow] using h.2) (fun h ↦ by omega)
    have hw₂ : w₂ = 2 ^ A₂ / (2 ^ A₂ + 1) :=
      hrep₂.elim (fun h ↦ by simpa [Nat.cast_add, Nat.cast_pow] using h.2) (fun h ↦ by omega)
    have hq₀ : IsTwoPowerMachinQuadruple 1 w₁ 1 w₂ := Or.inr (Or.inl ⟨A₂, ha₂, by simp [hw₁, hw₂]⟩)
    exact ⟨hq₀.domain.2.2.2.1, fun h ↦ isTwoPowerMachinQuadruple_of_known 1 1 h hq₀⟩
  · have h2 : 2 ≤ 2 ^ A₂ := Nat.le_self_pow (by omega) 2
    have h4 : 4 ≤ 2 ^ (A₂ + 1) := by rw [pow_succ']; omega
    have hw₁ : w₁ = 1 / (2 ^ (A₂ + 1) - 1) := hrep₁.elim (fun h ↦ by
      rw [h.2, pow_zero, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one])
      (fun h ↦ by omega)
    have hw₂ : w₂ = (2 ^ A₂ - 1) / 2 ^ A₂ := hrep₂.elim (fun h ↦ by omega) (fun h ↦ by
      rw [h.2.2, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one])
    have hq₀ : IsTwoPowerMachinQuadruple 1 w₁ 1 w₂ := Or.inr (Or.inr ⟨A₂, ha₂, by simp [hw₁, hw₂]⟩)
    exact ⟨hq₀.domain.2.2.2.1, fun h ↦ isTwoPowerMachinQuadruple_of_known 1 1 h hq₀⟩
  · have hlt1 : 1 < 2 ^ A₁ := Nat.one_lt_two_pow (by omega)
    have hw₁ : w₁ = 1 / 2 ^ A₁ := hrep₁.elim (fun h ↦ by omega) (fun h ↦ by simpa using h.2.2)
    rcases eq_or_ne A₁ 1 with rfl | hne1
    · have hw₂ : w₂ = 3 / 4 := hrep₂.elim (fun h ↦ by omega) (fun h ↦ by norm_num [h.2.2])
      have hq₀ : IsTwoPowerMachinQuadruple 1 w₁ (1 / 2) w₂ := Or.inl (by rw [hw₁, hw₂]; norm_num)
      exact ⟨hq₀.domain.2.2.2.1, fun h ↦ isTwoPowerMachinQuadruple_of_known 1 (1 / 2) h hq₀⟩
    · have ha₁2 : 2 ≤ A₁ := by omega
      have h4 : 2 ^ 2 ≤ 2 ^ A₁ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha₁2
      have hgt : 2 ^ (A₁ + 1) < 2 ^ (2 * A₁) - 1 := by
        have hle : 2 ^ (A₁ + 2) ≤ 2 ^ (2 * A₁) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        have hs2 : 2 ^ (A₁ + 2) = 4 * 2 ^ A₁ := by rw [pow_add]; ring
        have hs1 : 2 ^ (A₁ + 1) = 2 * 2 ^ A₁ := by rw [pow_succ']
        omega
      have hw₂ : w₂ = 2 ^ (A₁ + 1) / (2 ^ (2 * A₁) - 1) := hrep₂.elim (fun h ↦ by
        rw [h.2, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one])
        (fun h ↦ by omega)
      refine ⟨?_, fun h ↦ absurd (hw₁ ▸ hw₂ ▸ h) (not_arctan_combo_double_two_pow ha₁2)⟩
      have hp_raw : (4 : ℚ) ≤ (2 : ℚ) ^ A₁ := by exact_mod_cast h4
      set p : ℚ := (2 : ℚ) ^ A₁
      rw [hw₁, hw₂, show (2 : ℚ) ^ (A₁ + 1) = 2 * p by rw [pow_succ'],
        show (2 : ℚ) ^ (2 * A₁) = p ^ 2 by rw [mul_comm 2 A₁, pow_mul],
        div_lt_div_iff₀ (by linarith) (by nlinarith)]; nlinarith

private lemma arctan_canonical_shift {a b : ℕ} {z : ℚ} (hb : 1 ≤ b)
    (hrep : (2 ^ a < b ∧ z = (2 : ℚ) ^ a / (b : ℚ)) ∨
      (1 ≤ a ∧ b < 2 ^ a ∧ z = (b : ℚ) / (2 : ℚ) ^ a)) :
    ∃ (ε r : ℚ), ε ≠ 0 ∧
      arctan (z : ℝ) = (ε : ℝ) * arctan ((2 : ℝ) ^ a / (b : ℝ)) + (r : ℝ) * π := by
  rcases hrep with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨1, 0, one_ne_zero, by push_cast; ring⟩
  · refine ⟨-1, 1 / 2, by norm_num, ?_⟩
    rw [show (((b : ℚ) / (2 : ℚ) ^ a : ℚ) : ℝ) = ((2 : ℝ) ^ a / (b : ℝ))⁻¹ by
      push_cast; rw [inv_div], arctan_inv_of_pos (by positivity)]; push_cast; ring

private lemma canon_combo_outcome {A₁ B₁ A₂ B₂ : ℕ} {w₁ w₂ y₁ y₂ q₀ : ℚ}
    (hb₁ : 1 ≤ B₁) (hb₂ : 1 ≤ B₂) (ha_le : A₁ ≤ A₂) (hne : (A₁, B₁) ≠ (A₂, B₂))
    (hpar₁ : A₁ = 0 ∨ Odd B₁) (hpar₂ : A₂ = 0 ∨ Odd B₂)
    (h0₁ : A₁ = 0 → 3 ≤ B₁ ∧ ∀ k : ℕ, B₁ ≠ 2 ^ k) (h0₂ : A₂ = 0 → 3 ≤ B₂ ∧ ∀ k : ℕ, B₂ ≠ 2 ^ k)
    (hrep₁ : (2 ^ A₁ < B₁ ∧ w₁ = (2 : ℚ) ^ A₁ / (B₁ : ℚ)) ∨
      (1 ≤ A₁ ∧ B₁ < 2 ^ A₁ ∧ w₁ = (B₁ : ℚ) / (2 : ℚ) ^ A₁))
    (hrep₂ : (2 ^ A₂ < B₂ ∧ w₂ = (2 : ℚ) ^ A₂ / (B₂ : ℚ)) ∨
      (1 ≤ A₂ ∧ B₂ < 2 ^ A₂ ∧ w₂ = (B₂ : ℚ) / (2 : ℚ) ^ A₂))
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hcombo : (y₁ : ℝ) * arctan ((2 : ℝ) ^ A₁ / (B₁ : ℝ)) +
      (y₂ : ℝ) * arctan ((2 : ℝ) ^ A₂ / (B₂ : ℝ)) = (q₀ : ℝ) * π) :
    (w₁ < w₂ ∧ ∀ {x₁ x₂ : ℚ}, (x₁ : ℝ) * arctan (w₁ : ℝ) + (x₂ : ℝ) * arctan (w₂ : ℝ) = π / 4 →
      IsTwoPowerMachinQuadruple x₁ w₁ x₂ w₂) ∨
      (A₁ ∈ ({0, 1, 2} : Finset ℕ) ∧ A₂ ∈ ({0, 1, 2} : Finset ℕ) ∧
        B₁ ∈ twoPowerSporadicB ∧ B₂ ∈ twoPowerSporadicB ∧
        ∀ p ∈ testOddPrimes, p ∣ B₁ ^ 2 + (2 ^ A₁) ^ 2 ↔ p ∣ B₂ ^ 2 + (2 ^ A₂) ^ 2) := by
  obtain ⟨u₁, u₂, q, hu₁, hu₂, hcop, hu_eq⟩ :=
    exists_coprime_int_weights_of_rat_combo hy₁ hy₂ hcombo
  have hpr := odd_prime_norm_eq_of_canon_combo hb₁ hb₂ hpar₁ hpar₂ hu₁ hu₂ hu_eq
  rcases two_power_shift_pair_cases hb₁ hb₂ ha_le hne hpar₁ hpar₂ h0₁ h0₂ hu₁ hu₂ hcop hu_eq with
      hp1 | hp2 | hp3 | ⟨ha₁_m, ha₂_m, hb₁_m, hb₂_m⟩
  · exact Or.inl (canonical_pair_parametric hrep₁ hrep₂ (Or.inl hp1))
  · exact Or.inl (canonical_pair_parametric hrep₁ hrep₂ (Or.inr (Or.inl hp2)))
  · exact Or.inl (canonical_pair_parametric hrep₁ hrep₂ (Or.inr (Or.inr hp3)))
  · exact Or.inr ⟨ha₁_m, ha₂_m, hb₁_m, hb₂_m, hpr⟩

/-- Complete classification of two-term Machin-like formulas with powers-of-two arguments:
`x₁ ≠ 0`, `x₂ ≠ 0`, `0 < z₁ < z₂ < 1`, `IsTwoPowerShiftRat z₁`, `IsTwoPowerShiftRat z₂`, and
`x₁ * arctan z₁ + x₂ * arctan z₂ = π / 4` hold jointly if and only if
`IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂`. -/
theorem two_power_machin_eq_pi_div_four_iff {x₁ z₁ x₂ z₂ : ℚ} :
    (x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ 0 < z₁ ∧ z₁ < z₂ ∧ z₂ < 1 ∧
      IsTwoPowerShiftRat z₁ ∧ IsTwoPowerShiftRat z₂ ∧
      (x₁ : ℝ) * arctan (z₁ : ℝ) + (x₂ : ℝ) * arctan (z₂ : ℝ) = π / 4) ↔
      IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂ := by
  constructor
  · rintro ⟨hx₁, hx₂, _, hz₁₂, hz₂, hs₁, hs₂, heq⟩
    obtain ⟨a₁, b₁, hb₁, hpar₁, h0₁, hrep₁⟩ :=
      exists_canonical_of_isTwoPowerShiftRat (hz₁₂.trans hz₂) hs₁
    obtain ⟨a₂, b₂, hb₂, hpar₂, h0₂, hrep₂⟩ := exists_canonical_of_isTwoPowerShiftRat hz₂ hs₂
    have hne_pair : (a₁, b₁) ≠ (a₂, b₂) := canonical_pair_ne_of_ne hz₁₂.ne hrep₁ hrep₂
    obtain ⟨ε₁, r₁, hε₁, hatan₁⟩ := arctan_canonical_shift hb₁ hrep₁
    obtain ⟨ε₂, r₂, hε₂, hatan₂⟩ := arctan_canonical_shift hb₂ hrep₂
    have hcombo : ((x₁ * ε₁ : ℚ) : ℝ) * arctan ((2 : ℝ) ^ a₁ / (b₁ : ℝ)) +
        ((x₂ * ε₂ : ℚ) : ℝ) * arctan ((2 : ℝ) ^ a₂ / (b₂ : ℝ)) =
        ((1 / 4 - x₁ * r₁ - x₂ * r₂ : ℚ) : ℝ) * π := by
      have heq' := heq; rw [hatan₁, hatan₂] at heq'; push_cast; linear_combination heq'
    rcases le_or_gt a₁ a₂ with ha_le | ha_gt
    · rcases canon_combo_outcome hb₁ hb₂ ha_le hne_pair hpar₁ hpar₂ h0₁ h0₂ hrep₁ hrep₂
          (mul_ne_zero hx₁ hε₁) (mul_ne_zero hx₂ hε₂) hcombo with
          ⟨_, hsol⟩ | ⟨ha₁_m, ha₂_m, hb₁_m, hb₂_m, hpr⟩
      · exact hsol heq
      · exact isTwoPowerMachinQuadruple_of_sporadic_box hb₁ hb₂ hpar₁ hpar₂ h0₁ h0₂
          ha₁_m ha₂_m hb₁_m hb₂_m hrep₁ hrep₂ hz₁₂ hpr heq
    · rcases canon_combo_outcome (q₀ := 1 / 4 - x₁ * r₁ - x₂ * r₂) hb₂ hb₁ ha_gt.le
          hne_pair.symm hpar₂ hpar₁ h0₂ h0₁ hrep₂ hrep₁ (mul_ne_zero hx₂ hε₂) (mul_ne_zero hx₁ hε₁)
          (by linear_combination hcombo) with ⟨hlt_rev, _⟩ | ⟨ha₂_m, ha₁_m, hb₂_m, hb₁_m, hpr⟩
      · exact absurd hlt_rev (not_lt.mpr hz₁₂.le)
      · exact isTwoPowerMachinQuadruple_of_sporadic_box hb₁ hb₂ hpar₁ hpar₂ h0₁ h0₂
          ha₁_m ha₂_m hb₁_m hb₂_m hrep₁ hrep₂ hz₁₂ (fun p hp ↦ (hpr p hp).symm) heq
  · intro hq
    obtain ⟨hx₁, hx₂, hz₁, hz₁₂, hz₂, hs₁, hs₂⟩ := hq.domain
    exact ⟨hx₁, hx₂, hz₁, hz₁₂, hz₂, hs₁, hs₂, hq.eq_pi_div_four⟩

/-- Unbundled equivalence form of the powers-of-two Machin classification: for non-zero rationals
`x₁, x₂` and dyadic-shift rationals `0 < z₁ < z₂ < 1`,
`x₁ * arctan z₁ + x₂ * arctan z₂ = π / 4` holds if and only if
`IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂`. -/
theorem rat_mul_arctan_twoPowerShift_eq_pi_div_four_iff {x₁ z₁ x₂ z₂ : ℚ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) (hz₂ : z₂ < 1)
    (hs₁ : IsTwoPowerShiftRat z₁) (hs₂ : IsTwoPowerShiftRat z₂) :
    (x₁ : ℝ) * arctan (z₁ : ℝ) + (x₂ : ℝ) * arctan (z₂ : ℝ) = π / 4 ↔
      IsTwoPowerMachinQuadruple x₁ z₁ x₂ z₂ :=
  ⟨fun heq ↦ two_power_machin_eq_pi_div_four_iff.mp ⟨hx₁, hx₂, hz₁, hz₁₂, hz₂, hs₁, hs₂, heq⟩,
   fun hq ↦ hq.eq_pi_div_four⟩

/-! ### 4. Størmer's Two-Term Unit-Fraction Classification -/

private lemma nat_eq_of_one_div_eq_div (m p q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (h : (1 : ℚ) / (m : ℚ) = (p : ℚ) / (q : ℚ)) : p * m = q := by
  exact_mod_cast (by linarith [(div_eq_div_iff (by positivity : (m : ℚ) ≠ 0)
    (by positivity : (q : ℚ) ≠ 0)).mp h] : (p : ℚ) * (m : ℚ) = (q : ℚ))

/-- Størmer's two-term unit-fraction classification in strictly ordered denominator form
(`2 ≤ m₂ < m₁`): `x₁ * arctan (1 / m₁) + x₂ * arctan (1 / m₂) = π / 4` holds if and only if
`(x₁, m₁, x₂, m₂)` is one of Machin's, Hermann's, Hutton's, or Euler's classical formulas. -/
theorem stormer_two_term_unit_fraction_lt_iff {x₁ x₂ : ℚ} {m₁ m₂ : ℕ}
    (hm₂ : 2 ≤ m₂) (hlt : m₂ < m₁) :
    (x₁ : ℝ) * arctan (1 / (m₁ : ℝ)) + (x₂ : ℝ) * arctan (1 / (m₂ : ℝ)) = π / 4 ↔
      (x₁ = -1 ∧ m₁ = 239 ∧ x₂ = 4 ∧ m₂ = 5) ∨ (x₁ = -1 ∧ m₁ = 7 ∧ x₂ = 2 ∧ m₂ = 2) ∨
      (x₁ = 1 ∧ m₁ = 7 ∧ x₂ = 2 ∧ m₂ = 3) ∨ (x₁ = 1 ∧ m₁ = 3 ∧ x₂ = 1 ∧ m₂ = 2) := by
  constructor
  · intro heq
    set z₁ : ℚ := 1 / (m₁ : ℚ)
    set z₂ : ℚ := 1 / (m₂ : ℚ)
    have hm₁_pos : (0 : ℚ) < (m₁ : ℚ) := by exact_mod_cast (by omega : 0 < m₁)
    have hm₂_pos : (0 : ℚ) < (m₂ : ℚ) := by exact_mod_cast (by omega : 0 < m₂)
    have hz₁0 : 0 < z₁ := one_div_pos.mpr hm₁_pos
    have hz₂0 : 0 < z₂ := one_div_pos.mpr hm₂_pos
    have hz₁₂ : z₁ < z₂ := one_div_lt_one_div_of_lt hm₂_pos (by exact_mod_cast hlt)
    have hz₂1 : z₂ < 1 := (div_lt_one hm₂_pos).mpr (by exact_mod_cast (by omega : 1 < m₂))
    have heqQ : (x₁ : ℝ) * arctan (z₁ : ℝ) + (x₂ : ℝ) * arctan (z₂ : ℝ) = π / 4 := by
      simpa [z₁, z₂] using heq
    have hx₁ : x₁ ≠ 0 := fun h0 ↦ single_weight_ne_pi_div_four hz₂0 hz₂1
      (by rw [h0, Rat.cast_zero, zero_mul, zero_add] at heqQ; exact heqQ)
    have hx₂ : x₂ ≠ 0 := fun h0 ↦ single_weight_ne_pi_div_four hz₁0 (hz₁₂.trans hz₂1)
      (by rw [h0, Rat.cast_zero, zero_mul, add_zero] at heqQ; exact heqQ)
    have hs₁ : IsTwoPowerShiftRat z₁ := by
      convert isTwoPowerShiftRat_two_pow_div 0 m₁ (by omega) using 1; simp [z₁]
    have hs₂ : IsTwoPowerShiftRat z₂ := by
      convert isTwoPowerShiftRat_two_pow_div 0 m₂ (by omega) using 1; simp [z₂]
    rcases two_power_machin_eq_pi_div_four_iff.mp
        ⟨hx₁, hx₂, hz₁0, hz₁₂, hz₂1, hs₁, hs₂, heqQ⟩ with
      hsp | ⟨a₂, ha₂, hfam⟩ | ⟨a₂, ha₂, hfam⟩
    · rw [mem_twoPowerMachinSporadic_iff] at hsp
      rcases hsp with h | h | h | h | h | h | h | h | h | h <;>
        simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, hz1_eq, rfl, hz2_eq⟩ := h <;>
        dsimp only [z₁, z₂] at hz1_eq hz2_eq <;>
        field_simp [hm₁_pos.ne', hm₂_pos.ne'] at hz1_eq hz2_eq <;>
        norm_cast at hz1_eq hz2_eq <;> try omega
      · exact Or.inl ⟨rfl, by omega, rfl, by omega⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega, rfl, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl, by omega⟩))
    · exfalso; rw [twoPowerMachinFamilyOne_apply] at hfam; simp only [Prod.mk.injEq] at hfam
      have h2 := nat_eq_of_one_div_eq_div m₂ (2 ^ a₂) (2 ^ a₂ + 1) (by omega)
        (Nat.le_add_left 1 _) (by push_cast; exact hfam.2.2.2)
      nlinarith [Nat.le_self_pow (by omega : a₂ ≠ 0) 2]
    · rw [twoPowerMachinFamilyTwo_apply] at hfam; simp only [Prod.mk.injEq] at hfam
      obtain ⟨rfl, hz1_eq, rfl, hz2_eq⟩ := hfam
      have hp : 2 ≤ 2 ^ a₂ := Nat.le_self_pow (by omega) 2
      have h2 := nat_eq_of_one_div_eq_div m₂ (2 ^ a₂ - 1) (2 ^ a₂) (by omega) (by omega) (by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ a₂), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        exact hz2_eq)
      have hmul : (2 ^ a₂ - 1) * 2 ≤ (2 ^ a₂ - 1) * m₂ := Nat.mul_le_mul_left _ hm₂
      rw [h2] at hmul
      obtain rfl : a₂ = 1 := by
        by_contra hne
        have : 2 ^ 2 ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ a₂)
        omega
      dsimp only [z₁] at hz1_eq; norm_num at hz1_eq
      have h1 := nat_eq_of_one_div_eq_div m₁ 1 3 (by omega) (by decide)
        (by simpa [one_div] using hz1_eq)
      exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, rfl, by omega⟩))
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> push_cast <;>
      first | linarith [machin_two_term_formula] | linarith [hermann_two_term_formula]
            | linarith [hutton_two_term_formula] | linarith [euler_two_term_formula]

/-- Størmer's complete two-term unit-fraction classification: for all rationals `x₁, x₂` and
natural numbers `m₁, m₂ ≥ 2`, `x₁ * arctan (1 / m₁) + x₂ * arctan (1 / m₂) = π / 4` holds if and
only if `(x₁, m₁, x₂, m₂)` is one of the four classical formulas (up to swapping the two terms). -/
theorem stormer_two_term_unit_fraction_iff {x₁ x₂ : ℚ} {m₁ m₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) :
    (x₁ : ℝ) * arctan (1 / (m₁ : ℝ)) + (x₂ : ℝ) * arctan (1 / (m₂ : ℝ)) = π / 4 ↔
      (x₁ = -1 ∧ m₁ = 239 ∧ x₂ = 4 ∧ m₂ = 5) ∨ (x₁ = 4 ∧ m₁ = 5 ∧ x₂ = -1 ∧ m₂ = 239) ∨
      (x₁ = -1 ∧ m₁ = 7 ∧ x₂ = 2 ∧ m₂ = 2) ∨ (x₁ = 2 ∧ m₁ = 2 ∧ x₂ = -1 ∧ m₂ = 7) ∨
      (x₁ = 1 ∧ m₁ = 7 ∧ x₂ = 2 ∧ m₂ = 3) ∨ (x₁ = 2 ∧ m₁ = 3 ∧ x₂ = 1 ∧ m₂ = 7) ∨
      (x₁ = 1 ∧ m₁ = 3 ∧ x₂ = 1 ∧ m₂ = 2) ∨ (x₁ = 1 ∧ m₁ = 2 ∧ x₂ = 1 ∧ m₂ = 3) := by
  constructor
  · intro heq
    rcases lt_trichotomy m₂ m₁ with hlt | rfl | hgt
    · rcases (stormer_two_term_unit_fraction_lt_iff hm₂ hlt).mp heq with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
    · exfalso
      have hm₂_pos : (0 : ℚ) < (m₂ : ℚ) := by exact_mod_cast (by omega : 0 < m₂)
      exact single_weight_ne_pi_div_four (one_div_pos.mpr hm₂_pos)
        ((div_lt_one hm₂_pos).mpr (by exact_mod_cast (by omega : 1 < m₂)))
        (x := x₁ + x₂) (by push_cast; linear_combination heq)
    · have heq_swap :
          (x₂ : ℝ) * arctan (1 / (m₂ : ℝ)) + (x₁ : ℝ) * arctan (1 / (m₁ : ℝ)) = π / 4 := by
        linarith
      rcases (stormer_two_term_unit_fraction_lt_iff hm₁ hgt).mp heq_swap with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> push_cast <;>
      first | linarith [machin_two_term_formula] | linarith [hermann_two_term_formula]
            | linarith [hutton_two_term_formula] | linarith [euler_two_term_formula]

/-- Section 2 equal-argument exclusion (`\label{sec:powers2}`, line 240): for `z ∈ ℚ ∩ (0, 1]`,
`arctan z / π ∈ ℚ \ {0}` holds if and only if `z = 1`. -/
theorem arctan_rat_eq_rat_mul_pi_of_pos_le_one {z : ℚ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (∃ q : ℚ, q ≠ 0 ∧ arctan (z : ℝ) = (q : ℝ) * π) ↔ z = 1 := by
  constructor
  · rintro ⟨q, _, hq⟩
    by_contra hne
    exact arctan_rat_ne_rat_mul_pi hz0 (lt_of_le_of_ne hz1 hne) q hq
  · rintro rfl
    exact ⟨1 / 4, by norm_num, by push_cast; rw [arctan_one]; ring⟩

/-- When `z₁ = z₂ = z ∈ ℚ ∩ (0, 1)`, no rational linear combination
`x₁ * arctan z + x₂ * arctan z` can equal `π / 4` (`\label{sec:powers2}`, line 240). -/
theorem not_rat_mul_arctan_self_eq_pi_div_four {x₁ x₂ z : ℚ} (hz0 : 0 < z) (hz1 : z < 1) :
    (x₁ : ℝ) * arctan (z : ℝ) + (x₂ : ℝ) * arctan (z : ℝ) ≠ π / 4 := by
  simpa [add_mul] using single_weight_ne_pi_div_four (x := x₁ + x₂) hz0 hz1

end Papers.arxiv_2302_00154
