module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Jason Shi, Thotsaporn Aek
   Thanatipanonda, Andrew Tu, "Two Games on Arithmetic Functions: SALIQUANT and NONTOTIENT",
   arXiv:2309.01231v1, https://arxiv.org/abs/2309.01231. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01231.Saliquant
public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime

/-!
# Fundamental Theorem of SALIQUANT, Density Bounds, and Open Conjectures

This module formalizes Section 3 (*The Fundamental Theorem of SALIQUANT and density of values*) of
`Games_Crew.tex` under standard Lean axioms:

1. **The rational parameter family `saliquantFormula` (`f(a, b, m)`)**:
   - Defines `saliquantFormula (a : ℚ) (b : ℤ) (m : ℕ) : ℚ` matching the paper's expression
     `m / (2*m + 1) * ((2*a + 1) * 2^b - 1) + 1 / (2*m + 1) * ((2*a + 1) * 2^(b - 1) - a - 1)`,
     together with its simplified form
     `(2 * a + 1) * 2 ^ (b - 1) - ((2 * a + 1) / (2 * m + 1) + 1) / 2`.
   - Proves the `a = -1/2` intercept identity `saliquantFormula (-1/2) b m = -1/2`, strict
     monotonicity in `m` for `a > -1/2`, unconditional non-integrality at `b = 0` for all integer
     `a : ℤ` (`not_exists_int_saliquantFormula_zero`), and the `m → ∞` limit `a`
     (`((2 * a + 1) - 1) / 2`) when `b = 0` (`tendsto_saliquantFormula_zero_real`).
2. **The Fundamental Theorem of SALIQUANT (Theorem 3.1) and Corollaries**:
   - `saliquantSG_odd_mul_two_pow_formula`: for all `a : ℕ` and `b ≥ 1`, there exists `m : ℕ`
     with `(saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula a b m`.
   - `saliquantSG_odd_mul_two_pow_eq_divisor`: equivalent divisor form
     `saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - (d + 1) / 2` for some odd
     divisor `d ∣ 2 * a + 1`.
   - Specializes to `a = 0` (`saliquantSG_two_pow_from_fundamental`), the tight range bounds
     `saliquantSG_odd_mul_two_pow_bounds` (Corollary 3.2), and `b = 1`
     (`saliquantSG_four_mul_add_two_formula`, Corollary 3.3).
3. **Density sets `saliquantSet` (`S_{b,m}`) and `1 / (2 * m + 1)` density upper bound**:
   - Defines `saliquantSet b m` as
     `{a : ℕ | (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula a b m}`.
   - Shows `a ∈ saliquantSet b m → a ≡ m [MOD 2 * m + 1]` for `b ≥ 1`, and proves that the upper
     natural density (and lower asymptotic density, as well as any asymptotic density) of
     `saliquantSet b m` is at most `1 / (2 * m + 1)` (`upperNaturalDensity_saliquantSet_le`).
4. **The parameter `saliquantParam` (`M(a, b)`) and open conjectures**:
   - Proves existence and uniqueness of `m : ℕ` realizing `(saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) =
     saliquantFormula a b m` for `b ≥ 1`, defines `saliquantParam (a b : ℕ)` (`M(a, b)`), verifies
     exact algebraic rules and concrete benchmark values (`saliquantParam_eq_zero_of_small`,
     `saliquantParam_ten_eq_zero_or_one`, `saliquantParam_table_checks`), and states the paper's
     two open conjectures as canonical `Prop` predicates (`SaliquantDensityConjecture`,
     `SaliquantEventualZeroConjecture`) together with unconditional proved cases.

## Main declarations

- `saliquantFormula`, `saliquantFormula_def`, `saliquantFormula_eq_sub`,
  `saliquantFormula_neg_half`, `saliquantFormula_strictMono_m`,
  `not_exists_int_saliquantFormula_zero`, `tendsto_saliquantFormula_zero_real`
- `saliquantSG_odd_mul_two_pow_formula`, `saliquantSG_odd_mul_two_pow_eq_divisor`,
  `saliquantSG_odd_mul_two_pow_rat_divisor`, `saliquantSG_two_pow_from_fundamental`,
  `saliquantSG_odd_mul_two_pow_bounds`, `saliquantSG_odd_mul_two_pow_nat_bounds`,
  `saliquantSG_four_mul_add_two_formula`
- `saliquantSet`, `saliquantSet_def`, `mem_saliquantSet`, `saliquantSet_subset_modEq`,
  `upperNaturalDensity_saliquantSet_le`, `lowerAsymptoticDensity_saliquantSet_le`,
  `le_of_hasAsymptoticDensity_saliquantSet`
- `existsUnique_saliquantParam`, `saliquantParam`, `saliquantParam_def`, `saliquantParam_spec`,
  `saliquantParam_eq_iff`, `saliquantParam_eq_zero_of_small`, `saliquantParam_ten_eq_zero_or_one`,
  `saliquantParam_table_checks`
- `SaliquantDensityConjecture`, `saliquantDensityConjecture_def`, `SaliquantEventualZeroConjecture`,
  `saliquantEventualZeroConjecture_def`, `saliquantEventualZeroConjecture_holds_small`

## Source correspondence

- `Games_Crew.tex` (Section 3):
  - Fundamental Theorem (Theorem 3.1): `saliquantFormula`,
    `saliquantSG_odd_mul_two_pow_formula`, `saliquantSG_odd_mul_two_pow_eq_divisor`,
    `saliquantSG_odd_mul_two_pow_rat_divisor`.
  - Edge cases `a = 0`, `b = 0`, monotonicity in `m`, and `a = -1/2` intercept:
    `saliquantSG_two_pow_from_fundamental`, `not_exists_int_saliquantFormula_zero`,
    `tendsto_saliquantFormula_zero_real`, `saliquantFormula_strictMono_m`,
    `saliquantFormula_neg_half`.
  - Bounds corollary (Corollary 3.2): `saliquantSG_odd_mul_two_pow_bounds`,
    `saliquantSG_odd_mul_two_pow_nat_bounds`.
  - Case `b = 1` (Corollary 3.3): `saliquantSG_four_mul_add_two_formula`.
  - Sets `S_{b,m}` and `1 / (2m + 1)` density upper bound (Lemma 3.4): `saliquantSet`,
    `saliquantSet_subset_modEq`, `upperNaturalDensity_saliquantSet_le`,
    `lowerAsymptoticDensity_saliquantSet_le`, `le_of_hasAsymptoticDensity_saliquantSet`.
  - Parameter `M(a,b)` and benchmark values: `saliquantParam`, `saliquantParam_spec`,
    `saliquantParam_eq_iff`, `saliquantParam_eq_zero_of_small`,
    `saliquantParam_ten_eq_zero_or_one`, `saliquantParam_table_checks`.
  - Open conjectures (Conjecture 1 and Conjecture 2): `SaliquantDensityConjecture`,
    `SaliquantEventualZeroConjecture`. See `README.md` for formalization notes on Table 1 and
    Conjecture 2.
-/

@[expose] public section

namespace Papers.arxiv_2309_01231

open Filter Topology

/-! ### 1. The Rational Formula `saliquantFormula` (`f(a, b, m)`) -/

section Formula

/-- The rational function `f(a, b, m)` appearing in the Fundamental Theorem of **SALIQUANT**:
`(m/(2*m+1))*((2*a+1)*2^b - 1) + (1/(2*m+1))*((2*a+1)*2^(b-1) - a - 1)`.
Taking `b : ℤ` covers both the game domain `b ≥ 1` and the `b = 0` limit remark. -/
def saliquantFormula (a : ℚ) (b : ℤ) (m : ℕ) : ℚ :=
  (m : ℚ) / (2 * m + 1) * ((2 * a + 1) * (2 : ℚ) ^ b - 1) +
    1 / (2 * m + 1) * ((2 * a + 1) * (2 : ℚ) ^ (b - 1) - a - 1)

/-- Definitional unfolding of `saliquantFormula`. -/
lemma saliquantFormula_def (a : ℚ) (b : ℤ) (m : ℕ) :
    saliquantFormula a b m =
      (m : ℚ) / (2 * m + 1) * ((2 * a + 1) * (2 : ℚ) ^ b - 1) +
        1 / (2 * m + 1) * ((2 * a + 1) * (2 : ℚ) ^ (b - 1) - a - 1) := rfl

private lemma two_mul_m_add_one_ne_zero (m : ℕ) : (2 * (m : ℚ) + 1) ≠ 0 := by
  positivity

/-- Simplified subtraction form matching the second line of the Fundamental Theorem:
`saliquantFormula a b m = (2 * a + 1) * 2 ^ (b - 1) - ((2 * a + 1) / (2 * m + 1) + 1) / 2`. -/
theorem saliquantFormula_eq_sub (a : ℚ) (b : ℤ) (m : ℕ) :
    saliquantFormula a b m =
      (2 * a + 1) * (2 : ℚ) ^ (b - 1) - ((2 * a + 1) / (2 * m + 1) + 1) / 2 := by
  have hm : (2 * (m : ℚ) + 1) ≠ 0 := two_mul_m_add_one_ne_zero m
  have hb : (2 : ℚ) ^ b = 2 * (2 : ℚ) ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      zpow_one, mul_comm]
  rw [saliquantFormula_def, hb]
  field_simp [hm]
  ring

/-- The common line intercept at `a = -1/2`: `saliquantFormula (-1/2) b m = -1/2` for all `b, m`. -/
@[simp, grind =]
theorem saliquantFormula_neg_half (b : ℤ) (m : ℕ) :
    saliquantFormula (-1 / 2) b m = -1 / 2 := by
  rw [saliquantFormula_eq_sub]
  norm_num

/-- At `m = 0`, `saliquantFormula a (b : ℕ) 0` simplifies to `(2 * a + 1) * 2 ^ (b - 1) - a - 1`.
-/
@[simp, grind =]
theorem saliquantFormula_zero_m (a : ℚ) {b : ℕ} (hb : 1 ≤ b) :
    saliquantFormula a (b : ℤ) 0 = (2 * a + 1) * (2 : ℚ) ^ (b - 1 : ℕ) - a - 1 := by
  have hb' : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
  rw [saliquantFormula_def, hb', zpow_natCast]
  norm_num

/-- At `b = 1`, `saliquantFormula a 1 m = ((4 * m + 1) * a + m) / (2 * m + 1)`. -/
@[simp, grind =]
theorem saliquantFormula_one (a : ℚ) (m : ℕ) :
    saliquantFormula a 1 m = ((4 * m + 1) * a + m) / (2 * m + 1) := by
  have hm : (2 * (m : ℚ) + 1) ≠ 0 := two_mul_m_add_one_ne_zero m
  rw [saliquantFormula_eq_sub]
  norm_num
  field_simp [hm]
  ring

/-- At `a = 0` and `b ≥ 1`,
`saliquantFormula 0 (b : ℤ) m = 2 ^ (b - 1) - (1 / (2 * m + 1) + 1) / 2`. -/
theorem saliquantFormula_zero_a {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    saliquantFormula 0 (b : ℤ) m =
      (2 : ℚ) ^ (b - 1 : ℕ) - (1 / (2 * m + 1) + 1) / 2 := by
  have hb' : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
  rw [saliquantFormula_eq_sub, hb', zpow_natCast]
  ring

/-- Integer-numerator form for `saliquantFormula a (b : ℤ) m` when `a : ℕ` and `b ≥ 1`:
`(2 * m + 1) * saliquantFormula a b m = (2 * m + 1) * (2 * a + 1) * 2 ^ (b - 1) - a - m - 1`. -/
theorem two_mul_add_one_mul_saliquantFormula (a : ℕ) {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    (2 * (m : ℚ) + 1) * saliquantFormula (a : ℚ) (b : ℤ) m =
      ((2 * m + 1 : ℕ) : ℚ) * ((2 * a + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (b - 1 : ℕ) - a - m - 1 := by
  have hm : (2 * (m : ℚ) + 1) ≠ 0 := two_mul_m_add_one_ne_zero m
  have hb' : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
  rw [saliquantFormula_eq_sub, hb', zpow_natCast]
  push_cast
  field_simp [hm]
  ring

/-- For fixed `a > -1/2` and any `b : ℤ`, `m ↦ saliquantFormula a b m` is strictly increasing. -/
theorem saliquantFormula_strictMono_m {a : ℚ} (ha : -1 / 2 < a) (b : ℤ) :
    StrictMono (saliquantFormula a b) := by
  intro m₁ m₂ hlt
  rw [saliquantFormula_eq_sub, saliquantFormula_eq_sub]
  have hm₁ : (0 : ℚ) < 2 * m₁ + 1 := by positivity
  have hm₂ : (0 : ℚ) < 2 * m₂ + 1 := by positivity
  have hm_lt : (2 * (m₁ : ℚ) + 1) < 2 * m₂ + 1 := by
    have : (m₁ : ℚ) < m₂ := Nat.cast_lt.mpr hlt
    linarith
  have ha2 : (0 : ℚ) < 2 * a + 1 := by linarith
  have hdiv : (2 * a + 1) / (2 * m₂ + 1) < (2 * a + 1) / (2 * m₁ + 1) :=
    div_lt_div_of_pos_left ha2 hm₁ hm_lt
  linarith

/-- For fixed `a ≥ -1/2` and any `b : ℤ`, `m ↦ saliquantFormula a b m` is monotone. -/
theorem saliquantFormula_mono_m {a : ℚ} (ha : -1 / 2 ≤ a) (b : ℤ) :
    Monotone (saliquantFormula a b) := by
  rcases lt_or_eq_of_le ha with hlt | rfl
  · exact (saliquantFormula_strictMono_m hlt b).monotone
  · intro m₁ m₂ _
    rw [show -1 / 2 = (-1 / 2 : ℚ) from rfl]
    simp

/-- Lower bound: for `a ≥ -1/2`, `b ≥ 1`, and any `m : ℕ`,
`(2 * a + 1) * 2 ^ (b - 1) - a - 1 ≤ saliquantFormula a b m`. -/
theorem ge_saliquantFormula_zero_m {a : ℚ} (ha : -1 / 2 ≤ a) {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    (2 * a + 1) * (2 : ℚ) ^ (b - 1 : ℕ) - a - 1 ≤ saliquantFormula a (b : ℤ) m := by
  rw [← saliquantFormula_zero_m a hb]
  exact saliquantFormula_mono_m ha (b : ℤ) (Nat.zero_le m)

/-- Strict upper bound: for `a > -1/2` and any `b : ℤ`, `m : ℕ`,
`saliquantFormula a b m < (2 * a + 1) * 2 ^ (b - 1) - 1 / 2`. -/
theorem saliquantFormula_lt_upper {a : ℚ} (ha : -1 / 2 < a) (b : ℤ) (m : ℕ) :
    saliquantFormula a b m < (2 * a + 1) * (2 : ℚ) ^ (b - 1) - 1 / 2 := by
  rw [saliquantFormula_eq_sub]
  have hpos : 0 < (2 * a + 1) / (2 * (m : ℚ) + 1) := by
    apply div_pos <;> linarith [show (0 : ℚ) ≤ m by exact Nat.cast_nonneg m]
  linarith

/-- At `b = 0`, for any integer `a : ℤ` and `m : ℕ`, `saliquantFormula a 0 m` is never an integer:
clearing `2 * (2 * m + 1)` equates the odd integer `2 * a + 1` to `2 * (2 * m + 1) * (a - z)`. -/
theorem not_exists_int_saliquantFormula_zero (a : ℤ) (m : ℕ) :
    ¬ ∃ z : ℤ, saliquantFormula (a : ℚ) 0 m = z := by
  rintro ⟨z, hz⟩
  have hm : (2 * (m : ℚ) + 1) ≠ 0 := two_mul_m_add_one_ne_zero m
  rw [saliquantFormula_eq_sub, zero_sub, zpow_neg_one] at hz
  have hq : ((2 * (2 * m + 1) * (a - z) : ℤ) : ℚ) = ((2 * a + 1 : ℤ) : ℚ) := by
    push_cast
    field_simp [hm] at hz
    linarith
  have hint : 2 * ((2 * (m : ℤ) + 1) * (a - z)) = 2 * a + 1 := by
    have : 2 * (2 * (m : ℤ) + 1) * (a - z) = 2 * a + 1 := by exact_mod_cast hq
    linarith
  omega

/-- Even when `b = 0` and `a : ℕ`, as `m → ∞` the real values `(saliquantFormula a 0 m : ℝ)`
converge to `a = ((2 * a + 1) - 1) / 2`, matching `saliquantSG (2 * a + 1) = a`. -/
theorem tendsto_saliquantFormula_zero_real (a : ℚ) :
    Tendsto (fun m : ℕ ↦ (saliquantFormula a 0 m : ℝ)) atTop (𝓝 (a : ℝ)) := by
  have hfun : (fun m : ℕ ↦ (saliquantFormula a 0 m : ℝ)) =
      fun m : ℕ ↦ (a : ℝ) - ((2 * (a : ℝ) + 1) / (2 * (m : ℝ) + 1)) / 2 := by
    funext m
    rw [saliquantFormula_eq_sub, zero_sub, zpow_neg_one]
    push_cast
    ring
  rw [hfun]
  have hden : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hdiv : Tendsto (fun m : ℕ ↦ ((2 * (a : ℝ) + 1) / (2 * (m : ℝ) + 1)) / 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (2 * (a : ℝ) + 1) / (2 * (m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa using h0.div_const 2
  simpa using tendsto_const_nhds.sub hdiv

end Formula

/-! ### 2. The Fundamental Theorem of SALIQUANT and Corollaries -/

section FundamentalTheorem

/-- **Fundamental Theorem of SALIQUANT**, divisor form: for all `a : ℕ` and `b ≥ 1`, there
exists an odd divisor `d ∣ 2 * a + 1` (equivalently `2 * a + 1 = q * d` for odd `q = 2 * m + 1`)
such that `saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - (d + 1) / 2`. -/
theorem saliquantSG_odd_mul_two_pow_eq_divisor (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ∃ d : ℕ, d ∣ 2 * a + 1 ∧ Odd d ∧
      saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - (d + 1) / 2 := by
  have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
    have h : b = (b - 1).succ := by omega
    conv_lhs => rw [h, Nat.pow_succ']
  have hn : (2 * a + 1) * 2 ^ b = 2 * ((2 * a + 1) * 2 ^ (b - 1)) := by
    rw [hpow]
    ring
  set M := (2 * a + 1) * 2 ^ (b - 1)
  have hM : 1 ≤ M := Nat.mul_pos (by omega) (Nat.one_le_two_pow)
  set X := saliquantSG ((2 * a + 1) * 2 ^ b)
  have hlt : 2 * X < (2 * a + 1) * 2 ^ b :=
    two_mul_saliquantSG_lt (Nat.mul_pos (by omega) (Nat.one_le_two_pow))
  have hXM : X < M := by omega
  set k := M - X
  have hsum : saliquantSG (2 * M) + k = M := by
    have hX2M : saliquantSG (2 * M) = X := by rw [← hn]
    rw [hX2M]
    dsimp [k]
    omega
  have hdvd : 2 * k - 1 ∣ M := dvd_of_saliquantSG_two_mul_add hM hsum
  set d := 2 * k - 1
  have hd_odd : Odd d := ⟨k - 1, by omega⟩
  have hcop : Nat.Coprime d (2 ^ (b - 1)) := hd_odd.coprime_two_right.pow_right (b - 1)
  have hd_dvd : d ∣ 2 * a + 1 := by
    have hdvd' : d ∣ 2 ^ (b - 1) * (2 * a + 1) := by
      simpa only [M, mul_comm] using hdvd
    exact hcop.dvd_mul_left.mp hdvd'
  refine ⟨d, hd_dvd, hd_odd, ?_⟩
  have hd1 : d + 1 = 2 * k := by omega
  omega

/-- **Fundamental Theorem of SALIQUANT**, rational `saliquantFormula` form: for all `a : ℕ` and
`b ≥ 1`, there exists `m : ℕ` such that
`(saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula a b m`. -/
theorem saliquantSG_odd_mul_two_pow_formula (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ∃ m : ℕ, (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula (a : ℚ) (b : ℤ) m := by
  obtain ⟨d, hd_dvd, hd_odd, hX⟩ := saliquantSG_odd_mul_two_pow_eq_divisor a hb
  obtain ⟨q, hq⟩ := hd_dvd
  have hq_odd : Odd q := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨r, rfl⟩ := hnot
    have h2 : 2 ∣ 2 * a + 1 := ⟨d * r, by rw [hq]; ring⟩
    omega
  obtain ⟨m, hm_eq⟩ := hq_odd
  refine ⟨m, ?_⟩
  obtain ⟨u, hu⟩ := hd_odd
  have hd_half : (d + 1) / 2 = u + 1 := by omega
  have hd_le : d ≤ 2 * a + 1 := Nat.le_of_dvd (by omega) ⟨q, hq⟩
  have hpow1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  have hle_M : u + 1 ≤ (2 * a + 1) * 2 ^ (b - 1) := by nlinarith
  have h2Xq : 2 * (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) =
      2 * ((2 * (a : ℚ) + 1) * (2 : ℚ) ^ (b - 1 : ℕ)) - ((d : ℚ) + 1) := by
    have hnat : 2 * saliquantSG ((2 * a + 1) * 2 ^ b) + (d + 1) =
        2 * ((2 * a + 1) * 2 ^ (b - 1)) := by
      rw [hX, hd_half]
      omega
    have hqcast : ((2 * saliquantSG ((2 * a + 1) * 2 ^ b) + (d + 1) : ℕ) : ℚ) =
        ((2 * ((2 * a + 1) * 2 ^ (b - 1)) : ℕ) : ℚ) := Nat.cast_inj.mpr hnat
    push_cast at hqcast
    linarith
  have hdq : (d : ℚ) = (2 * (a : ℚ) + 1) / (2 * (m : ℚ) + 1) := by
    have hq_nat : 2 * a + 1 = d * (2 * m + 1) := by
      rw [hq, hm_eq]
    have hq_rat : (2 * (a : ℚ) + 1) = (d : ℚ) * (2 * (m : ℚ) + 1) := by
      exact_mod_cast hq_nat
    have hm_ne : (2 * (m : ℚ) + 1) ≠ 0 := two_mul_m_add_one_ne_zero m
    field_simp [hm_ne]
    linarith
  have hb' : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
  rw [saliquantFormula_eq_sub, hb', zpow_natCast, ← hdq]
  linarith

/-- Rational divisor form of the Fundamental Theorem: for all `a : ℕ` and `b ≥ 1`, there exists
`d : ℕ` dividing `2 * a + 1` (hence odd) such that
`(saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = (2 * a + 1) * 2 ^ (b - 1) - (d + 1) / 2`. -/
theorem saliquantSG_odd_mul_two_pow_rat_divisor (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ∃ d : ℕ, d ∣ 2 * a + 1 ∧
      (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) =
        (2 * (a : ℚ) + 1) * (2 : ℚ) ^ (b - 1 : ℕ) - ((d : ℚ) + 1) / 2 := by
  obtain ⟨d, hd_dvd, hd_odd, hX⟩ := saliquantSG_odd_mul_two_pow_eq_divisor a hb
  refine ⟨d, hd_dvd, ?_⟩
  obtain ⟨u, hu⟩ := hd_odd
  have hd_half : (d + 1) / 2 = u + 1 := by omega
  have hd_le : d ≤ 2 * a + 1 := Nat.le_of_dvd (by omega) hd_dvd
  have hpow1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  have hle_M : u + 1 ≤ (2 * a + 1) * 2 ^ (b - 1) := by nlinarith
  have hnat : 2 * saliquantSG ((2 * a + 1) * 2 ^ b) + (d + 1) =
      2 * ((2 * a + 1) * 2 ^ (b - 1)) := by
    rw [hX, hd_half]
    omega
  have hqcast : ((2 * saliquantSG ((2 * a + 1) * 2 ^ b) + (d + 1) : ℕ) : ℚ) =
      ((2 * ((2 * a + 1) * 2 ^ (b - 1)) : ℕ) : ℚ) := Nat.cast_inj.mpr hnat
  push_cast at hqcast
  linarith

/-- Derivation of the `2 ^ b` formula (`a = 0`) from the Fundamental Theorem
`saliquantSG_odd_mul_two_pow_eq_divisor`. -/
theorem saliquantSG_two_pow_from_fundamental {b : ℕ} (hb : 1 ≤ b) :
    saliquantSG (2 ^ b) = 2 ^ (b - 1) - 1 := by
  obtain ⟨d, hd, _, hX⟩ := saliquantSG_odd_mul_two_pow_eq_divisor 0 hb
  have hd1 : d = 1 := Nat.dvd_one.mp hd
  rw [hd1] at hX
  simpa using hX

/-- Uniform range bounds from `saliquantFormula` monotonicity: for all `a : ℕ` and `b ≥ 1`,
`((2*a+1) * 2^b)/2 - a - 1 ≤ saliquantSG ((2*a+1) * 2^b) < ((2*a+1) * 2^b)/2 - 1/2`. -/
theorem saliquantSG_odd_mul_two_pow_bounds (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ((2 * (a : ℚ) + 1) * (2 : ℚ) ^ b) / 2 - a - 1 ≤ (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) ∧
      (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) < ((2 * (a : ℚ) + 1) * (2 : ℚ) ^ b) / 2 - 1 / 2 := by
  obtain ⟨m, hm⟩ := saliquantSG_odd_mul_two_pow_formula a hb
  have ha_ge : (-1 / 2 : ℚ) ≤ (a : ℚ) := by
    have : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    linarith
  have ha_gt : (-1 / 2 : ℚ) < (a : ℚ) := by
    have : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    linarith
  have hpow : (2 : ℚ) ^ b / 2 = (2 : ℚ) ^ (b - 1 : ℕ) := by
    have hb_eq : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb_eq, pow_succ]
    ring
  have hlo := ge_saliquantFormula_zero_m ha_ge hb m
  have hhi := saliquantFormula_lt_upper ha_gt (b : ℤ) m
  have hb' : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
  rw [hb', zpow_natCast] at hhi
  rw [hm]
  constructor
  · have : ((2 * (a : ℚ) + 1) * (2 : ℚ) ^ b) / 2 = (2 * (a : ℚ) + 1) * (2 : ℚ) ^ (b - 1 : ℕ) := by
      rw [mul_div_assoc, hpow]
    linarith
  · have : ((2 * (a : ℚ) + 1) * (2 : ℚ) ^ b) / 2 = (2 * (a : ℚ) + 1) * (2 : ℚ) ^ (b - 1 : ℕ) := by
      rw [mul_div_assoc, hpow]
    linarith

/-- Natural-number form of `saliquantSG_odd_mul_two_pow_bounds`. -/
theorem saliquantSG_odd_mul_two_pow_nat_bounds (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (2 * a + 1) * 2 ^ (b - 1) - a - 1 ≤ saliquantSG ((2 * a + 1) * 2 ^ b) ∧
      saliquantSG ((2 * a + 1) * 2 ^ b) ≤ (2 * a + 1) * 2 ^ (b - 1) - 1 := by
  have ⟨hlo, hhi⟩ := saliquantSG_odd_mul_two_pow_bounds a hb
  have hpow : (2 : ℚ) ^ b / 2 = (2 : ℚ) ^ (b - 1 : ℕ) := by
    have hb_eq : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb_eq, pow_succ]
    ring
  have hpow1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  have hle_sub : a + 1 ≤ (2 * a + 1) * 2 ^ (b - 1) := by nlinarith
  have hlo_q : (((2 * a + 1) * 2 ^ (b - 1) - a - 1 : ℕ) : ℚ) ≤
      (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have : ((2 * (a : ℚ) + 1) * (2 : ℚ) ^ b) / 2 = (2 * (a : ℚ) + 1) * (2 : ℚ) ^ (b - 1 : ℕ) := by
      rw [mul_div_assoc, hpow]
    linarith
  have hhi_nat : saliquantSG ((2 * a + 1) * 2 ^ b) ≤ (2 * a + 1) * 2 ^ (b - 1) - 1 := by
    have hlt_q : (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) <
        (2 * (a : ℚ) + 1) * (2 : ℚ) ^ (b - 1 : ℕ) - 1 / 2 := by
      have : ((2 * (a : ℚ) + 1) * (2 : ℚ) ^ b) / 2 =
          (2 * (a : ℚ) + 1) * (2 : ℚ) ^ (b - 1 : ℕ) := by
        rw [mul_div_assoc, hpow]
      linarith
    have hnat_lt : saliquantSG ((2 * a + 1) * 2 ^ b) < (2 * a + 1) * 2 ^ (b - 1) := by
      exact_mod_cast (show (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) <
        ((2 * a + 1) * 2 ^ (b - 1) : ℕ) by push_cast; linarith)
    omega
  exact ⟨Nat.cast_le.mp hlo_q, hhi_nat⟩

/-- Specialization of the Fundamental Theorem to `b = 1` (`4 * a + 2`): for every `a : ℕ`, there
exists `m : ℕ` with `(saliquantSG (4 * a + 2) : ℚ) = ((4 * m + 1) * a + m) / (2 * m + 1)`. -/
theorem saliquantSG_four_mul_add_two_formula (a : ℕ) :
    ∃ m : ℕ, (saliquantSG (4 * a + 2) : ℚ) = ((4 * (m : ℚ) + 1) * a + m) / (2 * m + 1) := by
  obtain ⟨m, hm⟩ := saliquantSG_odd_mul_two_pow_formula a (b := 1) le_rfl
  refine ⟨m, ?_⟩
  rw [show (2 * a + 1) * 2 ^ 1 = 4 * a + 2 by ring] at hm
  rw [hm, show ((1 : ℕ) : ℤ) = 1 from rfl, saliquantFormula_one]

end FundamentalTheorem

/-! ### 3. Density Sets `S_{b,m}` and the `1 / (2 * m + 1)` Upper Bound -/

section Density

open ProbabilityTheory Dynamics

/-- The set `S_{b, m} = {a ∈ ℕ | (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula a b m}`
for `b : ℕ`, `m : ℕ`. -/
def saliquantSet (b m : ℕ) : Set ℕ :=
  {a : ℕ | (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula (a : ℚ) (b : ℤ) m}

/-- Definitional unfolding of `saliquantSet`. -/
lemma saliquantSet_def (b m : ℕ) :
    saliquantSet b m =
      {a : ℕ | (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula (a : ℚ) (b : ℤ) m} := rfl

/-- Membership characterization for `saliquantSet`. -/
@[simp, grind =]
theorem mem_saliquantSet {b m a : ℕ} :
    a ∈ saliquantSet b m ↔
      (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula (a : ℚ) (b : ℤ) m := .rfl

/-- Congruential constraint for the density upper bound: if `b ≥ 1` and `a ∈ saliquantSet b m`,
then `a ≡ m [MOD 2 * m + 1]`. -/
theorem saliquantSet_subset_modEq {b m : ℕ} (hb : 1 ≤ b) :
    saliquantSet b m ⊆ {a : ℕ | a ≡ m [MOD 2 * m + 1]} := by
  intro a ha
  rw [mem_saliquantSet] at ha
  have hmul := two_mul_add_one_mul_saliquantFormula a hb m
  rw [← ha] at hmul
  have hnat_q : (((2 * m + 1) * saliquantSG ((2 * a + 1) * 2 ^ b) + a + m + 1 : ℕ) : ℚ) =
      ((((2 * m + 1) * (2 * a + 1) * 2 ^ (b - 1)) : ℕ) : ℚ) := by
    have hmul' : (2 * (m : ℚ) + 1) * (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) =
        (2 * (m : ℚ) + 1) * (2 * (a : ℚ) + 1) * (2 : ℚ) ^ (b - 1 : ℕ) - a - m - 1 := by
      rw [hmul]
      push_cast
      ring
    push_cast
    linarith
  have hnat : (2 * m + 1) * saliquantSG ((2 * a + 1) * 2 ^ b) + a + m + 1 =
      (2 * m + 1) * (2 * a + 1) * 2 ^ (b - 1) :=
    Nat.cast_injective hnat_q
  have hmul_le : saliquantSG ((2 * a + 1) * 2 ^ b) ≤ (2 * a + 1) * 2 ^ (b - 1) := by
    have hpos : 1 ≤ (2 * a + 1) * 2 ^ b := Nat.mul_pos (Nat.succ_pos _) Nat.one_le_two_pow
    have hlt := two_mul_saliquantSG_lt hpos
    have hpow2 : (2 * a + 1) * 2 ^ b = 2 * ((2 * a + 1) * 2 ^ (b - 1)) := by
      have h : b = (b - 1).succ := by omega
      conv_lhs => rw [h, Nat.pow_succ']
      ring
    linarith [hlt, hpow2]
  have hdiv : 2 * m + 1 ∣ a + m + 1 := by
    refine ⟨(2 * a + 1) * 2 ^ (b - 1) - saliquantSG ((2 * a + 1) * 2 ^ b), ?_⟩
    have hadd_eq : (2 * m + 1) * saliquantSG ((2 * a + 1) * 2 ^ b) +
        (2 * m + 1) * ((2 * a + 1) * 2 ^ (b - 1) - saliquantSG ((2 * a + 1) * 2 ^ b)) =
        (2 * m + 1) * (2 * a + 1) * 2 ^ (b - 1) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hmul_le]
      ring
    omega
  rw [Set.mem_ofPred_eq, Nat.ModEq]
  have hsum : a + (m + 1) = (a + m + 1) := by omega
  have hmod : (a + m + 1) % (2 * m + 1) = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hsum_mod : (a % (2 * m + 1) + (m + 1) % (2 * m + 1)) % (2 * m + 1) = 0 := by
    rw [← Nat.add_mod, hsum, hmod]
  have hlt_a : a % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt a (by omega)
  have hlt_m : m % (2 * m + 1) = m := Nat.mod_eq_of_lt (by omega)
  by_cases hm0 : m = 0
  · subst hm0
    simp [Nat.mod_one]
  · have hm1_eq : (m + 1) % (2 * m + 1) = m + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1_eq] at hsum_mod
    have hdiv_sum : 2 * m + 1 ∣ a % (2 * m + 1) + (m + 1) := Nat.dvd_of_mod_eq_zero hsum_mod
    obtain ⟨q, hq⟩ := hdiv_sum
    have hq_pos : 1 ≤ q := by
      by_contra! hq0
      have : q = 0 := by omega
      subst this
      omega
    have hq_le : q ≤ 1 := by
      by_contra! hq2
      have : (2 * m + 1) * 2 ≤ (2 * m + 1) * q := Nat.mul_le_mul_left _ hq2
      omega
    have : q = 1 := by omega
    subst this
    omega

/-- Upper natural density of `saliquantSet b m` is at most `1 / (2 * m + 1)` for `b ≥ 1`. -/
theorem upperNaturalDensity_saliquantSet_le {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    upperNaturalDensity (saliquantSet b m) ≤ 1 / ((2 * m + 1 : ℕ) : ℝ) := by
  have hmod := hasAsymptoticDensity_mod (m := 2 * m + 1) (by omega) m
  have hmono : upperNaturalDensity (saliquantSet b m) ≤
      upperNaturalDensity {a : ℕ | a ≡ m [MOD 2 * m + 1]} :=
    upperNaturalDensity_mono (saliquantSet_subset_modEq hb)
  have hset : {a : ℕ | a ≡ m [MOD 2 * m + 1]} = {a : ℕ | a % (2 * m + 1) = m % (2 * m + 1)} :=
    rfl
  rw [hset, hmod.upperNaturalDensity_eq] at hmono
  exact hmono

/-- Lower asymptotic density of `saliquantSet b m` is at most `1 / (2 * m + 1)` for `b ≥ 1`. -/
theorem lowerAsymptoticDensity_saliquantSet_le {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    lowerAsymptoticDensity (saliquantSet b m) ≤ 1 / ((2 * m + 1 : ℕ) : ℝ) :=
  (lowerAsymptoticDensity_le_upperNaturalDensity _).trans (upperNaturalDensity_saliquantSet_le hb m)

/-- If `saliquantSet b m` has asymptotic density `d` (`b ≥ 1`), then `d ≤ 1 / (2 * m + 1)`. -/
theorem le_of_hasAsymptoticDensity_saliquantSet {b : ℕ} (hb : 1 ≤ b) {m : ℕ} {d : ℝ}
    (hd : HasAsymptoticDensity (saliquantSet b m) d) :
    d ≤ 1 / ((2 * m + 1 : ℕ) : ℝ) := by
  rw [← hd.upperNaturalDensity_eq]
  exact upperNaturalDensity_saliquantSet_le hb m

end Density

/-! ### 4. The Parameter `M(a, b)`, Exact Table Checks, and Open Conjectures -/

section ParameterAndConjectures

/-- Existence and uniqueness of `m : ℕ` satisfying
`(saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula a b m` for `b ≥ 1`. -/
theorem existsUnique_saliquantParam (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ∃! m : ℕ, (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula (a : ℚ) (b : ℤ) m := by
  obtain ⟨m, hm⟩ := saliquantSG_odd_mul_two_pow_formula a hb
  refine ⟨m, hm, fun m' hm' ↦ ?_⟩
  have ha_gt : (-1 / 2 : ℚ) < (a : ℚ) := by
    have : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    linarith
  have hinj := (saliquantFormula_strictMono_m ha_gt (b : ℤ)).injective
  exact hinj (hm'.symm.trans hm)

/-- The parameter function `M(a, b)` (`saliquantParam a b`), defined as the unique `m : ℕ` with
`(saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula a b m` when `b ≥ 1`
(and `0` at `b = 0`). -/
noncomputable def saliquantParam (a b : ℕ) : ℕ :=
  by classical exact if h : 1 ≤ b then (existsUnique_saliquantParam a h).choose else 0

/-- Definitional unfolding of `saliquantParam`. -/
lemma saliquantParam_def (a b : ℕ) :
    saliquantParam a b =
      by classical exact if h : 1 ≤ b then (existsUnique_saliquantParam a h).choose else 0 := rfl

/-- Specification of `saliquantParam a b` for `b ≥ 1`:
`(saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula a b (saliquantParam a b)`. -/
theorem saliquantParam_spec (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) =
      saliquantFormula (a : ℚ) (b : ℤ) (saliquantParam a b) := by
  classical
  rw [saliquantParam_def, dite_eq_left hb]
  exact (existsUnique_saliquantParam a hb).choose_spec.1

/-- Characterization of `saliquantParam a b = m` for `b ≥ 1`:
`saliquantParam a b = m ↔ (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula a b m`
(equivalently `a ∈ saliquantSet b m`). -/
theorem saliquantParam_eq_iff {a b m : ℕ} (hb : 1 ≤ b) :
    saliquantParam a b = m ↔
      (saliquantSG ((2 * a + 1) * 2 ^ b) : ℚ) = saliquantFormula (a : ℚ) (b : ℤ) m := by
  constructor
  · rintro rfl
    exact saliquantParam_spec a hb
  · intro hm
    exact (existsUnique_saliquantParam a hb).unique (saliquantParam_spec a hb) hm

/-- Membership in `saliquantSet b m` (`b ≥ 1`) holds if and only if `saliquantParam a b = m`. -/
theorem mem_saliquantSet_iff_saliquantParam {a b m : ℕ} (hb : 1 ≤ b) :
    a ∈ saliquantSet b m ↔ saliquantParam a b = m :=
  (saliquantParam_eq_iff hb).symm

/-- For `a ∈ {0, 1, 2, 4}` and every `b ≥ 1`, `saliquantParam a b = 0`. -/
theorem saliquantParam_eq_zero_of_small {a b : ℕ} (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4)
    (hb : 1 ≤ b) : saliquantParam a b = 0 := by
  rw [saliquantParam_eq_iff hb, saliquantFormula_zero_m _ hb,
    saliquantSG_odd_mul_two_pow_small ha hb]
  have hpow1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  have hle : a + 1 ≤ (2 * a + 1) * 2 ^ (b - 1) := by nlinarith
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- For `a = 10` and every `b ≥ 1`, `saliquantParam 10 b` is either `0` or `1`. -/
theorem saliquantParam_ten_eq_zero_or_one {b : ℕ} (hb : 1 ≤ b) :
    saliquantParam 10 b = 0 ∨ saliquantParam 10 b = 1 := by
  rcases saliquantSG_21_mul_two_pow hb with h | h
  · left
    rw [saliquantParam_eq_iff hb, saliquantFormula_zero_m _ hb, show (2 * 10 + 1 : ℕ) = 21 by rfl,
      h]
    have hpow1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · right
    rw [saliquantParam_eq_iff hb, show (2 * 10 + 1 : ℕ) = 21 by rfl, h]
    have hpow1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub (by omega)]
    rw [saliquantFormula_eq_sub]
    have hb' : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
    rw [hb', zpow_natCast]
    push_cast
    ring

private lemma saliquantSG_two_mul_from_eval {n v : ℕ} (hn : n < 43)
    (h : ([0, 0, 0, 1, 1, 2, 1, 3, 3, 4, 2, 5, 4, 6, 6, 7, 7, 8, 4, 9, 7, 10, 5, 11, 10,
      12, 12, 13, 10, 14, 13, 15, 15, 16, 8, 17, 13, 18, 9, 19, 17, 20, 17] :
        List ℕ)[n]? = some v) :
    saliquantSG n = v :=
  saliquantSG_eq_of_table_42 hn h

/-- Verified benchmark evaluations of `saliquantParam` (`M(a, b)`) for `b = 1` (`3 ≤ a ≤ 11`),
together with `M(3, 2) = 0` and `M(4, 2) = 0` (using `p = 23 ≡ 5 [MOD 6]` at `a = 11, b = 1`). -/
theorem saliquantParam_table_checks :
    saliquantParam 3 1 = 3 ∧
      saliquantParam 4 1 = 0 ∧
      saliquantParam 5 1 = 0 ∧
      saliquantParam 6 1 = 6 ∧
      saliquantParam 7 1 = 2 ∧
      saliquantParam 8 1 = 0 ∧
      saliquantParam 9 1 = 0 ∧
      saliquantParam 10 1 = 1 ∧
      saliquantParam 11 1 = 0 ∧
      saliquantParam 3 2 = 0 ∧
      saliquantParam 4 2 = 0 := by
  have h14 : saliquantSG 14 = 6 := saliquantSG_14
  have h22 : saliquantSG 22 = 5 := saliquantSG_two_mul_from_eval (by decide) rfl
  have h26 : saliquantSG 26 = 12 := saliquantSG_two_mul_from_eval (by decide) rfl
  have h30 : saliquantSG 30 = 13 := saliquantSG_30
  have h34 : saliquantSG 34 = 8 := saliquantSG_two_mul_from_eval (by decide) rfl
  have h38 : saliquantSG 38 = 9 := saliquantSG_two_mul_from_eval (by decide) rfl
  have h42 : saliquantSG 42 = 17 := saliquantSG_42
  have h28 : saliquantSG 28 = 10 := saliquantSG_two_mul_from_eval (by decide) rfl
  have h46 : saliquantSG 46 = 11 := by
    have hp23 : Nat.Prime 23 := by norm_num
    have h := saliquantSG_two_mul_prime_of_mod_six hp23 (by decide : 23 ≡ 5 [MOD 6])
    simpa using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [saliquantParam_eq_iff (by decide), show (2 * 3 + 1) * 2 ^ 1 = 14 by decide, h14,
      show ((1 : ℕ) : ℤ) = 1 from rfl, saliquantFormula_one]
    norm_num
  · exact saliquantParam_eq_zero_of_small (.inr (.inr (.inr rfl))) (by decide)
  · rw [saliquantParam_eq_iff (by decide), show (2 * 5 + 1) * 2 ^ 1 = 22 by decide, h22,
      show ((1 : ℕ) : ℤ) = 1 from rfl, saliquantFormula_one]
    norm_num
  · rw [saliquantParam_eq_iff (by decide), show (2 * 6 + 1) * 2 ^ 1 = 26 by decide, h26,
      show ((1 : ℕ) : ℤ) = 1 from rfl, saliquantFormula_one]
    norm_num
  · rw [saliquantParam_eq_iff (by decide), show (2 * 7 + 1) * 2 ^ 1 = 30 by decide, h30,
      show ((1 : ℕ) : ℤ) = 1 from rfl, saliquantFormula_one]
    norm_num
  · rw [saliquantParam_eq_iff (by decide), show (2 * 8 + 1) * 2 ^ 1 = 34 by decide, h34,
      show ((1 : ℕ) : ℤ) = 1 from rfl, saliquantFormula_one]
    norm_num
  · rw [saliquantParam_eq_iff (by decide), show (2 * 9 + 1) * 2 ^ 1 = 38 by decide, h38,
      show ((1 : ℕ) : ℤ) = 1 from rfl, saliquantFormula_one]
    norm_num
  · rw [saliquantParam_eq_iff (by decide), show (2 * 10 + 1) * 2 ^ 1 = 42 by decide, h42,
      show ((1 : ℕ) : ℤ) = 1 from rfl, saliquantFormula_one]
    norm_num
  · rw [saliquantParam_eq_iff (by decide), show (2 * 11 + 1) * 2 ^ 1 = 46 by decide, h46,
      show ((1 : ℕ) : ℤ) = 1 from rfl, saliquantFormula_one]
    norm_num
  · rw [saliquantParam_eq_iff (by decide), show (2 * 3 + 1) * 2 ^ 2 = 28 by decide, h28,
      saliquantFormula_zero_m _ (by decide)]
    norm_num
  · exact saliquantParam_eq_zero_of_small (.inr (.inr (.inr rfl))) (by decide)

open ProbabilityTheory in
/-- **SALIQUANT Density Conjecture** (Ellis–Shi–Thanatipanonda–Tu 2023, `arXiv:2309.01231v1`): for
every `b ≥ 1`, `saliquantSet b 0` has positive asymptotic natural density, while for every `m ≥ 1`,
`saliquantSet b m` has asymptotic natural density `0` and is nonempty.
(Formalized as a `Prop` predicate.) -/
def SaliquantDensityConjecture : Prop :=
  ∀ b : ℕ, 1 ≤ b →
    (∃ d : ℝ, 0 < d ∧ HasAsymptoticDensity (saliquantSet b 0) d) ∧
      ∀ m : ℕ, 1 ≤ m → HasAsymptoticDensity (saliquantSet b m) 0 ∧ (saliquantSet b m).Nonempty

open ProbabilityTheory in
/-- Definitional unfolding of `SaliquantDensityConjecture`. -/
lemma saliquantDensityConjecture_def :
    SaliquantDensityConjecture ↔
      ∀ b : ℕ, 1 ≤ b →
        (∃ d : ℝ, 0 < d ∧ HasAsymptoticDensity (saliquantSet b 0) d) ∧
          ∀ m : ℕ, 1 ≤ m →
            HasAsymptoticDensity (saliquantSet b m) 0 ∧ (saliquantSet b m).Nonempty :=
  Iff.rfl

/-- **SALIQUANT Eventual-Zero Conjecture** (Ellis–Shi–Thanatipanonda–Tu 2023, `arXiv:2309.01231v1`):
for every `a ≥ 1`, for all sufficiently large `b`, `saliquantParam a b = 0`, equivalently
`saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - a - 1`.
(Formalized as a `Prop` predicate.) -/
def SaliquantEventualZeroConjecture : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    saliquantParam a b = 0 ∧ saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - a - 1

/-- Definitional unfolding of `SaliquantEventualZeroConjecture`. -/
lemma saliquantEventualZeroConjecture_def :
    SaliquantEventualZeroConjecture ↔
      ∀ a : ℕ, 1 ≤ a → ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
        saliquantParam a b = 0 ∧
          saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - a - 1 :=
  Iff.rfl

/-- Unconditionally proved cases `a ∈ {0, 1, 2, 4}` of the eventual-zero behavior (`B = 1`). -/
theorem saliquantEventualZeroConjecture_holds_small {a : ℕ} (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4) :
    ∀ b : ℕ, 1 ≤ b →
      saliquantParam a b = 0 ∧
        saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - a - 1 :=
  fun _ hb ↦ ⟨saliquantParam_eq_zero_of_small ha hb, saliquantSG_odd_mul_two_pow_small ha hb⟩

/-- Conditional on `SaliquantEventualZeroConjecture`, for every `a ≥ 1`, only finitely many `b ≥ 1`
have `saliquantParam a b ≠ 0`. -/
theorem finite_saliquantParam_ne_zero_of_conjecture (h : SaliquantEventualZeroConjecture)
    {a : ℕ} (ha : 1 ≤ a) : Set.Finite {b : ℕ | 1 ≤ b ∧ saliquantParam a b ≠ 0} := by
  obtain ⟨B, hB⟩ := (saliquantEventualZeroConjecture_def.mp h) a ha
  refine (Set.finite_Iio B).subset fun b hb ↦ ?_
  rw [Set.mem_Iio]
  by_contra! hge
  exact hb.2 (hB b hge).1

end ParameterAndConjectures

end Papers.arxiv_2309_01231
