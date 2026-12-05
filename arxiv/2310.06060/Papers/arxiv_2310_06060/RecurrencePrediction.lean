module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasushi Ieno, "Research for a set of
   particular primitive Pythagorean triples", arXiv:2310.06060 (v1),
   https://arxiv.org/abs/2310.06060v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06060.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predicting the Recurrence Relation for Leg Difference 7

This module formalizes Section 1 of Yasushi Ieno, *Research for a set of particular primitive
Pythagorean triples* (`arXiv:2310.06060v1`), deriving `u (n + 2) = 6 * u (n + 1) - u n` with dual
seeds `(5, 13)` and `(5, 17)` for hypotenuses of positive primitive Pythagorean triples satisfying
`y = x + 7`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_06060.isDiffSevenPrimitiveTriple_five_twelve_thirteen`,
  `IsDiffSevenPrimitiveTriple.eq_five_twelve_thirteen_of_le_thirteen`: concrete triples and
  minimality of `(5, 12, 13)`.
* `Papers.arxiv_2310_06060.charRootPos`, `charRootNeg`, `binetCoeffPos`, `binetCoeffNeg`,
  `binet_linear_system_iff`, `binet_closed_form`: characteristic roots and Binet closed form.
* `Papers.arxiv_2310_06060.leg_sq_add_seven_iff_two_mul_sq_sub`,
  `leg_eq_radical_of_sq_add_seven_sq`, `two_mul_sq_sub_fortyNine_discriminant`: reduction of
  `m^2 + (m + 7)^2 = a^2` to `2 * a^2 - 49 = d^2` with odd `d > 7`.
* `Papers.arxiv_2310_06060.eight_mul_binet_cross_term`, `param_B_eq_neg_one_of_const`,
  `param_A_eq_iff_thirteen`, `param_A_eq_iff_seventeen`, `not_exists_pos_nat_eq_2693_div_49`,
  `not_exists_pos_nat_eq_309533_div_2401`: parameter classification and fractional rejection.
* `Papers.arxiv_2310_06060.seqA_strictMono`, `seqB_strictMono`, `seventeen_not_mem_seqA`,
  `discSeqA`, `discSeqB`, `two_mul_seqA_sq_sub_fortyNine_eq_sub_sq`,
  `two_mul_seqB_sq_sub_fortyNine_eq_sub_sq`: monotonicity and discriminant identities.

## Source correspondence

* `pythagorean_seven.tex`, Section 1, L60–83, L177, L190–196, L232: concrete triples & minimality.
* `pythagorean_seven.tex`, Section 1, Eqs. (2)–(3) (L84–116, L143–145, L198–211): Binet system.
* `pythagorean_seven.tex`, Section 1, Eqs. (4)–(5) (L118–141): leg quadratic identity and `d_n^2`.
* `pythagorean_seven.tex`, Section 1, L146–172, L212–227: cross-term constancy and `A, B` values.
* `pythagorean_seven.tex`, Section 1, Eqs. (6)–(9) (L173–196, L228–245): `(7)` and `(9)`.

## Formalization Notes

Four minor typographical slips in intermediate display lines of Section 1 in `arXiv:2310.06060v1`
are recorded with counterexamples alongside their repaired forms:
* L130: `\sqrt{a_n^2 - 49}` instead of `\sqrt{2 a_n^2 - 49}` (`errata_sec1_L130_counterexample`,
  `leg_radical_product_eq`).
* L153: factor `4` instead of `8` before `a x_+^n b x_-^n` (`errata_sec1_L153_counterexample`).
* L155/L159: omitted parentheses in `25(A^2 - 4)` (`errata_sec1_L159_counterexample`).
* L214: copied `(5A - 26)^2` instead of `(5A - 34)^2` (`errata_sec1_L214_counterexample`).
-/

public section

namespace Papers.arxiv_2310_06060

/-! ### Concrete Primitive Triples and Minimality of `(5, 12, 13)` -/

/-- `(5, 12, 13)` is a positive primitive Pythagorean triple with leg difference `7`. -/
theorem isDiffSevenPrimitiveTriple_five_twelve_thirteen : IsDiffSevenPrimitiveTriple 5 12 13 := by
  rw [isDiffSevenPrimitiveTriple_iff_spec]; decide

/-- `(48, 55, 73)` is a positive primitive Pythagorean triple with leg difference `7`. -/
theorem isDiffSevenPrimitiveTriple_fortyEight_fiftyFive_seventyThree :
    IsDiffSevenPrimitiveTriple 48 55 73 := by
  rw [isDiffSevenPrimitiveTriple_iff_spec]; decide

/-- `(8, 15, 17)` is a positive primitive Pythagorean triple with leg difference `7`. -/
theorem isDiffSevenPrimitiveTriple_eight_fifteen_seventeen :
    IsDiffSevenPrimitiveTriple 8 15 17 := by
  rw [isDiffSevenPrimitiveTriple_iff_spec]; decide

/-- `(65, 72, 97)` is a positive primitive Pythagorean triple with leg difference `7`. -/
theorem isDiffSevenPrimitiveTriple_sixtyFive_seventyTwo_ninetySeven :
    IsDiffSevenPrimitiveTriple 65 72 97 := by
  rw [isDiffSevenPrimitiveTriple_iff_spec]; decide

/-- Every positive primitive Pythagorean triple `(x, y, z)` with `y = x + 7` satisfies `5 ≤ x`. -/
theorem IsDiffSevenPrimitiveTriple.five_le_left {x y z : ℤ}
    (h : IsDiffSevenPrimitiveTriple x y z) : 5 ≤ x := by
  rw [isDiffSevenPrimitiveTriple_iff_spec] at h
  rcases h with ⟨hsq, hy, hx, _, hz, _⟩
  rw [hy] at hsq; by_contra hlt; push Not at hlt
  interval_cases x
  · rcases (by omega : z ≤ 8 ∨ 9 ≤ z) with h1 | h1 <;> nlinarith
  · rcases (by omega : z ≤ 9 ∨ 10 ≤ z) with h1 | h1 <;> nlinarith
  · rcases (by omega : z ≤ 10 ∨ 11 ≤ z) with h1 | h1 <;> nlinarith
  · rcases (by omega : z ≤ 11 ∨ 12 ≤ z) with h1 | h1 <;> nlinarith

/-- Every positive primitive Pythagorean triple `(x, y, z)` with `y = x + 7` satisfies `12 ≤ y`. -/
theorem IsDiffSevenPrimitiveTriple.twelve_le_middle {x y z : ℤ}
    (h : IsDiffSevenPrimitiveTriple x y z) : 12 ≤ y := by
  have hx := h.five_le_left; rw [isDiffSevenPrimitiveTriple_iff] at h; omega

/-- Every positive primitive Pythagorean triple `(x, y, z)` with `y = x + 7` satisfies `13 ≤ z`. -/
theorem IsDiffSevenPrimitiveTriple.thirteen_le_hyp {x y z : ℤ}
    (h : IsDiffSevenPrimitiveTriple x y z) : 13 ≤ z := by
  have hx := h.five_le_left; have hy := h.twelve_le_middle
  rw [isDiffSevenPrimitiveTriple_iff_spec] at h
  rcases h with ⟨hsq, _, _, _, hz, _⟩; by_contra hlt; push Not at hlt; nlinarith

/-- `(5, 12, 13)` is the unique positive primitive Pythagorean triple with `y = x + 7` and
hypotenuse at most `13`. -/
theorem IsDiffSevenPrimitiveTriple.eq_five_twelve_thirteen_of_le_thirteen {x y z : ℤ}
    (h : IsDiffSevenPrimitiveTriple x y z) (hz : z ≤ 13) : (x, y, z) = (5, 12, 13) := by
  have hz13 : z = 13 := le_antisymm hz h.thirteen_le_hyp
  have hx5 : 5 ≤ x := h.five_le_left
  rw [isDiffSevenPrimitiveTriple_iff_spec] at h; rcases h with ⟨hsq, hy, _, _, _, _⟩
  have hx_eq : x = 5 := by rw [hy, hz13] at hsq; nlinarith
  simp [hx_eq, show y = 12 by omega, hz13]

/-! ### General Second-Order Recurrence, Characteristic Roots, and Binet System -/

/-- Upper characteristic root `(A + \sqrt{A^2 + 4B}) / 2` of `x^2 = A x + B`. -/
noncomputable def charRootPos (A B : ℝ) : ℝ := (A + Real.sqrt (A ^ 2 + 4 * B)) / 2

theorem charRootPos_def (A B : ℝ) :
    charRootPos A B = (A + Real.sqrt (A ^ 2 + 4 * B)) / 2 := by rfl

/-- Lower characteristic root `(A - \sqrt{A^2 + 4B}) / 2` of `x^2 = A x + B`. -/
noncomputable def charRootNeg (A B : ℝ) : ℝ := (A - Real.sqrt (A ^ 2 + 4 * B)) / 2

theorem charRootNeg_def (A B : ℝ) :
    charRootNeg A B = (A - Real.sqrt (A ^ 2 + 4 * B)) / 2 := by rfl

/-- When `0 ≤ A^2 + 4B`, `charRootPos A B` satisfies `x^2 = A x + B`. -/
theorem charRootPos_sq {A B : ℝ} (hΔ : 0 ≤ A ^ 2 + 4 * B) :
    (charRootPos A B) ^ 2 = A * charRootPos A B + B := by
  rw [charRootPos_def]; nlinarith [Real.sq_sqrt hΔ]

/-- When `0 ≤ A^2 + 4B`, `charRootNeg A B` satisfies `x^2 = A x + B`. -/
theorem charRootNeg_sq {A B : ℝ} (hΔ : 0 ≤ A ^ 2 + 4 * B) :
    (charRootNeg A B) ^ 2 = A * charRootNeg A B + B := by
  rw [charRootNeg_def]; nlinarith [Real.sq_sqrt hΔ]

/-- Sum of the characteristic roots `charRootPos A B + charRootNeg A B = A`. -/
theorem charRootPos_add_charRootNeg (A B : ℝ) :
    charRootPos A B + charRootNeg A B = A := by
  rw [charRootPos_def, charRootNeg_def]; ring

/-- Product of the characteristic roots `charRootPos A B * charRootNeg A B = -B` when
`0 ≤ A^2 + 4B`. -/
theorem charRootPos_mul_charRootNeg {A B : ℝ} (hΔ : 0 ≤ A ^ 2 + 4 * B) :
    charRootPos A B * charRootNeg A B = -B := by
  rw [charRootPos_def, charRootNeg_def]; nlinarith [Real.sq_sqrt hΔ]

/-- Difference of the characteristic roots equals `\sqrt{A^2 + 4B}`. -/
theorem charRootPos_sub_charRootNeg (A B : ℝ) :
    charRootPos A B - charRootNeg A B = Real.sqrt (A ^ 2 + 4 * B) := by
  rw [charRootPos_def, charRootNeg_def]; ring

/-- Coefficient of `(charRootPos A B)^n` in Binet's closed form for initial values `(a₀, a₁)`. -/
noncomputable def binetCoeffPos (a₀ a₁ A B : ℝ) : ℝ :=
  (2 * a₁ - a₀ * A + a₀ * Real.sqrt (A ^ 2 + 4 * B)) / (2 * Real.sqrt (A ^ 2 + 4 * B))

theorem binetCoeffPos_def (a₀ a₁ A B : ℝ) :
    binetCoeffPos a₀ a₁ A B =
      (2 * a₁ - a₀ * A + a₀ * Real.sqrt (A ^ 2 + 4 * B)) / (2 * Real.sqrt (A ^ 2 + 4 * B)) := by rfl

/-- Coefficient of `(charRootNeg A B)^n` in Binet's closed form for initial values `(a₀, a₁)`. -/
noncomputable def binetCoeffNeg (a₀ a₁ A B : ℝ) : ℝ :=
  (a₀ * A - 2 * a₁ + a₀ * Real.sqrt (A ^ 2 + 4 * B)) / (2 * Real.sqrt (A ^ 2 + 4 * B))

theorem binetCoeffNeg_def (a₀ a₁ A B : ℝ) :
    binetCoeffNeg a₀ a₁ A B =
      (a₀ * A - 2 * a₁ + a₀ * Real.sqrt (A ^ 2 + 4 * B)) / (2 * Real.sqrt (A ^ 2 + 4 * B)) := by rfl

/-- Unique solvability of the simultaneous linear system `a + b = a₀`,
`a * charRootPos A B + b * charRootNeg A B = a₁` when `0 < A^2 + 4B`. -/
theorem binet_linear_system_iff {a₀ a₁ A B a b : ℝ} (hΔ : 0 < A ^ 2 + 4 * B) :
    (a + b = a₀ ∧ a * charRootPos A B + b * charRootNeg A B = a₁) ↔
      (a = binetCoeffPos a₀ a₁ A B ∧ b = binetCoeffNeg a₀ a₁ A B) := by
  set s := Real.sqrt (A ^ 2 + 4 * B)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔ)
  have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs
  have h4s : 4 * s ≠ 0 := mul_ne_zero (by norm_num) hs
  rw [charRootPos_def, charRootNeg_def, binetCoeffPos_def, binetCoeffNeg_def]
  constructor
  · rintro ⟨hab, hlin⟩
    have hb_eq : b = a₀ - a := by linarith
    rw [hb_eq] at hlin ⊢
    exact ⟨(eq_div_iff h2s).mpr (by linarith), (eq_div_iff h2s).mpr (by linarith)⟩
  · rintro ⟨rfl, rfl⟩
    have ha_mul := div_mul_cancel₀ (2 * a₁ - a₀ * A + a₀ * s) h2s
    have hb_mul := div_mul_cancel₀ (a₀ * A - 2 * a₁ + a₀ * s) h2s
    refine ⟨mul_right_cancel₀ h2s (by linarith), mul_right_cancel₀ h4s ?_⟩
    linear_combination (A + s) * ha_mul + (A - s) * hb_mul

/-- Explicit Binet coefficients `(a, b)` for initial seed `(a₀, a₁) = (5, 13)`. -/
theorem binetCoeff_five_thirteen (A B : ℝ) :
    binetCoeffPos 5 13 A B =
        (26 - 5 * A + 5 * Real.sqrt (A ^ 2 + 4 * B)) / (2 * Real.sqrt (A ^ 2 + 4 * B)) ∧
      binetCoeffNeg 5 13 A B =
        (5 * A - 26 + 5 * Real.sqrt (A ^ 2 + 4 * B)) / (2 * Real.sqrt (A ^ 2 + 4 * B)) := by
  rw [binetCoeffPos_def, binetCoeffNeg_def]; constructor <;> ring

/-- Explicit Binet coefficients `(a, b)` for initial seed `(a₀, a₁) = (5, 17)`. -/
theorem binetCoeff_five_seventeen (A B : ℝ) :
    binetCoeffPos 5 17 A B =
        (34 - 5 * A + 5 * Real.sqrt (A ^ 2 + 4 * B)) / (2 * Real.sqrt (A ^ 2 + 4 * B)) ∧
      binetCoeffNeg 5 17 A B =
        (5 * A - 34 + 5 * Real.sqrt (A ^ 2 + 4 * B)) / (2 * Real.sqrt (A ^ 2 + 4 * B)) := by
  rw [binetCoeffPos_def, binetCoeffNeg_def]; constructor <;> ring

/-- Binet's closed-form formula for any real sequence solving `u (n + 2) = A * u (n + 1) + B * u n`
when `0 < A^2 + 4B`. -/
theorem binet_closed_form {a₀ a₁ A B : ℝ} {u : ℕ → ℝ} (hΔ : 0 < A ^ 2 + 4 * B)
    (h0 : u 0 = a₀) (h1 : u 1 = a₁) (hrec : ∀ n : ℕ, u (n + 2) = A * u (n + 1) + B * u n)
    (n : ℕ) :
    u n = binetCoeffPos a₀ a₁ A B * (charRootPos A B) ^ n +
      binetCoeffNeg a₀ a₁ A B * (charRootNeg A B) ^ n := by
  have ⟨hc0, hc1⟩ := (binet_linear_system_iff (a₀ := a₀) (a₁ := a₁)
    (a := binetCoeffPos a₀ a₁ A B) (b := binetCoeffNeg a₀ a₁ A B) hΔ).mpr ⟨rfl, rfl⟩
  have hrp := charRootPos_sq (le_of_lt hΔ); have hrn := charRootNeg_sq (le_of_lt hΔ)
  let f : ℕ → ℝ := fun k ↦
    binetCoeffPos a₀ a₁ A B * (charRootPos A B) ^ k +
      binetCoeffNeg a₀ a₁ A B * (charRootNeg A B) ^ k
  have hpair : ∀ k : ℕ, u k = f k ∧ u (k + 1) = f (k + 1) := by
    intro k; induction k with
    | zero =>
      dsimp [f]; simp only [pow_zero, mul_one, pow_one]; exact ⟨by linarith, by linarith⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩; rw [hrec m, ih.1, ih.2]; dsimp [f]
      rw [pow_add (charRootPos A B) m 2, hrp, pow_add (charRootNeg A B) m 2, hrn,
        pow_succ, pow_succ]; ring
  exact (hpair n).1

/-! ### Leg Quadratic Transformation and Source Erratum at L130 -/

/-- Every positive primitive Pythagorean triple `(x, y, z)` with `y = x + 7` yields a positive
integer leg `m` satisfying `m^2 + (m + 7)^2 = z^2`. -/
theorem IsDiffSevenPrimitiveTriple.exists_pos_leg_sq_eq {x y z : ℤ}
    (h : IsDiffSevenPrimitiveTriple x y z) : ∃ m : ℤ, 0 < m ∧ m ^ 2 + (m + 7) ^ 2 = z ^ 2 := by
  rw [isDiffSevenPrimitiveTriple_iff_spec] at h
  rcases h with ⟨hsq, hy, hx, _, _, _⟩; exact ⟨x, hx, by rw [← hy]; exact hsq⟩

/-- Integer equivalence between `m^2 + (m + 7)^2 = a^2` and `a^2 - 49 = 2 * (m * (m + 7))`. -/
theorem leg_sq_add_seven_iff_half_diff (m a : ℤ) :
    m ^ 2 + (m + 7) ^ 2 = a ^ 2 ↔ a ^ 2 - 49 = 2 * (m * (m + 7)) := by
  constructor <;> intro h <;> linarith

/-- Integer equivalence between `m^2 + (m + 7)^2 = a^2` and `2 * a^2 - 49 = (2 * m + 7)^2`. -/
theorem leg_sq_add_seven_iff_two_mul_sq_sub (m a : ℤ) :
    m ^ 2 + (m + 7) ^ 2 = a ^ 2 ↔ 2 * a ^ 2 - 49 = (2 * m + 7) ^ 2 := by
  constructor <;> intro h <;> linarith

/-- Counterexample to the literal unscaled radical product formula in the intermediate display line:
at `(5, 12, 13)`, omitting the factor `2` before `13^2` inside the square root gives `71 / 4`
rather than `5 * (5 + 7) = 60`. -/
theorem errata_sec1_L130_counterexample :
    IsDiffSevenPrimitiveTriple 5 12 13 ∧
      ((Real.sqrt ((13 : ℝ) ^ 2 - 49) - 7) / 2) *
        ((Real.sqrt ((13 : ℝ) ^ 2 - 49) - 7) / 2 + 7) ≠ (5 : ℝ) * (5 + 7) := by
  refine ⟨isDiffSevenPrimitiveTriple_five_twelve_thirteen, ?_⟩
  rw [show ((Real.sqrt ((13 : ℝ) ^ 2 - 49) - 7) / 2) *
      ((Real.sqrt ((13 : ℝ) ^ 2 - 49) - 7) / 2 + 7) =
      (Real.sqrt ((13 : ℝ) ^ 2 - 49) ^ 2 - 49) / 4 by ring, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Sharp repaired radical product identity: when `49 ≤ 2 * a^2`, substituting
`(\sqrt{2 a^2 - 49} - 7) / 2` into `m * (m + 7)` yields `(a^2 - 49) / 2`. -/
theorem leg_radical_product_eq {a : ℝ} (ha : 49 ≤ 2 * a ^ 2) :
    ((Real.sqrt (2 * a ^ 2 - 49) - 7) / 2) *
      ((Real.sqrt (2 * a ^ 2 - 49) - 7) / 2 + 7) = (a ^ 2 - 49) / 2 := by
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 2 * a ^ 2 - 49)]

/-- Positive leg recovery formula `m = (\sqrt{2 a^2 - 49} - 7) / 2` from `m^2 + (m + 7)^2 = a^2`
with `0 < m`. -/
theorem leg_eq_radical_of_sq_add_seven_sq {m a : ℤ} (hm : 0 < m)
    (hsq : m ^ 2 + (m + 7) ^ 2 = a ^ 2) :
    (m : ℝ) = (Real.sqrt (2 * (a : ℝ) ^ 2 - 49) - 7) / 2 := by
  have hd_real : 2 * (a : ℝ) ^ 2 - 49 = (2 * (m : ℝ) + 7) ^ 2 := by
    exact_mod_cast (leg_sq_add_seven_iff_two_mul_sq_sub m a).mp hsq
  have hm_pos : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hm
  rw [hd_real, Real.sqrt_sq (by linarith)]; ring

/-- For integers `m, a` with `0 < m` and `m^2 + (m + 7)^2 = a^2`, the discriminant companion
`d = 2 * m + 7` satisfies `2 * a^2 - 49 = d^2`, `7 < d`, and `Odd d`. -/
theorem two_mul_sq_sub_fortyNine_discriminant {m a : ℤ} (hm : 0 < m)
    (hsq : m ^ 2 + (m + 7) ^ 2 = a ^ 2) :
    2 * a ^ 2 - 49 = (2 * m + 7) ^ 2 ∧ 7 < 2 * m + 7 ∧ Odd (2 * m + 7) :=
  ⟨(leg_sq_add_seven_iff_two_mul_sq_sub m a).mp hsq, by omega, ⟨m + 3, by ring⟩⟩

/-! ### Square-Completion Parameter Classification and Rejection of Fractional `A` -/

/-- Algebraic equivalence `(u + v)^2 - 49 = (u - v)^2 ↔ 4 * u * v = 49`. -/
theorem sq_add_sub_fortyNine_eq_sq_sub_iff (u v : ℝ) :
    (u + v) ^ 2 - 49 = (u - v) ^ 2 ↔ 4 * u * v = 49 := by
  constructor <;> intro h <;> linarith

/-- Cross-term evaluation of `8 * (a * x_+^n * b * x_-^n)` in terms of `(a₀, a₁, A, B)` and
`(-B)^n` when `0 < A^2 + 4B`. -/
theorem eight_mul_binet_cross_term {a₀ a₁ A B : ℝ} (hΔ : 0 < A ^ 2 + 4 * B) (n : ℕ) :
    8 * (binetCoeffPos a₀ a₁ A B * (charRootPos A B) ^ n *
        binetCoeffNeg a₀ a₁ A B * (charRootNeg A B) ^ n) =
      2 * ((a₀ ^ 2 * (A ^ 2 + 4 * B) - (a₀ * A - 2 * a₁) ^ 2) / (A ^ 2 + 4 * B)) *
        (-B) ^ n := by
  set Δ := A ^ 2 + 4 * B; set s := Real.sqrt Δ
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
  have h4Δ_ne : 4 * Δ ≠ 0 := mul_ne_zero (by norm_num) hΔ_ne
  have hprod_roots : (charRootPos A B) ^ n * (charRootNeg A B) ^ n = (-B) ^ n := by
    rw [← mul_pow, charRootPos_mul_charRootNeg (le_of_lt hΔ)]
  have hprod_coeffs : binetCoeffPos a₀ a₁ A B * binetCoeffNeg a₀ a₁ A B =
      (a₀ ^ 2 * Δ - (a₀ * A - 2 * a₁) ^ 2) / (4 * Δ) := by
    rw [binetCoeffPos_def, binetCoeffNeg_def]
    change ((2 * a₁ - a₀ * A + a₀ * s) / (2 * s)) * ((a₀ * A - 2 * a₁ + a₀ * s) / (2 * s)) = _
    rw [div_mul_div_comm, show (2 * s) * (2 * s) = 4 * Δ by rw [← hs_sq]; ring,
      show (2 * a₁ - a₀ * A + a₀ * s) * (a₀ * A - 2 * a₁ + a₀ * s) =
        a₀ ^ 2 * Δ - (a₀ * A - 2 * a₁) ^ 2 by nlinarith]
  rw [show binetCoeffPos a₀ a₁ A B * (charRootPos A B) ^ n *
        binetCoeffNeg a₀ a₁ A B * (charRootNeg A B) ^ n =
      (binetCoeffPos a₀ a₁ A B * binetCoeffNeg a₀ a₁ A B) *
        ((charRootPos A B) ^ n * (charRootNeg A B) ^ n) by ring, hprod_roots, hprod_coeffs]
  have hd1 := div_mul_cancel₀ (a₀ ^ 2 * Δ - (a₀ * A - 2 * a₁) ^ 2) h4Δ_ne
  have hd2 := div_mul_cancel₀ (a₀ ^ 2 * Δ - (a₀ * A - 2 * a₁) ^ 2) hΔ_ne
  apply mul_right_cancel₀ h4Δ_ne; linear_combination 8 * (-B) ^ n * hd1 - 8 * (-B) ^ n * hd2

/-- Counterexample to the unscaled factor `4` before `a x_+^n b x_-^n`: at `(a₀, a₁) = (5, 13)`,
`(A, B) = (6, -1)`, and `n = 1`, multiplying by `4` instead of `8` gives `49 / 2 ≠ 49`. -/
theorem errata_sec1_L153_counterexample :
    4 * (binetCoeffPos 5 13 6 (-1) * (charRootPos 6 (-1)) ^ 1 *
        binetCoeffNeg 5 13 6 (-1) * (charRootNeg 6 (-1)) ^ 1) ≠ 49 := by
  linarith [eight_mul_binet_cross_term (a₀ := 5) (a₁ := 13) (A := 6) (B := -1) (by norm_num) 1]

/-- Counterexample to omitting parentheses around `A^2 - 4` after `25`: at `(A, B) = (6, -1)`,
`2 * ((25 * 6^2 - 4 - (5 * 6 - 26)^2) / (6^2 - 4)) = 55 ≠ 49`. -/
theorem errata_sec1_L159_counterexample :
    2 * ((25 * (6 : ℝ) ^ 2 - 4 - (5 * 6 - 26) ^ 2) / ((6 : ℝ) ^ 2 - 4)) ≠ 49 := by norm_num

/-- Counterexample to retaining `(5A - 26)^2` instead of `(5A - 34)^2` in the `a_1 = 17` case:
at `(A, B) = (386 / 49, -1)`, the formula with `26` does not evaluate to `49`. -/
theorem errata_sec1_L214_counterexample :
    2 * ((25 * ((386 / 49 : ℝ) ^ 2 - 4) - (5 * (386 / 49 : ℝ) - 26) ^ 2) /
      ((386 / 49 : ℝ) ^ 2 - 4)) ≠ 49 := by norm_num

/-- Constancy of `c * (-B)^n = 49` across `n = 1` and `n = 2` forces `B = -1` and `c = 49`. -/
theorem param_B_eq_neg_one_of_const {c B : ℝ} (h1 : c * (-B) ^ 1 = 49)
    (h2 : c * (-B) ^ 2 = 49) : B = -1 ∧ c = 49 := by
  have h2' : c * (-B) ^ 1 * (-B) = 49 := by rw [← h2]; ring
  rw [h1] at h2'; have hB : B = -1 := by linarith
  exact ⟨hB, by rw [hB] at h1; linarith⟩

/-- For `(a₀, a₁) = (5, 13)` and `B = -1` with `A^2 - 4 ≠ 0`, the cross-term equation holds if and
only if `A = 6` or `A = 226 / 49`. -/
theorem param_A_eq_iff_thirteen {A : ℝ} (hA : A ^ 2 - 4 ≠ 0) :
    2 * ((25 * (A ^ 2 - 4) - (5 * A - 26) ^ 2) / (A ^ 2 - 4)) = 49 ↔
      A = 6 ∨ A = 226 / 49 := by
  rw [← mul_div_assoc, div_eq_iff hA]
  have hfac : 2 * (25 * (A ^ 2 - 4) - (5 * A - 26) ^ 2) - 49 * (A ^ 2 - 4) =
      -(A - 6) * (49 * A - 226) := by ring
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> norm_num⟩
  rcases mul_eq_zero.mp (by linarith : (A - 6) * (49 * A - 226) = 0) with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- For `(a₀, a₁) = (5, 17)` and `B = -1` with `A^2 - 4 ≠ 0`, the cross-term equation holds if and
only if `A = 6` or `A = 386 / 49`. -/
theorem param_A_eq_iff_seventeen {A : ℝ} (hA : A ^ 2 - 4 ≠ 0) :
    2 * ((25 * (A ^ 2 - 4) - (5 * A - 34) ^ 2) / (A ^ 2 - 4)) = 49 ↔
      A = 6 ∨ A = 386 / 49 := by
  rw [← mul_div_assoc, div_eq_iff hA]
  have hfac : 2 * (25 * (A ^ 2 - 4) - (5 * A - 34) ^ 2) - 49 * (A ^ 2 - 4) =
      -(A - 6) * (49 * A - 386) := by ring
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> norm_num⟩
  rcases mul_eq_zero.mp (by linarith : (A - 6) * (49 * A - 386) = 0) with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private theorem sqrt_disc_226_div_49 :
    Real.sqrt ((226 / 49 : ℝ) ^ 2 + 4 * (-1)) = 144 / 49 * Real.sqrt 2 := by
  rw [show (226 / 49 : ℝ) ^ 2 + 4 * (-1) = (144 / 49 * Real.sqrt 2) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num, Real.sqrt_sq (by positivity)]

private theorem sqrt_disc_386_div_49 :
    Real.sqrt ((386 / 49 : ℝ) ^ 2 + 4 * (-1)) = 264 / 49 * Real.sqrt 2 := by
  rw [show (386 / 49 : ℝ) ^ 2 + 4 * (-1) = (264 / 49 * Real.sqrt 2) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num, Real.sqrt_sq (by positivity)]

private theorem binet_term_two {a₀ a₁ A B : ℝ} (hΔ : 0 < A ^ 2 + 4 * B) :
    binetCoeffPos a₀ a₁ A B * (charRootPos A B) ^ 2 +
      binetCoeffNeg a₀ a₁ A B * (charRootNeg A B) ^ 2 = A * a₁ + B * a₀ := by
  have ⟨h0, h1⟩ := (binet_linear_system_iff (a₀ := a₀) (a₁ := a₁)
    (a := binetCoeffPos a₀ a₁ A B) (b := binetCoeffNeg a₀ a₁ A B) hΔ).mpr ⟨rfl, rfl⟩
  rw [charRootPos_sq (le_of_lt hΔ), charRootNeg_sq (le_of_lt hΔ)]
  linear_combination A * h1 + B * h0

private theorem cancel_scale_sqrt2 {c x y : ℝ} (hc : c ≠ 0) (h : x = c * y) :
    x / (2 * (c * Real.sqrt 2)) = y / (2 * Real.sqrt 2) := by
  rw [h, show 2 * (c * Real.sqrt 2) = c * (2 * Real.sqrt 2) by ring, mul_div_mul_left _ _ hc]

/-- Explicit radical values of `(a, b, x_+, x_-)` at `(a₀, a₁) = (5, 13)` and
`(A, B) = (226 / 49, -1)`. -/
theorem binet_radicals_five_thirteen_226_div_49 :
    binetCoeffPos 5 13 (226 / 49) (-1) = (5 * Real.sqrt 2 + 1) / (2 * Real.sqrt 2) ∧
      binetCoeffNeg 5 13 (226 / 49) (-1) = (5 * Real.sqrt 2 - 1) / (2 * Real.sqrt 2) ∧
      charRootPos (226 / 49) (-1) = (113 + 72 * Real.sqrt 2) / 49 ∧
      charRootNeg (226 / 49) (-1) = (113 - 72 * Real.sqrt 2) / 49 := by
  rw [binetCoeffPos_def, binetCoeffNeg_def, charRootPos_def, charRootNeg_def, sqrt_disc_226_div_49]
  exact ⟨cancel_scale_sqrt2 (by norm_num) (by ring), cancel_scale_sqrt2 (by norm_num) (by ring),
    by ring, by ring⟩

/-- At `(a₀, a₁) = (5, 13)` and `(A, B) = (226 / 49, -1)`, the `n = 2` Binet term equals
`2693 / 49`. -/
theorem binet_term_two_five_thirteen_226_div_49 :
    binetCoeffPos 5 13 (226 / 49) (-1) * (charRootPos (226 / 49) (-1)) ^ 2 +
      binetCoeffNeg 5 13 (226 / 49) (-1) * (charRootNeg (226 / 49) (-1)) ^ 2 = 2693 / 49 := by
  rw [binet_term_two (by norm_num)]; norm_num

/-- `2693 / 49` is not a positive natural number, ruling out `A = 226 / 49`. -/
theorem not_exists_pos_nat_eq_2693_div_49 : ¬ ∃ m : ℕ, 0 < m ∧ (m : ℚ) = 2693 / 49 := by
  rintro ⟨m, _, hm⟩
  have hnat : m * 49 = 2693 := by exact_mod_cast (by linarith : (m : ℚ) * 49 = 2693)
  omega

/-- Explicit radical values of `(a, b, x_+, x_-)` at `(a₀, a₁) = (5, 17)` and
`(A, B) = (386 / 49, -1)`. -/
theorem binet_radicals_five_seventeen_386_div_49 :
    binetCoeffPos 5 17 (386 / 49) (-1) = (5 * Real.sqrt 2 - 1) / (2 * Real.sqrt 2) ∧
      binetCoeffNeg 5 17 (386 / 49) (-1) = (5 * Real.sqrt 2 + 1) / (2 * Real.sqrt 2) ∧
      charRootPos (386 / 49) (-1) = (193 + 132 * Real.sqrt 2) / 49 ∧
      charRootNeg (386 / 49) (-1) = (193 - 132 * Real.sqrt 2) / 49 := by
  rw [binetCoeffPos_def, binetCoeffNeg_def, charRootPos_def, charRootNeg_def, sqrt_disc_386_div_49]
  exact ⟨cancel_scale_sqrt2 (by norm_num) (by ring), cancel_scale_sqrt2 (by norm_num) (by ring),
    by ring, by ring⟩

/-- At `(a₀, a₁) = (5, 17)` and `(A, B) = (386 / 49, -1)`, the `n = 2` Binet term equals
`309533 / 2401` (`= 6317 / 49`). -/
theorem binet_term_two_five_seventeen_386_div_49 :
    binetCoeffPos 5 17 (386 / 49) (-1) * (charRootPos (386 / 49) (-1)) ^ 2 +
      binetCoeffNeg 5 17 (386 / 49) (-1) * (charRootNeg (386 / 49) (-1)) ^ 2 = 309533 / 2401 := by
  rw [binet_term_two (by norm_num)]; norm_num

/-- `309533 / 2401` is not a positive natural number, ruling out `A = 386 / 49`. -/
theorem not_exists_pos_nat_eq_309533_div_2401 : ¬ ∃ m : ℕ, 0 < m ∧ (m : ℚ) = 309533 / 2401 := by
  rintro ⟨m, _, hm⟩
  have hnat : m * 2401 = 309533 := by exact_mod_cast (by linarith : (m : ℚ) * 2401 = 309533)
  omega

/-! ### Monotonicity and Radical Discriminant Identities for `A = 6, B = -1` -/

private theorem six_sub_pos_and_lt_succ {u : ℕ → ℤ} (h0 : 0 < u 0) (h01 : u 0 < u 1)
    (hrec : ∀ k : ℕ, u (k + 2) = 6 * u (k + 1) - u k) (n : ℕ) : 0 < u n ∧ u n < u (n + 1) := by
  induction n with
  | zero => exact ⟨h0, h01⟩
  | succ k ih => refine ⟨by linarith [ih.1, ih.2], ?_⟩; rw [hrec k]; linarith [ih.1, ih.2]

/-- Every term of `seqA` is strictly positive. -/
theorem seqA_pos (n : ℕ) : 0 < seqA n :=
  (six_sub_pos_and_lt_succ (by simp) (by simp) seqA_add_two n).1

/-- Every term of `seqB` is strictly positive. -/
theorem seqB_pos (n : ℕ) : 0 < seqB n :=
  (six_sub_pos_and_lt_succ (by simp) (by simp) seqB_add_two n).1

/-- `seqA` is strictly increasing on `ℕ`. -/
theorem seqA_strictMono : StrictMono seqA :=
  strictMono_nat_of_lt_succ fun n ↦ (six_sub_pos_and_lt_succ (by simp) (by simp) seqA_add_two n).2

/-- `seqB` is strictly increasing on `ℕ`. -/
theorem seqB_strictMono : StrictMono seqB :=
  strictMono_nat_of_lt_succ fun n ↦ (six_sub_pos_and_lt_succ (by simp) (by simp) seqB_add_two n).2

/-- `17` does not appear anywhere in `seqA`, necessitating the second seed `(5, 17)`. -/
theorem seventeen_not_mem_seqA (n : ℕ) : seqA n ≠ 17 := by
  match n with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have h2 : (73 : ℤ) ≤ seqA (m + 2) := by
      rw [← seqA_two]; exact seqA_strictMono.monotone (by omega)
    omega

private theorem sqrt_disc_six_neg_one :
    Real.sqrt ((6 : ℝ) ^ 2 + 4 * (-1)) = 4 * Real.sqrt 2 := by
  rw [show (6 : ℝ) ^ 2 + 4 * (-1) = (4 * Real.sqrt 2) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
    Real.sqrt_sq (by positivity)]

private theorem charRoots_six_neg_one :
    charRootPos 6 (-1) = 3 + 2 * Real.sqrt 2 ∧ charRootNeg 6 (-1) = 3 - 2 * Real.sqrt 2 := by
  rw [charRootPos_def, charRootNeg_def, sqrt_disc_six_neg_one]; constructor <;> ring

private theorem six_sub_closed_form {u : ℕ → ℝ} {c d : ℝ} (h0 : c + d = u 0)
    (h1 : c * (3 + 2 * Real.sqrt 2) + d * (3 - 2 * Real.sqrt 2) = u 1)
    (hrec : ∀ n : ℕ, u (n + 2) = 6 * u (n + 1) - u n) (n : ℕ) :
    u n = c * (3 + 2 * Real.sqrt 2) ^ n + d * (3 - 2 * Real.sqrt 2) ^ n := by
  have ⟨hrp, hrn⟩ := charRoots_six_neg_one
  have ⟨hc, hd⟩ := (binet_linear_system_iff (a₀ := u 0) (a₁ := u 1) (A := 6) (B := -1)
    (a := c) (b := d) (by norm_num)).mp ⟨h0, by rw [hrp, hrn]; exact h1⟩
  have hb := binet_closed_form (a₀ := u 0) (a₁ := u 1) (A := 6) (B := -1) (by norm_num)
    rfl rfl (fun k ↦ by linarith [hrec k]) n
  rw [hb, ← hc, ← hd, hrp, hrn]

private theorem sqrt_two_mul_seqA_real (n : ℕ) :
    Real.sqrt 2 * (seqA n : ℝ) =
      ((5 * Real.sqrt 2 - 1) / 2) * (3 + 2 * Real.sqrt 2) ^ n +
        ((5 * Real.sqrt 2 + 1) / 2) * (3 - 2 * Real.sqrt 2) ^ n :=
  six_sub_closed_form (u := fun k ↦ Real.sqrt 2 * (seqA k : ℝ))
    (by simp; ring) (by simp; ring) (fun k ↦ by simp [seqA_add_two]; ring) n

private theorem sqrt_two_mul_seqB_real (n : ℕ) :
    Real.sqrt 2 * (seqB n : ℝ) =
      ((5 * Real.sqrt 2 + 1) / 2) * (3 + 2 * Real.sqrt 2) ^ n +
        ((5 * Real.sqrt 2 - 1) / 2) * (3 - 2 * Real.sqrt 2) ^ n :=
  six_sub_closed_form (u := fun k ↦ Real.sqrt 2 * (seqB k : ℝ))
    (by simp; ring) (by simp; ring) (fun k ↦ by simp [seqB_add_two]; ring) n

private theorem pell_conj_pow_mul (n : ℕ) :
    (3 + 2 * Real.sqrt 2) ^ n * (3 - 2 * Real.sqrt 2) ^ n = 1 := by
  rw [← mul_pow, show (3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) = 1 by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)], one_pow]

/-- First radical expansion of `2 * (seqA n)^2 - 49` as a sum-of-powers square minus `49`. -/
theorem two_mul_seqA_sq_sub_fortyNine_eq_add_sq_sub (n : ℕ) :
    2 * (seqA n : ℝ) ^ 2 - 49 =
      (((5 * Real.sqrt 2 - 1) / 2) * (3 + 2 * Real.sqrt 2) ^ n +
        ((5 * Real.sqrt 2 + 1) / 2) * (3 - 2 * Real.sqrt 2) ^ n) ^ 2 - 49 := by
  rw [← sqrt_two_mul_seqA_real n, mul_pow, Real.sq_sqrt (by norm_num)]

/-- Second radical expansion of `2 * (seqA n)^2 - 49` as an exact square of a difference of
conjugate powers. -/
theorem two_mul_seqA_sq_sub_fortyNine_eq_sub_sq (n : ℕ) :
    2 * (seqA n : ℝ) ^ 2 - 49 =
      (((5 * Real.sqrt 2 - 1) / 2) * (3 + 2 * Real.sqrt 2) ^ n -
        ((5 * Real.sqrt 2 + 1) / 2) * (3 - 2 * Real.sqrt 2) ^ n) ^ 2 := by
  rw [two_mul_seqA_sq_sub_fortyNine_eq_add_sq_sub, sq_add_sub_fortyNine_eq_sq_sub_iff]
  have hc : ((5 * Real.sqrt 2 - 1) / 2) * ((5 * Real.sqrt 2 + 1) / 2) = 49 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hp := pell_conj_pow_mul n
  linear_combination 4 * ((3 + 2 * Real.sqrt 2) ^ n * (3 - 2 * Real.sqrt 2) ^ n) * hc + 49 * hp

/-- First radical expansion of `2 * (seqB n)^2 - 49` as a sum-of-powers square minus `49`. -/
theorem two_mul_seqB_sq_sub_fortyNine_eq_add_sq_sub (n : ℕ) :
    2 * (seqB n : ℝ) ^ 2 - 49 =
      (((5 * Real.sqrt 2 + 1) / 2) * (3 + 2 * Real.sqrt 2) ^ n +
        ((5 * Real.sqrt 2 - 1) / 2) * (3 - 2 * Real.sqrt 2) ^ n) ^ 2 - 49 := by
  rw [← sqrt_two_mul_seqB_real n, mul_pow, Real.sq_sqrt (by norm_num)]

/-- Second radical expansion of `2 * (seqB n)^2 - 49` as an exact square of a difference of
conjugate powers. -/
theorem two_mul_seqB_sq_sub_fortyNine_eq_sub_sq (n : ℕ) :
    2 * (seqB n : ℝ) ^ 2 - 49 =
      (((5 * Real.sqrt 2 + 1) / 2) * (3 + 2 * Real.sqrt 2) ^ n -
        ((5 * Real.sqrt 2 - 1) / 2) * (3 - 2 * Real.sqrt 2) ^ n) ^ 2 := by
  rw [two_mul_seqB_sq_sub_fortyNine_eq_add_sq_sub, sq_add_sub_fortyNine_eq_sq_sub_iff]
  have hc : ((5 * Real.sqrt 2 + 1) / 2) * ((5 * Real.sqrt 2 - 1) / 2) = 49 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hp := pell_conj_pow_mul n
  linear_combination 4 * ((3 + 2 * Real.sqrt 2) ^ n * (3 - 2 * Real.sqrt 2) ^ n) * hc + 49 * hp

/-- Companion integer discriminant sequence `d_0 = -1`, `d_1 = 17`, `d_{n+2} = 6 d_{n+1} - d_n`
satisfying `2 * (seqA n)^2 - 49 = (discSeqA n)^2`. -/
def discSeqA : ℕ → ℤ
  | 0 => -1
  | 1 => 17
  | n + 2 => 6 * discSeqA (n + 1) - discSeqA n

@[simp] theorem discSeqA_zero : discSeqA 0 = -1 := by rfl
@[simp] theorem discSeqA_one : discSeqA 1 = 17 := by rfl
@[simp] theorem discSeqA_add_two (n : ℕ) :
    discSeqA (n + 2) = 6 * discSeqA (n + 1) - discSeqA n := by rfl

/-- Companion integer discriminant sequence `d_0 = 1`, `d_1 = 23`, `d_{n+2} = 6 d_{n+1} - d_n`
satisfying `2 * (seqB n)^2 - 49 = (discSeqB n)^2`. -/
def discSeqB : ℕ → ℤ
  | 0 => 1
  | 1 => 23
  | n + 2 => 6 * discSeqB (n + 1) - discSeqB n

@[simp] theorem discSeqB_zero : discSeqB 0 = 1 := by rfl
@[simp] theorem discSeqB_one : discSeqB 1 = 23 := by rfl
@[simp] theorem discSeqB_add_two (n : ℕ) :
    discSeqB (n + 2) = 6 * discSeqB (n + 1) - discSeqB n := by rfl

private theorem discSeqA_real_eq_radical (n : ℕ) :
    (discSeqA n : ℝ) =
      ((5 * Real.sqrt 2 - 1) / 2) * (3 + 2 * Real.sqrt 2) ^ n -
        ((5 * Real.sqrt 2 + 1) / 2) * (3 - 2 * Real.sqrt 2) ^ n := by
  have h := six_sub_closed_form (u := fun k ↦ (discSeqA k : ℝ))
    (c := (5 * Real.sqrt 2 - 1) / 2) (d := -((5 * Real.sqrt 2 + 1) / 2)) (by simp; ring)
    (by simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    (fun k ↦ by simp [discSeqA_add_two]) n
  linarith

private theorem discSeqB_real_eq_radical (n : ℕ) :
    (discSeqB n : ℝ) =
      ((5 * Real.sqrt 2 + 1) / 2) * (3 + 2 * Real.sqrt 2) ^ n -
        ((5 * Real.sqrt 2 - 1) / 2) * (3 - 2 * Real.sqrt 2) ^ n := by
  have h := six_sub_closed_form (u := fun k ↦ (discSeqB k : ℝ))
    (c := (5 * Real.sqrt 2 + 1) / 2) (d := -((5 * Real.sqrt 2 - 1) / 2)) (by simp; ring)
    (by simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    (fun k ↦ by simp [discSeqB_add_two]) n
  linarith

/-- For every `n : ℕ`, `2 * (seqA n)^2 - 49` equals the integer square `(discSeqA n)^2`. -/
theorem two_mul_seqA_sq_sub_fortyNine_eq_discSeqA_sq (n : ℕ) :
    2 * (seqA n) ^ 2 - 49 = (discSeqA n) ^ 2 := by
  exact_mod_cast (two_mul_seqA_sq_sub_fortyNine_eq_sub_sq n).trans
    (congrArg (· ^ 2) (discSeqA_real_eq_radical n).symm)

/-- For every `n : ℕ`, `2 * (seqB n)^2 - 49` equals the integer square `(discSeqB n)^2`. -/
theorem two_mul_seqB_sq_sub_fortyNine_eq_discSeqB_sq (n : ℕ) :
    2 * (seqB n) ^ 2 - 49 = (discSeqB n) ^ 2 := by
  exact_mod_cast (two_mul_seqB_sq_sub_fortyNine_eq_sub_sq n).trans
    (congrArg (· ^ 2) (discSeqB_real_eq_radical n).symm)

private theorem six_sub_gt_seven {u : ℕ → ℤ} (h1 : 7 < u 1) (h01 : u 0 < u 1)
    (hrec : ∀ k : ℕ, u (k + 2) = 6 * u (k + 1) - u k) {n : ℕ} (hn : 1 ≤ n) : 7 < u n := by
  have hstep : ∀ k : ℕ, 7 < u (k + 1) ∧ u k < u (k + 1) := fun k ↦ by
    induction k with
    | zero => exact ⟨h1, h01⟩
    | succ m ih => refine ⟨?_, ?_⟩ <;> { rw [hrec m]; linarith [ih.1, ih.2] }
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact (hstep k).1

private theorem odd_of_six_sub_rec {u : ℕ → ℤ} (h0 : Odd (u 0)) (h1 : Odd (u 1))
    (hrec : ∀ k : ℕ, u (k + 2) = 6 * u (k + 1) - u k) (n : ℕ) : Odd (u n) := by
  have hpair : ∀ k : ℕ, Odd (u k) ∧ Odd (u (k + 1)) := fun k ↦ by
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ m ih =>
      rcases ih with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨⟨b, hb⟩, ⟨6 * b - a + 2, by rw [hrec m, ha, hb]; ring⟩⟩
  exact (hpair n).1

/-- For `1 ≤ n`, the discriminant companion `discSeqA n` exceeds `7`. -/
theorem seven_lt_discSeqA {n : ℕ} (hn : 1 ≤ n) : 7 < discSeqA n :=
  six_sub_gt_seven (by decide) (by decide) discSeqA_add_two hn

/-- Every term of `discSeqA` is an odd integer. -/
theorem odd_discSeqA (n : ℕ) : Odd (discSeqA n) :=
  odd_of_six_sub_rec ⟨-1, by decide⟩ ⟨8, by decide⟩ discSeqA_add_two n

/-- For `1 ≤ n`, the discriminant companion `discSeqB n` exceeds `7`. -/
theorem seven_lt_discSeqB {n : ℕ} (hn : 1 ≤ n) : 7 < discSeqB n :=
  six_sub_gt_seven (by decide) (by decide) discSeqB_add_two hn

/-- Every term of `discSeqB` is an odd integer. -/
theorem odd_discSeqB (n : ℕ) : Odd (discSeqB n) :=
  odd_of_six_sub_rec ⟨0, by decide⟩ ⟨11, by decide⟩ discSeqB_add_two n

end Papers.arxiv_2310_06060
