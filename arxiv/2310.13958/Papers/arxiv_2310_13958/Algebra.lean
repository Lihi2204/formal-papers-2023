module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Leo Kass, "Joseph Carter Corbin:
   Arkansas's "Profound Mathematician''", arXiv:2310.13958 (v1),
   https://arxiv.org/abs/2310.13958v1, DOI: https://doi.org/10.1090/noti2612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebra, Elimination, and Quadratic Radical Systems in Corbin's Mathematical Work

Formalization under standard Lean axioms of the algebraic problems and solutions discussed in
Jesse Leo Kass, *"Joseph Carter Corbin: Arkansas's 'Profound Mathematician'"*
(`arXiv:2310.13958v1`): the 1882 fraction separation problem (`corbin82` / `corbin82b`, including
its parametric families and footnote counterexamples), the 1896 note on elimination for
two-variable linear systems (`corbin96e`), and the 1879 Matz radical and quadratic system
(`queries79a` / `queries79b`).

## Main declarations
- `fractionSeparation_num_den_sum`: numerator-denominator sum identity for Corbin's fraction
  separation solution over any commutative ring.
- `fractionSeparation_add_eq`: verification that `(a - b - 1) / (b - 1)` and
  `(b ^ 2 + b - a) / (b ^ 2 - b)` sum to `a / b`.
- `fractionSeparation_iff_of_den_mul`: uniqueness and characterization when `f = b * d`.
- `fractionSeparation_difference_method`: difference-method identity `a / b - c / d = e / f`
  for `e = a * d - b * c` and `f = b * d` and equivalence with `c + e = d + f`.
- `footnote15_difference_counterexample`: rational counterexample showing `a / b - c / d` differs
  from `(a * d - b * c) / (a * d)`.
- `fractionSeparation_family_scaled_sum`: polynomial sum identity for the scaled one-parameter
  family of fraction separations.
- `fractionSeparation_family_scaled_eq`: field verification of the scaled one-parameter family.
- `fractionSeparation_multiplier_family`: field verification of the multiplier family.
- `footnote14_unscaled_family_counterexample`: integer counterexample showing the unscaled
  parametric fractions sum to `a / b` while failing `c + e = d + f`.
- `linearSystem2x2_elim_diff`: elimination by subtraction for `2 × 2` linear systems over a
  commutative ring.
- `linearSystem2x2_elim_sum`: elimination by addition for `2 × 2` linear systems over a
  commutative ring.
- `linearSystem2x2_iff_cramer`: equivalence with Cramer's formulas over a field when the
  determinant `a₁ * b₂ - a₂ * b₁` is nonzero.
- `MatzRadicalSystem`: predicate defining Matz's 1879 radical and quadratic system.
- `matzRadicalSystem_def`: definitional equality unfolding `MatzRadicalSystem`.
- `matzRadicalSystem_iff`: logical equivalence unfolding `MatzRadicalSystem`.
- `matzRadicalSystem_elim_quad`: elimination of the quadratic terms reducing `MatzRadicalSystem`
  to linear equations in `m ^ 2 / x ^ 2` and `m ^ 2 / y ^ 2`.
- `matzRadicalSystem_necessary`: necessary sign and radical formulas for solutions of
  `MatzRadicalSystem`.
- `matzRadicalSystem_sufficient`: sufficient conditions under which the four sign choices yield
  solutions of `MatzRadicalSystem`.
- `matzRadicalSystem_witness`: explicit nontrivial solution witness at `m = 1`, `a = 0`, `b = 0`.

## Source correspondence
- Section *"Corbin's mathematical work"* (`corbin82`, `corbin82b`, Footnotes 14 and 15):
  `fractionSeparation_num_den_sum`, `fractionSeparation_add_eq`,
  `fractionSeparation_iff_of_den_mul`, `fractionSeparation_difference_method`,
  `footnote15_difference_counterexample`, `fractionSeparation_family_scaled_sum`,
  `fractionSeparation_family_scaled_eq`, `fractionSeparation_multiplier_family`,
  `footnote14_unscaled_family_counterexample`.
- Section *"Corbin's mathematical work"* (`corbin96e`):
  `linearSystem2x2_elim_diff`, `linearSystem2x2_elim_sum`, `linearSystem2x2_iff_cramer`.
- Section *"Added after publication"* (`queries79a`, `queries79b`):
  `MatzRadicalSystem`, `matzRadicalSystem_def`, `matzRadicalSystem_iff`,
  `matzRadicalSystem_elim_quad`, `matzRadicalSystem_necessary`,
  `matzRadicalSystem_sufficient`, `matzRadicalSystem_witness`.

## Formalization Notes
- In Section *"Corbin's mathematical work"*, Footnote 14 writes the unreduced parametric family
  without clearing common factors between the two denominators (and writes `e/d` for `e/f`):
  while `(a * n - b * n - 1) / (n * b - 1) + (n * b ^ 2 + b - a) / (n * b ^ 2 - b) = a / b`,
  the unscaled numerators and denominators do not satisfy `c + e = d + f`
  (`footnote14_unscaled_family_counterexample`); scaling the first fraction by `b / b` and the
  second by `(n * b) / (n * b)` restores `c + e = d + f` (`fractionSeparation_family_scaled_eq`).
- In Section *"Corbin's mathematical work"*, Footnote 15 reproduces the 1882 printed formula
  `a / b - c / d = (a * d - b * c) / (a * d)` with `a * d` in the denominator instead of
  `b * d` (`footnote15_difference_counterexample`); the corrected denominator `b * d` yields the
  valid identity and equivalence (`fractionSeparation_difference_method`).
-/

@[expose] public section

namespace Papers.arxiv_2310_13958

/-! ### 1882 Fraction Separation Problem -/

/-- Numerator-denominator sum identity for Corbin's 1882 fraction separation over any commutative
ring. -/
theorem fractionSeparation_num_den_sum {R : Type*} [CommRing R] (a b : R) :
    (a - b - 1) + (b ^ 2 + b - a) = (b - 1) + (b ^ 2 - b) := by
  ring

/-- Over a field, when `b ≠ 0` and `b - 1 ≠ 0`, Corbin's two fractions `(a - b - 1) / (b - 1)`
and `(b ^ 2 + b - a) / (b ^ 2 - b)` sum to `a / b`. -/
theorem fractionSeparation_add_eq {K : Type*} [Field K] (a b : K)
    (hb₀ : b ≠ 0) (hb₁ : b - 1 ≠ 0) :
    (a - b - 1) / (b - 1) + (b ^ 2 + b - a) / (b ^ 2 - b) = a / b := by
  have hb₂ : b ^ 2 - b ≠ 0 := by
    rw [show b ^ 2 - b = b * (b - 1) by ring]
    exact mul_ne_zero hb₀ hb₁
  field_simp
  ring

/-- Characterization of fraction separations `c / d + e / f = a / b` with `c + e = d + f` when
the second denominator satisfies `f = b * d`. -/
theorem fractionSeparation_iff_of_den_mul {K : Type*} [Field K] (a b c d e f : K)
    (hb₀ : b ≠ 0) (hb₁ : b - 1 ≠ 0) (hd : d ≠ 0) (hf : f = b * d) :
    (c / d + e / f = a / b ∧ c + e = d + f) ↔
      (c = d * ((a - b - 1) / (b - 1)) ∧ e = d * ((b ^ 2 + b - a) / (b - 1))) := by
  subst hf
  have hbd : b * d ≠ 0 := mul_ne_zero hb₀ hd
  constructor
  · rintro ⟨hadd, hsum⟩
    have h1 : b * c + e = a * d := by
      have h := congrArg (· * (b * d)) hadd
      field_simp at h
      linear_combination h
    refine ⟨?_, ?_⟩
    · field_simp
      linear_combination h1 - hsum
    · field_simp
      linear_combination b * hsum - h1
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩ <;> · field_simp; ring

/-- Difference-method identity `a / b - c / d = (a * d - b * c) / (b * d)` and equivalence of
`c + e = d + f` with `c / d = (a - b - 1) / (b - 1)`. -/
theorem fractionSeparation_difference_method {K : Type*} [Field K] (a b c d : K)
    (hb₀ : b ≠ 0) (hb₁ : b - 1 ≠ 0) (hd : d ≠ 0) :
    let e := a * d - b * c
    let f := b * d
    a / b - c / d = e / f ∧ (c + e = d + f ↔ c / d = (a - b - 1) / (b - 1)) := by
  intro e f
  refine ⟨?_, ?_⟩
  · dsimp [e, f]
    field_simp
  · dsimp [e, f]
    constructor
    · intro h
      field_simp
      linear_combination -h
    · intro h
      have h' : c * (b - 1) = d * (a - b - 1) := by
        field_simp at h
        exact h
      linear_combination -h'

/-- Rational counterexample showing that `(a * d - b * c) / (a * d)` does not equal
`a / b - c / d` in general (here `a = 1`, `b = 2`, `c = 1`, `d = 3`). -/
theorem footnote15_difference_counterexample :
    let a : ℚ := 1
    let b : ℚ := 2
    let c : ℚ := 1
    let d : ℚ := 3
    a / b - c / d ≠ (a * d - b * c) / (a * d) := by
  norm_num

/-- Polynomial numerator-denominator sum identity for the scaled one-parameter family of
fraction separations over any commutative ring. -/
theorem fractionSeparation_family_scaled_sum {R : Type*} [CommRing R] (a b n : R) :
    b * (a * n - b * n - 1) + n * b * (n * b ^ 2 + b - a) =
      b * (n * b - 1) + n * b * (n * b ^ 2 - b) := by
  ring

/-- Over a field, scaling `(a * n - b * n - 1) / (n * b - 1)` by `b / b` and
`(n * b ^ 2 + b - a) / (n * b ^ 2 - b)` by `(n * b) / (n * b)` preserves both fraction values
and yields `c / d + e / f = a / b` together with `c + e = d + f`. -/
theorem fractionSeparation_family_scaled_eq {K : Type*} [Field K] (a b n : K)
    (hb : b ≠ 0) (hn : n ≠ 0) (hnb : n * b - 1 ≠ 0) :
    let c := b * (a * n - b * n - 1)
    let d := b * (n * b - 1)
    let e := n * b * (n * b ^ 2 + b - a)
    let f := n * b * (n * b ^ 2 - b)
    c / d = (a * n - b * n - 1) / (n * b - 1) ∧
      e / f = (n * b ^ 2 + b - a) / (n * b ^ 2 - b) ∧
      c / d + e / f = a / b ∧
      c + e = d + f := by
  intro c d e f
  have hnb₂ : n * b ^ 2 - b ≠ 0 := by
    rw [show n * b ^ 2 - b = b * (n * b - 1) by ring]
    exact mul_ne_zero hb hnb
  have hc_eq : c / d = (a * n - b * n - 1) / (n * b - 1) := by
    dsimp [c, d]
    field_simp
  have he_eq : e / f = (n * b ^ 2 + b - a) / (n * b ^ 2 - b) := by
    dsimp [e, f]
    field_simp
  refine ⟨hc_eq, he_eq, ?_, fractionSeparation_family_scaled_sum a b n⟩
  rw [hc_eq, he_eq, show n * b ^ 2 - b = b * (n * b - 1) by ring]
  field_simp
  ring

/-- Alternative multiplier family of solutions to Corbin's fraction separation problem over a
field for `b ≠ 0`, `n ≠ 0`, and `n - 1 ≠ 0`. -/
theorem fractionSeparation_multiplier_family {K : Type*} [Field K] (a b n : K)
    (hb : b ≠ 0) (hn₀ : n ≠ 0) (hn₁ : n - 1 ≠ 0) :
    let c := n * a - n * b - b
    let d := b * (n - 1)
    let e := n * (n * b + b - a)
    let f := n * b * (n - 1)
    c / d + e / f = a / b ∧ c + e = d + f := by
  intro c d e f
  refine ⟨?_, ?_⟩
  · dsimp [c, d, e, f]
    field_simp
    ring
  · dsimp [c, d, e, f]
    ring

/-- Integer counterexample at `a = 1`, `b = 2`, `n = 2` showing that the unscaled parametric
fractions have nonzero denominators and sum to `a / b`, yet fail `c + e = d + f`. -/
theorem footnote14_unscaled_family_counterexample :
    let a : ℤ := 1
    let b : ℤ := 2
    let n : ℤ := 2
    let c := a * n - b * n - 1
    let d := n * b - 1
    let e := n * b ^ 2 + b - a
    let f := n * b ^ 2 - b
    d ≠ 0 ∧ f ≠ 0 ∧ (c : ℚ) / d + (e : ℚ) / f = (a : ℚ) / b ∧ c + e ≠ d + f := by
  norm_num

/-! ### 1896 Note on Elimination -/

/-- Elimination by subtraction for a `2 × 2` linear system `a₁ * x + b₁ * y = c₁`,
`a₂ * x + b₂ * y = c₂` over any commutative ring. -/
theorem linearSystem2x2_elim_diff {R : Type*} [CommRing R]
    (a₁ b₁ c₁ a₂ b₂ c₂ x y : R)
    (h₁ : a₁ * x + b₁ * y = c₁) (h₂ : a₂ * x + b₂ * y = c₂) :
    (a₁ * b₂ - a₂ * b₁) * x = c₁ * b₂ - c₂ * b₁ ∧
      (a₁ * b₂ - a₂ * b₁) * y = a₁ * c₂ - a₂ * c₁ := by
  refine ⟨?_, ?_⟩
  · linear_combination b₂ * h₁ - b₁ * h₂
  · linear_combination -a₂ * h₁ + a₁ * h₂

/-- Elimination by addition for a `2 × 2` linear system `a₁ * x + b₁ * y = c₁`,
`a₂ * x - b₂ * y = c₂` over any commutative ring. -/
theorem linearSystem2x2_elim_sum {R : Type*} [CommRing R]
    (a₁ b₁ c₁ a₂ b₂ c₂ x y : R)
    (h₁ : a₁ * x + b₁ * y = c₁) (h₂ : a₂ * x - b₂ * y = c₂) :
    (a₁ * b₂ + a₂ * b₁) * x = c₁ * b₂ + c₂ * b₁ ∧
      (a₁ * b₂ + a₂ * b₁) * y = c₁ * a₂ - c₂ * a₁ := by
  refine ⟨?_, ?_⟩
  · linear_combination b₂ * h₁ + b₁ * h₂
  · linear_combination a₂ * h₁ - a₁ * h₂

/-- Equivalence between a `2 × 2` linear system over a field and Cramer's solution formulas when
the determinant `a₁ * b₂ - a₂ * b₁` is nonzero. -/
theorem linearSystem2x2_iff_cramer {K : Type*} [Field K]
    (a₁ b₁ c₁ a₂ b₂ c₂ x y : K) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    (a₁ * x + b₁ * y = c₁ ∧ a₂ * x + b₂ * y = c₂) ↔
      (x = (c₁ * b₂ - c₂ * b₁) / (a₁ * b₂ - a₂ * b₁) ∧
        y = (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨hx, hy⟩ := linearSystem2x2_elim_diff a₁ b₁ c₁ a₂ b₂ c₂ x y h₁ h₂
    exact ⟨eq_div_of_mul_eq hdet (by linear_combination hx),
      eq_div_of_mul_eq hdet (by linear_combination hy)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩ <;>
      · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
        ring

/-! ### 1879 Matz Radical and Quadratic System -/

/-- Matz's 1879 radical and quadratic system solved by Corbin:
$m^2 / x^2 + a = m^2 / y^2 + b = \sqrt{1 - m^2 (1 / x^2 + 1 / y^2) + m^4 / (x^2 y^2)}$. -/
def MatzRadicalSystem (m a b x y : ℝ) : Prop :=
  m ^ 2 / x ^ 2 + a = m ^ 2 / y ^ 2 + b ∧
    m ^ 2 / x ^ 2 + a =
      Real.sqrt (1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2))

/-- Definitional equality unfolding `MatzRadicalSystem`. -/
theorem matzRadicalSystem_def (m a b x y : ℝ) :
    MatzRadicalSystem m a b x y =
      (m ^ 2 / x ^ 2 + a = m ^ 2 / y ^ 2 + b ∧
        m ^ 2 / x ^ 2 + a =
          Real.sqrt (1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2))) :=
  rfl

/-- Logical equivalence unfolding `MatzRadicalSystem`. -/
@[simp, grind =]
theorem matzRadicalSystem_iff (m a b x y : ℝ) :
    MatzRadicalSystem m a b x y ↔
      (m ^ 2 / x ^ 2 + a = m ^ 2 / y ^ 2 + b ∧
        m ^ 2 / x ^ 2 + a =
          Real.sqrt (1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2))) :=
  Iff.rfl

/-- Squaring and eliminating `y` (resp. `x`) reduces `MatzRadicalSystem m a b x y` to linear
equations in `m ^ 2 / x ^ 2` and `m ^ 2 / y ^ 2`. -/
theorem matzRadicalSystem_elim_quad {m a b x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hrad : 0 ≤ 1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2))
    (hsys : MatzRadicalSystem m a b x y) :
    (2 + a + b) * (m ^ 2 / x ^ 2) = 1 + b - a - a ^ 2 ∧
      (2 + a + b) * (m ^ 2 / y ^ 2) = 1 + a - b - b ^ 2 := by
  obtain ⟨hxy, hsqrt⟩ := (matzRadicalSystem_iff m a b x y).mp hsys
  have hsq : (m ^ 2 / x ^ 2 + a) ^ 2 =
      1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2) := by
    rw [hsqrt, Real.sq_sqrt hrad]
  have hrad_fac : 1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2) =
      (1 - m ^ 2 / x ^ 2) * (1 - m ^ 2 / y ^ 2) := by
    field_simp
    ring
  have hy_eq : m ^ 2 / y ^ 2 = m ^ 2 / x ^ 2 + a - b := by
    linear_combination -hxy
  rw [hrad_fac, hy_eq] at hsq
  have hx_eq : (2 + a + b) * (m ^ 2 / x ^ 2) = 1 + b - a - a ^ 2 := by
    linear_combination hsq
  refine ⟨hx_eq, ?_⟩
  rw [hy_eq]
  linear_combination hx_eq

private lemma eq_mul_sqrt_or_neg {m z num den : ℝ}
    (hm : m ≠ 0) (hz : z ≠ 0) (hnum : num ≠ 0)
    (heq : den * (m ^ 2 / z ^ 2) = num) :
    z = m * Real.sqrt (den / num) ∨ z = -(m * Real.sqrt (den / num)) := by
  field_simp at heq
  have hdiv : den / num = (z / m) ^ 2 := by
    rw [div_pow, div_eq_div_iff hnum (pow_ne_zero 2 hm)]
    exact heq
  have hpos : 0 ≤ den / num := hdiv ▸ sq_nonneg (z / m)
  have hzsq : z ^ 2 = (m * Real.sqrt (den / num)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos, mul_div_assoc', eq_div_iff hnum, ← heq]
    ring
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hzsq

/-- Necessary conditions for a nonzero solution `(x, y)` of `MatzRadicalSystem m a b x y` when
`m ≠ 0` and `2 + a + b ≠ 0`: nonvanishing of `1 + b - a - a ^ 2` and `1 + a - b - b ^ 2`,
nonnegativity of `(1 + a) * (1 + b) / (2 + a + b)`, and the signed square-root formulas. -/
theorem matzRadicalSystem_necessary {m a b x y : ℝ} (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hab : 2 + a + b ≠ 0)
    (hrad : 0 ≤ 1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2))
    (hsys : MatzRadicalSystem m a b x y) :
    1 + b - a - a ^ 2 ≠ 0 ∧
      1 + a - b - b ^ 2 ≠ 0 ∧
      0 ≤ (1 + a) * (1 + b) / (2 + a + b) ∧
      (x = m * Real.sqrt ((2 + a + b) / (1 + b - a - a ^ 2)) ∨
        x = -(m * Real.sqrt ((2 + a + b) / (1 + b - a - a ^ 2)))) ∧
      (y = m * Real.sqrt ((2 + a + b) / (1 + a - b - b ^ 2)) ∨
        y = -(m * Real.sqrt ((2 + a + b) / (1 + a - b - b ^ 2)))) := by
  obtain ⟨hx_eq, hy_eq⟩ := matzRadicalSystem_elim_quad hx hy hrad hsys
  have hnum_x : 1 + b - a - a ^ 2 ≠ 0 := by
    rw [← hx_eq]
    exact mul_ne_zero hab (div_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 hx))
  have hnum_y : 1 + a - b - b ^ 2 ≠ 0 := by
    rw [← hy_eq]
    exact mul_ne_zero hab (div_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 hy))
  have hsqrt : m ^ 2 / x ^ 2 + a =
      Real.sqrt (1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2)) :=
    ((matzRadicalSystem_iff m a b x y).mp hsys).2
  have hnn : 0 ≤ m ^ 2 / x ^ 2 + a := hsqrt ▸ Real.sqrt_nonneg _
  have hux : m ^ 2 / x ^ 2 = (1 + b - a - a ^ 2) / (2 + a + b) := by
    have hx_eq' := hx_eq
    field_simp at hx_eq'
    field_simp
    linear_combination hx_eq'
  have hsign : 0 ≤ (1 + a) * (1 + b) / (2 + a + b) := by
    have hid : (1 + a) * (1 + b) / (2 + a + b) = m ^ 2 / x ^ 2 + a := by
      rw [hux]
      field_simp
      ring
    rw [hid]
    exact hnn
  exact ⟨hnum_x, hnum_y, hsign,
    eq_mul_sqrt_or_neg hm hx hnum_x hx_eq,
    eq_mul_sqrt_or_neg hm hy hnum_y hy_eq⟩

/-- Sufficiency of Corbin's radical formulas: under positivity of the two radical arguments and
nonnegativity of `(1 + a) * (1 + b) / (2 + a + b)`, each of the four sign combinations
`sx, sy ∈ {1, -1}` yields nonzero `x, y` with nonnegative radicand satisfying
`MatzRadicalSystem m a b x y`. -/
theorem matzRadicalSystem_sufficient {m a b sx sy : ℝ} (hm : m ≠ 0) (hab : 2 + a + b ≠ 0)
    (hpx : 0 < (2 + a + b) / (1 + b - a - a ^ 2))
    (hpy : 0 < (2 + a + b) / (1 + a - b - b ^ 2))
    (hsign : 0 ≤ (1 + a) * (1 + b) / (2 + a + b))
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    let x := sx * m * Real.sqrt ((2 + a + b) / (1 + b - a - a ^ 2))
    let y := sy * m * Real.sqrt ((2 + a + b) / (1 + a - b - b ^ 2))
    x ≠ 0 ∧ y ≠ 0 ∧
      0 ≤ 1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2) ∧
      MatzRadicalSystem m a b x y := by
  intro x y
  have hnum_x : 1 + b - a - a ^ 2 ≠ 0 := by
    intro h
    rw [h, div_zero] at hpx
    exact lt_irrefl 0 hpx
  have hnum_y : 1 + a - b - b ^ 2 ≠ 0 := by
    intro h
    rw [h, div_zero] at hpy
    exact lt_irrefl 0 hpy
  have hsx_ne : sx ≠ 0 := by rcases hsx with rfl | rfl <;> norm_num
  have hsy_ne : sy ≠ 0 := by rcases hsy with rfl | rfl <;> norm_num
  have hsx_sq : sx ^ 2 = 1 := by rcases hsx with rfl | rfl <;> norm_num
  have hsy_sq : sy ^ 2 = 1 := by rcases hsy with rfl | rfl <;> norm_num
  have hx_ne : x ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsx_ne hm) (Real.sqrt_pos.mpr hpx).ne'
  have hy_ne : y ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsy_ne hm) (Real.sqrt_pos.mpr hpy).ne'
  have hx_sq : x ^ 2 = m ^ 2 * ((2 + a + b) / (1 + b - a - a ^ 2)) := by
    dsimp [x]
    rw [mul_pow, mul_pow, hsx_sq, one_mul, Real.sq_sqrt (le_of_lt hpx)]
  have hy_sq : y ^ 2 = m ^ 2 * ((2 + a + b) / (1 + a - b - b ^ 2)) := by
    dsimp [y]
    rw [mul_pow, mul_pow, hsy_sq, one_mul, Real.sq_sqrt (le_of_lt hpy)]
  have hmx : m ^ 2 / x ^ 2 = (1 + b - a - a ^ 2) / (2 + a + b) := by
    rw [hx_sq]
    field_simp
  have hmy : m ^ 2 / y ^ 2 = (1 + a - b - b ^ 2) / (2 + a + b) := by
    rw [hy_sq]
    field_simp
  have hrad_eq : 1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2) =
      ((1 + a) * (1 + b) / (2 + a + b)) ^ 2 := by
    have hfac : 1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2) =
        (1 - m ^ 2 / x ^ 2) * (1 - m ^ 2 / y ^ 2) := by
      field_simp
      ring
    rw [hfac, hmx, hmy]
    field_simp
    ring
  have hrad : 0 ≤ 1 - m ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) + m ^ 4 / (x ^ 2 * y ^ 2) := by
    rw [hrad_eq]
    exact sq_nonneg _
  refine ⟨hx_ne, hy_ne, hrad, ?_⟩
  rw [matzRadicalSystem_iff]
  refine ⟨?_, ?_⟩
  · rw [hmx, hmy]
    field_simp
    ring
  · rw [hrad_eq, Real.sqrt_sq hsign, hmx]
    field_simp
    ring

/-- Explicit nontrivial solution witness for `MatzRadicalSystem` at `m = 1`, `a = 0`, `b = 0`. -/
theorem matzRadicalSystem_witness : MatzRadicalSystem 1 0 0 (Real.sqrt 2) (Real.sqrt 2) := by
  have h := matzRadicalSystem_sufficient (m := 1) (a := 0) (b := 0) (sx := 1) (sy := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (Or.inl rfl)
  convert h.2.2.2 using 2 <;> norm_num

end Papers.arxiv_2310_13958

end
