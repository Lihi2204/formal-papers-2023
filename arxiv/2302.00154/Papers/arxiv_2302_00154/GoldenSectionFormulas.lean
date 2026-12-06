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

public import Papers.arxiv_2302_00154.GoldenSectionNorms

/-!
# Classification of Machin-Type Formulas with Powers of the Golden Section

This module completes Section 4 (`\label{sec:phi}`) of Gasull, Luca, and Varona,
*Three essays on Machin's type formulas* (`arXiv:2302.00154v2`), under standard Lean axioms,
classifying all two-term Machin-type formulas
$$a \arctan(\phi^\kappa) + b \arctan(\phi^\ell) = \frac{\pi}{4}$$
with $a, b \in \mathbb{Q}$ and $\kappa, \ell \in \mathbb{Z} \setminus \{0\}$, where
$\phi = (1 + \sqrt{5}) / 2$ denotes the golden section (`Real.goldenRatio`).

Combining the biquadratic norm, prime-ideal separation, single-term irrationality, and
Carmichael primitive-divisor reduction from `Papers.arxiv_2302_00154.GoldenSectionNorms` with
direct verification of the four positive identities and reciprocal sign-flip transformations
$(\kappa, \ell) \mapsto (\pm \kappa, \pm \ell)$, we prove that:
1. For $1 \le \ell < \kappa$, the solutions are $(1/3, 1/3, 3, 1)$, $(1/5, 2/5, 6, 2)$,
   $(1/7, 3/7, 5, 3)$ (same-sign coefficients, Luca–Stănică), and $(-1/2, 3/2, 5, 1)$
   (opposite-sign coefficients, missed in Luca–Stănică).
2. For $\kappa, \ell \in \mathbb{Z} \setminus \{0\}$ with $|\ell| \le |\kappa|$ and
   $\kappa + \ell \ne 0$, the solutions are precisely the 16 quadruples in
   `goldenMachinSolutions`.

## Main declarations

* `goldenMachinSolutions`, `goldenMachinSolutions_def`, `mem_goldenMachinSolutions_iff`,
  `IsGoldenMachinQuadruple`, `isGoldenMachinQuadruple_def`, `isGoldenMachinQuadruple_iff`,
  `IsGoldenMachinQuadruple.domain`, `IsGoldenMachinQuadruple.neg_left`,
  `IsGoldenMachinQuadruple.neg_right`, `IsGoldenMachinQuadruple.neg_both`.
* `half_arctan_goldenRatio_zpow_add_neg`, `rat_mul_arctan_goldenRatio_zpow_neg_left_iff`,
  `rat_mul_arctan_goldenRatio_zpow_neg_right_iff`,
  `rat_mul_arctan_goldenRatio_zpow_neg_both_iff`.
* `goldenMachin_pos_three_one`, `goldenMachin_pos_six_two`, `goldenMachin_pos_five_three`,
  `goldenMachin_pos_five_one`, `IsGoldenMachinQuadruple.eq_pi_div_four`,
  `eq_pi_div_four_of_mem_goldenMachinSolutions`, `goldenMachin_all_sixteen`,
  `IsGoldenMachinQuadruple.odd_prime_dvd_fibBiquadNorm_iff`.
* `rat_mul_arctan_goldenRatio_pow_eq_pi_div_four_iff`,
  `rat_mul_arctan_goldenRatio_pow_same_sign_iff`, `rat_mul_arctan_goldenRatio_pow_opp_sign_iff`,
  `rat_mul_arctan_goldenRatio_zpow_eq_pi_div_four_iff`,
  `domain_and_rat_mul_arctan_goldenRatio_zpow_eq_pi_div_four_iff`,
  `goldenMachin_diagonal_witness`, `goldenMachin_zero_exponent_witness`,
  `goldenMachin_swapped_order_witness`.

## Source correspondence

`Machin-three-issues-final.tex` (`arXiv:2302.00154v2`, Sections 1
and 4 `\label{sec:phi}`): four positive identities (`goldenMachin_pos_*`), trivial diagonal
family and sign-flip symmetries (`half_arctan_goldenRatio_zpow_add_neg`,
`rat_mul_arctan_goldenRatio_zpow_neg_*_iff`, `goldenMachin_diagonal_witness`), and the 16-element
classification `\label{eq:phikl}` (`goldenMachinSolutions`, `IsGoldenMachinQuadruple`,
`rat_mul_arctan_goldenRatio_pow_eq_pi_div_four_iff`,
`rat_mul_arctan_goldenRatio_zpow_eq_pi_div_four_iff`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00154

open Real
open scoped goldenRatio

/-! ### Sixteen-element solution set and sign-flip symmetries -/

/-- The explicit 16-element set of rational-exponent golden-section Machin quadruples
`(a, b, κ, ℓ)` with `κ ≠ 0`, `ℓ ≠ 0`, `|ℓ| ≤ |κ|`, and `κ + ℓ ≠ 0`. -/
def goldenMachinSolutions : Set (ℚ × ℚ × ℤ × ℤ) :=
  {(1 / 3, 1 / 3, 3, 1), (1, 1, -3, -1), (-1, 1, -3, 1), (1, -1, 3, -1),
   (1 / 5, 2 / 5, 6, 2), (1, 2, -6, -2), (-1 / 3, 2 / 3, -6, 2), (1, -2, 6, -2),
   (1 / 7, 3 / 7, 5, 3), (1, 3, -5, -3), (-1 / 5, 3 / 5, -5, 3), (1, -3, 5, -3),
   (-1 / 2, 3 / 2, 5, 1), (-1 / 2, 3 / 2, -5, -1), (1 / 4, 3 / 4, -5, 1), (1 / 4, 3 / 4, 5, -1)}

/-- Definitional unfolding of `goldenMachinSolutions`. -/
theorem goldenMachinSolutions_def :
    goldenMachinSolutions =
      {(1 / 3, 1 / 3, 3, 1), (1, 1, -3, -1), (-1, 1, -3, 1), (1, -1, 3, -1),
       (1 / 5, 2 / 5, 6, 2), (1, 2, -6, -2), (-1 / 3, 2 / 3, -6, 2), (1, -2, 6, -2),
       (1 / 7, 3 / 7, 5, 3), (1, 3, -5, -3), (-1 / 5, 3 / 5, -5, 3), (1, -3, 5, -3),
       (-1 / 2, 3 / 2, 5, 1), (-1 / 2, 3 / 2, -5, -1),
       (1 / 4, 3 / 4, -5, 1), (1 / 4, 3 / 4, 5, -1)} :=
  rfl

@[simp, grind =]
theorem mem_goldenMachinSolutions_iff {a b : ℚ} {κ ℓ : ℤ} :
    (a, b, κ, ℓ) ∈ goldenMachinSolutions ↔
      (a = 3⁻¹ ∧ b = 3⁻¹ ∧ κ = 3 ∧ ℓ = 1) ∨ (a = 1 ∧ b = 1 ∧ κ = -3 ∧ ℓ = -1) ∨
      (a = -1 ∧ b = 1 ∧ κ = -3 ∧ ℓ = 1) ∨ (a = 1 ∧ b = -1 ∧ κ = 3 ∧ ℓ = -1) ∨
      (a = 5⁻¹ ∧ b = 2 / 5 ∧ κ = 6 ∧ ℓ = 2) ∨ (a = 1 ∧ b = 2 ∧ κ = -6 ∧ ℓ = -2) ∨
      (a = -(3⁻¹) ∧ b = 2 / 3 ∧ κ = -6 ∧ ℓ = 2) ∨ (a = 1 ∧ b = -2 ∧ κ = 6 ∧ ℓ = -2) ∨
      (a = 7⁻¹ ∧ b = 3 / 7 ∧ κ = 5 ∧ ℓ = 3) ∨ (a = 1 ∧ b = 3 ∧ κ = -5 ∧ ℓ = -3) ∨
      (a = -(5⁻¹) ∧ b = 3 / 5 ∧ κ = -5 ∧ ℓ = 3) ∨ (a = 1 ∧ b = -3 ∧ κ = 5 ∧ ℓ = -3) ∨
      (a = -(2⁻¹) ∧ b = 3 / 2 ∧ κ = 5 ∧ ℓ = 1) ∨ (a = -(2⁻¹) ∧ b = 3 / 2 ∧ κ = -5 ∧ ℓ = -1) ∨
      (a = 4⁻¹ ∧ b = 3 / 4 ∧ κ = -5 ∧ ℓ = 1) ∨ (a = 4⁻¹ ∧ b = 3 / 4 ∧ κ = 5 ∧ ℓ = -1) := by
  simp only [goldenMachinSolutions_def, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  norm_num

/-- Predicate asserting that `(a, b, κ, ℓ)` belongs to the 16-element solution set
`goldenMachinSolutions`. -/
def IsGoldenMachinQuadruple (a b : ℚ) (κ ℓ : ℤ) : Prop :=
  (a, b, κ, ℓ) ∈ goldenMachinSolutions

/-- Definitional unfolding of `IsGoldenMachinQuadruple`. -/
theorem isGoldenMachinQuadruple_def (a b : ℚ) (κ ℓ : ℤ) :
    IsGoldenMachinQuadruple a b κ ℓ ↔ (a, b, κ, ℓ) ∈ goldenMachinSolutions :=
  Iff.rfl

@[simp, grind =]
theorem isGoldenMachinQuadruple_iff {a b : ℚ} {κ ℓ : ℤ} :
    IsGoldenMachinQuadruple a b κ ℓ ↔
      (a = 3⁻¹ ∧ b = 3⁻¹ ∧ κ = 3 ∧ ℓ = 1) ∨ (a = 1 ∧ b = 1 ∧ κ = -3 ∧ ℓ = -1) ∨
      (a = -1 ∧ b = 1 ∧ κ = -3 ∧ ℓ = 1) ∨ (a = 1 ∧ b = -1 ∧ κ = 3 ∧ ℓ = -1) ∨
      (a = 5⁻¹ ∧ b = 2 / 5 ∧ κ = 6 ∧ ℓ = 2) ∨ (a = 1 ∧ b = 2 ∧ κ = -6 ∧ ℓ = -2) ∨
      (a = -(3⁻¹) ∧ b = 2 / 3 ∧ κ = -6 ∧ ℓ = 2) ∨ (a = 1 ∧ b = -2 ∧ κ = 6 ∧ ℓ = -2) ∨
      (a = 7⁻¹ ∧ b = 3 / 7 ∧ κ = 5 ∧ ℓ = 3) ∨ (a = 1 ∧ b = 3 ∧ κ = -5 ∧ ℓ = -3) ∨
      (a = -(5⁻¹) ∧ b = 3 / 5 ∧ κ = -5 ∧ ℓ = 3) ∨ (a = 1 ∧ b = -3 ∧ κ = 5 ∧ ℓ = -3) ∨
      (a = -(2⁻¹) ∧ b = 3 / 2 ∧ κ = 5 ∧ ℓ = 1) ∨ (a = -(2⁻¹) ∧ b = 3 / 2 ∧ κ = -5 ∧ ℓ = -1) ∨
      (a = 4⁻¹ ∧ b = 3 / 4 ∧ κ = -5 ∧ ℓ = 1) ∨ (a = 4⁻¹ ∧ b = 3 / 4 ∧ κ = 5 ∧ ℓ = -1) := by
  rw [isGoldenMachinQuadruple_def, mem_goldenMachinSolutions_iff]

@[elab_as_elim]
private lemma IsGoldenMachinQuadruple.cases_sixteen {P : ℚ → ℚ → ℤ → ℤ → Prop}
    {a b : ℚ} {κ ℓ : ℤ} (h : IsGoldenMachinQuadruple a b κ ℓ)
    (h1 : P 3⁻¹ 3⁻¹ 3 1) (h2 : P 1 1 (-3) (-1)) (h3 : P (-1) 1 (-3) 1) (h4 : P 1 (-1) 3 (-1))
    (h5 : P 5⁻¹ (2 / 5) 6 2) (h6 : P 1 2 (-6) (-2))
    (h7 : P (-(3⁻¹)) (2 / 3) (-6) 2) (h8 : P 1 (-2) 6 (-2))
    (h9 : P 7⁻¹ (3 / 7) 5 3) (h10 : P 1 3 (-5) (-3))
    (h11 : P (-(5⁻¹)) (3 / 5) (-5) 3) (h12 : P 1 (-3) 5 (-3))
    (h13 : P (-(2⁻¹)) (3 / 2) 5 1) (h14 : P (-(2⁻¹)) (3 / 2) (-5) (-1))
    (h15 : P 4⁻¹ (3 / 4) (-5) 1) (h16 : P 4⁻¹ (3 / 4) 5 (-1)) : P a b κ ℓ := by
  rw [isGoldenMachinQuadruple_iff] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
  exacts [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

/-- Every quadruple satisfying `IsGoldenMachinQuadruple a b κ ℓ` satisfies all standing domain
conditions `a ≠ 0`, `b ≠ 0`, `κ ≠ 0`, `ℓ ≠ 0`, `|ℓ| ≤ |κ|`, and `κ + ℓ ≠ 0`. -/
theorem IsGoldenMachinQuadruple.domain {a b : ℚ} {κ ℓ : ℤ}
    (h : IsGoldenMachinQuadruple a b κ ℓ) :
    a ≠ 0 ∧ b ≠ 0 ∧ κ ≠ 0 ∧ ℓ ≠ 0 ∧ |ℓ| ≤ |κ| ∧ κ + ℓ ≠ 0 := by
  refine h.cases_sixteen ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- Trivial diagonal family (`κ + ℓ = 0`):
`(1 / 2) * arctan (φ ^ k) + (1 / 2) * arctan (φ ^ (-k)) = π / 4` for every `k : ℤ`. -/
theorem half_arctan_goldenRatio_zpow_add_neg (k : ℤ) :
    (1 / 2 : ℝ) * arctan (φ ^ k) + (1 / 2 : ℝ) * arctan (φ ^ (-k)) = π / 4 := by
  linarith [arctan_goldenRatio_zpow_add_neg k]

/-- Sign-flip symmetry replacing `κ` by `-κ` whenever `2 * a ≠ 1`. -/
theorem rat_mul_arctan_goldenRatio_zpow_neg_left_iff {a b : ℚ} {κ ℓ : ℤ} (ha : 2 * a ≠ 1) :
    (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4 ↔
      ((-a / (1 - 2 * a) : ℚ) : ℝ) * arctan (φ ^ (-κ)) +
        ((b / (1 - 2 * a) : ℚ) : ℝ) * arctan (φ ^ ℓ) = π / 4 := by
  have hdenR : (1 - 2 * (a : ℝ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ha.symm
  rw [show arctan (φ ^ κ) = π / 2 - arctan (φ ^ (-κ)) by
    linarith [arctan_goldenRatio_zpow_add_neg κ]]
  push_cast
  constructor <;> intro h
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdenR]
    linear_combination h
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdenR] at h
    linear_combination h

/-- Sign-flip symmetry replacing `ℓ` by `-ℓ` whenever `2 * b ≠ 1`. -/
theorem rat_mul_arctan_goldenRatio_zpow_neg_right_iff {a b : ℚ} {κ ℓ : ℤ} (hb : 2 * b ≠ 1) :
    (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4 ↔
      ((a / (1 - 2 * b) : ℚ) : ℝ) * arctan (φ ^ κ) +
        ((-b / (1 - 2 * b) : ℚ) : ℝ) * arctan (φ ^ (-ℓ)) = π / 4 := by
  simpa only [add_comm] using
    rat_mul_arctan_goldenRatio_zpow_neg_left_iff (a := b) (b := a) (κ := ℓ) (ℓ := κ) hb

/-- Sign-flip symmetry replacing `(κ, ℓ)` by `(-κ, -ℓ)` whenever `2 * a + 2 * b ≠ 1`. -/
theorem rat_mul_arctan_goldenRatio_zpow_neg_both_iff {a b : ℚ} {κ ℓ : ℤ}
    (hab : 2 * a + 2 * b ≠ 1) :
    (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4 ↔
      ((a / (2 * a + 2 * b - 1) : ℚ) : ℝ) * arctan (φ ^ (-κ)) +
        ((b / (2 * a + 2 * b - 1) : ℚ) : ℝ) * arctan (φ ^ (-ℓ)) = π / 4 := by
  have hdenR : (2 * (a : ℝ) + 2 * (b : ℝ) - 1) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab
  rw [show arctan (φ ^ κ) = π / 2 - arctan (φ ^ (-κ)) by
      linarith [arctan_goldenRatio_zpow_add_neg κ],
    show arctan (φ ^ ℓ) = π / 2 - arctan (φ ^ (-ℓ)) by
      linarith [arctan_goldenRatio_zpow_add_neg ℓ]]
  push_cast
  constructor <;> intro h
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdenR]
    linear_combination -h
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdenR] at h
    linear_combination -h

/-- Closure of `IsGoldenMachinQuadruple` under the left sign flip `κ ↦ -κ`. -/
theorem IsGoldenMachinQuadruple.neg_left {a b : ℚ} {κ ℓ : ℤ}
    (h : IsGoldenMachinQuadruple a b κ ℓ) :
    IsGoldenMachinQuadruple (-a / (1 - 2 * a)) (b / (1 - 2 * a)) (-κ) ℓ := by
  refine h.cases_sixteen ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [isGoldenMachinQuadruple_iff]; norm_num)

/-- Closure of `IsGoldenMachinQuadruple` under the right sign flip `ℓ ↦ -ℓ`. -/
theorem IsGoldenMachinQuadruple.neg_right {a b : ℚ} {κ ℓ : ℤ}
    (h : IsGoldenMachinQuadruple a b κ ℓ) :
    IsGoldenMachinQuadruple (a / (1 - 2 * b)) (-b / (1 - 2 * b)) κ (-ℓ) := by
  refine h.cases_sixteen ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [isGoldenMachinQuadruple_iff]; norm_num)

/-- Closure of `IsGoldenMachinQuadruple` under simultaneous negation `(κ, ℓ) ↦ (-κ, -ℓ)`. -/
theorem IsGoldenMachinQuadruple.neg_both {a b : ℚ} {κ ℓ : ℤ}
    (h : IsGoldenMachinQuadruple a b κ ℓ) :
    IsGoldenMachinQuadruple (a / (2 * a + 2 * b - 1)) (b / (2 * a + 2 * b - 1)) (-κ) (-ℓ) := by
  refine h.cases_sixteen ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [isGoldenMachinQuadruple_iff]; norm_num)

/-! ### Concrete positive and signed golden-section identities -/

private lemma goldenRatio_zpow_neg_eq {k : ℕ} {x : ℝ} (hx : φ ^ k * x = 1) :
    φ ^ (-(k : ℤ)) = x := by
  rw [zpow_neg, zpow_natCast, inv_eq_of_mul_eq_one_right hx]

private lemma goldenRatio_zpow_neg_one : φ ^ (-1 : ℤ) = φ - 1 :=
  goldenRatio_zpow_neg_eq (k := 1) (by linear_combination goldenRatio_sq)

private lemma goldenRatio_zpow_neg_two : φ ^ (-2 : ℤ) = 2 - φ :=
  goldenRatio_zpow_neg_eq (k := 2) (by have := goldenRatio_sq; grind)

private lemma goldenRatio_zpow_neg_three : φ ^ (-3 : ℤ) = 2 * φ - 3 :=
  goldenRatio_zpow_neg_eq (k := 3) (by have := goldenRatio_sq; grind)

private lemma goldenRatio_zpow_neg_five : φ ^ (-5 : ℤ) = 5 * φ - 8 :=
  goldenRatio_zpow_neg_eq (k := 5) (by have := goldenRatio_sq; grind)

private lemma goldenRatio_zpow_neg_six : φ ^ (-6 : ℤ) = 13 - 8 * φ :=
  goldenRatio_zpow_neg_eq (k := 6) (by have := goldenRatio_sq; grind)

private lemma goldenRatio_zpow_neg_lt_one (n : ℕ) (hn : 1 ≤ n) : φ ^ (-(n : ℤ)) < 1 := by
  rw [zpow_neg, zpow_natCast]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_goldenRatio (by omega))

private lemma goldenRatio_lt_five_thirds : φ < 5 / 3 := by
  have hs5 : √5 < 7 / 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [goldenRatio]; linarith

private lemma goldenMachin_neg_three_neg_one :
    arctan (φ ^ (-3 : ℤ)) + arctan (φ ^ (-1 : ℤ)) = π / 4 := by
  have h3 : φ ^ (-3 : ℤ) < 1 := goldenRatio_zpow_neg_lt_one 3 (by omega)
  have h1 : φ ^ (-1 : ℤ) < 1 := goldenRatio_zpow_neg_lt_one 1 (by omega)
  have h3_pos : 0 < φ ^ (-3 : ℤ) := zpow_pos goldenRatio_pos _
  rw [arctan_add (by nlinarith)]
  have hden : 1 - φ ^ (-3 : ℤ) * φ ^ (-1 : ℤ) ≠ 0 := by nlinarith
  have hq : (φ ^ (-3 : ℤ) + φ ^ (-1 : ℤ)) / (1 - φ ^ (-3 : ℤ) * φ ^ (-1 : ℤ)) = 1 := by
    rw [div_eq_one_iff_eq hden, goldenRatio_zpow_neg_three, goldenRatio_zpow_neg_one]
    linear_combination 2 * goldenRatio_sq
  rw [hq, arctan_one]

/-- First positive golden-section Machin formula:
`(1 / 3) * arctan (φ ^ 3) + (1 / 3) * arctan φ = π / 4`. -/
theorem goldenMachin_pos_three_one :
    (1 / 3 : ℝ) * arctan (φ ^ 3) + (1 / 3 : ℝ) * arctan φ = π / 4 := by
  have hneg : ((1 : ℚ) : ℝ) * arctan (φ ^ (-3 : ℤ)) +
      ((1 : ℚ) : ℝ) * arctan (φ ^ (-1 : ℤ)) = π / 4 := by
    simpa only [Rat.cast_one, one_mul] using goldenMachin_neg_three_neg_one
  have hpos := (rat_mul_arctan_goldenRatio_zpow_neg_both_iff
    (a := 1) (b := 1) (κ := -3) (ℓ := -1) (by norm_num)).mp hneg
  have hc : ((1 / (2 * 1 + 2 * 1 - 1) : ℚ) : ℝ) = 1 / 3 := by norm_num
  rwa [hc, show (-(-3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, show (-(-1 : ℤ)) = (1 : ℤ) from rfl,
    zpow_natCast, zpow_one] at hpos

private lemma goldenMachin_neg_six_neg_two :
    arctan (φ ^ (-6 : ℤ)) + 2 * arctan (φ ^ (-2 : ℤ)) = π / 4 := by
  have h2_pos : 0 < φ ^ (-2 : ℤ) := zpow_pos goldenRatio_pos _
  have h2_lt : φ ^ (-2 : ℤ) < 1 := goldenRatio_zpow_neg_lt_one 2 (by omega)
  have h6_pos : 0 < φ ^ (-6 : ℤ) := zpow_pos goldenRatio_pos _
  have h6_lt : φ ^ (-6 : ℤ) < 1 := goldenRatio_zpow_neg_lt_one 6 (by omega)
  rw [two_mul_arctan (by linarith) h2_lt]
  set t : ℝ := 2 * φ ^ (-2 : ℤ) / (1 - (φ ^ (-2 : ℤ)) ^ 2)
  have ht_pos : 0 < t := div_pos (by positivity) (sub_pos.mpr (by nlinarith))
  have ht_lt : t < 1 := by
    rw [div_lt_one (sub_pos.mpr (by nlinarith)), goldenRatio_zpow_neg_two]
    nlinarith [goldenRatio_sq, one_lt_goldenRatio]
  rw [arctan_add (by nlinarith)]
  have h1t : 1 - φ ^ (-6 : ℤ) * t ≠ 0 := by nlinarith
  have h12 : 1 - (φ ^ (-2 : ℤ)) ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (by nlinarith))
  have hq : (φ ^ (-6 : ℤ) + t) / (1 - φ ^ (-6 : ℤ) * t) = 1 := by
    rw [div_eq_one_iff_eq h1t]; dsimp [t]
    rw [goldenRatio_zpow_neg_two] at h12
    rw [goldenRatio_zpow_neg_six, goldenRatio_zpow_neg_two]; field_simp [h12]
    have hφ2 : φ ^ 2 = φ + 1 := goldenRatio_sq
    grind
  rw [hq, arctan_one]

/-- Second positive golden-section Machin formula:
`(1 / 5) * arctan (φ ^ 6) + (2 / 5) * arctan (φ ^ 2) = π / 4`. -/
theorem goldenMachin_pos_six_two :
    (1 / 5 : ℝ) * arctan (φ ^ 6) + (2 / 5 : ℝ) * arctan (φ ^ 2) = π / 4 := by
  have hneg : ((1 : ℚ) : ℝ) * arctan (φ ^ (-6 : ℤ)) +
      ((2 : ℚ) : ℝ) * arctan (φ ^ (-2 : ℤ)) = π / 4 := by
    simpa only [Rat.cast_one, one_mul, Rat.cast_ofNat] using goldenMachin_neg_six_neg_two
  have hpos := (rat_mul_arctan_goldenRatio_zpow_neg_both_iff
    (a := 1) (b := 2) (κ := -6) (ℓ := -2) (by norm_num)).mp hneg
  have hc1 : ((1 / (2 * 1 + 2 * 2 - 1) : ℚ) : ℝ) = 1 / 5 := by norm_num
  have hc2 : ((2 / (2 * 1 + 2 * 2 - 1) : ℚ) : ℝ) = 2 / 5 := by norm_num
  rwa [hc1, hc2, show (-(-6 : ℤ)) = ((6 : ℕ) : ℤ) from rfl,
    show (-(-2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast] at hpos

private lemma goldenMachin_neg_five_neg_three :
    arctan (φ ^ (-5 : ℤ)) + 3 * arctan (φ ^ (-3 : ℤ)) = π / 4 := by
  have h3_pos : 0 < φ ^ (-3 : ℤ) := zpow_pos goldenRatio_pos _
  have h3_lt : φ ^ (-3 : ℤ) < 1 := goldenRatio_zpow_neg_lt_one 3 (by omega)
  have h5_pos : 0 < φ ^ (-5 : ℤ) := zpow_pos goldenRatio_pos _
  have h5_lt : φ ^ (-5 : ℤ) < 1 := goldenRatio_zpow_neg_lt_one 5 (by omega)
  have htwo3 : 2 * arctan (φ ^ (-3 : ℤ)) = arctan (1 / 2) := by
    rw [two_mul_arctan (by linarith) h3_lt]; congr 1
    have hden : 1 - (φ ^ (-3 : ℤ)) ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (by nlinarith))
    rw [div_eq_iff hden, goldenRatio_zpow_neg_three]
    linear_combination 2 * goldenRatio_sq
  rw [show 3 * arctan (φ ^ (-3 : ℤ)) = arctan (1 / 2) + arctan (φ ^ (-3 : ℤ)) by linarith,
    arctan_add (by nlinarith)]
  set v : ℝ := (1 / 2 + φ ^ (-3 : ℤ)) / (1 - 1 / 2 * φ ^ (-3 : ℤ))
  have hv_pos : 0 < v := div_pos (by positivity) (by linarith)
  have hv_lt : v < 1 := by
    rw [div_lt_one (by linarith), goldenRatio_zpow_neg_three]
    linarith [goldenRatio_lt_five_thirds]
  rw [arctan_add (by nlinarith)]
  have hden5v : 1 - φ ^ (-5 : ℤ) * v ≠ 0 := by nlinarith
  have hden3 : 1 - 1 / 2 * φ ^ (-3 : ℤ) ≠ 0 := by linarith
  have hq : (φ ^ (-5 : ℤ) + v) / (1 - φ ^ (-5 : ℤ) * v) = 1 := by
    rw [div_eq_one_iff_eq hden5v]; dsimp [v]
    rw [goldenRatio_zpow_neg_three] at hden3
    rw [goldenRatio_zpow_neg_five, goldenRatio_zpow_neg_three]; field_simp [hden3]
    have hφ2 : φ ^ 2 = φ + 1 := goldenRatio_sq
    grind
  rw [hq, arctan_one]

/-- Third positive golden-section Machin formula:
`(1 / 7) * arctan (φ ^ 5) + (3 / 7) * arctan (φ ^ 3) = π / 4`. -/
theorem goldenMachin_pos_five_three :
    (1 / 7 : ℝ) * arctan (φ ^ 5) + (3 / 7 : ℝ) * arctan (φ ^ 3) = π / 4 := by
  have hneg : ((1 : ℚ) : ℝ) * arctan (φ ^ (-5 : ℤ)) +
      ((3 : ℚ) : ℝ) * arctan (φ ^ (-3 : ℤ)) = π / 4 := by
    simpa only [Rat.cast_one, one_mul, Rat.cast_ofNat] using goldenMachin_neg_five_neg_three
  have hpos := (rat_mul_arctan_goldenRatio_zpow_neg_both_iff
    (a := 1) (b := 3) (κ := -5) (ℓ := -3) (by norm_num)).mp hneg
  have hc1 : ((1 / (2 * 1 + 2 * 3 - 1) : ℚ) : ℝ) = 1 / 7 := by norm_num
  have hc2 : ((3 / (2 * 1 + 2 * 3 - 1) : ℚ) : ℝ) = 3 / 7 := by norm_num
  rwa [hc1, hc2, show (-(-5 : ℤ)) = ((5 : ℕ) : ℤ) from rfl,
    show (-(-3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast] at hpos

/-- Fourth positive golden-section Machin formula (missed in Luca–Stănică):
`(-1 / 2) * arctan (φ ^ 5) + (3 / 2) * arctan φ = π / 4`. -/
theorem goldenMachin_pos_five_one :
    (-1 / 2 : ℝ) * arctan (φ ^ 5) + (3 / 2 : ℝ) * arctan φ = π / 4 := by
  have h1_pos : 0 < φ ^ (-1 : ℤ) := zpow_pos goldenRatio_pos _
  have h1_lt : φ ^ (-1 : ℤ) < 1 := goldenRatio_zpow_neg_lt_one 1 (by omega)
  have h4_lt : φ ^ (-4 : ℤ) < 1 := goldenRatio_zpow_neg_lt_one 4 (by omega)
  have htwo1 : 2 * arctan (φ ^ (-1 : ℤ)) = arctan 2 := by
    rw [two_mul_arctan (by linarith) h1_lt]; congr 1
    have hden : 1 - (φ ^ (-1 : ℤ)) ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (by nlinarith))
    rw [div_eq_iff hden, goldenRatio_zpow_neg_one]
    linear_combination 2 * goldenRatio_sq
  have hsum : arctan φ + arctan (φ ^ (-5 : ℤ)) = arctan 2 := by
    have hmul : φ * φ ^ (-5 : ℤ) < 1 := by
      have hm : φ * φ ^ (-5 : ℤ) = φ ^ (-4 : ℤ) := by
        rw [← zpow_one_add₀ goldenRatio_ne_zero]; norm_num
      linarith [hm, h4_lt]
    rw [arctan_add hmul]; congr 1
    have hden : 1 - φ * φ ^ (-5 : ℤ) ≠ 0 := by linarith
    rw [div_eq_iff hden, goldenRatio_zpow_neg_five]
    linear_combination 10 * goldenRatio_sq
  have hrec1 : arctan φ + arctan (φ ^ (-1 : ℤ)) = π / 2 := by
    simpa only [zpow_one] using arctan_goldenRatio_zpow_add_neg 1
  have hrec5 : arctan (φ ^ (5 : ℕ)) + arctan (φ ^ (-5 : ℤ)) = π / 2 := by
    have h5z := arctan_goldenRatio_zpow_add_neg 5
    rwa [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast] at h5z
  linarith

private lemma sign_orbit_quadruples {a₀ b₀ : ℚ} {κ ℓ : ℤ}
    (ha : 2 * a₀ ≠ 1) (hb : 2 * b₀ ≠ 1) (hab : 2 * a₀ + 2 * b₀ ≠ 1)
    (h0 : (a₀ : ℝ) * arctan (φ ^ κ) + (b₀ : ℝ) * arctan (φ ^ ℓ) = π / 4) :
    ((a₀ / (2 * a₀ + 2 * b₀ - 1) : ℚ) : ℝ) * arctan (φ ^ (-κ)) +
        ((b₀ / (2 * a₀ + 2 * b₀ - 1) : ℚ) : ℝ) * arctan (φ ^ (-ℓ)) = π / 4 ∧
      ((-a₀ / (1 - 2 * a₀) : ℚ) : ℝ) * arctan (φ ^ (-κ)) +
        ((b₀ / (1 - 2 * a₀) : ℚ) : ℝ) * arctan (φ ^ ℓ) = π / 4 ∧
      ((a₀ / (1 - 2 * b₀) : ℚ) : ℝ) * arctan (φ ^ κ) +
        ((-b₀ / (1 - 2 * b₀) : ℚ) : ℝ) * arctan (φ ^ (-ℓ)) = π / 4 :=
  ⟨(rat_mul_arctan_goldenRatio_zpow_neg_both_iff hab).mp h0,
   (rat_mul_arctan_goldenRatio_zpow_neg_left_iff ha).mp h0,
   (rat_mul_arctan_goldenRatio_zpow_neg_right_iff hb).mp h0⟩

/-- Every quadruple `(a, b, κ, ℓ)` satisfying `IsGoldenMachinQuadruple a b κ ℓ` solves
`(a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4`. -/
theorem IsGoldenMachinQuadruple.eq_pi_div_four {a b : ℚ} {κ ℓ : ℤ}
    (h : IsGoldenMachinQuadruple a b κ ℓ) :
    (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4 := by
  have h31 : ((1 / 3 : ℚ) : ℝ) * arctan (φ ^ (3 : ℤ)) +
      ((1 / 3 : ℚ) : ℝ) * arctan (φ ^ (1 : ℤ)) = π / 4 := by
    push_cast; simpa using goldenMachin_pos_three_one
  have h62 : ((1 / 5 : ℚ) : ℝ) * arctan (φ ^ (6 : ℤ)) +
      ((2 / 5 : ℚ) : ℝ) * arctan (φ ^ (2 : ℤ)) = π / 4 := by
    push_cast; simpa using goldenMachin_pos_six_two
  have h53 : ((1 / 7 : ℚ) : ℝ) * arctan (φ ^ (5 : ℤ)) +
      ((3 / 7 : ℚ) : ℝ) * arctan (φ ^ (3 : ℤ)) = π / 4 := by
    push_cast; simpa using goldenMachin_pos_five_three
  have h51 : ((-1 / 2 : ℚ) : ℝ) * arctan (φ ^ (5 : ℤ)) +
      ((3 / 2 : ℚ) : ℝ) * arctan (φ ^ (1 : ℤ)) = π / 4 := by
    push_cast; simpa using goldenMachin_pos_five_one
  obtain ⟨h31b, h31l, h31r⟩ := sign_orbit_quadruples (by norm_num) (by norm_num) (by norm_num) h31
  obtain ⟨h62b, h62l, h62r⟩ := sign_orbit_quadruples (by norm_num) (by norm_num) (by norm_num) h62
  obtain ⟨h53b, h53l, h53r⟩ := sign_orbit_quadruples (by norm_num) (by norm_num) (by norm_num) h53
  obtain ⟨h51b, h51l, h51r⟩ := sign_orbit_quadruples (by norm_num) (by norm_num) (by norm_num) h51
  exact h.cases_sixteen
    (by norm_num at h31 ⊢; exact h31) (by norm_num at h31b ⊢; exact h31b)
    (by norm_num at h31l ⊢; exact h31l) (by norm_num at h31r ⊢; exact h31r)
    (by norm_num at h62 ⊢; exact h62) (by norm_num at h62b ⊢; exact h62b)
    (by norm_num at h62l ⊢; exact h62l) (by norm_num at h62r ⊢; exact h62r)
    (by norm_num at h53 ⊢; exact h53) (by norm_num at h53b ⊢; exact h53b)
    (by norm_num at h53l ⊢; exact h53l) (by norm_num at h53r ⊢; exact h53r)
    (by norm_num at h51 ⊢; exact h51) (by norm_num at h51b ⊢; exact h51b)
    (by norm_num at h51l ⊢; exact h51l) (by norm_num at h51r ⊢; exact h51r)

/-- Every quadruple `(a, b, κ, ℓ) ∈ goldenMachinSolutions` satisfies
`(a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4`. -/
theorem eq_pi_div_four_of_mem_goldenMachinSolutions {a b : ℚ} {κ ℓ : ℤ}
    (h : (a, b, κ, ℓ) ∈ goldenMachinSolutions) :
    (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4 :=
  IsGoldenMachinQuadruple.eq_pi_div_four ((isGoldenMachinQuadruple_def a b κ ℓ).mpr h)

/-- Explicit verification of all 16 signed golden-section Machin-type identities. -/
theorem goldenMachin_all_sixteen :
    (1 / 3 : ℝ) * arctan (φ ^ (3 : ℤ)) + (1 / 3 : ℝ) * arctan (φ ^ (1 : ℤ)) = π / 4 ∧
    (1 : ℝ) * arctan (φ ^ (-3 : ℤ)) + (1 : ℝ) * arctan (φ ^ (-1 : ℤ)) = π / 4 ∧
    (-1 : ℝ) * arctan (φ ^ (-3 : ℤ)) + (1 : ℝ) * arctan (φ ^ (1 : ℤ)) = π / 4 ∧
    (1 : ℝ) * arctan (φ ^ (3 : ℤ)) + (-1 : ℝ) * arctan (φ ^ (-1 : ℤ)) = π / 4 ∧
    (1 / 5 : ℝ) * arctan (φ ^ (6 : ℤ)) + (2 / 5 : ℝ) * arctan (φ ^ (2 : ℤ)) = π / 4 ∧
    (1 : ℝ) * arctan (φ ^ (-6 : ℤ)) + (2 : ℝ) * arctan (φ ^ (-2 : ℤ)) = π / 4 ∧
    (-1 / 3 : ℝ) * arctan (φ ^ (-6 : ℤ)) + (2 / 3 : ℝ) * arctan (φ ^ (2 : ℤ)) = π / 4 ∧
    (1 : ℝ) * arctan (φ ^ (6 : ℤ)) + (-2 : ℝ) * arctan (φ ^ (-2 : ℤ)) = π / 4 ∧
    (1 / 7 : ℝ) * arctan (φ ^ (5 : ℤ)) + (3 / 7 : ℝ) * arctan (φ ^ (3 : ℤ)) = π / 4 ∧
    (1 : ℝ) * arctan (φ ^ (-5 : ℤ)) + (3 : ℝ) * arctan (φ ^ (-3 : ℤ)) = π / 4 ∧
    (-1 / 5 : ℝ) * arctan (φ ^ (-5 : ℤ)) + (3 / 5 : ℝ) * arctan (φ ^ (3 : ℤ)) = π / 4 ∧
    (1 : ℝ) * arctan (φ ^ (5 : ℤ)) + (-3 : ℝ) * arctan (φ ^ (-3 : ℤ)) = π / 4 ∧
    (-1 / 2 : ℝ) * arctan (φ ^ (5 : ℤ)) + (3 / 2 : ℝ) * arctan (φ ^ (1 : ℤ)) = π / 4 ∧
    (-1 / 2 : ℝ) * arctan (φ ^ (-5 : ℤ)) + (3 / 2 : ℝ) * arctan (φ ^ (-1 : ℤ)) = π / 4 ∧
    (1 / 4 : ℝ) * arctan (φ ^ (-5 : ℤ)) + (3 / 4 : ℝ) * arctan (φ ^ (1 : ℤ)) = π / 4 ∧
    (1 / 4 : ℝ) * arctan (φ ^ (5 : ℤ)) + (3 / 4 : ℝ) * arctan (φ ^ (-1 : ℤ)) = π / 4 := by
  have h (a b : ℚ) (κ ℓ : ℤ) (hm : (a, b, κ, ℓ) ∈ goldenMachinSolutions) :=
    eq_pi_div_four_of_mem_goldenMachinSolutions hm
  exact ⟨by simpa using h (1 / 3) (1 / 3) 3 1 (by simp),
    by simpa using h 1 1 (-3) (-1) (by simp), by simpa using h (-1) 1 (-3) 1 (by simp),
    by simpa using h 1 (-1) 3 (-1) (by simp), by simpa using h (1 / 5) (2 / 5) 6 2 (by simp),
    by simpa using h 1 2 (-6) (-2) (by simp),
    by simpa using h (-1 / 3) (2 / 3) (-6) 2 (by rw [mem_goldenMachinSolutions_iff]; norm_num),
    by simpa using h 1 (-2) 6 (-2) (by simp), by simpa using h (1 / 7) (3 / 7) 5 3 (by simp),
    by simpa using h 1 3 (-5) (-3) (by simp),
    by simpa using h (-1 / 5) (3 / 5) (-5) 3 (by rw [mem_goldenMachinSolutions_iff]; norm_num),
    by simpa using h 1 (-3) 5 (-3) (by simp),
    by simpa using h (-1 / 2) (3 / 2) 5 1 (by rw [mem_goldenMachinSolutions_iff]; norm_num),
    by simpa using h (-1 / 2) (3 / 2) (-5) (-1) (by rw [mem_goldenMachinSolutions_iff]; norm_num),
    by simpa using h (1 / 4) (3 / 4) (-5) 1 (by simp),
    by simpa using h (1 / 4) (3 / 4) 5 (-1) (by simp)⟩

/-- Every quadruple satisfying `IsGoldenMachinQuadruple a b κ ℓ` has matching odd prime divisors
on the biquadratic norms `fibBiquadNorm κ.natAbs` and `fibBiquadNorm ℓ.natAbs`. -/
theorem IsGoldenMachinQuadruple.odd_prime_dvd_fibBiquadNorm_iff {a b : ℚ} {κ ℓ : ℤ}
    (h : IsGoldenMachinQuadruple a b κ ℓ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    p ∣ fibBiquadNorm κ.natAbs ↔ p ∣ fibBiquadNorm ℓ.natAbs := by
  have hpair : (κ.natAbs = 3 ∧ ℓ.natAbs = 1) ∨ (κ.natAbs = 5 ∧ ℓ.natAbs = 1) ∨
      (κ.natAbs = 5 ∧ ℓ.natAbs = 3) ∨ (κ.natAbs = 6 ∧ ℓ.natAbs = 2) := by
    refine h.cases_sixteen ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  have hlt : 1 ≤ ℓ.natAbs ∧ ℓ.natAbs < κ.natAbs := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  exact (forall_odd_prime_dvd_fibBiquadNorm_iff hlt.1 hlt.2).mpr hpair p hp hp2

/-! ### Complete positive and signed classifications and sharpness witnesses -/

private lemma arctan_goldenRatio_zpow_neg_nat (n : ℕ) :
    arctan (φ ^ (-(n : ℤ))) = π / 2 - arctan (φ ^ n) := by
  rw [← zpow_natCast]; linarith [arctan_goldenRatio_zpow_add_neg n]

private lemma unique_pair_of_basis {a₀ b₀ u₀ v₀ c₀ : ℚ} {k l : ℕ}
    (hl : 1 ≤ l) (ha₀ : a₀ ≠ 0)
    (h0 : (a₀ : ℝ) * arctan (φ ^ k) + (b₀ : ℝ) * arctan (φ ^ l) = π / 4)
    (h1 : (u₀ : ℝ) * arctan (φ ^ k) + (v₀ : ℝ) * arctan (φ ^ l) = (c₀ : ℝ) * (π / 4)) :
    u₀ = c₀ * a₀ ∧ v₀ = c₀ * b₀ := by
  let q : ℚ := v₀ - u₀ * b₀ / a₀
  let d : ℚ := c₀ - u₀ / a₀
  have ha₀R : (a₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha₀
  have helim : (q : ℝ) * arctan (φ ^ l) = (d : ℝ) * (π / 4) := by
    have hlin : (a₀ : ℝ) * ((v₀ : ℝ) * arctan (φ ^ l)) - (u₀ : ℝ) * ((b₀ : ℝ) * arctan (φ ^ l)) =
        (a₀ : ℝ) * ((c₀ : ℝ) * (π / 4)) - (u₀ : ℝ) * (π / 4) := by
      linear_combination (a₀ : ℝ) * h1 - (u₀ : ℝ) * h0
    dsimp [q, d]; push_cast; field_simp [ha₀R]; linear_combination 4 * hlin
  have hd0 : d = 0 := by
    by_contra hd_ne
    have hdR : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd_ne
    exact goldenRatio_zpow_ne_rat_mul_pi l (by omega) (q / d)
      (by push_cast; rw [zpow_natCast]; field_simp [hdR]; linarith)
  have hu_eq : u₀ = c₀ * a₀ := by
    have hd' : c₀ - u₀ / a₀ = 0 := hd0
    field_simp [ha₀] at hd'; linarith
  have hq0 : q = 0 := by
    rw [hd0, Rat.cast_zero, zero_mul] at helim
    have harc_pos : 0 < arctan (φ ^ l) := arctan_pos.mpr (pow_pos goldenRatio_pos l)
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp helim).resolve_right harc_pos.ne')
  have hv_eq : v₀ = c₀ * b₀ := by
    have hq' : v₀ - u₀ * b₀ / a₀ = 0 := hq0
    rw [hu_eq] at hq'; field_simp [ha₀] at hq'; linarith
  exact ⟨hu_eq, hv_eq⟩

private lemma resolve_signed_pair {a b a₀ b₀ : ℚ} {κ ℓ : ℤ} {k l : ℕ}
    (hl1 : 1 ≤ l) (hmem0 : IsGoldenMachinQuadruple a₀ b₀ k l)
    (hκ_abs : κ.natAbs = k) (hℓ_abs : ℓ.natAbs = l)
    (heq : (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4)
    (h2a : 2 * a₀ ≠ 1) (h2b : 2 * b₀ ≠ 1) (h2ab : 2 * a₀ + 2 * b₀ ≠ 1) :
    IsGoldenMachinQuadruple a b κ ℓ := by
  have ha₀ : a₀ ≠ 0 := hmem0.domain.1
  have h0 : (a₀ : ℝ) * arctan (φ ^ k) + (b₀ : ℝ) * arctan (φ ^ l) = π / 4 := by
    simpa [zpow_natCast] using hmem0.eq_pi_div_four
  have hda : 1 - 2 * a₀ ≠ 0 := sub_ne_zero.mpr h2a.symm
  have hdb : 1 - 2 * b₀ ≠ 0 := sub_ne_zero.mpr h2b.symm
  have hdab : 2 * a₀ + 2 * b₀ - 1 ≠ 0 := sub_ne_zero.mpr h2ab
  have hκ_cases : κ = (k : ℤ) ∨ κ = -(k : ℤ) := by omega
  have hℓ_cases : ℓ = (l : ℤ) ∨ ℓ = -(l : ℤ) := by omega
  rcases hκ_cases with rfl | rfl <;> rcases hℓ_cases with rfl | rfl
  · obtain ⟨hu, hv⟩ :=
      unique_pair_of_basis hl1 ha₀ h0 (c₀ := 1) (by simpa [zpow_natCast] using heq)
    rwa [show a = a₀ by linarith, show b = b₀ by linarith]
  · obtain ⟨hu, hv⟩ := unique_pair_of_basis hl1 ha₀ h0 (u₀ := a) (v₀ := -b) (c₀ := 1 - 2 * b)
      (by rw [arctan_goldenRatio_zpow_neg_nat, zpow_natCast] at heq; push_cast; linarith)
    rw [show a = a₀ / (1 - 2 * b₀) from
        (eq_div_iff hdb).mpr (by linear_combination (1 - 2 * b₀) * hu + 2 * a₀ * hv),
      show b = -b₀ / (1 - 2 * b₀) from (eq_div_iff hdb).mpr (by linear_combination -hv)]
    exact hmem0.neg_right
  · obtain ⟨hu, hv⟩ := unique_pair_of_basis hl1 ha₀ h0 (u₀ := -a) (v₀ := b) (c₀ := 1 - 2 * a)
      (by rw [arctan_goldenRatio_zpow_neg_nat, zpow_natCast] at heq; push_cast; linarith)
    rw [show a = -a₀ / (1 - 2 * a₀) from (eq_div_iff hda).mpr (by linear_combination -hu),
      show b = b₀ / (1 - 2 * a₀) from
        (eq_div_iff hda).mpr (by linear_combination (1 - 2 * a₀) * hv + 2 * b₀ * hu)]
    exact hmem0.neg_left
  · obtain ⟨hu, hv⟩ := unique_pair_of_basis hl1 ha₀ h0 (u₀ := -a) (v₀ := -b)
      (c₀ := 1 - 2 * a - 2 * b) (by
        rw [arctan_goldenRatio_zpow_neg_nat, arctan_goldenRatio_zpow_neg_nat] at heq
        push_cast; linarith)
    have hsum : (1 - 2 * a - 2 * b) * (2 * a₀ + 2 * b₀ - 1) = -1 := by
      linear_combination -(2 * hu) - 2 * hv
    rw [show a = a₀ / (2 * a₀ + 2 * b₀ - 1) from
        (eq_div_iff hdab).mpr (by linear_combination -(2 * a₀ + 2 * b₀ - 1) * hu - a₀ * hsum),
      show b = b₀ / (2 * a₀ + 2 * b₀ - 1) from
        (eq_div_iff hdab).mpr (by linear_combination -(2 * a₀ + 2 * b₀ - 1) * hv - b₀ * hsum)]
    exact hmem0.neg_both

/-- Complete classification of golden-section Machin formulas for positive integers `1 ≤ ℓ < κ`:
`(a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4` holds if and only if
`(a, b, κ, ℓ)` is `(1/3, 1/3, 3, 1)`, `(1/5, 2/5, 6, 2)`, `(1/7, 3/7, 5, 3)`, or
`(-1/2, 3/2, 5, 1)`. -/
theorem rat_mul_arctan_goldenRatio_pow_eq_pi_div_four_iff {a b : ℚ} {κ ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hlt : ℓ < κ) :
    (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4 ↔
      (a = 1 / 3 ∧ b = 1 / 3 ∧ κ = 3 ∧ ℓ = 1) ∨
        (a = 1 / 5 ∧ b = 2 / 5 ∧ κ = 6 ∧ ℓ = 2) ∨
          (a = 1 / 7 ∧ b = 3 / 7 ∧ κ = 5 ∧ ℓ = 3) ∨
            (a = -1 / 2 ∧ b = 3 / 2 ∧ κ = 5 ∧ ℓ = 1) := by
  constructor
  · intro heq
    have ha : a ≠ 0 := by
      rintro rfl; simp only [Rat.cast_zero, zero_mul, zero_add] at heq
      exact goldenRatio_zpow_ne_rat_mul_pi ℓ (by omega) b (by simpa [zpow_natCast] using heq)
    have hb : b ≠ 0 := by
      rintro rfl; simp only [Rat.cast_zero, zero_mul, add_zero] at heq
      exact goldenRatio_zpow_ne_rat_mul_pi κ (by omega) a (by simpa [zpow_natCast] using heq)
    have hcombo : (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) =
        ((1 : ℚ) : ℝ) * (π / 4) := by simpa using heq
    rcases eq_small_pair_of_rat_arctan_combo hℓ hlt ha hb hcombo with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hu, hv⟩ := unique_pair_of_basis (a₀ := 1 / 3) (b₀ := 1 / 3) (k := 3) (l := 1)
        (by omega) (by norm_num) (by push_cast; simpa using goldenMachin_pos_three_one) hcombo
      left; exact ⟨by linarith, by linarith, rfl, rfl⟩
    · obtain ⟨hu, hv⟩ := unique_pair_of_basis (a₀ := -1 / 2) (b₀ := 3 / 2) (k := 5) (l := 1)
        (by omega) (by norm_num) (by push_cast; simpa using goldenMachin_pos_five_one) hcombo
      right; right; right; exact ⟨by linarith, by linarith, rfl, rfl⟩
    · obtain ⟨hu, hv⟩ := unique_pair_of_basis (a₀ := 1 / 7) (b₀ := 3 / 7) (k := 5) (l := 3)
        (by omega) (by norm_num) (by push_cast; simpa using goldenMachin_pos_five_three) hcombo
      right; right; left; exact ⟨by linarith, by linarith, rfl, rfl⟩
    · obtain ⟨hu, hv⟩ := unique_pair_of_basis (a₀ := 1 / 5) (b₀ := 2 / 5) (k := 6) (l := 2)
        (by omega) (by norm_num) (by push_cast; simpa using goldenMachin_pos_six_two) hcombo
      right; left; exact ⟨by linarith, by linarith, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · push_cast; simpa using goldenMachin_pos_three_one
    · push_cast; simpa using goldenMachin_pos_six_two
    · push_cast; simpa using goldenMachin_pos_five_three
    · push_cast; simpa using goldenMachin_pos_five_one

/-- Same-sign positive-exponent solutions (the three identities found by Luca–Stănică): for
`1 ≤ ℓ < κ`, solutions with `0 < a * b` are precisely `(1/3, 1/3, 3, 1)`, `(1/5, 2/5, 6, 2)`,
and `(1/7, 3/7, 5, 3)`. -/
theorem rat_mul_arctan_goldenRatio_pow_same_sign_iff {a b : ℚ} {κ ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hlt : ℓ < κ) :
    (0 < a * b ∧ (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4) ↔
      (a = 1 / 3 ∧ b = 1 / 3 ∧ κ = 3 ∧ ℓ = 1) ∨
        (a = 1 / 5 ∧ b = 2 / 5 ∧ κ = 6 ∧ ℓ = 2) ∨
          (a = 1 / 7 ∧ b = 3 / 7 ∧ κ = 5 ∧ ℓ = 3) := by
  rw [rat_mul_arctan_goldenRatio_pow_eq_pi_div_four_iff hℓ hlt]
  constructor
  · rintro ⟨hpos, h | h | h | ⟨rfl, rfl, _, _⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · norm_num at hpos
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

/-- Opposite-sign positive-exponent solution (the case missed in Luca–Stănică): for `1 ≤ ℓ < κ`,
`(-1/2, 3/2, 5, 1)` is the unique solution with `a * b < 0`. -/
theorem rat_mul_arctan_goldenRatio_pow_opp_sign_iff {a b : ℚ} {κ ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hlt : ℓ < κ) :
    (a * b < 0 ∧ (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4) ↔
      a = -1 / 2 ∧ b = 3 / 2 ∧ κ = 5 ∧ ℓ = 1 := by
  rw [rat_mul_arctan_goldenRatio_pow_eq_pi_div_four_iff hℓ hlt]
  constructor
  · rintro ⟨hneg, ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | h⟩
    · norm_num at hneg
    · norm_num at hneg
    · norm_num at hneg
    · exact h
  · rintro ⟨rfl, rfl, rfl, rfl⟩; norm_num

/-- Complete classification of golden-section Machin formulas for nonzero integers `κ, ℓ`
with `|ℓ| ≤ |κ|` and `κ + ℓ ≠ 0`:
`(a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4` holds if and only if
`(a, b, κ, ℓ) ∈ goldenMachinSolutions`. -/
theorem rat_mul_arctan_goldenRatio_zpow_eq_pi_div_four_iff {a b : ℚ} {κ ℓ : ℤ}
    (hκ : κ ≠ 0) (hℓ : ℓ ≠ 0) (habs : |ℓ| ≤ |κ|) (hne : κ + ℓ ≠ 0) :
    (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4 ↔
      (a, b, κ, ℓ) ∈ goldenMachinSolutions := by
  constructor
  · intro heq
    have ha : a ≠ 0 := by
      rintro rfl; simp only [Rat.cast_zero, zero_mul, zero_add] at heq
      exact goldenRatio_zpow_ne_rat_mul_pi ℓ hℓ b heq
    have hb : b ≠ 0 := by
      rintro rfl; simp only [Rat.cast_zero, zero_mul, add_zero] at heq
      exact goldenRatio_zpow_ne_rat_mul_pi κ hκ a heq
    let k : ℕ := κ.natAbs
    let l : ℕ := ℓ.natAbs
    have hl1 : 1 ≤ l := Int.natAbs_pos.mpr hℓ
    have hle : l ≤ k := by
      have : (l : ℤ) ≤ (k : ℤ) := by simpa only [k, l, Int.natCast_natAbs] using habs
      omega
    have hlt : l < k := by
      rcases hle.lt_or_eq with hlt' | heq_abs
      · exact hlt'
      · exfalso
        have hκℓ : κ = ℓ := by have : (l : ℤ) = (k : ℤ) := congrArg Nat.cast heq_abs; omega
        subst hκℓ
        exact goldenRatio_zpow_ne_rat_mul_pi κ hκ (a + b) (by push_cast; linarith)
    have hpos_combo : ∃ u₀ v₀ c₀ : ℚ, u₀ ≠ 0 ∧ v₀ ≠ 0 ∧
        (u₀ : ℝ) * arctan (φ ^ k) + (v₀ : ℝ) * arctan (φ ^ l) = (c₀ : ℝ) * (π / 4) := by
      have hκ_cases : κ = (k : ℤ) ∨ κ = -(k : ℤ) := by omega
      have hℓ_cases : ℓ = (l : ℤ) ∨ ℓ = -(l : ℤ) := by omega
      rcases hκ_cases with hκ' | hκ' <;> rcases hℓ_cases with hℓ' | hℓ'
      · refine ⟨a, b, 1, ha, hb, ?_⟩
        rw [hκ', hℓ', zpow_natCast, zpow_natCast] at heq; simpa using heq
      · refine ⟨a, -b, 1 - 2 * b, ha, neg_ne_zero.mpr hb, ?_⟩
        rw [hκ', hℓ', zpow_natCast, arctan_goldenRatio_zpow_neg_nat] at heq; push_cast; linarith
      · refine ⟨-a, b, 1 - 2 * a, neg_ne_zero.mpr ha, hb, ?_⟩
        rw [hκ', hℓ', arctan_goldenRatio_zpow_neg_nat, zpow_natCast] at heq; push_cast; linarith
      · refine ⟨-a, -b, 1 - 2 * a - 2 * b, neg_ne_zero.mpr ha, neg_ne_zero.mpr hb, ?_⟩
        rw [hκ', hℓ', arctan_goldenRatio_zpow_neg_nat, arctan_goldenRatio_zpow_neg_nat] at heq
        push_cast; linarith
    obtain ⟨u₀, v₀, c₀, hu₀, hv₀, hcombo⟩ := hpos_combo
    rw [← isGoldenMachinQuadruple_def]
    rcases eq_small_pair_of_rat_arctan_combo hl1 hlt hu₀ hv₀ hcombo with
        ⟨hk3, hl1'⟩ | ⟨hk5, hl1'⟩ | ⟨hk5, hl3⟩ | ⟨hk6, hl2⟩
    · exact resolve_signed_pair (a₀ := 1 / 3) (b₀ := 1 / 3) (by decide) (by simp) hk3 hl1' heq
        (by norm_num) (by norm_num) (by norm_num)
    · exact resolve_signed_pair (a₀ := -1 / 2) (b₀ := 3 / 2) (by decide)
        (by rw [isGoldenMachinQuadruple_iff]; norm_num) hk5 hl1' heq
        (by norm_num) (by norm_num) (by norm_num)
    · exact resolve_signed_pair (a₀ := 1 / 7) (b₀ := 3 / 7) (by decide) (by simp) hk5 hl3 heq
        (by norm_num) (by norm_num) (by norm_num)
    · exact resolve_signed_pair (a₀ := 1 / 5) (b₀ := 2 / 5) (by decide) (by simp) hk6 hl2 heq
        (by norm_num) (by norm_num) (by norm_num)
  · exact eq_pi_div_four_of_mem_goldenMachinSolutions

/-- Bundled classification combining all Section 1 and Section 4 domain requirements
(`a ≠ 0`, `b ≠ 0`, `κ ≠ 0`, `ℓ ≠ 0`, `|ℓ| ≤ |κ|`, `κ + ℓ ≠ 0`) with the equation
`(a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4`. -/
theorem domain_and_rat_mul_arctan_goldenRatio_zpow_eq_pi_div_four_iff {a b : ℚ} {κ ℓ : ℤ} :
    ((a ≠ 0 ∧ b ≠ 0 ∧ κ ≠ 0 ∧ ℓ ≠ 0 ∧ |ℓ| ≤ |κ| ∧ κ + ℓ ≠ 0) ∧
        (a : ℝ) * arctan (φ ^ κ) + (b : ℝ) * arctan (φ ^ ℓ) = π / 4) ↔
      IsGoldenMachinQuadruple a b κ ℓ :=
  ⟨fun ⟨⟨_, _, hκ, hℓ, habs, hne⟩, heq⟩ ↦ (isGoldenMachinQuadruple_def a b κ ℓ).mpr
      ((rat_mul_arctan_goldenRatio_zpow_eq_pi_div_four_iff hκ hℓ habs hne).mp heq),
   fun h ↦ ⟨h.domain, h.eq_pi_div_four⟩⟩

/-- Sharpness witness for the exclusion `κ + ℓ ≠ 0`: `(1 / 2, 1 / 2, 4, -4)` solves the
equation yet lies outside `goldenMachinSolutions`. -/
theorem goldenMachin_diagonal_witness :
    ((1 / 2 : ℚ) : ℝ) * arctan (φ ^ (4 : ℤ)) +
        ((1 / 2 : ℚ) : ℝ) * arctan (φ ^ (-4 : ℤ)) = π / 4 ∧
      ((1 / 2 : ℚ), 1 / 2, 4, -4) ∉ goldenMachinSolutions :=
  ⟨by push_cast; exact half_arctan_goldenRatio_zpow_add_neg 4, by simp⟩

/-- Sharpness witness for the exclusion `ℓ ≠ 0`: `(0, 1, 5, 0)` solves the equation yet lies
outside `goldenMachinSolutions`. -/
theorem goldenMachin_zero_exponent_witness :
    ((0 : ℚ) : ℝ) * arctan (φ ^ (5 : ℤ)) +
        ((1 : ℚ) : ℝ) * arctan (φ ^ (0 : ℤ)) = π / 4 ∧
      ((0 : ℚ), 1, 5, 0) ∉ goldenMachinSolutions :=
  ⟨by norm_num, by simp⟩

/-- Sharpness witness for the ordering assumption `|ℓ| ≤ |κ|`: `(1 / 3, 1 / 3, 1, 3)` solves
the equation yet lies outside `goldenMachinSolutions`. -/
theorem goldenMachin_swapped_order_witness :
    ((1 / 3 : ℚ) : ℝ) * arctan (φ ^ (1 : ℤ)) +
        ((1 / 3 : ℚ) : ℝ) * arctan (φ ^ (3 : ℤ)) = π / 4 ∧
      ((1 / 3 : ℚ), 1 / 3, 1, 3) ∉ goldenMachinSolutions := by
  refine ⟨?_, by simp⟩
  push_cast; rw [zpow_one, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, add_comm]
  exact goldenMachin_pos_three_one

end Papers.arxiv_2302_00154
