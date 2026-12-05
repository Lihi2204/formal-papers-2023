module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Systems of
   Equations in Elamite Mathematics", arXiv:2310.06994 (v1), https://arxiv.org/abs/2310.06994.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.PythagoreanTriples
public import Papers.arxiv_2310_06994.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Systems of Equations in the Susa Mathematical Texts

Formalization of Sections 5 and 6 of Nasser Heydari and Kazuo Muroi, *Systems of Equations in
Elamite Mathematics* (`arXiv:2310.06994v1`), covering the Susa Mathematical Texts SMT No. 8,
SMT No. 11, SMT No. 17, and SMT No. 19 under standard Lean axioms.

## Main declarations

- `smt8_sexagesimal_constants`, `smt11_sexagesimal_constants`, `smt17_sexagesimal_constants`,
  `smt19_sexagesimal_constants`: Base-60 evaluations of the integer and fractional sexagesimal
  numerals appearing across SMT Nos. 8, 11, 17, and 19.
- `smt8FirstPred_iff_aux`, `smt8FirstAuxPred_quadratic`, `smt8FirstPred_iff_sol`,
  `smt8FirstPred_pos_iff`: Reduction, completing the square, full real solution set, and positive
  solution uniqueness for SMT No. 8, Problem 1.
- `smt8SecondPred_quadratic`, `smt8SecondPred_iff_sol`, `smt8SecondPred_pos_iff`: Completing the
  square, full real solution set, and positive solution uniqueness for SMT No. 8, Problem 2.
- `smt11FirstPred_iff_mul`, `smt11FirstPred_at_twenty`: Indeterminate area characterization and
  particular evaluation at `x = 20` for SMT No. 11, Problem 1.
- `smt11SecondPred_reduced_quadratic`, `smt11SecondPred_quadratic`, `smt11SecondPred_iff_sol`,
  `smt11SecondPred_nonneg_iff`, `not_smt11SecondPred_paper_typo`: Quadratic reduction, completing
  the square (`0;12,36,15 = 1089 / 5184 = (33 / 72) ^ 2`), solution characterization, and refutation
  of the typographical value `y = 0;20` in SMT No. 11, Problem 2.
- `smt17_algebraic_identity`, `smt17_diff_squares_identity`, `smt17Pred_sum_and_prod`,
  `smt17Pred_half_diff_sq`, `smt17Pred_iff_sol`, `smt17Pred_ordered_iff`: Algebraic identities,
  sum-and-product extraction, and full/ordered solution characterizations for SMT No. 17.
- `smt19_scribe_identity`, `smt19Pred_octic`, `smt19Pred_intermediate`,
  `smt19_prime_factorization`, `smt19Pred_pos_iff`, `smt19_diagonal_eq`,
  `smt19_pythagoreanTriple`: Octic elimination equation, scribe's auxiliary-square derivation,
  prime factorization of `3,50,35,23,27,24,26,40`, positive solution `(40, 30)`, diagonal `50`,
  and the Pythagorean triple `(30, 40, 50)` for SMT No. 19.

## Source correspondence

- `SystemsofEquations.tex:421-483`: `smt8_sexagesimal_constants`, `smt8FirstPred_iff_aux`,
  `smt8FirstAuxPred_quadratic`, `smt8FirstPred_iff_sol`, `smt8FirstPred_pos_iff`.
- `SystemsofEquations.tex:539-579`:
  `smt8SecondPred_quadratic`, `smt8SecondPred_iff_sol`, `smt8SecondPred_pos_iff`.
- `SystemsofEquations.tex:635-653`: `smt11_sexagesimal_constants`,
  `smt11FirstPred_iff_mul`, `smt11FirstPred_at_twenty`.
- `SystemsofEquations.tex:731-833`: `smt11SecondPred_reduced_quadratic`,
  `smt11SecondPred_quadratic`,
  `smt11SecondPred_iff_sol`, `smt11SecondPred_nonneg_iff`, `not_smt11SecondPred_paper_typo`.
- `SystemsofEquations.tex:925-1020` (`\label{equ-SMT17-a}` through `\label{equ-SMT17-g}`):
  `smt17_sexagesimal_constants`,
  `smt17_algebraic_identity`, `smt17_diff_squares_identity`, `smt17Pred_sum_and_prod`,
  `smt17Pred_half_diff_sq`, `smt17Pred_iff_sol`, `smt17Pred_ordered_iff`.
- `SystemsofEquations.tex:1085-1208` (`\label{equ-SMT19-d}` through `\label{equ-SMT19-l}`):
  `smt19_sexagesimal_constants`, `smt19_scribe_identity`, `smt19Pred_octic`,
  `smt19Pred_intermediate`, `smt19_prime_factorization`, `smt19Pred_pos_iff`,
  `smt19_diagonal_eq`, `smt19_pythagoreanTriple`.
-/

public section

namespace Papers.arxiv_2310_06994

/-! ### Sexagesimal numeral verifications -/

/-- Sexagesimal constants appearing in SMT No. 8 (Problems 1 and 2). -/
theorem smt8_sexagesimal_constants :
    sexagesimalNat [10, 0] = 600 ∧
      sexagesimalNat [4, 40, 0] = 16800 ∧
      sexagesimalNat [1, 40] = 100 ∧
      sexagesimalNat [4, 41, 40] = 16900 ∧
      sexagesimalNat [2, 10] = 130 ∧
      sexagesimalNat [2, 20] = 140 ∧
      sexagesimalNat [3, 20, 0] = 12000 ∧
      sexagesimalNat [3, 21, 40] = 12100 ∧
      sexagesimalNat [1, 50] = 110 ∧
      sexagesimalFrac [0] [3] = 1 / 20 := by
  simp
  norm_num

/-- Sexagesimal constants appearing in SMT No. 11 (Problems 1 and 2). -/
theorem smt11_sexagesimal_constants :
    sexagesimalNat [2, 0] = 120 ∧
      sexagesimalFrac [0] [20] = 1 / 3 ∧
      sexagesimalFrac [0] [30] = 1 / 2 ∧
      sexagesimalFrac [0] [46, 40] = 7 / 9 ∧
      sexagesimalFrac [0] [35] = 7 / 12 ∧
      sexagesimalFrac [0] [17, 30] = 7 / 24 ∧
      sexagesimalFrac [0] [29, 10] = 35 / 72 ∧
      sexagesimalFrac [0] [6, 40] = 1 / 9 ∧
      sexagesimalFrac [0] [3, 14, 26, 40] = 35 / 648 ∧
      sexagesimalFrac [1] [1, 40] = 37 / 36 ∧
      sexagesimalFrac [0] [30, 50] = 37 / 72 ∧
      sexagesimalFrac [0] [15, 50, 41, 40] = 1369 / 5184 ∧
      sexagesimalFrac [0] [12, 36, 15] = 1089 / 5184 ∧
      sexagesimalFrac [0] [27, 30] = 11 / 24 ∧
      sexagesimalFrac [0] [3, 20] = 1 / 18 ∧
      sexagesimalFrac [0] [25] = 5 / 12 := by
  simp
  norm_num

/-- Sexagesimal constants appearing in SMT No. 17. -/
theorem smt17_sexagesimal_constants :
    sexagesimalFrac [0] [20] = 1 / 3 ∧
      sexagesimalFrac [0] [15] = 1 / 4 ∧
      sexagesimalFrac [0] [40] = 2 / 3 ∧
      sexagesimalFrac [1] [20] = 4 / 3 ∧
      sexagesimalFrac [0] [13, 20] = 2 / 9 ∧
      sexagesimalFrac [0] [6, 40] = 1 / 9 ∧
      sexagesimalFrac [0] [1, 40] = 1 / 36 ∧
      sexagesimalFrac [0] [10] = 1 / 6 := by
  simp
  norm_num

/-- Sexagesimal constants appearing in SMT No. 19. -/
theorem smt19_sexagesimal_constants :
    sexagesimalNat [20, 0] = 1200 ∧
      sexagesimalNat [14, 48, 53, 20] = 3200000 ∧
      sexagesimalNat [6, 40, 0, 0] = 1440000 ∧
      sexagesimalNat [3, 20, 0, 0] = 720000 ∧
      sexagesimalNat [11, 6, 40, 0, 0, 0, 0] = 518400000000 ∧
      sexagesimalNat [3, 39, 28, 43, 27, 24, 26, 40] = 10240000000000 ∧
      sexagesimalNat [3, 50, 35, 23, 27, 24, 26, 40] = 10758400000000 ∧
      sexagesimalNat [15, 11, 6, 40] = 3280000 ∧
      sexagesimalNat [11, 51, 6, 40] = 2560000 ∧
      sexagesimalNat [26, 40] = 1600 ∧
      sexagesimalFrac [0] [0, 2, 15] = 1 / 1600 ∧
      sexagesimalNat [15, 0] = 900 ∧
      sexagesimalNat [41, 40] = 2500 := by
  simp
  norm_num

/-! ### Section 5.1: SMT No. 8 -/

/-- Under the change of variables `y = 4 * z`, the first system of SMT No. 8 is equivalent to the
auxiliary system `4 * x * z = 600` and `7 * z = x + 5`. -/
theorem smt8FirstPred_iff_aux (x z : ℝ) :
    Smt8FirstPred x (4 * z) ↔ Smt8FirstAuxPred x z := by
  simp only [smt8FirstPred_iff, smt8FirstAuxPred_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Eliminating `x` and completing the square in the auxiliary system of SMT No. 8, Problem 1
yields `(28 * z - 10) ^ 2 = 16900`. -/
theorem smt8FirstAuxPred_quadratic {x z : ℝ} (h : Smt8FirstAuxPred x z) :
    (28 * z - 10) ^ 2 = 16900 := by
  simp only [smt8FirstAuxPred_iff] at h
  rcases h with ⟨h1, h2⟩
  linear_combination 28 * h1 + 112 * z * h2

private lemma sq_eq_16900_iff (t : ℝ) : t ^ 2 = 16900 ↔ t = 130 ∨ t = -130 := by
  constructor
  · intro h
    have hfac : (t - 130) * (t + 130) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Complete real solution set of SMT No. 8, Problem 1. -/
theorem smt8FirstPred_iff_sol (x y : ℝ) :
    Smt8FirstPred x y ↔ (x = 30 ∧ y = 20) ∨ (x = -35 ∧ y = -120 / 7) := by
  constructor
  · intro h
    have hy : y = 4 * (y / 4) := by ring
    have haux : Smt8FirstAuxPred x (y / 4) := (smt8FirstPred_iff_aux x (y / 4)).mp (hy ▸ h)
    have hq := smt8FirstAuxPred_quadratic haux
    simp only [smt8FirstAuxPred_iff] at haux
    rcases (sq_eq_16900_iff (28 * (y / 4) - 10)).mp hq with hpos | hneg
    · left
      have hy20 : y = 20 := by linarith
      exact ⟨by linarith [haux.2], hy20⟩
    · right
      have hyneg : y = -120 / 7 := by linarith
      exact ⟨by linarith [haux.2], hyneg⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp <;> norm_num

/-- Unique positive solution `(30, 20)` of SMT No. 8, Problem 1. -/
theorem smt8FirstPred_pos_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Smt8FirstPred x y ↔ x = 30 ∧ y = 20 := by
  rw [smt8FirstPred_iff_sol]
  have hxy : 0 < x + y := add_pos hx hy
  constructor
  · rintro (h | ⟨hx', hy'⟩)
    · exact h
    · linarith
  · intro h
    exact Or.inl h

/-- Substituting `y = 4 * z` and completing the square in SMT No. 8, Problem 2 yields
`(20 * z + 10) ^ 2 = 12100`. -/
theorem smt8SecondPred_quadratic {x z : ℝ} (h : Smt8SecondPred x (4 * z)) :
    (20 * z + 10) ^ 2 = 12100 := by
  simp only [smt8SecondPred_iff] at h
  rcases h with ⟨h1, h2⟩
  linear_combination 20 * h1 + 80 * z * h2

private lemma sq_eq_12100_iff (t : ℝ) : t ^ 2 = 12100 ↔ t = 110 ∨ t = -110 := by
  constructor
  · intro h
    have hfac : (t - 110) * (t + 110) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Complete real solution set of SMT No. 8, Problem 2. -/
theorem smt8SecondPred_iff_sol (x y : ℝ) :
    Smt8SecondPred x y ↔ (x = 30 ∧ y = 20) ∨ (x = -25 ∧ y = -24) := by
  constructor
  · intro h
    have hy : y = 4 * (y / 4) := by ring
    have hq := smt8SecondPred_quadratic (hy ▸ h)
    simp only [smt8SecondPred_iff] at h
    rcases (sq_eq_12100_iff (20 * (y / 4) + 10)).mp hq with hpos | hneg
    · left
      have hy20 : y = 20 := by linarith
      exact ⟨by linarith [h.2], hy20⟩
    · right
      have hyneg : y = -24 := by linarith
      exact ⟨by linarith [h.2], hyneg⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp <;> norm_num

/-- Unique positive solution `(30, 20)` of SMT No. 8, Problem 2. -/
theorem smt8SecondPred_pos_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Smt8SecondPred x y ↔ x = 30 ∧ y = 20 := by
  rw [smt8SecondPred_iff_sol]
  have hxy : 0 < x + y := add_pos hx hy
  constructor
  · rintro (h | ⟨hx', hy'⟩)
    · exact h
    · linarith
  · intro h
    exact Or.inl h

/-! ### Section 5.2: SMT No. 11 -/

/-- SMT No. 11, Problem 1 simplifies directly to the indeterminate area relation `x * y = 120`. -/
theorem smt11FirstPred_iff_mul (x y : ℝ) :
    Smt11FirstPred x y ↔ x * y = 120 := by
  simp only [smt11FirstPred_iff]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- Setting the convenient length `x = 20` in SMT No. 11, Problem 1 yields `y = 6` and
`20 + y = 26`. -/
theorem smt11FirstPred_at_twenty (y : ℝ) :
    Smt11FirstPred 20 y ↔ y = 6 ∧ 20 + y = 26 := by
  rw [smt11FirstPred_iff_mul]
  constructor
  · intro h
    have hy : y = 6 := by linarith
    exact ⟨hy, by linarith⟩
  · rintro ⟨rfl, _⟩
    norm_num

/-- Eliminating `y = 7 / 12 - (1 / 3) * x` in SMT No. 11, Problem 2 yields the unscaled and
scaled quadratic equations in `x` and `(1 / 9) * x`. -/
theorem smt11SecondPred_reduced_quadratic {x y : ℝ} (h : Smt11SecondPred x y) :
    (1 / 9 : ℝ) * x ^ 2 - (37 / 36 : ℝ) * x + 35 / 72 = 0 ∧
      ((1 / 9 : ℝ) * x) ^ 2 - (37 / 36 : ℝ) * ((1 / 9 : ℝ) * x) + 35 / 648 = 0 := by
  simp only [smt11SecondPred_iff] at h
  rcases h with ⟨h1, h2⟩
  have hred : (1 / 9 : ℝ) * x ^ 2 - (37 / 36 : ℝ) * x + 35 / 72 = 0 := by
    linear_combination -h1 + ((1 / 3 : ℝ) * x + 1 / 2) * h2
  refine ⟨hred, ?_⟩
  linear_combination (1 / 9 : ℝ) * hred

/-- Completing the square on the scaled quadratic equation of SMT No. 11, Problem 2 yields
`((1 / 9) * x - 37 / 72) ^ 2 = 1089 / 5184` (`0;12,36,15 = (0;27,30) ^ 2`). -/
theorem smt11SecondPred_quadratic {x y : ℝ} (h : Smt11SecondPred x y) :
    ((1 / 9 : ℝ) * x - 37 / 72) ^ 2 = 1089 / 5184 := by
  have hscaled := (smt11SecondPred_reduced_quadratic h).2
  linear_combination hscaled

private lemma sq_eq_1089_div_5184_iff (t : ℝ) :
    t ^ 2 = 1089 / 5184 ↔ t = 33 / 72 ∨ t = -33 / 72 := by
  constructor
  · intro h
    have hfac : (t - 33 / 72) * (t + 33 / 72) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Complete real solution set of SMT No. 11, Problem 2. -/
theorem smt11SecondPred_iff_sol (x y : ℝ) :
    Smt11SecondPred x y ↔ (x = 1 / 2 ∧ y = 5 / 12) ∨ (x = 35 / 4 ∧ y = -7 / 3) := by
  constructor
  · intro h
    have hq := smt11SecondPred_quadratic h
    simp only [smt11SecondPred_iff] at h
    rcases (sq_eq_1089_div_5184_iff ((1 / 9 : ℝ) * x - 37 / 72)).mp hq with hpos | hneg
    · right
      have hx : x = 35 / 4 := by linarith
      exact ⟨hx, by linarith [h.2]⟩
    · left
      have hx : x = 1 / 2 := by linarith
      exact ⟨hx, by linarith [h.2]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp <;> norm_num

/-- Unique nonnegative solution `(1 / 2, 5 / 12)` (`x = 0;30`, `y = 0;25`) of SMT No. 11,
Problem 2. -/
theorem smt11SecondPred_nonneg_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Smt11SecondPred x y ↔ x = 1 / 2 ∧ y = 5 / 12 := by
  rw [smt11SecondPred_iff_sol]
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  constructor
  · rintro (h | ⟨hx', hy'⟩)
    · exact h
    · have : x * y = -245 / 12 := by rw [hx', hy']; norm_num
      linarith
  · intro h
    exact Or.inl h

/-- Refutation of the typographical value `x = 0;30` (`1 / 2`), `y = 0;20` (`1 / 3`) stated in
SMT No. 11, Problem 2. -/
theorem not_smt11SecondPred_paper_typo :
    ¬ Smt11SecondPred (1 / 2) (1 / 3) := by
  simp
  norm_num

/-! ### Section 5.3: SMT No. 17 -/

/-- Algebraic identity `(x + y)^2 - (xy + (x - y)^2) = 3xy` used in SMT No. 17. -/
theorem smt17_algebraic_identity (x y : ℝ) :
    (x + y) ^ 2 - (x * y + (x - y) ^ 2) = 3 * (x * y) := by
  ring

/-- Difference-of-squares identity `(A + B)^2 - (A - B)^2 = 4AB` noted for SMT No. 17. -/
theorem smt17_diff_squares_identity (A B : ℝ) :
    (A + B) ^ 2 - (A - B) ^ 2 = 4 * A * B := by
  ring

/-- Extracting `x + y = 1` and `3xy = 2 / 3` (`0;40`) from the SMT No. 17 system. -/
theorem smt17Pred_sum_and_prod {x y : ℝ} (h : Smt17Pred x y) :
    x + y = 1 ∧ 3 * (x * y) = 2 / 3 := by
  simp only [smt17Pred_iff] at h
  rcases h with ⟨h1, h2⟩
  have hsum : x + y = 1 := by linarith
  have hprod : 3 * (x * y) = 2 / 3 := by
    calc
      3 * (x * y) = (x + y) ^ 2 - (x * y + (x - y) ^ 2) := (smt17_algebraic_identity x y).symm
      _ = 1 ^ 2 - 1 / 3 := by rw [hsum, h1]
      _ = 2 / 3 := by norm_num
  exact ⟨hsum, hprod⟩

/-- Standard Babylonian half-difference square `((x - y) / 2)^2 = 1 / 36` (`0;1,40`) for
SMT No. 17. -/
theorem smt17Pred_half_diff_sq {x y : ℝ} (h : Smt17Pred x y) :
    ((x - y) / 2) ^ 2 = 1 / 36 := by
  rcases smt17Pred_sum_and_prod h with ⟨hsum, hprod⟩
  have hsq : (x + y) ^ 2 = 1 := by rw [hsum]; norm_num
  linear_combination (1 / 4 : ℝ) * hsq - (1 / 3 : ℝ) * hprod

private lemma sq_eq_one_div_36_iff (t : ℝ) : t ^ 2 = 1 / 36 ↔ t = 1 / 6 ∨ t = -1 / 6 := by
  constructor
  · intro h
    have hfac : (t - 1 / 6) * (t + 1 / 6) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Complete real solution set of SMT No. 17. -/
theorem smt17Pred_iff_sol (x y : ℝ) :
    Smt17Pred x y ↔ (x = 2 / 3 ∧ y = 1 / 3) ∨ (x = 1 / 3 ∧ y = 2 / 3) := by
  constructor
  · intro h
    rcases smt17Pred_sum_and_prod h with ⟨hsum, _⟩
    have hhd := smt17Pred_half_diff_sq h
    rcases (sq_eq_one_div_36_iff ((x - y) / 2)).mp hhd with hpos | hneg
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp <;> norm_num

/-- Unique solution `(2 / 3, 1 / 3)` (`x = 0;40`, `y = 0;20`) of SMT No. 17 with `y ≤ x`. -/
theorem smt17Pred_ordered_iff {x y : ℝ} (hyx : y ≤ x) :
    Smt17Pred x y ↔ x = 2 / 3 ∧ y = 1 / 3 := by
  rw [smt17Pred_iff_sol]
  constructor
  · rintro (h | ⟨rfl, rfl⟩)
    · exact h
    · linarith
  · intro h
    exact Or.inl h

/-! ### Sections 5.4 and 6: SMT No. 19 -/

/-- Scribe's polynomial identity `(x^4 + x^2 y^2 / 2)^2 = x^6 (x^2 + y^2) + x^4 y^4 / 4` used in
SMT No. 19 without eliminating variables. -/
theorem smt19_scribe_identity (x y : ℝ) :
    (x ^ 4 + x ^ 2 * y ^ 2 / 2) ^ 2 = x ^ 6 * (x ^ 2 + y ^ 2) + x ^ 4 * y ^ 4 / 4 := by
  ring

/-- Octic equation `x^8 + 1440000 x^4 = 10240000000000` obtained by eliminating `y = 1200 / x` in
SMT No. 19. -/
theorem smt19Pred_octic {x y : ℝ} (hx : 0 < x) (h : Smt19Pred x y) :
    x ^ 8 + 1440000 * x ^ 4 = 10240000000000 := by
  simp only [smt19Pred_iff] at h
  rcases h with ⟨h1, h2⟩
  have hsq_rad : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsq2 : x ^ 6 * (x ^ 2 + y ^ 2) = 10240000000000 := by
    calc
      x ^ 6 * (x ^ 2 + y ^ 2) = (x ^ 3 * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
        calc
          x ^ 6 * (x ^ 2 + y ^ 2) = x ^ 6 * Real.sqrt (x ^ 2 + y ^ 2) ^ 2 := by rw [hsq_rad]
          _ = (x ^ 3 * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by ring
      _ = 3200000 ^ 2 := by rw [h2]
      _ = 10240000000000 := by norm_num
  have hxy2 : x ^ 2 * y ^ 2 = 1440000 := by
    calc
      x ^ 2 * y ^ 2 = (x * y) ^ 2 := by ring
      _ = 1200 ^ 2 := by rw [h1]
      _ = 1440000 := by norm_num
  calc
    x ^ 8 + 1440000 * x ^ 4 = x ^ 8 + (x ^ 2 * y ^ 2) * x ^ 4 := by rw [hxy2]
    _ = x ^ 6 * (x ^ 2 + y ^ 2) := by ring
    _ = 10240000000000 := hsq2

/-- Sequence of intermediate equations derived by the Susa scribe in SMT No. 19. -/
theorem smt19Pred_intermediate {x y : ℝ} (h : Smt19Pred x y) :
    x ^ 2 * y ^ 2 = 1440000 ∧
      x ^ 6 * (x ^ 2 + y ^ 2) = 10240000000000 ∧
      x ^ 4 + x ^ 2 * y ^ 2 / 2 = 3280000 ∧
      x ^ 4 = 2560000 ∧
      x ^ 2 = 1600 ∧
      y ^ 2 = 900 := by
  simp only [smt19Pred_iff] at h
  rcases h with ⟨h1, h2⟩
  have hxy2 : x ^ 2 * y ^ 2 = 1440000 := by
    calc
      x ^ 2 * y ^ 2 = (x * y) ^ 2 := by ring
      _ = 1200 ^ 2 := by rw [h1]
      _ = 1440000 := by norm_num
  have hsq_rad : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hdiag2 : x ^ 6 * (x ^ 2 + y ^ 2) = 10240000000000 := by
    calc
      x ^ 6 * (x ^ 2 + y ^ 2) = x ^ 6 * Real.sqrt (x ^ 2 + y ^ 2) ^ 2 := by rw [hsq_rad]
      _ = (x ^ 3 * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by ring
      _ = 3200000 ^ 2 := by rw [h2]
      _ = 10240000000000 := by norm_num
  have haux_sq : (x ^ 4 + x ^ 2 * y ^ 2 / 2) ^ 2 = 3280000 ^ 2 := by
    calc
      (x ^ 4 + x ^ 2 * y ^ 2 / 2) ^ 2 = x ^ 6 * (x ^ 2 + y ^ 2) + x ^ 4 * y ^ 4 / 4 :=
        smt19_scribe_identity x y
      _ = x ^ 6 * (x ^ 2 + y ^ 2) + (x ^ 2 * y ^ 2) ^ 2 / 4 := by ring
      _ = 10240000000000 + 1440000 ^ 2 / 4 := by rw [hdiag2, hxy2]
      _ = 3280000 ^ 2 := by norm_num
  have haux_nonneg : 0 ≤ x ^ 4 + x ^ 2 * y ^ 2 / 2 := by positivity
  have haux : x ^ 4 + x ^ 2 * y ^ 2 / 2 = 3280000 := by nlinarith
  have hx4 : x ^ 4 = 2560000 := by linarith
  have hx2_nonneg : 0 ≤ x ^ 2 := by positivity
  have hx2 : x ^ 2 = 1600 := by nlinarith
  have hy2 : y ^ 2 = 900 := by
    have : 1600 * y ^ 2 = 1440000 := by rw [← hx2]; exact hxy2
    linarith
  exact ⟨hxy2, hdiag2, haux, hx4, hx2, hy2⟩

/-- Prime factorization `3,50,35,23,27,24,26,40 = 10758400000000 = 2^14 * 5^8 * 41^2 = 3280000^2`
highlighted in SMT No. 19. -/
theorem smt19_prime_factorization :
    (10758400000000 : ℕ) = 2 ^ 14 * 5 ^ 8 * 41 ^ 2 ∧
      2 ^ 14 * 5 ^ 8 * 41 ^ 2 = 3280000 ^ 2 := by
  norm_num

/-- Unique positive solution `(40, 30)` of SMT No. 19. -/
theorem smt19Pred_pos_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Smt19Pred x y ↔ x = 40 ∧ y = 30 := by
  constructor
  · intro h
    rcases smt19Pred_intermediate h with ⟨_, _, _, _, hx2, hy2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, rfl⟩
    simp only [smt19Pred_iff]
    refine ⟨by norm_num, ?_⟩
    have hsqrt : Real.sqrt (40 ^ 2 + 30 ^ 2) = 50 := by
      rw [show (40 : ℝ) ^ 2 + 30 ^ 2 = 50 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsqrt]
    norm_num

/-- Diagonal `d = sqrt(40^2 + 30^2) = 50` of the rectangle in SMT No. 19. -/
theorem smt19_diagonal_eq : Real.sqrt (40 ^ 2 + 30 ^ 2) = 50 := by
  rw [show (40 : ℝ) ^ 2 + 30 ^ 2 = 50 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Pythagorean triple `(30, 40, 50) = (10 * 3, 10 * 4, 10 * 5)` arising from SMT No. 19. -/
theorem smt19_pythagoreanTriple : PythagoreanTriple 30 40 50 := by
  have h345 : PythagoreanTriple 3 4 5 := by
    change 3 * 3 + 4 * 4 = (5 : ℤ) * 5
    norm_num
  simpa using h345.mul 10

end Papers.arxiv_2310_06994
