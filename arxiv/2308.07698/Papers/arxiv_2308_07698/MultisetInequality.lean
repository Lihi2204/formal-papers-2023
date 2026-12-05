module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, "Polynomization of the Bessenrodt-Ono type inequalities for A-partition
   functions", arXiv:2308.07698, https://arxiv.org/abs/2308.07698. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07698.Polynomization

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bessenrodt--Ono Polynomization for Multisets (`1 ∈ A`, `μ(j) ≤ j`)

Formalizes Section 4 of Gajdzica--Heim--Neuhauser (`arXiv:2308.07698`), proving the $5$-colored
Bessenrodt--Ono inequality (`thm4_1`) and the full polynomial Bessenrodt--Ono inequality for
$x \ge 5$ (`th_multiset`) for multisets $A$ where $1$ occurs once and each $j$ occurs at most
$j$ times ($\alpha(1) = 1$, $\alpha(j) \le j$ for $j \ge 1$). Includes the Table 2 exact
polynomial evaluations for $A = \{1, 2, 2, 3, 5, 5, 5\}$ (`table2_poly_eq`), the counterexample
showing why $(a, b) = (1, 1)$ requires $\ge$ rather than $>$ at $x = 5$
(`thm4_1_literal_counterexample`), and the plane partition specialization $A_{IV}$ (`cor_A_IV`).

## Main declarations

- `Papers.arxiv_2308_07698.table2Weight`, `Papers.arxiv_2308_07698.table2_poly_eq`:
  exact polynomial expressions from Table 2 for $A = \{1, 2, 2, 3, 5, 5, 5\}$ and $1 \le n \le 7$.
- `Papers.arxiv_2308_07698.thm4_1`,
  `Papers.arxiv_2308_07698.thm4_1_literal_counterexample`:
  $5$-colored Bessenrodt--Ono inequality for multisets with $\alpha(1) = 1$ and $\alpha(j) \le j$,
  and counterexample for $(a, b) = (1, 1)$ at $x = 5$.
- `Papers.arxiv_2308_07698.th_multiset`:
  main theorem for multisets: $f_{A, a}(x) f_{A, b}(x) > f_{A, a+b}(x)$ for $x \ge 5$ and
  $(a, b) \ne (1, 1)$, plus the $(1, 1)$ boundary cases.
- `Papers.arxiv_2308_07698.cor_A_IV`:
  specialization to plane partitions $A_{IV}$ ($\alpha(j) = j$).

## Source correspondence

Source file: `Polynomization_A_partiiton.tex` (arXiv:2308.07698):
- Section 4, Table 2: `table2Weight`, `table2_poly_eq`.
- Section 4, Theorem 4.1: `thm4_1`, `thm4_1_literal_counterexample`.
- Section 1 / 4, Theorem 1.4: `th_multiset`.
- Section 1 / 4, plane partition specialization $A_{IV}$: `cor_A_IV`.

## Formalization Notes

See `README.md#formalization-notes` for one minor index discrepancy in the displayed statement
of `thm4.1` (`a + b > 1` / `a + b = 1` instead of `a + b > 2` / `a + b = 2`; witnessed by
`thm4_1_literal_counterexample` on $A_{IV}$ at $a = b = 1$ and repaired in `thm4_1`).
-/

@[expose] public section

namespace Papers.arxiv_2308_07698

open scoped Finset

/-! ### Table 2: exact polynomials for $A = \{1, 2, 2, 3, 5, 5, 5\}$ -/

/-- Multiplicity sequence for $A = \{1, 2, 2, 3, 5, 5, 5\}$. -/
def table2Weight : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 5 => 3
  | _ => 0

private lemma sigma_table2_values :
    Combinatorics.weightedDivisorSum table2Weight 1 = 1 ∧
      Combinatorics.weightedDivisorSum table2Weight 2 = 5 ∧
      Combinatorics.weightedDivisorSum table2Weight 3 = 4 ∧
      Combinatorics.weightedDivisorSum table2Weight 4 = 5 ∧
      Combinatorics.weightedDivisorSum table2Weight 5 = 16 ∧
      Combinatorics.weightedDivisorSum table2Weight 6 = 8 ∧
      Combinatorics.weightedDivisorSum table2Weight 7 = 1 := by
  have h1 : Combinatorics.weightedDivisorSum table2Weight 1 = 1 := by
    simp [Combinatorics.weightedDivisorSum_def, table2Weight]
  have h2 : Combinatorics.weightedDivisorSum table2Weight 2 = 5 := by
    rw [Combinatorics.weightedDivisorSum_def, show (2 : ℕ).divisors = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp [table2Weight]
  have h3 : Combinatorics.weightedDivisorSum table2Weight 3 = 4 := by
    rw [Combinatorics.weightedDivisorSum_def, show (3 : ℕ).divisors = {1, 3} by decide,
      Finset.sum_pair (by decide)]
    simp [table2Weight]
  have h4 : Combinatorics.weightedDivisorSum table2Weight 4 = 5 := by
    rw [Combinatorics.weightedDivisorSum_def, show (4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [table2Weight]
  have h5 : Combinatorics.weightedDivisorSum table2Weight 5 = 16 := by
    rw [Combinatorics.weightedDivisorSum_def, show (5 : ℕ).divisors = {1, 5} by decide,
      Finset.sum_pair (by decide)]
    simp [table2Weight]
  have h6 : Combinatorics.weightedDivisorSum table2Weight 6 = 8 := by
    rw [Combinatorics.weightedDivisorSum_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [table2Weight]
  have h7 : Combinatorics.weightedDivisorSum table2Weight 7 = 1 := by
    rw [Combinatorics.weightedDivisorSum_def, show (7 : ℕ).divisors = {1, 7} by decide,
      Finset.sum_pair (by decide)]
    simp [table2Weight]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma table2_p1 : weightedPartitionPoly table2Weight 1 = Polynomial.X := by
  simp [weightedPartitionPoly_one, table2Weight]

private lemma table2_p2 :
    weightedPartitionPoly table2Weight 2 =
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 5) := by
  rw [weightedPartitionPoly_two]
  simp only [table2Weight, Polynomial.smul_eq_C_mul]
  simp [Polynomial.C_ofNat]; ring

private lemma table2_p3 :
    weightedPartitionPoly table2Weight 3 =
      Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X ^ 2 + 15 * Polynomial.X + 8) := by
  rw [weightedPartitionPoly_three]
  simp only [table2Weight, Polynomial.smul_eq_C_mul]
  simp [Polynomial.C_ofNat]; ring

private lemma table2_p4 :
    weightedPartitionPoly table2Weight 4 =
      Polynomial.C (1 / 24 : ℚ) * Polynomial.X *
        (Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 + 107 * Polynomial.X + 30) := by
  obtain ⟨h1, h2, h3, h4, _, _, _⟩ := sigma_table2_values
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (4 - 1 : ℕ) = 3 by decide, show (4 - 2 : ℕ) = 2 by decide,
    show (4 - 3 : ℕ) = 1 by decide, show (4 - 4 : ℕ) = 0 by decide,
    h1, h2, h3, h4, table2_p3, table2_p2, table2_p1, weightedPartitionPoly_zero]
  simp only [Polynomial.smul_eq_C_mul]
  have h14 : Polynomial.C ((3 + 1 : ℚ)⁻¹) = Polynomial.C (1 / 24 : ℚ) * 6 := by
    rw [show (6 : Polynomial ℚ) = Polynomial.C 6 from rfl, ← Polynomial.C_mul]; norm_num
  have h16 : Polynomial.C (1 / 6 : ℚ) * 6 = 1 := by
    rw [show (6 : Polynomial ℚ) = Polynomial.C 6 from rfl, ← Polynomial.C_mul]; norm_num
  have h12 : Polynomial.C (1 / 2 : ℚ) * 6 = 3 := by
    rw [show (6 : Polynomial ℚ) = Polynomial.C 6 from rfl, ← Polynomial.C_mul,
      ← Polynomial.C_ofNat (R := ℚ) 3]; norm_num
  push_cast; rw [h14]
  calc
    Polynomial.C (1 / 24 : ℚ) * 6 * Polynomial.X *
        (1 * (Polynomial.C (1 / 6 : ℚ) * Polynomial.X *
            (Polynomial.X ^ 2 + 15 * Polynomial.X + 8)) +
          (5 * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 5)) +
            (4 * Polynomial.X + 5 * 1)))
        = Polynomial.C (1 / 24 : ℚ) * Polynomial.X *
            ((Polynomial.C (1 / 6 : ℚ) * 6) * Polynomial.X *
                (Polynomial.X ^ 2 + 15 * Polynomial.X + 8) +
              5 * (Polynomial.C (1 / 2 : ℚ) * 6) * Polynomial.X * (Polynomial.X + 5) +
              6 * (4 * Polynomial.X + 5)) := by ring
    _ = Polynomial.C (1 / 24 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 + 107 * Polynomial.X + 30) := by
        rw [h16, h12]; ring

private lemma table2_p5 :
    weightedPartitionPoly table2Weight 5 =
      Polynomial.C (1 / 120 : ℚ) * Polynomial.X *
        (Polynomial.X ^ 4 + 50 * Polynomial.X ^ 3 + 455 * Polynomial.X ^ 2 +
          550 * Polynomial.X + 384) := by
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := sigma_table2_values
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), show (5 - 1 : ℕ) = 4 by decide, show (5 - 2 : ℕ) = 3 by decide,
    show (5 - 3 : ℕ) = 2 by decide, show (5 - 4 : ℕ) = 1 by decide,
    show (5 - 5 : ℕ) = 0 by decide,
    h1, h2, h3, h4, h5, table2_p4, table2_p3, table2_p2, table2_p1, weightedPartitionPoly_zero]
  simp only [Polynomial.smul_eq_C_mul]
  have hc5 : Polynomial.C ((4 + 1 : ℚ)⁻¹) = Polynomial.C (1 / 120 : ℚ) * 24 := by
    rw [show (24 : Polynomial ℚ) = Polynomial.C 24 from rfl, ← Polynomial.C_mul]; norm_num
  have hc24 : Polynomial.C (1 / 24 : ℚ) * 24 = 1 := by
    rw [show (24 : Polynomial ℚ) = Polynomial.C 24 from rfl, ← Polynomial.C_mul]; norm_num
  have hc6 : Polynomial.C (1 / 6 : ℚ) * 24 = 4 := by
    rw [show (24 : Polynomial ℚ) = Polynomial.C 24 from rfl, ← Polynomial.C_mul,
      ← Polynomial.C_ofNat (R := ℚ) 4]; norm_num
  have hc2 : Polynomial.C (1 / 2 : ℚ) * 24 = 12 := by
    rw [show (24 : Polynomial ℚ) = Polynomial.C 24 from rfl, ← Polynomial.C_mul,
      ← Polynomial.C_ofNat (R := ℚ) 12]; norm_num
  push_cast; rw [hc5]
  calc
    Polynomial.C (1 / 120 : ℚ) * 24 * Polynomial.X *
        (1 * (Polynomial.C (1 / 24 : ℚ) * Polynomial.X *
            (Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 + 107 * Polynomial.X + 30)) +
          (5 * (Polynomial.C (1 / 6 : ℚ) * Polynomial.X *
              (Polynomial.X ^ 2 + 15 * Polynomial.X + 8)) +
            (4 * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 5)) +
              (5 * Polynomial.X + 16 * 1))))
        = Polynomial.C (1 / 120 : ℚ) * Polynomial.X *
            ((Polynomial.C (1 / 24 : ℚ) * 24) * Polynomial.X *
                (Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 + 107 * Polynomial.X + 30) +
              5 * (Polynomial.C (1 / 6 : ℚ) * 24) * Polynomial.X *
                (Polynomial.X ^ 2 + 15 * Polynomial.X + 8) +
              4 * (Polynomial.C (1 / 2 : ℚ) * 24) * Polynomial.X * (Polynomial.X + 5) +
              24 * (5 * Polynomial.X + 16)) := by ring
    _ = Polynomial.C (1 / 120 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 4 + 50 * Polynomial.X ^ 3 + 455 * Polynomial.X ^ 2 +
            550 * Polynomial.X + 384) := by
        rw [hc24, hc6, hc2]; ring

private lemma table2_p6 :
    weightedPartitionPoly table2Weight 6 =
      Polynomial.C (1 / 720 : ℚ) * Polynomial.X *
        (Polynomial.X ^ 5 + 75 * Polynomial.X ^ 4 + 1285 * Polynomial.X ^ 3 +
          4725 * Polynomial.X ^ 2 + 5194 * Polynomial.X + 960) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := sigma_table2_values
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (6 - 1 : ℕ) = 5 by decide, show (6 - 2 : ℕ) = 4 by decide,
    show (6 - 3 : ℕ) = 3 by decide, show (6 - 4 : ℕ) = 2 by decide,
    show (6 - 5 : ℕ) = 1 by decide, show (6 - 6 : ℕ) = 0 by decide,
    h1, h2, h3, h4, h5, h6, table2_p5, table2_p4, table2_p3, table2_p2, table2_p1,
    weightedPartitionPoly_zero]
  simp only [Polynomial.smul_eq_C_mul]
  have hc6 : Polynomial.C ((5 + 1 : ℚ)⁻¹) = Polynomial.C (1 / 720 : ℚ) * 120 := by
    rw [show (120 : Polynomial ℚ) = Polynomial.C 120 from rfl, ← Polynomial.C_mul]; norm_num
  have hc120 : Polynomial.C (1 / 120 : ℚ) * 120 = 1 := by
    rw [show (120 : Polynomial ℚ) = Polynomial.C 120 from rfl, ← Polynomial.C_mul]; norm_num
  have hc24 : Polynomial.C (1 / 24 : ℚ) * 120 = 5 := by
    rw [show (120 : Polynomial ℚ) = Polynomial.C 120 from rfl, ← Polynomial.C_mul,
      ← Polynomial.C_ofNat (R := ℚ) 5]; norm_num
  have hc6' : Polynomial.C (1 / 6 : ℚ) * 120 = 20 := by
    rw [show (120 : Polynomial ℚ) = Polynomial.C 120 from rfl, ← Polynomial.C_mul,
      ← Polynomial.C_ofNat (R := ℚ) 20]; norm_num
  have hc2 : Polynomial.C (1 / 2 : ℚ) * 120 = 60 := by
    rw [show (120 : Polynomial ℚ) = Polynomial.C 120 from rfl, ← Polynomial.C_mul,
      ← Polynomial.C_ofNat (R := ℚ) 60]; norm_num
  push_cast; rw [hc6]
  calc
    Polynomial.C (1 / 720 : ℚ) * 120 * Polynomial.X *
        (1 * (Polynomial.C (1 / 120 : ℚ) * Polynomial.X *
            (Polynomial.X ^ 4 + 50 * Polynomial.X ^ 3 + 455 * Polynomial.X ^ 2 +
              550 * Polynomial.X + 384)) +
          (5 * (Polynomial.C (1 / 24 : ℚ) * Polynomial.X *
              (Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 + 107 * Polynomial.X + 30)) +
            (4 * (Polynomial.C (1 / 6 : ℚ) * Polynomial.X *
                (Polynomial.X ^ 2 + 15 * Polynomial.X + 8)) +
              (5 * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 5)) +
                (16 * Polynomial.X + 8 * 1)))))
        = Polynomial.C (1 / 720 : ℚ) * Polynomial.X *
            ((Polynomial.C (1 / 120 : ℚ) * 120) * Polynomial.X *
                (Polynomial.X ^ 4 + 50 * Polynomial.X ^ 3 + 455 * Polynomial.X ^ 2 +
                  550 * Polynomial.X + 384) +
              5 * (Polynomial.C (1 / 24 : ℚ) * 120) * Polynomial.X *
                (Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 + 107 * Polynomial.X + 30) +
              4 * (Polynomial.C (1 / 6 : ℚ) * 120) * Polynomial.X *
                (Polynomial.X ^ 2 + 15 * Polynomial.X + 8) +
              5 * (Polynomial.C (1 / 2 : ℚ) * 120) * Polynomial.X * (Polynomial.X + 5) +
              120 * (16 * Polynomial.X + 8)) := by ring
    _ = Polynomial.C (1 / 720 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 5 + 75 * Polynomial.X ^ 4 + 1285 * Polynomial.X ^ 3 +
            4725 * Polynomial.X ^ 2 + 5194 * Polynomial.X + 960) := by
        rw [hc120, hc24, hc6', hc2]; ring

private lemma table2_p7 :
    weightedPartitionPoly table2Weight 7 =
      Polynomial.C (1 / 5040 : ℚ) * Polynomial.X *
        (Polynomial.X ^ 6 + 105 * Polynomial.X ^ 5 + 2905 * Polynomial.X ^ 4 +
          22575 * Polynomial.X ^ 3 + 49294 * Polynomial.X ^ 2 + 55440 * Polynomial.X + 720) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sigma_table2_values
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (7 - 1 : ℕ) = 6 by decide, show (7 - 2 : ℕ) = 5 by decide,
    show (7 - 3 : ℕ) = 4 by decide, show (7 - 4 : ℕ) = 3 by decide,
    show (7 - 5 : ℕ) = 2 by decide, show (7 - 6 : ℕ) = 1 by decide,
    show (7 - 7 : ℕ) = 0 by decide,
    h1, h2, h3, h4, h5, h6, h7, table2_p6, table2_p5, table2_p4, table2_p3, table2_p2, table2_p1,
    weightedPartitionPoly_zero]
  simp only [Polynomial.smul_eq_C_mul]
  have hc7 : Polynomial.C ((6 + 1 : ℚ)⁻¹) = Polynomial.C (1 / 5040 : ℚ) * 720 := by
    rw [show (720 : Polynomial ℚ) = Polynomial.C 720 from rfl, ← Polynomial.C_mul]; norm_num
  have hc720 : Polynomial.C (1 / 720 : ℚ) * 720 = 1 := by
    rw [show (720 : Polynomial ℚ) = Polynomial.C 720 from rfl, ← Polynomial.C_mul]; norm_num
  have hc120 : Polynomial.C (1 / 120 : ℚ) * 720 = 6 := by
    rw [show (720 : Polynomial ℚ) = Polynomial.C 720 from rfl, ← Polynomial.C_mul,
      ← Polynomial.C_ofNat (R := ℚ) 6]; norm_num
  have hc24 : Polynomial.C (1 / 24 : ℚ) * 720 = 30 := by
    rw [show (720 : Polynomial ℚ) = Polynomial.C 720 from rfl, ← Polynomial.C_mul,
      ← Polynomial.C_ofNat (R := ℚ) 30]; norm_num
  have hc6 : Polynomial.C (1 / 6 : ℚ) * 720 = 120 := by
    rw [show (720 : Polynomial ℚ) = Polynomial.C 720 from rfl, ← Polynomial.C_mul,
      ← Polynomial.C_ofNat (R := ℚ) 120]; norm_num
  have hc2 : Polynomial.C (1 / 2 : ℚ) * 720 = 360 := by
    rw [show (720 : Polynomial ℚ) = Polynomial.C 720 from rfl, ← Polynomial.C_mul,
      ← Polynomial.C_ofNat (R := ℚ) 360]; norm_num
  push_cast; rw [hc7]
  calc
    Polynomial.C (1 / 5040 : ℚ) * 720 * Polynomial.X *
        (1 * (Polynomial.C (1 / 720 : ℚ) * Polynomial.X *
            (Polynomial.X ^ 5 + 75 * Polynomial.X ^ 4 + 1285 * Polynomial.X ^ 3 +
              4725 * Polynomial.X ^ 2 + 5194 * Polynomial.X + 960)) +
          (5 * (Polynomial.C (1 / 120 : ℚ) * Polynomial.X *
              (Polynomial.X ^ 4 + 50 * Polynomial.X ^ 3 + 455 * Polynomial.X ^ 2 +
                550 * Polynomial.X + 384)) +
            (4 * (Polynomial.C (1 / 24 : ℚ) * Polynomial.X *
                (Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 + 107 * Polynomial.X + 30)) +
              (5 * (Polynomial.C (1 / 6 : ℚ) * Polynomial.X *
                  (Polynomial.X ^ 2 + 15 * Polynomial.X + 8)) +
                (16 * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 5)) +
                  (8 * Polynomial.X + 1 * 1))))))
        = Polynomial.C (1 / 5040 : ℚ) * Polynomial.X *
            ((Polynomial.C (1 / 720 : ℚ) * 720) * Polynomial.X *
                (Polynomial.X ^ 5 + 75 * Polynomial.X ^ 4 + 1285 * Polynomial.X ^ 3 +
                  4725 * Polynomial.X ^ 2 + 5194 * Polynomial.X + 960) +
              5 * (Polynomial.C (1 / 120 : ℚ) * 720) * Polynomial.X *
                (Polynomial.X ^ 4 + 50 * Polynomial.X ^ 3 + 455 * Polynomial.X ^ 2 +
                  550 * Polynomial.X + 384) +
              4 * (Polynomial.C (1 / 24 : ℚ) * 720) * Polynomial.X *
                (Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 + 107 * Polynomial.X + 30) +
              5 * (Polynomial.C (1 / 6 : ℚ) * 720) * Polynomial.X *
                (Polynomial.X ^ 2 + 15 * Polynomial.X + 8) +
              16 * (Polynomial.C (1 / 2 : ℚ) * 720) * Polynomial.X * (Polynomial.X + 5) +
              720 * (8 * Polynomial.X + 1)) := by ring
    _ = Polynomial.C (1 / 5040 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 6 + 105 * Polynomial.X ^ 5 + 2905 * Polynomial.X ^ 4 +
            22575 * Polynomial.X ^ 3 + 49294 * Polynomial.X ^ 2 + 55440 * Polynomial.X +
            720) := by
        rw [hc720, hc120, hc24, hc6, hc2]; ring

/-- Exact polynomial formulas for $f_{A, n}(x)$ with $A = \{1, 2, 2, 3, 5, 5, 5\}$ and
$1 \le n \le 7$. -/
theorem table2_poly_eq :
    weightedPartitionPoly table2Weight 1 = Polynomial.X ∧
      weightedPartitionPoly table2Weight 2 =
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 5) ∧
      weightedPartitionPoly table2Weight 3 =
        Polynomial.C (1 / 6 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 2 + 15 * Polynomial.X + 8) ∧
      weightedPartitionPoly table2Weight 4 =
        Polynomial.C (1 / 24 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 + 107 * Polynomial.X + 30) ∧
      weightedPartitionPoly table2Weight 5 =
        Polynomial.C (1 / 120 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 4 + 50 * Polynomial.X ^ 3 + 455 * Polynomial.X ^ 2 +
            550 * Polynomial.X + 384) ∧
      weightedPartitionPoly table2Weight 6 =
        Polynomial.C (1 / 720 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 5 + 75 * Polynomial.X ^ 4 + 1285 * Polynomial.X ^ 3 +
            4725 * Polynomial.X ^ 2 + 5194 * Polynomial.X + 960) ∧
      weightedPartitionPoly table2Weight 7 =
        Polynomial.C (1 / 5040 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 6 + 105 * Polynomial.X ^ 5 + 2905 * Polynomial.X ^ 4 +
            22575 * Polynomial.X ^ 3 + 49294 * Polynomial.X ^ 2 + 55440 * Polynomial.X + 720) :=
  ⟨table2_p1, table2_p2, table2_p3, table2_p4, table2_p5, table2_p6, table2_p7⟩

/-! ### Helper estimates for multisets (`α 1 = 1`, `α j ≤ j`) -/

private lemma weightedDivisorSum_le_sigma_two {α : ℕ → ℕ} (hle : ∀ j, 1 ≤ j → α j ≤ j)
    (m : ℕ) :
    Combinatorics.weightedDivisorSum α m ≤ ArithmeticFunction.sigma 2 m := by
  rw [Combinatorics.weightedDivisorSum_def, ArithmeticFunction.sigma_apply]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hd1 := Nat.pos_of_mem_divisors hd
  calc
    d * α d ≤ d * d := Nat.mul_le_mul_left d (hle d hd1)
    _ = d ^ 2 := by ring

private lemma one_le_weightedDivisorSum_multiset {α : ℕ → ℕ} (h1 : α 1 = 1) {m : ℕ}
    (hm : 1 ≤ m) :
    1 ≤ Combinatorics.weightedDivisorSum α m := by
  rw [Combinatorics.weightedDivisorSum_def]
  have hmem : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  calc
    1 = 1 * α 1 := by rw [h1, mul_one]
    _ ≤ ∑ d ∈ m.divisors, d * α d :=
      Finset.single_le_sum (f := fun d ↦ d * α d) (fun _ _ ↦ Nat.zero_le _) hmem

private lemma aeval_ratCast_eq (p : Polynomial ℚ) (q : ℚ) :
    Polynomial.aeval (q : ℝ) p = ((p.eval q : ℚ) : ℝ) := by
  have h : (algebraMap ℚ ℝ) (p.eval q) =
      Polynomial.eval₂ ((algebraMap ℚ ℝ).comp (RingHom.id ℚ)) (algebraMap ℚ ℝ q) p :=
    Polynomial.hom_eval₂ p (RingHom.id ℚ) (algebraMap ℚ ℝ) q
  rw [RingHom.comp_id] at h
  exact h.symm

private lemma eval_five_ge_choose {α : ℕ → ℕ} (h1 : α 1 = 1) (n : ℕ) :
    (Nat.choose (n + 4) 4 : ℚ) ≤ (weightedPartitionPoly α n).eval 5 := by
  have hle :
      Polynomial.aeval (5 : ℝ) (weightedPartitionPoly singletonOne n) ≤
        Polynomial.aeval (5 : ℝ) (weightedPartitionPoly α n) :=
    lemma0_le (by omega) (by norm_num) n
  have hsing :
      Polynomial.aeval (5 : ℝ) (weightedPartitionPoly singletonOne n) =
        (Nat.choose (n + 4) 4 : ℝ) := by
    rw [lemma0_eq_choose (R := ℝ) 5 n, show (5 : ℝ) + (n : ℝ) - 1 = ((n + 4 : ℕ) : ℝ) by
      push_cast; ring, Ring.choose_natCast, Nat.choose_symm_add]
  have hreal : (Nat.choose (n + 4) 4 : ℝ) ≤ Polynomial.aeval (5 : ℝ) (weightedPartitionPoly α n) :=
    hsing ▸ hle
  rw [show (5 : ℝ) = ((5 : ℚ) : ℝ) by norm_num, aeval_ratCast_eq] at hreal
  exact_mod_cast hreal

private lemma sum_choose_four_eq (a : ℕ) :
    ∑ j ∈ Finset.range a, Nat.choose (j + 4) 4 = Nat.choose (a + 4) 5 := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + 4 = (k + 4) + 1 by omega,
      Nat.choose_succ_succ (k + 4) 4, add_comm]

private lemma kappa_five_ge_choose {α : ℕ → ℕ} (h1 : α 1 = 1) (a : ℕ) :
    (Nat.choose (a + 4) 5 : ℚ) ≤
      ∑ j ∈ Finset.Icc 1 a,
        (Combinatorics.weightedDivisorSum α j : ℚ) *
          (weightedPartitionPoly α (a - j)).eval 5 := by
  have hterm :
      ∑ j ∈ Finset.Icc 1 a, (Nat.choose (a - j + 4) 4 : ℚ) ≤
        ∑ j ∈ Finset.Icc 1 a,
          (Combinatorics.weightedDivisorSum α j : ℚ) *
            (weightedPartitionPoly α (a - j)).eval 5 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hsig : (1 : ℚ) ≤ (Combinatorics.weightedDivisorSum α j : ℚ) := by
      exact_mod_cast one_le_weightedDivisorSum_multiset h1 hj1
    have hf : (Nat.choose (a - j + 4) 4 : ℚ) ≤ (weightedPartitionPoly α (a - j)).eval 5 :=
      eval_five_ge_choose h1 (a - j)
    have h0 : 0 ≤ (Nat.choose (a - j + 4) 4 : ℚ) := Nat.cast_nonneg _
    calc
      (Nat.choose (a - j + 4) 4 : ℚ) = 1 * (Nat.choose (a - j + 4) 4 : ℚ) := (one_mul _).symm
      _ ≤ (Combinatorics.weightedDivisorSum α j : ℚ) *
            (weightedPartitionPoly α (a - j)).eval 5 :=
        mul_le_mul hsig hf h0 (by positivity)
  have hbij :
      ∑ j ∈ Finset.Icc 1 a, (Nat.choose (a - j + 4) 4 : ℚ) =
        ∑ k ∈ Finset.range a, (Nat.choose (k + 4) 4 : ℚ) :=
    Finset.sum_bij (fun j _ ↦ a - j)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨a - k, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega), by
        rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, ← Nat.cast_sum, sum_choose_four_eq] at hterm
  exact hterm

private lemma sigma2_le_of_range (m : ℕ) (hm5 : 5 ≤ m) (hm16 : m ≤ 16) :
    ArithmeticFunction.sigma 2 m ≤
      if m ≤ 7 then 50 else if m ≤ 9 then 91 else if m ≤ 12 then 210 else
      if m ≤ 14 then 250 else 341 := by
  have hmem : ∀ d, d ∈ m.divisors ↔ 1 ≤ d ∧ d ≤ m ∧ d ∣ m := fun d ↦
    ⟨fun hd ↦ ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd),
      Nat.dvd_of_mem_divisors hd⟩,
    fun ⟨hd1, _, hdm⟩ ↦ Nat.mem_divisors.mpr ⟨hdm, by omega⟩⟩
  rw [ArithmeticFunction.sigma_apply]
  have hsub : m.divisors ⊆ (Finset.Icc 1 16).filter (fun d ↦ d ∣ m) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hd1 := (hmem d).mp hd
    exact ⟨⟨hd1.1, hd1.2.1.trans hm16⟩, hd1.2.2⟩
  have hle_sum : ∑ d ∈ m.divisors, d ^ 2 ≤ ∑ d ∈ (Finset.Icc 1 16).filter (fun d ↦ d ∣ m), d ^ 2 :=
    Finset.sum_le_sum_of_subset (f := fun d ↦ d ^ 2) hsub
  refine hle_sum.trans ?_
  interval_cases m <;> decide

private lemma eval_multiset_poly_two {α : ℕ → ℕ} (h1 : α 1 = 1) (x : ℚ) :
    (weightedPartitionPoly α 2).eval x = x * (x + 1 + 2 * (α 2 : ℚ)) / 2 := by
  rw [weightedPartitionPoly_two, h1]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma eval_multiset_poly_three {α : ℕ → ℕ} (h1 : α 1 = 1) (x : ℚ) :
    (weightedPartitionPoly α 3).eval x =
      x * (x ^ 2 + 3 * (1 + 2 * (α 2 : ℚ)) * x + 2 * (1 + 3 * (α 3 : ℚ))) / 6 := by
  rw [weightedPartitionPoly_three, h1]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma eval_five_rec {α : ℕ → ℕ} (n : ℕ) (hn : 1 ≤ n) :
    (weightedPartitionPoly α n).eval 5 =
      (5 / (n : ℚ)) *
        ∑ j ∈ Finset.Icc 1 n,
          (Combinatorics.weightedDivisorSum α j : ℚ) *
            (weightedPartitionPoly α (n - j)).eval 5 := by
  have h := congrArg (Polynomial.eval (5 : ℚ))
    (natCast_mul_weightedPartitionPoly_eq_sum_Icc α n)
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_C] at h
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_eq_mul_div, eq_div_iff hn0, mul_comm _ (n : ℚ), h]

private lemma eval_five_one_two_three {α : ℕ → ℕ} (h1 : α 1 = 1) :
    (weightedPartitionPoly α 1).eval 5 = 5 ∧
      (weightedPartitionPoly α 2).eval 5 = 15 + 5 * (α 2 : ℚ) ∧
      (weightedPartitionPoly α 3).eval 5 = 35 + 25 * (α 2 : ℚ) + 5 * (α 3 : ℚ) := by
  refine ⟨by simp [weightedPartitionPoly_one, h1],
    by rw [eval_multiset_poly_two h1]; ring,
    by rw [eval_multiset_poly_three h1]; ring⟩

private lemma sigma_multiset_one_to_five {α : ℕ → ℕ} (h1 : α 1 = 1) :
    Combinatorics.weightedDivisorSum α 1 = 1 ∧
      Combinatorics.weightedDivisorSum α 2 = 1 + 2 * α 2 ∧
      Combinatorics.weightedDivisorSum α 3 = 1 + 3 * α 3 ∧
      Combinatorics.weightedDivisorSum α 4 = 1 + 2 * α 2 + 4 * α 4 ∧
      Combinatorics.weightedDivisorSum α 5 = 1 + 5 * α 5 := by
  refine ⟨by rw [Combinatorics.weightedDivisorSum_one, h1],
    by rw [Combinatorics.weightedDivisorSum_two, h1], ?_, ?_, ?_⟩
  · rw [Combinatorics.weightedDivisorSum_def, Nat.Prime.divisors (by decide : Nat.Prime 3),
      Finset.sum_pair (by decide), one_mul, h1]
  · rw [Combinatorics.weightedDivisorSum_def, show (4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), one_mul, h1, add_assoc]
  · rw [Combinatorics.weightedDivisorSum_def, Nat.Prime.divisors (by decide : Nat.Prime 5),
      Finset.sum_pair (by decide), one_mul, h1]

private lemma eval_five_four {α : ℕ → ℕ} (h1 : α 1 = 1) :
    (weightedPartitionPoly α 4).eval 5 =
      70 + 5 * (α 4 : ℚ) + 25 * (α 3 : ℚ) + 155 / 2 * (α 2 : ℚ) + 25 / 2 * (α 2 : ℚ) ^ 2 := by
  obtain ⟨hf1, hf2, hf3⟩ := eval_five_one_two_three h1
  obtain ⟨hσ1, hσ2, hσ3, hσ4, _⟩ := sigma_multiset_one_to_five h1
  rw [eval_five_rec 4 (by omega), show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (4 - 1 : ℕ) = 3 by decide, show (4 - 2 : ℕ) = 2 by decide,
    show (4 - 3 : ℕ) = 1 by decide, show (4 - 4 : ℕ) = 0 by decide,
    hσ1, hσ2, hσ3, hσ4, hf3, hf2, hf1]
  simp only [weightedPartitionPoly_zero, Polynomial.eval_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma eval_five_five {α : ℕ → ℕ} (h1 : α 1 = 1) :
    (weightedPartitionPoly α 5).eval 5 =
      126 + 5 * (α 5 : ℚ) + 25 * (α 4 : ℚ) + 75 * (α 3 : ℚ) + 375 / 2 * (α 2 : ℚ) +
        25 * (α 2 : ℚ) * (α 3 : ℚ) + 125 / 2 * (α 2 : ℚ) ^ 2 := by
  obtain ⟨hf1, hf2, hf3⟩ := eval_five_one_two_three h1
  obtain ⟨hσ1, hσ2, hσ3, hσ4, hσ5⟩ := sigma_multiset_one_to_five h1
  rw [eval_five_rec 5 (by omega), show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), show (5 - 1 : ℕ) = 4 by decide,
    show (5 - 2 : ℕ) = 3 by decide, show (5 - 3 : ℕ) = 2 by decide,
    show (5 - 4 : ℕ) = 1 by decide, show (5 - 5 : ℕ) = 0 by decide,
    hσ1, hσ2, hσ3, hσ4, hσ5, eval_five_four h1, hf3, hf2, hf1]
  simp only [weightedPartitionPoly_zero, Polynomial.eval_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma eval_five_six {α : ℕ → ℕ} (h1 : α 1 = 1) :
    (weightedPartitionPoly α 6).eval 5 =
      210 + 5 * (α 6 : ℚ) + 25 * (α 5 : ℚ) + 75 * (α 4 : ℚ) + 355 / 2 * (α 3 : ℚ) +
        25 / 2 * (α 3 : ℚ) ^ 2 + 2335 / 6 * (α 2 : ℚ) + 25 * (α 2 : ℚ) * (α 4 : ℚ) +
        125 * (α 2 : ℚ) * (α 3 : ℚ) + 200 * (α 2 : ℚ) ^ 2 + 125 / 6 * (α 2 : ℚ) ^ 3 := by
  obtain ⟨hf1, hf2, hf3⟩ := eval_five_one_two_three h1
  obtain ⟨hσ1, hσ2, hσ3, hσ4, hσ5⟩ := sigma_multiset_one_to_five h1
  have hσ6 : Combinatorics.weightedDivisorSum α 6 = 1 + 2 * α 2 + 3 * α 3 + 6 * α 6 := by
    rw [Combinatorics.weightedDivisorSum_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      one_mul, h1]
    ring
  rw [eval_five_rec 6 (by omega), show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (6 - 1 : ℕ) = 5 by decide, show (6 - 2 : ℕ) = 4 by decide,
    show (6 - 3 : ℕ) = 3 by decide, show (6 - 4 : ℕ) = 2 by decide,
    show (6 - 5 : ℕ) = 1 by decide, show (6 - 6 : ℕ) = 0 by decide,
    hσ1, hσ2, hσ3, hσ4, hσ5, hσ6, eval_five_five h1, eval_five_four h1, hf3, hf2, hf1]
  simp only [weightedPartitionPoly_zero, Polynomial.eval_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma multiset_small_pair_33 {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ j) :
    (weightedPartitionPoly α 6).eval 5 <
      (weightedPartitionPoly α 3).eval 5 * (weightedPartitionPoly α 3).eval 5 := by
  obtain ⟨_, _, hf3⟩ := eval_five_one_two_three h1
  have h2le : (α 2 : ℚ) ≤ 2 := by exact_mod_cast hle 2 (by decide)
  have h4le : (α 4 : ℚ) ≤ 4 := by exact_mod_cast hle 4 (by decide)
  have h5le : (α 5 : ℚ) ≤ 5 := by exact_mod_cast hle 5 (by decide)
  have h6le : (α 6 : ℚ) ≤ 6 := by exact_mod_cast hle 6 (by decide)
  have h20 : (0 : ℚ) ≤ (α 2 : ℚ) := Nat.cast_nonneg _
  have h30 : (0 : ℚ) ≤ (α 3 : ℚ) := Nat.cast_nonneg _
  have h2cube : (α 2 : ℚ) ^ 3 ≤ 4 * (α 2 : ℚ) := by
    have h4 : (α 2 : ℚ) ^ 2 ≤ 4 :=
      calc (α 2 : ℚ) ^ 2 = (α 2 : ℚ) * (α 2 : ℚ) := sq _
        _ ≤ 2 * 2 := mul_le_mul h2le h2le h20 (by norm_num)
        _ = 4 := by norm_num
    calc (α 2 : ℚ) ^ 3 = (α 2 : ℚ) * (α 2 : ℚ) ^ 2 := by ring
      _ ≤ (α 2 : ℚ) * 4 := mul_le_mul_of_nonneg_left h4 h20
      _ = 4 * (α 2 : ℚ) := by ring
  have h24 : (α 2 : ℚ) * (α 4 : ℚ) ≤ 4 * (α 2 : ℚ) :=
    calc (α 2 : ℚ) * (α 4 : ℚ) ≤ (α 2 : ℚ) * 4 := mul_le_mul_of_nonneg_left h4le h20
      _ = 4 * (α 2 : ℚ) := by ring
  rw [hf3, eval_five_six h1, ← sub_pos]
  have hdiff :
      (35 + 25 * (α 2 : ℚ) + 5 * (α 3 : ℚ)) * (35 + 25 * (α 2 : ℚ) + 5 * (α 3 : ℚ)) -
          (210 + 5 * (α 6 : ℚ) + 25 * (α 5 : ℚ) + 75 * (α 4 : ℚ) + 355 / 2 * (α 3 : ℚ) +
            25 / 2 * (α 3 : ℚ) ^ 2 + 2335 / 6 * (α 2 : ℚ) + 25 * (α 2 : ℚ) * (α 4 : ℚ) +
            125 * (α 2 : ℚ) * (α 3 : ℚ) + 200 * (α 2 : ℚ) ^ 2 + 125 / 6 * (α 2 : ℚ) ^ 3) =
        (30 - 5 * (α 6 : ℚ)) + (125 - 25 * (α 5 : ℚ)) + (300 - 75 * (α 4 : ℚ)) +
          (100 * (α 2 : ℚ) - 25 * ((α 2 : ℚ) * (α 4 : ℚ))) +
          (250 / 3 * (α 2 : ℚ) - 125 / 6 * (α 2 : ℚ) ^ 3) +
          (560 + 7065 / 6 * (α 2 : ℚ) + 345 / 2 * (α 3 : ℚ) + 25 / 2 * (α 3 : ℚ) ^ 2 +
            125 * ((α 2 : ℚ) * (α 3 : ℚ)) + 425 * (α 2 : ℚ) ^ 2) := by
    ring
  rw [hdiff]
  have ht1 : 0 ≤ 30 - 5 * (α 6 : ℚ) := sub_nonneg.mpr (by linarith only [h6le])
  have ht2 : 0 ≤ 125 - 25 * (α 5 : ℚ) := sub_nonneg.mpr (by linarith only [h5le])
  have ht3 : 0 ≤ 300 - 75 * (α 4 : ℚ) := sub_nonneg.mpr (by linarith only [h4le])
  have ht4 : 0 ≤ 100 * (α 2 : ℚ) - 25 * ((α 2 : ℚ) * (α 4 : ℚ)) := by
    have hmul : 25 * ((α 2 : ℚ) * (α 4 : ℚ)) ≤ 25 * (4 * (α 2 : ℚ)) :=
      mul_le_mul_of_nonneg_left h24 (by norm_num)
    linarith only [hmul]
  have ht5 : 0 ≤ 250 / 3 * (α 2 : ℚ) - 125 / 6 * (α 2 : ℚ) ^ 3 := by
    have hmul : 125 / 6 * (α 2 : ℚ) ^ 3 ≤ 125 / 6 * (4 * (α 2 : ℚ)) :=
      mul_le_mul_of_nonneg_left h2cube (by norm_num)
    linarith only [hmul]
  positivity

private lemma multiset_small_pair_eval_five {α : ℕ → ℕ} (h1 : α 1 = 1)
    (hle : ∀ j, 1 ≤ j → α j ≤ j) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha3 : a ≤ 3) (hb3 : b ≤ 3) (hab : 2 < a + b) :
    (weightedPartitionPoly α (a + b)).eval 5 <
      (weightedPartitionPoly α a).eval 5 * (weightedPartitionPoly α b).eval 5 := by
  obtain ⟨hf1, hf2, hf3⟩ := eval_five_one_two_three h1
  have hf4 := eval_five_four h1
  have hf5 := eval_five_five h1
  have h2le : (α 2 : ℚ) ≤ 2 := by exact_mod_cast hle 2 (by decide)
  have h3le : (α 3 : ℚ) ≤ 3 := by exact_mod_cast hle 3 (by decide)
  have h4le : (α 4 : ℚ) ≤ 4 := by exact_mod_cast hle 4 (by decide)
  have h5le : (α 5 : ℚ) ≤ 5 := by exact_mod_cast hle 5 (by decide)
  have h20 : (0 : ℚ) ≤ (α 2 : ℚ) := Nat.cast_nonneg _
  have h30 : (0 : ℚ) ≤ (α 3 : ℚ) := Nat.cast_nonneg _
  have h40 : (0 : ℚ) ≤ (α 4 : ℚ) := Nat.cast_nonneg _
  have h50 : (0 : ℚ) ≤ (α 5 : ℚ) := Nat.cast_nonneg _
  interval_cases a <;> interval_cases b <;> try omega
  · rw [show 1 + 2 = 3 by decide, hf1, hf2, hf3]; nlinarith
  · rw [show 1 + 3 = 4 by decide, hf1, hf3, hf4]; nlinarith
  · rw [show 2 + 1 = 3 by decide, hf2, hf1, hf3]; nlinarith
  · rw [show 2 + 2 = 4 by decide, hf2, hf4]; nlinarith
  · rw [show 2 + 3 = 5 by decide, hf2, hf3, hf5]; nlinarith
  · rw [show 3 + 1 = 4 by decide, hf3, hf1, hf4]; nlinarith
  · rw [show 3 + 2 = 5 by decide, hf3, hf2, hf5]; nlinarith
  · exact multiset_small_pair_33 h1 hle

private lemma multiset_inductive_step_five {α : ℕ → ℕ} (h1 : α 1 = 1)
    (hle : ∀ j, 1 ≤ j → α j ≤ j) {a : ℕ} (ha4 : 4 ≤ a) {i : ℕ} (hi1 : 1 ≤ i) (hia : i ≤ a) :
    (a : ℚ) * (Combinatorics.weightedDivisorSum α (a + i) : ℚ) ≤
      5 * ∑ j ∈ Finset.Icc 1 a,
        (Combinatorics.weightedDivisorSum α j : ℚ) *
          (weightedPartitionPoly α (a - j)).eval 5 := by
  by_cases ha9 : 9 ≤ a
  · have hkappa := kappa_five_ge_choose h1 a
    have hsig :
        Combinatorics.weightedDivisorSum α (a + i) ≤ ArithmeticFunction.sigma 2 (a + i) :=
      weightedDivisorSum_le_sigma_two hle (a + i)
    have hsig_bd : (ArithmeticFunction.sigma 2 (a + i) : ℚ) ≤ 2 * (a : ℚ) * (4 * (a : ℚ) - 1) := by
      have h2 := sigma_two_le_mul_two_mul_sub_one (by omega : 1 ≤ a + i)
      have hle2a : ((a + i : ℕ) : ℚ) ≤ 2 * (a : ℚ) := by exact_mod_cast (by omega : a + i ≤ 2 * a)
      have hnonneg : (0 : ℚ) ≤ 2 * ((a + i : ℕ) : ℚ) - 1 := by
        have : (1 : ℚ) ≤ ((a + i : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ a + i)
        linarith
      calc
        (ArithmeticFunction.sigma 2 (a + i) : ℚ)
            ≤ ((a + i : ℕ) : ℚ) * (2 * ((a + i : ℕ) : ℚ) - 1) := h2
        _ ≤ (2 * (a : ℚ)) * (2 * (2 * (a : ℚ)) - 1) :=
            mul_le_mul hle2a (by linarith) hnonneg (by positivity)
        _ = 2 * (a : ℚ) * (4 * (a : ℚ) - 1) := by ring
    have hchoose_nat : 5 * Nat.choose (a + 4) 5 ≥ 2 * a ^ 2 * (4 * a - 1) := by
      have h120 : 120 * Nat.choose (a + 4) 5 = a * (a + 1) * (a + 2) * (a + 3) * (a + 4) := by
        have hd := Nat.descFactorial_eq_factorial_mul_choose (a + 4) 5
        rw [show (5 : ℕ).factorial = 120 by decide, Nat.descFactorial_succ,
          Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
          Nat.descFactorial_one,
          show a + 4 - 4 = a by omega, show a + 4 - 3 = a + 1 by omega,
          show a + 4 - 2 = a + 2 by omega, show a + 4 - 1 = a + 3 by omega] at hd
        nlinarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha9
      have hpoly :
          (m + 9 + 1) * (m + 9 + 2) * (m + 9 + 3) * (m + 9 + 4) =
            48 * (m + 9) * (4 * (m + 9) - 1) +
              (m ^ 4 + 46 * m ^ 3 + 599 * m ^ 2 + 2618 * m + 2040) := by
        have hm35 : 4 * (m + 9) - 1 = 4 * m + 35 := by omega
        rw [hm35]; ring
      have hge48 : 48 * (m + 9) * (4 * (m + 9) - 1) ≤
          (m + 9 + 1) * (m + 9 + 2) * (m + 9 + 3) * (m + 9 + 4) := by
        rw [hpoly]; exact Nat.le_add_right _ _
      have h24 : 24 * (5 * Nat.choose (m + 9 + 4) 5) =
          (m + 9) * ((m + 9 + 1) * (m + 9 + 2) * (m + 9 + 3) * (m + 9 + 4)) := by
        linarith [h120]
      have hmul : 24 * (2 * (m + 9) ^ 2 * (4 * (m + 9) - 1)) ≤
          24 * (5 * Nat.choose (m + 9 + 4) 5) := by
        calc
          24 * (2 * (m + 9) ^ 2 * (4 * (m + 9) - 1)) =
              (m + 9) * (48 * (m + 9) * (4 * (m + 9) - 1)) := by ring
          _ ≤ (m + 9) * ((m + 9 + 1) * (m + 9 + 2) * (m + 9 + 3) * (m + 9 + 4)) :=
              Nat.mul_le_mul_left (m + 9) hge48
          _ = 24 * (5 * Nat.choose (m + 9 + 4) 5) := h24.symm
      omega
    have hq_sig : (Combinatorics.weightedDivisorSum α (a + i) : ℚ) ≤
        2 * (a : ℚ) * (4 * (a : ℚ) - 1) := by
      have hsig_q :
          (Combinatorics.weightedDivisorSum α (a + i) : ℚ) ≤
            (ArithmeticFunction.sigma 2 (a + i) : ℚ) := by
        exact_mod_cast hsig
      exact le_trans hsig_q hsig_bd
    have hq_choose : (a : ℚ) * (2 * (a : ℚ) * (4 * (a : ℚ) - 1)) ≤
        5 * (Nat.choose (a + 4) 5 : ℚ) := by
      have hnat_q :
          ((2 * a ^ 2 * (4 * a - 1) : ℕ) : ℚ) ≤ ((5 * Nat.choose (a + 4) 5 : ℕ) : ℚ) := by
        exact_mod_cast hchoose_nat
      have ha1 : 1 ≤ 4 * a := by omega
      push_cast [Nat.cast_sub ha1] at hnat_q
      nlinarith
    calc
      (a : ℚ) * (Combinatorics.weightedDivisorSum α (a + i) : ℚ)
          ≤ (a : ℚ) * (2 * (a : ℚ) * (4 * (a : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hq_sig (Nat.cast_nonneg a)
      _ ≤ 5 * (Nat.choose (a + 4) 5 : ℚ) := hq_choose
      _ ≤ 5 * ∑ j ∈ Finset.Icc 1 a,
            (Combinatorics.weightedDivisorSum α j : ℚ) *
              (weightedPartitionPoly α (a - j)).eval 5 := by linarith
  · have ha8 : a ≤ 8 := by omega
    by_cases ha6 : 6 ≤ a
    · have hkappa := kappa_five_ge_choose h1 a
      have hsig :
          Combinatorics.weightedDivisorSum α (a + i) ≤ ArithmeticFunction.sigma 2 (a + i) :=
        weightedDivisorSum_le_sigma_two hle (a + i)
      have hbd := sigma2_le_of_range (a + i) (by omega) (by omega)
      have hsig_nat : a * ArithmeticFunction.sigma 2 (a + i) ≤ 5 * Nat.choose (a + 4) 5 := by
        interval_cases a
        · have : ArithmeticFunction.sigma 2 (6 + i) ≤ 210 := by split_ifs at hbd <;> omega
          nlinarith [show Nat.choose (6 + 4) 5 = 252 by decide]
        · have : ArithmeticFunction.sigma 2 (7 + i) ≤ 250 := by split_ifs at hbd <;> omega
          nlinarith [show Nat.choose (7 + 4) 5 = 462 by decide]
        · have : ArithmeticFunction.sigma 2 (8 + i) ≤ 341 := by split_ifs at hbd <;> omega
          nlinarith [show Nat.choose (8 + 4) 5 = 792 by decide]
      have hq : (a : ℚ) * (Combinatorics.weightedDivisorSum α (a + i) : ℚ) ≤
          5 * (Nat.choose (a + 4) 5 : ℚ) := by
        exact_mod_cast le_trans (Nat.mul_le_mul_left a hsig) hsig_nat
      calc
        (a : ℚ) * (Combinatorics.weightedDivisorSum α (a + i) : ℚ)
            ≤ 5 * (Nat.choose (a + 4) 5 : ℚ) := hq
        _ ≤ 5 * ∑ j ∈ Finset.Icc 1 a,
              (Combinatorics.weightedDivisorSum α j : ℚ) *
                (weightedPartitionPoly α (a - j)).eval 5 :=
            mul_le_mul_of_nonneg_left hkappa (by norm_num)
    · have ha45 : a = 4 ∨ a = 5 := by omega
      rcases ha45 with rfl | rfl
      · by_cases hi4 : i ≤ 3
        · have hkappa := kappa_five_ge_choose h1 4
          have hsig := weightedDivisorSum_le_sigma_two hle (4 + i)
          have hbd := sigma2_le_of_range (4 + i) (by omega) (by omega)
          have hsig_bd : ArithmeticFunction.sigma 2 (4 + i) ≤ 50 := by
            split_ifs at hbd <;> omega
          have hchoose4 : Nat.choose (4 + 4) 5 = 56 := by decide
          have hnat : 4 * Combinatorics.weightedDivisorSum α (4 + i) ≤
              5 * Nat.choose (4 + 4) 5 := by
            calc
              4 * Combinatorics.weightedDivisorSum α (4 + i) ≤
                  4 * ArithmeticFunction.sigma 2 (4 + i) := Nat.mul_le_mul_left 4 hsig
              _ ≤ 4 * 50 := Nat.mul_le_mul_left 4 hsig_bd
              _ ≤ 5 * Nat.choose (4 + 4) 5 := by omega
          have hq : ((4 : ℕ) : ℚ) * (Combinatorics.weightedDivisorSum α (4 + i) : ℚ) ≤
              5 * (Nat.choose (4 + 4) 5 : ℚ) := by exact_mod_cast hnat
          calc
            ((4 : ℕ) : ℚ) * (Combinatorics.weightedDivisorSum α (4 + i) : ℚ)
                ≤ 5 * (Nat.choose (4 + 4) 5 : ℚ) := hq
            _ ≤ 5 * ∑ j ∈ Finset.Icc 1 4,
                  (Combinatorics.weightedDivisorSum α j : ℚ) *
                    (weightedPartitionPoly α (4 - j)).eval 5 :=
                mul_le_mul_of_nonneg_left hkappa (by norm_num)
        · obtain rfl : i = 4 := by omega
          have hσ8 : Combinatorics.weightedDivisorSum α 8 =
              1 + 2 * α 2 + 4 * α 4 + 8 * α 8 := by
            rw [Combinatorics.weightedDivisorSum_def,
              show (8 : ℕ).divisors = {1, 2, 4, 8} by decide,
              Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_pair (by decide), one_mul, h1]
            ring
          have h8le : α 8 ≤ 8 := hle 8 (by decide)
          have hσ2 : Combinatorics.weightedDivisorSum α 2 = 1 + 2 * α 2 := by
            rw [Combinatorics.weightedDivisorSum_two, h1]
          have hσ4 : Combinatorics.weightedDivisorSum α 4 = 1 + 2 * α 2 + 4 * α 4 := by
            rw [Combinatorics.weightedDivisorSum_def,
              show (4 : ℕ).divisors = {1, 2, 4} by decide,
              Finset.sum_insert (by decide), Finset.sum_pair (by decide), one_mul, h1, add_assoc]
          have hf3 : (35 : ℚ) ≤ (weightedPartitionPoly α 3).eval 5 := by
            have h := eval_five_ge_choose h1 3
            simpa only [show Nat.choose (3 + 4) 4 = 35 by decide, Nat.cast_ofNat] using h
          have hf2 : (15 : ℚ) ≤ (weightedPartitionPoly α 2).eval 5 := by
            have h := eval_five_ge_choose h1 2
            simpa only [show Nat.choose (2 + 4) 4 = 15 by decide, Nat.cast_ofNat] using h
          have hf1 : (5 : ℚ) ≤ (weightedPartitionPoly α 1).eval 5 := by
            have h := eval_five_ge_choose h1 1
            simpa only [show Nat.choose (1 + 4) 4 = 5 by decide, Nat.cast_ofNat] using h
          have hf0 : (weightedPartitionPoly α 0).eval 5 = 1 := by simp
          have hσ1 : Combinatorics.weightedDivisorSum α 1 = 1 := by
            rw [Combinatorics.weightedDivisorSum_one, h1]
          have hσ3_ge : 1 ≤ Combinatorics.weightedDivisorSum α 3 :=
            one_le_weightedDivisorSum_multiset h1 (by decide)
          rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_pair (by decide), show (4 - 1 : ℕ) = 3 by decide,
            show (4 - 2 : ℕ) = 2 by decide, show (4 - 3 : ℕ) = 1 by decide,
            show (4 - 4 : ℕ) = 0 by decide, hσ1, hσ2, hσ4, hf0, show 4 + 4 = 8 by decide, hσ8]
          have hσ3_q : (1 : ℚ) ≤ (Combinatorics.weightedDivisorSum α 3 : ℚ) := by
            exact_mod_cast hσ3_ge
          have h8_q : (α 8 : ℚ) ≤ 8 := by exact_mod_cast h8le
          have h20 : (0 : ℚ) ≤ (α 2 : ℚ) := Nat.cast_nonneg _
          have h40 : (0 : ℚ) ≤ (α 4 : ℚ) := Nat.cast_nonneg _
          push_cast
          nlinarith
      · by_cases hi5 : i ≤ 4
        · have hkappa := kappa_five_ge_choose h1 5
          have hsig := weightedDivisorSum_le_sigma_two hle (5 + i)
          have hbd := sigma2_le_of_range (5 + i) (by omega) (by omega)
          have hsig_bd : ArithmeticFunction.sigma 2 (5 + i) ≤ 91 := by
            split_ifs at hbd <;> omega
          have hchoose5 : Nat.choose (5 + 4) 5 = 126 := by decide
          have hnat : 5 * Combinatorics.weightedDivisorSum α (5 + i) ≤
              5 * Nat.choose (5 + 4) 5 := by
            calc
              5 * Combinatorics.weightedDivisorSum α (5 + i) ≤
                  5 * ArithmeticFunction.sigma 2 (5 + i) := Nat.mul_le_mul_left 5 hsig
              _ ≤ 5 * 91 := Nat.mul_le_mul_left 5 hsig_bd
              _ ≤ 5 * Nat.choose (5 + 4) 5 := by omega
          have hq : ((5 : ℕ) : ℚ) * (Combinatorics.weightedDivisorSum α (5 + i) : ℚ) ≤
              5 * (Nat.choose (5 + 4) 5 : ℚ) := by exact_mod_cast hnat
          calc
            ((5 : ℕ) : ℚ) * (Combinatorics.weightedDivisorSum α (5 + i) : ℚ)
                ≤ 5 * (Nat.choose (5 + 4) 5 : ℚ) := hq
            _ ≤ 5 * ∑ j ∈ Finset.Icc 1 5,
                  (Combinatorics.weightedDivisorSum α j : ℚ) *
                    (weightedPartitionPoly α (5 - j)).eval 5 :=
                mul_le_mul_of_nonneg_left hkappa (by norm_num)
        · obtain rfl : i = 5 := by omega
          have hσ10 : Combinatorics.weightedDivisorSum α 10 =
              1 + 2 * α 2 + 5 * α 5 + 10 * α 10 := by
            rw [Combinatorics.weightedDivisorSum_def,
              show (10 : ℕ).divisors = {1, 2, 5, 10} by decide,
              Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_pair (by decide), one_mul, h1]
            ring
          have h10le : α 10 ≤ 10 := hle 10 (by decide)
          have hσ2 : Combinatorics.weightedDivisorSum α 2 = 1 + 2 * α 2 := by
            rw [Combinatorics.weightedDivisorSum_two, h1]
          have hσ5 : Combinatorics.weightedDivisorSum α 5 = 1 + 5 * α 5 := by
            rw [Combinatorics.weightedDivisorSum_def, Nat.Prime.divisors (by decide : Nat.Prime 5),
              Finset.sum_pair (by decide), one_mul, h1]
          have hf4 : (70 : ℚ) ≤ (weightedPartitionPoly α 4).eval 5 := by
            have h := eval_five_ge_choose h1 4
            simpa only [show Nat.choose (4 + 4) 4 = 70 by decide, Nat.cast_ofNat] using h
          have hf3 : (35 : ℚ) ≤ (weightedPartitionPoly α 3).eval 5 := by
            have h := eval_five_ge_choose h1 3
            simpa only [show Nat.choose (3 + 4) 4 = 35 by decide, Nat.cast_ofNat] using h
          have hf2 : (15 : ℚ) ≤ (weightedPartitionPoly α 2).eval 5 := by
            have h := eval_five_ge_choose h1 2
            simpa only [show Nat.choose (2 + 4) 4 = 15 by decide, Nat.cast_ofNat] using h
          have hf1 : (5 : ℚ) ≤ (weightedPartitionPoly α 1).eval 5 := by
            have h := eval_five_ge_choose h1 1
            simpa only [show Nat.choose (1 + 4) 4 = 5 by decide, Nat.cast_ofNat] using h
          have hf0 : (weightedPartitionPoly α 0).eval 5 = 1 := by simp
          have hσ1 : Combinatorics.weightedDivisorSum α 1 = 1 := by
            rw [Combinatorics.weightedDivisorSum_one, h1]
          have hσ3_ge : 1 ≤ Combinatorics.weightedDivisorSum α 3 :=
            one_le_weightedDivisorSum_multiset h1 (by decide)
          have hσ4_ge : 1 ≤ Combinatorics.weightedDivisorSum α 4 :=
            one_le_weightedDivisorSum_multiset h1 (by decide)
          rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_pair (by decide),
            show (5 - 1 : ℕ) = 4 by decide, show (5 - 2 : ℕ) = 3 by decide,
            show (5 - 3 : ℕ) = 2 by decide, show (5 - 4 : ℕ) = 1 by decide,
            show (5 - 5 : ℕ) = 0 by decide, hσ1, hσ2, hσ5, hf0,
            show 5 + 5 = 10 by decide, hσ10]
          have hσ3_q : (1 : ℚ) ≤ (Combinatorics.weightedDivisorSum α 3 : ℚ) := by
            exact_mod_cast hσ3_ge
          have hσ4_q : (1 : ℚ) ≤ (Combinatorics.weightedDivisorSum α 4 : ℚ) := by
            exact_mod_cast hσ4_ge
          have h10_q : (α 10 : ℚ) ≤ 10 := by exact_mod_cast h10le
          have h20 : (0 : ℚ) ≤ (α 2 : ℚ) := Nat.cast_nonneg _
          have h50 : (0 : ℚ) ≤ (α 5 : ℚ) := Nat.cast_nonneg _
          push_cast
          nlinarith

private lemma alg_clear_mul_step (c fu fv κ S u v : ℚ) (hu : u ≠ 0) (huv : u + v ≠ 0)
    (hfu : fu = (c / u) * κ) :
    fu * fv - (c / (u + v)) * (κ * fv + S) =
      (c / (u * (u + v))) * (v * κ * fv - u * S) := by
  rw [hfu]
  field_simp
  ring

private lemma multiset_eval_five_step_of_bound {f5 σ : ℕ → ℚ} (hf_nonneg : ∀ m, 0 ≤ f5 m)
    (hrec : ∀ n, 1 ≤ n → f5 n = (5 / (n : ℚ)) * ∑ j ∈ Finset.Icc 1 n, σ j * f5 (n - j))
    (hσ1 : ∀ j, 1 ≤ j → (1 : ℚ) ≤ σ j) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h_ih : ∀ j ∈ Finset.Icc 1 u, f5 (u + v - j) ≤ f5 (u - j) * f5 v)
    (h_ih1 : f5 (u + v - 1) < f5 (u - 1) * f5 v)
    (hκ_bd : ∀ i, 1 ≤ i → i ≤ v →
      (u : ℚ) * σ (u + i) ≤ 5 * ∑ j ∈ Finset.Icc 1 u, σ j * f5 (u - j)) :
    f5 (u + v) < f5 u * f5 v := by
  have hsplit :
      (∑ j ∈ Finset.Icc 1 (u + v), σ j * f5 (u + v - j)) =
        (∑ j ∈ Finset.Icc 1 u, σ j * f5 (u + v - j)) +
          ∑ i ∈ Finset.Icc 1 v, σ (u + i) * f5 (v - i) := by
    have h1_part : Finset.Icc 1 (u + v) =
        Finset.Icc 1 u ∪ Finset.Icc (u + 1) (u + v) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 u) (Finset.Icc (u + 1) (u + v)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [h1_part, Finset.sum_union hdisj]; congr 1
    exact Finset.sum_bij (fun x _ ↦ x - u)
      (fun x hx ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hx; omega))
      (fun x₁ hx₁ x₂ hx₂ h ↦ by rw [Finset.mem_Icc] at hx₁ hx₂; omega)
      (fun i hi ↦ ⟨u + i, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hi; omega), by omega⟩)
      (fun x hx ↦ by
        have hx_mem := Finset.mem_Icc.mp hx
        rw [show u + (x - u) = x by omega, show u + v - x = v - (x - u) by omega])
  have h_ih_sum :
      (∑ j ∈ Finset.Icc 1 u, σ j * f5 (u + v - j)) <
        ∑ j ∈ Finset.Icc 1 u, σ j * (f5 (u - j) * f5 v) := by
    refine Finset.sum_lt_sum (fun j hj ↦ ?_)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hu⟩, ?_⟩
    · have hj_mem := Finset.mem_Icc.mp hj
      have hσ_nonneg : 0 ≤ σ j := le_trans zero_le_one (hσ1 j hj_mem.1)
      exact mul_le_mul_of_nonneg_left (h_ih j hj) hσ_nonneg
    · have hσ1_pos : 0 < σ 1 := lt_of_lt_of_le zero_lt_one (hσ1 1 le_rfl)
      exact mul_lt_mul_of_pos_left h_ih1 hσ1_pos
  set κ : ℚ := ∑ j ∈ Finset.Icc 1 u, σ j * f5 (u - j)
  set S : ℚ := ∑ i ∈ Finset.Icc 1 v, σ (u + i) * f5 (v - i)
  have hdiff_nonneg :
      (5 / ((u + v : ℕ) : ℚ)) *
          ((∑ j ∈ Finset.Icc 1 u, σ j * (f5 (u - j) * f5 v)) + S) ≤
        f5 u * f5 v := by
    have hfu : f5 u = (5 / (u : ℚ)) * κ := hrec u hu
    have hfv : f5 v = (5 / (v : ℚ)) * ∑ i ∈ Finset.Icc 1 v, σ i * f5 (v - i) := hrec v hv
    have hmul_sum : ∑ j ∈ Finset.Icc 1 u, σ j * (f5 (u - j) * f5 v) = κ * f5 v := by
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
    rw [hmul_sum, ← sub_nonneg]
    have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huv0 : (u : ℚ) + (v : ℚ) ≠ 0 := by
      rw [← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (by omega)
    have hclear := alg_clear_mul_step 5 (f5 u) (f5 v) κ S (u : ℚ) (v : ℚ) hu0 huv0 hfu
    rw [← Nat.cast_add] at hclear
    have hκ_v :
        (v : ℚ) * κ * f5 v - (u : ℚ) * S =
          ∑ i ∈ Finset.Icc 1 v, (5 * κ * σ i - (u : ℚ) * σ (u + i)) * f5 (v - i) := by
      have hv_mul : (v : ℚ) * f5 v = 5 * ∑ i ∈ Finset.Icc 1 v, σ i * f5 (v - i) := by
        have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hfv, ← mul_assoc, mul_div_cancel₀ _ hv0]
      have h1v : (v : ℚ) * κ * f5 v = ∑ i ∈ Finset.Icc 1 v, (5 * κ * σ i) * f5 (v - i) := by
        calc
          (v : ℚ) * κ * f5 v = (5 * κ) * ∑ i ∈ Finset.Icc 1 v, σ i * f5 (v - i) := by
            rw [mul_right_comm, hv_mul]; ring
          _ = ∑ i ∈ Finset.Icc 1 v, (5 * κ * σ i) * f5 (v - i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2v : (u : ℚ) * S = ∑ i ∈ Finset.Icc 1 v, ((u : ℚ) * σ (u + i)) * f5 (v - i) := by
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1v, h2v, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hclear, hκ_v]
    have hpre : 0 < 5 / ((u : ℚ) * ((u + v : ℕ) : ℚ)) :=
      div_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr (by omega)))
    refine mul_nonneg hpre.le (Finset.sum_nonneg fun i hi ↦ ?_)
    have hi_mem := Finset.mem_Icc.mp hi
    have hκ_nonneg : 0 ≤ κ := Finset.sum_nonneg fun j hj ↦
      mul_nonneg (le_trans zero_le_one (hσ1 j (Finset.mem_Icc.mp hj).1)) (hf_nonneg _)
    have h1_mul : 5 * κ ≤ 5 * κ * σ i :=
      le_mul_of_one_le_right (mul_nonneg (by norm_num) hκ_nonneg) (hσ1 i hi_mem.1)
    have hstep : (u : ℚ) * σ (u + i) ≤ 5 * κ := hκ_bd i hi_mem.1 hi_mem.2
    exact mul_nonneg (sub_nonneg.mpr (hstep.trans h1_mul)) (hf_nonneg _)
  have hpos_coeff : 0 < 5 / ((u + v : ℕ) : ℚ) :=
    div_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hstrict :
      (5 / ((u + v : ℕ) : ℚ)) * ((∑ j ∈ Finset.Icc 1 u, σ j * f5 (u + v - j)) + S) <
        (5 / ((u + v : ℕ) : ℚ)) *
          ((∑ j ∈ Finset.Icc 1 u, σ j * (f5 (u - j) * f5 v)) + S) :=
    mul_lt_mul_of_pos_left (add_lt_add_left h_ih_sum S) hpos_coeff
  rw [hrec (u + v) (by omega), hsplit]
  exact hstrict.trans_le hdiff_nonneg

private lemma thm4_1_strong_aux {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ j) :
    ∀ s a b : ℕ, a + b = s → 1 ≤ a → 1 ≤ b → 2 < a + b →
      (weightedPartitionPoly α (a + b)).eval 5 <
        (weightedPartitionPoly α a).eval 5 * (weightedPartitionPoly α b).eval 5 := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs ha hb hab
    have hstep_ordered :
        ∀ u v : ℕ, u + v = s → 1 ≤ u → 1 ≤ v → v ≤ u → 2 < u + v →
          (weightedPartitionPoly α (u + v)).eval 5 <
            (weightedPartitionPoly α u).eval 5 * (weightedPartitionPoly α v).eval 5 := by
      intro u v huv hu hv hvu huv2
      by_cases hu4 : u ≤ 3
      · exact multiset_small_pair_eval_five h1 hle hu hv hu4 (by omega) huv2
      · have hu_ge : 4 ≤ u := by omega
        refine multiset_eval_five_step_of_bound
          (f5 := fun m ↦ (weightedPartitionPoly α m).eval 5)
          (σ := fun j ↦ (Combinatorics.weightedDivisorSum α j : ℚ))
          (fun m ↦ weightedPartitionPoly_eval_nonneg α (by norm_num) m)
          eval_five_rec
          (fun j hj ↦ by exact_mod_cast one_le_weightedDivisorSum_multiset h1 hj)
          hu hv ?_ ?_ (fun i hi1 hiv ↦
            multiset_inductive_step_five h1 hle hu_ge hi1 (by omega))
        · intro j hj
          have hj_mem := Finset.mem_Icc.mp hj
          by_cases hju : j = u
          · subst hju; simp
          · by_cases h11 : j = u - 1 ∧ v = 1
            · obtain ⟨rfl, rfl⟩ := h11
              have hf1 : (weightedPartitionPoly α 1).eval 5 = 5 := by
                simp [weightedPartitionPoly_one, h1]
              have hf2 : (weightedPartitionPoly α 2).eval 5 = 15 + 5 * (α 2 : ℚ) := by
                rw [eval_multiset_poly_two h1]; ring
              have h2le : (α 2 : ℚ) ≤ 2 := by exact_mod_cast hle 2 (by decide)
              rw [show u - (u - 1) = 1 by omega, show u + 1 - (u - 1) = 2 by omega, hf1, hf2]
              linarith
            · have hlt := ih (u - j + v) (by omega) (u - j) v rfl (by omega) hv (by omega)
              rw [show u - j + v = u + v - j by omega] at hlt
              exact hlt.le
        · have hlt := ih (u - 1 + v) (by omega) (u - 1) v rfl (by omega) hv (by omega)
          rwa [show u - 1 + v = u + v - 1 by omega] at hlt
    by_cases hab_ord : b ≤ a
    · exact hstep_ordered a b hs ha hb hab_ord hab
    · rw [add_comm, mul_comm]
      exact hstep_ordered b a (by omega) hb ha (by omega) (by omega)

/-- The $5$-colored Bessenrodt--Ono inequality for multisets $A$ with $1$ appearing once and
$\mu(j) \le j$ (modeled by $\alpha : \mathbb{N} \to \mathbb{N}$ with $\alpha(1) = 1$ and
$\alpha(j) \le j$ for $j \ge 1$):
- $f_{A, a}(5) f_{A, b}(5) > f_{A, a+b}(5)$ for all $a, b \ge 1$ with $(a, b) \ne (1, 1)$
  (i.e. $a + b > 2$);
- $f_{A, 1}(5)^2 \ge f_{A, 2}(5)$, with equality whenever $2$ occurs twice in $A$
  ($\alpha(2) = 2$). -/
theorem thm4_1 {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ j) :
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (a, b) ≠ (1, 1) →
      (weightedPartitionPoly α (a + b)).eval 5 <
        (weightedPartitionPoly α a).eval 5 * (weightedPartitionPoly α b).eval 5) ∧
      ((weightedPartitionPoly α 2).eval 5 ≤
          (weightedPartitionPoly α 1).eval 5 * (weightedPartitionPoly α 1).eval 5 ∧
        (α 2 = 2 →
          (weightedPartitionPoly α 1).eval 5 * (weightedPartitionPoly α 1).eval 5 =
            (weightedPartitionPoly α 2).eval 5)) := by
  refine ⟨fun {a b} ha hb hne ↦ ?_, ?_⟩
  · have hab : 2 < a + b := by
      rcases Nat.eq_or_lt_of_le ha with rfl | ha1
      · rcases Nat.eq_or_lt_of_le hb with rfl | hb1
        · exact absurd rfl hne
        · omega
      · omega
    exact thm4_1_strong_aux h1 hle (a + b) a b rfl ha hb hab
  · have hf1 : (weightedPartitionPoly α 1).eval 5 = 5 := by
      simp [weightedPartitionPoly_one, h1]
    have hf2 : (weightedPartitionPoly α 2).eval 5 = 15 + 5 * (α 2 : ℚ) := by
      rw [eval_multiset_poly_two h1]; ring
    have h2le : (α 2 : ℚ) ≤ 2 := by exact_mod_cast hle 2 (by decide)
    refine ⟨by rw [hf1, hf2]; linarith, fun h2 ↦ ?_⟩
    rw [hf1, hf2, h2]; norm_num

/-- Counterexample on $A_{IV}$ (`id`) showing why the index condition $a + b > 2$ (rather than
$a + b > 1$) is required in the strict inequality at $x = 5$: at $(a, b) = (1, 1)$, all standing
assumptions hold and $1 < 1 + 1$, yet $f_{A_{IV}, 2}(5) = f_{A_{IV}, 1}(5)^2 = 25$. -/
theorem thm4_1_literal_counterexample :
    id 1 = 1 ∧ (∀ j : ℕ, 1 ≤ j → id j ≤ j) ∧ (1 : ℕ) ≤ 1 ∧ (1 : ℕ) < 1 + 1 ∧
      (weightedPartitionPoly id (1 + 1)).eval 5 =
        (weightedPartitionPoly id 1).eval 5 * (weightedPartitionPoly id 1).eval 5 ∧
      (weightedPartitionPoly id 2).eval 5 = 25 := by
  refine ⟨rfl, fun _ _ ↦ le_rfl, le_rfl, by decide, ?_, ?_⟩
  · have hf1 : (weightedPartitionPoly id 1).eval 5 = 5 := by
      simp [weightedPartitionPoly_one]
    have hf2 : (weightedPartitionPoly id 2).eval 5 = 25 := by
      rw [eval_multiset_poly_two rfl]; norm_num
    rw [show (1 : ℕ) + 1 = 2 by decide, hf1, hf2]; norm_num
  · rw [eval_multiset_poly_two rfl]; norm_num

/-! ### Main theorem for multisets: `th_multiset` ($x \ge 5$) and `cor_A_IV` -/

private lemma aeval_multiset_poly_ge_choose_five {α : ℕ → ℕ} (h1 : α 1 = 1) {a : ℕ} (ha : 1 ≤ a)
    {x : ℝ} (hx : 5 ≤ x) :
    ((a : ℝ) + 1) * ((a : ℝ) + 2) * ((a : ℝ) + 3) * ((a : ℝ) + 4) / (24 * (a : ℝ)) ≤
      (1 / (a : ℝ)) * Polynomial.aeval x (weightedPartitionPoly α a) := by
  have hle := lemma0_le (β := α) (by omega) (by linarith) a
  have hmono : Polynomial.aeval (5 : ℝ) (weightedPartitionPoly singletonOne a) ≤
      Polynomial.aeval x (weightedPartitionPoly singletonOne a) := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [Polynomial.coeff_map, eq_ratCast]
    have hc : (0 : ℝ) ≤ ((weightedPartitionPoly singletonOne a).coeff k : ℝ) := by
      exact_mod_cast weightedPartitionPoly_coeff_nonneg singletonOne a k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx k) hc
  have hsing5 :
      Polynomial.aeval (5 : ℝ) (weightedPartitionPoly singletonOne a) =
        (Nat.choose (a + 4) 4 : ℝ) := by
    rw [lemma0_eq_choose (R := ℝ) 5 a, show (5 : ℝ) + (a : ℝ) - 1 = ((a + 4 : ℕ) : ℝ) by
      push_cast; ring, Ring.choose_natCast, Nat.choose_symm_add]
  have hchoose_nat : 24 * Nat.choose (a + 4) 4 = (a + 4) * (a + 3) * (a + 2) * (a + 1) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose (a + 4) 4
    rw [show (4 : ℕ).factorial = 24 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_one,
      show a + 4 - 3 = a + 1 by omega, show a + 4 - 2 = a + 2 by omega,
      show a + 4 - 1 = a + 3 by omega] at hd
    nlinarith
  have hchoose_real :
      (Nat.choose (a + 4) 4 : ℝ) =
        ((a : ℝ) + 1) * ((a : ℝ) + 2) * ((a : ℝ) + 3) * ((a : ℝ) + 4) / 24 := by
    have hq : (24 : ℝ) * (Nat.choose (a + 4) 4 : ℝ) =
        ((a : ℝ) + 4) * ((a : ℝ) + 3) * ((a : ℝ) + 2) * ((a : ℝ) + 1) := by
      exact_mod_cast hchoose_nat
    linarith
  have hbound :
      ((a : ℝ) + 1) * ((a : ℝ) + 2) * ((a : ℝ) + 3) * ((a : ℝ) + 4) / 24 ≤
        Polynomial.aeval x (weightedPartitionPoly α a) :=
    hchoose_real ▸ hsing5 ▸ hmono.trans hle
  calc
    ((a : ℝ) + 1) * ((a : ℝ) + 2) * ((a : ℝ) + 3) * ((a : ℝ) + 4) / (24 * (a : ℝ))
        = (1 / (a : ℝ)) *
            (((a : ℝ) + 1) * ((a : ℝ) + 2) * ((a : ℝ) + 3) * ((a : ℝ) + 4) / 24) := by
          field_simp
    _ ≤ (1 / (a : ℝ)) * Polynomial.aeval x (weightedPartitionPoly α a) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)

private lemma multiset_deriv_term_nonneg {α : ℕ → ℕ} (h1 : α 1 = 1)
    (hle : ∀ j, 1 ≤ j → α j ≤ j) {a j : ℕ} (ha : 2 ≤ a) (hj1 : 1 ≤ j) (hja : j ≤ a)
    {x : ℝ} (hx : 5 ≤ x) :
    0 ≤ (Combinatorics.weightedDivisorSum α j : ℝ) / (j : ℝ) *
        Polynomial.aeval x (weightedPartitionPoly α a) -
      (Combinatorics.weightedDivisorSum α (a + j) : ℝ) / ((a + j : ℕ) : ℝ) := by
  have hσj : (1 : ℝ) ≤ (Combinatorics.weightedDivisorSum α j : ℝ) := by
    have h1j : 1 ≤ Combinatorics.weightedDivisorSum α j :=
      one_le_weightedDivisorSum_multiset h1 hj1
    exact_mod_cast h1j
  have hj_le_a : (j : ℝ) ≤ (a : ℝ) := by exact_mod_cast hja
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hf_nonneg : 0 ≤ Polynomial.aeval x (weightedPartitionPoly α a) :=
    weightedPartitionPoly_aeval_nonneg α (by linarith) a
  have hfirst :
      (1 / (a : ℝ)) * Polynomial.aeval x (weightedPartitionPoly α a) ≤
        (Combinatorics.weightedDivisorSum α j : ℝ) / (j : ℝ) *
          Polynomial.aeval x (weightedPartitionPoly α a) := by
    refine mul_le_mul_of_nonneg_right ?_ hf_nonneg
    rw [one_div, div_eq_mul_inv]
    calc
      (a : ℝ)⁻¹ ≤ (j : ℝ)⁻¹ := inv_anti₀ hj0 hj_le_a
      _ = 1 * (j : ℝ)⁻¹ := (one_mul _).symm
      _ ≤ (Combinatorics.weightedDivisorSum α j : ℝ) * (j : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hσj (by positivity)
  have hsig_bd :
      (Combinatorics.weightedDivisorSum α (a + j) : ℝ) / ((a + j : ℕ) : ℝ) ≤
        4 * (a : ℝ) - 1 := by
    have hsig_le :
        (Combinatorics.weightedDivisorSum α (a + j) : ℝ) ≤
          (ArithmeticFunction.sigma 2 (a + j) : ℝ) := by
      exact_mod_cast weightedDivisorSum_le_sigma_two hle (a + j)
    have hsig2 :
        (ArithmeticFunction.sigma 2 (a + j) : ℝ) ≤
          ((a + j : ℕ) : ℝ) * (2 * ((a + j : ℕ) : ℝ) - 1) := by
      exact_mod_cast sigma_two_le_mul_two_mul_sub_one (by omega : 1 ≤ a + j)
    have haj_pos : (0 : ℝ) < ((a + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + j)
    have hdiv :
        (ArithmeticFunction.sigma 2 (a + j) : ℝ) / ((a + j : ℕ) : ℝ) ≤
          2 * ((a + j : ℕ) : ℝ) - 1 := by
      rw [div_le_iff₀ haj_pos]; linarith
    have hle_2a : ((a + j : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : a + j ≤ 2 * a)
    have hdiv_le :
        (Combinatorics.weightedDivisorSum α (a + j) : ℝ) / ((a + j : ℕ) : ℝ) ≤
          (ArithmeticFunction.sigma 2 (a + j) : ℝ) / ((a + j : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hsig_le haj_pos.le
    linarith
  have hchoose := aeval_multiset_poly_ge_choose_five h1 (by omega : 1 ≤ a) hx
  have hmid :
      4 * (a : ℝ) - 1 ≤
        ((a : ℝ) + 1) * ((a : ℝ) + 2) * ((a : ℝ) + 3) * ((a : ℝ) + 4) / (24 * (a : ℝ)) := by
    rw [le_div_iff₀ (by positivity : 0 < 24 * (a : ℝ))]
    set t : ℝ := (a : ℝ) - 2
    have ht : 0 ≤ t := by
      have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have hid :
        ((a : ℝ) + 1) * ((a : ℝ) + 2) * ((a : ℝ) + 3) * ((a : ℝ) + 4) -
            (4 * (a : ℝ) - 1) * (24 * (a : ℝ)) =
          t ^ 4 + 18 * t ^ 3 + 5 * t ^ 2 + 18 * (t ^ 2 - t + 1) + 6 := by
      simp only [t]; ring
    have hsq : 0 ≤ t ^ 2 - t + 1 := by nlinarith
    have hpos : 0 ≤ t ^ 4 + 18 * t ^ 3 + 5 * t ^ 2 + 18 * (t ^ 2 - t + 1) + 6 := by
      positivity
    linarith
  linarith

private lemma aeval_multiset_poly_two {α : ℕ → ℕ} (h1 : α 1 = 1) (x : ℝ) :
    Polynomial.aeval x (weightedPartitionPoly α 2) =
      x * (x + 1 + 2 * (α 2 : ℝ)) / 2 := by
  have h := weightedPartitionPoly_two α
  simp only [h1, Polynomial.smul_eq_C_mul] at h
  have he := congrArg (Polynomial.aeval x) h
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast] at he
  rw [he]
  push_cast
  ring

private lemma aeval_multiset_poly_three {α : ℕ → ℕ} (h1 : α 1 = 1) (x : ℝ) :
    Polynomial.aeval x (weightedPartitionPoly α 3) =
      x * (x ^ 2 + 3 * (1 + 2 * (α 2 : ℝ)) * x + 2 * (1 + 3 * (α 3 : ℝ))) / 6 := by
  have h := weightedPartitionPoly_three α
  simp only [h1, Polynomial.smul_eq_C_mul] at h
  have he := congrArg (Polynomial.aeval x) h
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast] at he
  rw [he]
  push_cast
  ring

private lemma th_multiset_strong_aux {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ j) :
    ∀ s a b : ℕ, a + b = s → 1 ≤ a → 1 ≤ b → 2 < a + b →
      ∀ x : ℝ, 5 ≤ x →
        Polynomial.aeval x (weightedPartitionPoly α (a + b)) <
          Polynomial.aeval x (weightedPartitionPoly α a) *
            Polynomial.aeval x (weightedPartitionPoly α b) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs ha hb hab x hx
    have hstep_ordered :
        ∀ u v : ℕ, u + v = s → 1 ≤ u → 1 ≤ v → v ≤ u → 2 < u + v →
          Polynomial.aeval x (weightedPartitionPoly α (u + v)) <
            Polynomial.aeval x (weightedPartitionPoly α u) *
              Polynomial.aeval x (weightedPartitionPoly α v) := by
      intro u v huv hu hv hvu huv2
      by_cases hu_eq : u = 2 ∧ v = 1
      · obtain ⟨rfl, rfl⟩ := hu_eq
        rw [show 2 + 1 = 3 by decide]
        have hf1 : Polynomial.aeval x (weightedPartitionPoly α 1) = x := by
          simp [weightedPartitionPoly_one, h1]
        have h3le : (α 3 : ℝ) ≤ 3 := by exact_mod_cast hle 3 (by decide)
        rw [hf1, aeval_multiset_poly_two h1, aeval_multiset_poly_three h1]
        have hdiff :
            x * (x + 1 + 2 * (α 2 : ℝ)) / 2 * x -
                x * (x ^ 2 + 3 * (1 + 2 * (α 2 : ℝ)) * x + 2 * (1 + 3 * (α 3 : ℝ))) / 6 =
              x * (x ^ 2 - (1 + 3 * (α 3 : ℝ))) / 3 := by ring
        have hpos : 0 < x * (x ^ 2 - (1 + 3 * (α 3 : ℝ))) / 3 := by nlinarith
        linarith
      · have hu_ge2 : 2 ≤ u := by omega
        let P : Polynomial ℚ :=
          weightedPartitionPoly α u * weightedPartitionPoly α v -
            weightedPartitionPoly α (u + v)
        have h5 : 0 < Polynomial.aeval (5 : ℝ) P := by
          have hq := thm4_1_strong_aux h1 hle s u v huv hu hv huv2
          have hr : (((weightedPartitionPoly α (u + v)).eval 5 : ℚ) : ℝ) <
              (((weightedPartitionPoly α u).eval 5 *
                (weightedPartitionPoly α v).eval 5 : ℚ) : ℝ) := by
            exact_mod_cast hq
          have hP : Polynomial.aeval (5 : ℝ) P =
              (((weightedPartitionPoly α u).eval 5 *
                (weightedPartitionPoly α v).eval 5 : ℚ) : ℝ) -
                (((weightedPartitionPoly α (u + v)).eval 5 : ℚ) : ℝ) := by
            simp only [P, map_sub, map_mul, show (5 : ℝ) = ((5 : ℚ) : ℝ) by norm_num,
              aeval_ratCast_eq]
            push_cast; rfl
          linarith
        have hderiv : ∀ y : ℝ, 5 ≤ y → 0 < Polynomial.aeval y (Polynomial.derivative P) := by
          intro y hy
          have hP_deriv : Polynomial.derivative P =
              Polynomial.derivative (weightedPartitionPoly α u) * weightedPartitionPoly α v +
                weightedPartitionPoly α u * Polynomial.derivative (weightedPartitionPoly α v) -
                Polynomial.derivative (weightedPartitionPoly α (u + v)) := by
            simp only [P, Polynomial.derivative_sub, Polynomial.derivative_mul]
          rw [hP_deriv, map_sub, map_add, map_mul, map_mul,
            derivative_weightedPartitionPoly α u hu,
            derivative_weightedPartitionPoly α v hv,
            derivative_weightedPartitionPoly α (u + v) (by omega),
            map_sum, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
          let f : ℕ → ℝ := fun m ↦ Polynomial.aeval y (weightedPartitionPoly α m)
          let σ : ℕ → ℝ := fun j ↦ (Combinatorics.weightedDivisorSum α j : ℝ)
          have hsplit :
              (∑ j ∈ Finset.Icc 1 (u + v),
                  Polynomial.aeval y (((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
                    weightedPartitionPoly α (u + v - j))) =
                (∑ j ∈ Finset.Icc 1 u, (σ j / (j : ℝ)) * f (u + v - j)) +
                  ∑ i ∈ Finset.Icc 1 v, (σ (u + i) / ((u + i : ℕ) : ℝ)) * f (v - i) := by
            have h1_part : Finset.Icc 1 (u + v) =
                Finset.Icc 1 u ∪ Finset.Icc (u + 1) (u + v) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdisj : Disjoint (Finset.Icc 1 u) (Finset.Icc (u + 1) (u + v)) := by
              rw [Finset.disjoint_left]; intro k hk1 hk2
              simp only [Finset.mem_Icc] at hk1 hk2; omega
            rw [h1_part, Finset.sum_union hdisj]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [Polynomial.smul_eq_C_mul, σ, f]
            · refine Finset.sum_bij (fun k _ ↦ k - u)
                (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
                (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
                (fun i hi ↦ ⟨u + i, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hi; omega),
                  by omega⟩)
                (fun k hk ↦ ?_)
              have hk_mem := Finset.mem_Icc.mp hk
              have hk_eq : u + (k - u) = k := by omega
              have hk_sub : u + v - k = v - (k - u) := by omega
              simp only [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C, eq_ratCast,
                Rat.cast_div, Rat.cast_natCast, hk_eq, hk_sub, σ, f]
          have hLHS1 :
              (∑ j ∈ Finset.Icc 1 u,
                  Polynomial.aeval y (((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
                      weightedPartitionPoly α (u - j)) * f v) =
                ∑ j ∈ Finset.Icc 1 u, (σ j / (j : ℝ)) * (f (u - j) * f v) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Polynomial.smul_eq_C_mul, σ, f, mul_assoc]
          have hLHS2 :
              (∑ j ∈ Finset.Icc 1 v,
                  f u * Polynomial.aeval y
                    (((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
                      weightedPartitionPoly α (v - j))) =
                ∑ j ∈ Finset.Icc 1 v, (σ j / (j : ℝ) * f u) * f (v - j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C, eq_ratCast,
              Rat.cast_div, Rat.cast_natCast, σ, f]
            ring
          have h_ih_sum :
              (∑ j ∈ Finset.Icc 1 u, (σ j / (j : ℝ)) * f (u + v - j)) <
                ∑ j ∈ Finset.Icc 1 u, (σ j / (j : ℝ)) * (f (u - j) * f v) := by
            refine Finset.sum_lt_sum (fun j hj ↦ ?_)
              ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
            · have hj_mem := Finset.mem_Icc.mp hj
              have hcoeff_nonneg : 0 ≤ σ j / (j : ℝ) := by positivity
              by_cases hju : j = u
              · subst hju; simp [f]
              · by_cases h11 : j = u - 1 ∧ v = 1
                · obtain ⟨rfl, rfl⟩ := h11
                  have hf1 : f 1 = y := by simp [f, weightedPartitionPoly_one, h1]
                  have hf2 : f 2 = y * (y + 1 + 2 * (α 2 : ℝ)) / 2 := by
                    simpa [f] using aeval_multiset_poly_two h1 y
                  have h2le : (α 2 : ℝ) ≤ 2 := by exact_mod_cast hle 2 (by decide)
                  rw [show u - (u - 1) = 1 by omega, show u + 1 - (u - 1) = 2 by omega, hf1, hf2]
                  exact mul_le_mul_of_nonneg_left (by nlinarith) hcoeff_nonneg
                · have h2lt : 2 < u - j + v := by omega
                  have hlt := ih (u - j + v) (by omega) (u - j) v rfl
                    (by omega) hv h2lt y hy
                  rw [show u - j + v = u + v - j by omega] at hlt
                  exact mul_le_mul_of_nonneg_left hlt.le hcoeff_nonneg
            · have hcoeff_pos : 0 < σ 1 / ((1 : ℕ) : ℝ) := by simp [σ, h1]
              have hlt := ih (u - 1 + v) (by omega) (u - 1) v rfl
                (by omega) hv (by omega) y hy
              rw [show u - 1 + v = u + v - 1 by omega] at hlt
              exact mul_lt_mul_of_pos_left hlt hcoeff_pos
          have htail_nonneg :
              0 ≤ ∑ j ∈ Finset.Icc 1 v,
                (σ j / (j : ℝ) * f u - σ (u + j) / ((u + j : ℕ) : ℝ)) * f (v - j) := by
            refine Finset.sum_nonneg fun j hj ↦ ?_
            have hj_mem := Finset.mem_Icc.mp hj
            exact mul_nonneg
              (multiset_deriv_term_nonneg h1 hle hu_ge2 hj_mem.1 (by omega) hy)
              (weightedPartitionPoly_aeval_nonneg α (by linarith) (v - j))
          have hsum_sub :
              (∑ j ∈ Finset.Icc 1 v, (σ j / (j : ℝ) * f u) * f (v - j)) -
                  ∑ i ∈ Finset.Icc 1 v, (σ (u + i) / ((u + i : ℕ) : ℝ)) * f (v - i) =
                ∑ j ∈ Finset.Icc 1 v,
                  (σ j / (j : ℝ) * f u - σ (u + j) / ((u + j : ℕ) : ℝ)) * f (v - j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          change (∑ j ∈ Finset.Icc 1 u,
              Polynomial.aeval y (((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
                weightedPartitionPoly α (u - j)) * f v) +
              (∑ j ∈ Finset.Icc 1 v, f u * Polynomial.aeval y
                (((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
                  weightedPartitionPoly α (v - j))) -
              (∑ j ∈ Finset.Icc 1 (u + v), Polynomial.aeval y
                (((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
                  weightedPartitionPoly α (u + v - j))) > 0
          rw [hLHS1, hLHS2, hsplit]
          linarith
        have hmono : StrictMonoOn (fun y : ℝ ↦ Polynomial.aeval y P) (Set.Ici 5) := by
          refine strictMonoOn_of_deriv_pos (convex_Ici 5)
            (fun y _ ↦ (Polynomial.differentiable_aeval P y).continuousAt.continuousWithinAt)
            fun y hy ↦ ?_
          rw [Polynomial.deriv_aeval]
          exact hderiv y (Set.mem_Ici.mp (interior_subset hy))
        have hx_ge : Polynomial.aeval (5 : ℝ) P ≤ Polynomial.aeval x P := by
          rcases eq_or_lt_of_le hx with rfl | hgt
          · exact le_rfl
          · exact (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hgt).le
        have hx_pos : 0 < Polynomial.aeval x P := lt_of_lt_of_le h5 hx_ge
        simpa [P, map_sub, map_mul] using hx_pos
    by_cases hab_ord : b ≤ a
    · exact hstep_ordered a b hs ha hb hab_ord hab
    · rw [add_comm, mul_comm]
      exact hstep_ordered b a (by omega) hb ha (by omega) (by omega)

/-- For any multiset $A$ of natural numbers in which $1$ occurs once ($\alpha(1) = 1$) and every $j$
occurs at most $j$ times ($\alpha(j) \le j$):
1. $f_{A, a}(x) f_{A, b}(x) > f_{A, a+b}(x)$ for all $x \ge 5$ and $a, b \ge 1$ with
   $(a, b) \ne (1, 1)$;
2. $f_{A, 1}(5)^2 \ge f_{A, 2}(5)$, with equality whenever $2$ occurs twice in $A$
   ($\alpha(2) = 2$);
3. $f_{A, 1}(x)^2 > f_{A, 2}(x)$ for all $x > 5$. -/
theorem th_multiset {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ j) :
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (a, b) ≠ (1, 1) → ∀ {x : ℝ}, 5 ≤ x →
      Polynomial.aeval x (weightedPartitionPoly α (a + b)) <
        Polynomial.aeval x (weightedPartitionPoly α a) *
          Polynomial.aeval x (weightedPartitionPoly α b)) ∧
      (Polynomial.aeval (5 : ℝ) (weightedPartitionPoly α 2) ≤
          Polynomial.aeval (5 : ℝ) (weightedPartitionPoly α 1) *
            Polynomial.aeval (5 : ℝ) (weightedPartitionPoly α 1) ∧
        (α 2 = 2 →
          Polynomial.aeval (5 : ℝ) (weightedPartitionPoly α 1) *
              Polynomial.aeval (5 : ℝ) (weightedPartitionPoly α 1) =
            Polynomial.aeval (5 : ℝ) (weightedPartitionPoly α 2))) ∧
      (∀ {x : ℝ}, 5 < x →
        Polynomial.aeval x (weightedPartitionPoly α 2) <
          Polynomial.aeval x (weightedPartitionPoly α 1) *
            Polynomial.aeval x (weightedPartitionPoly α 1)) := by
  have hf1 : ∀ x : ℝ, Polynomial.aeval x (weightedPartitionPoly α 1) = x := fun x ↦ by
    simp [weightedPartitionPoly_one, h1]
  have h2le : (α 2 : ℝ) ≤ 2 := by exact_mod_cast hle 2 (by decide)
  refine ⟨fun {a b} ha hb hne {x} hx ↦ ?_, ⟨?_, fun h2 ↦ ?_⟩, fun {x} hx ↦ ?_⟩
  · have hab : 2 < a + b := by
      rcases Nat.eq_or_lt_of_le ha with rfl | ha1
      · rcases Nat.eq_or_lt_of_le hb with rfl | hb1
        · exact absurd rfl hne
        · omega
      · omega
    exact th_multiset_strong_aux h1 hle (a + b) a b rfl ha hb hab x hx
  · rw [hf1, aeval_multiset_poly_two h1]; nlinarith
  · rw [hf1, aeval_multiset_poly_two h1, h2]; norm_num
  · rw [hf1, aeval_multiset_poly_two h1]; nlinarith

/-- Specialization of `th_multiset` to the plane partition multiset $A_{IV}$ ($\alpha(j) = j$),
where evaluation at $1$ recovers `Nat.card { π : PlanePartition // π.volume = n }`. -/
theorem cor_A_IV :
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (a, b) ≠ (1, 1) → ∀ {x : ℝ}, 5 ≤ x →
      Polynomial.aeval x (weightedPartitionPoly id (a + b)) <
        Polynomial.aeval x (weightedPartitionPoly id a) *
          Polynomial.aeval x (weightedPartitionPoly id b)) ∧
      (Polynomial.aeval (5 : ℝ) (weightedPartitionPoly id 1) *
          Polynomial.aeval (5 : ℝ) (weightedPartitionPoly id 1) =
        Polynomial.aeval (5 : ℝ) (weightedPartitionPoly id 2)) ∧
      (∀ {x : ℝ}, 5 < x →
        Polynomial.aeval x (weightedPartitionPoly id 2) <
          Polynomial.aeval x (weightedPartitionPoly id 1) *
            Polynomial.aeval x (weightedPartitionPoly id 1)) ∧
      (∀ n : ℕ,
        (weightedPartitionPoly id n).eval 1 =
          (Nat.card { π : PlanePartition // π.volume = n } : ℚ)) := by
  have h := th_multiset (α := id) rfl (fun _ _ ↦ le_rfl)
  refine ⟨h.1, h.2.1.2 rfl, h.2.2, fun n ↦ ?_⟩
  rw [weightedPartitionPoly_eval_one, Combinatorics.weightedPartitionCount_id]

end Papers.arxiv_2308_07698

end
