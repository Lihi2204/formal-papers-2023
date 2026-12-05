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

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Bessenrodt--Ono Polynomization for Sets (`1 ∈ A`)

Formalizes Section 3 of Gajdzica--Heim--Neuhauser (`arXiv:2308.07698`), proving the $3$-colored
Bessenrodt--Ono inequality (`thm2_1`, `lemma1_small_cases`) and the full polynomial Bessenrodt--Ono
inequality for $x \ge 3$ (`th_set`) for arbitrary sets $A \subseteq \mathbb{N}$ with $1 \in A$
(modeled via characteristic sequences $\alpha(1) = 1$, $\alpha(j) \le 1$). Includes the Table 1
exact polynomial evaluations for $A = \{1, 2, 3, 4, 5\}$ (`table1_poly_eq`), the $m$-colored
multiset corollaries (`cor3_5`, `cor3_9`), the $A_{III} = \mathbb{N}$ specialization
(`cor_A_III`), and the $k$-regular partition specialization (`cor_k_regular`).

## Main declarations

- `Papers.arxiv_2308_07698.table1Weight`, `Papers.arxiv_2308_07698.table1_poly_eq`:
  exact polynomial expressions from Table 1 for $A = \{1, 2, 3, 4, 5\}$ and $1 \le n \le 7$.
- `Papers.arxiv_2308_07698.lemma1_small_cases`:
  the finite-case $3$-colored inequality $f_{\alpha, a}(3) f_{\alpha, b}(3) > f_{\alpha, a+b}(3)$
  for $1 \le a, b \le 14$, $a + b > 2$.
- `Papers.arxiv_2308_07698.thm2_1`:
  $3$-colored Bessenrodt--Ono inequality for sets $A \subseteq \mathbb{N}$ with $1 \in A$.
- `Papers.arxiv_2308_07698.th_set`:
  main theorem for sets: $f_{\alpha, a}(x) f_{\alpha, b}(x) > f_{\alpha, a+b}(x)$ for $x \ge 3$
  and $(a, b) \ne (1, 1)$, plus the $(1, 1)$ boundary cases.
- `Papers.arxiv_2308_07698.cor3_5`, `Papers.arxiv_2308_07698.cor_A_III`,
  `Papers.arxiv_2308_07698.cor_k_regular`, `Papers.arxiv_2308_07698.cor3_9`:
  $3$-colored multiset corollary, $A_{III} = \mathbb{N}$ corollary, $k$-regular partition
  specialization, and $m$-colored multiset corollary for $m > 3$.

## Source correspondence

Source file: `Polynomization_A_partiiton.tex` (arXiv:2308.07698):
- Section 3, Table 1: `table1Weight`, `table1_poly_eq`.
- Section 3, Theorem 3.3: `thm2_1`.
- Section 3, Lemma 3.4: `lemma1_small_cases`.
- Section 3, Corollary 3.5: `cor3_5`.
- Section 1 / 3, Theorem 1.3: `th_set`.
- Section 3, Corollary 3.7 ($A_{III} = \mathbb{N}$): `cor_A_III`.
- Section 3, Remark 3.8 ($k$-regular partitions): `cor_k_regular`.
- Section 3, Corollary 3.9 ($m > 3$): `cor3_9`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07698

open scoped Finset

/-! ### Table 1: exact polynomials for $A = \{1, 2, 3, 4, 5\}$ -/

/-- Indicator weight sequence for the set $A = \{1, 2, 3, 4, 5\}$. -/
def table1Weight : ℕ → ℕ := fun j ↦ if 1 ≤ j ∧ j ≤ 5 then 1 else 0

private lemma sigma_table1_values :
    Combinatorics.weightedDivisorSum table1Weight 1 = 1 ∧
      Combinatorics.weightedDivisorSum table1Weight 2 = 3 ∧
      Combinatorics.weightedDivisorSum table1Weight 3 = 4 ∧
      Combinatorics.weightedDivisorSum table1Weight 4 = 7 ∧
      Combinatorics.weightedDivisorSum table1Weight 5 = 6 ∧
      Combinatorics.weightedDivisorSum table1Weight 6 = 6 ∧
      Combinatorics.weightedDivisorSum table1Weight 7 = 1 := by
  have h1 : Combinatorics.weightedDivisorSum table1Weight 1 = 1 := by
    simp [Combinatorics.weightedDivisorSum_def, table1Weight]
  have h2 : Combinatorics.weightedDivisorSum table1Weight 2 = 3 := by
    rw [Combinatorics.weightedDivisorSum_def, show (2 : ℕ).divisors = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp [table1Weight]
  have h3 : Combinatorics.weightedDivisorSum table1Weight 3 = 4 := by
    rw [Combinatorics.weightedDivisorSum_def, show (3 : ℕ).divisors = {1, 3} by decide,
      Finset.sum_pair (by decide)]
    simp [table1Weight]
  have h4 : Combinatorics.weightedDivisorSum table1Weight 4 = 7 := by
    rw [Combinatorics.weightedDivisorSum_def, show (4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [table1Weight]
  have h5 : Combinatorics.weightedDivisorSum table1Weight 5 = 6 := by
    rw [Combinatorics.weightedDivisorSum_def, show (5 : ℕ).divisors = {1, 5} by decide,
      Finset.sum_pair (by decide)]
    simp [table1Weight]
  have h6 : Combinatorics.weightedDivisorSum table1Weight 6 = 6 := by
    rw [Combinatorics.weightedDivisorSum_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [table1Weight]
  have h7 : Combinatorics.weightedDivisorSum table1Weight 7 = 1 := by
    rw [Combinatorics.weightedDivisorSum_def, show (7 : ℕ).divisors = {1, 7} by decide,
      Finset.sum_pair (by decide)]
    simp [table1Weight]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma table1_p1 : weightedPartitionPoly table1Weight 1 = Polynomial.X := by
  simp [weightedPartitionPoly_one, table1Weight]

private lemma table1_p2 :
    weightedPartitionPoly table1Weight 2 =
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 3) := by
  rw [weightedPartitionPoly_two]
  simp only [table1Weight, show 1 ≤ 1 ∧ 1 ≤ 5 by decide, show 1 ≤ 2 ∧ 2 ≤ 5 by decide,
    Polynomial.smul_eq_C_mul]
  simp [Polynomial.C_ofNat]; ring

private lemma table1_p3 :
    weightedPartitionPoly table1Weight 3 =
      Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 8) := by
  rw [weightedPartitionPoly_three]
  simp only [table1Weight, show 1 ≤ 1 ∧ 1 ≤ 5 by decide, show 1 ≤ 2 ∧ 2 ≤ 5 by decide,
    show 1 ≤ 3 ∧ 3 ≤ 5 by decide, Polynomial.smul_eq_C_mul]
  simp [Polynomial.C_ofNat]; ring

private lemma table1_p4 :
    weightedPartitionPoly table1Weight 4 =
      Polynomial.C (1 / 24 : ℚ) * Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 3) *
        (Polynomial.X + 14) := by
  obtain ⟨h1, h2, h3, h4, _, _, _⟩ := sigma_table1_values
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (4 - 1 : ℕ) = 3 by decide, show (4 - 2 : ℕ) = 2 by decide,
    show (4 - 3 : ℕ) = 1 by decide, show (4 - 4 : ℕ) = 0 by decide,
    h1, h2, h3, h4, table1_p3, table1_p2, table1_p1, weightedPartitionPoly_zero]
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
        (1 * (Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 8)) +
          (3 * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 3)) +
            (4 * Polynomial.X + 7 * 1)))
        = Polynomial.C (1 / 24 : ℚ) * Polynomial.X *
            ((Polynomial.C (1 / 6 : ℚ) * 6) * Polynomial.X * (Polynomial.X + 1) *
                (Polynomial.X + 8) +
              3 * (Polynomial.C (1 / 2 : ℚ) * 6) * Polynomial.X * (Polynomial.X + 3) +
              6 * (4 * Polynomial.X + 7)) := by ring
    _ = Polynomial.C (1 / 24 : ℚ) * Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 3) *
          (Polynomial.X + 14) := by
        rw [h16, h12]; ring

private lemma table1_p5 :
    weightedPartitionPoly table1Weight 5 =
      Polynomial.C (1 / 120 : ℚ) * Polynomial.X * (Polynomial.X + 3) * (Polynomial.X + 6) *
        (Polynomial.X ^ 2 + 21 * Polynomial.X + 8) := by
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := sigma_table1_values
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), show (5 - 1 : ℕ) = 4 by decide, show (5 - 2 : ℕ) = 3 by decide,
    show (5 - 3 : ℕ) = 2 by decide, show (5 - 4 : ℕ) = 1 by decide,
    show (5 - 5 : ℕ) = 0 by decide,
    h1, h2, h3, h4, h5, table1_p4, table1_p3, table1_p2, table1_p1, weightedPartitionPoly_zero]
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
        (1 * (Polynomial.C (1 / 24 : ℚ) * Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 3) *
            (Polynomial.X + 14)) +
          (3 * (Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
              (Polynomial.X + 8)) +
            (4 * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 3)) +
              (7 * Polynomial.X + 6 * 1))))
        = Polynomial.C (1 / 120 : ℚ) * Polynomial.X *
            ((Polynomial.C (1 / 24 : ℚ) * 24) * Polynomial.X * (Polynomial.X + 1) *
                (Polynomial.X + 3) * (Polynomial.X + 14) +
              3 * (Polynomial.C (1 / 6 : ℚ) * 24) * Polynomial.X * (Polynomial.X + 1) *
                (Polynomial.X + 8) +
              4 * (Polynomial.C (1 / 2 : ℚ) * 24) * Polynomial.X * (Polynomial.X + 3) +
              24 * (7 * Polynomial.X + 6)) := by ring
    _ = Polynomial.C (1 / 120 : ℚ) * Polynomial.X * (Polynomial.X + 3) * (Polynomial.X + 6) *
          (Polynomial.X ^ 2 + 21 * Polynomial.X + 8) := by
        rw [hc24, hc6, hc2]; ring

private lemma table1_p6 :
    weightedPartitionPoly table1Weight 6 =
      Polynomial.C (1 / 720 : ℚ) * Polynomial.X * (Polynomial.X + 2) * (Polynomial.X + 5) *
        (Polynomial.X ^ 3 + 38 * Polynomial.X ^ 2 + 289 * Polynomial.X + 72) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := sigma_table1_values
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (6 - 1 : ℕ) = 5 by decide, show (6 - 2 : ℕ) = 4 by decide,
    show (6 - 3 : ℕ) = 3 by decide, show (6 - 4 : ℕ) = 2 by decide,
    show (6 - 5 : ℕ) = 1 by decide, show (6 - 6 : ℕ) = 0 by decide,
    h1, h2, h3, h4, h5, h6, table1_p5, table1_p4, table1_p3, table1_p2, table1_p1,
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
        (1 * (Polynomial.C (1 / 120 : ℚ) * Polynomial.X * (Polynomial.X + 3) * (Polynomial.X + 6) *
            (Polynomial.X ^ 2 + 21 * Polynomial.X + 8)) +
          (3 * (Polynomial.C (1 / 24 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
              (Polynomial.X + 3) * (Polynomial.X + 14)) +
            (4 * (Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
                (Polynomial.X + 8)) +
              (7 * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 3)) +
                (6 * Polynomial.X + 6 * 1)))))
        = Polynomial.C (1 / 720 : ℚ) * Polynomial.X *
            ((Polynomial.C (1 / 120 : ℚ) * 120) * Polynomial.X * (Polynomial.X + 3) *
                (Polynomial.X + 6) * (Polynomial.X ^ 2 + 21 * Polynomial.X + 8) +
              3 * (Polynomial.C (1 / 24 : ℚ) * 120) * Polynomial.X * (Polynomial.X + 1) *
                (Polynomial.X + 3) * (Polynomial.X + 14) +
              4 * (Polynomial.C (1 / 6 : ℚ) * 120) * Polynomial.X * (Polynomial.X + 1) *
                (Polynomial.X + 8) +
              7 * (Polynomial.C (1 / 2 : ℚ) * 120) * Polynomial.X * (Polynomial.X + 3) +
              120 * (6 * Polynomial.X + 6)) := by ring
    _ = Polynomial.C (1 / 720 : ℚ) * Polynomial.X * (Polynomial.X + 2) * (Polynomial.X + 5) *
          (Polynomial.X ^ 3 + 38 * Polynomial.X ^ 2 + 289 * Polynomial.X + 72) := by
        rw [hc120, hc24, hc6', hc2]; ring

private lemma table1_p7 :
    weightedPartitionPoly table1Weight 7 =
      Polynomial.C (1 / 5040 : ℚ) * Polynomial.X *
        (Polynomial.X ^ 6 + 63 * Polynomial.X ^ 5 + 1225 * Polynomial.X ^ 4 +
          9345 * Polynomial.X ^ 3 + 28294 * Polynomial.X ^ 2 + 25872 * Polynomial.X + 720) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sigma_table1_values
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (7 - 1 : ℕ) = 6 by decide, show (7 - 2 : ℕ) = 5 by decide,
    show (7 - 3 : ℕ) = 4 by decide, show (7 - 4 : ℕ) = 3 by decide,
    show (7 - 5 : ℕ) = 2 by decide, show (7 - 6 : ℕ) = 1 by decide,
    show (7 - 7 : ℕ) = 0 by decide,
    h1, h2, h3, h4, h5, h6, h7, table1_p6, table1_p5, table1_p4, table1_p3, table1_p2, table1_p1,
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
        (1 * (Polynomial.C (1 / 720 : ℚ) * Polynomial.X * (Polynomial.X + 2) *
            (Polynomial.X + 5) *
            (Polynomial.X ^ 3 + 38 * Polynomial.X ^ 2 + 289 * Polynomial.X + 72)) +
          (3 * (Polynomial.C (1 / 120 : ℚ) * Polynomial.X * (Polynomial.X + 3) *
              (Polynomial.X + 6) * (Polynomial.X ^ 2 + 21 * Polynomial.X + 8)) +
            (4 * (Polynomial.C (1 / 24 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
                (Polynomial.X + 3) * (Polynomial.X + 14)) +
              (7 * (Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
                  (Polynomial.X + 8)) +
                (6 * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 3)) +
                  (6 * Polynomial.X + 1 * 1))))))
        = Polynomial.C (1 / 5040 : ℚ) * Polynomial.X *
            ((Polynomial.C (1 / 720 : ℚ) * 720) * Polynomial.X * (Polynomial.X + 2) *
                (Polynomial.X + 5) *
                (Polynomial.X ^ 3 + 38 * Polynomial.X ^ 2 + 289 * Polynomial.X + 72) +
              3 * (Polynomial.C (1 / 120 : ℚ) * 720) * Polynomial.X * (Polynomial.X + 3) *
                (Polynomial.X + 6) * (Polynomial.X ^ 2 + 21 * Polynomial.X + 8) +
              4 * (Polynomial.C (1 / 24 : ℚ) * 720) * Polynomial.X * (Polynomial.X + 1) *
                (Polynomial.X + 3) * (Polynomial.X + 14) +
              7 * (Polynomial.C (1 / 6 : ℚ) * 720) * Polynomial.X * (Polynomial.X + 1) *
                (Polynomial.X + 8) +
              6 * (Polynomial.C (1 / 2 : ℚ) * 720) * Polynomial.X * (Polynomial.X + 3) +
              720 * (6 * Polynomial.X + 1)) := by ring
    _ = Polynomial.C (1 / 5040 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 6 + 63 * Polynomial.X ^ 5 + 1225 * Polynomial.X ^ 4 +
            9345 * Polynomial.X ^ 3 + 28294 * Polynomial.X ^ 2 + 25872 * Polynomial.X + 720) := by
        rw [hc720, hc120, hc24, hc6, hc2]; ring

/-- Exact polynomial formulas for $f_{A, n}(x)$ with $A = \{1, 2, 3, 4, 5\}$ and $1 \le n \le 7$. -/
theorem table1_poly_eq :
    weightedPartitionPoly table1Weight 1 = Polynomial.X ∧
      weightedPartitionPoly table1Weight 2 =
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 3) ∧
      weightedPartitionPoly table1Weight 3 =
        Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 8) ∧
      weightedPartitionPoly table1Weight 4 =
        Polynomial.C (1 / 24 : ℚ) * Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 3) *
          (Polynomial.X + 14) ∧
      weightedPartitionPoly table1Weight 5 =
        Polynomial.C (1 / 120 : ℚ) * Polynomial.X * (Polynomial.X + 3) * (Polynomial.X + 6) *
          (Polynomial.X ^ 2 + 21 * Polynomial.X + 8) ∧
      weightedPartitionPoly table1Weight 6 =
        Polynomial.C (1 / 720 : ℚ) * Polynomial.X * (Polynomial.X + 2) * (Polynomial.X + 5) *
          (Polynomial.X ^ 3 + 38 * Polynomial.X ^ 2 + 289 * Polynomial.X + 72) ∧
      weightedPartitionPoly table1Weight 7 =
        Polynomial.C (1 / 5040 : ℚ) * Polynomial.X *
          (Polynomial.X ^ 6 + 63 * Polynomial.X ^ 5 + 1225 * Polynomial.X ^ 4 +
            9345 * Polynomial.X ^ 3 + 28294 * Polynomial.X ^ 2 + 25872 * Polynomial.X + 720) :=
  ⟨table1_p1, table1_p2, table1_p3, table1_p4, table1_p5, table1_p6, table1_p7⟩

/-! ### Helper estimates for sets ($1 \in A$, $\alpha(j) \le 1$) -/

private lemma weightedDivisorSum_le_sigma_one {α : ℕ → ℕ} (hle : ∀ j, 1 ≤ j → α j ≤ 1)
    (m : ℕ) :
    Combinatorics.weightedDivisorSum α m ≤ ArithmeticFunction.sigma 1 m := by
  rw [Combinatorics.weightedDivisorSum_def, ArithmeticFunction.sigma_apply]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hd1 := Nat.pos_of_mem_divisors hd
  calc
    d * α d ≤ d * 1 := Nat.mul_le_mul_left d (hle d hd1)
    _ = d ^ 1 := by ring

private lemma one_le_weightedDivisorSum_set {α : ℕ → ℕ} (h1 : α 1 = 1) {m : ℕ} (hm : 1 ≤ m) :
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

private lemma eval_three_ge_choose {α : ℕ → ℕ} (h1 : α 1 = 1) (n : ℕ) :
    (Nat.choose (n + 2) 2 : ℚ) ≤ (weightedPartitionPoly α n).eval 3 := by
  have hle :
      Polynomial.aeval (3 : ℝ) (weightedPartitionPoly singletonOne n) ≤
        Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α n) :=
    lemma0_le (by omega) (by norm_num) n
  have hsing :
      Polynomial.aeval (3 : ℝ) (weightedPartitionPoly singletonOne n) =
        (Nat.choose (n + 2) 2 : ℝ) := by
    rw [lemma0_eq_choose (R := ℝ) 3 n, show (3 : ℝ) + (n : ℝ) - 1 = ((n + 2 : ℕ) : ℝ) by
      push_cast; ring, Ring.choose_natCast, Nat.choose_symm_add]
  have hreal : (Nat.choose (n + 2) 2 : ℝ) ≤ Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α n) :=
    hsing ▸ hle
  rw [show (3 : ℝ) = ((3 : ℚ) : ℝ) by norm_num, aeval_ratCast_eq] at hreal
  exact_mod_cast hreal

private lemma sum_choose_two_eq (a : ℕ) :
    ∑ j ∈ Finset.range a, Nat.choose (j + 2) 2 = Nat.choose (a + 2) 3 := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + 2 = (k + 2) + 1 by omega,
      Nat.choose_succ_succ (k + 2) 2, add_comm]

private lemma kappa_three_ge_choose {α : ℕ → ℕ} (h1 : α 1 = 1) (a : ℕ) :
    (Nat.choose (a + 2) 3 : ℚ) ≤
      ∑ j ∈ Finset.Icc 1 a,
        (Combinatorics.weightedDivisorSum α j : ℚ) *
          (weightedPartitionPoly α (a - j)).eval 3 := by
  have hterm :
      ∑ j ∈ Finset.Icc 1 a, (Nat.choose (a - j + 2) 2 : ℚ) ≤
        ∑ j ∈ Finset.Icc 1 a,
          (Combinatorics.weightedDivisorSum α j : ℚ) *
            (weightedPartitionPoly α (a - j)).eval 3 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hsig : (1 : ℚ) ≤ (Combinatorics.weightedDivisorSum α j : ℚ) := by
      exact_mod_cast one_le_weightedDivisorSum_set h1 hj1
    have hf : (Nat.choose (a - j + 2) 2 : ℚ) ≤ (weightedPartitionPoly α (a - j)).eval 3 :=
      eval_three_ge_choose h1 (a - j)
    have h0 : 0 ≤ (Nat.choose (a - j + 2) 2 : ℚ) := Nat.cast_nonneg _
    calc
      (Nat.choose (a - j + 2) 2 : ℚ) = 1 * (Nat.choose (a - j + 2) 2 : ℚ) := (one_mul _).symm
      _ ≤ (Combinatorics.weightedDivisorSum α j : ℚ) *
            (weightedPartitionPoly α (a - j)).eval 3 :=
        mul_le_mul hsig hf h0 (by positivity)
  have hbij :
      ∑ j ∈ Finset.Icc 1 a, (Nat.choose (a - j + 2) 2 : ℚ) =
        ∑ k ∈ Finset.range a, (Nat.choose (k + 2) 2 : ℚ) :=
    Finset.sum_bij (fun j _ ↦ a - j)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨a - k, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega), by
        rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, ← Nat.cast_sum, sum_choose_two_eq] at hterm
  exact hterm

private lemma sigma1_le_of_range (m : ℕ) (hm5 : 5 ≤ m) (hm28 : m ≤ 28) :
    ArithmeticFunction.sigma 1 m ≤
      if m ≤ 8 then 15 else if m ≤ 10 then 18 else if m ≤ 14 then 28 else
      if m ≤ 18 then 39 else if m ≤ 22 then 42 else 60 := by
  have hmem : ∀ d, d ∈ m.divisors ↔ 1 ≤ d ∧ d ≤ m ∧ d ∣ m := fun d ↦
    ⟨fun hd ↦ ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd),
      Nat.dvd_of_mem_divisors hd⟩,
    fun ⟨hd1, _, hdm⟩ ↦ Nat.mem_divisors.mpr ⟨hdm, by omega⟩⟩
  rw [ArithmeticFunction.sigma_apply]
  have hsub : m.divisors ⊆ (Finset.Icc 1 28).filter (fun d ↦ d ∣ m) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hd1 := (hmem d).mp hd
    exact ⟨⟨hd1.1, hd1.2.1.trans hm28⟩, hd1.2.2⟩
  have hle_sum : ∑ d ∈ m.divisors, d ^ 1 ≤ ∑ d ∈ (Finset.Icc 1 28).filter (fun d ↦ d ∣ m), d := by
    simpa only [pow_one] using Finset.sum_le_sum_of_subset (f := fun d ↦ d) hsub
  refine hle_sum.trans ?_
  interval_cases m <;> decide

private lemma exp_seven_gt_900 : (900 : ℝ) < Real.exp 7 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h7]
  have hpow : (2.7 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he (by norm_num) (by decide)
  have h27 : (900 : ℝ) < (2.7 : ℝ) ^ 7 := by norm_num
  linarith

private lemma log_thirty_lt : Real.log 30 < 7 / 2 := by
  have h1 : (30 : ℝ) ^ 2 < Real.exp 7 := by
    simpa [show (30 : ℝ) ^ 2 = 900 by norm_num] using exp_seven_gt_900
  have h2 : (30 : ℝ) < Real.exp (7 / 2) := by
    have hsq : Real.exp (7 / 2) ^ 2 = Real.exp 7 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (7 / 2)]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2

private lemma psi_set_pos_large {x : ℝ} (hx : 15 ≤ x) :
    0 < (x + 1) * (x + 2) - 4 * x * (1 + Real.log (2 * x)) := by
  have hlog : Real.log (2 * x) < 5 / 2 + x / 15 := by
    have hsplit : 2 * x = 30 * (x / 15) := by ring
    rw [hsplit, Real.log_mul (by norm_num) (by positivity)]
    have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < x / 15)
    linarith [log_thirty_lt]
  have hquad : 0 < (x + 1) * (x + 2) - 4 * x * (7 / 2 + x / 15) := by nlinarith
  nlinarith

private lemma exp_two_gt_6 : (6 : ℝ) < Real.exp 2 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  nlinarith

private lemma log_six_lt : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_two_gt_6

private lemma psi_set_deriv_pos {x : ℝ} (hx : 3 ≤ x) :
    0 < (x + 1) * (x + 2) - 2 * x * (1 + Real.log (2 * x)) := by
  have hlog : Real.log (2 * x) < 1 + x / 3 := by
    have hsplit : 2 * x = 6 * (x / 3) := by ring
    rw [hsplit, Real.log_mul (by norm_num) (by positivity)]
    have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < x / 3)
    linarith [log_six_lt]
  have hquad : 0 < (x + 1) * (x + 2) - 2 * x * (2 + x / 3) := by nlinarith
  nlinarith

/-! ### Explicit small-pair checks ($a, b \le 3$) and $3$-colored kernel inequalities -/

private lemma eval_set_poly_two {α : ℕ → ℕ} (h1 : α 1 = 1) (x : ℚ) :
    (weightedPartitionPoly α 2).eval x = x * (x + 1 + 2 * (α 2 : ℚ)) / 2 := by
  rw [weightedPartitionPoly_two, h1]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma eval_set_poly_three {α : ℕ → ℕ} (h1 : α 1 = 1) (x : ℚ) :
    (weightedPartitionPoly α 3).eval x =
      x * (x ^ 2 + 3 * (1 + 2 * (α 2 : ℚ)) * x + 2 * (1 + 3 * (α 3 : ℚ))) / 6 := by
  rw [weightedPartitionPoly_three, h1]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma set_small_pair_eval_three {α : ℕ → ℕ} (h1 : α 1 = 1)
    (hle : ∀ j, 1 ≤ j → α j ≤ 1) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha3 : a ≤ 3) (hb3 : b ≤ 3) (hab : 2 < a + b) :
    (weightedPartitionPoly α (a + b)).eval 3 <
      (weightedPartitionPoly α a).eval 3 * (weightedPartitionPoly α b).eval 3 := by
  have ha_step : ∀ n : ℕ, 1 ≤ n →
      (weightedPartitionPoly α n).eval 3 =
        (3 / (n : ℚ)) *
          ∑ j ∈ Finset.Icc 1 n,
            (Combinatorics.weightedDivisorSum α j : ℚ) *
              (weightedPartitionPoly α (n - j)).eval 3 := by
    intro n hn
    have hrec := congrArg (Polynomial.eval (3 : ℚ))
      (natCast_mul_weightedPartitionPoly_eq_sum_Icc α n)
    simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_C] at hrec
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_mul_eq_mul_div, eq_div_iff hn0, mul_comm _ (n : ℚ), hrec]
  have hf1 : (weightedPartitionPoly α 1).eval 3 = 3 := by
    simp [weightedPartitionPoly_one, h1]
  have hf2 : (weightedPartitionPoly α 2).eval 3 = 6 + 3 * (α 2 : ℚ) := by
    rw [eval_set_poly_two h1]; ring
  have hf3 : (weightedPartitionPoly α 3).eval 3 = 10 + 9 * (α 2 : ℚ) + 3 * (α 3 : ℚ) := by
    rw [eval_set_poly_three h1]; ring
  have hσ1 : Combinatorics.weightedDivisorSum α 1 = 1 := by
    rw [Combinatorics.weightedDivisorSum_one, h1]
  have hσ2 : Combinatorics.weightedDivisorSum α 2 = 1 + 2 * α 2 := by
    rw [Combinatorics.weightedDivisorSum_two, h1]
  have hσ3 : Combinatorics.weightedDivisorSum α 3 = 1 + 3 * α 3 := by
    rw [Combinatorics.weightedDivisorSum_def, Nat.Prime.divisors (by decide : Nat.Prime 3),
      Finset.sum_pair (by decide), one_mul, h1]
  have hσ4 : Combinatorics.weightedDivisorSum α 4 = 1 + 2 * α 2 + 4 * α 4 := by
    rw [Combinatorics.weightedDivisorSum_def, show (4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), one_mul, h1, add_assoc]
  have hσ5 : Combinatorics.weightedDivisorSum α 5 = 1 + 5 * α 5 := by
    rw [Combinatorics.weightedDivisorSum_def, Nat.Prime.divisors (by decide : Nat.Prime 5),
      Finset.sum_pair (by decide), one_mul, h1]
  have hσ6 : Combinatorics.weightedDivisorSum α 6 = 1 + 2 * α 2 + 3 * α 3 + 6 * α 6 := by
    rw [Combinatorics.weightedDivisorSum_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      one_mul, h1]
    ring
  have hf4 : (weightedPartitionPoly α 4).eval 3 =
      15 + 3 * (α 4 : ℚ) + 9 * (α 3 : ℚ) + 39 / 2 * (α 2 : ℚ) + 9 / 2 * (α 2 : ℚ) ^ 2 := by
    rw [ha_step 4 (by omega), show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (4 - 1 : ℕ) = 3 by decide, show (4 - 2 : ℕ) = 2 by decide,
      show (4 - 3 : ℕ) = 1 by decide, show (4 - 4 : ℕ) = 0 by decide,
      hσ1, hσ2, hσ3, hσ4, hf3, hf2, hf1]
    simp only [weightedPartitionPoly_zero, Polynomial.eval_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat]
    ring
  have hf5 : (weightedPartitionPoly α 5).eval 3 =
      21 + 3 * (α 5 : ℚ) + 9 * (α 4 : ℚ) + 18 * (α 3 : ℚ) + 69 / 2 * (α 2 : ℚ) +
        9 * (α 2 : ℚ) * (α 3 : ℚ) + 27 / 2 * (α 2 : ℚ) ^ 2 := by
    rw [ha_step 5 (by omega), show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), show (5 - 1 : ℕ) = 4 by decide,
      show (5 - 2 : ℕ) = 3 by decide, show (5 - 3 : ℕ) = 2 by decide,
      show (5 - 4 : ℕ) = 1 by decide, show (5 - 5 : ℕ) = 0 by decide,
      hσ1, hσ2, hσ3, hσ4, hσ5, hf4, hf3, hf2, hf1]
    simp only [weightedPartitionPoly_zero, Polynomial.eval_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat]
    ring
  have hf6 : (weightedPartitionPoly α 6).eval 3 =
      28 + 3 * (α 6 : ℚ) + 9 * (α 5 : ℚ) + 18 * (α 4 : ℚ) + 63 / 2 * (α 3 : ℚ) +
        9 / 2 * (α 3 : ℚ) ^ 2 + 55 * (α 2 : ℚ) + 9 * (α 2 : ℚ) * (α 4 : ℚ) +
        27 * (α 2 : ℚ) * (α 3 : ℚ) + 63 / 2 * (α 2 : ℚ) ^ 2 + 9 / 2 * (α 2 : ℚ) ^ 3 := by
    rw [ha_step 6 (by omega), show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (6 - 1 : ℕ) = 5 by decide, show (6 - 2 : ℕ) = 4 by decide,
      show (6 - 3 : ℕ) = 3 by decide, show (6 - 4 : ℕ) = 2 by decide,
      show (6 - 5 : ℕ) = 1 by decide, show (6 - 6 : ℕ) = 0 by decide,
      hσ1, hσ2, hσ3, hσ4, hσ5, hσ6, hf5, hf4, hf3, hf2, hf1]
    simp only [weightedPartitionPoly_zero, Polynomial.eval_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat]
    ring
  have h2le : (α 2 : ℚ) ≤ 1 := by exact_mod_cast hle 2 (by decide)
  have h3le : (α 3 : ℚ) ≤ 1 := by exact_mod_cast hle 3 (by decide)
  have h4le : (α 4 : ℚ) ≤ 1 := by exact_mod_cast hle 4 (by decide)
  have h5le : (α 5 : ℚ) ≤ 1 := by exact_mod_cast hle 5 (by decide)
  have h6le : (α 6 : ℚ) ≤ 1 := by exact_mod_cast hle 6 (by decide)
  have h20 : (0 : ℚ) ≤ (α 2 : ℚ) := Nat.cast_nonneg _
  have h30 : (0 : ℚ) ≤ (α 3 : ℚ) := Nat.cast_nonneg _
  have h40 : (0 : ℚ) ≤ (α 4 : ℚ) := Nat.cast_nonneg _
  have h50 : (0 : ℚ) ≤ (α 5 : ℚ) := Nat.cast_nonneg _
  have h60 : (0 : ℚ) ≤ (α 6 : ℚ) := Nat.cast_nonneg _
  interval_cases a <;> interval_cases b <;> try omega
  · rw [show 1 + 2 = 3 by decide, hf1, hf2, hf3]; nlinarith
  · rw [show 1 + 3 = 4 by decide, hf1, hf3, hf4]; nlinarith
  · rw [show 2 + 1 = 3 by decide, hf2, hf1, hf3]; nlinarith
  · rw [show 2 + 2 = 4 by decide, hf2, hf4]; nlinarith
  · rw [show 2 + 3 = 5 by decide, hf2, hf3, hf5]; nlinarith
  · rw [show 3 + 1 = 4 by decide, hf3, hf1, hf4]; nlinarith
  · rw [show 3 + 2 = 5 by decide, hf3, hf2, hf5]; nlinarith
  · rw [show 3 + 3 = 6 by decide, hf3, hf6]
    have h2cube : (α 2 : ℚ) ^ 3 ≤ 1 := by
      have : (α 2 : ℚ) ^ 2 ≤ 1 := pow_le_one₀ h20 h2le
      calc (α 2 : ℚ) ^ 3 = (α 2 : ℚ) ^ 2 * (α 2 : ℚ) := by ring
        _ ≤ 1 * 1 := mul_le_mul this h2le h20 zero_le_one
        _ = 1 := one_mul 1
    have h24 : (α 2 : ℚ) * (α 4 : ℚ) ≤ (α 2 : ℚ) :=
      mul_le_of_le_one_right h20 h4le
    have h2sq0 : 0 ≤ (α 2 : ℚ) ^ 2 := sq_nonneg _
    have h3sq0 : 0 ≤ (α 3 : ℚ) ^ 2 := sq_nonneg _
    have h230 : 0 ≤ (α 2 : ℚ) * (α 3 : ℚ) := mul_nonneg h20 h30
    linarith

private lemma set_inductive_step_three_large {α : ℕ → ℕ} (h1 : α 1 = 1)
    (hle : ∀ j, 1 ≤ j → α j ≤ 1) {a : ℕ} (ha15 : 15 ≤ a) {i : ℕ} (hi1 : 1 ≤ i) (hia : i ≤ a) :
    (a : ℚ) * (Combinatorics.weightedDivisorSum α (a + i) : ℚ) ≤
      3 * ∑ j ∈ Finset.Icc 1 a,
        (Combinatorics.weightedDivisorSum α j : ℚ) *
          (weightedPartitionPoly α (a - j)).eval 3 := by
  have hkappa := kappa_three_ge_choose h1 a
  have hsig_q :
      (Combinatorics.weightedDivisorSum α (a + i) : ℚ) ≤
        (ArithmeticFunction.sigma 1 (a + i) : ℚ) := by
    exact_mod_cast weightedDivisorSum_le_sigma_one hle (a + i)
  have hsig_real :
      (ArithmeticFunction.sigma 1 (a + i) : ℝ) ≤ (2 * a : ℝ) * (1 + Real.log (2 * a)) := by
    have hbd := sigma_one_le_mul_one_add_log (by omega : 1 ≤ a + i)
    have h1_le : (1 : ℝ) ≤ ((a + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + i)
    have hpos : (0 : ℝ) < ((a + i : ℕ) : ℝ) := by positivity
    have hle2 : ((a + i : ℕ) : ℝ) ≤ (2 * a : ℝ) := by exact_mod_cast (by omega : a + i ≤ 2 * a)
    have hlog_le : Real.log ((a + i : ℕ) : ℝ) ≤ Real.log (2 * (a : ℝ)) :=
      Real.log_le_log hpos hle2
    have hlog_nonneg : 0 ≤ 1 + Real.log ((a + i : ℕ) : ℝ) := by
      linarith [Real.log_nonneg h1_le]
    calc
      (ArithmeticFunction.sigma 1 (a + i) : ℝ)
          ≤ ((a + i : ℕ) : ℝ) * (1 + Real.log ((a + i : ℕ) : ℝ)) := hbd
      _ ≤ (2 * (a : ℝ)) * (1 + Real.log (2 * (a : ℝ))) :=
          mul_le_mul hle2 (by linarith) hlog_nonneg (by positivity)
  have hpsi := psi_set_pos_large (by exact_mod_cast ha15 : (15 : ℝ) ≤ (a : ℝ))
  have hchoose_real :
      (a : ℝ) * ((2 * (a : ℝ)) * (1 + Real.log (2 * (a : ℝ)))) ≤
        3 * (Nat.choose (a + 2) 3 : ℝ) := by
    have hc : (3 : ℝ) * (Nat.choose (a + 2) 3 : ℝ) =
        (a : ℝ) * ((a : ℝ) + 1) * ((a : ℝ) + 2) / 2 := by
      have hnat : 6 * Nat.choose (a + 2) 3 = a * (a + 1) * (a + 2) := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (a + 2) 3
        rw [show (3 : ℕ).factorial = 6 by decide, Nat.descFactorial_succ,
          Nat.descFactorial_succ, Nat.descFactorial_one,
          show a + 2 - 2 = a by omega, show a + 2 - 1 = a + 1 by omega] at h1
        nlinarith
      have hq : (6 : ℝ) * (Nat.choose (a + 2) 3 : ℝ) =
          (a : ℝ) * ((a : ℝ) + 1) * ((a : ℝ) + 2) := by exact_mod_cast hnat
      linarith
    rw [hc]
    nlinarith
  have hq_ineq : (a : ℚ) * (ArithmeticFunction.sigma 1 (a + i) : ℚ) ≤
      3 * (Nat.choose (a + 2) 3 : ℚ) := by
    have hr : ((a : ℚ) * (ArithmeticFunction.sigma 1 (a + i) : ℚ) : ℝ) ≤
        (3 * (Nat.choose (a + 2) 3 : ℚ) : ℝ) := by
      have hmul : (a : ℝ) * (ArithmeticFunction.sigma 1 (a + i) : ℝ) ≤
          (a : ℝ) * ((2 * (a : ℝ)) * (1 + Real.log (2 * (a : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsig_real (Nat.cast_nonneg a)
      push_cast; linarith
    exact_mod_cast hr
  calc
    (a : ℚ) * (Combinatorics.weightedDivisorSum α (a + i) : ℚ)
        ≤ (a : ℚ) * (ArithmeticFunction.sigma 1 (a + i) : ℚ) :=
          mul_le_mul_of_nonneg_left hsig_q (Nat.cast_nonneg a)
    _ ≤ 3 * (Nat.choose (a + 2) 3 : ℚ) := hq_ineq
    _ ≤ 3 * ∑ j ∈ Finset.Icc 1 a,
          (Combinatorics.weightedDivisorSum α j : ℚ) *
            (weightedPartitionPoly α (a - j)).eval 3 := by linarith

private lemma set_inductive_step_three_small {α : ℕ → ℕ} (h1 : α 1 = 1)
    (hle : ∀ j, 1 ≤ j → α j ≤ 1) {a : ℕ} (ha4 : 4 ≤ a) (ha14 : a ≤ 14)
    {i : ℕ} (hi1 : 1 ≤ i) (hia : i ≤ a) :
    (a : ℚ) * (Combinatorics.weightedDivisorSum α (a + i) : ℚ) ≤
      3 * ∑ j ∈ Finset.Icc 1 a,
        (Combinatorics.weightedDivisorSum α j : ℚ) *
          (weightedPartitionPoly α (a - j)).eval 3 := by
  have hkappa := kappa_three_ge_choose h1 a
  have hsig_q :
      (Combinatorics.weightedDivisorSum α (a + i) : ℚ) ≤
        (ArithmeticFunction.sigma 1 (a + i) : ℚ) := by
    exact_mod_cast weightedDivisorSum_le_sigma_one hle (a + i)
  have hbd := sigma1_le_of_range (a + i) (by omega) (by omega)
  have hsig_nat : a * ArithmeticFunction.sigma 1 (a + i) ≤ 3 * Nat.choose (a + 2) 3 := by
    interval_cases a
    · have : ArithmeticFunction.sigma 1 (4 + i) ≤ 15 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (4 + 2) 3 = 20 by decide]
    · have : ArithmeticFunction.sigma 1 (5 + i) ≤ 18 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (5 + 2) 3 = 35 by decide]
    · have : ArithmeticFunction.sigma 1 (6 + i) ≤ 28 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (6 + 2) 3 = 56 by decide]
    · have : ArithmeticFunction.sigma 1 (7 + i) ≤ 28 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (7 + 2) 3 = 84 by decide]
    · have : ArithmeticFunction.sigma 1 (8 + i) ≤ 39 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (8 + 2) 3 = 120 by decide]
    · have : ArithmeticFunction.sigma 1 (9 + i) ≤ 39 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (9 + 2) 3 = 165 by decide]
    · have : ArithmeticFunction.sigma 1 (10 + i) ≤ 42 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (10 + 2) 3 = 220 by decide]
    · have : ArithmeticFunction.sigma 1 (11 + i) ≤ 42 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (11 + 2) 3 = 286 by decide]
    · have : ArithmeticFunction.sigma 1 (12 + i) ≤ 60 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (12 + 2) 3 = 364 by decide]
    · have : ArithmeticFunction.sigma 1 (13 + i) ≤ 60 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (13 + 2) 3 = 455 by decide]
    · have : ArithmeticFunction.sigma 1 (14 + i) ≤ 60 := by split_ifs at hbd <;> omega
      nlinarith [show Nat.choose (14 + 2) 3 = 560 by decide]
  have hq : (a : ℚ) * (ArithmeticFunction.sigma 1 (a + i) : ℚ) ≤
      3 * (Nat.choose (a + 2) 3 : ℚ) := by exact_mod_cast hsig_nat
  calc
    (a : ℚ) * (Combinatorics.weightedDivisorSum α (a + i) : ℚ)
        ≤ (a : ℚ) * (ArithmeticFunction.sigma 1 (a + i) : ℚ) :=
          mul_le_mul_of_nonneg_left hsig_q (Nat.cast_nonneg a)
    _ ≤ 3 * (Nat.choose (a + 2) 3 : ℚ) := hq
    _ ≤ 3 * ∑ j ∈ Finset.Icc 1 a,
          (Combinatorics.weightedDivisorSum α j : ℚ) *
            (weightedPartitionPoly α (a - j)).eval 3 := by linarith

private lemma alg_clear_mul_step (c fu fv κ S u v : ℚ) (hu : u ≠ 0) (huv : u + v ≠ 0)
    (hfu : fu = (c / u) * κ) :
    fu * fv - (c / (u + v)) * (κ * fv + S) =
      (c / (u * (u + v))) * (v * κ * fv - u * S) := by
  rw [hfu]
  field_simp
  ring

private lemma set_eval_three_step_of_bound {f3 σ : ℕ → ℚ} (hf_nonneg : ∀ m, 0 ≤ f3 m)
    (hrec : ∀ n, 1 ≤ n → f3 n = (3 / (n : ℚ)) * ∑ j ∈ Finset.Icc 1 n, σ j * f3 (n - j))
    (hσ1 : ∀ j, 1 ≤ j → (1 : ℚ) ≤ σ j) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h_ih : ∀ j ∈ Finset.Icc 1 u, f3 (u + v - j) ≤ f3 (u - j) * f3 v)
    (h_ih1 : f3 (u + v - 1) < f3 (u - 1) * f3 v)
    (hκ_bd : ∀ i, 1 ≤ i → i ≤ v →
      (u : ℚ) * σ (u + i) ≤ 3 * ∑ j ∈ Finset.Icc 1 u, σ j * f3 (u - j)) :
    f3 (u + v) < f3 u * f3 v := by
  have hsplit :
      (∑ j ∈ Finset.Icc 1 (u + v), σ j * f3 (u + v - j)) =
        (∑ j ∈ Finset.Icc 1 u, σ j * f3 (u + v - j)) +
          ∑ i ∈ Finset.Icc 1 v, σ (u + i) * f3 (v - i) := by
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
      (∑ j ∈ Finset.Icc 1 u, σ j * f3 (u + v - j)) <
        ∑ j ∈ Finset.Icc 1 u, σ j * (f3 (u - j) * f3 v) := by
    refine Finset.sum_lt_sum (fun j hj ↦ ?_)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hu⟩, ?_⟩
    · have hj_mem := Finset.mem_Icc.mp hj
      have hσ_nonneg : 0 ≤ σ j := le_trans zero_le_one (hσ1 j hj_mem.1)
      exact mul_le_mul_of_nonneg_left (h_ih j hj) hσ_nonneg
    · have hσ1_pos : 0 < σ 1 := lt_of_lt_of_le zero_lt_one (hσ1 1 le_rfl)
      exact mul_lt_mul_of_pos_left h_ih1 hσ1_pos
  set κ : ℚ := ∑ j ∈ Finset.Icc 1 u, σ j * f3 (u - j)
  set S : ℚ := ∑ i ∈ Finset.Icc 1 v, σ (u + i) * f3 (v - i)
  have hdiff_nonneg :
      (3 / ((u + v : ℕ) : ℚ)) *
          ((∑ j ∈ Finset.Icc 1 u, σ j * (f3 (u - j) * f3 v)) + S) ≤
        f3 u * f3 v := by
    have hfu : f3 u = (3 / (u : ℚ)) * κ := hrec u hu
    have hfv : f3 v = (3 / (v : ℚ)) * ∑ i ∈ Finset.Icc 1 v, σ i * f3 (v - i) := hrec v hv
    have hmul_sum : ∑ j ∈ Finset.Icc 1 u, σ j * (f3 (u - j) * f3 v) = κ * f3 v := by
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
    rw [hmul_sum, ← sub_nonneg]
    have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huv0 : (u : ℚ) + (v : ℚ) ≠ 0 := by
      rw [← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (by omega)
    have hclear := alg_clear_mul_step 3 (f3 u) (f3 v) κ S (u : ℚ) (v : ℚ) hu0 huv0 hfu
    rw [← Nat.cast_add] at hclear
    have hκ_v :
        (v : ℚ) * κ * f3 v - (u : ℚ) * S =
          ∑ i ∈ Finset.Icc 1 v, (3 * κ * σ i - (u : ℚ) * σ (u + i)) * f3 (v - i) := by
      have hv_mul : (v : ℚ) * f3 v = 3 * ∑ i ∈ Finset.Icc 1 v, σ i * f3 (v - i) := by
        have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hfv, ← mul_assoc, mul_div_cancel₀ _ hv0]
      have h1v : (v : ℚ) * κ * f3 v = ∑ i ∈ Finset.Icc 1 v, (3 * κ * σ i) * f3 (v - i) := by
        calc
          (v : ℚ) * κ * f3 v = (3 * κ) * ∑ i ∈ Finset.Icc 1 v, σ i * f3 (v - i) := by
            rw [mul_right_comm, hv_mul]; ring
          _ = ∑ i ∈ Finset.Icc 1 v, (3 * κ * σ i) * f3 (v - i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2v : (u : ℚ) * S = ∑ i ∈ Finset.Icc 1 v, ((u : ℚ) * σ (u + i)) * f3 (v - i) := by
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1v, h2v, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hclear, hκ_v]
    have hpre : 0 < 3 / ((u : ℚ) * ((u + v : ℕ) : ℚ)) :=
      div_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr (by omega)))
    refine mul_nonneg hpre.le (Finset.sum_nonneg fun i hi ↦ ?_)
    have hi_mem := Finset.mem_Icc.mp hi
    have hκ_nonneg : 0 ≤ κ := Finset.sum_nonneg fun j hj ↦
      mul_nonneg (le_trans zero_le_one (hσ1 j (Finset.mem_Icc.mp hj).1)) (hf_nonneg _)
    have h1_mul : 3 * κ ≤ 3 * κ * σ i :=
      le_mul_of_one_le_right (mul_nonneg (by norm_num) hκ_nonneg) (hσ1 i hi_mem.1)
    have hstep : (u : ℚ) * σ (u + i) ≤ 3 * κ := hκ_bd i hi_mem.1 hi_mem.2
    exact mul_nonneg (sub_nonneg.mpr (hstep.trans h1_mul)) (hf_nonneg _)
  have hpos_coeff : 0 < 3 / ((u + v : ℕ) : ℚ) :=
    div_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hstrict :
      (3 / ((u + v : ℕ) : ℚ)) * ((∑ j ∈ Finset.Icc 1 u, σ j * f3 (u + v - j)) + S) <
        (3 / ((u + v : ℕ) : ℚ)) *
          ((∑ j ∈ Finset.Icc 1 u, σ j * (f3 (u - j) * f3 v)) + S) :=
    mul_lt_mul_of_pos_left (add_lt_add_left h_ih_sum S) hpos_coeff
  rw [hrec (u + v) (by omega), hsplit]
  exact hstrict.trans_le hdiff_nonneg

private lemma eval_three_rec {α : ℕ → ℕ} (n : ℕ) (hn : 1 ≤ n) :
    (weightedPartitionPoly α n).eval 3 =
      (3 / (n : ℚ)) *
        ∑ j ∈ Finset.Icc 1 n,
          (Combinatorics.weightedDivisorSum α j : ℚ) *
            (weightedPartitionPoly α (n - j)).eval 3 := by
  have h := congrArg (Polynomial.eval (3 : ℚ))
    (natCast_mul_weightedPartitionPoly_eq_sum_Icc α n)
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_C] at h
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_eq_mul_div, eq_div_iff hn0, mul_comm _ (n : ℚ), h]

/-- For every set $A \subseteq \mathbb{N}$ with $1 \in A$ (modeled via $\alpha(1) = 1$ and
$\alpha(j) \le 1$), $f_{A, a}(3) f_{A, b}(3) > f_{A, a+b}(3)$ holds for all $1 \le a, b \le 14$
with $a + b > 2$. -/
theorem lemma1_small_cases {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha14 : a ≤ 14) (hb14 : b ≤ 14) (hab : 2 < a + b) :
    (weightedPartitionPoly α (a + b)).eval 3 <
      (weightedPartitionPoly α a).eval 3 * (weightedPartitionPoly α b).eval 3 := by
  have aux : ∀ s, s ≤ 28 → ∀ u v : ℕ, u + v = s →
      1 ≤ u → 1 ≤ v → u ≤ 14 → v ≤ 14 → 2 < u + v →
        (weightedPartitionPoly α (u + v)).eval 3 <
          (weightedPartitionPoly α u).eval 3 * (weightedPartitionPoly α v).eval 3 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs28 u v huv hu hv hu14 hv14 huv2
      have hstep_ordered :
          ∀ p q : ℕ, p + q = s → 1 ≤ p → 1 ≤ q → p ≤ 14 → q ≤ 14 → q ≤ p → 2 < p + q →
            (weightedPartitionPoly α (p + q)).eval 3 <
              (weightedPartitionPoly α p).eval 3 * (weightedPartitionPoly α q).eval 3 := by
        intro p q hpq hp hq hp14 hq14 hqp hpq2
        by_cases hp3 : p ≤ 3
        · exact set_small_pair_eval_three h1 hle hp hq hp3 (by omega) hpq2
        · have hp4 : 4 ≤ p := by omega
          refine set_eval_three_step_of_bound
            (f3 := fun m ↦ (weightedPartitionPoly α m).eval 3)
            (σ := fun j ↦ (Combinatorics.weightedDivisorSum α j : ℚ))
            (fun m ↦ weightedPartitionPoly_eval_nonneg α (by norm_num) m)
            eval_three_rec
            (fun j hj ↦ by exact_mod_cast one_le_weightedDivisorSum_set h1 hj)
            hp hq ?_ ?_ (fun i hi1 hiq ↦
              set_inductive_step_three_small h1 hle hp4 hp14 hi1 (by omega))
          · intro j hj
            have hj_mem := Finset.mem_Icc.mp hj
            by_cases hjp : j = p
            · subst hjp; simp
            · by_cases h11 : j = p - 1 ∧ q = 1
              · obtain ⟨rfl, rfl⟩ := h11
                have hf1 : (weightedPartitionPoly α 1).eval 3 = 3 := by
                  simp [weightedPartitionPoly_one, h1]
                have hf2 : (weightedPartitionPoly α 2).eval 3 = 6 + 3 * (α 2 : ℚ) := by
                  rw [eval_set_poly_two h1]; ring
                have h2le : (α 2 : ℚ) ≤ 1 := by exact_mod_cast hle 2 (by decide)
                rw [show p - (p - 1) = 1 by omega, show p + 1 - (p - 1) = 2 by omega, hf1, hf2]
                linarith
              · have hlt := ih (p - j + q) (by omega) (by omega) (p - j) q rfl
                  (by omega) hq (by omega) hq14 (by omega)
                rw [show p - j + q = p + q - j by omega] at hlt
                exact hlt.le
          · have hlt := ih (p - 1 + q) (by omega) (by omega) (p - 1) q rfl
              (by omega) hq (by omega) hq14 (by omega)
            rwa [show p - 1 + q = p + q - 1 by omega] at hlt
      by_cases hvu : v ≤ u
      · exact hstep_ordered u v huv hu hv hu14 hv14 hvu huv2
      · rw [add_comm, mul_comm]
        exact hstep_ordered v u (by omega) hv hu hv14 hu14 (by omega) (by omega)
  exact aux (a + b) (by omega) a b rfl ha hb ha14 hb14 hab

private lemma thm2_1_strong_aux {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ 1) :
    ∀ s a b : ℕ, a + b = s → 1 ≤ a → 1 ≤ b → 2 < a + b →
      (weightedPartitionPoly α (a + b)).eval 3 <
        (weightedPartitionPoly α a).eval 3 * (weightedPartitionPoly α b).eval 3 := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs ha hb hab
    have hstep_ordered :
        ∀ u v : ℕ, u + v = s → 1 ≤ u → 1 ≤ v → v ≤ u → 2 < u + v →
          (weightedPartitionPoly α (u + v)).eval 3 <
            (weightedPartitionPoly α u).eval 3 * (weightedPartitionPoly α v).eval 3 := by
      intro u v huv hu hv hvu huv2
      by_cases hu14 : u ≤ 14
      · exact lemma1_small_cases h1 hle hu hv hu14 (by omega) huv2
      · have hu15 : 15 ≤ u := by omega
        refine set_eval_three_step_of_bound
          (f3 := fun m ↦ (weightedPartitionPoly α m).eval 3)
          (σ := fun j ↦ (Combinatorics.weightedDivisorSum α j : ℚ))
          (fun m ↦ weightedPartitionPoly_eval_nonneg α (by norm_num) m)
          eval_three_rec
          (fun j hj ↦ by exact_mod_cast one_le_weightedDivisorSum_set h1 hj)
          hu hv ?_ ?_ (fun i hi1 hiv ↦
            set_inductive_step_three_large h1 hle hu15 hi1 (by omega))
        · intro j hj
          have hj_mem := Finset.mem_Icc.mp hj
          by_cases hju : j = u
          · subst hju; simp
          · by_cases h11 : j = u - 1 ∧ v = 1
            · obtain ⟨rfl, rfl⟩ := h11
              have hf1 : (weightedPartitionPoly α 1).eval 3 = 3 := by
                simp [weightedPartitionPoly_one, h1]
              have hf2 : (weightedPartitionPoly α 2).eval 3 = 6 + 3 * (α 2 : ℚ) := by
                rw [eval_set_poly_two h1]; ring
              have h2le : (α 2 : ℚ) ≤ 1 := by exact_mod_cast hle 2 (by decide)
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

/-- The $3$-colored Bessenrodt--Ono inequality for any set $A \subseteq \mathbb{N}$ with
$1 \in A$ (modeled by $\alpha : \mathbb{N} \to \mathbb{N}$ with $\alpha(1) = 1$ and
$\alpha(j) \le 1$):
- $f_{A, a}(3) f_{A, b}(3) > f_{A, a+b}(3)$ for all $a, b \ge 1$ with $(a, b) \ne (1, 1)$;
- $f_{A, 1}(3)^2 \ge f_{A, 2}(3)$, with equality whenever $2 \in A$ ($\alpha(2) = 1$). -/
theorem thm2_1 {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ 1) :
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (a, b) ≠ (1, 1) →
      (weightedPartitionPoly α (a + b)).eval 3 <
        (weightedPartitionPoly α a).eval 3 * (weightedPartitionPoly α b).eval 3) ∧
      ((weightedPartitionPoly α 2).eval 3 ≤
          (weightedPartitionPoly α 1).eval 3 * (weightedPartitionPoly α 1).eval 3 ∧
        (α 2 = 1 →
          (weightedPartitionPoly α 1).eval 3 * (weightedPartitionPoly α 1).eval 3 =
            (weightedPartitionPoly α 2).eval 3)) := by
  refine ⟨fun {a b} ha hb hne ↦ ?_, ?_⟩
  · have hab : 2 < a + b := by
      rcases Nat.eq_or_lt_of_le ha with rfl | ha1
      · rcases Nat.eq_or_lt_of_le hb with rfl | hb1
        · exact absurd rfl hne
        · omega
      · omega
    exact thm2_1_strong_aux h1 hle (a + b) a b rfl ha hb hab
  · have hf1 : (weightedPartitionPoly α 1).eval 3 = 3 := by
      simp [weightedPartitionPoly_one, h1]
    have hf2 : (weightedPartitionPoly α 2).eval 3 = 6 + 3 * (α 2 : ℚ) := by
      rw [eval_set_poly_two h1]; ring
    have h2le : (α 2 : ℚ) ≤ 1 := by exact_mod_cast hle 2 (by decide)
    refine ⟨by rw [hf1, hf2]; linarith, fun h2 ↦ ?_⟩
    rw [hf1, hf2, h2]; norm_num

/-- For any multiset $B$ with $1 \in B$ and $\mu(j) = 3$ for every $j \in B$ (modeled as
$j \mapsto 3\,\alpha(j)$ with $\alpha(1) = 1$, $\alpha(j) \le 1$), $p_B(a) p_B(b) > p_B(a + b)$
holds for all $a, b \ge 1$ except $(a, b) = (1, 1)$ when $2 \in B$. -/
theorem cor3_5 {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : (a, b) ≠ (1, 1) ∨ α 2 = 0) :
    Combinatorics.weightedPartitionCount (fun j ↦ 3 * α j) (a + b) <
      Combinatorics.weightedPartitionCount (fun j ↦ 3 * α j) a *
        Combinatorics.weightedPartitionCount (fun j ↦ 3 * α j) b := by
  have hlt_q :
      (weightedPartitionPoly α (a + b)).eval 3 <
        (weightedPartitionPoly α a).eval 3 * (weightedPartitionPoly α b).eval 3 := by
    rcases hne with hne_pair | h2zero
    · exact (thm2_1 h1 hle).1 ha hb hne_pair
    · by_cases hpair : (a, b) = (1, 1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hf1 : (weightedPartitionPoly α 1).eval 3 = 3 := by
          simp [weightedPartitionPoly_one, h1]
        have hf2 : (weightedPartitionPoly α 2).eval 3 = 6 + 3 * (α 2 : ℚ) := by
          rw [eval_set_poly_two h1]; ring
        rw [show (1 : ℕ) + 1 = 2 by decide, hf1, hf2, h2zero]; norm_num
      · exact (thm2_1 h1 hle).1 ha hb hpair
  have heval : ∀ n, (weightedPartitionPoly α n).eval 3 =
      (Combinatorics.weightedPartitionCount (fun j ↦ 3 * α j) n : ℚ) := fun n ↦
    weightedPartitionPoly_eval_natCast α 3 n
  rw [heval (a + b), heval a, heval b] at hlt_q
  exact_mod_cast hlt_q

/-! ### Main theorem for sets: `th_set` ($x \ge 3$) and corollaries -/

private lemma aeval_set_poly_ge_choose_three {α : ℕ → ℕ} (h1 : α 1 = 1) {a : ℕ} (ha : 1 ≤ a)
    {x : ℝ} (hx : 3 ≤ x) :
    ((a : ℝ) + 1) * ((a : ℝ) + 2) / (2 * (a : ℝ)) ≤
      (1 / (a : ℝ)) * Polynomial.aeval x (weightedPartitionPoly α a) := by
  have hle := lemma0_le (β := α) (by omega) (by linarith) a
  have hmono : Polynomial.aeval (3 : ℝ) (weightedPartitionPoly singletonOne a) ≤
      Polynomial.aeval x (weightedPartitionPoly singletonOne a) := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [Polynomial.coeff_map, eq_ratCast]
    have hc : (0 : ℝ) ≤ ((weightedPartitionPoly singletonOne a).coeff k : ℝ) := by
      exact_mod_cast weightedPartitionPoly_coeff_nonneg singletonOne a k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx k) hc
  have hsing3 :
      Polynomial.aeval (3 : ℝ) (weightedPartitionPoly singletonOne a) =
        (Nat.choose (a + 2) 2 : ℝ) := by
    rw [lemma0_eq_choose (R := ℝ) 3 a, show (3 : ℝ) + (a : ℝ) - 1 = ((a + 2 : ℕ) : ℝ) by
      push_cast; ring, Ring.choose_natCast, Nat.choose_symm_add]
  have hchoose_nat : 2 * Nat.choose (a + 2) 2 = (a + 2) * (a + 1) := by
    rw [Nat.choose_two_right, show a + 2 - 1 = a + 1 by omega]
    have hmul := (Nat.even_mul_succ_self (a + 1)).two_dvd
    rw [mul_comm (a + 1) (a + 1 + 1), show a + 1 + 1 = a + 2 by omega] at hmul
    exact Nat.mul_div_cancel' hmul
  have hchoose_real : (Nat.choose (a + 2) 2 : ℝ) = ((a : ℝ) + 1) * ((a : ℝ) + 2) / 2 := by
    have hq : (2 : ℝ) * (Nat.choose (a + 2) 2 : ℝ) = ((a : ℝ) + 2) * ((a : ℝ) + 1) := by
      exact_mod_cast hchoose_nat
    linarith
  have hbound :
      ((a : ℝ) + 1) * ((a : ℝ) + 2) / 2 ≤ Polynomial.aeval x (weightedPartitionPoly α a) :=
    hchoose_real ▸ hsing3 ▸ hmono.trans hle
  calc
    ((a : ℝ) + 1) * ((a : ℝ) + 2) / (2 * (a : ℝ))
        = (1 / (a : ℝ)) * (((a : ℝ) + 1) * ((a : ℝ) + 2) / 2) := by
          field_simp
    _ ≤ (1 / (a : ℝ)) * Polynomial.aeval x (weightedPartitionPoly α a) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)

private lemma set_deriv_term_nonneg {α : ℕ → ℕ} (h1 : α 1 = 1)
    (hle : ∀ j, 1 ≤ j → α j ≤ 1) {a j : ℕ} (ha : 2 ≤ a) (hj1 : 1 ≤ j) (hja : j ≤ a)
    {x : ℝ} (hx : 3 ≤ x) :
    0 ≤ (Combinatorics.weightedDivisorSum α j : ℝ) / (j : ℝ) *
        Polynomial.aeval x (weightedPartitionPoly α a) -
      (Combinatorics.weightedDivisorSum α (a + j) : ℝ) / ((a + j : ℕ) : ℝ) := by
  have hσj : (1 : ℝ) ≤ (Combinatorics.weightedDivisorSum α j : ℝ) := by
    have h1j : 1 ≤ Combinatorics.weightedDivisorSum α j := one_le_weightedDivisorSum_set h1 hj1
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
        1 + Real.log (2 * (a : ℝ)) := by
    have hsig_le :
        (Combinatorics.weightedDivisorSum α (a + j) : ℝ) ≤
          (ArithmeticFunction.sigma 1 (a + j) : ℝ) := by
      exact_mod_cast weightedDivisorSum_le_sigma_one hle (a + j)
    have hlog := sigma_one_le_mul_one_add_log (by omega : 1 ≤ a + j)
    have haj_pos : (0 : ℝ) < ((a + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + j)
    have hle_2a : ((a + j : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : a + j ≤ 2 * a)
    have hdiv : (ArithmeticFunction.sigma 1 (a + j) : ℝ) / ((a + j : ℕ) : ℝ) ≤
        1 + Real.log ((a + j : ℕ) : ℝ) := by
      rw [div_le_iff₀ haj_pos]; linarith
    have hlog_le : Real.log ((a + j : ℕ) : ℝ) ≤ Real.log (2 * (a : ℝ)) :=
      Real.log_le_log haj_pos hle_2a
    have hdiv_le :
        (Combinatorics.weightedDivisorSum α (a + j) : ℝ) / ((a + j : ℕ) : ℝ) ≤
          (ArithmeticFunction.sigma 1 (a + j) : ℝ) / ((a + j : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hsig_le haj_pos.le
    linarith
  have hchoose := aeval_set_poly_ge_choose_three h1 (by omega : 1 ≤ a) hx
  have ha3 : (3 : ℝ) ≤ (a : ℝ) ∨ a = 2 := by
    rcases Nat.eq_or_lt_of_le ha with rfl | ha3
    · exact Or.inr rfl
    · exact Or.inl (by exact_mod_cast ha3)
  have hmid : 1 + Real.log (2 * (a : ℝ)) ≤ ((a : ℝ) + 1) * ((a : ℝ) + 2) / (2 * (a : ℝ)) := by
    rcases ha3 with ha_ge3 | rfl
    · have hpsi := psi_set_deriv_pos ha_ge3
      rw [le_div_iff₀ (by positivity : 0 < 2 * (a : ℝ))]
      linarith
    · have hlog4 : Real.log 4 < 2 := by
        have h4 : (4 : ℝ) ≤ 6 := by norm_num
        exact lt_of_le_of_lt (Real.log_le_log (by norm_num) h4) log_six_lt
      norm_num
      linarith
  linarith

private lemma aeval_set_poly_two {α : ℕ → ℕ} (h1 : α 1 = 1) (x : ℝ) :
    Polynomial.aeval x (weightedPartitionPoly α 2) =
      x * (x + 1 + 2 * (α 2 : ℝ)) / 2 := by
  have h := weightedPartitionPoly_two α
  simp only [h1, Polynomial.smul_eq_C_mul] at h
  have he := congrArg (Polynomial.aeval x) h
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast] at he
  rw [he]
  push_cast
  ring

private lemma aeval_set_poly_three {α : ℕ → ℕ} (h1 : α 1 = 1) (x : ℝ) :
    Polynomial.aeval x (weightedPartitionPoly α 3) =
      x * (x ^ 2 + 3 * (1 + 2 * (α 2 : ℝ)) * x + 2 * (1 + 3 * (α 3 : ℝ))) / 6 := by
  have h := weightedPartitionPoly_three α
  simp only [h1, Polynomial.smul_eq_C_mul] at h
  have he := congrArg (Polynomial.aeval x) h
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast] at he
  rw [he]
  push_cast
  ring

private lemma th_set_strong_aux {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ 1) :
    ∀ s a b : ℕ, a + b = s → 1 ≤ a → 1 ≤ b → 2 < a + b →
      ∀ x : ℝ, 3 ≤ x →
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
        have h3le : (α 3 : ℝ) ≤ 1 := by exact_mod_cast hle 3 (by decide)
        rw [hf1, aeval_set_poly_two h1, aeval_set_poly_three h1]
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
        have h3 : 0 < Polynomial.aeval (3 : ℝ) P := by
          have hq := thm2_1_strong_aux h1 hle s u v huv hu hv huv2
          have hr : (((weightedPartitionPoly α (u + v)).eval 3 : ℚ) : ℝ) <
              (((weightedPartitionPoly α u).eval 3 *
                (weightedPartitionPoly α v).eval 3 : ℚ) : ℝ) := by
            exact_mod_cast hq
          have hP : Polynomial.aeval (3 : ℝ) P =
              (((weightedPartitionPoly α u).eval 3 *
                (weightedPartitionPoly α v).eval 3 : ℚ) : ℝ) -
                (((weightedPartitionPoly α (u + v)).eval 3 : ℚ) : ℝ) := by
            simp only [P, map_sub, map_mul, show (3 : ℝ) = ((3 : ℚ) : ℝ) by norm_num,
              aeval_ratCast_eq]
            push_cast; rfl
          linarith
        have hderiv : ∀ y : ℝ, 3 ≤ y → 0 < Polynomial.aeval y (Polynomial.derivative P) := by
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
                    simpa [f] using aeval_set_poly_two h1 y
                  have h2le : (α 2 : ℝ) ≤ 1 := by exact_mod_cast hle 2 (by decide)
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
              (set_deriv_term_nonneg h1 hle hu_ge2 hj_mem.1 (by omega) hy)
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
        have hmono : StrictMonoOn (fun y : ℝ ↦ Polynomial.aeval y P) (Set.Ici 3) := by
          refine strictMonoOn_of_deriv_pos (convex_Ici 3)
            (fun y _ ↦ (Polynomial.differentiable_aeval P y).continuousAt.continuousWithinAt)
            fun y hy ↦ ?_
          rw [Polynomial.deriv_aeval]
          exact hderiv y (Set.mem_Ici.mp (interior_subset hy))
        have hx_ge : Polynomial.aeval (3 : ℝ) P ≤ Polynomial.aeval x P := by
          rcases eq_or_lt_of_le hx with rfl | hgt
          · exact le_rfl
          · exact (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hgt).le
        have hx_pos : 0 < Polynomial.aeval x P := lt_of_lt_of_le h3 hx_ge
        simpa [P, map_sub, map_mul] using hx_pos
    by_cases hab_ord : b ≤ a
    · exact hstep_ordered a b hs ha hb hab_ord hab
    · rw [add_comm, mul_comm]
      exact hstep_ordered b a (by omega) hb ha (by omega) (by omega)

/-- For any set $A \subseteq \mathbb{N}$ with $1 \in A$ (modeled by $\alpha : \mathbb{N} \to
\mathbb{N}$ with $\alpha(1) = 1$ and $\alpha(j) \le 1$):
1. $f_{A, a}(x) f_{A, b}(x) > f_{A, a+b}(x)$ for all $x \ge 3$ and $a, b \ge 1$ with
   $(a, b) \ne (1, 1)$;
2. $f_{A, 1}(3)^2 \ge f_{A, 2}(3)$, with equality whenever $2 \in A$ ($\alpha(2) = 1$);
3. $f_{A, 1}(x)^2 > f_{A, 2}(x)$ for all $x > 3$. -/
theorem th_set {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ 1) :
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (a, b) ≠ (1, 1) → ∀ {x : ℝ}, 3 ≤ x →
      Polynomial.aeval x (weightedPartitionPoly α (a + b)) <
        Polynomial.aeval x (weightedPartitionPoly α a) *
          Polynomial.aeval x (weightedPartitionPoly α b)) ∧
      (Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 2) ≤
          Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 1) *
            Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 1) ∧
        (α 2 = 1 →
          Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 1) *
              Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 1) =
            Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 2))) ∧
      (∀ {x : ℝ}, 3 < x →
        Polynomial.aeval x (weightedPartitionPoly α 2) <
          Polynomial.aeval x (weightedPartitionPoly α 1) *
            Polynomial.aeval x (weightedPartitionPoly α 1)) := by
  have hf1 : ∀ x : ℝ, Polynomial.aeval x (weightedPartitionPoly α 1) = x := fun x ↦ by
    simp [weightedPartitionPoly_one, h1]
  have h2le : (α 2 : ℝ) ≤ 1 := by exact_mod_cast hle 2 (by decide)
  refine ⟨fun {a b} ha hb hne {x} hx ↦ ?_, ⟨?_, fun h2 ↦ ?_⟩, fun {x} hx ↦ ?_⟩
  · have hab : 2 < a + b := by
      rcases Nat.eq_or_lt_of_le ha with rfl | ha1
      · rcases Nat.eq_or_lt_of_le hb with rfl | hb1
        · exact absurd rfl hne
        · omega
      · omega
    exact th_set_strong_aux h1 hle (a + b) a b rfl ha hb hab x hx
  · rw [hf1, aeval_set_poly_two h1]; nlinarith
  · rw [hf1, aeval_set_poly_two h1, h2]; norm_num
  · rw [hf1, aeval_set_poly_two h1]; nlinarith

/-- Specialization to $A_{III} = \mathbb{N}$ ($\alpha(j) = 1$ for all $j \ge 1$), where
evaluation at $1$ recovers `Fintype.card n.Partition`. -/
theorem cor_A_III :
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (a, b) ≠ (1, 1) → ∀ {x : ℝ}, 3 ≤ x →
      Polynomial.aeval x (weightedPartitionPoly (fun _ ↦ 1) (a + b)) <
        Polynomial.aeval x (weightedPartitionPoly (fun _ ↦ 1) a) *
          Polynomial.aeval x (weightedPartitionPoly (fun _ ↦ 1) b)) ∧
      (Polynomial.aeval (3 : ℝ) (weightedPartitionPoly (fun _ ↦ 1) 1) *
          Polynomial.aeval (3 : ℝ) (weightedPartitionPoly (fun _ ↦ 1) 1) =
        Polynomial.aeval (3 : ℝ) (weightedPartitionPoly (fun _ ↦ 1) 2)) ∧
      (∀ {x : ℝ}, 3 < x →
        Polynomial.aeval x (weightedPartitionPoly (fun _ ↦ 1) 2) <
          Polynomial.aeval x (weightedPartitionPoly (fun _ ↦ 1) 1) *
            Polynomial.aeval x (weightedPartitionPoly (fun _ ↦ 1) 1)) ∧
      (∀ n : ℕ,
        (weightedPartitionPoly (fun _ ↦ 1) n).eval 1 = (Fintype.card n.Partition : ℚ)) := by
  have h := th_set (α := fun _ ↦ 1) rfl (fun _ _ ↦ le_rfl)
  refine ⟨h.1, h.2.1.2 rfl, h.2.2, fun n ↦ ?_⟩
  rw [weightedPartitionPoly_eval_one, Combinatorics.weightedPartitionCount_const_one]

/-- Specialization to $k$-regular partitions for $k \ge 2$, using $S = \{m \ge 1 \mid k \nmid m\}$
and its indicator weight $\mathbf{1}_S$, whose evaluation at $1$ equals
`Nat.Partition.restrictedCount S n`. -/
theorem cor_k_regular {k : ℕ} (hk : 2 ≤ k) :
    let S : Set ℕ := {m | 1 ≤ m ∧ ¬ k ∣ m}
    let α : ℕ → ℕ := S.indicator fun _ ↦ 1
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (a, b) ≠ (1, 1) → ∀ {x : ℝ}, 3 ≤ x →
      Polynomial.aeval x (weightedPartitionPoly α (a + b)) <
        Polynomial.aeval x (weightedPartitionPoly α a) *
          Polynomial.aeval x (weightedPartitionPoly α b)) ∧
      (Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 2) ≤
          Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 1) *
            Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 1) ∧
        (2 ∈ S →
          Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 1) *
              Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 1) =
            Polynomial.aeval (3 : ℝ) (weightedPartitionPoly α 2))) ∧
      (∀ {x : ℝ}, 3 < x →
        Polynomial.aeval x (weightedPartitionPoly α 2) <
          Polynomial.aeval x (weightedPartitionPoly α 1) *
            Polynomial.aeval x (weightedPartitionPoly α 1)) ∧
      (∀ n : ℕ,
        (weightedPartitionPoly α n).eval 1 = (Nat.Partition.restrictedCount S n : ℚ)) := by
  classical
  intro S α
  have h1S : 1 ∈ S := ⟨le_rfl, fun hdvd ↦ by have := Nat.le_of_dvd Nat.one_pos hdvd; omega⟩
  have h1 : α 1 = 1 := Set.indicator_of_mem h1S (fun _ ↦ 1)
  have hle : ∀ j, 1 ≤ j → α j ≤ 1 := fun j _ ↦ by
    by_cases hj : j ∈ S
    · simp [α, Set.indicator_of_mem hj]
    · simp [α, Set.indicator_of_notMem hj]
  have h := th_set h1 hle
  refine ⟨h.1, ⟨h.2.1.1, fun h2S ↦ h.2.1.2 (Set.indicator_of_mem h2S (fun _ ↦ 1))⟩, h.2.2,
    fun n ↦ weightedPartitionPoly_eval_one_indicator S n⟩

/-- For any fixed $m > 3$ and any multiset $B$ with $1 \in B$ and $\mu(j) = m$ for every
$j \in B$ (modeled by $j \mapsto m\,\alpha(j)$ with $\alpha(1) = 1$ and $\alpha(j) \le 1$),
$p_B(a) p_B(b) > p_B(a + b)$ holds for all $a, b \ge 1$. -/
theorem cor3_9 {m : ℕ} (hm : 3 < m) {α : ℕ → ℕ} (h1 : α 1 = 1) (hle : ∀ j, 1 ≤ j → α j ≤ 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Combinatorics.weightedPartitionCount (fun j ↦ m * α j) (a + b) <
      Combinatorics.weightedPartitionCount (fun j ↦ m * α j) a *
        Combinatorics.weightedPartitionCount (fun j ↦ m * α j) b := by
  have hlt_real :
      Polynomial.aeval (m : ℝ) (weightedPartitionPoly α (a + b)) <
        Polynomial.aeval (m : ℝ) (weightedPartitionPoly α a) *
          Polynomial.aeval (m : ℝ) (weightedPartitionPoly α b) := by
    have hm3 : (3 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rcases eq_or_ne (a, b) (1, 1) with hpair | hne
    · rw [Prod.ext_iff] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      exact (th_set h1 hle).2.2 hm3
    · exact (th_set h1 hle).1 ha hb hne hm3.le
  have heval : ∀ n, Polynomial.aeval (m : ℝ) (weightedPartitionPoly α n) =
      (Combinatorics.weightedPartitionCount (fun j ↦ m * α j) n : ℝ) := fun n ↦ by
    have hq := congrArg (algebraMap ℚ ℝ)
      (weightedPartitionPoly_eval_natCast α m n)
    rw [show ((m : ℕ) : ℝ) = ((m : ℚ) : ℝ) by norm_cast, aeval_ratCast_eq]
    simpa using hq
  rw [heval (a + b), heval a, heval b] at hlt_real
  exact_mod_cast hlt_real

end Papers.arxiv_2308_07698

end
