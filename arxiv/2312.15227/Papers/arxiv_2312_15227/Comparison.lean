module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, Daiki Haijima, "Considering
   a Classical Upper Bound on the Frobenius Number", arXiv:2312.15227 (v2),
   https://arxiv.org/abs/2312.15227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15227.OriginalBound

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Tightness Comparison of the Corrected and Original Bounds (`arXiv:2312.15227v2`, Section 4)

This module formalizes Section 4 of Williams & Haijima, *Considering a Classical Upper Bound on
the Frobenius Number* (`arXiv:2312.15227v2`), under standard Lean axioms:

- the finite exception sets `sharper30Triples` (30 triples where $UB_2 \le UB_1$) and
  `strictSharper29Triples` (29 triples where $UB_2 < UB_1$, excluding the equality triple
  $(1, 2, 25)$);
- the exact classification (**Theorem 3**, `UB2_vs_UB1_Finite_Cases`) of when
  $UB_2(\mathbf{a}) \le UB_1(\mathbf{a})$ and when $UB_2(\mathbf{a}) < UB_1(\mathbf{a})$, both
  under the strict ordering $a_1 < a_2$ and under the full monotone condition
  $a_1 \le a_2 \le \dots \le a_n$ (which additionally admits the infinite family
  $a_1 = a_2 = 1$);
- the exact difference formula for $UB_2(a_1, a_2, a_3) - UB_1(a_1, a_2, a_3)$ and its diagonal
  specialization $a_1 = a_2 = a_3 = x > 0$;
- compiling errata witnesses for the three Section 4 discrepancies documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_15227

open Finset

/-! ### 1. The 30-Triple and 29-Triple Exception Sets -/

/-- The 30 pairwise coprime triples $(a_1, a_2, a_3)$ with $0 < a_1 < a_2 < a_3$ satisfying
$UB_2(a_1, a_2, a_3) \le UB_1(a_1, a_2, a_3)$ (Theorem 3 of `arXiv:2312.15227v2`). -/
def sharper30Triples : Finset (ℕ × ℕ × ℕ) :=
  {(1, 2, 3), (1, 2, 5), (1, 2, 7), (1, 2, 9), (1, 2, 11), (1, 2, 13), (1, 2, 15),
   (1, 2, 17), (1, 2, 19), (1, 2, 21), (1, 2, 23), (1, 2, 25),
   (1, 3, 4), (1, 3, 5), (1, 3, 7), (1, 3, 8), (1, 3, 10), (1, 3, 11), (1, 3, 13), (1, 3, 14),
   (1, 4, 5), (1, 4, 7), (1, 4, 9), (1, 4, 11),
   (1, 5, 6), (1, 5, 7), (1, 5, 8), (1, 5, 9),
   (1, 6, 7), (2, 3, 5)}

/-- Definitional unfolding of `sharper30Triples`. -/
theorem sharper30Triples_def :
    sharper30Triples =
      {(1, 2, 3), (1, 2, 5), (1, 2, 7), (1, 2, 9), (1, 2, 11), (1, 2, 13), (1, 2, 15),
       (1, 2, 17), (1, 2, 19), (1, 2, 21), (1, 2, 23), (1, 2, 25),
       (1, 3, 4), (1, 3, 5), (1, 3, 7), (1, 3, 8), (1, 3, 10), (1, 3, 11), (1, 3, 13), (1, 3, 14),
       (1, 4, 5), (1, 4, 7), (1, 4, 9), (1, 4, 11),
       (1, 5, 6), (1, 5, 7), (1, 5, 8), (1, 5, 9),
       (1, 6, 7), (2, 3, 5)} := by
  rfl

/-- The 29 pairwise coprime triples $(a_1, a_2, a_3)$ with $0 < a_1 < a_2 < a_3$ where $UB_2$
is strictly sharper than $UB_1$ ($UB_2(a_1, a_2, a_3) < UB_1(a_1, a_2, a_3)$), obtained from
`sharper30Triples` by removing the equality triple $(1, 2, 25)$. -/
def strictSharper29Triples : Finset (ℕ × ℕ × ℕ) :=
  sharper30Triples.erase (1, 2, 25)

/-- Definitional unfolding of `strictSharper29Triples`. -/
theorem strictSharper29Triples_def :
    strictSharper29Triples = sharper30Triples.erase (1, 2, 25) := by
  rfl

/-- `sharper30Triples` contains exactly 30 triples. -/
theorem card_sharper30Triples : sharper30Triples.card = 30 := by
  decide

/-- `strictSharper29Triples` contains exactly 29 triples. -/
theorem card_strictSharper29Triples : strictSharper29Triples.card = 29 := by
  decide

/-! ### 2. Polynomial Equivalence and Finite-Box Reduction -/

private theorem ub2_le_ub1_poly_iff {a₁ a₂ a₃ : ℕ} :
    ub2Triple (a₁ : ℝ) a₂ a₃ ≤ ub1Triple (a₁ : ℝ) a₂ a₃ ↔
      a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) ≤
        a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) := by
  rw [ub2Triple_def, ub1Triple_def]
  have hr1 : 0 ≤ ((a₁ : ℝ) + a₂ + a₃) * ((a₁ : ℝ) + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
      8 * ((a₁ : ℝ) * a₂ + a₂ * a₃ + a₃ * a₁) / 3 := by
    positivity
  have hdiv :
      (Real.sqrt ((a₁ : ℝ) * a₂ * a₃ * (a₁ + a₂ + a₃)) - a₁ - a₂ - a₃) / 2 ≤
        (Real.sqrt (((a₁ : ℝ) + a₂ + a₃) * ((a₁ : ℝ) + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
          8 * ((a₁ : ℝ) * a₂ + a₂ * a₃ + a₃ * a₁) / 3) - a₁ - a₂ - a₃) / 2 ↔
      Real.sqrt ((a₁ : ℝ) * a₂ * a₃ * (a₁ + a₂ + a₃)) ≤
        Real.sqrt (((a₁ : ℝ) + a₂ + a₃) * ((a₁ : ℝ) + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
          8 * ((a₁ : ℝ) * a₂ + a₂ * a₃ + a₃ * a₁) / 3) := by
    constructor <;> intro h <;> linarith
  rw [hdiv, Real.sqrt_le_sqrt_iff hr1]
  have hreal :
      (a₁ : ℝ) * a₂ * a₃ * (a₁ + a₂ + a₃) ≤
        ((a₁ : ℝ) + a₂ + a₃) * ((a₁ : ℝ) + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
          8 * ((a₁ : ℝ) * a₂ + a₂ * a₃ + a₃ * a₁) / 3 ↔
      (a₁ : ℝ) * a₂ * a₃ * (a₁ + a₂ + a₃) ≤
        (a₁ : ℝ) ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) := by
    constructor <;> intro h <;> linarith
  rw [hreal]
  exact_mod_cast Iff.rfl

private theorem ub2_lt_ub1_poly_iff {a₁ a₂ a₃ : ℕ} :
    ub2Triple (a₁ : ℝ) a₂ a₃ < ub1Triple (a₁ : ℝ) a₂ a₃ ↔
      a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) <
        a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) := by
  rw [ub2Triple_def, ub1Triple_def]
  have hr2 : 0 ≤ (a₁ : ℝ) * a₂ * a₃ * (a₁ + a₂ + a₃) := by positivity
  have hdiv :
      (Real.sqrt ((a₁ : ℝ) * a₂ * a₃ * (a₁ + a₂ + a₃)) - a₁ - a₂ - a₃) / 2 <
        (Real.sqrt (((a₁ : ℝ) + a₂ + a₃) * ((a₁ : ℝ) + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
          8 * ((a₁ : ℝ) * a₂ + a₂ * a₃ + a₃ * a₁) / 3) - a₁ - a₂ - a₃) / 2 ↔
      Real.sqrt ((a₁ : ℝ) * a₂ * a₃ * (a₁ + a₂ + a₃)) <
        Real.sqrt (((a₁ : ℝ) + a₂ + a₃) * ((a₁ : ℝ) + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
          8 * ((a₁ : ℝ) * a₂ + a₂ * a₃ + a₃ * a₁) / 3) := by
    constructor <;> intro h <;> linarith
  rw [hdiv, Real.sqrt_lt_sqrt_iff hr2]
  have hreal :
      (a₁ : ℝ) * a₂ * a₃ * (a₁ + a₂ + a₃) <
        ((a₁ : ℝ) + a₂ + a₃) * ((a₁ : ℝ) + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
          8 * ((a₁ : ℝ) * a₂ + a₂ * a₃ + a₃ * a₁) / 3 ↔
      (a₁ : ℝ) * a₂ * a₃ * (a₁ + a₂ + a₃) <
        (a₁ : ℝ) ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) := by
    constructor <;> intro h <;> linarith
  rw [hreal]
  exact_mod_cast Iff.rfl

private theorem poly_le_bounds {a₁ a₂ a₃ : ℕ} (ha₁ : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (hpoly : a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) ≤
      a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃)) :
    a₁ ≤ 3 ∧ a₂ ≤ 12 ∧ a₃ ≤ 25 := by
  have hprod : a₁ * a₂ ≤ 12 := by
    by_contra hgt
    have h13 : 13 ≤ a₁ * a₂ := by omega
    have hsq1 : a₁ ^ 2 < a₃ ^ 2 := by nlinarith
    have hsq2 : a₂ ^ 2 < a₃ ^ 2 := by nlinarith
    have h12_sq : a₁ * a₂ < a₃ ^ 2 := by nlinarith
    have hmain : 13 * a₃ ^ 2 + 13 * (a₁ * a₃ + a₂ * a₃) ≤ a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) := by
      have h1 : 13 * (a₃ * (a₁ + a₂ + a₃)) ≤ a₁ * a₂ * (a₃ * (a₁ + a₂ + a₃)) :=
        Nat.mul_le_mul_right _ h13
      linarith
    nlinarith
  have ha1_le : a₁ ≤ 3 := by nlinarith
  have ha2_le : a₂ ≤ 12 := by nlinarith
  have ha3_le : a₃ ≤ 25 := by
    have hpolyZ : (a₁ : ℤ) * a₂ * a₃ * (a₁ + a₂ + a₃) ≤
        (a₁ : ℤ) ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) := by
      exact_mod_cast hpoly
    interval_cases a₁ <;> interval_cases a₂ <;> nlinarith
  exact ⟨ha1_le, ha2_le, ha3_le⟩

private theorem poly_le_box_iff :
    ∀ a₁ ∈ Finset.Icc 1 3, ∀ a₂ ∈ Finset.Icc 2 12, ∀ a₃ ∈ Finset.Icc 3 25,
      a₁ < a₂ → a₂ < a₃ → Nat.Coprime a₁ a₂ → Nat.Coprime a₁ a₃ → Nat.Coprime a₂ a₃ →
      (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) ≤
        a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) ↔
        (a₁, a₂, a₃) ∈ sharper30Triples) := by
  decide

private theorem poly_lt_box_iff :
    ∀ a₁ ∈ Finset.Icc 1 3, ∀ a₂ ∈ Finset.Icc 2 12, ∀ a₃ ∈ Finset.Icc 3 25,
      a₁ < a₂ → a₂ < a₃ → Nat.Coprime a₁ a₂ → Nat.Coprime a₁ a₃ → Nat.Coprime a₂ a₃ →
      (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) <
        a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) ↔
        (a₁, a₂, a₃) ∈ strictSharper29Triples) := by
  decide

private theorem mem_sharper30Triples_bounds :
    ∀ t ∈ sharper30Triples,
      1 ≤ t.1 ∧ t.1 ≤ 3 ∧ 2 ≤ t.2.1 ∧ t.2.1 ≤ 12 ∧ 3 ≤ t.2.2 ∧ t.2.2 ≤ 25 := by
  decide

/-! ### 3. Exact Classification of $UB_2 \le UB_1$ and $UB_2 < UB_1$ (Theorem 3) -/

/-- Exact classification of $UB_2(a_1, a_2, a_3) \le UB_1(a_1, a_2, a_3)$ for pairwise coprime
positive integers with $0 < a_1 < a_2 < a_3$: the inequality holds if and only if
$(a_1, a_2, a_3)$ belongs to `sharper30Triples` (Theorem 3 of `arXiv:2312.15227v2`). -/
theorem ub2Triple_le_ub1Triple_iff_mem_sharper30 {a₁ a₂ a₃ : ℕ}
    (ha₁ : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h12c : Nat.Coprime a₁ a₂) (h13c : Nat.Coprime a₁ a₃) (h23c : Nat.Coprime a₂ a₃) :
    ub2Triple (a₁ : ℝ) a₂ a₃ ≤ ub1Triple (a₁ : ℝ) a₂ a₃ ↔
      (a₁, a₂, a₃) ∈ sharper30Triples := by
  rw [ub2_le_ub1_poly_iff]
  constructor
  · intro hpoly
    obtain ⟨ha1_le, ha2_le, ha3_le⟩ := poly_le_bounds ha₁ h12 h23 hpoly
    exact (poly_le_box_iff a₁ (Finset.mem_Icc.mpr ⟨ha₁, ha1_le⟩)
      a₂ (Finset.mem_Icc.mpr ⟨by omega, ha2_le⟩)
      a₃ (Finset.mem_Icc.mpr ⟨by omega, ha3_le⟩) h12 h23 h12c h13c h23c).mp hpoly
  · intro hmem
    obtain ⟨h1l, h1u, h2l, h2u, h3l, h3u⟩ := mem_sharper30Triples_bounds _ hmem
    exact (poly_le_box_iff a₁ (Finset.mem_Icc.mpr ⟨h1l, h1u⟩)
      a₂ (Finset.mem_Icc.mpr ⟨h2l, h2u⟩)
      a₃ (Finset.mem_Icc.mpr ⟨h3l, h3u⟩) h12 h23 h12c h13c h23c).mpr hmem

/-- Exact classification of strict sharpness $UB_2(a_1, a_2, a_3) < UB_1(a_1, a_2, a_3)$ for
pairwise coprime positive integers with $0 < a_1 < a_2 < a_3$: the strict inequality holds if
and only if $(a_1, a_2, a_3)$ belongs to `strictSharper29Triples`. -/
theorem ub2Triple_lt_ub1Triple_iff_mem_strictSharper29 {a₁ a₂ a₃ : ℕ}
    (ha₁ : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h12c : Nat.Coprime a₁ a₂) (h13c : Nat.Coprime a₁ a₃) (h23c : Nat.Coprime a₂ a₃) :
    ub2Triple (a₁ : ℝ) a₂ a₃ < ub1Triple (a₁ : ℝ) a₂ a₃ ↔
      (a₁, a₂, a₃) ∈ strictSharper29Triples := by
  rw [ub2_lt_ub1_poly_iff]
  constructor
  · intro hpoly
    obtain ⟨ha1_le, ha2_le, ha3_le⟩ := poly_le_bounds ha₁ h12 h23 hpoly.le
    exact (poly_lt_box_iff a₁ (Finset.mem_Icc.mpr ⟨ha₁, ha1_le⟩)
      a₂ (Finset.mem_Icc.mpr ⟨by omega, ha2_le⟩)
      a₃ (Finset.mem_Icc.mpr ⟨by omega, ha3_le⟩) h12 h23 h12c h13c h23c).mp hpoly
  · intro hmem
    have hmem30 : (a₁, a₂, a₃) ∈ sharper30Triples := Finset.mem_of_mem_erase hmem
    obtain ⟨h1l, h1u, h2l, h2u, h3l, h3u⟩ := mem_sharper30Triples_bounds _ hmem30
    exact (poly_lt_box_iff a₁ (Finset.mem_Icc.mpr ⟨h1l, h1u⟩)
      a₂ (Finset.mem_Icc.mpr ⟨h2l, h2u⟩)
      a₃ (Finset.mem_Icc.mpr ⟨h3l, h3u⟩) h12 h23 h12c h13c h23c).mpr hmem

/-- Exact boundary equality at $(1, 2, 25)$: $UB_2(1, 2, 25) = UB_1(1, 2, 25)$. -/
theorem ub2Triple_eq_ub1Triple_one_two_twentyFive :
    ub2Triple 1 2 25 = ub1Triple 1 2 25 := by
  rw [ub2Triple_def, ub1Triple_def]
  congr 1
  norm_num

private theorem lt_second_third_of_lt_first_two {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) (hmono : Monotone a)
    (h01 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩) :
    a ⟨1, by omega⟩ < a ⟨2, by omega⟩ := by
  have h12_le : a ⟨1, by omega⟩ ≤ a ⟨2, by omega⟩ := hmono (Fin.mk_le_mk.mpr (by omega))
  by_contra hnot
  have heq : a ⟨1, by omega⟩ = a ⟨2, by omega⟩ := by omega
  have hcop : Nat.Coprime (a ⟨1, by omega⟩) (a ⟨2, by omega⟩) :=
    ha.coprime (by simp)
  rw [heq] at hcop
  have h1 : a ⟨2, by omega⟩ = 1 := by simpa [Nat.Coprime] using hcop
  have hpos0 : 0 < a ⟨0, by omega⟩ := ha.pos ⟨0, by omega⟩
  omega

/-- Vector-level Theorem 3 (`≤`): for a pairwise coprime monotone vector $\mathbf{a}$ of length
$n \ge 3$ with $a_1 < a_2$, we have $UB_2(\mathbf{a}) \le UB_1(\mathbf{a})$ if and only if
$(a_1, a_2, a_3) \in \text{sharper30Triples}$. -/
theorem ub2_le_ub1_iff_of_lt_first_two {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) (hmono : Monotone a)
    (h01 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩) :
    ub2 hn a ≤ ub1 hn a ↔
      (a ⟨0, by omega⟩, a ⟨1, by omega⟩, a ⟨2, by omega⟩) ∈ sharper30Triples := by
  rw [ub2_def, ub1_def]
  exact ub2Triple_le_ub1Triple_iff_mem_sharper30 (ha.pos ⟨0, by omega⟩) h01
    (lt_second_third_of_lt_first_two hn ha hmono h01)
    (ha.coprime (by simp)) (ha.coprime (by simp)) (ha.coprime (by simp))

/-- Vector-level Theorem 3 (`<`): for a pairwise coprime monotone vector $\mathbf{a}$ of length
$n \ge 3$ with $a_1 < a_2$, we have $UB_2(\mathbf{a}) < UB_1(\mathbf{a})$ if and only if
$(a_1, a_2, a_3) \in \text{strictSharper29Triples}$. -/
theorem ub2_lt_ub1_iff_of_lt_first_two {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) (hmono : Monotone a)
    (h01 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩) :
    ub2 hn a < ub1 hn a ↔
      (a ⟨0, by omega⟩, a ⟨1, by omega⟩, a ⟨2, by omega⟩) ∈ strictSharper29Triples := by
  rw [ub2_def, ub1_def]
  exact ub2Triple_lt_ub1Triple_iff_mem_strictSharper29 (ha.pos ⟨0, by omega⟩) h01
    (lt_second_third_of_lt_first_two hn ha hmono h01)
    (ha.coprime (by simp)) (ha.coprime (by simp)) (ha.coprime (by simp))

private theorem ub2Triple_lt_ub1Triple_one_one (k : ℕ) :
    ub2Triple (1 : ℝ) 1 k < ub1Triple (1 : ℝ) 1 k := by
  have h := (ub2_lt_ub1_poly_iff (a₁ := 1) (a₂ := 1) (a₃ := k)).mpr (by nlinarith)
  simpa using h

/-- Exact vector-level classification (`≤`) under the full monotone condition
$a_1 \le a_2 \le \dots \le a_n$ without assuming $a_1 < a_2$:
$UB_2(\mathbf{a}) \le UB_1(\mathbf{a})$ holds if and only if either $a_1 = a_2 = 1$ or
$(a_1, a_2, a_3) \in \text{sharper30Triples}$. -/
theorem ub2_le_ub1_iff_of_monotone {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) (hmono : Monotone a) :
    ub2 hn a ≤ ub1 hn a ↔
      (a ⟨0, by omega⟩ = 1 ∧ a ⟨1, by omega⟩ = 1) ∨
        (a ⟨0, by omega⟩, a ⟨1, by omega⟩, a ⟨2, by omega⟩) ∈ sharper30Triples := by
  have h01_le : a ⟨0, by omega⟩ ≤ a ⟨1, by omega⟩ := hmono (Fin.mk_le_mk.mpr (by omega))
  rcases eq_or_lt_of_le h01_le with heq | hlt
  · have hcop : Nat.Coprime (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) := ha.coprime (by simp)
    rw [heq] at hcop
    have ha1 : a ⟨1, by omega⟩ = 1 := by simpa [Nat.Coprime] using hcop
    have ha0 : a ⟨0, by omega⟩ = 1 := heq.trans ha1
    refine ⟨fun _ ↦ Or.inl ⟨ha0, ha1⟩, fun _ ↦ ?_⟩
    rw [ub2_def, ub1_def, ha0, ha1]
    simpa using (ub2Triple_lt_ub1Triple_one_one (a ⟨2, by omega⟩)).le
  · have hnot11 : ¬ (a ⟨0, by omega⟩ = 1 ∧ a ⟨1, by omega⟩ = 1) := fun ⟨h0, h1⟩ ↦ by omega
    rw [ub2_le_ub1_iff_of_lt_first_two hn ha hmono hlt]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hnot11⟩

/-- Exact vector-level classification (`<`) under the full monotone condition
$a_1 \le a_2 \le \dots \le a_n$ without assuming $a_1 < a_2$:
$UB_2(\mathbf{a}) < UB_1(\mathbf{a})$ holds if and only if either $a_1 = a_2 = 1$ or
$(a_1, a_2, a_3) \in \text{strictSharper29Triples}$. -/
theorem ub2_lt_ub1_iff_of_monotone {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) (hmono : Monotone a) :
    ub2 hn a < ub1 hn a ↔
      (a ⟨0, by omega⟩ = 1 ∧ a ⟨1, by omega⟩ = 1) ∨
        (a ⟨0, by omega⟩, a ⟨1, by omega⟩, a ⟨2, by omega⟩) ∈ strictSharper29Triples := by
  have h01_le : a ⟨0, by omega⟩ ≤ a ⟨1, by omega⟩ := hmono (Fin.mk_le_mk.mpr (by omega))
  rcases eq_or_lt_of_le h01_le with heq | hlt
  · have hcop : Nat.Coprime (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) := ha.coprime (by simp)
    rw [heq] at hcop
    have ha1 : a ⟨1, by omega⟩ = 1 := by simpa [Nat.Coprime] using hcop
    have ha0 : a ⟨0, by omega⟩ = 1 := heq.trans ha1
    refine ⟨fun _ ↦ Or.inl ⟨ha0, ha1⟩, fun _ ↦ ?_⟩
    rw [ub2_def, ub1_def, ha0, ha1]
    simpa using ub2Triple_lt_ub1Triple_one_one (a ⟨2, by omega⟩)
  · have hnot11 : ¬ (a ⟨0, by omega⟩ = 1 ∧ a ⟨1, by omega⟩ = 1) := fun ⟨h0, h1⟩ ↦ by omega
    rw [ub2_lt_ub1_iff_of_lt_first_two hn ha hmono hlt]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hnot11⟩

/-- **Theorem 3** (`UB2_vs_UB1_Finite_Cases`, Section 4 of `arXiv:2312.15227v2`, repaired with
$a_1 < a_2$): for any pairwise coprime monotone vector $\mathbf{a}$ of length $n \ge 3$ with
$a_1 < a_2$, both $F(\mathbf{a}) \le UB_1(\mathbf{a})$ and $F(\mathbf{a}) \le UB_2(\mathbf{a})$
hold; $UB_2(\mathbf{a}) \le UB_1(\mathbf{a})$ holds if and only if
$(a_1, a_2, a_3) \in \text{sharper30Triples}$ (30 triples); and strict sharpness
$UB_2(\mathbf{a}) < UB_1(\mathbf{a})$ holds if and only if
$(a_1, a_2, a_3) \in \text{strictSharper29Triples}$ (29 triples, excluding $(1, 2, 25)$). -/
theorem ub2_vs_ub1_finite_cases {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) (hmono : Monotone a)
    (h01 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩) :
    (Nat.genFrobenius a 0 : ℝ) ≤ ub1 hn a ∧
      (Nat.genFrobenius a 0 : ℝ) ≤ ub2 hn a ∧
      (ub2 hn a ≤ ub1 hn a ↔
        (a ⟨0, by omega⟩, a ⟨1, by omega⟩, a ⟨2, by omega⟩) ∈ sharper30Triples) ∧
      (ub2 hn a < ub1 hn a ↔
        (a ⟨0, by omega⟩, a ⟨1, by omega⟩, a ⟨2, by omega⟩) ∈ strictSharper29Triples) :=
  ⟨frobenius_le_ub1 hn ha, frobenius_le_ub2 hn ha hmono,
    ub2_le_ub1_iff_of_lt_first_two hn ha hmono h01,
    ub2_lt_ub1_iff_of_lt_first_two hn ha hmono h01⟩

/-- **Theorem 3** (`UB2_vs_UB1_Finite_Cases`, full monotone branch without $a_1 < a_2$):
for any pairwise coprime monotone vector $\mathbf{a}$ of length $n \ge 3$, both
$F(\mathbf{a}) \le UB_1(\mathbf{a})$ and $F(\mathbf{a}) \le UB_2(\mathbf{a})$ hold;
$UB_2(\mathbf{a}) \le UB_1(\mathbf{a})$ holds if and only if $a_1 = a_2 = 1$ or
$(a_1, a_2, a_3) \in \text{sharper30Triples}$; and $UB_2(\mathbf{a}) < UB_1(\mathbf{a})$ holds
if and only if $a_1 = a_2 = 1$ or $(a_1, a_2, a_3) \in \text{strictSharper29Triples}$. -/
theorem ub2_vs_ub1_finite_cases_monotone {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) (hmono : Monotone a) :
    (Nat.genFrobenius a 0 : ℝ) ≤ ub1 hn a ∧
      (Nat.genFrobenius a 0 : ℝ) ≤ ub2 hn a ∧
      (ub2 hn a ≤ ub1 hn a ↔
        (a ⟨0, by omega⟩ = 1 ∧ a ⟨1, by omega⟩ = 1) ∨
          (a ⟨0, by omega⟩, a ⟨1, by omega⟩, a ⟨2, by omega⟩) ∈ sharper30Triples) ∧
      (ub2 hn a < ub1 hn a ↔
        (a ⟨0, by omega⟩ = 1 ∧ a ⟨1, by omega⟩ = 1) ∨
          (a ⟨0, by omega⟩, a ⟨1, by omega⟩, a ⟨2, by omega⟩) ∈ strictSharper29Triples) :=
  ⟨frobenius_le_ub1 hn ha, frobenius_le_ub2 hn ha hmono,
    ub2_le_ub1_iff_of_monotone hn ha hmono,
    ub2_lt_ub1_iff_of_monotone hn ha hmono⟩

/-! ### 4. Exact Difference Formula and Diagonal Specialization -/

/-- Corrected Section 4 difference identity:
$$UB_2(a_1, a_2, a_3) - UB_1(a_1, a_2, a_3) = \frac{1}{2}\left(\sqrt{a_1 a_2 a_3(a_1+a_2+a_3)} -
  \sqrt{\frac{2}{3}a_1 a_2 a_3(a_1+a_2+a_3) + \frac{1}{3}(a_1+a_2+a_3)^2 +
    \frac{8}{3}(a_1 a_2 + a_2 a_3 + a_3 a_1)}\right).$$ -/
theorem ub2Triple_sub_ub1Triple_eq (a₁ a₂ a₃ : ℝ) :
    ub2Triple a₁ a₂ a₃ - ub1Triple a₁ a₂ a₃ =
      (Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) -
        Real.sqrt (2 / 3 * (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) +
          1 / 3 * (a₁ + a₂ + a₃) ^ 2 + 8 / 3 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁))) / 2 := by
  rw [ub2Triple_def, ub1Triple_def]
  have hrad :
      (a₁ + a₂ + a₃) * (a₁ + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
        8 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / 3 =
      2 / 3 * (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) +
        1 / 3 * (a₁ + a₂ + a₃) ^ 2 + 8 / 3 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) := by
    ring
  rw [hrad]
  ring

/-- Section 4 diagonal specialization: for $x > 0$,
$$UB_2(x, x, x) - UB_1(x, x, x) = \frac{1}{2} x^2 \left(\sqrt{3} -
  \sqrt{2 + \frac{11}{x^2}}\right).$$ -/
theorem ub2Triple_sub_ub1Triple_diag {x : ℝ} (hx : 0 < x) :
    ub2Triple x x x - ub1Triple x x x =
      x ^ 2 * (Real.sqrt 3 - Real.sqrt (2 + 11 / x ^ 2)) / 2 := by
  rw [ub2Triple_sub_ub1Triple_eq]
  have hx2_nonneg : 0 ≤ x ^ 2 := by positivity
  have hx2_ne : x ^ 2 ≠ 0 := by positivity
  have h1 : x * x * x * (x + x + x) = (x ^ 2) ^ 2 * 3 := by ring
  have h2 :
      2 / 3 * (x * x * x * (x + x + x)) +
        1 / 3 * (x + x + x) ^ 2 + 8 / 3 * (x * x + x * x + x * x) =
      (x ^ 2) ^ 2 * (2 + 11 / x ^ 2) := by
    field_simp [hx2_ne]
    ring
  rw [h2, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hx2_nonneg]
  ring

/-! ### 5. Compiling Errata Witnesses for Section 4 -/

/-- Erratum witness for Theorem 3 (`main.tex:299`): under the literal monotone hypothesis
$a_1 \le a_2 \le \dots \le a_n$ without $a_1 < a_2$, every vector $(1, 1, k)^\top$ with
$k \ge 1$ is pairwise coprime and monotone, satisfies $UB_2(1, 1, k) < UB_1(1, 1, k)$, and
lies outside the 30-element exception list `sharper30Triples`. -/
theorem erratum_theorem3_one_one_counterexample (k : ℕ) (hk : 1 ≤ k) :
    IsPairwiseCoprimeVec ![1, 1, k] ∧ Monotone (![1, 1, k] : Fin 3 → ℕ) ∧
      ub2 (by omega) ![1, 1, k] < ub1 (by omega) ![1, 1, k] ∧
      (1, 1, k) ∉ sharper30Triples := by
  have hcop : IsPairwiseCoprimeVec ![1, 1, k] := by
    rw [isPairwiseCoprimeVec_def]
    refine ⟨by decide, fun i ↦ by fin_cases i <;> simp; omega, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  have hmono : Monotone (![1, 1, k] : Fin 3 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hlt : ub2 (by omega) ![1, 1, k] < ub1 (by omega) ![1, 1, k] := by
    rw [ub2_def, ub1_def]
    simpa using ub2Triple_lt_ub1Triple_one_one k
  have hnotmem : (1, 1, k) ∉ sharper30Triples := by
    intro hmem
    have hb := mem_sharper30Triples_bounds _ hmem
    dsimp only at hb
    omega
  exact ⟨hcop, hmono, hlt, hnotmem⟩

/-- Erratum witness for Theorem 3 (`main.tex:303`): the listed triple $(1, 2, 25)$ is pairwise
coprime, monotone, and belongs to `sharper30Triples`, yet attains exact equality
$UB_2(1, 2, 25) = UB_1(1, 2, 25)$ rather than strict sharpness $UB_2 < UB_1$. -/
theorem erratum_theorem3_equality_one_two_twentyFive :
    IsPairwiseCoprimeVec ![1, 2, 25] ∧ Monotone (![1, 2, 25] : Fin 3 → ℕ) ∧
      (1, 2, 25) ∈ sharper30Triples ∧
      ub2 (by omega) ![1, 2, 25] = ub1 (by omega) ![1, 2, 25] := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · rw [isPairwiseCoprimeVec_def]
    refine ⟨by decide, fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [ub2_def, ub1_def]
    simpa using ub2Triple_eq_ub1Triple_one_two_twentyFive

/-- Erratum witness for the displayed Section 4 difference formula (`main.tex:351–352`):
evaluating at $(2, 3, 5)$ refutes the printed formula for $UB_1(a) - UB_2(a)$ (which has a
reversed sign and radicand coefficients $1/3$ and $1$ instead of $2/3$ and $1/3$). -/
theorem erratum_section4_diff_formula_false :
    ub1Triple 2 3 5 - ub2Triple 2 3 5 ≠
      (Real.sqrt (2 * 3 * 5 * (2 + 3 + 5)) -
        Real.sqrt ((1 / 3 : ℝ) * (2 * 3 * 5 * (2 + 3 + 5)) +
          (2 + 3 + 5) ^ 2 + (8 / 3 : ℝ) * (2 * 3 + 3 * 5 + 5 * 2))) / 2 := by
  intro heq
  rw [ub1Triple_def, ub2Triple_def] at heq
  have h1 : ((2 : ℝ) + 3 + 5) * ((2 : ℝ) + 3 + 5 + 2 * 2 * 3 * 5) / 3 +
      8 * ((2 : ℝ) * 3 + 3 * 5 + 5 * 2) / 3 = 316 := by
    norm_num
  have h2 : (2 : ℝ) * 3 * 5 * (2 + 3 + 5) = 300 := by norm_num
  have h3 : (1 / 3 : ℝ) * (2 * 3 * 5 * (2 + 3 + 5)) +
      (2 + 3 + 5) ^ 2 + (8 / 3 : ℝ) * (2 * 3 + 3 * 5 + 5 * 2) = 848 / 3 := by
    norm_num
  rw [h3, h1, h2] at heq
  have hsum : Real.sqrt 316 + Real.sqrt (848 / 3) = 2 * Real.sqrt 300 := by linarith
  have hsq1 : (Real.sqrt 316 + Real.sqrt (848 / 3)) ^ 2 = (2 * Real.sqrt 300) ^ 2 :=
    congrArg (· ^ 2) hsum
  have hs1 : Real.sqrt 316 ^ 2 = 316 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt (848 / 3) ^ 2 = 848 / 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 300 ^ 2 = 300 := Real.sq_sqrt (by norm_num)
  have hmul : 2 * (Real.sqrt 316 * Real.sqrt (848 / 3)) = 1804 / 3 := by nlinarith
  have hsq2 : (2 * (Real.sqrt 316 * Real.sqrt (848 / 3))) ^ 2 = (1804 / 3 : ℝ) ^ 2 :=
    congrArg (· ^ 2) hmul
  have hexp :
      (2 * (Real.sqrt 316 * Real.sqrt (848 / 3))) ^ 2 =
        4 * Real.sqrt 316 ^ 2 * Real.sqrt (848 / 3) ^ 2 := by
    ring
  rw [hexp, hs1, hs2] at hsq2
  norm_num at hsq2

end Papers.arxiv_2312_15227
