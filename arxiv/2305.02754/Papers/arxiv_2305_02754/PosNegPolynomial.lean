module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Miaokun Wang, "A lower bound
   for the beta function", arXiv:2305.02754, https://arxiv.org/abs/2305.02754. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.SignChange
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Positivity

/-!
# Positive-Negative and Negative-Positive Polynomial Sign Criteria

Formalizes the Positive-Negative (PN) and Negative-Positive (NP) polynomial sign criteria from
Tiehong Zhao and Miaokun Wang, *A lower bound for the beta function* (`arXiv:2305.02754v1`),
Section 2 (Lemma 2.4 and Remark 2.1), isolated inside `namespace Papers.arxiv_2305_02754`.

## Main declarations

- `Papers.arxiv_2305_02754.posNegPoly`, `Papers.arxiv_2305_02754.posNegPoly_def`,
  `Papers.arxiv_2305_02754.eval_posNegPoly`, `Papers.arxiv_2305_02754.coeff_posNegPoly`:
  Positive-Negative (PN) type real polynomials
  `∑ k ∈ range (m + 1), a k * X^k - ∑ k ∈ Icc (m + 1) n, a k * X^k`.
- `Papers.arxiv_2305_02754.hasSingleSignChange_neg_posNegPoly`,
  `Papers.arxiv_2305_02754.existsUnique_pos_root_posNegPoly`,
  `Papers.arxiv_2305_02754.exists_pos_root_posNegPoly`,
  `Papers.arxiv_2305_02754.exists_pos_root_posNegSum`: existence and uniqueness of a strictly
  positive root `x₀ > 0` with strict positivity on `(0, x₀)` and strict negativity on `(x₀, ∞)`.
- `Papers.arxiv_2305_02754.neg_on_Ioo_of_neg`,
  `Papers.arxiv_2305_02754.pos_on_Ioi_of_pos`,
  `Papers.arxiv_2305_02754.posNegPoly_pos_on_Ioo_of_pos`,
  `Papers.arxiv_2305_02754.posNegPoly_pos_on_Icc_of_pos`,
  `Papers.arxiv_2305_02754.posNegPoly_neg_on_Ioi_of_neg`: interval sign propagation for PN and NP
  type polynomials.

## Source correspondence

- `main.tex`:
  - Section 2, Lemma 2.4 (`\label{lm-4}`, lines 260–267): `posNegPoly`,
    `hasSingleSignChange_neg_posNegPoly`, `existsUnique_pos_root_posNegPoly`,
    `exists_pos_root_posNegPoly`, `exists_pos_root_posNegSum`.
  - Section 2, Remark 2.1 (`\label{rmk-1}`, lines 268–270): `neg_on_Ioo_of_neg`,
    `pos_on_Ioi_of_pos`, `posNegPoly_pos_on_Ioo_of_pos`, `posNegPoly_pos_on_Icc_of_pos`,
    `posNegPoly_neg_on_Ioi_of_neg`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02754

open Polynomial

/-- The Positive-Negative (PN) type real polynomial
`∑ k ∈ range (m + 1), a k * X^k - ∑ k ∈ Icc (m + 1) n, a k * X^k` with sign split after degree
`m` and upper index `n`. -/
noncomputable def posNegPoly (m n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  (∑ k ∈ Finset.range (m + 1), Polynomial.C (a k) * Polynomial.X ^ k) -
    ∑ k ∈ Finset.Icc (m + 1) n, Polynomial.C (a k) * Polynomial.X ^ k

/-- Definitional unfolding of `posNegPoly`. -/
lemma posNegPoly_def (m n : ℕ) (a : ℕ → ℝ) :
    posNegPoly m n a =
      (∑ k ∈ Finset.range (m + 1), Polynomial.C (a k) * Polynomial.X ^ k) -
        ∑ k ∈ Finset.Icc (m + 1) n, Polynomial.C (a k) * Polynomial.X ^ k :=
  rfl

private lemma eval_sum_monomial (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ k).eval x = ∑ k ∈ s, a k * x ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hkt ih => simp [Finset.sum_insert hkt, ih]

private lemma coeff_sum_monomial (s : Finset ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ k).coeff j = if j ∈ s then a j else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hkt ih =>
    rw [Finset.sum_insert hkt, coeff_add, coeff_C_mul, coeff_X_pow, ih]
    by_cases hjk : j = k <;> simp [hjk, hkt]

@[simp, grind =]
lemma eval_posNegPoly (m n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (posNegPoly m n a).eval x =
      (∑ k ∈ Finset.range (m + 1), a k * x ^ k) -
        ∑ k ∈ Finset.Icc (m + 1) n, a k * x ^ k := by
  rw [posNegPoly_def, eval_sub, eval_sum_monomial, eval_sum_monomial]

@[simp, grind =]
lemma coeff_posNegPoly (m n : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (posNegPoly m n a).coeff j =
      if j ≤ m then a j else if j ≤ n then -a j else 0 := by
  rw [posNegPoly_def, coeff_sub, coeff_sum_monomial, coeff_sum_monomial]
  simp only [Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff]
  by_cases hjm : j ≤ m
  · simp [hjm]
  · have hge : m + 1 ≤ j := by omega
    by_cases hjn : j ≤ n <;> simp [hjm, hge, hjn]

/-- Negating a Positive-Negative polynomial with nonnegative magnitudes `a` and nonzero entries in
`[0, m]` and `[m + 1, n]` produces a single-sign-change polynomial at threshold `m + 1`. -/
theorem hasSingleSignChange_neg_posNegPoly {m n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hk₁ : ∃ k₁ ≤ m, a k₁ ≠ 0)
    (hk₂ : ∃ k₂, m + 1 ≤ k₂ ∧ k₂ ≤ n ∧ a k₂ ≠ 0) :
    (-posNegPoly m n a).HasSingleSignChange (m + 1) := by
  rw [hasSingleSignChange_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
    simp only [coeff_neg, coeff_posNegPoly, hjm, ↓reduceIte]
    linarith [ha j]
  · obtain ⟨k₁, hk₁_le, hk₁_ne⟩ := hk₁
    refine ⟨k₁, Nat.lt_succ_of_le hk₁_le, ?_⟩
    simp only [coeff_neg, coeff_posNegPoly, hk₁_le, ↓reduceIte]
    exact neg_lt_zero.mpr (lt_of_le_of_ne (ha k₁) hk₁_ne.symm)
  · intro j hj
    have hnot : ¬ j ≤ m := by omega
    simp only [coeff_neg, coeff_posNegPoly, hnot, ↓reduceIte]
    by_cases hjn : j ≤ n <;> simp [hjn, ha j]
  · obtain ⟨k₂, hk₂_ge, hk₂_le, hk₂_ne⟩ := hk₂
    have hnot : ¬ k₂ ≤ m := by omega
    refine ⟨k₂, hk₂_ge, ?_⟩
    simp only [coeff_neg, coeff_posNegPoly, hnot, hk₂_le, ↓reduceIte, neg_neg]
    exact lt_of_le_of_ne (ha k₂) hk₂_ne.symm

/-- Every Positive-Negative polynomial with nonnegative magnitudes `a` and nonzero entries in
`[0, m]` and `[m + 1, n]` has a unique strictly positive root. -/
theorem existsUnique_pos_root_posNegPoly {m n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hk₁ : ∃ k₁ ≤ m, a k₁ ≠ 0)
    (hk₂ : ∃ k₂, m + 1 ≤ k₂ ∧ k₂ ≤ n ∧ a k₂ ≠ 0) :
    ∃! x₀ : ℝ, 0 < x₀ ∧ (posNegPoly m n a).eval x₀ = 0 := by
  have hsign := hasSingleSignChange_neg_posNegPoly ha hk₁ hk₂
  obtain ⟨x₀, ⟨hx₀_pos, hx₀_eval⟩, hx₀_uniq⟩ := hsign.existsUnique_pos_root
  rw [eval_neg, neg_eq_zero] at hx₀_eval
  refine ⟨x₀, ⟨hx₀_pos, hx₀_eval⟩, ?_⟩
  rintro x ⟨hx_pos, hx_eval⟩
  exact hx₀_uniq x ⟨hx_pos, by rw [eval_neg, hx_eval, neg_zero]⟩

/-- Positive-Negative polynomial root-and-sign theorem: there exists `x₀ > 0` at which
`posNegPoly m n a` vanishes, is strictly positive on `(0, x₀)`, and is strictly negative on
`(x₀, ∞)`. -/
theorem exists_pos_root_posNegPoly {m n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hk₁ : ∃ k₁ ≤ m, a k₁ ≠ 0)
    (hk₂ : ∃ k₂, m + 1 ≤ k₂ ∧ k₂ ≤ n ∧ a k₂ ≠ 0) :
    ∃ x₀ ∈ Set.Ioi (0 : ℝ), (posNegPoly m n a).eval x₀ = 0 ∧
      (∀ x ∈ Set.Ioo 0 x₀, 0 < (posNegPoly m n a).eval x) ∧
      (∀ x ∈ Set.Ioi x₀, (posNegPoly m n a).eval x < 0) := by
  have hsign := hasSingleSignChange_neg_posNegPoly ha hk₁ hk₂
  obtain ⟨x₀, ⟨hx₀_pos, hx₀_neg_eval⟩, _⟩ := hsign.existsUnique_pos_root
  have hx₀_eval : (posNegPoly m n a).eval x₀ = 0 := by
    rwa [eval_neg, neg_eq_zero] at hx₀_neg_eval
  refine ⟨x₀, hx₀_pos, hx₀_eval, ?_, ?_⟩
  · intro x hx
    have hlt := hsign.eval_neg_of_lt_root hx₀_neg_eval hx.1 hx.2
    rwa [eval_neg, neg_lt_zero] at hlt
  · intro x hx
    have hgt := hsign.eval_pos_of_root_lt hx₀_pos hx₀_neg_eval hx
    rwa [eval_neg, Left.neg_pos_iff] at hgt

/-- Direct real-sum formulation of the Positive-Negative polynomial root-and-sign theorem for
`∑ k ∈ range (m + 1), a k * x ^ k - ∑ k ∈ Icc (m + 1) n, a k * x ^ k`. -/
theorem exists_pos_root_posNegSum {m n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hk₁ : ∃ k₁ ≤ m, a k₁ ≠ 0)
    (hk₂ : ∃ k₂, m + 1 ≤ k₂ ∧ k₂ ≤ n ∧ a k₂ ≠ 0) :
    ∃ x₀ ∈ Set.Ioi (0 : ℝ),
      (∑ k ∈ Finset.range (m + 1), a k * x₀ ^ k) -
          (∑ k ∈ Finset.Icc (m + 1) n, a k * x₀ ^ k) = 0 ∧
        (∀ x ∈ Set.Ioo 0 x₀,
          0 < (∑ k ∈ Finset.range (m + 1), a k * x ^ k) -
            ∑ k ∈ Finset.Icc (m + 1) n, a k * x ^ k) ∧
        (∀ x ∈ Set.Ioi x₀,
          (∑ k ∈ Finset.range (m + 1), a k * x ^ k) -
            ∑ k ∈ Finset.Icc (m + 1) n, a k * x ^ k < 0) := by
  simpa only [eval_posNegPoly] using exists_pos_root_posNegPoly ha hk₁ hk₂

/-- If a Negative-Positive single-sign-change polynomial `p` is strictly negative at `x₁ > 0`, then
`p` is strictly negative throughout `(0, x₁)`. -/
theorem neg_on_Ioo_of_neg {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) {x₁ : ℝ} (hx₁ : 0 < x₁) (heval : p.eval x₁ < 0) :
    ∀ x ∈ Set.Ioo 0 x₁, p.eval x < 0 := by
  obtain ⟨r, ⟨hr0, hr_eval⟩, _⟩ := hp.existsUnique_pos_root
  have hx₁r : x₁ < r := (hp.eval_neg_iff_lt_root hr0 hr_eval hx₁).mp heval
  exact fun x hx ↦ hp.eval_neg_of_lt_root hr_eval hx.1 (hx.2.trans hx₁r)

/-- If a Negative-Positive single-sign-change polynomial `p` is strictly positive at `x₂ > 0`, then
`p` is strictly positive throughout `(x₂, ∞)`. -/
theorem pos_on_Ioi_of_pos {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) {x₂ : ℝ} (hx₂ : 0 < x₂) (heval : 0 < p.eval x₂) :
    ∀ x ∈ Set.Ioi x₂, 0 < p.eval x := by
  obtain ⟨r, ⟨hr0, hr_eval⟩, _⟩ := hp.existsUnique_pos_root
  have hrx₂ : r < x₂ := (hp.eval_pos_iff_root_lt hr0 hr_eval hx₂).mp heval
  exact fun x hx ↦ hp.eval_pos_of_root_lt hr0 hr_eval (hrx₂.trans hx)

/-- If a Positive-Negative polynomial is strictly positive at `x₁ > 0`, then it is strictly
positive throughout `(0, x₁)`. -/
theorem posNegPoly_pos_on_Ioo_of_pos {m n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hk₁ : ∃ k₁ ≤ m, a k₁ ≠ 0)
    (hk₂ : ∃ k₂, m + 1 ≤ k₂ ∧ k₂ ≤ n ∧ a k₂ ≠ 0)
    {x₁ : ℝ} (hx₁ : 0 < x₁) (heval : 0 < (posNegPoly m n a).eval x₁) :
    ∀ x ∈ Set.Ioo 0 x₁, 0 < (posNegPoly m n a).eval x := by
  have hsign := hasSingleSignChange_neg_posNegPoly ha hk₁ hk₂
  have hneg : (-posNegPoly m n a).eval x₁ < 0 := by rwa [eval_neg, neg_lt_zero]
  intro x hx
  have hlt := neg_on_Ioo_of_neg hsign hx₁ hneg x hx
  rwa [eval_neg, neg_lt_zero] at hlt

/-- If a Positive-Negative polynomial has strictly positive constant term `a 0 > 0` and is strictly
positive at `x₁ > 0`, then it is strictly positive on the closed interval `[0, x₁]`. -/
theorem posNegPoly_pos_on_Icc_of_pos {m n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (ha₀ : 0 < a 0)
    (hk₂ : ∃ k₂, m + 1 ≤ k₂ ∧ k₂ ≤ n ∧ a k₂ ≠ 0)
    {x₁ : ℝ} (hx₁ : 0 < x₁) (heval : 0 < (posNegPoly m n a).eval x₁) :
    ∀ x ∈ Set.Icc 0 x₁, 0 < (posNegPoly m n a).eval x := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [← coeff_zero_eq_eval_zero, coeff_posNegPoly]
    simpa only [Nat.zero_le, ↓reduceIte] using ha₀
  · rcases hx.2.eq_or_lt with rfl | hxx₁
    · exact heval
    · exact posNegPoly_pos_on_Ioo_of_pos ha ⟨0, Nat.zero_le m, ha₀.ne'⟩ hk₂ hx₁ heval x ⟨hx0, hxx₁⟩

/-- If a Positive-Negative polynomial is strictly negative at `x₂ > 0`, then it is strictly
negative throughout `(x₂, ∞)`. -/
theorem posNegPoly_neg_on_Ioi_of_neg {m n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hk₁ : ∃ k₁ ≤ m, a k₁ ≠ 0)
    (hk₂ : ∃ k₂, m + 1 ≤ k₂ ∧ k₂ ≤ n ∧ a k₂ ≠ 0)
    {x₂ : ℝ} (hx₂ : 0 < x₂) (heval : (posNegPoly m n a).eval x₂ < 0) :
    ∀ x ∈ Set.Ioi x₂, (posNegPoly m n a).eval x < 0 := by
  have hsign := hasSingleSignChange_neg_posNegPoly ha hk₁ hk₂
  have hpos : 0 < (-posNegPoly m n a).eval x₂ := by rwa [eval_neg, Left.neg_pos_iff]
  intro x hx
  have hgt := pos_on_Ioi_of_pos hsign hx₂ hpos x hx
  rwa [eval_neg, Left.neg_pos_iff] at hgt

end Papers.arxiv_2305_02754
