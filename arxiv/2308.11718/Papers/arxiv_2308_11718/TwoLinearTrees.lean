module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dillon Snyder, "Products of $p$-Adic
   Valuation Trees", arXiv:2308.11718, https://arxiv.org/abs/2308.11718v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11718.LinearTrees

import Mathlib.Data.Int.ModEq
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Section 4: Scaling Linear Trees and Combining Two Linear Trees

This module formalizes the general results of Section 4 of Dillon Snyder, "Products of $p$-Adic
Valuation Trees" (`arXiv:2308.11718v1`, `CC BY 4.0`), in Lean under standard Lean axioms.

## Main declarations

- `isTerminatingWithVal_const_mul`, `hasValuationAtLeast_const_mul`, `isTerminatingWithVal_mul`,
  `hasValuationAtLeast_mul`, `isInfiniteBranch_const_mul_iff`: scaling and multiplicative
  transfer lemmas for terminating valuations, valuation bounds, and infinite branches.
- `const_mul_linear_tree`: scaling a linear tree by a nonzero rational factor $c \in \mathbb{Q}$.
- `quadProdSeq`, `quadProd_tree_of_eq_roots`, `quadProd_tree_of_second_notMem_padicInt`,
  `quadProd_tree_of_distinct_padicInt_roots`, `quadProd_tree_classification`,
  `const_mul_quadProd_tree`: classification of $p$-adic valuation trees for products of two linear
  polynomials and rational-coefficient multiples thereof.
- `erratum_quadProd_max_r_sub_one_counterexample_two`,
  `erratum_quadProd_max_r_sub_one_counterexample_three`: counterexamples showing why the index
  range in the two-distinct-roots case must be $0 \le k < r$ rather than
  $0 \le k \le \max(r - 1, 0)$ when $r = 0$.

## Source correspondence

- Lemma 4.1: `const_mul_linear_tree`.
- Theorem 4.3: `quadProd_tree_of_eq_roots`, `quadProd_tree_of_second_notMem_padicInt`,
  `quadProd_tree_of_distinct_padicInt_roots` (repaired range $0 \le k < r$),
  `quadProd_tree_classification`, and `const_mul_quadProd_tree`.

## Formalization Notes

1. In Theorem 4.3(iii), the compiled source states the initial splitting range as
   $0 \le k \le \max\{r - 1, 0\}$. When $r = 0$ (distinct roots disagreeing already modulo $p$),
   $\max\{r - 1, 0\} = 0$, so $k = 0$ falls in both the $0 \le k \le \max\{r - 1, 0\}$ clause
   ($p - 1$ terminating children) and the $k = r$ clause ($p - 2$ terminating children). The true
   range is $0 \le k < r$, formalized in `quadProd_tree_of_distinct_padicInt_roots` and witnessed
   by `erratum_quadProd_max_r_sub_one_counterexample_two` and
   `erratum_quadProd_max_r_sub_one_counterexample_three`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11718

section CombiningTwoLinearTrees

/-! ### Section 4: Scaling linear trees and combining two linear trees -/

/-- Scaling a sequence by a nonzero rational $c \neq 0$ shifts finite terminating valuations by
$\nu_p(c)$. -/
theorem isTerminatingWithVal_const_mul {S : ℕ → ℚ} {p k u : ℕ} [Fact p.Prime] {c : ℚ} {v : ℤ}
    (hc : c ≠ 0) (h : IsTerminatingWithVal S p k u v) :
    IsTerminatingWithVal (fun n ↦ c * S n) p k u (padicValRat p c + v) := by
  rw [isTerminatingWithVal_iff_ratExtVal] at h ⊢
  intro n; rw [ratExtVal_mul, ratExtVal_of_ne_zero p hc, h n, ← WithTop.coe_add]

/-- Scaling a sequence by a nonzero rational $c \neq 0$ shifts `HasValuationAtLeast` by
$\nu_p(c)$. -/
theorem hasValuationAtLeast_const_mul {S : ℕ → ℚ} {p k u : ℕ} [Fact p.Prime] {c : ℚ} {v : ℤ}
    (hc : c ≠ 0) (h : HasValuationAtLeast S p k u v) :
    HasValuationAtLeast (fun n ↦ c * S n) p k u (padicValRat p c + v) := fun n ↦ by
  rw [ratExtVal_mul, ratExtVal_of_ne_zero p hc, WithTop.coe_add]; exact add_le_add_right (h n) _

/-- Multiplying two sequences combines `IsTerminatingWithVal` additively. -/
theorem isTerminatingWithVal_mul {S₁ S₂ : ℕ → ℚ} {p k u : ℕ} [Fact p.Prime] {v₁ v₂ : ℤ}
    (h₁ : IsTerminatingWithVal S₁ p k u v₁) (h₂ : IsTerminatingWithVal S₂ p k u v₂) :
    IsTerminatingWithVal (fun n ↦ S₁ n * S₂ n) p k u (v₁ + v₂) := by
  rw [isTerminatingWithVal_iff_ratExtVal] at h₁ h₂ ⊢
  intro n; rw [ratExtVal_mul, h₁ n, h₂ n, ← WithTop.coe_add]

/-- Multiplying two sequences combines `HasValuationAtLeast` additively. -/
theorem hasValuationAtLeast_mul {S₁ S₂ : ℕ → ℚ} {p k u : ℕ} [Fact p.Prime] {v₁ v₂ : ℤ}
    (h₁ : HasValuationAtLeast S₁ p k u v₁) (h₂ : HasValuationAtLeast S₂ p k u v₂) :
    HasValuationAtLeast (fun n ↦ S₁ n * S₂ n) p k u (v₁ + v₂) := fun n ↦ by
  rw [ratExtVal_mul, WithTop.coe_add]; exact add_le_add (h₁ n) (h₂ n)

/-- Scaling a sequence by $c \neq 0$ preserves infinite branches. -/
theorem isInfiniteBranch_const_mul_iff {S : ℕ → ℚ} {p : ℕ} [Fact p.Prime] {c : ℚ} (hc : c ≠ 0)
    (w : ℕ → ℕ) :
    IsInfiniteBranch (fun n ↦ c * S n) p w ↔ IsInfiniteBranch S p w := by
  have hnt := (treeNodes_eq_of_const_mul (S := S) (p := p) hc).2.2.2.2
  simp only [isInfiniteBranch_def, hnt]

/-- Full classification of the $p$-adic valuation tree of $n \mapsto c (a n + b)$ for $a, b \in
\mathbb{Z}$ coprime, $a \neq 0$, and $c \in \mathbb{Q} \setminus \{0\}$. -/
theorem const_mul_linear_tree {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : ℚ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hgcd : Int.gcd a b = 1) :
    let S := fun n ↦ c * linearSeq a b n
    (∀ hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1,
      let α := linearRootPadicInt p a b hmem
      (∀ k, nonTerminatingTreeNodes S p k = {α.appr k}) ∧
        (∀ k, ∀ u ∈ nonTerminatingTreeNodes S p k, u = α.appr k ∧
          (∀ j < p, j ≠ α.digit k → u + j * p ^ k ∈ terminatingTreeNodes S p (k + 1) ∧
            IsTerminatingWithVal S p (k + 1) (u + j * p ^ k) (padicValRat p c + (k : ℤ))) ∧
          (u + α.digit k * p ^ k ∈ nonTerminatingTreeNodes S p (k + 1) ∧
            HasValuationAtLeast S p (k + 1) (u + α.digit k * p ^ k)
              (padicValRat p c + (k : ℤ) + 1)) ∧
          (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
            (Classical.decPred _) (Finset.range p)).card = p - 1 ∧
          (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
            (Classical.decPred _) (Finset.range p)).card = 1) ∧
        (∀ w, IsInfiniteBranch S p w ↔ w = fun k ↦ α.appr k)) ∧
    ((¬ ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) →
      IsTerminatingWithVal S p 0 0 (padicValRat p c) ∧ terminatingTreeNodes S p 0 = {0} ∧
        nonTerminatingTreeNodes S p 0 = ∅ ∧ (∀ k ≥ 1, treeNodes S p k = ∅)) := by
  intro S
  obtain ⟨ht, hnt_iff, htree_eq, hterm_eq, hnt_eq⟩ :=
    treeNodes_eq_of_const_mul (S := linearSeq a b) (p := p) hc
  refine ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩
  · let α := linearRootPadicInt p a b hmem
    refine ⟨fun k ↦ by
        dsimp only [S]; rw [← hnt_eq k, nonTerminatingTreeNodes_linearSeq ha hgcd hmem k],
      fun k u hu ↦ ?_, fun w ↦ by
        dsimp only [S]
        exact (isInfiniteBranch_const_mul_iff hc w).trans
          (linear_unique_infiniteBranch ha hgcd hmem w)⟩
    dsimp only [S] at hu ⊢; rw [← hnt_eq k] at hu
    have hs := (linear_node_splitting ha hgcd hmem k).2 u hu
    have hcards := child_filter_cards_one (fun n ↦ c * linearSeq a b n) p k u (α.digit k)
      (α.digit_lt k) (by rw [← hnt_iff (k + 1)]; exact hs.2.2.1.1.2)
      (fun j hj hjne ↦ by rw [← ht (k + 1)]; exact (hs.2.1 j hj hjne).1.2)
    exact ⟨hs.1, fun j hj hj_ne ↦ ⟨by rw [← hterm_eq (k + 1)]; exact (hs.2.1 j hj hj_ne).1,
        isTerminatingWithVal_const_mul hc (hs.2.1 j hj hj_ne).2⟩,
      ⟨by rw [← hnt_eq (k + 1)]; exact hs.2.2.1.1,
        by simpa only [add_assoc] using hasValuationAtLeast_const_mul hc hs.2.2.1.2⟩,
      hcards.1, hcards.2⟩
  · dsimp only [S]
    obtain ⟨_, _, htv0, hterm0, hnt0, hempty⟩ := linear_tree_of_notMem_padicInt ha hgcd hnot
    exact ⟨by simpa using isTerminatingWithVal_const_mul hc htv0,
      by rw [← hterm_eq 0, hterm0], by rw [← hnt_eq 0, hnt0],
      fun k hk ↦ by rw [← htree_eq k, hempty k hk]⟩

/-- The sequence $n \mapsto (a_1 n + b_1)(a_2 n + b_2)$ generated by the product of two linear
polynomials with integer coefficients. -/
def quadProdSeq (a₁ b₁ a₂ b₂ : ℤ) (n : ℕ) : ℚ := linearSeq a₁ b₁ n * linearSeq a₂ b₂ n

/-- Unfolding identity for `quadProdSeq`. -/
theorem quadProdSeq_def (a₁ b₁ a₂ b₂ : ℤ) (n : ℕ) :
    quadProdSeq a₁ b₁ a₂ b₂ n = linearSeq a₁ b₁ n * linearSeq a₂ b₂ n := rfl

/-- Evaluation of `quadProdSeq`. -/
@[simp, grind =]
theorem quadProdSeq_apply (a₁ b₁ a₂ b₂ : ℤ) (n : ℕ) :
    quadProdSeq a₁ b₁ a₂ b₂ n = linearSeq a₁ b₁ n * linearSeq a₂ b₂ n := rfl

/-- Symmetry of `quadProdSeq` in its two linear factors. -/
theorem quadProdSeq_comm (a₁ b₁ a₂ b₂ : ℤ) :
    quadProdSeq a₁ b₁ a₂ b₂ = quadProdSeq a₂ b₂ a₁ b₁ := by ext n; simp [quadProdSeq, mul_comm]

/-- Product of two linear factors with equal rational roots $-b_1/a_1 = -b_2/a_2$: the tree
nodes match those of $a_1 n + b_1$, while terminating valuations and lower bounds double. -/
theorem quadProd_tree_of_eq_roots {p : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hgcd₁ : Int.gcd a₁ b₁ = 1) (hgcd₂ : Int.gcd a₂ b₂ = 1)
    (heq : -(b₁ : ℚ) / (a₁ : ℚ) = -(b₂ : ℚ) / (a₂ : ℚ)) :
    (∀ k c, IsTerminatingNode (linearSeq a₁ b₁) p k c ↔
        IsTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p k c) ∧
      (∀ k c, IsNonTerminatingNode (linearSeq a₁ b₁) p k c ↔
        IsNonTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p k c) ∧
      (∀ k, treeNodes (linearSeq a₁ b₁) p k = treeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
      (∀ k, terminatingTreeNodes (linearSeq a₁ b₁) p k =
        terminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
      (∀ k, nonTerminatingTreeNodes (linearSeq a₁ b₁) p k =
        nonTerminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
      (∀ n, ratExtVal p (quadProdSeq a₁ b₁ a₂ b₂ n) = 2 • ratExtVal p (linearSeq a₁ b₁ n)) ∧
      (∀ k u v, IsTerminatingWithVal (linearSeq a₁ b₁) p k u v ↔
        IsTerminatingWithVal (quadProdSeq a₁ b₁ a₂ b₂) p k u (2 * v)) ∧
      (∀ k u v, HasValuationAtLeast (linearSeq a₁ b₁) p k u v ↔
        HasValuationAtLeast (quadProdSeq a₁ b₁ a₂ b₂) p k u (2 * v)) := by
  have hcross : a₁ * b₂ = a₂ * b₁ := Int.cast_injective (α := ℚ) (by
    have ha₁_q : (a₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha₁
    have ha₂_q : (a₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha₂
    push_cast; field_simp [ha₁_q, ha₂_q] at heq; linarith)
  have hd₁₂ : a₁ ∣ a₂ :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hgcd₁).dvd_of_dvd_mul_right
      ⟨b₂, by linear_combination -hcross⟩
  have hd₂₁ : a₂ ∣ a₁ :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hgcd₂).dvd_of_dvd_mul_right
      ⟨b₁, by linear_combination hcross⟩
  have hcases : (∀ n, linearSeq a₂ b₂ n = linearSeq a₁ b₁ n) ∨
      (∀ n, linearSeq a₂ b₂ n = -linearSeq a₁ b₁ n) := by
    rcases Int.associated_iff.mp (associated_of_dvd_dvd hd₂₁ hd₁₂) with h | h
    · exact Or.inl fun n ↦ by
        have hb : b₂ = b₁ := Int.eq_of_mul_eq_mul_left ha₁ (by rw [hcross, h])
        rw [linearSeq_apply, linearSeq_apply, h, hb]
    · exact Or.inr fun n ↦ by
        have hb : b₂ = -b₁ := Int.eq_of_mul_eq_mul_left ha₁ (by rw [hcross, h]; ring)
        rw [linearSeq_apply, linearSeq_apply, h, hb]; push_cast; ring
  have hval_eq : ∀ n, ratExtVal p (quadProdSeq a₁ b₁ a₂ b₂ n) =
      ratExtVal p ((linearSeq a₁ b₁ n) ^ 2) := fun n ↦ by
    rw [quadProdSeq_apply, sq, ratExtVal_mul, ratExtVal_mul]
    rcases hcases with h | h; exacts [by rw [h n], by rw [h n, ratExtVal_neg]]
  have hval_two : ∀ n, ratExtVal p (quadProdSeq a₁ b₁ a₂ b₂ n) =
      2 • ratExtVal p (linearSeq a₁ b₁ n) := fun n ↦ by rw [hval_eq, ratExtVal_pow]
  obtain ⟨ht1, hnt1, htree1, hterm1, hntree1⟩ := treeNodes_eq_of_sq (S := linearSeq a₁ b₁) (p := p)
  obtain ⟨ht2, hnt2, htree2, hterm2, hntree2⟩ := treeNodes_eq_of_ratExtVal_eq hval_eq
  refine ⟨fun k c ↦ (ht1 k c).trans (ht2 k c), fun k c ↦ (hnt1 k c).trans (hnt2 k c),
    fun k ↦ (htree1 k).trans (htree2 k), fun k ↦ (hterm1 k).trans (hterm2 k),
    fun k ↦ (hntree1 k).trans (hntree2 k), hval_two, fun k u v ↦ ?_,
    fun k u v ↦ ?_⟩
  · simp only [isTerminatingWithVal_iff_ratExtVal]
    refine ⟨fun hv n ↦ by rw [hval_two, two_smul, hv, ← WithTop.coe_add, two_mul], fun hv n ↦ ?_⟩
    have hn := hv n; rw [hval_two, two_smul] at hn
    cases hx : ratExtVal p (linearSeq a₁ b₁ (u + n * p ^ k)) with
    | top => rw [hx, WithTop.top_add] at hn; exact absurd hn WithTop.top_ne_coe
    | coe w =>
      rw [hx, ← WithTop.coe_add, WithTop.coe_inj] at hn
      exact congrArg WithTop.some (by omega)
  · refine ⟨fun hv n ↦ by
        rw [hval_two, two_smul, two_mul, WithTop.coe_add]; exact add_le_add (hv n) (hv n),
      fun hv n ↦ ?_⟩
    have hn := hv n; rw [hval_two, two_smul] at hn
    cases hx : ratExtVal p (linearSeq a₁ b₁ (u + n * p ^ k)) with
    | top => exact le_top
    | coe w =>
      rw [hx, ← WithTop.coe_add, WithTop.coe_le_coe] at hn
      rw [WithTop.coe_le_coe]; omega

/-- Product of two linear factors when the second root $-b_2/a_2$ is not in $\mathbb{Z}_p$:
the entire tree and all terminating valuations coincide with those of $a_1 n + b_1$. -/
theorem quadProd_tree_of_second_notMem_padicInt {p : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ : ℤ}
    (ha₂ : a₂ ≠ 0) (hgcd₂ : Int.gcd a₂ b₂ = 1)
    (hnot₂ : ¬ ‖(-(b₂ : ℚ) / (a₂ : ℚ) : ℚ_[p])‖ ≤ 1) :
    (∀ k c, IsTerminatingNode (linearSeq a₁ b₁) p k c ↔
        IsTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p k c) ∧
      (∀ k c, IsNonTerminatingNode (linearSeq a₁ b₁) p k c ↔
        IsNonTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p k c) ∧
      (∀ k, treeNodes (linearSeq a₁ b₁) p k = treeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
      (∀ k, terminatingTreeNodes (linearSeq a₁ b₁) p k =
        terminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
      (∀ k, nonTerminatingTreeNodes (linearSeq a₁ b₁) p k =
        nonTerminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
      (∀ k u v, IsTerminatingWithVal (linearSeq a₁ b₁) p k u v ↔
        IsTerminatingWithVal (quadProdSeq a₁ b₁ a₂ b₂) p k u v) ∧
      (∀ k u v, HasValuationAtLeast (linearSeq a₁ b₁) p k u v ↔
        HasValuationAtLeast (quadProdSeq a₁ b₁ a₂ b₂) p k u v) := by
  have h2 := (linear_tree_of_notMem_padicInt ha₂ hgcd₂ hnot₂).2.1
  have hval_eq : ∀ n,
      ratExtVal p (quadProdSeq a₁ b₁ a₂ b₂ n) = ratExtVal p (linearSeq a₁ b₁ n) := fun n ↦ by
    have hn2 := h2 (n : ℤ); rw [quadProdSeq_apply, ratExtVal_mul,
      show ratExtVal p (linearSeq a₂ b₂ n) = 0 from by
        rw [linearSeq_eq_intCast, ratExtVal_intCast_of_ne_zero p hn2.1, hn2.2]; rfl, add_zero]
  obtain ⟨ht, hnt, htree, hterm, hntree⟩ := treeNodes_eq_of_ratExtVal_eq hval_eq
  exact ⟨ht, hnt, htree, hterm, hntree,
    fun k u v ↦ by simp only [isTerminatingWithVal_iff_ratExtVal, hval_eq],
    fun k u v ↦ by simp only [hasValuationAtLeast_def, hval_eq]⟩

private lemma padicInt_pow_dvd_sub_iff_appr_eq {p : ℕ} [Fact p.Prime] (α₁ α₂ : ℤ_[p]) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ α₁ - α₂ ↔ α₁.appr k = α₂.appr k := by
  have hd₁ := PadicInt.dvd_sub_appr α₁ k; have hd₂ := PadicInt.dvd_sub_appr α₂ k
  have hdiff : (p : ℤ_[p]) ^ k ∣ α₁ - α₂ ↔
      (p : ℤ_[p]) ^ k ∣ (α₁.appr k : ℤ_[p]) - (α₂.appr k : ℤ_[p]) :=
    ⟨fun h ↦ by
      rw [show (α₁.appr k : ℤ_[p]) - (α₂.appr k : ℤ_[p]) =
        (α₁ - α₂) - (α₁ - (α₁.appr k : ℤ_[p])) + (α₂ - (α₂.appr k : ℤ_[p])) by ring]
      exact dvd_add (dvd_sub h hd₁) hd₂,
     fun h ↦ by
      rw [show α₁ - α₂ = ((α₁.appr k : ℤ_[p]) - (α₂.appr k : ℤ_[p])) +
        (α₁ - (α₁.appr k : ℤ_[p])) - (α₂ - (α₂.appr k : ℤ_[p])) by ring]
      exact dvd_sub (dvd_add h hd₁) hd₂⟩
  rw [hdiff, show (α₁.appr k : ℤ_[p]) - (α₂.appr k : ℤ_[p]) =
      (((α₁.appr k : ℤ) - (α₂.appr k : ℤ) : ℤ) : ℤ_[p]) from by push_cast; rfl,
    PadicInt.pow_p_dvd_int_iff, ← Nat.cast_pow, ← Int.modEq_iff_dvd,
    Int.natCast_modEq_iff, Nat.ModEq.comm]
  change α₁.appr k % p ^ k = α₂.appr k % p ^ k ↔ _
  rw [Nat.mod_eq_of_lt (α₁.appr_lt k), Nat.mod_eq_of_lt (α₂.appr_lt k)]

private lemma distinct_padicInt_valuation_spec {p : ℕ} [hp : Fact p.Prime] {α₁ α₂ : ℤ_[p]}
    (hne : α₁ ≠ α₂) :
    let r := (α₁ - α₂).valuation
    (∀ k ≤ r, α₁.appr k = α₂.appr k) ∧ (∀ k ≥ r + 1, α₁.appr k ≠ α₂.appr k) ∧
      α₁.digit r ≠ α₂.digit r ∧
      (∀ r' : ℕ, (α₁.appr r' = α₂.appr r' ∧ α₁.appr (r' + 1) ≠ α₂.appr (r' + 1)) → r' = r) := by
  intro r; have hsub_ne : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdvd_r : (p : ℤ_[p]) ^ r ∣ α₁ - α₂ :=
    ⟨(PadicInt.unitCoeff hsub_ne : ℤ_[p]), (PadicInt.unitCoeff_spec hsub_ne).trans (mul_comm _ _)⟩
  have hndvd_r1 : ¬ (p : ℤ_[p]) ^ (r + 1) ∣ α₁ - α₂ := fun hdvd ↦ by
    have hnorm := (PadicInt.norm_le_pow_iff_mem_span_pow _ (r + 1)).mpr
      (Ideal.mem_span_singleton.mpr hdvd)
    rw [PadicInt.norm_eq_zpow_neg_valuation hsub_ne] at hnorm
    have h1p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    exact (not_le_of_gt (zpow_lt_zpow_right₀ h1p (by omega : (-((r + 1 : ℕ) : ℤ)) < -(r : ℤ))))
      hnorm
  have hle : ∀ k ≤ r, α₁.appr k = α₂.appr k := fun k hk ↦
    (padicInt_pow_dvd_sub_iff_appr_eq α₁ α₂ k).mp (dvd_trans (pow_dvd_pow _ hk) hdvd_r)
  have hge : ∀ k ≥ r + 1, α₁.appr k ≠ α₂.appr k := fun k hk heq ↦
    hndvd_r1 (dvd_trans (pow_dvd_pow _ hk) ((padicInt_pow_dvd_sub_iff_appr_eq α₁ α₂ k).mpr heq))
  have hdig : α₁.digit r ≠ α₂.digit r := fun hdeq ↦ hge (r + 1) le_rfl (by
    rw [PadicInt.appr_succ_eq_add_digit_mul_pow α₁ r,
      PadicInt.appr_succ_eq_add_digit_mul_pow α₂ r, hle r le_rfl, hdeq])
  refine ⟨hle, hge, hdig, fun r' ⟨hr', hr1'⟩ ↦ ?_⟩
  by_contra hne_r; rcases lt_or_gt_of_ne hne_r with hlt | hgt
  exacts [hr1' (hle (r' + 1) hlt), hge r' hgt hr']

private lemma withTop_add_lt_natCast_add {x y : WithTop ℤ} {a b : ℕ}
    (hx : x < ((a : ℕ) : WithTop ℤ)) (hy : y < ((b : ℕ) : WithTop ℤ)) :
    x + y < (((a + b : ℕ) : ℕ) : WithTop ℤ) := by
  cases x with
  | top => exact absurd hx not_top_lt
  | coe x₀ => cases y with
    | top => exact absurd hy not_top_lt
    | coe y₀ =>
      have hx' := WithTop.coe_lt_coe.mp hx; have hy' := WithTop.coe_lt_coe.mp hy
      rw [← WithTop.coe_add, show (((a + b : ℕ) : ℕ) : WithTop ℤ) =
        (((a + b : ℕ) : ℤ) : WithTop ℤ) from rfl, WithTop.coe_lt_coe]
      push_cast at hx' hy' ⊢; omega

private lemma add_mul_pow_eq_iff {p k c₁ c₂ j₁ j₂ : ℕ} (hc₁ : c₁ < p ^ k) (hc₂ : c₂ < p ^ k) :
    c₁ + j₁ * p ^ k = c₂ + j₂ * p ^ k ↔ c₁ = c₂ ∧ j₁ = j₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  have hmod := congrArg (· % p ^ k) heq
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hmod
  subst hmod; exact ⟨rfl, Nat.mul_right_cancel (Nat.lt_of_le_of_lt (Nat.zero_le c₁) hc₁)
    (Nat.add_left_cancel heq)⟩

private lemma quadProd_appr_isNonTerminatingNode {p : ℕ} [hp : Fact p.Prime] {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hgcd₁ : Int.gcd a₁ b₁ = 1) (hgcd₂ : Int.gcd a₂ b₂ = 1)
    (h₁ : ‖(-(b₁ : ℚ) / (a₁ : ℚ) : ℚ_[p])‖ ≤ 1)
    (h₂ : ‖(-(b₂ : ℚ) / (a₂ : ℚ) : ℚ_[p])‖ ≤ 1) (l : ℕ) :
    IsNonTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p l
      ((linearRootPadicInt p a₁ b₁ h₁).appr l) := by
  let α₁ := linearRootPadicInt p a₁ b₁ h₁; let α₂ := linearRootPadicInt p a₂ b₂ h₂
  have hp2 : 2 ≤ p := hp.out.two_le
  let j₁ : ℕ := if α₁.digit l = 0 then 1 else 0
  let j₂ : ℕ := if α₂.digit (l + 1) = 0 then 1 else 0
  have hj₁_ne : j₁ ≠ α₁.digit l := by dsimp [j₁]; split_ifs <;> omega
  have hj₂ : j₂ < p := by dsimp [j₂]; split_ifs <;> omega
  have hj₂_ne : j₂ ≠ α₂.digit (l + 1) := by dsimp [j₂]; split_ifs <;> omega
  let s : ℕ := 2 * l + 3; obtain ⟨n₁, hn₁⟩ := α₁.dvd_appr_sub_appr l s (by omega)
  have hm₁_eq : α₁.appr s = α₁.appr l + n₁ * p ^ l := by
    rw [mul_comm n₁ (p ^ l), ← hn₁, Nat.add_sub_of_le (α₁.appr_mono (by omega : l ≤ s))]
  have hm₁_ge : ((s : ℕ) : WithTop ℤ) ≤
      ratExtVal p (quadProdSeq a₁ b₁ a₂ b₂ (α₁.appr l + n₁ * p ^ l)) := by
    rw [quadProdSeq_apply, ratExtVal_mul]
    have hv₁ : ((s : ℕ) : WithTop ℤ) ≤ ratExtVal p (linearSeq a₁ b₁ (α₁.appr l + n₁ * p ^ l)) := by
      rw [← hm₁_eq, natCast_le_ratExtVal_linearSeq_iff_modEq ha₁ hgcd₁ h₁]
    have hv₂ : ((0 : ℕ) : WithTop ℤ) ≤ ratExtVal p (linearSeq a₂ b₂ (α₁.appr l + n₁ * p ^ l)) := by
      rw [natCast_le_ratExtVal_linearSeq_iff_modEq ha₂ hgcd₂ h₂, pow_zero]; exact Nat.modEq_one
    simpa using add_le_add hv₁ hv₂
  let n₂ : ℕ := j₁ + j₂ * p
  have hm₂_eq : α₁.appr l + n₂ * p ^ l = α₁.appr l + j₁ * p ^ l + j₂ * p ^ (l + 1) := by
    dsimp [n₂]; rw [pow_succ']; ring
  have hlt_l1 : α₁.appr l + j₁ * p ^ l < p ^ (l + 1) := by
    have := α₁.appr_lt l; have hj₁ : j₁ < p := by dsimp [j₁]; split_ifs <;> omega
    rw [pow_succ']; nlinarith
  have hlt_l2 : α₁.appr l + j₁ * p ^ l + j₂ * p ^ (l + 1) < p ^ (l + 2) := by
    calc α₁.appr l + j₁ * p ^ l + j₂ * p ^ (l + 1) < p ^ (l + 1) + j₂ * p ^ (l + 1) :=
        Nat.add_lt_add_right hlt_l1 _
      _ = (j₂ + 1) * p ^ (l + 1) := by ring
      _ ≤ p * p ^ (l + 1) := Nat.mul_le_mul_right _ hj₂
      _ = p ^ (l + 2) := (pow_succ' p (l + 1)).symm
  have hv₁_m₂ : ratExtVal p (linearSeq a₁ b₁ (α₁.appr l + n₂ * p ^ l)) <
      ((l + 1 : ℕ) : WithTop ℤ) := by
    rw [lt_iff_not_ge, natCast_le_ratExtVal_linearSeq_iff_modEq ha₁ hgcd₁ h₁, hm₂_eq]
    intro hmod; change (α₁.appr l + j₁ * p ^ l + j₂ * p ^ (l + 1)) % p ^ (l + 1) =
      α₁.appr (l + 1) % p ^ (l + 1) at hmod
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_l1, Nat.mod_eq_of_lt (α₁.appr_lt (l + 1)),
      PadicInt.appr_succ_eq_add_digit_mul_pow α₁ l] at hmod
    exact hj₁_ne (Nat.mul_right_cancel (pow_pos hp.out.pos l) (Nat.add_left_cancel hmod))
  have hv₂_m₂ : ratExtVal p (linearSeq a₂ b₂ (α₁.appr l + n₂ * p ^ l)) <
      ((l + 2 : ℕ) : WithTop ℤ) := by
    rw [lt_iff_not_ge, natCast_le_ratExtVal_linearSeq_iff_modEq ha₂ hgcd₂ h₂, hm₂_eq]
    intro hmod; change (α₁.appr l + j₁ * p ^ l + j₂ * p ^ (l + 1)) % p ^ (l + 2) =
      α₂.appr (l + 2) % p ^ (l + 2) at hmod
    rw [Nat.mod_eq_of_lt hlt_l2, Nat.mod_eq_of_lt (α₂.appr_lt (l + 2)),
      PadicInt.appr_succ_eq_add_digit_mul_pow α₂ (l + 1)] at hmod
    exact hj₂_ne ((add_mul_pow_eq_iff hlt_l1 (α₂.appr_lt (l + 1))).mp hmod).2
  exact ⟨n₁, n₂, fun heq ↦ (not_le_of_gt (by
    rw [quadProdSeq_apply, ratExtVal_mul, show s = (l + 1) + (l + 2) by omega]
    exact withTop_add_lt_natCast_add hv₁_m₂ hv₂_m₂)) (heq ▸ hm₁_ge)⟩

private lemma linearSeq_terminating_past_split {p : ℕ} [Fact p.Prime] {a₂ b₂ : ℤ}
    (ha₂ : a₂ ≠ 0) (hgcd₂ : Int.gcd a₂ b₂ = 1) (h₂ : ‖(-(b₂ : ℚ) / (a₂ : ℚ) : ℚ_[p])‖ ≤ 1)
    {α₁ : ℤ_[p]} {r k j : ℕ}
    (hr_eq : α₁.appr r = (linearRootPadicInt p a₂ b₂ h₂).appr r)
    (hr_dig : α₁.digit r ≠ (linearRootPadicInt p a₂ b₂ h₂).digit r) (hk : r + 1 ≤ k) :
    IsTerminatingWithVal (linearSeq a₂ b₂) p (k + 1) (α₁.appr k + j * p ^ k) (r : ℤ) := by
  let α₂ := linearRootPadicInt p a₂ b₂ h₂; rw [isTerminatingWithVal_iff_ratExtVal]; intro m
  rw [show ((r : ℤ) : WithTop ℤ) = ((r : ℕ) : WithTop ℤ) from rfl,
    ratExtVal_linearSeq_eq_natCast_iff_modEq ha₂ hgcd₂ h₂]
  have hmul : α₁.appr k + j * p ^ k + m * p ^ (k + 1) = α₁.appr k + (j + m * p) * p ^ k := by
    rw [pow_succ']; ring
  refine ⟨?_, fun hmod ↦ ?_⟩
  · obtain ⟨t, ht⟩ := dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : r ≤ k)) (j + m * p)
    change (α₁.appr k + j * p ^ k + m * p ^ (k + 1)) % p ^ r = α₂.appr r % p ^ r
    rw [hmul, ht, mul_comm (p ^ r) t, Nat.add_mul_mod_self_right,
      α₁.appr_mod_pow (by omega), hr_eq, Nat.mod_eq_of_lt (α₂.appr_lt r)]
  · obtain ⟨t, ht⟩ := dvd_mul_of_dvd_right (pow_dvd_pow p hk) (j + m * p)
    change (α₁.appr k + j * p ^ k + m * p ^ (k + 1)) % p ^ (r + 1) =
      α₂.appr (r + 1) % p ^ (r + 1) at hmod
    rw [hmul, ht, mul_comm (p ^ (r + 1)) t, Nat.add_mul_mod_self_right, α₁.appr_mod_pow hk,
      Nat.mod_eq_of_lt (α₂.appr_lt (r + 1)), PadicInt.appr_succ_eq_add_digit_mul_pow α₁ r,
      PadicInt.appr_succ_eq_add_digit_mul_pow α₂ r, hr_eq] at hmod
    exact hr_dig (Nat.mul_right_cancel (pow_pos (Fact.out : p.Prime).pos r)
      (Nat.add_left_cancel hmod))

private lemma quadProd_branch_ge_split {p : ℕ} [Fact p.Prime] {a b a' b' : ℤ}
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hgcd : Int.gcd a b = 1) (hgcd' : Int.gcd a' b' = 1)
    (hm : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) (hm' : ‖(-(b' : ℚ) / (a' : ℚ) : ℚ_[p])‖ ≤ 1)
    {r k : ℕ} (hk : r + 1 ≤ k)
    (hr_e : (linearRootPadicInt p a b hm).appr r = (linearRootPadicInt p a' b' hm').appr r)
    (hr_d : (linearRootPadicInt p a b hm).digit r ≠ (linearRootPadicInt p a' b' hm').digit r) :
    let S := quadProdSeq a b a' b'; let α := linearRootPadicInt p a b hm
    (∀ j < p, j ≠ α.digit k →
      IsTerminatingWithVal S p (k + 1) (α.appr k + j * p ^ k) ((k : ℤ) + (r : ℤ))) ∧
    HasValuationAtLeast S p (k + 1) (α.appr k + α.digit k * p ^ k) ((k : ℤ) + 1 + (r : ℤ)) := by
  intro S α; refine ⟨fun j hj hjne ↦ isTerminatingWithVal_mul
      (linearSeq_child_terminating ha hgcd hm k j hj hjne)
      (linearSeq_terminating_past_split ha' hgcd' hm' hr_e hr_d hk (j := j)), ?_⟩
  have h2' := linearSeq_terminating_past_split ha' hgcd' hm' hr_e hr_d hk (j := α.digit k)
  exact hasValuationAtLeast_mul (linearSeq_child_hasValAtLeast ha hgcd hm k)
    (fun m ↦ by rw [isTerminatingWithVal_iff_ratExtVal] at h2'; rw [h2' m])

private lemma quadProd_nonTerminatingTreeNodes_eq {p : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hgcd₁ : Int.gcd a₁ b₁ = 1) (hgcd₂ : Int.gcd a₂ b₂ = 1)
    (h₁ : ‖(-(b₁ : ℚ) / (a₁ : ℚ) : ℚ_[p])‖ ≤ 1) (h₂ : ‖(-(b₂ : ℚ) / (a₂ : ℚ) : ℚ_[p])‖ ≤ 1)
    (hne : -(b₁ : ℚ) / (a₁ : ℚ) ≠ -(b₂ : ℚ) / (a₂ : ℚ)) :
    let α₁ := linearRootPadicInt p a₁ b₁ h₁; let α₂ := linearRootPadicInt p a₂ b₂ h₂
    let r := (α₁ - α₂).valuation
    (∀ k ≤ r, nonTerminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k = {α₁.appr k}) ∧
      (∀ k ≥ r + 1,
        nonTerminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k = {α₁.appr k, α₂.appr k}) := by
  intro α₁ α₂ r
  have hα_ne : α₁ ≠ α₂ := fun h ↦ hne (Rat.cast_injective (α := ℚ_[p]) (by
    have hq := congrArg (Subtype.val : ℤ_[p] → ℚ_[p]) h
    rw [coe_linearRootPadicInt, coe_linearRootPadicInt] at hq; push_cast at hq ⊢; exact hq))
  obtain ⟨hr_le, _, hr_dig, _⟩ := distinct_padicInt_valuation_spec hα_ne
  change (∀ k ≤ r, _ = {α₁.appr k}) ∧ (∀ k ≥ r + 1, _ = {α₁.appr k, α₂.appr k})
  have hnt₁ := quadProd_appr_isNonTerminatingNode ha₁ ha₂ hgcd₁ hgcd₂ h₁ h₂
  have hnt₂ : ∀ k, IsNonTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p k (α₂.appr k) := fun k ↦ by
    rw [quadProdSeq_comm]; exact quadProd_appr_isNonTerminatingNode ha₂ ha₁ hgcd₂ hgcd₁ h₂ h₁ k
  have step : ∀ (k : ℕ) (α : ℤ_[p]),
      IsNonTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p (k + 1) (α.appr (k + 1)) →
      α.appr k ∈ nonTerminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k →
      α.appr (k + 1) ∈ nonTerminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p (k + 1) :=
    fun k α hnt h0 ↦ ⟨by rw [treeNodes_succ]; exact ⟨α.appr k, h0.1, h0.2, α.digit k,
      α.digit_lt k, PadicInt.appr_succ_eq_add_digit_mul_pow α k⟩, hnt⟩
  have hmain : ∀ k : ℕ, nonTerminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k =
      if k ≤ r then {α₁.appr k} else {α₁.appr k, α₂.appr k} := fun k ↦ by
    induction k with
    | zero =>
      rw [ite_eq_left (Nat.zero_le r)]; have ha0 : α₁.appr 0 = 0 := by simp
      ext c; simp only [mem_nonTerminatingTreeNodes_iff, treeNodes_zero, Set.mem_singleton_iff]
      rw [ha0]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by subst h; rw [← ha0]; exact hnt₁ 0⟩⟩
    | succ k ih =>
      ext u; constructor
      · rintro ⟨hu_tr, hu_nt⟩; rw [treeNodes_succ] at hu_tr
        rcases hu_tr with ⟨c, hc_t, hc_nt, j, hj, rfl⟩
        have hc : c ∈ nonTerminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k := ⟨hc_t, hc_nt⟩
        have kill := isNonTerminatingNode_iff_not_isTerminatingNode.mp hu_nt
        split_ifs with hk1
        · have hk_le : k ≤ r := by omega
          rw [ite_eq_left hk_le] at ih; rw [ih, Set.mem_singleton_iff] at hc; subst hc
          by_cases hj₁ : j = α₁.digit k
          · rw [hj₁, PadicInt.appr_succ_eq_add_digit_mul_pow α₁ k]; rfl
          · exfalso; have hdig : α₁.digit k = α₂.digit k := by
              have h11 := hr_le (k + 1) hk1
              rw [PadicInt.appr_succ_eq_add_digit_mul_pow α₁ k,
                PadicInt.appr_succ_eq_add_digit_mul_pow α₂ k, hr_le k hk_le] at h11
              exact Nat.mul_right_cancel (pow_pos (Fact.out : p.Prime).pos k)
                (Nat.add_left_cancel h11)
            have ht2 := linearSeq_child_terminating ha₂ hgcd₂ h₂ k j hj (hdig ▸ hj₁)
            rw [← hr_le k hk_le] at ht2; exact kill (isTerminatingWithVal_mul
              (linearSeq_child_terminating ha₁ hgcd₁ h₁ k j hj hj₁) ht2).isTerminatingNode
        · by_cases hkr : k = r
          · subst hkr; rw [ite_eq_left le_rfl] at ih; rw [ih, Set.mem_singleton_iff] at hc; subst hc
            by_cases hj₁ : j = α₁.digit r
            · left; rw [hj₁, PadicInt.appr_succ_eq_add_digit_mul_pow α₁ r]
            · by_cases hj₂ : j = α₂.digit r
              · right; rw [hj₂, hr_le r le_rfl, PadicInt.appr_succ_eq_add_digit_mul_pow α₂ r]; rfl
              · exfalso; have ht2 := linearSeq_child_terminating ha₂ hgcd₂ h₂ r j hj hj₂
                rw [← hr_le r le_rfl] at ht2; exact kill (isTerminatingWithVal_mul
                  (linearSeq_child_terminating ha₁ hgcd₁ h₁ r j hj hj₁) ht2).isTerminatingNode
          · have hk_gt : r + 1 ≤ k := by omega
            rw [ite_eq_right (by omega)] at ih
            rw [ih, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
            rcases hc with rfl | rfl
            · by_cases hj₁ : j = α₁.digit k
              · left; rw [hj₁, PadicInt.appr_succ_eq_add_digit_mul_pow α₁ k]
              · exact absurd ((quadProd_branch_ge_split ha₁ ha₂ hgcd₁ hgcd₂ h₁ h₂ hk_gt
                  (hr_le r le_rfl) hr_dig).1 j hj hj₁).isTerminatingNode kill
            · by_cases hj₂ : j = α₂.digit k
              · right; rw [hj₂, PadicInt.appr_succ_eq_add_digit_mul_pow α₂ k]; rfl
              · exfalso; have htv := (quadProd_branch_ge_split ha₂ ha₁ hgcd₂ hgcd₁ h₂ h₁ hk_gt
                  (hr_le r le_rfl).symm hr_dig.symm).1 j hj hj₂
                rw [quadProdSeq_comm] at htv; exact kill htv.isTerminatingNode
      · split_ifs with hk1
        · rw [ite_eq_left (by omega)] at ih; rintro rfl
          exact step k α₁ (hnt₁ (k + 1)) (by rw [ih]; rfl)
        · by_cases hkr : k = r
          · subst hkr; rw [ite_eq_left le_rfl] at ih; rintro (rfl | rfl)
            exacts [step r α₁ (hnt₁ (r + 1)) (by rw [ih]; rfl),
              step r α₂ (hnt₂ (r + 1)) (by rw [ih, ← hr_le r le_rfl]; rfl)]
          · rw [ite_eq_right (by omega)] at ih; rintro (rfl | rfl)
            exacts [step k α₁ (hnt₁ (k + 1)) (by rw [ih]; simp),
              step k α₂ (hnt₂ (k + 1)) (by rw [ih]; simp)]
  exact ⟨fun k hk ↦ by rw [hmain k, ite_eq_left hk],
    fun k hk ↦ by rw [hmain k, ite_eq_right (by omega)]⟩

/-- Product of two linear factors with distinct roots in $\mathbb{Z}_p$ (repaired index bound
$0 \le k < r$): complete splitting behavior for $k < r$, $k = r$, and $k \ge r + 1$, together with
exact characterization of the two infinite branches. -/
theorem quadProd_tree_of_distinct_padicInt_roots {p : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hgcd₁ : Int.gcd a₁ b₁ = 1) (hgcd₂ : Int.gcd a₂ b₂ = 1)
    (h₁ : ‖(-(b₁ : ℚ) / (a₁ : ℚ) : ℚ_[p])‖ ≤ 1) (h₂ : ‖(-(b₂ : ℚ) / (a₂ : ℚ) : ℚ_[p])‖ ≤ 1)
    (hne : -(b₁ : ℚ) / (a₁ : ℚ) ≠ -(b₂ : ℚ) / (a₂ : ℚ)) :
    let S := quadProdSeq a₁ b₁ a₂ b₂; let α₁ := linearRootPadicInt p a₁ b₁ h₁
    let α₂ := linearRootPadicInt p a₂ b₂ h₂; let r := (α₁ - α₂).valuation
    (α₁.appr r = α₂.appr r ∧ α₁.appr (r + 1) ≠ α₂.appr (r + 1) ∧ α₁.digit r ≠ α₂.digit r ∧
      (∀ r' : ℕ, (α₁.appr r' = α₂.appr r' ∧ α₁.appr (r' + 1) ≠ α₂.appr (r' + 1)) → r' = r)) ∧
    (∀ k < r, nonTerminatingTreeNodes S p k = {α₁.appr k} ∧
      ∀ u ∈ nonTerminatingTreeNodes S p k, u = α₁.appr k ∧
        (∀ j < p, j ≠ α₁.digit k → u + j * p ^ k ∈ terminatingTreeNodes S p (k + 1) ∧
          IsTerminatingWithVal S p (k + 1) (u + j * p ^ k) (2 * (k : ℤ))) ∧
        (u + α₁.digit k * p ^ k ∈ nonTerminatingTreeNodes S p (k + 1) ∧
          HasValuationAtLeast S p (k + 1) (u + α₁.digit k * p ^ k) (2 * ((k : ℤ) + 1))) ∧
        (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
          (Classical.decPred _) (Finset.range p)).card = p - 1 ∧
        (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
          (Classical.decPred _) (Finset.range p)).card = 1) ∧
    (nonTerminatingTreeNodes S p r = {α₁.appr r} ∧
      ∀ u ∈ nonTerminatingTreeNodes S p r, u = α₁.appr r ∧
        (∀ j < p, j ≠ α₁.digit r → j ≠ α₂.digit r →
          u + j * p ^ r ∈ terminatingTreeNodes S p (r + 1) ∧
          IsTerminatingWithVal S p (r + 1) (u + j * p ^ r) (2 * (r : ℤ))) ∧
        (u + α₁.digit r * p ^ r ∈ nonTerminatingTreeNodes S p (r + 1) ∧
          HasValuationAtLeast S p (r + 1) (u + α₁.digit r * p ^ r) (2 * (r : ℤ) + 1)) ∧
        (u + α₂.digit r * p ^ r ∈ nonTerminatingTreeNodes S p (r + 1) ∧
          HasValuationAtLeast S p (r + 1) (u + α₂.digit r * p ^ r) (2 * (r : ℤ) + 1)) ∧
        (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (r + 1) (u + j * p ^ r))
          (Classical.decPred _) (Finset.range p)).card = p - 2 ∧
        (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (r + 1) (u + j * p ^ r))
          (Classical.decPred _) (Finset.range p)).card = 2) ∧
    (∀ k ≥ r + 1, nonTerminatingTreeNodes S p k = {α₁.appr k, α₂.appr k} ∧ α₁.appr k ≠ α₂.appr k ∧
      ∀ u ∈ nonTerminatingTreeNodes S p k,
        (u = α₁.appr k →
          (∀ j < p, j ≠ α₁.digit k → u + j * p ^ k ∈ terminatingTreeNodes S p (k + 1) ∧
            IsTerminatingWithVal S p (k + 1) (u + j * p ^ k) ((k : ℤ) + (r : ℤ))) ∧
          (u + α₁.digit k * p ^ k ∈ nonTerminatingTreeNodes S p (k + 1) ∧
            HasValuationAtLeast S p (k + 1) (u + α₁.digit k * p ^ k) ((k : ℤ) + 1 + (r : ℤ))) ∧
          (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
            (Classical.decPred _) (Finset.range p)).card = p - 1 ∧
          (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
            (Classical.decPred _) (Finset.range p)).card = 1) ∧
        (u = α₂.appr k →
          (∀ j < p, j ≠ α₂.digit k → u + j * p ^ k ∈ terminatingTreeNodes S p (k + 1) ∧
            IsTerminatingWithVal S p (k + 1) (u + j * p ^ k) ((k : ℤ) + (r : ℤ))) ∧
          (u + α₂.digit k * p ^ k ∈ nonTerminatingTreeNodes S p (k + 1) ∧
            HasValuationAtLeast S p (k + 1) (u + α₂.digit k * p ^ k) ((k : ℤ) + 1 + (r : ℤ))) ∧
          (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
            (Classical.decPred _) (Finset.range p)).card = p - 1 ∧
          (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
            (Classical.decPred _) (Finset.range p)).card = 1)) ∧
    (∀ w : ℕ → ℕ,
      IsInfiniteBranch S p w ↔ w = (fun k ↦ α₁.appr k) ∨ w = (fun k ↦ α₂.appr k)) := by
  intro S α₁ α₂ r
  have hα_ne : α₁ ≠ α₂ := fun h ↦ hne (Rat.cast_injective (α := ℚ_[p]) (by
    have hq := congrArg (Subtype.val : ℤ_[p] → ℚ_[p]) h
    rw [coe_linearRootPadicInt, coe_linearRootPadicInt] at hq; push_cast at hq ⊢; exact hq))
  obtain ⟨hr_le, hr_ge, hr_dig, hr_uniq⟩ := distinct_padicInt_valuation_spec hα_ne
  obtain ⟨hnt_le_raw, hnt_ge_raw⟩ :=
    quadProd_nonTerminatingTreeNodes_eq ha₁ ha₂ hgcd₁ hgcd₂ h₁ h₂ hne
  have hnt_le : ∀ k ≤ r, nonTerminatingTreeNodes S p k = {α₁.appr k} := hnt_le_raw
  have hnt_ge : ∀ k ≥ r + 1, nonTerminatingTreeNodes S p k = {α₁.appr k, α₂.appr k} := hnt_ge_raw
  have pack_one : ∀ (k : ℕ) (α : ℤ_[p]) (vt vg : ℤ),
      (∀ j < p, j ≠ α.digit k → IsTerminatingWithVal S p (k + 1) (α.appr k + j * p ^ k) vt) →
      HasValuationAtLeast S p (k + 1) (α.appr k + α.digit k * p ^ k) vg →
      α.appr k ∈ nonTerminatingTreeNodes S p k →
      α.appr k + α.digit k * p ^ k ∈ nonTerminatingTreeNodes S p (k + 1) →
      (∀ j < p, j ≠ α.digit k → α.appr k + j * p ^ k ∈ terminatingTreeNodes S p (k + 1) ∧
        IsTerminatingWithVal S p (k + 1) (α.appr k + j * p ^ k) vt) ∧
      (α.appr k + α.digit k * p ^ k ∈ nonTerminatingTreeNodes S p (k + 1) ∧
        HasValuationAtLeast S p (k + 1) (α.appr k + α.digit k * p ^ k) vg) ∧
      (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (α.appr k + j * p ^ k))
        (Classical.decPred _) (Finset.range p)).card = p - 1 ∧
      (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (α.appr k + j * p ^ k))
        (Classical.decPred _) (Finset.range p)).card = 1 :=
    fun k α _ _ htv hvg h0 h1 ↦ by
      have hc := child_filter_cards_one S p k (α.appr k) (α.digit k) (α.digit_lt k) h1.2
        (fun j hj hjne ↦ (htv j hj hjne).isTerminatingNode)
      exact ⟨fun j hj hjne ↦ ⟨⟨⟨_, h0.1, h0.2, j, hj, rfl⟩,
          (htv j hj hjne).isTerminatingNode⟩, htv j hj hjne⟩, ⟨h1, hvg⟩, hc.1, hc.2⟩
  refine ⟨⟨hr_le r le_rfl, hr_ge (r + 1) le_rfl, hr_dig, hr_uniq⟩, ?_, ?_, ?_, ?_⟩
  · intro k hk; have hntk := hnt_le k hk.le; refine ⟨hntk, fun u hu ↦ ?_⟩
    have hu_eq : u = α₁.appr k := by rwa [hntk, Set.mem_singleton_iff] at hu
    subst hu_eq; have hdig_k : α₁.digit k = α₂.digit k := by
      have h11 := hr_le (k + 1) hk; rw [PadicInt.appr_succ_eq_add_digit_mul_pow α₁ k,
        PadicInt.appr_succ_eq_add_digit_mul_pow α₂ k, hr_le k hk.le] at h11
      exact Nat.mul_right_cancel (pow_pos (Fact.out : p.Prime).pos k) (Nat.add_left_cancel h11)
    have h2l := linearSeq_child_hasValAtLeast ha₂ hgcd₂ h₂ k; rw [← hr_le k hk.le, ← hdig_k] at h2l
    refine ⟨rfl, pack_one k α₁ _ _ (fun j hj hjne ↦ by
        have ht2 := linearSeq_child_terminating ha₂ hgcd₂ h₂ k j hj (hdig_k ▸ hjne)
        rw [← hr_le k hk.le] at ht2; dsimp only [S]
        rw [show (2 * (k : ℤ)) = (k : ℤ) + (k : ℤ) from two_mul _]
        exact isTerminatingWithVal_mul (linearSeq_child_terminating ha₁ hgcd₁ h₁ k j hj hjne) ht2)
      (by dsimp only [S]; rw [show 2 * ((k : ℤ) + 1) = ((k : ℤ) + 1) + ((k : ℤ) + 1) from two_mul _]
          exact hasValuationAtLeast_mul (linearSeq_child_hasValAtLeast ha₁ hgcd₁ h₁ k) h2l)
      hu (by rw [← PadicInt.appr_succ_eq_add_digit_mul_pow α₁ k, hnt_le (k + 1) hk]; rfl)⟩
  · have hntr := hnt_le r le_rfl; refine ⟨hntr, fun u hu ↦ ?_⟩
    have hu_eq : u = α₁.appr r := by rwa [hntr, Set.mem_singleton_iff] at hu
    subst hu_eq; have htv : ∀ j < p, j ≠ α₁.digit r → j ≠ α₂.digit r →
        IsTerminatingWithVal S p (r + 1) (α₁.appr r + j * p ^ r) (2 * (r : ℤ)) :=
      fun j hj hj1 hj2 ↦ by
        have ht2 := linearSeq_child_terminating ha₂ hgcd₂ h₂ r j hj hj2
        rw [← hr_le r le_rfl] at ht2; dsimp only [S]
        rw [show (2 * (r : ℤ)) = (r : ℤ) + (r : ℤ) from two_mul _]
        exact isTerminatingWithVal_mul (linearSeq_child_terminating ha₁ hgcd₁ h₁ r j hj hj1) ht2
    have hnt_r1 : α₁.appr r + α₁.digit r * p ^ r ∈ nonTerminatingTreeNodes S p (r + 1) := by
      rw [← PadicInt.appr_succ_eq_add_digit_mul_pow α₁ r, hnt_ge (r + 1) le_rfl]; exact Or.inl rfl
    have hnt_r2 : α₁.appr r + α₂.digit r * p ^ r ∈ nonTerminatingTreeNodes S p (r + 1) := by
      rw [hr_le r le_rfl, ← PadicInt.appr_succ_eq_add_digit_mul_pow α₂ r, hnt_ge (r + 1) le_rfl]
      exact Or.inr rfl
    have hv_sym : ∀ {a b a' b' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hg : Int.gcd a b = 1)
        (hg' : Int.gcd a' b' = 1) (hm : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
        (hm' : ‖(-(b' : ℚ) / (a' : ℚ) : ℚ_[p])‖ ≤ 1),
        (linearRootPadicInt p a b hm).appr r = (linearRootPadicInt p a' b' hm').appr r →
        (linearRootPadicInt p a b hm).digit r ≠ (linearRootPadicInt p a' b' hm').digit r →
        HasValuationAtLeast (quadProdSeq a b a' b') p (r + 1)
          ((linearRootPadicInt p a b hm).appr r + (linearRootPadicInt p a b hm).digit r * p ^ r)
          (2 * (r : ℤ) + 1) := fun {a b a' b'} ha ha' hg hg' hm hm' heq hdg ↦ by
      have ht := linearSeq_child_terminating ha' hg' hm' r _
        ((linearRootPadicInt p a b hm).digit_lt r) hdg
      rw [← heq] at ht; rw [show 2 * (r : ℤ) + 1 = ((r : ℤ) + 1) + (r : ℤ) by ring]
      exact hasValuationAtLeast_mul (linearSeq_child_hasValAtLeast ha hg hm r)
        (fun m ↦ by rw [isTerminatingWithVal_iff_ratExtVal] at ht; rw [ht m])
    have hv_r1 := hv_sym ha₁ ha₂ hgcd₁ hgcd₂ h₁ h₂ (hr_le r le_rfl) hr_dig
    have hv_r2 := hv_sym ha₂ ha₁ hgcd₂ hgcd₁ h₂ h₁ (hr_le r le_rfl).symm hr_dig.symm
    rw [quadProdSeq_comm, ← hr_le r le_rfl] at hv_r2
    have hcards := child_filter_cards_two S p r (α₁.appr r) (α₁.digit r) (α₂.digit r)
      (α₁.digit_lt r) (α₂.digit_lt r) hr_dig hnt_r1.2 hnt_r2.2
      (fun j hj hj1 hj2 ↦ (htv j hj hj1 hj2).isTerminatingNode)
    exact ⟨rfl, fun j hj hj1 hj2 ↦ ⟨⟨⟨_, hu.1, hu.2, j, hj, rfl⟩,
        (htv j hj hj1 hj2).isTerminatingNode⟩, htv j hj hj1 hj2⟩,
      ⟨hnt_r1, hv_r1⟩, ⟨hnt_r2, hv_r2⟩, hcards.1, hcards.2⟩
  · intro k hk; refine ⟨hnt_ge k hk, hr_ge k hk, fun u hu ↦ ⟨fun hu1 ↦ ?_, fun hu2 ↦ ?_⟩⟩
    · subst hu1
      have hsp := quadProd_branch_ge_split ha₁ ha₂ hgcd₁ hgcd₂ h₁ h₂ hk (hr_le r le_rfl) hr_dig
      exact pack_one k α₁ _ _ hsp.1 hsp.2 hu (by
        rw [← PadicInt.appr_succ_eq_add_digit_mul_pow α₁ k, hnt_ge (k + 1) (by omega)]
        exact Or.inl rfl)
    · subst hu2; have hsp := quadProd_branch_ge_split ha₂ ha₁ hgcd₂ hgcd₁ h₂ h₁ hk
        (hr_le r le_rfl).symm hr_dig.symm
      rw [quadProdSeq_comm] at hsp
      exact pack_one k α₂ _ _ hsp.1 hsp.2 hu (by
        rw [← PadicInt.appr_succ_eq_add_digit_mul_pow α₂ k, hnt_ge (k + 1) (by omega)]
        exact Or.inr rfl)
  · intro w; constructor
    · intro hw; by_cases h1w : ∀ k, w k = α₁.appr k
      · exact Or.inl (funext h1w)
      · right; push Not at h1w; obtain ⟨k₀, hk₀⟩ := h1w
        have hk₀_gt : r + 1 ≤ k₀ := by
          by_contra hle; have hmem := hw.2.1 k₀
          rw [hnt_le k₀ (by omega), Set.mem_singleton_iff] at hmem; exact hk₀ hmem
        have hw_k₀ : w k₀ = α₂.appr k₀ := by
          have hmem := hw.2.1 k₀
          rw [hnt_ge k₀ hk₀_gt, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          exact hmem.resolve_left hk₀
        ext m; rcases le_total m k₀ with hmk | hkm
        · rw [← isInfiniteBranch_mod_pow hw hmk, hw_k₀, α₂.appr_mod_pow hmk]
        · have hmem := hw.2.1 m
          rw [hnt_ge m (le_trans hk₀_gt hkm), Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          refine hmem.resolve_left fun hwm ↦ hk₀ ?_
          rw [← isInfiniteBranch_mod_pow hw hkm, hwm, α₁.appr_mod_pow hkm]
    · rintro (rfl | rfl) <;> refine ⟨by simp, fun k ↦ ?_, fun k ↦ ⟨_, PadicInt.digit_lt _ _,
          PadicInt.appr_succ_eq_add_digit_mul_pow _ k⟩⟩
      · by_cases hk : k ≤ r
        exacts [by rw [hnt_le k hk]; rfl, by rw [hnt_ge k (by omega)]; exact Or.inl rfl]
      · by_cases hk : k ≤ r
        exacts [by dsimp only; rw [hnt_le k hk, ← hr_le k hk]; rfl,
          by rw [hnt_ge k (by omega)]; exact Or.inr rfl]

/-- Full classification of the $p$-adic valuation tree of $n \mapsto (a_1 n + b_1)(a_2 n + b_2)$
for coprime integer pairs $(a_i, b_i)$ with $a_i \neq 0$, uniting the equal-roots,
non-$p$-adic-integer root, and distinct-$p$-adic-integer-roots regimes. -/
theorem quadProd_tree_classification {p : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hgcd₁ : Int.gcd a₁ b₁ = 1) (hgcd₂ : Int.gcd a₂ b₂ = 1) :
    ((-(b₁ : ℚ) / (a₁ : ℚ) = -(b₂ : ℚ) / (a₂ : ℚ)) →
      (∀ k c, IsTerminatingNode (linearSeq a₁ b₁) p k c ↔
          IsTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p k c) ∧
        (∀ k c, IsNonTerminatingNode (linearSeq a₁ b₁) p k c ↔
          IsNonTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p k c) ∧
        (∀ k, treeNodes (linearSeq a₁ b₁) p k = treeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
        (∀ k, terminatingTreeNodes (linearSeq a₁ b₁) p k =
          terminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
        (∀ k, nonTerminatingTreeNodes (linearSeq a₁ b₁) p k =
          nonTerminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
        (∀ n, ratExtVal p (quadProdSeq a₁ b₁ a₂ b₂ n) = 2 • ratExtVal p (linearSeq a₁ b₁ n)) ∧
        (∀ k u v, IsTerminatingWithVal (linearSeq a₁ b₁) p k u v ↔
          IsTerminatingWithVal (quadProdSeq a₁ b₁ a₂ b₂) p k u (2 * v)) ∧
        (∀ k u v, HasValuationAtLeast (linearSeq a₁ b₁) p k u v ↔
          HasValuationAtLeast (quadProdSeq a₁ b₁ a₂ b₂) p k u (2 * v))) ∧
    ((¬ ‖(-(b₂ : ℚ) / (a₂ : ℚ) : ℚ_[p])‖ ≤ 1) →
      (∀ k c, IsTerminatingNode (linearSeq a₁ b₁) p k c ↔
          IsTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p k c) ∧
        (∀ k c, IsNonTerminatingNode (linearSeq a₁ b₁) p k c ↔
          IsNonTerminatingNode (quadProdSeq a₁ b₁ a₂ b₂) p k c) ∧
        (∀ k, treeNodes (linearSeq a₁ b₁) p k = treeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
        (∀ k, terminatingTreeNodes (linearSeq a₁ b₁) p k =
          terminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
        (∀ k, nonTerminatingTreeNodes (linearSeq a₁ b₁) p k =
          nonTerminatingTreeNodes (quadProdSeq a₁ b₁ a₂ b₂) p k) ∧
        (∀ k u v, IsTerminatingWithVal (linearSeq a₁ b₁) p k u v ↔
          IsTerminatingWithVal (quadProdSeq a₁ b₁ a₂ b₂) p k u v) ∧
        (∀ k u v, HasValuationAtLeast (linearSeq a₁ b₁) p k u v ↔
          HasValuationAtLeast (quadProdSeq a₁ b₁ a₂ b₂) p k u v)) ∧
    (∀ (h₁ : ‖(-(b₁ : ℚ) / (a₁ : ℚ) : ℚ_[p])‖ ≤ 1)
       (h₂ : ‖(-(b₂ : ℚ) / (a₂ : ℚ) : ℚ_[p])‖ ≤ 1),
       (-(b₁ : ℚ) / (a₁ : ℚ) ≠ -(b₂ : ℚ) / (a₂ : ℚ)) →
      let S := quadProdSeq a₁ b₁ a₂ b₂; let α₁ := linearRootPadicInt p a₁ b₁ h₁
      let α₂ := linearRootPadicInt p a₂ b₂ h₂; let r := (α₁ - α₂).valuation
      (∀ k < r, nonTerminatingTreeNodes S p k = {α₁.appr k} ∧
        ∀ u ∈ nonTerminatingTreeNodes S p k, u = α₁.appr k ∧
          (∀ j < p, j ≠ α₁.digit k → u + j * p ^ k ∈ terminatingTreeNodes S p (k + 1) ∧
            IsTerminatingWithVal S p (k + 1) (u + j * p ^ k) (2 * (k : ℤ))) ∧
          (u + α₁.digit k * p ^ k ∈ nonTerminatingTreeNodes S p (k + 1) ∧
            HasValuationAtLeast S p (k + 1) (u + α₁.digit k * p ^ k) (2 * ((k : ℤ) + 1))) ∧
          (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
            (Classical.decPred _) (Finset.range p)).card = p - 1 ∧
          (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
            (Classical.decPred _) (Finset.range p)).card = 1) ∧
      (nonTerminatingTreeNodes S p r = {α₁.appr r} ∧
        ∀ u ∈ nonTerminatingTreeNodes S p r, u = α₁.appr r ∧
          (∀ j < p, j ≠ α₁.digit r → j ≠ α₂.digit r →
            u + j * p ^ r ∈ terminatingTreeNodes S p (r + 1) ∧
            IsTerminatingWithVal S p (r + 1) (u + j * p ^ r) (2 * (r : ℤ))) ∧
          (u + α₁.digit r * p ^ r ∈ nonTerminatingTreeNodes S p (r + 1) ∧
            HasValuationAtLeast S p (r + 1) (u + α₁.digit r * p ^ r) (2 * (r : ℤ) + 1)) ∧
          (u + α₂.digit r * p ^ r ∈ nonTerminatingTreeNodes S p (r + 1) ∧
            HasValuationAtLeast S p (r + 1) (u + α₂.digit r * p ^ r) (2 * (r : ℤ) + 1)) ∧
          (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (r + 1) (u + j * p ^ r))
            (Classical.decPred _) (Finset.range p)).card = p - 2 ∧
          (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (r + 1) (u + j * p ^ r))
            (Classical.decPred _) (Finset.range p)).card = 2) ∧
      (∀ k ≥ r + 1, nonTerminatingTreeNodes S p k = {α₁.appr k, α₂.appr k} ∧ α₁.appr k ≠ α₂.appr k ∧
        ∀ u ∈ nonTerminatingTreeNodes S p k,
          (u = α₁.appr k →
            (∀ j < p, j ≠ α₁.digit k → u + j * p ^ k ∈ terminatingTreeNodes S p (k + 1) ∧
              IsTerminatingWithVal S p (k + 1) (u + j * p ^ k) ((k : ℤ) + (r : ℤ))) ∧
            (u + α₁.digit k * p ^ k ∈ nonTerminatingTreeNodes S p (k + 1) ∧
              HasValuationAtLeast S p (k + 1) (u + α₁.digit k * p ^ k) ((k : ℤ) + 1 + (r : ℤ))) ∧
            (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
              (Classical.decPred _) (Finset.range p)).card = p - 1 ∧
            (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
              (Classical.decPred _) (Finset.range p)).card = 1) ∧
          (u = α₂.appr k →
            (∀ j < p, j ≠ α₂.digit k → u + j * p ^ k ∈ terminatingTreeNodes S p (k + 1) ∧
              IsTerminatingWithVal S p (k + 1) (u + j * p ^ k) ((k : ℤ) + (r : ℤ))) ∧
            (u + α₂.digit k * p ^ k ∈ nonTerminatingTreeNodes S p (k + 1) ∧
              HasValuationAtLeast S p (k + 1) (u + α₂.digit k * p ^ k) ((k : ℤ) + 1 + (r : ℤ))) ∧
            (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
              (Classical.decPred _) (Finset.range p)).card = p - 1 ∧
            (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
              (Classical.decPred _) (Finset.range p)).card = 1)) ∧
      (∀ w : ℕ → ℕ,
        IsInfiniteBranch S p w ↔ w = (fun k ↦ α₁.appr k) ∨ w = (fun k ↦ α₂.appr k))) :=
  ⟨fun heq ↦ quadProd_tree_of_eq_roots (p := p) ha₁ ha₂ hgcd₁ hgcd₂ heq,
   fun hnot₂ ↦ quadProd_tree_of_second_notMem_padicInt (p := p) (a₁ := a₁) (b₁ := b₁)
     ha₂ hgcd₂ hnot₂,
   fun h₁ h₂ hne ↦ (quadProd_tree_of_distinct_padicInt_roots (p := p) ha₁ ha₂ hgcd₁ hgcd₂
     h₁ h₂ hne).2⟩

/-- Erratum counterexample at $p = 2$: for $n(n + 1)$, both roots $0$ and $-1$ lie in
$\mathbb{Z}_2$ and $r = v_2(0 - (-1)) = 0$, so $k = 0 \le \max(r - 1, 0) = 0$ holds, yet
level $1$ has $0 \neq 2 - 1$ terminating children because both children $0$ and $1$ are
non-terminating. -/
theorem erratum_quadProd_max_r_sub_one_counterexample_two :
    let h₁ : ‖(-((0 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[2])‖ ≤ 1 :=
      (norm_neg_div_le_one_iff_not_dvd (p := 2) (a := 1) (b := 0) (by decide) (by decide)).mpr
        (by decide)
    let h₂ : ‖(-((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[2])‖ ≤ 1 :=
      (norm_neg_div_le_one_iff_not_dvd (p := 2) (a := 1) (b := 1) (by decide) (by decide)).mpr
        (by decide)
    let α₁ := linearRootPadicInt 2 1 0 h₁; let α₂ := linearRootPadicInt 2 1 1 h₂
    let S := quadProdSeq 1 0 1 1
    (α₁ - α₂).valuation = 0 ∧ (0 : ℕ) ≤ max ((α₁ - α₂).valuation - 1) 0 ∧
      (@Finset.filter _ (fun j ↦ IsTerminatingNode S 2 1 (0 + j * 2 ^ 0))
        (Classical.decPred _) (Finset.range 2)).card = 0 ∧
      (@Finset.filter _ (fun j ↦ IsTerminatingNode S 2 1 (0 + j * 2 ^ 0))
        (Classical.decPred _) (Finset.range 2)).card ≠ 2 - 1 := by
  intro h₁ h₂ α₁ α₂ S
  have h := quadProd_tree_of_distinct_padicInt_roots (p := 2) (a₁ := 1) (b₁ := 0)
    (a₂ := 1) (b₂ := 1) (by decide) (by decide) (by decide) (by decide) h₁ h₂ (by norm_num)
  have ha1 : α₁.appr 1 = 0 :=
    linearRoot_appr_eq_of_dvd (by decide) (by decide) h₁ (by decide) (by decide)
  have ha2 : α₂.appr 1 = 1 :=
    linearRoot_appr_eq_of_dvd (by decide) (by decide) h₂ (by decide) (by decide)
  have hr0 : (α₁ - α₂).valuation = 0 := (h.1.2.2.2 0 ⟨by simp, by rw [ha1, ha2]; decide⟩).symm
  have hc := (h.2.2.1.2 0 (by rw [h.2.2.1.1, hr0]; simp)).2.2.2.2.1; rw [hr0] at hc
  exact ⟨hr0, by simp [hr0], hc, by rw [hc]; decide⟩

/-- Erratum counterexample at $p = 3$: for $n(n - 1)$, both roots $0$ and $1$ lie in
$\mathbb{Z}_3$ and $r = v_3(0 - 1) = 0$, so $k = 0 \le \max(r - 1, 0) = 0$ holds, yet level $1$
has $1 = 3 - 2 \neq 3 - 1$ terminating child. -/
theorem erratum_quadProd_max_r_sub_one_counterexample_three :
    let h₁ : ‖(-((0 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[3])‖ ≤ 1 :=
      (norm_neg_div_le_one_iff_not_dvd (p := 3) (a := 1) (b := 0) (by decide) (by decide)).mpr
        (by decide)
    let h₂ : ‖(-((-1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[3])‖ ≤ 1 :=
      (norm_neg_div_le_one_iff_not_dvd (p := 3) (a := 1) (b := -1) (by decide) (by decide)).mpr
        (by decide)
    let α₁ := linearRootPadicInt 3 1 0 h₁; let α₂ := linearRootPadicInt 3 1 (-1) h₂
    let S := quadProdSeq 1 0 1 (-1)
    (α₁ - α₂).valuation = 0 ∧ (0 : ℕ) ≤ max ((α₁ - α₂).valuation - 1) 0 ∧
      (@Finset.filter _ (fun j ↦ IsTerminatingNode S 3 1 (0 + j * 3 ^ 0))
        (Classical.decPred _) (Finset.range 3)).card = 1 ∧
      (@Finset.filter _ (fun j ↦ IsTerminatingNode S 3 1 (0 + j * 3 ^ 0))
        (Classical.decPred _) (Finset.range 3)).card ≠ 3 - 1 := by
  intro h₁ h₂ α₁ α₂ S
  have h := quadProd_tree_of_distinct_padicInt_roots (p := 3) (a₁ := 1) (b₁ := 0)
    (a₂ := 1) (b₂ := -1) (by decide) (by decide) (by decide) (by decide) h₁ h₂ (by norm_num)
  have ha1 : α₁.appr 1 = 0 :=
    linearRoot_appr_eq_of_dvd (by decide) (by decide) h₁ (by decide) (by decide)
  have ha2 : α₂.appr 1 = 1 :=
    linearRoot_appr_eq_of_dvd (by decide) (by decide) h₂ (by decide) (by decide)
  have hr0 : (α₁ - α₂).valuation = 0 := (h.1.2.2.2 0 ⟨by simp, by rw [ha1, ha2]; decide⟩).symm
  have hc := (h.2.2.1.2 0 (by rw [h.2.2.1.1, hr0]; simp)).2.2.2.2.1; rw [hr0] at hc
  exact ⟨hr0, by simp [hr0], hc, by rw [hc]; decide⟩

/-- Scaling extension for rational multiples $n \mapsto c (a_1 n + b_1)(a_2 n + b_2)$ with
$c \neq 0$: tree nodes and infinite branches match `quadProdSeq a₁ b₁ a₂ b₂`, while terminating
valuations and lower bounds shift by $\nu_p(c)$. -/
theorem const_mul_quadProd_tree {p : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ : ℤ} {c : ℚ} (hc : c ≠ 0) :
    let S := fun n ↦ c * quadProdSeq a₁ b₁ a₂ b₂ n; let Q := quadProdSeq a₁ b₁ a₂ b₂
    (∀ k c', IsTerminatingNode S p k c' ↔ IsTerminatingNode Q p k c') ∧
      (∀ k c', IsNonTerminatingNode S p k c' ↔ IsNonTerminatingNode Q p k c') ∧
      (∀ k, treeNodes S p k = treeNodes Q p k) ∧
      (∀ k, terminatingTreeNodes S p k = terminatingTreeNodes Q p k) ∧
      (∀ k, nonTerminatingTreeNodes S p k = nonTerminatingTreeNodes Q p k) ∧
      (∀ k u v, IsTerminatingWithVal S p k u (padicValRat p c + v) ↔
        IsTerminatingWithVal Q p k u v) ∧
      (∀ k u v, HasValuationAtLeast S p k u (padicValRat p c + v) ↔
        HasValuationAtLeast Q p k u v) ∧
      (∀ w, IsInfiniteBranch S p w ↔ IsInfiniteBranch Q p w) := by
  intro S Q
  obtain ⟨ht, hnt, htree, hterm, hntree⟩ := treeNodes_eq_of_const_mul (S := Q) (p := p) hc
  refine ⟨fun k c' ↦ (ht k c').symm, fun k c' ↦ (hnt k c').symm, fun k ↦ (htree k).symm,
    fun k ↦ (hterm k).symm, fun k ↦ (hntree k).symm, fun k u v ↦ ⟨fun h ↦ ?_,
      isTerminatingWithVal_const_mul hc⟩, fun k u v ↦ ⟨fun h n ↦ ?_,
      hasValuationAtLeast_const_mul hc⟩, fun w ↦ isInfiniteBranch_const_mul_iff hc w⟩
  · rw [isTerminatingWithVal_iff_ratExtVal] at h ⊢; intro n; have hn := h n
    rw [ratExtVal_mul, ratExtVal_of_ne_zero p hc, WithTop.coe_add] at hn
    exact WithTop.add_left_cancel WithTop.coe_ne_top hn
  · have hn := h n; rw [ratExtVal_mul, ratExtVal_of_ne_zero p hc, WithTop.coe_add] at hn
    exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp hn

end CombiningTwoLinearTrees

end Papers.arxiv_2308_11718
