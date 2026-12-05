module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirpa Garg, Sartaj Ul Hasan, Pantelimon
   Stanica, "The differential properties of certain permutation polynomials over finite fields",
   arXiv:2310.20205 (v1), https://arxiv.org/abs/2310.20205, DOI:
   https://doi.org/10.1142/S012905412550008X. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CDiffUniformity
public import PaperLib.FieldTheory.Finite.QuadraticWalsh

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Even-Degree Characteristic-$3$ Permutations over $\mathbb{F}_{3^{2m}}$

This module formalizes the characteristic-$3$ even-extension permutation polynomial family over
$\mathbb{F}_{3^{2m}}$ from Section 4 (Theorem 4.1(1)) and Section 2 (Lemma 2.6), together with
the Frobenius $-1$-eigenspace structure over $\mathbb{F}_{3^{2m}}$,
from Kirpa Garg, Sartaj Ul Hasan, and Pantelimon Stănică, *The differential properties of certain
permutation polynomials over finite fields* (`arXiv:2310.20205`), verified under standard Lean
axioms:

1. **Polynomial definition and algebraic reduction**:
   - `Papers.arxiv_2310_20205.permPolyT6`: the polynomial
     $F(X) = (X^{3^m} - X + \delta)^{3^m + 4} + (X^{3^m} - X + \delta)^5 + X$.
   - `Papers.arxiv_2310_20205.eval_permPolyT6_eq_relTrace_mul_pow_four`: for
     $t = \mathrm{Tr}_m^{2m}(\delta)$ and $y = x^{3^m} - x + \delta$, we have $y^{3^m} = t - y$,
     so $F(x) = t (x^{3^m} - x + \delta)^4 + x$.
2. **Subfield P$c$N theorem and permutation property**:
   - `Papers.arxiv_2310_20205.isPcN_permPolyT6_subfield` (**Theorem 4.1(1)**):
     when $1 - \mathrm{Tr}_m^{2m}(\delta)^4$ is a square in $\mathbb{F}_{3^m}$, $F$ is P$c$N for
     every $c \in \mathbb{F}_{3^m} \setminus \{1\}$.
   - `Papers.arxiv_2310_20205.isPermutation_permPolyT6` (**Lemma 2.6**): when
     $1 - \mathrm{Tr}_m^{2m}(\delta)^4$ is a square in $\mathbb{F}_{3^m}$, $F$ permutes
     $\mathbb{F}_{3^{2m}}$.
3. **Characteristic-$3$ Frobenius subfield and $-1$-eigenspace structure**:
   - `Papers.arxiv_2310_20205.natCard_frobeniusPow_charThree`:
     $|\mathbb{F}_{3^m}| = 3^m$ inside $\mathbb{F}_{3^{2m}}$.
   - `Papers.arxiv_2310_20205.card_frob_neg_charThree`: exact cardinality $3^m$ and
     surjectivity of $a \mapsto a^{3^m} - a$ onto $\{v \in K : v^{3^m} = -v\}$.

## Main declarations

* `Papers.arxiv_2310_20205.permPolyT6`, `Papers.arxiv_2310_20205.permPolyT6_def`,
  `Papers.arxiv_2310_20205.eval_permPolyT6`,
  `Papers.arxiv_2310_20205.eval_permPolyT6_eq_relTrace_mul_pow_four`
* `Papers.arxiv_2310_20205.charThree_three_eq_zero`,
  `Papers.arxiv_2310_20205.charThree_two_ne_zero`,
  `Papers.arxiv_2310_20205.not_exists_sq_eq_of_pow_eq_neg_charThree`
* `Papers.arxiv_2310_20205.isPcN_permPolyT6_subfield`,
  `Papers.arxiv_2310_20205.isPermutation_permPolyT6`
* `Papers.arxiv_2310_20205.natCard_frobeniusPow_charThree`,
  `Papers.arxiv_2310_20205.card_frob_neg_charThree`

## Source correspondence

* Lemma 2.6 (`\label{L04}`, `main.tex`, lines 204–212):
  `Papers.arxiv_2310_20205.isPermutation_permPolyT6`.
* Theorem 4.1(1) (`\label{T6}`, `main.tex`, lines 963–969,
  1011–1087): `Papers.arxiv_2310_20205.isPcN_permPolyT6_subfield`.

## Formalization notes

None for Lemma 2.6 or Theorem 4.1(1). (See `EvenCharThreeOutside.lean` and
`EvenCharThreeCounterexamples.lean` for Theorem 4.1(2).)
-/

public section

namespace Papers.arxiv_2310_20205

open Finset Polynomial FiniteField

section CharThreeEven

/-- The polynomial
$F(X) = (X^{3^m} - X + \delta)^{3^m + 4} + (X^{3^m} - X + \delta)^5 + X$
over a commutative ring $K$. -/
noncomputable def permPolyT6 {K : Type*} [CommRing K] (m : ℕ) (δ : K) : K[X] :=
  (X ^ (3 ^ m) - X + C δ) ^ (3 ^ m + 4) + (X ^ (3 ^ m) - X + C δ) ^ 5 + X

/-- Definitional equation for `permPolyT6`. -/
theorem permPolyT6_def {K : Type*} [CommRing K] (m : ℕ) (δ : K) :
    permPolyT6 m δ = (X ^ (3 ^ m) - X + C δ) ^ (3 ^ m + 4) + (X ^ (3 ^ m) - X + C δ) ^ 5 + X := by
  rfl

/-- Evaluation formula for `permPolyT6`. -/
@[simp, grind =]
theorem eval_permPolyT6 {K : Type*} [CommRing K] (m : ℕ) (δ x : K) :
    (permPolyT6 m δ).eval x =
      (x ^ (3 ^ m) - x + δ) ^ (3 ^ m + 4) + (x ^ (3 ^ m) - x + δ) ^ 5 + x := by
  simp only [permPolyT6, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]

/-- Key algebraic identity for `permPolyT6` over a finite field $K$ of characteristic $3$ and
cardinality $3^{2m}$ ($m \ge 1$): for $t = \mathrm{Tr}_m^{2m}(\delta) = \delta + \delta^{3^m}$
and $y = x^{3^m} - x + \delta$, we have $y^{3^m} = t - y$, so
`(permPolyT6 m δ).eval x = t * (x ^ (3 ^ m) - x + δ) ^ 4 + x`. -/
theorem eval_permPolyT6_eq_relTrace_mul_pow_four {K : Type*} [Field K] [Finite K] [CharP K 3]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 3 ^ (2 * m)) (δ x : K) :
    (permPolyT6 m δ).eval x = relTrace 3 m (2 * m) δ * (x ^ (3 ^ m) - x + δ) ^ 4 + x := by
  let _ := Fintype.ofFinite K
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : ExpChar K 3 := ExpChar.prime Nat.prime_three
  have hx_card : x ^ (3 ^ (2 * m)) = x := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  set y := x ^ (3 ^ m) - x + δ
  set t := relTrace 3 m (2 * m) δ
  have ht : t = δ + δ ^ (3 ^ m) := relTrace_two_mul 3 hm δ
  have hy_pow : y ^ (3 ^ m) = t - y := by
    have hx2 : (x ^ (3 ^ m)) ^ (3 ^ m) = x := by
      have hexp : m + m = 2 * m := by omega
      rw [← pow_mul, ← pow_add, hexp, hx_card]
    have hsub : (x ^ (3 ^ m) - x) ^ (3 ^ m) = x - x ^ (3 ^ m) := by
      rw [sub_pow_expChar_pow, hx2]
    calc
      y ^ (3 ^ m) = (x ^ (3 ^ m) - x) ^ (3 ^ m) + δ ^ (3 ^ m) := by
        dsimp only [y]
        exact add_pow_expChar_pow _ _ 3 m
      _ = x - x ^ (3 ^ m) + δ ^ (3 ^ m) := by rw [hsub]
      _ = (δ + δ ^ (3 ^ m)) - (x ^ (3 ^ m) - x + δ) := by ring
      _ = t - y := by rw [← ht]
  rw [eval_permPolyT6, pow_add, hy_pow]
  ring

/-- In any ring of characteristic $3$, the numeral `3` equals `0`. -/
theorem charThree_three_eq_zero {R : Type*} [Ring R] [CharP R 3] : (3 : R) = 0 := by
  simpa using (CharP.cast_eq_zero R 3)

/-- In any field of characteristic $3$, the numeral `2` is nonzero. -/
theorem charThree_two_ne_zero {K : Type*} [Field K] [CharP K 3] : (2 : K) ≠ 0 := by
  intro h20
  have h1 : (1 : K) = 0 := by
    calc
      (1 : K) = 3 - 2 := by ring
      _ = 0 := by rw [charThree_three_eq_zero, h20, sub_zero]
  exact one_ne_zero h1

/-- Square-anti-fixed property: if $v^{3^m} = -v$ in a field $K$ of characteristic $3$ and
$v \neq 0$, then $v^2$ is not a square in the fixed subfield $\{r \in K : r^{3^m} = r\}$. -/
theorem not_exists_sq_eq_of_pow_eq_neg_charThree {K : Type*} [Field K] [CharP K 3]
    {m : ℕ} {v : K} (hv_neg : v ^ (3 ^ m) = -v) (hv_ne : v ≠ 0) :
    ¬ ∃ r : K, r ^ (3 ^ m) = r ∧ r ^ 2 = v ^ 2 := by
  rintro ⟨r, hr_fix, hr_sq⟩
  have hrc : r = v ∨ r = -v := sq_eq_sq_iff_eq_or_eq_neg.mp hr_sq
  have hv_fix : v ^ (3 ^ m) = v := by
    rcases hrc with rfl | rfl
    · exact hr_fix
    · have hodd : Odd (3 ^ m) := Odd.pow (by decide : Odd 3)
      rw [hodd.neg_pow] at hr_fix
      exact neg_inj.mp hr_fix
  have h2v : (2 : K) * v = 0 := by
    calc
      (2 : K) * v = v - (-v) := by ring
      _ = v ^ (3 ^ m) - v ^ (3 ^ m) := by rw [← hv_neg]; nth_rw 1 [← hv_fix]
      _ = 0 := sub_self _
  exact hv_ne ((mul_eq_zero.mp h2v).resolve_left charThree_two_ne_zero)

/-- Over a finite field $K$ of characteristic $3$ and cardinality $3^{2m}$ ($m \ge 1$), if
$\delta \in K$ satisfies that $1 - \mathrm{Tr}_m^{2m}(\delta)^4$ is a square in
$\mathbb{F}_{3^m}$ (including the case where it is a square in $\mathbb{F}_{3^m}^\times$), then
$F(X) = (X^{3^m} - X + \delta)^{3^m + 4} + (X^{3^m} - X + \delta)^5 + X$ is P$c$N for every
$c \in \mathbb{F}_{3^m} \setminus \{1\}$. -/
theorem isPcN_permPolyT6_subfield {K : Type*} [Field K] [Finite K] [CharP K 3]
    [Algebra (ZMod 3) K] {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 3 ^ (2 * m))
    {δ c : K}
    (hsq : ∃ r ∈ IntermediateField.frobeniusPow (ZMod 3) K m,
      r ^ 2 = 1 - (relTrace 3 m (2 * m) δ) ^ 4)
    (hc_mem : c ∈ IntermediateField.frobeniusPow (ZMod 3) K m) (hc_ne : c ≠ 1) :
    IsPcN (fun x : K ↦ (permPolyT6 m δ).eval x) c := by
  let _ := Fintype.ofFinite K
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : ExpChar K 3 := ExpChar.prime Nat.prime_three
  have h3 : (3 : K) = 0 := charThree_three_eq_zero
  rw [mem_frobeniusPow_zmod_iff] at hc_mem
  rcases hsq with ⟨r, hr_mem, hr_sq⟩
  rw [mem_frobeniusPow_zmod_iff] at hr_mem
  have h1c_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc_ne.symm
  set t := relTrace 3 m (2 * m) δ
  have ht_mem : t ^ (3 ^ m) = t := by
    have hmem := relTrace_mem_frobeniusPow (K := K) (p := 3) hm ⟨2, by ring⟩ hcard δ
    rwa [mem_frobeniusPow_zmod_iff] at hmem
  rw [isPcN_iff_injective_cDerivative]
  intro a _ x₁ x₂ hEq
  rw [cDerivative_apply, cDerivative_apply,
    eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ (x₁ + a),
    eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ x₁,
    eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ (x₂ + a),
    eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ x₂] at hEq
  have hx_card : ∀ z : K, (z ^ (3 ^ m)) ^ (3 ^ m) = z := by
    intro z
    have hexp : m + m = 2 * m := by omega
    rw [← pow_mul, ← pow_add, hexp, ← hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card z
  have hquartic_diff : ∀ y : K, (t - y) ^ 4 - y ^ 4 = t ^ 4 - t ^ 3 * y - t * y ^ 3 := by
    intro y
    calc
      (t - y) ^ 4 - y ^ 4
        = (t ^ 4 - t ^ 3 * y - t * y ^ 3) -
            3 * (t ^ 3 * y - 2 * t ^ 2 * y ^ 2 + t * y ^ 3) := by
          ring
      _ = t ^ 4 - t ^ 3 * y - t * y ^ 3 := by rw [h3, zero_mul, sub_zero]
  have hskew_F : ∀ x : K,
      (t * (x ^ (3 ^ m) - x + δ) ^ 4 + x) ^ (3 ^ m) - (t * (x ^ (3 ^ m) - x + δ) ^ 4 + x) =
        t ^ 5 + (1 - t ^ 4) * (x ^ (3 ^ m) - x) - t ^ 4 * δ -
          t ^ 2 * (x ^ (3 ^ m) - x) ^ 3 - t ^ 2 * δ ^ 3 := by
    intro x
    set w := x ^ (3 ^ m) - x
    have hy_frob : (w + δ) ^ (3 ^ m) = t - (w + δ) := by
      have hw : w ^ (3 ^ m) = -w := by
        dsimp only [w]
        rw [sub_pow_expChar_pow, hx_card x, neg_sub]
      have ht_def : t = δ + δ ^ (3 ^ m) := relTrace_two_mul 3 hm δ
      rw [add_pow_expChar_pow, hw, ht_def]
      ring
    have hcube : (w + δ) ^ 3 = w ^ 3 + δ ^ 3 := add_pow_expChar w δ 3
    have hlhs : (t * (w + δ) ^ 4 + x) ^ (3 ^ m) - (t * (w + δ) ^ 4 + x) =
        t * ((t - (w + δ)) ^ 4 - (w + δ) ^ 4) + w := by
      rw [add_pow_expChar_pow, mul_pow, ht_mem, ← pow_mul, mul_comm 4, pow_mul, hy_frob]
      dsimp only [w]
      ring
    rw [hlhs, hquartic_diff (w + δ), hcube]
    ring
  have hskew_eq := congrArg (fun z : K ↦ z ^ (3 ^ m) - z) hEq
  have hskew_side : ∀ x : K,
      ((t * ((x + a) ^ (3 ^ m) - (x + a) + δ) ^ 4 + (x + a)) -
          c * (t * (x ^ (3 ^ m) - x + δ) ^ 4 + x)) ^ (3 ^ m) -
        ((t * ((x + a) ^ (3 ^ m) - (x + a) + δ) ^ 4 + (x + a)) -
          c * (t * (x ^ (3 ^ m) - x + δ) ^ 4 + x)) =
      (1 - c) * ((1 - t ^ 4) * (x ^ (3 ^ m) - x) - t ^ 2 * (x ^ (3 ^ m) - x) ^ 3) +
        ((t ^ 5 - t ^ 4 * δ - t ^ 2 * δ ^ 3) * (1 - c) +
          (1 - t ^ 4) * (a ^ (3 ^ m) - a) - t ^ 2 * (a ^ (3 ^ m) - a) ^ 3) := by
    intro x
    have h1 := hskew_F (x + a)
    have h2 := hskew_F x
    have hxa_w : (x + a) ^ (3 ^ m) - (x + a) = (x ^ (3 ^ m) - x) + (a ^ (3 ^ m) - a) := by
      rw [add_pow_expChar_pow]
      ring
    have hxa_w3 : ((x + a) ^ (3 ^ m) - (x + a)) ^ 3 =
        (x ^ (3 ^ m) - x) ^ 3 + (a ^ (3 ^ m) - a) ^ 3 := by
      rw [hxa_w]
      exact add_pow_expChar _ _ 3
    have hlin_frob : ∀ p q : K, (p - c * q) ^ (3 ^ m) - (p - c * q) =
        (p ^ (3 ^ m) - p) - c * (q ^ (3 ^ m) - q) := by
      intro p q
      rw [sub_pow_expChar_pow, mul_pow, hc_mem]
      ring
    rw [hlin_frob, h1, h2, hxa_w3, hxa_w]
    ring
  change ((t * ((x₁ + a) ^ (3 ^ m) - (x₁ + a) + δ) ^ 4 + (x₁ + a)) -
      c * (t * (x₁ ^ (3 ^ m) - x₁ + δ) ^ 4 + x₁)) ^ (3 ^ m) -
    ((t * ((x₁ + a) ^ (3 ^ m) - (x₁ + a) + δ) ^ 4 + (x₁ + a)) -
      c * (t * (x₁ ^ (3 ^ m) - x₁ + δ) ^ 4 + x₁)) =
    ((t * ((x₂ + a) ^ (3 ^ m) - (x₂ + a) + δ) ^ 4 + (x₂ + a)) -
      c * (t * (x₂ ^ (3 ^ m) - x₂ + δ) ^ 4 + x₂)) ^ (3 ^ m) -
    ((t * ((x₂ + a) ^ (3 ^ m) - (x₂ + a) + δ) ^ 4 + (x₂ + a)) -
      c * (t * (x₂ ^ (3 ^ m) - x₂ + δ) ^ 4 + x₂)) at hskew_eq
  rw [hskew_side x₁, hskew_side x₂] at hskew_eq
  set v := (x₁ ^ (3 ^ m) - x₁) - (x₂ ^ (3 ^ m) - x₂)
  have hv_eq : (1 - t ^ 4) * v - t ^ 2 * v ^ 3 = 0 := by
    have hcancel :
        (1 - c) * ((1 - t ^ 4) * (x₁ ^ 3 ^ m - x₁) - t ^ 2 * (x₁ ^ 3 ^ m - x₁) ^ 3) =
        (1 - c) * ((1 - t ^ 4) * (x₂ ^ 3 ^ m - x₂) - t ^ 2 * (x₂ ^ 3 ^ m - x₂) ^ 3) :=
      add_right_cancel hskew_eq
    have hcancel2 := mul_left_cancel₀ h1c_ne hcancel
    have hv3 : v ^ 3 = (x₁ ^ (3 ^ m) - x₁) ^ 3 - (x₂ ^ (3 ^ m) - x₂) ^ 3 := by
      dsimp only [v]
      exact sub_pow_expChar _ _
    rw [hv3]
    dsimp only [v]
    linear_combination hcancel2
  have hv_neg : v ^ (3 ^ m) = -v := by
    dsimp only [v]
    rw [sub_pow_expChar_pow, sub_pow_expChar_pow, sub_pow_expChar_pow, hx_card x₁, hx_card x₂]
    ring
  have hv_zero : v = 0 := by
    by_contra hv_ne
    rcases eq_or_ne t 0 with ht0 | ht_ne
    · rw [ht0] at hv_eq
      exact hv_ne (by linear_combination hv_eq)
    · have htv2 : r ^ 2 = t ^ 2 * v ^ 2 := by
        have hmul : ((1 - t ^ 4) - t ^ 2 * v ^ 2) * v = 0 := by
          linear_combination hv_eq
        have h0 := (mul_eq_zero.mp hmul).resolve_right hv_ne
        rw [hr_sq]
        exact sub_eq_zero.mp h0
      refine not_exists_sq_eq_of_pow_eq_neg_charThree hv_neg hv_ne ⟨r * t⁻¹, ?_, ?_⟩
      · rw [mul_pow, inv_pow, hr_mem, ht_mem]
      · have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
        rw [mul_pow, inv_pow, htv2]
        field_simp [ht2_ne]
  have hw_eq : x₁ ^ (3 ^ m) - x₁ = x₂ ^ (3 ^ m) - x₂ := sub_eq_zero.mp hv_zero
  have hwa_eq : (x₁ + a) ^ (3 ^ m) - (x₁ + a) = (x₂ + a) ^ (3 ^ m) - (x₂ + a) := by
    rw [add_pow_expChar_pow, add_pow_expChar_pow]
    calc
      x₁ ^ 3 ^ m + a ^ 3 ^ m - (x₁ + a) = (x₁ ^ 3 ^ m - x₁) + (a ^ 3 ^ m - a) := by ring
      _ = (x₂ ^ 3 ^ m - x₂) + (a ^ 3 ^ m - a) := by rw [hw_eq]
      _ = x₂ ^ 3 ^ m + a ^ 3 ^ m - (x₂ + a) := by ring
  rw [hw_eq, hwa_eq] at hEq
  have hlin : (1 - c) * x₁ = (1 - c) * x₂ := by
    linear_combination hEq
  exact mul_left_cancel₀ h1c_ne hlin

/-- Over a finite field $K$ of characteristic $3$ and cardinality $3^{2m}$ ($m \ge 1$), if
$1 - \mathrm{Tr}_m^{2m}(\delta)^4$ is a square in $\mathbb{F}_{3^m}$, then
$F(X) = (X^{3^m} - X + \delta)^{3^m + 4} + (X^{3^m} - X + \delta)^5 + X$ is a permutation
polynomial of $K$. -/
theorem isPermutation_permPolyT6 {K : Type*} [Field K] [Finite K] [CharP K 3]
    [Algebra (ZMod 3) K] {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 3 ^ (2 * m)) {δ : K}
    (hsq : ∃ r ∈ IntermediateField.frobeniusPow (ZMod 3) K m,
      r ^ 2 = 1 - (relTrace 3 m (2 * m) δ) ^ 4) :
    (permPolyT6 m δ).IsPermutation := by
  rw [isPermutation_iff_isPcN_zero]
  exact isPcN_permPolyT6_subfield hm hcard hsq (zero_mem _) zero_ne_one

/-- Cardinality of the degree-$m$ Frobenius-power subfield $\mathbb{F}_{3^m} \subseteq K$ over a
finite field extension $K / \mathrm{ZMod}\,3$ of cardinality $3^{2m}$. -/
theorem natCard_frobeniusPow_charThree {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 3) K] {m : ℕ} (hcard : Nat.card K = 3 ^ (2 * m)) :
    Nat.card (IntermediateField.frobeniusPow (ZMod 3) K m) = 3 ^ m := by
  have hfin : Module.finrank (ZMod 3) K = 2 * m := by
    have hpow : 3 ^ Module.finrank (ZMod 3) K = 3 ^ (2 * m) := by
      calc
        3 ^ Module.finrank (ZMod 3) K
          = Nat.card (ZMod 3) ^ Module.finrank (ZMod 3) K := by rw [Nat.card_zmod]
        _ = Nat.card K := (Module.natCard_eq_pow_finrank (K := ZMod 3) (V := K)).symm
        _ = 3 ^ (2 * m) := hcard
    exact Nat.pow_right_injective (by decide : 1 < 3) hpow
  have hdvd : m ∣ Module.finrank (ZMod 3) K := ⟨2, by rw [hfin, mul_comm]⟩
  rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]

/-- Cardinality of the $-1$-eigenspace $V_- = \{v \in K : v^{3^m} = -v\}$ of Frobenius on a field
$K$ of characteristic $3$ and cardinality $3^{2m}$: the additive group homomorphism
$z \mapsto z^{3^m} - z$ maps $K$ onto $V_-$ with kernel $\mathbb{F}_{3^m}$, so $|V_-| = 3^m$. -/
theorem card_frob_neg_charThree {K : Type*} [Field K] [Finite K] [CharP K 3]
    [Algebra (ZMod 3) K] {m : ℕ} (hcard : Nat.card K = 3 ^ (2 * m)) :
    Nat.card {v : K // v ^ (3 ^ m) = -v} = 3 ^ m ∧
      ∀ v : K, v ^ (3 ^ m) = -v → ∃ a : K, a ^ (3 ^ m) - a = v := by
  let _ := Fintype.ofFinite K
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : ExpChar K 3 := ExpChar.prime Nat.prime_three
  have hx_card : ∀ z : K, (z ^ (3 ^ m)) ^ (3 ^ m) = z := by
    intro z
    have hexp : m + m = 2 * m := by omega
    rw [← pow_mul, ← pow_add, hexp, ← hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card z
  have hsurj : ∀ v : K, v ^ (3 ^ m) = -v → ∃ a : K, a ^ (3 ^ m) - a = v := by
    intro v hv
    refine ⟨v, ?_⟩
    rw [hv]
    have h3 : (3 : K) = 0 := charThree_three_eq_zero
    linear_combination -v * h3
  let Vneg : AddSubgroup K :=
    { carrier := {v : K | v ^ (3 ^ m) = -v}
      zero_mem' := by simp [zero_pow (pow_ne_zero m (by decide : 3 ≠ 0))]
      add_mem' := fun {x y} hx hy ↦ by
        change (x + y) ^ (3 ^ m) = -(x + y)
        rw [add_pow_expChar_pow, hx, hy, neg_add]
      neg_mem' := fun {x} hx ↦ by
        change (-x) ^ (3 ^ m) = -(-x)
        rw [(Odd.pow (by decide : Odd 3)).neg_pow, hx] }
  let φ : K →+ Vneg :=
    { toFun := fun z ↦ ⟨z ^ (3 ^ m) - z, by
        change (z ^ (3 ^ m) - z) ^ (3 ^ m) = -(z ^ (3 ^ m) - z)
        rw [sub_pow_expChar_pow, hx_card z]
        ring⟩
      map_zero' := Subtype.ext (by simp [zero_pow (pow_ne_zero m (by decide : 3 ≠ 0))])
      map_add' := fun x y ↦ Subtype.ext (by
        change (x + y) ^ (3 ^ m) - (x + y) = (x ^ (3 ^ m) - x) + (y ^ (3 ^ m) - y)
        rw [add_pow_expChar_pow]
        ring) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨v, hv⟩
    rcases hsurj v hv with ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩
  have hker_card : Nat.card φ.ker = 3 ^ m := by
    let E := IntermediateField.frobeniusPow (ZMod 3) K m
    have hequiv : φ.ker ≃ E :=
      { toFun := fun z ↦ ⟨z.1, by
          rw [mem_frobeniusPow_zmod_iff]
          have hz : z.1 ^ (3 ^ m) - z.1 = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp z.2)
          exact sub_eq_zero.mp hz⟩
        invFun := fun z ↦ ⟨z.1, AddMonoidHom.mem_ker.mpr <| Subtype.ext <| by
          have hz := (mem_frobeniusPow_zmod_iff (x := z.1)).mp z.2
          exact sub_eq_zero.mpr hz⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hequiv]
    exact natCard_frobeniusPow_charThree hcard
  have hidx := AddSubgroup.card_mul_index φ.ker
  have hquot_card : φ.ker.index = Nat.card {v : K // v ^ (3 ^ m) = -v} := by
    rw [AddSubgroup.index_eq_card]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)).trans rfl
  rw [hker_card, hquot_card, hcard] at hidx
  have hpow : 3 ^ (2 * m) = 3 ^ m * 3 ^ m := by rw [← pow_add, ← two_mul]
  rw [hpow] at hidx
  exact ⟨Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) m) hidx, hsurj⟩

end CharThreeEven

end Papers.arxiv_2310_20205
