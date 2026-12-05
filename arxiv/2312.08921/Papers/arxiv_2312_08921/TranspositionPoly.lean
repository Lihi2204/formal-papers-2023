module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amr Ali Abdulkader Al-Maktry, "A simple
   polynomial for a transposition over finite fields", arXiv:2312.08921 (v1),
   https://arxiv.org/abs/2312.08921. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.Data.ZMod.Basic

/-!
# Transposition Polynomials over Finite Fields

This module formalizes the polynomial constructions for transpositions over finite fields from the
first half of Amr Ali Abdulkader Al-Maktry's paper *"A simple polynomial for a transposition over
finite fields"* (`arXiv:2312.08921v1`), under standard Lean axioms:

1. **Base transposition polynomial and affine lift**: `transpositionZeroOnePoly R q` given by
   $x + \sum_{k=0}^{q-2} x^k$, together with its affine conjugate `transpositionPoly q a b inv` and
   field specialization `fieldTranspositionPoly q a b`, coefficient formulas, exact degree $q - 2$,
   and compatibility with ring homomorphisms.
2. **Product-of-linear-factors identity and transposition `(0 1)`**: the factorization
   $X^q - X = \prod_{c \in \mathbb{F}_q} (X - c)$ and its consequence
   $\prod_{c \in \mathbb{F}_q \setminus \{0, 1\}} (X - c) = \sum_{k=0}^{q-2} x^k$, proving that
   `transpositionZeroOnePoly K q` induces `Equiv.swap 0 1` over any finite field $K$ with
   $|K| > 2$.
3. **General transposition `(a b)`**: for any finite field $K$ with $q = |K| > 2$ and distinct
   $a \neq b \in K$, `fieldTranspositionPoly q a b` has degree $q - 2$ and induces `Equiv.swap a b`.
4. **Historical transposition polynomials**: Carlitz's polynomial `carlitzPoly` of degree
   $(q - 2)^3$ inducing `(0 a)`, Zieve's triple-composite polynomial `zievePoly` of degree
   $(q - 2)^3$ inducing `(0 1)`, and Martin's prime-field specialization `martinZeroOnePoly` /
   `martinPoly` over $\mathbb{Z}/p\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2312_08921.transpositionZeroOnePoly`,
  `Papers.arxiv_2312_08921.transpositionPoly`,
  `Papers.arxiv_2312_08921.fieldTranspositionPoly`: degree-$(q - 2)$ transposition polynomials and
  ring-homomorphism reduction lemmas.
- `Papers.arxiv_2312_08921.prod_univ_X_sub_C`,
  `Papers.arxiv_2312_08921.prod_erase_zero_erase_one_X_sub_C`: finite-field linear-factor product
  identities.
- `Papers.arxiv_2312_08921.eval_transpositionZeroOnePoly_eq_swap`,
  `Papers.arxiv_2312_08921.isPermutation_transpositionZeroOnePoly`,
  `Papers.arxiv_2312_08921.toEquiv_transpositionZeroOnePoly`: transposition `(0 1)` over $K$.
- `Papers.arxiv_2312_08921.eval_fieldTranspositionPoly_eq_swap`,
  `Papers.arxiv_2312_08921.isPermutation_fieldTranspositionPoly`,
  `Papers.arxiv_2312_08921.toEquiv_fieldTranspositionPoly`,
  `Papers.arxiv_2312_08921.natDegree_fieldTranspositionPoly`: Theorem 1.
- `Papers.arxiv_2312_08921.carlitzPoly`, `Papers.arxiv_2312_08921.zieveBasePoly`,
  `Papers.arxiv_2312_08921.zievePoly`, `Papers.arxiv_2312_08921.martinZeroOnePoly`,
  `Papers.arxiv_2312_08921.martinPoly`: historical transposition polynomials and their induced
  permutations and degrees.

## Source correspondence

- `Carlpol.tex` (lines 31–91):
  - Eq. (1) (Carlitz's polynomial $g_a$): `carlitzPoly`, `eval_carlitzPoly_eq_swap`,
    `isPermutation_carlitzPoly`, `carlitzPoly_ne_zero`, `natDegree_carlitzPoly`.
  - Zieve's construction ($r(x) = 1 - x^{q-2}$, $f = r \circ r \circ r$): `zieveBasePoly`,
    `zievePoly`, `eval_zievePoly_eq_swap`, `isPermutation_zievePoly`, `zievePoly_ne_zero`,
    `natDegree_zievePoly`.
  - Eq. (2)–(3) (`\label{Mart}`, Martin's polynomial over $\mathbb{F}_p$): `martinZeroOnePoly`,
    `martinPoly`, `eval_martinZeroOnePoly_eq_swap`, `eval_martinPoly_eq_swap`,
    `isPermutation_martinPoly`, `natDegree_martinPoly`.
  - Product-of-linear-factors identity (lines 65–67): `prod_univ_X_sub_C`,
    `X_mul_X_sub_one_mul_geom_sum`, `prod_erase_zero_erase_one_X_sub_C`.
  - Eq. (4) (`\label{hak}`, transposition $(0\,1)$; interpreting the printed ellipsis
    $x^{q-2} + x^{q-1} + \cdots$ per line 56 and line 67 as $x^{q-2} + x^{q-3} + \cdots$):
    `transpositionZeroOnePoly`, `eval_transpositionZeroOnePoly_eq_swap`,
    `isPermutation_transpositionZeroOnePoly`, `toEquiv_transpositionZeroOnePoly`,
    `natDegree_transpositionZeroOnePoly`.
  - Eq. (5)–(6), Theorem 1 (`\label{haky}` / `\label{hakigen}`), and degree $q - 2$ (abstract and
    introduction): `transpositionPoly`, `fieldTranspositionPoly`,
    `eval_fieldTranspositionPoly_eq_swap`, `isPermutation_fieldTranspositionPoly`,
    `toEquiv_fieldTranspositionPoly`, `fieldTranspositionPoly_ne_zero`,
    `natDegree_fieldTranspositionPoly`, `degree_fieldTranspositionPoly`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2312_08921

private lemma isPermutation_of_eval_eq_equiv {R : Type*} [Semiring R] {f : R[X]}
    (e : R ≃ R) (he : ∀ x : R, f.eval x = e x) : f.IsPermutation := by
  rw [Polynomial.isPermutation_iff]
  have hfun : (fun x : R ↦ f.eval x) = e := funext he
  rw [hfun]
  exact e.bijective

private lemma toEquiv_eq_of_eval_eq {R : Type*} [Semiring R] {f : R[X]}
    (hf : f.IsPermutation) (e : R ≃ R) (he : ∀ x : R, f.eval x = e x) : hf.toEquiv = e := by
  ext x
  simp [he x]

private lemma two_ne_zero_of_card_eq_three {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 3) : (2 : K) ≠ 0 := by
  intro h2
  have hchar2 : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
  have hrc : ringChar K = 2 := ringChar.eq K 2
  have heven := FiniteField.even_card_of_char_two hrc
  omega

section BasePolynomials

/-- The base transposition polynomial $x + \sum_{k=0}^{q-2} x^k \in R[X]$ (for $q \ge 3$,
$x^{q-2} + \cdots + x^2 + 2x + 1$), inducing the transposition $(0\,1)$ over a finite field of
cardinality $q > 2$. -/
noncomputable def transpositionZeroOnePoly (R : Type*) [CommRing R] (q : ℕ) : R[X] :=
  X + ∑ k ∈ range (q - 1), X ^ k

/-- Definitional unfolding of `transpositionZeroOnePoly`. -/
theorem transpositionZeroOnePoly_def (R : Type*) [CommRing R] (q : ℕ) :
    transpositionZeroOnePoly R q = X + ∑ k ∈ range (q - 1), X ^ k :=
  rfl

/-- Mapping `transpositionZeroOnePoly` along a ring homomorphism `φ : R →+* S` gives
`transpositionZeroOnePoly S q`. -/
@[simp]
theorem map_transpositionZeroOnePoly {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (q : ℕ) :
    (transpositionZeroOnePoly R q).map φ = transpositionZeroOnePoly S q := by
  simp [transpositionZeroOnePoly, Polynomial.map_sum]

/-- Evaluation formula for `transpositionZeroOnePoly`. -/
theorem eval_transpositionZeroOnePoly (R : Type*) [CommRing R] (q : ℕ) (x : R) :
    (transpositionZeroOnePoly R q).eval x = x + ∑ k ∈ range (q - 1), x ^ k := by
  simp [transpositionZeroOnePoly, eval_finsetSum]

/-- Explicit form of `transpositionZeroOnePoly R 3 = C 2 * X + 1`. -/
theorem transpositionZeroOnePoly_three (R : Type*) [CommRing R] :
    transpositionZeroOnePoly R 3 = C 2 * X + 1 := by
  simp only [transpositionZeroOnePoly, Nat.reduceSub, sum_range_succ, range_zero, sum_empty,
    zero_add, pow_zero, pow_one, map_ofNat]
  ring

/-- Coefficient formula for `transpositionZeroOnePoly R q`. -/
theorem coeff_transpositionZeroOnePoly (R : Type*) [CommRing R] (q n : ℕ) :
    (transpositionZeroOnePoly R q).coeff n =
      (if n = 1 then 1 else 0) + (if n < q - 1 then 1 else 0) := by
  rw [transpositionZeroOnePoly_def, coeff_add, coeff_X, finsetSum_coeff]
  have hsum : ∑ k ∈ range (q - 1), ((X ^ k : R[X]).coeff n) =
      if n < q - 1 then (1 : R) else 0 := by
    simp_rw [coeff_X_pow]
    by_cases hn : n < q - 1
    · rw [ite_eq_left hn, sum_eq_single_of_mem n (mem_range.mpr hn)]
      · simp
      · intro k _ hkn
        simp [hkn.symm]
    · rw [ite_eq_right hn, sum_eq_zero]
      intro k hk
      rw [mem_range] at hk
      simp [show n ≠ k by omega]
  rw [hsum]
  congr 1
  by_cases hn1 : n = 1
  · simp [hn1]
  · simp [hn1, Ne.symm hn1]

/-- The constant coefficient of `transpositionZeroOnePoly R q` is `1` for `2 ≤ q`. -/
theorem coeff_transpositionZeroOnePoly_zero (R : Type*) [CommRing R] {q : ℕ} (hq : 2 ≤ q) :
    (transpositionZeroOnePoly R q).coeff 0 = 1 := by
  rw [coeff_transpositionZeroOnePoly]
  simp [show 0 < q - 1 by omega]

/-- The degree-$1$ coefficient of `transpositionZeroOnePoly R q` is `2` for `3 ≤ q`. -/
theorem coeff_transpositionZeroOnePoly_one (R : Type*) [CommRing R] {q : ℕ} (hq : 3 ≤ q) :
    (transpositionZeroOnePoly R q).coeff 1 = 2 := by
  rw [coeff_transpositionZeroOnePoly]
  simp [show 1 < q - 1 by omega, one_add_one_eq_two]

/-- For `2 ≤ n < q - 1`, the $n$-th coefficient of `transpositionZeroOnePoly R q` is `1`. -/
theorem coeff_transpositionZeroOnePoly_of_two_le (R : Type*) [CommRing R] {q n : ℕ}
    (hn2 : 2 ≤ n) (hnq : n < q - 1) :
    (transpositionZeroOnePoly R q).coeff n = 1 := by
  rw [coeff_transpositionZeroOnePoly, ite_eq_right (by omega), ite_eq_left hnq, zero_add]

/-- All coefficients of `transpositionZeroOnePoly R q` of degree $\ge q - 1$ vanish for `3 ≤ q`. -/
theorem coeff_transpositionZeroOnePoly_of_le (R : Type*) [CommRing R] {q n : ℕ}
    (hq : 3 ≤ q) (hn : q - 1 ≤ n) :
    (transpositionZeroOnePoly R q).coeff n = 0 := by
  rw [coeff_transpositionZeroOnePoly, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- For `3 ≤ q` over a nontrivial commutative ring $R$, `transpositionZeroOnePoly R q` is
nonzero. -/
theorem transpositionZeroOnePoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {q : ℕ}
    (hq : 3 ≤ q) : transpositionZeroOnePoly R q ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : R[X] ↦ p.coeff 0) h0
  rw [coeff_transpositionZeroOnePoly_zero R (by omega), coeff_zero] at hc
  exact one_ne_zero hc

/-- Upper bound `(transpositionZeroOnePoly R q).natDegree ≤ q - 2` for `3 ≤ q`. -/
theorem natDegree_transpositionZeroOnePoly_le (R : Type*) [CommRing R] {q : ℕ}
    (hq : 3 ≤ q) : (transpositionZeroOnePoly R q).natDegree ≤ q - 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  exact coeff_transpositionZeroOnePoly_of_le R hq (by omega)

/-- Leading coefficient of `transpositionZeroOnePoly R q` when `3 ≤ q` and `(2 : R) ≠ 0` if `q = 3`.
-/
theorem leadingCoeff_transpositionZeroOnePoly (R : Type*) [CommRing R] [Nontrivial R] {q : ℕ}
    (hq : 3 ≤ q) (h2 : q = 3 → (2 : R) ≠ 0) :
    (transpositionZeroOnePoly R q).leadingCoeff = if q = 3 then 2 else 1 := by
  have hle := natDegree_transpositionZeroOnePoly_le R hq
  have hcoeff : (transpositionZeroOnePoly R q).coeff (q - 2) = if q = 3 then 2 else 1 := by
    by_cases hq3 : q = 3
    · subst hq3
      simpa using coeff_transpositionZeroOnePoly_one R (le_refl 3)
    · rw [ite_eq_right hq3]
      exact coeff_transpositionZeroOnePoly_of_two_le R (by omega) (by omega)
  have hne : (transpositionZeroOnePoly R q).coeff (q - 2) ≠ 0 := by
    rw [hcoeff]
    split_ifs with hq3
    · exact h2 hq3
    · exact one_ne_zero
  have hnat : (transpositionZeroOnePoly R q).natDegree = q - 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero hle hne
  rw [Polynomial.leadingCoeff, hnat, hcoeff]

/-- Exact natural degree `(transpositionZeroOnePoly R q).natDegree = q - 2` for `3 ≤ q` over a
nontrivial commutative ring $R$ (assuming `(2 : R) ≠ 0` when `q = 3`, as in `𝔽_3` and its local
lifts; note that over `ZMod 2` at `q = 3`, the polynomial reduces to `1` of degree `0`). -/
theorem natDegree_transpositionZeroOnePoly (R : Type*) [CommRing R] [Nontrivial R] {q : ℕ}
    (hq : 3 ≤ q) (h2 : q = 3 → (2 : R) ≠ 0) :
    (transpositionZeroOnePoly R q).natDegree = q - 2 := by
  have hle := natDegree_transpositionZeroOnePoly_le R hq
  refine natDegree_eq_of_le_of_coeff_ne_zero hle ?_
  by_cases hq3 : q = 3
  · subst hq3
    simpa [coeff_transpositionZeroOnePoly_one R (le_refl 3)] using h2 rfl
  · rw [coeff_transpositionZeroOnePoly_of_two_le R (by omega) (by omega)]
    exact one_ne_zero

/-- Unconditional natural degree `q - 2` of `transpositionZeroOnePoly R q` for `4 ≤ q`. -/
theorem natDegree_transpositionZeroOnePoly_of_four_le (R : Type*) [CommRing R] [Nontrivial R]
    {q : ℕ} (hq : 4 ≤ q) :
    (transpositionZeroOnePoly R q).natDegree = q - 2 :=
  natDegree_transpositionZeroOnePoly R (by omega) fun h3 ↦ by omega

/-- Exact degree `(transpositionZeroOnePoly R q).degree = (q - 2 : ℕ)`. -/
theorem degree_transpositionZeroOnePoly (R : Type*) [CommRing R] [Nontrivial R] {q : ℕ}
    (hq : 3 ≤ q) (h2 : q = 3 → (2 : R) ≠ 0) :
    (transpositionZeroOnePoly R q).degree = (q - 2 : ℕ) := by
  rw [degree_eq_natDegree (transpositionZeroOnePoly_ne_zero R hq),
    natDegree_transpositionZeroOnePoly R hq h2]

/-- Over a finite field $K$ with $|K| > 2$, `transpositionZeroOnePoly K (Fintype.card K)` has
natural degree $|K| - 2$. -/
theorem natDegree_transpositionZeroOnePoly_card (K : Type*) [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) :
    (transpositionZeroOnePoly K (Fintype.card K)).natDegree = Fintype.card K - 2 :=
  natDegree_transpositionZeroOnePoly K hq two_ne_zero_of_card_eq_three

/-- Over a finite field $K$ with $|K| > 2$, `transpositionZeroOnePoly K (Fintype.card K)` has
degree `(|K| - 2 : ℕ)`. -/
theorem degree_transpositionZeroOnePoly_card (K : Type*) [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) :
    (transpositionZeroOnePoly K (Fintype.card K)).degree = (Fintype.card K - 2 : ℕ) :=
  degree_transpositionZeroOnePoly K hq two_ne_zero_of_card_eq_three

/-- The general transposition polynomial $(b - a) f(\mathrm{inv} \cdot (x - a)) + a \in R[X]$,
where $f$ is `transpositionZeroOnePoly R q`. -/
noncomputable def transpositionPoly {R : Type*} [CommRing R] (q : ℕ) (a b inv : R) : R[X] :=
  C (b - a) * (transpositionZeroOnePoly R q).comp (C inv * (X - C a)) + C a

/-- Definitional unfolding of `transpositionPoly`. -/
theorem transpositionPoly_def {R : Type*} [CommRing R] (q : ℕ) (a b inv : R) :
    transpositionPoly q a b inv =
      C (b - a) * (transpositionZeroOnePoly R q).comp (C inv * (X - C a)) + C a :=
  rfl

/-- Mapping `transpositionPoly` along a ring homomorphism `φ : R →+* S` transforms the parameters
`a`, `b`, and `inv` by `φ`. -/
@[simp]
theorem map_transpositionPoly {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (q : ℕ) (a b inv : R) :
    (transpositionPoly q a b inv).map φ = transpositionPoly q (φ a) (φ b) (φ inv) := by
  simp [transpositionPoly, Polynomial.map_comp]

/-- Evaluation formula for `transpositionPoly`. -/
theorem eval_transpositionPoly {R : Type*} [CommRing R] (q : ℕ) (a b inv c : R) :
    (transpositionPoly q a b inv).eval c =
      (b - a) * (transpositionZeroOnePoly R q).eval (inv * (c - a)) + a := by
  simp [transpositionPoly, eval_comp]

/-- Exact natural degree `q - 2` of `transpositionPoly q a b inv` over a nontrivial commutative
ring $R$ when `b - a` and `inv` are units, `3 ≤ q`, and `(2 : R) ≠ 0` if `q = 3`. -/
theorem natDegree_transpositionPoly {R : Type*} [CommRing R] [Nontrivial R] {q : ℕ}
    (hq : 3 ≤ q) (h2 : q = 3 → (2 : R) ≠ 0) {a b inv : R}
    (hba : IsUnit (b - a)) (hinv : IsUnit inv) :
    (transpositionPoly q a b inv).natDegree = q - 2 := by
  let p := transpositionZeroOnePoly R q
  let s : R[X] := C inv * (X - C a)
  have hs_rew : s = C inv * X - C (inv * a) := by
    simp only [s, mul_sub, map_mul]
  have hs_deg : s.natDegree = 1 := by
    rw [hs_rew, natDegree_sub_C, natDegree_C_mul_X _ hinv.ne_zero]
  have hs_lc : s.leadingCoeff = inv := by
    rw [Polynomial.leadingCoeff, hs_deg, hs_rew, coeff_sub, coeff_C_mul_X, coeff_C]
    simp
  have hp_deg : p.natDegree = q - 2 := natDegree_transpositionZeroOnePoly R hq h2
  have hp_lc : p.leadingCoeff = if q = 3 then 2 else 1 :=
    leadingCoeff_transpositionZeroOnePoly R hq h2
  have hp_lc_ne : p.leadingCoeff ≠ 0 := by
    rw [hp_lc]
    split_ifs with hq3
    · exact h2 hq3
    · exact one_ne_zero
  have hcomp_mul_ne : p.leadingCoeff * s.leadingCoeff ^ p.natDegree ≠ 0 := by
    rw [hs_lc]
    exact fun h ↦ hp_lc_ne ((hinv.pow p.natDegree).mul_left_eq_zero.mp h)
  have hcomp_deg : (p.comp s).natDegree = q - 2 := by
    rw [natDegree_comp_eq_of_mul_ne_zero hcomp_mul_ne, hp_deg, hs_deg, mul_one]
  have hcomp_lc_ne : (p.comp s).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff, hcomp_deg, ← mul_one (q - 2), ← hs_deg, ← hp_deg,
      coeff_comp_degree_mul_degree (by rw [hs_deg]; exact one_ne_zero)]
    exact hcomp_mul_ne
  have hmul_deg : (C (b - a) * p.comp s).natDegree = q - 2 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · exact (natDegree_C_mul_le _ _).trans hcomp_deg.le
    · rw [coeff_C_mul, ← hcomp_deg, ← Polynomial.leadingCoeff]
      exact fun h ↦ hcomp_lc_ne (hba.mul_right_eq_zero.mp h)
  rw [transpositionPoly_def, natDegree_add_C]
  exact hmul_deg

/-- Nonvanishing of `transpositionPoly q a b inv` over a nontrivial commutative ring $R$ when
`b - a` and `inv` are units, `3 ≤ q`, and `(2 : R) ≠ 0` if `q = 3`. -/
theorem transpositionPoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {q : ℕ}
    (hq : 3 ≤ q) (h2 : q = 3 → (2 : R) ≠ 0) {a b inv : R}
    (hba : IsUnit (b - a)) (hinv : IsUnit inv) :
    transpositionPoly q a b inv ≠ 0 := by
  have hdeg : 0 < (transpositionPoly q a b inv).natDegree := by
    rw [natDegree_transpositionPoly hq h2 hba hinv]
    omega
  exact ne_zero_of_natDegree_gt hdeg

/-- The transposition polynomial $f_{a,b}(x) \in K[X]$ over a field $K$, specialized from
`transpositionPoly` with inverse parameter `(b - a)⁻¹`. -/
noncomputable def fieldTranspositionPoly {K : Type*} [Field K] (q : ℕ) (a b : K) : K[X] :=
  transpositionPoly q a b (b - a)⁻¹

/-- Definitional unfolding of `fieldTranspositionPoly`. -/
theorem fieldTranspositionPoly_def {K : Type*} [Field K] (q : ℕ) (a b : K) :
    fieldTranspositionPoly q a b = transpositionPoly q a b (b - a)⁻¹ :=
  rfl

/-- Mapping `fieldTranspositionPoly` along a field homomorphism `φ : K →+* L` transforms `a` and
`b` by `φ`. -/
@[simp]
theorem map_fieldTranspositionPoly {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (q : ℕ) (a b : K) :
    (fieldTranspositionPoly q a b).map φ = fieldTranspositionPoly q (φ a) (φ b) := by
  simp [fieldTranspositionPoly, map_transpositionPoly, map_inv₀, map_sub]

/-- Reduction of `transpositionPoly` along a ring homomorphism `φ : R →+* K` into a field $K$,
whenever `φ inv = (φ b - φ a)⁻¹`. -/
theorem map_transpositionPoly_eq_fieldTranspositionPoly {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (q : ℕ) {a b inv : R} (hinv : φ inv = (φ b - φ a)⁻¹) :
    (transpositionPoly q a b inv).map φ = fieldTranspositionPoly q (φ a) (φ b) := by
  rw [map_transpositionPoly, hinv, fieldTranspositionPoly_def]

/-- Reduction of `transpositionPoly` along `φ : R →+* K` when `φ inv * (φ b - φ a) = 1`. -/
theorem map_transpositionPoly_eq_fieldTranspositionPoly_of_mul_eq_one {R K : Type*} [CommRing R]
    [Field K] (φ : R →+* K) (q : ℕ) {a b inv : R} (hinv : φ inv * (φ b - φ a) = 1) :
    (transpositionPoly q a b inv).map φ = fieldTranspositionPoly q (φ a) (φ b) :=
  map_transpositionPoly_eq_fieldTranspositionPoly φ q (eq_inv_of_mul_eq_one_left hinv)

/-- Evaluation formula for `fieldTranspositionPoly`. -/
theorem eval_fieldTranspositionPoly {K : Type*} [Field K] (q : ℕ) (a b c : K) :
    (fieldTranspositionPoly q a b).eval c =
      (b - a) * (transpositionZeroOnePoly K q).eval ((b - a)⁻¹ * (c - a)) + a := by
  simp [fieldTranspositionPoly, eval_transpositionPoly]

/-- At `a = 0`, `b = 1`, `inv = 1`, `transpositionPoly` reduces to `transpositionZeroOnePoly`. -/
theorem transpositionPoly_zero_one_one {R : Type*} [CommRing R] (q : ℕ) :
    transpositionPoly q (0 : R) 1 1 = transpositionZeroOnePoly R q := by
  simp [transpositionPoly]

/-- Over a field $K$, `fieldTranspositionPoly q 0 1` equals `transpositionZeroOnePoly K q`. -/
theorem fieldTranspositionPoly_zero_one {K : Type*} [Field K] (q : ℕ) :
    fieldTranspositionPoly q (0 : K) 1 = transpositionZeroOnePoly K q := by
  simp [fieldTranspositionPoly, transpositionPoly]

end BasePolynomials

section LinearFactorProduct

/-- Over any finite field $K$, $\prod_{c \in K} (X - c) = X^{|K|} - X$. -/
theorem prod_univ_X_sub_C {K : Type*} [Field K] [Fintype K] :
    ∏ c : K, (X - C c) = X ^ Fintype.card K - X := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hm : (X ^ Fintype.card K - X : K[X]).Monic := monic_X_pow_sub (by simp [hq])
  have hcard : Multiset.card (X ^ Fintype.card K - X : K[X]).roots =
      (X ^ Fintype.card K - X : K[X]).natDegree := by
    rw [FiniteField.roots_X_pow_card_sub_X, natDegree_X_pow_sub_X hq]
    exact Finset.card_univ
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  rw [FiniteField.roots_X_pow_card_sub_X] at hprod
  rw [Finset.prod_eq_multiset_prod]
  exact hprod

/-- Over any commutative ring $R$ and `1 ≤ q`, $X (X - 1) \sum_{k=0}^{q-2} X^k = X^q - X$. -/
theorem X_mul_X_sub_one_mul_geom_sum {R : Type*} [CommRing R] {q : ℕ} (hq : 1 ≤ q) :
    (X : R[X]) * (X - 1) * ∑ k ∈ range (q - 1), X ^ k = X ^ q - X := by
  rw [mul_assoc, mul_geom_sum, mul_sub, mul_one, ← pow_succ',
    show q - 1 + 1 = q by omega]

/-- Over a finite field $K$ with $|K| > 2$,
$\prod_{c \in K \setminus \{0, 1\}} (X - c) = \sum_{k=0}^{|K|-2} X^k$. -/
theorem prod_erase_zero_erase_one_X_sub_C {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 2 < Fintype.card K) :
    ∏ c ∈ ((univ : Finset K).erase 0).erase 1, (X - C c) =
      ∑ k ∈ range (Fintype.card K - 1), X ^ k := by
  have hfac1 : ∏ c : K, (X - C c) =
      (X - C (0 : K)) * ∏ c ∈ (univ : Finset K).erase 0, (X - C c) :=
    (mul_prod_erase univ (fun c : K ↦ X - C c) (mem_univ 0)).symm
  have h1mem : (1 : K) ∈ (univ : Finset K).erase 0 :=
    mem_erase.mpr ⟨one_ne_zero, mem_univ 1⟩
  have hfac2 : ∏ c ∈ (univ : Finset K).erase 0, (X - C c) =
      (X - C (1 : K)) * ∏ c ∈ ((univ : Finset K).erase 0).erase 1, (X - C c) :=
    (mul_prod_erase ((univ : Finset K).erase 0) (fun c : K ↦ X - C c) h1mem).symm
  have hprod : X * (X - 1) * ∏ c ∈ ((univ : Finset K).erase 0).erase 1, (X - C c) =
      X ^ Fintype.card K - X := by
    calc X * (X - 1) * ∏ c ∈ ((univ : Finset K).erase 0).erase 1, (X - C c)
        = (X - C (0 : K)) * ((X - C (1 : K)) *
            ∏ c ∈ ((univ : Finset K).erase 0).erase 1, (X - C c)) := by
          simp [mul_assoc]
      _ = ∏ c : K, (X - C c) := by rw [← hfac2, ← hfac1]
      _ = X ^ Fintype.card K - X := prod_univ_X_sub_C
  have hXne : (X * (X - 1) : K[X]) ≠ 0 := by
    refine mul_ne_zero X_ne_zero ?_
    intro hX1
    have h0 := congrArg (eval (0 : K)) hX1
    simp at h0
  exact mul_left_cancel₀ hXne (hprod.trans (X_mul_X_sub_one_mul_geom_sum (by omega)).symm)

end LinearFactorProduct

section MainTranspositionTheorems

/-- Over any finite field $K$ with $|K| > 2$, `transpositionZeroOnePoly K |K|` evaluates to the
transposition `Equiv.swap 0 1` at every element of $K$. -/
theorem eval_transpositionZeroOnePoly_eq_swap {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 2 < Fintype.card K) :
    ∀ x : K, (transpositionZeroOnePoly K (Fintype.card K)).eval x = Equiv.swap (0 : K) 1 x := by
  intro x
  rw [eval_transpositionZeroOnePoly]
  by_cases hx0 : x = 0
  · subst hx0
    have hpos : 0 < Fintype.card K - 1 := by omega
    rw [zero_add, sum_eq_single_of_mem 0 (mem_range.mpr hpos)]
    · simp
    · intro k _ hk0
      simp [zero_pow hk0]
  · by_cases hx1 : x = 1
    · subst hx1
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      have hcast : (1 : K) + (Fintype.card K - 1 : ℕ) = (Fintype.card K : K) := by
        rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (Fintype.card K - 1) = Fintype.card K by
          omega]
      rw [hcast, FiniteField.cast_card_eq_zero, Equiv.swap_apply_right]
    · have hxmem : x ∈ ((univ : Finset K).erase 0).erase 1 :=
        mem_erase.mpr ⟨hx1, mem_erase.mpr ⟨hx0, mem_univ x⟩⟩
      have hprod0 : (∑ k ∈ range (Fintype.card K - 1), x ^ k) = 0 := by
        have hid := congrArg (eval x) (prod_erase_zero_erase_one_X_sub_C hq)
        rw [eval_prod, eval_finsetSum] at hid
        have hzero : ∏ c ∈ ((univ : Finset K).erase 0).erase 1, (X - C c).eval x = 0 :=
          prod_eq_zero hxmem (by simp)
        simpa using hid.symm.trans hzero
      rw [hprod0, add_zero, Equiv.swap_apply_of_ne_of_ne hx0 hx1]

/-- Over any finite field $K$ with $|K| > 2$, `transpositionZeroOnePoly K |K|` is a permutation
polynomial. -/
theorem isPermutation_transpositionZeroOnePoly {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) :
    (transpositionZeroOnePoly K (Fintype.card K)).IsPermutation := by
  classical
  exact isPermutation_of_eval_eq_equiv (Equiv.swap (0 : K) 1)
    (eval_transpositionZeroOnePoly_eq_swap hq)

/-- The permutation induced by `transpositionZeroOnePoly K |K|` is `Equiv.swap 0 1`. -/
theorem toEquiv_transpositionZeroOnePoly {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 2 < Fintype.card K)
    (hf : (transpositionZeroOnePoly K (Fintype.card K)).IsPermutation :=
      isPermutation_transpositionZeroOnePoly hq) :
    hf.toEquiv = Equiv.swap (0 : K) 1 :=
  toEquiv_eq_of_eval_eq hf (Equiv.swap (0 : K) 1) (eval_transpositionZeroOnePoly_eq_swap hq)

/-- Over any finite field $K$ with $|K| > 2$ and distinct elements $a \neq b$,
`fieldTranspositionPoly |K| a b` evaluates to the transposition `Equiv.swap a b` everywhere on $K$.
-/
theorem eval_fieldTranspositionPoly_eq_swap {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 2 < Fintype.card K) {a b : K} (hab : a ≠ b) :
    ∀ c : K, (fieldTranspositionPoly (Fintype.card K) a b).eval c = Equiv.swap a b c := by
  intro c
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [eval_fieldTranspositionPoly, eval_transpositionZeroOnePoly_eq_swap hq]
  by_cases hca : c = a
  · subst hca
    simp
  · by_cases hcb : c = b
    · subst hcb
      rw [inv_mul_cancel₀ hba]
      simp
    · have hne0 : (b - a)⁻¹ * (c - a) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hba) (sub_ne_zero.mpr hca)
      have hne1 : (b - a)⁻¹ * (c - a) ≠ 1 := by
        intro h1
        have hmul := congrArg (fun t ↦ (b - a) * t) h1
        rw [← mul_assoc, mul_inv_cancel₀ hba, one_mul, mul_one] at hmul
        exact hcb (sub_left_inj.mp hmul)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, ← mul_assoc, mul_inv_cancel₀ hba, one_mul,
        sub_add_cancel, Equiv.swap_apply_of_ne_of_ne hca hcb]

/-- Over any finite field $K$ with $|K| > 2$ and distinct elements $a \neq b$,
`fieldTranspositionPoly |K| a b` is a permutation polynomial of $K$. -/
theorem isPermutation_fieldTranspositionPoly {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) {a b : K} (hab : a ≠ b) :
    (fieldTranspositionPoly (Fintype.card K) a b).IsPermutation := by
  classical
  exact isPermutation_of_eval_eq_equiv (Equiv.swap a b)
    (eval_fieldTranspositionPoly_eq_swap hq hab)

/-- The permutation of $K$ induced by `fieldTranspositionPoly |K| a b` is `Equiv.swap a b`. -/
theorem toEquiv_fieldTranspositionPoly {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 2 < Fintype.card K) {a b : K} (hab : a ≠ b) :
    (isPermutation_fieldTranspositionPoly hq hab).toEquiv = Equiv.swap a b :=
  toEquiv_eq_of_eval_eq (isPermutation_fieldTranspositionPoly hq hab) (Equiv.swap a b)
    (eval_fieldTranspositionPoly_eq_swap hq hab)

/-- Over a finite field $K$ with $|K| > 2$ and $a \neq b$, `fieldTranspositionPoly |K| a b` is
nonzero. -/
theorem fieldTranspositionPoly_ne_zero {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) {a b : K} (hab : a ≠ b) :
    fieldTranspositionPoly (Fintype.card K) a b ≠ 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  exact transpositionPoly_ne_zero hq two_ne_zero_of_card_eq_three
    hba.isUnit (inv_ne_zero hba).isUnit

/-- Over a finite field $K$ with $|K| > 2$ and $a \neq b$, `fieldTranspositionPoly |K| a b` has
natural degree $|K| - 2$. -/
theorem natDegree_fieldTranspositionPoly {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) {a b : K} (hab : a ≠ b) :
    (fieldTranspositionPoly (Fintype.card K) a b).natDegree = Fintype.card K - 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  exact natDegree_transpositionPoly hq two_ne_zero_of_card_eq_three
    hba.isUnit (inv_ne_zero hba).isUnit

/-- Over a finite field $K$ with $|K| > 2$ and $a \neq b$, `fieldTranspositionPoly |K| a b` has
degree `(|K| - 2 : ℕ)`. -/
theorem degree_fieldTranspositionPoly {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) {a b : K} (hab : a ≠ b) :
    (fieldTranspositionPoly (Fintype.card K) a b).degree = (Fintype.card K - 2 : ℕ) := by
  rw [degree_eq_natDegree (fieldTranspositionPoly_ne_zero hq hab),
    natDegree_fieldTranspositionPoly hq hab]

end MainTranspositionTheorems

section HistoricalPolynomials

private lemma pow_card_sub_two_eq_inv {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) (y : K) : y ^ (Fintype.card K - 2) = y⁻¹ := by
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow (by omega), inv_zero]
  · apply mul_right_cancel₀ hy
    rw [← pow_succ, show Fintype.card K - 2 + 1 = Fintype.card K - 1 by omega,
      FiniteField.pow_card_sub_one_eq_one y hy, inv_mul_cancel₀ hy]

/-- Carlitz's transposition polynomial
$g_a(x) = -a^2(((x - a)^{q-2} + a^{-1})^{q-2} - a)^{q-2} \in K[X]$, inducing $(0\,a)$ of degree
$(q - 2)^3$ over a finite field of cardinality $q > 2$ when $a \neq 0$. -/
noncomputable def carlitzPoly {K : Type*} [Field K] (q : ℕ) (a : K) : K[X] :=
  -C (a ^ 2) * (((X - C a) ^ (q - 2) + C a⁻¹) ^ (q - 2) - C a) ^ (q - 2)

/-- Definitional unfolding of `carlitzPoly`. -/
theorem carlitzPoly_def {K : Type*} [Field K] (q : ℕ) (a : K) :
    carlitzPoly q a =
      -C (a ^ 2) * (((X - C a) ^ (q - 2) + C a⁻¹) ^ (q - 2) - C a) ^ (q - 2) :=
  rfl

/-- Evaluation formula for `carlitzPoly`. -/
theorem eval_carlitzPoly {K : Type*} [Field K] (q : ℕ) (a x : K) :
    (carlitzPoly q a).eval x =
      -(a ^ 2) * (((x - a) ^ (q - 2) + a⁻¹) ^ (q - 2) - a) ^ (q - 2) := by
  simp [carlitzPoly]

/-- Over a finite field $K$ with $|K| > 2$ and $a \neq 0$, `carlitzPoly |K| a` evaluates to the
transposition `Equiv.swap 0 a` everywhere on $K$. -/
theorem eval_carlitzPoly_eq_swap {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 2 < Fintype.card K) {a : K} (ha : a ≠ 0) :
    ∀ x : K, (carlitzPoly (Fintype.card K) a).eval x = Equiv.swap (0 : K) a x := by
  intro x
  rw [eval_carlitzPoly, pow_card_sub_two_eq_inv hq, pow_card_sub_two_eq_inv hq,
    pow_card_sub_two_eq_inv hq]
  by_cases hx0 : x = 0
  · subst hx0
    simp [inv_neg, neg_add_cancel, zero_sub, mul_inv_cancel_right₀ ha, sq]
  · by_cases hxa : x = a
    · subst hxa
      simp [sub_self, inv_inv, mul_zero]
    · have hxma : x - a ≠ 0 := sub_ne_zero.mpr hxa
      rw [Equiv.swap_apply_of_ne_of_ne hx0 hxa]
      have h1 : (x - a)⁻¹ + a⁻¹ = x / ((x - a) * a) := by
        field_simp [hxma, ha]
        ring
      have h2 : (x / ((x - a) * a))⁻¹ - a = -(a ^ 2 / x) := by
        field_simp [hx0, hxma, ha]
        ring
      rw [h1, h2, inv_neg, inv_div, neg_mul_neg, mul_div_cancel₀ _ (pow_ne_zero 2 ha)]

/-- Over a finite field $K$ with $|K| > 2$ and $a \neq 0$, `carlitzPoly |K| a` is a permutation
polynomial. -/
theorem isPermutation_carlitzPoly {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) {a : K} (ha : a ≠ 0) :
    (carlitzPoly (Fintype.card K) a).IsPermutation := by
  classical
  exact isPermutation_of_eval_eq_equiv (Equiv.swap 0 a) (eval_carlitzPoly_eq_swap hq ha)

/-- The permutation induced by `carlitzPoly |K| a` is `Equiv.swap 0 a`. -/
theorem toEquiv_carlitzPoly {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 2 < Fintype.card K) {a : K} (ha : a ≠ 0) :
    (isPermutation_carlitzPoly hq ha).toEquiv = Equiv.swap 0 a :=
  toEquiv_eq_of_eval_eq (isPermutation_carlitzPoly hq ha) (Equiv.swap 0 a)
    (eval_carlitzPoly_eq_swap hq ha)

/-- Natural degree `(q - 2) ^ 3` of `carlitzPoly q a` over any field $K$ for `3 ≤ q` and
`a ≠ 0`. -/
theorem natDegree_carlitzPoly_of_three_le {K : Type*} [Field K] {q : ℕ} (hq : 3 ≤ q)
    {a : K} (ha : a ≠ 0) :
    (carlitzPoly q a).natDegree = (q - 2) ^ 3 := by
  have hm : 0 < q - 2 := by omega
  let p₁ : K[X] := X - C a
  have hp₁m : p₁.Monic := monic_X_sub_C a
  have hp₁d : p₁.natDegree = 1 := natDegree_X_sub_C a
  let p₂ : K[X] := p₁ ^ (q - 2) + C a⁻¹
  have hp₂d : p₂.natDegree = q - 2 := by
    rw [natDegree_add_C, hp₁m.natDegree_pow, hp₁d, mul_one]
  have hp₂m : p₂.Monic := by
    refine (hp₁m.pow (q - 2)).add_of_left ?_
    rw [degree_eq_natDegree (hp₁m.pow (q - 2)).ne_zero, hp₁m.natDegree_pow, hp₁d, mul_one]
    exact degree_C_le.trans_lt (Nat.cast_lt.mpr hm)
  let p₃ : K[X] := p₂ ^ (q - 2) - C a
  have hp₃d : p₃.natDegree = (q - 2) * (q - 2) := by
    rw [natDegree_sub_C, hp₂m.natDegree_pow, hp₂d]
  have hp₃m : p₃.Monic := by
    refine (hp₂m.pow (q - 2)).sub_of_left ?_
    rw [degree_eq_natDegree (hp₂m.pow (q - 2)).ne_zero, hp₂m.natDegree_pow, hp₂d]
    have hmul : 0 < (q - 2) * (q - 2) := Nat.mul_pos hm hm
    exact degree_C_le.trans_lt (Nat.cast_lt.mpr hmul)
  let p₄ : K[X] := p₃ ^ (q - 2)
  have hp₄d : p₄.natDegree = (q - 2) ^ 3 := by
    rw [hp₃m.natDegree_pow, hp₃d]
    ring
  have hca : -(a ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ha)
  rw [carlitzPoly_def, ← C_neg, natDegree_C_mul hca]
  exact hp₄d

/-- Nonvanishing of `carlitzPoly |K| a` over a finite field $K$ with $|K| > 2$ and $a \neq 0$. -/
theorem carlitzPoly_ne_zero {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) {a : K} (ha : a ≠ 0) :
    carlitzPoly (Fintype.card K) a ≠ 0 := by
  have hdeg : 0 < (carlitzPoly (Fintype.card K) a).natDegree := by
    rw [natDegree_carlitzPoly_of_three_le hq ha]
    exact pow_pos (by omega) 3
  exact ne_zero_of_natDegree_gt hdeg

/-- Exact natural degree `(Fintype.card K - 2) ^ 3` of `carlitzPoly |K| a` when $|K| > 2$ and
$a \neq 0$. -/
theorem natDegree_carlitzPoly {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) {a : K} (ha : a ≠ 0) :
    (carlitzPoly (Fintype.card K) a).natDegree = (Fintype.card K - 2) ^ 3 :=
  natDegree_carlitzPoly_of_three_le hq ha

/-- Exact degree `((Fintype.card K - 2) ^ 3 : ℕ)` of `carlitzPoly |K| a` when $|K| > 2$ and
$a \neq 0$. -/
theorem degree_carlitzPoly {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) {a : K} (ha : a ≠ 0) :
    (carlitzPoly (Fintype.card K) a).degree = ((Fintype.card K - 2) ^ 3 : ℕ) := by
  rw [degree_eq_natDegree (carlitzPoly_ne_zero hq ha), natDegree_carlitzPoly hq ha]

/-- Zieve's base polynomial $r(x) = 1 - x^{q-2} \in K[X]$. -/
noncomputable def zieveBasePoly {K : Type*} [CommRing K] (q : ℕ) : K[X] :=
  1 - X ^ (q - 2)

/-- Definitional unfolding of `zieveBasePoly`. -/
theorem zieveBasePoly_def {K : Type*} [CommRing K] (q : ℕ) :
    (zieveBasePoly q : K[X]) = 1 - X ^ (q - 2) :=
  rfl

/-- Evaluation formula for `zieveBasePoly`. -/
theorem eval_zieveBasePoly {K : Type*} [CommRing K] (q : ℕ) (x : K) :
    (zieveBasePoly q).eval x = 1 - x ^ (q - 2) := by
  simp [zieveBasePoly]

/-- Zieve's transposition polynomial $r(r(r(x))) \in K[X]$ of degree $(q - 2)^3$, inducing
$(0\,1)$ over a finite field of cardinality $q > 2$. -/
noncomputable def zievePoly {K : Type*} [CommRing K] (q : ℕ) : K[X] :=
  (zieveBasePoly q).comp ((zieveBasePoly q).comp (zieveBasePoly q))

/-- Definitional unfolding of `zievePoly`. -/
theorem zievePoly_def {K : Type*} [CommRing K] (q : ℕ) :
    (zievePoly q : K[X]) =
      (zieveBasePoly q).comp ((zieveBasePoly q).comp (zieveBasePoly q)) :=
  rfl

/-- Evaluation formula for `zievePoly`. -/
theorem eval_zievePoly {K : Type*} [CommRing K] (q : ℕ) (x : K) :
    (zievePoly q).eval x =
      (zieveBasePoly q).eval ((zieveBasePoly q).eval ((zieveBasePoly q).eval x)) := by
  simp [zievePoly, eval_comp]

/-- Over a finite field $K$ with $|K| > 2$, `zievePoly |K|` evaluates to `Equiv.swap 0 1`
everywhere on $K$. -/
theorem eval_zievePoly_eq_swap {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 2 < Fintype.card K) :
    ∀ x : K, (zievePoly (Fintype.card K)).eval x = Equiv.swap (0 : K) 1 x := by
  intro x
  have hbase (y : K) : (zieveBasePoly (Fintype.card K)).eval y = 1 - y⁻¹ := by
    rw [eval_zieveBasePoly, pow_card_sub_two_eq_inv hq]
  rw [eval_zievePoly, hbase, hbase, hbase]
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · by_cases hx1 : x = 1
    · subst hx1
      simp
    · have h1 : 1 - x⁻¹ = (x - 1) / x := by
        field_simp [hx0]
      have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
      have h2 : 1 - ((x - 1) / x)⁻¹ = -(x - 1)⁻¹ := by
        field_simp [hx0, hx1']
        ring
      rw [h1, h2, inv_neg, inv_inv, sub_neg_eq_add, add_sub_cancel,
        Equiv.swap_apply_of_ne_of_ne hx0 hx1]

/-- Over a finite field $K$ with $|K| > 2$, `zievePoly |K|` is a permutation polynomial of $K$. -/
theorem isPermutation_zievePoly {K : Type*} [Field K] [Fintype K]
    (hq : 2 < Fintype.card K) :
    (zievePoly (K := K) (Fintype.card K)).IsPermutation := by
  classical
  exact isPermutation_of_eval_eq_equiv (Equiv.swap (0 : K) 1) (eval_zievePoly_eq_swap hq)

/-- Natural degree of `zieveBasePoly q` over a nontrivial commutative ring $K$. -/
theorem natDegree_zieveBasePoly {K : Type*} [CommRing K] [Nontrivial K] (q : ℕ) :
    (zieveBasePoly (K := K) q).natDegree = q - 2 := by
  have hrew : (zieveBasePoly (K := K) q) = -(X ^ (q - 2) - C 1) := by
    simp [zieveBasePoly]
  rw [hrew, natDegree_neg, natDegree_sub_C, natDegree_X_pow]

/-- Leading coefficient `-1` of `zieveBasePoly q` over a nontrivial commutative ring $K$ for
`3 ≤ q`. -/
theorem leadingCoeff_zieveBasePoly {K : Type*} [CommRing K] [Nontrivial K] {q : ℕ}
    (hq : 3 ≤ q) :
    (zieveBasePoly (K := K) q).leadingCoeff = -1 := by
  rw [Polynomial.leadingCoeff, natDegree_zieveBasePoly q, zieveBasePoly_def, coeff_sub,
    coeff_one, ite_eq_right (by omega), coeff_X_pow_self, zero_sub]

/-- Natural degree `(q - 2) ^ 3` of `zievePoly q` over any nontrivial commutative ring $K$ for
`3 ≤ q`. -/
theorem natDegree_zievePoly_of_three_le {K : Type*} [CommRing K] [Nontrivial K] {q : ℕ}
    (hq : 3 ≤ q) :
    (zievePoly (K := K) q).natDegree = (q - 2) ^ 3 := by
  let r : K[X] := zieveBasePoly q
  have hrd : r.natDegree = q - 2 := natDegree_zieveBasePoly q
  have hrlc : r.leadingCoeff = -1 := leadingCoeff_zieveBasePoly hq
  have hrpos : r.natDegree ≠ 0 := by rw [hrd]; omega
  have hmul1 : IsUnit (r.leadingCoeff * r.leadingCoeff ^ r.natDegree) := by
    rw [hrlc]
    exact isUnit_neg_one.mul (isUnit_neg_one.pow _)
  have hrr_deg : (r.comp r).natDegree = (q - 2) * (q - 2) := by
    rw [natDegree_comp_eq_of_mul_ne_zero hmul1.ne_zero, hrd]
  have hrr_lc : IsUnit (r.comp r).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hrr_deg, ← hrd, coeff_comp_degree_mul_degree hrpos]
    exact hmul1
  have hmul2 : IsUnit (r.leadingCoeff * (r.comp r).leadingCoeff ^ r.natDegree) := by
    rw [hrlc]
    exact isUnit_neg_one.mul (hrr_lc.pow _)
  rw [zievePoly_def]
  change (r.comp (r.comp r)).natDegree = (q - 2) ^ 3
  rw [natDegree_comp_eq_of_mul_ne_zero hmul2.ne_zero, hrd, hrr_deg]
  ring

/-- Nonvanishing of `zievePoly q` over a nontrivial commutative ring $K$ for `3 ≤ q`. -/
theorem zievePoly_ne_zero_of_three_le {K : Type*} [CommRing K] [Nontrivial K] {q : ℕ}
    (hq : 3 ≤ q) : (zievePoly (K := K) q) ≠ 0 := by
  have hdeg : 0 < (zievePoly (K := K) q).natDegree := by
    rw [natDegree_zievePoly_of_three_le hq]
    exact pow_pos (by omega) 3
  exact ne_zero_of_natDegree_gt hdeg

/-- Nonvanishing of `zievePoly |K|` over a finite field $K$ with $|K| > 2$. -/
theorem zievePoly_ne_zero {K : Type*} [Field K] [Fintype K] (hq : 2 < Fintype.card K) :
    (zievePoly (K := K) (Fintype.card K)) ≠ 0 :=
  zievePoly_ne_zero_of_three_le hq

/-- Exact natural degree `(Fintype.card K - 2) ^ 3` of `zievePoly |K|` over a finite field $K$
with $|K| > 2$. -/
theorem natDegree_zievePoly {K : Type*} [Field K] [Fintype K] (hq : 2 < Fintype.card K) :
    (zievePoly (K := K) (Fintype.card K)).natDegree = (Fintype.card K - 2) ^ 3 :=
  natDegree_zievePoly_of_three_le hq

/-- Exact degree `((Fintype.card K - 2) ^ 3 : ℕ)` of `zievePoly |K|` over a finite field $K$ with
$|K| > 2$. -/
theorem degree_zievePoly {K : Type*} [Field K] [Fintype K] (hq : 2 < Fintype.card K) :
    (zievePoly (K := K) (Fintype.card K)).degree = ((Fintype.card K - 2) ^ 3 : ℕ) := by
  rw [degree_eq_natDegree (zievePoly_ne_zero hq), natDegree_zievePoly hq]

/-- The permutation induced by `zievePoly |K|` is `Equiv.swap 0 1`. -/
theorem toEquiv_zievePoly {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 2 < Fintype.card K) :
    (isPermutation_zievePoly hq).toEquiv = Equiv.swap (0 : K) 1 :=
  toEquiv_eq_of_eval_eq (isPermutation_zievePoly hq) (Equiv.swap (0 : K) 1)
    (eval_zievePoly_eq_swap hq)

/-- Martin's $(0\,1)$-transposition polynomial over $\mathbb{F}_p = \mathrm{ZMod}\ p$. -/
noncomputable def martinZeroOnePoly (p : ℕ) : (ZMod p)[X] :=
  transpositionZeroOnePoly (ZMod p) p

/-- Definitional unfolding of `martinZeroOnePoly`. -/
theorem martinZeroOnePoly_def (p : ℕ) :
    martinZeroOnePoly p = transpositionZeroOnePoly (ZMod p) p :=
  rfl

/-- Martin's $(a\,b)$-transposition polynomial over $\mathbb{F}_p = \mathrm{ZMod}\ p$. -/
noncomputable def martinPoly (p : ℕ) [Fact p.Prime] (a b : ZMod p) : (ZMod p)[X] :=
  fieldTranspositionPoly p a b

/-- Definitional unfolding of `martinPoly`. -/
theorem martinPoly_def (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    martinPoly p a b = fieldTranspositionPoly p a b :=
  rfl

/-- For an odd prime $p$, Martin's polynomial `martinZeroOnePoly p` evaluates to `Equiv.swap 0 1`
over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem eval_martinZeroOnePoly_eq_swap (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∀ x : ZMod p, (martinZeroOnePoly p).eval x = Equiv.swap (0 : ZMod p) 1 x := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  simpa [martinZeroOnePoly_def, hcard] using
    eval_transpositionZeroOnePoly_eq_swap (K := ZMod p) (by simpa [hcard] using hp)

/-- For an odd prime $p$, `martinZeroOnePoly p` is a permutation polynomial of
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem isPermutation_martinZeroOnePoly (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (martinZeroOnePoly p).IsPermutation :=
  isPermutation_of_eval_eq_equiv (Equiv.swap (0 : ZMod p) 1)
    (eval_martinZeroOnePoly_eq_swap p hp)

/-- The permutation induced by `martinZeroOnePoly p` is `Equiv.swap 0 1`. -/
theorem toEquiv_martinZeroOnePoly (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (isPermutation_martinZeroOnePoly p hp).toEquiv = Equiv.swap (0 : ZMod p) 1 :=
  toEquiv_eq_of_eval_eq (isPermutation_martinZeroOnePoly p hp) (Equiv.swap (0 : ZMod p) 1)
    (eval_martinZeroOnePoly_eq_swap p hp)

/-- For an odd prime $p$ and distinct elements $a \neq b \in \mathbb{Z}/p\mathbb{Z}$, Martin's
polynomial `martinPoly p a b` evaluates to `Equiv.swap a b` everywhere on $\mathbb{Z}/p\mathbb{Z}$.
-/
theorem eval_martinPoly_eq_swap (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {a b : ZMod p} (hab : a ≠ b) :
    ∀ c : ZMod p, (martinPoly p a b).eval c = Equiv.swap a b c := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  simpa [martinPoly_def, hcard] using
    eval_fieldTranspositionPoly_eq_swap (K := ZMod p) (by simpa [hcard] using hp) hab

/-- For an odd prime $p$ and $a \neq b \in \mathbb{Z}/p\mathbb{Z}$, `martinPoly p a b` is a
permutation polynomial of $\mathbb{Z}/p\mathbb{Z}$. -/
theorem isPermutation_martinPoly (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {a b : ZMod p} (hab : a ≠ b) :
    (martinPoly p a b).IsPermutation :=
  isPermutation_of_eval_eq_equiv (Equiv.swap a b) (eval_martinPoly_eq_swap p hp hab)

/-- The permutation induced by `martinPoly p a b` is `Equiv.swap a b`. -/
theorem toEquiv_martinPoly (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {a b : ZMod p} (hab : a ≠ b) :
    (isPermutation_martinPoly p hp hab).toEquiv = Equiv.swap a b :=
  toEquiv_eq_of_eval_eq (isPermutation_martinPoly p hp hab) (Equiv.swap a b)
    (eval_martinPoly_eq_swap p hp hab)

/-- For an odd prime $p$ and $a \neq b \in \mathbb{Z}/p\mathbb{Z}$, `martinPoly p a b` has
natural degree $p - 2$. -/
theorem natDegree_martinPoly (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {a b : ZMod p} (hab : a ≠ b) :
    (martinPoly p a b).natDegree = p - 2 := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  simpa [martinPoly_def, hcard] using
    natDegree_fieldTranspositionPoly (K := ZMod p) (by simpa [hcard] using hp) hab

/-- For an odd prime $p$ and $a \neq b \in \mathbb{Z}/p\mathbb{Z}$, `martinPoly p a b` has
degree `(p - 2 : ℕ)`. -/
theorem degree_martinPoly (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {a b : ZMod p} (hab : a ≠ b) :
    (martinPoly p a b).degree = (p - 2 : ℕ) := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  simpa [martinPoly_def, hcard] using
    degree_fieldTranspositionPoly (K := ZMod p) (by simpa [hcard] using hp) hab

end HistoricalPolynomials

end Papers.arxiv_2312_08921
