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

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination

/-!
# Cubic Characteristic-$2$ Permutations over $\mathbb{F}_{2^{3m}}$

This module formalizes the characteristic-$2$ cubic-extension permutation polynomial family over
$\mathbb{F}_{2^{3m}}$ from Section 2 (Lemma 2.5) and Section 3 (Theorem 3.7, together with
Example 3.8 over $\mathbb{F}_{2^9}$) of Kirpa Garg, Sartaj Ul Hasan,
and Pantelimon Stănică, *The differential properties of certain permutation polynomials over
finite fields* (`arXiv:2310.20205`), verified under standard Lean axioms:

1. **Polynomial definition and relative-norm reduction**:
   - `Papers.arxiv_2310_20205.permPolyT5`: the polynomial
     $F(X) = (X^{2^m} + X + \delta)^{2^{2m+1} + 2^m} +
       (X^{2^m} + X + \delta)^{2^{2m} + 2^{m+1}} + X$.
   - `Papers.arxiv_2310_20205.eval_permPolyT5_eq_norm_add`: when
     $\mathrm{Tr}_m^{3m}(\delta) = 0$, setting $y = x^{2^m} + x + \delta$ yields
     $y + y^{2^m} + y^{2^{2m}} = 0$, so $F(x) = y y^{2^m} y^{2^{2m}} + x$ where
     $y y^{2^m} y^{2^{2m}} \in \mathbb{F}_{2^m}$.
2. **Subfield P$c$N theorem and permutation property**:
   - `Papers.arxiv_2310_20205.isPcN_permPolyT5` (**Theorem 3.7**): whenever
     $\mathrm{Tr}_m^{3m}(\delta) = 0$ ($m \ge 1$), $F$ is P$c$N for every
     $c \in \mathbb{F}_{2^m} \setminus \{1\}$.
   - `Papers.arxiv_2310_20205.isPermutation_permPolyT5` (**Lemma 2.5**): whenever
     $\mathrm{Tr}_m^{3m}(\delta) = 0$ ($m \ge 1$), $F$ permutes $\mathbb{F}_{2^{3m}}$.
3. **Example 3.8 over $\mathbb{F}_{2^9}$ (`GaloisField 2 9`)**:
   - `Papers.arxiv_2310_20205.irred_conway_charTwo_nine`: irreducibility of the Conway
     polynomial $X^9 + X^4 + 1 \in \mathbb{F}_2[X]$, verified via bitwise XOR-polynomial
     division over `Fin 32`.
   - `Papers.arxiv_2310_20205.example_3_8_galoisField_two_nine`: constructs a primitive element
     $g \in \mathrm{GaloisField}\,2\,9$ (root of $X^9 + X^4 + 1$) of multiplicative order $511$,
     verifies $\mathrm{Tr}_3^9(g^{33}) = 0$, and proves that
     $(X^8 + X + g^{33})^{136} + (X^8 + X + g^{33})^{80} + X$ permutes $\mathbb{F}_{2^9}$, is
     P$c$N for all $c \in \{0, g^{73}, g^{146}, g^{219}, g^{292}, g^{365}, g^{438}\}$, and fails
     P$c$N at $c = g^{511} = 1$.

## Main declarations

* `Papers.arxiv_2310_20205.permPolyT5`, `Papers.arxiv_2310_20205.permPolyT5_def`,
  `Papers.arxiv_2310_20205.eval_permPolyT5`,
  `Papers.arxiv_2310_20205.eval_permPolyT5_eq_norm_add`
* `Papers.arxiv_2310_20205.isPcN_permPolyT5`,
  `Papers.arxiv_2310_20205.isPermutation_permPolyT5`
* `Papers.arxiv_2310_20205.irred_conway_charTwo_nine`,
  `Papers.arxiv_2310_20205.example_3_8_galoisField_two_nine`

## Source correspondence

* Lemma 2.5 (`\label{L03}`, `main.tex`, lines 195–202):
  `Papers.arxiv_2310_20205.isPermutation_permPolyT5`.
* Theorem 3.7 (`\label{T5}`, `main.tex`, lines 766–881):
  `Papers.arxiv_2310_20205.isPcN_permPolyT5`.
* Example 3.8 (`main.tex`, lines 884–886):
  `Papers.arxiv_2310_20205.example_3_8_galoisField_two_nine`.

## Formalization notes

Example 3.8 (`main.tex`, lines 884–886) states that $F(X)$ is
P$c$N for all $c \in \{0, g^{73}, g^{146}, g^{219}, g^{292}, g^{365}, g^{438}, g^{511}\}$, where
$g$ is a primitive element of $\mathbb{F}_{2^9}$. However, $|\mathbb{F}_{2^9}^\times| = 511$
implies $g^{511} = 1$, and by `FiniteField.not_isPcN_one_charTwo`, no function over a nontrivial
finite ring of characteristic $2$ is P$1$N; thus P$c$N holds for the $7$ multipliers
$c \in \{0, g^{73}, g^{146}, g^{219}, g^{292}, g^{365}, g^{438}\} = \mathbb{F}_8 \setminus \{1\}$
and fails at $c = g^{511} = 1$.
-/

public section

namespace Papers.arxiv_2310_20205

open Finset Polynomial FiniteField

section CubicCharTwo

/-- The polynomial
$F(X) = (X^{2^m} + X + \delta)^{2^{2m+1} + 2^m} + (X^{2^m} + X + \delta)^{2^{2m} + 2^{m+1}} + X$
over a commutative semiring $K$ from Lemma 2.5 and Theorem 3.7. -/
noncomputable def permPolyT5 {K : Type*} [CommSemiring K] (m : ℕ) (δ : K) : K[X] :=
  (X ^ (2 ^ m) + X + C δ) ^ (2 ^ (2 * m + 1) + 2 ^ m) +
    (X ^ (2 ^ m) + X + C δ) ^ (2 ^ (2 * m) + 2 ^ (m + 1)) + X

/-- Definitional equation for `permPolyT5`. -/
theorem permPolyT5_def {K : Type*} [CommSemiring K] (m : ℕ) (δ : K) :
    permPolyT5 m δ =
      (X ^ (2 ^ m) + X + C δ) ^ (2 ^ (2 * m + 1) + 2 ^ m) +
        (X ^ (2 ^ m) + X + C δ) ^ (2 ^ (2 * m) + 2 ^ (m + 1)) + X := by
  rfl

/-- Evaluation formula for `permPolyT5`. -/
@[simp, grind =]
theorem eval_permPolyT5 {K : Type*} [CommSemiring K] (m : ℕ) (δ x : K) :
    (permPolyT5 m δ).eval x =
      (x ^ (2 ^ m) + x + δ) ^ (2 ^ (2 * m + 1) + 2 ^ m) +
        (x ^ (2 ^ m) + x + δ) ^ (2 ^ (2 * m) + 2 ^ (m + 1)) + x := by
  simp only [permPolyT5, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]

/-- Key algebraic simplification for `permPolyT5` over a field $K$ of characteristic $2$ and
cardinality $2^{3m}$: whenever $\mathrm{Tr}_m^{3m}(\delta) = 0$, setting
$y = x^{2^m} + x + \delta$ gives $y + y^{2^m} + y^{2^{2m}} = 0$, so
`(permPolyT5 m δ).eval x = y * y ^ (2 ^ m) * y ^ (2 ^ (2 * m)) + x`, and the relative-norm term
`y * y ^ (2 ^ m) * y ^ (2 ^ (2 * m))` is fixed by $z \mapsto z^{2^m}$. -/
theorem eval_permPolyT5_eq_norm_add {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 2 ^ (3 * m)) {δ : K}
    (hδ : relTrace 2 m (3 * m) δ = 0) (x : K) :
    let y := x ^ (2 ^ m) + x + δ
    (permPolyT5 m δ).eval x = y * y ^ (2 ^ m) * y ^ (2 ^ (2 * m)) + x ∧
      (y * y ^ (2 ^ m) * y ^ (2 ^ (2 * m))) ^ (2 ^ m) =
        y * y ^ (2 ^ m) * y ^ (2 ^ (2 * m)) := by
  let _ := Fintype.ofFinite K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  dsimp only
  set y := x ^ (2 ^ m) + x + δ
  have hx_card : x ^ (2 ^ (3 * m)) = x := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have hy_card : y ^ (2 ^ (3 * m)) = y := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card y
  have hy_pow1 : y ^ (2 ^ m) = x ^ (2 ^ (2 * m)) + x ^ (2 ^ m) + δ ^ (2 ^ m) := by
    simp only [y, add_pow_expChar_pow]
    rw [← pow_mul, ← pow_add, two_mul]
  have hy_pow2 : y ^ (2 ^ (2 * m)) = x + x ^ (2 ^ (2 * m)) + δ ^ (2 ^ (2 * m)) := by
    have hpow : (x ^ (2 ^ m)) ^ (2 ^ (2 * m)) = x := by
      have hexp : m + 2 * m = 3 * m := by omega
      rw [← pow_mul, ← pow_add, hexp, hx_card]
    simp only [y, add_pow_expChar_pow, hpow]
  have htr_δ : δ + δ ^ (2 ^ m) + δ ^ (2 ^ (2 * m)) = 0 := by
    rwa [relTrace_three_mul 2 hm] at hδ
  have hy_sum : y + y ^ (2 ^ m) + y ^ (2 ^ (2 * m)) = 0 := by
    rw [hy_pow1, hy_pow2]
    calc
      (x ^ 2 ^ m + x + δ) + (x ^ 2 ^ (2 * m) + x ^ 2 ^ m + δ ^ 2 ^ m) +
          (x + x ^ 2 ^ (2 * m) + δ ^ 2 ^ (2 * m))
        = 2 * (x + x ^ 2 ^ m + x ^ 2 ^ (2 * m)) +
            (δ + δ ^ 2 ^ m + δ ^ 2 ^ (2 * m)) := by ring
      _ = 0 := by rw [CharTwo.two_eq_zero, zero_mul, zero_add, htr_δ]
  have hy_sum2 : y ^ (2 ^ (2 * m)) + y ^ (2 ^ m) = y := by
    have hsum' : y + (y ^ (2 ^ (2 * m)) + y ^ (2 ^ m)) = 0 := by
      rw [add_comm (y ^ (2 ^ (2 * m))), ← add_assoc, hy_sum]
    exact (CharTwo.add_eq_zero.mp hsum').symm
  have hexp1 :
      y ^ (2 ^ (2 * m + 1) + 2 ^ m) = (y ^ (2 ^ (2 * m))) ^ 2 * y ^ (2 ^ m) := by
    have h1 : 2 ^ (2 * m + 1) = 2 ^ (2 * m) * 2 := pow_succ 2 (2 * m)
    rw [pow_add, h1, pow_mul y (2 ^ (2 * m)) 2]
  have hexp2 :
      y ^ (2 ^ (2 * m) + 2 ^ (m + 1)) = y ^ (2 ^ (2 * m)) * (y ^ (2 ^ m)) ^ 2 := by
    have h1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    rw [pow_add, h1, pow_mul y (2 ^ m) 2]
  refine ⟨?_, ?_⟩
  · rw [eval_permPolyT5, hexp1, hexp2]
    calc
      (y ^ 2 ^ (2 * m)) ^ 2 * y ^ 2 ^ m + y ^ 2 ^ (2 * m) * (y ^ 2 ^ m) ^ 2 + x
        = (y ^ 2 ^ (2 * m) + y ^ 2 ^ m) * y ^ 2 ^ m * y ^ 2 ^ (2 * m) + x := by ring
      _ = y * y ^ 2 ^ m * y ^ 2 ^ (2 * m) + x := by rw [hy_sum2]
  · have hm1 : (y ^ (2 ^ m)) ^ (2 ^ m) = y ^ (2 ^ (2 * m)) := by
      rw [← pow_mul, ← pow_add, ← two_mul]
    have hm2 : (y ^ (2 ^ (2 * m))) ^ (2 ^ m) = y := by
      have hexp : 2 * m + m = 3 * m := by omega
      rw [← pow_mul, ← pow_add, hexp, hy_card]
    rw [mul_pow, mul_pow, hm1, hm2]
    ring

/-- **Theorem 3.7**: over a finite field $K$ of characteristic $2$ and cardinality
$2^{3m}$ ($m \ge 1$), if $\delta \in K$ satisfies $\mathrm{Tr}_m^{3m}(\delta) = 0$, then
$F(X) = (X^{2^m} + X + \delta)^{2^{2m+1} + 2^m} + (X^{2^m} + X + \delta)^{2^{2m} + 2^{m+1}} + X$
is P$c$N for every $c \in \mathbb{F}_{2^m} \setminus \{1\}$. -/
theorem isPcN_permPolyT5 {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 2 ^ (3 * m))
    {δ c : K} (hδ : relTrace 2 m (3 * m) δ = 0)
    (hc_mem : c ∈ IntermediateField.frobeniusPow (ZMod 2) K m) (hc_ne : c ≠ 1) :
    IsPcN (fun x : K ↦ (permPolyT5 m δ).eval x) c := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rw [mem_frobeniusPow_zmod_iff] at hc_mem
  have h1c_ne : 1 + c ≠ 0 := by
    intro h0
    apply hc_ne
    have h1 : (1 : K) + (1 + c) = c := by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [← h1, h0, add_zero]
  rw [isPcN_iff_injective_cDerivative]
  intro a _ x₁ x₂ hEq
  rw [cDerivative_charTwo, cDerivative_charTwo] at hEq
  have hstep : ∀ x : K,
      ((permPolyT5 m δ).eval (x + a) + c * (permPolyT5 m δ).eval x) ^ (2 ^ m) +
        ((permPolyT5 m δ).eval (x + a) + c * (permPolyT5 m δ).eval x) =
      (1 + c) * (x ^ (2 ^ m) + x) + (a ^ (2 ^ m) + a) := by
    intro x
    obtain ⟨hevx, hNx⟩ := eval_permPolyT5_eq_norm_add hm hcard hδ x
    obtain ⟨hevxa, hNxa⟩ := eval_permPolyT5_eq_norm_add hm hcard hδ (x + a)
    rw [hevx, hevxa]
    set nx := (x ^ (2 ^ m) + x + δ) * (x ^ (2 ^ m) + x + δ) ^ (2 ^ m) *
      (x ^ (2 ^ m) + x + δ) ^ (2 ^ (2 * m))
    set nxa := ((x + a) ^ (2 ^ m) + (x + a) + δ) *
      ((x + a) ^ (2 ^ m) + (x + a) + δ) ^ (2 ^ m) *
      ((x + a) ^ (2 ^ m) + (x + a) + δ) ^ (2 ^ (2 * m))
    have hpow : (nxa + (x + a) + c * (nx + x)) ^ (2 ^ m) =
        nxa + (x ^ (2 ^ m) + a ^ (2 ^ m)) + c * (nx + x ^ (2 ^ m)) := by
      simp only [add_pow_expChar_pow, mul_pow, hc_mem]
      rw [hNx, hNxa]
    rw [hpow]
    calc
      (nxa + (x ^ 2 ^ m + a ^ 2 ^ m) + c * (nx + x ^ 2 ^ m)) +
          (nxa + (x + a) + c * (nx + x))
        = 2 * (nxa + c * nx) +
            ((1 + c) * (x ^ 2 ^ m + x) + (a ^ 2 ^ m + a)) := by ring
      _ = (1 + c) * (x ^ 2 ^ m + x) + (a ^ 2 ^ m + a) := by
        rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  have hu_eq_scaled : (1 + c) * (x₁ ^ (2 ^ m) + x₁) + (a ^ (2 ^ m) + a) =
      (1 + c) * (x₂ ^ (2 ^ m) + x₂) + (a ^ (2 ^ m) + a) := by
    rw [← hstep x₁, ← hstep x₂, hEq]
  have hu_eq : x₁ ^ (2 ^ m) + x₁ = x₂ ^ (2 ^ m) + x₂ :=
    mul_left_cancel₀ h1c_ne (add_right_cancel hu_eq_scaled)
  have hu_shift :
      (x₁ + a) ^ (2 ^ m) + (x₁ + a) = (x₂ + a) ^ (2 ^ m) + (x₂ + a) := by
    rw [add_pow_expChar_pow, add_pow_expChar_pow]
    calc
      x₁ ^ 2 ^ m + a ^ 2 ^ m + (x₁ + a) = (x₁ ^ 2 ^ m + x₁) + (a ^ 2 ^ m + a) := by ring
      _ = (x₂ ^ 2 ^ m + x₂) + (a ^ 2 ^ m + a) := by rw [hu_eq]
      _ = x₂ ^ 2 ^ m + a ^ 2 ^ m + (x₂ + a) := by ring
  obtain ⟨hevx₁, -⟩ := eval_permPolyT5_eq_norm_add hm hcard hδ x₁
  obtain ⟨hevx₁a, -⟩ := eval_permPolyT5_eq_norm_add hm hcard hδ (x₁ + a)
  obtain ⟨hevx₂, -⟩ := eval_permPolyT5_eq_norm_add hm hcard hδ x₂
  obtain ⟨hevx₂a, -⟩ := eval_permPolyT5_eq_norm_add hm hcard hδ (x₂ + a)
  rw [hevx₁, hevx₁a, hevx₂, hevx₂a, hu_eq, hu_shift] at hEq
  have hlin : (1 + c) * x₁ = (1 + c) * x₂ := by
    set g₁ := ((x₂ + a) ^ 2 ^ m + (x₂ + a) + δ) *
      ((x₂ + a) ^ 2 ^ m + (x₂ + a) + δ) ^ 2 ^ m *
      ((x₂ + a) ^ 2 ^ m + (x₂ + a) + δ) ^ 2 ^ (2 * m)
    set g₀ := (x₂ ^ 2 ^ m + x₂ + δ) * (x₂ ^ 2 ^ m + x₂ + δ) ^ 2 ^ m *
      (x₂ ^ 2 ^ m + x₂ + δ) ^ 2 ^ (2 * m)
    have hEq' :
        (g₁ + a + c * g₀) + (1 + c) * x₁ = (g₁ + a + c * g₀) + (1 + c) * x₂ := by
      linear_combination hEq
    exact add_left_cancel hEq'
  exact mul_left_cancel₀ h1c_ne hlin

/-- **Lemma 2.5**: over a finite field $K$ of characteristic $2$ and cardinality
$2^{3m}$ ($m \ge 1$), if $\delta \in K$ satisfies $\mathrm{Tr}_m^{3m}(\delta) = 0$, then
$F(X) = (X^{2^m} + X + \delta)^{2^{2m+1} + 2^m} + (X^{2^m} + X + \delta)^{2^{2m} + 2^{m+1}} + X$
is a permutation polynomial of $K$. -/
theorem isPermutation_permPolyT5 {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 2 ^ (3 * m)) {δ : K}
    (hδ : relTrace 2 m (3 * m) δ = 0) :
    (permPolyT5 m δ).IsPermutation := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  rw [isPermutation_iff_isPcN_zero]
  exact isPcN_permPolyT5 hm hcard hδ (zero_mem _) zero_ne_one

end CubicCharTwo

section ExampleThreeEight

private noncomputable def bitsToPoly : ℕ → (ZMod 2)[X]
  | 0 => 0
  | n + 1 => C (((n + 1) % 2 : ℕ) : ZMod 2) + X * bitsToPoly ((n + 1) / 2)
termination_by n => n
decreasing_by omega

private theorem coeff_bitsToPoly (n k : ℕ) :
    (bitsToPoly n).coeff k = if n.testBit k then 1 else 0 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      rw [bitsToPoly, coeff_zero, Nat.zero_testBit]
      rfl
    | succ m =>
      cases k with
      | zero =>
        rw [bitsToPoly, coeff_add, coeff_C_zero, mul_comm X, coeff_mul_X_zero, add_zero,
          Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h <;> simp [h]
      | succ j =>
        rw [bitsToPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, Nat.testBit_succ]
        exact ih ((m + 1) / 2) (by omega) j

private theorem bitsToPoly_inj {a b : ℕ} (h : bitsToPoly a = bitsToPoly b) : a = b := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  have hk := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff k) h
  rw [coeff_bitsToPoly, coeff_bitsToPoly] at hk
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all

private theorem bitsToPoly_ne_zero {n : ℕ} (hn : n ≠ 0) : bitsToPoly n ≠ 0 :=
  fun h0 ↦ hn (bitsToPoly_inj (h0.trans (by rw [bitsToPoly])))

private theorem bitsToPoly_xor (a b : ℕ) :
    bitsToPoly (a ^^^ b) = bitsToPoly a + bitsToPoly b := by
  ext k
  rw [coeff_add, coeff_bitsToPoly, coeff_bitsToPoly, coeff_bitsToPoly, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

private theorem bitsToPoly_shiftLeft (a k : ℕ) :
    bitsToPoly (a <<< k) = bitsToPoly a * X ^ k := by
  ext j
  rw [coeff_bitsToPoly, Nat.testBit_shiftLeft, coeff_mul_X_pow']
  by_cases hk : k ≤ j
  · simp [hk, coeff_bitsToPoly]
  · simp [hk]

private theorem natDegree_bitsToPoly {n : ℕ} (hn : n ≠ 0) :
    (bitsToPoly n).natDegree = n.log2 := by
  have hle : (bitsToPoly n).natDegree ≤ n.log2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    have hk2 : n < 2 ^ k :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hk)
    simp [coeff_bitsToPoly, Nat.testBit_lt_two_pow hk2]
  have hcoeff : (bitsToPoly n).coeff n.log2 = 1 := by
    rw [coeff_bitsToPoly, Nat.testBit_log2 hn]
    rfl
  have hge : n.log2 ≤ (bitsToPoly n).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  exact le_antisymm hle hge

private theorem monic_bitsToPoly {n : ℕ} (hn : n ≠ 0) : (bitsToPoly n).Monic := by
  rw [Monic, leadingCoeff, natDegree_bitsToPoly hn, coeff_bitsToPoly, Nat.testBit_log2 hn]
  rfl

private def polyModStep (a b : ℕ) : ℕ :=
  if a = 0 ∨ a.log2 < b.log2 then a
  else a ^^^ (b <<< (a.log2 - b.log2))

private def polyModBitsLoop : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => polyModBitsLoop k (polyModStep a b) b

private def polyModBits (a b : ℕ) : ℕ :=
  polyModBitsLoop (a.log2 + 1) a b

private theorem polyModStep_mod {a b : ℕ} (hb : 2 ≤ b) :
    bitsToPoly (polyModStep a b) %ₘ bitsToPoly b = bitsToPoly a %ₘ bitsToPoly b := by
  by_cases hdone : a = 0 ∨ a.log2 < b.log2
  · rw [polyModStep, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdone))]
  · rw [polyModStep, ite_eq_right_iff.mpr (fun h ↦ False.elim (hdone h))]
    set s := a.log2 - b.log2
    have hb_monic : (bitsToPoly b).Monic := monic_bitsToPoly (by omega)
    have hdvd : bitsToPoly b ∣ bitsToPoly b * X ^ s := dvd_mul_right _ _
    have ha_eq : a = (a ^^^ (b <<< s)) ^^^ (b <<< s) := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    calc
      bitsToPoly (a ^^^ (b <<< s)) %ₘ bitsToPoly b
        = (bitsToPoly (a ^^^ (b <<< s)) + bitsToPoly b * X ^ s) %ₘ bitsToPoly b := by
          rw [Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_zero_iff_dvd hb_monic).mpr hdvd, add_zero]
      _ = bitsToPoly a %ₘ bitsToPoly b := by
          conv_rhs => rw [ha_eq, bitsToPoly_xor, bitsToPoly_shiftLeft]

private theorem polyModBitsLoop_mod (k a b : ℕ) (hb : 2 ≤ b) :
    bitsToPoly (polyModBitsLoop k a b) %ₘ bitsToPoly b = bitsToPoly a %ₘ bitsToPoly b := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [polyModBitsLoop, ih, polyModStep_mod hb]

private theorem polyModStep_lt {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hle : b.log2 ≤ a.log2) :
    a ^^^ (b <<< (a.log2 - b.log2)) < 2 ^ a.log2 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
  set s := a.log2 - b.log2
  rw [Nat.testBit_xor]
  rcases eq_or_lt_of_le hi with rfl | hgt
  · have hta : a.testBit a.log2 = true := Nat.testBit_log2 ha
    have htb : (b <<< s).testBit a.log2 = true := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
        show a.log2 - s = b.log2 by omega]
      exact Nat.testBit_log2 hb
    rw [hta, htb]
    rfl
  · have ha_i : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) hgt))
    have hb_i : (b <<< s).testBit i = false := by
      rw [Nat.testBit_shiftLeft]
      by_cases hsi : s ≤ i
      · have hb_gt : b < 2 ^ (i - s) :=
          Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
        simp [hsi, Nat.testBit_lt_two_pow hb_gt]
      · simp [hsi]
    rw [ha_i, hb_i]
    rfl

private theorem polyModBitsLoop_bound (k a b : ℕ) (hb : 2 ≤ b)
    (ha : a = 0 ∨ a.log2 < b.log2 ∨ a < 2 ^ k) :
    polyModBitsLoop k a b = 0 ∨ (polyModBitsLoop k a b).log2 < b.log2 := by
  induction k generalizing a with
  | zero =>
    rw [polyModBitsLoop]
    rcases ha with rfl | hlt | hlt1
    · exact Or.inl rfl
    · exact Or.inr hlt
    · rw [pow_zero] at hlt1
      exact Or.inl (by omega)
  | succ k ih =>
    rw [polyModBitsLoop]
    by_cases hdone : a = 0 ∨ a.log2 < b.log2
    · have hstep : polyModStep a b = a := by simp [polyModStep, hdone]
      rw [hstep]
      exact ih a (hdone.imp_right Or.inl)
    · have ha0 : a ≠ 0 := fun h ↦ hdone (Or.inl h)
      have hle : b.log2 ≤ a.log2 := by
        rcases Nat.lt_or_ge a.log2 b.log2 with h | h
        · exact False.elim (hdone (Or.inr h))
        · exact h
      have hlt : a < 2 ^ (k + 1) := by
        rcases ha with h0 | hlog | hlt
        · exact False.elim (ha0 h0)
        · exact False.elim (hdone (Or.inr hlog))
        · exact hlt
      have halog_le : a.log2 ≤ k :=
        Nat.lt_succ_iff.mp ((Nat.log2_lt ha0).mpr hlt)
      have hstep_eq : polyModStep a b = a ^^^ (b <<< (a.log2 - b.log2)) := by
        simp [polyModStep, hdone]
      have hstep_lt : polyModStep a b < 2 ^ k := by
        rw [hstep_eq]
        exact Nat.lt_of_lt_of_le (polyModStep_lt ha0 (by omega) hle)
          (Nat.pow_le_pow_right (by decide) halog_le)
      exact ih (polyModStep a b) (Or.inr (Or.inr hstep_lt))

private theorem bitsToPoly_polyModBits (a b : ℕ) (hb : 2 ≤ b) :
    bitsToPoly (polyModBits a b) = bitsToPoly a %ₘ bitsToPoly b := by
  have hb0 : b ≠ 0 := by omega
  have hb_monic : (bitsToPoly b).Monic := monic_bitsToPoly hb0
  have hmod := polyModBitsLoop_mod (a.log2 + 1) a b hb
  have hbound := polyModBitsLoop_bound (a.log2 + 1) a b hb (Or.inr (Or.inr Nat.lt_log2_self))
  change bitsToPoly (polyModBits a b) %ₘ bitsToPoly b = bitsToPoly a %ₘ bitsToPoly b at hmod
  change polyModBits a b = 0 ∨ (polyModBits a b).log2 < b.log2 at hbound
  rw [← hmod, (Polynomial.modByMonic_eq_self_iff hb_monic).mpr]
  rcases eq_or_ne (polyModBits a b) 0 with hr0 | hr_ne
  · rw [hr0, bitsToPoly, degree_zero, Polynomial.degree_eq_natDegree hb_monic.ne_zero]
    exact WithBot.bot_lt_coe _
  · have hrlog : (polyModBits a b).log2 < b.log2 := hbound.resolve_left hr_ne
    have hr_poly_ne : bitsToPoly (polyModBits a b) ≠ 0 := bitsToPoly_ne_zero hr_ne
    rw [Polynomial.degree_eq_natDegree hr_poly_ne,
      Polynomial.degree_eq_natDegree hb_monic.ne_zero, natDegree_bitsToPoly hr_ne,
      natDegree_bitsToPoly hb0]
    exact Nat.cast_lt.mpr hrlog

private theorem sum_pow_two_lt_and_testBit (c : ℕ → ℕ) (hc : ∀ i, c i < 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, c i * 2 ^ i) < 2 ^ n ∧
      ∀ k, (∑ i ∈ Finset.range n, c i * 2 ^ i).testBit k =
        (decide (k < n) && decide (c k = 1)) := by
  induction n with
  | zero =>
    refine ⟨by simp, fun k ↦ by simp⟩
  | succ n ih =>
    rcases ih with ⟨hlt, htb⟩
    rw [Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range n, c i * 2 ^ i
    have hcn : c n = 0 ∨ c n = 1 := by have := hc n; omega
    rcases hcn with h0 | h1
    · have hsum_lt0 : S + c n * 2 ^ n < 2 ^ (n + 1) := by
        rw [h0, zero_mul, add_zero]
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
      refine ⟨hsum_lt0, fun k ↦ ?_⟩
      rw [h0, zero_mul, add_zero, htb k]
      by_cases hk : k < n
      · simp [hk, Nat.lt_succ_of_lt hk]
      · by_cases hkn : k = n
        · subst hkn; simp [h0]
        · have hk1 : ¬ (k < n + 1) := by omega
          simp [hk, hk1]
    · have hsum_lt : S + c n * 2 ^ n < 2 ^ (n + 1) := by
        rw [h1, one_mul, pow_succ', two_mul]
        omega
      refine ⟨hsum_lt, fun k ↦ ?_⟩
      rw [h1, one_mul, ← Nat.or_two_pow_eq_add_of_lt hlt, Nat.testBit_or, Nat.testBit_two_pow,
        htb k]
      by_cases hkn : k = n
      · subst hkn; simp [h1]
      · have hk1 : k < n + 1 ↔ k < n := by omega
        simp [hk1, Ne.symm hkn]

/-- The Conway polynomial $X^9 + X^4 + 1$ is irreducible over $\mathbb{F}_2$, proved via
bitwise XOR-polynomial division over `Fin 32`. -/
theorem irred_conway_charTwo_nine :
    Irreducible (X ^ 9 + X ^ 4 + 1 : (ZMod 2)[X]) := by
  let f : (ZMod 2)[X] := X ^ 9 + X ^ 4 + 1
  have h529 : bitsToPoly 529 = f := by
    have hbits : (529 : ℕ) = ((1 <<< 9) ^^^ (1 <<< 4)) ^^^ 1 := by decide
    have h1 : bitsToPoly 1 = 1 := by simp [bitsToPoly]
    rw [hbits, bitsToPoly_xor, bitsToPoly_xor, bitsToPoly_shiftLeft, bitsToPoly_shiftLeft, h1,
      one_mul, one_mul]
  have hf_monic : f.Monic := monic_bitsToPoly (by decide : 529 ≠ 0) |> fun h ↦ h529 ▸ h
  have hf_deg : f.natDegree = 9 := by
    rw [← h529, natDegree_bitsToPoly (by decide : 529 ≠ 0)]
    decide
  have hf1 : f ≠ 1 := by
    intro h1
    have hdeg1 := congrArg Polynomial.natDegree h1
    rw [hf_deg, natDegree_one] at hdeg1
    omega
  rw [hf_monic.irreducible_iff_lt_natDegree_lt hf1, hf_deg]
  have hcheck : ∀ d : Fin 32, 2 ≤ d.1 → polyModBits 529 d.1 ≠ 0 := by decide
  intro q hq_monic hq_deg hdvd
  rw [Finset.mem_Ioc] at hq_deg
  have hq_deg_le : q.natDegree ≤ 4 := by omega
  let c : ℕ → ℕ := fun i ↦ (q.coeff i).val
  have hc_lt : ∀ i, c i < 2 := fun i ↦ ZMod.val_lt (q.coeff i)
  let d : ℕ := ∑ i ∈ Finset.range 5, c i * 2 ^ i
  obtain ⟨hd_lt32, hd_test⟩ := sum_pow_two_lt_and_testBit c hc_lt 5
  have hd_lt : d < 32 := by simpa [d] using hd_lt32
  have hd_ge : 2 ≤ d := by
    have hmem : q.natDegree ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
    have hterm : c q.natDegree * 2 ^ q.natDegree ≤ d :=
      Finset.single_le_sum (f := fun i ↦ c i * 2 ^ i) (fun i _ ↦ Nat.zero_le _) hmem
    have hlead : q.coeff q.natDegree = 1 := hq_monic.leadingCoeff
    have hc_lead : c q.natDegree = 1 := by
      dsimp only [c]
      rw [hlead]
      decide
    have h2pow : 2 ≤ 2 ^ q.natDegree :=
      Nat.le_self_pow (by omega : q.natDegree ≠ 0) 2
    rw [hc_lead, one_mul] at hterm
    exact h2pow.trans hterm
  have hd_poly : bitsToPoly d = q := by
    ext k
    rw [coeff_bitsToPoly]
    by_cases hk : k < 5
    · have htest : d.testBit k = decide (c k = 1) := by
        simpa [d, hk] using hd_test k
      rw [htest]
      have hck : c k = 0 ∨ c k = 1 := by have := hc_lt k; omega
      have hqk_cast : ((c k : ℕ) : ZMod 2) = q.coeff k := by simp [c]
      rcases hck with h0 | h1
      · have hq0 : q.coeff k = 0 := by rw [← hqk_cast, h0]; simp
        simp [h0, hq0]
      · have hq1 : q.coeff k = 1 := by rw [← hqk_cast, h1]; simp
        simp [h1, hq1]
    · have hk5 : 5 ≤ k := by omega
      have hdk : d < 2 ^ k :=
        lt_of_lt_of_le (show d < 2 ^ 5 from hd_lt) (Nat.pow_le_pow_right (by decide) hk5)
      rw [Nat.testBit_lt_two_pow hdk]
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k)]
  have hmod0 : f %ₘ q = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hq_monic).mpr hdvd
  rw [← h529, ← hd_poly, ← bitsToPoly_polyModBits 529 d hd_ge] at hmod0
  have hzero : polyModBits 529 d = 0 := bitsToPoly_inj (hmod0.trans (by rw [bitsToPoly]))
  exact hcheck ⟨d, hd_lt⟩ hd_ge hzero

/-- **Example 3.8** (`main.tex`, lines 884–886):
over `GaloisField 2 9` ($\mathbb{F}_{2^9}$), a root $g$ of the Conway polynomial
$X^9 + X^4 + 1$ is a primitive element of multiplicative order $511$ satisfying
$\mathrm{Tr}_3^9(g^{33}) = 0$, so $F(X) = (X^8 + X + g^{33})^{136} + (X^8 + X + g^{33})^{80} + X$
permutes $\mathbb{F}_{2^9}$, is P$c$N for $c \in \{0, g^{73}, g^{146}, g^{219}, g^{292}, g^{365},
g^{438}\}$, and fails P$c$N at $c = g^{511} = 1$. -/
theorem example_3_8_galoisField_two_nine :
    ∃ (g : GaloisField 2 9) (hg : g ≠ 0),
      g ^ 9 + g ^ 4 + 1 = 0 ∧
      orderOf (Units.mk0 g hg) = 511 ∧
      Subgroup.zpowers (Units.mk0 g hg) = ⊤ ∧
      relTrace 2 3 9 (g ^ 33) = 0 ∧
      permPolyT5 3 (g ^ 33) =
        (X ^ 8 + X + C (g ^ 33)) ^ 136 + (X ^ 8 + X + C (g ^ 33)) ^ 80 + X ∧
      (permPolyT5 3 (g ^ 33)).IsPermutation ∧
      (∀ c ∈ ({0, g ^ 73, g ^ 146, g ^ 219, g ^ 292, g ^ 365, g ^ 438} :
          Set (GaloisField 2 9)),
        IsPcN (fun x : GaloisField 2 9 ↦ (permPolyT5 3 (g ^ 33)).eval x) c) ∧
      g ^ 511 = 1 ∧
      ¬ IsPcN (fun x : GaloisField 2 9 ↦ (permPolyT5 3 (g ^ 33)).eval x) (g ^ 511) := by
  let f : (ZMod 2)[X] := X ^ 9 + X ^ 4 + 1
  have hf_irred : Irreducible f := irred_conway_charTwo_nine
  have hf_deg : f.natDegree = 9 := by
    dsimp only [f]
    compute_degree!
  let _ : Fact (Irreducible f) := ⟨hf_irred⟩
  let L := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis hf_irred.ne_zero
  have hfin_L : Module.finrank (ZMod 2) L = 9 := pb.finrank.trans hf_deg
  have hfin_K : Module.finrank (ZMod 2) (GaloisField 2 9) = 9 :=
    GaloisField.finrank 2 (by decide)
  have hdvd_LK :
      Module.finrank (ZMod 2) L ∣ Module.finrank (ZMod 2) (GaloisField 2 9) := by
    rw [hfin_L, hfin_K]
  obtain ⟨ι⟩ :=
    FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := L)
      (L := GaloisField 2 9) hdvd_LK
  let g : GaloisField 2 9 := ι (AdjoinRoot.root f)
  have hg_root : g ^ 9 + g ^ 4 + 1 = 0 := by
    have hr0 := congrArg ι (AdjoinRoot.eval₂_root f)
    simpa [f, g, map_add, map_pow, map_one] using hr0
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0] at hg_root
    norm_num at hg_root
  have h2 : (2 : GaloisField 2 9) = 0 := CharTwo.two_eq_zero
  let _ : ExpChar (GaloisField 2 9) 2 := ExpChar.prime Nat.prime_two
  have hg9 : g ^ 9 = g ^ 4 + 1 := by
    linear_combination hg_root - (g ^ 4 + 1) * h2
  have hg16 : g ^ 16 = g ^ 7 + g ^ 6 + g ^ 2 := by
    linear_combination (g ^ 7 + g ^ 2) * hg9
  have hg32 : g ^ 32 = g ^ 7 + g ^ 5 + g ^ 3 + 1 := by
    rw [show g ^ 32 = (g ^ 16) ^ 2 by ring, hg16]
    simp only [add_pow_expChar]
    linear_combination (g ^ 5 + g ^ 3 + 1) * hg9 + g ^ 4 * h2
  have hg64 : g ^ 64 = g ^ 6 + g ^ 4 + g := by
    rw [show g ^ 64 = (g ^ 32) ^ 2 by ring, hg32]
    simp only [add_pow_expChar]
    linear_combination (g ^ 5 + g + 1) * hg9 + (g ^ 5 + 1) * h2
  have hg73 : g ^ 73 = g ^ 8 + g ^ 6 + g ^ 4 := by
    rw [show g ^ 73 = g ^ 64 * g ^ 9 by ring, hg64, hg9]
    linear_combination g * hg9 + (g ^ 5 + g) * h2
  have hcard : Nat.card (GaloisField 2 9) = 2 ^ (3 * 3) :=
    GaloisField.card 2 9 (by decide)
  have h511 : g ^ 511 = 1 := by
    let _ := Fintype.ofFinite (GaloisField 2 9)
    have h512 : g ^ 512 = g := by
      have hc : Fintype.card (GaloisField 2 9) = 512 := by
        rw [← Nat.card_eq_fintype_card, hcard]
        decide
      rw [← hc]
      exact FiniteField.pow_card g
    exact mul_right_cancel₀ hg_ne (by rw [← pow_succ, h512, one_mul])
  have hne_zero_of_lt_nine :
      ∀ q : (ZMod 2)[X], q ≠ 0 → q.natDegree < 9 → Polynomial.aeval g q ≠ 0 := by
    intro q hq0 hqdeg hq_eval
    have hmk0 : ι (AdjoinRoot.mk f q) = 0 := by
      have hcomm : ι (Polynomial.aeval (AdjoinRoot.root f) q) = Polynomial.aeval g q := by
        simpa [g] using (Polynomial.aeval_algHom_apply ι (AdjoinRoot.root f) q).symm
      rw [AdjoinRoot.aeval_eq] at hcomm
      exact hcomm.trans hq_eval
    have hmk : AdjoinRoot.mk f q = 0 := ι.injective (hmk0.trans (map_zero ι).symm)
    have hdvd : f ∣ q := AdjoinRoot.mk_eq_zero.mp hmk
    have hle := Polynomial.natDegree_le_of_dvd hdvd hq0
    omega
  have hg7_ne : g ^ 7 ≠ 1 := by
    intro h7
    have hq0 : (X ^ 7 - 1 : (ZMod 2)[X]) ≠ 0 := fun h0 ↦ by
      have hev := congrArg (Polynomial.eval 0) h0
      norm_num at hev
    refine hne_zero_of_lt_nine (X ^ 7 - 1) hq0 (by compute_degree!) ?_
    simp [h7]
  have hg73_ne : g ^ 73 ≠ 1 := by
    intro h73
    have hq0 : (X ^ 8 + X ^ 6 + X ^ 4 - 1 : (ZMod 2)[X]) ≠ 0 := fun h0 ↦ by
      have hev := congrArg (Polynomial.eval 0) h0
      norm_num at hev
    refine hne_zero_of_lt_nine (X ^ 8 + X ^ 6 + X ^ 4 - 1) hq0 (by compute_degree!) ?_
    simp only [map_sub, map_add, map_pow, aeval_X, map_one]
    rw [← hg73, h73, sub_self]
  let u : (GaloisField 2 9)ˣ := Units.mk0 g hg_ne
  have hu511 : u ^ 511 = 1 := Units.ext (by simpa [u] using h511)
  have hord_dvd : orderOf u ∣ 7 * 73 := by
    simpa using orderOf_dvd_of_pow_eq_one hu511
  have h7_dvd : 7 ∣ orderOf u := by
    by_contra h7_ndvd
    have hcop : Nat.Coprime 7 (orderOf u) :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7_ndvd
    have hu73 : u ^ 73 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hcop.symm.dvd_of_dvd_mul_left hord_dvd)
    exact hg73_ne (by simpa [u] using congrArg Units.val hu73)
  have h73_dvd : 73 ∣ orderOf u := by
    by_contra h73_ndvd
    have hcop : Nat.Coprime 73 (orderOf u) :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 73)).mpr h73_ndvd
    have hu7 : u ^ 7 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hcop.symm.dvd_of_dvd_mul_right hord_dvd)
    exact hg7_ne (by simpa [u] using congrArg Units.val hu7)
  have hord : orderOf u = 511 := by
    refine Nat.dvd_antisymm hord_dvd ?_
    exact (by decide : Nat.Coprime 7 73).mul_dvd_of_dvd_of_dvd h7_dvd h73_dvd
  have hzpowers : Subgroup.zpowers u = ⊤ := by
    classical
    let _ := Fintype.ofFinite (GaloisField 2 9)
    have hcard_units : Nat.card (GaloisField 2 9)ˣ = 511 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
      decide
    refine (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers u)).mp ?_
    rw [Nat.card_zpowers, hord, hcard_units]
  have hg33 : g ^ 33 = g ^ 8 + g ^ 6 + g ^ 4 + g := by
    rw [show g ^ 33 = g ^ 32 * g by ring, hg32]; ring
  have hg33_8 : (g ^ 33) ^ 8 = g ^ 6 + g ^ 4 := by
    have hp2 : (g ^ 33) ^ 2 = g ^ 8 + g ^ 6 + g ^ 3 := by
      rw [show (g ^ 33) ^ 2 = g ^ 64 * g ^ 2 by ring, hg64]; ring
    have hp4 : (g ^ 33) ^ 4 = g ^ 3 + g ^ 2 := by
      rw [show (g ^ 33) ^ 4 = ((g ^ 33) ^ 2) ^ 2 by ring, hp2]
      simp only [add_pow_expChar]
      linear_combination hg16 + g ^ 3 * hg9 + (g ^ 7 + g ^ 6) * h2
    rw [show (g ^ 33) ^ 8 = ((g ^ 33) ^ 4) ^ 2 by ring, hp4]
    simp only [add_pow_expChar]; ring
  have hg33_64 : (g ^ 33) ^ 64 = g ^ 8 + g := by
    have hp16 : (g ^ 33) ^ 16 = g ^ 8 + g ^ 7 + g ^ 3 := by
      rw [show (g ^ 33) ^ 16 = ((g ^ 33) ^ 8) ^ 2 by ring, hg33_8]
      simp only [add_pow_expChar]
      linear_combination g ^ 3 * hg9
    have hp32 : (g ^ 33) ^ 32 = g ^ 7 + g ^ 5 + g ^ 4 + g ^ 2 + 1 := by
      rw [show (g ^ 33) ^ 32 = ((g ^ 33) ^ 16) ^ 2 by ring, hp16]
      simp only [add_pow_expChar]
      linear_combination hg16 + g ^ 5 * hg9 + hg9 + g ^ 6 * h2
    rw [show (g ^ 33) ^ 64 = ((g ^ 33) ^ 32) ^ 2 by ring, hp32]
    simp only [add_pow_expChar]
    linear_combination (g ^ 5 + g + 1) * hg9 + (g ^ 5 + g ^ 4 + 1) * h2
  have htr : relTrace 2 3 9 (g ^ 33) = 0 := by
    change relTrace 2 3 (3 * 3) (g ^ 33) = 0
    rw [relTrace_three_mul 2 (by decide : 0 < 3), show (2 ^ 3 : ℕ) = 8 by decide,
      show (2 ^ (2 * 3) : ℕ) = 64 by decide, hg33_8, hg33_64, hg33]
    linear_combination (g ^ 8 + g ^ 6 + g ^ 4 + g) * h2
  have hpoly_eq : permPolyT5 3 (g ^ 33) =
      (X ^ 8 + X + C (g ^ 33)) ^ 136 + (X ^ 8 + X + C (g ^ 33)) ^ 80 + X := by
    rw [permPolyT5_def]
    norm_num
  have hperm : (permPolyT5 3 (g ^ 33)).IsPermutation :=
    isPermutation_permPolyT5 (by decide : 1 ≤ 3) hcard htr
  have hpow73_pcn : ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      IsPcN (fun x : GaloisField 2 9 ↦ (permPolyT5 3 (g ^ 33)).eval x) (g ^ (73 * k)) := by
    intro k hk1 hk6
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hmem : g ^ (73 * k) ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 9) 3 := by
      rw [mem_frobeniusPow_zmod_iff]
      calc
        (g ^ (73 * k)) ^ (2 ^ 3) = g ^ (511 * k + 73 * k) := by
          rw [← pow_mul]
          congr 1
          ring
        _ = (g ^ 511) ^ k * g ^ (73 * k) := by rw [pow_add, pow_mul]
        _ = g ^ (73 * k) := by rw [h511, one_pow, one_mul]
    have hne : g ^ (73 * k) ≠ 1 := by
      intro heq
      have hu_eq : u ^ (73 * k) = 1 := Units.ext (by simpa [u] using heq)
      have hdvd : 511 ∣ 73 * k := by
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.mpr hu_eq
      rcases hdvd with ⟨q, hq⟩
      have h7k : 7 * q = k := by nlinarith
      omega
    exact isPcN_permPolyT5 (by decide : 1 ≤ 3) hcard htr hmem hne
  refine ⟨g, hg_ne, hg_root, hord, hzpowers, htr, hpoly_eq, hperm, ?_, h511, ?_⟩
  · intro c hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPcN_permPolyT5 (by decide : 1 ≤ 3) hcard htr (zero_mem _) zero_ne_one
    · simpa using hpow73_pcn 1 (by decide) (by decide)
    · simpa using hpow73_pcn 2 (by decide) (by decide)
    · simpa using hpow73_pcn 3 (by decide) (by decide)
    · simpa using hpow73_pcn 4 (by decide) (by decide)
    · simpa using hpow73_pcn 5 (by decide) (by decide)
    · simpa using hpow73_pcn 6 (by decide) (by decide)
  · rw [h511]
    exact not_isPcN_one_charTwo _

end ExampleThreeEight

end Papers.arxiv_2310_20205
