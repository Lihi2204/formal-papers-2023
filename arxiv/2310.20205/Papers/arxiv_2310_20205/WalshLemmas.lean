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
public import PaperLib.FieldTheory.Finite.WilliamsCubic
public import PaperLib.FieldTheory.Finite.GoldWalsh

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Additive-Character Solution Counting, Cubic Roots, and Walsh Transform Lemmas

This module formalizes the characteristic-$2$ cubic root-counting trichotomy, the
additive-character $c$-DDT counting formula, the quadratic trace Walsh square identities, and the
binary Gold binomial Walsh lemmas—together with genuine-carrier counterexamples and sharp repairs
for the literal statement of Lemma 2.8—from Section 2 of Kirpa Garg, Sartaj Ul Hasan, and
Pantelimon Stănică, *The differential properties of certain permutation polynomials over finite
fields* (`arXiv:2310.20205`), verified under standard Lean axioms:

1. **Characteristic-$2$ cubic root-counting trichotomy (Lemma 2.1)**:
   - `Papers.arxiv_2310_20205.nodup_roots_cubic_add_X_add_C`,
     `Papers.arxiv_2310_20205.card_roots_cubic_eq_one_iff`,
     `Papers.arxiv_2310_20205.card_roots_cubic_eq_three_iff`,
     `Papers.arxiv_2310_20205.card_roots_cubic_eq_zero_iff`: Williams's criterion for
     $X^3 + X + a = 0$ ($a \in \mathbb{F}_{2^n}^*$) via $\mathrm{Tr}_1^n(a^{-1} + 1)$ and
     `Polynomial.williamsPoly`.
2. **Additive-character $c$-DDT counting (Equation (2.1))**:
   - `Papers.arxiv_2310_20205.cDDTEntry_eq_inv_card_mul_sum_stdAddChar`: expresses
     ${}_c\Delta_F(a, b)$ via `AddChar.FiniteField.stdAddChar K`.
   - `Papers.arxiv_2310_20205.card_eq_inv_card_mul_sum_zmod_charTwo` and
     `Papers.arxiv_2310_20205.two_pow_mul_cDDTEntry_eq_sum_zmod`: characteristic-$2$ Weil-sum
     reformulations in terms of `ZMod.stdAddChar` and `Algebra.trace (ZMod 2) K`.
   - `Papers.arxiv_2310_20205.card_fiber_eq_inv_card_mul_sum`: general multivariable fiber
     counting identity over $K^\iota$.
3. **Quadratic trace Walsh squares (Lemmas 2.9 and 2.10)**:
   - `Papers.arxiv_2310_20205.normSq_walshTransform_quadTrace_oddPrime`: odd-prime squared
     modulus $|\mathcal{W}_f(v)|^2 \in \{p^{2 m + \ell}, 0\}$.
   - `Papers.arxiv_2310_20205.sq_walshTransform_quadTrace`: characteristic-$2$ squared Walsh
     transform $\mathcal{W}_f(w)^2 \in \{2^{2 m + \ell}, 0\}$.
4. **Binary Gold binomial Walsh lemmas, repairs, and counterexamples (Lemmas 2.7–2.8)**:
   - `Papers.arxiv_2310_20205.walshTransform_goldBinom_case1_one`,
     `Papers.arxiv_2310_20205.walshTransform_goldBinom_L010_case1_two`,
     `Papers.arxiv_2310_20205.walshTransform_goldBinom_L010_case2`: all cases of Lemma 2.7.
   - `Papers.arxiv_2310_20205.walshTransform_goldBinom_L011_case1`,
     `Papers.arxiv_2310_20205.walshTransform_goldBinom_L011_case2_repaired`,
     `Papers.arxiv_2310_20205.walshTransform_goldBinom_L011_case2_repaired_root`,
     `Papers.arxiv_2310_20205.walshTransform_goldBinom_zero`: Case 1 ($u \neq 0$) and sharp
     Case 2 repairs replacing the false Case 2 criteria of Lemma 2.8 with the true
     $\mathbb{F}_{2^{d_1}}$ periodicity criterion
     $\mathrm{Tr}_{d_1}^k(\alpha / u^{2^{k - b}}) \neq 0$ (and its general $2^b$-th root form for
     arbitrary $b \in \mathbb{N}$, covering all Section 3 applications) and handling $u = 0$.
   - `Papers.arxiv_2310_20205.counterexample_L011_u_zero_galoisField_two_two`: at $u = 0$ on
     `GaloisField 2 2` ($a = 0, b = 1, \alpha = 0$), $\beta = 0$ is the unique root of
     $\beta^2 = 0$ and $\mathcal{W}_{f_0}(0) = 4 \neq 0 = \mathcal{W}_f(0 / 0)$.
   - `Papers.arxiv_2310_20205.counterexample_L011_case2_1_galoisField_two_four`: counterexample
     to literal Lemma 2.8 Case 2(1) on `GaloisField 2 4` ($a = 1, b = 3$, $u \in \mathbb{F}_4
     \setminus \mathbb{F}_2$, $\alpha = 1$).
   - `Papers.arxiv_2310_20205.counterexample_L011_case2_2_galoisField_two_eight`: counterexample
     to literal Lemma 2.8 Case 2(2) on `GaloisField 2 8` ($a = 1, b = 5$, $u = \beta^3$,
     $\alpha = \beta$ for a root $\beta$ of $X^4 + X + 1$).
5. **Joint-hypothesis non-vacuity witnesses
   (`Papers.arxiv_2310_20205.nonvacuity_section2_witnesses`)**:
   - Concrete witnesses over `GaloisField 3 2`, `GaloisField 2 4`, and `GaloisField 2 2`.

## Main declarations

* `Papers.arxiv_2310_20205.nodup_roots_cubic_add_X_add_C`,
  `Papers.arxiv_2310_20205.card_roots_cubic_eq_one_iff`,
  `Papers.arxiv_2310_20205.card_roots_cubic_eq_three_iff`,
  `Papers.arxiv_2310_20205.card_roots_cubic_eq_zero_iff`
* `Papers.arxiv_2310_20205.cDDTEntry_eq_inv_card_mul_sum_stdAddChar`,
  `Papers.arxiv_2310_20205.card_eq_inv_card_mul_sum_zmod_charTwo`,
  `Papers.arxiv_2310_20205.two_pow_mul_cDDTEntry_eq_sum_zmod`,
  `Papers.arxiv_2310_20205.card_fiber_eq_inv_card_mul_sum`
* `Papers.arxiv_2310_20205.normSq_walshTransform_quadTrace_oddPrime`,
  `Papers.arxiv_2310_20205.sq_walshTransform_quadTrace`
* `Papers.arxiv_2310_20205.walshTransform_goldBinom_case1_one`,
  `Papers.arxiv_2310_20205.walshTransform_goldBinom_L010_case1_two`,
  `Papers.arxiv_2310_20205.walshTransform_goldBinom_L010_case2`,
  `Papers.arxiv_2310_20205.walshTransform_goldBinom_L011_case1`,
  `Papers.arxiv_2310_20205.walshTransform_goldBinom_L011_case2_repaired`,
  `Papers.arxiv_2310_20205.walshTransform_goldBinom_L011_case2_repaired_root`,
  `Papers.arxiv_2310_20205.walshTransform_goldBinom_zero`
* `Papers.arxiv_2310_20205.counterexample_L011_u_zero_galoisField_two_two`,
  `Papers.arxiv_2310_20205.counterexample_L011_case2_1_galoisField_two_four`,
  `Papers.arxiv_2310_20205.counterexample_L011_case2_2_galoisField_two_eight`
* `Papers.arxiv_2310_20205.nonvacuity_section2_witnesses`

## Source correspondence

* Lemma 2.1 (`\label{L01}`, `main.tex`, lines 152–158):
  `nodup_roots_cubic_add_X_add_C`, `card_roots_cubic_eq_one_iff`,
  `card_roots_cubic_eq_three_iff`, `card_roots_cubic_eq_zero_iff` (using
  `Polynomial.williamsPoly`).
* Equation (2.1) (`\label{ddtw}`, `main.tex`, lines 290–299):
  `cDDTEntry_eq_inv_card_mul_sum_stdAddChar`, `card_eq_inv_card_mul_sum_zmod_charTwo`,
  `two_pow_mul_cDDTEntry_eq_sum_zmod`, `card_fiber_eq_inv_card_mul_sum`.
* Lemma 2.9 (`\label{owalsh}`, `main.tex`, lines 244–253):
  `normSq_walshTransform_quadTrace_oddPrime`.
* Lemma 2.10 (`\label{walsh}`, `main.tex`, lines 258–288):
  `sq_walshTransform_quadTrace`.
* Lemma 2.7 (`\label{L010}`, `main.tex`, lines 215–224):
  `walshTransform_goldBinom_case1_one`, `walshTransform_goldBinom_L010_case1_two`, and
  `walshTransform_goldBinom_L010_case2`.
* Lemma 2.8 (`\label{L011}`, `main.tex`, lines 228–241):
  Case 1 ($u \neq 0$) via `walshTransform_goldBinom_L011_case1`; Case 2 and $u = 0$ repaired via
  `walshTransform_goldBinom_L011_case2_repaired`,
  `walshTransform_goldBinom_L011_case2_repaired_root`, and `walshTransform_goldBinom_zero`;
  literal statement refuted by `counterexample_L011_u_zero_galoisField_two_two`,
  `counterexample_L011_case2_1_galoisField_two_four`, and
  `counterexample_L011_case2_2_galoisField_two_eight`.
* Joint-hypothesis non-vacuity witnesses for Section 2 lemmas:
  `nonvacuity_section2_witnesses`.

## Formalization notes

Lemma 2.8 (`\label{L011}`, `main.tex`, lines 228–241) has three
issues in its literal statement:
1. Case 1 omits $u \neq 0$: when $u = 0$, the only $\beta \in \mathbb{F}_{2^{d_1}}$ with
   $\beta^{2^a + 1} = 0$ is $\beta = 0$, leaving $\alpha / \beta$ undefined (and failing even under
   totalized $0 / 0 = 0$: `counterexample_L011_u_zero_galoisField_two_two`).
2. Case 2(1) ($v_2(a) = v_2(b) < v_2(k) \le \nu$) claims $\mathcal{W}_{f_u}(\alpha) = 0$
   whenever $\alpha / u^{2^{-b}} \notin S_{d_1} \cap S_{d_2}$, which fails when
   $\alpha / u^{2^{-b}} \in S_{d_1} \setminus S_{d_2}$
   (`counterexample_L011_case2_1_galoisField_two_four` on `GaloisField 2 4`).
3. Case 2(2) ($v_2(a) = v_2(b) < v_2(k)$ and $v_2(k) > \nu$) claims $\mathcal{W}_{f_u}(\alpha) = 0$
   whenever $(L_1 \circ L_2)(\alpha / u^{2^{-b}}) \neq 0$, which fails when
   $(L_1 \circ L_2)(\alpha / u^{2^{-b}}) \neq 0$ while $\alpha / u^{2^{-b}} \in S_{d_1}$
   (`counterexample_L011_case2_2_galoisField_two_eight` on `GaloisField 2 8`).
The sharp repair for Case 2 requires $\alpha / u^{2^{-b}} \notin S_{d_1}$ with $u \neq 0$, which
suffices for every application in Section 3.
-/

public section

namespace Papers.arxiv_2310_20205

open scoped BigOperators
open Finset Polynomial FiniteField

/-! ### 0. Lemma 2.1: Characteristic-$2$ Cubic Root-Counting Trichotomy -/

section WilliamsCubicRoots

/-- Over any field $K$ of characteristic $2$ and $a \neq 0$, the cubic polynomial $X^3 + X + a$ is
separable and therefore has square-free (`Nodup`) roots in $K$. -/
theorem nodup_roots_cubic_add_X_add_C {K : Type*} [Field K] [CharP K 2] {a : K} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : K[X]).roots.Nodup := by
  have hder : (X ^ 3 + X + C a : K[X]).derivative = X ^ 2 + 1 := by
    simp only [derivative_add, derivative_pow, derivative_X, mul_one, derivative_C, add_zero]
    have h3 : C ((3 : ℕ) : K) = 1 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add,
        show ((2 : ℕ) : K) = 0 from CharTwo.two_eq_zero, zero_add, Nat.cast_one, map_one]
    rw [h3, one_mul, show (3 : ℕ) - 1 = 2 from rfl]
  refine nodup_roots ?_
  rw [Polynomial.Separable, hder]
  refine ⟨C a⁻¹, -X * C a⁻¹, ?_⟩
  have hid : (X ^ 3 + X + C a : K[X]) - X * (X ^ 2 + 1) = C a := by ring
  calc
    C a⁻¹ * (X ^ 3 + X + C a) + (-X * C a⁻¹) * (X ^ 2 + 1)
      = C a⁻¹ * ((X ^ 3 + X + C a) - X * (X ^ 2 + 1)) := by ring
    _ = C a⁻¹ * C a := by rw [hid]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]

/-- **Lemma 2.1(1)**: over a finite field $K$ of characteristic $2$ and
cardinality $2^n$ ($n \ge 1$), for $a \in K^\times$, $X^3 + X + a = 0$ has a unique solution in
$K$ if and only if $\mathrm{Tr}_1^n(a^{-1} + 1) = 1$. -/
theorem card_roots_cubic_eq_one_iff {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card K = 2 ^ n)
    {a : K} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : K[X]).roots.card = 1 ↔ Algebra.trace (ZMod 2) K (a⁻¹ + 1) = 1 :=
  card_roots_X_cube_add_X_add_C_eq_one_iff_trace hn hcard ha

/-- **Lemma 2.1(2)**: over a finite field $K$ of characteristic $2$ and
cardinality $2^n$ ($n \ge 1$), for $a \in K^\times$, $X^3 + X + a = 0$ has three distinct
solutions in $K$ if and only if $p_n(a) = 0$, where $p_n$ is `Polynomial.williamsPoly n`. -/
theorem card_roots_cubic_eq_three_iff {K : Type*} [Field K] [Finite K] [CharP K 2]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card K = 2 ^ n) {a : K} (ha : a ≠ 0) :
    ((X ^ 3 + X + C a : K[X]).roots.card = 3 ∧ (X ^ 3 + X + C a : K[X]).roots.Nodup) ↔
      (williamsPoly n).eval a = 0 :=
  ⟨fun h ↦ (card_roots_X_cube_add_X_add_C_eq_three_iff hn hcard ha).mp h.1,
    fun h ↦ ⟨(card_roots_X_cube_add_X_add_C_eq_three_iff hn hcard ha).mpr h,
      nodup_roots_cubic_add_X_add_C ha⟩⟩

/-- **Lemma 2.1(3)**: over a finite field $K$ of characteristic $2$ and
cardinality $2^n$ ($n \ge 1$), for $a \in K^\times$, $X^3 + X + a = 0$ has no solution in $K$
otherwise, i.e. if and only if $\mathrm{Tr}_1^n(a^{-1} + 1) \neq 1$ and $p_n(a) \neq 0$. -/
theorem card_roots_cubic_eq_zero_iff {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card K = 2 ^ n)
    {a : K} (ha : a ≠ 0) :
    (X ^ 3 + X + C a : K[X]).roots.card = 0 ↔
      Algebra.trace (ZMod 2) K (a⁻¹ + 1) ≠ 1 ∧ (williamsPoly n).eval a ≠ 0 :=
  card_roots_X_cube_add_X_add_C_eq_zero_iff_trace hn hcard ha

end WilliamsCubicRoots

/-! ### 1. Equation (2.1): Additive-Character $c$-DDT Counting -/

section WeilCounting

private lemma charP_two_of_algebra (K : Type*) [Field K] [Algebra (ZMod 2) K] :
    CharP K 2 :=
  (RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2).mp (ZMod.charP 2)

private lemma stdAddChar_trace_eq_finiteFieldStdAddChar {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [NeZero p] [CharP K p] [Algebra (ZMod p) K] (u : K) :
    ZMod.stdAddChar (Algebra.trace (ZMod p) K u) = AddChar.FiniteField.stdAddChar K u := by
  have hp_char : ringChar K = p := CharP.eq K (ringChar.charP K) (inferInstance : CharP K p)
  let _ : CharP K (ringChar K) := ringChar.charP K
  let _ : Fact (ringChar K).Prime := ⟨hp_char ▸ (Fact.out : p.Prime)⟩
  let _ : NeZero (ringChar K) := ⟨(Fact.out : (ringChar K).Prime).ne_zero⟩
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  rw [AddChar.FiniteField.stdAddChar_apply]
  have hcast : ∀ (q : ℕ) [NeZero q] (instA : Algebra (ZMod q) K), q = p →
      ZMod.stdAddChar (@Algebra.trace (ZMod q) K _ _ instA u) =
        ZMod.stdAddChar (Algebra.trace (ZMod p) K u) := by
    intro q _ instA hqp
    subst hqp
    have hA : instA = (inferInstance : Algebra (ZMod q) K) := Subsingleton.elim _ _
    subst hA
    rfl
  exact (hcast (ringChar K) _ hp_char).symm

/-- **Equation (2.1)**: over a finite field $K$, the $c$-DDT entry
${}_c\Delta_F(a, b)$ equals
$\frac{1}{|K|} \sum_{x \in K} \sum_{\beta \in K} \chi_1(\beta(F(x + a) - c F(x) - b))$. -/
theorem cDDTEntry_eq_inv_card_mul_sum_stdAddChar {K : Type*} [Field K] [Fintype K]
    (F : K → K) (c a b : K) :
    (cDDTEntry F c a b : ℂ) =
      (Fintype.card K : ℂ)⁻¹ *
        ∑ x : K, ∑ β : K,
          AddChar.FiniteField.stdAddChar K (β * (cDerivative F c a x - b)) := by
  have h := card_fiber_eq_inv_card_mul_sum_stdAddChar (ι := Unit)
    (fun u : Unit → K ↦ cDerivative F c a (u ())) b
  have heq_card : Nat.card {u : Unit → K // cDerivative F c a (u ()) = b} =
      cDDTEntry F c a b := by
    rw [cDDTEntry_def]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u (), hu⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩
        left_inv := fun ⟨u, _⟩ ↦ by ext ⟨⟩; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heq_sum : (∑ u : Unit → K, ∑ β : K,
        AddChar.FiniteField.stdAddChar K (β * (cDerivative F c a (u ()) - b))) =
      ∑ x : K, ∑ β : K,
        AddChar.FiniteField.stdAddChar K (β * (cDerivative F c a x - b)) :=
    Fintype.sum_equiv (Equiv.funUnique Unit K) _ _ fun _ ↦ rfl
  rw [← heq_card, h, heq_sum]

/-- Characteristic-$2$ cleared-denominator Weil sum form of Equation (2.1):
$|K| \cdot {}_c\Delta_F(a, b) = \sum_{\beta \in K} \sum_{x \in K}
(-1)^{\mathrm{Tr}(\beta({}_c D_a F(x) - b))}$. -/
theorem card_eq_inv_card_mul_sum_zmod_charTwo {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] (F : K → K) (c a b : K) :
    (Fintype.card K : ℂ) * (cDDTEntry F c a b : ℂ) =
      ∑ β : K, ∑ x : K,
        ZMod.stdAddChar (Algebra.trace (ZMod 2) K (β * (cDerivative F c a x - b))) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  have hK_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h := congrArg ((Fintype.card K : ℂ) * ·)
    (cDDTEntry_eq_inv_card_mul_sum_stdAddChar F c a b)
  rw [← mul_assoc, mul_inv_cancel₀ hK_ne, one_mul, Finset.sum_comm] at h
  rw [h]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  exact (stdAddChar_trace_eq_finiteFieldStdAddChar 2 _).symm

/-- Binary power-$2^n$ specialization of Equation (2.1) when $|K| = 2^n$,
matching the Weil sums used in Section 3. -/
theorem two_pow_mul_cDDTEntry_eq_sum_zmod {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {n : ℕ} (hcard : Nat.card K = 2 ^ n) (F : K → K) (c a b : K) :
    (2 : ℂ) ^ n * (cDDTEntry F c a b : ℂ) =
      ∑ β : K, ∑ x : K,
        ZMod.stdAddChar (Algebra.trace (ZMod 2) K (β * (cDerivative F c a x - b))) := by
  have hK : (Fintype.card K : ℂ) = (2 : ℂ) ^ n := by
    rw [← Nat.card_eq_fintype_card, hcard, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hK]
  exact card_eq_inv_card_mul_sum_zmod_charTwo F c a b

/-- General multivariable **Equation (2.1)** (`\label{ddtw}`, `main.tex` lines 294–299):
for any $F : K^\iota \to K$ and $b \in K$, the number of solutions $x \in K^\iota$ of
$F(x) = b$ equals $\frac{1}{|K|} \sum_{x \in K^\iota} \sum_{\beta \in K}
\chi_1(\beta(F(x) - b))$. -/
theorem card_fiber_eq_inv_card_mul_sum {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    [DecidableEq ι] (F : (ι → K) → K) (b : K) :
    (Nat.card {x : ι → K // F x = b} : ℂ) =
      (Fintype.card K : ℂ)⁻¹ *
        ∑ x : ι → K, ∑ β : K, AddChar.FiniteField.stdAddChar K (β * (F x - b)) :=
  FiniteField.card_fiber_eq_inv_card_mul_sum_stdAddChar F b

end WeilCounting

/-! ### 2. Lemmas 2.9 and 2.10: Quadratic Walsh Squares -/

section QuadraticWalshLemmas

/-- **Lemma 2.9**: for a prime $p$ and integer $m$ (stated in the source for an
odd prime $p$ and $m > 0$) and finite field $K$ of cardinality $p^{2 m}$, the squared modulus
$|\mathcal{W}_f(v)|^2$ of $f(x) = \mathrm{Tr}\!\left(\sum_{i = 0}^m a_i x^{p^i + 1}\right)$ equals
$p^{2 m + \ell}$ if $f(x) + \mathrm{Tr}(-v x) = 0$ on $\mathrm{Ker}(L)$, and $0$ otherwise, where
$\ell = \dim_{\mathbb{F}_p} \mathrm{Ker}(L)$. -/
theorem normSq_walshTransform_quadTrace_oddPrime {K : Type*} [Field K] [Finite K] {p : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] {m : ℕ}
    (hcard : Nat.card K = p ^ (2 * m)) (a : ℕ → K) (v : K)
    [Decidable (∀ x ∈ LinearMap.ker (quadLinearizedLinearMap p m a),
      quadTraceForm (p := p) m a x + Algebra.trace (ZMod p) K (-v * x) = 0)] :
    Complex.normSq (walshTransform (quadTraceForm (p := p) m a) v) =
      if ∀ x ∈ LinearMap.ker (quadLinearizedLinearMap p m a),
          quadTraceForm (p := p) m a x + Algebra.trace (ZMod p) K (-v * x) = 0 then
        (p : ℝ) ^ (2 * m + Module.finrank (ZMod p)
          (LinearMap.ker (quadLinearizedLinearMap p m a)))
      else 0 :=
  normSq_walshTransform_quadTrace hcard a v

/-- **Lemma 2.10**: over a finite field $K$ of characteristic $2$ and
cardinality $2^{2 m}$, the square $\mathcal{W}_f(w)^2$ of the Walsh transform of
$f(x) = \mathrm{Tr}\!\left(\sum_{i = 0}^m a_i x^{2^i + 1}\right)$ at $w \in K$ equals
$2^{2 m + \ell}$ if $f(x) + \mathrm{Tr}(w x) = 0$ on $\mathrm{Ker}(L)$, and $0$ otherwise, where
$\ell = \dim_{\mathbb{F}_2} \mathrm{Ker}(L)$. -/
theorem sq_walshTransform_quadTrace {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {m : ℕ} (hcard : Nat.card K = 2 ^ (2 * m)) (a : ℕ → K) (w : K)
    [Decidable (∀ x ∈ LinearMap.ker (quadLinearizedLinearMap 2 m a),
      quadTraceForm (p := 2) m a x + Algebra.trace (ZMod 2) K (w * x) = 0)] :
    (walshTransform (quadTraceForm (p := 2) m a) w) ^ 2 =
      if ∀ x ∈ LinearMap.ker (quadLinearizedLinearMap 2 m a),
          quadTraceForm (p := 2) m a x + Algebra.trace (ZMod 2) K (w * x) = 0 then
        (2 : ℂ) ^ (2 * m + Module.finrank (ZMod 2)
          (LinearMap.ker (quadLinearizedLinearMap 2 m a)))
      else 0 := by
  classical
  have hC := normSq_walshTransform_quadTrace_general hcard a w
  simp only [CharTwo.neg_eq, Nat.cast_ofNat] at hC
  rw [sq]
  nth_rw 2 [← walshTransform_conj_charTwo (quadTraceForm (p := 2) m a) w]
  rw [RCLike.star_def, Complex.mul_conj, hC]

end QuadraticWalshLemmas

/-! ### 3. Gold Binomial Walsh Lemmas (Lemmas 2.7–2.8) and Sharp Repairs -/

section GoldWalshRepairs

private lemma pow_two_pow_card {K : Type*} [Field K] [Finite K] {k : ℕ}
    (hcard : Nat.card K = 2 ^ k) (y : K) :
    y ^ (2 ^ k) = y := by
  let _ := Fintype.ofFinite K
  rw [← hcard, Nat.card_eq_fintype_card]
  exact pow_card y

/-- **Lemma 2.7, Case 1(1)**: over $K$ of cardinality $2^k$ ($k > 0$) with
$a \le b$, $d_1 = \gcd(b - a, k)$, and $d_2 = \gcd(b + a, k)$, if $\alpha \notin S_{d_1} \cap
S_{d_2}$, then $\mathcal{W}_{f_1}(\alpha) = 0$. -/
theorem walshTransform_goldBinom_case1_one {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a ≤ b) {α : K}
    (hα : relTrace 2 (Nat.gcd (b - a) k) k α ≠ 0 ∨
      relTrace 2 (Nat.gcd (b + a) k) k α ≠ 0) :
    walshTransform (goldBinomTraceForm a b 1) α = 0 :=
  walshTransform_goldBinom_eq_zero_of_relTrace_ne_zero hcard hk hab hα

/-- **Lemma 2.7, Case 1(2)**: over $K$ of cardinality $2^k$ ($k > 0$) with
$a < b$, suppose $v_2(b - a) = v_2(b + a) = v_2(k) - 1$ does not hold and $v_2(k) > \nu =
\max\{v_2(b - a), v_2(b + a)\}$. Putting $d_1 = \gcd(b - a, k)$ and $d_2 = \gcd(b + a, k)$, if
$(L_1 \circ L_2)(\alpha) = \mathrm{Tr}_{d_1}^{k / 2}(\mathrm{Tr}_{d_2}^{k / 2}(\alpha)) \neq
0$, then $\mathcal{W}_{f_1}(\alpha) = 0$. -/
theorem walshTransform_goldBinom_L010_case1_two {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a < b)
    (hne : ¬ (padicValNat 2 (b - a) + 1 = padicValNat 2 k ∧
      padicValNat 2 (b + a) + 1 = padicValNat 2 k))
    (hlt : max (padicValNat 2 (b - a)) (padicValNat 2 (b + a)) < padicValNat 2 k)
    {α : K}
    (hα : relTrace 2 (Nat.gcd (b - a) k) (k / 2)
      (relTrace 2 (Nat.gcd (b + a) k) (k / 2) α) ≠ 0) :
    walshTransform (goldBinomTraceForm a b 1) α = 0 :=
  FiniteField.walshTransform_goldBinom_case1_two hcard hk hab hne hlt hα

/-- **Lemma 2.7, Case 2**: over $K$ of cardinality $2^k$ ($k > 0$) with
$a < b$, suppose $v_2(b - a) = v_2(b + a) = v_2(k) - 1$. Putting $d_1 = \gcd(b - a, k)$ and
$d_2 = \gcd(b + a, k)$, if
$(L_1 \circ L_2)(\alpha + 1) = \mathrm{Tr}_{d_1}^{k / 2}(\mathrm{Tr}_{d_2}^{k / 2}(\alpha + 1))
\neq 0$, then $\mathcal{W}_{f_1}(\alpha) = 0$. -/
theorem walshTransform_goldBinom_L010_case2 {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a < b)
    (hsub : padicValNat 2 (b - a) + 1 = padicValNat 2 k)
    (hadd : padicValNat 2 (b + a) + 1 = padicValNat 2 k)
    {α : K}
    (hα : relTrace 2 (Nat.gcd (b - a) k) (k / 2)
      (relTrace 2 (Nat.gcd (b + a) k) (k / 2) (α + 1)) ≠ 0) :
    walshTransform (goldBinomTraceForm a b 1) α = 0 :=
  FiniteField.walshTransform_goldBinom_case2 hcard hk hab hsub hadd hα

/-- **Lemma 2.8, Case 1** (`\label{L011}`, nonzero multiplier $u \neq 0$): over $K$ of cardinality
$2^k$ ($k > 0$) with $a < b$ and $d_1 = \gcd(b - a, k)$, if $u \in \mathbb{F}_{2^{d_1}}^\times$
and $a \neq 0$ with $v_2(a) = v_2(b) < v_2(k)$ does not hold (guarding `padicValNat 2 0 = 0` at
$a = 0$ and the omitted $u \neq 0$ hypothesis), then there exists
$\beta \in \mathbb{F}_{2^{d_1}}^\times$ with $\beta^{2^a + 1} = u$ and
$\mathcal{W}_{f_u}(\alpha) = \mathcal{W}_{f_1}(\alpha / \beta)$. -/
theorem walshTransform_goldBinom_L011_case1 {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a < b)
    {u : K} (hu : u ^ (2 ^ Nat.gcd (b - a) k) = u) (hu0 : u ≠ 0)
    (hne : ¬ (a ≠ 0 ∧ padicValNat 2 a = padicValNat 2 b ∧
      padicValNat 2 b < padicValNat 2 k))
    (α : K) :
    ∃ β : K, β ^ (2 ^ Nat.gcd (b - a) k) = β ∧ β ≠ 0 ∧ β ^ (2 ^ a + 1) = u ∧
      walshTransform (goldBinomTraceForm a b u) α =
        walshTransform (goldBinomTraceForm a b 1) (α / β) :=
  FiniteField.exists_pow_two_pow_add_one_eq_and_walshTransform_eq hcard hk hab hu hu0 hne α

/-- **Repaired Lemma 2.8, Case 2**: over $K$ of cardinality $2^k$ ($k > 0$) with $a \le b$,
$d_1 = \gcd(b - a, k)$, and $u \in \mathbb{F}_{2^{d_1}}^\times$, if
$\mathrm{Tr}_{d_1}^k(\alpha / u^{2^{k - b}}) \neq 0$ (corresponding to
$\alpha / u^{2^{-b}} \notin S_{d_1}$ when $b \le k$), then $\mathcal{W}_{f_u}(\alpha) = 0$. -/
theorem walshTransform_goldBinom_L011_case2_repaired {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a ≤ b)
    {u α : K} (hu : u ^ (2 ^ Nat.gcd (b - a) k) = u) (hu0 : u ≠ 0)
    (hα : relTrace 2 (Nat.gcd (b - a) k) k (α / u ^ (2 ^ (k - b))) ≠ 0) :
    walshTransform (goldBinomTraceForm a b u) α = 0 :=
  walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_div_ne_zero hcard hk hab hu hu0
    (2 ^ (k - b)) hα

/-- **Repaired Lemma 2.8, Case 2 (general $2^b$-th root form)**: works for any $b \in \mathbb{N}$
(without assuming $b \le k$) given $v \in K$ with $v^{2^b} = u$. -/
theorem walshTransform_goldBinom_L011_case2_repaired_root {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a ≤ b)
    {u v α : K} (hu : u ^ (2 ^ Nat.gcd (b - a) k) = u) (hu0 : u ≠ 0)
    (hv : v ^ (2 ^ b) = u)
    (hα : relTrace 2 (Nat.gcd (b - a) k) k (α / v) ≠ 0) :
    walshTransform (goldBinomTraceForm a b u) α = 0 := by
  have hv_pow : ∀ t : ℕ, v ^ (2 ^ (t * k)) = v := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [add_mul, one_mul, pow_add, pow_mul, pow_two_pow_card hcard, ih]
  have hle : b ≤ (b + 1) * k :=
    (Nat.le_mul_of_pos_right b hk).trans (Nat.mul_le_mul_right k (Nat.le_succ b))
  have hv_eq : v = u ^ (2 ^ ((b + 1) * k - b)) := by
    calc v = v ^ (2 ^ ((b + 1) * k)) := (hv_pow (b + 1)).symm
      _ = (v ^ (2 ^ b)) ^ (2 ^ ((b + 1) * k - b)) := by
          rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
      _ = u ^ (2 ^ ((b + 1) * k - b)) := by rw [hv]
  rw [hv_eq] at hα
  exact walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_div_ne_zero hcard hk hab hu hu0
    (2 ^ ((b + 1) * k - b)) hα

/-- **Boundary $u = 0$ formula for Lemma 2.8**: when $u = 0$, $f_0$ vanishes identically, so
$\mathcal{W}_{f_0}(\alpha)$ equals $|K|$ if $\alpha = 0$ and $0$ if $\alpha \neq 0$. -/
theorem walshTransform_goldBinom_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (a b : ℕ) (α : K) :
    walshTransform (goldBinomTraceForm a b (0 : K)) α =
      if α = 0 then (Fintype.card K : ℂ) else 0 := by
  let _ : CharP K 2 := charP_two_of_algebra K
  have hf0 : ∀ x : K, goldBinomTraceForm a b (0 : K) x = 0 := fun x ↦ by
    rw [goldBinomTraceForm_apply, zero_mul, map_zero]
  rw [walshTransform_def]
  simp_rw [hf0, zero_sub]
  by_cases hα : α = 0
  · subst hα
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp [AddChar.map_zero_eq_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    have hcongr : (∑ x : K, ZMod.stdAddChar (-(Algebra.trace (ZMod 2) K (α * x)))) =
        ∑ x : K, AddChar.FiniteField.stdAddChar K (α * x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [CharTwo.neg_eq, stdAddChar_trace_eq_finiteFieldStdAddChar 2]
    rw [hcongr]
    have hshift : (AddChar.FiniteField.stdAddChar K).mulShift α ≠ 1 :=
      AddChar.FiniteField.isPrimitive_stdAddChar K hα
    simpa only [AddChar.mulShift_apply, mul_comm α] using AddChar.sum_eq_zero_of_ne_one hshift

end GoldWalshRepairs

/-! ### 4. Concrete Counterexamples to Literal Lemma 2.8 -/

section Counterexamples

private lemma padicValNat_two_eq {x v : ℕ} (hx : x ≠ 0) (h1 : 2 ^ v ∣ x) (h2 : ¬ 2 ^ (v + 1) ∣ x) :
    padicValNat 2 x = v := by
  rw [Nat.padicValNat_def]
  have hle := (Nat.pow_dvd_iff_le_multiplicity (Nat.Prime.ne_one Nat.prime_two) hx).mp h1
  have hlt : ¬ v + 1 ≤ multiplicity 2 x := fun h ↦
    h2 ((Nat.pow_dvd_iff_le_multiplicity (Nat.Prime.ne_one Nat.prime_two) hx).mpr h)
  omega

private lemma finrank_eq_of_natCard_eq_two_pow {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {k : ℕ} (hcard : Nat.card K = 2 ^ k) :
    Module.finrank (ZMod 2) K = k := by
  have hpow : 2 ^ Module.finrank (ZMod 2) K = 2 ^ k := by
    calc 2 ^ Module.finrank (ZMod 2) K
        = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) K := by rw [Nat.card_zmod]
      _ = Nat.card K := (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)).symm
      _ = 2 ^ k := hcard
  exact Nat.pow_right_injective (by norm_num : 1 < 2) hpow

private lemma trace_zmod_two_pow_two_pow {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (x : K) (r : ℕ) :
    Algebra.trace (ZMod 2) K (x ^ (2 ^ r)) = Algebra.trace (ZMod 2) K x := by
  let _ : CharP K 2 := charP_two_of_algebra K
  apply FaithfulSMul.algebraMap_injective (ZMod 2) K
  set k := Module.finrank (ZMod 2) K
  rw [← relTrace_one_eq_algebraMap_trace 2 rfl, ← relTrace_one_eq_algebraMap_trace 2 rfl,
    ← relTrace_pow_char_pow 2 1 k r x, relTrace_one_eq_algebraMap_trace 2 rfl, ← map_pow]
  congr 1
  have hz : ∀ t : ZMod 2, t ^ (2 ^ r) = t := fun t ↦ by
    fin_cases t
    · exact zero_pow (pow_ne_zero r two_ne_zero)
    · exact one_pow _
  exact hz _

private lemma exists_frob_two_ne_zero_one {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {k : ℕ} (hcard : Nat.card K = 2 ^ k) (h2k : 2 ∣ k) :
    ∃ u : K, u ≠ 0 ∧ u ≠ 1 ∧ u ^ (2 ^ 2) = u := by
  classical
  have hfin : Module.finrank (ZMod 2) K = k := finrank_eq_of_natCard_eq_two_pow hcard
  let E := IntermediateField.frobeniusPow (ZMod 2) K 2
  let _ := Fintype.ofFinite E
  have hcard_E : Fintype.card E = 4 := by
    have hnat : Nat.card E = 2 ^ 2 := by
      rw [IntermediateField.natCard_frobeniusPow_of_dvd (hfin ▸ h2k), Nat.card_zmod]
    norm_num at hnat
    exact hnat
  have hpos : 0 < (((Finset.univ : Finset E).erase 0).erase 1).card := by
    have h1 : ((Finset.univ : Finset E).erase 0).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_E]
    have hcard_sub : (((Finset.univ : Finset E).erase 0).erase 1).card + 1 ≥
        ((Finset.univ : Finset E).erase 0).card := by
      by_cases h1m : (1 : E) ∈ (Finset.univ : Finset E).erase 0
      · rw [Finset.card_erase_add_one h1m]
      · rw [Finset.erase_eq_of_notMem h1m]; omega
    omega
  obtain ⟨uE, huE⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_erase, Finset.mem_erase] at huE
  refine ⟨(uE : K), fun h ↦ huE.2.1 (Subtype.ext h), fun h ↦ huE.1 (Subtype.ext h), ?_⟩
  exact (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := 2)).mp uE.2

private lemma exists_root_quartic_frob4 {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {k : ℕ} (hcard : Nat.card K = 2 ^ k) (h4k : 4 ∣ k) :
    ∃ β : K, β ^ 4 + β + 1 = 0 ∧ β ^ 16 = β := by
  classical
  let _ : CharP K 2 := charP_two_of_algebra K
  have hfin : Module.finrank (ZMod 2) K = k := finrank_eq_of_natCard_eq_two_pow hcard
  let E := IntermediateField.frobeniusPow (ZMod 2) K 4
  let _ := Fintype.ofFinite E
  have hcard_E : Fintype.card E = 16 := by
    have hnat : Nat.card E = 2 ^ 4 := by
      rw [IntermediateField.natCard_frobeniusPow_of_dvd (hfin ▸ h4k), Nat.card_zmod]
    norm_num at hnat
    exact hnat
  have hroot_E : ∃ βE : E, βE ^ 4 + βE + 1 = 0 := by
    let P : E[X] := X ^ 4 + X + 1
    let Q : E[X] := X ^ 12 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X
    have h2E : (2 : E[X]) = 0 := by
      have h2e : (2 : E) = 0 := Subtype.ext (show ((2 : E) : K) = 0 by exact CharTwo.two_eq_zero)
      change C (2 : E) = 0
      rw [h2e, map_zero]
    have hPQ : P * Q = X ^ 16 - X := by
      dsimp only [P, Q]
      linear_combination (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X) * h2E
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by
      have hX : (X ^ 16 - X : E[X]) = 0 := by rw [← hPQ, h0, mul_zero]
      have hdeg : (X ^ 16 - X : E[X]).natDegree = 16 := by compute_degree!
      rw [hX, natDegree_zero] at hdeg
      omega
    by_contra hno
    push Not at hno
    have hQ_roots : ∀ c : E, c ∈ Q.roots := fun c ↦ by
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      have hc16 : c ^ 16 - c = 0 := sub_eq_zero.mpr (by
        have hc := FiniteField.pow_card c
        rwa [hcard_E] at hc)
      have hev : (P * Q).eval c = 0 := by
        rw [hPQ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hc16]
      rw [Polynomial.eval_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_left (by simpa [P] using hno c)
    have hle : Fintype.card E ≤ Q.roots.card := by
      have hsub : (Finset.univ : Finset E) ⊆ Q.roots.toFinset := fun c _ ↦
        Multiset.mem_toFinset.mpr (hQ_roots c)
      exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le Q.roots)
    have hdeg : Q.natDegree ≤ 12 := by
      dsimp only [Q]
      compute_degree!
    have hcard_le : Q.roots.card ≤ 12 := (Polynomial.card_roots' Q).trans hdeg
    omega
  obtain ⟨βE, hβE⟩ := hroot_E
  refine ⟨(βE : K), congrArg Subtype.val hβE, ?_⟩
  simpa using (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := 4)).mp βE.2

private lemma charTwo_kernel_trace_vanish_two_eight {K : Type*} [Field K] [CharP K 2]
    (z t : K) (ht4 : t ^ 4 = t) (hz16 : z ^ 16 = z + t) :
    let w := (z ^ 3 + z ^ 9 + z) + (z ^ 3 + z ^ 9 + z) ^ 16
    w + w ^ 2 + w ^ 4 + w ^ 8 = 0 := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  have ht8 : t ^ 8 = t ^ 2 := by
    calc t ^ 8 = (t ^ 4) ^ 2 := by ring
      _ = t ^ 2 := by rw [ht4]
  have hw_eq : (z ^ 3 + z ^ 9 + z) + (z ^ 3 + z ^ 9 + z) ^ 16 = t * z ^ 2 + t * z ^ 8 + t := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, add_pow_expChar_pow _ _ 2 4,
      add_pow_expChar_pow _ _ 2 4, ← pow_mul, ← pow_mul, mul_comm 3 (2 ^ 4),
      mul_comm 9 (2 ^ 4), pow_mul, pow_mul, show (2 ^ 4 : ℕ) = 16 by norm_num, hz16]
    have hzt9 : (z + t) ^ 9 = (z ^ 8 + t ^ 2) * (z + t) := by
      calc (z + t) ^ 9 = (z + t) ^ 8 * (z + t) := by ring
        _ = (z ^ 8 + t ^ 8) * (z + t) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, add_pow_expChar_pow _ _ 2 3]
        _ = (z ^ 8 + t ^ 2) * (z + t) := by rw [ht8]
    rw [hzt9]
    linear_combination (z ^ 3 + z ^ 9 + z + z ^ 2 * t + 2 * z * t ^ 2 + t ^ 3) * h2K
  have hz32 : z ^ 32 = z ^ 2 + t ^ 2 := by
    calc z ^ 32 = (z ^ 16) ^ 2 := by ring
      _ = (z + t) ^ 2 := by rw [hz16]
      _ = z ^ 2 + t ^ 2 := add_pow_expChar z t 2
  have hz64 : z ^ 64 = z ^ 4 + t := by
    calc z ^ 64 = (z ^ 16) ^ 4 := by ring
      _ = (z + t) ^ 4 := by rw [hz16]
      _ = z ^ 4 + t ^ 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, add_pow_expChar_pow _ _ 2 2]
      _ = z ^ 4 + t := by rw [ht4]
  dsimp only
  rw [hw_eq]
  set u := t * z ^ 2 + t * z ^ 8 + t
  have hu2 : u ^ 2 = t ^ 2 * z ^ 4 + t ^ 2 * z + t ^ 3 + t ^ 2 := by
    dsimp only [u]
    rw [add_pow_expChar _ _ 2, add_pow_expChar _ _ 2, mul_pow, mul_pow,
      show (z ^ 2) ^ 2 = z ^ 4 by ring, show (z ^ 8) ^ 2 = z ^ 16 by ring, hz16]
    ring
  have ht22 : t ^ (2 ^ 2) = t := by simpa using ht4
  have ht23 : t ^ (2 ^ 3) = t ^ 2 := by simpa using ht8
  have hu4 : u ^ 4 = t * z ^ 8 + t * z ^ 2 + t ^ 3 + t := by
    dsimp only [u]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, add_pow_expChar_pow _ _ 2 2,
      add_pow_expChar_pow _ _ 2 2, mul_pow, mul_pow, ht22,
      show (z ^ 2) ^ (2 ^ 2) = z ^ 8 by ring, show (z ^ 8) ^ (2 ^ 2) = z ^ 32 by ring, hz32]
    ring
  have hu8 : u ^ 8 = t ^ 2 * z + t ^ 2 * z ^ 4 + t ^ 2 := by
    dsimp only [u]
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, add_pow_expChar_pow _ _ 2 3,
      add_pow_expChar_pow _ _ 2 3, mul_pow, mul_pow, ht23,
      show (z ^ 2) ^ (2 ^ 3) = z ^ 16 by ring,
      show (z ^ (2 ^ 3)) ^ (2 ^ 3) = z ^ 64 by rw [← pow_mul]; norm_num,
      hz16, hz64]
    linear_combination t ^ 3 * h2K
  rw [hu2, hu4, hu8]
  dsimp only [u]
  linear_combination
    (t * z ^ 2 + t * z ^ 8 + t + t ^ 2 * z ^ 4 + t ^ 2 * z + t ^ 3 + t ^ 2) * h2K

/-- **Counterexample 1 to literal Lemma 2.8 (`\label{L011}`, Case 1 at $u = 0$)**:
over $K = \mathrm{GaloisField}\,2\,2 \cong \mathbb{F}_4$ with $a = 0$, $b = 1$, $u = 0$, and
$\alpha = 0$, Case 1 applies ($v_2(0) \neq v_2(1)$), yet $\beta = 0$ is the unique root of
$\beta^{2^0 + 1} = 0$, and $\mathcal{W}_{f_0}(0) = 4 \neq 0 = \mathcal{W}_f(0 / 0)$. -/
theorem counterexample_L011_u_zero_galoisField_two_two :
    ∃ u α : GaloisField 2 2,
      u ^ (2 ^ Nat.gcd (1 - 0) 2) = u ∧
      ¬ (0 ≠ 0 ∧ padicValNat 2 0 = padicValNat 2 1 ∧
        padicValNat 2 1 < padicValNat 2 2) ∧
      ∀ β : GaloisField 2 2, β ^ (2 ^ Nat.gcd (1 - 0) 2) = β → β ^ (2 ^ 0 + 1) = u →
        β = 0 ∧
        walshTransform (goldBinomTraceForm (K := GaloisField 2 2) 0 1 u) α ≠
          walshTransform (goldBinomTraceForm (K := GaloisField 2 2) 0 1 1) (α / β) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  refine ⟨0, 0, by simp, fun ⟨h0, _⟩ ↦ h0 rfl, fun β _ hβ ↦ ?_⟩
  have hβ0 : β = 0 := (pow_eq_zero_iff (by norm_num : 2 ^ 0 + 1 ≠ 0)).mp hβ
  refine ⟨hβ0, ?_⟩
  rw [hβ0, zero_div, walshTransform_goldBinom_zero,
    walshTransform_goldBinom_zero_one_galoisField_two_two]
  simp

private lemma counterexample_L011_case2_1_aux {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hcard : Nat.card K = 2 ^ 4) :
    ∃ u α : K,
      u ≠ 0 ∧
      u ^ (2 ^ Nat.gcd (3 - 1) 4) = u ∧
      padicValNat 2 1 = padicValNat 2 3 ∧
      padicValNat 2 3 < padicValNat 2 4 ∧
      padicValNat 2 4 ≤ max (padicValNat 2 (3 - 1)) (padicValNat 2 (3 + 1)) ∧
      (u ^ (2 ^ (4 - 3))) ^ (2 ^ 3) = u ∧
      relTrace 2 (Nat.gcd (3 + 1) 4) 4 (α / u ^ (2 ^ (4 - 3))) ≠ 0 ∧
      walshTransform (goldBinomTraceForm 1 3 u) α ≠ 0 := by
  classical
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hfin : Module.finrank (ZMod 2) K = 4 := finrank_eq_of_natCard_eq_two_pow hcard
  obtain ⟨u, hu0, hu1, hu_pow4⟩ := exists_frob_two_ne_zero_one hcard (by norm_num : 2 ∣ 4)
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  have hu4 : u ^ 4 = u := by simpa using hu_pow4
  have hu_quad : u ^ 2 + u + 1 = 0 := by
    have hfac : u * (u + 1) * (u ^ 2 + u + 1) = u ^ 4 + u := by
      linear_combination (u ^ 3 + u ^ 2) * h2K
    rw [hu4, CharTwo.add_self_eq_zero] at hfac
    have hu1_ne : u + 1 ≠ 0 := fun h ↦ hu1 (CharTwo.add_eq_zero.mp h)
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hu0 hu1_ne)
  have hu_inv : (u ^ 2)⁻¹ = u := by
    have hu3 : u * u ^ 2 = 1 := by
      linear_combination (u + 1) * hu_quad - (u ^ 2 + u + 1) * h2K
    exact inv_eq_of_mul_eq_one_left hu3
  have hv1 : padicValNat 2 1 = 0 := padicValNat_two_eq (by decide) (by decide) (by decide)
  have hv3 : padicValNat 2 3 = 0 := padicValNat_two_eq (by decide) (by decide) (by decide)
  have hv2 : padicValNat 2 2 = 1 := padicValNat_two_eq (by decide) (by decide) (by decide)
  have hv4 : padicValNat 2 4 = 2 := padicValNat_two_eq (by decide) (by decide) (by decide)
  refine ⟨u, 1, hu0, by simpa [show Nat.gcd (3 - 1) 4 = 2 by decide] using hu_pow4,
    by rw [hv1, hv3], by rw [hv3, hv4]; norm_num,
    by rw [hv4, show 3 - 1 = 2 by norm_num, hv2]; norm_num, ?_, ?_, ?_⟩
  · calc (u ^ (2 ^ (4 - 3))) ^ (2 ^ 3) = (u ^ 4) ^ 4 := by ring
      _ = u := by rw [hu4, hu4]
  · rw [show Nat.gcd (3 + 1) 4 = 4 by decide, relTrace_self 2 (by norm_num),
      show 4 - 3 = 1 by norm_num, pow_one, div_eq_mul_inv, one_mul, hu_inv]
    exact hu0
  · let a : ℕ → K := fun i ↦ if i = 1 then 1 else 0
    have hf_eq : goldBinomTraceForm 1 3 u = quadTraceForm (p := 2) 2 a := by
      funext x
      have hx16 : x ^ 16 = x := by simpa using pow_two_pow_card hcard x
      have hx9 : Algebra.trace (ZMod 2) K (u * x ^ 9) =
          Algebra.trace (ZMod 2) K (u ^ 2 * x ^ 3) := by
        rw [← trace_zmod_two_pow_two_pow (u * x ^ 9) 1, pow_one, mul_pow, ← pow_mul,
          show x ^ 18 = x ^ 16 * x ^ 2 by ring, hx16, show x * x ^ 2 = x ^ 3 by ring]
      have hquad_val : quadTraceForm (p := 2) 2 a x = Algebra.trace (ZMod 2) K (x ^ 3) := by
        rw [quadTraceForm_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp [a]
      rw [goldBinomTraceForm_apply, show 2 ^ 1 + 1 = 3 by norm_num, show 2 ^ 3 + 1 = 9 by norm_num,
        mul_add, map_add, hx9, ← map_add, ← add_mul,
        show u + u ^ 2 = 1 by linear_combination hu_quad - h2K, one_mul, hquad_val]
    have hker : ∀ z ∈ LinearMap.ker (quadLinearizedLinearMap 2 2 a),
        quadTraceForm (p := 2) 2 a z + Algebra.trace (ZMod 2) K (1 * z) = 0 := by
      intro z hz
      have hLz : quadLinearized 2 2 a z = 0 := by
        simpa only [quadLinearizedLinearMap_apply] using LinearMap.mem_ker.mp hz
      rw [quadLinearized_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        at hLz
      simp only [a, Nat.reduceEqDiff, ↓reduceIte, zero_mul, one_mul, zero_add] at hLz
      have hLz' : z ^ 2 + z ^ 8 = 0 := by simpa using hLz
      have hz16 : z ^ 16 = z := by simpa using pow_two_pow_card hcard z
      have hz4 : z ^ 4 = z := by
        have hsq := congrArg (· ^ 2) hLz'
        rw [add_pow_expChar, zero_pow two_ne_zero, ← pow_mul, ← pow_mul,
          show 8 * 2 = 16 by norm_num, hz16, show 2 * 2 = 4 by norm_num] at hsq
        exact CharTwo.add_eq_zero.mp hsq
      apply FaithfulSMul.algebraMap_injective (ZMod 2) K
      rw [map_zero, map_add, quadTraceForm_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [a, Nat.reduceEqDiff, ↓reduceIte, zero_mul, add_zero, one_mul, zero_add, ← map_add]
      rw [← relTrace_one_eq_algebraMap_trace 2 hfin,
        ← relTrace_relTrace 2 one_pos two_pos (one_dvd 2) (by decide : 2 ∣ 4),
        show (4 : ℕ) = 2 * 2 by norm_num, relTrace_two_mul 2 two_pos]
      have hz22 : z ^ (2 ^ 2) = z := by simpa using hz4
      have hw4 : (z ^ (2 ^ 1 + 1) + z) ^ (2 ^ 2) = z ^ (2 ^ 1 + 1) + z := by
        rw [show 2 ^ 1 + 1 = 3 by norm_num, add_pow_expChar_pow, ← pow_mul,
          show 3 * 2 ^ 2 = 4 * 3 by norm_num, pow_mul, hz4, hz22]
      rw [hw4, CharTwo.add_self_eq_zero, relTrace_zero two_ne_zero]
    have hcard' : Nat.card K = 2 ^ (2 * 2) := by simpa using hcard
    have hsq := sq_walshTransform_quadTrace (K := K) hcard' a 1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hker h)] at hsq
    rw [hf_eq]
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq
    exact (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)) hsq.symm

/-- **Counterexample 2 to literal Lemma 2.8 (`\label{L011}`, Case 2(1))**:
over $K = \mathrm{GaloisField}\,2\,4 \cong \mathbb{F}_{16}$ with $a = 1$, $b = 3$,
$d_1 = \gcd(2, 4) = 2$, $d_2 = \gcd(4, 4) = 4$, any $u \in \mathbb{F}_4 \setminus \mathbb{F}_2$,
and $\alpha = 1$, every hypothesis of literal Lemma 2.8 Case 2(1) holds ($v_2(1) = v_2(3) = 0 < 2
= v_2(4) \le \nu = 2$ and $\mathrm{Tr}_4^4(\alpha / u^2) = u \neq 0$), yet
$f_u(x) = \mathrm{Tr}_1^4(x^3)$ and $|\mathcal{W}_{f_u}(1)|^2 = 2^{4 + 2} = 64$, so
$\mathcal{W}_{f_u}(1) \neq 0$. -/
theorem counterexample_L011_case2_1_galoisField_two_four :
    ∃ u α : GaloisField 2 4,
      u ≠ 0 ∧
      u ^ (2 ^ Nat.gcd (3 - 1) 4) = u ∧
      padicValNat 2 1 = padicValNat 2 3 ∧
      padicValNat 2 3 < padicValNat 2 4 ∧
      padicValNat 2 4 ≤ max (padicValNat 2 (3 - 1)) (padicValNat 2 (3 + 1)) ∧
      (u ^ (2 ^ (4 - 3))) ^ (2 ^ 3) = u ∧
      relTrace 2 (Nat.gcd (3 + 1) 4) 4 (α / u ^ (2 ^ (4 - 3))) ≠ 0 ∧
      walshTransform (goldBinomTraceForm 1 3 u) α ≠ 0 :=
  counterexample_L011_case2_1_aux (GaloisField.card 2 4 (by norm_num))

private lemma counterexample_L011_case2_2_aux {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hcard : Nat.card K = 2 ^ 8) :
    ∃ u α : K,
      u ≠ 0 ∧
      u ^ (2 ^ Nat.gcd (5 - 1) 8) = u ∧
      padicValNat 2 1 = padicValNat 2 5 ∧
      padicValNat 2 5 < padicValNat 2 8 ∧
      max (padicValNat 2 (5 - 1)) (padicValNat 2 (5 + 1)) < padicValNat 2 8 ∧
      (u ^ (2 ^ (8 - 5))) ^ (2 ^ 5) = u ∧
      relTrace 2 (Nat.gcd (5 - 1) 8) (8 / 2)
        (relTrace 2 (Nat.gcd (5 + 1) 8) (8 / 2) (α / u ^ (2 ^ (8 - 5)))) ≠ 0 ∧
      walshTransform (goldBinomTraceForm 1 5 u) α ≠ 0 := by
  classical
  let _ := Fintype.ofFinite K
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hfin : Module.finrank (ZMod 2) K = 8 := finrank_eq_of_natCard_eq_two_pow hcard
  obtain ⟨β, hβ_poly, hβ_pow16⟩ := exists_root_quartic_frob4 hcard (by norm_num : 4 ∣ 8)
  have hβ0 : β ≠ 0 := fun h ↦ by rw [h] at hβ_poly; norm_num at hβ_poly
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  set u : K := β ^ 3
  have hu0 : u ≠ 0 := pow_ne_zero 3 hβ0
  have hu_pow16 : u ^ (2 ^ Nat.gcd (5 - 1) 8) = u := by
    rw [show Nat.gcd (5 - 1) 8 = 4 by decide, show 2 ^ 4 = 16 by norm_num]
    dsimp only [u]
    rw [← pow_mul, mul_comm 3 16, pow_mul, hβ_pow16]
  have hv1 : padicValNat 2 1 = 0 := padicValNat_two_eq (by decide) (by decide) (by decide)
  have hv5 : padicValNat 2 5 = 0 := padicValNat_two_eq (by decide) (by decide) (by decide)
  have hv4 : padicValNat 2 4 = 2 := padicValNat_two_eq (by decide) (by decide) (by decide)
  have hv6 : padicValNat 2 6 = 1 := padicValNat_two_eq (by decide) (by decide) (by decide)
  have hv8 : padicValNat 2 8 = 3 := padicValNat_two_eq (by decide) (by decide) (by decide)
  refine ⟨u, β, hu0, hu_pow16, by rw [hv1, hv5], by rw [hv5, hv8]; norm_num,
    by rw [show 5 - 1 = 4 by norm_num, show 5 + 1 = 6 by norm_num, hv4, hv6, hv8]; norm_num,
    ?_, ?_, ?_⟩
  · calc (u ^ (2 ^ (8 - 5))) ^ (2 ^ 5) = u ^ 256 := by ring
      _ = u := pow_two_pow_card hcard u
  · have hu8 : u ^ 8 = β ^ 9 := by
      calc u ^ 8 = β ^ 24 := by dsimp only [u]; ring
        _ = β ^ 16 * β ^ 8 := by ring
        _ = β * β ^ 8 := by rw [hβ_pow16]
        _ = β ^ 9 := by ring
    have hdiv : β / u ^ (2 ^ (8 - 5)) = β ^ 7 := by
      rw [show 8 - 5 = 3 by norm_num, show 2 ^ 3 = 8 by norm_num, hu8]
      refine div_eq_of_eq_mul (pow_ne_zero 9 hβ0) ?_
      rw [show β ^ 7 * β ^ 9 = β ^ 16 by ring, hβ_pow16]
    rw [show Nat.gcd (5 - 1) 8 = 4 by decide, show Nat.gcd (5 + 1) 8 = 2 by decide,
      show 8 / 2 = 4 by norm_num, relTrace_self 2 (by norm_num), hdiv,
      show (4 : ℕ) = 2 * 2 by norm_num, relTrace_two_mul 2 two_pos,
      show (2 ^ 2 : ℕ) = 4 by norm_num]
    have hβ28 : (β ^ 7) ^ 4 = β ^ 13 := by
      calc (β ^ 7) ^ 4 = β ^ 16 * β ^ 12 := by ring
        _ = β * β ^ 12 := by rw [hβ_pow16]
        _ = β ^ 13 := by ring
    have hval : β ^ 7 + (β ^ 7) ^ 4 = β ^ 5 := by
      rw [hβ28]
      linear_combination (β ^ 9 + β ^ 6 + β ^ 5) * hβ_poly -
        (β ^ 10 + β ^ 9 + β ^ 6 + β ^ 5) * h2K
    rw [hval]
    exact pow_ne_zero 5 hβ0
  · have hchg : walshTransform (goldBinomTraceForm 1 5 u) β =
        walshTransform (goldBinomTraceForm 1 5 (1 : K)) 1 := by
      rw [walshTransform_def, walshTransform_def]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ β hβ0) _ _ fun x ↦ ?_
      have hβ33 : β ^ 33 = β ^ 3 := by
        calc β ^ 33 = (β ^ 16) ^ 2 * β := by ring
          _ = β ^ 2 * β := by rw [hβ_pow16]
          _ = β ^ 3 := by ring
      have hform : goldBinomTraceForm 1 5 u x = goldBinomTraceForm 1 5 (1 : K) (β * x) := by
        rw [goldBinomTraceForm_apply, goldBinomTraceForm_apply, one_mul, mul_pow, mul_pow, mul_add]
        congr 1
        dsimp only [u]
        rw [show 2 ^ 1 + 1 = 3 by norm_num, show 2 ^ 5 + 1 = 33 by norm_num, hβ33]
      have htr : Algebra.trace (ZMod 2) K (β * x) = Algebra.trace (ZMod 2) K (1 * (β * x)) := by
        rw [one_mul]
      simp only [Equiv.mulLeft₀_apply, hform, htr]
    let a : ℕ → K := fun i ↦ if i = 1 ∨ i = 3 then 1 else 0
    have hf1_eq : goldBinomTraceForm 1 5 (1 : K) = quadTraceForm (p := 2) 4 a := by
      funext x
      have hx256 : x ^ 256 = x := by simpa using pow_two_pow_card hcard x
      have hx33 : Algebra.trace (ZMod 2) K (x ^ 33) = Algebra.trace (ZMod 2) K (x ^ 9) := by
        rw [← trace_zmod_two_pow_two_pow (x ^ 33) 3, ← pow_mul,
          show x ^ (33 * 2 ^ 3) = x ^ 256 * x ^ 8 by ring, hx256, show x * x ^ 8 = x ^ 9 by ring]
      have hquad_val : quadTraceForm (p := 2) 4 a x =
          Algebra.trace (ZMod 2) K (x ^ 3 + x ^ 9) := by
        rw [quadTraceForm_def]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        simp [a]
      rw [goldBinomTraceForm_apply, one_mul, show 2 ^ 1 + 1 = 3 by norm_num,
        show 2 ^ 5 + 1 = 33 by norm_num, map_add, hx33, ← map_add, hquad_val]
    have hker : ∀ z ∈ LinearMap.ker (quadLinearizedLinearMap 2 4 a),
        quadTraceForm (p := 2) 4 a z + Algebra.trace (ZMod 2) K (1 * z) = 0 := by
      intro z hz
      have hLz : quadLinearized 2 4 a z = 0 := by
        simpa only [quadLinearizedLinearMap_apply] using LinearMap.mem_ker.mp hz
      rw [quadLinearized_def] at hLz
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hLz
      simp only [a, Nat.reduceEqDiff, ↓reduceIte, or_self, zero_mul, true_or, one_mul, or_true,
        zero_add] at hLz
      have hLz' : z ^ 2 + z ^ 128 + (z ^ 8 + z ^ 32) = 0 := by simpa using hLz
      have hz256 : z ^ 256 = z := by simpa using pow_two_pow_card hcard z
      set t : K := z + z ^ 16
      have ht4 : t ^ 4 = t := by
        have h8 := congrArg (· ^ (2 ^ 3)) hLz'
        rw [add_pow_expChar_pow _ _ 2 3, add_pow_expChar_pow _ _ 2 3,
          add_pow_expChar_pow _ _ 2 3, zero_pow (pow_ne_zero 3 two_ne_zero)] at h8
        have hz2_8 : (z ^ 2) ^ (2 ^ 3) = z ^ 16 := by rw [← pow_mul]; norm_num
        have hz128_8 : (z ^ 128) ^ (2 ^ 3) = z ^ 4 := by
          rw [← pow_mul, show 128 * 2 ^ 3 = 256 * 4 by norm_num, pow_mul, hz256]
        have hz8_8 : (z ^ 8) ^ (2 ^ 3) = z ^ 64 := by rw [← pow_mul]; norm_num
        have hz32_8 : (z ^ 32) ^ (2 ^ 3) = z := by
          rw [← pow_mul, show 32 * 2 ^ 3 = 256 by norm_num, hz256]
        rw [hz2_8, hz128_8, hz8_8, hz32_8] at h8
        have ht_exp : t ^ 4 + t = z ^ 16 + z ^ 64 + (z ^ 4 + z) := by
          dsimp only [t]
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, add_pow_expChar_pow _ _ 2 2, ← pow_mul]
          ring
        exact CharTwo.add_eq_zero.mp (by rw [ht_exp]; linear_combination h8)
      have hz16 : z ^ 16 = z + t := by
        dsimp only [t]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      apply FaithfulSMul.algebraMap_injective (ZMod 2) K
      rw [map_zero, map_add, quadTraceForm_def]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, a, Nat.reduceEqDiff,
        ↓reduceIte, or_self, zero_mul, add_zero, true_or, one_mul, or_true, ← map_add]
      rw [← relTrace_one_eq_algebraMap_trace 2 hfin,
        ← relTrace_relTrace 2 one_pos (by norm_num : 0 < 4) (one_dvd 4) (by norm_num : 4 ∣ 8),
        show (8 : ℕ) = 2 * 4 by norm_num, relTrace_two_mul 2 (by norm_num : 0 < 4),
        show (2 ^ 4 : ℕ) = 16 by norm_num, show 2 ^ 1 + 1 = 3 by norm_num,
        show 2 ^ 3 + 1 = 9 by norm_num, relTrace_def, show (4 : ℕ) / 1 = 4 by norm_num]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_mul, pow_zero,
        pow_one, show (2 ^ 2 : ℕ) = 4 by norm_num, show (2 ^ 3 : ℕ) = 8 by norm_num]
      exact charTwo_kernel_trace_vanish_two_eight z t ht4 hz16
    rw [hchg, hf1_eq]
    have hcard' : Nat.card K = 2 ^ (2 * 4) := by simpa using hcard
    have hsq := sq_walshTransform_quadTrace (K := K) hcard' a 1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hker h)] at hsq
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq
    exact (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)) hsq.symm

/-- **Counterexample 3 to literal Lemma 2.8 (`\label{L011}`, Case 2(2))**:
over $K = \mathrm{GaloisField}\,2\,8 \cong \mathbb{F}_{256}$ with $a = 1$, $b = 5$,
$d_1 = \gcd(4, 8) = 4$, $d_2 = \gcd(6, 8) = 2$, $u = \beta^3$, and $\alpha = \beta$ where
$\beta \in \mathbb{F}_{16} \subseteq K$ satisfies $\beta^4 + \beta + 1 = 0$, every hypothesis of
literal Lemma 2.8 Case 2(2) holds ($v_2(1) = v_2(5) = 0 < 3 = v_2(8)$, $\nu = 2 < 3$, and
$(L_1 \circ L_2)(\beta / u^8) = \beta^5 \neq 0$), yet $\mathcal{W}_{f_u}(\beta) =
\mathcal{W}_{f_1}(1) \neq 0$ by Lemma 2.10. -/
theorem counterexample_L011_case2_2_galoisField_two_eight :
    ∃ u α : GaloisField 2 8,
      u ≠ 0 ∧
      u ^ (2 ^ Nat.gcd (5 - 1) 8) = u ∧
      padicValNat 2 1 = padicValNat 2 5 ∧
      padicValNat 2 5 < padicValNat 2 8 ∧
      max (padicValNat 2 (5 - 1)) (padicValNat 2 (5 + 1)) < padicValNat 2 8 ∧
      (u ^ (2 ^ (8 - 5))) ^ (2 ^ 5) = u ∧
      relTrace 2 (Nat.gcd (5 - 1) 8) (8 / 2)
        (relTrace 2 (Nat.gcd (5 + 1) 8) (8 / 2) (α / u ^ (2 ^ (8 - 5)))) ≠ 0 ∧
      walshTransform (goldBinomTraceForm 1 5 u) α ≠ 0 :=
  counterexample_L011_case2_2_aux (GaloisField.card 2 8 (by norm_num))

end Counterexamples

/-! ### 5. Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuity

/-- Unconditional joint-hypothesis non-vacuity witnesses for the main Section 2 lemmas:
1. `normSq_walshTransform_quadTrace_oddPrime` (Lemma 2.9) over `GaloisField 3 2` ($p = 3, m = 1,
   a_0 = 1, a_1 = 0, v = 0$), yielding $|\mathcal{W}_f(0)|^2 = 9$;
2. `walshTransform_goldBinom_L010_case1_two` (Lemma 2.7, Case 1(2)) over `GaloisField 2 4`
   ($a = 1, b = 2$);
3. `walshTransform_goldBinom_L010_case2` (Lemma 2.7, Case 2) over `GaloisField 2 2`
   ($a = 0, b = 1, \alpha = 0$);
4. `walshTransform_goldBinom_L011_case2_repaired` (repaired Lemma 2.8, Case 2) over
   `GaloisField 2 4` ($a = 1, b = 3, u = 1, \alpha = 1$). -/
theorem nonvacuity_section2_witnesses :
    Complex.normSq (walshTransform
        (quadTraceForm (p := 3) 1 (fun i ↦ if i = 0 then (1 : GaloisField 3 2) else 0)) 0) = 9 ∧
      (∃ α : GaloisField 2 4,
        relTrace 2 (Nat.gcd (2 - 1) 4) (4 / 2)
          (relTrace 2 (Nat.gcd (2 + 1) 4) (4 / 2) α) ≠ 0 ∧
        walshTransform (goldBinomTraceForm (K := GaloisField 2 4) 1 2 1) α = 0) ∧
      walshTransform (goldBinomTraceForm (K := GaloisField 2 2) 0 1 1) 0 = 0 ∧
      walshTransform (goldBinomTraceForm (K := GaloisField 2 4) 1 3 1) 1 = 0 := by
  refine ⟨?_, exists_walshTransform_goldBinom_case1_two_galoisField_two_four,
    walshTransform_goldBinom_zero_one_galoisField_two_two,
    walshTransform_goldBinom_one_three_one_galoisField_two_four⟩
  classical
  let a : ℕ → GaloisField 3 2 := fun i ↦ if i = 0 then 1 else 0
  have hcard : Nat.card (GaloisField 3 2) = 3 ^ (2 * 1) := GaloisField.card 3 2 (by norm_num)
  have hker_bot : LinearMap.ker (quadLinearizedLinearMap 3 1 a) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hLz : quadLinearized 3 1 a z = 0 := by
      simpa only [quadLinearizedLinearMap_apply] using LinearMap.mem_ker.mp hz
    rw [quadLinearized_def, Finset.sum_range_succ, Finset.sum_range_one] at hLz
    simp only [a, ↓reduceIte, Nat.reduceEqDiff, zero_mul, pow_zero, pow_one, one_mul,
      Nat.sub_zero, zero_pow (pow_ne_zero _ (by norm_num : 3 ≠ 0)), add_zero] at hLz
    have hz9 : z ^ 9 = z := by
      let _ := Fintype.ofFinite (GaloisField 3 2)
      have hc := FiniteField.pow_card z
      rwa [← Nat.card_eq_fintype_card, hcard] at hc
    rw [show (3 ^ 2 : ℕ) = 9 by norm_num, hz9] at hLz
    have h2z : (2 : GaloisField 3 2) * z = 0 := by linear_combination hLz
    have h2ne : (2 : GaloisField 3 2) ≠ 0 := by
      intro h20
      have hchar := CharP.cast_eq_zero_iff (GaloisField 3 2) 3 2
      have h32 : 3 ∣ 2 := hchar.mp (by simpa using h20)
      omega
    exact (mul_eq_zero.mp h2z).resolve_left h2ne
  have hns := normSq_walshTransform_quadTrace_oddPrime (K := GaloisField 3 2) hcard a 0
  have hcond : ∀ x ∈ LinearMap.ker (quadLinearizedLinearMap 3 1 a),
      quadTraceForm (p := 3) 1 a x +
        Algebra.trace (ZMod 3) (GaloisField 3 2) (-0 * x) = 0 := by
    intro x hx
    rw [hker_bot, Submodule.mem_bot] at hx
    subst hx
    simp [quadTraceForm_def, zero_pow (Nat.succ_ne_zero _)]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hker_bot, finrank_bot, add_zero] at hns
  norm_num at hns
  exact hns

end NonVacuity

end Papers.arxiv_2310_20205
