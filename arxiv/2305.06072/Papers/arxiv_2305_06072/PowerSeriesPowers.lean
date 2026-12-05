module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Zriaa, Mohammed Mouçouf, "Explicit,
   recurrent, determinantal expressions of the $k$th power of formal power series and
   applications to the generalized Bernoulli numbers", arXiv:2305.06072 (v1),
   https://arxiv.org/abs/2305.06072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.ToeplitzHessenberg
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Explicit Polynomial-Bracket and Multinomial Powers of Formal Power Series

This module formalizes Sections 1.1–1.2 of Zriaa and Mouçouf (`arXiv:2305.06072v1`), including the
$R$-linear polynomial bracket operators $[\cdot]_k^r$ and their evaluations, the characteristic
Toeplitz-Hessenberg polynomial $\mathcal{X}_n(X)$, and the closed-form expressions for integer and
nonnegative powers of formal power series (Theorem 1.1 and Remark 1.2).

## Main declarations

- `Papers.arxiv_2305_06072.bracketMap`, `Papers.arxiv_2305_06072.bracketNatMap`:
  the $R$-linear polynomial bracket operators $[\cdot]_k^r : R[X] \to_R R[T, T^{-1}]$ for
  $k \in \mathbb{Z}$ and $[\cdot]_k^r : R[X] \to_R R[X]$ for $k \in \mathbb{N}$, together with
  monomial formulas (`bracketMap_X_pow`, `bracketNatMap_X_pow`) and evaluation bridges
  (`eval₂_bracketMap`, `eval_bracketNatMap`, `eval_bracketNatMap_X_pow_zero`).
- `Papers.arxiv_2305_06072.bracketEval`, `Papers.arxiv_2305_06072.bracketNatEval`:
  the evaluated polynomial bracket operators $[P]_k^r(a_0)$ for integer exponents $k \in \mathbb{Z}$
  at units $a_0 \in R^\times$ and for natural-number exponents $k \in \mathbb{N}$ at arbitrary
  $a_0 \in R$.
- `Papers.arxiv_2305_06072.bracketEval_neg_one_eq`: the $k = -1$ specialization
  $[P]_{-1}^r(a_0) = (-1)^r a_0^{-(r+1)} P(-a_0)$.
- `Papers.arxiv_2305_06072.charPolyTH`, `Papers.arxiv_2305_06072.charPolyTH_eq_sum_factorial`:
  the characteristic Toeplitz-Hessenberg polynomial $\mathcal{X}_n(X) = \det TH_n(-X, a_1, \dots,
  a_n) \in R[X]$ and its factorial/multinomial expansions.
- `Papers.arxiv_2305_06072.coeff_zpow_eq_bracketEval_charPolyTH`,
  `Papers.arxiv_2305_06072.coeff_pow_eq_bracketNatEval_charPolyTH`,
  `Papers.arxiv_2305_06072.coeff_zpow_eq_sum_partitionMultiplicities`,
  `Papers.arxiv_2305_06072.coeff_pow_eq_sum_partitionMultiplicities`,
  `Papers.arxiv_2305_06072.bracketEval_charPolyTH_eq_sum_factorial`,
  `Papers.arxiv_2305_06072.coeff_zpow_eq_sum_factorial`: closed-form expressions for $[X^n](S^k)$
  for integer and nonnegative exponents.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.06072v1`, Section 1):

- Lines 163–174 & Remark 1.2 (lines 211–220): `bracketMap`, `bracketNatMap`,
  `bracketMap_X_pow`, `bracketNatMap_X_pow`, `eval₂_bracketMap`, `eval_bracketNatMap`,
  `eval_bracketNatMap_X_pow_zero`, `bracketEval`, `bracketNatEval`.
- Theorem 1.1 (`\label{thm1}`, lines 176–203) & Remark 1.2 (lines 211–220):
  `charPolyTH`, `charPolyTH_eq_sum_partitionMultiplicities`, `charPolyTH_eq_sum_factorial`,
  `coeff_zpow_eq_bracketEval_charPolyTH`, `coeff_pow_eq_bracketNatEval_charPolyTH`,
  `coeff_zpow_eq_sum_partitionMultiplicities`, `coeff_pow_eq_sum_partitionMultiplicities`,
  `bracketEval_charPolyTH_eq_sum_factorial`, `coeff_zpow_eq_sum_factorial`.

## Formalization notes

None for this portion of Section 1.
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2305_06072

/-! ### 1. Polynomial bracket operators and evaluations -/

section BracketOperator

variable {R : Type*} [CommRing R]

/-- The $R$-linear polynomial bracket map $[\cdot]_k^r : R[X] \to_R R[T, T^{-1}]$ for an integer
exponent $k \in \mathbb{Z}$ and index shift $r \in \mathbb{N}$, sending $X^i$ ($0 \le i \le r$) to
$\binom{k}{r - i} T^{k - (r - i)}$ and $X^i$ ($i > r$) to $0$. -/
noncomputable def bracketMap (k : ℤ) (r : ℕ) : Polynomial R →ₗ[R] LaurentPolynomial R where
  toFun P :=
    ∑ i ∈ Finset.range (r + 1),
      LaurentPolynomial.C (P.coeff i * ((Ring.choose k (r - i) : ℤ) : R)) *
        LaurentPolynomial.T (k - ((r - i : ℕ) : ℤ))
  map_add' P Q := by
    simp only [Polynomial.coeff_add, add_mul, map_add, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc c, map_mul, mul_assoc]

/-- Definitional expansion of `bracketMap`. -/
theorem bracketMap_def (k : ℤ) (r : ℕ) (P : Polynomial R) :
    bracketMap k r P =
      ∑ i ∈ Finset.range (r + 1),
        LaurentPolynomial.C (P.coeff i * ((Ring.choose k (r - i) : ℤ) : R)) *
          LaurentPolynomial.T (k - ((r - i : ℕ) : ℤ)) :=
  rfl

/-- The $R$-linear polynomial bracket map $[\cdot]_k^r : R[X] \to_R R[X]$ for a nonnegative
integer exponent $k \in \mathbb{N}$ and index shift $r \in \mathbb{N}$, sending $X^i$
($0 \le i \le r$) to $\binom{k}{r - i} X^{k - (r - i)}$ and $X^i$ ($i > r$) to $0$. -/
noncomputable def bracketNatMap (k r : ℕ) : Polynomial R →ₗ[R] Polynomial R where
  toFun P :=
    ∑ i ∈ Finset.range (r + 1),
      Polynomial.C (P.coeff i * (Nat.choose k (r - i) : R)) * Polynomial.X ^ (k - (r - i))
  map_add' P Q := by
    simp only [Polynomial.coeff_add, add_mul, map_add, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc c, map_mul, mul_assoc]

/-- Definitional expansion of `bracketNatMap`. -/
theorem bracketNatMap_def (k r : ℕ) (P : Polynomial R) :
    bracketNatMap k r P =
      ∑ i ∈ Finset.range (r + 1),
        Polynomial.C (P.coeff i * (Nat.choose k (r - i) : R)) * Polynomial.X ^ (k - (r - i)) :=
  rfl

/-- Action of `bracketMap` on a single monomial $X^i$ for $i \le r$. -/
theorem bracketMap_X_pow (k : ℤ) {r i : ℕ} (hir : i ≤ r) :
    bracketMap k r (Polynomial.X ^ i) =
      LaurentPolynomial.C ((Ring.choose k (r - i) : ℤ) : R) *
        LaurentPolynomial.T (k - ((r - i : ℕ) : ℤ)) := by
  rw [bracketMap_def, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_X_pow]
  · intro j _ hji
    simp [Polynomial.coeff_X_pow, hji]
  · intro hi
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hir)) hi

/-- Action of `bracketNatMap` on a single monomial $X^i$ for $i \le r$. -/
theorem bracketNatMap_X_pow (k : ℕ) {r i : ℕ} (hir : i ≤ r) :
    bracketNatMap k r (Polynomial.X ^ i) =
      Polynomial.C (Nat.choose k (r - i) : R) * Polynomial.X ^ (k - (r - i)) := by
  rw [bracketNatMap_def, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_X_pow]
  · intro j _ hji
    simp [Polynomial.coeff_X_pow, hji]
  · intro hi
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hir)) hi

/-- Evaluated polynomial bracket operator $[P]_k^r(a_0)$ for an integer exponent $k \in \mathbb{Z}$,
an index shift $r \in \mathbb{N}$, a polynomial $P \in R[X]$, and an invertible scalar
$a_0 \in R^\times$. Each monomial $X^i$ ($0 \le i \le r$) contributes
$\binom{k}{r - i} a_0^{k - (r - i)}$. -/
def bracketEval (k : ℤ) (r : ℕ) (P : Polynomial R) (a₀ : Rˣ) : R :=
  ∑ i ∈ Finset.range (r + 1),
    P.coeff i * ((Ring.choose k (r - i) : ℤ) : R) *
      ((a₀ ^ (k - ((r - i : ℕ) : ℤ)) : Rˣ) : R)

/-- Definitional expansion of `bracketEval`. -/
theorem bracketEval_def (k : ℤ) (r : ℕ) (P : Polynomial R) (a₀ : Rˣ) :
    bracketEval k r P a₀ =
      ∑ i ∈ Finset.range (r + 1),
        P.coeff i * ((Ring.choose k (r - i) : ℤ) : R) *
          ((a₀ ^ (k - ((r - i : ℕ) : ℤ)) : Rˣ) : R) :=
  rfl

/-- Evaluated polynomial bracket operator $[P]_k^r(a_0)$ for a nonnegative integer exponent
$k \in \mathbb{N}$ and an arbitrary ring element $a_0 \in R$ (without requiring $a_0$ to be a
unit, so $0^0 = 1$ matches the convention $X^{k-p}\binom{k}{p} = \delta_{k,p}$ at $X = 0$). -/
def bracketNatEval (k r : ℕ) (P : Polynomial R) (a₀ : R) : R :=
  ∑ i ∈ Finset.range (r + 1),
    P.coeff i * (Nat.choose k (r - i) : R) * a₀ ^ (k - (r - i))

/-- Definitional expansion of `bracketNatEval`. -/
theorem bracketNatEval_def (k r : ℕ) (P : Polynomial R) (a₀ : R) :
    bracketNatEval k r P a₀ =
      ∑ i ∈ Finset.range (r + 1),
        P.coeff i * (Nat.choose k (r - i) : R) * a₀ ^ (k - (r - i)) :=
  rfl

/-- Additivity of `bracketEval` in the polynomial argument. -/
theorem bracketEval_add (k : ℤ) (r : ℕ) (P Q : Polynomial R) (a₀ : Rˣ) :
    bracketEval k r (P + Q) a₀ = bracketEval k r P a₀ + bracketEval k r Q a₀ := by
  simp only [bracketEval_def, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

/-- Scalar-multiplication compatibility of `bracketEval` in the polynomial argument. -/
theorem bracketEval_smul (k : ℤ) (r : ℕ) (c : R) (P : Polynomial R) (a₀ : Rˣ) :
    bracketEval k r (c • P) a₀ = c * bracketEval k r P a₀ := by
  simp only [bracketEval_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Evaluation of `bracketEval` on a single monomial $X^i$ for $i \le r$. -/
theorem bracketEval_X_pow (k : ℤ) {r i : ℕ} (hir : i ≤ r) (a₀ : Rˣ) :
    bracketEval k r (Polynomial.X ^ i) a₀ =
      ((Ring.choose k (r - i) : ℤ) : R) * ((a₀ ^ (k - ((r - i : ℕ) : ℤ)) : Rˣ) : R) := by
  rw [bracketEval_def, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_X_pow]
  · intro j _ hji
    simp [Polynomial.coeff_X_pow, hji]
  · intro hi
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hir)) hi

/-- Evaluation of `bracketNatEval` on a single monomial $X^i$ for $i \le r$. -/
theorem bracketNatEval_X_pow (k : ℕ) {r i : ℕ} (hir : i ≤ r) (a₀ : R) :
    bracketNatEval k r (Polynomial.X ^ i) a₀ =
      (Nat.choose k (r - i) : R) * a₀ ^ (k - (r - i)) := by
  rw [bracketNatEval_def, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_X_pow]
  · intro j _ hji
    simp [Polynomial.coeff_X_pow, hji]
  · intro hi
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hir)) hi

/-- Evaluating the Laurent polynomial `bracketMap k r P` at a unit $a_0 \in R^\times$ coincides with
`bracketEval k r P a₀`. -/
theorem eval₂_bracketMap (k : ℤ) (r : ℕ) (P : Polynomial R) (a₀ : Rˣ) :
    LaurentPolynomial.eval₂ (RingHom.id R) a₀ (bracketMap k r P) = bracketEval k r P a₀ := by
  rw [bracketMap_def, bracketEval_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply]

/-- Evaluating the polynomial `bracketNatMap k r P` at $a_0 \in R$ coincides with
`bracketNatEval k r P a₀`. -/
theorem eval_bracketNatMap (k r : ℕ) (P : Polynomial R) (a₀ : R) :
    (bracketNatMap k r P).eval a₀ = bracketNatEval k r P a₀ := by
  change Polynomial.evalRingHom a₀ (bracketNatMap k r P) = bracketNatEval k r P a₀
  rw [bracketNatMap_def, bracketNatEval_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Convention (`main.tex` lines 171–174): for $k \le p := r - i$, evaluating
$[X^i]_k^r = \binom{k}{r - i} X^{k - (r - i)}$ at $X = 0$ yields the Kronecker delta
$\delta_{k, r - i}$. -/
theorem eval_bracketNatMap_X_pow_zero {k r i : ℕ} (hir : i ≤ r) (hkp : k ≤ r - i) :
    (bracketNatMap k r (Polynomial.X ^ i : Polynomial R)).eval 0 = if k = r - i then 1 else 0 := by
  rw [eval_bracketNatMap, bracketNatEval_X_pow k hir 0]
  split_ifs with heq
  · subst heq
    simp
  · have hlt : k < r - i := Nat.lt_of_le_of_ne hkp heq
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Compatibility between `bracketNatEval k` and `bracketEval (k : ℤ)` when $a_0$ is a unit and
$k \ge r$. -/
theorem bracketNatEval_eq_bracketEval_of_le {k r : ℕ} (hrk : r ≤ k) (P : Polynomial R)
    (a₀ : Rˣ) :
    bracketNatEval k r P (a₀ : R) = bracketEval (k : ℤ) r P a₀ := by
  rw [bracketNatEval_def, bracketEval_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : r - i ≤ k := le_trans (Nat.sub_le r i) hrk
  rw [Ring.choose_natCast, Int.cast_natCast, ← Int.ofNat_sub hsub, zpow_natCast,
    Units.val_pow_eq_pow_val]

private lemma ring_choose_neg_one (l : ℕ) : Ring.choose (-1 : ℤ) l = (-1 : ℤ) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := Ring.choose_succ_succ (-1 : ℤ) l
    simp only [neg_add_cancel, Ring.choose_zero_succ] at h
    rw [pow_succ']
    linarith [h, ih]

/-- At $k = -1$, $[P]_{-1}^r(a_0) = (-1)^r a_0^{-(r+1)} P(-a_0)$ for every polynomial $P$ of
degree at most $r$. -/
theorem bracketEval_neg_one_eq (r : ℕ) {P : Polynomial R} (hdeg : P.natDegree ≤ r) (a₀ : Rˣ) :
    bracketEval (-1) r P a₀ =
      (-1 : R) ^ r * ((a₀ ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) : R) * P.eval (-(a₀ : R)) := by
  rw [bracketEval_def, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow :
      (a₀ ^ ((-1 : ℤ) - ((r - i : ℕ) : ℤ)) : Rˣ) =
        a₀ ^ (-((r + 1 : ℕ) : ℤ)) * a₀ ^ (i : ℤ) := by
    rw [← zpow_add]
    congr 1
    have hir_z : (i : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr hir
    omega
  rw [ring_choose_neg_one, Int.cast_pow, Int.cast_neg, Int.cast_one, hpow, Units.val_mul,
    zpow_natCast, Units.val_pow_eq_pow_val]
  have hsign : (-1 : R) ^ (r - i) = (-1 : R) ^ r * (-1 : R) ^ i := by
    calc
      (-1 : R) ^ (r - i) = (-1 : R) ^ (r - i) * ((-1 : R) ^ i * (-1 : R) ^ i) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = ((-1 : R) ^ (r - i) * (-1 : R) ^ i) * (-1 : R) ^ i := by ring
      _ = (-1 : R) ^ (r - i + i) * (-1 : R) ^ i := by rw [← pow_add]
      _ = (-1 : R) ^ r * (-1 : R) ^ i := by rw [Nat.sub_add_cancel hir]
  rw [hsign, neg_eq_neg_one_mul (a₀ : R), mul_pow]
  ring

end BracketOperator

/-! ### 2. Characteristic Toeplitz-Hessenberg polynomial and $k$th powers of series -/

section PowerSeriesPowers

variable {R : Type*} [CommRing R]

/-- The $n$-th characteristic Toeplitz-Hessenberg polynomial $\mathcal{X}_n(X) \in R[X]$
associated with a sequence $a : \mathbb{N} \to R$: $\mathcal{X}_0 = 1$, and for $n \ge 1$,
$\mathcal{X}_n(X) = \det TH_n(-X, a_1, \dots, a_n)$. -/
noncomputable def charPolyTH (n : ℕ) (a : ℕ → R) : Polynomial R :=
  (Matrix.toeplitzHessenberg n fun
    | 0 => -Polynomial.X
    | m + 1 => Polynomial.C (a (m + 1))).det

/-- Definitional expansion of `charPolyTH`. -/
theorem charPolyTH_def (n : ℕ) (a : ℕ → R) :
    charPolyTH n a =
      (Matrix.toeplitzHessenberg n fun
        | 0 => -Polynomial.X
        | m + 1 => Polynomial.C (a (m + 1))).det :=
  rfl

/-- At $n = 0$, $\mathcal{X}_0(X) = 1$. -/
@[simp, grind =]
theorem charPolyTH_zero (a : ℕ → R) : charPolyTH 0 a = 1 := by
  rw [charPolyTH_def, Matrix.det_toeplitzHessenberg_zero]

/-- Explicit Trudi multinomial expansion of $\mathcal{X}_n(X)$:
$\mathcal{X}_n(X) = \sum_{M \in \mathcal{M}_n} \binom{\sum_i M_i}{M}
\bigl(\prod_i a_{i+1}^{M_i}\bigr) X^{n - \sum_i M_i}$. -/
theorem charPolyTH_eq_sum_partitionMultiplicities (n : ℕ) (a : ℕ → R) :
    charPolyTH n a =
      ∑ k ∈ Matrix.partitionMultiplicities n,
        Polynomial.C ((Nat.multinomial Finset.univ k : R) * ∏ i : Fin n, a (i.val + 1) ^ k i) *
          Polynomial.X ^ (n - ∑ i : Fin n, k i) := by
  rw [charPolyTH_def, Matrix.det_toeplitzHessenberg_eq_sum_partitionMultiplicities]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [neg_neg, map_mul, map_natCast, map_prod, map_pow]
  ring

/-- Degree bound $\deg \mathcal{X}_n(X) \le n$. -/
theorem natDegree_charPolyTH_le (n : ℕ) (a : ℕ → R) :
    (charPolyTH n a).natDegree ≤ n := by
  rw [charPolyTH_eq_sum_partitionMultiplicities]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun k _ ↦ ?_⟩
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.sub_le n _)

/-- Coefficient of $X^d$ in $\mathcal{X}_n(X)$ for $d \le n$, stratified by partition
multiplicity vectors of length $n - d$. -/
theorem coeff_charPolyTH {n d : ℕ} (hdn : d ≤ n) (a : ℕ → R) :
    (charPolyTH n a).coeff d =
      ∑ k ∈ Matrix.partitionMultiplicitiesOfSum (n - d) n,
        (Nat.multinomial Finset.univ k : R) * ∏ i : Fin n, a (i.val + 1) ^ k i := by
  have hlin : ∀ P : Polynomial R, P.coeff d = Polynomial.lcoeff R d P := fun _ ↦ rfl
  simp only [charPolyTH_eq_sum_partitionMultiplicities, hlin, map_sum]
  simp only [← hlin, Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Matrix.mem_partitionMultiplicitiesOfSum_iff,
    Matrix.mem_partitionMultiplicities_iff]
  refine ⟨fun ⟨hw, hsum⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hl⟩ ↦ ⟨hw, ?_⟩⟩
  · have hle : ∑ i : Fin n, k i ≤ n :=
      Matrix.sum_le_of_mem_partitionMultiplicities
        (Matrix.mem_partitionMultiplicities_iff.mpr hw)
    omega
  · omega

/-- Evaluating `bracketEval k n (charPolyTH n a) a₀` yields the explicit multinomial sum over
`Matrix.partitionMultiplicities n`. -/
theorem bracketEval_charPolyTH_eq_sum (k : ℤ) (n : ℕ) (a : ℕ → R) (a₀ : Rˣ) :
    bracketEval k n (charPolyTH n a) a₀ =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        ((Ring.choose k (∑ i : Fin n, M i) : ℤ) : R) * (Nat.multinomial Finset.univ M : R) *
          (∏ i : Fin n, a (i.val + 1) ^ M i) *
          ((a₀ ^ (k - ((∑ i : Fin n, M i : ℕ) : ℤ)) : Rˣ) : R) := by
  rw [bracketEval_def]
  have hstep :
      (∑ d ∈ Finset.range (n + 1),
          (charPolyTH n a).coeff d * ((Ring.choose k (n - d) : ℤ) : R) *
            ((a₀ ^ (k - ((n - d : ℕ) : ℤ)) : Rˣ) : R)) =
        ∑ d ∈ Finset.range (n + 1),
          ∑ M ∈ Matrix.partitionMultiplicitiesOfSum (n - d) n,
            ((Ring.choose k (∑ i : Fin n, M i) : ℤ) : R) *
              (Nat.multinomial Finset.univ M : R) *
              (∏ i : Fin n, a (i.val + 1) ^ M i) *
              ((a₀ ^ (k - ((∑ i : Fin n, M i : ℕ) : ℤ)) : Rˣ) : R) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [coeff_charPolyTH hdn a, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    rw [(Matrix.mem_partitionMultiplicitiesOfSum_iff.mp hM).2]
    ring
  rw [hstep, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext M
    simp only [Finset.mem_biUnion, Finset.mem_range, Matrix.mem_partitionMultiplicitiesOfSum_iff,
      Matrix.mem_partitionMultiplicities_iff]
    refine ⟨fun ⟨d, _, hw, _⟩ ↦ hw, fun hw ↦ ?_⟩
    have hle : ∑ i : Fin n, M i ≤ n :=
      Matrix.sum_le_of_mem_partitionMultiplicities
        (Matrix.mem_partitionMultiplicities_iff.mpr hw)
    exact ⟨n - ∑ i : Fin n, M i, by omega, hw, by omega⟩
  · intro d₁ hd₁ d₂ hd₂ hne
    have h₁ : d₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁)
    have h₂ : d₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₂)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro M hM₁ hM₂
    rw [Matrix.mem_partitionMultiplicitiesOfSum_iff] at hM₁ hM₂
    exact hne (by omega)

/-- Evaluating `bracketNatEval k n (charPolyTH n a) a₀` yields the explicit multinomial sum over
`Matrix.partitionMultiplicities n`. -/
theorem bracketNatEval_charPolyTH_eq_sum (k n : ℕ) (a : ℕ → R) (a₀ : R) :
    bracketNatEval k n (charPolyTH n a) a₀ =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (Nat.choose k (∑ i : Fin n, M i) : R) * (Nat.multinomial Finset.univ M : R) *
          (∏ i : Fin n, a (i.val + 1) ^ M i) * a₀ ^ (k - ∑ i : Fin n, M i) := by
  rw [bracketNatEval_def]
  have hstep :
      (∑ d ∈ Finset.range (n + 1),
          (charPolyTH n a).coeff d * (Nat.choose k (n - d) : R) * a₀ ^ (k - (n - d))) =
        ∑ d ∈ Finset.range (n + 1),
          ∑ M ∈ Matrix.partitionMultiplicitiesOfSum (n - d) n,
            (Nat.choose k (∑ i : Fin n, M i) : R) * (Nat.multinomial Finset.univ M : R) *
              (∏ i : Fin n, a (i.val + 1) ^ M i) * a₀ ^ (k - ∑ i : Fin n, M i) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [coeff_charPolyTH hdn a, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    rw [(Matrix.mem_partitionMultiplicitiesOfSum_iff.mp hM).2]
    ring
  rw [hstep, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext M
    simp only [Finset.mem_biUnion, Finset.mem_range, Matrix.mem_partitionMultiplicitiesOfSum_iff,
      Matrix.mem_partitionMultiplicities_iff]
    refine ⟨fun ⟨d, _, hw, _⟩ ↦ hw, fun hw ↦ ?_⟩
    have hle : ∑ i : Fin n, M i ≤ n :=
      Matrix.sum_le_of_mem_partitionMultiplicities
        (Matrix.mem_partitionMultiplicities_iff.mpr hw)
    exact ⟨n - ∑ i : Fin n, M i, by omega, hw, by omega⟩
  · intro d₁ hd₁ d₂ hd₂ hne
    have h₁ : d₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁)
    have h₂ : d₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₂)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro M hM₁ hM₂
    rw [Matrix.mem_partitionMultiplicitiesOfSum_iff] at hM₁ hM₂
    exact hne (by omega)

/-- If $T \in R\llbracket X \rrbracket$ has zero constant term and $n < l$, then
$[X^n](T^l) = 0$. -/
lemma coeff_pow_eq_zero_of_lt {T : R⟦X⟧} (hT : PowerSeries.constantCoeff T = 0)
    {n l : ℕ} (hnl : n < l) :
    PowerSeries.coeff n (T ^ l) = 0 := by
  have hord : (l : ℕ∞) ≤ (T ^ l).order :=
    PowerSeries.le_order_pow_of_constantCoeff_eq_zero l hT
  exact PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.mpr hnl) hord)

private lemma coeff_subst_binomialSeries (T : R⟦X⟧) (hT : PowerSeries.constantCoeff T = 0)
    (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst T (PowerSeries.binomialSeries R k)) =
      ∑ l ∈ Finset.range (n + 1),
        ((Ring.choose k l : ℤ) : R) * PowerSeries.coeff n (T ^ l) := by
  have hsub : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' hT
  rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PowerSeries.binomialSeries_coeff, smul_assoc, one_smul, zsmul_eq_mul]
  · intro l hl
    rw [Function.mem_support] at hl
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    rw [coeff_pow_eq_zero_of_lt hT (Nat.not_lt.mp hlt), smul_zero] at hl
    exact hl rfl

private lemma subst_binomialSeries_eq_zpow (T : R⟦X⟧) (hT : PowerSeries.constantCoeff T = 0)
    (u : (R⟦X⟧)ˣ) (hu : (u : R⟦X⟧) = 1 + T) (k : ℤ) :
    PowerSeries.subst T (PowerSeries.binomialSeries R k) = ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  have hsub : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' hT
  have hsubst_one : PowerSeries.subst T (1 : R⟦X⟧) = 1 := by
    calc
      PowerSeries.subst T (1 : R⟦X⟧) = PowerSeries.subst T (PowerSeries.C 1) := by rw [map_one]
      _ = PowerSeries.C 1 := PowerSeries.subst_C _
      _ = 1 := map_one _
  let φ : Multiplicative ℤ →* (R⟦X⟧)ˣ :=
    { toFun := fun m ↦
        { val := PowerSeries.subst T (PowerSeries.binomialSeries R m.toAdd)
          inv := PowerSeries.subst T (PowerSeries.binomialSeries R (-m.toAdd))
          val_inv := by
            rw [← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add, add_neg_cancel,
              PowerSeries.binomialSeries_zero, hsubst_one]
          inv_val := by
            rw [← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add, neg_add_cancel,
              PowerSeries.binomialSeries_zero, hsubst_one] }
      map_one' := by
        ext1
        change PowerSeries.subst T (PowerSeries.binomialSeries R (0 : ℤ)) = 1
        rw [PowerSeries.binomialSeries_zero, hsubst_one]
      map_mul' := fun m₁ m₂ ↦ by
        ext1
        change PowerSeries.subst T (PowerSeries.binomialSeries R (m₁.toAdd + m₂.toAdd)) =
          PowerSeries.subst T (PowerSeries.binomialSeries R m₁.toAdd) *
            PowerSeries.subst T (PowerSeries.binomialSeries R m₂.toAdd)
        rw [PowerSeries.binomialSeries_add, PowerSeries.subst_mul hsub] }
  have h1 : φ (Multiplicative.ofAdd (1 : ℤ)) = u := by
    ext1
    change PowerSeries.subst T (PowerSeries.binomialSeries R ((1 : ℕ) : ℤ)) = (u : R⟦X⟧)
    rw [PowerSeries.binomialSeries_nat, pow_one, PowerSeries.subst_add hsub,
      hsubst_one, PowerSeries.subst_X hsub, hu]
  have hk : φ (Multiplicative.ofAdd k) = u ^ k := by
    have hk_pow : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
      rw [← ofAdd_zsmul]
      simp
    rw [hk_pow, map_zpow, h1]
  exact congrArg Units.val hk

/-- Multinomial expansion of $[X^n]((S - a_0)^l)$ indexed by partition multiplicities of sum $l$
and weight $n$. -/
lemma coeff_sub_constantCoeff_pow_eq_sum (S : R⟦X⟧) (l n : ℕ) :
    PowerSeries.coeff n ((S - PowerSeries.C (PowerSeries.constantCoeff S)) ^ l) =
      ∑ M ∈ Matrix.partitionMultiplicitiesOfSum l n,
        (Nat.multinomial Finset.univ M : R) *
          ∏ i : Fin n, (PowerSeries.coeff (i.val + 1) S) ^ M i := by
  let T : R⟦X⟧ := S - PowerSeries.C (PowerSeries.constantCoeff S)
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T]
  rw [Combinatorics.coeff_pow_powerSeries_eq_sum_posCompositionsOfLength hT0 l n,
    Matrix.sum_posCompositionsOfLength_eq_sum_partitionMultiplicitiesOfSum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [T]

/-- **Theorem 1.1 (`thm1`)**: for any formal power series $S \in R\llbracket X \rrbracket$ whose
constant coefficient $a_0$ is a unit $u_0 \in R^\times$ (inducing $u \in (R\llbracket X
\rrbracket)^\times$) and any integer $k \in \mathbb{Z}$, the $n$-th coefficient of $S^k$ is
given by the bracket evaluation $[\mathcal{X}_n]_k^n(a_0)$. -/
theorem coeff_zpow_eq_bracketEval_charPolyTH (u : (R⟦X⟧)ˣ) (a₀ : Rˣ)
    (ha₀ : PowerSeries.constantCoeff (u : R⟦X⟧) = (a₀ : R)) (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      bracketEval k n (charPolyTH n fun m ↦ PowerSeries.coeff m (u : R⟦X⟧)) a₀ := by
  let S : R⟦X⟧ := (u : R⟦X⟧)
  let T : R⟦X⟧ := PowerSeries.C ((a₀⁻¹ : Rˣ) : R) * (S - PowerSeries.C (a₀ : R))
  have hT0 : PowerSeries.constantCoeff T = 0 := by
    simp [T, S, ha₀]
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hT0
  have hsubst_one : PowerSeries.subst T (1 : R⟦X⟧) = 1 := by
    calc
      PowerSeries.subst T (1 : R⟦X⟧) = PowerSeries.subst T (PowerSeries.C 1) := by rw [map_one]
      _ = PowerSeries.C 1 := PowerSeries.subst_C _
      _ = 1 := map_one _
  have h1T : 1 + T = PowerSeries.subst T (PowerSeries.binomialSeries R ((1 : ℕ) : ℤ)) := by
    rw [PowerSeries.binomialSeries_nat, pow_one, PowerSeries.subst_add hsub,
      hsubst_one, PowerSeries.subst_X hsub]
  have h1m1 : ((1 : ℕ) : ℤ) + (-1 : ℤ) = 0 := by norm_num
  have hm11 : (-1 : ℤ) + ((1 : ℕ) : ℤ) = 0 := by norm_num
  let u₁ : (R⟦X⟧)ˣ :=
    { val := 1 + T
      inv := PowerSeries.subst T (PowerSeries.binomialSeries R (-1))
      val_inv := by
        rw [h1T, ← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add, h1m1,
          PowerSeries.binomialSeries_zero, hsubst_one]
      inv_val := by
        rw [h1T, ← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add, hm11,
          PowerSeries.binomialSeries_zero, hsubst_one] }
  have hu_factor : u = Units.map (PowerSeries.C : R →+* R⟦X⟧).toMonoidHom a₀ * u₁ := by
    ext1
    change S = PowerSeries.C (a₀ : R) * (1 + T)
    simp only [T, mul_add, mul_one, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    ring
  have huz :
      ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) =
        PowerSeries.C ((a₀ ^ k : Rˣ) : R) *
          PowerSeries.subst T (PowerSeries.binomialSeries R k) := by
    rw [hu_factor, mul_zpow, Units.val_mul, ← map_zpow, Units.coe_map,
      subst_binomialSeries_eq_zpow T hT0 u₁ rfl k]
    rfl
  rw [huz, PowerSeries.coeff_C_mul, coeff_subst_binomialSeries T hT0 k n, Finset.mul_sum,
    bracketEval_def]
  refine Finset.sum_bij (fun l _ ↦ n - l) ?_ ?_ ?_ ?_
  · intro l hl
    have hln : l < n + 1 := Finset.mem_range.mp hl
    exact Finset.mem_range.mpr (by omega)
  · intro l₁ hl₁ l₂ hl₂ h
    have h₁ : l₁ < n + 1 := Finset.mem_range.mp hl₁
    have h₂ : l₂ < n + 1 := Finset.mem_range.mp hl₂
    omega
  · intro d hd
    have hdn : d < n + 1 := Finset.mem_range.mp hd
    refine ⟨n - d, Finset.mem_range.mpr (by omega), by omega⟩
  · intro l hl
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsub_nl : n - (n - l) = l := Nat.sub_sub_self hln
    have hTl :
        PowerSeries.coeff n (T ^ l) =
          ((a₀ ^ (-(l : ℤ)) : Rˣ) : R) *
            PowerSeries.coeff n ((S - PowerSeries.C (PowerSeries.constantCoeff S)) ^ l) := by
      have hT_eq : T = PowerSeries.C ((a₀⁻¹ : Rˣ) : R) *
          (S - PowerSeries.C (PowerSeries.constantCoeff S)) := by
        simp [T, S, ha₀]
      rw [hT_eq, mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
      congr 1
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, inv_zpow, ← zpow_neg]
    rw [hsub_nl, hTl, coeff_charPolyTH (Nat.sub_le n l), hsub_nl,
      coeff_sub_constantCoeff_pow_eq_sum]
    have ha_pow :
        ((a₀ ^ k : Rˣ) : R) * ((a₀ ^ (-(l : ℤ)) : Rˣ) : R) =
          ((a₀ ^ (k - (l : ℤ)) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add, sub_eq_add_neg]
    calc
      ((a₀ ^ k : Rˣ) : R) * (((Ring.choose k l : ℤ) : R) *
          (((a₀ ^ (-(l : ℤ)) : Rˣ) : R) *
            ∑ M ∈ Matrix.partitionMultiplicitiesOfSum l n,
              (Nat.multinomial Finset.univ M : R) *
                ∏ i : Fin n, (PowerSeries.coeff (i.val + 1) S) ^ M i))
        = (∑ M ∈ Matrix.partitionMultiplicitiesOfSum l n,
              (Nat.multinomial Finset.univ M : R) *
                ∏ i : Fin n, (PowerSeries.coeff (i.val + 1) S) ^ M i) *
            ((Ring.choose k l : ℤ) : R) *
            (((a₀ ^ k : Rˣ) : R) * ((a₀ ^ (-(l : ℤ)) : Rˣ) : R)) := by ring
      _ = (∑ M ∈ Matrix.partitionMultiplicitiesOfSum l n,
              (Nat.multinomial Finset.univ M : R) *
                ∏ i : Fin n, (PowerSeries.coeff (i.val + 1) S) ^ M i) *
            ((Ring.choose k l : ℤ) : R) *
            ((a₀ ^ (k - (l : ℤ)) : Rˣ) : R) := by rw [ha_pow]

/-- **Remark 1.2 (lines 211–220)**: for any formal power series $S \in R\llbracket X \rrbracket$
(with arbitrary constant coefficient $a_0$, not necessarily invertible) and any nonnegative
integer $k \in \mathbb{N}$, $[X^n](S^k) = [\mathcal{X}_n]_k^n(a_0)$. -/
theorem coeff_pow_eq_bracketNatEval_charPolyTH (S : R⟦X⟧) (k n : ℕ) :
    PowerSeries.coeff n (S ^ k) =
      bracketNatEval k n (charPolyTH n fun m ↦ PowerSeries.coeff m S)
        (PowerSeries.constantCoeff S) := by
  let a₀ : R := PowerSeries.constantCoeff S
  let T : R⟦X⟧ := S - PowerSeries.C a₀
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T, a₀]
  have hS : S = T + PowerSeries.C a₀ := by simp [T]
  have hpow_lhs : PowerSeries.coeff n (S ^ k) =
      ∑ l ∈ Finset.range (k + 1),
        PowerSeries.coeff n (T ^ l * PowerSeries.C a₀ ^ (k - l) * (Nat.choose k l : R⟦X⟧)) := by
    conv_lhs => rw [hS]
    rw [add_pow, map_sum]
  rw [hpow_lhs]
  have hterm : ∀ l ∈ Finset.range (k + 1),
      PowerSeries.coeff n (T ^ l * PowerSeries.C a₀ ^ (k - l) * (Nat.choose k l : R⟦X⟧)) =
        if l ≤ n then
          (charPolyTH n fun m ↦ PowerSeries.coeff m S).coeff (n - l) *
            (Nat.choose k l : R) * a₀ ^ (k - l)
        else 0 := by
    intro l _
    have hmul :
        T ^ l * PowerSeries.C a₀ ^ (k - l) * (Nat.choose k l : R⟦X⟧) =
          PowerSeries.C (a₀ ^ (k - l) * (Nat.choose k l : R)) * T ^ l := by
      simp only [← map_pow, ← map_natCast PowerSeries.C, map_mul]
      ring
    rw [hmul, PowerSeries.coeff_C_mul]
    split_ifs with hln
    · rw [coeff_sub_constantCoeff_pow_eq_sum S l n,
        coeff_charPolyTH (Nat.sub_le n l), Nat.sub_sub_self hln]
      ring
    · rw [coeff_pow_eq_zero_of_lt hT0 (Nat.not_le.mp hln), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, bracketNatEval_def]
  have hfilter_d :
      (∑ d ∈ Finset.range (n + 1),
          (charPolyTH n fun m ↦ PowerSeries.coeff m S).coeff d *
            (Nat.choose k (n - d) : R) * a₀ ^ (k - (n - d))) =
        ∑ d ∈ (Finset.range (n + 1)).filter (fun d ↦ n - d ≤ k),
          (charPolyTH n fun m ↦ PowerSeries.coeff m S).coeff d *
            (Nat.choose k (n - d) : R) * a₀ ^ (k - (n - d)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with hnd
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (Nat.not_le.mp hnd), Nat.cast_zero, mul_zero, zero_mul]
  rw [hfilter_d]
  refine Finset.sum_bij (fun l _ ↦ n - l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro l₁ hl₁ l₂ hl₂ h
    rw [Finset.mem_filter] at hl₁ hl₂
    omega
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    refine ⟨n - d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro l hl
    rw [Finset.mem_filter] at hl
    rw [Nat.sub_sub_self hl.2]

/-- Explicit multinomial closed form of Theorem 1.1 (`thm1`, line 201) over any commutative ring
$R$ for $k \in \mathbb{Z}$ and invertible constant term $a_0 \in R^\times$. -/
theorem coeff_zpow_eq_sum_partitionMultiplicities (u : (R⟦X⟧)ˣ) (a₀ : Rˣ)
    (ha₀ : PowerSeries.constantCoeff (u : R⟦X⟧) = (a₀ : R)) (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        ((Ring.choose k (∑ i : Fin n, M i) : ℤ) : R) * (Nat.multinomial Finset.univ M : R) *
          (∏ i : Fin n, (PowerSeries.coeff (i.val + 1) (u : R⟦X⟧)) ^ M i) *
          ((a₀ ^ (k - ((∑ i : Fin n, M i : ℕ) : ℤ)) : Rˣ) : R) := by
  rw [coeff_zpow_eq_bracketEval_charPolyTH u a₀ ha₀ k n, bracketEval_charPolyTH_eq_sum]

/-- Explicit multinomial closed form of Remark 1.2 (`main.tex` lines 211–220) over any
commutative ring $R$ for nonnegative $k \in \mathbb{N}$ and arbitrary constant term $a_0 \in R$. -/
theorem coeff_pow_eq_sum_partitionMultiplicities (S : R⟦X⟧) (k n : ℕ) :
    PowerSeries.coeff n (S ^ k) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (Nat.choose k (∑ i : Fin n, M i) : R) * (Nat.multinomial Finset.univ M : R) *
          (∏ i : Fin n, (PowerSeries.coeff (i.val + 1) S) ^ M i) *
          (PowerSeries.constantCoeff S) ^ (k - ∑ i : Fin n, M i) := by
  rw [coeff_pow_eq_bracketNatEval_charPolyTH, bracketNatEval_charPolyTH_eq_sum]

private lemma multinomial_eq_factorial_div {F : Type*} [Field F] [Algebra ℚ F]
    {n : ℕ} (M : Fin n → ℕ) :
    (Nat.multinomial Finset.univ M : F) =
      (((∑ i : Fin n, M i).factorial : F) / ∏ i : Fin n, ((M i).factorial : F)) := by
  have hnat_ne : ∀ m : ℕ, m ≠ 0 → (m : F) ≠ 0 := by
    intro m hm h0
    have hq : (algebraMap ℚ F) (m : ℚ) = 0 := by simpa using h0
    have hm0 : (m : ℚ) = 0 := (map_eq_zero (algebraMap ℚ F)).mp hq
    exact hm (Nat.cast_eq_zero.mp hm0)
  have hdenom : (∏ i : Fin n, ((M i).factorial : F)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact hnat_ne (M i).factorial (Nat.factorial_ne_zero (M i))
  have hspec :
      (∏ i : Fin n, ((M i).factorial : F)) * (Nat.multinomial Finset.univ M : F) =
        ((∑ i : Fin n, M i).factorial : F) := by
    have hnat :
        (∏ i : Fin n, (M i).factorial) * Nat.multinomial Finset.univ M =
          (∑ i : Fin n, M i).factorial :=
      Nat.multinomial_spec Finset.univ M
    push_cast [← hnat]
    rfl
  exact eq_div_of_mul_eq hdenom (by rw [mul_comm, hspec])

/-- Explicit factorial expansion of $\mathcal{X}_n(X) = \delta(-X, a_1, \dots, a_n)$
(`main.tex` line 197) over any field $F$ carrying `[Algebra ℚ F]`. -/
theorem charPolyTH_eq_sum_factorial {F : Type*} [Field F] [Algebra ℚ F] (n : ℕ) (a : ℕ → F) :
    charPolyTH n a =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        Polynomial.C
            ((((∑ i : Fin n, M i).factorial : F) * ∏ i : Fin n, a (i.val + 1) ^ M i) /
              ∏ i : Fin n, ((M i).factorial : F)) *
          Polynomial.X ^ (n - ∑ i : Fin n, M i) := by
  rw [charPolyTH_eq_sum_partitionMultiplicities]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [multinomial_eq_factorial_div M, div_mul_eq_mul_div]

/-- Explicit descending-Pochhammer / factorial form of $[\mathcal{X}_n]_k^n(a_0)$
(`main.tex` line 201) over any field $F$ carrying `[Algebra ℚ F]`. -/
theorem bracketEval_charPolyTH_eq_sum_factorial {F : Type*} [Field F] [Algebra ℚ F]
    (k : ℤ) (n : ℕ) (a : ℕ → F) (a₀ : Fˣ) :
    bracketEval k n (charPolyTH n a) a₀ =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (((descPochhammer ℤ (∑ i : Fin n, M i)).smeval k : ℤ) : F) *
          (∏ i : Fin n, a (i.val + 1) ^ M i) /
          (∏ i : Fin n, ((M i).factorial : F)) *
          ((a₀ ^ (k - ((∑ i : Fin n, M i : ℕ) : ℤ)) : Fˣ) : F) := by
  rw [bracketEval_charPolyTH_eq_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  set l : ℕ := ∑ i : Fin n, M i
  have hpoch :
      (((descPochhammer ℤ l).smeval k : ℤ) : F) =
        (l.factorial : F) * ((Ring.choose k l : ℤ) : F) := by
    have hz := Ring.descPochhammer_eq_factorial_smul_choose k l
    rw [nsmul_eq_mul] at hz
    have hcast := congrArg (Int.cast : ℤ → F) hz
    simpa [Int.cast_mul, Int.cast_natCast] using hcast
  rw [hpoch, multinomial_eq_factorial_div M]
  ring

/-- Explicit descending-Pochhammer / factorial form of Theorem 1.1 (`thm1`, line 201) over any
field $F$ carrying `[Algebra ℚ F]`. -/
theorem coeff_zpow_eq_sum_factorial {F : Type*} [Field F] [Algebra ℚ F] (u : (F⟦X⟧)ˣ) (a₀ : Fˣ)
    (ha₀ : PowerSeries.constantCoeff (u : F⟦X⟧) = (a₀ : F)) (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((u ^ k : (F⟦X⟧)ˣ) : F⟦X⟧)) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (((descPochhammer ℤ (∑ i : Fin n, M i)).smeval k : ℤ) : F) *
          (∏ i : Fin n, (PowerSeries.coeff (i.val + 1) (u : F⟦X⟧)) ^ M i) /
          (∏ i : Fin n, ((M i).factorial : F)) *
          ((a₀ ^ (k - ((∑ i : Fin n, M i : ℕ) : ℤ)) : Fˣ) : F) := by
  rw [coeff_zpow_eq_bracketEval_charPolyTH u a₀ ha₀ k n, bracketEval_charPolyTH_eq_sum_factorial]

end PowerSeriesPowers

end Papers.arxiv_2305_06072
