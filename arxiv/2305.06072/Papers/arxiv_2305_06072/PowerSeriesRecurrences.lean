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

public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.GeneralizedBernoulli
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Binomial Expansion and Differential Recurrences for Integer Powers of Formal Power Series

This module formalizes the remaining Section 1 identities of Zriaa and Mouçouf
(`arXiv:2305.06072v1`, Theorems `thm:w`, `thm:ww`, and `thm:www`):

- The finite binomial linear combinations expressing $[X^n](u^k)$ and
  $\binom{n + k}{n}[X^n](u^k)$ in terms of nonnegative powers $[X^n](u^j)$ ($0 \le j \le n$)
  for any unit formal power series $u \in (R\llbracket X \rrbracket)^\times$ with constant
  coefficient $1$ (`coeff_zpow_eq_sum_choose_mul_choose`, `choose_mul_coeff_zpow_eq_sum`).
- The formal-derivative recurrence
  $n\,\mathbf{a}_n^{(k)} = k \sum_{i=1}^n i\,a_i\,\mathbf{a}_{n-i}^{(k-1)}$
  (`nsmul_coeff_zpow_eq_sum`).
- Euler's / J.C.P. Miller's recurrence
  $(n + 1)\,a_0\,\mathbf{a}_{n+1}^{(k)} = \sum_{i=0}^n (k(i + 1) - (n - i))\,a_{i+1}\,
  \mathbf{a}_{n-i}^{(k)}$ (`nsmul_mul_coeff_zpow_succ_eq_sum`).

## Main declarations

- `Papers.arxiv_2305_06072.coeff_zpow_eq_sum_choose_mul_choose`,
  `Papers.arxiv_2305_06072.choose_mul_coeff_zpow_eq_sum`: finite binomial combinations for
  integer powers of unit-constant formal power series.
- `Papers.arxiv_2305_06072.nsmul_coeff_zpow_eq_sum`: first derivative recurrence relating $u^k$
  to $u^{k-1}$.
- `Papers.arxiv_2305_06072.nsmul_mul_coeff_zpow_succ_eq_sum`: Euler's / J.C.P. Miller
  recurrence for integer powers of invertible formal power series.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.06072v1`, Section 1):

- Theorem 1.9 (`\label{thm:w}`, lines 383–400):
  `coeff_zpow_eq_sum_choose_mul_choose`, `choose_mul_coeff_zpow_eq_sum`.
- Theorem 1.10 (`\label{thm:ww}`, lines 459–472): `nsmul_coeff_zpow_eq_sum`.
- Theorem 1.11 (`\label{thm:www}`, lines 493–506): `nsmul_mul_coeff_zpow_succ_eq_sum`.

## Formalization notes

None for Theorems `thm:w`, `thm:ww`, and `thm:www`.
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2305_06072

section BinomialCombinations

variable {R : Type*} [CommRing R]

private lemma ring_choose_neg_int (b : ℤ) (m : ℕ) :
    Ring.choose (-b) m = (-1 : ℤ) ^ m * Ring.choose (b + (m : ℤ) - 1) m := by
  have hneg1 : ((m : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, ih, pow_succ']
      ring
  have h1 := Ring.choose_neg b m
  rw [Units.smul_def, zsmul_eq_mul, hneg1] at h1
  exact h1

private lemma sum_neg_one_pow_mul_choose (a : ℤ) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), (-1 : ℤ) ^ r * Ring.choose a r =
      (-1 : ℤ) ^ m * Ring.choose (a - 1) m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : Ring.choose a (m + 1) = Ring.choose (a - 1) m + Ring.choose (a - 1) (m + 1) := by
      simpa [sub_add_cancel] using Ring.choose_succ_succ (a - 1) m
    rw [hpas, pow_succ]
    ring

private lemma signed_choose_conv (k : ℤ) {j n : ℕ} (hjn : j ≤ n) :
    ∑ i ∈ Finset.Icc j n, Ring.choose k i * (Nat.choose i j : ℤ) * (-1 : ℤ) ^ (i - j) =
      Ring.choose k j * Ring.choose ((n : ℤ) - k) (n - j) := by
  have hreindex :
      (∑ i ∈ Finset.Icc j n, Ring.choose k i * (Nat.choose i j : ℤ) * (-1 : ℤ) ^ (i - j)) =
        ∑ r ∈ Finset.range (n - j + 1),
          Ring.choose k (j + r) * (Nat.choose (j + r) j : ℤ) * (-1 : ℤ) ^ r := by
    refine Finset.sum_bij (fun i _ ↦ i - j) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro r hr
      have hrn : r ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      refine ⟨j + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left j r⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Nat.add_sub_of_le hi.1]
  rw [hreindex]
  have hterm : ∀ r ∈ Finset.range (n - j + 1),
      Ring.choose k (j + r) * (Nat.choose (j + r) j : ℤ) * (-1 : ℤ) ^ r =
        Ring.choose k j * ((-1 : ℤ) ^ r * Ring.choose (k - (j : ℤ)) r) := by
    intro r _
    have hsmul : (Nat.choose (j + r) j : ℤ) * Ring.choose k (j + r) =
        Ring.choose k j * Ring.choose (k - (j : ℤ)) r := by
      simpa [Nat.add_sub_cancel_left, zsmul_eq_mul] using
        Ring.choose_smul_choose k (show j ≤ j + r by omega)
    calc
      Ring.choose k (j + r) * (Nat.choose (j + r) j : ℤ) * (-1 : ℤ) ^ r
          = ((Nat.choose (j + r) j : ℤ) * Ring.choose k (j + r)) * (-1 : ℤ) ^ r := by ring
      _ = (Ring.choose k j * Ring.choose (k - (j : ℤ)) r) * (-1 : ℤ) ^ r := by rw [hsmul]
      _ = Ring.choose k j * ((-1 : ℤ) ^ r * Ring.choose (k - (j : ℤ)) r) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_neg_one_pow_mul_choose]
  congr 1
  have hneg := ring_choose_neg_int ((j : ℤ) + 1 - k) (n - j)
  have hsub_z : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := Int.ofNat_sub hjn
  have harg1 : -((j : ℤ) + 1 - k) = k - (j : ℤ) - 1 := by ring
  have harg2 : ((j : ℤ) + 1 - k) + ((n - j : ℕ) : ℤ) - 1 = (n : ℤ) - k := by
    rw [hsub_z]
    ring
  rw [harg1, harg2] at hneg
  rw [hneg]
  calc
    (-1 : ℤ) ^ (n - j) * ((-1 : ℤ) ^ (n - j) * Ring.choose ((n : ℤ) - k) (n - j))
        = ((-1 : ℤ) ^ (n - j) * (-1 : ℤ) ^ (n - j)) * Ring.choose ((n : ℤ) - k) (n - j) := by ring
    _ = Ring.choose ((n : ℤ) - k) (n - j) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma descPochhammer_smeval_add (k : ℤ) (n j : ℕ) :
    (descPochhammer ℤ (n + j)).smeval ((n : ℤ) + k) =
      (descPochhammer ℤ n).smeval ((n : ℤ) + k) * (descPochhammer ℤ j).smeval k := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [← Nat.add_assoc, descPochhammer_succ_right, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.smeval_mul, ih, mul_assoc]
    congr 1
    simp only [Polynomial.smeval_sub, Polynomial.smeval_add, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_one, Nat.cast_add]
    ring

private lemma choose_mul_choose_add_eq (k : ℤ) (j n : ℕ) :
    Ring.choose k j * Ring.choose ((n : ℤ) + k) n =
      Ring.choose ((n : ℤ) + k) (n + j) * (Nat.choose (n + j) n : ℤ) := by
  have hfac_n : (n.factorial : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_j : (j.factorial : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.factorial_ne_zero j)
  apply mul_left_cancel₀ hfac_n
  apply mul_left_cancel₀ hfac_j
  have h1 : (j.factorial : ℤ) * Ring.choose k j =
      (descPochhammer ℤ j).smeval k := by
    simpa [nsmul_eq_mul] using (Ring.descPochhammer_eq_factorial_smul_choose k j).symm
  have h2 : (n.factorial : ℤ) * Ring.choose ((n : ℤ) + k) n =
      (descPochhammer ℤ n).smeval ((n : ℤ) + k) := by
    simpa [nsmul_eq_mul] using
      (Ring.descPochhammer_eq_factorial_smul_choose ((n : ℤ) + k) n).symm
  have h3 : ((n + j).factorial : ℤ) * Ring.choose ((n : ℤ) + k) (n + j) =
      (descPochhammer ℤ (n + j)).smeval ((n : ℤ) + k) := by
    simpa [nsmul_eq_mul] using
      (Ring.descPochhammer_eq_factorial_smul_choose ((n : ℤ) + k) (n + j)).symm
  have h4 : (n.factorial : ℤ) * (j.factorial : ℤ) * (Nat.choose (n + j) n : ℤ) =
      ((n + j).factorial : ℤ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + j by omega)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast (by linarith : n.factorial * j.factorial * (n + j).choose n = (n + j).factorial)
  calc
    (j.factorial : ℤ) * ((n.factorial : ℤ) * (Ring.choose k j * Ring.choose ((n : ℤ) + k) n))
        = ((j.factorial : ℤ) * Ring.choose k j) *
            ((n.factorial : ℤ) * Ring.choose ((n : ℤ) + k) n) := by ring
    _ = (descPochhammer ℤ j).smeval k *
          (descPochhammer ℤ n).smeval ((n : ℤ) + k) := by rw [h1, h2]
    _ = (descPochhammer ℤ (n + j)).smeval ((n : ℤ) + k) := by
        rw [descPochhammer_smeval_add, mul_comm]
    _ = ((n + j).factorial : ℤ) * Ring.choose ((n : ℤ) + k) (n + j) := h3.symm
    _ = (j.factorial : ℤ) * ((n.factorial : ℤ) *
          (Ring.choose ((n : ℤ) + k) (n + j) * (Nat.choose (n + j) n : ℤ))) := by
        rw [← h4]; ring

private lemma coeff_subst_binomialSeries_one_sub (u : (R⟦X⟧)ˣ)
    (hu : PowerSeries.constantCoeff (u : R⟦X⟧) = 1) (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ∑ i ∈ Finset.range (n + 1),
        ((Ring.choose k i : ℤ) : R) * PowerSeries.coeff n (((u : R⟦X⟧) - 1) ^ i) := by
  let T : R⟦X⟧ := (u : R⟦X⟧) - 1
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T, hu]
  have hsub : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' hT0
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
      hsubst_one, PowerSeries.subst_X hsub]
    simp [T]
  have hk : ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) = PowerSeries.subst T (PowerSeries.binomialSeries R k) := by
    have hk_pow : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
      rw [← ofAdd_zsmul]
      simp
    have hk' : φ (Multiplicative.ofAdd k) = u ^ k := by
      rw [hk_pow, map_zpow, h1]
    exact (congrArg Units.val hk').symm
  rw [hk, PowerSeries.coeff_subst' hsub,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.binomialSeries_coeff, smul_assoc, one_smul, zsmul_eq_mul]
  · intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    have hni : n < i := Nat.not_lt.mp hlt
    have hord : (i : ℕ∞) ≤ (T ^ i).order :=
      PowerSeries.le_order_pow_of_constantCoeff_eq_zero i hT0
    rw [PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.mpr hni) hord),
      smul_zero] at hi
    exact hi rfl

/-- **Theorem 1.9 (`thm:w`, first identity, line 394)**: for any unit formal power series
$u \in (R\llbracket X \rrbracket)^\times$ with $[X^0] u = 1$, any $k \in \mathbb{Z}$, and any
$n \in \mathbb{N}$,
$[X^n](u^k) = \sum_{j=0}^n \binom{k}{j} \binom{n - k}{n - j} [X^n](u^j)$. -/
theorem coeff_zpow_eq_sum_choose_mul_choose (u : (R⟦X⟧)ˣ)
    (hu : PowerSeries.constantCoeff (u : R⟦X⟧) = 1) (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ∑ j ∈ Finset.range (n + 1),
        ((Ring.choose k j : ℤ) : R) * ((Ring.choose ((n : ℤ) - k) (n - j) : ℤ) : R) *
          PowerSeries.coeff n ((u : R⟦X⟧) ^ j) := by
  rw [coeff_subst_binomialSeries_one_sub u hu k n]
  have hexp : ∀ i ∈ Finset.range (n + 1),
      ((Ring.choose k i : ℤ) : R) * PowerSeries.coeff n (((u : R⟦X⟧) - 1) ^ i) =
        ∑ j ∈ Finset.range (i + 1),
          ((Ring.choose k i : ℤ) : R) * (Nat.choose i j : R) * (-1 : R) ^ (i - j) *
            PowerSeries.coeff n ((u : R⟦X⟧) ^ j) := by
    intro i _
    rw [sub_eq_add_neg, add_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hneg1 : (-1 : R⟦X⟧) = PowerSeries.C (-1 : R) := by rw [map_neg, map_one]
    have hmul :
        (u : R⟦X⟧) ^ j * (-1 : R⟦X⟧) ^ (i - j) * (Nat.choose i j : R⟦X⟧) =
          PowerSeries.C ((-1 : R) ^ (i - j) * (Nat.choose i j : R)) * (u : R⟦X⟧) ^ j := by
      rw [hneg1, ← map_pow, ← map_natCast PowerSeries.C, map_mul]
      ring
    rw [hmul, PowerSeries.coeff_C_mul]
    ring
  rw [Finset.sum_congr rfl hexp]
  let S := (Finset.range (n + 1)).sigma fun i ↦ Finset.range (i + 1)
  have hsigma1 :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
          ((Ring.choose k i : ℤ) : R) * (Nat.choose i j : R) * (-1 : R) ^ (i - j) *
            PowerSeries.coeff n ((u : R⟦X⟧) ^ j)) =
        ∑ p ∈ S,
          ((Ring.choose k p.1 : ℤ) : R) * (Nat.choose p.1 p.2 : R) * (-1 : R) ^ (p.1 - p.2) *
            PowerSeries.coeff n ((u : R⟦X⟧) ^ p.2) :=
    (Finset.sum_sigma (Finset.range (n + 1)) (fun i ↦ Finset.range (i + 1))
      (fun p ↦ ((Ring.choose k p.1 : ℤ) : R) * (Nat.choose p.1 p.2 : R) * (-1 : R) ^ (p.1 - p.2) *
        PowerSeries.coeff n ((u : R⟦X⟧) ^ p.2))).symm
  let S' := (Finset.range (n + 1)).sigma fun j ↦ Finset.Icc j n
  have hsigma2 :
      (∑ p ∈ S,
          ((Ring.choose k p.1 : ℤ) : R) * (Nat.choose p.1 p.2 : R) * (-1 : R) ^ (p.1 - p.2) *
            PowerSeries.coeff n ((u : R⟦X⟧) ^ p.2)) =
        ∑ q ∈ S',
          ((Ring.choose k q.2 : ℤ) : R) * (Nat.choose q.2 q.1 : R) * (-1 : R) ^ (q.2 - q.1) *
            PowerSeries.coeff n ((u : R⟦X⟧) ^ q.1) := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, S', Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
    · intro q hq
      simp only [S, S', Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨q.2, q.1⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
    · intro _ _
      rfl
  rw [hsigma1, hsigma2, Finset.sum_sigma]
  dsimp only
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_mul]
  congr 1
  have hz :
      ((∑ i ∈ Finset.Icc j n,
          Ring.choose k i * (Nat.choose i j : ℤ) * (-1 : ℤ) ^ (i - j) : ℤ) : R) =
        ((Ring.choose k j * Ring.choose ((n : ℤ) - k) (n - j) : ℤ) : R) :=
    congrArg Int.cast (signed_choose_conv k hjn)
  simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hz

/-- **Theorem 1.9 (`thm:w`, second identity, line 398)**:
$\binom{n + k}{n} [X^n](u^k) = \sum_{j=0}^n \binom{n + k}{n + j} \binom{n + j}{n}
\binom{n - k}{n - j} [X^n](u^j)$. -/
theorem choose_mul_coeff_zpow_eq_sum (u : (R⟦X⟧)ˣ)
    (hu : PowerSeries.constantCoeff (u : R⟦X⟧) = 1) (k : ℤ) (n : ℕ) :
    ((Ring.choose ((n : ℤ) + k) n : ℤ) : R) *
        PowerSeries.coeff n (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ∑ j ∈ Finset.range (n + 1),
        ((Ring.choose ((n : ℤ) + k) (n + j) : ℤ) : R) * (Nat.choose (n + j) n : R) *
          ((Ring.choose ((n : ℤ) - k) (n - j) : ℤ) : R) *
          PowerSeries.coeff n ((u : R⟦X⟧) ^ j) := by
  rw [coeff_zpow_eq_sum_choose_mul_choose u hu k n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hchoose :
      ((Ring.choose ((n : ℤ) + k) n : ℤ) : R) * ((Ring.choose k j : ℤ) : R) =
        ((Ring.choose ((n : ℤ) + k) (n + j) : ℤ) : R) * (Nat.choose (n + j) n : R) := by
    have hz := choose_mul_choose_add_eq k j n
    have hz' :
        ((Ring.choose k j * Ring.choose ((n : ℤ) + k) n : ℤ) : R) =
          ((Ring.choose ((n : ℤ) + k) (n + j) * (Nat.choose (n + j) n : ℤ) : ℤ) : R) :=
      congrArg Int.cast hz
    simpa [Int.cast_mul, Int.cast_natCast, mul_comm] using hz'
  calc
    ((Ring.choose ((n : ℤ) + k) n : ℤ) : R) *
        (((Ring.choose k j : ℤ) : R) * ((Ring.choose ((n : ℤ) - k) (n - j) : ℤ) : R) *
          PowerSeries.coeff n ((u : R⟦X⟧) ^ j))
      = (((Ring.choose ((n : ℤ) + k) n : ℤ) : R) * ((Ring.choose k j : ℤ) : R)) *
          ((Ring.choose ((n : ℤ) - k) (n - j) : ℤ) : R) *
          PowerSeries.coeff n ((u : R⟦X⟧) ^ j) := by ring
    _ = ((Ring.choose ((n : ℤ) + k) (n + j) : ℤ) : R) * (Nat.choose (n + j) n : R) *
          ((Ring.choose ((n : ℤ) - k) (n - j) : ℤ) : R) *
          PowerSeries.coeff n ((u : R⟦X⟧) ^ j) := by rw [hchoose]

end BinomialCombinations

/-! ### 2. Formal-derivative recurrences for integer powers -/

section DerivativeRecurrences

variable {R : Type*} [CommRing R]

/-- **Theorem 1.10 (`thm:ww`, lines 459–472)**: for any unit formal power series
$u \in (R\llbracket X \rrbracket)^\times$, any $k \in \mathbb{Z}$, and any $n \ge 1$,
$n \cdot [X^n](u^k) = k \cdot \sum_{i=1}^n i \cdot [X^i]u \cdot [X^{n-i}](u^{k-1})$. -/
theorem nsmul_coeff_zpow_eq_sum (u : (R⟦X⟧)ˣ) (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (n : R) * PowerSeries.coeff n (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      (k : R) * ∑ i ∈ Finset.Icc 1 n,
        (i : R) * PowerSeries.coeff i (u : R⟦X⟧) *
          PowerSeries.coeff (n - i) (((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
  have hd := congrArg (PowerSeries.coeff (n - 1)) (PowerSeries.derivative_units_zpow u k)
  have hcast_n : ((n - 1 : ℕ) : R) + 1 = (n : R) := by
    have h := congrArg (Nat.cast : ℕ → R) (show n - 1 + 1 = n by omega)
    simpa using h
  rw [PowerSeries.coeff_derivative, hcast_n, show n - 1 + 1 = n by omega,
    mul_assoc (PowerSeries.C (k : R)), PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hd
  rw [mul_comm (PowerSeries.coeff n _) _] at hd
  rw [hd]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
  · intro j hj
    have hjn : j ≤ n - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ h
    have h₁ : j₁ ≤ n - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have h₂ : j₂ ≤ n - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    dsimp only
    have hjn : j ≤ n - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n - 1 - j + 1 = n - j := by omega
    have hsub_cast : ((n - 1 - j : ℕ) : R) + 1 = ((n - j : ℕ) : R) := by
      have h := congrArg (Nat.cast : ℕ → R) hsub
      simpa using h
    rw [PowerSeries.coeff_derivative, hsub, Nat.sub_sub_self (by omega : j ≤ n)]
    calc
      PowerSeries.coeff j (((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) *
          (PowerSeries.coeff (n - j) (u : R⟦X⟧) * (((n - 1 - j : ℕ) : R) + 1))
        = PowerSeries.coeff j (((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) *
            PowerSeries.coeff (n - j) (u : R⟦X⟧) * (((n - 1 - j : ℕ) : R) + 1) := by ring
      _ = PowerSeries.coeff j (((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) *
            PowerSeries.coeff (n - j) (u : R⟦X⟧) * ((n - j : ℕ) : R) := by rw [hsub_cast]
      _ = ((n - j : ℕ) : R) * PowerSeries.coeff (n - j) (u : R⟦X⟧) *
            PowerSeries.coeff j (((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) := by ring

/-- **Theorem 1.11 (`thm:www`, Euler / J.C.P. Miller recurrence, lines 493–506)**: for any unit
formal power series $u \in (R\llbracket X \rrbracket)^\times$, any $k \in \mathbb{Z}$, and any
$n \in \mathbb{N}$,
$(n + 1) \cdot [X^0]u \cdot [X^{n+1}](u^k) = \sum_{i=0}^n (k(i + 1) - (n - i)) \cdot
[X^{i+1}]u \cdot [X^{n-i}](u^k)$. -/
theorem nsmul_mul_coeff_zpow_succ_eq_sum (u : (R⟦X⟧)ˣ) (k : ℤ) (n : ℕ) :
    ((n + 1 : ℕ) : R) * PowerSeries.constantCoeff (u : R⟦X⟧) *
        PowerSeries.coeff (n + 1) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ∑ i ∈ Finset.range (n + 1),
        ((k : R) * ((i + 1 : ℕ) : R) - ((n - i : ℕ) : R)) *
          PowerSeries.coeff (i + 1) (u : R⟦X⟧) *
          PowerSeries.coeff (n - i) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
  have hprod :
      (u : R⟦X⟧) * PowerSeries.derivative (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) =
        PowerSeries.C (k : R) * (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) *
          PowerSeries.derivative (u : R⟦X⟧)) := by
    rw [PowerSeries.derivative_units_zpow u k]
    have hu : (u : R⟦X⟧) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
        ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← Units.val_mul, mul_comm u, ← zpow_add_one, sub_add_cancel]
    calc
      (u : R⟦X⟧) * (PowerSeries.C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) *
          PowerSeries.derivative (u : R⟦X⟧))
          = PowerSeries.C (k : R) *
              (((u : R⟦X⟧) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) *
              PowerSeries.derivative (u : R⟦X⟧)) := by ring
      _ = PowerSeries.C (k : R) * (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) *
            PowerSeries.derivative (u : R⟦X⟧)) := by rw [hu]
  have hc := congrArg (PowerSeries.coeff n) hprod
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ'] at hc
  simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_derivative] at hc
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  dsimp only at hc
  have hshift :
      (∑ j ∈ Finset.range n,
          PowerSeries.coeff (j + 1) (u : R⟦X⟧) *
            (PowerSeries.coeff (n - (j + 1) + 1) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) *
              (((n - (j + 1) : ℕ) : R) + 1))) =
        ∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff (i + 1) (u : R⟦X⟧) * ((n - i : ℕ) : R) *
            PowerSeries.coeff (n - i) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
    rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
    have htop :
        PowerSeries.coeff (n + 1) (u : R⟦X⟧) * ((n - n : ℕ) : R) *
          PowerSeries.coeff (n - n) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) = 0 := by
      simp
    rw [htop, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hsub : n - (j + 1) + 1 = n - j := by omega
    have hsub_cast : ((n - (j + 1) : ℕ) : R) + 1 = ((n - j : ℕ) : R) := by
      have h := congrArg (Nat.cast : ℕ → R) hsub
      simpa using h
    rw [hsub, hsub_cast]
    ring
  have hRHS_eq :
      (k : R) * ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) *
            PowerSeries.coeff (n - j) (PowerSeries.derivative (u : R⟦X⟧)) =
        ∑ i ∈ Finset.range (n + 1),
          (k : R) * ((i + 1 : ℕ) : R) * PowerSeries.coeff (i + 1) (u : R⟦X⟧) *
            PowerSeries.coeff (n - i) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjn : j < n + 1 := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      have h₁ : j₁ < n + 1 := Finset.mem_range.mp hj₁
      have h₂ : j₂ < n + 1 := Finset.mem_range.mp hj₂
      omega
    · intro i hi
      have hin : i < n + 1 := Finset.mem_range.mp hi
      refine ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [PowerSeries.coeff_derivative, Nat.sub_sub_self hjn]
      push_cast
      ring
  rw [hshift, hRHS_eq] at hc
  calc
    ((n + 1 : ℕ) : R) * PowerSeries.constantCoeff (u : R⟦X⟧) *
        PowerSeries.coeff (n + 1) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧))
      = PowerSeries.constantCoeff (u : R⟦X⟧) *
          (((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧))) := by
        ring
    _ = ∑ i ∈ Finset.range (n + 1),
          (k : R) * ((i + 1 : ℕ) : R) * PowerSeries.coeff (i + 1) (u : R⟦X⟧) *
            PowerSeries.coeff (n - i) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) -
          ∑ i ∈ Finset.range (n + 1),
            PowerSeries.coeff (i + 1) (u : R⟦X⟧) * ((n - i : ℕ) : R) *
              PowerSeries.coeff (n - i) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
        rw [Nat.cast_add, Nat.cast_one]
        linear_combination hc
    _ = ∑ i ∈ Finset.range (n + 1),
          ((k : R) * ((i + 1 : ℕ) : R) - ((n - i : ℕ) : R)) *
            PowerSeries.coeff (i + 1) (u : R⟦X⟧) *
            PowerSeries.coeff (n - i) (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

end DerivativeRecurrences

end Papers.arxiv_2305_06072
