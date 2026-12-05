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
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneralizedBernoulli
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2305_06072.PowerSeriesInversion

import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Closed-Form Multinomial and Determinantal Expressions for Bernoulli and Stirling Numbers

This module formalizes Sections 2.1–2.2 (Theorems 2.1–2.8) of Zriaa and Mouçouf
(`arXiv:2305.06072v1`), applying the formal power series power and inversion formulas of Section 1
to the classical Bernoulli numbers $B_n$, the generalized (Nörlund) Bernoulli numbers $B_n^{(m)}$,
and the Stirling numbers of the second kind $S(n, k)$ (`Nat.stirlingSecond n k`).

## Main declarations

- `Papers.arxiv_2305_06072.bernoulli_eq_factorial_mul_sum_partitionMultiplicities`,
  `Papers.arxiv_2305_06072.bernoulli_eq_det_lowerToeplitzHessenberg`: closed-form multinomial
  and Toeplitz-Hessenberg determinantal expressions for $B_n$ (Theorem 2.1).
- `Papers.arxiv_2305_06072.one_div_factorial_succ_eq_sum_partitionMultiplicities`,
  `Papers.arxiv_2305_06072.neg_one_pow_div_factorial_succ_eq_det_lowerToeplitzHessenberg`:
  dual expressions for $\frac{1}{(n+1)!}$ in terms of $B_1, \dots, B_n$ (Theorem 2.2).
- `Papers.arxiv_2305_06072.generalized_div_factorial_eq_sum_choose_add_sub_one`,
  `Papers.arxiv_2305_06072.generalized_div_factorial_eq_sum_choose_bernoulli`,
  `Papers.arxiv_2305_06072.neg_one_pow_mul_generalized_div_factorial_eq_det`,
  `Papers.arxiv_2305_06072.generalized_div_factorial_eq_sum_generalized_neg`: closed-form
  multinomial and determinantal formulas for $B_n^{(m)}$ (Theorems 2.3–2.5).
- `Papers.arxiv_2305_06072.stirlingSecond_eq_factorial_mul_sum`,
  `Papers.arxiv_2305_06072.stirlingSecond_succ_succ_eq_sum`,
  `Papers.arxiv_2305_06072.sum_choose_mul_generalized_mul_stirlingSecond_eq_zero`,
  `Papers.arxiv_2305_06072.sum_choose_mul_bernoulli_eq_zero`,
  `Papers.arxiv_2305_06072.choose_mul_generalized_neg_eq_stirlingSecond_paper`,
  `Papers.arxiv_2305_06072.sum_choose_mul_choose_mul_generalized_eq_zero`: Stirling number
  identities and orthogonality relations with $B_n^{(k)}$ (Theorems 2.6–2.8).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.06072v1`, Section 2):

- Theorem 2.1 (lines 593–610): `bernoulli_eq_factorial_mul_sum_partitionMultiplicities`,
  `bernoulli_eq_det_lowerToeplitzHessenberg`.
- Theorem 2.2 (lines 617–635): `one_div_factorial_succ_eq_sum_partitionMultiplicities`,
  `neg_one_pow_div_factorial_succ_eq_det_lowerToeplitzHessenberg`.
- Theorem 2.3 (lines 644–650): `generalized_div_factorial_eq_sum_choose_add_sub_one`.
- Theorem 2.4 (lines 659–664): `generalized_div_factorial_eq_sum_choose_bernoulli`.
- Theorem 2.5 (lines 677–696): `neg_one_pow_mul_generalized_div_factorial_eq_det`,
  `generalized_div_factorial_eq_sum_generalized_neg`.
- Theorem 2.6 (lines 714–723): `stirlingSecond_eq_factorial_mul_sum`,
  `stirlingSecond_succ_succ_eq_sum`.
- Theorem 2.7 (`\label{thm: kkk}`, lines 740–749):
  `sum_choose_mul_generalized_mul_stirlingSecond_eq_zero`, `sum_choose_mul_bernoulli_eq_zero`.
- Theorem 2.8 (lines 766–775): `choose_mul_generalized_neg_eq_stirlingSecond_paper`,
  `sum_choose_mul_choose_mul_generalized_eq_zero`.

## Formalization notes

None for Theorems 2.1–2.8 (see `BernoulliRecurrences.lean` for Theorems 2.9 and 2.11).
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2305_06072

/-! ### 1. Closed forms and determinants for classical and generalized Bernoulli numbers -/

private lemma multinomial_rat_eq_factorial_div {n : ℕ} (M : Fin n → ℕ) :
    (Nat.multinomial Finset.univ M : ℚ) =
      (((∑ i : Fin n, M i).factorial : ℚ) / (∏ i : Fin n, ((M i).factorial : ℚ))) := by
  have hdenom : (∏ i : Fin n, ((M i).factorial : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M i))
  have hspec :
      (∏ i : Fin n, ((M i).factorial : ℚ)) * (Nat.multinomial Finset.univ M : ℚ) =
        ((∑ i : Fin n, M i).factorial : ℚ) := by
    have hnat := Nat.multinomial_spec Finset.univ M
    push_cast [← hnat]
    rfl
  exact eq_div_of_mul_eq hdenom (by rw [mul_comm, hspec])

/-- **Theorem 2.1 (first formula, line 596)**: explicit multinomial/factorial representation of the
classical Bernoulli numbers $B_n$ for every $n \in \mathbb{N}$:
$B_n = n! \sum_{M \in \mathcal{M}_n} \frac{(\sum_i M_i)!}{\prod_i M_i!}
\prod_{i=0}^{n-1} \bigl(-\frac{1}{(i+2)!}\bigr)^{M_i}$. -/
theorem bernoulli_eq_factorial_mul_sum_partitionMultiplicities (n : ℕ) :
    bernoulli n =
      (n.factorial : ℚ) *
        ∑ M ∈ Matrix.partitionMultiplicities n,
          (((∑ i : Fin n, M i).factorial : ℚ) / (∏ i : Fin n, ((M i).factorial : ℚ))) *
            ∏ i : Fin n, (-1 / (((i.val + 2).factorial : ℚ))) ^ M i := by
  have hu0 : PowerSeries.constantCoeff ((Bernoulli.expDivXUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
      ((1 : ℚˣ) : ℚ) := by
    simp
  have hinv := coeff_inv_eq_sum_partitionMultiplicities (Bernoulli.expDivXUnit ℚ) 1 hu0 n
  rw [Bernoulli.inv_expDivXUnit, PowerSeries.val_bernoulliPowerSeriesUnit] at hinv
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hb : PowerSeries.coeff n (bernoulliPowerSeries ℚ) = bernoulli n / (n.factorial : ℚ) := by
    simp [bernoulliPowerSeries]
  rw [hb, div_eq_iff hfac] at hinv
  rw [hinv, mul_comm _ (n.factorial : ℚ)]
  congr 1
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [multinomial_rat_eq_factorial_div M, one_zpow, Units.val_one, mul_one]
  have hprod :
      (∏ i : Fin n,
          (PowerSeries.coeff (i.val + 1) ((Bernoulli.expDivXUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) ^ M i) =
        (-1 : ℚ) ^ (∑ i : Fin n, M i) *
          ∏ i : Fin n, (-1 / (((i.val + 2).factorial : ℚ))) ^ M i := by
    simp only [Bernoulli.val_expDivXUnit, Bernoulli.coeff_expDivX, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hitem : ∀ i : Fin n,
        (1 / (((i.val + 1 + 1).factorial : ℚ))) ^ M i =
          (-1 : ℚ) ^ M i * (-1 / (((i.val + 2).factorial : ℚ))) ^ M i := by
      intro i
      rw [← mul_pow]
      congr 1
      ring
    simp_rw [hitem, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  calc
    (((∑ i : Fin n, M i).factorial : ℚ) / (∏ i : Fin n, ((M i).factorial : ℚ))) *
        (-1 : ℚ) ^ (∑ i : Fin n, M i) *
        ((-1 : ℚ) ^ (∑ i : Fin n, M i) *
          ∏ i : Fin n, (-1 / (((i.val + 2).factorial : ℚ))) ^ M i)
      = (((∑ i : Fin n, M i).factorial : ℚ) / (∏ i : Fin n, ((M i).factorial : ℚ))) *
          ((-1 : ℚ) ^ (∑ i : Fin n, M i) * (-1 : ℚ) ^ (∑ i : Fin n, M i)) *
          ∏ i : Fin n, (-1 / (((i.val + 2).factorial : ℚ))) ^ M i := by ring
    _ = (((∑ i : Fin n, M i).factorial : ℚ) / (∏ i : Fin n, ((M i).factorial : ℚ))) *
          ∏ i : Fin n, (-1 / (((i.val + 2).factorial : ℚ))) ^ M i := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **Theorem 2.1 (determinant formula, line 600)**: for every $n \in \mathbb{N}$,
$B_n = (-1)^n n! \det TH_n\bigl(1, \frac{1}{2!}, \dots, \frac{1}{(n+1)!}\bigr)$. -/
theorem bernoulli_eq_det_lowerToeplitzHessenberg (n : ℕ) :
    bernoulli n =
      (-1 : ℚ) ^ n * (n.factorial : ℚ) *
        (Matrix.lowerToeplitzHessenberg n fun m ↦ 1 / ((m + 1).factorial : ℚ)).det := by
  have hu0 : PowerSeries.constantCoeff ((Bernoulli.expDivXUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) = 1 := by
    simp
  have hinv := coeff_inv_one_eq_det_lowerToeplitzHessenberg (Bernoulli.expDivXUnit ℚ) hu0 n
  rw [Bernoulli.inv_expDivXUnit, PowerSeries.val_bernoulliPowerSeriesUnit] at hinv
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hb : PowerSeries.coeff n (bernoulliPowerSeries ℚ) = bernoulli n / (n.factorial : ℚ) := by
    simp [bernoulliPowerSeries]
  rw [hb, div_eq_iff hfac] at hinv
  have hseq :
      (fun m ↦ PowerSeries.coeff m ((Bernoulli.expDivXUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) =
        (fun m ↦ 1 / ((m + 1).factorial : ℚ)) := by
    ext m
    simp
  rw [hinv, hseq]
  ring

/-- **Theorem 2.2 (first formula, line 620)**: for every $n \ge 1$ (and in fact all $n \in
\mathbb{N}$),
$\frac{1}{(n+1)!} = \sum_{M \in \mathcal{M}_n} \binom{\sum_i M_i}{M} (-1)^{\sum_i M_i}
\prod_{i=0}^{n-1} \bigl(\frac{B_{i+1}}{(i+1)!}\bigr)^{M_i}$. -/
theorem one_div_factorial_succ_eq_sum_partitionMultiplicities {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n + 1).factorial : ℚ) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (Nat.multinomial Finset.univ M : ℚ) * (-1 : ℚ) ^ (∑ i : Fin n, M i) *
          ∏ i : Fin n, (bernoulli (i.val + 1) / (((i.val + 1).factorial : ℚ))) ^ M i := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hu0 : PowerSeries.constantCoeff ((PowerSeries.bernoulliPowerSeriesUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
      ((1 : ℚˣ) : ℚ) := by
    rw [PowerSeries.val_bernoulliPowerSeriesUnit, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [bernoulliPowerSeries]
  have hinv :=
    coeff_inv_eq_sum_partitionMultiplicities (PowerSeries.bernoulliPowerSeriesUnit ℚ) 1 hu0 (n' + 1)
  rw [Bernoulli.inv_bernoulliPowerSeriesUnit, Bernoulli.val_expDivXUnit, Bernoulli.coeff_expDivX,
    Algebra.algebraMap_self, RingHom.id_apply] at hinv
  rw [hinv]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [one_zpow, Units.val_one, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [bernoulliPowerSeries]

/-- **Theorem 2.2 (determinant formula, line 625)**: for every $n \ge 1$,
$\frac{(-1)^n}{(n+1)!} = \det TH_n\bigl(1, \frac{B_1}{1!}, \dots, \frac{B_n}{n!}\bigr)$. -/
theorem neg_one_pow_div_factorial_succ_eq_det_lowerToeplitzHessenberg {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℚ) ^ n / ((n + 1).factorial : ℚ) =
      (Matrix.lowerToeplitzHessenberg n fun m ↦ bernoulli m / (m.factorial : ℚ)).det := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hu0 : PowerSeries.constantCoeff ((PowerSeries.bernoulliPowerSeriesUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
      1 := by
    rw [PowerSeries.val_bernoulliPowerSeriesUnit, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [bernoulliPowerSeries]
  have hinv := coeff_inv_one_eq_det_lowerToeplitzHessenberg
    (PowerSeries.bernoulliPowerSeriesUnit ℚ) hu0 (n' + 1)
  rw [Bernoulli.inv_bernoulliPowerSeriesUnit, Bernoulli.val_expDivXUnit, Bernoulli.coeff_expDivX,
    Algebra.algebraMap_self, RingHom.id_apply] at hinv
  have hseq :
      (fun m ↦
          PowerSeries.coeff m ((PowerSeries.bernoulliPowerSeriesUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) =
        (fun m ↦ bernoulli m / (m.factorial : ℚ)) := by
    ext m
    simp [bernoulliPowerSeries]
  rw [hseq] at hinv
  calc
    (-1 : ℚ) ^ (n' + 1) / ((n' + 1 + 1).factorial : ℚ) =
        (-1 : ℚ) ^ (n' + 1) * (1 / ((n' + 1 + 1).factorial : ℚ)) := by ring
    _ = (-1 : ℚ) ^ (n' + 1) * ((-1 : ℚ) ^ (n' + 1) *
          (Matrix.lowerToeplitzHessenberg (n' + 1) fun m ↦
            bernoulli m / (m.factorial : ℚ)).det) := by
        rw [hinv]
    _ = ((-1 : ℚ) ^ (n' + 1) * (-1 : ℚ) ^ (n' + 1)) *
          (Matrix.lowerToeplitzHessenberg (n' + 1) fun m ↦
            bernoulli m / (m.factorial : ℚ)).det := by
        ring
    _ = (Matrix.lowerToeplitzHessenberg (n' + 1) fun m ↦
          bernoulli m / (m.factorial : ℚ)).det := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma ring_choose_neg_int_rat (b : ℤ) (r : ℕ) :
    Ring.choose (-b) r = (-1 : ℤ) ^ r * Ring.choose (b + (r : ℤ) - 1) r := by
  have hneg1 : ((r : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, ih, pow_succ']
      ring
  have h1 := Ring.choose_neg b r
  rw [Units.smul_def, zsmul_eq_mul, hneg1] at h1
  exact h1

/-- **Theorem 2.3 (line 647)**: for every integer $m \in \mathbb{Z}$ and $n \in \mathbb{N}$,
$\frac{1}{n!} B_n^{(m)} = \sum_{M \in \mathcal{M}_n} (-1)^l \binom{m + l - 1}{l}
\frac{l!}{\prod_{i=0}^{n-1} M_i!} \prod_{i=0}^{n-1} \bigl(\frac{1}{(i+2)!}\bigr)^{M_i}$
where $l = \sum_{i=0}^{n-1} M_i$. -/
theorem generalized_div_factorial_eq_sum_choose_add_sub_one (m : ℤ) (n : ℕ) :
    Bernoulli.generalized m n / (n.factorial : ℚ) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (-1 : ℚ) ^ (∑ i : Fin n, M i) *
          ((Ring.choose (m + ((∑ i : Fin n, M i : ℕ) : ℤ) - 1) (∑ i : Fin n, M i) : ℤ) : ℚ) *
          (((∑ i : Fin n, M i).factorial : ℚ) / (∏ i : Fin n, ((M i).factorial : ℚ))) *
          ∏ i : Fin n, (1 / (((i.val + 2).factorial : ℚ))) ^ M i := by
  have hu0 : PowerSeries.constantCoeff ((Bernoulli.expDivXUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
      ((1 : ℚˣ) : ℚ) := by
    simp
  have hz := coeff_zpow_eq_sum_partitionMultiplicities (Bernoulli.expDivXUnit ℚ) 1 hu0 (-m) n
  rw [Bernoulli.coeff_expDivXUnit_neg_zpow, Algebra.algebraMap_self, RingHom.id_apply] at hz
  rw [hz]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  set l : ℕ := ∑ i : Fin n, M i
  have hneg : ((Ring.choose (-m) l : ℤ) : ℚ) =
      (-1 : ℚ) ^ l * ((Ring.choose (m + (l : ℤ) - 1) l : ℤ) : ℚ) := by
    have hcast := congrArg (Int.cast : ℤ → ℚ) (ring_choose_neg_int_rat m l)
    simpa [Int.cast_mul, Int.cast_pow] using hcast
  rw [hneg, multinomial_rat_eq_factorial_div M, one_zpow, Units.val_one, mul_one]
  have hprod :
      (∏ i : Fin n,
          (PowerSeries.coeff (i.val + 1) ((Bernoulli.expDivXUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) ^ M i) =
        ∏ i : Fin n, (1 / (((i.val + 2).factorial : ℚ))) ^ M i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [hprod]

/-- **Theorem 2.4 (line 662)**: for every integer $m \in \mathbb{Z}$ and $n \in \mathbb{N}$,
$\frac{1}{n!} B_n^{(m)} = \sum_{M \in \mathcal{M}_n} \binom{m}{l}
\frac{l!}{\prod_{i=0}^{n-1} M_i!} \prod_{i=0}^{n-1} \bigl(\frac{B_{i+1}}{(i+1)!}\bigr)^{M_i}$
where $l = \sum_{i=0}^{n-1} M_i$. -/
theorem generalized_div_factorial_eq_sum_choose_bernoulli (m : ℤ) (n : ℕ) :
    Bernoulli.generalized m n / (n.factorial : ℚ) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        ((Ring.choose m (∑ i : Fin n, M i) : ℤ) : ℚ) *
          (((∑ i : Fin n, M i).factorial : ℚ) / (∏ i : Fin n, ((M i).factorial : ℚ))) *
          ∏ i : Fin n, (bernoulli (i.val + 1) / (((i.val + 1).factorial : ℚ))) ^ M i := by
  have hu0 : PowerSeries.constantCoeff ((PowerSeries.bernoulliPowerSeriesUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
      ((1 : ℚˣ) : ℚ) := by
    rw [PowerSeries.val_bernoulliPowerSeriesUnit, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [bernoulliPowerSeries]
  have hz :=
    coeff_zpow_eq_sum_partitionMultiplicities (PowerSeries.bernoulliPowerSeriesUnit ℚ) 1 hu0 m n
  rw [Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
    RingHom.id_apply] at hz
  rw [hz]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [multinomial_rat_eq_factorial_div M, one_zpow, Units.val_one, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [bernoulliPowerSeries]

/-- **Theorem 2.5 (determinant formula, line 680)**: for positive integers $n, m \ge 1$ (and in
fact all $m, n \in \mathbb{N}$),
$\frac{(-1)^n}{n!} B_n^{(m)} = \det TH_n\bigl(1, \frac{B_1^{(-m)}}{1!}, \dots,
\frac{B_n^{(-m)}}{n!}\bigr)$. -/
theorem neg_one_pow_mul_generalized_div_factorial_eq_det {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (-1 : ℚ) ^ n / (n.factorial : ℚ) * Bernoulli.generalized (m : ℤ) n =
      (Matrix.lowerToeplitzHessenberg n fun j ↦
        Bernoulli.generalized (-(m : ℤ)) j / (j.factorial : ℚ)).det := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let u : (ℚ⟦X⟧)ˣ := PowerSeries.bernoulliPowerSeriesUnit ℚ ^ (-((m' + 1 : ℕ) : ℤ))
  have hu0 : PowerSeries.constantCoeff (u : ℚ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow]
    simp
  have hinv := coeff_inv_one_eq_det_lowerToeplitzHessenberg u hu0 (n' + 1)
  have hu_inv : u⁻¹ = PowerSeries.bernoulliPowerSeriesUnit ℚ ^ ((m' + 1 : ℕ) : ℤ) := by
    simp [u]
  rw [hu_inv, Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
    RingHom.id_apply] at hinv
  have hseq :
      (fun j ↦ PowerSeries.coeff j (u : ℚ⟦X⟧)) =
        (fun j ↦ Bernoulli.generalized (-((m' + 1 : ℕ) : ℤ)) j / (j.factorial : ℚ)) := by
    ext j
    rw [Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hseq] at hinv
  calc
    (-1 : ℚ) ^ (n' + 1) / ((n' + 1).factorial : ℚ) *
        Bernoulli.generalized ((m' + 1 : ℕ) : ℤ) (n' + 1)
        = (-1 : ℚ) ^ (n' + 1) *
            (Bernoulli.generalized ((m' + 1 : ℕ) : ℤ) (n' + 1) /
              ((n' + 1).factorial : ℚ)) := by ring
    _ = (-1 : ℚ) ^ (n' + 1) * ((-1 : ℚ) ^ (n' + 1) *
          (Matrix.lowerToeplitzHessenberg (n' + 1) fun j ↦
            Bernoulli.generalized (-((m' + 1 : ℕ) : ℤ)) j / (j.factorial : ℚ)).det) := by
        rw [hinv]
    _ = ((-1 : ℚ) ^ (n' + 1) * (-1 : ℚ) ^ (n' + 1)) *
          (Matrix.lowerToeplitzHessenberg (n' + 1) fun j ↦
            Bernoulli.generalized (-((m' + 1 : ℕ) : ℤ)) j / (j.factorial : ℚ)).det := by ring
    _ = (Matrix.lowerToeplitzHessenberg (n' + 1) fun j ↦
          Bernoulli.generalized (-((m' + 1 : ℕ) : ℤ)) j / (j.factorial : ℚ)).det := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Theorem 2.5 (multinomial formula, line 693)**:
$\frac{1}{n!} B_n^{(m)} = \sum_{M \in \mathcal{M}_n} (-1)^l
\frac{l!}{\prod_{i=0}^{n-1} M_i!} \prod_{i=0}^{n-1}
\bigl(\frac{B_{i+1}^{(-m)}}{(i+1)!}\bigr)^{M_i}$ where $l = \sum_{i=0}^{n-1} M_i$. -/
theorem generalized_div_factorial_eq_sum_generalized_neg {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Bernoulli.generalized (m : ℤ) n / (n.factorial : ℚ) =
      ∑ M ∈ Matrix.partitionMultiplicities n,
        (-1 : ℚ) ^ (∑ i : Fin n, M i) *
          (((∑ i : Fin n, M i).factorial : ℚ) / (∏ i : Fin n, ((M i).factorial : ℚ))) *
          ∏ i : Fin n,
            (Bernoulli.generalized (-(m : ℤ)) (i.val + 1) /
              (((i.val + 1).factorial : ℚ))) ^ M i := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let u : (ℚ⟦X⟧)ˣ := PowerSeries.bernoulliPowerSeriesUnit ℚ ^ (-((m' + 1 : ℕ) : ℤ))
  have hu0 : PowerSeries.constantCoeff (u : ℚ⟦X⟧) = ((1 : ℚˣ) : ℚ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow]
    simp
  have hinv := coeff_inv_eq_sum_partitionMultiplicities u 1 hu0 (n' + 1)
  have hu_inv : u⁻¹ = PowerSeries.bernoulliPowerSeriesUnit ℚ ^ ((m' + 1 : ℕ) : ℤ) := by
    simp [u]
  rw [hu_inv, Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
    RingHom.id_apply] at hinv
  rw [hinv]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [multinomial_rat_eq_factorial_div M, one_zpow, Units.val_one, mul_one]
  have hprod :
      (∏ i : Fin (n' + 1), (PowerSeries.coeff (i.val + 1) (u : ℚ⟦X⟧)) ^ M i) =
        ∏ i : Fin (n' + 1),
          (Bernoulli.generalized (-((m' + 1 : ℕ) : ℤ)) (i.val + 1) /
            (((i.val + 1).factorial : ℚ))) ^ M i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hprod]
  ring

/-! ### 2. Stirling numbers of the second kind and orthogonality identities -/

/-- **Theorem 2.6 (first identity, line 717)**: for $n \ge k \ge 1$,
$S(n, k) = \sum_{M \in \mathcal{M}_{k, n}} \frac{n!}{\prod_{i=0}^{n-1} M_i!}
\prod_{i=0}^{n-1} \bigl(\frac{1}{(i+1)!}\bigr)^{M_i}$. -/
theorem stirlingSecond_eq_factorial_mul_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.stirlingSecond n k : ℚ) =
      ∑ M ∈ Matrix.partitionMultiplicitiesOfSum k n,
        ((n.factorial : ℚ) / (∏ i : Fin n, ((M i).factorial : ℚ))) *
          ∏ i : Fin n, (1 / (((i.val + 1).factorial : ℚ))) ^ M i := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  let S : ℚ⟦X⟧ := PowerSeries.exp ℚ - 1
  have hS0 : PowerSeries.constantCoeff S = 0 := by simp [S]
  have hS_coeff : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff m S = 1 / (m.factorial : ℚ) := by
    intro m hm
    simp [S, PowerSeries.coeff_exp, show m ≠ 0 by omega]
  have hpow := coeff_pow_eq_bracketNatEval_charPolyTH S (k' + 1) (k' + 1 + d)
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
    bracketNatEval_charPolyTH_eq_sum, hS0] at hpow
  have hfac_n : ((k' + 1 + d).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k' + 1 + d))
  have hfac_k : ((k' + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k' + 1))
  have hfilter :
      (∑ M ∈ Matrix.partitionMultiplicities (k' + 1 + d),
          (Nat.choose (k' + 1) (∑ i : Fin (k' + 1 + d), M i) : ℚ) *
            (Nat.multinomial Finset.univ M : ℚ) *
            (∏ i : Fin (k' + 1 + d), (PowerSeries.coeff (i.val + 1) S) ^ M i) *
            (0 : ℚ) ^ (k' + 1 - ∑ i : Fin (k' + 1 + d), M i)) =
        ∑ M ∈ Matrix.partitionMultiplicitiesOfSum (k' + 1) (k' + 1 + d),
          (Nat.multinomial Finset.univ M : ℚ) *
            ∏ i : Fin (k' + 1 + d), (1 / (((i.val + 1).factorial : ℚ))) ^ M i := by
    rw [Matrix.partitionMultiplicitiesOfSum_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs with hl
    · rw [hl, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hS_coeff (i.val + 1) (by omega)]
    · by_cases hlt : k' + 1 < ∑ i : Fin (k' + 1 + d), M i
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
      · have hpos : 0 < k' + 1 - ∑ i : Fin (k' + 1 + d), M i := by omega
        rw [zero_pow (by omega), mul_zero]
  rw [hfilter] at hpow
  have hst : (Nat.stirlingSecond (k' + 1 + d) (k' + 1) : ℚ) =
      (((k' + 1 + d).factorial : ℚ) / ((k' + 1).factorial : ℚ)) *
        ∑ M ∈ Matrix.partitionMultiplicitiesOfSum (k' + 1) (k' + 1 + d),
          (Nat.multinomial Finset.univ M : ℚ) *
            ∏ i : Fin (k' + 1 + d), (1 / (((i.val + 1).factorial : ℚ))) ^ M i := by
    have hmul := congrArg (· * (((k' + 1 + d).factorial : ℚ) / ((k' + 1).factorial : ℚ))) hpow
    field_simp [hfac_n, hfac_k] at hmul ⊢
    linarith
  rw [hst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hl : ∑ i : Fin (k' + 1 + d), M i = k' + 1 :=
    (Matrix.mem_partitionMultiplicitiesOfSum_iff.mp hM).2
  rw [multinomial_rat_eq_factorial_div M, hl]
  field_simp [hfac_k]

/-- **Theorem 2.6 (second identity, line 721)**:
$S(n + 1, k + 1) = \frac{1}{k + 1} \sum_{i=1}^{n + 1 - k} \binom{n + 1}{i} S(n + 1 - i, k)$. -/
theorem stirlingSecond_succ_succ_eq_sum (n k : ℕ) :
    (Nat.stirlingSecond (n + 1) (k + 1) : ℚ) =
      (1 / ((k + 1 : ℕ) : ℚ)) *
        ∑ i ∈ Finset.Icc 1 (n + 1 - k),
          ((n + 1).choose i : ℚ) * (Nat.stirlingSecond (n + 1 - i) k : ℚ) := by
  have hps :
      ((k + 1).factorial : ℚ) • PowerSeries.stirlingSecondPow ℚ (k + 1) =
        (PowerSeries.exp ℚ - 1) * (((k.factorial : ℚ)) • PowerSeries.stirlingSecondPow ℚ k) := by
    rw [← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      ← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, pow_succ']
  have hc := congrArg (PowerSeries.coeff (n + 1)) hps
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at hc
  have h0 : PowerSeries.coeff 0 (PowerSeries.exp ℚ - 1) *
      PowerSeries.coeff (n + 1 - 0)
        (((k.factorial : ℚ)) • PowerSeries.stirlingSecondPow ℚ k) = 0 := by
    simp
  rw [h0, add_zero] at hc
  have hshift :
      (∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff (j + 1) (PowerSeries.exp ℚ - 1) *
            PowerSeries.coeff (n + 1 - (j + 1))
              (((k.factorial : ℚ)) • PowerSeries.stirlingSecondPow ℚ k)) =
        ∑ i ∈ Finset.Icc 1 (n + 1),
          PowerSeries.coeff i (PowerSeries.exp ℚ - 1) *
            PowerSeries.coeff (n + 1 - i)
              (((k.factorial : ℚ)) • PowerSeries.stirlingSecondPow ℚ k) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hjn : j < n + 1 := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      exact Nat.succ.inj h
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  rw [hshift] at hc
  have hIcc :
      (∑ i ∈ Finset.Icc 1 (n + 1),
          PowerSeries.coeff i (PowerSeries.exp ℚ - 1) *
            PowerSeries.coeff (n + 1 - i)
              (((k.factorial : ℚ)) • PowerSeries.stirlingSecondPow ℚ k)) =
        ∑ i ∈ Finset.Icc 1 (n + 1 - k),
          PowerSeries.coeff i (PowerSeries.exp ℚ - 1) *
            PowerSeries.coeff (n + 1 - i)
              (((k.factorial : ℚ)) • PowerSeries.stirlingSecondPow ℚ k) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le (n + 1) k)) ?_).symm
    intro i hi hi_not
    rw [Finset.mem_Icc] at hi hi_not
    have hlt : n + 1 - i < k := by omega
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow,
      Nat.stirlingSecond_eq_zero_of_lt hlt]
    simp
  rw [hIcc] at hc
  have hfac_n1 : ((n + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hfac_k : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac_k1 : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ k
  rw [hfac_k1] at hc
  have hmul := congrArg (· * (((n + 1).factorial : ℚ) / (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ)))) hc
  have hLHS :
      ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) *
          ((Nat.stirlingSecond (n + 1) (k + 1) : ℚ) / ((n + 1).factorial : ℚ)) *
          (((n + 1).factorial : ℚ) / (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ))) =
        (Nat.stirlingSecond (n + 1) (k + 1) : ℚ) := by
    field_simp [hfac_n1, hfac_k, hk1]
  rw [hLHS, Finset.sum_mul] at hmul
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hi_le : i ≤ n + 1 := by omega
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n + 1 - i).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - i))
  simp only [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
    show i ≠ 0 by omega, ↓reduceIte, sub_zero, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul,
    Nat.cast_choose ℚ hi_le]
  field_simp [hfac_n1, hfac_k, hk1, hi0, hni0]

/-- **Theorem 2.7 (`thm: kkk`, first identity, line 743)**: for all $k \ge 0$ and $n \ge 1$,
$\sum_{i=0}^n \binom{n + k}{n - i} B_{n - i}^{(k)} S(i + k, k) = 0$. -/
theorem sum_choose_mul_generalized_mul_stirlingSecond_eq_zero (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1),
      ((n + k).choose (n - i) : ℚ) * Bernoulli.generalized (k : ℤ) (n - i) *
        (Nat.stirlingSecond (i + k) k : ℚ) = 0 := by
  have hprod :
      (((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ (k : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) *
          (Bernoulli.expDivX ℚ ^ k) = 1 := by
    rw [← Bernoulli.val_expDivXUnit, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      ← Units.val_mul, ← Bernoulli.inv_bernoulliPowerSeriesUnit, ← mul_zpow,
      mul_inv_cancel, one_zpow, Units.val_one]
  have hc := congrArg (PowerSeries.coeff n) hprod
  rw [PowerSeries.coeff_one, ite_eq_right (by omega), PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hfac_nk : ((n + k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  have hfac_k : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul := congrArg (· * (((n + k).factorial : ℚ) / (k.factorial : ℚ))) hc
  rw [zero_mul, Finset.sum_mul] at hmul
  rw [← hmul]
  refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hin : i < n + 1 := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ h
    have h₁ : i₁ < n + 1 := Finset.mem_range.mp hi₁
    have h₂ : i₂ < n + 1 := Finset.mem_range.mp hi₂
    omega
  · intro j hj
    have hjn : j < n + 1 := Finset.mem_range.mp hj
    refine ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    dsimp only
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hni_le : n - i ≤ n + k := by omega
    have hst_coeff :
        PowerSeries.coeff i (Bernoulli.expDivX ℚ ^ k) =
          (Nat.stirlingSecond (i + k) k : ℚ) / (((i + k).factorial : ℚ) / (k.factorial : ℚ)) := by
      have hxk := congrArg (PowerSeries.coeff (i + k)) (Bernoulli.X_pow_mul_expDivX_pow ℚ k)
      rw [PowerSeries.coeff_X_pow_mul,
        PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
        PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, Algebra.algebraMap_self,
        RingHom.id_apply] at hxk
      have hik0 : ((i + k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + k))
      rw [hxk]
      field_simp [hfac_k, hik0]
    rw [Nat.sub_sub_self hin, Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow,
      Algebra.algebraMap_self, RingHom.id_apply, hst_coeff, Nat.cast_choose ℚ hni_le]
    have hsub : n + k - (n - i) = i + k := by omega
    rw [hsub]
    have hni0 : ((n - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    have hik0 : ((i + k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + k))
    field_simp [hfac_nk, hfac_k, hni0, hik0]

/-- **Theorem 2.7 (`thm: kkk`, corollary at $k = 1$, line 747)**: for every $n \ge 1$,
$\sum_{i=0}^n \binom{n + 1}{n - i} B_{n - i} = 0$. -/
theorem sum_choose_mul_bernoulli_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (n - i) : ℚ) * bernoulli (n - i) = 0 := by
  have h := sum_choose_mul_generalized_mul_stirlingSecond_eq_zero 1 hn
  have hst1 : ∀ i : ℕ, Nat.stirlingSecond (i + 1) 1 = 1 := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.stirlingSecond_succ_succ, ih, Nat.stirlingSecond_succ_zero]
  simpa [hst1] using h

/-- **Theorem 2.8 (first identity, line 769)**: for all $k \ge 0$ and $n \ge 1$ (and in fact all
$n \in \mathbb{N}$), $\binom{n + k}{k} B_n^{(-k)} = S(n + k, k)$. -/
theorem choose_mul_generalized_neg_eq_stirlingSecond_paper (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((n + k).choose k : ℚ) * Bernoulli.generalized (-(k : ℤ)) n =
      (Nat.stirlingSecond (n + k) k : ℚ) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Bernoulli.choose_mul_generalized_neg_eq_stirlingSecond k (n' + 1)

/-- **Theorem 2.8 (second identity, line 773)**: for all $k \ge 0$ and $n \ge 1$,
$\sum_{i=0}^n \binom{n + k}{n - i} \binom{i + k}{i} B_{n - i}^{(k)} B_i^{(-k)} = 0$. -/
theorem sum_choose_mul_choose_mul_generalized_eq_zero (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1),
      ((n + k).choose (n - i) : ℚ) * ((i + k).choose i : ℚ) *
        Bernoulli.generalized (k : ℤ) (n - i) * Bernoulli.generalized (-(k : ℤ)) i = 0 := by
  rw [← sum_choose_mul_generalized_mul_stirlingSecond_eq_zero k hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hst := Bernoulli.choose_mul_generalized_neg_eq_stirlingSecond k i
  have hsub : i + k - k = i := by omega
  have hch : (i + k).choose k = (i + k).choose i := by
    rw [← Nat.choose_symm (Nat.le_add_left k i), hsub]
  rw [hch] at hst
  rw [← hst]
  ring

end Papers.arxiv_2305_06072

