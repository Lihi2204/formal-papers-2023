module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank, "Moment Generating Stirling
   Numbers of the first kind and Applications", arXiv:2310.12607,
   https://arxiv.org/abs/2310.12607. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12607.GeneratingFunctions

import Papers.arxiv_2310_12607.Identities

/-!
# Moment Generating Stirling Numbers: Convolutions and Parameter Shifts

Formal exponential generating series multiplication, binomial row-convolution,
falling-Pochhammer and descending-factorial specializations, column-binomial parameter-shift
identities, and concrete non-vacuity verification for moment generating Stirling numbers of the
first kind (`msn1Nat`, `msn1EGF`).

## Main declarations

- `Papers.arxiv_2310_12607.msn1EGF_mul`,
  `Papers.arxiv_2310_12607.sum_choose_mul_msn1Nat_mul_msn1Nat`: formal exponential generating
  series multiplication and the binomial row-convolution theorem over arbitrary commutative rings.
- `Papers.arxiv_2310_12607.sum_choose_mul_descPochhammer_mul_msn1Nat`,
  `Papers.arxiv_2310_12607.sum_descFactorial_mul_neg_one_pow_mul_msn1Nat`,
  `Papers.arxiv_2310_12607.not_corollary2_12_b_descFactorial_index`: falling-Pochhammer
  cancellation, descending-factorial unit-shift convolution, and counterexample to the printed
  falling-factorial index.
- `Papers.arxiv_2310_12607.sum_choose_mul_pow_mul_msn1Nat`,
  `Papers.arxiv_2310_12607.sum_choose_mul_pow_mul_msn1Nat_self`,
  `Papers.arxiv_2310_12607.sum_choose_mul_msn1Nat`,
  `Papers.arxiv_2310_12607.sum_choose_mul_neg_one_pow_mul_msn1Nat`: column-binomial
  parameter-shift identity and specializations at $k_2 = k$, $k_2 = 1$, and $k_2 = -1$.
- `Papers.arxiv_2310_12607.exists_msn1_convolution_witness`: concrete non-vacuity witness on
  $\mathbb{R}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.12607`, Section 2.2,
lines 370–439):

- Theorem 2.11 (lines 370–385): `msn1EGF_mul`, `sum_choose_mul_msn1Nat_mul_msn1Nat`.
- Corollary 2.12 (items a)–b), lines 387–405): `sum_choose_mul_descPochhammer_mul_msn1Nat`,
  `sum_descFactorial_mul_neg_one_pow_mul_msn1Nat`, `not_corollary2_12_b_descFactorial_index`.
- Theorem 2.13 (lines 406–424): `sum_choose_mul_pow_mul_msn1Nat`.
- Corollary 2.14 (items a)–c), lines 425–438): `sum_choose_mul_pow_mul_msn1Nat_self`,
  `sum_choose_mul_msn1Nat`, `sum_choose_mul_neg_one_pow_mul_msn1Nat`,
  `exists_msn1_convolution_witness`.

## Formalization Notes

- **Corollary 2.12(b) (`main.tex`, lines 390 and 400–404, `arXiv:2310.12607`)**:
  Line 390 states $\sum_{r=j}^{i} (i)_r (-1)^{i - r} c_{r, j, k} = c_{i, j, k + 1}$, where line 89
  defines $(x)_m = x (x - 1) \cdots (x - m + 1)$, so $(i)_r = \frac{i!}{(i - r)!}$. In the proof
  on lines 402–404, the calculation reaches $\sum_{r=j}^{i} \binom{i}{r} (i - r)! (-1)^{i - r}
  c_{r, j, k} = \sum_{r=j}^{i} \frac{i!}{r!} (-1)^{i - r} c_{r, j, k}$, and $\frac{i!}{r!}$ equals
  $(i)_{i - r}$ (`i.descFactorial (i - r)`) rather than $(i)_r$ (`i.descFactorial r`). At
  $i = 2, j = 1, k = 0$, the printed $(i)_r$ sum equals $-4$ whereas $c_{2, 1, 1} = -3$
  (`not_corollary2_12_b_descFactorial_index`). Formalized with `i.descFactorial (i - r)` in
  `sum_descFactorial_mul_neg_one_pow_mul_msn1Nat`, matching the proof derivation on lines
  400–403.
-/

public section

namespace Papers.arxiv_2310_12607

open Finset Polynomial

/-! ### Exponential generating multiplication and binomial convolution -/

section Convolution

/-- Formal exponential generating series multiplication law
$E_{j_1, k_1}(X)\, E_{j_2, k_2}(X) = \binom{j_1 + j_2}{j_1}\, E_{j_1 + j_2, k_1 + k_2}(X)$ over
any commutative $\mathbb{Q}$-algebra binomial ring `R`. -/
theorem msn1EGF_mul {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]
    (j₁ j₂ : ℕ) (k₁ k₂ : R) :
    msn1EGF R j₁ k₁ * msn1EGF R j₂ k₂ =
      ((j₁ + j₂).choose j₁ : R) • msn1EGF R (j₁ + j₂) (k₁ + k₂) := by
  rw [msn1EGF_eq_binomialSeries_mul_stirlingFirstPow,
    msn1EGF_eq_binomialSeries_mul_stirlingFirstPow,
    msn1EGF_eq_binomialSeries_mul_stirlingFirstPow]
  calc
    (PowerSeries.binomialSeries R (-k₁) * PowerSeries.stirlingFirstPow R j₁) *
        (PowerSeries.binomialSeries R (-k₂) * PowerSeries.stirlingFirstPow R j₂)
        = (PowerSeries.binomialSeries R (-k₁) * PowerSeries.binomialSeries R (-k₂)) *
            (PowerSeries.stirlingFirstPow R j₁ * PowerSeries.stirlingFirstPow R j₂) := by
          ring
    _ = PowerSeries.binomialSeries R (-(k₁ + k₂)) *
          (((j₁ + j₂).choose j₁ : R) • PowerSeries.stirlingFirstPow R (j₁ + j₂)) := by
          rw [← PowerSeries.binomialSeries_add, neg_add_rev, add_comm (-k₂) (-k₁),
            PowerSeries.stirlingFirstPow_mul]
    _ = ((j₁ + j₂).choose j₁ : R) •
          (PowerSeries.binomialSeries R (-(k₁ + k₂)) *
            PowerSeries.stirlingFirstPow R (j₁ + j₂)) := by
          rw [mul_smul_comm]

private lemma sum_choose_succ_mul {R : Type*} [CommRing R] (A B : ℕ → R) (i : ℕ) :
    ∑ r ∈ Finset.range (i + 2), ((i + 1).choose r : R) * A (i + 1 - r) * B r =
      ∑ r ∈ Finset.range (i + 1),
        (i.choose r : R) * (A ((i - r) + 1) * B r + A (i - r) * B (r + 1)) := by
  rw [Finset.sum_range_succ' _ (i + 1)]
  have hsplit :
      ∑ r ∈ Finset.range (i + 1),
          ((i + 1).choose (r + 1) : R) * A (i + 1 - (r + 1)) * B (r + 1) =
        (∑ r ∈ Finset.range (i + 1), (i.choose r : R) * A (i - r) * B (r + 1)) +
        ∑ r ∈ Finset.range i, (i.choose (r + 1) : R) * A (i - r) * B (r + 1) := by
    have hsum :
        ∑ r ∈ Finset.range (i + 1),
            ((i + 1).choose (r + 1) : R) * A (i + 1 - (r + 1)) * B (r + 1) =
          (∑ r ∈ Finset.range (i + 1), (i.choose r : R) * A (i - r) * B (r + 1)) +
          ∑ r ∈ Finset.range (i + 1), (i.choose (r + 1) : R) * A (i - r) * B (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add]
      ring
    have hsecond :
        ∑ r ∈ Finset.range (i + 1), (i.choose (r + 1) : R) * A (i - r) * B (r + 1) =
          ∑ r ∈ Finset.range i, (i.choose (r + 1) : R) * A (i - r) * B (r + 1) := by
      rw [Finset.sum_range_succ _ i, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
        add_zero]
    rw [hsum, hsecond]
  have hfirst :
      (∑ r ∈ Finset.range i, (i.choose (r + 1) : R) * A (i - r) * B (r + 1)) +
        ((i + 1).choose 0 : R) * A (i + 1 - 0) * B 0 =
      ∑ r ∈ Finset.range (i + 1), (i.choose r : R) * A ((i - r) + 1) * B r := by
    rw [Finset.sum_range_succ' _ i]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hri : r < i := Finset.mem_range.mp hr
      rw [show i - r = (i - (r + 1)) + 1 by omega]
    · simp
  rw [hsplit, add_assoc, hfirst, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Binomial row-convolution identity
$\sum_{r=0}^{i} \binom{i}{r}\, c_{i - r, j_1, k_1}\, c_{r, j_2, k_2} =
\binom{j_1 + j_2}{j_1}\, c_{i, j_1 + j_2, k_1 + k_2}$ over any commutative ring `R`. -/
theorem sum_choose_mul_msn1Nat_mul_msn1Nat {R : Type*} [CommRing R]
    (i j₁ j₂ : ℕ) (k₁ k₂ : R) :
    ∑ r ∈ Finset.range (i + 1), (i.choose r : R) * msn1Nat (i - r) j₁ k₁ * msn1Nat r j₂ k₂ =
      ((j₁ + j₂).choose j₁ : R) * msn1Nat i (j₁ + j₂) (k₁ + k₂) := by
  induction i generalizing j₁ j₂ with
  | zero =>
    cases j₁ <;> cases j₂ <;> simp
  | succ i ih =>
    rw [sum_choose_succ_mul (fun m ↦ msn1Nat m j₁ k₁) (fun m ↦ msn1Nat m j₂ k₂) i]
    have hsub_cast : ∀ r ∈ Finset.range (i + 1), ((i - r : ℕ) : R) + (r : R) = (i : R) := by
      intro r hr
      have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → R) (Nat.sub_add_cancel hri)
    cases j₁ with
    | zero =>
      cases j₂ with
      | zero =>
        have hstep :
            ∑ r ∈ Finset.range (i + 1),
                (i.choose r : R) *
                  (msn1Nat ((i - r) + 1) 0 k₁ * msn1Nat r 0 k₂ +
                    msn1Nat (i - r) 0 k₁ * msn1Nat (r + 1) 0 k₂) =
              -((i : R) + (k₁ + k₂)) *
                ∑ r ∈ Finset.range (i + 1),
                  (i.choose r : R) * msn1Nat (i - r) 0 k₁ * msn1Nat r 0 k₂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [msn1Nat_succ_zero, msn1Nat_succ_zero, ← hsub_cast r hr]
          ring
        rw [hstep, ih 0 0, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul,
          ← msn1Nat_succ_zero]
      | succ p₂ =>
        have hstep :
            ∑ r ∈ Finset.range (i + 1),
                (i.choose r : R) *
                  (msn1Nat ((i - r) + 1) 0 k₁ * msn1Nat r (p₂ + 1) k₂ +
                    msn1Nat (i - r) 0 k₁ * msn1Nat (r + 1) (p₂ + 1) k₂) =
              (∑ r ∈ Finset.range (i + 1),
                  (i.choose r : R) * msn1Nat (i - r) 0 k₁ * msn1Nat r p₂ k₂) -
                ((i : R) + (k₁ + k₂)) *
                  ∑ r ∈ Finset.range (i + 1),
                    (i.choose r : R) * msn1Nat (i - r) 0 k₁ * msn1Nat r (p₂ + 1) k₂ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [msn1Nat_succ_zero, msn1Nat_succ_succ, ← hsub_cast r hr]
          ring
        rw [hstep, ih 0 p₂, ih 0 (p₂ + 1), zero_add, zero_add, Nat.choose_zero_right,
          Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, one_mul, ← msn1Nat_succ_succ]
    | succ p₁ =>
      cases j₂ with
      | zero =>
        have hstep :
            ∑ r ∈ Finset.range (i + 1),
                (i.choose r : R) *
                  (msn1Nat ((i - r) + 1) (p₁ + 1) k₁ * msn1Nat r 0 k₂ +
                    msn1Nat (i - r) (p₁ + 1) k₁ * msn1Nat (r + 1) 0 k₂) =
              (∑ r ∈ Finset.range (i + 1),
                  (i.choose r : R) * msn1Nat (i - r) p₁ k₁ * msn1Nat r 0 k₂) -
                ((i : R) + (k₁ + k₂)) *
                  ∑ r ∈ Finset.range (i + 1),
                    (i.choose r : R) * msn1Nat (i - r) (p₁ + 1) k₁ * msn1Nat r 0 k₂ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [msn1Nat_succ_succ, msn1Nat_succ_zero, ← hsub_cast r hr]
          ring
        rw [hstep, ih p₁ 0, ih (p₁ + 1) 0, add_zero, add_zero, Nat.choose_self, Nat.choose_self,
          Nat.cast_one, one_mul, one_mul, one_mul, ← msn1Nat_succ_succ]
      | succ p₂ =>
        have hstep :
            ∑ r ∈ Finset.range (i + 1),
                (i.choose r : R) *
                  (msn1Nat ((i - r) + 1) (p₁ + 1) k₁ * msn1Nat r (p₂ + 1) k₂ +
                    msn1Nat (i - r) (p₁ + 1) k₁ * msn1Nat (r + 1) (p₂ + 1) k₂) =
              (∑ r ∈ Finset.range (i + 1),
                  (i.choose r : R) * msn1Nat (i - r) p₁ k₁ * msn1Nat r (p₂ + 1) k₂) +
                (∑ r ∈ Finset.range (i + 1),
                  (i.choose r : R) * msn1Nat (i - r) (p₁ + 1) k₁ * msn1Nat r p₂ k₂) -
                ((i : R) + (k₁ + k₂)) *
                  ∑ r ∈ Finset.range (i + 1),
                    (i.choose r : R) * msn1Nat (i - r) (p₁ + 1) k₁ * msn1Nat r (p₂ + 1) k₂ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [msn1Nat_succ_succ, msn1Nat_succ_succ, ← hsub_cast r hr]
          ring
        have hidx₁ : p₁ + (p₂ + 1) = p₁ + p₂ + 1 := by omega
        have hidx₂ : p₁ + 1 + p₂ = p₁ + p₂ + 1 := by omega
        have hidx₃ : p₁ + 1 + (p₂ + 1) = (p₁ + p₂ + 1) + 1 := by omega
        rw [hstep, ih p₁ (p₂ + 1), ih (p₁ + 1) p₂, ih (p₁ + 1) (p₂ + 1), hidx₁, hidx₂, hidx₃,
          ← add_mul, ← Nat.cast_add, ← Nat.choose_succ_succ (p₁ + p₂ + 1) p₁,
          msn1Nat_succ_succ i (p₁ + p₂ + 1) (k₁ + k₂)]
        ring

end Convolution

/-! ### Pochhammer and descending-factorial convolutions -/

section Corollary2_12

/-- Falling-Pochhammer convolution cancellation
$\sum_{r=j}^{i} \binom{i}{r}\, k^{\underline{i - r}}\, c_{r, j, k} = s_{i, j}$ over any
commutative ring `R`. -/
theorem sum_choose_mul_descPochhammer_mul_msn1Nat {R : Type*} [CommRing R]
    (i j : ℕ) (k : R) :
    ∑ r ∈ Finset.Icc j i, (i.choose r : R) * (descPochhammer R (i - r)).eval k * msn1Nat r j k =
      (Nat.signedStirlingFirst i j : R) := by
  rcases lt_or_ge i j with hij | hji
  · rw [Finset.Icc_eq_empty (not_le.mpr hij), Finset.sum_empty,
      Nat.signedStirlingFirst_eq_zero_of_lt hij, Int.cast_zero]
  · have hconv := sum_choose_mul_msn1Nat_mul_msn1Nat i 0 j (-k) k
    rw [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, neg_add_cancel,
      msn1Nat_zero_param] at hconv
    rw [← hconv]
    refine (Finset.sum_subset
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      fun r hr hrIcc ↦ ?_).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    · have hrj : r < j := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hr hrIcc
        omega
      rw [msn1Nat_eq_zero_of_lt hrj, mul_zero]
    · rw [msn1Nat_zero_right, neg_neg]

/-- Descending-factorial unit-shift convolution
$\sum_{r=j}^{i} i^{\underline{i - r}}\, (-1)^{i - r}\, c_{r, j, k} = c_{i, j, k + 1}$ over any
commutative ring `R`. -/
theorem sum_descFactorial_mul_neg_one_pow_mul_msn1Nat {R : Type*} [CommRing R]
    (i j : ℕ) (k : R) :
    ∑ r ∈ Finset.Icc j i, (i.descFactorial (i - r) : R) * (-1 : R) ^ (i - r) * msn1Nat r j k =
      msn1Nat i j (k + 1) := by
  rcases lt_or_ge i j with hij | hji
  · rw [Finset.Icc_eq_empty (not_le.mpr hij), Finset.sum_empty, msn1Nat_eq_zero_of_lt hij]
  · have hconv := sum_choose_mul_msn1Nat_mul_msn1Nat i 0 j (1 : R) k
    rw [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm (1 : R) k] at hconv
    rw [← hconv]
    refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans
      (Finset.sum_subset
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
        fun r hr hrIcc ↦ ?_)
    · have hri : r ≤ i := (Finset.mem_Icc.mp hr).2
      rw [msn1Nat_zero_right_one, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.choose_symm hri, Nat.cast_mul]
      ring
    · have hrj : r < j := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hr hrIcc
        omega
      rw [msn1Nat_eq_zero_of_lt hrj, mul_zero]

/-- Counterexample showing that replacing the descending factorial index $i - r$ by $r$ in
$\sum_{r=j}^{i} i^{\underline{i - r}} (-1)^{i - r} c_{r, j, k} = c_{i, j, k + 1}$ fails: at
$i = 2, j = 1, k = 0$, $\sum_{r=1}^{2} (2)_r (-1)^{2 - r} c_{r, 1, 0} = -4 \ne -3 = c_{2, 1, 1}$.
-/
theorem not_corollary2_12_b_descFactorial_index :
    ∑ r ∈ Finset.Icc 1 2, ((2 : ℕ).descFactorial r : ℝ) * (-1 : ℝ) ^ (2 - r) *
      msn1Nat r 1 (0 : ℝ) ≠ msn1Nat 2 1 ((0 : ℝ) + 1) := by
  have hpair : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hpair, Finset.sum_pair (by decide : 1 ≠ 2), zero_add, msn1Nat_self 1,
    msn1Nat_succ_self_left 1 (0 : ℝ), msn1Nat_succ_self_left 1 (1 : ℝ)]
  norm_num

end Corollary2_12

/-! ### Column-binomial parameter shift and specializations -/

section ParameterShift

/-- Column-binomial parameter-shift identity
$\sum_{r=j}^{i} \binom{r}{j}\, k_2^{r - j}\, c_{i, r, k_1} = c_{i, j, k_1 - k_2}$ over any
commutative ring `R`. -/
theorem sum_choose_mul_pow_mul_msn1Nat {R : Type*} [CommRing R]
    (i j : ℕ) (k₁ k₂ : R) :
    ∑ r ∈ Finset.Icc j i, (r.choose j : R) * k₂ ^ (r - j) * msn1Nat i r k₁ =
      msn1Nat i j (k₁ - k₂) := by
  have hp : msn1GenPoly R i (k₁ - k₂) = (msn1GenPoly R i k₁).comp (X + C k₂) := by
    rw [msn1GenPoly_eq_comp_sub, msn1GenPoly_eq_comp_sub, Polynomial.comp_assoc,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub, sub_sub_eq_add_sub]
  have hc := congrArg (fun p : R[X] ↦ p.coeff j) hp
  rw [coeff_msn1GenPoly, msn1GenPoly_def, Polynomial.sum_comp, Polynomial.finsetSum_coeff] at hc
  have hterm : ∀ r : ℕ,
      ((C (msn1Nat i r k₁) * (X : R[X]) ^ r).comp (X + C k₂)).coeff j =
        (r.choose j : R) * k₂ ^ (r - j) * msn1Nat i r k₁ := by
    intro r
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    ring
  simp_rw [hterm] at hc
  rw [hc]
  rcases lt_or_ge i j with hij | hji
  · rw [Finset.Icc_eq_empty (not_le.mpr hij), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrj : r < j := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hij
    simp [Nat.choose_eq_zero_of_lt hrj]
  · refine Finset.sum_subset
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      fun r hr hrIcc ↦ ?_
    have hrj : r < j := by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hr hrIcc
      omega
    simp [Nat.choose_eq_zero_of_lt hrj]

/-- Self-shift cancellation
$\sum_{r=j}^{i} \binom{r}{j}\, k^{r - j}\, c_{i, r, k} = s_{i, j}$ over any commutative ring `R`.
-/
theorem sum_choose_mul_pow_mul_msn1Nat_self {R : Type*} [CommRing R]
    (i j : ℕ) (k : R) :
    ∑ r ∈ Finset.Icc j i, (r.choose j : R) * k ^ (r - j) * msn1Nat i r k =
      (Nat.signedStirlingFirst i j : R) := by
  rw [sum_choose_mul_pow_mul_msn1Nat, sub_self, msn1Nat_zero_param]

/-- Unweighted column-binomial shift $\sum_{r=j}^{i} \binom{r}{j}\, c_{i, r, k} = c_{i, j, k - 1}$
over any commutative ring `R`. -/
theorem sum_choose_mul_msn1Nat {R : Type*} [CommRing R]
    (i j : ℕ) (k : R) :
    ∑ r ∈ Finset.Icc j i, (r.choose j : R) * msn1Nat i r k = msn1Nat i j (k - 1) := by
  have h := sum_choose_mul_pow_mul_msn1Nat i j k (1 : R)
  simpa only [one_pow, mul_one] using h

/-- Alternating column-binomial shift
$\sum_{r=j}^{i} \binom{r}{j}\, (-1)^{r - j}\, c_{i, r, k} = c_{i, j, k + 1}$ over any commutative
ring `R`. -/
theorem sum_choose_mul_neg_one_pow_mul_msn1Nat {R : Type*} [CommRing R]
    (i j : ℕ) (k : R) :
    ∑ r ∈ Finset.Icc j i, (r.choose j : R) * (-1 : R) ^ (r - j) * msn1Nat i r k =
      msn1Nat i j (k + 1) := by
  rw [sum_choose_mul_pow_mul_msn1Nat, sub_neg_eq_add]

end ParameterShift

/-! ### Non-vacuity witness on $\mathbb{R}$ -/

section Witness

/-- Concrete non-vacuity witness on $\mathbb{R}$ with non-integer shift parameters: verifies
binomial row-convolution at $(k_1, k_2) = (1 / 3, 2 / 3)$, repaired descending-factorial
convolution at $k = 1 / 2$, and column-binomial parameter shift at
$(k_1, k_2) = (3 / 2, 1 / 2)$. -/
theorem exists_msn1_convolution_witness :
    ∑ r ∈ Finset.range 3,
        ((2 : ℕ).choose r : ℝ) * msn1Nat (2 - r) 1 (1 / 3 : ℝ) * msn1Nat r 1 (2 / 3 : ℝ) = 2 ∧
      ∑ r ∈ Finset.Icc 1 2,
          ((2 : ℕ).descFactorial (2 - r) : ℝ) * (-1 : ℝ) ^ (2 - r) * msn1Nat r 1 (1 / 2 : ℝ) =
        -4 ∧
      ∑ r ∈ Finset.Icc 1 2,
          (r.choose 1 : ℝ) * (1 / 2 : ℝ) ^ (r - 1) * msn1Nat 2 r (3 / 2 : ℝ) = -3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_choose_mul_msn1Nat_mul_msn1Nat, show 1 + 1 = 2 from rfl, msn1Nat_self]
    norm_num
  · rw [sum_descFactorial_mul_neg_one_pow_mul_msn1Nat, msn1Nat_succ_self_left]
    norm_num
  · rw [sum_choose_mul_pow_mul_msn1Nat, msn1Nat_succ_self_left]
    norm_num

end Witness

end Papers.arxiv_2310_12607
