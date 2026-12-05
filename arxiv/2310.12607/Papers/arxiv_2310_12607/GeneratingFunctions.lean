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

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Papers.arxiv_2310_12607.Basic

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Moment Generating Stirling Numbers: Ordinary and Exponential Generating Functions

Ordinary generating polynomials (`sn1GenPoly`, `msn1GenPoly`), falling-Pochhammer factorizations,
multiplicative shift identities, monomial basis expansions, and formal and real analytic
exponential generating functions (`msn1EGF`) for moment generating Stirling numbers of the first
kind.

## Main declarations

- `Papers.arxiv_2310_12607.sn1GenPoly`, `Papers.arxiv_2310_12607.msn1GenPoly`: ordinary
  generating polynomials $F_i(X) = \sum_{r=0}^{i} s_{i, r} X^r$ and
  $G_{i, k}(X) = \sum_{r=0}^{i} c_{i, r, k} X^r$ over arbitrary commutative rings, together with
  falling-Pochhammer identifications and multiplicative shift formulas.
- `Papers.arxiv_2310_12607.X_sub_C_pow_eq_sum_stirlingSecond_smul_msn1GenPoly`: shifted
  monomial basis expansion $(X - k)^i = \sum_{r=0}^{i} S(i, r) G_{r, k}(X)$.
- `Papers.arxiv_2310_12607.msn1EGF`,
  `Papers.arxiv_2310_12607.msn1EGF_eq_binomialSeries_mul_stirlingFirstPow`,
  `Papers.arxiv_2310_12607.hasSum_msn1Nat_div_factorial`,
  `Papers.arxiv_2310_12607.hasSum_msn1Nat_add_div_factorial`: formal and real analytic
  exponential generating series $E_{j, k}(x) = (1 + x)^{-k} \frac{(\ln(1 + x))^j}{j!}$.
- `Papers.arxiv_2310_12607.exists_msn1_genFun_witness`: non-vacuity witness over `ℝ`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.12607`, Section 2.1,
lines 88–173):

- Equation `\label{def_gen_f_sn}` and Theorem 2.2 (`\label{a8}`–`\label{a14}`, lines 91–107):
  `sn1GenPoly`, `msn1GenPoly`, `sn1GenPoly_def`, `msn1GenPoly_def`,
  `sn1GenPoly_eq_descPochhammer`, `coeff_sn1GenPoly`, `coeff_msn1GenPoly`, `sn1GenPoly_zero`,
  `msn1GenPoly_zero`, `msn1GenPoly_zero_param`, `sn1GenPoly_eval`,
  `msn1GenPoly_eq_sn1GenPoly_comp_sub`, `msn1GenPoly_eq_comp_sub`,
  `msn1GenPoly_eval_eq_sn1GenPoly_eval`, `msn1GenPoly_eval`, `msn1GenPoly_one`,
  `msn1GenPoly_add`, `msn1GenPoly_eval_add`, `msn1GenPoly_succ`, `msn1GenPoly_eval_succ`,
  `msn1GenPoly_mul_sub_add`, `msn1GenPoly_eval_mul_sub_add`,
  `sn1GenPoly_add_eq_mul_msn1GenPoly`, `sn1GenPoly_eval_add_eq_mul_msn1GenPoly`,
  `msn1GenPoly_mul_sn1GenPoly`, `msn1GenPoly_eval_mul_sn1GenPoly`.
- Theorem 2.3 (lines 142–146):
  `X_sub_C_pow_eq_sum_stirlingSecond_smul_msn1GenPoly`,
  `sub_pow_eq_sum_stirlingSecond_mul_msn1GenPoly_eval`.
- Equation `\label{exp_gen_1}` and Theorem 2.4 (`\label{exp_gen_2}`, lines 150–172):
  `msn1EGF`, `msn1EGF_def`, `coeff_msn1EGF`, `msn1EGF_zero_param`,
  `msn1EGF_eq_binomialSeries_mul_stirlingFirstPow`, `hasSum_msn1Nat_div_factorial`,
  `hasSum_msn1Nat_add_div_factorial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_12607

open Finset Polynomial

/-! ### Ordinary generating polynomials `sn1GenPoly` and `msn1GenPoly` -/

section GenPoly

/-- Ordinary generating polynomial $F_i(X) = \sum_{r=0}^{i} s_{i, r} X^r \in R[X]$ of the signed
Stirling numbers of the first kind over a commutative ring `R`. -/
noncomputable def sn1GenPoly (R : Type*) [CommRing R] (i : ℕ) : R[X] :=
  ∑ r ∈ Finset.range (i + 1), Polynomial.C (Nat.signedStirlingFirst i r : R) * Polynomial.X ^ r

/-- Ordinary generating polynomial $G_{i, k}(X) = \sum_{r=0}^{i} c_{i, r, k} X^r \in R[X]$ of the
moment generating Stirling numbers of the first kind over a commutative ring `R`. -/
noncomputable def msn1GenPoly (R : Type*) [CommRing R] (i : ℕ) (k : R) : R[X] :=
  ∑ r ∈ Finset.range (i + 1), Polynomial.C (msn1Nat i r k) * Polynomial.X ^ r

/-- Unfolding identity for `Papers.arxiv_2310_12607.sn1GenPoly`. -/
theorem sn1GenPoly_def (R : Type*) [CommRing R] (i : ℕ) :
    sn1GenPoly R i =
      ∑ r ∈ Finset.range (i + 1),
        Polynomial.C (Nat.signedStirlingFirst i r : R) * Polynomial.X ^ r := by
  rfl

/-- Unfolding identity for `Papers.arxiv_2310_12607.msn1GenPoly`. -/
theorem msn1GenPoly_def (R : Type*) [CommRing R] (i : ℕ) (k : R) :
    msn1GenPoly R i k =
      ∑ r ∈ Finset.range (i + 1), Polynomial.C (msn1Nat i r k) * Polynomial.X ^ r := by
  rfl

/-- Identification $F_i(X) = X^{\underline{i}}$ with the falling Pochhammer polynomial. -/
theorem sn1GenPoly_eq_descPochhammer (R : Type*) [CommRing R] (i : ℕ) :
    sn1GenPoly R i = descPochhammer R i := by
  rw [sn1GenPoly_def, descPochhammer_eq_sum_C_signedStirlingFirst R i]

/-- Coefficient of $X^j$ in `sn1GenPoly R i`. -/
@[simp, grind =]
theorem coeff_sn1GenPoly {R : Type*} [CommRing R] (i j : ℕ) :
    (sn1GenPoly R i).coeff j = (Nat.signedStirlingFirst i j : R) := by
  rw [sn1GenPoly_eq_descPochhammer, coeff_descPochhammer]

/-- Coefficient of $X^j$ in `msn1GenPoly R i k`. -/
@[simp, grind =]
theorem coeff_msn1GenPoly {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    (msn1GenPoly R i k).coeff j = msn1Nat i j k := by
  rw [msn1GenPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hj
  · rfl
  · symm
    exact msn1Nat_eq_zero_of_lt (by omega)

/-- Degree-zero generating polynomial $F_0(X) = 1$. -/
@[simp, grind =]
theorem sn1GenPoly_zero (R : Type*) [CommRing R] : sn1GenPoly R 0 = 1 := by
  rw [sn1GenPoly_eq_descPochhammer, descPochhammer_zero]

/-- Degree-zero generating polynomial $G_{0, k}(X) = 1$. -/
@[simp, grind =]
theorem msn1GenPoly_zero (R : Type*) [CommRing R] (k : R) : msn1GenPoly R 0 k = 1 := by
  simp [msn1GenPoly_def]

/-- Specialization $G_{i, 0}(X) = F_i(X)$ at shift parameter `k = 0`. -/
@[simp, grind =]
theorem msn1GenPoly_zero_param (R : Type*) [CommRing R] (i : ℕ) :
    msn1GenPoly R i (0 : R) = sn1GenPoly R i := by
  simp [msn1GenPoly_def, sn1GenPoly_def]

/-- Evaluation formula $F_i(x) = x^{\underline{i}}$ for `sn1GenPoly`. -/
theorem sn1GenPoly_eval {R : Type*} [CommRing R] (i : ℕ) (x : R) :
    (sn1GenPoly R i).eval x = (descPochhammer R i).eval x := by
  rw [sn1GenPoly_eq_descPochhammer]

/-- Shifted-composition representation $G_{i, k}(X) = F_i(X - k)$ in `R[X]`. -/
theorem msn1GenPoly_eq_sn1GenPoly_comp_sub {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1GenPoly R i k = (sn1GenPoly R i).comp (Polynomial.X - Polynomial.C k) := by
  have hextend : ∀ j ∈ Finset.range (i + 1),
      msn1Nat i j k =
        ∑ r ∈ Finset.range (i + 1),
          (r.choose j : R) * (-k) ^ (r - j) * (Nat.signedStirlingFirst i r : R) := by
    intro j hj
    rw [msn1Nat_def]
    refine Finset.sum_subset
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      fun r hr hrIcc ↦ ?_
    have hrj : r < j := by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hr hrIcc
      omega
    simp [Nat.choose_eq_zero_of_lt hrj]
  calc
    msn1GenPoly R i k
        = ∑ j ∈ Finset.range (i + 1),
            ∑ r ∈ Finset.range (i + 1),
              C ((r.choose j : R) * (-k) ^ (r - j) * (Nat.signedStirlingFirst i r : R)) *
                (X : R[X]) ^ j := by
          rw [msn1GenPoly_def]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hextend j hj, map_sum, Finset.sum_mul]
    _ = ∑ r ∈ Finset.range (i + 1),
          C (Nat.signedStirlingFirst i r : R) *
            ∑ j ∈ Finset.range (r + 1),
              (X : R[X]) ^ j * (-C k) ^ (r - j) * (r.choose j : R[X]) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mul_sum]
          have hsub : Finset.range (r + 1) ⊆ Finset.range (i + 1) :=
            Finset.range_mono (by have := Finset.mem_range.mp hr; omega)
          refine (Finset.sum_subset hsub fun j _ hj ↦ ?_).symm.trans
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          · have hrj : r < j := by simp only [Finset.mem_range, not_lt] at hj; omega
            simp [Nat.choose_eq_zero_of_lt hrj]
          · rw [← C_eq_natCast, ← map_neg, ← map_pow]
            simp only [map_mul]
            ring
    _ = ∑ r ∈ Finset.range (i + 1),
          C (Nat.signedStirlingFirst i r : R) * (X - C k) ^ r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sub_eq_add_neg, add_pow]
    _ = (sn1GenPoly R i).comp (X - C k) := by
          simp [sn1GenPoly_def, Polynomial.sum_comp]

/-- Falling-Pochhammer composition $G_{i, k}(X) = (X - k)^{\underline{i}}$ in `R[X]`. -/
theorem msn1GenPoly_eq_comp_sub {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1GenPoly R i k = (descPochhammer R i).comp (Polynomial.X - Polynomial.C k) := by
  rw [msn1GenPoly_eq_sn1GenPoly_comp_sub, sn1GenPoly_eq_descPochhammer]

/-- Evaluation identity $G_{i, k}(x) = F_i(x - k)$ over any commutative ring `R`. -/
theorem msn1GenPoly_eval_eq_sn1GenPoly_eval {R : Type*} [CommRing R] (i : ℕ) (k x : R) :
    (msn1GenPoly R i k).eval x = (sn1GenPoly R i).eval (x - k) := by
  rw [msn1GenPoly_eq_sn1GenPoly_comp_sub, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

/-- Evaluation identity $G_{i, k}(x) = (x - k)^{\underline{i}}$ over any commutative ring `R`. -/
theorem msn1GenPoly_eval {R : Type*} [CommRing R] (i : ℕ) (k x : R) :
    (msn1GenPoly R i k).eval x = (descPochhammer R i).eval (x - k) := by
  rw [msn1GenPoly_eq_comp_sub, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]

/-- Degree-one generating polynomial $G_{1, k}(X) = X - k$. -/
theorem msn1GenPoly_one (R : Type*) [CommRing R] (k : R) :
    msn1GenPoly R 1 k = Polynomial.X - Polynomial.C k := by
  rw [msn1GenPoly_eq_comp_sub, descPochhammer_one, Polynomial.X_comp]

/-- Multiplicative shift identity $G_{i + n, k}(X) = G_{n, k}(X)\, G_{i, k + n}(X)$ in
`R[X]`. -/
theorem msn1GenPoly_add {R : Type*} [CommRing R] (i n : ℕ) (k : R) :
    msn1GenPoly R (i + n) k = msn1GenPoly R n k * msn1GenPoly R i (k + n) := by
  rw [Nat.add_comm i n, msn1GenPoly_eq_comp_sub, ← descPochhammer_mul R n i, Polynomial.mul_comp,
    Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.natCast_comp,
    ← msn1GenPoly_eq_comp_sub, msn1GenPoly_eq_comp_sub i (k + n), map_add, map_natCast,
    sub_add_eq_sub_sub]

/-- Pointwise multiplicative shift identity $G_{i + n, k}(x) = G_{n, k}(x)\, G_{i, k + n}(x)$. -/
theorem msn1GenPoly_eval_add {R : Type*} [CommRing R] (i n : ℕ) (k x : R) :
    (msn1GenPoly R (i + n) k).eval x =
      (msn1GenPoly R n k).eval x * (msn1GenPoly R i (k + n)).eval x := by
  rw [msn1GenPoly_add, Polynomial.eval_mul]

/-- Step-one multiplicative shift $G_{i + 1, k}(X) = G_{1, k}(X)\, G_{i, k + 1}(X)$ in `R[X]`. -/
theorem msn1GenPoly_succ {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1GenPoly R (i + 1) k = msn1GenPoly R 1 k * msn1GenPoly R i (k + 1) := by
  simpa using msn1GenPoly_add i 1 k

/-- Pointwise step-one shift $G_{i + 1, k}(x) = G_{1, k}(x)\, G_{i, k + 1}(x)$. -/
theorem msn1GenPoly_eval_succ {R : Type*} [CommRing R] (i : ℕ) (k x : R) :
    (msn1GenPoly R (i + 1) k).eval x =
      (msn1GenPoly R 1 k).eval x * (msn1GenPoly R i (k + 1)).eval x := by
  rw [msn1GenPoly_succ, Polynomial.eval_mul]

/-- Linear shift exchange $G_{i, k}(X) (X - k - i) = G_{i, k + 1}(X) (X - k)$ in `R[X]`. -/
theorem msn1GenPoly_mul_sub_add {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1GenPoly R i k * (Polynomial.X - Polynomial.C k - (i : R[X])) =
      msn1GenPoly R i (k + 1) * (Polynomial.X - Polynomial.C k) := by
  have h1 := msn1GenPoly_add 1 i k
  rw [Nat.add_comm 1 i, msn1GenPoly_one, map_add, map_natCast, sub_add_eq_sub_sub] at h1
  have h2 := msn1GenPoly_succ i k
  rw [msn1GenPoly_one, mul_comm] at h2
  exact h1.symm.trans h2

/-- Pointwise linear shift exchange $G_{i, k}(x) (x - k - i) = G_{i, k + 1}(x) (x - k)$. -/
theorem msn1GenPoly_eval_mul_sub_add {R : Type*} [CommRing R] (i : ℕ) (k x : R) :
    (msn1GenPoly R i k).eval x * (x - k - i) =
      (msn1GenPoly R i (k + 1)).eval x * (x - k) := by
  have h := congrArg (Polynomial.eval x) (msn1GenPoly_mul_sub_add i k)
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_natCast] using h

/-- Falling-Pochhammer addition factorization $F_{i + k}(X) = F_k(X)\, G_{i, k}(X)$ for
`i k : ℕ` in `R[X]`. -/
theorem sn1GenPoly_add_eq_mul_msn1GenPoly (R : Type*) [CommRing R] (i k : ℕ) :
    sn1GenPoly R (i + k) = sn1GenPoly R k * msn1GenPoly R i (k : R) := by
  simpa using msn1GenPoly_add i k (0 : R)

/-- Pointwise addition factorization $F_{i + k}(x) = F_k(x)\, G_{i, k}(x)$ for `i k : ℕ`. -/
theorem sn1GenPoly_eval_add_eq_mul_msn1GenPoly {R : Type*} [CommRing R] (i k : ℕ) (x : R) :
    (sn1GenPoly R (i + k)).eval x =
      (sn1GenPoly R k).eval x * (msn1GenPoly R i (k : R)).eval x := by
  rw [sn1GenPoly_add_eq_mul_msn1GenPoly, Polynomial.eval_mul]

/-- Symmetry identity $G_{i, k}(X)\, F_k(X) = G_{k, i}(X)\, F_i(X)$ for `i k : ℕ` in
`R[X]`. -/
theorem msn1GenPoly_mul_sn1GenPoly (R : Type*) [CommRing R] (i k : ℕ) :
    msn1GenPoly R i (k : R) * sn1GenPoly R k =
      msn1GenPoly R k (i : R) * sn1GenPoly R i := by
  rw [mul_comm, ← sn1GenPoly_add_eq_mul_msn1GenPoly, Nat.add_comm i k,
    sn1GenPoly_add_eq_mul_msn1GenPoly, mul_comm]

/-- Pointwise symmetry identity $G_{i, k}(x)\, F_k(x) = G_{k, i}(x)\, F_i(x)$ for `i k : ℕ`. -/
theorem msn1GenPoly_eval_mul_sn1GenPoly {R : Type*} [CommRing R] (i k : ℕ) (x : R) :
    (msn1GenPoly R i (k : R)).eval x * (sn1GenPoly R k).eval x =
      (msn1GenPoly R k (i : R)).eval x * (sn1GenPoly R i).eval x := by
  simpa only [Polynomial.eval_mul] using
    congrArg (Polynomial.eval x) (msn1GenPoly_mul_sn1GenPoly R i k)

/-- Shifted monomial basis expansion $(X - k)^i = \sum_{r=0}^{i} S(i, r)\, G_{r, k}(X)$ in
`R[X]`. -/
theorem X_sub_C_pow_eq_sum_stirlingSecond_smul_msn1GenPoly {R : Type*} [CommRing R]
    (i : ℕ) (k : R) :
    (Polynomial.X - Polynomial.C k) ^ i =
      ∑ r ∈ Finset.range (i + 1), (Nat.stirlingSecond i r : R) • msn1GenPoly R r k := by
  have h := congrArg (fun p : R[X] ↦ p.comp (Polynomial.X - Polynomial.C k))
    (X_pow_eq_sum_stirlingSecond_descPochhammer R i)
  simp only [Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sum_comp,
    Polynomial.smul_comp, ← msn1GenPoly_eq_comp_sub] at h
  exact h

/-- Pointwise shifted power expansion $(x - k)^i = \sum_{r=0}^{i} S(i, r)\, G_{r, k}(x)$ over any
commutative ring `R`. -/
theorem sub_pow_eq_sum_stirlingSecond_mul_msn1GenPoly_eval {R : Type*} [CommRing R]
    (i : ℕ) (k x : R) :
    (x - k) ^ i =
      ∑ r ∈ Finset.range (i + 1), (Nat.stirlingSecond i r : R) * (msn1GenPoly R r k).eval x := by
  have h := congrArg (Polynomial.eval x) (X_sub_C_pow_eq_sum_stirlingSecond_smul_msn1GenPoly i k)
  simpa only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul] using h

end GenPoly

/-! ### Formal and analytic exponential generating functions -/

section EGF

/-- Formal exponential generating series
$E_{j, k}(X) = \sum_{i=0}^{\infty} \frac{c_{i, j, k}}{i!} X^i \in R\llbracket X \rrbracket$
over a commutative `ℚ`-algebra `R`. -/
def msn1EGF (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) (k : R) : PowerSeries R :=
  PowerSeries.mk fun i ↦ algebraMap ℚ R (1 / (i.factorial : ℚ)) * msn1Nat i j k

/-- Unfolding identity for `Papers.arxiv_2310_12607.msn1EGF`. -/
theorem msn1EGF_def (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) (k : R) :
    msn1EGF R j k =
      PowerSeries.mk fun i ↦ algebraMap ℚ R (1 / (i.factorial : ℚ)) * msn1Nat i j k := by
  rfl

/-- Coefficient of $X^i$ in `msn1EGF R j k`. -/
@[simp, grind =]
theorem coeff_msn1EGF {R : Type*} [CommRing R] [Algebra ℚ R] (j : ℕ) (k : R) (i : ℕ) :
    PowerSeries.coeff i (msn1EGF R j k) =
      algebraMap ℚ R (1 / (i.factorial : ℚ)) * msn1Nat i j k := by
  rw [msn1EGF_def, PowerSeries.coeff_mk]

/-- Specialization $E_{j, 0}(X) = S_1(j)$ at shift parameter `k = 0`. -/
@[simp, grind =]
theorem msn1EGF_zero_param (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) :
    msn1EGF R j (0 : R) = PowerSeries.stirlingFirstPow R j := by
  ext i
  rw [coeff_msn1EGF, msn1Nat_zero_param, PowerSeries.coeff_stirlingFirstPow]
  simp only [div_eq_mul_inv, one_mul, map_mul, map_intCast]
  ring

private lemma inv_factorial_mul_sub_mul_eq_choose {j r : ℕ} (hjr : j ≤ r) :
    1 / (j.factorial : ℚ) * (1 / ((r - j).factorial : ℚ)) * (r.factorial : ℚ) =
      (r.choose j : ℚ) := by
  have hch := Nat.choose_mul_factorial_mul_factorial hjr
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hsub0 : ((r - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hchq : (r.choose j : ℚ) * (j.factorial : ℚ) * ((r - j).factorial : ℚ) =
      (r.factorial : ℚ) := by
    exact_mod_cast hch
  field_simp [hj0, hsub0]
  linarith

/-- Formal exponential generating series factorization
$E_{j, k}(X) = (1 + X)^{-k} \frac{(\log(1 + X))^j}{j!}$ in `R⟦X⟧` over any commutative
`ℚ`-algebra binomial ring `R`. -/
theorem msn1EGF_eq_binomialSeries_mul_stirlingFirstPow {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (j : ℕ) (k : R) :
    msn1EGF R j k = PowerSeries.binomialSeries R (-k) * PowerSeries.stirlingFirstPow R j := by
  let g : PowerSeries R :=
    algebraMap ℚ R (1 / (j.factorial : ℚ)) •
      ((PowerSeries.X : PowerSeries R) ^ j * PowerSeries.rescale (-k) (PowerSeries.exp R))
  have hg_subst :
      g.subst (PowerSeries.log R) =
        PowerSeries.binomialSeries R (-k) * PowerSeries.stirlingFirstPow R j := by
    have hexp_log :
        (PowerSeries.rescale (-k) (PowerSeries.exp R)).subst (PowerSeries.log R) =
          PowerSeries.binomialSeries R (-k) := by
      rw [PowerSeries.rescale_eq_subst,
        PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' (-k))
          PowerSeries.HasSubst.log,
        PowerSeries.subst_smul PowerSeries.HasSubst.log,
        PowerSeries.subst_X PowerSeries.HasSubst.log, PowerSeries.smul_eq_C_mul,
        PowerSeries.subst_exp_C_mul_log (-k)]
    dsimp [g]
    rw [PowerSeries.subst_smul PowerSeries.HasSubst.log,
      PowerSeries.subst_mul PowerSeries.HasSubst.log,
      PowerSeries.subst_pow PowerSeries.HasSubst.log,
      PowerSeries.subst_X PowerSeries.HasSubst.log, hexp_log, mul_comm ((PowerSeries.log R) ^ j),
      ← mul_smul_comm, ← PowerSeries.stirlingFirstPow_eq_inv_factorial_smul_log_pow]
  rw [← hg_subst]
  ext i
  rw [coeff_msn1EGF, PowerSeries.coeff_subst' PowerSeries.HasSubst.log g i]
  have hsupp :
      Function.support (fun r : ℕ ↦
        PowerSeries.coeff r g • PowerSeries.coeff i ((PowerSeries.log R) ^ r)) ⊆
          (Finset.Icc j i : Set ℕ) := by
    intro r hr
    rw [Function.mem_support] at hr
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hjr
      have h0 : PowerSeries.coeff r g = 0 := by
        dsimp only [g]
        rw [map_smul, PowerSeries.coeff_X_pow_mul',
          ite_eq_right_iff.mpr (fun h ↦ absurd h hjr), smul_zero]
      exact hr (by simp [h0])
    · by_contra hri
      have h0 : PowerSeries.coeff i ((PowerSeries.log R) ^ r) = 0 := by
        rw [PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, map_smul,
          PowerSeries.coeff_stirlingFirstPow,
          Nat.signedStirlingFirst_eq_zero_of_lt (not_le.mp hri)]
        simp
      exact hr (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ hsupp, msn1Nat_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hjr, _⟩ := Finset.mem_Icc.mp hr
  dsimp only [g]
  rw [map_smul, PowerSeries.coeff_X_pow_mul', ite_eq_left hjr,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, map_smul,
    PowerSeries.coeff_stirlingFirstPow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hq :
      algebraMap ℚ R (1 / (j.factorial : ℚ)) *
        ((-k) ^ (r - j) * algebraMap ℚ R (1 / ((r - j).factorial : ℚ))) *
        ((r.factorial : R) *
          algebraMap ℚ R ((Nat.signedStirlingFirst i r : ℚ) / (i.factorial : ℚ))) =
        (algebraMap ℚ R (1 / (j.factorial : ℚ) * (1 / ((r - j).factorial : ℚ)) *
          (r.factorial : ℚ))) * (-k) ^ (r - j) *
          (algebraMap ℚ R (1 / (i.factorial : ℚ)) * (Nat.signedStirlingFirst i r : R)) := by
    simp only [div_eq_mul_inv, one_mul, map_mul, map_natCast, map_intCast]
    ring
  rw [hq, inv_factorial_mul_sub_mul_eq_choose hjr, map_natCast]
  ring

private lemma taylorSeries_complex_one_add_cpow_zero (a : ℂ) :
    TauCeti.taylorSeries (fun w : ℂ ↦ (1 + w) ^ a) 0 = PowerSeries.binomialSeries ℂ a := by
  ext n
  rw [Complex.one_add_cpow_hasFPowerSeriesAt_zero.coeff_taylorSeries,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  simp [_root_.binomialSeries, FormalMultilinearSeries.coeff_ofScalars]

private lemma taylorSeries_complex_log_one_add_zero :
    TauCeti.taylorSeries (fun w : ℂ ↦ Complex.log (1 + w)) 0 = PowerSeries.log ℂ := by
  ext n
  rw [hasFPowerSeriesAt_clog_one_add.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_log]
  cases n with
  | zero => simp
  | succ n => simp [eq_ratCast, pow_add]

private lemma hasSum_complex_msn1Nat_div_factorial (j : ℕ) (k : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun i : ℕ ↦ msn1Nat i j k * z ^ i / (i.factorial : ℂ))
      ((1 + z) ^ (-k) * Complex.log (1 + z) ^ j / (j.factorial : ℂ)) := by
  let f₁ : ℂ → ℂ := fun w ↦ (1 + w) ^ (-k)
  let f₂ : ℂ → ℂ := fun w ↦ Complex.log (1 + w)
  let F : ℂ → ℂ := f₁ * f₂ ^ j
  have hf₁_an : AnalyticAt ℂ f₁ 0 := Complex.one_add_cpow_hasFPowerSeriesAt_zero.analyticAt
  have hf₂_an : AnalyticAt ℂ f₂ 0 :=
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w) 0).clog (by simp)
  have hF_an : AnalyticAt ℂ F 0 := hf₁_an.mul (hf₂_an.pow j)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw_slit : 1 + w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_of_norm_lt_one (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w) w := by fun_prop
    have hd1 : DifferentiableAt ℂ f₁ w := (ha1.cpow analyticAt_const hw_slit).differentiableAt
    have hd2 : DifferentiableAt ℂ (f₂ ^ j) w := ((ha1.clog hw_slit).pow j).differentiableAt
    exact (hd1.mul hd2).differentiableWithinAt
  have hts : TauCeti.taylorSeries F 0 = (j.factorial : ℂ) • msn1EGF ℂ j k := by
    dsimp [F]
    rw [TauCeti.taylorSeries_mul hf₁_an (hf₂_an.pow j), TauCeti.taylorSeries_pow hf₂_an j,
      taylorSeries_complex_one_add_cpow_zero (-k), taylorSeries_complex_log_one_add_zero,
      PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, mul_smul_comm,
      ← msn1EGF_eq_binomialSeries_mul_stirlingFirstPow]
  have hball :=
    Complex.hasSum_taylorSeries_on_ball hF_diff (Metric.mem_ball.mpr (by simpa using hz))
  have hscaled : HasSum (fun i : ℕ ↦
      (j.factorial : ℂ) * (msn1Nat i j k * z ^ i / (i.factorial : ℂ))) (F z) := by
    refine hball.congr_fun fun i ↦ ?_
    have hcoeff : (i.factorial : ℂ)⁻¹ * iteratedDeriv i F 0 =
        PowerSeries.coeff i (TauCeti.taylorSeries F 0) := by
      rw [hF_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
        div_eq_inv_mul]
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff, hts, map_smul,
      coeff_msn1EGF, smul_eq_mul, eq_ratCast]
    push_cast
    ring
  have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simpa [F, f₁, f₂, mul_div_cancel_left₀ _ hj0] using hscaled.div_const (j.factorial : ℂ)

/-- Real exponential generating series
$\sum_{i=0}^{\infty} c_{i, j, k} \frac{x^i}{i!} =
\left(\frac{1}{1 + x}\right)^k \frac{(\ln(1 + x))^j}{j!}$
for all `j : ℕ`, `k : ℝ`, and `|x| < 1`. -/
theorem hasSum_msn1Nat_div_factorial (j : ℕ) (k : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i : ℕ ↦ msn1Nat i j k * x ^ i / (i.factorial : ℝ))
      ((1 / (1 + x)) ^ k * (Real.log (1 + x)) ^ j / (j.factorial : ℝ)) := by
  have hz : ‖(x : ℂ)‖ < 1 := by simpa using hx
  have hC := Complex.hasSum_re (hasSum_complex_msn1Nat_div_factorial j (k : ℂ) hz)
  have hpos : 0 ≤ 1 + x := by linarith [(abs_lt.mp hx).1]
  have hcpow : (1 + (x : ℂ)) ^ (-(k : ℂ)) = (((1 / (1 + x)) ^ k : ℝ) : ℂ) := by
    have hrpow : (1 + x) ^ (-k) = (1 / (1 + x)) ^ k := by
      rw [one_div, Real.inv_rpow hpos, Real.rpow_neg hpos]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow hpos, hrpow]
  have hclog : Complex.log (1 + (x : ℂ)) = (Real.log (1 + x) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_log hpos]
  refine (hC.congr_fun fun i ↦ ?_).trans_eq ?_
  · have hm := map_msn1Nat Complex.ofRealHom i j k
    simp only [Complex.ofRealHom_eq_coe] at hm
    have hterm :
        msn1Nat i j (k : ℂ) * (x : ℂ) ^ i / (i.factorial : ℂ) =
          ((msn1Nat i j k * x ^ i / (i.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rw [hm]
    rw [hterm, Complex.ofReal_re]
  · have hlim :
        (((1 / (1 + x)) ^ k : ℝ) : ℂ) * (Real.log (1 + x) : ℂ) ^ j / (j.factorial : ℂ) =
          ((((1 / (1 + x)) ^ k * (Real.log (1 + x)) ^ j / (j.factorial : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcpow, hclog, hlim, Complex.ofReal_re]

/-- Shifted real exponential generating series
$\sum_{i=j}^{\infty} c_{i, j, k} \frac{x^i}{i!} =
\left(\frac{1}{1 + x}\right)^k \frac{(\ln(1 + x))^j}{j!}$
indexed from `i = j` via `i + j` for all `j : ℕ`, `k : ℝ`, and `|x| < 1`. -/
theorem hasSum_msn1Nat_add_div_factorial (j : ℕ) (k : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i : ℕ ↦ msn1Nat (i + j) j k * x ^ (i + j) / ((i + j).factorial : ℝ))
      ((1 / (1 + x)) ^ k * (Real.log (1 + x)) ^ j / (j.factorial : ℝ)) := by
  rw [hasSum_nat_add_iff (f := fun i : ℕ ↦ msn1Nat i j k * x ^ i / (i.factorial : ℝ)) j]
  have hinit :
      ∑ i ∈ Finset.range j, msn1Nat i j k * x ^ i / (i.factorial : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [msn1Nat_eq_zero_of_lt (Finset.mem_range.mp hi), zero_mul, zero_div]
  rw [hinit, add_zero]
  exact hasSum_msn1Nat_div_factorial j k hx

end EGF

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness over `ℝ` for ordinary and exponential generating functions: verifies
polynomial evaluation of `msn1GenPoly`, shifted monomial expansion, and convergent exponential
generating summation at `x = 1 / 2`, `k = 1 / 2`. -/
theorem exists_msn1_genFun_witness :
    (msn1GenPoly ℝ 2 (3 : ℝ)).eval (5 : ℝ) = 2 ∧
      (3 - (1 / 2 : ℝ)) ^ 2 =
        ∑ r ∈ Finset.range 3,
          (Nat.stirlingSecond 2 r : ℝ) * (msn1GenPoly ℝ r (1 / 2 : ℝ)).eval 3 ∧
      HasSum (fun i : ℕ ↦ msn1Nat i 1 (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i / (i.factorial : ℝ))
        ((1 / (1 + (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) * (Real.log (1 + (1 / 2 : ℝ))) ^ 1 /
          ((1 : ℕ).factorial : ℝ)) := by
  refine ⟨?_, ?_, hasSum_msn1Nat_div_factorial 1 (1 / 2) (by norm_num)⟩
  · rw [msn1GenPoly_eval, descPochhammer_succ_right, descPochhammer_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    norm_num
  · simpa only [show (3 : ℕ) = 2 + 1 from rfl] using
      sub_pow_eq_sum_stirlingSecond_mul_msn1GenPoly_eval 2 (1 / 2 : ℝ) 3

end Papers.arxiv_2310_12607
