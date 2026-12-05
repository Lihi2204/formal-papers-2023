module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nguyen, "Polynomial formulations of
   Multivariable Arithmetic Progressions of Alternating Powers", arXiv:2312.00974,
   https://arxiv.org/abs/2312.00974. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00974.GeneralizedEulerZetaHankel
public import Papers.arxiv_2312_00974.TwistedEulerMaclaurin
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotics of Generalized Euler–Zeta Functions and Alternating Power Sums

This module establishes the algebraic bridge between the multivariable star twisted Bernoulli
coefficients `mvTwistedBernoulliStar` and the generalized Euler polynomials `genEulerPoly`, and
derives the repaired asymptotic expansions for `genEulerZetaCont (-s) x (2π i / k) A` and
multivariable arithmetic-progression alternating power sums. Joint intended-domain non-vacuity and
counterexamples to unamended statements are proved in `Papers.arxiv_2312_00974.AsymptoticsErrata`.

## Main declarations

- `ascPochhammer_eval_add_one_ne_zero_of_neg_one_lt_re`,
  `mvTwistedBernoulliStar_add_eq_genEulerPoly`, `twistedBernoulliStarSum_eq_taylorPoly`:
  Pochhammer nonvanishing and algebraic bridge between `mvTwistedBernoulliStar` and `genEulerPoly`
- `theorem4_bound`, `theorem4_asymptotic`, `theorem4_eulerZeta`: repaired asymptotic expansion for
  `genEulerZetaCont` and its specialization to `eulerZeta`
- `theorem3_bound`, `theorem3_asymptotic`: repaired asymptotic expansion for multivariable
  exponential/alternating power sums

## Source correspondence

- `main.tex` (Section 1, lines 229–245; Section 4, lines 406–479):
  repaired Theorems 3 and 4 via the Mellin Taylor-subtracted representation and algebraic generating
  series correspondence.

## Formalization notes

In `main.tex` (lines 229–245, 406–479):
1. Theorem 4 writes the prefactor $2^r / (k^{r-1} (s+2)_{r-1})$, shift $x - A \cdot 1_r$, and
   truncation $q = \lceil \mathrm{Re}(s) \rceil$ with error $O(x^{\mathrm{Re}(s)-q+2})$. The true
   prefactor is $2^r / ((-k)^r (s+1)_r)$, the true shift is $x - k (A \cdot 1_r)$, and for
   $M \ge 1$ with $\mathrm{Re}(s) < M$, truncating `twistedBernoulliStarSum` at $M + r - 1$ gives
   $M$ nonzero terms and remainder $O(x^{\mathrm{Re}(s)-M})$.
2. Theorem 3 likewise omits the $(-1)^r / k$ factor and uses $(s+2)_{r-1}$, omits the
   $-k(A \cdot 1_r)$ shift inside $C^*_{s+r, \dots}$, drops $1/2^r$ from $\zeta_E(-s, x; A)$ in
   the proof, and truncates at $q = \lceil \mathrm{Re}(s) \rceil$, which vanishes identically when
   $r \ge 2$ and $q < r$ and fails to give $O(N_{\min}^{\mathrm{Re}(s)-q+2})$.
-/

@[expose] public section

namespace Papers.arxiv_2312_00974

open Asymptotics Complex Filter Finset MeasureTheory Set
open scoped BigOperators Interval Topology

/-! ### 1. Algebraic Bridge (`mvTwistedBernoulliStar` ↔ `genEulerPoly`) -/

section AlgebraicBridge

private lemma rescale_C_apply (r c : ℂ) :
    PowerSeries.rescale r (PowerSeries.C c) = PowerSeries.C c := by
  ext n; cases n <;> simp

private lemma exp_two_pi_I_mul_div_ne_one {k : ℕ} (hk : 0 < k) {a : ℤ} (ha : ¬ (k : ℤ) ∣ a) :
    Complex.exp ((a : ℂ) * (2 * Real.pi * Complex.I / k)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have haC : (a : ℂ) = ((m * k : ℤ) : ℂ) := mul_left_cancel₀ Complex.two_pi_I_ne_zero (by
    have hmul := congrArg (· * (k : ℂ)) hm
    have h1 : (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / k) * k =
        (2 * Real.pi * Complex.I) * (a : ℂ) := by field_simp [hk0]
    have h2 : (m : ℂ) * (2 * Real.pi * Complex.I) * k =
        (2 * Real.pi * Complex.I) * ((m * k : ℤ) : ℂ) := by push_cast; ring
    rw [← h1, ← h2]; exact hmul)
  exact ha ⟨m, by rw [Int.cast_injective haC, mul_comm]⟩

private lemma rescale_exp_sum_univ {r : ℕ} (y : Fin r → ℂ) :
    ∏ p : Fin r, PowerSeries.rescale (y p) (PowerSeries.exp ℂ) =
      PowerSeries.rescale (∑ p : Fin r, y p) (PowerSeries.exp ℂ) := by
  induction r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty,
      PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one]
  | succ r ih =>
    rw [Fin.prod_univ_succ, ih, Fin.sum_univ_succ, ← PowerSeries.exp_mul_exp_eq_exp_add]

private lemma ascPochhammer_eval_eq_prod_range {R : Type*} [CommRing R] (r : ℕ) (z : R) :
    (ascPochhammer R r).eval z = ∏ i ∈ Finset.range r, (z + (i : R)) := by
  induction r with
  | zero => simp
  | succ r ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- For $\mathrm{Re}(s) > -1$ and any $r \in \mathbb{N}$, the Pochhammer factor $(s + 1)_r$ is
nonzero. -/
theorem ascPochhammer_eval_add_one_ne_zero_of_neg_one_lt_re (r : ℕ) {s : ℂ} (hs : -1 < s.re) :
    (ascPochhammer ℂ r).eval (s + 1) ≠ 0 := by
  rw [ascPochhammer_eval_eq_prod_range]
  refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) i]

private lemma ring_choose_add_mul_factorial {s : ℂ} {r m : ℕ} :
    Ring.choose (s + (r : ℂ)) (r + m) * (((r + m).factorial : ℕ) : ℂ) =
      (ascPochhammer ℂ r).eval (s + 1) * (m.factorial : ℂ) * Ring.choose s m := by
  have h1 := congrArg (fun x : ℂ ↦ x * (r.factorial : ℂ) * (m.factorial : ℂ))
    (Ring.choose_add_smul_choose s m r)
  simp only [nsmul_eq_mul, add_comm m r] at h1
  have hch : (Nat.choose (r + m) r : ℂ) * (r.factorial : ℂ) * (m.factorial : ℂ) =
      (((r + m).factorial : ℕ) : ℂ) := by
    have hch0 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r m)
    rw [Nat.add_sub_cancel_left] at hch0
    exact_mod_cast hch0
  have hpoch : Ring.choose (s + (r : ℂ)) r * (r.factorial : ℂ) =
      (ascPochhammer ℂ r).eval (s + 1) := by
    have hd := Ring.descPochhammer_eq_factorial_smul_choose (s + (r : ℂ)) r
    rw [nsmul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval] at hd
    rw [mul_comm _ (r.factorial : ℂ), ← hd]
    congr 1; ring
  calc Ring.choose (s + (r : ℂ)) (r + m) * (((r + m).factorial : ℕ) : ℂ)
      = Ring.choose (s + (r : ℂ)) (r + m) *
          ((Nat.choose (r + m) r : ℂ) * (r.factorial : ℂ) * (m.factorial : ℂ)) := by rw [← hch]
    _ = ((Nat.choose (r + m) r : ℂ) * Ring.choose (s + (r : ℂ)) (r + m)) *
          (r.factorial : ℂ) * (m.factorial : ℂ) := by ring
    _ = (Ring.choose (s + (r : ℂ)) r * Ring.choose s m) *
          (r.factorial : ℂ) * (m.factorial : ℂ) := by rw [h1]
    _ = (Ring.choose (s + (r : ℂ)) r * (r.factorial : ℂ)) * (m.factorial : ℂ) *
          Ring.choose s m := by ring
    _ = (ascPochhammer ℂ r).eval (s + 1) * (m.factorial : ℂ) * Ring.choose s m := by rw [hpoch]

/-- Algebraic correspondence between the multivariable star twisted Bernoulli coefficients
$C^*_{r+m, k}(A)$ and the generalized Euler polynomials $E_m(k \sum A_p, 2\pi i / k; A)$. -/
theorem mvTwistedBernoulliStar_add_eq_genEulerPoly {r k : ℕ} (hk : 0 < k) (m : ℕ)
    {A : Fin r → ℤ} (hA : ∀ p : Fin r, ¬ (k : ℤ) ∣ A p) :
    (2 : ℂ) ^ r * (-(k : ℂ)) ^ (r + m) / ((r + m).factorial : ℂ) *
        mvTwistedBernoulliStar (r + m) k A =
      (-(k : ℂ)) ^ r / (m.factorial : ℂ) *
        (genEulerPoly (2 * Real.pi * Complex.I / k) (fun p ↦ (A p : ℂ)) m).eval
          ((k : ℂ) * ∑ p : Fin r, (A p : ℂ)) := by
  let c : ℂ := 2 * Real.pi * Complex.I / k
  let AC : Fin r → ℂ := fun p ↦ (A p : ℂ)
  let G : PowerSeries ℂ :=
    PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * mvTwistedBernoulliStar n k A
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hc : ∀ p : Fin r, Complex.exp (AC p * c) ≠ 1 :=
    fun p ↦ exp_two_pi_I_mul_div_ne_one hk (hA p)
  have hegf := congrArg (PowerSeries.rescale (-(k : ℂ)))
    (mvTwistedBernoulliStar_egf_formal hk hA)
  change PowerSeries.rescale (-(k : ℂ))
      ((∏ p : Fin r, (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (A p : ℂ) / k)) *
          PowerSeries.rescale (-(A p : ℂ) / k) (PowerSeries.exp ℂ) - 1)) * G) = _ at hegf
  rw [map_mul, map_prod, map_prod] at hegf
  have hL_prod : (∏ p : Fin r, PowerSeries.rescale (-(k : ℂ))
        (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (A p : ℂ) / k)) *
          PowerSeries.rescale (-(A p : ℂ) / k) (PowerSeries.exp ℂ) - 1)) =
      (-1 : PowerSeries ℂ) ^ r * ∏ p : Fin r, (1 - PowerSeries.C (Complex.exp (AC p * c)) *
        PowerSeries.rescale (AC p) (PowerSeries.exp ℂ)) := by
    rw [show (-1 : PowerSeries ℂ) ^ r = ∏ _p : Fin r, (-1 : PowerSeries ℂ) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [map_sub, map_mul, map_one, rescale_C_apply, PowerSeries.rescale_rescale]
    rw [show (-(A p : ℂ) / k * -(k : ℂ)) = AC p by dsimp [AC]; field_simp [hk0],
      show 2 * Real.pi * Complex.I * (A p : ℂ) / k = AC p * c by dsimp [AC, c]; ring]
    ring
  have hR_prod : (∏ p : Fin r, PowerSeries.rescale (-(k : ℂ))
        (-PowerSeries.X * PowerSeries.rescale (-(A p : ℂ)) (PowerSeries.exp ℂ))) =
      PowerSeries.C ((k : ℂ) ^ r) * PowerSeries.X ^ r *
        PowerSeries.rescale ((k : ℂ) * ∑ p : Fin r, AC p) (PowerSeries.exp ℂ) := by
    have hfac : ∀ p : Fin r, PowerSeries.rescale (-(k : ℂ))
        (-PowerSeries.X * PowerSeries.rescale (-(A p : ℂ)) (PowerSeries.exp ℂ)) =
        (PowerSeries.C (k : ℂ) * PowerSeries.X) *
          PowerSeries.rescale ((k : ℂ) * AC p) (PowerSeries.exp ℂ) := fun p ↦ by
      simp only [map_mul, map_neg, PowerSeries.rescale_X, PowerSeries.rescale_rescale]
      rw [show (-(A p : ℂ) * -(k : ℂ)) = (k : ℂ) * AC p by dsimp [AC]; ring]
      simp only [neg_mul, neg_neg]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [rescale_exp_sum_univ, ← map_pow, ← Finset.mul_sum]
  rw [hL_prod, hR_prod] at hegf
  have hmul := congrArg (· * genEulerNumberSeries c AC) hegf
  have hL_simp : ((-1 : PowerSeries ℂ) ^ r * ∏ p : Fin r,
        (1 - PowerSeries.C (Complex.exp (AC p * c)) *
          PowerSeries.rescale (AC p) (PowerSeries.exp ℂ))) *
      PowerSeries.rescale (-(k : ℂ)) G * genEulerNumberSeries c AC =
      (-1 : PowerSeries ℂ) ^ r * (2 : PowerSeries ℂ) ^ r * PowerSeries.rescale (-(k : ℂ)) G := by
    calc ((-1 : PowerSeries ℂ) ^ r * ∏ p : Fin r, (1 - PowerSeries.C (Complex.exp (AC p * c)) *
          PowerSeries.rescale (AC p) (PowerSeries.exp ℂ))) *
        PowerSeries.rescale (-(k : ℂ)) G * genEulerNumberSeries c AC
        = (-1 : PowerSeries ℂ) ^ r * ((∏ p : Fin r, (1 - PowerSeries.C (Complex.exp (AC p * c)) *
            PowerSeries.rescale (AC p) (PowerSeries.exp ℂ))) * genEulerNumberSeries c AC) *
          PowerSeries.rescale (-(k : ℂ)) G := by ring
      _ = (-1 : PowerSeries ℂ) ^ r * (2 : PowerSeries ℂ) ^ r *
            PowerSeries.rescale (-(k : ℂ)) G := by rw [mul_genEulerNumberSeries hc]
  have hR_simp : PowerSeries.C ((k : ℂ) ^ r) * PowerSeries.X ^ r *
      PowerSeries.rescale ((k : ℂ) * ∑ p : Fin r, AC p) (PowerSeries.exp ℂ) *
      genEulerNumberSeries c AC =
      PowerSeries.C ((k : ℂ) ^ r) *
        (genEulerPolySeries ((k : ℂ) * ∑ p : Fin r, AC p) c AC * PowerSeries.X ^ r) := by
    rw [genEulerPolySeries_def]; ring
  rw [hL_simp, hR_simp] at hmul
  have hcoeff := congrArg (fun P : PowerSeries ℂ ↦ (-1 : ℂ) ^ r * PowerSeries.coeff (r + m) P) hmul
  have hcoeff_L : (-1 : ℂ) ^ r * PowerSeries.coeff (r + m)
      ((-1 : PowerSeries ℂ) ^ r * (2 : PowerSeries ℂ) ^ r * PowerSeries.rescale (-(k : ℂ)) G) =
      (2 : ℂ) ^ r * (-(k : ℂ)) ^ (r + m) / ((r + m).factorial : ℂ) *
        mvTwistedBernoulliStar (r + m) k A := by
    have hpow2 : ((-1 : PowerSeries ℂ) ^ r * (2 : PowerSeries ℂ) ^ r) =
        PowerSeries.C ((-1 : ℂ) ^ r * (2 : ℂ) ^ r) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_ofNat]
    rw [hpow2, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
    simp only [G, PowerSeries.coeff_mk]
    rw [← mul_assoc ((-1 : ℂ) ^ r), ← mul_assoc ((-1 : ℂ) ^ r), ← mul_pow,
      show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul]
    ring
  have hcoeff_R : (-1 : ℂ) ^ r * PowerSeries.coeff (r + m) (PowerSeries.C ((k : ℂ) ^ r) *
      (genEulerPolySeries ((k : ℂ) * ∑ p : Fin r, AC p) c AC * PowerSeries.X ^ r)) =
      (-(k : ℂ)) ^ r / (m.factorial : ℂ) *
        (genEulerPoly c AC m).eval ((k : ℂ) * ∑ p : Fin r, AC p) := by
    rw [PowerSeries.coeff_C_mul, add_comm r m, PowerSeries.coeff_mul_X_pow,
      coeff_genEulerPolySeries]
    rw [show (-(k : ℂ)) ^ r = (-1 : ℂ) ^ r * (k : ℂ) ^ r by rw [← mul_pow]; ring]
    ring
  rw [hcoeff_L, hcoeff_R] at hcoeff
  exact hcoeff

/-- Polynomial formulation relating `twistedBernoulliStarSum` to the truncated Taylor polynomial
of the generalized Euler kernel at basepoint $k \sum_{p=0}^{r-1} A_p$. -/
theorem twistedBernoulliStarSum_eq_taylorPoly {r k M : ℕ} (hk : 0 < k) (hM : 1 ≤ M) (s x : ℂ)
    {A : Fin r → ℤ} (hA : ∀ p : Fin r, ¬ (k : ℤ) ∣ A p)
    (hs : ∀ i ∈ Finset.range r, s + 1 + (i : ℂ) ≠ 0) :
    (2 : ℂ) ^ r / ((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)) *
        twistedBernoulliStarSum (s + r) (M + r - 1) k x A =
      ∑ m ∈ Finset.range M,
        Ring.choose s m *
          (genEulerPoly (2 * Real.pi * Complex.I / k) (fun p ↦ (A p : ℂ)) m).eval
            ((k : ℂ) * ∑ p : Fin r, (A p : ℂ)) *
          x ^ (s - (m : ℂ)) := by
  have hP_ne : (ascPochhammer ℂ r).eval (s + 1) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ hs i hi
  have hk_ne : (-(k : ℂ)) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hk.ne'))
  rw [twistedBernoulliStarSum_def, Finset.mul_sum, show M + r - 1 + 1 = r + M by omega,
    Finset.sum_range_add]
  have hzero : ∑ j ∈ Finset.range r,
      (2 : ℂ) ^ r / ((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)) *
        ((-(k : ℂ)) ^ j * Ring.choose (s + (r : ℂ)) j * mvTwistedBernoulliStar j k A *
          x ^ (s + (r : ℂ) - (j : ℂ))) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [mvTwistedBernoulliStar_eq_zero_of_lt (Finset.mem_range.mp hj), mul_zero, zero_mul,
        mul_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hrm_ne : (((r + m).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + m))
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hbridge := mvTwistedBernoulliStar_add_eq_genEulerPoly hk m hA
  have hchoose := ring_choose_add_mul_factorial (s := s) (r := r) (m := m)
  have hexp : s + (r : ℂ) - ((r + m : ℕ) : ℂ) = s - (m : ℂ) := by push_cast; ring
  rw [hexp]
  have hcoeff_eq : (2 : ℂ) ^ r / ((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)) *
      ((-(k : ℂ)) ^ (r + m) * Ring.choose (s + (r : ℂ)) (r + m) *
        mvTwistedBernoulliStar (r + m) k A) =
      Ring.choose s m *
        (genEulerPoly (2 * Real.pi * Complex.I / k) (fun p ↦ (A p : ℂ)) m).eval
          ((k : ℂ) * ∑ p : Fin r, (A p : ℂ)) := by
    calc (2 : ℂ) ^ r / ((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)) *
          ((-(k : ℂ)) ^ (r + m) * Ring.choose (s + (r : ℂ)) (r + m) *
            mvTwistedBernoulliStar (r + m) k A)
        = (Ring.choose (s + (r : ℂ)) (r + m) * (((r + m).factorial : ℕ) : ℂ)) /
            ((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)) *
            ((2 : ℂ) ^ r * (-(k : ℂ)) ^ (r + m) / ((r + m).factorial : ℂ) *
              mvTwistedBernoulliStar (r + m) k A) := by
          field_simp [hk_ne, hP_ne, hrm_ne]
      _ = ((ascPochhammer ℂ r).eval (s + 1) * (m.factorial : ℂ) * Ring.choose s m) /
            ((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)) *
            ((-(k : ℂ)) ^ r / (m.factorial : ℂ) *
              (genEulerPoly (2 * Real.pi * Complex.I / k) (fun p ↦ (A p : ℂ)) m).eval
                ((k : ℂ) * ∑ p : Fin r, (A p : ℂ))) := by rw [hchoose, hbridge]
      _ = Ring.choose s m *
            (genEulerPoly (2 * Real.pi * Complex.I / k) (fun p ↦ (A p : ℂ)) m).eval
              ((k : ℂ) * ∑ p : Fin r, (A p : ℂ)) := by
          field_simp [hk_ne, hP_ne, hm_ne]
  linear_combination x ^ (s - (m : ℂ)) * hcoeff_eq

end AlgebraicBridge

/-! ### 2. Repaired Theorem 4 (`genEulerZetaCont` Asymptotics) -/

section TheoremFour

private lemma c_re_eq_zero (k : ℕ) : (2 * Real.pi * Complex.I / k : ℂ).re = 0 := by
  rw [show (2 * Real.pi * Complex.I / k : ℂ) = ((2 * Real.pi / k : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  simp

private lemma one_sub_exp_mul_ne_zero_re {a t : ℝ} {c : ℂ} (ha : 0 < a) (ht : 0 < t)
    (hc : c.re ≤ 0) : 1 - Complex.exp ((a : ℂ) * (-(t : ℂ) + c)) ≠ 0 := fun h0 ↦ by
  have h := congr_arg norm (sub_eq_zero.mp h0).symm
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff,
    show ((a : ℂ) * (-(t : ℂ) + c)).re = a * (-t + c.re) by simp] at h
  nlinarith

private lemma continuousOn_genEulerKernel_neg_aux {r : ℕ} {c : ℂ} {A : Fin r → ℝ}
    (hc_re : c.re ≤ 0) (hA : ∀ l, 0 < A l) (y : ℝ) :
    ContinuousOn (fun t : ℝ ↦ genEulerKernel (y : ℂ) c (fun l ↦ (A l : ℂ)) (-t)) (Set.Ioi 0) :=
  fun t ht ↦ ContinuousAt.continuousWithinAt (by
    simp_rw [genEulerKernel_def]
    exact ContinuousAt.div (by fun_prop) (by fun_prop)
      (Finset.prod_ne_zero_iff.mpr fun l _ ↦ one_sub_exp_mul_ne_zero_re (hA l) ht hc_re))

/-- Repaired Theorem 4 (explicit uniform bound): for `1 < k`, `1 ≤ M`, `-1 < s.re < M`, and
positive integer weights `A` not divisible by `k`, there exists `C > 0` such that for all real
`x > k * ∑ p, A p`,
`‖ζ_E(-s, x, 2π i / k; A) - 2^r / ((-k)^r (s+1)_r) * C^*_{s+r, M+r-1, k}(x - k ∑ A_p; A)‖
 ≤ C * (x - k ∑ A_p)^{Re(s) - M}`. -/
theorem theorem4_bound {r k M : ℕ} (hk : 1 < k) (hM : 1 ≤ M) {s : ℂ} (hs1 : -1 < s.re)
    (hsM : s.re < (M : ℝ)) {A : Fin r → ℕ} (hA_pos : ∀ p : Fin r, 0 < A p)
    (hA_ndvd : ∀ p : Fin r, ¬ k ∣ A p) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, (k : ℝ) * ∑ p : Fin r, (A p : ℝ) < x →
      ‖genEulerZetaCont (-s) x (2 * Real.pi * Complex.I / k) (fun p ↦ (A p : ℝ)) -
          (2 : ℂ) ^ r / ((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)) *
            twistedBernoulliStarSum (s + r) (M + r - 1) k
              (((x - (k : ℝ) * ∑ p : Fin r, (A p : ℝ) : ℝ) : ℂ)) (fun p ↦ (A p : ℤ))‖ ≤
        C * (x - (k : ℝ) * ∑ p : Fin r, (A p : ℝ)) ^ (s.re - (M : ℝ)) := by
  let c : ℂ := 2 * Real.pi * Complex.I / k
  let y₀ : ℝ := (k : ℝ) * ∑ p : Fin r, (A p : ℝ)
  let AR : Fin r → ℝ := fun p ↦ (A p : ℝ)
  let AZ : Fin r → ℤ := fun p ↦ (A p : ℤ)
  let AC : Fin r → ℂ := fun p ↦ (A p : ℂ)
  have hk0 : 0 < k := lt_trans Nat.zero_lt_one hk
  have hy₀_nn : 0 ≤ y₀ := by dsimp [y₀]; positivity
  have hAR_pos : ∀ p : Fin r, 0 < AR p := fun p ↦ Nat.cast_pos.mpr (hA_pos p)
  have hc_re : c.re ≤ 0 := by dsimp [c]; rw [c_re_eq_zero k]
  have hAZ_ndvd : ∀ p : Fin r, ¬ (k : ℤ) ∣ AZ p := fun p h ↦ hA_ndvd p (Int.ofNat_dvd.mp h)
  have hc_ne : ∀ p : Fin r, Complex.exp ((AR p : ℂ) * c) ≠ 1 := fun p ↦ by
    simpa [AR, AZ, c] using exp_two_pi_I_mul_div_ne_one hk0 (hAZ_ndvd p)
  have hs_range : ∀ i ∈ Finset.range r, s + 1 + (i : ℂ) ≠ 0 := fun i _ h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) i]
  obtain ⟨K, hK0, hK⟩ := exists_norm_genEulerKernel_sub_taylor_le M hy₀_nn hAR_pos hc_re hc_ne
  have ha_pos : 0 < (M : ℝ) - s.re := sub_pos.mpr hsM
  let C : ℝ := ‖(Complex.Gamma (-s))⁻¹‖ * K * Real.Gamma ((M : ℝ) - s.re) + 1
  have hC0 : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC0, fun x hx ↦ ?_⟩
  have hM_re : -(M : ℝ) < (-s).re := by simp [Complex.neg_re]; linarith
  have hmellin := taylorSubtractedMellin_eq_genEulerZetaCont M hy₀_nn hx hAR_pos hc_re hc_ne hM_re
  rw [← hmellin, taylorSubtractedMellin_def]
  have hpoly : ∑ m ∈ Finset.range M,
        Ring.choose (-(-s)) m * (genEulerPoly c (fun l ↦ (AR l : ℂ)) m).eval (y₀ : ℂ) *
          ((x - y₀ : ℝ) : ℂ) ^ (-(-s) - (m : ℂ)) =
      (2 : ℂ) ^ r / ((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)) *
        twistedBernoulliStarSum (s + r) (M + r - 1) k (((x - y₀ : ℝ) : ℂ)) AZ := by
    have hy₀C : (y₀ : ℂ) = (k : ℂ) * ∑ p : Fin r, (AZ p : ℂ) := by dsimp [y₀, AZ]; push_cast; rfl
    have hAC : (fun l : Fin r ↦ (AR l : ℂ)) = fun p : Fin r ↦ (AZ p : ℂ) := by
      ext p; dsimp [AR, AZ]; simp
    simp_rw [neg_neg, hy₀C, hAC]
    exact (twistedBernoulliStarSum_eq_taylorPoly hk0 hM s (((x - y₀ : ℝ) : ℂ))
      hAZ_ndvd hs_range).symm
  rw [hpoly, add_sub_cancel_left]
  let rem : ℝ → ℂ := fun t ↦ genEulerKernel (y₀ : ℂ) c (fun l ↦ (AR l : ℂ)) (-t) -
    ∑ m ∈ Finset.range M, (genEulerPoly c (fun l ↦ (AR l : ℂ)) m).eval (y₀ : ℂ) *
      ((-t : ℂ) ^ m / (m.factorial : ℂ))
  let F : ℝ → ℂ := fun t ↦ (Real.exp (-(x - y₀) * t) : ℂ) * (t : ℂ) ^ (-s - 1) * rem t
  let G : ℝ → ℝ := fun t ↦ K * (t ^ ((M : ℝ) - s.re - 1) * Real.exp (-(x - y₀) * t))
  have hxy_pos : 0 < x - y₀ := sub_pos.mpr hx
  have hG_int : IntegrableOn G (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (M : ℝ) - s.re - 1) (p := 1) (b := x - y₀)
      (by linarith) zero_lt_one hxy_pos |>.congr_fun (fun t _ ↦ by
        rw [Real.rpow_one]) measurableSet_Ioi).const_mul K
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Set.Ioi 0)) := by
    refine (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn.mul
      (Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr ht)).mul
      ((continuousOn_genEulerKernel_neg_aux hc_re hAR_pos y₀).sub
        (by fun_prop))).aestronglyMeasurable measurableSet_Ioi
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ‖F t‖ ≤ G t := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hrem := hK t ht0.le
    change ‖rem t‖ ≤ K * t ^ M at hrem
    dsimp only [F, G]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.neg_re, Complex.one_re]
    calc Real.exp (-(x - y₀) * t) * t ^ (-s.re - 1) * ‖rem t‖
        ≤ Real.exp (-(x - y₀) * t) * t ^ (-s.re - 1) * (K * t ^ M) := by gcongr
      _ = K * (t ^ ((M : ℝ) - s.re - 1) * Real.exp (-(x - y₀) * t)) := by
          rw [← Real.rpow_natCast t M]
          have hpow : t ^ (-s.re - 1) * t ^ (M : ℝ) = t ^ ((M : ℝ) - s.re - 1) := by
            rw [← Real.rpow_add ht0]; congr 1; ring
          linear_combination K * Real.exp (-(x - y₀) * t) * hpow
  have hF_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖F t‖ ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hpt t ht
  have hF_int : IntegrableOn F (Set.Ioi 0) := Integrable.mono' hG_int hF_meas hF_bound
  have hint_le : ‖∫ t in Set.Ioi (0 : ℝ), F t‖ ≤ ∫ t in Set.Ioi (0 : ℝ), G t :=
    (norm_integral_le_integral_norm F).trans
      (setIntegral_mono_on hF_int.norm hG_int measurableSet_Ioi hpt)
  have hG_eval : (∫ t in Set.Ioi (0 : ℝ), G t) =
      K * Real.Gamma ((M : ℝ) - s.re) * (x - y₀) ^ (s.re - (M : ℝ)) := by
    have hev := Real.integral_rpow_mul_exp_neg_mul_Ioi ha_pos hxy_pos
    simp_rw [← neg_mul] at hev
    dsimp only [G]
    rw [integral_const_mul, hev, one_div, Real.inv_rpow hxy_pos.le, ← Real.rpow_neg hxy_pos.le,
      show -((M : ℝ) - s.re) = s.re - (M : ℝ) by ring]
    ring
  change ‖(Complex.Gamma (-s))⁻¹ * ∫ t in Set.Ioi (0 : ℝ), F t‖ ≤
    C * (x - y₀) ^ (s.re - (M : ℝ))
  rw [norm_mul]
  calc ‖(Complex.Gamma (-s))⁻¹‖ * ‖∫ t in Set.Ioi (0 : ℝ), F t‖
      ≤ ‖(Complex.Gamma (-s))⁻¹‖ * (K * Real.Gamma ((M : ℝ) - s.re) * (x - y₀) ^ (s.re - (M : ℝ)))
        := by gcongr; exact hint_le.trans_eq hG_eval
    _ = (‖(Complex.Gamma (-s))⁻¹‖ * K * Real.Gamma ((M : ℝ) - s.re)) *
          (x - y₀) ^ (s.re - (M : ℝ)) := by ring
    _ ≤ C * (x - y₀) ^ (s.re - (M : ℝ)) := by
        gcongr; dsimp [C]; linarith

/-- Repaired Theorem 4 (`IsBigO` formulation): under `1 < k`, `1 ≤ M`, `-1 < s.re < M`, and
positive integer weights `A` not divisible by `k`,
`ζ_E(-s, x, 2π i / k; A) - 2^r / ((-k)^r (s+1)_r) * C^*_{s+r, M+r-1, k}(x - k ∑ A_p; A)
 = O(x^{Re(s) - M})` as `x → ∞`. -/
theorem theorem4_asymptotic {r k M : ℕ} (hk : 1 < k) (hM : 1 ≤ M) {s : ℂ} (hs1 : -1 < s.re)
    (hsM : s.re < (M : ℝ)) {A : Fin r → ℕ} (hA_pos : ∀ p : Fin r, 0 < A p)
    (hA_ndvd : ∀ p : Fin r, ¬ k ∣ A p) :
    Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ ↦
        genEulerZetaCont (-s) x (2 * Real.pi * Complex.I / k) (fun p ↦ (A p : ℝ)) -
          (2 : ℂ) ^ r / ((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)) *
            twistedBernoulliStarSum (s + r) (M + r - 1) k
              (((x - (k : ℝ) * ∑ p : Fin r, (A p : ℝ) : ℝ) : ℂ)) (fun p ↦ (A p : ℤ)))
      (fun x : ℝ ↦ x ^ (s.re - (M : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := theorem4_bound hk hM hs1 hsM hA_pos hA_ndvd
  let y₀ : ℝ := (k : ℝ) * ∑ p : Fin r, (A p : ℝ)
  let X₀ : ℝ := max (2 * y₀ + 1) 1
  refine Asymptotics.IsBigO.of_bound (C * (1 / 2 : ℝ) ^ (s.re - (M : ℝ))) ?_
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx2y : 2 * y₀ + 1 ≤ x := (le_max_left _ _).trans hx
  have hy₀_nn : 0 ≤ y₀ := by dsimp [y₀]; positivity
  have hy₀x : y₀ < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hhalf_le : x / 2 ≤ x - y₀ := by linarith
  have hpow_le : (x - y₀) ^ (s.re - (M : ℝ)) ≤ (1 / 2 : ℝ) ^ (s.re - (M : ℝ)) * x ^ (s.re - (M : ℝ))
      := by
    calc (x - y₀) ^ (s.re - (M : ℝ))
        ≤ (x / 2) ^ (s.re - (M : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_le (by linarith)
      _ = ((1 / 2 : ℝ) * x) ^ (s.re - (M : ℝ)) := by ring_nf
      _ = (1 / 2 : ℝ) ^ (s.re - (M : ℝ)) * x ^ (s.re - (M : ℝ)) :=
          Real.mul_rpow (by norm_num) hx_pos.le
  have hnorm : ‖x ^ (s.re - (M : ℝ))‖ = x ^ (s.re - (M : ℝ)) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)
  calc ‖genEulerZetaCont (-s) x (2 * Real.pi * Complex.I / k) (fun p ↦ (A p : ℝ)) -
          (2 : ℂ) ^ r / ((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)) *
            twistedBernoulliStarSum (s + r) (M + r - 1) k
              (((x - y₀ : ℝ) : ℂ)) (fun p ↦ (A p : ℤ))‖
      ≤ C * (x - y₀) ^ (s.re - (M : ℝ)) := hC x hy₀x
    _ ≤ C * ((1 / 2 : ℝ) ^ (s.re - (M : ℝ)) * x ^ (s.re - (M : ℝ))) := by gcongr
    _ = (C * (1 / 2 : ℝ) ^ (s.re - (M : ℝ))) * ‖x ^ (s.re - (M : ℝ))‖ := by rw [hnorm]; ring

/-- Specialization of `theorem4_asymptotic` to the classical Euler–Zeta function
(`r = 1`, `k = 2`, `A = ![1]`):
`ζ_E(-s, x, π i; ![1]) + (s + 1)⁻¹ C^*_{s+1, M, 2}(x - 2; ![1]) = O(x^{Re(s) - M})`. -/
theorem theorem4_eulerZeta {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs1 : -1 < s.re)
    (hsM : s.re < (M : ℝ)) :
    Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ ↦
        genEulerZetaCont (-s) x (Real.pi * Complex.I) ![1] +
          (s + 1)⁻¹ * twistedBernoulliStarSum (s + 1) M 2 (((x - 2 : ℝ) : ℂ)) ![1])
      (fun x : ℝ ↦ x ^ (s.re - (M : ℝ))) := by
  have h4 := theorem4_asymptotic (r := 1) (k := 2) (M := M) (by decide) hM hs1 hsM
    (A := ![1]) (fun p ↦ by fin_cases p; decide) (fun p ↦ by fin_cases p; decide)
  refine h4.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  have hc : (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  have hy₀ : ((2 : ℕ) : ℝ) * ∑ p : Fin 1, ((![1] p : ℕ) : ℝ) = 2 := by simp
  have hAR : (fun p : Fin 1 ↦ ((![1] p : ℕ) : ℝ)) = ![1] := by
    ext p; fin_cases p; simp
  have hAZ : (fun p : Fin 1 ↦ ((![1] p : ℕ) : ℤ)) = ![1] := by
    ext p; fin_cases p; simp
  have hpre : (2 : ℂ) ^ 1 / ((-(2 : ℕ) : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (s + 1)) =
      -(s + 1)⁻¹ := by
    simp [div_eq_mul_inv]; ring
  rw [hc, hy₀, hAR, hAZ, hpre, show M + 1 - 1 = M by omega]
  simp only [Nat.cast_one]
  ring

end TheoremFour

/-! ### 3. Repaired Theorem 3 (Multivariable Exponential Power-Sum Asymptotics) -/

section TheoremThree

private lemma norm_exp_mul_natSum_eq_one {r k : ℕ} (S : Finset (Fin r)) (A N : Fin r → ℕ) :
    ‖Complex.exp ((2 * Real.pi * Complex.I / k) *
        ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1))‖ = 1 := by
  rw [Complex.norm_exp, Real.exp_eq_one_iff]
  have him : (∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) =
      (((∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) : ℝ) : ℂ)) := by push_cast; rfl
  rw [him, Complex.mul_re, c_re_eq_zero k, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]

private lemma exists_bound_of_finite {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : α, f a ≤ M := by
  let inst : Fintype α := Fintype.ofFinite α
  exact ⟨@Finset.sum α ℝ _ (@Finset.univ α inst) (fun a ↦ max (f a) 0),
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun a ↦ (le_max_left _ _).trans (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _)
      (@Finset.mem_univ α inst a))⟩

/-- Repaired Theorem 3 (explicit uniform bound): for `0 < r`, `1 < k`, `1 ≤ M`, `-1 < s.re < M`,
positive integer weights `A` not divisible by `k`, and `x > 0`, there exists `C > 0` such that
for all `N : Fin r → ℕ` with `∀ l, 0 < N l`, the difference between the multivariable alternating
power sum and the repaired asymptotic formula is bounded by `C * (min_l N_l)^{Re(s) - M}`. -/
theorem theorem3_bound {r k M : ℕ} (hr : 0 < r) (hk : 1 < k) (hM : 1 ≤ M) {s : ℂ}
    (hs1 : -1 < s.re) (hsM : s.re < (M : ℝ)) {A : Fin r → ℕ}
    (hA_pos : ∀ p : Fin r, 0 < A p) (hA_ndvd : ∀ p : Fin r, ¬ k ∣ A p) {x : ℝ} (hx : 0 < x) :
    let c : ℂ := 2 * Real.pi * Complex.I / k
    let y₀ : ℝ := (k : ℝ) * ∑ p : Fin r, (A p : ℝ)
    ∃ C > (0 : ℝ), ∀ N : Fin r → ℕ, (∀ l : Fin r, 0 < N l) →
      ‖(∑ Midx ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
            ((∑ l, (A l : ℝ) * (Midx l : ℝ)) + x : ℂ) ^ s *
              Complex.exp (c * ∑ l, (A l : ℂ) * (Midx l : ℂ))) -
          (((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1))⁻¹ *
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty),
              (-1 : ℂ) ^ S.card *
                Complex.exp (c * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) *
                twistedBernoulliStarSum (s + r) (M + r - 1) k
                  (((x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) - y₀ : ℝ) : ℂ))
                  (fun p ↦ (A p : ℤ)) +
            (2 : ℂ)⁻¹ ^ r * genEulerZetaCont (-s) x c (fun p ↦ (A p : ℝ)))‖ ≤
        C * ((Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ N : ℕ) : ℝ) ^ (s.re - (M : ℝ)) := by
  intro c y₀
  let AR : Fin r → ℝ := fun p ↦ (A p : ℝ)
  let AZ : Fin r → ℤ := fun p ↦ (A p : ℤ)
  have hk0 : 0 < k := lt_trans Nat.zero_lt_one hk
  have hAR_pos : ∀ p : Fin r, 0 < AR p := fun p ↦ Nat.cast_pos.mpr (hA_pos p)
  have hc_re : c.re ≤ 0 := by dsimp [c]; rw [c_re_eq_zero k]
  have hAZ_ndvd : ∀ p : Fin r, ¬ (k : ℤ) ∣ AZ p := fun p h ↦ hA_ndvd p (Int.ofNat_dvd.mp h)
  have hc_ne : ∀ p : Fin r, Complex.exp ((AR p : ℂ) * c) ≠ 1 := fun p ↦ by
    simpa [AR, AZ, c] using exp_two_pi_I_mul_div_ne_one hk0 (hAZ_ndvd p)
  obtain ⟨C4, hC4_pos, hC4⟩ := theorem4_bound hk hM hs1 hsM hA_pos hA_ndvd
  let pre : ℂ := (-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1)
  let errTerm : Finset (Fin r) → (Fin r → ℕ) → ℂ := fun S N ↦
    genEulerZetaCont (-s) (x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1)) c AR -
      (2 : ℂ) ^ r / pre * twistedBernoulliStarSum (s + r) (M + r - 1) k
        (((x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) - y₀ : ℝ) : ℂ)) AZ
  let B : ℕ := Nat.ceil (2 * y₀)
  have hy₀_pos : 0 < y₀ := by
    dsimp [y₀]
    have h0 : 0 < ∑ p : Fin r, (A p : ℝ) :=
      Finset.sum_pos (fun p _ ↦ hAR_pos p) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    positivity
  have hB_pos : 0 < B := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨Mfin, hMfin_nn, hMfin⟩ := exists_bound_of_finite
    (fun p : Finset (Fin r) × (Fin r → Fin (B + 1)) ↦ ‖errTerm p.1 (fun l ↦ (p.2 l : ℕ))‖)
  let Cterm : ℝ := (1 / 2 : ℝ) ^ r *
    (C4 * (1 / 2 : ℝ) ^ (s.re - (M : ℝ)) + Mfin * (B : ℝ) ^ ((M : ℝ) - s.re))
  let C : ℝ := ((2 : ℕ) ^ r : ℝ) * Cterm + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ Cterm := by dsimp [Cterm]; positivity
    dsimp [C]; positivity
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hpie := genEulerZetaCont_pie_identity N hx hc_re hAR_pos hc_ne (-s)
  have hLHS_eq :
      ∑ Midx ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
          ((∑ l, (A l : ℝ) * (Midx l : ℝ)) + x : ℂ) ^ s *
            Complex.exp (c * ∑ l, (A l : ℂ) * (Midx l : ℂ)) =
        ∑ Midx ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
          Complex.exp (c * ∑ l, (AR l : ℂ) * (Midx l : ℂ)) /
            ((∑ l, AR l * (Midx l : ℝ)) + x : ℂ) ^ (-s) := by
    refine Finset.sum_congr rfl fun Midx _ ↦ ?_
    have hden_pos : 0 < (∑ l : Fin r, AR l * (Midx l : ℝ)) + x := by
      have : 0 ≤ ∑ l : Fin r, AR l * (Midx l : ℝ) :=
        Finset.sum_nonneg fun l _ ↦ mul_nonneg (hAR_pos l).le (Nat.cast_nonneg _)
      linarith
    have hden_ne : ((∑ l : Fin r, AR l * (Midx l : ℝ)) + x : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
    rw [Complex.cpow_neg, div_inv_eq_mul, mul_comm]
    rfl
  rw [hLHS_eq, hpie]
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Finset (Fin r))))
    (f := fun S : Finset (Fin r) ↦ (-1 : ℂ) ^ S.card *
      Complex.exp (c * ∑ l ∈ S, (AR l : ℂ) * ((N l : ℂ) + 1)) *
      genEulerZetaCont (-s) (x + ∑ l ∈ S, AR l * ((N l : ℝ) + 1)) c AR)
    (a := ∅) (Finset.mem_univ ∅)
  have herase : (Finset.univ : Finset (Finset (Fin r))).erase ∅ =
      Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty) := by
    ext S; simp [Finset.nonempty_iff_ne_empty]
  have hzero_term : (-1 : ℂ) ^ (∅ : Finset (Fin r)).card *
      Complex.exp (c * ∑ l ∈ (∅ : Finset (Fin r)), (AR l : ℂ) * ((N l : ℂ) + 1)) *
      genEulerZetaCont (-s) (x + ∑ l ∈ (∅ : Finset (Fin r)), AR l * ((N l : ℝ) + 1)) c AR =
      genEulerZetaCont (-s) x c AR := by simp
  rw [← hsplit, herase, hzero_term, mul_add]
  have hdiff_eq :
      (2 : ℂ)⁻¹ ^ r * genEulerZetaCont (-s) x c AR +
        (2 : ℂ)⁻¹ ^ r * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty),
          (-1 : ℂ) ^ S.card * Complex.exp (c * ∑ l ∈ S, (AR l : ℂ) * ((N l : ℂ) + 1)) *
            genEulerZetaCont (-s) (x + ∑ l ∈ S, AR l * ((N l : ℝ) + 1)) c AR -
        (pre⁻¹ * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty),
          (-1 : ℂ) ^ S.card * Complex.exp (c * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) *
            twistedBernoulliStarSum (s + r) (M + r - 1) k
              (((x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) - y₀ : ℝ) : ℂ)) AZ +
          (2 : ℂ)⁻¹ ^ r * genEulerZetaCont (-s) x c AR) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty),
        (2 : ℂ)⁻¹ ^ r * (-1 : ℂ) ^ S.card *
          Complex.exp (c * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) * errTerm S N := by
    have h2 : (2 : ℂ)⁻¹ ^ r * ((2 : ℂ) ^ r / pre) = pre⁻¹ := by
      rw [← mul_div_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_div]
    rw [Finset.mul_sum, Finset.mul_sum, add_comm ((2 : ℂ)⁻¹ ^ r * genEulerZetaCont (-s) x c AR),
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp only [errTerm, AR]
    simp only [Complex.ofReal_natCast]
    rw [mul_sub]
    congr 1
    · ring
    · rw [← h2]; ring
  rw [hdiff_eq]
  let Nmin : ℕ := Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ N
  have hNmin_pos : 1 ≤ Nmin := Finset.le_inf' _ _ fun l _ ↦ hN l
  have hNmin_real_pos : (0 : ℝ) < (Nmin : ℝ) := by positivity
  have hS_bound : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty),
      ‖(2 : ℂ)⁻¹ ^ r * (-1 : ℂ) ^ S.card *
        Complex.exp (c * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) * errTerm S N‖ ≤
      Cterm * (Nmin : ℝ) ^ (s.re - (M : ℝ)) := fun S hS ↦ by
    have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS).2
    obtain ⟨l₀, hl₀⟩ := hS_ne
    have hnorm_fac : ‖(2 : ℂ)⁻¹ ^ r * (-1 : ℂ) ^ S.card *
        Complex.exp (c * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1))‖ = (1 / 2 : ℝ) ^ r := by
      rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, norm_pow, norm_neg, norm_one,
        one_pow, mul_one, show ‖Complex.exp (c * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1))‖ = 1 from
          norm_exp_mul_natSum_eq_one S A N, mul_one, one_div]
    rw [norm_mul, hnorm_fac]
    have herr_le : ‖errTerm S N‖ ≤
        (C4 * (1 / 2 : ℝ) ^ (s.re - (M : ℝ)) + Mfin * (B : ℝ) ^ ((M : ℝ) - s.re)) *
          (Nmin : ℝ) ^ (s.re - (M : ℝ)) := by
      by_cases hsmall : ∀ l ∈ S, N l ≤ B
      · let f : Fin r → Fin (B + 1) := fun l ↦
          if hl : l ∈ S then ⟨N l, Nat.lt_succ_of_le (hsmall l hl)⟩ else ⟨0, Nat.succ_pos B⟩
        have hsum_eq : ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) =
            ∑ l ∈ S, (A l : ℝ) * (((f l : ℕ) : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          dsimp only [f]; split_ifs; rfl
        have herr_eq : errTerm S N = errTerm S (fun l ↦ (f l : ℕ)) := by
          dsimp only [errTerm]; rw [hsum_eq]
        have herr_fin : ‖errTerm S N‖ ≤ Mfin := by
          rw [herr_eq]; exact hMfin (S, f)
        have hNmin_le_B : Nmin ≤ B :=
          (Finset.inf'_le N (Finset.mem_univ l₀)).trans (hsmall l₀ hl₀)
        have hpow1 : (1 : ℝ) ≤ (B : ℝ) ^ ((M : ℝ) - s.re) * (Nmin : ℝ) ^ (s.re - (M : ℝ)) := by
          have hrpow_le : (B : ℝ) ^ (s.re - (M : ℝ)) ≤ (Nmin : ℝ) ^ (s.re - (M : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hNmin_real_pos (by exact_mod_cast hNmin_le_B)
              (by linarith)
          calc (1 : ℝ) = (B : ℝ) ^ ((M : ℝ) - s.re) * (B : ℝ) ^ (s.re - (M : ℝ)) := by
                rw [← Real.rpow_add (by positivity : (0 : ℝ) < B),
                  show ((M : ℝ) - s.re) + (s.re - (M : ℝ)) = 0 by ring, Real.rpow_zero]
            _ ≤ (B : ℝ) ^ ((M : ℝ) - s.re) * (Nmin : ℝ) ^ (s.re - (M : ℝ)) := by
                gcongr
        calc ‖errTerm S N‖ ≤ Mfin := herr_fin
          _ = Mfin * 1 := (mul_one Mfin).symm
          _ ≤ Mfin * ((B : ℝ) ^ ((M : ℝ) - s.re) * (Nmin : ℝ) ^ (s.re - (M : ℝ))) := by
              gcongr
          _ ≤ (C4 * (1 / 2 : ℝ) ^ (s.re - (M : ℝ)) + Mfin * (B : ℝ) ^ ((M : ℝ) - s.re)) *
                (Nmin : ℝ) ^ (s.re - (M : ℝ)) := by
              have hnonneg : 0 ≤ C4 * (1 / 2 : ℝ) ^ (s.re - (M : ℝ)) *
                  (Nmin : ℝ) ^ (s.re - (M : ℝ)) := by positivity
              linarith
      · push Not at hsmall
        obtain ⟨l₁, hl₁S, hl₁B⟩ := hsmall
        have hB_ge : 2 * y₀ ≤ (B : ℝ) := Nat.le_ceil _
        have hNl₁ : 2 * y₀ < (N l₁ : ℝ) := lt_of_le_of_lt hB_ge (by exact_mod_cast hl₁B)
        have hAl₁ : (1 : ℝ) ≤ (A l₁ : ℝ) := by exact_mod_cast hA_pos l₁
        have hsum_gt : 2 * y₀ < ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) := by
          calc 2 * y₀ < (N l₁ : ℝ) := hNl₁
            _ ≤ (A l₁ : ℝ) * ((N l₁ : ℝ) + 1) := by nlinarith
            _ ≤ ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) :=
                Finset.single_le_sum (f := fun l ↦ (A l : ℝ) * ((N l : ℝ) + 1))
                  (fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)) hl₁S
        have hyS_gt : y₀ < x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) := by linarith
        have hhalf_ge : (1 / 2 : ℝ) * (Nmin : ℝ) ≤
            x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) - y₀ := by
          have hAl₀ : (1 : ℝ) ≤ (A l₀ : ℝ) := by exact_mod_cast hA_pos l₀
          have hNl₀ : (Nmin : ℝ) ≤ (N l₀ : ℝ) := by
            exact_mod_cast Finset.inf'_le N (Finset.mem_univ l₀)
          have hsum_Nmin : (Nmin : ℝ) ≤ ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) := by
            calc (Nmin : ℝ) ≤ (A l₀ : ℝ) * ((N l₀ : ℝ) + 1) := by nlinarith
              _ ≤ ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) :=
                  Finset.single_le_sum (f := fun l ↦ (A l : ℝ) * ((N l : ℝ) + 1))
                    (fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)) hl₀
          linarith
        have h4 := hC4 (x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1)) hyS_gt
        have hpow_le : (x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) - y₀) ^ (s.re - (M : ℝ)) ≤
            (1 / 2 : ℝ) ^ (s.re - (M : ℝ)) * (Nmin : ℝ) ^ (s.re - (M : ℝ)) := by
          calc (x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) - y₀) ^ (s.re - (M : ℝ))
              ≤ ((1 / 2 : ℝ) * (Nmin : ℝ)) ^ (s.re - (M : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_ge (by linarith)
            _ = (1 / 2 : ℝ) ^ (s.re - (M : ℝ)) * (Nmin : ℝ) ^ (s.re - (M : ℝ)) :=
                Real.mul_rpow (by norm_num) hNmin_real_pos.le
        calc ‖errTerm S N‖
            ≤ C4 * (x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) - y₀) ^ (s.re - (M : ℝ)) := h4
          _ ≤ C4 * ((1 / 2 : ℝ) ^ (s.re - (M : ℝ)) * (Nmin : ℝ) ^ (s.re - (M : ℝ))) := by gcongr
          _ ≤ (C4 * (1 / 2 : ℝ) ^ (s.re - (M : ℝ)) + Mfin * (B : ℝ) ^ ((M : ℝ) - s.re)) *
                (Nmin : ℝ) ^ (s.re - (M : ℝ)) := by
              have hnonneg : 0 ≤ Mfin * (B : ℝ) ^ ((M : ℝ) - s.re) *
                  (Nmin : ℝ) ^ (s.re - (M : ℝ)) := by positivity
              linarith
    calc (1 / 2 : ℝ) ^ r * ‖errTerm S N‖
        ≤ (1 / 2 : ℝ) ^ r *
            ((C4 * (1 / 2 : ℝ) ^ (s.re - (M : ℝ)) + Mfin * (B : ℝ) ^ ((M : ℝ) - s.re)) *
              (Nmin : ℝ) ^ (s.re - (M : ℝ))) := by gcongr
      _ = Cterm * (Nmin : ℝ) ^ (s.re - (M : ℝ)) := by dsimp [Cterm]; ring
  have hcard : (Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty)).card ≤ 2 ^ r := by
    calc (Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty)).card
        ≤ (Finset.univ : Finset (Finset (Fin r))).card := Finset.card_filter_le _ _
      _ = 2 ^ r := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  calc ‖∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty),
          (2 : ℂ)⁻¹ ^ r * (-1 : ℂ) ^ S.card *
            Complex.exp (c * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) * errTerm S N‖
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty),
          ‖(2 : ℂ)⁻¹ ^ r * (-1 : ℂ) ^ S.card *
            Complex.exp (c * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) * errTerm S N‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty),
          Cterm * (Nmin : ℝ) ^ (s.re - (M : ℝ)) := Finset.sum_le_sum hS_bound
    _ = ((Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty)).card : ℝ) *
          (Cterm * (Nmin : ℝ) ^ (s.re - (M : ℝ))) := by simp
    _ ≤ ((2 : ℕ) ^ r : ℝ) * (Cterm * (Nmin : ℝ) ^ (s.re - (M : ℝ))) := by
          have hCterm_nn : 0 ≤ Cterm := by dsimp [Cterm]; positivity
          gcongr; exact_mod_cast hcard
    _ ≤ C * (Nmin : ℝ) ^ (s.re - (M : ℝ)) := by
          have hpow_nn : 0 ≤ (Nmin : ℝ) ^ (s.re - (M : ℝ)) := Real.rpow_nonneg hNmin_real_pos.le _
          dsimp [C]; nlinarith

/-- Repaired Theorem 3 (`IsBigO` formulation): as $\min_l N_l \to \infty$, the difference between
the multivariable alternating power sum and the repaired asymptotic formula is
$O\bigl((\min_l N_l)^{\mathrm{Re}(s) - M}\bigr)$. -/
theorem theorem3_asymptotic {r k M : ℕ} (hr : 0 < r) (hk : 1 < k) (hM : 1 ≤ M) {s : ℂ}
    (hs1 : -1 < s.re) (hsM : s.re < (M : ℝ)) {A : Fin r → ℕ}
    (hA_pos : ∀ p : Fin r, 0 < A p) (hA_ndvd : ∀ p : Fin r, ¬ k ∣ A p) {x : ℝ} (hx : 0 < x) :
    let c : ℂ := 2 * Real.pi * Complex.I / k
    let y₀ : ℝ := (k : ℝ) * ∑ p : Fin r, (A p : ℝ)
    let Nmin : (Fin r → ℕ) → ℕ := fun N ↦ Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ N
    Asymptotics.IsBigO (Filter.comap Nmin Filter.atTop)
      (fun N : Fin r → ℕ ↦
        (∑ Midx ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
            ((∑ l, (A l : ℝ) * (Midx l : ℝ)) + x : ℂ) ^ s *
              Complex.exp (c * ∑ l, (A l : ℂ) * (Midx l : ℂ))) -
          (((-(k : ℂ)) ^ r * (ascPochhammer ℂ r).eval (s + 1))⁻¹ *
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.Nonempty),
              (-1 : ℂ) ^ S.card *
                Complex.exp (c * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) *
                twistedBernoulliStarSum (s + r) (M + r - 1) k
                  (((x + ∑ l ∈ S, (A l : ℝ) * ((N l : ℝ) + 1) - y₀ : ℝ) : ℂ))
                  (fun p ↦ (A p : ℤ)) +
            (2 : ℂ)⁻¹ ^ r * genEulerZetaCont (-s) x c (fun p ↦ (A p : ℝ))))
      (fun N : Fin r → ℕ ↦ (Nmin N : ℝ) ^ (s.re - (M : ℝ))) := by
  intro c y₀ Nmin
  obtain ⟨C, _, hC⟩ := theorem3_bound hr hk hM hs1 hsM hA_pos hA_ndvd hx
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.eventually_comap]
  refine Filter.eventually_ge_atTop 1 |>.mono fun n hn N hN ↦ ?_
  have hN_pos : ∀ l : Fin r, 0 < N l := fun l ↦ by
    have hl : 1 ≤ N l := hn.trans (hN.symm ▸ Finset.inf'_le N (Finset.mem_univ l))
    omega
  have hnorm : ‖(Nmin N : ℝ) ^ (s.re - (M : ℝ))‖ = (Nmin N : ℝ) ^ (s.re - (M : ℝ)) :=
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [hnorm]
  exact hC N hN_pos

end TheoremThree

end Papers.arxiv_2312_00974
