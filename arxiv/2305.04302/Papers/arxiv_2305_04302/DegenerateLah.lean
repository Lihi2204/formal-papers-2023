module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hye Kyung Kim,
   "Generalized degenerate stirling numbers arising from degenerate boson normal ordering",
   arXiv:2305.04302 (v1), https://arxiv.org/abs/2305.04302v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04302.GeneralizedDegenerateStirling

/-!
# Explicit Difference/Operator Formulas and Degenerate Lah Numbers

This module formalizes the explicit alternating-difference, polynomial, and smooth-function
operator formulas for generalized degenerate $(r, s)$-Stirling numbers of the second kind
$S_\lambda^{(r, s)}(n, k)$, the diagonal vanishing and $r = s$ specializations, and unsigned and
signed degenerate Lah numbers $L_\lambda(n, k)$ and $L_\lambda^1(n, k)$ together with their
classical limits and sign relation.

## Main declarations

- `factorial_mul_genDegStirlingSecond_eq_sum`, `genDegStirlingSecond_diag_eq_zero_of_lt`,
  `genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc`,
  `real_genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc`,
  `genDegStirlingSecond_eq_inv_factorial_mul_poly_eval_one`,
  `real_genDegStirlingSecond_eq_inv_factorial_mul_contDiff_eval_one`,
  `degenerateStirlingSecond_eq_inv_factorial_mul_poly_eval_one`: explicit alternating-difference
  and differential-operator evaluation formulas.
- `genDegFactPoly_self`, `degenerateDescFactorial_descPochhammer_eval_eq_sum`,
  `genDegStirlingSecond_self_eq_inv_factorial_mul_sum`, `genDegStirlingSecond_one_self`:
  diagonal $r = s$ factorizations and evaluations.
- `degAscFactorial`, `degAscPochhammer`, `degSignedFactorial`, `degSignedPochhammer`, `degLah`,
  `signedLah`, `signedDegLah`, `genDegStirlingSecond_two_one_eq_degLah`,
  `degAscPochhammer_eq_sum_degLah`, `degSignedPochhammer_eq_sum_signedDegLah`,
  `signedDegLah_eq_neg_one_pow_mul_degLah`: unsigned and signed degenerate Lah numbers and
  $S_\lambda^{(2, 1)}(n, k) = L_\lambda(n, k)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2305.04302v1`):

- Section 2 Remark 1, Theorems 4–6, and Eqs. (24)–(33) (lines 238–241, 374–487):
  `factorial_mul_genDegStirlingSecond_eq_sum`, `genDegStirlingSecond_diag_eq_zero_of_lt`,
  `genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc`,
  `genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc_of_le`,
  `genDegStirlingSecond_eq_inv_factorial_mul_poly_eval_one`, `genDegFactPoly_self`,
  `degenerateDescFactorial_descPochhammer_eval_eq_sum`,
  `genDegStirlingSecond_self_eq_inv_factorial_mul_sum`, `genDegStirlingSecond_one_self`.
- Section 2 Eqs. (49)–(52) (lines 700–735): `degAscFactorial`, `degAscPochhammer`,
  `degSignedFactorial`, `degSignedPochhammer`, `degLah`, `signedLah`, `signedDegLah`,
  `genDegStirlingSecond_two_one_eq_degLah`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial
open scoped Topology fwdDiff

namespace Papers.arxiv_2305_04302

private lemma neg_one_pow_mul_neg_one_pow' {A : Type*} [CommRing A] {m k : ℕ} (h : k ≤ m) :
    (-1 : A) ^ m * (-1 : A) ^ k = (-1 : A) ^ (m - k) := by
  rw [← pow_add, show m + k = (m - k) + 2 * k by omega, pow_add, pow_mul]; simp

private lemma inv_factorial_cancel_left' {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (a : R) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) * ((k.factorial : R) * a) = a := by
  rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]

/-! ### Explicit alternating-difference and operator formulas -/

section ExplicitFormulas

/-- Factorial-cleared alternating-difference formula over any commutative ring $A$. -/
theorem factorial_mul_genDegStirlingSecond_eq_sum {A : Type*} [CommRing A]
    (lam : A) (r s n k : ℕ) :
    (k.factorial : A) * genDegStirlingSecond lam r s n k =
      (-1 : A) ^ k * ∑ p ∈ Finset.range (k + 1),
        (-1 : A) ^ p * (k.choose p : A) * (genDegFactPoly A lam r s n).eval (p : A) := by
  rw [genDegFactPoly_eq_sum_genDegStirlingSecond]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have hswap : (-1 : A) ^ k * ∑ p ∈ Finset.range (k + 1), (-1 : A) ^ p * (k.choose p : A) *
      ∑ l ∈ Finset.range (n * s + 1),
        genDegStirlingSecond lam r s n l * (descPochhammer A l).eval (p : A) =
      ∑ l ∈ Finset.range (n * s + 1), genDegStirlingSecond lam r s n l *
        ((-1 : A) ^ k * ∑ p ∈ Finset.range (k + 1),
          (-1 : A) ^ p * (k.choose p : A) * (descPochhammer A l).eval (p : A)) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_; ring
  rw [hswap]
  have hdiff : ∀ l : ℕ, (-1 : A) ^ k * ∑ p ∈ Finset.range (k + 1),
      (-1 : A) ^ p * (k.choose p : A) * (descPochhammer A l).eval (p : A) =
      if l = k then (k.factorial : A) else 0 := fun l ↦ by
    have hfd := congrFun (TauCeti.fwdDiff_iter_descPochhammer_eval (R := A) l k) 0
    rw [fwdDiff_iter_eq_sum_shift] at hfd
    simp only [zero_add, mul_one, nsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, mul_assoc] at hfd
    have hlhs : (-1 : A) ^ k * ∑ p ∈ Finset.range (k + 1),
        (-1 : A) ^ p * (k.choose p : A) * (descPochhammer A l).eval (p : A) =
        ∑ p ∈ Finset.range (k + 1), (-1 : A) ^ (k - p) *
          ((k.choose p : A) * (descPochhammer A l).eval (p : A)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpow := neg_one_pow_mul_neg_one_pow' (A := A)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
      calc (-1 : A) ^ k * ((-1 : A) ^ p * (k.choose p : A) * (descPochhammer A l).eval (p : A))
          = ((-1 : A) ^ k * (-1 : A) ^ p) *
              ((k.choose p : A) * (descPochhammer A l).eval (p : A)) := by ring
        _ = _ := by rw [hpow]
    rw [hlhs, hfd]
    rcases lt_trichotomy l k with hlt | rfl | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, hlt.ne]
    · simp [Nat.descFactorial_self]
    · rw [ite_eq_right hgt.ne']
      have hz : (descPochhammer A (l - k)).eval (0 : A) = 0 := by
        rw [show (0 : A) = ((0 : ℕ) : A) by simp, descPochhammer_eval_eq_descFactorial,
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < l - k), Nat.cast_zero]
      rw [hz, mul_zero]
  simp_rw [hdiff]
  by_cases hkn : k ≤ n * s
  · rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk])
      (fun hk' ↦ absurd (Finset.mem_range.mpr (by omega)) hk')]; simp [mul_comm]
  · rw [genDegStirlingSecond_eq_zero_of_lt lam (by omega), mul_zero]
    exact (Finset.sum_eq_zero fun l hl ↦ by
      simp [show l ≠ k by rw [Finset.mem_range] at hl; omega]).symm

/-- Diagonal vanishing: $S_\lambda^{(r, r)}(n, k) = 0$ for $1 \le n$ and $k < r$. -/
theorem genDegStirlingSecond_diag_eq_zero_of_lt {A : Type*} [CommRing A]
    (lam : A) {r n k : ℕ} (hn : 1 ≤ n) (hk : k < r) :
    genDegStirlingSecond lam r r n k = 0 := by
  have hX : genDegStirlingSecond (Polynomial.X : ℤ[X]) r r n k = 0 := by
    have hsum := factorial_mul_genDegStirlingSecond_eq_sum (Polynomial.X : ℤ[X]) r r n k
    have hrhs : ∑ p ∈ Finset.range (k + 1), (-1 : ℤ[X]) ^ p * (k.choose p : ℤ[X]) *
        (genDegFactPoly ℤ[X] Polynomial.X r r n).eval (p : ℤ[X]) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hzero : (genDegFactPoly ℤ[X] Polynomial.X r r n).eval (p : ℤ[X]) = 0 := by
          rw [eval_genDegFactPoly, Finset.prod_eq_zero_iff]
          refine ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_self, mul_zero, show n - 1 - (n - 1) = 0 by omega]
          simp [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr
            (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) hk)]
        rw [hzero, mul_zero]
    rw [hrhs, mul_zero] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hmap := congrArg (Polynomial.eval₂RingHom (Int.castRingHom A) lam) hX
  rw [map_genDegStirlingSecond] at hmap; simpa using hmap

/-- Explicit alternating-difference formula over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (r s n k : ℕ) :
    (-1 : R) ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ p ∈ Finset.range (k + 1), (-1 : R) ^ p * (k.choose p : R) *
          (∏ j ∈ Finset.Icc 1 n,
            ((descPochhammer R s).eval ((p : R) + (((j - 1) * (r - s) : ℕ) : R)) -
              ((n - j : ℕ) : R) * lam)) =
      if k ≤ n * s then genDegStirlingSecond lam r s n k else 0 := by
  have hsum : (-1 : R) ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ p ∈ Finset.range (k + 1), (-1 : R) ^ p * (k.choose p : R) *
          (∏ j ∈ Finset.Icc 1 n,
            ((descPochhammer R s).eval ((p : R) + (((j - 1) * (r - s) : ℕ) : R)) -
              ((n - j : ℕ) : R) * lam)) = genDegStirlingSecond lam r s n k := by
    simp_rw [← eval_genDegFactPoly_eq_prod_Icc]
    rw [mul_comm ((-1 : R) ^ k) (algebraMap ℚ R (1 / (k.factorial : ℚ))), mul_assoc,
      ← factorial_mul_genDegStirlingSecond_eq_sum lam r s n k, inv_factorial_cancel_left']
  rw [hsum]; split_ifs with hk
  · rfl
  · exact genDegStirlingSecond_eq_zero_of_lt lam (by omega)

/-- Real specialization of the alternating-difference formula for $S_\lambda^{(r, s)}(n, k)$. -/
theorem real_genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc
    (lam : ℝ) (r s n k : ℕ) :
    (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∑ p ∈ Finset.range (k + 1), (-1 : ℝ) ^ p * (k.choose p : ℝ) *
          (∏ j ∈ Finset.Icc 1 n,
            ((descPochhammer ℝ s).eval ((p : ℝ) + (((j - 1) * (r - s) : ℕ) : ℝ)) -
              ((n - j : ℕ) : ℝ) * lam)) =
      if k ≤ n * s then genDegStirlingSecond lam r s n k else 0 := by
  simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
    genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc lam r s n k

/-- Ring-subtraction falling-Pochhammer expansion for $s \le r$:
$\prod_{k=1}^n \bigl((x + (k - 1)(r - s))_s - (n - k)\lambda\bigr)
= \sum_{k=0}^{ns} S_\lambda^{(r, s)}(n, k)\, (x)_k$. -/
theorem eval_genDegFactPoly_eq_sum_genDegStirlingSecond_of_le {A : Type*} [CommRing A]
    (lam x : A) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n,
        ((descPochhammer A s).eval (x + ((k : A) - 1) * ((r : A) - s)) -
          ((n : A) - k) * lam) =
      ∑ k ∈ Finset.range (n * s + 1),
        genDegStirlingSecond lam r s n k * (descPochhammer A k).eval x := by
  rw [← eval_genDegFactPoly_eq_sum_genDegStirlingSecond]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Nat.cast_mul, Nat.cast_sub hk.1, Nat.cast_sub hsr, Nat.cast_sub hk.2, Nat.cast_one]

/-- Ring-subtraction alternating-difference formula over any commutative $\mathbb{Q}$-algebra $R$
when $s \le r$. -/
theorem genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc_of_le {R : Type*} [CommRing R]
    [Algebra ℚ R] (lam : R) {r s : ℕ} (hsr : s ≤ r) (n k : ℕ) :
    (-1 : R) ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ p ∈ Finset.range (k + 1), (-1 : R) ^ p * (k.choose p : R) *
          (∏ j ∈ Finset.Icc 1 n,
            ((descPochhammer R s).eval ((p : R) + ((j : R) - 1) * ((r : R) - s)) -
              ((n : R) - j) * lam)) =
      if k ≤ n * s then genDegStirlingSecond lam r s n k else 0 := by
  rw [← genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc lam r s n k]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [Nat.cast_mul, Nat.cast_sub hj.1, Nat.cast_sub hsr, Nat.cast_sub hj.2, Nat.cast_one]

/-- Real ring-subtraction alternating-difference formula for $S_\lambda^{(r, s)}(n, k)$ when
$s \le r$. -/
theorem real_genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc_of_le
    (lam : ℝ) {r s : ℕ} (hsr : s ≤ r) (n k : ℕ) :
    (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∑ p ∈ Finset.range (k + 1), (-1 : ℝ) ^ p * (k.choose p : ℝ) *
          (∏ j ∈ Finset.Icc 1 n,
            ((descPochhammer ℝ s).eval ((p : ℝ) + ((j : ℝ) - 1) * ((r : ℝ) - s)) -
              ((n : ℝ) - j) * lam)) =
      if k ≤ n * s then genDegStirlingSecond lam r s n k else 0 := by
  simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
    genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc_of_le lam hsr n k

/-- Operator evaluation formula over any commutative $\mathbb{Q}$-algebra $R$ for $s \le r$. -/
theorem genDegStirlingSecond_eq_inv_factorial_mul_poly_eval_one {R : Type*} [CommRing R]
    [Algebra ℚ R] (lam : R) {r s : ℕ} (hsr : s ≤ r) (n k : ℕ) :
    genDegStirlingSecond lam r s n k =
      (-1 : R) ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ((((List.range n).map fun j : ℕ ↦
            polyMulX R ^ r * polyDeriv R ^ s - ((j : R) * lam) • polyMulX R ^ (r - s)).prod
          ((1 - Polynomial.X : R[X]) ^ k)).eval 1) := by
  let T : Module.End R R[X] := ((List.range n).map fun j : ℕ ↦
    polyMulX R ^ r * polyDeriv R ^ s - ((j : R) * lam) • polyMulX R ^ (r - s)).prod
  have hT_pow : ∀ p : ℕ, (T ((Polynomial.X : R[X]) ^ p)).eval 1 =
      (genDegFactPoly R lam r s n).eval (p : R) := fun p ↦ by
    dsimp only [T]
    rw [poly_normal_ordering_genDegStirlingSecond R lam hsr n, mul_apply_eq_comp,
      LinearMap.sum_apply, polyMulX_pow_apply, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, one_mul, Polynomial.eval_finsetSum,
      genDegFactPoly_eq_sum_genDegStirlingSecond, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp [polyDeriv_pow_X_pow, smul_eq_C_mul, descPochhammer_eval_eq_descFactorial]
  have hbin : (1 - Polynomial.X : R[X]) ^ k = ∑ p ∈ Finset.range (k + 1),
      ((-1 : R) ^ p * (k.choose p : R)) • (Polynomial.X : R[X]) ^ p := by
    rw [sub_eq_neg_add, add_pow]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, show (-1 : R[X]) ^ p =
      Polynomial.C ((-1 : R) ^ p) by simp, ← C_eq_natCast, smul_eq_C_mul,
      mul_right_comm _ ((Polynomial.X : R[X]) ^ p), ← map_mul]
  change _ = (-1 : R) ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ)) * (T ((1 - X) ^ k)).eval 1
  rw [hbin, map_sum, Polynomial.eval_finsetSum]
  simp_rw [map_smul, smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hT_pow]
  rw [mul_comm ((-1 : R) ^ k) (algebraMap ℚ R (1 / (k.factorial : ℚ))), mul_assoc,
    ← factorial_mul_genDegStirlingSecond_eq_sum lam r s n k, inv_factorial_cancel_left']

/-- Real smooth-function operator formula at $x = 1$ for $S_\lambda^{(r, s)}(n, k)$ when $s \le r$.
-/
theorem real_genDegStirlingSecond_eq_inv_factorial_mul_contDiff_eval_one (lam : ℝ)
    {r s : ℕ} (hsr : s ≤ r) (n k : ℕ) :
    genDegStirlingSecond lam r s n k = (-1 : ℝ) ^ k / (k.factorial : ℝ) *
      ((List.range n).foldr (fun j (g : ℝ → ℝ) (y : ℝ) ↦
        y ^ r * iteratedDeriv s g y - (j : ℝ) * lam * y ^ (r - s) * g y)
        (fun y : ℝ ↦ (1 - y) ^ k)) 1 := by
  have hbin : (fun y : ℝ ↦ (1 - y) ^ k) =
      ∑ p ∈ Finset.range (k + 1), fun y : ℝ ↦ ((-1 : ℝ) ^ p * (k.choose p : ℝ)) * y ^ p := by
    ext y; rw [Finset.sum_apply, sub_eq_neg_add, add_pow]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
  let fs : smoothSubmodule := ⟨fun y : ℝ ↦ (1 - y) ^ k, mem_smoothSubmodule_iff.mpr (by fun_prop)⟩
  have hfs : fs = ∑ p ∈ Finset.range (k + 1), ((-1 : ℝ) ^ p * (k.choose p : ℝ)) •
      ⟨fun y : ℝ ↦ y ^ p, mem_smoothSubmodule_iff.mpr (by fun_prop)⟩ := by
    ext y; simpa [fs] using congrFun hbin y
  have hord := congrArg (fun (T : Module.End ℝ smoothSubmodule) ↦ (T fs).1 1)
    (smooth_normal_ordering_genDegStirlingSecond lam hsr n)
  rw [list_prod_smoothOp_eval lam r s n fs 1] at hord
  have hRHS : ((smoothMulX ^ (n * (r - s)) * ∑ l ∈ Finset.range (n * s + 1),
      genDegStirlingSecond lam r s n l • (smoothMulX ^ l * smoothDeriv ^ l)) fs).1 1 =
      ∑ p ∈ Finset.range (k + 1), (-1 : ℝ) ^ p * (k.choose p : ℝ) *
        (genDegFactPoly ℝ lam r s n).eval (p : ℝ) := by
    rw [hfs, map_sum]
    simp only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
      Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      coe_smoothMulX_pow_apply, coe_smoothDeriv_pow_apply, one_pow, one_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [genDegFactPoly_eq_sum_genDegStirlingSecond, Polynomial.eval_finsetSum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [iteratedDeriv_pow, one_pow, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
      descPochhammer_eval_eq_descFactorial]
  rw [hord, hRHS]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul := (factorial_mul_genDegStirlingSecond_eq_sum lam r s n k).symm
  calc genDegStirlingSecond lam r s n k
      = ((k.factorial : ℝ) * genDegStirlingSecond lam r s n k) / (k.factorial : ℝ) := by
        field_simp [hk0]
    _ = ((-1 : ℝ) ^ k * ∑ p ∈ Finset.range (k + 1), (-1 : ℝ) ^ p * (k.choose p : ℝ) *
          (genDegFactPoly ℝ lam r s n).eval (p : ℝ)) / (k.factorial : ℝ) := by rw [← hmul]
    _ = _ := by ring

/-- Operator specialization for $S_{2, \lambda}(n, k) = S_\lambda^{(1, 1)}(n, k)$. -/
theorem degenerateStirlingSecond_eq_inv_factorial_mul_poly_eval_one {R : Type*} [CommRing R]
    [Algebra ℚ R] (lam : R) (n k : ℕ) :
    degenerateStirlingSecond lam n k =
      (-1 : R) ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ((((List.range n).map fun j : ℕ ↦
            polyMulX R * polyDeriv R - ((j : R) * lam) • (1 : Module.End R R[X])).prod
          ((1 - Polynomial.X : R[X]) ^ k)).eval 1) := by
  have h := genDegStirlingSecond_eq_inv_factorial_mul_poly_eval_one
    lam (r := 1) (s := 1) (le_refl 1) n k
  simpa only [pow_one, Nat.sub_self, pow_zero, genDegStirlingSecond_one_one_eq] using h

/-- Diagonal specialization:
`genDegFactPoly A lam r r n = (degenerateDescPochhammer A lam n).comp (descPochhammer A r)`. -/
theorem genDegFactPoly_self (A : Type*) [CommRing A] (lam : A) (r n : ℕ) :
    genDegFactPoly A lam r r n = (degenerateDescPochhammer A lam n).comp (descPochhammer A r) := by
  have h : genDegFactPoly A lam r r n = ∏ j ∈ Finset.range n,
      (descPochhammer A r - Polynomial.C (((n - 1 - j : ℕ) : A) * lam)) := by
    rw [genDegFactPoly_def]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [Nat.sub_self, mul_zero, Nat.cast_zero, map_zero, add_zero, Polynomial.comp_X]
  rw [h, degenerateDescPochhammer_def, Polynomial.prod_comp]
  have href := (Finset.prod_range_reflect
    (fun j : ℕ ↦ descPochhammer A r - Polynomial.C ((j : A) * lam)) n).symm
  rw [← href]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]

/-- Evaluation identity
$((x)_r)_{n, \lambda} = \sum_{k=0}^{n r} S_\lambda^{(r, r)}(n, k)\, (x)_k$. -/
theorem degenerateDescFactorial_descPochhammer_eval_eq_sum {A : Type*} [CommRing A]
    (lam x : A) (r n : ℕ) :
    degenerateDescFactorial lam ((descPochhammer A r).eval x) n =
      ∑ k ∈ Finset.range (n * r + 1),
        genDegStirlingSecond lam r r n k * (descPochhammer A k).eval x := by
  have h := congrArg (Polynomial.eval x) (genDegFactPoly_self A lam r n)
  rw [Polynomial.eval_comp, eval_degenerateDescPochhammer,
    genDegFactPoly_eq_sum_genDegStirlingSecond, Polynomial.eval_finsetSum] at h
  simpa using h.symm

/-- Diagonal alternating-difference formula over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem genDegStirlingSecond_self_eq_inv_factorial_mul_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (r n k : ℕ) :
    genDegStirlingSecond lam r r n k =
      (-1 : R) ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ p ∈ Finset.range (k + 1), (-1 : R) ^ p * (k.choose p : R) *
          degenerateDescFactorial lam ((descPochhammer R r).eval (p : R)) n := by
  simp_rw [← show ∀ p : ℕ, (genDegFactPoly R lam r r n).eval (p : R) =
      degenerateDescFactorial lam ((descPochhammer R r).eval (p : R)) n from
    fun p ↦ by rw [genDegFactPoly_self, Polynomial.eval_comp, eval_degenerateDescPochhammer]]
  rw [mul_comm ((-1 : R) ^ k) (algebraMap ℚ R (1 / (k.factorial : ℚ))), mul_assoc,
    ← factorial_mul_genDegStirlingSecond_eq_sum lam r r n k, inv_factorial_cancel_left']

/-- Exact evaluation $S_\lambda^{(r, r)}(1, r) = 1$ for all $r \in \mathbb{N}$. -/
theorem genDegStirlingSecond_one_self {A : Type*} [CommRing A] (lam : A) (r : ℕ) :
    genDegStirlingSecond lam r r 1 r = 1 := by
  cases r with
  | zero => simp [genDegStirlingSecond_def, genDegFactPoly_def]
  | succ r =>
    have h := genDegStirlingSecond_top lam (r + 1) (Nat.succ_pos r) 1; rwa [one_mul] at h

end ExplicitFormulas

/-! ### Unsigned and signed degenerate Lah numbers -/

section DegenerateLah

/-- Generalized rising factorial $\langle\langle x \rangle\rangle_{n, \lambda}$. -/
def degAscFactorial {A : Type*} [CommRing A] (lam x : A) (n : ℕ) : A :=
  ∏ k ∈ Finset.Icc 1 n, (x + ((k - 1 : ℕ) : A) - ((n - k : ℕ) : A) * lam)

/-- Unfolding identity for `degAscFactorial`. -/
theorem degAscFactorial_def {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degAscFactorial lam x n =
      ∏ k ∈ Finset.Icc 1 n, (x + ((k - 1 : ℕ) : A) - ((n - k : ℕ) : A) * lam) := rfl

/-- Ring-subtraction product form of `degAscFactorial`:
$\langle\langle x \rangle\rangle_{n, \lambda} = \prod_{k=1}^n (x + (k - 1) - (n - k)\lambda)$. -/
theorem degAscFactorial_eq_prod_Icc_sub {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degAscFactorial lam x n =
      ∏ k ∈ Finset.Icc 1 n, (x + ((k : A) - 1) - ((n : A) - k) * lam) := by
  rw [degAscFactorial_def]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Nat.cast_sub hk.1, Nat.cast_sub hk.2, Nat.cast_one]

/-- Base value $\langle\langle x \rangle\rangle_{0, \lambda} = 1$. -/
@[simp] theorem degAscFactorial_zero {A : Type*} [CommRing A] (lam x : A) :
    degAscFactorial lam x 0 = 1 := by simp [degAscFactorial_def]

/-- Classical limit at $\lambda = 0$:
$\langle\langle x \rangle\rangle_{n, 0} = \langle x \rangle_n$. -/
@[simp] theorem degAscFactorial_zero_left {A : Type*} [CommRing A] (x : A) (n : ℕ) :
    degAscFactorial (0 : A) x n = (ascPochhammer A n).eval x := by
  rw [degAscFactorial_def]; simp only [mul_zero, sub_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, ascPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
      Nat.add_sub_cancel]

/-- Polynomial form $\langle\langle X \rangle\rangle_{n, \lambda} \in A[X]$. -/
noncomputable def degAscPochhammer (A : Type*) [CommRing A] (lam : A) (n : ℕ) : A[X] :=
  ∏ k ∈ Finset.Icc 1 n,
    (Polynomial.X + Polynomial.C (((k - 1 : ℕ) : A) - ((n - k : ℕ) : A) * lam))

/-- Unfolding identity for `degAscPochhammer`. -/
theorem degAscPochhammer_def (A : Type*) [CommRing A] (lam : A) (n : ℕ) :
    degAscPochhammer A lam n = ∏ k ∈ Finset.Icc 1 n,
      (Polynomial.X + Polynomial.C (((k - 1 : ℕ) : A) - ((n - k : ℕ) : A) * lam)) := rfl

/-- Base value of `degAscPochhammer` at $n = 0$. -/
@[simp] theorem degAscPochhammer_zero (A : Type*) [CommRing A] (lam : A) :
    degAscPochhammer A lam 0 = 1 := by simp [degAscPochhammer_def]

/-- Evaluation formula `(degAscPochhammer A lam n).eval x = degAscFactorial lam x n`. -/
@[simp] theorem eval_degAscPochhammer {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    (degAscPochhammer A lam n).eval x = degAscFactorial lam x n := by
  simp only [degAscPochhammer_def, degAscFactorial_def, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Identification `genDegFactPoly A lam 2 1 n = degAscPochhammer A lam n`. -/
theorem genDegFactPoly_two_one (A : Type*) [CommRing A] (lam : A) (n : ℕ) :
    genDegFactPoly A lam 2 1 n = degAscPochhammer A lam n := by
  rw [genDegFactPoly_eq_prod_Icc, degAscPochhammer_def]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    simp only [descPochhammer_one, Polynomial.X_comp, show (2 : ℕ) - 1 = 1 from rfl, mul_one,
      map_sub]; abel

/-- Classical specialization `degAscPochhammer A 0 n = ascPochhammer A n`. -/
@[simp] theorem degAscPochhammer_zero_left (A : Type*) [CommRing A] (n : ℕ) :
    degAscPochhammer A 0 n = ascPochhammer A n := by
  rw [degAscPochhammer_def]; simp only [mul_zero, sub_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, ascPochhammer_succ_right,
      Nat.add_sub_cancel, C_eq_natCast]

/-- Dual generalized factorial $((x))_{n, \lambda}$. -/
def degSignedFactorial {A : Type*} [CommRing A] (lam x : A) (n : ℕ) : A :=
  ∏ k ∈ Finset.Icc 1 n, (x - ((k - 1 : ℕ) : A) + ((n - k : ℕ) : A) * lam)

/-- Unfolding identity for `degSignedFactorial`. -/
theorem degSignedFactorial_def {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degSignedFactorial lam x n =
      ∏ k ∈ Finset.Icc 1 n, (x - ((k - 1 : ℕ) : A) + ((n - k : ℕ) : A) * lam) := rfl

/-- Ring-subtraction product form of `degSignedFactorial`:
$((x))_{n, \lambda} = \prod_{k=1}^n (x - (k - 1) + (n - k)\lambda)$. -/
theorem degSignedFactorial_eq_prod_Icc_sub {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degSignedFactorial lam x n =
      ∏ k ∈ Finset.Icc 1 n, (x - ((k : A) - 1) + ((n : A) - k) * lam) := by
  rw [degSignedFactorial_def]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Nat.cast_sub hk.1, Nat.cast_sub hk.2, Nat.cast_one]

/-- Base value $((x))_{0, \lambda} = 1$. -/
@[simp] theorem degSignedFactorial_zero {A : Type*} [CommRing A] (lam x : A) :
    degSignedFactorial lam x 0 = 1 := by simp [degSignedFactorial_def]

/-- Polynomial form $((X))_{n, \lambda} \in A[X]$. -/
noncomputable def degSignedPochhammer (A : Type*) [CommRing A] (lam : A) (n : ℕ) : A[X] :=
  ∏ k ∈ Finset.Icc 1 n,
    (Polynomial.X - Polynomial.C ((k - 1 : ℕ) : A) + Polynomial.C (((n - k : ℕ) : A) * lam))

/-- Unfolding identity for `degSignedPochhammer`. -/
theorem degSignedPochhammer_def (A : Type*) [CommRing A] (lam : A) (n : ℕ) :
    degSignedPochhammer A lam n = ∏ k ∈ Finset.Icc 1 n, (Polynomial.X -
      Polynomial.C ((k - 1 : ℕ) : A) + Polynomial.C (((n - k : ℕ) : A) * lam)) := rfl

/-- Base value of `degSignedPochhammer` at $n = 0$. -/
@[simp] theorem degSignedPochhammer_zero (A : Type*) [CommRing A] (lam : A) :
    degSignedPochhammer A lam 0 = 1 := by simp [degSignedPochhammer_def]

/-- Evaluation formula `(degSignedPochhammer A lam n).eval x = degSignedFactorial lam x n`. -/
@[simp] theorem eval_degSignedPochhammer {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    (degSignedPochhammer A lam n).eval x = degSignedFactorial lam x n := by
  simp [degSignedPochhammer_def, degSignedFactorial_def, Polynomial.eval_prod]

/-- Classical specialization `degSignedPochhammer A 0 n = descPochhammer A n`. -/
@[simp] theorem degSignedPochhammer_zero_left (A : Type*) [CommRing A] (n : ℕ) :
    degSignedPochhammer A 0 n = descPochhammer A n := by
  rw [degSignedPochhammer_def]; simp only [mul_zero, map_zero, add_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, descPochhammer_succ_right,
      Nat.add_sub_cancel, C_eq_natCast]

/-- Reflection identity `degSignedPochhammer A lam n` under $X \mapsto -X$. -/
theorem degSignedPochhammer_comp_neg_X (A : Type*) [CommRing A] (lam : A) (n : ℕ) :
    (degSignedPochhammer A lam n).comp (-Polynomial.X) =
      (-1 : A) ^ n • degAscPochhammer A lam n := by
  rw [degSignedPochhammer_def, degAscPochhammer_def, Polynomial.prod_comp]
  have hterm : ∀ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C ((k - 1 : ℕ) : A) +
      Polynomial.C (((n - k : ℕ) : A) * lam)).comp (-Polynomial.X) = (-1 : A[X]) *
      (Polynomial.X + Polynomial.C (((k - 1 : ℕ) : A) - ((n - k : ℕ) : A) * lam)) := fun k _ ↦ by
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      map_sub]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, smul_eq_C_mul]
  simp only [map_pow, map_neg, map_one]

/-- Unsigned degenerate Lah number $L_\lambda(n, k)$. -/
noncomputable def degLah {A : Type*} [CommRing A] (lam : A) (n k : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1), (degAscPochhammer A lam n).coeff m * (m.stirlingSecond k : A)

/-- Unfolding identity for `degLah`. -/
theorem degLah_def {A : Type*} [CommRing A] (lam : A) (n k : ℕ) :
    degLah lam n k = ∑ m ∈ Finset.range (n + 1),
      (degAscPochhammer A lam n).coeff m * (m.stirlingSecond k : A) := rfl

/-- Unsigned degenerate Lah numbers vanish for $n < k$. -/
theorem degLah_eq_zero_of_lt {A : Type*} [CommRing A] (lam : A) {n k : ℕ} (h : n < k) :
    degLah lam n k = 0 := by
  rw [degLah_def]
  exact Finset.sum_eq_zero fun m hm ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) h)]

/-- Direct identification $S_\lambda^{(2, 1)}(n, k) = L_\lambda(n, k)$
for all $n, k \in \mathbb{N}$. -/
theorem genDegStirlingSecond_two_one_eq_degLah {A : Type*} [CommRing A] (lam : A) (n k : ℕ) :
    genDegStirlingSecond lam 2 1 n k = degLah lam n k := by
  rw [genDegStirlingSecond_def, degLah_def, mul_one, genDegFactPoly_two_one]

/-- Polynomial falling-Pochhammer expansion of `degAscPochhammer A lam n`. -/
theorem degAscPochhammer_eq_sum_degLah {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    degAscPochhammer A lam n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (degLah lam n k) * descPochhammer A k := by
  rw [← genDegFactPoly_two_one]
  simpa only [mul_one, genDegStirlingSecond_two_one_eq_degLah] using
    genDegFactPoly_eq_sum_genDegStirlingSecond lam 2 1 n

/-- Evaluation expansion of `degAscFactorial lam x n` in falling factorials. -/
theorem degAscFactorial_eq_sum_degLah {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degAscFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1), degLah lam n k * (descPochhammer A k).eval x := by
  have h := congrArg (Polynomial.eval x) (degAscPochhammer_eq_sum_degLah lam n)
  simpa [Polynomial.eval_finsetSum] using h

/-- Uniqueness of coefficients for `degLah` in the falling-Pochhammer basis. -/
theorem eq_degLah_of_sum_descPochhammer {A : Type*} [CommRing A] (lam : A) (n : ℕ) (c : ℕ → A)
    (hc : degAscPochhammer A lam n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * descPochhammer A k)
    {k : ℕ} (hk : k ≤ n) : c k = degLah lam n k :=
  eq_of_sum_descPochhammer_eq (n + 1) c (degLah lam n)
    (hc.symm.trans (degAscPochhammer_eq_sum_degLah lam n)) k (Nat.lt_succ_of_le hk)

/-- Classical value $L_0(n, k) = L(n, k)$. -/
@[simp] theorem degLah_zero_left {A : Type*} [CommRing A] (n k : ℕ) :
    degLah (0 : A) n k = (Nat.lahNumber n k : A) := by
  by_cases hk : k ≤ n
  · have hsum : degAscPochhammer A 0 n = ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (Nat.lahNumber n j : A) * descPochhammer A j := by
      rw [degAscPochhammer_zero_left, ascPochhammer_eq_sum_lahNumber_descPochhammer]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_C_mul]
    exact (eq_degLah_of_sum_descPochhammer 0 n (fun j ↦ (Nat.lahNumber n j : A)) hsum hk).symm
  · rw [degLah_eq_zero_of_lt _ (by omega), Nat.lahNumber_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Classical limit $\lim_{\lambda \to 0} L_\lambda(n, k) = L(n, k)$. -/
theorem tendsto_degLah_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degLah lam n k) (𝓝 0) (𝓝 (Nat.lahNumber n k : ℝ)) := by
  simp_rw [← genDegStirlingSecond_two_one_eq_degLah]
  simpa only [← degLah_zero_left (A := ℝ), ← genDegStirlingSecond_two_one_eq_degLah] using
    (continuous_genDegStirlingSecond 2 1 n k).tendsto 0

/-- Ordinary signed Lah number $L^1(n, k) = (-1)^{n - k} L(n, k) \in \mathbb{Z}$. -/
def signedLah (n k : ℕ) : ℤ := (-1 : ℤ) ^ (n - k) * (Nat.lahNumber n k : ℤ)

/-- Unfolding identity for `signedLah`. -/
theorem signedLah_def (n k : ℕ) :
    signedLah n k = (-1 : ℤ) ^ (n - k) * (Nat.lahNumber n k : ℤ) := rfl

/-- Expansion of falling factorials in rising factorials via signed Lah numbers. -/
theorem descPochhammer_eval_eq_sum_signedLah {A : Type*} [CommRing A] (x : A) (n : ℕ) :
    (descPochhammer A n).eval x =
      ∑ k ∈ Finset.range (n + 1), (signedLah n k : A) * (ascPochhammer A k).eval x := by
  have h := congrArg (Polynomial.eval x) (descPochhammer_eq_sum_signed_lahNumber_ascPochhammer A n)
  rw [Polynomial.eval_finsetSum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Int.cast_smul_eq_zsmul A, smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    signedLah_def]

private lemma descPochhammer_comp_neg_X_eq {A : Type*} [CommRing A] (k : ℕ) :
    (descPochhammer A k).comp (-Polynomial.X) = (-1 : A) ^ k • ascPochhammer A k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.natCast_comp, ih, ascPochhammer_succ_right, smul_eq_C_mul, smul_eq_C_mul,
      pow_succ]
    simp only [map_mul, map_neg, map_one]; ring

private lemma eq_of_sum_ascPochhammer_eq {A : Type*} [CommRing A] :
    ∀ (N : ℕ) (a b : ℕ → A),
      (∑ j ∈ Finset.range N, Polynomial.C (a j) * ascPochhammer A j) =
        (∑ j ∈ Finset.range N, Polynomial.C (b j) * ascPochhammer A j) →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hc := congrArg (fun p : A[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul,
      coeff_ascPochhammer, Nat.stirlingFirst_self, Nat.cast_one, mul_one] at hc
    have hlow : ∀ c : ℕ → A, ∑ j ∈ Finset.range N, c j * (Nat.stirlingFirst j N : A) = 0 :=
      fun c ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.stirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hc] at h
      exact eq_of_sum_ascPochhammer_eq N a b (add_right_cancel h) m hlt
    · exact hc

/-- Signed degenerate Lah number $L_\lambda^1(n, k)$ over a commutative ring $A$. -/
noncomputable def signedDegLah {A : Type*} [CommRing A] (lam : A) (n k : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1),
    (degSignedPochhammer A lam n).coeff m * ((-1 : A) ^ (m - k) * (m.stirlingSecond k : A))

/-- Unfolding identity for `signedDegLah`. -/
theorem signedDegLah_def {A : Type*} [CommRing A] (lam : A) (n k : ℕ) :
    signedDegLah lam n k = ∑ m ∈ Finset.range (n + 1),
      (degSignedPochhammer A lam n).coeff m * ((-1 : A) ^ (m - k) * (m.stirlingSecond k : A)) := rfl

/-- Signed degenerate Lah numbers vanish for $n < k$. -/
theorem signedDegLah_eq_zero_of_lt {A : Type*} [CommRing A] (lam : A) {n k : ℕ} (h : n < k) :
    signedDegLah lam n k = 0 := by
  rw [signedDegLah_def]
  exact Finset.sum_eq_zero fun m hm ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) h)]

private lemma natDegree_degSignedPochhammer_le {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    (degSignedPochhammer A lam n).natDegree ≤ n := by
  rw [degSignedPochhammer_def]; refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hle : ∀ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C ((k - 1 : ℕ) : A) +
      Polynomial.C (((n - k : ℕ) : A) * lam)).natDegree ≤ 1 := fun k _ ↦
    le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (le_trans (Polynomial.natDegree_sub_le _ _) (max_le
        Polynomial.natDegree_X_le
        (by rw [Polynomial.natDegree_C]; exact zero_le_one)))
      (by rw [Polynomial.natDegree_C]; exact zero_le_one))
  exact le_trans (Finset.sum_le_sum hle) (by simp [Nat.card_Icc])

private lemma X_pow_eq_sum_signed_stirlingSecond_ascPochhammer {A : Type*} [CommRing A] (m : ℕ) :
    (Polynomial.X : A[X]) ^ m = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C ((-1 : A) ^ (m - k) * (m.stirlingSecond k : A)) * ascPochhammer A k := by
  have hcomp := congrArg (fun p : A[X] ↦ (-1 : A) ^ m • p.comp (-Polynomial.X))
    (X_pow_eq_sum_stirlingSecond_descPochhammer A m)
  have hlhs : (-1 : A) ^ m • ((Polynomial.X : A[X]) ^ m).comp (-Polynomial.X) =
      (Polynomial.X : A[X]) ^ m := by
    rw [Polynomial.X_pow_comp, smul_eq_C_mul, neg_eq_neg_one_mul (Polynomial.X : A[X]), mul_pow,
      show (-1 : A[X]) ^ m = Polynomial.C ((-1 : A) ^ m) by simp, ← mul_assoc, ← map_mul,
      ← mul_pow]; simp
  rw [hlhs, Polynomial.sum_comp, Finset.smul_sum] at hcomp
  rw [hcomp]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Polynomial.smul_comp, smul_smul, descPochhammer_comp_neg_X_eq, smul_smul, smul_eq_C_mul]
  congr 2
  rw [mul_right_comm _ _ ((-1 : A) ^ k),
    neg_one_pow_mul_neg_one_pow' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Polynomial rising-Pochhammer expansion of `degSignedPochhammer A lam n`. -/
theorem degSignedPochhammer_eq_sum_signedDegLah {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    degSignedPochhammer A lam n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (signedDegLah lam n k) * ascPochhammer A k := by
  have hdeg := natDegree_degSignedPochhammer_le lam n
  calc degSignedPochhammer A lam n
      = ∑ m ∈ Finset.range (n + 1),
          Polynomial.C ((degSignedPochhammer A lam n).coeff m) * (X : A[X]) ^ m := by
        simpa [Polynomial.C_mul_X_pow_eq_monomial] using
          Polynomial.as_sum_range' (degSignedPochhammer A lam n) (n + 1) (Nat.lt_succ_of_le hdeg)
    _ = ∑ m ∈ Finset.range (n + 1), Polynomial.C ((degSignedPochhammer A lam n).coeff m) *
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((-1 : A) ^ (m - k) * (m.stirlingSecond k : A)) * ascPochhammer A k := by
        refine Finset.sum_congr rfl fun m hm ↦ congrArg (C _ * ·) ?_
        rw [X_pow_eq_sum_signed_stirlingSecond_ascPochhammer m]
        exact Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hm; omega))
          fun k _ hk ↦ by
            have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
            simp [Nat.stirlingSecond_eq_zero_of_lt hmk]
    _ = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((degSignedPochhammer A lam n).coeff m *
            ((-1 : A) ^ (m - k) * (m.stirlingSecond k : A))) * ascPochhammer A k := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul]
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [signedDegLah_def, map_sum, Finset.sum_mul]

/-- Evaluation expansion of `degSignedFactorial lam x n` in rising factorials. -/
theorem degSignedFactorial_eq_sum_signedDegLah {A : Type*} [CommRing A]
    (lam x : A) (n : ℕ) :
    degSignedFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1), signedDegLah lam n k * (ascPochhammer A k).eval x := by
  have h := congrArg (Polynomial.eval x) (degSignedPochhammer_eq_sum_signedDegLah lam n)
  simpa [Polynomial.eval_finsetSum] using h

/-- Uniqueness of coefficients for `signedDegLah` in the rising-Pochhammer basis. -/
theorem eq_signedDegLah_of_sum_ascPochhammer {A : Type*} [CommRing A]
    (lam : A) (n : ℕ) (c : ℕ → A)
    (hc : degSignedPochhammer A lam n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * ascPochhammer A k)
    {k : ℕ} (hk : k ≤ n) : c k = signedDegLah lam n k :=
  eq_of_sum_ascPochhammer_eq (n + 1) c (signedDegLah lam n)
    (hc.symm.trans (degSignedPochhammer_eq_sum_signedDegLah lam n)) k (Nat.lt_succ_of_le hk)

/-- Exact sign relation $L_\lambda^1(n, k) = (-1)^{n - k} L_\lambda(n, k)$. -/
theorem signedDegLah_eq_neg_one_pow_mul_degLah {A : Type*} [CommRing A]
    (lam : A) (n k : ℕ) :
    signedDegLah lam n k = (-1 : A) ^ (n - k) * degLah lam n k := by
  by_cases hk : k ≤ n
  · have href := congrArg (fun p : A[X] ↦ (-1 : A) ^ n • p.comp (-Polynomial.X))
      (degAscPochhammer_eq_sum_degLah lam n)
    have hlhs : (-1 : A) ^ n • (degAscPochhammer A lam n).comp (-Polynomial.X) =
        degSignedPochhammer A lam n := by
      have h1 := congrArg (fun p : A[X] ↦ p.comp (-Polynomial.X))
        (degSignedPochhammer_comp_neg_X A lam n)
      rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
        Polynomial.comp_X, Polynomial.smul_comp] at h1
      exact h1.symm
    rw [hlhs, Polynomial.sum_comp, Finset.smul_sum] at href
    have hsum : degSignedPochhammer A lam n = ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : A) ^ (n - j) * degLah lam n j) * ascPochhammer A j := by
      refine href.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hpow := neg_one_pow_mul_neg_one_pow' (A := A)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [Polynomial.mul_comp, Polynomial.C_comp, descPochhammer_comp_neg_X_eq, smul_eq_C_mul,
        smul_eq_C_mul]
      calc Polynomial.C ((-1 : A) ^ n) *
            (Polynomial.C (degLah lam n j) * (Polynomial.C ((-1 : A) ^ j) * ascPochhammer A j))
          = Polynomial.C (((-1 : A) ^ n * (-1 : A) ^ j) * degLah lam n j) *
              ascPochhammer A j := by simp only [map_mul]; ring
        _ = Polynomial.C ((-1 : A) ^ (n - j) * degLah lam n j) * ascPochhammer A j := by
            rw [hpow]
    exact (eq_signedDegLah_of_sum_ascPochhammer lam n
      (fun j ↦ (-1 : A) ^ (n - j) * degLah lam n j) hsum hk).symm
  · rw [signedDegLah_eq_zero_of_lt lam (by omega), degLah_eq_zero_of_lt lam (by omega), mul_zero]

/-- Classical value $L_0^1(n, k) = L^1(n, k)$. -/
@[simp] theorem signedDegLah_zero_left {A : Type*} [CommRing A] (n k : ℕ) :
    signedDegLah (0 : A) n k = (signedLah n k : A) := by
  rw [signedDegLah_eq_neg_one_pow_mul_degLah, degLah_zero_left, signedLah_def]; simp

/-- Classical limit $\lim_{\lambda \to 0} L_\lambda^1(n, k) = L^1(n, k)$. -/
theorem tendsto_signedDegLah_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ signedDegLah lam n k) (𝓝 0) (𝓝 (signedLah n k : ℝ)) := by
  have hc : Continuous (fun lam : ℝ ↦ signedDegLah lam n k) := by
    simp_rw [signedDegLah_eq_neg_one_pow_mul_degLah, ← genDegStirlingSecond_two_one_eq_degLah]
    exact continuous_const.mul (continuous_genDegStirlingSecond 2 1 n k)
  simpa only [signedDegLah_zero_left] using hc.tendsto 0

end DegenerateLah

end Papers.arxiv_2305_04302
