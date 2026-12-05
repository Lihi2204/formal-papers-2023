module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, Robert
   Troeger, "Zeros Transfer For Recursively defined Polynomials", arXiv:2304.02694,
   https://arxiv.org/abs/2304.02694v1, DOI: https://doi.org/10.1007/s40993-023-00480-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2304_02694.ZeroTransfer

/-!
# Zero Transfer from Chebyshev to Laguerre Polynomials and Fibonacci Identities

Bridges from $P_n^{\mathrm{id}}(X)$ and $Q_n^{\mathrm{id}}(X)$ to $L_{n-1}^{(1)}(X)$ and
$U_{n-1}(X)$, trigonometric root factorizations and sign bounds for $Q_n^{\mathrm{id}}(X)$,
zero-transfer enclosures and strict $n \ge 3$ ratio bounds for $L_m^{(1)}(X)$ under standard Lean
axioms, and the even-indexed Fibonacci transfer identity from B. Heim, M. Neuhauser, and
R. Tröger, *Zeros Transfer For Recursively defined Polynomials* (`arXiv:2304.02694v1`,
`HNT_2023_Transfer_04042023.tex`).

## Main declarations
- Bridges: `hereditaryPoly_natCast_eq_genLaguerre`, `eval_hereditaryPoly_natCast_eq_genLaguerre`,
  `divX_C_natCast_mul_hereditaryPoly_natCast`, `natCast_mul_eval_divX_hereditaryPoly_natCast`,
  `volterraPoly_natCast_add_two`, `volterraPoly_natCast_eq_chebyshevU`,
  `eval_volterraPoly_natCast_eq_chebyshevU`, `divX_volterraPoly_natCast_eq_chebyshevU`.
- Chebyshev roots & signs: `chebyshevTransferAlpha`, `chebyshevTransferBeta`,
  `eval_divX_volterraPoly_natCast_cos_eq_zero`, `divX_volterraPoly_natCast_eq_prod_cos`,
  `mem_Icc_chebyshevTransfer_of_eval_divX_volterraPoly_eq_zero`,
  `alternating_eval_volterraPoly_natCast_pos_of_lt_alpha`,
  `eval_volterraPoly_natCast_neg_of_mem_Ioo_beta`.
- Laguerre bounds & Fibonacci identities: `mem_Icc_of_eval_genLaguerre_one_neg_eq_zero`,
  `mem_Ioo_of_eval_genLaguerre_one_neg_eq_zero_of_three_le`,
  `chebyshev_laguerre_ratio_lt_one_of_three_le`, `chebyshev_laguerre_two_endpoint_eq`,
  `mem_Icc_of_eval_genLaguerre_one_eq_zero`,
  `im_eq_zero_and_re_mem_Icc_of_eval_complex_genLaguerre_one_eq_zero`,
  `eval_one_volterraPoly_natCast`, `eval_genLaguerre_one_sub_fib`.

## Source correspondence
- Section 1.1 (lines 290–446): `hereditaryPoly_natCast_eq_genLaguerre` through
  `im_eq_zero_and_re_mem_Icc_of_eval_complex_genLaguerre_one_eq_zero`.
- Section 3.2 (lines 960–969): `eval_one_volterraPoly_natCast`, `eval_genLaguerre_one_sub_fib`.

## Formalization Notes
1. In Section 1.1 of `arXiv:2304.02694v1` (lines 383 and 437), the strict ratio bounds
   $\tilde{\alpha}_n / ((n - 1)\alpha_n) < 1$ and $\beta_n / \tilde{\beta}_n < 1$ require $n \ge 3$:
   at $n = 2$, $\alpha_2 = \beta_2 = \tilde{\alpha}_2 = \tilde{\beta}_2 = -2$ and both ratios equal
   $1$ (Table 1, line 356; see `chebyshev_laguerre_two_endpoint_eq` and
   `chebyshev_laguerre_ratio_lt_one_of_three_le`).
-/

public section

open Polynomial
open scoped Nat Polynomial

namespace Papers.arxiv_2304_02694

/-! ### Bridge from $P_n^{\mathrm{id}}$ to associated Laguerre polynomials $L_{n-1}^{(1)}$ -/

private lemma sum_Icc_reindex_range {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.Icc 1 r, f k (r - k)) = ∑ j ∈ Finset.range r, f (r - j) j :=
  Finset.sum_bij (fun k _ ↦ r - k)
    (fun _ hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun _ ha _ hb _ ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
    (fun j hj ↦ ⟨r - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega,
      Nat.sub_le r j⟩, by have := Finset.mem_range.mp hj; omega⟩)
    (fun k hk ↦ by rw [Nat.sub_sub_self (Finset.mem_Icc.mp hk).2])

private lemma sum_range_choose_bottom (d n : ℕ) :
    (∑ r ∈ Finset.range n, r.choose d) = n.choose (d + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma sum_Icc_mul_choose (d m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, k * (m - k).choose d) = (m + 1).choose (d + 2) := by
  rw [sum_Icc_reindex_range m (fun k r ↦ k * r.choose d)]
  induction m with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < d + 2)]
  | succ m ih =>
    rw [Finset.sum_range_succ, show m + 1 - m = 1 by omega, one_mul]
    have hsplit : (∑ r ∈ Finset.range m, (m + 1 - r) * r.choose d) =
        (∑ r ∈ Finset.range m, (m - r) * r.choose d) + ∑ r ∈ Finset.range m, r.choose d := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have := Finset.mem_range.mp hr; rw [show m + 1 - r = (m - r) + 1 by omega, add_one_mul]
    rw [hsplit, ih, add_assoc, ← Finset.sum_range_succ, sum_range_choose_bottom,
      Nat.choose_succ_succ (m + 1) (d + 1), add_comm]

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (i : ℕ) :
    (p.comp (-X)).coeff i = (-1 : R) ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      show (-X : R[X]) = C (-1 : R) * X by rw [map_neg, map_one, neg_one_mul], mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h, mul_comm]

private lemma divX_X_mul {R : Type*} [Semiring R] (p : R[X]) : (X * p).divX = p := by
  ext k; rw [coeff_divX, coeff_X_mul]

section LaguerreBridge
variable {K : Type*} [Field K] [CharZero K]

private lemma coeff_hereditaryPoly_natCast_succ (m i : ℕ) :
    (hereditaryPoly (fun k : ℕ ↦ (k : K)) (m + 1)).coeff (i + 1) =
      (m.choose i : K) / ((i + 1)! : K) := by
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    have hrec := congrArg (fun p : K[X] ↦ p.coeff (i + 1))
      (C_natCast_mul_hereditaryPoly (fun k : ℕ ↦ (k : K)) (Nat.succ_pos m))
    rw [coeff_C_mul, coeff_X_mul, finsetSum_coeff] at hrec
    have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    cases i with
    | zero =>
      rw [Finset.sum_eq_single (m + 1)
          (fun k hk _ ↦ by
            rw [coeff_C_mul, hereditaryPoly_def, coeff_recPoly_zero_of_pos _ _
              (by have := (Finset.mem_Icc.mp hk).2; omega), mul_zero])
          (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩) h)] at hrec
      simp only [Nat.sub_self, hereditaryPoly_zero, mul_one, coeff_C_zero, Nat.choose_zero_right,
        Nat.cast_one, Nat.zero_add, Nat.factorial_one, div_one] at hrec ⊢
      exact mul_left_cancel₀ hm1_ne (hrec.trans (mul_one _).symm)
    | succ d =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, hereditaryPoly_zero, mul_one, coeff_C,
        ite_eq_right (by omega), zero_add] at hrec
      have hsum : (∑ k ∈ Finset.Icc 1 m,
          (C (k : K) * hereditaryPoly (fun j : ℕ ↦ (j : K)) (m + 1 - k)).coeff (d + 1)) =
            (((m + 1).choose (d + 2) : ℕ) : K) / ((d + 1)! : K) := by
        rw [← sum_Icc_mul_choose d m, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
        rw [coeff_C_mul, show m + 1 - k = (m - k) + 1 by omega, ih (m - k) (by omega) d,
          Nat.cast_mul, mul_div_assoc]
      rw [hsum] at hrec
      have hbin : ((m + 1 : ℕ) : K) * (m.choose (d + 1) : K) =
          (((m + 1).choose (d + 2) : ℕ) : K) * ((d + 2 : ℕ) : K) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m (d + 1)
      have hd2_ne : ((d + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdfac_ne : ((d + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      refine mul_left_cancel₀ hm1_ne (hrec.trans ?_)
      rw [Nat.factorial_succ (d + 1), Nat.cast_mul]
      field_simp [hm1_ne, hd2_ne, hdfac_ne]; linear_combination -hbin

/-- Polynomial bridge $P_n^{\mathrm{id}}(X) = \frac{1}{n} X L_{n-1}^{(1)}(-X)$ (`1 ≤ n`). -/
theorem hereditaryPoly_natCast_eq_genLaguerre {n : ℕ} (hn : 1 ≤ n) :
    hereditaryPoly (fun k : ℕ ↦ (k : K)) n =
      C (1 / (n : K)) * X * (Polynomial.genLaguerre K 1 (n - 1)).comp (-X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]; ext j
  cases j with
  | zero =>
    rw [hereditaryPoly_def, coeff_recPoly_zero_of_pos _ _ (Nat.succ_pos m), mul_assoc,
      coeff_C_mul, coeff_X_mul_zero, mul_zero]
  | succ i =>
    rw [coeff_hereditaryPoly_natCast_succ, mul_assoc, coeff_C_mul, coeff_X_mul,
      coeff_comp_neg_X, Polynomial.coeff_genLaguerre]
    have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hifac_ne : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hi1_ne : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    by_cases him : i ≤ m
    · rw [ite_eq_left him, show (1 : K) + (m : K) = ((m + 1 : ℕ) : K) by push_cast; ring,
        Ring.choose_natCast, show m - i = m + 1 - (i + 1) by omega,
        Nat.choose_symm (by omega : i + 1 ≤ m + 1), ← mul_div_assoc, ← mul_assoc, ← pow_add,
        ← two_mul, Even.neg_one_pow ⟨i, two_mul i⟩, one_mul, Nat.factorial_succ, Nat.cast_mul]
      have hbin : ((m + 1 : ℕ) : K) * (m.choose i : K) =
          (((m + 1).choose (i + 1) : ℕ) : K) * ((i + 1 : ℕ) : K) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m i
      field_simp [hm1_ne, hifac_ne, hi1_ne]; linear_combination hbin
    · rw [ite_eq_right him, Nat.choose_eq_zero_of_lt (by omega : m < i), Nat.cast_zero, zero_div,
        mul_zero, mul_zero]

/-- Pointwise evaluation form $P_n^{\mathrm{id}}(z) = \frac{z}{n} L_{n-1}^{(1)}(-z)$ (`1 ≤ n`). -/
theorem eval_hereditaryPoly_natCast_eq_genLaguerre {n : ℕ} (hn : 1 ≤ n) (z : K) :
    (hereditaryPoly (fun k : ℕ ↦ (k : K)) n).eval z =
      (z / (n : K)) * (Polynomial.genLaguerre K 1 (n - 1)).eval (-z) := by
  rw [hereditaryPoly_natCast_eq_genLaguerre hn, eval_mul, eval_mul, eval_C, eval_X, eval_comp,
    eval_neg, eval_X, one_div_mul_eq_div]

/-- Scaled `divX` bridge $(n P_n^{\mathrm{id}} / X)(X) = L_{n-1}^{(1)}(-X)$ (`1 ≤ n`). -/
theorem divX_C_natCast_mul_hereditaryPoly_natCast {n : ℕ} (hn : 1 ≤ n) :
    (C (n : K) * hereditaryPoly (fun k : ℕ ↦ (k : K)) n).divX =
      (Polynomial.genLaguerre K 1 (n - 1)).comp (-X) := by
  rw [hereditaryPoly_natCast_eq_genLaguerre hn, ← mul_assoc, ← mul_assoc, ← C_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), C_1, one_mul, divX_X_mul]

/-- Pointwise evaluation $n (P_n^{\mathrm{id}} / X)(z) = L_{n-1}^{(1)}(-z)$ (`1 ≤ n`). -/
theorem natCast_mul_eval_divX_hereditaryPoly_natCast {n : ℕ} (hn : 1 ≤ n) (z : K) :
    (n : K) * (hereditaryPoly (fun k : ℕ ↦ (k : K)) n).divX.eval z =
      (Polynomial.genLaguerre K 1 (n - 1)).eval (-z) := by
  have h := congrArg (eval z) (divX_C_natCast_mul_hereditaryPoly_natCast (K := K) hn)
  have hC : ∀ p : K[X], (C (n : K) * p).divX = C (n : K) * p.divX := fun p ↦ by
    ext k; rw [coeff_divX, coeff_C_mul, coeff_C_mul, coeff_divX]
  rwa [hC, eval_mul, eval_C, eval_comp, eval_neg, eval_X] at h

end LaguerreBridge

/-! ### Bridge from $Q_n^{\mathrm{id}}$ to second-kind Chebyshev polynomials $U_{n-1}$ -/

section ChebyshevBridge
variable {K : Type*} [Field K]

private lemma divX_volterraPoly_natCast_succ_sub {r : ℕ} (hr : 1 ≤ r) :
    (volterraPoly (fun k : ℕ ↦ (k : K)) (r + 1)).divX -
        (volterraPoly (fun k : ℕ ↦ (k : K)) r).divX =
      ∑ j ∈ Finset.range (r + 1), volterraPoly (fun k : ℕ ↦ (k : K)) j := by
  let V := volterraPoly (fun k : ℕ ↦ (k : K))
  rw [divX_volterraPoly_of_pos _ (Nat.le_succ_of_le hr), divX_volterraPoly_of_pos _ hr,
    sum_Icc_reindex_range (r + 1) (fun k j ↦ C (k : K) * V j),
    sum_Icc_reindex_range r (fun k j ↦ C (k : K) * V j), Finset.sum_range_succ,
    show r + 1 - r = 1 by omega, Nat.cast_one, C_1, one_mul, Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.range r, C (((r + 1 - j : ℕ) : K)) * V j) =
      (∑ j ∈ Finset.range r, V j) + ∑ j ∈ Finset.range r, C (((r - j : ℕ) : K)) * V j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    rw [show r + 1 - j = (r - j) + 1 by omega, Nat.cast_add, Nat.cast_one, map_add, C_1, add_mul,
      one_mul, add_comm]
  change ((∑ j ∈ Finset.range r, C (((r + 1 - j : ℕ) : K)) * V j) + V r) -
    ∑ j ∈ Finset.range r, C (((r - j : ℕ) : K)) * V j = (∑ j ∈ Finset.range r, V j) + V r
  rw [hsum]; ring

private lemma divX_volterraPoly_natCast_add_two {m : ℕ} (hm : 1 ≤ m) :
    (volterraPoly (fun k : ℕ ↦ (k : K)) (m + 2)).divX =
      (X + 2) * (volterraPoly (fun k : ℕ ↦ (k : K)) (m + 1)).divX -
        (volterraPoly (fun k : ℕ ↦ (k : K)) m).divX := by
  have h1 := divX_volterraPoly_natCast_succ_sub (K := K) (Nat.le_succ_of_le hm)
  have h2 := divX_volterraPoly_natCast_succ_sub (K := K) hm
  have hX : volterraPoly (fun k : ℕ ↦ (k : K)) (m + 1) =
      X * (volterraPoly (fun k : ℕ ↦ (k : K)) (m + 1)).divX := by
    rw [volterraPoly_def]; exact (X_mul_divX_recPoly _ _ (Nat.succ_pos m)).symm
  rw [Finset.sum_range_succ, ← h2, hX, divX_X_mul] at h1; linear_combination h1

/-- Three-term recurrence $Q_{m+2}^{\mathrm{id}}(X) = (X + 2) Q_{m+1}^{\mathrm{id}}(X) -
Q_m^{\mathrm{id}}(X)$ (`1 ≤ m`). -/
theorem volterraPoly_natCast_add_two {m : ℕ} (hm : 1 ≤ m) :
    volterraPoly (fun k : ℕ ↦ (k : K)) (m + 2) =
      (X + 2) * volterraPoly (fun k : ℕ ↦ (k : K)) (m + 1) -
        volterraPoly (fun k : ℕ ↦ (k : K)) m := by
  have hdiv := congrArg (fun p : K[X] ↦ X * p) (divX_volterraPoly_natCast_add_two (K := K) hm)
  have hX : ∀ r : ℕ, 1 ≤ r →
      X * (volterraPoly (fun k : ℕ ↦ (k : K)) r).divX = volterraPoly (fun k : ℕ ↦ (k : K)) r :=
    fun r hr ↦ by rw [volterraPoly_def]; exact X_mul_divX_recPoly _ _ hr
  rwa [hX (m + 2) (by omega), mul_sub, ← mul_assoc, mul_comm X (X + 2), mul_assoc,
    hX (m + 1) (by omega), hX m hm] at hdiv

/-- Pointwise evaluation form of `volterraPoly_natCast_add_two` (`1 ≤ m`). -/
theorem eval_volterraPoly_natCast_add_two {m : ℕ} (hm : 1 ≤ m) (z : K) :
    (volterraPoly (fun k : ℕ ↦ (k : K)) (m + 2)).eval z =
      (z + 2) * (volterraPoly (fun k : ℕ ↦ (k : K)) (m + 1)).eval z -
        (volterraPoly (fun k : ℕ ↦ (k : K)) m).eval z := by
  simpa only [eval_sub, eval_mul, eval_add, eval_X, eval_ofNat] using
    congrArg (eval z) (volterraPoly_natCast_add_two (K := K) hm)

/-- `divX` bridge $(Q_n^{\mathrm{id}} / X)(X) = U_{n-1}(\frac{1}{2} X + 1)$ (`1 ≤ n`). -/
theorem divX_volterraPoly_natCast_eq_chebyshevU [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (volterraPoly (fun k : ℕ ↦ (k : K)) n).divX =
      (Polynomial.Chebyshev.U K ((n - 1 : ℕ) : ℤ)).comp (C (1 / 2 : K) * X + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn; rw [Nat.add_sub_cancel]
  have htwo : ((2 : ℕ) : K[X]) * (C (1 / 2 : K) * X + 1) = X + 2 := by
    rw [Nat.cast_ofNat, ← C_ofNat, mul_add, ← mul_assoc, ← C_mul,
      mul_one_div_cancel (two_ne_zero (α := K)), C_1, one_mul, mul_one, C_ofNat]
  induction d using Nat.twoStepInduction with
  | zero =>
    rw [volterraPoly_one_of_isNormalizedArith isNormalizedArith_natCast,
      show (X : K[X]) = X * 1 by rw [mul_one], divX_X_mul, Int.ofNat_zero,
      Polynomial.Chebyshev.U_zero, one_comp]
  | one =>
    rw [volterraPoly_two_of_isNormalizedArith isNormalizedArith_natCast, Nat.cast_ofNat, C_ofNat,
      divX_X_mul, Int.ofNat_one, Polynomial.Chebyshev.U_one, mul_comp, ofNat_comp, X_comp, htwo]
  | more m ih1 ih2 =>
    rw [show m + 2 + 1 = (m + 1) + 2 by omega,
      divX_volterraPoly_natCast_add_two (Nat.succ_pos m), ih2, ih1]
    have hU := Polynomial.Chebyshev.U_add_two K (m : ℤ)
    rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by omega,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega] at hU
    rw [hU, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp, htwo]

/-- Polynomial bridge $Q_n^{\mathrm{id}}(X) = X\, U_{n-1}(\frac{1}{2} X + 1)$ (`1 ≤ n`). -/
theorem volterraPoly_natCast_eq_chebyshevU [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    volterraPoly (fun k : ℕ ↦ (k : K)) n =
      X * (Polynomial.Chebyshev.U K ((n - 1 : ℕ) : ℤ)).comp (C (1 / 2 : K) * X + 1) := by
  rw [← divX_volterraPoly_natCast_eq_chebyshevU hn, volterraPoly_def, X_mul_divX_recPoly _ _ hn]

/-- Pointwise evaluation $Q_n^{\mathrm{id}}(z) = z\, U_{n-1}(z / 2 + 1)$ (`1 ≤ n`). -/
theorem eval_volterraPoly_natCast_eq_chebyshevU [CharZero K] {n : ℕ} (hn : 1 ≤ n) (z : K) :
    (volterraPoly (fun k : ℕ ↦ (k : K)) n).eval z =
      z * (Polynomial.Chebyshev.U K ((n - 1 : ℕ) : ℤ)).eval (z / 2 + 1) := by
  rw [volterraPoly_natCast_eq_chebyshevU hn, eval_mul, eval_X, eval_comp, eval_add, eval_mul,
    eval_C, eval_X, eval_one, one_div_mul_eq_div]

end ChebyshevBridge

/-! ### Explicit roots and sign properties of $Q_n^{\mathrm{id}}(X) / X = U_{n-1}(X / 2 + 1)$ -/

/-- Smallest zero $\alpha_n = 2 \cos(\frac{n - 1}{n}\pi) - 2$ of $Q_n^{\mathrm{id}}(z) / z$. -/
noncomputable def chebyshevTransferAlpha (n : ℕ) : ℝ :=
  2 * Real.cos (((n - 1 : ℕ) : ℝ) / (n : ℝ) * Real.pi) - 2

theorem chebyshevTransferAlpha_def (n : ℕ) :
    chebyshevTransferAlpha n = 2 * Real.cos (((n - 1 : ℕ) : ℝ) / (n : ℝ) * Real.pi) - 2 := by rfl

/-- Largest zero $\beta_n = 2 \cos(\frac{1}{n}\pi) - 2$ of $Q_n^{\mathrm{id}}(z) / z$. -/
noncomputable def chebyshevTransferBeta (n : ℕ) : ℝ :=
  2 * Real.cos (1 / (n : ℝ) * Real.pi) - 2

theorem chebyshevTransferBeta_def (n : ℕ) :
    chebyshevTransferBeta n = 2 * Real.cos (1 / (n : ℝ) * Real.pi) - 2 := by rfl

private lemma cos_pi_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Real.cos (b * Real.pi) ≤ Real.cos (a * Real.pi) :=
  Real.strictAntiOn_cos.antitoneOn ⟨mul_nonneg ha Real.pi_pos.le, by nlinarith [Real.pi_pos]⟩
    ⟨mul_nonneg (ha.trans hab) Real.pi_pos.le, by nlinarith [Real.pi_pos]⟩
    (mul_le_mul_of_nonneg_right hab Real.pi_pos.le)

private lemma cos_pi_strictAnti {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Real.cos (b * Real.pi) < Real.cos (a * Real.pi) :=
  Real.strictAntiOn_cos ⟨mul_nonneg ha Real.pi_pos.le, by nlinarith [Real.pi_pos]⟩
    ⟨mul_nonneg (ha.trans hab.le) Real.pi_pos.le, by nlinarith [Real.pi_pos]⟩
    (mul_lt_mul_of_pos_right hab Real.pi_pos)

/-- Every `j ∈ Finset.Icc 1 (n - 1)` gives a real zero
`2 * Real.cos ((j : ℝ) / (n : ℝ) * Real.pi) - 2` of `(volterraPoly (fun k ↦ (k : ℝ)) n).divX`. -/
theorem eval_divX_volterraPoly_natCast_cos_eq_zero {n j : ℕ} (hj : j ∈ Finset.Icc 1 (n - 1)) :
    (volterraPoly (fun k : ℕ ↦ (k : ℝ)) n).divX.eval
        (2 * Real.cos ((j : ℝ) / (n : ℝ) * Real.pi) - 2) = 0 := by
  obtain ⟨hj1, hjn1⟩ := Finset.mem_Icc.mp hj
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := (j : ℝ) / (n : ℝ) * Real.pi
  have hθ_lt : θ < Real.pi := by
    simpa [θ] using
      mul_lt_mul_of_pos_right ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (by omega))) Real.pi_pos
  have hsin_ne : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos (div_pos (Nat.cast_pos.mpr hj1) hn_pos) Real.pi_pos)
      hθ_lt).ne'
  rw [divX_volterraPoly_natCast_eq_chebyshevU hn1, eval_comp, eval_add, eval_mul, eval_C, eval_X,
    eval_one, show (1 / 2 : ℝ) * (2 * Real.cos θ - 2) + 1 = Real.cos θ by ring]
  have hU := Polynomial.Chebyshev.U_real_cos θ ((n - 1 : ℕ) : ℤ)
  have hmul : ((((n - 1 : ℕ) : ℤ) : ℝ) + 1) * θ = (j : ℤ) * Real.pi := by
    rw [Int.cast_natCast, Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel, Int.cast_natCast]
    dsimp [θ]; field_simp [hn_pos.ne']
  rw [hmul, Real.sin_int_mul_pi] at hU; exact (mul_eq_zero.mp hU).resolve_right hsin_ne

private lemma strictAntiOn_cos_root {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun j : ℕ ↦ 2 * Real.cos ((j : ℝ) / (n : ℝ) * Real.pi) - 2)
      (Finset.Icc 1 (n - 1) : Set ℕ) := fun i _ j hj hij ↦ by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
  linarith [cos_pi_strictAnti (div_nonneg (Nat.cast_nonneg i) hn_pos.le)
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hn_pos) ((div_le_one hn_pos).mpr hjn)]

/-- Exact monic nodal factorization of `(volterraPoly (fun k : ℕ ↦ (k : ℝ)) n).divX` (`1 ≤ n`). -/
theorem divX_volterraPoly_natCast_eq_prod_cos {n : ℕ} (hn : 1 ≤ n) :
    (volterraPoly (fun k : ℕ ↦ (k : ℝ)) n).divX =
      ∏ j ∈ Finset.Icc 1 (n - 1),
        (X - C (2 * Real.cos ((j : ℝ) / (n : ℝ) * Real.pi) - 2)) := by
  let r : ℕ → ℝ := fun j ↦ 2 * Real.cos ((j : ℝ) / (n : ℝ) * Real.pi) - 2
  let Q : ℝ[X] := (volterraPoly (fun k : ℕ ↦ (k : ℝ)) n).divX
  let P : ℝ[X] := ∏ j ∈ Finset.Icc 1 (n - 1), (X - C (r j))
  change Q = P
  have hQ_monic : Q.Monic := monic_X.of_mul_monic_left <| by
    dsimp [Q]; rw [volterraPoly_def, X_mul_divX_recPoly _ _ hn, ← volterraPoly_def]
    exact monic_volterraPoly isNormalizedArith_natCast n
  have hQ_deg : Q.natDegree = n - 1 := natDegree_divX_volterraPoly isNormalizedArith_natCast n
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hP_deg : P.natDegree = n - 1 := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp [Nat.card_Icc]
  by_contra hne
  have hD_ne : Q - P ≠ 0 := sub_ne_zero.mpr hne
  have hD_deg_lt : (Q - P).natDegree < n - 1 :=
    lt_of_le_of_ne ((natDegree_sub_le Q P).trans (max_le hQ_deg.le hP_deg.le)) fun hdeg_eq ↦
      hD_ne <| leadingCoeff_eq_zero.mp <| by
        rw [leadingCoeff, hdeg_eq, coeff_sub,
          show Q.coeff (n - 1) = 1 from hQ_deg ▸ hQ_monic,
          show P.coeff (n - 1) = 1 from hP_deg ▸ hP_monic, sub_self]
  have hsub : (Finset.Icc 1 (n - 1)).image r ⊆ (Q - P).roots.toFinset := fun z hz ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hD_ne, IsRoot.def, eval_sub,
      eval_divX_volterraPoly_natCast_cos_eq_zero hj, eval_prod, Finset.prod_eq_zero hj (by simp),
      sub_zero]
  have hcard1 : n - 1 = ((Finset.Icc 1 (n - 1)).image r).card := by
    rw [Finset.card_image_of_injOn (strictAntiOn_cos_root hn).injOn, Nat.card_Icc,
      Nat.add_sub_cancel_right]
  have hcard2 := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    (card_roots' _))
  omega

/-- Characterization of real zeros of `(volterraPoly (fun k ↦ (k : ℝ)) n).divX` (`1 ≤ n`). -/
theorem eval_divX_volterraPoly_natCast_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {z : ℝ} :
    (volterraPoly (fun k : ℕ ↦ (k : ℝ)) n).divX.eval z = 0 ↔
      ∃ j ∈ Finset.Icc 1 (n - 1), 2 * Real.cos ((j : ℝ) / (n : ℝ) * Real.pi) - 2 = z := by
  rw [divX_volterraPoly_natCast_eq_prod_cos hn, eval_prod, Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨j, hj, hj0⟩ ↦ ⟨j, hj, (sub_eq_zero.mp (by simpa using hj0)).symm⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by simp [h]⟩⟩

/-- For `2 ≤ n`, `chebyshevTransferAlpha n` is a zero of `(volterraPoly ... n).divX`. -/
theorem eval_divX_volterraPoly_natCast_chebyshevTransferAlpha {n : ℕ} (hn : 2 ≤ n) :
    (volterraPoly (fun k : ℕ ↦ (k : ℝ)) n).divX.eval (chebyshevTransferAlpha n) = 0 := by
  rw [chebyshevTransferAlpha_def]
  exact eval_divX_volterraPoly_natCast_cos_eq_zero (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

/-- For `2 ≤ n`, `chebyshevTransferBeta n` is a zero of `(volterraPoly ... n).divX`. -/
theorem eval_divX_volterraPoly_natCast_chebyshevTransferBeta {n : ℕ} (hn : 2 ≤ n) :
    (volterraPoly (fun k : ℕ ↦ (k : ℝ)) n).divX.eval (chebyshevTransferBeta n) = 0 := by
  simpa [chebyshevTransferBeta_def] using
    eval_divX_volterraPoly_natCast_cos_eq_zero (n := n) (j := 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)

/-- For `2 ≤ n`, `chebyshevTransferAlpha n` and `chebyshevTransferBeta n` are the smallest and
largest real zeros of `(volterraPoly (fun k : ℕ ↦ (k : ℝ)) n).divX`. -/
theorem mem_Icc_chebyshevTransfer_of_eval_divX_volterraPoly_eq_zero {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz : (volterraPoly (fun k : ℕ ↦ (k : ℝ)) n).divX.eval z = 0) :
    chebyshevTransferAlpha n ≤ z ∧ z ≤ chebyshevTransferBeta n := by
  obtain ⟨j, hj, rfl⟩ := (eval_divX_volterraPoly_natCast_eq_zero_iff (by omega)).mp hz
  obtain ⟨hj1, hjn1⟩ := Finset.mem_Icc.mp hj
  have hanti := (strictAntiOn_cos_root (by omega : 1 ≤ n)).antitoneOn
  refine ⟨?_, ?_⟩
  · rw [chebyshevTransferAlpha_def]
    exact hanti hj (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hjn1
  · simpa [chebyshevTransferBeta_def] using
      hanti (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hj hj1

/-- For `2 ≤ n`, `chebyshevTransferBeta n < 0`. -/
theorem chebyshevTransferBeta_lt_zero {n : ℕ} (hn : 2 ≤ n) : chebyshevTransferBeta n < 0 := by
  have h0 := eval_divX_volterraPoly_natCast_chebyshevTransferBeta hn; rw [volterraPoly_def] at h0
  exact neg_of_eval_divX_recPoly_eq_zero isNormalizedArith_natCast isNonnegArith_natCast
    isPosArith_const_one (by omega : 1 ≤ n) (Nat.cast_pos.mpr (by omega)) h0

/-- For `2 ≤ n`, `chebyshevTransferAlpha n < 0`. -/
theorem chebyshevTransferAlpha_lt_zero {n : ℕ} (hn : 2 ≤ n) : chebyshevTransferAlpha n < 0 :=
  (mem_Icc_chebyshevTransfer_of_eval_divX_volterraPoly_eq_zero hn
    (eval_divX_volterraPoly_natCast_chebyshevTransferAlpha hn)).2.trans_lt
      (chebyshevTransferBeta_lt_zero hn)

private lemma cos_root_bounds_of_le {m n j : ℕ} (hm_le : m ≤ n) (hj : j ∈ Finset.Icc 1 (m - 1)) :
    chebyshevTransferAlpha n ≤ 2 * Real.cos ((j : ℝ) / (m : ℝ) * Real.pi) - 2 ∧
      2 * Real.cos ((j : ℝ) / (m : ℝ) * Real.pi) - 2 ≤ chebyshevTransferBeta n := by
  obtain ⟨hj1, hjm1⟩ := Finset.mem_Icc.mp hj
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : 1 / (n : ℝ) ≤ (j : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (Nat.cast_le.mpr hm_le)).trans
      (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hj1) hm_pos.le)
  have hhi : (j : ℝ) / (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hn_pos, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hjm : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ m)
    have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm_le
    nlinarith
  have hn1_le : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
  rw [chebyshevTransferAlpha_def, chebyshevTransferBeta_def]
  exact ⟨by linarith [cos_pi_anti (by positivity) hhi hn1_le],
    by linarith [cos_pi_anti (by positivity) hlo (hhi.trans hn1_le)]⟩

/-- Alternating-sign strict positivity `0 < (-1)^m Q_m^{\mathrm{id}}(x)` for
`x < chebyshevTransferAlpha n` (`2 ≤ n`, `m ∈ Finset.Icc 1 n`). -/
theorem alternating_eval_volterraPoly_natCast_pos_of_lt_alpha {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x < chebyshevTransferAlpha n) {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    0 < (-1 : ℝ) ^ m * (volterraPoly (fun k : ℕ ↦ (k : ℝ)) m).eval x := by
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  have hx_neg : x < 0 := hx.trans (chebyshevTransferAlpha_lt_zero hn)
  rw [volterraPoly_def, ← X_mul_divX_recPoly _ _ hm1, eval_mul, eval_X, ← volterraPoly_def,
    divX_volterraPoly_natCast_eq_prod_cos hm1, eval_prod]
  have hpow : (-1 : ℝ) ^ m = (-1 : ℝ) * (-1 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
  have hpow1 : (-1 : ℝ) ^ (m - 1) = ∏ _j ∈ Finset.Icc 1 (m - 1), (-1 : ℝ) := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel_right]
  rw [hpow, mul_assoc, ← mul_assoc ((-1 : ℝ) ^ (m - 1)), mul_comm ((-1 : ℝ) ^ (m - 1)) x,
    mul_assoc x, ← mul_assoc (-1 : ℝ) x, hpow1, ← Finset.prod_mul_distrib]
  refine mul_pos (by linarith) (Finset.prod_pos fun j hj ↦ ?_)
  rw [eval_sub, eval_X, eval_C]; linarith [(cos_root_bounds_of_le hmn hj).1]

/-- Strict negativity `Q_m^{\mathrm{id}}(x) < 0` on `(chebyshevTransferBeta n, 0)` for all
`m ∈ Finset.Icc 1 n`. -/
theorem eval_volterraPoly_natCast_neg_of_mem_Ioo_beta {n : ℕ} {x : ℝ}
    (hx_gt : chebyshevTransferBeta n < x) (hx_neg : x < 0) {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    (volterraPoly (fun k : ℕ ↦ (k : ℝ)) m).eval x < 0 := by
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  rw [volterraPoly_def, ← X_mul_divX_recPoly _ _ hm1, eval_mul, eval_X, ← volterraPoly_def,
    divX_volterraPoly_natCast_eq_prod_cos hm1, eval_prod]
  refine mul_neg_of_neg_of_pos hx_neg (Finset.prod_pos fun j hj ↦ ?_)
  rw [eval_sub, eval_X, eval_C]; linarith [(cos_root_bounds_of_le hmn hj).2]

/-! ### Zero transfer to associated Laguerre polynomials and strict $n \ge 3$ refinements -/

/-- Closed-interval zero-transfer bound (`2 ≤ n`): every `z : ℝ` with
`(Polynomial.genLaguerre ℝ 1 (n - 1)).eval (-z) = 0` lies in
`[chebyshevTransferAlpha n * (n - 1), chebyshevTransferBeta n]`. -/
theorem mem_Icc_of_eval_genLaguerre_one_neg_eq_zero {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz : (Polynomial.genLaguerre ℝ 1 (n - 1)).eval (-z) = 0) :
    z ∈ Set.Icc (chebyshevTransferAlpha n * ((n - 1 : ℕ) : ℝ)) (chebyshevTransferBeta n) := by
  have hdiv0 : (hereditaryPoly (fun k : ℕ ↦ (k : ℝ)) n).divX.eval z = 0 := by
    have h := natCast_mul_eval_divX_hereditaryPoly_natCast (K := ℝ) (by omega : 1 ≤ n) z
    rw [hz] at h; exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hz_neg : z < 0 := by
    rw [hereditaryPoly_def] at hdiv0
    exact neg_of_eval_divX_recPoly_eq_zero isNormalizedArith_natCast isNonnegArith_natCast
      isPosArith_natCast (by omega : 1 ≤ n) (Nat.cast_pos.mpr (by omega)) hdiv0
  have hκ_pos : 0 < -chebyshevTransferAlpha n := neg_pos.mpr (chebyshevTransferAlpha_lt_zero hn)
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have hlt' : z < -(-chebyshevTransferAlpha n) * maxPrefix (fun k : ℕ ↦ (k : ℝ)) (n - 1) := by
      rw [neg_neg, maxPrefix_natCast]; exact hlt
    have hne := eval_divX_recPoly_ne_zero_of_lt_neg_mul_maxPrefix (fun k : ℕ ↦ (k : ℝ))
      isPosArith_natCast hκ_pos (fun _ hx _ hm ↦
        alternating_eval_volterraPoly_natCast_pos_of_lt_alpha hn (by simpa using hx) hm) hlt'
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [← hereditaryPoly_def] at hne; exact hne hdiv0
  · by_contra hgt; push Not at hgt
    have hne := eval_divX_recPoly_ne_zero_of_mem_Ioo (fun k : ℕ ↦ (k : ℝ))
      (fun _ hk1 ↦ Nat.one_le_cast.mpr hk1)
      (fun _ hx1 hx2 _ hm ↦ eval_volterraPoly_natCast_neg_of_mem_Ioo_beta hx1 hx2 hm)
      ⟨hgt, hz_neg⟩ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [← hereditaryPoly_def] at hne; exact hne hdiv0

/-- Polynomial-composition form of `mem_Icc_of_eval_genLaguerre_one_neg_eq_zero` (`2 ≤ n`). -/
theorem mem_Icc_of_eval_comp_neg_X_genLaguerre_one_eq_zero {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz : ((Polynomial.genLaguerre ℝ 1 (n - 1)).comp (-X)).eval z = 0) :
    z ∈ Set.Icc (chebyshevTransferAlpha n * ((n - 1 : ℕ) : ℝ)) (chebyshevTransferBeta n) := by
  rw [eval_comp, eval_neg, eval_X] at hz; exact mem_Icc_of_eval_genLaguerre_one_neg_eq_zero hn hz

/-- Scaled-`hereditaryPoly` `divX` form of `mem_Icc_of_eval_genLaguerre_one_neg_eq_zero`. -/
theorem mem_Icc_of_eval_divX_C_natCast_mul_hereditaryPoly_natCast_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {z : ℝ} (hz : (C (n : ℝ) * hereditaryPoly (fun k : ℕ ↦ (k : ℝ)) n).divX.eval z = 0) :
    z ∈ Set.Icc (chebyshevTransferAlpha n * ((n - 1 : ℕ) : ℝ)) (chebyshevTransferBeta n) := by
  rw [divX_C_natCast_mul_hereditaryPoly_natCast (by omega : 1 ≤ n)] at hz
  exact mem_Icc_of_eval_comp_neg_X_genLaguerre_one_eq_zero hn hz

private lemma chebyshevTransfer_three_le_bounds {n : ℕ} (hn : 3 ≤ n) :
    chebyshevTransferAlpha n ≤ -3 ∧ -1 ≤ chebyshevTransferBeta n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h23 : (2 : ℝ) / 3 ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hn_pos, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
    linarith [show (3 : ℝ) ≤ (n : ℝ) from Nat.ofNat_le_cast.mpr hn]
  have hn1_le : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
  have h13 : 1 / (n : ℝ) ≤ (1 : ℝ) / 3 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) (Nat.ofNat_le_cast.mpr hn)
  have hc23 : Real.cos ((2 : ℝ) / 3 * Real.pi) = -(1 / 2) := by
    rw [show (2 : ℝ) / 3 * Real.pi = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hc13 : Real.cos ((1 : ℝ) / 3 * Real.pi) = 1 / 2 := by
    rw [show (1 : ℝ) / 3 * Real.pi = Real.pi / 3 by ring, Real.cos_pi_div_three]
  rw [chebyshevTransferAlpha_def, chebyshevTransferBeta_def]
  exact ⟨by linarith [cos_pi_anti (by positivity) h23 hn1_le],
    by linarith [cos_pi_anti (by positivity) h13 (by norm_num)]⟩

private lemma eval_volterraPoly_sub_two_beta_neg_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (volterraPoly (fun k : ℕ ↦ (k : ℝ)) (n - 2)).eval (chebyshevTransferBeta n) < 0 := by
  have hn2_pos : 1 ≤ n - 2 := by omega
  rw [volterraPoly_def, ← X_mul_divX_recPoly _ _ hn2_pos, eval_mul, eval_X, ← volterraPoly_def,
    divX_volterraPoly_natCast_eq_prod_cos hn2_pos, eval_prod]
  refine mul_neg_of_neg_of_pos (chebyshevTransferBeta_lt_zero (by omega))
    (Finset.prod_pos fun j hj ↦ ?_)
  obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
  rw [eval_sub, eval_X, eval_C, chebyshevTransferBeta_def]
  have hn2_pos' : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : 1 / (n : ℝ) < (j : ℝ) / ((n - 2 : ℕ) : ℝ) :=
    (one_div_lt_one_div_of_lt hn2_pos' (Nat.cast_lt.mpr (by omega))).trans_le
      (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hj1) hn2_pos'.le)
  have hle : (j : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hn2_pos').mpr (Nat.cast_le.mpr (by omega))
  linarith [cos_pi_strictAnti (by positivity) hlt hle]

/-- Strict open-interval zero-transfer bound (`3 ≤ n`): every `z : ℝ` with
`(Polynomial.genLaguerre ℝ 1 (n - 1)).eval (-z) = 0` lies strictly inside
`(chebyshevTransferAlpha n * (n - 1), chebyshevTransferBeta n)`. -/
theorem mem_Ioo_of_eval_genLaguerre_one_neg_eq_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) {z : ℝ}
    (hz : (Polynomial.genLaguerre ℝ 1 (n - 1)).eval (-z) = 0) :
    z ∈ Set.Ioo (chebyshevTransferAlpha n * ((n - 1 : ℕ) : ℝ)) (chebyshevTransferBeta n) := by
  have hPz0 : (hereditaryPoly (fun k : ℕ ↦ (k : ℝ)) n).eval z = 0 := by
    rw [eval_hereditaryPoly_natCast_eq_genLaguerre (by omega : 1 ≤ n), hz, mul_zero]
  have hz_Icc := mem_Icc_of_eval_genLaguerre_one_neg_eq_zero (by omega) hz
  have hz_neg : z < 0 := hz_Icc.2.trans_lt (chebyshevTransferBeta_lt_zero (by omega))
  obtain ⟨hα3, hβ1⟩ := chebyshevTransfer_three_le_bounds hn
  refine ⟨lt_of_le_of_ne hz_Icc.1 fun heq ↦ ?_, lt_of_le_of_ne hz_Icc.2 fun heq ↦ ?_⟩
  · have hpos := alternating_eval_hereditaryPoly_pos_of_le_neg_mul_of_three_le
      isNormalizedArith_natCast hn (κ := -chebyshevTransferAlpha n) (by linarith)
      (by norm_num; linarith)
      (fun _ hx _ hm ↦ alternating_eval_volterraPoly_natCast_pos_of_lt_alpha (by omega)
        (by simpa using hx) hm) (y := z) (by linarith) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hPz0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  · have hneg := eval_hereditaryPoly_neg_of_mem_Ico_of_three_le isNormalizedArith_natCast hn
      (μ := chebyshevTransferBeta n) (by norm_num; linarith)
      (chebyshevTransferBeta_lt_zero (by omega))
      (fun _ hx1 hx2 _ hm ↦ eval_volterraPoly_natCast_neg_of_mem_Ioo_beta hx1 hx2 hm)
      (eval_volterraPoly_sub_two_beta_neg_of_three_le hn) (x := z) ⟨by linarith, hz_neg⟩
    rw [hPz0] at hneg; exact lt_irrefl 0 hneg

private lemma ratio_lt_one_of_eval_genLaguerre_neg_eq_zero {n : ℕ} (hn : 3 ≤ n) {z : ℝ}
    (hz : (Polynomial.genLaguerre ℝ 1 (n - 1)).eval (-z) = 0) :
    z / (((n - 1 : ℕ) : ℝ) * chebyshevTransferAlpha n) < 1 ∧ chebyshevTransferBeta n / z < 1 := by
  obtain ⟨hlo, hhi⟩ := mem_Ioo_of_eval_genLaguerre_one_neg_eq_zero_of_three_le hn hz
  have hden_neg : ((n - 1 : ℕ) : ℝ) * chebyshevTransferAlpha n < 0 :=
    mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (by omega)) (chebyshevTransferAlpha_lt_zero (by omega))
  exact ⟨(div_lt_one_of_neg hden_neg).mpr (by linarith),
    (div_lt_one_of_neg (hhi.trans (chebyshevTransferBeta_lt_zero (by omega)))).mpr hhi⟩

/-- Strict endpoint-ratio inequalities (`3 ≤ n`) for every real zero `z` of
`(C (n : ℝ) * hereditaryPoly (fun k ↦ (k : ℝ)) n).divX`. -/
theorem chebyshev_laguerre_ratio_lt_one_of_three_le {n : ℕ} (hn : 3 ≤ n) {z : ℝ}
    (hz : (C (n : ℝ) * hereditaryPoly (fun k : ℕ ↦ (k : ℝ)) n).divX.eval z = 0) :
    z / (((n - 1 : ℕ) : ℝ) * chebyshevTransferAlpha n) < 1 ∧
      chebyshevTransferBeta n / z < 1 := by
  rw [divX_C_natCast_mul_hereditaryPoly_natCast (by omega : 1 ≤ n), eval_comp, eval_neg,
    eval_X] at hz
  exact ratio_lt_one_of_eval_genLaguerre_neg_eq_zero hn hz

/-- Strict endpoint-ratio inequalities (`3 ≤ n`) for the extremal real zeros of
$n\, P_n^{\mathrm{id}}(z) / z = L_{n-1}^{(1)}(-z)$. -/
theorem chebyshev_laguerre_extremal_ratio_lt_one_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (-Polynomial.genLaguerreZero 1 (n - 1) ⟨n - 2, by omega⟩) /
        (((n - 1 : ℕ) : ℝ) * chebyshevTransferAlpha n) < 1 ∧
      chebyshevTransferBeta n / (-Polynomial.genLaguerreSmallestZero 1 (n - 1)) < 1 :=
  ⟨(ratio_lt_one_of_eval_genLaguerre_neg_eq_zero hn (by simp)).1,
    (ratio_lt_one_of_eval_genLaguerre_neg_eq_zero hn (by
      simpa using Polynomial.eval_genLaguerreSmallestZero (by norm_num) (by omega : 0 < n - 1))).2⟩

/-- At degree `n = 2`, both endpoints and the unique real zero equal `-2`, with ratios `1`. -/
theorem chebyshev_laguerre_two_endpoint_eq :
    chebyshevTransferAlpha 2 = -2 ∧ chebyshevTransferBeta 2 = -2 ∧
      (∀ z : ℝ,
        (C (2 : ℝ) * hereditaryPoly (fun k : ℕ ↦ (k : ℝ)) 2).divX.eval z = 0 ↔ z = -2) ∧
      (-2 : ℝ) / (((2 - 1 : ℕ) : ℝ) * chebyshevTransferAlpha 2) = 1 ∧
      chebyshevTransferBeta 2 / (-2 : ℝ) = 1 := by
  have h2 : chebyshevTransferAlpha 2 = -2 ∧ chebyshevTransferBeta 2 = -2 := by
    rw [chebyshevTransferAlpha_def, chebyshevTransferBeta_def,
      show ((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * Real.pi = Real.pi / 2 by norm_num; ring,
      show 1 / ((2 : ℕ) : ℝ) * Real.pi = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two]
    norm_num
  refine ⟨h2.1, h2.2, fun z ↦ ?_, by rw [h2.1]; norm_num, by rw [h2.2]; norm_num⟩
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    divX_C_natCast_mul_hereditaryPoly_natCast (by decide : 1 ≤ 2), eval_comp, eval_neg, eval_X,
    Polynomial.genLaguerre_one, eval_sub, eval_C, eval_X]
  norm_num; constructor <;> intro h <;> linarith

/-! ### Associated Laguerre zero enclosure for $L_m^{(1)}$ (real and complex roots) -/

private lemma neg_chebyshevTransfer_succ (m : ℕ) :
    -chebyshevTransferBeta (m + 1) = 2 - 2 * Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)) ∧
      -(chebyshevTransferAlpha (m + 1) * (((m + 1) - 1 : ℕ) : ℝ)) =
        (2 - 2 * Real.cos ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) * (m : ℝ) := by
  rw [chebyshevTransferBeta_def, chebyshevTransferAlpha_def, Nat.add_sub_cancel]
  exact ⟨by rw [one_div_mul_eq_div]; ring, by rw [div_mul_eq_mul_div]; ring⟩

/-- Closed-interval enclosure for all real zeros of `Polynomial.genLaguerre ℝ 1 m` (`1 ≤ m`). -/
theorem mem_Icc_of_eval_genLaguerre_one_eq_zero_of_one_le {m : ℕ} (hm : 1 ≤ m) {z : ℝ}
    (hz : (Polynomial.genLaguerre ℝ 1 m).eval z = 0) :
    z ∈ Set.Icc (2 - 2 * Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)))
      ((2 - 2 * Real.cos ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) * (m : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := mem_Icc_of_eval_genLaguerre_one_neg_eq_zero (by omega : 2 ≤ m + 1)
    (z := -z) (by simpa using hz)
  obtain ⟨hβ, hα⟩ := neg_chebyshevTransfer_succ m
  exact ⟨by linarith, by linarith⟩

/-- Closed-interval enclosure for all real zeros of `Polynomial.genLaguerre ℝ 1 m` (`2 ≤ m`). -/
theorem mem_Icc_of_eval_genLaguerre_one_eq_zero {m : ℕ} (hm : 2 ≤ m) {z : ℝ}
    (hz : (Polynomial.genLaguerre ℝ 1 m).eval z = 0) :
    z ∈ Set.Icc (2 - 2 * Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)))
      ((2 - 2 * Real.cos ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) * (m : ℝ)) :=
  mem_Icc_of_eval_genLaguerre_one_eq_zero_of_one_le (by omega) hz

/-- Strict open-interval enclosure for all real zeros of `Polynomial.genLaguerre ℝ 1 m`
(`2 ≤ m`). -/
theorem mem_Ioo_of_eval_genLaguerre_one_eq_zero {m : ℕ} (hm : 2 ≤ m) {z : ℝ}
    (hz : (Polynomial.genLaguerre ℝ 1 m).eval z = 0) :
    z ∈ Set.Ioo (2 - 2 * Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)))
      ((2 - 2 * Real.cos ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) * (m : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := mem_Ioo_of_eval_genLaguerre_one_neg_eq_zero_of_three_le
    (by omega : 3 ≤ m + 1) (z := -z) (by simpa using hz)
  obtain ⟨hβ, hα⟩ := neg_chebyshevTransfer_succ m
  exact ⟨by linarith, by linarith⟩

private lemma im_eq_zero_and_eval_re_of_eval_complex_genLaguerre_one {m : ℕ} {z : ℂ}
    (hz : (Polynomial.genLaguerre ℂ 1 m).eval z = 0) :
    z.im = 0 ∧ (Polynomial.genLaguerre ℝ 1 m).eval z.re = 0 := by
  let p : ℝ[X] := Polynomial.genLaguerre ℝ 1 m
  have hmap : Polynomial.genLaguerre ℂ 1 m = p.map (algebraMap ℝ ℂ) := by simp [p]
  have hsplits : p.Splits := Polynomial.splits_genLaguerre (by norm_num : (-1 : ℝ) < 1) m
  rw [hmap, hsplits.eq_prod_roots, Polynomial.map_mul, map_C, Polynomial.map_multiset_prod,
    eval_mul, eval_C, Multiset.map_map] at hz
  have hlc_ne : algebraMap ℝ ℂ p.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr
      (leadingCoeff_ne_zero.mpr (Polynomial.genLaguerre_ne_zero ℝ 1 m))
  have hprod0 := (mul_eq_zero.mp hz).resolve_left hlc_ne
  rw [eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hprod0
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp hprod0
  simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C,
    Complex.coe_algebraMap, sub_eq_zero] at hr0
  subst hr0
  exact ⟨Complex.ofReal_im r,
    by simpa [Complex.ofReal_re] using (mem_roots (Polynomial.genLaguerre_ne_zero ℝ 1 m)).mp hr⟩

/-- Every complex zero `z : ℂ` of `Polynomial.genLaguerre ℂ 1 m` (`1 ≤ m`) satisfies `z.im = 0` and
`z.re ∈ [2 - 2 * cos (π / (m + 1)), (2 - 2 * cos (m * π / (m + 1))) * m]`. -/
theorem im_eq_zero_and_re_mem_Icc_of_eval_complex_genLaguerre_one_eq_zero_of_one_le {m : ℕ}
    (hm : 1 ≤ m) {z : ℂ} (hz : (Polynomial.genLaguerre ℂ 1 m).eval z = 0) :
    z.im = 0 ∧
      z.re ∈ Set.Icc (2 - 2 * Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)))
        ((2 - 2 * Real.cos ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) * (m : ℝ)) :=
  let ⟨him, hre⟩ := im_eq_zero_and_eval_re_of_eval_complex_genLaguerre_one hz
  ⟨him, mem_Icc_of_eval_genLaguerre_one_eq_zero_of_one_le hm hre⟩

/-- Every complex zero `z : ℂ` of `Polynomial.genLaguerre ℂ 1 m` (`2 ≤ m`) satisfies `z.im = 0` and
`z.re ∈ [2 - 2 * cos (π / (m + 1)), (2 - 2 * cos (m * π / (m + 1))) * m]`. -/
theorem im_eq_zero_and_re_mem_Icc_of_eval_complex_genLaguerre_one_eq_zero {m : ℕ} (hm : 2 ≤ m)
    {z : ℂ} (hz : (Polynomial.genLaguerre ℂ 1 m).eval z = 0) :
    z.im = 0 ∧
      z.re ∈ Set.Icc (2 - 2 * Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)))
        ((2 - 2 * Real.cos ((m : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) * (m : ℝ)) :=
  im_eq_zero_and_re_mem_Icc_of_eval_complex_genLaguerre_one_eq_zero_of_one_le (by omega) hz

/-! ### Even-indexed Fibonacci evaluation and Laguerre–Fibonacci transfer identity -/

private lemma fib_two_mul_add_four (k : ℕ) :
    Nat.fib (2 * (k + 2)) + Nat.fib (2 * k) = 3 * Nat.fib (2 * (k + 1)) := by
  have h1 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
  have h2 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
  have h3 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
  rw [show 2 * (k + 2) = 2 * k + 4 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]; omega

/-- Evaluating `volterraPoly` for `k ↦ (k : K)` at `1` (`1 ≤ n`) yields `Nat.fib (2 * n)`. -/
theorem eval_one_volterraPoly_natCast {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    (volterraPoly (fun k : ℕ ↦ (k : K)) n).eval 1 = (Nat.fib (2 * n) : K) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction d using Nat.twoStepInduction with
  | zero =>
    rw [volterraPoly_one_of_isNormalizedArith isNormalizedArith_natCast, eval_X, Nat.mul_one,
      Nat.fib_two, Nat.cast_one]
  | one =>
    rw [volterraPoly_two_of_isNormalizedArith isNormalizedArith_natCast, eval_mul, eval_add,
      eval_X, eval_C, show Nat.fib (2 * (1 + 1)) = 3 by decide]; norm_num
  | more m ih1 ih2 =>
    rw [show m + 2 + 1 = (m + 1) + 2 by omega, eval_volterraPoly_natCast_add_two (Nat.succ_pos m),
      ih2, ih1]
    have hfib := congrArg (Nat.cast (R := K)) (fib_two_mul_add_four (m + 1))
    push_cast at hfib; linear_combination -hfib

/-- **Laguerre–Fibonacci transfer identity** (`1 ≤ n`, valid for every `y : K` over any
characteristic-zero field `K`):
$L_{n-1}^{(1)}(y) - F_{2n} = -\sum_{k=1}^{n-1} (\frac{y}{k} + 1) L_{k-1}^{(1)}(y) F_{2(n-k)}$. -/
theorem eval_genLaguerre_one_sub_fib {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (y : K) :
    (Polynomial.genLaguerre K 1 (n - 1)).eval y - (Nat.fib (2 * n) : K) =
      -∑ k ∈ Finset.Icc 1 (n - 1),
        (y / (k : K) + 1) * (Polynomial.genLaguerre K 1 (k - 1)).eval y *
          (Nat.fib (2 * (n - k)) : K) := by
  have hQ1 : ∀ r : ℕ, 1 ≤ r →
      (volterraPoly (fun j : ℕ ↦ (j : K)) r).divX.eval (1 : K) = (Nat.fib (2 * r) : K) :=
    fun r hr ↦ by rw [eval_divX_volterraPoly_eq_div _ hr one_ne_zero, div_one,
      eval_one_volterraPoly_natCast hr]
  have hft := divX_fundamental_transfer_field (g := fun k : ℕ ↦ (k : K))
    (h := fun k : ℕ ↦ (k : K)) (1 : K) (-y) hn fun k hk1 _ ↦ Nat.cast_ne_zero.mpr (by omega)
  rw [← hereditaryPoly_def, natCast_mul_eval_divX_hereditaryPoly_natCast hn, neg_neg,
    hQ1 n hn] at hft
  rw [hft, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn1⟩ := Finset.mem_Icc.mp hk
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPk : (recPoly (fun j : ℕ ↦ (j : K)) (fun j : ℕ ↦ (j : K)) k).divX.eval (-y) =
      (Polynomial.genLaguerre K 1 (k - 1)).eval y / (k : K) := by
    rw [← hereditaryPoly_def, eq_div_iff hk_ne, mul_comm,
      natCast_mul_eval_divX_hereditaryPoly_natCast hk1, neg_neg]
  rw [hPk, hQ1 (n - k) (by omega)]; field_simp [hk_ne]; ring

end Papers.arxiv_2304_02694
