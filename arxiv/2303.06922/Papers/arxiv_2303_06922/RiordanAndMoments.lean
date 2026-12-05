module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyile Liang, Yaling Wang, Yi Wang,
   "Analytic aspects of generalized central trinomial coefficients", arXiv:2303.06922,
   https://arxiv.org/abs/2303.06922, DOI: https://doi.org/10.1016/j.jmaa.2023.127424. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.StieltjesMoment
public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import PaperLib.Combinatorics.Enumerative.RecursiveMatrix
public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.Combinatorics.Riordan.Sequence
public import Papers.arxiv_2303_06922.Defs
public import TauCeti.Combinatorics.Enumerative.Catalan

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Riordan Arrays, Hankel Determinants, Log-Convexity, and Stieltjes Moments

Formalization of Section 3 (Part 1) of Huyile Liang, Yaling Wang, and Yi Wang,
*Analytic aspects of generalized central trinomial coefficients* (`arXiv:2303.06922`, JMAA 2023),
under standard Lean axioms:

- **Lemma 3.1, Corollary 3.2, Lemma 3.3**: Fundamental theorems of recursive matrices and Riordan
  arrays, and the Hankel determinant formula for Catalan-like numbers.
- **Example 3.4**: Quadratic generating-series equation and Riordan-array representation of the
  generalized Motzkin matrix `M(b, c)` and generalized Motzkin numbers `M_n(b, c)`.
- **Theorem 3.5 & Eq. (1.3)**: Recursive-matrix and Riordan-array representations of the
  generalized trinomial triangle `T^+(b, c)`, and the algebraic generating-series identity for
  `T_n(b, c)`.
- **Corollary 3.6**: Hankel determinant `det [T_{i+j}(b, c)]_{0 ≤ i, j ≤ n} = 2^n c^{C(n+1, 2)}`.
- **Theorem 3.7**: Binomial convolution `∑ C(n, k) T_k(b, c) a^{n-k} = T_n(a + b, c)` and its
  binomial transform specialization `a = 1`.
- **Theorem 3.8 & Remark**: Exact characterizations of log-convexity (`b^2 ≥ 2c`) and the Stieltjes
  moment property (`b^2 ≥ 4c`) for `(T_n(b, c))_{n ≥ 0}` with `b, c > 0`, and specializations to
  central binomial coefficients `T_n(2, 1)` and central Delannoy numbers `T_n(3, 2)`.
-/

public section

namespace Papers.arxiv_2303_06922

open scoped BigOperators Matrix Nat PowerSeries
open Combinatorics

/-! ### 1. Fundamental Theorems of Recursive Matrices and Riordan Arrays -/

section Background

variable {R : Type*} [CommRing R]

/-- Fundamental identity for recursive matrices: the weighted row inner product recovers the
Catalan-like number at the sum of row indices. -/
theorem sum_mul_recursiveMatrix_mul_catalanLikeProd_eq (b c : ℕ → R) (m n : ℕ) :
    ∑ k ∈ Finset.range (min m n + 1),
      recursiveMatrix b c m k * recursiveMatrix b c n k * catalanLikeProd c k =
      catalanLike b c (m + n) :=
  Combinatorics.sum_mul_recursiveMatrix_mul_catalanLikeProd b c m n

/-- Matrix-factorization form of the fundamental theorem of recursive matrices:
`H = R * diag(δ) * Rᵀ`. -/
theorem hankelBlock_catalanLike_decomp (b c : ℕ → R) (N : ℕ) :
    Matrix.hankelBlock (catalanLike b c) N =
      Matrix.recursiveMatrixBlock b c N *
        Matrix.diagonal (fun k : Fin N ↦ catalanLikeProd c k.1) *
        (Matrix.recursiveMatrixBlock b c N)ᵀ :=
  Matrix.hankelBlock_catalanLike_eq_mul_diagonal_mul_transpose b c N

/-- Hankel determinant of a Catalan-like sequence as the product of cumulative `c`-products. -/
theorem det_hankelBlock_catalanLike_eq (b c : ℕ → R) (n : ℕ) :
    (Matrix.hankelBlock (catalanLike b c) (n + 1)).det =
      ∏ k ∈ Finset.range (n + 1), catalanLikeProd c k :=
  Matrix.det_hankelBlock_catalanLike_succ b c n

/-- Fundamental theorem of Riordan arrays: multiplication of a Riordan array by the coefficient
vector of a formal power series `h` extracts coefficients of `g * h(f)`. -/
theorem riordanArray_fundamental (D : RiordanArray R) (h : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), D.entry n k * PowerSeries.coeff k h =
      PowerSeries.coeff n (D.g * h.subst D.f) :=
  D.ltMulVec_toMatrix_apply h n

/-- Fundamental theorem of Riordan arrays in the column-series convention `x^k f(x)^k g(x)`,
valid for arbitrary formal power series `g`, `f`, `h`. -/
theorem riordanArray_fundamental_gf (g f h : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff n (g * (PowerSeries.X * f) ^ k) * PowerSeries.coeff k h =
      PowerSeries.coeff n (g * h.subst (PowerSeries.X * f)) := by
  have hXf0 : PowerSeries.constantCoeff (PowerSeries.X * f) = 0 := by simp
  rw [PowerSeries.coeff_mul]
  have hsub : ∀ m ≤ n,
      PowerSeries.coeff m (h.subst (PowerSeries.X * f)) =
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k h * PowerSeries.coeff m ((PowerSeries.X * f) ^ k) := by
    intro m hm
    rw [PowerSeries.coeff_subst_eq_sum_range h hXf0 m]
    refine Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk2 ↦ ?_
    · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hm))
    · simp only [Finset.mem_range, not_lt] at hk2
      have hord : (m : ℕ∞) < ((PowerSeries.X * f) ^ k).order :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk2))
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hXf0)
      rw [PowerSeries.coeff_of_lt_order m hord, smul_zero]
  have hcalc :
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 (h.subst (PowerSeries.X * f)) =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 g *
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k h * PowerSeries.coeff p.2 ((PowerSeries.X * f) ^ k) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n := by have := Finset.mem_antidiagonal.mp hp; omega
    rw [hsub p.2 hp2]
  rw [hcalc]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

end Background

/-! ### 2. Generalized Pascal Riordan Array and Generalized Motzkin Numbers (Example 3.4) -/

section MotzkinAndPascal

variable {R : Type*} [CommRing R]

private lemma subst_C_eq {a : R⟦X⟧} (r : R) :
    (PowerSeries.C r).subst a = PowerSeries.C r :=
  PowerSeries.subst_C r

private lemma subst_one_eq {a : R⟦X⟧} : (1 : R⟦X⟧).subst a = 1 := by
  rw [← map_one PowerSeries.C, subst_C_eq, map_one]

private lemma hasSubst_X_mul (u : R⟦X⟧) : PowerSeries.HasSubst (PowerSeries.X * u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by
    change PowerSeries.constantCoeff (PowerSeries.X * u) = 0; simp)

private noncomputable def invOneSubC (a : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ a ^ n

private lemma coeff_invOneSubC (a : R) (n : ℕ) :
    PowerSeries.coeff n (invOneSubC a) = a ^ n := by
  simp [invOneSubC]

private lemma constantCoeff_invOneSubC (a : R) :
    PowerSeries.constantCoeff (invOneSubC a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_invOneSubC, pow_zero]

private lemma one_sub_C_X_mul_invOneSubC (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * invOneSubC a = 1 := by
  ext n
  cases n with
  | zero =>
    simp [sub_mul, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_invOneSubC]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_invOneSubC]
    rw [pow_succ']; ring

private lemma invOneSubC_pow_succ (a : R) (k : ℕ) :
    invOneSubC a ^ (k + 1) = PowerSeries.mk fun n ↦ ((n + k).choose k : R) * a ^ n := by
  induction k with
  | zero => ext n; simp [coeff_invOneSubC]
  | succ k ih =>
    rw [pow_succ, ih]
    ext n
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, coeff_invOneSubC]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      ((i + k).choose k : R) * a ^ i * a ^ j)]
    have hpow : ∀ i ∈ Finset.range (n + 1),
        ((i + k).choose k : R) * a ^ i * a ^ (n - i) = ((i + k).choose k : R) * a ^ n := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hin]
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, ← Nat.cast_sum]
    congr 1
    rw [← add_assoc]
    exact congrArg (Nat.cast : ℕ → R) (Nat.sum_range_add_choose n k)

private noncomputable def genPascalRiordan (a : R) : RiordanArray R where
  g := invOneSubC a
  f := PowerSeries.X * invOneSubC a
  isUnit_constantCoeff_g := by rw [constantCoeff_invOneSubC]; exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    simp [PowerSeries.coeff_succ_X_mul, constantCoeff_invOneSubC]

private lemma genPascalRiordan_entry (a : R) (n k : ℕ) :
    (genPascalRiordan a).entry n k = if k ≤ n then (n.choose k : R) * a ^ (n - k) else 0 := by
  rw [RiordanArray.entry_def]
  change PowerSeries.coeff n (invOneSubC a * (PowerSeries.X * invOneSubC a) ^ k) = _
  rw [mul_pow, show invOneSubC a * (PowerSeries.X ^ k * invOneSubC a ^ k) =
    PowerSeries.X ^ k * invOneSubC a ^ (k + 1) by rw [pow_succ]; ring,
    invOneSubC_pow_succ, PowerSeries.coeff_X_pow_mul']
  split_ifs with hk
  · simp only [PowerSeries.coeff_mk, Nat.sub_add_cancel hk]
  · rfl

private noncomputable def evenCatalanSeries (c : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ if k % 2 = 0 then (catalan (k / 2) : R) * c ^ (k / 2) else 0

private lemma evenCatalanSeries_eq (c : R) :
    evenCatalanSeries c = 1 + PowerSeries.C c * PowerSeries.X ^ 2 * evenCatalanSeries c ^ 2 := by
  ext n
  match n with
  | 0 => simp [evenCatalanSeries, PowerSeries.coeff_zero_eq_constantCoeff]
  | 1 =>
    rw [map_add, PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    simp [evenCatalanSeries]
  | n + 2 =>
    rw [map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _)),
      zero_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun h ↦ absurd (show 2 ≤ n + 2 by omega) h),
      show n + 2 - 2 = n by omega, pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (evenCatalanSeries c) * PowerSeries.coeff j (evenCatalanSeries c)),
      evenCatalanSeries, PowerSeries.coeff_mk]
    simp only [PowerSeries.coeff_mk]
    by_cases hn : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rw [ite_eq_left_iff.mpr (by omega), show (2 * m + 2) / 2 = m + 1 by omega, catalan_succ',
        Finset.mul_sum]
      have hfilt :
          ∑ i ∈ Finset.range (2 * m + 1),
            c * ((if i % 2 = 0 then (catalan (i / 2) : R) * c ^ (i / 2) else 0) *
              if (2 * m - i) % 2 = 0 then
                (catalan ((2 * m - i) / 2) : R) * c ^ ((2 * m - i) / 2)
              else 0) =
          ∑ i ∈ (Finset.range (2 * m + 1)).filter (fun i ↦ i % 2 = 0),
            (catalan (i / 2) : R) * (catalan ((2 * m - i) / 2) : R) * c ^ (m + 1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        split_ifs with h1 h2
        · have hexp : i / 2 + (2 * m - i) / 2 = m := by omega
          calc c * ((catalan (i / 2) : R) * c ^ (i / 2) *
                ((catalan ((2 * m - i) / 2) : R) * c ^ ((2 * m - i) / 2)))
              = (catalan (i / 2) : R) * (catalan ((2 * m - i) / 2) : R) *
                  (c * (c ^ (i / 2) * c ^ ((2 * m - i) / 2))) := by ring
            _ = (catalan (i / 2) : R) * (catalan ((2 * m - i) / 2) : R) * c ^ (m + 1) := by
                rw [← pow_add, hexp, pow_succ']
        · omega
        · simp
        · simp
      rw [hfilt]
      have hbij :
          ∑ i ∈ (Finset.range (2 * m + 1)).filter (fun i ↦ i % 2 = 0),
            (catalan (i / 2) : R) * (catalan ((2 * m - i) / 2) : R) * c ^ (m + 1) =
          ∑ k ∈ Finset.range (m + 1),
            (catalan k : R) * (catalan (m - k) : R) * c ^ (m + 1) := by
        symm
        refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_range]; omega
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          exact ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          rw [show 2 * k / 2 = k by omega, show (2 * m - 2 * k) / 2 = m - k by omega]
      rw [hbij, ← Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ catalan i * catalan j)]
      push_cast; rfl
    · rw [ite_eq_right_iff.mpr (by omega)]
      symm
      rw [Finset.sum_eq_zero, mul_zero]
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      split_ifs <;> first | omega | simp

private lemma genMotzkinSeries_eq_mul_subst_evenCatalan (b c : R) :
    genMotzkinSeries b c =
      invOneSubC b * (evenCatalanSeries c).subst (PowerSeries.X * invOneSubC b) := by
  ext n
  have h := (genPascalRiordan b).ltMulVec_toMatrix_apply (evenCatalanSeries c) n
  change ∑ k ∈ Finset.range (n + 1),
      (genPascalRiordan b).entry n k * PowerSeries.coeff k (evenCatalanSeries c) =
      PowerSeries.coeff n
        (invOneSubC b * (evenCatalanSeries c).subst (PowerSeries.X * invOneSubC b)) at h
  rw [← h, coeff_genMotzkinSeries, genMotzkin_def]
  have hterm :
      ∑ k ∈ Finset.range (n + 1),
        (genPascalRiordan b).entry n k * PowerSeries.coeff k (evenCatalanSeries c) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ k % 2 = 0),
        (n.choose k * catalan (k / 2) : R) * b ^ (n - k) * c ^ (k / 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [genPascalRiordan_entry, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h),
      evenCatalanSeries, PowerSeries.coeff_mk]
    split_ifs
    · ring
    · simp
  rw [hterm]
  refine Finset.sum_bij (fun j _ ↦ 2 * j) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]; omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _; rw [show 2 * j / 2 = j by omega]

/-- Quadratic functional equation satisfied by the generalized Motzkin generating series
`M(b, c; x)`: `c x^2 M(b, c; x)^2 - (1 - b x) M(b, c; x) + 1 = 0`. -/
theorem genMotzkinSeries_quad (b c : R) :
    PowerSeries.C c * PowerSeries.X ^ 2 * (genMotzkinSeries b c) ^ 2 -
      (1 - PowerSeries.C b * PowerSeries.X) * genMotzkinSeries b c + 1 = 0 := by
  set u : R⟦X⟧ := invOneSubC b
  set psi : R⟦X⟧ := PowerSeries.X * u
  have hpsi : PowerSeries.HasSubst psi := hasSubst_X_mul u
  have hsub := congrArg (PowerSeries.subst psi) (evenCatalanSeries_eq c)
  rw [PowerSeries.subst_add hpsi, subst_one_eq, PowerSeries.subst_mul hpsi,
    PowerSeries.subst_mul hpsi, subst_C_eq, PowerSeries.subst_pow hpsi, PowerSeries.subst_X hpsi,
    PowerSeries.subst_pow hpsi] at hsub
  have hM : genMotzkinSeries b c = u * (evenCatalanSeries c).subst psi :=
    genMotzkinSeries_eq_mul_subst_evenCatalan b c
  have hu : (1 - PowerSeries.C b * PowerSeries.X) * u = 1 := one_sub_C_X_mul_invOneSubC b
  have h1 : (1 - PowerSeries.C b * PowerSeries.X) * genMotzkinSeries b c =
      (evenCatalanSeries c).subst psi := by
    rw [hM, ← mul_assoc, hu, one_mul]
  have h2 : PowerSeries.C c * PowerSeries.X ^ 2 * (genMotzkinSeries b c) ^ 2 =
      PowerSeries.C c * psi ^ 2 * ((evenCatalanSeries c).subst psi) ^ 2 := by
    rw [hM]; simp only [psi]; ring
  rw [h1, h2]
  linear_combination -hsub

/-- The generalized Motzkin Riordan array `M(b, c) = R(M(b, c; x), x M(b, c; x))`. -/
noncomputable def genMotzkinRiordan (b c : R) : RiordanArray R where
  g := genMotzkinSeries b c
  f := PowerSeries.X * genMotzkinSeries b c
  isUnit_constantCoeff_g := by rw [constantCoeff_genMotzkinSeries]; exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by simp [PowerSeries.coeff_succ_X_mul]

@[simp]
theorem genMotzkinRiordan_g (b c : R) :
    (genMotzkinRiordan b c).g = genMotzkinSeries b c := by
  rw [genMotzkinRiordan]

@[simp]
theorem genMotzkinRiordan_f (b c : R) :
    (genMotzkinRiordan b c).f = PowerSeries.X * genMotzkinSeries b c := by
  rw [genMotzkinRiordan]

theorem isNormalized_genMotzkinRiordan (b c : R) :
    (genMotzkinRiordan b c).IsNormalized := by
  rw [RiordanArray.isNormalized_iff, genMotzkinRiordan_g, constantCoeff_genMotzkinSeries]

/-- The `A`-series of the generalized Motzkin Riordan array is `1 + b X + c X^2`. -/
theorem genMotzkinRiordan_aSeries (b c : R) :
    (genMotzkinRiordan b c).aSeries =
      1 + PowerSeries.C b * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
  symm
  apply RiordanArray.eq_aSeries_of_f_eq_X_mul_subst
  have hf : PowerSeries.HasSubst (genMotzkinRiordan b c).f := (genMotzkinRiordan b c).hasSubst_f
  rw [PowerSeries.subst_add hf, PowerSeries.subst_add hf, subst_one_eq,
    PowerSeries.subst_mul hf, PowerSeries.subst_mul hf, subst_C_eq, subst_C_eq,
    PowerSeries.subst_pow hf, PowerSeries.subst_X hf, genMotzkinRiordan_f]
  linear_combination -PowerSeries.X * genMotzkinSeries_quad b c

/-- The `Z`-series of the generalized Motzkin Riordan array is `b + c X`. -/
theorem genMotzkinRiordan_zSeries (b c : R) :
    (genMotzkinRiordan b c).zSeries (isNormalized_genMotzkinRiordan b c) =
      PowerSeries.C b + PowerSeries.C c * PowerSeries.X := by
  symm
  apply RiordanArray.eq_zSeries_of_g_mul_one_sub_X_mul_subst
  have hf : PowerSeries.HasSubst (genMotzkinRiordan b c).f := (genMotzkinRiordan b c).hasSubst_f
  rw [PowerSeries.subst_add hf, PowerSeries.subst_mul hf, subst_C_eq, subst_C_eq,
    PowerSeries.subst_X hf, genMotzkinRiordan_g, genMotzkinRiordan_f]
  linear_combination -genMotzkinSeries_quad b c

private lemma coeff_quad_series (b c : R) (j : ℕ) :
    PowerSeries.coeff j
      (1 + PowerSeries.C b * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 : R⟦X⟧) =
      if j = 0 then 1 else if j = 1 then b else if j = 2 then c else 0 := by
  match j with
  | 0 => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | 1 => simp [PowerSeries.coeff_X_pow]
  | 2 => simp [PowerSeries.coeff_X_pow]
  | j + 3 =>
    simp [PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      show j + 3 ≠ 1 by omega, show j + 3 ≠ 2 by omega]

private lemma coeff_lin_series (b c : R) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.C b + PowerSeries.C c * PowerSeries.X : R⟦X⟧) =
      if j = 0 then b else if j = 1 then c else 0 := by
  match j with
  | 0 => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | 1 => simp
  | j + 2 => simp [show j + 2 ≠ 1 by omega]

private lemma sum_range_lin_rec {f : ℕ → R} {n : ℕ} (h0 : ∀ j, n < j → f j = 0) (b c : R) :
    ∑ j ∈ Finset.range (n + 1), (if j = 0 then b else if j = 1 then c else 0) * f j =
      b * f 0 + c * f 1 := by
  cases n with
  | zero => rw [Finset.sum_range_one, h0 1 (by omega)]; simp
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : ∑ k ∈ Finset.range m,
        (if k + 1 + 1 = 0 then b else if k + 1 + 1 = 1 then c else 0) * f (k + 1 + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [hz]; simp [add_comm]

private lemma sum_range_quad_rec {f : ℕ → R} {n k : ℕ} (h0 : ∀ j, n < j → f j = 0) (b c : R) :
    ∑ j ∈ Finset.range (n - k + 1),
        (if j = 0 then (1 : R) else if j = 1 then b else if j = 2 then c else 0) * f (k + j) =
      f k + b * f (k + 1) + c * f (k + 2) := by
  by_cases hkn : n < k
  · rw [Nat.sub_eq_zero_of_le (by omega), Finset.sum_range_one]
    simp [h0 k hkn, h0 (k + 1) (by omega), h0 (k + 2) (by omega)]
  · rcases eq_or_lt_of_le (show k ≤ n by omega) with rfl | h1
    · rw [Nat.sub_self, Finset.sum_range_one]
      simp [h0 (k + 1) (by omega), h0 (k + 2) (by omega)]
    · rcases eq_or_lt_of_le (show k + 1 ≤ n by omega) with rfl | h2
      · rw [show k + 1 - k = 1 by omega, Finset.sum_range_succ, Finset.sum_range_one]
        simp [h0 (k + 2) (by omega)]
      · obtain ⟨m, hm⟩ : ∃ m, n - k = m + 2 := ⟨n - k - 2, by omega⟩
        rw [hm, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        have hz : ∑ i ∈ Finset.range m,
            (if i + 1 + 1 + 1 = 0 then (1 : R) else if i + 1 + 1 + 1 = 1 then b
              else if i + 1 + 1 + 1 = 2 then c else 0) * f (k + (i + 1 + 1 + 1)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [show i + 1 + 1 + 1 ≠ 2 by omega]
        rw [hz]; simp; ring

/-- The entries of the generalized Motzkin Riordan array coincide with the constant-parameter
recursive matrix. -/
theorem genMotzkinRiordan_entry_eq_recursiveMatrix (b c : R) (n k : ℕ) :
    (genMotzkinRiordan b c).entry n k = recursiveMatrix (fun _ ↦ b) (fun _ ↦ c) n k := by
  induction n generalizing k with
  | zero =>
    rw [recursiveMatrix_zero]
    cases k with
    | zero => simp
    | succ k => rw [(genMotzkinRiordan b c).entry_eq_zero_of_lt (Nat.succ_pos k)]; simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [recursiveMatrix_succ_zero,
        (genMotzkinRiordan b c).entry_succ_zero_eq_sum_zSeq (isNormalized_genMotzkinRiordan b c)]
      have hz : ∀ j, (genMotzkinRiordan b c).zSeq (isNormalized_genMotzkinRiordan b c) j =
          if j = 0 then b else if j = 1 then c else 0 := fun j ↦ by
        rw [RiordanArray.zSeq_def, genMotzkinRiordan_zSeries, coeff_lin_series]
      simp_rw [hz, ih]
      exact sum_range_lin_rec (fun j hj ↦ recursiveMatrix_eq_zero_of_lt hj) b c
    | succ k =>
      rw [recursiveMatrix_succ_succ, (genMotzkinRiordan b c).entry_succ_succ_eq_sum_aSeq]
      have ha : ∀ j, (genMotzkinRiordan b c).aSeq j =
          if j = 0 then 1 else if j = 1 then b else if j = 2 then c else 0 := fun j ↦ by
        rw [RiordanArray.aSeq_def, genMotzkinRiordan_aSeries, coeff_quad_series]
      simp_rw [ha, ih]
      exact sum_range_quad_rec (fun j hj ↦ recursiveMatrix_eq_zero_of_lt hj) b c

/-- The Catalan-like numbers for constant parameters `(b, c)` are the generalized Motzkin numbers
`M_n(b, c)`. -/
theorem catalanLike_const_eq_genMotzkin (b c : R) (n : ℕ) :
    catalanLike (fun _ ↦ b) (fun _ ↦ c) n = genMotzkin b c n := by
  rw [catalanLike_def, ← genMotzkinRiordan_entry_eq_recursiveMatrix, RiordanArray.entry_def]
  simp

end MotzkinAndPascal

/-! ### 3. Recursive-Matrix and Riordan-Array Representations of `T^+(b, c)` (Theorem 3.5) -/

section TrinomialRiordan

variable {R : Type*} [CommRing R]

/-- The generalized trinomial triangle `T^+(b, c)` is the recursive matrix for parameters
`b_k = b` and `c_0 = 2c`, `c_k = c` (`k ≥ 1`). -/
theorem genTrinomialTriangle_eq_recursiveMatrix (b c : R) (n k : ℕ) :
    genTrinomialTriangle b c n k =
      recursiveMatrix (fun _ ↦ b) (fun j ↦ if j = 0 then 2 * c else c) n k := by
  induction n generalizing k with
  | zero => rw [genTrinomialTriangle_zero_left, recursiveMatrix_zero]
  | succ n ih =>
    cases k with
    | zero => rw [genTrinomialTriangle_succ_zero, recursiveMatrix_succ_zero, ih 0, ih 1]; simp
    | succ k =>
      rw [genTrinomialTriangle_succ_succ, recursiveMatrix_succ_succ, ih k, ih (k + 1), ih (k + 2)]
      simp

/-- The generalized central trinomial coefficients `T_n(b, c)` are the Catalan-like numbers for
parameters `b_k = b` and `c_0 = 2c`, `c_k = c` (`k ≥ 1`). -/
theorem genCentralTrinomial_eq_catalanLike (b c : R) (n : ℕ) :
    genCentralTrinomial b c n =
      catalanLike (fun _ ↦ b) (fun j ↦ if j = 0 then 2 * c else c) n := by
  rw [← genTrinomialTriangle_zero_right, catalanLike_def]
  exact genTrinomialTriangle_eq_recursiveMatrix b c n 0

/-- The generalized trinomial Riordan array `R(T(b, c; x), x M(b, c; x))`. -/
noncomputable def genTrinomialRiordan (b c : R) : RiordanArray R where
  g := genCentralTrinomialSeries b c
  f := PowerSeries.X * genMotzkinSeries b c
  isUnit_constantCoeff_g := by rw [constantCoeff_genCentralTrinomialSeries]; exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by simp [PowerSeries.coeff_succ_X_mul]

@[simp]
theorem genTrinomialRiordan_g (b c : R) :
    (genTrinomialRiordan b c).g = genCentralTrinomialSeries b c := by
  rw [genTrinomialRiordan]

@[simp]
theorem genTrinomialRiordan_f (b c : R) :
    (genTrinomialRiordan b c).f = PowerSeries.X * genMotzkinSeries b c := by
  rw [genTrinomialRiordan]

theorem isNormalized_genTrinomialRiordan (b c : R) :
    (genTrinomialRiordan b c).IsNormalized := by
  rw [RiordanArray.isNormalized_iff, genTrinomialRiordan_g,
    constantCoeff_genCentralTrinomialSeries]

/-- The entries of `genTrinomialRiordan b c` are precisely `T_{n, k}(b, c)`. -/
theorem genTrinomialRiordan_entry (b c : R) (n k : ℕ) :
    (genTrinomialRiordan b c).entry n k = genTrinomialTriangle b c n k := by
  let M : Matrix ℕ ℕ R := Matrix.of (genTrinomialTriangle b c)
  let a : ℕ → R := fun j ↦ if j = 0 then 1 else if j = 1 then b else if j = 2 then c else 0
  let z : ℕ → R := fun j ↦ if j = 0 then b else if j = 1 then 2 * c else 0
  have hM : M.IsLowerTriangular := fun n k hnk ↦ genTrinomialTriangle_eq_zero_of_lt b c hnk
  have hzrec : ∀ n : ℕ, M (n + 1) 0 = ∑ j ∈ Finset.range (n + 1), z j * M n j := fun n ↦ by
    change genTrinomialTriangle b c (n + 1) 0 = _
    rw [genTrinomialTriangle_succ_zero]
    exact (sum_range_lin_rec (fun j hj ↦ genTrinomialTriangle_eq_zero_of_lt b c hj) b (2 * c)).symm
  have harec : ∀ n k : ℕ,
      M (n + 1) (k + 1) = ∑ j ∈ Finset.range (n - k + 1), a j * M n (k + j) := fun n k ↦ by
    change genTrinomialTriangle b c (n + 1) (k + 1) = _
    rw [genTrinomialTriangle_succ_succ]
    exact (sum_range_quad_rec (fun j hj ↦ genTrinomialTriangle_eq_zero_of_lt b c hj) b c).symm
  obtain ⟨D, ⟨hDmat, _, hDa, _⟩, _⟩ :=
    RiordanArray.existsUnique_normalized_of_aSeq_zSeq_recurrence hM (by simp [M]) (by simp [a])
      hzrec harec
  have hDg : D.g = genCentralTrinomialSeries b c := by
    ext m
    have hm := congrFun (congrFun hDmat m) 0
    simp only [RiordanArray.toMatrix_apply, RiordanArray.entry_def, pow_zero, mul_one, M,
      Matrix.of_apply, genTrinomialTriangle_zero_right] at hm
    rw [hm, coeff_genCentralTrinomialSeries]
  have hDf : D.f = PowerSeries.X * genMotzkinSeries b c := by
    have haSeries : D.aSeries = (genMotzkinRiordan b c).aSeries := by
      rw [← D.mk_aSeq, hDa, genMotzkinRiordan_aSeries]
      ext j; rw [PowerSeries.coeff_mk, coeff_quad_series]
    have hMf := (genMotzkinRiordan b c).f_eq_lagrangeSeries_aSeries
    rw [genMotzkinRiordan_f] at hMf
    rw [D.f_eq_lagrangeSeries_aSeries, hMf]
    congr 1
  have hD_eq : D = genTrinomialRiordan b c := by
    cases D; simp only [genTrinomialRiordan] at hDg hDf ⊢; congr
  have hmn := congrFun (congrFun hDmat n) k
  simp only [hD_eq, RiordanArray.toMatrix_apply, M, Matrix.of_apply] at hmn
  exact hmn

/-- Generating-series relation linking `T(b, c; x)` and `M(b, c; x)`:
`T(b, c; x) * (1 - b x - 2 c x^2 M(b, c; x)) = 1`. -/
theorem genCentralTrinomialSeries_mul_one_sub (b c : R) :
    genCentralTrinomialSeries b c *
      (1 - PowerSeries.C b * PowerSeries.X -
        PowerSeries.C (2 * c) * PowerSeries.X ^ 2 * genMotzkinSeries b c) = 1 := by
  have hz : (genTrinomialRiordan b c).zSeq (isNormalized_genTrinomialRiordan b c) =
      fun j ↦ if j = 0 then b else if j = 1 then 2 * c else 0 := by
    apply RiordanArray.zSeq_eq_of_entry_recurrence
    intro n
    simp_rw [genTrinomialRiordan_entry]
    rw [genTrinomialTriangle_succ_zero]
    exact (sum_range_lin_rec (fun j hj ↦ genTrinomialTriangle_eq_zero_of_lt b c hj) b (2 * c)).symm
  have hzSeries : (genTrinomialRiordan b c).zSeries (isNormalized_genTrinomialRiordan b c) =
      PowerSeries.C b + PowerSeries.C (2 * c) * PowerSeries.X := by
    rw [← (genTrinomialRiordan b c).mk_zSeq (isNormalized_genTrinomialRiordan b c), hz]
    ext j; rw [PowerSeries.coeff_mk, coeff_lin_series]
  have hrel := (genTrinomialRiordan b c).g_mul_one_sub_X_mul_subst_zSeries
    (isNormalized_genTrinomialRiordan b c)
  have hf : PowerSeries.HasSubst (genTrinomialRiordan b c).f := (genTrinomialRiordan b c).hasSubst_f
  rw [hzSeries, PowerSeries.subst_add hf, PowerSeries.subst_mul hf, subst_C_eq, subst_C_eq,
    PowerSeries.subst_X hf, genTrinomialRiordan_g, genTrinomialRiordan_f] at hrel
  convert hrel using 2; ring

/-- Algebraic generating-series equation for generalized central trinomial coefficients:
`(1 - 2 b x + (b^2 - 4 c) x^2) * T(b, c; x)^2 = 1`. -/
theorem genCentralTrinomialSeries_sq_mul (b c : R) :
    (1 - PowerSeries.C (2 * b) * PowerSeries.X +
        PowerSeries.C (b ^ 2 - 4 * c) * PowerSeries.X ^ 2) *
      (genCentralTrinomialSeries b c) ^ 2 = 1 := by
  have h1 := genCentralTrinomialSeries_mul_one_sub b c
  have h2 := genMotzkinSeries_quad b c
  have hsq :
      (1 - PowerSeries.C b * PowerSeries.X -
          PowerSeries.C (2 * c) * PowerSeries.X ^ 2 * genMotzkinSeries b c) ^ 2 =
        1 - PowerSeries.C (2 * b) * PowerSeries.X +
          PowerSeries.C (b ^ 2 - 4 * c) * PowerSeries.X ^ 2 := by
    simp only [map_mul, map_sub, map_pow, map_ofNat]
    linear_combination 4 * PowerSeries.C c * PowerSeries.X ^ 2 * h2
  calc (1 - PowerSeries.C (2 * b) * PowerSeries.X +
          PowerSeries.C (b ^ 2 - 4 * c) * PowerSeries.X ^ 2) *
        (genCentralTrinomialSeries b c) ^ 2
      = (genCentralTrinomialSeries b c *
          (1 - PowerSeries.C b * PowerSeries.X -
            PowerSeries.C (2 * c) * PowerSeries.X ^ 2 * genMotzkinSeries b c)) ^ 2 := by
        rw [← hsq]; ring
    _ = 1 ^ 2 := by rw [h1]
    _ = 1 := one_pow 2

end TrinomialRiordan

/-! ### 4. Hankel Determinant of Generalized Central Trinomial Coefficients (Corollary 3.6) -/

section HankelDeterminant

variable {R : Type*} [CommRing R]

private lemma catalanLikeProd_trinomial (c : R) (k : ℕ) :
    catalanLikeProd (fun j ↦ if j = 0 then 2 * c else c) k =
      if k = 0 then 1 else 2 * c ^ k := by
  induction k with
  | zero => simp [catalanLikeProd_zero]
  | succ k ih =>
    rw [catalanLikeProd_succ, ih]
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_ne_zero, ite_false]; rw [pow_succ]; ring

/-- Hankel determinant formula for generalized central trinomial coefficients:
`det [T_{i+j}(b, c)]_{0 ≤ i, j ≤ n} = 2^n * c^{C(n + 1, 2)}`. -/
theorem det_hankelBlock_genCentralTrinomial (b c : R) (n : ℕ) :
    (Matrix.hankelBlock (genCentralTrinomial b c) (n + 1)).det =
      2 ^ n * c ^ ((n + 1).choose 2) := by
  have hfun : genCentralTrinomial b c =
      catalanLike (fun _ ↦ b) (fun j ↦ if j = 0 then 2 * c else c) :=
    funext (genCentralTrinomial_eq_catalanLike b c)
  rw [hfun, Matrix.det_hankelBlock_catalanLike_succ]
  simp_rw [catalanLikeProd_trinomial]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    simp only [Nat.succ_ne_zero, ite_false]
    have hch : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch, pow_add, pow_succ]; ring

end HankelDeterminant

/-! ### 5. Binomial Convolution and Binomial Transform (Theorem 3.7) -/

section BinomialTransform

private lemma sum_choose_genCentralTrinomial_domain
    {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) (a b c : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * genCentralTrinomial b c k * a ^ (n - k) =
      genCentralTrinomial (a + b) c n := by
  set u : R⟦X⟧ := invOneSubC a
  set psi : R⟦X⟧ := PowerSeries.X * u
  have hpsi : PowerSeries.HasSubst psi := hasSubst_X_mul u
  set L : R⟦X⟧ := u * (genCentralTrinomialSeries b c).subst psi
  set T : R⟦X⟧ := genCentralTrinomialSeries (a + b) c
  set Q : R⟦X⟧ := 1 - PowerSeries.C (2 * (a + b)) * PowerSeries.X +
    PowerSeries.C ((a + b) ^ 2 - 4 * c) * PowerSeries.X ^ 2
  have hT : Q * T ^ 2 = 1 := genCentralTrinomialSeries_sq_mul (a + b) c
  have hsub := congrArg (PowerSeries.subst psi) (genCentralTrinomialSeries_sq_mul b c)
  rw [PowerSeries.subst_mul hpsi, PowerSeries.subst_add hpsi, PowerSeries.subst_sub hpsi,
    subst_one_eq, PowerSeries.subst_mul hpsi, PowerSeries.subst_mul hpsi, subst_C_eq, subst_C_eq,
    PowerSeries.subst_pow hpsi, PowerSeries.subst_X hpsi, PowerSeries.subst_pow hpsi] at hsub
  have hu : (1 - PowerSeries.C a * PowerSeries.X) * u = 1 := one_sub_C_X_mul_invOneSubC a
  have hQ_eq : (1 - PowerSeries.C a * PowerSeries.X) ^ 2 *
      (1 - PowerSeries.C (2 * b) * psi + PowerSeries.C (b ^ 2 - 4 * c) * psi ^ 2) = Q := by
    simp only [Q, psi, map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination
      -(2 * PowerSeries.C b * PowerSeries.X * (1 - PowerSeries.C a * PowerSeries.X)) * hu +
      (PowerSeries.C b ^ 2 - 4 * PowerSeries.C c) * PowerSeries.X ^ 2 *
        ((1 - PowerSeries.C a * PowerSeries.X) * u + 1) * hu
  have hL : Q * L ^ 2 = 1 := by
    calc Q * L ^ 2
        = ((1 - PowerSeries.C a * PowerSeries.X) * u) ^ 2 *
            ((1 - PowerSeries.C (2 * b) * psi + PowerSeries.C (b ^ 2 - 4 * c) * psi ^ 2) *
              ((genCentralTrinomialSeries b c).subst psi) ^ 2) := by rw [← hQ_eq]; ring
      _ = 1 ^ 2 * 1 := by rw [hu, hsub]
      _ = 1 := by ring
  have hQne : Q ≠ 0 := by
    intro h0; have := congrArg PowerSeries.constantCoeff h0; simp [Q] at this
  have hprod : (L - T) * (L + T) = 0 :=
    (mul_eq_zero.mp (show Q * ((L - T) * (L + T)) = 0 by linear_combination hL - hT)).resolve_left
      hQne
  have hsum_ne : L + T ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    have hcL : PowerSeries.constantCoeff L = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      have h0r := (genPascalRiordan a).ltMulVec_toMatrix_apply (genCentralTrinomialSeries b c) 0
      change ∑ k ∈ Finset.range 1,
        (genPascalRiordan a).entry 0 k * PowerSeries.coeff k (genCentralTrinomialSeries b c) =
        PowerSeries.coeff 0 L at h0r
      rw [← h0r, Finset.sum_range_one, genPascalRiordan_entry]
      simp
    simp only [map_add, hcL, constantCoeff_genCentralTrinomialSeries, map_zero, T] at hc
    exact h2 (by linear_combination hc)
  have hLT : L = T := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum_ne)
  have hriord := (genPascalRiordan a).ltMulVec_toMatrix_apply (genCentralTrinomialSeries b c) n
  change ∑ k ∈ Finset.range (n + 1),
      (genPascalRiordan a).entry n k * PowerSeries.coeff k (genCentralTrinomialSeries b c) =
      PowerSeries.coeff n L at hriord
  rw [hLT, coeff_genCentralTrinomialSeries] at hriord
  rw [← hriord]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [genPascalRiordan_entry, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h),
    coeff_genCentralTrinomialSeries]
  ring

/-- Binomial convolution identity for generalized central trinomial coefficients:
`∑_{k=0}^n C(n, k) T_k(b, c) a^{n - k} = T_n(a + b, c)`. -/
theorem sum_choose_genCentralTrinomial {R : Type*} [CommRing R] (a b c : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * genCentralTrinomial b c k * a ^ (n - k) =
      genCentralTrinomial (a + b) c n := by
  have huniv := sum_choose_genCentralTrinomial_domain
    (R := MvPolynomial (Fin 3) ℤ) (by norm_num)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) n
  let ev : MvPolynomial (Fin 3) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, c]
  have hev := congrArg ev huniv
  simp only [map_sum, map_mul, map_natCast, map_pow, map_add, map_genCentralTrinomial] at hev
  simpa [ev] using hev

/-- Binomial transform specialization (`a = 1`):
`∑_{k=0}^n C(n, k) T_k(b, c) = T_n(b + 1, c)`. -/
theorem binomialTransform_genCentralTrinomial {R : Type*} [CommRing R] (b c : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * genCentralTrinomial b c k =
      genCentralTrinomial (b + 1) c n := by
  simpa [add_comm] using sum_choose_genCentralTrinomial (1 : R) b c n

end BinomialTransform

/-! ### 6. Log-Convexity and Stieltjes Moment Characterizations (Theorem 3.8 & Remark) -/

section LogConvexityAndStieltjes

/-- The `N × N` tridiagonal matrix `J(b, c)` associated with the generalized trinomial recursive
matrix (`b` on the diagonal, `1` on the superdiagonal, `2c` at `(1, 0)`, and `c` on the remaining
subdiagonal). -/
def tridiagJ {R : Type*} [CommRing R] (b c : R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  recTridiagMatrix (fun _ ↦ b) (fun k ↦ if k = 0 then 2 * c else c) N

/-- Definitional unfolding of `tridiagJ`. -/
theorem tridiagJ_def {R : Type*} [CommRing R] (b c : R) (N : ℕ) :
    tridiagJ b c N = recTridiagMatrix (fun _ ↦ b) (fun k ↦ if k = 0 then 2 * c else c) N := by
  rw [tridiagJ]

@[simp]
theorem tridiagJ_apply {R : Type*} [CommRing R] (b c : R) (N : ℕ) (i j : Fin N) :
    tridiagJ b c N i j =
      if i.1 + 1 = j.1 then 1
      else if i.1 = j.1 then b
      else if i.1 = j.1 + 1 then (if j.1 = 0 then 2 * c else c)
      else 0 := by
  rw [tridiagJ, recTridiagMatrix_apply]

private lemma tridiagJ_nonneg {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (N : ℕ) (i j : Fin N) :
    0 ≤ tridiagJ b c N i j := by
  rw [tridiagJ_apply]; split_ifs <;> linarith

private lemma tridiagJ_eq_zero_of_gt {b c : ℝ} {N : ℕ} {i j : Fin N}
    (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) : tridiagJ b c N i j = 0 := by
  rw [tridiagJ_apply]; split_ifs <;> first | omega | rfl

private lemma tridiagJ_isTotallyNonnegOfOrder_two {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbc : 2 * c ≤ b ^ 2) (N : ℕ) :
    (tridiagJ b c N).IsTotallyNonnegOfOrder 2 := by
  rw [Matrix.isTotallyNonnegOfOrder_def]
  intro k hk rows cols hrows hcols
  match k with
  | 0 => simp
  | 1 => rw [Matrix.det_fin_one]; exact tridiagJ_nonneg hb hc N (rows 0) (cols 0)
  | 2 =>
    rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply]
    have hi : (rows 0).1 < (rows 1).1 := hrows (show (0 : Fin 2) < 1 by decide)
    have hj : (cols 0).1 < (cols 1).1 := hcols (show (0 : Fin 2) < 1 by decide)
    by_cases hcond : (cols 0).1 = (rows 0).1 ∧ (rows 1).1 = (rows 0).1 + 1 ∧
        (cols 1).1 = (rows 0).1 + 1
    · rcases hcond with ⟨h1, h2, h3⟩
      simp only [tridiagJ_apply, h1, h2, h3]
      split_ifs <;> first | omega | nlinarith
    · have hzero : tridiagJ b c N (rows 0) (cols 1) * tridiagJ b c N (rows 1) (cols 0) = 0 := by
        by_cases h1 : (rows 0).1 + 1 < (cols 1).1
        · rw [tridiagJ_eq_zero_of_gt (i := rows 0) (j := cols 1) (Or.inl h1), zero_mul]
        · rw [tridiagJ_eq_zero_of_gt (i := rows 1) (j := cols 0) (Or.inr (by omega)), mul_zero]
      rw [hzero, sub_zero]
      exact mul_nonneg (tridiagJ_nonneg hb hc N (rows 0) (cols 0))
        (tridiagJ_nonneg hb hc N (rows 1) (cols 1))
  | k + 3 => omega

private def padOneBlock {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i

private lemma padOneBlock_isTotallyNonnegOfOrder_two {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsTotallyNonnegOfOrder 2) :
    (padOneBlock A).IsTotallyNonnegOfOrder 2 := by
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ hA.entry_nonneg (by omega) i j
  rw [Matrix.isTotallyNonnegOfOrder_def]
  intro k hk rows cols hrows hcols
  match k with
  | 0 => simp
  | 1 =>
    rw [Matrix.det_fin_one, Matrix.submatrix_apply]
    simp only [padOneBlock, Matrix.of_apply]
    refine Fin.cases ?_ (fun i' ↦ Fin.cases (by simp) (fun j' ↦ hnn i' j') (cols 0)) (rows 0)
    exact Fin.cases (by simp) (fun _ ↦ by simp) (cols 0)
  | 2 =>
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, padOneBlock, Matrix.of_apply]
    have hi : rows 0 < rows 1 := hrows (show (0 : Fin 2) < 1 by decide)
    have hj : cols 0 < cols 1 := hcols (show (0 : Fin 2) < 1 by decide)
    obtain ⟨r₂, hr₂⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hi)
    obtain ⟨c₂, hc₂⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hj)
    rcases Fin.eq_zero_or_eq_succ (rows 0) with hr₁ | ⟨r₁, hr₁⟩ <;>
      rcases Fin.eq_zero_or_eq_succ (cols 0) with hc₁ | ⟨c₁, hc₁⟩
    · simp [hr₁, hr₂, hc₁, hc₂, hnn r₂ c₂]
    · simp [hr₁, hr₂, hc₁, hc₂]
    · simp [hr₁, hr₂, hc₁, hc₂]
    · simp only [hr₁, hr₂, hc₁, hc₂, Fin.cases_succ]
      rw [hr₁, hr₂] at hi; rw [hc₁, hc₂] at hj
      linarith [hA.pairMinor_nonneg (by omega) (Fin.succ_lt_succ_iff.mp hi)
        (Fin.succ_lt_succ_iff.mp hj)]
  | k + 3 => omega

private def shiftTridiagBlock (b c : ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (if j = 0 then 1 else 0) (fun i' ↦ tridiagJ b c (N + 1) i'.castSucc j) i

private lemma shiftTridiagBlock_isTotallyNonnegOfOrder_two {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbc : 2 * c ≤ b ^ 2) (N : ℕ) :
    (shiftTridiagBlock b c N).IsTotallyNonnegOfOrder 2 := by
  have hJ := tridiagJ_isTotallyNonnegOfOrder_two hb hc hbc (N + 1)
  rw [Matrix.isTotallyNonnegOfOrder_def]
  intro k hk rows cols hrows hcols
  match k with
  | 0 => simp
  | 1 =>
    rw [Matrix.det_fin_one, Matrix.submatrix_apply]
    simp only [shiftTridiagBlock, Matrix.of_apply]
    refine Fin.cases ?_ (fun i' ↦ tridiagJ_nonneg hb hc (N + 1) i'.castSucc (cols 0)) (rows 0)
    split_ifs <;> norm_num
  | 2 =>
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, shiftTridiagBlock, Matrix.of_apply]
    have hi : rows 0 < rows 1 := hrows (show (0 : Fin 2) < 1 by decide)
    have hj : cols 0 < cols 1 := hcols (show (0 : Fin 2) < 1 by decide)
    obtain ⟨r₂, hr₂⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hi)
    rcases Fin.eq_zero_or_eq_succ (rows 0) with hr₁ | ⟨r₁, hr₁⟩
    · simp only [hr₁, hr₂, Fin.cases_zero, Fin.cases_succ, Fin.ne_zero_of_lt hj, ite_false,
        zero_mul, sub_zero]
      split_ifs
      · simpa using tridiagJ_nonneg hb hc (N + 1) r₂.castSucc (cols 1)
      · simp
    · simp only [hr₁, hr₂, Fin.cases_succ]
      rw [hr₁, hr₂] at hi
      linarith [hJ.pairMinor_nonneg (by omega)
        (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp hi)) hj]
  | k + 3 => omega

private lemma recursiveMatrixBlock_trinomial_succ_eq (b c : ℝ) (N : ℕ) :
    Matrix.recursiveMatrixBlock (fun _ ↦ b) (fun j ↦ if j = 0 then 2 * c else c) (N + 1) =
      padOneBlock (Matrix.recursiveMatrixBlock (fun _ ↦ b)
        (fun j ↦ if j = 0 then 2 * c else c) N) * shiftTridiagBlock b c N := by
  ext i j
  rw [Matrix.mul_apply, Matrix.recursiveMatrixBlock_apply]
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · rw [Fin.sum_univ_succ]
    simp only [padOneBlock, shiftTridiagBlock, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      one_mul, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, recursiveMatrix_zero]
    split_ifs <;> simp_all [Fin.val_eq_zero_iff]
  · rw [Fin.sum_univ_succ]
    simp only [padOneBlock, shiftTridiagBlock, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
      zero_mul, zero_add]
    have hmul := recursiveMatrixBlock_mul_recTridiagMatrix_apply
      (fun _ ↦ b) (fun j ↦ if j = 0 then 2 * c else c) (N := N + 1) i'.castSucc j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hmul
    have hlast : Matrix.recursiveMatrixBlock (fun _ ↦ b)
        (fun j ↦ if j = 0 then 2 * c else c) (N + 1) i'.castSucc (Fin.last N) = 0 := by
      rw [Matrix.recursiveMatrixBlock_apply]; exact recursiveMatrix_eq_zero_of_lt i'.isLt
    rw [hlast, zero_mul, add_zero] at hmul
    simpa [tridiagJ, Matrix.recursiveMatrixBlock_apply] using hmul.symm

private lemma recursiveMatrixBlock_trinomial_isTotallyNonnegOfOrder_two {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : 2 * c ≤ b ^ 2) (N : ℕ) :
    (Matrix.recursiveMatrixBlock (fun _ ↦ b)
      (fun j ↦ if j = 0 then 2 * c else c) N).IsTotallyNonnegOfOrder 2 := by
  induction N with
  | zero =>
    rw [Matrix.isTotallyNonnegOfOrder_def]
    intro k _ rows _ _ _
    cases k with
    | zero => simp
    | succ k => exact Fin.elim0 (rows 0)
  | succ N ih =>
    rw [recursiveMatrixBlock_trinomial_succ_eq]
    exact (padOneBlock_isTotallyNonnegOfOrder_two ih).mul
      (shiftTridiagBlock_isTotallyNonnegOfOrder_two hb hc hbc N)

/-- Exact characterization of log-convexity for generalized central trinomial coefficients:
for `b, c > 0`, `(T_n(b, c))_{n ≥ 0}` is log-convex if and only if `2 c ≤ b^2`. -/
theorem genCentralTrinomial_isLogConvex_iff {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsLogConvex (genCentralTrinomial b c) ↔ 2 * c ≤ b ^ 2 := by
  constructor
  · intro h
    have h12 := ((isLogConvex_iff _).mp h).2 1 2 (by omega)
    rw [genCentralTrinomial_one, genCentralTrinomial_two, genCentralTrinomial_three] at h12
    nlinarith
  · intro hbc
    have hH : ∀ N : ℕ,
        (Matrix.hankelBlock (genCentralTrinomial b c) N).IsTotallyNonnegOfOrder 2 := by
      intro N
      have hfun : genCentralTrinomial b c =
          catalanLike (fun _ ↦ b) (fun j ↦ if j = 0 then 2 * c else c) :=
        funext (genCentralTrinomial_eq_catalanLike b c)
      rw [hfun, Matrix.hankelBlock_catalanLike_eq_mul_diagonal_mul_transpose, mul_assoc]
      have hR := recursiveMatrixBlock_trinomial_isTotallyNonnegOfOrder_two hb.le hc.le hbc N
      have hd : ∀ k : Fin N,
          0 < catalanLikeProd (fun j ↦ if j = 0 then 2 * c else c) k.1 := fun k ↦ by
        rw [catalanLikeProd_trinomial]; split_ifs <;> positivity
      have hDR : (Matrix.diagonal (fun k : Fin N ↦
          catalanLikeProd (fun j ↦ if j = 0 then 2 * c else c) k.1) *
          (Matrix.recursiveMatrixBlock (fun _ ↦ b)
            (fun j ↦ if j = 0 then 2 * c else c) N)ᵀ).IsTotallyNonnegOfOrder 2 := by
        have h1 := (Matrix.isTotallyNonnegOfOrder_diagonal_mul_mul_diagonal_iff 2
          (Matrix.recursiveMatrixBlock (fun _ ↦ b)
            (fun j ↦ if j = 0 then 2 * c else c) N)ᵀ hd (fun _ ↦ one_pos)).mpr hR.transpose
        simpa [Matrix.diagonal_one, Matrix.mul_one] using h1
      exact hR.mul hDR
    rw [isLogConvex_iff]
    refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa [Matrix.hankelBlock_apply] using
        (hH (k + 1)).entry_nonneg (by omega) ⟨0, by omega⟩ ⟨k, by omega⟩
    · have h2 := (hH (j + 2)).pairMinor_nonneg (by omega)
        (show (⟨0, by omega⟩ : Fin (j + 2)) < ⟨1, by omega⟩ by simp)
        (show (⟨i, by omega⟩ : Fin (j + 2)) < ⟨j, by omega⟩ from Fin.mk_lt_mk.mpr hij)
      simp only [Matrix.hankelBlock_apply, zero_add] at h2
      simpa [add_comm, mul_comm] using h2

private lemma det_tridiagJ_zero (b c : ℝ) : (tridiagJ b c 0).det = 1 :=
  Matrix.det_isEmpty

private lemma det_tridiagJ_one (b c : ℝ) : (tridiagJ b c 1).det = b := by
  rw [Matrix.det_fin_one, tridiagJ_apply]; simp

private lemma det_tridiagJ_two (b c : ℝ) : (tridiagJ b c 2).det = b ^ 2 - 2 * c := by
  rw [Matrix.det_fin_two]; simp only [tridiagJ_apply, Fin.val_zero, Fin.val_one]; norm_num; ring

private lemma det_tridiagJ_add_three (b c : ℝ) (n : ℕ) :
    (tridiagJ b c (n + 3)).det =
      b * (tridiagJ b c (n + 2)).det - c * (tridiagJ b c (n + 1)).det := by
  rw [Matrix.det_succ_row (tridiagJ b c (n + 3)) (Fin.last (n + 2))]
  let j₁ : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let j₂ : Fin (n + 3) := Fin.last (n + 2)
  have hj₁ : j₁.1 = n + 1 := rfl
  have hj₂ : j₂.1 = n + 2 := rfl
  have hne : j₂ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; omega
  have hsum :
      ∑ j : Fin (n + 3),
          (-1 : ℝ) ^ ((Fin.last (n + 2) : ℕ) + (j : ℕ)) * tridiagJ b c (n + 3) j₂ j *
            ((tridiagJ b c (n + 3)).submatrix j₂.succAbove j.succAbove).det =
        (-1 : ℝ) ^ ((n + 2) + (n + 2)) * tridiagJ b c (n + 3) j₂ j₂ *
          ((tridiagJ b c (n + 3)).submatrix j₂.succAbove j₂.succAbove).det +
        (-1 : ℝ) ^ ((n + 2) + (n + 1)) * tridiagJ b c (n + 3) j₂ j₁ *
          ((tridiagJ b c (n + 3)).submatrix j₂.succAbove j₁.succAbove).det := by
    rw [← Finset.sum_subset (s₁ := {j₂, j₁}) (Finset.subset_univ _), Finset.sum_pair hne]
    · simp [hj₁, hj₂]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hv1 : j.1 ≠ n + 2 := fun h ↦ hj.1 (Fin.ext (h.trans hj₂.symm))
      have hv2 : j.1 ≠ n + 1 := fun h ↦ hj.2 (Fin.ext (h.trans hj₁.symm))
      have hzero : tridiagJ b c (n + 3) j₂ j = 0 :=
        tridiagJ_eq_zero_of_gt (Or.inr (by omega))
      rw [hzero, mul_zero, zero_mul]
  rw [hsum]
  have hent2 : tridiagJ b c (n + 3) j₂ j₂ = b := by
    simp only [tridiagJ_apply, j₂, Fin.val_last]; split_ifs <;> first | rfl | omega
  have hent1 : tridiagJ b c (n + 3) j₂ j₁ = c := by
    simp only [tridiagJ_apply, j₁, j₂, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> first | rfl | contradiction | omega
  have hsub2 :
      (tridiagJ b c (n + 3)).submatrix j₂.succAbove j₂.succAbove = tridiagJ b c (n + 2) := by
    ext p q; simp [j₂, Matrix.submatrix_apply, Fin.succAbove_last, tridiagJ_apply]
  have hjs : j₁.succAbove (Fin.last (n + 1)) = j₂ := by
    rw [Fin.succAbove_of_le_castSucc j₁ (Fin.last (n + 1)) (by simp [Fin.le_def, hj₁])]
    rfl
  have hsub1 :
      ((tridiagJ b c (n + 3)).submatrix j₂.succAbove j₁.succAbove).det =
        (tridiagJ b c (n + 1)).det := by
    set B := (tridiagJ b c (n + 3)).submatrix j₂.succAbove j₁.succAbove
    rw [Matrix.det_succ_column B (Fin.last (n + 1)), Finset.sum_eq_single (Fin.last (n + 1))]
    · have hBval : B (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
        simp only [B, Matrix.submatrix_apply, j₂, Fin.succAbove_last, hjs, tridiagJ_apply,
          Fin.val_castSucc, Fin.val_last]
        split_ifs <;> rfl
      have hBsub :
          B.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove =
            tridiagJ b c (n + 1) := by
        ext p q
        have hjsq : j₁.succAbove q.castSucc = q.castSucc.castSucc :=
          Fin.succAbove_of_castSucc_lt j₁ q.castSucc
            (by simp only [Fin.lt_def, Fin.val_castSucc, hj₁]; omega)
        simp [B, j₂, Matrix.submatrix_apply, Fin.succAbove_last, hjsq, tridiagJ_apply]
      have hsgn : (-1 : ℝ) ^ ((Fin.last (n + 1) : ℕ) + (Fin.last (n + 1) : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsgn, hBval, hBsub, one_mul, one_mul]
    · intro i _ hi
      have hiv : i.1 ≠ n + 1 := fun h ↦ hi (Fin.ext h)
      have hB0 : B i (Fin.last (n + 1)) = 0 := by
        simp only [B, j₂, Matrix.submatrix_apply, Fin.succAbove_last, hjs]
        exact tridiagJ_eq_zero_of_gt (Or.inl (by simp; omega))
      rw [hB0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsgn2 : (-1 : ℝ) ^ ((n + 2) + (n + 2)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  have hsgn1 : (-1 : ℝ) ^ ((n + 2) + (n + 1)) = -1 := by
    rw [show n + 2 + (n + 1) = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  rw [hent2, hent1, hsub2, hsub1, hsgn2, hsgn1]; ring

private lemma det_tridiagJ_pos_of_four_mul_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hbc : 4 * c ≤ b ^ 2) (N : ℕ) : 0 < (tridiagJ b c N).det := by
  cases N with
  | zero => rw [det_tridiagJ_zero]; exact one_pos
  | succ m =>
    set d : ℝ := Real.sqrt (b ^ 2 - 4 * c)
    set r : ℝ := (b + d) / 2
    set s : ℝ := (b - d) / 2
    have hd_sq : d ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (by linarith)
    have hrs_add : r + s = b := by simp only [r, s]; ring
    have hrs_mul : r * s = c := by
      have : r * s = (b ^ 2 - d ^ 2) / 4 := by simp only [r, s]; ring
      rw [this, hd_sq]; ring
    have hr_pos : 0 < r := by have := Real.sqrt_nonneg (b ^ 2 - 4 * c); simp only [r]; linarith
    have hs_pos : 0 < s := by nlinarith
    have hform : ∀ k : ℕ,
        (tridiagJ b c (k + 1)).det = r ^ (k + 1) + s ^ (k + 1) ∧
        (tridiagJ b c (k + 2)).det = r ^ (k + 2) + s ^ (k + 2) := fun k ↦ by
      induction k with
      | zero =>
        refine ⟨by rw [det_tridiagJ_one, pow_one, pow_one, hrs_add], ?_⟩
        rw [det_tridiagJ_two, ← hrs_add, ← hrs_mul]; ring
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [det_tridiagJ_add_three, ih.2, ih.1, ← hrs_add, ← hrs_mul]; ring
    rw [(hform m).1]; positivity

private lemma exists_det_tridiagJ_neg_of_lt {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hbc : b ^ 2 < 4 * c) : ∃ N : ℕ, (tridiagJ b c N).det < 0 := by
  set ρ : ℝ := Real.sqrt c
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hc
  have hρ_sq : ρ ^ 2 = c := Real.sq_sqrt hc.le
  set x : ℝ := b / (2 * ρ)
  have hx_pos : 0 < x := div_pos hb (by positivity)
  have hx_lt_one : x < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [hρ_sq])
  set θ : ℝ := Real.arccos x
  have hcosθ : Real.cos θ = x := Real.cos_arccos (by linarith) hx_lt_one.le
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hx_lt_one
  have hθ_lt : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hx_pos
  have hb_eq : b = 2 * ρ * Real.cos θ := by rw [hcosθ]; simp only [x]; field_simp
  have hform : ∀ k : ℕ,
      (tridiagJ b c (k + 1)).det = 2 * ρ ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) ∧
      (tridiagJ b c (k + 2)).det = 2 * ρ ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨by rw [det_tridiagJ_one, hb_eq]; simp, ?_⟩
      rw [det_tridiagJ_two, hb_eq, ← hρ_sq, show (((2 : ℕ) : ℝ) * θ) = 2 * θ by norm_num,
        Real.cos_two_mul]
      ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [det_tridiagJ_add_three, ih.2, ih.1, hb_eq, ← hρ_sq]
      have hadd := Real.cos_add (((k + 2 : ℕ) : ℝ) * θ) θ
      have hsub := Real.cos_sub (((k + 2 : ℕ) : ℝ) * θ) θ
      rw [show (((k + 2 : ℕ) : ℝ) * θ + θ) = ((k + 3 : ℕ) : ℝ) * θ by push_cast; ring] at hadd
      rw [show (((k + 2 : ℕ) : ℝ) * θ - θ) = ((k + 1 : ℕ) : ℝ) * θ by push_cast; ring] at hsub
      linear_combination (2 * ρ ^ (k + 3)) * (-hadd - hsub)
  let m : ℕ := Nat.floor (Real.pi / (2 * θ))
  refine ⟨m + 1, ?_⟩
  rw [(hform m).1]
  have hcancel : Real.pi / (2 * θ) * θ = Real.pi / 2 := by field_simp
  have h1 : Real.pi / (2 * θ) < ((m + 1 : ℕ) : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one (Real.pi / (2 * θ))
  have h2 : (m : ℝ) ≤ Real.pi / (2 * θ) :=
    Nat.floor_le (div_nonneg Real.pi_pos.le (by positivity))
  have hlo : Real.pi / 2 < ((m + 1 : ℕ) : ℝ) * θ := by
    linarith [mul_lt_mul_of_pos_right h1 hθ_pos]
  have hhi : ((m + 1 : ℕ) : ℝ) * θ < Real.pi + Real.pi / 2 := by
    have hmθ : (m : ℝ) * θ ≤ Real.pi / 2 := by linarith [mul_le_mul_of_nonneg_right h2 hθ_pos.le]
    have hcast : ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
    linarith [Real.pi_pos]
  exact mul_neg_of_pos_of_neg (by positivity) (Real.cos_neg_of_pi_div_two_lt_of_lt hlo hhi)

private lemma hankelBlock_leadingPrincipalMinor (a : ℕ → ℝ) {N p : ℕ} (hp : p ≤ N) :
    (Matrix.hankelBlock a N).leadingPrincipalMinor hp = (Matrix.hankelBlock a p).det := by
  rw [Matrix.leadingPrincipalMinor_def]
  congr 1

private lemma hankelBlock_isHermitian (a : ℕ → ℝ) (N : ℕ) :
    (Matrix.hankelBlock a N).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.hankelBlock_apply, add_comm]

private lemma quadForm_eq_dotProduct_mulVec (a : ℕ → ℝ) (N : ℕ) (v : Fin N → ℝ) :
    ∑ j : Fin N, ∑ k : Fin N, a (j.1 + k.1) * v j * v k =
      star v ⬝ᵥ (Matrix.hankelBlock a N *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.hankelBlock_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Exact characterization of the Stieltjes moment property for generalized central trinomial
coefficients: for `b, c > 0`, `(T_n(b, c))_{n ≥ 0}` is a Stieltjes moment sequence if and only
if `4 c ≤ b^2`. -/
theorem genCentralTrinomial_isStieltjesMoment_iff {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsStieltjesMoment (genCentralTrinomial b c) ↔ 4 * c ≤ b ^ 2 := by
  have hfun : genCentralTrinomial b c =
      catalanLike (fun _ ↦ b) (fun j ↦ if j = 0 then 2 * c else c) :=
    funext (genCentralTrinomial_eq_catalanLike b c)
  have hprod_pos : ∀ p : ℕ,
      0 < ∏ k : Fin p, catalanLikeProd (fun j ↦ if j = 0 then 2 * c else c) k.1 := fun p ↦
    Finset.prod_pos fun k _ ↦ by rw [catalanLikeProd_trinomial]; split_ifs <;> positivity
  rw [isStieltjesMoment_iff, exists_measure_Ici_stieltjes_moments_iff]
  constructor
  · rintro ⟨_, h1⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hNneg⟩ := exists_det_tridiagJ_neg_of_lt hb hc hlt
    have hH1_psd : (Matrix.hankelBlock (fun k ↦ genCentralTrinomial b c (k + 1)) N).PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hankelBlock_isHermitian _ N) fun v ↦ by
        rw [← quadForm_eq_dotProduct_mulVec (fun k ↦ genCentralTrinomial b c (k + 1))]; exact h1 N v
    have hdet_nn : 0 ≤ (Matrix.hankelBlock (fun k ↦ genCentralTrinomial b c (k + 1)) N).det := by
      have hpm := (hankelBlock_isHermitian _ N).posSemidef_iff_principalMinor_nonneg.mp hH1_psd
        (Finset.univ.map ⟨Fin.castLE le_rfl, Fin.castLE_injective le_rfl⟩)
      rwa [← Matrix.leadingPrincipalMinor_eq_principalMinor, Matrix.leadingPrincipalMinor_self]
        at hpm
    have hdet_neg : (Matrix.hankelBlock (fun k ↦ genCentralTrinomial b c (k + 1)) N).det < 0 := by
      rw [hfun, det_hankelBlock_catalanLike_succ_shift]
      exact mul_neg_of_neg_of_pos hNneg (hprod_pos N)
    linarith
  · intro hbc
    refine ⟨fun N v ↦ ?_, fun N v ↦ ?_⟩
    · have hH0_pd : (Matrix.hankelBlock (genCentralTrinomial b c) N).PosDef := by
        rw [(hankelBlock_isHermitian _ N).posDef_iff_leadingPrincipalMinor_pos]
        intro p hp
        rw [hankelBlock_leadingPrincipalMinor, hfun, Matrix.det_hankelBlock_catalanLike]
        exact hprod_pos p
      rw [quadForm_eq_dotProduct_mulVec]
      exact hH0_pd.posSemidef.dotProduct_mulVec_nonneg v
    · have hH1_pd : (Matrix.hankelBlock (fun k ↦ genCentralTrinomial b c (k + 1)) N).PosDef := by
        rw [(hankelBlock_isHermitian _ N).posDef_iff_leadingPrincipalMinor_pos]
        intro p hp
        rw [hankelBlock_leadingPrincipalMinor, hfun, det_hankelBlock_catalanLike_succ_shift]
        exact mul_pos (det_tridiagJ_pos_of_four_mul_le hb hc hbc p) (hprod_pos p)
      rw [quadForm_eq_dotProduct_mulVec (fun k ↦ genCentralTrinomial b c (k + 1))]
      exact hH1_pd.posSemidef.dotProduct_mulVec_nonneg v

/-- Central binomial coefficients as generalized central trinomial coefficients:
`T_n(2, 1) = C(2n, n)`. -/
theorem genCentralTrinomial_two_one (n : ℕ) :
    genCentralTrinomial (2 : ℝ) 1 n = ((2 * n).choose n : ℝ) := by
  rw [genCentralTrinomial_def]
  have hpoly : (Polynomial.X ^ 2 + Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C 1) =
      (Polynomial.X + 1) ^ 2 := by simp only [map_ofNat, map_one]; ring
  rw [hpoly, ← pow_mul, Polynomial.coeff_X_add_one_pow]

/-- The central binomial coefficients `(C(2n, n))_{n ≥ 0}` form a Stieltjes moment sequence. -/
theorem centralBinomial_isStieltjesMoment :
    IsStieltjesMoment (fun n ↦ ((2 * n).choose n : ℝ)) := by
  have h := (genCentralTrinomial_isStieltjesMoment_iff (b := 2) (c := 1)
    (by norm_num) (by norm_num)).mpr (by norm_num)
  simpa only [funext genCentralTrinomial_two_one] using h

/-- Central Delannoy numbers as generalized central trinomial coefficients:
`T_n(3, 2) = ∑_{k=0}^n C(n, k) C(n + k, k)`. -/
theorem genCentralTrinomial_three_two (n : ℕ) :
    genCentralTrinomial (3 : ℝ) 2 n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k * (n + k).choose k : ℕ) : ℝ) := by
  rw [genCentralTrinomial_def]
  have hpoly : (Polynomial.X ^ 2 + Polynomial.C (3 : ℝ) * Polynomial.X + Polynomial.C 2) =
      (Polynomial.X + 1) * ((Polynomial.X + 1) + 1) := by simp only [map_ofNat]; ring
  rw [hpoly, mul_pow, add_pow (Polynomial.X + 1) 1 n, Finset.mul_sum]
  change (Polynomial.lcoeff ℝ n) (∑ k ∈ Finset.range (n + 1),
    (Polynomial.X + 1 : Polynomial ℝ) ^ n *
      ((Polynomial.X + 1) ^ k * 1 ^ (n - k) * (n.choose k : Polynomial ℝ))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.lcoeff_apply, one_pow, mul_one, ← Polynomial.C_eq_natCast,
    show (Polynomial.X + 1 : Polynomial ℝ) ^ n * ((Polynomial.X + 1) ^ k *
      Polynomial.C (n.choose k : ℝ)) =
      Polynomial.C (n.choose k : ℝ) * (Polynomial.X + 1) ^ (n + k) by rw [pow_add]; ring,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow, Nat.choose_symm_add]
  push_cast; rfl

/-- The central Delannoy numbers `(∑_{k=0}^n C(n, k) C(n + k, k))_{n ≥ 0}` form a Stieltjes moment
sequence. -/
theorem centralDelannoy_isStieltjesMoment :
    IsStieltjesMoment (fun n ↦
      ∑ k ∈ Finset.range (n + 1), ((n.choose k * (n + k).choose k : ℕ) : ℝ)) := by
  have h := (genCentralTrinomial_isStieltjesMoment_iff (b := 3) (c := 2)
    (by norm_num) (by norm_num)).mpr (by norm_num)
  simpa only [funext genCentralTrinomial_three_two] using h

end LogConvexityAndStieltjes

end Papers.arxiv_2303_06922
