module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemant Masal, Hemant Bhate, Subhash Kendre,
   "Ramanujan Theta Function Identities and Quadratic Numbers", arXiv:2301.08879,
   https://arxiv.org/abs/2301.08879v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08879.DFT
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Ramanujan Theta Functions, Characteristics, and DFT Eigenvectors

This module formalizes Sections 2 and 3 of Masal, Bhate, and Kendre (`arXiv:2301.08879`),
developing the bivariate Ramanujan theta function `ramanujanTheta`, its symmetry and
quasi-periodicity identities, the Jacobi triple product representation in terms of
`TauCeti.qPochhammerInf` (together with a counterexample to the misprinted sign in the second
equality of Eq. `j1`), the three-parameter Ramanujan theta function with characteristics
`ramanujanThetaChar`, and the eigenvector family `ramanujanThetaVec` of the unitary discrete Fourier
transform `dftMatrix`.

## Main declarations

* `Papers.arxiv_2301_08879.ramanujanTheta`: bivariate Ramanujan theta series
  `∑' m : ℤ, a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat`.
* `Papers.arxiv_2301_08879.summable_norm_ramanujanTheta`,
  `Papers.arxiv_2301_08879.summable_ramanujanTheta`: absolute and unconditional summability for
  `‖a * b‖ < 1`.
* `Papers.arxiv_2301_08879.ramanujanTheta_comm`,
  `Papers.arxiv_2301_08879.ramanujanTheta_one_left`,
  `Papers.arxiv_2301_08879.ramanujanTheta_neg_one_left`,
  `Papers.arxiv_2301_08879.ramanujanTheta_shift`: symmetry, special values at `a = ±1`, and
  shift transformation.
* `Papers.arxiv_2301_08879.ramanujanTheta_eq_qPochhammerInf`: Jacobi triple product identity
  `f(a, b) = (-a; ab)_∞ (-b; ab)_∞ (ab; ab)_∞` for `‖a * b‖ < 1`.
* `Papers.arxiv_2301_08879.jacobi_triple_second_eq_counterexample`: explicit witness at
  `a = 1 / 2, b = 1 / 2` refuting the sign `-ab` in the second equality of Eq. `j1`.
* `Papers.arxiv_2301_08879.ramanujanThetaChar`: Ramanujan theta function with characteristics
  `(α, β, c)`.
* `Papers.arxiv_2301_08879.summable_norm_ramanujanThetaChar`,
  `Papers.arxiv_2301_08879.summable_ramanujanThetaChar`: summability for `‖a * b‖ < 1`.
* `Papers.arxiv_2301_08879.rtGenSeq`, `Papers.arxiv_2301_08879.ramanujanThetaVec`,
  `Papers.arxiv_2301_08879.ramanujanThetaVec_eq_matveevVec`,
  `Papers.arxiv_2301_08879.dft_eigenvector_ramanujanThetaChar`,
  `Papers.arxiv_2301_08879.ramanujanThetaVec_two_ne_zero`: bridge to Matveev's DFT eigenvectors,
  proof that `ramanujanThetaVec n a b x k` is an eigenvector of `dftMatrix n` with eigenvalue
  `i ^ k`, and nontriviality witness at `n = 2`.

## Source correspondence

* Section 2 (`Ramanujan_Theta.tex`): Definition 1 (`ramanujanTheta`), symmetry/special values
  (`ramanujanTheta_comm`, `ramanujanTheta_one_left`, `ramanujanTheta_neg_one_left`,
  `ramanujanTheta_shift`), Eq. `j1` (`ramanujanTheta_eq_qPochhammerInf`), and Eq. (2)
  (`ramanujanThetaChar`, `ramanujanThetaChar_zero_zero_one_zero`).
* Section 3 (`Ramanujan_Theta.tex`): Theorem `RT1` (`ramanujanThetaVec`,
  `dft_eigenvector_ramanujanThetaChar`) and the generating sequence `g_m` (`rtGenSeq`).

## Formalization Notes

* Section 2, Eq. `j1` (`Ramanujan_Theta.tex`, line 98): the second equality prints
  `(-a, -b, -ab : ab)_∞` with `-ab` instead of `ab`; disproved in
  `jacobi_triple_second_eq_counterexample` (`a = 1 / 2, b = 1 / 2`), and the true identity is
  proved in `ramanujanTheta_eq_qPochhammerInf`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2301_08879

/-! ### Integer triangular exponent helpers -/

private lemma mul_succ_nonneg (m : ℤ) : 0 ≤ m * (m + 1) := by
  rcases le_or_gt 0 m with hm | hm
  · exact mul_nonneg hm (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos hm.le (by omega)

private lemma mul_pred_nonneg (m : ℤ) : 0 ≤ m * (m - 1) := by
  rcases le_or_gt 1 m with hm | hm
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private lemma two_mul_tri_pos (m : ℤ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_succ_self m))

private lemma two_mul_tri_neg (m : ℤ) : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self m))

private lemma tri_pos_toNat_cast_int (m : ℤ) : ((m * (m + 1) / 2).toNat : ℤ) = m * (m + 1) / 2 :=
  Int.toNat_of_nonneg (Int.ediv_nonneg (mul_succ_nonneg m) (by decide))

private lemma tri_neg_toNat_cast_int (m : ℤ) : ((m * (m - 1) / 2).toNat : ℤ) = m * (m - 1) / 2 :=
  Int.toNat_of_nonneg (Int.ediv_nonneg (mul_pred_nonneg m) (by decide))

private lemma tri_pos_toNat_cast_real (m : ℤ) :
    ((m * (m + 1) / 2).toNat : ℝ) = (m : ℝ) * (m + 1) / 2 := by
  have h : (2 : ℤ) * ((m * (m + 1) / 2).toNat : ℤ) = m * (m + 1) := by
    rw [tri_pos_toNat_cast_int, two_mul_tri_pos]
  have h' := congrArg (Int.cast (R := ℝ)) h
  push_cast at h'
  linarith

private lemma tri_neg_toNat_cast_real (m : ℤ) :
    ((m * (m - 1) / 2).toNat : ℝ) = (m : ℝ) * (m - 1) / 2 := by
  have h : (2 : ℤ) * ((m * (m - 1) / 2).toNat : ℤ) = m * (m - 1) := by
    rw [tri_neg_toNat_cast_int, two_mul_tri_neg]
  have h' := congrArg (Int.cast (R := ℝ)) h
  push_cast at h'
  linarith

private lemma tri_pos_nat (n : ℕ) :
    ((n : ℤ) * (n + 1) / 2).toNat = n * (n - 1) / 2 + n := by
  have h1 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
  zify
  rw [tri_pos_toNat_cast_int]
  refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
  rw [two_mul_tri_pos]
  cases n with
  | zero => simp
  | succ k =>
    have hk : 2 * ((k + 1) * k / 2) = (k + 1) * k := by simpa using h1
    push_cast at hk ⊢
    linarith

private lemma tri_neg_nat (n : ℕ) :
    ((n : ℤ) * (n - 1) / 2).toNat = n * (n - 1) / 2 := by
  zify
  rw [tri_neg_toNat_cast_int]
  refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
  rw [two_mul_tri_neg]
  have h1 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
  cases n with
  | zero => simp
  | succ k =>
    have hk : 2 * ((k + 1) * k / 2) = (k + 1) * k := by simpa using h1
    push_cast at hk ⊢
    linarith

/-! ### Definition 1 and Section 2 properties of the Ramanujan theta function -/

/-- The bivariate Ramanujan theta function
`f(a, b) = ∑' m : ℤ, a ^ (m * (m + 1) / 2) * b ^ (m * (m - 1) / 2)`. -/
noncomputable def ramanujanTheta (a b : ℂ) : ℂ :=
  ∑' m : ℤ, a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat

/-- Explicit series definition of `ramanujanTheta`. -/
theorem ramanujanTheta_def (a b : ℂ) :
    ramanujanTheta a b =
      ∑' m : ℤ, a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat :=
  rfl

private lemma summable_norm_tri_branch {r c : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hc : 0 ≤ c) :
    Summable fun n : ℕ ↦ r ^ (n * (n - 1) / 2) * c ^ n := by
  have htend : Filter.Tendsto (fun M : ℕ ↦ r ^ M * c) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const c
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  rw [← summable_nat_add_iff (2 * M + 1)]
  have hgeo : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + (2 * M + 1)) :=
    (summable_nat_add_iff (2 * M + 1)).mpr summable_geometric_two
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeo
  set n := k + (2 * M + 1)
  have hmul_le : M * n ≤ n * (n - 1) / 2 := by
    have hn_ge : 2 * M + 1 ≤ n := Nat.le_add_left _ _
    have h2 : 2 * (M * n) ≤ n * (n - 1) := by
      rcases n with _ | n'
      · omega
      · simp only [Nat.add_sub_cancel]
        nlinarith
    have hd : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    omega
  calc r ^ (n * (n - 1) / 2) * c ^ n
      ≤ r ^ (M * n) * c ^ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr₀ hr₁.le hmul_le) (by positivity)
    _ = (r ^ M * c) ^ n := by rw [pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hM.le n

/-- Absolute summability of the bivariate Ramanujan theta series whenever `‖a * b‖ < 1`. -/
theorem summable_norm_ramanujanTheta {a b : ℂ} (hab : ‖a * b‖ < 1) :
    Summable fun m : ℤ ↦ ‖a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat‖ := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine (summable_norm_tri_branch (norm_nonneg (a * b)) hab (norm_nonneg a)).congr fun n ↦ ?_
    rw [tri_pos_nat, tri_neg_nat]
    simp only [norm_mul, norm_pow, pow_add, mul_pow]
    ring
  · refine (summable_norm_tri_branch (norm_nonneg (a * b)) hab (norm_nonneg b)).congr fun n ↦ ?_
    have hp : ((-(n : ℤ)) * (-(n : ℤ) + 1) / 2).toNat = n * (n - 1) / 2 := by
      rw [show (-(n : ℤ)) * (-(n : ℤ) + 1) = (n : ℤ) * (n - 1) by ring, tri_neg_nat]
    have hn : ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2).toNat = n * (n - 1) / 2 + n := by
      rw [show (-(n : ℤ)) * (-(n : ℤ) - 1) = (n : ℤ) * (n + 1) by ring, tri_pos_nat]
    rw [hp, hn]
    simp only [norm_mul, norm_pow, pow_add, mul_pow]
    ring

/-- Unconditional summability of the bivariate Ramanujan theta series whenever `‖a * b‖ < 1`. -/
theorem summable_ramanujanTheta {a b : ℂ} (hab : ‖a * b‖ < 1) :
    Summable fun m : ℤ ↦ a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat :=
  (summable_norm_ramanujanTheta hab).of_norm

/-- Symmetry of the Ramanujan theta function: `f(a, b) = f(b, a)`. -/
theorem ramanujanTheta_comm (a b : ℂ) : ramanujanTheta a b = ramanujanTheta b a := by
  rw [ramanujanTheta_def, ramanujanTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply]
  have h1 : ((-m) * (-m + 1) / 2).toNat = (m * (m - 1) / 2).toNat := by congr 1; ring_nf
  have h2 : ((-m) * (-m - 1) / 2).toNat = (m * (m + 1) / 2).toNat := by congr 1; ring_nf
  rw [h1, h2, mul_comm]

/-- Specialization `f(1, a) = 2 f(a, a^3)` for `‖a‖ < 1`. -/
theorem ramanujanTheta_one_left {a : ℂ} (ha : ‖a‖ < 1) :
    ramanujanTheta 1 a = 2 * ramanujanTheta a (a ^ 3) := by
  have hs : Summable fun m : ℤ ↦
      (1 : ℂ) ^ (m * (m + 1) / 2).toNat * a ^ (m * (m - 1) / 2).toNat :=
    summable_ramanujanTheta (by simpa using ha)
  rw [ramanujanTheta_def, TauCeti.tsum_int_eq_sum_fin_tsum hs 2, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one, one_pow, one_mul,
    Nat.cast_ofNat]
  have hr0 :
      (∑' q : ℤ, a ^ (q * (2 : ℤ) * (q * (2 : ℤ) - 1) / 2).toNat) = ramanujanTheta a (a ^ 3) := by
    rw [ramanujanTheta_def]
    refine tsum_congr fun q ↦ ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    zify
    rw [tri_neg_toNat_cast_int, tri_pos_toNat_cast_int, tri_neg_toNat_cast_int]
    refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
    rw [two_mul_tri_neg, mul_add, two_mul_tri_pos, mul_left_comm 2 3, two_mul_tri_neg]
    ring
  have hr1 :
      (∑' q : ℤ, a ^ ((q * (2 : ℤ) + 1) * (q * (2 : ℤ) + 1 - 1) / 2).toNat) =
        ∑' q : ℤ, a ^ (q * (2 : ℤ) * (q * (2 : ℤ) - 1) / 2).toNat := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp only [Equiv.neg_apply]
    congr 2
    ring_nf
  rw [hr1, hr0, two_mul]

/-- Specialization `f(-1, a) = 0` for `‖a‖ < 1`. -/
theorem ramanujanTheta_neg_one_left {a : ℂ} (ha : ‖a‖ < 1) : ramanujanTheta (-1) a = 0 := by
  let f : ℤ → ℂ := fun m ↦ (-1 : ℂ) ^ (m * (m + 1) / 2).toNat * a ^ (m * (m - 1) / 2).toNat
  have hs : Summable f := summable_ramanujanTheta (by simpa using ha)
  let e : ℤ ≃ ℤ := Equiv.subLeft 1
  have hlhs : ramanujanTheta (-1) a = ∑' m : ℤ, f m := rfl
  have he : ramanujanTheta (-1) a = ∑' m : ℤ, (f ∘ e) m := (e.tsum_eq f).symm
  have hadd' : (∑' m : ℤ, f m) + (∑' m : ℤ, (f ∘ e) m) = 0 := by
    rw [← hs.tsum_add (hs.comp_injective e.injective)]
    refine (tsum_congr fun m ↦ ?_).trans tsum_zero
    dsimp [f, e]
    have hpow_a : ((1 - m) * (1 - m - 1) / 2).toNat = (m * (m - 1) / 2).toNat := by
      congr 1; ring_nf
    set k₁ : ℕ := (m * (m + 1) / 2).toNat
    set k₂ : ℕ := ((1 - m) * (1 - m + 1) / 2).toNat
    have hsum_odd : k₁ + k₂ = (m * (m - 1)).toNat + 1 := by
      zify
      rw [tri_pos_toNat_cast_int m, tri_pos_toNat_cast_int (1 - m),
        Int.toNat_of_nonneg (mul_pred_nonneg m)]
      refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
      rw [mul_add, two_mul_tri_pos, two_mul_tri_pos]
      ring
    have heven : Even (m * (m - 1)).toNat := by
      rw [← Int.even_natCast, Int.toNat_of_nonneg (mul_pred_nonneg m)]
      exact Int.even_mul_pred_self m
    have hmul : (-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ k₂ = -1 := by
      rw [← pow_add, hsum_odd, pow_succ, heven.neg_one_pow, one_mul]
    have hneg_pow : (-1 : ℂ) ^ k₁ + (-1 : ℂ) ^ k₂ = 0 := by
      rcases Nat.even_or_odd k₁ with h | h
      · rw [h.neg_one_pow, one_mul] at hmul
        rw [h.neg_one_pow, hmul, add_neg_cancel]
      · rw [h.neg_one_pow] at hmul ⊢
        have hk2_val : (-1 : ℂ) ^ k₂ = 1 := by linear_combination -hmul
        rw [hk2_val, neg_add_cancel]
    change (-1 : ℂ) ^ (m * (m + 1) / 2).toNat * a ^ (m * (m - 1) / 2).toNat +
        (-1 : ℂ) ^ ((1 - m) * (1 - m + 1) / 2).toNat *
          a ^ ((1 - m) * (1 - m - 1) / 2).toNat = 0
    rw [hpow_a]
    change (-1 : ℂ) ^ k₁ * a ^ (m * (m - 1) / 2).toNat +
        (-1 : ℂ) ^ k₂ * a ^ (m * (m - 1) / 2).toNat = 0
    rw [← add_mul, hneg_pow, zero_mul]
  have hadd : ramanujanTheta (-1) a + ramanujanTheta (-1) a = 0 :=
    (congrArg₂ (· + ·) hlhs he).trans hadd'
  linear_combination hadd / 2

/-- Shift transformation of the Ramanujan theta function:
`f(a, b) = a^{n(n+1)/2} b^{n(n-1)/2} f(a(ab)^n, b(ab)^{-n})` for `‖a * b‖ < 1` and `a * b ≠ 0`. -/
theorem ramanujanTheta_shift {a b : ℂ} (hab : ‖a * b‖ < 1) (hab₀ : a * b ≠ 0) (n : ℤ) :
    ramanujanTheta a b =
      a ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat *
        ramanujanTheta (a * (a * b) ^ n) (b * (a * b) ^ (-n)) := by
  have ha₀ : a ≠ 0 := left_ne_zero_of_mul hab₀
  have hb₀ : b ≠ 0 := right_ne_zero_of_mul hab₀
  have hab_shift : ‖(a * (a * b) ^ n) * (b * (a * b) ^ (-n))‖ < 1 := by
    have heq : (a * (a * b) ^ n) * (b * (a * b) ^ (-n)) = a * b := by
      calc (a * (a * b) ^ n) * (b * (a * b) ^ (-n))
          = (a * b) * ((a * b) ^ n * (a * b) ^ (-n)) := by ring
        _ = (a * b) * (a * b) ^ (n + (-n)) := by rw [← zpow_add₀ hab₀]
        _ = a * b := by simp
    rwa [heq]
  have hs := summable_ramanujanTheta hab_shift
  have hs_mul := (hs.hasSum.mul_left
    (a ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat)).tsum_eq
  rw [ramanujanTheta_def, ramanujanTheta_def, ← hs_mul, ← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.coe_addRight, ← zpow_natCast, tri_pos_toNat_cast_int, tri_neg_toNat_cast_int]
  have hnmA : 2 * (n * (m * (m + 1) / 2)) = n * (m * (m + 1)) := by
    rw [mul_left_comm, two_mul_tri_pos]
  have hnmB : 2 * (n * (m * (m - 1) / 2)) = n * (m * (m - 1)) := by
    rw [mul_left_comm, two_mul_tri_neg]
  have hexp_a :
      n * (n + 1) / 2 + m * (m + 1) / 2 + (n * (m * (m + 1) / 2) + -(n * (m * (m - 1) / 2))) =
        (m + n) * (m + n + 1) / 2 := by
    refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
    have h1 := two_mul_tri_pos n; have h2 := two_mul_tri_pos m
    have h3 := two_mul_tri_pos (m + n)
    linarith [h1, h2, h3, hnmA, hnmB]
  have hexp_b :
      n * (n - 1) / 2 + m * (m - 1) / 2 + (n * (m * (m + 1) / 2) + -(n * (m * (m - 1) / 2))) =
        (m + n) * (m + n - 1) / 2 := by
    refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
    have h1 := two_mul_tri_neg n; have h2 := two_mul_tri_neg m
    have h3 := two_mul_tri_neg (m + n)
    linarith [h1, h2, h3, hnmA, hnmB]
  rw [mul_zpow a ((a * b) ^ n), mul_zpow b ((a * b) ^ (-n)),
    mul_zpow a b n, mul_zpow a b (-n), mul_zpow (a ^ n) (b ^ n), mul_zpow (a ^ (-n)) (b ^ (-n))]
  simp only [zpow_neg, inv_zpow, ← zpow_mul]
  have h1 :
      a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) *
          (a ^ (m * (m + 1) / 2) *
              (a ^ (n * (m * (m + 1) / 2)) * b ^ (n * (m * (m + 1) / 2))) *
            (b ^ (m * (m - 1) / 2) *
              ((a ^ (n * (m * (m - 1) / 2)))⁻¹ * (b ^ (n * (m * (m - 1) / 2)))⁻¹))) =
        (a ^ (n * (n + 1) / 2) * a ^ (m * (m + 1) / 2) *
            (a ^ (n * (m * (m + 1) / 2)) * (a ^ (n * (m * (m - 1) / 2)))⁻¹)) *
          (b ^ (n * (n - 1) / 2) * b ^ (m * (m - 1) / 2) *
            (b ^ (n * (m * (m + 1) / 2)) * (b ^ (n * (m * (m - 1) / 2)))⁻¹)) := by
    ring
  rw [h1, ← zpow_neg a (n * (m * (m - 1) / 2)), ← zpow_neg b (n * (m * (m - 1) / 2)),
    ← zpow_add₀ ha₀, ← zpow_add₀ ha₀, ← zpow_add₀ ha₀, hexp_a,
    ← zpow_add₀ hb₀, ← zpow_add₀ hb₀, ← zpow_add₀ hb₀, hexp_b]

/-! ### Jacobi triple product identity and Eq. `j1` erratum -/

private lemma ramanujanTheta_zero_left (b : ℂ) : ramanujanTheta 0 b = 1 + b := by
  rw [ramanujanTheta_def]
  have hfin : ∀ m : ℤ, m ∉ ({0, -1} : Finset ℤ) →
      (0 : ℂ) ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat = 0 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hpos : 0 < (m * (m + 1) / 2).toNat := by
      zify
      rw [tri_pos_toNat_cast_int]
      have hmul : 2 ≤ m * (m + 1) := by
        rcases lt_or_gt_of_ne hm.1 with h | h
        · have : m ≤ -2 := by omega
          nlinarith
        · nlinarith
      omega
    rw [zero_pow hpos.ne', zero_mul]
  rw [tsum_eq_sum hfin, Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
  norm_num

/-- Jacobi triple product representation of `ramanujanTheta`:
`f(a, b) = (-a; ab)_∞ (-b; ab)_∞ (ab; ab)_∞` for `‖a * b‖ < 1`. -/
theorem ramanujanTheta_eq_qPochhammerInf {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b =
      TauCeti.qPochhammerInf (-a) (a * b) * TauCeti.qPochhammerInf (-b) (a * b) *
        TauCeti.qPochhammerInf (a * b) (a * b) := by
  by_cases ha : a = 0
  · subst ha
    rw [ramanujanTheta_zero_left, zero_mul, neg_zero]
    simp [TauCeti.qPochhammerInf_zero_right]
  · by_cases hb : b = 0
    · subst hb
      rw [ramanujanTheta_comm, ramanujanTheta_zero_left, mul_zero, neg_zero]
      simp [TauCeti.qPochhammerInf_zero_right]
    · have hjtp := QCalculus.tsum_jacobi_triple_product_pos hab ha
      rw [show -(a * b) / a = -b by field_simp [ha]] at hjtp
      calc ramanujanTheta a b
          = ∑' n : ℤ, (a * b) ^ (n * (n - 1) / 2) * a ^ n := by
            rw [ramanujanTheta_def]
            refine tsum_congr fun n ↦ ?_
            have hadd : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
              refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
              rw [mul_add, two_mul_tri_neg, two_mul_tri_pos]
              ring
            rw [← zpow_natCast, ← zpow_natCast, tri_pos_toNat_cast_int, tri_neg_toNat_cast_int,
              mul_zpow, mul_right_comm, ← zpow_add₀ ha, hadd]
        _ = TauCeti.qPochhammerInf (-a) (a * b) * TauCeti.qPochhammerInf (-b) (a * b) *
              TauCeti.qPochhammerInf (a * b) (a * b) := by
            rw [hjtp]
            ring

/-- Explicit counterexample at `a = 1 / 2, b = 1 / 2` to the misprinted infinite-product
expression `(-a; ab)_∞ (-b; ab)_∞ (-ab; ab)_∞` (the third parameter must be `ab`, not `-ab`). -/
theorem jacobi_triple_second_eq_counterexample :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ‖a * b‖ < 1 ∧
      TauCeti.qPochhammerInf (-a) (a * b) * TauCeti.qPochhammerInf (-b) (a * b) *
          TauCeti.qPochhammerInf (a * b) (a * b) ≠
        TauCeti.qPochhammerInf (-a) (a * b) * TauCeti.qPochhammerInf (-b) (a * b) *
          TauCeti.qPochhammerInf (-(a * b)) (a * b) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show -(1 / 2 : ℂ) = -1 / 2 by ring, show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num,
    show -(1 / 4 : ℂ) = -1 / 4 by ring]
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have h12 : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num
  have hne : TauCeti.qPochhammerInf (-1 / 2 : ℂ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq h12
  have hpos_le : ∀ m : ℕ, TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) (m + 1) ≤ 3 / 4 := by
    intro m
    induction m with
    | zero => rw [TauCeti.qPochhammer_one]; norm_num
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ]
      have hpos := TauCeti.qPochhammer_pos (a := (1 / 4 : ℝ)) (q := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (k + 1)
      have hfac : 1 - (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) ≤ 1 := by
        have hp : 0 ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by positivity
        linarith
      exact (mul_le_mul_of_nonneg_left hfac hpos.le).trans (by simpa using ih)
  have hneg_ge : ∀ m : ℕ, 5 / 4 ≤ TauCeti.qPochhammer (-1 / 4 : ℝ) (1 / 4) (m + 1) := by
    intro m
    induction m with
    | zero => rw [TauCeti.qPochhammer_one]; norm_num
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ]
      have hpos := TauCeti.qPochhammer_pos (a := (-1 / 4 : ℝ)) (q := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (k + 1)
      have hfac : 1 ≤ 1 - (-1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
        have hp : 0 ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by positivity
        linarith
      exact (by simpa using ih : (5 / 4 : ℝ) ≤ _ * 1).trans (mul_le_mul_of_nonneg_left hfac hpos.le)
  have hre_pos : (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4)).re ≤ 3 / 4 := by
    have ht : Filter.Tendsto (fun m : ℕ ↦ (TauCeti.qPochhammer (1 / 4 : ℂ) (1 / 4) (m + 1)).re)
        Filter.atTop (nhds (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4)).re) :=
      (Complex.continuous_re.tendsto _).comp
        ((TauCeti.tendsto_qPochhammer hq (1 / 4 : ℂ)).comp (Filter.tendsto_add_atTop_nat 1))
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun m ↦ ?_)
    have hmap := TauCeti.map_qPochhammer Complex.ofRealHom (1 / 4 : ℝ) (1 / 4) (m + 1)
    have hre : (TauCeti.qPochhammer (1 / 4 : ℂ) (1 / 4) (m + 1)).re =
        TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) (m + 1) := by
      have hc : (Complex.ofRealHom (1 / 4 : ℝ) : ℂ) = 1 / 4 := by norm_num
      rw [hc] at hmap
      rw [← hmap, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
    rw [hre]
    exact hpos_le m
  have hre_neg : 5 / 4 ≤ (TauCeti.qPochhammerInf (-1 / 4 : ℂ) (1 / 4)).re := by
    have ht : Filter.Tendsto (fun m : ℕ ↦ (TauCeti.qPochhammer (-1 / 4 : ℂ) (1 / 4) (m + 1)).re)
        Filter.atTop (nhds (TauCeti.qPochhammerInf (-1 / 4 : ℂ) (1 / 4)).re) :=
      (Complex.continuous_re.tendsto _).comp
        ((TauCeti.tendsto_qPochhammer hq (-1 / 4 : ℂ)).comp (Filter.tendsto_add_atTop_nat 1))
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun m ↦ ?_)
    have hmap := TauCeti.map_qPochhammer Complex.ofRealHom (-1 / 4 : ℝ) (1 / 4) (m + 1)
    have hre : (TauCeti.qPochhammer (-1 / 4 : ℂ) (1 / 4) (m + 1)).re =
        TauCeti.qPochhammer (-1 / 4 : ℝ) (1 / 4) (m + 1) := by
      have hc1 : (Complex.ofRealHom (-1 / 4 : ℝ) : ℂ) = -1 / 4 := by norm_num
      have hc2 : (Complex.ofRealHom (1 / 4 : ℝ) : ℂ) = 1 / 4 := by norm_num
      rw [hc1, hc2] at hmap
      rw [← hmap, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
    rw [hre]
    exact hneg_ge m
  have hdiff :
      TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4) ≠
        TauCeti.qPochhammerInf (-1 / 4 : ℂ) (1 / 4) := by
    intro h
    have hre := congrArg Complex.re h
    linarith
  intro h
  exact hdiff (mul_left_cancel₀ (mul_ne_zero hne hne) h)

/-! ### Ramanujan theta function with characteristics -/

/-- The Ramanujan theta function with characteristics `(α, β, c)`:
`f_{(α, β, c)}(a, b, x) = ∑' m : ℤ, a^((m+α)(m+α+1/c)/2) b^((m+α)(m+α-1/c)/2) e^{2πi(m+α)(x+β)}`.
-/
noncomputable def ramanujanThetaChar (α β c : ℝ) (a b x : ℂ) : ℂ :=
  ∑' m : ℤ,
    a ^ (((m + α) * (m + α + 1 / c) / 2 : ℝ) : ℂ) *
      b ^ (((m + α) * (m + α - 1 / c) / 2 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((m + α : ℝ) : ℂ) * (x + (β : ℂ)))

/-- Explicit series definition of `ramanujanThetaChar`. -/
theorem ramanujanThetaChar_def (α β c : ℝ) (a b x : ℂ) :
    ramanujanThetaChar α β c a b x =
      ∑' m : ℤ,
        a ^ (((m + α) * (m + α + 1 / c) / 2 : ℝ) : ℂ) *
          b ^ (((m + α) * (m + α - 1 / c) / 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((m + α : ℝ) : ℂ) * (x + (β : ℂ))) :=
  rfl

/-- At `(α, β, c, x) = (0, 0, 1, 0)`, `ramanujanThetaChar` reduces to `ramanujanTheta`. -/
theorem ramanujanThetaChar_zero_zero_one_zero (a b : ℂ) :
    ramanujanThetaChar 0 0 1 a b 0 = ramanujanTheta a b := by
  rw [ramanujanThetaChar_def, ramanujanTheta_def]
  refine tsum_congr fun m ↦ ?_
  have hexp1 :
      (((m : ℝ) + 0) * ((m : ℝ) + 0 + 1 / 1) / 2 : ℝ) = ((m * (m + 1) / 2).toNat : ℝ) := by
    rw [tri_pos_toNat_cast_real]; ring
  have hexp2 :
      (((m : ℝ) + 0) * ((m : ℝ) + 0 - 1 / 1) / 2 : ℝ) = ((m * (m - 1) / 2).toNat : ℝ) := by
    rw [tri_neg_toNat_cast_real]; ring
  rw [hexp1, hexp2]
  simp only [Complex.ofReal_natCast, Complex.cpow_natCast, Complex.ofReal_zero, add_zero, mul_zero,
    Complex.exp_zero, mul_one]

private lemma norm_cpow_ofReal {a : ℂ} (ha : a ≠ 0) (p : ℝ) :
    ‖a ^ (p : ℂ)‖ = Real.exp (Real.log ‖a‖ * p) := by
  rw [Complex.cpow_def_of_ne_zero ha, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.log_im, Complex.ofReal_im, mul_zero, sub_zero]

private lemma summable_exp_quad_nat {A B C : ℝ} (hA : A < 0) :
    Summable fun n : ℕ ↦ Real.exp (A * (n : ℝ) ^ 2 + B * n + C) := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((|B| + 1) / (-A))
  have hM' : |B| + 1 < (-A) * M := by
    rw [mul_comm]
    exact (div_lt_iff₀ (neg_pos.mpr hA)).mp hM
  rw [← summable_nat_add_iff M]
  have hgeo : Summable fun k : ℕ ↦ Real.exp C * (Real.exp (-1)) ^ (k + M) :=
    ((summable_nat_add_iff M).mpr
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)))
    ).mul_left (Real.exp C)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeo
  set n := k + M
  have hn_ge : (M : ℝ) ≤ n := by exact_mod_cast Nat.le_add_left M k
  have hB : B * n ≤ |B| * n := mul_le_mul_of_nonneg_right (le_abs_self B) (Nat.cast_nonneg n)
  have hquad : A * (n : ℝ) ^ 2 + B * n + C ≤ C + -(n : ℝ) := by
    have hAn : A * (n : ℝ) ^ 2 + |B| * n ≤ -(n : ℝ) := by
      have h1 : |B| + 1 ≤ (-A) * n :=
        hM'.le.trans (mul_le_mul_of_nonneg_left hn_ge (neg_pos.mpr hA).le)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  calc Real.exp (A * (n : ℝ) ^ 2 + B * n + C)
      ≤ Real.exp (C + -(n : ℝ)) := Real.exp_le_exp.mpr hquad
    _ = Real.exp C * (Real.exp (-1)) ^ n := by
        rw [Real.exp_add, ← Real.exp_nat_mul]; ring_nf

private lemma summable_exp_quad {A B C : ℝ} (hA : A < 0) :
    Summable fun m : ℤ ↦ Real.exp (A * (m : ℝ) ^ 2 + B * m + C) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨summable_exp_quad_nat hA, ?_⟩
  refine (summable_exp_quad_nat (A := A) (B := -B) (C := C) hA).congr fun n ↦ ?_
  push_cast
  ring_nf

private lemma norm_exp_two_pi_I_mul_ofReal_mul (r : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * z)‖ =
      Real.exp (-2 * Real.pi * r * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma exists_Icc_add_ne_zero (r₁ r₂ : ℝ) :
    ∃ B : ℤ, ∀ m : ℤ, m ∉ Finset.Icc (-B) B → (m : ℝ) + r₁ ≠ 0 ∧ (m : ℝ) + r₂ ≠ 0 := by
  let B : ℤ := ⌈|r₁| + |r₂|⌉₊ + 1
  refine ⟨B, fun m hm ↦ ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  have hgt : |r₁| + |r₂| < |(m : ℝ)| := by
    have hceil : |r₁| + |r₂| ≤ (⌈|r₁| + |r₂|⌉₊ : ℝ) := Nat.le_ceil _
    have hmabs : (B : ℝ) ≤ |(m : ℝ)| := by
      rcases hm with hlt | hlt
      · exact (by exact_mod_cast (by omega : B < -m) : (B : ℝ) < -(m : ℝ)).le.trans (neg_le_abs _)
      · exact (by exact_mod_cast (by omega : B < m) : (B : ℝ) < (m : ℝ)).le.trans (le_abs_self _)
    have hB : (⌈|r₁| + |r₂|⌉₊ : ℝ) < B := by dsimp [B]; exact_mod_cast Nat.lt_succ_self _
    linarith
  constructor
  · intro heq
    have hle : |(m : ℝ)| ≤ |r₁| := by rw [(eq_neg_of_add_eq_zero_left heq), abs_neg]
    linarith [abs_nonneg r₂]
  · intro heq
    have hle : |(m : ℝ)| ≤ |r₂| := by rw [(eq_neg_of_add_eq_zero_left heq), abs_neg]
    linarith [abs_nonneg r₁]

/-- Absolute summability of `ramanujanThetaChar α β c a b x` whenever `‖a * b‖ < 1`. -/
theorem summable_norm_ramanujanThetaChar (α β c : ℝ) {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    Summable fun m : ℤ ↦
      ‖a ^ (((m + α) * (m + α + 1 / c) / 2 : ℝ) : ℂ) *
          b ^ (((m + α) * (m + α - 1 / c) / 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((m + α : ℝ) : ℂ) * (x + (β : ℂ)))‖ := by
  by_cases ha : a = 0
  · subst ha
    obtain ⟨B, hB⟩ := exists_Icc_add_ne_zero α (α + 1 / c)
    refine summable_of_ne_finset_zero (s := Finset.Icc (-B) B) fun m hm ↦ ?_
    obtain ⟨h1, h2⟩ := hB m hm
    have hexp_ne : (((m + α) * (m + α + 1 / c) / 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact div_ne_zero (mul_ne_zero h1 (by simpa [add_assoc] using h2)) two_ne_zero
    rw [Complex.zero_cpow hexp_ne, zero_mul, zero_mul, norm_zero]
  · by_cases hb : b = 0
    · subst hb
      obtain ⟨B, hB⟩ := exists_Icc_add_ne_zero α (α - 1 / c)
      refine summable_of_ne_finset_zero (s := Finset.Icc (-B) B) fun m hm ↦ ?_
      obtain ⟨h1, h2⟩ := hB m hm
      have hexp_ne : (((m + α) * (m + α - 1 / c) / 2 : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact div_ne_zero (mul_ne_zero h1 (by simpa [sub_eq_add_neg, add_assoc] using h2))
          two_ne_zero
      rw [Complex.zero_cpow hexp_ne, mul_zero, zero_mul, norm_zero]
    · have hab0 : 0 < ‖a * b‖ := norm_pos_iff.mpr (mul_ne_zero ha hb)
      have hlog : Real.log ‖a * b‖ < 0 := Real.log_neg hab0 hab
      let A : ℝ := Real.log ‖a * b‖ / 2
      let B : ℝ :=
        Real.log ‖a‖ * (α + 1 / (2 * c)) + Real.log ‖b‖ * (α - 1 / (2 * c)) -
          2 * Real.pi * x.im
      let C : ℝ :=
        Real.log ‖a‖ * (α * (α + 1 / c) / 2) + Real.log ‖b‖ * (α * (α - 1 / c) / 2) -
          2 * Real.pi * α * x.im
      have hA : A < 0 := div_neg_of_neg_of_pos hlog two_pos
      refine (summable_exp_quad hA (B := B) (C := C)).congr fun m ↦ ?_
      rw [norm_mul, norm_mul, norm_cpow_ofReal ha, norm_cpow_ofReal hb,
        norm_exp_two_pi_I_mul_ofReal_mul (m + α) (x + (β : ℂ)), ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hlog_ab : Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ := by
        rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
      have him : (x + (β : ℂ)).im = x.im := by simp
      rw [him]
      dsimp [A, B, C]
      rw [hlog_ab]
      ring

/-- Unconditional summability of `ramanujanThetaChar α β c a b x` whenever `‖a * b‖ < 1`. -/
theorem summable_ramanujanThetaChar (α β c : ℝ) {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    Summable fun m : ℤ ↦
      a ^ (((m + α) * (m + α + 1 / c) / 2 : ℝ) : ℂ) *
        b ^ (((m + α) * (m + α - 1 / c) / 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + α : ℝ) : ℂ) * (x + (β : ℂ))) :=
  (summable_norm_ramanujanThetaChar α β c hab x).of_norm

/-! ### Section 3: DFT eigenvectors via Ramanujan theta functions (Theorem RT1) -/

/-- The generating sequence `g_m = a^{m(m+1)/(2n^2)} b^{m(m-1)/(2n^2)} e^{2π i m x / n}`
for the Ramanujan-theta DFT eigenvectors. -/
noncomputable def rtGenSeq (n : ℕ) (a b x : ℂ) (m : ℤ) : ℂ :=
  a ^ (((m : ℝ) * (m + 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) *
    b ^ (((m : ℝ) * (m - 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / n) * x)

/-- Explicit formula for `rtGenSeq`. -/
theorem rtGenSeq_def (n : ℕ) (a b x : ℂ) :
    rtGenSeq n a b x = fun m : ℤ ↦
      a ^ (((m : ℝ) * (m + 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) *
        b ^ (((m : ℝ) * (m - 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / n) * x) :=
  rfl

/-- Elementwise formula for `rtGenSeq`. -/
@[simp, grind =]
theorem rtGenSeq_apply (n : ℕ) (a b x : ℂ) (m : ℤ) :
    rtGenSeq n a b x m =
      a ^ (((m : ℝ) * (m + 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) *
        b ^ (((m : ℝ) * (m - 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / n) * x) :=
  rfl

/-- Absolute summability of `rtGenSeq n a b x` for `0 < n` and `‖a * b‖ < 1`. -/
theorem summable_norm_rtGenSeq {n : ℕ} (hn : 0 < n) {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    Summable fun m : ℤ ↦ ‖rtGenSeq n a b x m‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases ha : a = 0
  · subst ha
    refine summable_of_ne_finset_zero (s := ({0, -1} : Finset ℤ)) fun m hm ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hnum : (m : ℝ) * (m + 1) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm.1) (by exact_mod_cast (by omega : m + 1 ≠ 0))
    have hexp_ne : (((m : ℝ) * (m + 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact div_ne_zero hnum (by positivity)
    rw [rtGenSeq_apply, Complex.zero_cpow hexp_ne, zero_mul, zero_mul, norm_zero]
  · by_cases hb : b = 0
    · subst hb
      refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun m hm ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hnum : (m : ℝ) * (m - 1) ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hm.1) (by exact_mod_cast (by omega : m - 1 ≠ 0))
      have hexp_ne : (((m : ℝ) * (m - 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; exact div_ne_zero hnum (by positivity)
      rw [rtGenSeq_apply, Complex.zero_cpow hexp_ne, mul_zero, zero_mul, norm_zero]
    · have hab0 : 0 < ‖a * b‖ := norm_pos_iff.mpr (mul_ne_zero ha hb)
      have hlog : Real.log ‖a * b‖ < 0 := Real.log_neg hab0 hab
      let A : ℝ := Real.log ‖a * b‖ / (2 * (n : ℝ) ^ 2)
      let B : ℝ :=
        (Real.log ‖a‖ - Real.log ‖b‖) / (2 * (n : ℝ) ^ 2) - 2 * Real.pi * x.im / n
      have hA : A < 0 := div_neg_of_neg_of_pos hlog (by positivity)
      refine (summable_exp_quad hA (B := B) (C := 0)).congr fun m ↦ ?_
      rw [rtGenSeq_apply, norm_mul, norm_mul, norm_cpow_ofReal ha, norm_cpow_ofReal hb]
      have hexp_eq :
          2 * Real.pi * Complex.I * ((m : ℂ) / n) * x =
            2 * Real.pi * Complex.I * (((m : ℝ) / n : ℝ) : ℂ) * x := by
        push_cast; ring
      rw [hexp_eq, norm_exp_two_pi_I_mul_ofReal_mul ((m : ℝ) / n) x, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hlog_ab : Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ := by
        rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
      dsimp [A, B]; rw [hlog_ab]; ring

/-- Unconditional summability of `rtGenSeq n a b x` for `0 < n` and `‖a * b‖ < 1`. -/
theorem summable_rtGenSeq {n : ℕ} (hn : 0 < n) {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    Summable (rtGenSeq n a b x) :=
  (summable_norm_rtGenSeq hn hab x).of_norm

/-- Residue-class bridge `f_{(j/n, 0, n)}(a, b, x) = ∑' m : ℤ, rtGenSeq n a b x (m * n + j)`. -/
theorem ramanujanThetaChar_div_eq_tsum_rtGenSeq {n : ℕ} (hn : 0 < n) (a b x : ℂ) (j : ℤ) :
    ramanujanThetaChar ((j : ℝ) / n) 0 n a b x = ∑' m : ℤ, rtGenSeq n a b x (m * n + j) := by
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ramanujanThetaChar_def]
  refine tsum_congr fun m ↦ ?_
  rw [rtGenSeq_apply]
  have h1 :
      (((m : ℝ) + (j : ℝ) / n) * ((m : ℝ) + (j : ℝ) / n + 1 / n) / 2 : ℝ) =
        (((m * n + j : ℤ) : ℝ) * ((m * n + j : ℤ) + 1) / (2 * (n : ℝ) ^ 2)) := by
    push_cast; field_simp [hn_r]
  have h2 :
      (((m : ℝ) + (j : ℝ) / n) * ((m : ℝ) + (j : ℝ) / n - 1 / n) / 2 : ℝ) =
        (((m * n + j : ℤ) : ℝ) * ((m * n + j : ℤ) - 1) / (2 * (n : ℝ) ^ 2)) := by
    push_cast; field_simp [hn_r]
  have h3 :
      2 * Real.pi * Complex.I * (((m : ℝ) + (j : ℝ) / n : ℝ) : ℂ) * (x + ((0 : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I * (((m * n + j : ℤ) : ℂ) / n) * x := by
    push_cast; field_simp [hn_c]; ring
  rw [h1, h2, h3]

/-- Fourier-shift bridge
`f_{(0, t, 1)}(a^{1/n^2}, b^{1/n^2}, x/n) = ∑' m : ℤ, rtGenSeq n a b x m * e^{2π i m t}`. -/
theorem ramanujanThetaChar_zero_div_eq_tsum_rtGenSeq {n : ℕ} (hn : 0 < n) (a b x : ℂ) (t : ℝ) :
    ramanujanThetaChar 0 t 1 (a ^ (1 / (n : ℂ) ^ 2)) (b ^ (1 / (n : ℂ) ^ 2)) (x / n) =
      ∑' m : ℤ, rtGenSeq n a b x m * Complex.exp (2 * Real.pi * Complex.I * m * t) := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ramanujanThetaChar_def]
  refine tsum_congr fun m ↦ ?_
  rw [rtGenSeq_apply]
  let k₁ : ℕ := (m * (m + 1) / 2).toNat
  let k₂ : ℕ := (m * (m - 1) / 2).toNat
  have hk1_r : (((m : ℝ) + 0) * ((m : ℝ) + 0 + 1 / 1) / 2 : ℝ) = (k₁ : ℝ) := by
    dsimp [k₁]; rw [tri_pos_toNat_cast_real]; ring
  have hk2_r : (((m : ℝ) + 0) * ((m : ℝ) + 0 - 1 / 1) / 2 : ℝ) = (k₂ : ℝ) := by
    dsimp [k₂]; rw [tri_neg_toNat_cast_real]; ring
  have ha_pow :
      (a ^ (1 / (n : ℂ) ^ 2)) ^ ((((m : ℝ) + 0) * ((m : ℝ) + 0 + 1 / 1) / 2 : ℝ) : ℂ) =
        a ^ (((m : ℝ) * (m + 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    have hk1_c :
        (k₁ : ℂ) * (1 / (n : ℂ) ^ 2) = (((m : ℝ) * (m + 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
      have h : (k₁ : ℝ) * (1 / (n : ℝ) ^ 2) = (m : ℝ) * (m + 1) / (2 * (n : ℝ) ^ 2) := by
        dsimp [k₁]; rw [tri_pos_toNat_cast_real]; ring
      simpa [Complex.ofReal_natCast] using congrArg Complex.ofReal h
    rw [hk1_r, Complex.ofReal_natCast, Complex.cpow_natCast, ← Complex.cpow_nat_mul, hk1_c]
  have hb_pow :
      (b ^ (1 / (n : ℂ) ^ 2)) ^ ((((m : ℝ) + 0) * ((m : ℝ) + 0 - 1 / 1) / 2 : ℝ) : ℂ) =
        b ^ (((m : ℝ) * (m - 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    have hk2_c :
        (k₂ : ℂ) * (1 / (n : ℂ) ^ 2) = (((m : ℝ) * (m - 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
      have h : (k₂ : ℝ) * (1 / (n : ℝ) ^ 2) = (m : ℝ) * (m - 1) / (2 * (n : ℝ) ^ 2) := by
        dsimp [k₂]; rw [tri_neg_toNat_cast_real]; ring
      simpa [Complex.ofReal_natCast] using congrArg Complex.ofReal h
    rw [hk2_r, Complex.ofReal_natCast, Complex.cpow_natCast, ← Complex.cpow_nat_mul, hk2_c]
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) + 0 : ℝ) : ℂ) * (x / n + (t : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / n) * x) *
          Complex.exp (2 * Real.pi * Complex.I * m * t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast; field_simp [hn_c]; ring
  rw [ha_pow, hb_pow, hexp]
  ring

/-- The DFT eigenvector family `v(k)` expressed in terms of `ramanujanThetaChar`. -/
noncomputable def ramanujanThetaVec (n : ℕ) (a b x : ℂ) (k : ℤ) : Fin n → ℂ :=
  fun j ↦
    ramanujanThetaChar (((j : ℕ) : ℝ) / n) 0 n a b x +
      (-1 : ℂ) ^ k * ramanujanThetaChar (-((j : ℕ) : ℝ) / n) 0 n a b x +
      (1 / (Real.sqrt n : ℂ)) *
        ((-Complex.I) ^ k *
            ramanujanThetaChar 0 (((j : ℕ) : ℝ) / n) 1
              (a ^ (1 / (n : ℂ) ^ 2)) (b ^ (1 / (n : ℂ) ^ 2)) (x / n) +
          (-Complex.I) ^ (3 * k) *
            ramanujanThetaChar 0 (-((j : ℕ) : ℝ) / n) 1
              (a ^ (1 / (n : ℂ) ^ 2)) (b ^ (1 / (n : ℂ) ^ 2)) (x / n))

/-- Explicit definition of `ramanujanThetaVec`. -/
theorem ramanujanThetaVec_def (n : ℕ) (a b x : ℂ) (k : ℤ) :
    ramanujanThetaVec n a b x k = fun j : Fin n ↦
      ramanujanThetaChar (((j : ℕ) : ℝ) / n) 0 n a b x +
        (-1 : ℂ) ^ k * ramanujanThetaChar (-((j : ℕ) : ℝ) / n) 0 n a b x +
        (1 / (Real.sqrt n : ℂ)) *
          ((-Complex.I) ^ k *
              ramanujanThetaChar 0 (((j : ℕ) : ℝ) / n) 1
                (a ^ (1 / (n : ℂ) ^ 2)) (b ^ (1 / (n : ℂ) ^ 2)) (x / n) +
            (-Complex.I) ^ (3 * k) *
              ramanujanThetaChar 0 (-((j : ℕ) : ℝ) / n) 1
                (a ^ (1 / (n : ℂ) ^ 2)) (b ^ (1 / (n : ℂ) ^ 2)) (x / n)) :=
  rfl

/-- Componentwise expansion of `ramanujanThetaVec`. -/
@[simp, grind =]
theorem ramanujanThetaVec_apply (n : ℕ) (a b x : ℂ) (k : ℤ) (j : Fin n) :
    ramanujanThetaVec n a b x k j =
      ramanujanThetaChar (((j : ℕ) : ℝ) / n) 0 n a b x +
        (-1 : ℂ) ^ k * ramanujanThetaChar (-((j : ℕ) : ℝ) / n) 0 n a b x +
        (1 / (Real.sqrt n : ℂ)) *
          ((-Complex.I) ^ k *
              ramanujanThetaChar 0 (((j : ℕ) : ℝ) / n) 1
                (a ^ (1 / (n : ℂ) ^ 2)) (b ^ (1 / (n : ℂ) ^ 2)) (x / n) +
            (-Complex.I) ^ (3 * k) *
              ramanujanThetaChar 0 (-((j : ℕ) : ℝ) / n) 1
                (a ^ (1 / (n : ℂ) ^ 2)) (b ^ (1 / (n : ℂ) ^ 2)) (x / n)) :=
  rfl

private lemma neg_I_zpow_three_mul (k : ℤ) : (-Complex.I) ^ (3 * k) = Complex.I ^ k := by
  rw [zpow_mul]
  have h3 : (-Complex.I) ^ (3 : ℤ) = Complex.I := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
    calc (-Complex.I) ^ 3 = (-Complex.I) * (-Complex.I) * (-Complex.I) := by ring
      _ = Complex.I := by rw [neg_mul_neg, Complex.I_mul_I]; ring
  rw [h3]

private lemma const_add_mul_zpow_eq_zero_of_tendsto {u w c : ℂ} (hc : c ≠ 0)
    (h : Filter.Tendsto (fun m : ℕ ↦ u * w ^ m + c) Filter.atTop (nhds 0)) :
    w = 1 ∧ u + c = 0 := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦ u * w ^ m) Filter.atTop (nhds (-c)) := by
    simpa using h.sub_const c
  have h2 : Filter.Tendsto (fun m : ℕ ↦ u * w ^ (m + 1)) Filter.atTop (nhds (-c)) :=
    h1.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 : Filter.Tendsto (fun m : ℕ ↦ u * w ^ (m + 1)) Filter.atTop (nhds (w * (-c))) := by
    simpa only [pow_succ', mul_left_comm] using h1.const_mul w
  have hw : w = 1 :=
    mul_right_cancel₀ (neg_ne_zero.mpr hc) (by simpa using tendsto_nhds_unique h3 h2)
  refine ⟨hw, ?_⟩
  subst hw
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ u + c) Filter.atTop (nhds 0) := by
    simpa only [one_pow, mul_one] using h
  exact tendsto_const_nhds_iff.mp hconst

private lemma norm_rtGenSeq_eq_exp {n : ℕ} (hn : 0 < n) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : ℂ) (r : ℤ) :
    ‖rtGenSeq n a b x r‖ =
      Real.exp
        ((Real.log ‖a * b‖ / (2 * (n : ℝ) ^ 2)) * (r : ℝ) ^ 2 +
          ((Real.log ‖a‖ - Real.log ‖b‖) / (2 * (n : ℝ) ^ 2) - 2 * Real.pi * x.im / n) * r) := by
  rw [rtGenSeq_apply, norm_mul, norm_mul, norm_cpow_ofReal ha, norm_cpow_ofReal hb]
  have hexp_eq :
      2 * Real.pi * Complex.I * ((r : ℂ) / n) * x =
        2 * Real.pi * Complex.I * (((r : ℝ) / n : ℝ) : ℂ) * x := by
    push_cast; ring
  rw [hexp_eq, norm_exp_two_pi_I_mul_ofReal_mul ((r : ℝ) / n) x, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hlog_ab : Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ := by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
  rw [hlog_ab]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]; ring

private lemma rtGenSeq_eq_exp_of_ne_zero {n : ℕ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : ℂ) (r : ℤ) :
    rtGenSeq n a b x r =
      Complex.exp
        (Complex.log a * (((r : ℝ) * (r + 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) +
          Complex.log b * (((r : ℝ) * (r - 1) / (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((r : ℂ) / n) * x) := by
  rw [rtGenSeq_apply, Complex.cpow_def_of_ne_zero ha, Complex.cpow_def_of_ne_zero hb,
    ← Complex.exp_add, ← Complex.exp_add]

private noncomputable def rtGenSeqLinear (n : ℕ) (a b x : ℂ) : ℝ :=
  (Real.log ‖a‖ - Real.log ‖b‖) / (2 * (n : ℝ) ^ 2) - 2 * Real.pi * x.im / n

private lemma one_le_norm_rtGenSeq_of_nonneg {n : ℕ} (hn : 0 < n) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : 1 ≤ ‖a * b‖) (x : ℂ) (r : ℤ)
    (hr : 0 ≤ rtGenSeqLinear n a b x * r) : 1 ≤ ‖rtGenSeq n a b x r‖ := by
  have hQ : 0 ≤ Real.log ‖a * b‖ / (2 * (n : ℝ) ^ 2) :=
    div_nonneg (Real.log_nonneg hab) (by positivity)
  rw [norm_rtGenSeq_eq_exp hn ha hb x r, Real.one_le_exp_iff]
  exact add_nonneg (mul_nonneg hQ (sq_nonneg _)) hr

private lemma not_summable_of_norm_eq_rtGenSeq {n : ℕ} (hn : 0 < n) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : 1 ≤ ‖a * b‖) (x : ℂ) {f : ℤ → ℂ} (c₀ c₁ : ℤ) (hc₀ : c₀ ≠ 0)
    (hf : ∀ m : ℤ, ‖f m‖ = ‖rtGenSeq n a b x (c₀ * m + c₁)‖) : ¬ Summable f := by
  intro hs
  set L : ℝ := rtGenSeqLinear n a b x
  by_cases hL0 : L = 0
  · have ht : Filter.Tendsto (fun m : ℕ ↦ ‖f (m : ℤ)‖) Filter.atTop (nhds 0) := by
      have hsub : Summable fun m : ℕ ↦ f (m : ℤ) := hs.comp_injective Nat.cast_injective
      simpa using hsub.tendsto_atTop_zero.norm
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds one_pos))
    have h1 := one_le_norm_rtGenSeq_of_nonneg hn ha hb hab x (c₀ * M + c₁) (by simp [L, hL0])
    have h2 : ‖f (M : ℤ)‖ < 1 := hM M le_rfl
    rw [hf] at h2
    linarith
  · have hc₀_r : (c₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc₀
    rcases lt_or_gt_of_ne (mul_ne_zero hL0 hc₀_r) with hL | hL
    · have ht : Filter.Tendsto (fun m : ℕ ↦ ‖f (-(m : ℤ))‖) Filter.atTop (nhds 0) := by
        have hsub : Summable fun m : ℕ ↦ f (-(m : ℤ)) :=
          hs.comp_injective fun m₁ m₂ hm ↦ by exact_mod_cast neg_inj.mp hm
        simpa using hsub.tendsto_atTop_zero.norm
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds one_pos))
      obtain ⟨M', hM'⟩ := exists_nat_gt (|L * c₁| / (-(L * c₀)))
      let m := max M M'
      have hlt : ‖f (-(m : ℤ))‖ < 1 := hM m (le_max_left M M')
      rw [hf] at hlt
      have hm' : |L * c₁| / (-(L * c₀)) < m :=
        hM'.trans_le (by exact_mod_cast le_max_right M M')
      have hmul : |L * c₁| < -(L * c₀) * m := (div_lt_iff₀' (neg_pos.mpr hL)).mp hm'
      have hr_nn : 0 ≤ L * ((c₀ * (-(m : ℤ)) + c₁ : ℤ) : ℝ) := by
        have hcast : ((c₀ * (-(m : ℤ)) + c₁ : ℤ) : ℝ) = -((c₀ : ℝ) * m) + c₁ := by
          push_cast; ring
        rw [hcast, mul_add]
        have hneg_abs : -(L * c₁) ≤ |L * c₁| := neg_le_abs _
        linarith [show L * -((c₀ : ℝ) * m) = -(L * c₀) * m by ring]
      have h1 := one_le_norm_rtGenSeq_of_nonneg hn ha hb hab x (c₀ * (-(m : ℤ)) + c₁) hr_nn
      linarith
    · have ht : Filter.Tendsto (fun m : ℕ ↦ ‖f (m : ℤ)‖) Filter.atTop (nhds 0) := by
        have hsub : Summable fun m : ℕ ↦ f (m : ℤ) := hs.comp_injective Nat.cast_injective
        simpa using hsub.tendsto_atTop_zero.norm
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds one_pos))
      obtain ⟨M', hM'⟩ := exists_nat_gt (|L * c₁| / (L * c₀))
      let m := max M M'
      have hlt : ‖f (m : ℤ)‖ < 1 := hM m (le_max_left M M')
      rw [hf] at hlt
      have hm' : |L * c₁| / (L * c₀) < m :=
        hM'.trans_le (by exact_mod_cast le_max_right M M')
      have hmul : |L * c₁| < (L * c₀) * m := (div_lt_iff₀' hL).mp hm'
      have hr_nn : 0 ≤ L * ((c₀ * (m : ℤ) + c₁ : ℤ) : ℝ) := by
        have hcast : ((c₀ * (m : ℤ) + c₁ : ℤ) : ℝ) = (c₀ : ℝ) * m + c₁ := by
          push_cast; ring
        rw [hcast, mul_add]
        have hneg_abs : -(L * c₁) ≤ |L * c₁| := neg_le_abs _
        linarith [show L * ((c₀ : ℝ) * m) = (L * c₀) * m by ring]
      have h1 := one_le_norm_rtGenSeq_of_nonneg hn ha hb hab x (c₀ * (m : ℤ) + c₁) hr_nn
      linarith

private lemma tsum_pair_affine_eq_zero_of_one_le {n : ℕ} (hn : 0 < n) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : 1 ≤ ‖a * b‖) (x : ℂ) (k : ℤ) (j : Fin n) :
    (∑' m : ℤ, (rtGenSeq n a b x (m * n + (j : ℕ)) +
        (-1 : ℂ) ^ k * rtGenSeq n a b x (m * n - (j : ℕ)))) = 0 := by
  let F : ℤ → ℂ := fun m ↦
    rtGenSeq n a b x (m * n + (j : ℕ)) + (-1 : ℂ) ^ k * rtGenSeq n a b x (m * n - (j : ℕ))
  change (∑' m : ℤ, F m) = 0
  by_cases hs : Summable F
  swap
  · exact tsum_eq_zero_of_not_summable hs
  set L : ℝ := rtGenSeqLinear n a b x
  let w : ℂ := Complex.exp ((2 * ((j : ℕ) : ℂ) / n) * (Complex.log a + Complex.log b))
  let u : ℂ :=
    Complex.exp
      ((((((j : ℕ) : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ)) * (Complex.log a - Complex.log b) +
        2 * Real.pi * Complex.I * (2 * ((j : ℕ) : ℂ) / n) * x)
  have hratio (m : ℤ) :
      rtGenSeq n a b x (m * n + (j : ℕ)) = u * w ^ m * rtGenSeq n a b x (m * n - (j : ℕ)) := by
    rw [rtGenSeq_eq_exp_of_ne_zero ha hb x (m * n + (j : ℕ)),
      rtGenSeq_eq_exp_of_ne_zero ha hb x (m * n - (j : ℕ))]
    dsimp [u, w]
    rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
    have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hA :
        (((m * n + (j : ℕ) : ℤ) : ℝ) * ((m * n + (j : ℕ) : ℤ) + 1) / (2 * (n : ℝ) ^ 2)) =
          ((2 * ((j : ℕ) : ℝ) / n) * m + ((j : ℕ) : ℝ) / (n : ℝ) ^ 2) +
            ((m * n - (j : ℕ) : ℤ) : ℝ) * ((m * n - (j : ℕ) : ℤ) + 1) / (2 * (n : ℝ) ^ 2) := by
      push_cast; field_simp [hn_r]; ring
    have hB :
        (((m * n + (j : ℕ) : ℤ) : ℝ) * ((m * n + (j : ℕ) : ℤ) - 1) / (2 * (n : ℝ) ^ 2)) =
          ((2 * ((j : ℕ) : ℝ) / n) * m - ((j : ℕ) : ℝ) / (n : ℝ) ^ 2) +
            ((m * n - (j : ℕ) : ℤ) : ℝ) * ((m * n - (j : ℕ) : ℤ) - 1) / (2 * (n : ℝ) ^ 2) := by
      push_cast; field_simp [hn_r]; ring
    have hX :
        (((m * n + (j : ℕ) : ℤ) : ℂ) / n) =
          (2 * ((j : ℕ) : ℂ) / n) + (((m * n - (j : ℕ) : ℤ) : ℂ) / n) := by
      push_cast; field_simp [hn_c]; ring
    congr 1
    rw [hA, hB, hX]
    push_cast
    ring
  have hfac (m : ℤ) :
      F m = (u * w ^ m + (-1 : ℂ) ^ k) * rtGenSeq n a b x (m * n - (j : ℕ)) := by
    dsimp only [F]
    rw [hratio m]; ring
  have hc : ((-1 : ℂ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
  have huw : w = 1 ∧ u + (-1 : ℂ) ^ k = 0 := by
    rcases le_or_gt 0 L with hL | hL
    · have ht : Filter.Tendsto (fun m : ℕ ↦ u * w ^ m + (-1 : ℂ) ^ k) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have ht0 : Filter.Tendsto (fun m : ℕ ↦ ‖F (m : ℤ)‖) Filter.atTop (nhds 0) := by
          have hn0 := (hs.comp_injective Nat.cast_injective).tendsto_atTop_zero.norm
          rwa [norm_zero] at hn0
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht0
        rw [Filter.eventually_atTop]
        refine ⟨1, fun m hm ↦ ?_⟩
        have hr_nn : 0 ≤ L * ((((m : ℤ) * n - (j : ℕ) : ℤ) : ℝ)) := by
          refine mul_nonneg hL ?_
          have hj_lt : (j : ℤ) < n := Int.ofNat_lt.mpr j.isLt
          have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
          exact_mod_cast (by nlinarith : (0 : ℤ) ≤ (m : ℤ) * n - (j : ℕ))
        have h1 := one_le_norm_rtGenSeq_of_nonneg hn ha hb hab x ((m : ℤ) * n - (j : ℕ)) hr_nn
        have hfacm := hfac (m : ℤ)
        rw [zpow_natCast] at hfacm
        rw [hfacm, norm_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) h1
      exact const_add_mul_zpow_eq_zero_of_tendsto hc ht
    · have ht : Filter.Tendsto (fun m : ℕ ↦ u * (w⁻¹) ^ m + (-1 : ℂ) ^ k)
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have ht0 : Filter.Tendsto (fun m : ℕ ↦ ‖F (-(m : ℤ))‖) Filter.atTop (nhds 0) := by
          have hsub : Summable fun m : ℕ ↦ F (-(m : ℤ)) :=
            hs.comp_injective fun m₁ m₂ hm ↦ by exact_mod_cast neg_inj.mp hm
          have hn0 := hsub.tendsto_atTop_zero.norm
          rwa [norm_zero] at hn0
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht0
        rw [Filter.eventually_atTop]
        refine ⟨0, fun m _ ↦ ?_⟩
        have hr_nn : 0 ≤ L * ((((-(m : ℤ)) * n - (j : ℕ) : ℤ) : ℝ)) := by
          refine mul_nonneg_of_nonpos_of_nonpos hL.le ?_
          exact_mod_cast (by nlinarith : ((-(m : ℤ)) * n - (j : ℕ) : ℤ) ≤ 0)
        have h1 := one_le_norm_rtGenSeq_of_nonneg hn ha hb hab x ((-(m : ℤ)) * n - (j : ℕ)) hr_nn
        have hfacm := hfac (-(m : ℤ))
        rw [zpow_neg, zpow_natCast, ← inv_pow] at hfacm
        rw [hfacm, norm_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) h1
      obtain ⟨hwinv, hu⟩ := const_add_mul_zpow_eq_zero_of_tendsto hc ht
      exact ⟨inv_eq_one.mp hwinv, hu⟩
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  rw [hfac m, huw.1, one_zpow, mul_one, huw.2, zero_mul]

private lemma tsum_matveev_dual_eq_zero_of_one_le {n : ℕ} (hn : 0 < n) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : 1 ≤ ‖a * b‖) (x : ℂ) (k : ℤ) (j : Fin n) :
    (∑' m : ℤ, ((-Complex.I) ^ k * rtGenSeq n a b x m + Complex.I ^ k * rtGenSeq n a b x (-m)) *
        Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n)) = 0 := by
  let F : ℤ → ℂ := fun m ↦
    ((-Complex.I) ^ k * rtGenSeq n a b x m + Complex.I ^ k * rtGenSeq n a b x (-m)) *
      Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n)
  change (∑' m : ℤ, F m) = 0
  by_cases hs : Summable F
  swap
  · exact tsum_eq_zero_of_not_summable hs
  set L : ℝ := rtGenSeqLinear n a b x
  let w : ℂ :=
    Complex.exp
      ((1 / (n : ℂ) ^ 2) * (Complex.log a - Complex.log b) + 4 * Real.pi * Complex.I * x / n)
  have hratio (m : ℤ) : rtGenSeq n a b x m = w ^ m * rtGenSeq n a b x (-m) := by
    rw [rtGenSeq_eq_exp_of_ne_zero ha hb x m, rtGenSeq_eq_exp_of_ne_zero ha hb x (-m)]
    dsimp [w]
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hA :
        ((m : ℝ) * (m + 1) / (2 * (n : ℝ) ^ 2)) =
          (m : ℝ) * (1 / (n : ℝ) ^ 2) + ((-m : ℤ) : ℝ) * ((-m : ℤ) + 1) / (2 * (n : ℝ) ^ 2) := by
      push_cast; field_simp [hn_r]; ring
    have hB :
        ((m : ℝ) * (m - 1) / (2 * (n : ℝ) ^ 2)) =
          -(m : ℝ) * (1 / (n : ℝ) ^ 2) + ((-m : ℤ) : ℝ) * ((-m : ℤ) - 1) / (2 * (n : ℝ) ^ 2) := by
      push_cast; field_simp [hn_r]; ring
    have hX : ((m : ℂ) / n) = 2 * ((m : ℂ) / n) + ((-m : ℤ) : ℂ) / n := by
      push_cast; field_simp [hn_c]; ring
    congr 1
    rw [hA, hB, hX]
    push_cast
    ring
  have hnegI_eq : (-Complex.I) ^ k = Complex.I ^ k * (-1 : ℂ) ^ k := by
    rw [← mul_zpow, mul_neg_one]
  have hfac (m : ℤ) :
      (-Complex.I) ^ k * rtGenSeq n a b x m + Complex.I ^ k * rtGenSeq n a b x (-m) =
        Complex.I ^ k * (((-1 : ℂ) ^ k * w ^ m + 1) * rtGenSeq n a b x (-m)) := by
    rw [hratio m, hnegI_eq]; ring
  have hexp_norm (m : ℤ) :
      ‖Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n)‖ = 1 := by
    have hcoe :
        2 * Real.pi * Complex.I * m * (j : ℕ) / n =
          (((2 * Real.pi * m * (j : ℕ) / n : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hcoe, Complex.norm_exp_ofReal_mul_I]
  have hc : (1 : ℂ) ≠ 0 := one_ne_zero
  have huw : w = 1 ∧ (-1 : ℂ) ^ k + 1 = 0 := by
    rcases le_or_gt L 0 with hL | hL
    · have ht : Filter.Tendsto (fun m : ℕ ↦ (-1 : ℂ) ^ k * w ^ m + 1)
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have ht0 : Filter.Tendsto (fun m : ℕ ↦ ‖F (m : ℤ)‖) Filter.atTop (nhds 0) := by
          have hn0 := (hs.comp_injective Nat.cast_injective).tendsto_atTop_zero.norm
          rwa [norm_zero] at hn0
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht0
        rw [Filter.eventually_atTop]
        refine ⟨0, fun m _ ↦ ?_⟩
        have hr_nn : 0 ≤ L * ((-(m : ℤ) : ℤ) : ℝ) := by
          refine mul_nonneg_of_nonpos_of_nonpos hL ?_
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 := one_le_norm_rtGenSeq_of_nonneg hn ha hb hab x (-(m : ℤ)) hr_nn
        have hfacm := hfac (m : ℤ)
        rw [zpow_natCast] at hfacm
        dsimp only [F]
        rw [norm_mul, hexp_norm, mul_one, hfacm, norm_mul, norm_mul, norm_zpow, Complex.norm_I,
          one_zpow, one_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) h1
      exact const_add_mul_zpow_eq_zero_of_tendsto hc ht
    · have ht : Filter.Tendsto (fun m : ℕ ↦ (-1 : ℂ) ^ k * (w⁻¹) ^ m + 1)
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have ht0 : Filter.Tendsto (fun m : ℕ ↦ ‖F (-(m : ℤ))‖) Filter.atTop (nhds 0) := by
          have hsub : Summable fun m : ℕ ↦ F (-(m : ℤ)) :=
            hs.comp_injective fun m₁ m₂ hm ↦ by exact_mod_cast neg_inj.mp hm
          have hn0 := hsub.tendsto_atTop_zero.norm
          rwa [norm_zero] at hn0
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht0
        rw [Filter.eventually_atTop]
        refine ⟨0, fun m _ ↦ ?_⟩
        have hr_nn : 0 ≤ L * ((-(-(m : ℤ)) : ℤ) : ℝ) := by
          refine mul_nonneg hL.le ?_
          push_cast; rw [neg_neg]; exact Nat.cast_nonneg m
        have h1 := one_le_norm_rtGenSeq_of_nonneg hn ha hb hab x (-(-(m : ℤ))) hr_nn
        have hfacm := hfac (-(m : ℤ))
        rw [zpow_neg, zpow_natCast, ← inv_pow] at hfacm
        dsimp only [F]
        rw [norm_mul, hexp_norm, mul_one, hfacm, norm_mul, norm_mul, norm_zpow, Complex.norm_I,
          one_zpow, one_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) h1
      obtain ⟨hwinv, hu⟩ := const_add_mul_zpow_eq_zero_of_tendsto hc ht
      exact ⟨inv_eq_one.mp hwinv, hu⟩
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  dsimp only [F]
  rw [hfac m, huw.1, one_zpow, mul_one, huw.2, zero_mul, mul_zero, zero_mul]

/-- Exact identification between `ramanujanThetaVec n a b x k` and
`matveevVec n (rtGenSeq n a b x) k` for all `0 < n`, `a b x : ℂ`, and `k : ℤ`. -/
theorem ramanujanThetaVec_eq_matveevVec {n : ℕ} (hn : 0 < n) (a b x : ℂ) (k : ℤ) :
    ramanujanThetaVec n a b x k = matveevVec n (rtGenSeq n a b x) k := by
  ext j
  rw [ramanujanThetaVec_apply, matveevVec_apply]
  have h1 :
      ramanujanThetaChar (((j : ℕ) : ℝ) / n) 0 n a b x =
        ∑' m : ℤ, rtGenSeq n a b x (m * n + (j : ℕ)) := by
    simpa using ramanujanThetaChar_div_eq_tsum_rtGenSeq hn a b x (j : ℕ)
  have h2 :
      ramanujanThetaChar (-((j : ℕ) : ℝ) / n) 0 n a b x =
        ∑' m : ℤ, rtGenSeq n a b x (m * n - (j : ℕ)) := by
    have h := ramanujanThetaChar_div_eq_tsum_rtGenSeq hn a b x (-(j : ℕ))
    simpa [Int.cast_neg, neg_div, sub_eq_add_neg] using h
  have h3 :
      ramanujanThetaChar 0 (((j : ℕ) : ℝ) / n) 1
          (a ^ (1 / (n : ℂ) ^ 2)) (b ^ (1 / (n : ℂ) ^ 2)) (x / n) =
        ∑' m : ℤ, rtGenSeq n a b x m *
          Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n) := by
    rw [ramanujanThetaChar_zero_div_eq_tsum_rtGenSeq hn a b x (((j : ℕ) : ℝ) / n)]
    refine tsum_congr fun m ↦ ?_
    congr 2; push_cast; ring
  have h4 :
      ramanujanThetaChar 0 (-((j : ℕ) : ℝ) / n) 1
          (a ^ (1 / (n : ℂ) ^ 2)) (b ^ (1 / (n : ℂ) ^ 2)) (x / n) =
        ∑' m : ℤ, rtGenSeq n a b x (-m) *
          Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n) := by
    rw [ramanujanThetaChar_zero_div_eq_tsum_rtGenSeq hn a b x (-((j : ℕ) : ℝ) / n),
      ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply]
    congr 2; push_cast; ring
  rw [h1, h2, h3, h4, neg_I_zpow_three_mul]
  have hexp_norm (m : ℤ) :
      ‖Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n)‖ = 1 := by
    have hcoe :
        2 * Real.pi * Complex.I * m * (j : ℕ) / n =
          (((2 * Real.pi * m * (j : ℕ) / n : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hcoe, Complex.norm_exp_ofReal_mul_I]
  by_cases hg : Summable fun m : ℤ ↦ ‖rtGenSeq n a b x m‖
  · have hs1 : Summable fun m : ℤ ↦ rtGenSeq n a b x (m * n + (j : ℕ)) :=
      summable_comp_affine_int hg hn (j : ℕ)
    have hs2 : Summable fun m : ℤ ↦ (-1 : ℂ) ^ k * rtGenSeq n a b x (m * n - (j : ℕ)) :=
      (summable_comp_affine_int hg hn (-(j : ℕ))).mul_left _
    have hs3' : Summable fun m : ℤ ↦
        rtGenSeq n a b x m * Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n) :=
      Summable.of_norm_bounded hg fun m ↦ by rw [norm_mul, hexp_norm, mul_one]
    have hs4' : Summable fun m : ℤ ↦
        rtGenSeq n a b x (-m) * Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n) :=
      Summable.of_norm_bounded (hg.comp_injective neg_injective) fun m ↦ by
        rw [norm_mul, hexp_norm, mul_one]; exact le_rfl
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2,
      ← (hs3'.mul_left _).tsum_add (hs4'.mul_left _)]
    congr 1
    · congr 1
      refine tsum_congr fun m ↦ ?_
      ring
  · have ha : a ≠ 0 := fun ha0 ↦ hg (summable_norm_rtGenSeq hn (by simp [ha0]) x)
    have hb : b ≠ 0 := fun hb0 ↦ hg (summable_norm_rtGenSeq hn (by simp [hb0]) x)
    have hab : 1 ≤ ‖a * b‖ := by by_contra! hlt; exact hg (summable_norm_rtGenSeq hn hlt x)
    have hn_z : (n : ℤ) ≠ 0 := by positivity
    have hns1 : ¬ Summable fun m : ℤ ↦ rtGenSeq n a b x (m * n + (j : ℕ)) :=
      not_summable_of_norm_eq_rtGenSeq hn ha hb hab x (n : ℤ) (j : ℕ) hn_z
        fun m ↦ by simp [mul_comm (n : ℤ)]
    have hns2 : ¬ Summable fun m : ℤ ↦ rtGenSeq n a b x (m * n - (j : ℕ)) :=
      not_summable_of_norm_eq_rtGenSeq hn ha hb hab x (n : ℤ) (-(j : ℕ)) hn_z
        fun m ↦ by simp [mul_comm (n : ℤ), sub_eq_add_neg]
    have hns3 : ¬ Summable fun m : ℤ ↦
        rtGenSeq n a b x m * Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n) :=
      not_summable_of_norm_eq_rtGenSeq hn ha hb hab x 1 0 one_ne_zero
        fun m ↦ by rw [norm_mul, hexp_norm, mul_one, one_mul, add_zero]
    have hns4 : ¬ Summable fun m : ℤ ↦
        rtGenSeq n a b x (-m) * Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n) :=
      not_summable_of_norm_eq_rtGenSeq hn ha hb hab x (-1) 0 (by decide)
        fun m ↦ by rw [norm_mul, hexp_norm, mul_one, neg_one_mul, add_zero]
    rw [tsum_eq_zero_of_not_summable hns1, tsum_eq_zero_of_not_summable hns2,
      tsum_eq_zero_of_not_summable hns3, tsum_eq_zero_of_not_summable hns4,
      tsum_pair_affine_eq_zero_of_one_le hn ha hb hab x k j,
      tsum_matveev_dual_eq_zero_of_one_le hn ha hb hab x k j]
    ring

/-- For `0 < n`, `‖a * b‖ < 1`, `x : ℂ`, and `k : ℤ`, `ramanujanThetaVec n a b x k` is an
eigenvector of `dftMatrix n` with eigenvalue `i ^ k`. -/
theorem dft_eigenvector_ramanujanThetaChar {n : ℕ} (hn : 0 < n) {a b : ℂ} (hab : ‖a * b‖ < 1)
    (x : ℂ) (k : ℤ) :
    dftMatrix n *ᵥ ramanujanThetaVec n a b x k = Complex.I ^ k • ramanujanThetaVec n a b x k := by
  rw [ramanujanThetaVec_eq_matveevVec hn a b x k]
  exact matveev_dft_eigenvector hn (summable_norm_rtGenSeq hn hab x) k

/-- Non-vacuity witness at `n = 2, a = 1 / 2, b = 1 / 2, x = 0, k = 0`:
`ramanujanThetaVec 2 (1 / 2) (1 / 2) 0 0` is nonzero and fixed by `dftMatrix 2`. -/
theorem ramanujanThetaVec_two_ne_zero :
    ramanujanThetaVec 2 (1 / 2) (1 / 2) 0 0 ≠ 0 ∧
      dftMatrix 2 *ᵥ ramanujanThetaVec 2 (1 / 2) (1 / 2) 0 0 =
        ramanujanThetaVec 2 (1 / 2) (1 / 2) 0 0 := by
  have hab : ‖(1 / 2 : ℂ) * (1 / 2)‖ < 1 := by norm_num
  have heig : dftMatrix 2 *ᵥ ramanujanThetaVec 2 (1 / 2) (1 / 2) 0 0 =
      ramanujanThetaVec 2 (1 / 2) (1 / 2) 0 0 := by
    simpa using dft_eigenvector_ramanujanThetaChar (by decide : 0 < 2) hab 0 0
  let g : ℤ → ℂ := rtGenSeq 2 (1 / 2) (1 / 2) 0
  have hg_norm : Summable fun m : ℤ ↦ ‖g m‖ :=
    summable_norm_rtGenSeq (by decide : 0 < 2) hab 0
  have hg_re (m : ℤ) :
      g m = ((Real.exp (Real.log (1 / 2 : ℝ) * ((m : ℝ) ^ 2 / 4)) : ℝ) : ℂ) := by
    dsimp [g, rtGenSeq]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
    have hexp_eq :
        (Real.log (1 / 2 : ℝ) : ℂ) * (((m : ℝ) * (m + 1) / (2 * (2 : ℝ) ^ 2) : ℝ) : ℂ) +
            (Real.log (1 / 2 : ℝ) : ℂ) * (((m : ℝ) * (m - 1) / (2 * (2 : ℝ) ^ 2) : ℝ) : ℂ) =
          (((Real.log (1 / 2 : ℝ) * ((m : ℝ) ^ 2 / 4) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [mul_zero, Complex.exp_zero, mul_one, Complex.cpow_def_of_ne_zero hhalf_ne,
      Complex.cpow_def_of_ne_zero hhalf_ne, ← Complex.exp_add, hhalf,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2), hexp_eq, ← Complex.ofReal_exp]
  have hg_re_pos (m : ℤ) : 0 < (g m).re := by
    rw [hg_re m, Complex.ofReal_re]
    exact Real.exp_pos _
  have hg_zero : g 0 = 1 := by rw [hg_re 0]; simp
  have hre_pos : 0 < (ramanujanThetaVec 2 (1 / 2) (1 / 2) 0 0 0).re := by
    rw [ramanujanThetaVec_eq_matveevVec (by decide : 0 < 2) (1 / 2) (1 / 2) 0 0, matveevVec_apply]
    have hg_sum : Summable g := hg_norm.of_norm
    have hsum1 : Summable fun m : ℤ ↦ g (m * 2) + g (m * 2) := by
      have hs := summable_comp_affine_int hg_norm (by decide : 0 < 2) 0
      simpa using hs.add hs
    have hsum2 : Summable fun m : ℤ ↦ g m + g (-m) :=
      hg_sum.add (hg_sum.comp_injective neg_injective)
    have h1_nonneg : 0 ≤ (∑' m : ℤ, (g (m * 2) + g (m * 2))).re := by
      rw [Complex.re_tsum hsum1]
      exact tsum_nonneg fun m ↦ by rw [Complex.add_re]; linarith [hg_re_pos (m * 2)]
    have h2_pos : 0 < (∑' m : ℤ, (g m + g (-m))).re := by
      rw [Complex.re_tsum hsum2]
      have h0_lt : 0 < (g 0 + g (-0)).re := by rw [neg_zero, hg_zero]; norm_num
      have hsum2_re : Summable fun m : ℤ ↦ (g m + g (-m)).re := Complex.reCLM.summable hsum2
      have hle := hsum2_re.le_tsum 0 fun m _ ↦ by
        rw [Complex.add_re]; linarith [hg_re_pos m, hg_re_pos (-m)]
      exact lt_of_lt_of_le h0_lt hle
    have hsqrt_pos : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
    have hval :
        (matveevVec 2 g 0 0).re =
          (∑' m : ℤ, (g (m * 2) + g (m * 2))).re +
            (1 / Real.sqrt 2 : ℝ) * (∑' m : ℤ, (g m + g (-m))).re := by
      rw [matveevVec_apply]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, add_zero, sub_zero,
        zpow_zero, one_mul, mul_zero, zero_div, Complex.exp_zero, mul_one]
      rw [Complex.add_re]
      congr 1
      have hcoef : (1 / (Real.sqrt (2 : ℕ) : ℂ)) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [hcoef, Complex.re_ofReal_mul]
    rw [← matveevVec_apply, hval]
    exact add_pos_of_nonneg_of_pos h1_nonneg (mul_pos hsqrt_pos h2_pos)
  have hne : ramanujanThetaVec 2 (1 / 2) (1 / 2) 0 0 ≠ 0 := by
    intro h0
    have h0' : (ramanujanThetaVec 2 (1 / 2) (1 / 2) 0 0 0).re = 0 := by rw [h0]; rfl
    linarith
  exact ⟨hne, heig⟩

end Papers.arxiv_2301_08879
