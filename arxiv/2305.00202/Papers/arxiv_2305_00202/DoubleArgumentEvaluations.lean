module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "The resolvent kernel on the discrete circle and twisted cosecant sums",
   arXiv:2305.00202, https://arxiv.org/abs/2305.00202, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128454. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2305_00202.DoubleArgumentSums

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Papers.arxiv_2305_00202.ResolventKernel

/-!
# Unshifted Double-Argument Sums, Cubic-Root Evaluations, and Even-Power Reductions

Formalizes Section 5 unshifted double-argument cosecant/sine series (`lines 898–935`),
Section 1 and Section 5 cubic-root secant evaluations (`lines 366–385`, `937–945`), and the
Section 5 even-power reduction remark (`lines 947–958`) of Jorgenson–Karlsson–Smajlović
(`arXiv:2305.00202`).

## Main declarations

* `not_cos_two_mul_div_ne_zero_of_single_exclusion`, `doubleSineSeries_eq`,
  `doubleSineSeries_sub_pole_of_odd`, `doubleSineSeries_sub_pole_of_even`,
  `doubleCosecGenRatUntwisted_eq_spectral`, `not_doubleCosecGenRatUntwisted_literal`,
  `hasSum_doubleCosecGenRatUntwisted`, `summable_norm_doubleCosecGenRatUntwisted`,
  `analyticAt_doubleCosecGenRatUntwisted_ext_zero`, `tendsto_doubleCosecGenRatUntwisted_zero`,
  `tendstoUniformlyOn_doubleCosecGenRatUntwisted`, `meromorphic_doubleCosecGenRatUntwisted`.
* `sum_sec_half_shift_third_root`, `not_sum_sec_half_shift_third_root_conj`,
  `sum_sec_double_third_root_two_odd`, `sum_sec_double_third_root_odd`,
  `sum_sec_sq_double_third_root_two_odd`, `sum_sec_sq_double_third_root_odd`,
  `not_sum_sec_sq_double_third_root_all`, `doubleArgCosecSum_two_mul_even_exp`,
  `doubleArgSecSum_two_mul_even_exp`, `not_doubleArgCosecSum_two_mul_eq_same_r`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00202

noncomputable section

open Filter Metric
open scoped Polynomial Topology

/-! ### Private algebraic, analytic, and geometric-series helpers -/

private lemma int_cast_ne_half (k : ℤ) : (k : ℝ) ≠ 1 / 2 := fun hk ↦ by
  have h2 : (2 * k : ℤ) = 1 := by
    exact_mod_cast show ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by push_cast; linarith
  omega

private lemma int_cast_ne_neg_half (k : ℤ) : (k : ℝ) ≠ -(1 / 2 : ℝ) := fun hk ↦ by
  have h2 : (2 * k : ℤ) = -1 := by
    exact_mod_cast show ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) by push_cast; linarith
  omega

private lemma norm_cexp_two_pi_I_mul_div (r : ℤ) (j m : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ) =
      ((2 * Real.pi * (r : ℝ) * (j : ℝ) / m : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma hasSum_inv_sub_geom {a z : ℂ} (ha : a ≠ 0) (hz : ‖z‖ < ‖a‖) :
    HasSum (fun n : ℕ ↦ (a⁻¹) ^ (n + 1) * z ^ n) (1 / (a - z)) := by
  have hnorm : ‖z / a‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr ha)]; exact hz
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left a⁻¹
  have hterm : (fun n : ℕ ↦ a⁻¹ * (z / a) ^ n) = fun n : ℕ ↦ (a⁻¹) ^ (n + 1) * z ^ n := by
    ext n; rw [div_pow, inv_pow, pow_succ']; ring
  have hlim : a⁻¹ * (1 - z / a)⁻¹ = 1 / (a - z) := by
    have haz : a - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; exact lt_irrefl _ hz
    field_simp [ha, haz]
  rwa [hterm, hlim] at hgeom

private lemma summable_norm_geom_bound {c : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ < δ)
    (hbound : ∀ n : ℕ, ‖c n‖ ≤ (δ⁻¹) ^ (n + 1)) : Summable (fun n : ℕ ↦ ‖c n * z ^ n‖) :=
  ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hδ.le)
    ((div_lt_one hδ).mpr hz)).mul_left δ⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul, norm_pow]
      calc ‖c n‖ * ‖z‖ ^ n ≤ (δ⁻¹) ^ (n + 1) * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (norm_nonneg z) n)
        _ = δ⁻¹ * (‖z‖ / δ) ^ n := by rw [pow_succ', div_eq_mul_inv, mul_pow]; ring

private lemma tendstoUniformlyOn_geom_series {f : ℂ → ℂ} {c : ℕ → ℂ} {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ0 : 0 ≤ ρ) (hρδ : ρ < δ) (hbound : ∀ n : ℕ, ‖c n‖ ≤ (δ⁻¹) ^ (n + 1))
    (hsum : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    TendstoUniformlyOn (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ n) f atTop
      (Metric.closedBall (0 : ℂ) ρ) :=
  (tendstoUniformlyOn_tsum_nat
    ((summable_geometric_of_lt_one (div_nonneg hρ0 hδ.le) ((div_lt_one hδ).mpr hρδ)).mul_left δ⁻¹)
    fun n z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz; rw [norm_mul, norm_pow]
      calc ‖c n‖ * ‖z‖ ^ n ≤ (δ⁻¹) ^ (n + 1) * ρ ^ n :=
            mul_le_mul (hbound n) (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity)
              (by positivity)
        _ = δ⁻¹ * (ρ / δ) ^ n := by rw [pow_succ', div_eq_mul_inv, mul_pow]; ring).congr_right
    fun z hz ↦ (hsum z hz).tsum_eq

private lemma norm_inv_pow_mul_cexp_sum_le {m : ℕ} (hm : 1 ≤ m) (S : Finset ℕ)
    (hS : S.card ≤ m) (g : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hg : ∀ j ∈ S, δ ≤ |g j|)
    (r : ℤ) (n : ℕ) :
    ‖(m : ℂ)⁻¹ * ∑ j ∈ S, (((g j)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))‖ ≤
      (δ⁻¹) ^ (n + 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcard : (S.card : ℝ) ≤ m := by exact_mod_cast hS
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (m : ℝ)⁻¹ * ‖∑ j ∈ S, (((g j)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))‖
      ≤ (m : ℝ)⁻¹ * ∑ j ∈ S, ‖(((g j)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (m : ℝ)⁻¹ * ∑ _j ∈ S, (δ⁻¹) ^ (n + 1) := by
        gcongr with j hj
        rw [norm_mul, norm_cexp_two_pi_I_mul_div, mul_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_inv]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (inv_anti₀ hδ (hg j hj)) (n + 1)
    _ = ((S.card : ℝ) / m) * (δ⁻¹) ^ (n + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
    _ ≤ 1 * (δ⁻¹) ^ (n + 1) := by gcongr; exact (div_le_one hm0).mpr hcard
    _ = (δ⁻¹) ^ (n + 1) := one_mul _

private lemma norm_untwistedDoubleArgCosecSum_le_pow {m : ℕ} (hm : 1 ≤ m) (r : ℤ)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : ∀ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m),
      δ ≤ |Real.sin (2 * (j : ℝ) * Real.pi / m)|) (n : ℕ) :
    ‖(-1 : ℂ) ^ n * untwistedDoubleArgCosecSum m r (n + 1)‖ ≤ (δ⁻¹) ^ (n + 1) := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, untwistedDoubleArgCosecSum_def]
  exact norm_inv_pow_mul_cexp_sum_le hm _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((Nat.card_Ico 1 m).le.trans (Nat.sub_le m 1))) _ hδ hδ_le r n


/-! ### Section 5 (Lines 898–935): Unshifted Double-Argument Cosine/Sine & Cosecant Corollary -/

section DoubleSineUntwisted

/-- **Erratum (`line 180`)**: excluding only `j = m / 4` when `4 ∣ m` (`m > 1`) misses
`j = 3 m / 4`, witnessed at `m = 4, j = 3`. -/
theorem not_cos_two_mul_div_ne_zero_of_single_exclusion :
    ¬ (∀ m : ℕ, 1 < m → 4 ∣ m → ∀ j ∈ Finset.range m, 4 * j ≠ m →
      Real.cos (2 * (j : ℝ) * Real.pi / m) ≠ 0) := by
  intro h
  apply h 4 (by norm_num) ⟨1, by norm_num⟩ 3 (Finset.mem_range.mpr (by norm_num)) (by norm_num)
  rw [show 2 * ((3 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi + Real.pi / 2 by push_cast; ring,
    Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]

private lemma cos_two_mul_add_div_four_eq_neg_sin {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    Real.cos (2 * ((j : ℝ) + (m : ℝ) / 4) * Real.pi / m) =
      -Real.sin (2 * (j : ℝ) * Real.pi / m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show 2 * ((j : ℝ) + (m : ℝ) / 4) * Real.pi / m = 2 * (j : ℝ) * Real.pi / m + Real.pi / 2 by
      field_simp [hm0]; ring, Real.cos_add_pi_div_two]

private lemma resolventRat_quarter_eq_doubleSine {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (z : ℂ) :
    resolventRat m r ((m : ℝ) / 4) (z - 1) =
      Complex.exp (-Complex.I * Real.pi * (remMod m r : ℂ) / 2) *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval z +
            Complex.exp (Complex.I * Real.pi * (m : ℂ) / 2) *
              (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval z) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z - Complex.cos ((m : ℂ) * Real.pi / 2))) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [resolventRat_def, sub_add_cancel]
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / 4 : ℝ) : ℂ) * (remMod m r : ℂ) /
      (m : ℂ) = -Complex.I * Real.pi * (remMod m r : ℂ) / 2 by push_cast; field_simp [hm0]; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / 4 : ℝ) : ℂ) =
      Complex.I * Real.pi * (m : ℂ) / 2 by push_cast; ring,
    show 2 * (Real.pi : ℂ) * (((m : ℝ) / 4 : ℝ) : ℂ) = (m : ℂ) * Real.pi / 2 by push_cast; ring]

/-- **Unshifted double-argument sine rational identity** (`\label{eq:double_sine_series}`,
line 899): for `1 ≤ m`, `r : ℤ`, and `z : ℂ` with `T_m(z) - cos (m π / 2) ≠ 0`. -/
theorem doubleSineSeries_eq {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {z : ℂ}
    (hz : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z - Complex.cos ((m : ℂ) * Real.pi / 2) ≠ 0) :
    (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) /
          (z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ)) =
      Complex.exp (-Complex.I * Real.pi * (remMod m r : ℂ) / 2) *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval z +
            Complex.exp (Complex.I * Real.pi * (m : ℂ) / 2) *
              (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval z) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z - Complex.cos ((m : ℂ) * Real.pi / 2))) := by
  have hz_cos : ∀ j ∈ Finset.range m,
      z ≠ (Real.cos (2 * ((j : ℝ) + (m : ℝ) / 4) * Real.pi / m) : ℂ) := fun j hj hEq ↦ hz <| by
    rw [show (m : ℂ) * Real.pi / 2 = 2 * Real.pi * (((m : ℝ) / 4 : ℝ) : ℂ) by push_cast; ring]
    exact (doubleSecGenRat_den_eq_zero_iff hm ((m : ℝ) / 4) z).mpr ⟨j, hj, hEq⟩
  have hspec := doubleSecGenRat_eq_spectral hm r ((m : ℝ) / 4) hz_cos
  rw [doubleSecGenRat_def, resolventRat_quarter_eq_doubleSine hm r z] at hspec
  rw [hspec]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cos_two_mul_add_div_four_eq_neg_sin hm j, Complex.ofReal_neg, sub_neg_eq_add,
    show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ) by ring]

private lemma doubleSineSeries_den_ne_zero_of_odd {m : ℕ} (hm_odd : ¬ Even m) :
    Complex.cos ((m : ℂ) * Real.pi / 2) = 0 := by
  obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hm_odd
  rw [hq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    show (2 * (q : ℂ) + 1) * Real.pi / 2 = Real.pi / 2 + (q : ℂ) * Real.pi by ring,
    Complex.cos_add, Complex.cos_pi_div_two, zero_mul, zero_sub]
  have hsin_pi : Complex.sin ((q : ℂ) * Real.pi) = 0 := by
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (Real.sin_nat_mul_pi q); push_cast at h; exact h
  rw [hsin_pi, mul_zero, neg_zero]

private lemma doubleSineSeries_den_of_even {m : ℕ} (hm_even : Even m) :
    Complex.cos ((m : ℂ) * Real.pi / 2) = (-1 : ℂ) ^ (m / 2) := by
  obtain ⟨k, hk⟩ := hm_even
  rw [show m = 2 * k by omega, show (2 * k) / 2 = k by omega, Nat.cast_mul, Nat.cast_ofNat,
    show 2 * (k : ℂ) * Real.pi / 2 = (k : ℂ) * Real.pi by ring]
  have h := congrArg (Complex.ofReal : ℝ → ℂ) (Real.cos_nat_mul_pi k); push_cast at h; exact h

/-- Odd-`m` pole-subtracted version of `doubleSineSeries_eq` (`line 908`). -/
theorem doubleSineSeries_sub_pole_of_odd {m : ℕ} (hm : 1 ≤ m) (hm_odd : ¬ Even m) (r : ℤ)
    {z : ℂ} (hz : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z ≠ 0) :
    (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m,
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) /
          (z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ)) =
      Complex.exp (-Complex.I * Real.pi * (remMod m r : ℂ) / 2) *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval z +
            Complex.exp (Complex.I * Real.pi * (m : ℂ) / 2) *
              (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval z) /
          (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z) - 1 / ((m : ℂ) * z) := by
  have hcos0 := doubleSineSeries_den_ne_zero_of_odd hm_odd
  have hfull := doubleSineSeries_eq hm r (by rwa [hcos0, sub_zero] :
    (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z - Complex.cos ((m : ℂ) * Real.pi / 2) ≠ 0)
  rw [hcos0, sub_zero, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm] at hfull
  have h0 : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((0 : ℕ) : ℂ) / (m : ℂ)) /
      (z + (Real.sin (2 * ((0 : ℕ) : ℝ) * Real.pi / m) : ℂ)) = 1 / z := by simp
  rw [h0, mul_add] at hfull
  have h1 : (m : ℂ)⁻¹ * (1 / z) = 1 / ((m : ℂ) * z) := by ring
  linear_combination hfull - h1

/-- Even-`m` pole-subtracted version of `doubleSineSeries_eq` (`line 912`, repaired with
`(1 + (-1)^r) / (m * z)` in place of `2 / (m * z)`). -/
theorem doubleSineSeries_sub_pole_of_even {m : ℕ} (hm : 1 ≤ m) (hm_even : Even m) (r : ℤ)
    {z : ℂ} (hz : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z - (-1 : ℂ) ^ (m / 2) ≠ 0) :
    (m : ℂ)⁻¹ * ∑ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m),
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) /
          (z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ)) =
      Complex.exp (-Complex.I * Real.pi * (remMod m r : ℂ) / 2) *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval z +
            Complex.exp (Complex.I * Real.pi * (m : ℂ) / 2) *
              (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval z) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z - (-1 : ℂ) ^ (m / 2))) -
        (1 + (-1 : ℂ) ^ r) / ((m : ℂ) * z) := by
  have hcos_even := doubleSineSeries_den_of_even hm_even
  have hfull := doubleSineSeries_eq hm r (by rwa [hcos_even] :
    (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z - Complex.cos ((m : ℂ) * Real.pi / 2) ≠ 0)
  rw [hcos_even] at hfull; obtain ⟨k, hk⟩ := hm_even; have hm_eq : m = 2 * k := by omega
  have hsplit_ico : Finset.Ico 1 m = insert k ((Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m)) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]; omega
  have hk_not_mem : k ∉ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m) := fun hmem ↦
    (Finset.mem_filter.mp hmem).2 (by omega)
  let g : ℕ → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) /
    (z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ))
  have hg0 : g 0 = 1 / z := by simp [g]
  have hgk : g k = (-1 : ℂ) ^ r / z := by
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsin : Real.sin (2 * (k : ℝ) * Real.pi / m) = 0 := by
      rw [hm_eq]; push_cast
      rw [show 2 * (k : ℝ) * Real.pi / (2 * (k : ℝ)) = Real.pi by field_simp [hkR], Real.sin_pi]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (m : ℂ)) =
        (-1 : ℂ) ^ r := by
      rw [hm_eq]; push_cast
      rw [show 2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (2 * (k : ℂ)) =
          (r : ℂ) * (Real.pi * Complex.I) by field_simp [hkC],
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    dsimp only [g]; rw [hsin, Complex.ofReal_zero, add_zero, hexp]
  change (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, g j = _ at hfull
  have hsum_split : ∑ j ∈ Finset.range m, g j =
      g 0 + g k + ∑ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m), g j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
    conv_lhs => rw [show 0 + 1 = 1 by rfl, hsplit_ico, Finset.sum_insert hk_not_mem]
    ring
  rw [hsum_split, hg0, hgk, mul_add, mul_add] at hfull
  have hpoles : (m : ℂ)⁻¹ * (1 / z) + (m : ℂ)⁻¹ * ((-1 : ℂ) ^ r / z) =
      (1 + (-1 : ℂ) ^ r) / ((m : ℂ) * z) := by ring
  linear_combination hfull - hpoles

/-- Spectral partial-fraction identity for `doubleCosecGenRatUntwisted` (`lines 908, 912`). -/
theorem doubleCosecGenRatUntwisted_eq_spectral {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {z : ℂ}
    (hz_ne : z ≠ 0) (hz : ∀ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m),
      z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ) ≠ 0) :
    doubleCosecGenRatUntwisted m r z =
      (m : ℂ)⁻¹ * ∑ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m),
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) /
          (z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z -
      Complex.cos ((m : ℂ) * Real.pi / 2) ≠ 0 := by
    rw [show (m : ℂ) * Real.pi / 2 = 2 * Real.pi * (((m : ℝ) / 4 : ℝ) : ℂ) by push_cast; ring]
    refine mt (doubleSecGenRat_den_eq_zero_iff hm ((m : ℝ) / 4) z).mp ?_
    rintro ⟨j, hj, hEq⟩; rw [Finset.mem_range] at hj
    rw [cos_two_mul_add_div_four_eq_neg_sin hm j, Complex.ofReal_neg] at hEq
    have hsum0 : z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ) = 0 := by linear_combination hEq
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.sin_zero, Complex.ofReal_zero,
        add_zero] at hsum0; exact hz_ne hsum0
    · by_cases h2j : 2 * j = m
      · have hsin : Real.sin (2 * (j : ℝ) * Real.pi / m) = 0 := by
          rw [show (2 * (j : ℝ)) = (m : ℝ) by exact_mod_cast h2j,
            mul_div_cancel_left₀ _ hm0, Real.sin_pi]
        rw [hsin, Complex.ofReal_zero, add_zero] at hsum0; exact hz_ne hsum0
      · exact hz j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, hj⟩, h2j⟩)
          hsum0
  rw [doubleCosecGenRatUntwisted_def, resolventRat_quarter_eq_doubleSine hm r z]
  by_cases hm_even : Even m
  · have hcos_even := doubleSineSeries_den_of_even hm_even
    rw [hcos_even] at hden_ne ⊢; simp only [hm_even, ↓reduceIte]
    exact (doubleSineSeries_sub_pole_of_even hm hm_even r hden_ne).symm
  · have hcos_odd := doubleSineSeries_den_ne_zero_of_odd hm_even
    rw [hcos_odd, sub_zero] at hden_ne ⊢; simp only [hm_even, ↓reduceIte]
    have hfilt : (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m) = Finset.Ico 1 m :=
      Finset.filter_eq_self.mpr fun j _ h2j ↦ hm_even ⟨j, by omega⟩
    rw [hfilt]; exact (doubleSineSeries_sub_pole_of_odd hm hm_even r hden_ne).symm

/-- **Erratum (`line 930`)**: disproves subtracting `2 / (m * z)` instead of
`(1 + (-1)^r) / (m * z)` for even `m`, witnessed at `m = 2, r = 1`. -/
theorem not_doubleCosecGenRatUntwisted_literal :
    ¬ (∀ (m : ℕ), 1 ≤ m → Even m → ∀ (r : ℤ),
      Tendsto (fun z : ℂ ↦ resolventRat m r ((m : ℝ) / 4) (z - 1) - 2 / ((m : ℂ) * z))
        (𝓝[≠] 0) (𝓝 (untwistedDoubleArgCosecSum m r 1))) := by
  intro h; have hlim := h 2 (by norm_num) ⟨1, by norm_num⟩ 1
  have hsum_empty : untwistedDoubleArgCosecSum 2 1 1 = 0 := by
    rw [untwistedDoubleArgCosecSum_def, show (Finset.Ico 1 2).filter (fun j ↦ 2 * j ≠ 2) = ∅ by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega]
    simp
  have hev : (fun z : ℂ ↦ resolventRat 2 1 ((2 : ℝ) / 4) (z - 1) - 2 / ((2 : ℂ) * z)) =ᶠ[𝓝[≠] 0]
      fun z : ℂ ↦ -(z⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    have hres : resolventRat 2 1 ((2 : ℝ) / 4) (z - 1) = 0 := by
      rw [show (2 : ℝ) / 4 = ((2 : ℕ) : ℝ) / 4 by norm_num,
        resolventRat_quarter_eq_doubleSine (by norm_num : 1 ≤ 2) 1 z,
        show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, remMod_of_lt (by omega : 1 < 2)]
      rw [show Complex.exp (Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 2) = -1 by
        rw [show Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 2 = Real.pi * Complex.I by push_cast; ring,
          Complex.exp_pi_mul_I]]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [show (2 : ℤ) - 1 - 1 = 0 by norm_num, sub_self, Polynomial.Chebyshev.U_zero,
        Polynomial.eval_one]; norm_num
    rw [hres, zero_sub]; field_simp [hz]
  have hconst1 : Tendsto (fun _ : ℂ ↦ (-1 : ℂ)) (𝓝[≠] 0) (𝓝 (0 : ℂ)) :=
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul
      ((hlim.congr' hev).trans_eq (congrArg 𝓝 hsum_empty))).congr'
      (Eventually.mono self_mem_nhdsWithin fun z (hz : z ≠ 0) ↦ by
        rw [id_eq, mul_neg, mul_inv_cancel₀ hz]) |>.trans_eq (by rw [mul_zero])
  exact absurd (tendsto_nhds_unique tendsto_const_nhds hconst1) (by norm_num)

/-- **Repaired unshifted double-argument cosecant Taylor expansion** (`lines 926–931`). -/
theorem hasSum_doubleCosecGenRatUntwisted {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {z : ℂ}
    (hz_ne : z ≠ 0) (hz : ∀ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m),
      ‖z‖ < |Real.sin (2 * (j : ℝ) * Real.pi / m)|) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * untwistedDoubleArgCosecSum m r (n + 1) * z ^ n)
      (doubleCosecGenRatUntwisted m r z) := by
  let S : Finset ℕ := (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m)
  have hz_add_ne : ∀ j ∈ S, z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ) ≠ 0 := fun j hj h0 ↦ by
    have hlt := hz j hj
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hlt
    exact lt_irrefl _ hlt
  rw [doubleCosecGenRatUntwisted_eq_spectral hm r hz_ne hz_add_ne, Finset.mul_sum]
  have hterm : ∀ j ∈ S,
      HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * ((m : ℂ)⁻¹ *
          ((((Real.sin (2 * (j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (n + 1) *
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)))) * z ^ n)
        ((m : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) /
          (z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ)))) := fun j hj ↦ by
    have hj' := Finset.mem_filter.mp hj; have hj_ico := Finset.mem_Ico.mp hj'.1
    set s : ℝ := Real.sin (2 * (j : ℝ) * Real.pi / m)
    have hs_ne : (s : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sin_two_mul_div_ne_zero hj_ico.1 hj_ico.2 hj'.2)
    have hnz_norm : ‖-z‖ < ‖(s : ℂ)‖ := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact hz j hj
    have hgeom := (hasSum_inv_sub_geom hs_ne hnz_norm).mul_left
      ((m : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)))
    refine hgeom.congr_fun (fun n ↦ ?_) |>.trans_eq ?_
    · rw [neg_pow, Complex.ofReal_inv]; ring
    · rw [show (s : ℂ) - -z = z + (s : ℂ) by ring, mul_one_div, mul_div_assoc']
  refine (hasSum_sum hterm).congr_fun fun n ↦ ?_
  rw [untwistedDoubleArgCosecSum_def]; dsimp only [S]
  simp_rw [Finset.mul_sum, Finset.sum_mul]

/-- Absolute convergence of the Taylor series of `doubleCosecGenRatUntwisted m r`. -/
theorem summable_norm_doubleCosecGenRatUntwisted {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {z : ℂ}
    (hz : ∀ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m),
      ‖z‖ < |Real.sin (2 * (j : ℝ) * Real.pi / m)|) :
    Summable (fun n : ℕ ↦ ‖(-1 : ℂ) ^ n * untwistedDoubleArgCosecSum m r (n + 1) * z ^ n‖) := by
  let S : Finset ℕ := (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m)
  by_cases hS : S.Nonempty
  · set δ : ℝ := S.inf' hS (fun j ↦ |Real.sin (2 * (j : ℝ) * Real.pi / m)|)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS).mpr fun j hj ↦ by
      have hj' := Finset.mem_filter.mp hj; have hj_ico := Finset.mem_Ico.mp hj'.1
      exact abs_pos.mpr (sin_two_mul_div_ne_zero hj_ico.1 hj_ico.2 hj'.2)
    exact summable_norm_geom_bound hδ_pos ((Finset.lt_inf'_iff hS).mpr hz)
      (norm_untwistedDoubleArgCosecSum_le_pow hm r hδ_pos fun j hj ↦ Finset.inf'_le _ hj)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero (n : ℕ) : untwistedDoubleArgCosecSum m r (n + 1) = 0 := by
      rw [untwistedDoubleArgCosecSum_def,
        show (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m) = ∅ from hS, Finset.sum_empty, mul_zero]
    simp_rw [hzero, mul_zero, zero_mul, norm_zero]; exact summable_zero

private def untwistedDoubleSpec (m : ℕ) (r : ℤ) (z : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m),
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) /
      (z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ))

private lemma untwistedDoubleSpec_zero (m : ℕ) (r : ℤ) :
    untwistedDoubleSpec m r 0 = untwistedDoubleArgCosecSum m r 1 := by
  rw [untwistedDoubleSpec, untwistedDoubleArgCosecSum_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zero_add, pow_one, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

private lemma untwistedDoubleSpec_eventuallyEq {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    untwistedDoubleSpec m r =ᶠ[𝓝[≠] (0 : ℂ)] doubleCosecGenRatUntwisted m r := by
  let S : Finset ℕ := (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m)
  have hne_all : ∀ᶠ z : ℂ in 𝓝[≠] 0,
      z ≠ 0 ∧ ∀ j ∈ S, z + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ) ≠ 0 := by
    refine Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds <|
      (Finset.eventually_all _).mpr fun j hj ↦ ?_)
    have hj' := Finset.mem_filter.mp hj; have hj_ico := Finset.mem_Ico.mp hj'.1
    have hne0 : (0 : ℂ) ≠ -(Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ) := by
      rw [ne_eq, eq_comm, neg_eq_zero, ← ne_eq, Complex.ofReal_ne_zero]
      exact sin_two_mul_div_ne_zero hj_ico.1 hj_ico.2 hj'.2
    exact (eventually_ne_nhds hne0).mono fun z hz h0 ↦ hz (eq_neg_of_add_eq_zero_left h0)
  filter_upwards [hne_all] with z ⟨hz_ne, hzS⟩
  exact (doubleCosecGenRatUntwisted_eq_spectral hm r hz_ne hzS).symm

/-- Analyticity at `z = 0` of the removable-singularity extension of
`doubleCosecGenRatUntwisted m r` for `1 ≤ m`. -/
theorem analyticAt_doubleCosecGenRatUntwisted_ext_zero {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    AnalyticAt ℂ (fun z : ℂ ↦
      if z = 0 then untwistedDoubleArgCosecSum m r 1 else doubleCosecGenRatUntwisted m r z) 0 := by
  have hspec_an : AnalyticAt ℂ (untwistedDoubleSpec m r) 0 := by
    refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j hj ↦ ?_)
    have hj' := Finset.mem_filter.mp hj; have hj_ico := Finset.mem_Ico.mp hj'.1
    have hne : (0 : ℂ) + (Real.sin (2 * (j : ℝ) * Real.pi / m) : ℂ) ≠ 0 := by
      rw [zero_add, Complex.ofReal_ne_zero]
      exact sin_two_mul_div_ne_zero hj_ico.1 hj_ico.2 hj'.2
    exact analyticAt_const.div ((analyticAt_id : AnalyticAt ℂ id (0 : ℂ)).add analyticAt_const) hne
  have hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      untwistedDoubleSpec m r z = doubleCosecGenRatUntwisted m r z :=
    untwistedDoubleSpec_eventuallyEq hm r
  rw [eventually_nhdsWithin_iff] at hp; refine hspec_an.congr ?_
  filter_upwards [hp] with z hz
  by_cases hz0 : z = 0
  · subst hz0; simp [untwistedDoubleSpec_zero]
  · simp [hz0, hz hz0]

/-- Removable-singularity limit of `doubleCosecGenRatUntwisted m r` as `z → 0` (`z ≠ 0`). -/
theorem tendsto_doubleCosecGenRatUntwisted_zero {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    Tendsto (doubleCosecGenRatUntwisted m r) (𝓝[≠] 0) (𝓝 (untwistedDoubleArgCosecSum m r 1)) := by
  have hlim := ((analyticAt_doubleCosecGenRatUntwisted_ext_zero hm r).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))
  simp only [↓reduceIte] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0); simp [hz]

/-- Uniform convergence on closed subdisks `Metric.closedBall 0 ρ` (`0 < ρ`) of the Taylor series
of the removable-singularity extension of `doubleCosecGenRatUntwisted m r`. -/
theorem tendstoUniformlyOn_doubleCosecGenRatUntwisted {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ∀ j ∈ (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m),
      ρ < |Real.sin (2 * (j : ℝ) * Real.pi / m)|) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * untwistedDoubleArgCosecSum m r (n + 1) * z ^ n)
      (fun z : ℂ ↦
        if z = 0 then untwistedDoubleArgCosecSum m r 1 else doubleCosecGenRatUntwisted m r z)
      atTop (Metric.closedBall (0 : ℂ) ρ) := by
  let S : Finset ℕ := (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m)
  let ext : ℂ → ℂ := fun z ↦
    if z = 0 then untwistedDoubleArgCosecSum m r 1 else doubleCosecGenRatUntwisted m r z
  have hsum : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * untwistedDoubleArgCosecSum m r (n + 1) * z ^ n)
        (ext z) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    by_cases hz0 : z = 0
    · subst hz0; simp only [ext, ↓reduceIte]
      refine (hasSum_single (0 : ℕ) fun n hn ↦ by simp [zero_pow hn]).trans_eq (by simp)
    · simp only [ext, hz0, ↓reduceIte]
      exact hasSum_doubleCosecGenRatUntwisted hm r hz0 fun j hj ↦ hz.trans_lt (hρ j hj)
  by_cases hS : S.Nonempty
  · set δ : ℝ := S.inf' hS (fun j ↦ |Real.sin (2 * (j : ℝ) * Real.pi / m)|)
    have hρδ : ρ < δ := (Finset.lt_inf'_iff hS).mpr hρ; have hδ_pos : 0 < δ := hρ0.trans hρδ
    exact tendstoUniformlyOn_geom_series hδ_pos hρ0.le hρδ
      (norm_untwistedDoubleArgCosecSum_le_pow hm r hδ_pos fun j hj ↦ Finset.inf'_le _ hj) hsum
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero (n : ℕ) : untwistedDoubleArgCosecSum m r (n + 1) = 0 := by
      rw [untwistedDoubleArgCosecSum_def,
        show (Finset.Ico 1 m).filter (fun j ↦ 2 * j ≠ m) = ∅ from hS, Finset.sum_empty, mul_zero]
    have hext : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ext z = 0 := fun z hz ↦
      (hsum z hz).congr_fun (fun n ↦ by simp [hzero n]) |>.unique hasSum_zero
    rw [show (fun N : ℕ ↦ fun z : ℂ ↦
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * untwistedDoubleArgCosecSum m r (n + 1) * z ^ n) =
        fun _ _ ↦ (0 : ℂ) by ext N z; simp [hzero]]
    change TendstoUniformlyOn (fun _ _ ↦ (0 : ℂ)) ext atTop (Metric.closedBall 0 ρ)
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε ↦ Eventually.of_forall fun _ z hz ↦ by
      rw [hext z hz, dist_zero_right, norm_zero]; exact hε

/-- Meromorphy of `doubleCosecGenRatUntwisted m r` on `ℂ` for `1 ≤ m` (proved at `z = 0` via
`MeromorphicAt.congr` against the analytic extension). -/
theorem meromorphic_doubleCosecGenRatUntwisted {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    Meromorphic (doubleCosecGenRatUntwisted m r) := by
  intro z; rcases eq_or_ne z 0 with rfl | hz0
  · refine (analyticAt_doubleCosecGenRatUntwisted_ext_zero hm r).meromorphicAt.congr ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0); simp [hw]
  · rw [show doubleCosecGenRatUntwisted m r = fun w : ℂ ↦
        doubleSecGenRat m r ((m : ℝ) / 4) w -
          (if Even m then 1 + (-1 : ℂ) ^ r else 1) / ((m : ℂ) * w) from
      funext fun w ↦ by rw [doubleCosecGenRatUntwisted_def, doubleSecGenRat_def]]
    exact ((meromorphic_doubleSecGenRat hm r ((m : ℝ) / 4)) z).sub
      ((MeromorphicAt.const _ z).div ((MeromorphicAt.const _ z).mul (MeromorphicAt.id z)))

end DoubleSineUntwisted

/-! ### Section 1 & Section 5 Examples and Remark -/

section ExamplesAndRemark

private lemma star_cexp_two_pi_I_div_three :
    star (Complex.exp (2 * Real.pi * Complex.I / 3)) =
      Complex.exp (-2 * Real.pi * Complex.I / 3) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma chebUCoeffZero_two_mul_sub_one_zero (k : ℕ) :
    chebUCoeffZero ((3 * (k : ℤ)) - (k : ℤ) - 1) 0 = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [chebUCoeffZero_neg_one]
  · exact chebUCoeffZero_zero_right_of_odd ⟨k - 1, by omega⟩

private lemma chebUCoeffZero_sub_one_zero_of_odd {k : ℕ} (hk_odd : Odd k) :
    chebUCoeffZero ((k : ℤ) - 1) 0 = (-1 : ℝ) ^ ((k - 1) / 2) := by
  obtain ⟨p, rfl⟩ := hk_odd
  have hev : Even (((2 * p + 1 : ℕ) : ℤ) - 1) := ⟨p, by push_cast; ring⟩
  rw [chebUCoeffZero_zero_right_of_even (by omega) hev]; congr 1; omega

private lemma alpha_zero_odd_conditions {m : ℕ} (hm_odd : Odd m) :
    (4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ 0) ∧ (m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ 0 - 1 / 2) ∧
      (¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * 0 - 1 / 2) :=
  have hne : ¬ Even m := Nat.not_even_iff_odd.mpr hm_odd
  ⟨fun ⟨q, hq⟩ ↦ absurd ⟨2 * q, by omega⟩ hne,
    fun hm2 ↦ absurd (Nat.even_iff.mpr (by omega)) hne,
    fun _ n hn ↦ int_cast_ne_neg_half n (by linarith)⟩

private lemma doubleArgSecSum_three_mul_alpha_zero_eq_exp {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    doubleArgSecSum (3 * k) k 0 n = ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
        (((Real.cos (2 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ n *
          (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [doubleArgSecSum_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * ((j : ℝ) + 0) * Real.pi / ((3 * k : ℕ) : ℝ) =
      2 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi by push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℤ) * (j : ℂ) / ((3 * k : ℕ) : ℂ) =
      (j : ℂ) * (2 * Real.pi * Complex.I / 3) by push_cast; field_simp [hkC],
    Complex.exp_nat_mul]

private lemma chebTCoeffZero_three_mul_one {k : ℕ} (hk_odd : Odd k) :
    chebTCoeffZero (3 * k) 1 = -3 * (k : ℝ) * (-1 : ℝ) ^ ((k - 1) / 2) := by
  have h3k_odd : Odd (3 * k) := Odd.mul (by decide) hk_odd
  have hpar : 1 % 2 = (3 * k) % 2 := by rw [Nat.odd_iff.mp h3k_odd]
  obtain ⟨p, rfl⟩ := hk_odd
  have hchoose : Nat.choose (3 * p + 2) (3 * p + 1) = 3 * p + 2 := by
    rw [show 3 * p + 2 = (3 * p + 1) + 1 by omega, Nat.choose_succ_self_right]
  have hpow_neg : (-1 : ℝ) ^ (3 * p + 1) = -((-1 : ℝ) ^ p) := by
    rw [show 3 * p + 1 = 2 * p + p + 1 by omega, pow_add, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul, pow_one]; ring
  simp only [chebTCoeffZero_def, h3k_odd.pos.ne', ↓reduceIte, show 1 ≤ 3 * (2 * p + 1) by omega,
    hpar, and_self, show (3 * (2 * p + 1) - 1) / 2 = 3 * p + 1 by omega,
    show (3 * (2 * p + 1) + 1) / 2 = 3 * p + 2 by omega, hchoose, hpow_neg]
  rw [show (2 * p + 1 - 1) / 2 = p by omega]; push_cast
  have hden_ne : 2 * (3 * (p : ℝ) + 2) ≠ 0 := by positivity
  rw [show 3 * (2 * (p : ℝ) + 1) + 1 = 2 * (3 * (p : ℝ) + 2) by ring]; field_simp [hden_ne]

private lemma chebUCoeffZero_two_mul_sub_one_one {k : ℕ} (hk_odd : Odd k) :
    chebUCoeffZero (2 * (k : ℤ) - 1) 1 = 2 * (k : ℝ) := by
  obtain ⟨p, rfl⟩ := hk_odd
  simp only [chebUCoeffZero_def, show (0 : ℤ) ≤ 2 * ((2 * p + 1 : ℕ) : ℤ) - 1 by omega,
    ↓reduceIte, show (2 * ((2 * p + 1 : ℕ) : ℤ) - 1).toNat = 4 * p + 1 by omega,
    show 1 ≤ 4 * p + 1 by omega, show 1 % 2 = (4 * p + 1) % 2 by omega, and_self,
    show (4 * p + 1 - 1) / 2 = 2 * p by omega, show (4 * p + 1 + 1) / 2 = 2 * p + 1 by omega,
    Nat.choose_succ_self_right, pow_mul, neg_one_sq, one_pow, one_mul]
  push_cast; ring

private lemma primitiveRoot_three_eq_exp_or_conj {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    ω = Complex.exp (2 * Real.pi * Complex.I / 3) ∨
      ω = Complex.exp (-2 * Real.pi * Complex.I / 3) := by
  rw [Complex.isPrimitiveRoot_iff ω 3 (by norm_num)] at hω; obtain ⟨i, hi, hcop, rfl⟩ := hω
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp at hcop
  · left; congr 1; push_cast; ring
  · right; rw [show 2 * (Real.pi : ℂ) * Complex.I * (((2 : ℕ) : ℂ) / (3 : ℕ)) =
        -2 * Real.pi * Complex.I / 3 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_range_cos_inv_pow_eq_of_exp {k e : ℕ} {c : ℂ} (hc_real : star c = c)
    (hexp : ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
        (((Real.cos (2 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ e *
          (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j = c)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
        (((Real.cos (2 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ e * ω ^ j = c := by
  rcases primitiveRoot_three_eq_exp_or_conj hω with rfl | rfl
  · exact hexp
  · have hstar := congrArg star hexp
    simp only [Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum, map_pow,
      Complex.conj_ofReal] at hstar
    simpa only [← Complex.star_def, star_cexp_two_pi_I_div_three, hc_real] using hstar

private lemma sum_range_three_mul_cos_two_mul_eq {k : ℕ} (hk_odd : Odd k) {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) (e : ℕ) :
    ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
        (((Real.cos (4 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ e * ω ^ j =
      ((3 * k : ℕ) : ℂ)⁻¹ * ∑ i ∈ Finset.range (3 * k),
        (((Real.cos (2 * (i : ℝ) / (3 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ e *
          (ω ^ 2) ^ i := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_odd.pos.ne'
  have h3k_pos : 0 < 3 * k := by have := hk_odd.pos; omega
  have h3k_odd : Odd (3 * k) := Odd.mul (by decide) hk_odd
  have hcop : Nat.Coprime 2 (3 * k) := Nat.coprime_two_left.mpr h3k_odd
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  congr 1; refine Finset.sum_bij (fun j _ ↦ (2 * j) % (3 * k))
    (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ h3k_pos)) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun i hi ↦ ?_) (fun j _ ↦ ?_)
  · rw [Finset.mem_range] at hj₁ hj₂; change (2 * j₁) % (3 * k) = (2 * j₂) % (3 * k) at h
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hlt
    · have hm : 2 * j₁ ≡ 2 * j₂ [MOD 3 * k] := h; rw [Nat.modEq_iff_dvd' (by omega),
        ← Nat.mul_sub] at hm; have := Nat.le_of_dvd (by omega)
          (hcop.symm.dvd_of_dvd_mul_left hm); omega
    · rfl
    · have hm : 2 * j₂ ≡ 2 * j₁ [MOD 3 * k] := h.symm; rw [Nat.modEq_iff_dvd' (by omega),
        ← Nat.mul_sub] at hm; have := Nat.le_of_dvd (by omega)
          (hcop.symm.dvd_of_dvd_mul_left hm); omega
  · rw [Finset.mem_range] at hi; obtain ⟨m, hm_eq⟩ := h3k_odd
    rcases Nat.even_or_odd i with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q, Finset.mem_range.mpr (by omega), by
        rw [show 2 * q = q + q by omega, Nat.mod_eq_of_lt hi]⟩
    · exact ⟨q + m + 1, Finset.mem_range.mpr (by omega), by
        change (2 * (q + m + 1)) % (3 * k) = 2 * q + 1; rw [show 2 * (q + m + 1) =
          2 * q + 1 + (2 * m + 1) by omega, ← hm_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]⟩
  · set q : ℕ := (2 * j) / (3 * k); set r' : ℕ := (2 * j) % (3 * k)
    have hdiv : 2 * j = q * (3 * k) + r' := by
      have h := (Nat.div_add_mod (2 * j) (3 * k)).symm; rwa [mul_comm (3 * k) q] at h
    have hcast : 2 * (j : ℝ) = (q : ℝ) * (3 * (k : ℝ)) + (r' : ℝ) := by exact_mod_cast hdiv
    have hcos_eq : Real.cos (4 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi) =
        Real.cos (2 * (r' : ℝ) / (3 * (k : ℝ)) * Real.pi) := by
      rw [show 4 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi = 2 * (r' : ℝ) / (3 * (k : ℝ)) * Real.pi +
          (q : ℝ) * (2 * Real.pi) by
        rw [show 4 * (j : ℝ) = 2 * (2 * (j : ℝ)) by ring, hcast]; field_simp [hk0]; ring,
        Real.cos_add_nat_mul_two_pi]
    have hmod3 : 2 * r' + 3 * (2 * q * k) = 4 * j := by
      calc 2 * r' + 3 * (2 * q * k) = 2 * r' + 2 * (q * (3 * k)) := by ring
        _ = 4 * j := by omega
    have hpow_eq : ω ^ j = (ω ^ 2) ^ r' := by
      rw [← pow_mul]
      calc ω ^ j = ω ^ j * (ω ^ 3) ^ j := by rw [hω3, one_pow, mul_one]
        _ = ω ^ (4 * j) := by rw [← pow_mul, ← pow_add, show j + 3 * j = 4 * j by omega]
        _ = ω ^ (2 * r') * (ω ^ 3) ^ (2 * q * k) := by rw [← pow_mul, ← pow_add, hmod3]
        _ = ω ^ (2 * r') := by rw [hω3, one_pow, mul_one]
    rw [hcos_eq, hpow_eq]

/-- **Section 5 Example (`line 941`)**: for odd `k ≥ 1`,
`(3k)⁻¹ ∑_{j=0}^{3k-1} sec ((2j + 1) π / (3k)) e^{2π i j / 3} = (-1)^{(k-1)/2} e^{-iπ/3}`. -/
theorem sum_sec_half_shift_third_root {k : ℕ} (hk : 1 ≤ k) (hk_odd : Odd k) :
    ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
        ((Real.cos ((2 * (j : ℝ) + 1) / (3 * (k : ℝ)) * Real.pi) : ℝ)⁻¹ : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j =
      (-1 : ℂ) ^ ((k - 1) / 2) * Complex.exp (-Real.pi * Complex.I / 3) := by
  have h3k_odd : Odd (3 * k) := Odd.mul (by decide) hk_odd
  have hne : ¬ Even (3 * k) := Nat.not_even_iff_odd.mpr h3k_odd
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec := doubleSecRecCoeff_recurrence (α := 1 / 2) (by omega : 1 ≤ 3 * k) (k : ℤ)
    (fun ⟨q, hq⟩ ↦ absurd ⟨2 * q, by omega⟩ hne) (fun hm2 ↦ absurd (Nat.even_iff.mpr (by omega))
      hne) (fun _ n hn ↦ int_cast_ne_half n (by linarith)) 0
  rw [remMod_of_lt (by omega : k < 3 * k), Finset.range_zero, Finset.sum_empty, zero_add] at hrec
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hrec
  rw [chebTCoeffZero_zero_right_of_odd h3k_odd, chebUCoeffZero_two_mul_sub_one_zero k,
    chebUCoeffZero_sub_one_zero_of_odd hk_odd, doubleSecRecCoeff_def,
    remMod_of_lt (by omega : k < 3 * k)] at hrec
  push_cast at hrec
  rw [show Complex.cos (2 * (Real.pi : ℂ) * (1 / 2)) = -1 by
      rw [show 2 * (Real.pi : ℂ) * (1 / 2) = Real.pi by ring, Complex.cos_pi],
    show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 2)) = -1 by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I],
    show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 2) * (k : ℂ) / (3 * (k : ℂ))) =
      Complex.exp (Real.pi * Complex.I / 3) by congr 1; field_simp [hkC]] at hrec
  have hsum_eq : doubleArgSecSum (3 * k) k (1 / 2) 1 = ((3 * k : ℕ) : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (3 * k), ((Real.cos ((2 * (j : ℝ) + 1) / (3 * (k : ℝ)) * Real.pi) : ℝ)⁻¹ :
        ℂ) * (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j := by
    rw [doubleArgSecSum_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * ((j : ℝ) + 1 / 2) * Real.pi / ((3 * k : ℕ) : ℝ) =
        (2 * (j : ℝ) + 1) / (3 * (k : ℝ)) * Real.pi by push_cast; ring,
      show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℤ) * (j : ℂ) / ((3 * k : ℕ) : ℂ) =
        (j : ℂ) * (2 * Real.pi * Complex.I / 3) by push_cast; field_simp [hkC],
      pow_one, Complex.exp_nat_mul, Complex.ofReal_inv]
  rw [← hsum_eq]
  have hmul_eq : Complex.exp (Real.pi * Complex.I / 3) * doubleArgSecSum (3 * k) k (1 / 2) 1 =
      (-1 : ℂ) ^ ((k - 1) / 2) := by linear_combination -hrec
  calc doubleArgSecSum (3 * k) k (1 / 2) 1
      = Complex.exp (-Real.pi * Complex.I / 3) *
          (Complex.exp (Real.pi * Complex.I / 3) * doubleArgSecSum (3 * k) k (1 / 2) 1) := by
        rw [← mul_assoc, ← Complex.exp_add, show -Real.pi * Complex.I / 3 +
          Real.pi * Complex.I / 3 = 0 by ring, Complex.exp_zero, one_mul]
    _ = (-1 : ℂ) ^ ((k - 1) / 2) * Complex.exp (-Real.pi * Complex.I / 3) := by
        rw [hmul_eq, mul_comm]

/-- Chirality witness for `sum_sec_half_shift_third_root` (`line 941`) at `k = 1`, `ω = e^{-2πi/3}`.
-/
theorem not_sum_sec_half_shift_third_root_conj :
    ¬ (∀ (k : ℕ), 1 ≤ k → Odd k → ∀ (ω : ℂ), IsPrimitiveRoot ω 3 →
      ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
          ((Real.cos ((2 * (j : ℝ) + 1) / (3 * (k : ℝ)) * Real.pi) : ℝ)⁻¹ : ℂ) *
            ω ^ j =
        (-1 : ℂ) ^ ((k - 1) / 2) * Complex.exp (-Real.pi * Complex.I / 3)) := by
  intro h
  have hω : IsPrimitiveRoot (Complex.exp (-2 * Real.pi * Complex.I / 3)) 3 := by
    have h2 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_of_coprime 2 (by decide)
    rwa [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I /
        ((3 : ℕ) : ℂ)) = -2 * Real.pi * Complex.I / 3 + ((1 : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] at h2
  have h1 := h 1 le_rfl odd_one (Complex.exp (-2 * Real.pi * Complex.I / 3)) hω
  have hconj := congrArg star (sum_sec_half_shift_third_root (k := 1) le_rfl odd_one)
  have hstar_lhs : star (((3 * 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * 1),
      ((Real.cos ((2 * (j : ℝ) + 1) / (3 * ((1 : ℕ) : ℝ)) * Real.pi) : ℝ)⁻¹ : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j) = ((3 * 1 : ℕ) : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (3 * 1), ((Real.cos ((2 * (j : ℝ) + 1) / (3 * ((1 : ℕ) : ℝ)) * Real.pi) :
        ℝ)⁻¹ : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I / 3)) ^ j := by
    simp only [Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum, map_pow,
      Complex.conj_ofReal]
    simp only [← Complex.star_def, star_cexp_two_pi_I_div_three]
  have hstar_rhs : star ((-1 : ℂ) ^ ((1 - 1) / 2) * Complex.exp (-Real.pi * Complex.I / 3)) =
      Complex.exp (Real.pi * Complex.I / 3) := by
    rw [show (1 - 1) / 2 = 0 by norm_num, pow_zero, one_mul, Complex.star_def, ← Complex.exp_conj]
    congr 1; rw [show -Real.pi * Complex.I / 3 = ((-Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [hstar_lhs, hstar_rhs] at hconj; have heq_exp := hconj.symm.trans h1
  rw [show (1 - 1) / 2 = 0 by norm_num, pow_zero, one_mul] at heq_exp
  exact (Complex.isPrimitiveRoot_exp 3 (by norm_num)).ne_one (by norm_num) <| by
    calc Complex.exp (2 * Real.pi * Complex.I / 3) = Complex.exp (Real.pi * Complex.I / 3) *
            Complex.exp (Real.pi * Complex.I / 3) := by rw [← Complex.exp_add]; congr 1; ring
      _ = Complex.exp (-Real.pi * Complex.I / 3) * Complex.exp (Real.pi * Complex.I / 3) := by
            rw [heq_exp]
      _ = 1 := by rw [← Complex.exp_add, show -Real.pi * Complex.I / 3 +
            Real.pi * Complex.I / 3 = 0 by ring, Complex.exp_zero]

/-- Auxiliary `2j / (3k)` version of `\label{eq: sec to 1}` for odd `k ≥ 1` (`line 943`). -/
theorem sum_sec_double_third_root_two_odd {k : ℕ} (hk : 1 ≤ k) (hk_odd : Odd k) {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) :
    ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
        ((Real.cos (2 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi) : ℝ)⁻¹ : ℂ) * ω ^ j =
      (-1 : ℂ) ^ ((k - 1) / 2) := by
  have h3k_odd : Odd (3 * k) := Odd.mul (by decide) hk_odd
  have hcond := alpha_zero_odd_conditions h3k_odd
  have hrec := doubleSecRecCoeff_recurrence (by omega : 1 ≤ 3 * k) (k : ℤ)
    hcond.1 hcond.2.1 hcond.2.2 0
  rw [remMod_of_lt (by omega : k < 3 * k), Finset.range_zero, Finset.sum_empty, zero_add] at hrec
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hrec
  rw [chebTCoeffZero_zero_right_of_odd h3k_odd, chebUCoeffZero_two_mul_sub_one_zero k,
    chebUCoeffZero_sub_one_zero_of_odd hk_odd, doubleSecRecCoeff_def,
    remMod_of_lt (by omega : k < 3 * k)] at hrec
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, Complex.cos_zero,
    zero_sub, neg_mul, neg_neg, one_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one] at hrec
  have hexp1 : ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
      (((Real.cos (2 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 1 *
        (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j = (-1 : ℂ) ^ ((k - 1) / 2) := by
    rw [← doubleArgSecSum_three_mul_alpha_zero_eq_exp hk 1]; simpa only [zero_add] using hrec
  simpa only [pow_one, Complex.ofReal_inv] using sum_range_cos_inv_pow_eq_of_exp (by simp) hexp1 hω

/-- **Section 1 identity (`\label{eq: sec to 1}`, line 376, repaired with `Odd k`)**:
for odd `k ≥ 1` and any primitive third root of unity `ω`. -/
theorem sum_sec_double_third_root_odd {k : ℕ} (hk : 1 ≤ k) (hk_odd : Odd k) {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) :
    ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
        ((Real.cos (4 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi) : ℝ)⁻¹ : ℂ) * ω ^ j =
      (-1 : ℂ) ^ ((k - 1) / 2) := by
  have h1 := sum_range_three_mul_cos_two_mul_eq hk_odd hω 1; simp only [pow_one,
    Complex.ofReal_inv] at h1
  exact h1.trans (sum_sec_double_third_root_two_odd hk hk_odd (hω.pow_of_coprime 2 (by decide)))

/-- Auxiliary `2j / (3k)` version of `\label{eq: sum sec to 2 with 1/3}` for odd `k ≥ 1`
(`line 943`). -/
theorem sum_sec_sq_double_third_root_two_odd {k : ℕ} (hk : 1 ≤ k) (hk_odd : Odd k) {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) :
    ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
        (((Real.cos (2 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 2 * ω ^ j =
      -(k : ℂ) := by
  have h3k_odd : Odd (3 * k) := Odd.mul (by decide) hk_odd
  have hcond := alpha_zero_odd_conditions h3k_odd
  have hrec := doubleSecRecCoeff_recurrence (by omega : 1 ≤ 3 * k) (k : ℤ)
    hcond.1 hcond.2.1 hcond.2.2 1
  rw [remMod_of_lt (by omega : k < 3 * k), Finset.sum_range_one, Nat.sub_zero] at hrec
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hrec
  have hu2 : chebUCoeffZero ((k : ℤ) - 1) 1 = 0 := by
    have hpar : 1 % 2 ≠ (k - 1) % 2 := by
      have := Nat.even_iff.mp (Nat.Odd.sub_odd hk_odd odd_one); omega
    rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, chebUCoeffZero_def]; simp [hpar]
  rw [chebTCoeffZero_zero_right_of_odd h3k_odd, chebTCoeffZero_three_mul_one hk_odd,
    show 3 * (k : ℤ) - (k : ℤ) - 1 = 2 * (k : ℤ) - 1 by ring,
    chebUCoeffZero_two_mul_sub_one_one hk_odd, hu2, doubleSecRecCoeff_def,
    doubleSecRecCoeff_def, remMod_of_lt (by omega : k < 3 * k)] at hrec
  have h0_val : doubleArgSecSum (3 * k) k 0 1 = (-1 : ℂ) ^ ((k - 1) / 2) := by
    rw [doubleArgSecSum_three_mul_alpha_zero_eq_exp hk 1]
    simpa only [pow_one, Complex.ofReal_inv, Nat.cast_ofNat] using
      sum_sec_double_third_root_two_odd hk hk_odd (Complex.isPrimitiveRoot_exp 3 (by norm_num))
  rw [h0_val] at hrec
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, Complex.cos_zero,
    zero_sub, neg_mul, one_mul, neg_neg] at hrec
  have hsq : (-1 : ℂ) ^ ((k - 1) / 2) * (-1 : ℂ) ^ ((k - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h2_val : doubleArgSecSum (3 * k) k 0 2 = -(k : ℂ) := by
    push_cast at hrec
    rw [show -(3 * (k : ℂ) * (-1 : ℂ) ^ ((k - 1) / 2)) * (-(-1 : ℂ) ^ ((k - 1) / 2)) =
        3 * (k : ℂ) by calc _ = 3 * (k : ℂ) * ((-1 : ℂ) ^ ((k - 1) / 2) *
            (-1 : ℂ) ^ ((k - 1) / 2)) := by ring
          _ = 3 * (k : ℂ) := by rw [hsq, mul_one]] at hrec
    linear_combination hrec
  have hexp2 : ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
      (((Real.cos (2 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 2 *
        (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j = -(k : ℂ) := by
    rwa [← doubleArgSecSum_three_mul_alpha_zero_eq_exp hk 2]
  exact sum_range_cos_inv_pow_eq_of_exp (by simp) hexp2 hω

/-- **Section 1 identity (`\label{eq: sum sec to 2 with 1/3}`, line 380,
repaired with `Odd k`)**. -/
theorem sum_sec_sq_double_third_root_odd {k : ℕ} (hk : 1 ≤ k) (hk_odd : Odd k) {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) :
    ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
        (((Real.cos (4 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 2 * ω ^ j =
      -(k : ℂ) := by
  rw [sum_range_three_mul_cos_two_mul_eq hk_odd hω 2]
  exact sum_sec_sq_double_third_root_two_odd hk hk_odd (hω.pow_of_coprime 2 (by decide))

/-- **Erratum (`line 380`)**: disproves the identity for all
`k ≥ 1` without `Odd k`, witnessed at `k = 2`. -/
theorem not_sum_sec_sq_double_third_root_all :
    ¬ (∀ (k : ℕ), 1 ≤ k → ∀ (ω : ℂ), IsPrimitiveRoot ω 3 →
      ((3 * k : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (3 * k),
          (((Real.cos (4 * (j : ℝ) / (3 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 2 * ω ^ j =
        -(k : ℂ)) := by
  intro h; set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have h2 := h 2 (by norm_num) ω hω; have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hω_sum : 1 + ω + ω ^ 2 = 0 := (mul_eq_zero.mp (by
    calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3)).resolve_left (sub_ne_zero.mpr (hω.ne_one (by norm_num)))
  rw [show 3 * 2 = 3 + 3 by norm_num, Finset.sum_range_add] at h2
  have hshift (j : ℕ) :
      (((Real.cos (4 * ((3 + j : ℕ) : ℝ) / (3 * ((2 : ℕ) : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 2 *
          ω ^ (3 + j) =
        (((Real.cos (4 * (j : ℝ) / (3 * ((2 : ℕ) : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 2 * ω ^ j := by
    rw [show 4 * ((3 + j : ℕ) : ℝ) / (3 * ((2 : ℕ) : ℝ)) * Real.pi =
        4 * (j : ℝ) / (3 * ((2 : ℕ) : ℝ)) * Real.pi + 2 * Real.pi by push_cast; ring,
      Real.cos_add_two_pi, pow_add, hω3, one_mul]
  simp_rw [hshift, ← two_mul] at h2
  rw [show ∀ f : ℕ → ℂ, ∑ j ∈ Finset.range 3, f j = f 0 + f 1 + f 2 from fun f ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add],
    show Real.cos (4 * ((0 : ℕ) : ℝ) / (3 * ((2 : ℕ) : ℝ)) * Real.pi) = 1 by simp,
    show Real.cos (4 * ((1 : ℕ) : ℝ) / (3 * ((2 : ℕ) : ℝ)) * Real.pi) = -(1 / 2) by
      rw [show 4 * ((1 : ℕ) : ℝ) / (3 * ((2 : ℕ) : ℝ)) * Real.pi = Real.pi - Real.pi / 3 by
        push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three],
    show Real.cos (4 * ((2 : ℕ) : ℝ) / (3 * ((2 : ℕ) : ℝ)) * Real.pi) = -(1 / 2) by
      rw [show 4 * ((2 : ℕ) : ℝ) / (3 * ((2 : ℕ) : ℝ)) * Real.pi = Real.pi / 3 + Real.pi by
        push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_three],
    pow_zero, pow_one, show ((((1 : ℝ)⁻¹ : ℝ) : ℂ)) ^ 2 = 1 by norm_num,
    show ((((-(1 / 2 : ℝ))⁻¹ : ℝ) : ℂ)) ^ 2 = 4 by norm_num] at h2
  have h2' : (6 : ℂ)⁻¹ * (2 * (1 * 1 + 4 * ω + 4 * ω ^ 2)) = -2 := by
    simpa [show ((3 + 3 : ℕ) : ℂ) = 6 by norm_num] using h2
  have hval : (6 : ℂ)⁻¹ * (2 * (1 * 1 + 4 * ω + 4 * ω ^ 2)) = -1 := by
    calc _ = (4 / 3 : ℂ) * (1 + ω + ω ^ 2) - 1 := by ring
      _ = -1 := by rw [hω_sum, mul_zero, zero_sub]
  rw [hval] at h2'; norm_num at h2'

/-- **Repaired even-power reduction (`line 949`, Section 5 Remark)**:
`doubleArgCosecSum (2 * k) r β (2 * n)` equals `twistedCosecSum k (r / 2) β n * ((1 + (-1)^r) / 2)`.
-/
theorem doubleArgCosecSum_two_mul_even_exp {k : ℕ} (hk : 1 ≤ k) (r : ℤ) (β : ℝ) (n : ℕ) :
    doubleArgCosecSum (2 * k) r β (2 * n) =
      twistedCosecSum k (r / 2) β n * ((1 + (-1 : ℂ) ^ r) / 2) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [doubleArgCosecSum_def, twistedCosecSum_def, show 2 * k = k + k by omega, Finset.sum_range_add]
  have hterm1 (j : ℕ) :
      (((Real.sin (2 * ((j : ℝ) + β) * Real.pi / ((k + k : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / ((k + k : ℕ) : ℂ)) =
        (((Real.sin (((j : ℝ) + β) * Real.pi / k))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
          Complex.exp (Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (k : ℂ)) := by
    rw [show 2 * ((j : ℝ) + β) * Real.pi / ((k + k : ℕ) : ℝ) = ((j : ℝ) + β) * Real.pi / k by
        push_cast; field_simp [hkR]; ring,
      show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / ((k + k : ℕ) : ℂ) =
        Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (k : ℂ) by push_cast; field_simp [hkC]; ring]
  have hterm2 (j : ℕ) :
      (((Real.sin (2 * (((k + j : ℕ) : ℝ) + β) * Real.pi / ((k + k : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ) ^
          (2 * n) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((k + j : ℕ) : ℂ) /
            ((k + k : ℕ) : ℂ)) =
        (-1 : ℂ) ^ r * ((((Real.sin (((j : ℝ) + β) * Real.pi / k))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
          Complex.exp (Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (k : ℂ))) := by
    rw [show 2 * (((k + j : ℕ) : ℝ) + β) * Real.pi / ((k + k : ℕ) : ℝ) =
        ((j : ℝ) + β) * Real.pi / k + Real.pi by push_cast; field_simp [hkR]; ring,
      Real.sin_add_pi, inv_neg, Complex.ofReal_neg, pow_mul, neg_sq, ← pow_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * ((k + j : ℕ) : ℂ) / ((k + k : ℕ) : ℂ) =
        Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (k : ℂ) + (r : ℂ) * (Real.pi * Complex.I) by
      push_cast; field_simp [hkC]; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]; ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm1 j), Finset.sum_congr rfl (fun j _ ↦ hterm2 j),
    ← Finset.mul_sum]
  rcases Int.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [show (s + s) / 2 = s by omega, show (-1 : ℂ) ^ (s + s) = 1 by
      rw [← two_mul, zpow_mul]; norm_num, one_mul]
    simp_rw [show ∀ j : ℕ, Complex.exp (Real.pi * Complex.I * ((s + s : ℤ) : ℂ) * (j : ℂ) /
        (k : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (j : ℂ) / (k : ℂ)) from
      fun j ↦ by congr 1; push_cast; ring]
    rw [show ((k + k : ℕ) : ℂ) = 2 * (k : ℂ) by push_cast; ring]; ring
  · rw [show (-1 : ℂ) ^ (2 * s + 1) = -1 by
      rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num]; ring

/-- Even-power reduction for `doubleArgSecSum` (`line 948`). -/
theorem doubleArgSecSum_two_mul_even_exp {k : ℕ} (hk : 1 ≤ k) (r : ℤ) (α : ℝ) (n : ℕ) :
    doubleArgSecSum (2 * k) r α (2 * n) =
      twistedSecSum k (r / 2) α n * ((1 + (-1 : ℂ) ^ r) / 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := doubleArgCosecSum_two_mul_even_exp hk r (α + (k : ℝ) / 2) n
  have hlhs : doubleArgCosecSum (2 * k) r (α + (k : ℝ) / 2) (2 * n) =
      doubleArgSecSum (2 * k) r α (2 * n) := by
    rw [doubleArgCosecSum_eq_doubleArgSecSum (by omega : 1 ≤ 2 * k)]; congr 1; push_cast; ring
  have hrhs : twistedCosecSum k (r / 2) (α + (k : ℝ) / 2) n = twistedSecSum k (r / 2) α n := by
    rw [twistedSecSum_eq_twistedCosecSum hk, twistedCosecSum_def, twistedCosecSum_def]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((j : ℝ) + (α + (k : ℝ) / 2)) * Real.pi / k =
        ((j : ℝ) + (α - (k : ℝ) / 2)) * Real.pi / k + Real.pi by field_simp [hk0]; ring,
      Real.sin_add_pi, inv_neg, Complex.ofReal_neg, pow_mul, neg_sq, ← pow_mul]
  rwa [hlhs, hrhs] at h1

/-- **Erratum (`line 949`, Section 5 Remark)**: disproves
`\tilde{C}_{2k, r}(\beta, 2n) = C_{k, r}(\beta, n) (1 + (-1)^r) / 2` with unhalved `r` under all
standing hypotheses, witnessed at `k = 3, r = 2, β = 1 / 2, n = 1`. -/
theorem not_doubleArgCosecSum_two_mul_eq_same_r :
    ¬ (∀ (k : ℕ), 1 ≤ k → ∀ (r : ℤ), -(2 * (k : ℤ)) < r → r < 2 * (k : ℤ) →
      ∀ (β : ℝ), 0 < β → (∀ q : ℤ, (q : ℝ) ≠ β) → ∀ (n : ℕ), 1 ≤ n →
        doubleArgCosecSum (2 * k) r β (2 * n) =
          twistedCosecSum k r β n * ((1 + (-1 : ℂ) ^ r) / 2)) := by
  intro h
  have hval := h 3 (by norm_num) 2 (by norm_num) (by norm_num) (1 / 2) (by norm_num)
    (fun q hq ↦ int_cast_ne_half q hq) 1 le_rfl
  have h1 := doubleArgCosecSum_two_mul_even_exp (by norm_num : 1 ≤ 3) 2 (1 / 2) 1
  have hpow : ((1 + (-1 : ℂ) ^ (2 : ℤ)) / 2) = 1 := by norm_num
  rw [show (2 : ℤ) / 2 = 1 by decide, hpow] at h1; rw [hpow] at hval
  have heq : twistedCosecSum 3 1 (1 / 2) 1 = twistedCosecSum 3 2 (1 / 2) 1 := by
    have h1' := h1; have hval' := hval; simp only [mul_one] at h1' hval'; exact h1'.symm.trans hval'
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rw [twistedCosecSum_def, twistedCosecSum_def] at heq
  simp_rw [show ∀ f : ℕ → ℂ, ∑ j ∈ Finset.range 3, f j = f 0 + f 1 + f 2 from fun f ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]] at heq
  rw [show Real.sin (((0 : ℕ) + 1 / 2 : ℝ) * Real.pi / (3 : ℕ)) = 1 / 2 by
      rw [show ((0 : ℕ) + 1 / 2 : ℝ) * Real.pi / (3 : ℕ) = Real.pi / 6 by push_cast; ring,
        Real.sin_pi_div_six],
    show Real.sin (((1 : ℕ) + 1 / 2 : ℝ) * Real.pi / (3 : ℕ)) = 1 by
      rw [show ((1 : ℕ) + 1 / 2 : ℝ) * Real.pi / (3 : ℕ) = Real.pi / 2 by push_cast; ring,
        Real.sin_pi_div_two],
    show Real.sin (((2 : ℕ) + 1 / 2 : ℝ) * Real.pi / (3 : ℕ)) = 1 / 2 by
      rw [show ((2 : ℕ) + 1 / 2 : ℝ) * Real.pi / (3 : ℕ) = Real.pi - Real.pi / 6 by
        push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_six]] at heq
  have hexp (r0 : ℤ) (j : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (r0 : ℂ) * (j : ℂ) / ((3 : ℕ) : ℂ)) =
        ω ^ (r0 * j) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (r0 : ℂ) * (j : ℂ) / ((3 : ℕ) : ℂ) =
        ((r0 * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I / 3) by push_cast; ring,
      Complex.exp_int_mul]
  rw [hexp 1 0, hexp 1 1, hexp 1 2, hexp 2 0, hexp 2 1, hexp 2 2] at heq
  have hpow4 : ω ^ (4 : ℤ) = ω := by
    rw [show (4 : ℤ) = ((3 : ℕ) : ℤ) + 1 by norm_num, zpow_add₀ (Complex.exp_ne_zero _),
      zpow_natCast, hω.pow_eq_one, one_mul, zpow_one]
  have hpow2 : ω ^ (2 : ℤ) = ω ^ 2 := by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zpow_zero, mul_one, zpow_one,
    show (1 : ℤ) * 2 = 2 by norm_num, show (2 : ℤ) * 1 = 2 by norm_num,
    show (2 : ℤ) * 2 = 4 by norm_num, hpow4, hpow2,
    show ((((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ)) ^ (2 * 1) = 4 by norm_num,
    show ((((1 : ℝ)⁻¹ : ℝ) : ℂ)) ^ (2 * 1) = 1 by norm_num] at heq
  have hmul0 : ω * (ω - 1) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hmul0 with h0 | h1'
  · exact Complex.exp_ne_zero _ h0
  · exact hω.ne_one (by norm_num) (sub_eq_zero.mp h1')

end ExamplesAndRemark

end

end Papers.arxiv_2305_00202
