module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Rosenberg, "A Note on Reproducing
   Kernels for Sobolev Spaces", arXiv:2307.08696, https://arxiv.org/abs/2307.08696. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08696.HalfIntegerBessel
public import Papers.arxiv_2307_08696.OneDimAndReduction
public import Papers.arxiv_2307_08696.SobolevRKHS

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Explicit Multi-Dimensional Reproducing Kernels and Repaired Case I/II Formulas

Closed-form elementary expressions for the Sobolev reproducing kernel `reproducingKernel` on
`EuclideanSpace ℝ (Fin n)` across all dimensions `n ≥ 1`, unifying integer-order Sobolev spaces in
odd dimensions and half-order Sobolev spaces in even dimensions via half-integer modified Bessel
polynomials, together with the repaired Case I and Case II radial Beta integrals and kernel
constants.

## Main declarations

* `Papers.arxiv_2307_08696.reproducingKernel_euclideanSpace_half_integer`: unified closed-form
  formula for `reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y` when
  `s = (n - 1) / 2 + A` (`n ≥ 1`, `A ≥ 1`), valid both off-diagonal and on the diagonal.
* `Papers.arxiv_2307_08696.radial_integral_odd_dim` and
  `Papers.arxiv_2307_08696.radial_integral_odd_dim_nat`: repaired Case I radial Beta integral
  `∫_0^∞ (1 + r²)^(-s) r^(n - 2) dr` for odd `n ≥ 3`.
* `Papers.arxiv_2307_08696.reproducingKernel_odd_dim_nat`,
  `Papers.arxiv_2307_08696.reproducingKernel_odd_dim_nat_of_ne`, and
  `Papers.arxiv_2307_08696.reproducingKernel_odd_dim_nat_self`: repaired Case I off-diagonal
  and diagonal reproducing kernels for `H_s(ℝ^n)` (`n ≥ 3` odd, integer `s ≥ (n + 1) / 2`).
* `Papers.arxiv_2307_08696.reproducingKernel_even_dim_nat_of_ne` and
  `Papers.arxiv_2307_08696.reproducingKernel_even_dim_nat_self`: integer-order reproducing
  kernel for `H_s(ℝ^n)` (`n ≥ 2` even, integer `s > n / 2`).
* `Papers.arxiv_2307_08696.radial_integral_even_dim_half_order` and
  `Papers.arxiv_2307_08696.halfOrderReproducingKernel_even_dim`: repaired Case II radial integral
  and half-order reproducing kernel for `H_{s/2}(ℝ^n)` (`n ≥ 2` even, odd `s ≥ n + 1`).
* `Papers.arxiv_2307_08696.reproducingKernel_odd_dim_add_three`,
  `Papers.arxiv_2307_08696.reproducingKernel_odd_dim_half_add_three`, and
  `Papers.arxiv_2307_08696.halfOrderReproducingKernel_even_dim_add_three`: repaired explicit
  formulas for the `A = 2` and `s = n + 3` specializations in Case I and Case II.

## Source correspondence

* `dxi.tex` (`arXiv:2307.08696v1`, Section 2, Case I, Case II, and
  "Simplifying the results", Eqs. `(7)`–`(10)`).

## Formalization Notes

See `Papers/arxiv_2307_08696/ErrataCounterexamples.lean` and `README.md#formalization-notes`
for formal counterexamples and documentation of the integration-by-parts and `2π` normalization
discrepancies in `dxi.tex` Eqs. `(7)`–`(10)` and the intermediate radial Beta formulas.
-/

public section

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace Nat Real

namespace Papers.arxiv_2307_08696

private lemma doubleFactorial_two_mul_sub_one' (m : ℕ) :
    ((2 * m - 1)‼ : ℝ) * (2 ^ m * (m ! : ℝ)) = ((2 * m)! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hfac : (2 * (m + 1))! = (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ (2 * m)]
      ring
    rw [hsub, Nat.doubleFactorial_add_one, hfac, Nat.factorial_succ m, pow_succ]
    push_cast
    linear_combination (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ih

private lemma gamma_nat_add_half_eq_factorial (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 / 2) =
      ((2 * m)! : ℝ) / (2 ^ (2 * m) * (m ! : ℝ)) * √π := by
  rw [Real.Gamma_nat_add_half m]
  have hfac := doubleFactorial_two_mul_sub_one' m
  have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h2_2m : (2 : ℝ) ^ (2 * m) = 2 ^ m * 2 ^ m := by
    rw [two_mul, pow_add]
  rw [h2_2m]
  field_simp [hm_ne, h2m_ne]
  rw [← hfac]
  ring

private lemma four_pi_rpow_half_nat (n : ℕ) :
    (4 * π) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ n * π ^ ((n : ℝ) / 2) := by
  rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 4) pi_pos.le,
    show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul zero_le_two,
    show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, rpow_natCast]

private lemma pi_rpow_half_split {n : ℕ} (hn : 1 ≤ n) :
    π ^ ((n : ℝ) / 2) = π ^ (((n - 1 : ℕ) : ℝ) / 2) * √π := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast, sqrt_eq_rpow, ← rpow_add pi_pos]
  congr 1
  ring

/-- **Unified half-integer Sobolev reproducing kernel**: for every dimension `n ≥ 1`, integer
parameter `A ≥ 1`, and Sobolev order `s = (n - 1) / 2 + A > n / 2`, the reproducing kernel of
`H_s(EuclideanSpace ℝ (Fin n))` equals
`exp (-‖x - y‖) / (2^(A + n - 1) π^((n - 1)/2) Γ(s)) * halfIntegerBesselDesingPoly (A - 1) ‖x - y‖`
for all `x, y : EuclideanSpace ℝ (Fin n)` (both off-diagonal and on the diagonal). -/
theorem reproducingKernel_euclideanSpace_half_integer {n A : ℕ} (hn : 1 ≤ n) (hA : 1 ≤ A)
    {s : ℝ} (hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < s)
    (hs_eq : s = ((n - 1 : ℕ) : ℝ) / 2 + A)
    (x y : EuclideanSpace ℝ (Fin n)) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      Real.exp (-‖x - y‖) /
          (2 ^ (A + n - 1) * π ^ (((n - 1 : ℕ) : ℝ) / 2) * Real.Gamma s) *
        halfIntegerBesselDesingPoly (A - 1) ‖x - y‖ := by
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hA_cast : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub hA, Nat.cast_one]
  have hs_pos : 0 < s := by
    have : 0 ≤ (((n - 1 : ℕ) : ℝ) / 2) := by positivity
    have : (1 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hgam_s_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
  have hpi_ne : π ^ (((n - 1 : ℕ) : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hsqpi_ne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  have hsq2_ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, norm_zero, neg_zero, Real.exp_zero, halfIntegerBesselDesingPoly_at_zero,
      reproducingKernel_self hs x, finrank_euclideanSpace_fin]
    have hnu : s - (n : ℝ) / 2 = ((A - 1 : ℕ) : ℝ) + 1 / 2 := by
      rw [hs_eq, hn_cast, hA_cast]
      ring
    rw [hnu, gamma_nat_add_half_eq_factorial (A - 1), four_pi_rpow_half_nat n,
      pi_rpow_half_split hn]
    have h2pow : (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * (A - 1)) =
        (2 : ℝ) ^ (A + n - 1) * (2 : ℝ) ^ (A - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have h2_ne1 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2_ne2 : (2 : ℝ) ^ (2 * (A - 1)) ≠ 0 := by positivity
    have h2_ne3 : (2 : ℝ) ^ (A + n - 1) ≠ 0 := by positivity
    have h2_ne4 : (2 : ℝ) ^ (A - 1) ≠ 0 := by positivity
    have hfac_ne : (((A - 1)! : ℝ)) ≠ 0 := by positivity
    field_simp [hgam_s_ne, hpi_ne, hsqpi_ne, h2_ne1, h2_ne2, h2_ne3, h2_ne4, hfac_ne]
    rw [← h2pow, mul_comm]
  · set r : ℝ := ‖x - y‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [reproducingKernel_of_ne hs hxy, finrank_euclideanSpace_fin]
    have hnu : s - (n : ℝ) / 2 = ((A - 1 : ℕ) : ℝ) + 1 / 2 := by
      rw [hs_eq, hn_cast, hA_cast]
      ring
    rw [hnu, besselK_nat_add_half (A - 1) hr]
    have hr_pow : r ^ (((A - 1 : ℕ) : ℝ) + 1 / 2) = r ^ (A - 1) * √r := by
      rw [rpow_add hr, rpow_natCast, sqrt_eq_rpow]
    have hsqrt_div : √(π / (2 * r)) = √π / (√2 * √r) := by
      rw [sqrt_div pi_pos.le, sqrt_mul zero_le_two]
    have h2pi_pow : (2 * π) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) * π ^ ((n : ℝ) / 2) :=
      mul_rpow zero_le_two pi_pos.le
    have h2_comb : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (s - 1) =
        (2 : ℝ) ^ (A + n - 1) / √2 := by
      have hexp : (n : ℝ) / 2 + (s - 1) = ((A + n - 1 : ℕ) : ℝ) - 1 / 2 := by
        have hAn : ((A + n - 1 : ℕ) : ℝ) = (A : ℝ) + (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ A + n), Nat.cast_add, Nat.cast_one]
        rw [hs_eq, hn_cast, hAn]
        ring
      rw [← rpow_add zero_lt_two, hexp, rpow_sub zero_lt_two, rpow_natCast, sqrt_eq_rpow]
    rw [hr_pow, hsqrt_div, h2pi_pow, pi_rpow_half_split hn]
    have hdesing := (halfIntegerBesselDesingPoly_eq_pow_mul (A - 1) hr.ne').symm
    have hsqr_ne : √r ≠ 0 := (sqrt_pos.mpr hr).ne'
    have h2_ne : (2 : ℝ) ^ (A + n - 1) ≠ 0 := by positivity
    calc (((2 : ℝ) ^ ((n : ℝ) / 2) * (π ^ (((n - 1 : ℕ) : ℝ) / 2) * √π) *
            (2 : ℝ) ^ (s - 1) * Real.Gamma s)⁻¹ *
          (r ^ (A - 1) * √r) *
          (√π / (√2 * √r) * Real.exp (-r) * halfIntegerBesselPoly (A - 1) r))
        = ((((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (s - 1)) *
            π ^ (((n - 1 : ℕ) : ℝ) / 2) * √π * Real.Gamma s)⁻¹ *
          (√π / (√2 * √r)) * √r * Real.exp (-r) *
          (r ^ (A - 1) * halfIntegerBesselPoly (A - 1) r)) := by ring
      _ = (((2 : ℝ) ^ (A + n - 1) / √2 * π ^ (((n - 1 : ℕ) : ℝ) / 2) * √π *
            Real.Gamma s)⁻¹ *
          (√π / (√2 * √r)) * √r * Real.exp (-r) *
          halfIntegerBesselDesingPoly (A - 1) r) := by rw [h2_comb, hdesing]
      _ = Real.exp (-r) /
            (2 ^ (A + n - 1) * π ^ (((n - 1 : ℕ) : ℝ) / 2) * Real.Gamma s) *
          halfIntegerBesselDesingPoly (A - 1) r := by
          field_simp [h2_ne, hpi_ne, hsqpi_ne, hgam_s_ne, hsq2_ne, hsqr_ne]

/-- Off-diagonal (`x ≠ y`) version of `reproducingKernel_euclideanSpace_half_integer` expressed
directly in terms of `halfIntegerBesselPoly`. -/
theorem reproducingKernel_euclideanSpace_half_integer_of_ne {n A : ℕ} (hn : 1 ≤ n) (hA : 1 ≤ A)
    {s : ℝ} (hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < s)
    (hs_eq : s = ((n - 1 : ℕ) : ℝ) / 2 + A)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      Real.exp (-‖x - y‖) * ‖x - y‖ ^ (A - 1) /
          (2 ^ (A + n - 1) * π ^ (((n - 1 : ℕ) : ℝ) / 2) * Real.Gamma s) *
        halfIntegerBesselPoly (A - 1) ‖x - y‖ := by
  have hnorm_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [reproducingKernel_euclideanSpace_half_integer hn hA hs hs_eq x y,
    halfIntegerBesselDesingPoly_eq_pow_mul (A - 1) hnorm_ne]
  ring

/-- Diagonal (`x = y`) closed form for `reproducingKernel` when `s = (n - 1) / 2 + A` (`n ≥ 1`,
`A ≥ 1`). -/
theorem reproducingKernel_euclideanSpace_half_integer_self {n A : ℕ} (hn : 1 ≤ n) (hA : 1 ≤ A)
    {s : ℝ} (hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < s)
    (hs_eq : s = ((n - 1 : ℕ) : ℝ) / 2 + A)
    (x : EuclideanSpace ℝ (Fin n)) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x x =
      ((2 * (A - 1))! : ℝ) /
        (2 ^ (2 * A + n - 2) * π ^ (((n - 1 : ℕ) : ℝ) / 2) *
          (((A - 1)! : ℝ) * Real.Gamma s)) := by
  rw [reproducingKernel_euclideanSpace_half_integer hn hA hs hs_eq x x, sub_self, norm_zero,
    neg_zero, Real.exp_zero, halfIntegerBesselDesingPoly_at_zero]
  have h2pow : (2 : ℝ) ^ (A + n - 1) * (2 : ℝ) ^ (A - 1) = (2 : ℝ) ^ (2 * A + n - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have h2_1 : (2 : ℝ) ^ (A + n - 1) ≠ 0 := by positivity
  have h2_2 : (2 : ℝ) ^ (A - 1) ≠ 0 := by positivity
  have h2_3 : (2 : ℝ) ^ (2 * A + n - 2) ≠ 0 := by positivity
  have hpi : π ^ (((n - 1 : ℕ) : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hfac : (((A - 1)! : ℝ)) ≠ 0 := by positivity
  have hs_pos : 0 < s := by
    have : 0 ≤ (((n - 1 : ℕ) : ℝ) / 2) := by positivity
    have : (1 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hgam : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
  field_simp [h2_1, h2_2, h2_3, hpi, hfac, hgam]
  rw [← h2pow]

section RepairedCaseI

/-- **Repaired Case I radial Beta integral** (`dxi.tex` line 453): for odd `n ≥ 3` and real
`s > (n - 1) / 2`,
`∫_0^∞ (1 + r²)^(-s) r^(n - 2) dr = ((n - 3)/2)! * Γ(s - (n - 1)/2) / (2 * Γ(s))`. -/
theorem radial_integral_odd_dim {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) {s : ℝ}
    (hs : ((n - 1 : ℕ) : ℝ) / 2 < s) :
    ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ (n - 2) =
      ((((n - 3) / 2)! : ℝ) * Real.Gamma (s - ((n - 1 : ℕ) : ℝ) / 2)) /
        (2 * Real.Gamma s) := by
  have hm_eq : (n - 2 + 1 : ℕ) = n - 1 := by omega
  have hs' : (((n - 2 + 1 : ℕ) : ℝ) / 2) < s := by
    rw [hm_eq]
    exact hs
  rw [integral_Ioi_one_add_sq_rpow_mul_pow (n - 2) hs', hm_eq]
  obtain ⟨k, rfl⟩ := hn_odd
  have hk : 1 ≤ k := by omega
  have hhalf : (((2 * k + 1 - 1 : ℕ) : ℝ) / 2) = (k : ℝ) := by
    rw [show 2 * k + 1 - 1 = 2 * k by omega, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hsub : (2 * k + 1 - 3) / 2 = k - 1 := by omega
  have hgam : Real.Gamma (k : ℝ) = (((k - 1)! : ℝ)) := by
    conv_lhs => rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub hk, Nat.cast_one]; ring]
    exact Real.Gamma_nat_eq_factorial (k - 1)
  rw [hhalf, hsub, hgam]

/-- **Repaired Case I radial Beta integral for integer `s`** (`dxi.tex` line 453): for odd `n ≥ 3`
and integer `s ≥ (n + 1) / 2`,
`∫_0^∞ (1 + r²)^(-s) r^(n - 2) dr = ((n - 3)/2)! * (s - (n + 1)/2)! / (2 * (s - 1)!)`. -/
theorem radial_integral_odd_dim_nat {n s : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    (hs : (n + 1) / 2 ≤ s) :
    ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-(s : ℝ)) * r ^ (n - 2) =
      ((((n - 3) / 2)! : ℝ) * (((s - (n + 1) / 2)! : ℝ))) /
        (2 * (((s - 1)! : ℝ))) := by
  obtain ⟨k, rfl⟩ := hn_odd
  have hk : 1 ≤ k := by omega
  have hs_ge : k + 1 ≤ s := by omega
  have hs_real : (((2 * k + 1 - 1 : ℕ) : ℝ) / 2) < (s : ℝ) := by
    rw [show 2 * k + 1 - 1 = 2 * k by omega, Nat.cast_mul, Nat.cast_ofNat]
    have : ((k + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
    push_cast at this
    linarith
  rw [radial_integral_odd_dim ⟨k, rfl⟩ hn hs_real]
  have hsub1 : (s : ℝ) - (((2 * k + 1 - 1 : ℕ) : ℝ) / 2) =
      (((s - (2 * k + 1 + 1) / 2 : ℕ) : ℝ) + 1) := by
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hcast : ((s - (k + 1) : ℕ) : ℝ) = (s : ℝ) - ((k + 1 : ℕ) : ℝ) :=
      Nat.cast_sub hs_ge
    rw [hdiv, hcast, show 2 * k + 1 - 1 = 2 * k by omega, Nat.cast_mul, Nat.cast_ofNat]
    push_cast
    ring
  have hsub2 : (s : ℝ) = (((s - 1 : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    ring
  rw [hsub1, Real.Gamma_nat_eq_factorial]
  conv_lhs => rw [hsub2, Real.Gamma_nat_eq_factorial (s - 1)]

/-- **Repaired Case I global kernel (`dxi.tex` Eq. `(7)` / `\label{seven}`)**: for odd `n ≥ 3`,
integer `s ≥ (n + 1) / 2`, and `A := s - (n - 1) / 2`,
`d_x(y) = exp(-‖x - y‖) / (2^(A + n - 1) π^((n - 1)/2) (s - 1)!) *`
`halfIntegerBesselDesingPoly (A - 1) ‖x - y‖`. -/
theorem reproducingKernel_odd_dim_nat {n s : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    (hs_ge : (n + 1) / 2 ≤ s)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < (s : ℝ)}
    (x y : EuclideanSpace ℝ (Fin n)) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      Real.exp (-‖x - y‖) /
          (2 ^ ((s - (n - 1) / 2) + n - 1) * π ^ (((n - 1 : ℕ) : ℝ) / 2) *
            (((s - 1)! : ℝ))) *
        halfIntegerBesselDesingPoly ((s - (n - 1) / 2) - 1) ‖x - y‖ := by
  obtain ⟨k, rfl⟩ := hn_odd
  have hs_le : k ≤ s := by omega
  have hA : 1 ≤ s - (2 * k + 1 - 1) / 2 := by omega
  have hs_eq : (s : ℝ) =
      (((2 * k + 1 - 1 : ℕ) : ℝ) / 2) + ((s - (2 * k + 1 - 1) / 2 : ℕ) : ℝ) := by
    have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hdiv, Nat.cast_sub hs_le, show 2 * k + 1 - 1 = 2 * k by omega, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have hgam : Real.Gamma (s : ℝ) = (((s - 1)! : ℝ)) := by
    conv_lhs => rw [show (s : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring]
    exact Real.Gamma_nat_eq_factorial (s - 1)
  rw [reproducingKernel_euclideanSpace_half_integer (by omega) hA hs hs_eq x y, hgam]

/-- **Repaired Case I off-diagonal kernel (`dxi.tex` Eq. `(7)` / `\label{seven}`)**: for odd
`n ≥ 3`, integer `s ≥ (n + 1) / 2`, `A := s - (n - 1) / 2`, and `x ≠ y`,
`d_x(y) = exp(-‖x - y‖) ‖x - y‖^(A - 1) / (2^(A + n - 1) π^((n - 1)/2) (s - 1)!) *`
`halfIntegerBesselPoly (A - 1) ‖x - y‖`. -/
theorem reproducingKernel_odd_dim_nat_of_ne {n s : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    (hs_ge : (n + 1) / 2 ≤ s)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < (s : ℝ)}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      Real.exp (-‖x - y‖) * ‖x - y‖ ^ ((s - (n - 1) / 2) - 1) /
          (2 ^ ((s - (n - 1) / 2) + n - 1) * π ^ (((n - 1 : ℕ) : ℝ) / 2) *
            (((s - 1)! : ℝ))) *
        halfIntegerBesselPoly ((s - (n - 1) / 2) - 1) ‖x - y‖ := by
  have hnorm_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [reproducingKernel_odd_dim_nat hn_odd hn hs_ge x y,
    halfIntegerBesselDesingPoly_eq_pow_mul _ hnorm_ne]
  ring

/-- **Repaired Case I diagonal kernel (`dxi.tex` line 480)**: for odd `n ≥ 3` and integer
`s ≥ (n + 1) / 2`, `d_x(x)` equals
`((s - (n + 1) / 2)! * Nat.choose (2 * s - n - 1) (s - (n + 1) / 2)) /`
`(2^(2 * s - 1) * π^((n - 1)/2) * (s - 1)!)`. -/
theorem reproducingKernel_odd_dim_nat_self {n s : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    (hs_ge : (n + 1) / 2 ≤ s)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < (s : ℝ)}
    (x : EuclideanSpace ℝ (Fin n)) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x x =
      ((((s - (n + 1) / 2)! : ℝ)) *
          (Nat.choose (2 * s - n - 1) (s - (n + 1) / 2) : ℝ)) /
        (2 ^ (2 * s - 1) * π ^ (((n - 1 : ℕ) : ℝ) / 2) * (((s - 1)! : ℝ))) := by
  obtain ⟨k, rfl⟩ := hn_odd
  have hs_le : k ≤ s := by omega
  have hA : 1 ≤ s - (2 * k + 1 - 1) / 2 := by omega
  have hs_eq : (s : ℝ) =
      (((2 * k + 1 - 1 : ℕ) : ℝ) / 2) + ((s - (2 * k + 1 - 1) / 2 : ℕ) : ℝ) := by
    have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hdiv, Nat.cast_sub hs_le, show 2 * k + 1 - 1 = 2 * k by omega, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have hgam : Real.Gamma (s : ℝ) = (((s - 1)! : ℝ)) := by
    conv_lhs => rw [show (s : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring]
    exact Real.Gamma_nat_eq_factorial (s - 1)
  rw [reproducingKernel_euclideanSpace_half_integer_self (by omega) hA hs hs_eq x, hgam]
  set m : ℕ := s - (2 * k + 1 - 1) / 2 - 1
  have hm_eq : m = s - (2 * k + 1 + 1) / 2 := by omega
  have h2m_eq : 2 * m = 2 * s - (2 * k + 1) - 1 := by omega
  have hexp_eq : 2 * (s - (2 * k + 1 - 1) / 2) + (2 * k + 1) - 2 = 2 * s - 1 := by omega
  have hchoose_nat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega] at hchoose_nat
  have hchoose : (Nat.choose (2 * m) m : ℝ) = ((2 * m)! : ℝ) / ((m ! : ℝ) * (m ! : ℝ)) := by
    have hcast : ((Nat.choose (2 * m) m * m ! * m ! : ℕ) : ℝ) = (((2 * m)! : ℕ) : ℝ) :=
      congrArg Nat.cast hchoose_nat
    push_cast at hcast
    have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
    field_simp
    linarith [hcast]
  have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ (2 * s - 1) ≠ 0 := by positivity
  have hpi_ne : π ^ (((2 * k + 1 - 1 : ℕ) : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hs1_ne : (((s - 1)! : ℝ)) ≠ 0 := by positivity
  rw [← hm_eq, ← h2m_eq, hexp_eq, hchoose]
  field_simp [hm_ne, h2_ne, hpi_ne, hs1_ne]

end RepairedCaseI

section RepairedCaseII

/-- **Case II integer-order off-diagonal kernel**: for even `n ≥ 2` and integer `s ≥ n / 2 + 1`,
for `x ≠ y`, `d_x(y)` equals
`1 / ((2π)^(n/2) * 2^(s - 1) * (s - 1)!) * ‖x - y‖^(s - n/2) * besselK (s - n/2) ‖x - y‖`. -/
theorem reproducingKernel_even_dim_nat_of_ne {n s : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    (hs_ge : n / 2 + 1 ≤ s)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < (s : ℝ)}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      ((2 * π) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (s - 1) * (((s - 1)! : ℝ)))⁻¹ *
        ‖x - y‖ ^ ((s - n / 2 : ℕ) : ℝ) *
        Real.besselK ((s - n / 2 : ℕ) : ℝ) ‖x - y‖ := by
  obtain ⟨k, rfl⟩ := hn_even
  have hk_pos : 1 ≤ k := by omega
  have hhalf : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by
    rw [Nat.cast_add]
    ring
  have hdiv : (k + k) / 2 = k := by omega
  have hs_ge_k : k + 1 ≤ s := by omega
  have hsub : (s : ℝ) - ((k + k : ℕ) : ℝ) / 2 = ((s - (k + k) / 2 : ℕ) : ℝ) := by
    rw [hhalf, hdiv, Nat.cast_sub (by omega : k ≤ s)]
  have hs1 : ((s : ℝ) - 1) = ((s - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have hgam : Real.Gamma (s : ℝ) = (((s - 1)! : ℝ)) := by
    conv_lhs => rw [show (s : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring]
    exact Real.Gamma_nat_eq_factorial (s - 1)
  rw [reproducingKernel_of_ne hs hxy, finrank_euclideanSpace_fin, hsub, hs1,
    rpow_natCast (2 : ℝ) (s - 1), hgam]

/-- **Case II integer-order diagonal kernel**: for even `n ≥ 2` and integer `s ≥ n / 2 + 1`,
`d_x(x) = (s - n / 2 - 1)! / ((4π)^(n/2) * (s - 1)!)`. -/
theorem reproducingKernel_even_dim_nat_self {n s : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    (hs_ge : n / 2 + 1 ≤ s)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < (s : ℝ)}
    (x : EuclideanSpace ℝ (Fin n)) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x x =
      (((s - n / 2 - 1)! : ℝ)) /
        ((4 * π) ^ ((n : ℝ) / 2) * (((s - 1)! : ℝ))) := by
  obtain ⟨k, rfl⟩ := hn_even
  have hdiv : (k + k) / 2 = k := by omega
  have hsub : (s : ℝ) - ((k + k : ℕ) : ℝ) / 2 =
      (((s - (k + k) / 2 - 1 : ℕ) : ℝ) + 1) := by
    rw [hdiv, Nat.cast_sub (by omega : 1 ≤ s - k), Nat.cast_sub (by omega : k ≤ s),
      Nat.cast_add, Nat.cast_one]
    ring
  have hgam_num : Real.Gamma ((s : ℝ) - ((k + k : ℕ) : ℝ) / 2) =
      (((s - (k + k) / 2 - 1)! : ℝ)) := by
    rw [hsub]
    exact Real.Gamma_nat_eq_factorial (s - (k + k) / 2 - 1)
  have hgam_den : Real.Gamma (s : ℝ) = (((s - 1)! : ℝ)) := by
    conv_lhs => rw [show (s : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring]
    exact Real.Gamma_nat_eq_factorial (s - 1)
  rw [reproducingKernel_self hs x, finrank_euclideanSpace_fin, hgam_num, hgam_den]

/-- **Repaired Case II radial Beta integral for half-order spaces** (`dxi.tex` line 520): for
even `n ≥ 2` and odd `s ≥ n + 1`, `∫_0^∞ (1 + r²)^(-s/2) r^(n - 2) dr` equals
`2^(s - n) * (n - 2)! * ((s - 1)/2)! * ((s - n - 1)/2)! / ((n/2 - 1)! * (s - 1)!)`. -/
theorem radial_integral_even_dim_half_order {n s : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    (hs_odd : Odd s) (hs : n + 1 ≤ s) :
    ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-(s : ℝ) / 2) * r ^ (n - 2) =
      (2 ^ (s - n) * (((n - 2)! : ℝ)) * ((((s - 1) / 2)! : ℝ)) *
          ((((s - n - 1) / 2)! : ℝ))) /
        ((((n / 2 - 1)! : ℝ)) * (((s - 1)! : ℝ))) := by
  obtain ⟨k, rfl⟩ := hn_even
  obtain ⟨m, rfl⟩ := hs_odd
  have hk : 1 ≤ k := by omega
  have hkm : k ≤ m := by omega
  have hm_eq : (k + k - 2 + 1 : ℕ) = 2 * k - 1 := by omega
  have hs_real : (((k + k - 2 + 1 : ℕ) : ℝ) / 2) < ((2 * m + 1 : ℕ) : ℝ) / 2 := by
    have : k + k - 2 + 1 < 2 * m + 1 := by omega
    have hlt : ((k + k - 2 + 1 : ℕ) : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hint := integral_Ioi_one_add_sq_rpow_mul_pow (k + k - 2) hs_real
  have hneg : -((2 * m + 1 : ℕ) : ℝ) / 2 = -(((2 * m + 1 : ℕ) : ℝ) / 2) := by ring
  rw [hneg, hint, hm_eq]
  have hgam_m : Real.Gamma (((2 * k - 1 : ℕ) : ℝ) / 2) =
      ((((k + k - 2)! : ℝ)) / (2 ^ (k + k - 2) * (((k - 1)! : ℝ)))) * √π := by
    have heq : (((2 * k - 1 : ℕ) : ℝ) / 2) = ((k - 1 : ℕ) : ℝ) + 1 / 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub hk, Nat.cast_one, Nat.cast_mul,
        Nat.cast_ofNat]
      ring
    rw [heq, show k + k - 2 = 2 * (k - 1) by omega]
    exact gamma_nat_add_half_eq_factorial (k - 1)
  have hgam_nu : Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2 - ((2 * k - 1 : ℕ) : ℝ) / 2) =
      (((m - k)! : ℝ)) := by
    have heq : (((2 * m + 1 : ℕ) : ℝ) / 2 - ((2 * k - 1 : ℕ) : ℝ) / 2) =
        ((m - k : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub hkm]
      push_cast
      ring
    rw [heq]
    exact Real.Gamma_nat_eq_factorial (m - k)
  have hgam_s : Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) =
      (((2 * m)! : ℝ) / (2 ^ (2 * m) * (m ! : ℝ))) * √π := by
    have heq : (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 := by
      push_cast
      ring
    rw [heq]
    exact gamma_nat_add_half_eq_factorial m
  rw [hgam_m, hgam_nu, hgam_s]
  have hdiv_s1 : (2 * m + 1 - 1) / 2 = m := by omega
  have hdiv_sn : (2 * m + 1 - (k + k) - 1) / 2 = m - k := by omega
  have hdiv_n2 : (k + k) / 2 - 1 = k - 1 := by omega
  have hs1_eq : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hdiv_s1, hdiv_sn, hdiv_n2, hs1_eq]
  have h2_ne1 : (2 : ℝ) ^ (k + k - 2) ≠ 0 := by positivity
  have h2_ne2 : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have h2_ne3 : (2 : ℝ) ^ (2 * m + 1 - (k + k)) ≠ 0 := by positivity
  have hk1_ne : (((k - 1)! : ℝ)) ≠ 0 := by positivity
  have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
  have h2m_ne : (((2 * m)! : ℝ)) ≠ 0 := by positivity
  have hsqpi_ne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  have h2pow : (2 : ℝ) ^ (2 * m) / (2 * (2 : ℝ) ^ (k + k - 2)) =
      (2 : ℝ) ^ (2 * m + 1 - (k + k)) := by
    have hexp : 2 * m = (2 * m + 1 - (k + k)) + ((k + k - 2) + 1) := by omega
    conv_lhs => rw [hexp, pow_add, pow_succ]
    field_simp [h2_ne1, h2_ne3]
  field_simp [h2_ne1, h2_ne2, h2_ne3, hk1_ne, hm_ne, h2m_ne, hsqpi_ne]
  rw [← h2pow]
  field_simp [h2_ne1]

/-- **Repaired Case II global half-order kernel (`dxi.tex` Eq. `(8)` / `\label{eight}`)**: for
even `n ≥ 2`, odd `s ≥ n + 1`, and `A := (s - n + 1) / 2`,
`halfOrderReproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y` equals
`(2^((s - n - 1)/2) * ((s - 1)/2)! / (π^(n/2) * (s - 1)!)) * exp(-‖x - y‖) *`
`halfIntegerBesselDesingPoly (A - 1) ‖x - y‖`. -/
theorem halfOrderReproducingKernel_even_dim {n s : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    (hs_odd : Odd s) (hs_ge : n + 1 ≤ s)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (s : ℝ)}
    (x y : EuclideanSpace ℝ (Fin n)) :
    halfOrderReproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      ((2 ^ ((s - n - 1) / 2) * ((((s - 1) / 2)! : ℝ))) /
          (π ^ (n / 2) * (((s - 1)! : ℝ)))) *
        Real.exp (-‖x - y‖) *
        halfIntegerBesselDesingPoly ((s - n + 1) / 2 - 1) ‖x - y‖ := by
  obtain ⟨k, rfl⟩ := hn_even
  obtain ⟨m, rfl⟩ := hs_odd
  have hk : 1 ≤ k := by omega
  have hkm : k ≤ m := by omega
  have hA : 1 ≤ (2 * m + 1 - (k + k) + 1) / 2 := by omega
  have hs_eq : ((2 * m + 1 : ℕ) : ℝ) / 2 =
      (((k + k - 1 : ℕ) : ℝ) / 2) + (((2 * m + 1 - (k + k) + 1) / 2 : ℕ) : ℝ) := by
    have hdiv : (2 * m + 1 - (k + k) + 1) / 2 = m - k + 1 := by omega
    have hsub1 : ((k + k - 1 : ℕ) : ℝ) = (k : ℝ) + (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k + k), Nat.cast_add, Nat.cast_one]
    have hsub2 : ((m - k + 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]
    rw [hdiv, hsub1, hsub2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hs2 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + k))) : ℝ) / 2 <
      ((2 * m + 1 : ℕ) : ℝ) / 2 := by linarith
  change reproducingKernel (EuclideanSpace ℝ (Fin (k + k))) hs2 x y = _
  rw [reproducingKernel_euclideanSpace_half_integer (by omega) hA hs2 hs_eq x y]
  have hgam : Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) =
      (((2 * m)! : ℝ) / (2 ^ (2 * m) * (m ! : ℝ))) * √π := by
    have heq : (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [heq]
    exact gamma_nat_add_half_eq_factorial m
  have hpi_comb : π ^ (((k + k - 1 : ℕ) : ℝ) / 2) * √π = π ^ ((k + k) / 2) := by
    have hdiv : (k + k) / 2 = k := by omega
    have hexp : (((k + k - 1 : ℕ) : ℝ) / 2) = (k : ℝ) - 1 / 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k + k), Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiv, hexp, sqrt_eq_rpow, ← rpow_add pi_pos, show (k : ℝ) - 1 / 2 + 1 / 2 = (k : ℝ) by ring,
      rpow_natCast]
  have h2pow : (2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ ((2 * m + 1 - (k + k) + 1) / 2 + (k + k) - 1) =
      (2 : ℝ) ^ ((2 * m + 1 - (k + k) - 1) / 2) := by
    have hdiv1 : (2 * m + 1 - (k + k) + 1) / 2 = m - k + 1 := by omega
    have hdiv2 : (2 * m + 1 - (k + k) - 1) / 2 = m - k := by omega
    have hexp1 : (m - k + 1) + (k + k) - 1 = m + k := by omega
    have hexp2 : 2 * m = (m - k) + (m + k) := by omega
    rw [hdiv1, hdiv2, hexp1]
    conv_lhs => rw [hexp2, pow_add]
    have hmk_ne : (2 : ℝ) ^ (m + k) ≠ 0 := by positivity
    field_simp [hmk_ne]
  rw [hgam]
  have hdiv_s1 : (2 * m + 1 - 1) / 2 = m := by omega
  have hs1_eq : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hdiv_s1, hs1_eq]
  have h2_ne1 : (2 : ℝ) ^ ((2 * m + 1 - (k + k) + 1) / 2 + (k + k) - 1) ≠ 0 := by positivity
  have h2_ne2 : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have h2_ne3 : (2 : ℝ) ^ ((2 * m + 1 - (k + k) - 1) / 2) ≠ 0 := by positivity
  have hpi_ne1 : π ^ (((k + k - 1 : ℕ) : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hpi_ne2 : (π ^ ((k + k) / 2) : ℝ) ≠ 0 := pow_ne_zero _ pi_pos.ne'
  have hsqpi_ne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
  have h2m_ne : (((2 * m)! : ℝ)) ≠ 0 := by positivity
  calc Real.exp (-‖x - y‖) /
        ((2 : ℝ) ^ ((2 * m + 1 - (k + k) + 1) / 2 + (k + k) - 1) *
          π ^ (((k + k - 1 : ℕ) : ℝ) / 2) *
          ((((2 * m)! : ℝ) / ((2 : ℝ) ^ (2 * m) * (m ! : ℝ))) * √π)) *
        halfIntegerBesselDesingPoly ((2 * m + 1 - (k + k) + 1) / 2 - 1) ‖x - y‖
      = (((2 : ℝ) ^ (2 * m) /
            (2 : ℝ) ^ ((2 * m + 1 - (k + k) + 1) / 2 + (k + k) - 1)) * (m ! : ℝ) /
          ((π ^ (((k + k - 1 : ℕ) : ℝ) / 2) * √π) * (((2 * m)! : ℝ)))) *
        Real.exp (-‖x - y‖) *
        halfIntegerBesselDesingPoly ((2 * m + 1 - (k + k) + 1) / 2 - 1) ‖x - y‖ := by
          field_simp [h2_ne1, h2_ne2, hpi_ne1, hsqpi_ne, hm_ne, h2m_ne]
    _ = (((2 : ℝ) ^ ((2 * m + 1 - (k + k) - 1) / 2) * (m ! : ℝ)) /
          (π ^ ((k + k) / 2) * (((2 * m)! : ℝ)))) *
        Real.exp (-‖x - y‖) *
        halfIntegerBesselDesingPoly ((2 * m + 1 - (k + k) + 1) / 2 - 1) ‖x - y‖ := by
          rw [h2pow, hpi_comb]

/-- **Repaired Case II off-diagonal half-order kernel (`dxi.tex` Eq. `(8)` / `\label{eight}`)**:
for even `n ≥ 2`, odd `s ≥ n + 1`, `A := (s - n + 1) / 2`, and `x ≠ y`,
`halfOrderReproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y` equals
`(2^((s - n - 1)/2) * ((s - 1)/2)! / (π^(n/2) * (s - 1)!)) * exp(-‖x - y‖) *`
`‖x - y‖^(A - 1) * halfIntegerBesselPoly (A - 1) ‖x - y‖`. -/
theorem halfOrderReproducingKernel_even_dim_of_ne {n s : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    (hs_odd : Odd s) (hs_ge : n + 1 ≤ s)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (s : ℝ)}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    halfOrderReproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      ((2 ^ ((s - n - 1) / 2) * ((((s - 1) / 2)! : ℝ))) /
          (π ^ (n / 2) * (((s - 1)! : ℝ)))) *
        Real.exp (-‖x - y‖) * ‖x - y‖ ^ ((s - n + 1) / 2 - 1) *
        halfIntegerBesselPoly ((s - n + 1) / 2 - 1) ‖x - y‖ := by
  have hnorm_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [halfOrderReproducingKernel_even_dim hn_even hn hs_odd hs_ge x y,
    halfIntegerBesselDesingPoly_eq_pow_mul _ hnorm_ne]
  ring

/-- **Repaired Case II diagonal half-order kernel (`dxi.tex` line 576)**: for even `n ≥ 2` and
odd `s ≥ n + 1`, `halfOrderReproducingKernel (EuclideanSpace ℝ (Fin n)) hs x x` equals
`((s - n - 1)! * ((s - 1)/2)!) / (π^(n/2) * ((s - n - 1)/2)! * (s - 1)!)`. -/
theorem halfOrderReproducingKernel_even_dim_self {n s : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    (hs_odd : Odd s) (hs_ge : n + 1 ≤ s)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (s : ℝ)}
    (x : EuclideanSpace ℝ (Fin n)) :
    halfOrderReproducingKernel (EuclideanSpace ℝ (Fin n)) hs x x =
      ((((s - n - 1)! : ℝ)) * ((((s - 1) / 2)! : ℝ))) /
        (π ^ (n / 2) * ((((s - n - 1) / 2)! : ℝ)) * (((s - 1)! : ℝ))) := by
  rw [halfOrderReproducingKernel_even_dim hn_even hn hs_odd hs_ge x x, sub_self, norm_zero,
    neg_zero, Real.exp_zero, mul_one, halfIntegerBesselDesingPoly_at_zero]
  obtain ⟨k, rfl⟩ := hn_even
  obtain ⟨m, rfl⟩ := hs_odd
  have hm_eq : (2 * m + 1 - (k + k) + 1) / 2 - 1 = m - k := by omega
  have h2m_eq : 2 * (m - k) = 2 * m + 1 - (k + k) - 1 := by omega
  have hdiv : (2 * m + 1 - (k + k) - 1) / 2 = m - k := by omega
  have hs1_eq : 2 * m + 1 - 1 = 2 * m := by omega
  have hdiv2 : (2 * m) / 2 = m := by omega
  rw [hm_eq, h2m_eq, hdiv, hs1_eq, hdiv2]
  have h2_ne : (2 : ℝ) ^ (m - k) ≠ 0 := by positivity
  have hpi_ne : (π ^ ((k + k) / 2) : ℝ) ≠ 0 := pow_ne_zero _ pi_pos.ne'
  have hmk_ne : (((m - k)! : ℝ)) ≠ 0 := by positivity
  have hfac_ne : (((2 * m)! : ℝ)) ≠ 0 := by positivity
  field_simp [h2_ne, hpi_ne, hmk_ne, hfac_ne]

end RepairedCaseII

section SpecializationsAddThree

/-- **Repaired Case I formula at `s = n + 3` (`dxi.tex` Eq. `(9)` / `\label{nine}` space
`H_{n+3}(ℝ^n)`)**: for odd `n ≥ 3`, `s = n + 3` has Bessel order parameter
`A = s - (n - 1) / 2 = (n + 7) / 2` (rather than `A = 2`), giving
`d_x(y) = exp(-‖x - y‖) / (2^((3*n + 5)/2) π^((n - 1)/2) (n + 2)!) *`
`halfIntegerBesselDesingPoly ((n + 5)/2) ‖x - y‖`. -/
theorem reproducingKernel_odd_dim_add_three {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < ((n + 3 : ℕ) : ℝ)}
    (x y : EuclideanSpace ℝ (Fin n)) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      Real.exp (-‖x - y‖) /
          (2 ^ ((3 * n + 5) / 2) * π ^ (((n - 1 : ℕ) : ℝ) / 2) * (((n + 2)! : ℝ))) *
        halfIntegerBesselDesingPoly ((n + 5) / 2) ‖x - y‖ := by
  have hs_ge : (n + 1) / 2 ≤ n + 3 := by omega
  rw [reproducingKernel_odd_dim_nat hn_odd hn hs_ge x y]
  obtain ⟨k, rfl⟩ := hn_odd
  have h1 : (2 * k + 1 + 3 - (2 * k + 1 - 1) / 2) + (2 * k + 1) - 1 =
      (3 * (2 * k + 1) + 5) / 2 := by omega
  have h2 : 2 * k + 1 + 3 - 1 = 2 * k + 1 + 2 := by omega
  have h3 : (2 * k + 1 + 3 - (2 * k + 1 - 1) / 2) - 1 = (2 * k + 1 + 5) / 2 := by omega
  rw [h1, h2, h3]

/-- **Repaired Case I formula at `A = 2` (`s = (n + 3) / 2`)**: for odd `n ≥ 3`, the Case I
specialization with `A = 2` corresponds to `H_{(n + 3)/2}(ℝ^n)` and has kernel
`d_x(y) = 1 / (2^(n + 1) π^((n - 1)/2) ((n + 1)/2)!) * exp(-‖x - y‖) * (1 + ‖x - y‖)`. -/
theorem reproducingKernel_odd_dim_half_add_three {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < (((n + 3) / 2 : ℕ) : ℝ)}
    (x y : EuclideanSpace ℝ (Fin n)) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      1 / (2 ^ (n + 1) * π ^ (((n - 1 : ℕ) : ℝ) / 2) * ((((n + 1) / 2)! : ℝ))) *
        Real.exp (-‖x - y‖) * (1 + ‖x - y‖) := by
  have hs_ge : (n + 1) / 2 ≤ (n + 3) / 2 := by omega
  rw [reproducingKernel_odd_dim_nat hn_odd hn hs_ge x y]
  obtain ⟨k, rfl⟩ := hn_odd
  have hA : (2 * k + 1 + 3) / 2 - (2 * k + 1 - 1) / 2 = 2 := by omega
  have h1 : 2 + (2 * k + 1) - 1 = (2 * k + 1) + 1 := by omega
  have h2 : (2 * k + 1 + 3) / 2 - 1 = (2 * k + 1 + 1) / 2 := by omega
  rw [hA, h1, h2, show 2 - 1 = 1 by rfl, halfIntegerBesselDesingPoly_one_order]
  ring

/-- **Repaired Case II formula at `s = n + 3` (`dxi.tex` Eq. `(10)` / `\label{ten}`,
`H_{(n+3)/2}(ℝ^n)`)**: for even `n ≥ 2` and `s = n + 3` (`A = 2`),
`halfOrderReproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y` equals
`(2 * ((n / 2 + 1)!)) / (π^(n/2) * (n + 2)!) * exp(-‖x - y‖) * (1 + ‖x - y‖)`. -/
theorem halfOrderReproducingKernel_even_dim_add_three {n : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < ((n + 3 : ℕ) : ℝ)}
    (x y : EuclideanSpace ℝ (Fin n)) :
    halfOrderReproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      (2 * (((n / 2 + 1)! : ℝ))) / (π ^ (n / 2) * (((n + 2)! : ℝ))) *
        Real.exp (-‖x - y‖) * (1 + ‖x - y‖) := by
  have hs_odd : Odd (n + 3) := hn_even.add_odd (by decide)
  have hs_ge : n + 1 ≤ n + 3 := by omega
  rw [halfOrderReproducingKernel_even_dim hn_even hn hs_odd hs_ge x y]
  obtain ⟨k, rfl⟩ := hn_even
  have h1 : (k + k + 3 - (k + k) - 1) / 2 = 1 := by omega
  have h2 : (k + k + 3 - 1) / 2 = (k + k) / 2 + 1 := by omega
  have h3 : k + k + 3 - 1 = k + k + 2 := by omega
  have h4 : (k + k + 3 - (k + k) + 1) / 2 - 1 = 1 := by omega
  rw [h1, h2, h3, h4, pow_one, halfIntegerBesselDesingPoly_one_order]
  ring

end SpecializationsAddThree

end Papers.arxiv_2307_08696

end
