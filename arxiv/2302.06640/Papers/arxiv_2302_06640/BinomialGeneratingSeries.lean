module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, "Logarithmic integrals with
   applications to BBP and Euler-type sums", arXiv:2302.06640 (v1),
   https://arxiv.org/abs/2302.06640. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2302_06640.CyclotomicBeta

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Combinatorics.Analytic.LagrangeInversion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Binomial Logarithmic and Harmonic Generating Series

This module establishes the central-binomial, quartic-binomial, cubic-Raney, and harmonic
central-binomial power-series evaluations under standard Lean axioms for Necdet Batir's
logarithmic integral evaluations (`arXiv:2302.06640v1`).

## Main declarations

* `hasSum_centralBinom_mul_pow_div`, `tsum_centralBinom_mul_pow_div`.
* `hasSum_choose_four_mul_two_mul_pow_div`, `tsum_choose_four_mul_two_mul_pow_div`.
* `hasSum_choose_three_mul_pow_div_of_cubic`, `hasSum_choose_three_mul_batirLambda_pow_div`,
  `tsum_choose_three_mul_batirLambda_pow_div`.
* `hasSum_centralBinom_mul_harmonic_sub_mul_pow`, `tsum_centralBinom_mul_harmonic_sub_mul_pow`.

## Source correspondence

* `\label{e:29}`: `hasSum_centralBinom_mul_pow_div`, `tsum_centralBinom_mul_pow_div`.
* `\label{e:35}`: `hasSum_choose_three_mul_pow_div_of_cubic`,
  `hasSum_choose_three_mul_batirLambda_pow_div`, `tsum_choose_three_mul_batirLambda_pow_div`.
* `\label{e:39}`: `hasSum_choose_four_mul_two_mul_pow_div`,
  `tsum_choose_four_mul_two_mul_pow_div`.
* `\label{e:53}`: `hasSum_centralBinom_mul_harmonic_sub_mul_pow`,
  `tsum_centralBinom_mul_harmonic_sub_mul_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_06640

open Filter Finset MeasureTheory Real Set
open scoped Nat Topology

/-! ### Binomial logarithmic and harmonic generating series -/

private lemma hasDerivAt_sqrt_one_sub_four (t : ℝ) (h : 0 < 1 - 4 * t) :
    HasDerivAt (fun y : ℝ ↦ √(1 - 4 * y)) (-2 / √(1 - 4 * t)) t := by
  have hu : √(1 - 4 * t) ≠ 0 := (sqrt_pos.mpr h).ne'
  exact ((Real.hasDerivAt_sqrt h.ne').comp t (((hasDerivAt_id t).const_mul 4).const_sub 1))
    |>.congr_deriv (by field_simp [hu]; ring)

private lemma eq_of_hasDerivAt_Ioo {R : ℝ} (hR : 0 < R) {F G f : ℝ → ℝ} (hF0 : F 0 = G 0)
    (hFd : ∀ t ∈ Ioo (-R) R, HasDerivAt F (f t) t)
    (hGd : ∀ t ∈ Ioo (-R) R, HasDerivAt G (f t) t) {x : ℝ} (hx : |x| < R) : F x = G x := by
  have hdiff : ∀ t ∈ Ioo (-R) R, HasDerivAt (F - G) 0 t := fun t ht ↦ by
    simpa using (hFd t ht).sub (hGd t ht)
  have heq := isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hdiff t ht).hasFDerivAt.fderiv.trans (by ext; simp))
    (abs_lt.mp hx) (⟨by linarith, hR⟩ : (0 : ℝ) ∈ Ioo (-R) R)
  simp only [Pi.sub_apply] at heq; linarith

private lemma hasDerivAt_powerSeries_on_ball (c : ℕ → ℝ) {R : ℝ} (hR : 0 < R)
    (hsum : ∀ r, 0 ≤ r → r < R → Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |c (n + 1)| * r ^ n)
    {t : ℝ} (ht : |t| < R) : Summable (fun n : ℕ ↦ c n * t ^ n) ∧
      HasDerivAt (fun y ↦ ∑' n : ℕ, c n * y ^ n)
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * c (n + 1) * t ^ n) t := by
  have h_all : ∀ y, |y| < R → Summable fun n : ℕ ↦ c n * y ^ n := fun y hy ↦ by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded ((hsum |y| (abs_nonneg y) hy).mul_left |y|) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ]
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc |c (n + 1)| * (|y| ^ n * |y|) = |y| * (1 * |c (n + 1)| * |y| ^ n) := by ring
      _ ≤ |y| * (((n + 1 : ℕ) : ℝ) * |c (n + 1)| * |y| ^ n) := by gcongr
  refine ⟨h_all t ht, ?_⟩
  let r : ℝ := (|t| + R) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg t]
  have hrr : r < R := by dsimp [r]; linarith
  have htr : t ∈ Ioo (-r) r := abs_lt.mp (show |t| < r by dsimp [r]; linarith)
  have hd := hasDerivAt_tsum_of_isPreconnected (hsum r hr0.le hrr) isOpen_Ioo isPreconnected_Ioo
    (g := fun n y ↦ c (n + 1) * y ^ (n + 1)) (g' := fun n y ↦ ((n + 1 : ℕ) : ℝ) * c (n + 1) * y ^ n)
    (fun n y _ ↦ ((hasDerivAt_pow (n + 1) y).const_mul (c (n + 1))).congr_deriv
      (by rw [Nat.add_sub_cancel]; ring))
    (fun n y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le n) (by positivity))
    (⟨by linarith, hr0⟩ : (0 : ℝ) ∈ Ioo (-r) r) (by simp [zero_pow]) htr
  have hev : (fun y ↦ ∑' n : ℕ, c n * y ^ n) =ᶠ[𝓝 t]
      fun y ↦ c 0 + ∑' n : ℕ, c (n + 1) * y ^ (n + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with y hy
    have hs := (hasSum_nat_add_iff' 1).mpr (h_all y (abs_lt.mpr hy)).hasSum
    simp only [Finset.sum_range_one, pow_zero, mul_one] at hs; linarith [hs.tsum_eq]
  exact (hd.const_add (c 0)).congr_of_eventuallyEq hev

private lemma hasSum_pow_succ_div_of_hasDerivAt {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R) {f G : ℝ → ℝ}
    (hf : ∀ t, |t| < R → HasSum (fun p : ℕ ↦ a p * t ^ p) (f t))
    (habs : ∀ r, 0 ≤ r → r < R → Summable fun p : ℕ ↦ |a p| * r ^ p)
    (hG0 : G 0 = 0) (hGd : ∀ t, |t| < R → HasDerivAt G (f t) t) {x : ℝ} (hx : |x| < R) :
    HasSum (fun p : ℕ ↦ a p * x ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) (G x) := by
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 0 else a (n - 1) / (n : ℝ)
  have hc_sum : ∀ r, 0 ≤ r → r < R →
      Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |c (n + 1)| * r ^ n := fun r hr0 hrr ↦
    (habs r hr0 hrr).congr fun n ↦ by
      dsimp [c]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)),
        mul_div_cancel₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
  let F : ℝ → ℝ := fun y ↦ ∑' n : ℕ, c n * y ^ n
  have hF0 : F 0 = G 0 := by
    have h0 : (fun n : ℕ ↦ c n * (0 : ℝ) ^ n) = fun _ ↦ 0 := by
      ext n; rcases n with _ | n <;> simp [c]
    simp [F, h0, hG0]
  have hFd : ∀ t ∈ Ioo (-R) R, HasDerivAt F (f t) t := fun t ht ↦ by
    have ht_abs : |t| < R := abs_lt.mpr ht
    have hd := (hasDerivAt_powerSeries_on_ball c hR hc_sum ht_abs).2
    have hder_eq : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * c (n + 1) * t ^ n) = f t := by
      rw [← (hf t ht_abs).tsum_eq]; congr 1; ext n; dsimp [c]
      rw [mul_div_cancel₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
    rwa [hder_eq] at hd
  have hFx : F x = G x := eq_of_hasDerivAt_Ioo hR hF0 hFd (fun t ht ↦ hGd t (abs_lt.mpr ht)) hx
  have hsum_F : HasSum (fun n : ℕ ↦ c n * x ^ n) (F x) :=
    (hasDerivAt_powerSeries_on_ball c hR hc_sum hx).1.hasSum
  rw [hFx] at hsum_F; have hs := (hasSum_nat_add_iff' 1).mpr hsum_F
  simp only [Finset.sum_range_one, c, ↓reduceIte, zero_mul, sub_zero, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, Nat.add_sub_cancel] at hs
  exact hs.congr_fun fun p ↦ by ring

private lemma centralBinom_cast_le_four_pow (m : ℕ) : ((2 * m).choose m : ℝ) ≤ 4 ^ m := by
  have h := centralBinomHalf_le_one m
  rwa [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, div_le_one (by positivity)] at h

private lemma hasSum_centralBinom_mul_pow {t : ℝ} (ht : |t| < 1 / 4) :
    HasSum (fun m : ℕ ↦ ((2 * m).choose m : ℝ) * t ^ m) (1 / √(1 - 4 * t)) := by
  have hs := hasSum_centralBinomHalf_mul_pow
    (show |4 * t| < 1 by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, rpow_neg (by linarith [(abs_lt.mp ht).2]),
    ← sqrt_eq_rpow, ← one_div] at hs
  exact hs.congr_fun fun m ↦ by
    rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, mul_pow]
    field_simp [show (4 : ℝ) ^ m ≠ 0 by positivity]

/-- Central binomial logarithmic generating series (`HasSum` form) on `|x| < 1 / 4`. -/
theorem hasSum_centralBinom_mul_pow_div {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun p : ℕ ↦ ((2 * (p + 1)).choose (p + 1) : ℝ) * x ^ (p + 1) / ((p + 1 : ℕ) : ℝ))
      (2 * log 2 - 2 * log (1 + √(1 - 4 * x))) := by
  refine hasSum_pow_succ_div_of_hasDerivAt (by norm_num : (0 : ℝ) < 1 / 4)
    (f := fun t ↦ 4 / (√(1 - 4 * t) * (1 + √(1 - 4 * t))))
    (G := fun t ↦ 2 * log 2 - 2 * log (1 + √(1 - 4 * t))) ?_ ?_ ?_ ?_ hx
  · intro t ht; rcases eq_or_ne t 0 with rfl | ht0
    · convert hasSum_ite_eq (0 : ℕ) (2 : ℝ) using 1
      · ext p; rcases p with _ | p <;> simp
      · norm_num
    · have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_centralBinom_mul_pow ht)
      simp only [Finset.sum_range_one, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        mul_one] at hshift
      have hdiv := (hshift.mul_left t⁻¹).congr_fun
        (g := fun p : ℕ ↦ ((2 * (p + 1)).choose (p + 1) : ℝ) * t ^ p)
        fun p ↦ by rw [pow_succ]; field_simp [ht0]
      have hu : 0 < √(1 - 4 * t) := sqrt_pos.mpr (by linarith [(abs_lt.mp ht).2])
      convert hdiv using 1
      field_simp [ht0, hu.ne', show 1 + √(1 - 4 * t) ≠ 0 by linarith]
      nlinarith [sq_sqrt (by linarith [(abs_lt.mp ht).2] : 0 ≤ 1 - 4 * t)]
  · intro r hr0 hrr
    refine ((summable_geometric_of_lt_one (r := 4 * r) (by positivity)
      (by linarith)).mul_left 4).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), mul_pow, ← mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (centralBinom_cast_le_four_pow (p + 1)) (pow_nonneg hr0 p)
  · rw [mul_zero, sub_zero, sqrt_one, show (1 : ℝ) + 1 = 2 by norm_num, sub_self]
  · intro t ht
    have h1t : 0 < 1 - 4 * t := by linarith [(abs_lt.mp ht).2]
    have hu : 0 < √(1 - 4 * t) := sqrt_pos.mpr h1t
    have hd_log := (((hasDerivAt_sqrt_one_sub_four t h1t).const_add 1).log
      (by linarith : 1 + √(1 - 4 * t) ≠ 0)).const_mul 2
    exact ((hasDerivAt_const t (2 * log 2)).sub hd_log).congr_deriv
      (by field_simp [hu.ne', show 1 + √(1 - 4 * t) ≠ 0 by linarith]; ring)

/-- Central binomial logarithmic generating series (`tsum` form) on `|x| < 1 / 4`. -/
theorem tsum_centralBinom_mul_pow_div {x : ℝ} (hx : |x| < 1 / 4) :
    (∑' p : ℕ, ((2 * (p + 1)).choose (p + 1) : ℝ) * x ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) =
      2 * log 2 - 2 * log (1 + √(1 - 4 * x)) :=
  (hasSum_centralBinom_mul_pow_div hx).tsum_eq

private lemma hasSum_choose_four_mul_two_mul_pow {t : ℝ} (ht : |t| < 1 / 16) :
    HasSum (fun n : ℕ ↦ ((4 * n).choose (2 * n) : ℝ) * t ^ n)
      (√(1 + √(1 - 16 * t)) / (√2 * √(1 - 16 * t))) := by
  set u : ℝ := √(1 - 16 * t); set A : ℝ := √((1 + u) / 2)
  have hu_pos : 0 < u := sqrt_pos.mpr (by linarith [(abs_lt.mp ht).2])
  have hu_sq : u ^ 2 = 1 - 16 * t := sq_sqrt (by linarith [(abs_lt.mp ht).2])
  have hA_pos : 0 < A := sqrt_pos.mpr (by linarith)
  have hA_sq : (A : ℂ) ^ 2 = ((1 + u) / 2 : ℝ) := by
    exact_mod_cast (sq_sqrt (by linarith : 0 ≤ (1 + u) / 2))
  let δ : ℂ := if u ≤ 1 then (√((1 - u) / 2) : ℝ) else Complex.I * (√((u - 1) / 2) : ℝ)
  have hδ_sq : δ ^ 2 = ((1 - u) / 2 : ℝ) := by
    dsimp [δ]; split_ifs with hu1
    · exact_mod_cast sq_sqrt (by linarith : 0 ≤ (1 - u) / 2)
    · rw [mul_pow, Complex.I_sq, show ((√((u - 1) / 2) : ℝ) : ℂ) ^ 2 = ((u - 1) / 2 : ℝ) by
        exact_mod_cast sq_sqrt (by linarith : 0 ≤ (u - 1) / 2)]; push_cast; ring
  let ζ₁ : ℂ := (A : ℂ) - δ; let ζ₂ : ℂ := (A : ℂ) + δ
  have hζ₁_re : 0 < ζ₁.re := by
    dsimp [ζ₁, δ]; split_ifs with hu1
    · simp only [Complex.ofReal_re, sub_pos]; exact sqrt_lt_sqrt (by linarith) (by linarith)
    · simp [hA_pos]
  have hζ₂_re : 0 < ζ₂.re := by
    dsimp [ζ₂, δ]; split_ifs with hu1
    · simp only [Complex.ofReal_re]; linarith [sqrt_nonneg ((1 - u) / 2)]
    · simp [hA_pos]
  let w : ℂ := 1 - ζ₁ ^ (2 : ℕ)
  have h1w : 1 - w = ζ₁ ^ (2 : ℕ) := by dsimp [w]; ring
  have h1pw : 1 + w = ζ₂ ^ (2 : ℕ) := by
    dsimp [w, ζ₁, ζ₂]
    linear_combination -2 * (by rw [hA_sq, hδ_sq]; push_cast; ring : (A : ℂ) ^ 2 + δ ^ 2 = 1)
  have hprod_ζ : ζ₁ * ζ₂ = (u : ℂ) := by
    dsimp [ζ₁, ζ₂]
    linear_combination (by rw [hA_sq, hδ_sq]; push_cast; ring : (A : ℂ) ^ 2 - δ ^ 2 = (u : ℂ))
  have hw_sq : w ^ 2 = (16 * t : ℂ) := by
    have h1 : (1 - w) * (1 + w) = (u : ℂ) ^ 2 := by rw [h1w, h1pw, ← mul_pow, hprod_ζ]
    linear_combination -h1 - (by exact_mod_cast hu_sq : (u : ℂ) ^ 2 = 1 - (16 * t : ℂ))
  have hw_norm : ‖w‖ < 1 := by
    nlinarith [norm_nonneg w, show ‖w‖ ^ 2 < 1 by
      rw [← norm_pow, hw_sq, show (16 * t : ℂ) = ((16 * t : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]; linarith]
  have hcoeff (m : ℕ) : Real.Gamma (1 / 2 + m) / (Real.Gamma (1 / 2) * (m ! : ℝ)) =
      ((2 * m).choose m : ℝ) / 4 ^ m := by
    rw [add_comm (1 / 2 : ℝ), Gamma_nat_add_one_half, Gamma_one_half_eq]
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at h
    field_simp [(sqrt_pos.mpr pi_pos).ne', Nat.cast_ne_zero.mpr m.factorial_ne_zero]
    linear_combination -(by exact_mod_cast h :
      (((2 * m).choose m : ℝ) * (m ! : ℝ) * (m ! : ℝ)) = ((2 * m)! : ℝ))
  have hs1 := Complex.hasSum_negBinom (by norm_num : (0 : ℝ) < 1 / 2) hw_norm
  have hs2 := Complex.hasSum_negBinom (by norm_num : (0 : ℝ) < 1 / 2) (by rwa [norm_neg] : ‖-w‖ < 1)
  rw [sub_neg_eq_add] at hs2
  have havg := ((hs1.add hs2).div_const 2).congr_fun
    (g := fun m : ℕ ↦ ((((2 * m).choose m : ℝ) / 4 ^ m : ℝ) : ℂ) * (w ^ m + (-w) ^ m) / 2)
    fun m ↦ by rw [hcoeff]; ring
  have heven : HasSum (fun n : ℕ ↦ (((4 * n).choose (2 * n) : ℝ) : ℂ) * (t : ℂ) ^ n)
      (((1 - w) ^ (-(1 / 2 : ℝ) : ℂ) + (1 + w) ^ (-(1 / 2 : ℝ) : ℂ)) / 2) := by
    refine (((mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)).hasSum_iff ?_).mpr havg).congr_fun
      fun n ↦ ?_
    · intro m hm
      rw [(Nat.not_even_iff_odd.mp fun ⟨n, hn⟩ ↦
        hm ⟨n, (hn.trans (two_mul n).symm).symm⟩).neg_pow, add_neg_cancel, mul_zero, zero_div]
    · dsimp only [Function.comp_apply]
      rw [← mul_assoc 2 2 n, show (2 * 2 : ℕ) = 4 by rfl, (even_two_mul n).neg_pow,
        pow_mul w 2 n, hw_sq, pow_mul 4 2 n, show (4 ^ 2 : ℝ) = 16 by norm_num]
      push_cast; rw [mul_pow 16 (t : ℂ) n]
      field_simp [pow_ne_zero n (by norm_num : (16 : ℂ) ≠ 0)]; ring
  have hre := (Complex.hasSum_re heven).congr_fun fun n ↦ by
    rw [show (((4 * n).choose (2 * n) : ℝ) : ℂ) * (t : ℂ) ^ n =
      ((((4 * n).choose (2 * n) : ℝ) * t ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  convert hre using 1
  rw [show (-(1 / 2 : ℝ) : ℂ) = -(2⁻¹ : ℂ) by push_cast; ring, h1w, h1pw, Complex.cpow_neg,
    Complex.cpow_neg, Complex.sq_cpow_two_inv hζ₁_re, Complex.sq_cpow_two_inv hζ₂_re]
  have hζ₁_ne : ζ₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod_ζ; exact (Complex.ofReal_ne_zero.mpr hu_pos.ne') hprod_ζ.symm
  have hζ₂_ne : ζ₂ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hprod_ζ; exact (Complex.ofReal_ne_zero.mpr hu_pos.ne') hprod_ζ.symm
  have hinv_sum : (ζ₁⁻¹ + ζ₂⁻¹) / 2 = ((A / u : ℝ) : ℂ) := by
    push_cast; rw [inv_add_inv hζ₁_ne hζ₂_ne, show ζ₁ + ζ₂ = 2 * (A : ℂ) by dsimp [ζ₁, ζ₂]; ring,
      hprod_ζ]; field_simp
  rw [hinv_sum, Complex.ofReal_re]; dsimp [A]; rw [sqrt_div (by linarith), div_div]

/-- Fourth-order binomial logarithmic generating series (`HasSum` form) on `|x| < 1 / 16`. -/
theorem hasSum_choose_four_mul_two_mul_pow_div {x : ℝ} (hx : |x| < 1 / 16) :
    HasSum
      (fun p : ℕ ↦ ((4 * (p + 1)).choose (2 * (p + 1)) : ℝ) * x ^ (p + 1) / ((p + 1 : ℕ) : ℝ))
      (4 * log 2 - log (1 + √(1 - 16 * x)) - 2 * log (√2 + √(1 + √(1 - 16 * x)))) := by
  refine hasSum_pow_succ_div_of_hasDerivAt (by norm_num : (0 : ℝ) < 1 / 16)
    (f := fun t ↦ 8 * (√2 + 2 * √(1 + √(1 - 16 * t))) /
      (√(1 - 16 * t) * (1 + √(1 - 16 * t)) * (√2 + √(1 + √(1 - 16 * t)))))
    (G := fun t ↦ 4 * log 2 - log (1 + √(1 - 16 * t)) - 2 * log (√2 + √(1 + √(1 - 16 * t))))
    ?_ ?_ ?_ ?_ hx
  · intro t ht
    set u : ℝ := √(1 - 16 * t); set v : ℝ := √(1 + u)
    have hu : 0 < u := sqrt_pos.mpr (by linarith [(abs_lt.mp ht).2])
    have hv : 0 < v := sqrt_pos.mpr (by linarith)
    have hu2 : u ^ 2 = 1 - 16 * t := sq_sqrt (by linarith [(abs_lt.mp ht).2])
    have hv2 : v ^ 2 = 1 + u := sq_sqrt (by linarith)
    have h2pos : 0 < √2 := sqrt_pos.mpr zero_lt_two
    have h2sq : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    rcases eq_or_ne t 0 with rfl | ht0
    · convert hasSum_ite_eq (0 : ℕ) (6 : ℝ) using 1
      · ext p; rcases p with _ | p
        · simp only [zero_add, mul_one, pow_zero, ↓reduceIte]
          exact_mod_cast (by decide : Nat.choose 4 2 = 6)
        · simp
      · have hu0 : u = 1 := by dsimp [u]; norm_num
        have hv0 : v = √2 := by dsimp [v]; rw [hu0]; norm_num
        rw [hu0, hv0]; field_simp [h2pos.ne']; nlinarith [h2sq]
    · have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_choose_four_mul_two_mul_pow ht)
      simp only [Finset.sum_range_one, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        mul_one] at hshift
      have hdiv := (hshift.mul_left t⁻¹).congr_fun
        (g := fun p : ℕ ↦ ((4 * (p + 1)).choose (2 * (p + 1)) : ℝ) * t ^ p)
        fun p ↦ by rw [pow_succ]; field_simp [ht0]
      convert hdiv using 1
      change 8 * (√2 + 2 * v) / (u * (1 + u) * (√2 + v)) = t⁻¹ * (v / (√2 * u) - 1)
      rw [← hv2]; field_simp [ht0, h2pos.ne', hu.ne', hv.ne', show √2 + v ≠ 0 by linarith]
      rw [show t = (1 - u ^ 2) / 16 by linarith, show u = v ^ 2 - 1 by linarith]
      ring_nf; rw [h2sq]; ring
  · intro r hr0 hrr
    refine ((summable_geometric_of_lt_one (r := 16 * r) (by positivity)
      (by linarith)).mul_left 16).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), mul_pow, ← mul_assoc]
    have hc := centralBinom_cast_le_four_pow (2 * (p + 1))
    rw [show 2 * (2 * (p + 1)) = 4 * (p + 1) by omega, pow_mul,
      show (4 ^ 2 : ℝ) = 16 by norm_num, pow_succ'] at hc
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg hr0 p)
  · rw [show (1 : ℝ) + √(1 - 16 * 0) = 2 by norm_num, show √2 + √(2 : ℝ) = 2 * √2 by ring,
      log_mul two_ne_zero (sqrt_pos.mpr zero_lt_two).ne', log_sqrt zero_le_two]; ring
  · intro t ht; have h1t : 0 < 1 - 16 * t := by linarith [(abs_lt.mp ht).2]
    set u : ℝ := √(1 - 16 * t); have hu : 0 < u := sqrt_pos.mpr h1t
    set v : ℝ := √(1 + u); have hv : 0 < v := sqrt_pos.mpr (by linarith)
    have hd_u : HasDerivAt (fun y ↦ √(1 - 16 * y)) (-8 / u) t :=
      (((Real.hasDerivAt_sqrt h1t.ne').comp t
        (((hasDerivAt_id t).const_mul 16).const_sub 1))).congr_deriv
        (by dsimp only [u]; field_simp [hu.ne']; ring)
    have hd_v : HasDerivAt (fun y ↦ √(1 + √(1 - 16 * y))) (-4 / (u * v)) t :=
      ((Real.hasDerivAt_sqrt (by linarith : 1 + u ≠ 0)).comp t (hd_u.const_add 1)).congr_deriv
        (by dsimp only [v]; field_simp [hu.ne', hv.ne']; ring)
    have hd_l1 := (hd_u.const_add 1).log (by linarith : 1 + u ≠ 0)
    have hd_l2 := ((hd_v.const_add √2).log (by linarith [sqrt_pos.mpr zero_lt_two] :
      √2 + v ≠ 0)).const_mul 2
    refine (((hasDerivAt_const t (4 * log 2)).sub hd_l1).sub hd_l2).congr_deriv ?_
    change 0 - -8 / u / (1 + u) - 2 * (-4 / (u * v) / (√2 + v)) =
      8 * (√2 + 2 * v) / (u * (1 + u) * (√2 + v))
    have hv2 : v ^ 2 = 1 + u := sq_sqrt (by linarith)
    field_simp [hu.ne', hv.ne', show 1 + u ≠ 0 by linarith,
      show √2 + v ≠ 0 by linarith [sqrt_pos.mpr zero_lt_two]]; nlinarith [hv2]

/-- Fourth-order binomial logarithmic generating series (`tsum` form) on `|x| < 1 / 16`. -/
theorem tsum_choose_four_mul_two_mul_pow_div {x : ℝ} (hx : |x| < 1 / 16) :
    (∑' p : ℕ, ((4 * (p + 1)).choose (2 * (p + 1)) : ℝ) * x ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) =
      4 * log 2 - log (1 + √(1 - 16 * x)) - 2 * log (√2 + √(1 + √(1 - 16 * x))) :=
  (hasSum_choose_four_mul_two_mul_pow_div hx).tsum_eq

private lemma two_mul_add_one_mul_raneyCatalan_three (n : ℕ) :
    (2 * n + 1) * Nat.raneyCatalan 3 n = (3 * n).choose n := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3 * n + 1)
  apply Nat.cast_injective (R := ℝ); push_cast
  have h1 := congrArg (Nat.cast (R := ℝ)) (Nat.mul_raneyCatalan_eq_choose 3 n)
  have ha := congrArg (Nat.cast (R := ℝ))
    (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 3 * n))
  have hb := congrArg (Nat.cast (R := ℝ))
    (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 3 * n + 1))
  rw [show 3 * n - n = 2 * n by omega] at ha
  rw [show 3 * n + 1 - n = 2 * n + 1 by omega, Nat.factorial_succ (3 * n),
    Nat.factorial_succ (2 * n)] at hb; push_cast at h1 ha hb
  apply mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero) : (n ! : ℝ) * ((2 * n)! : ℝ) ≠ 0)
  linear_combination (n ! : ℝ) * ((2 * n)! : ℝ) * (2 * (n : ℝ) + 1) * h1 + hb -
    (3 * (n : ℝ) + 1) * ha

private lemma choose_three_mul_le_pow (n : ℕ) : ((3 * n).choose n : ℝ) ≤ (27 / 4 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := congrArg (Nat.cast (R := ℝ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 3 * n))
    have hb := congrArg (Nat.cast (R := ℝ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 ≤ 3 * (n + 1)))
    rw [show 3 * n - n = 2 * n by omega] at ha
    rw [show 3 * (n + 1) - (n + 1) = 2 * n + 2 by omega, show 3 * (n + 1) = 3 * n + 3 by omega,
      Nat.factorial_succ (3 * n + 2), Nat.factorial_succ (3 * n + 1), Nat.factorial_succ (3 * n),
      Nat.factorial_succ n, Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n)] at hb
    push_cast at ha hb
    have hstepR : 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * ((3 * n + 3).choose (n + 1) : ℝ) =
        3 * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 1) * ((3 * n).choose n : ℝ) := by
      apply mul_right_cancel₀ (mul_ne_zero (by positivity)
        (mul_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
          (Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero)) :
        ((n : ℝ) + 1) * ((n ! : ℝ) * ((2 * n)! : ℝ)) ≠ 0)
      linear_combination hb - (3 * (n : ℝ) + 3) * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 1) * ha
    rw [show 3 * n + 3 = 3 * (n + 1) by omega] at hstepR
    have hrat : ((3 * (n + 1)).choose (n + 1) : ℝ) ≤ (27 / 4 : ℝ) * ((3 * n).choose n : ℝ) := by
      rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1))]
      nlinarith [hstepR, Nat.cast_nonneg (α := ℝ) ((3 * n).choose n),
        show 4 * (3 * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 1)) ≤
          27 * (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) by nlinarith [Nat.cast_nonneg (α := ℝ) n]]
    rw [pow_succ']; exact hrat.trans (mul_le_mul_of_nonneg_left ih (by positivity))

private noncomputable def raneyThreeFun (t : ℝ) : ℝ := ∑' n : ℕ, (Nat.raneyCatalan 3 n : ℝ) * t ^ n
private noncomputable def raneyThreeDeriv (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (Nat.raneyCatalan 3 (n + 1) : ℝ) * t ^ n
private noncomputable def cubicBinomLogCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((3 * n).choose n : ℝ) / (n : ℝ)
private noncomputable def cubicBinomLogFun (t : ℝ) : ℝ := ∑' n : ℕ, cubicBinomLogCoeff n * t ^ n
private noncomputable def cubicBinomLogDeriv (t : ℝ) : ℝ :=
  ∑' p : ℕ, ((p + 1 : ℕ) : ℝ) * cubicBinomLogCoeff (p + 1) * t ^ p

private lemma raneyThreeFun_cubic {t : ℝ} (ht : |t| < 4 / 27) :
    1 + t * raneyThreeFun t ^ 3 = raneyThreeFun t := by
  let f : ℕ → ℝ := fun n ↦ (Nat.raneyCatalan 3 n : ℝ) * t ^ n
  have hf_norm : Summable fun n : ℕ ↦ ‖f n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (r := (27 / 4 : ℝ) * |t|) (by positivity) (by linarith))
    dsimp [f]; rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _), mul_pow]
    have hle := Nat.le_mul_of_pos_left (Nat.raneyCatalan 3 n) (by omega : 0 < 2 * n + 1)
    rw [two_mul_add_one_mul_raneyCatalan_three n] at hle
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hle).trans (choose_three_mul_le_pow n)) (pow_nonneg (abs_nonneg t) n)
  let S₁ : PowerSeries ℕ := PowerSeries.raneyCatalanSeries 3
  let S₂ : PowerSeries ℕ := S₁ * S₁; let S₃ : PowerSeries ℕ := S₂ * S₁
  let f₂ : ℕ → ℝ := fun n ↦ ∑ kl ∈ antidiagonal n, f kl.1 * f kl.2
  have hf₂_eq (n : ℕ) : f₂ n = ((PowerSeries.coeff n S₂ : ℕ) : ℝ) * t ^ n := by
    dsimp [f₂, f, S₂]; rw [PowerSeries.coeff_mul, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add, PowerSeries.coeff_raneyCatalanSeries,
      PowerSeries.coeff_raneyCatalanSeries]; push_cast; ring
  have hf₂_norm : Summable fun n : ℕ ↦ ‖f₂ n‖ :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hf_norm
  have hcube : raneyThreeFun t ^ 3 = ∑' n : ℕ, (Nat.raneyCatalan 3 (n + 1) : ℝ) * t ^ n := by
    rw [raneyThreeFun, pow_three, ← mul_assoc,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hf_norm,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf₂_norm hf_norm]
    congr 1; ext n
    have h3 : PowerSeries.coeff n S₃ = Nat.raneyCatalan 3 (n + 1) := by
      have hc := congrArg (PowerSeries.coeff (n + 1))
        (PowerSeries.raneyCatalanSeries_eq_one_add_X_mul_pow 3)
      simpa [S₃, S₂, S₁, pow_three, mul_assoc, PowerSeries.coeff_succ_X_mul] using hc.symm
    rw [← h3, PowerSeries.coeff_mul, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [hf₂_eq kl.1]; dsimp [f, S₁]
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add, PowerSeries.coeff_raneyCatalanSeries]
    push_cast; ring
  have hshift := (hasSum_nat_add_iff' 1).mpr hf_norm.of_norm.hasSum
  simp only [f, Finset.sum_range_one, Nat.raneyCatalan_zero_right, Nat.cast_one, pow_zero,
    mul_one] at hshift
  rw [hcube, raneyThreeFun, ← tsum_mul_left, show (fun n : ℕ ↦
      t * ((Nat.raneyCatalan 3 (n + 1) : ℝ) * t ^ n)) =
      fun n : ℕ ↦ (Nat.raneyCatalan 3 (n + 1) : ℝ) * t ^ (n + 1) by ext n; rw [pow_succ]; ring,
    hshift.tsum_eq]; ring

private lemma summable_succ_mul_of_le_pow {b : ℕ → ℝ} (M : ℝ) {r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r)
    (hMr : M * r < 1) (hb : ∀ n, |b (n + 1)| ≤ M ^ (n + 1)) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |b (n + 1)| * r ^ n := by
  have hg : Summable fun n : ℕ ↦ M * (((n : ℝ) + 1) * (M * r) ^ n) :=
    (((summable_pow_mul_geometric_of_norm_lt_one (r := M * r) 1
      (by rw [Real.norm_of_nonneg (by positivity)]; linarith)).add
      (summable_geometric_of_lt_one (r := M * r) (by positivity) hMr)).mul_left M).congr
      fun n ↦ by simp [pow_one, add_mul]
  refine hg.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hc := hb n; rw [pow_succ'] at hc
  calc ((n + 1 : ℕ) : ℝ) * |b (n + 1)| * r ^ n ≤ ((n + 1 : ℕ) : ℝ) * (M * M ^ n) * r ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
        (pow_nonneg hr0 n)
    _ = M * (((n : ℝ) + 1) * (M * r) ^ n) := by push_cast; rw [mul_pow]; ring

private lemma summable_raneyThreeDeriv (r : ℝ) (hr0 : 0 ≤ r) (hrr : r < 4 / 27) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |(Nat.raneyCatalan 3 (n + 1) : ℝ)| * r ^ n :=
  summable_succ_mul_of_le_pow (b := fun n ↦ (Nat.raneyCatalan 3 n : ℝ)) (27 / 4) (by norm_num) hr0
    (by linarith) fun n ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hle : Nat.raneyCatalan 3 (n + 1) ≤ (2 * (n + 1) + 1) * Nat.raneyCatalan 3 (n + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [two_mul_add_one_mul_raneyCatalan_three (n + 1)] at hle
      exact (Nat.cast_le.mpr hle).trans (choose_three_mul_le_pow (n + 1))

private lemma summable_cubicBinomLogDeriv (r : ℝ) (hr0 : 0 ≤ r) (hrr : r < 4 / 27) :
    Summable fun p : ℕ ↦ ((p + 1 : ℕ) : ℝ) * |cubicBinomLogCoeff (p + 1)| * r ^ p := by
  refine (((summable_geometric_of_lt_one (r := (27 / 4 : ℝ) * r) (by positivity)
    (by linarith)).mul_left (27 / 4)).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_)
  rw [cubicBinomLogCoeff, ite_eq_right (Nat.succ_ne_zero p), abs_div,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < (p + 1 : ℕ)),
    mul_div_cancel₀ _ (by positivity : ((p + 1 : ℕ) : ℝ) ≠ 0), mul_pow, ← mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_right (choose_three_mul_le_pow (p + 1)) (pow_nonneg hr0 p)

private lemma cubic_map_lt {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1 / 3) :
    |u * (1 - u) ^ 2| < 4 / 27 := by
  have hdiff : 4 / 27 - u * (1 - u) ^ 2 = (1 - 3 * u) ^ 2 * (4 - 3 * u) / 27 := by ring
  have hpos := div_pos (mul_pos (sq_pos_of_pos (by linarith : 0 < 1 - 3 * u))
    (by linarith : 0 < 4 - 3 * u)) (by norm_num : (0 : ℝ) < 27)
  rw [abs_of_nonneg (by positivity)]; linarith

private lemma hasDerivAt_cubic_map (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v * (1 - v) ^ 2) ((1 - u) * (1 - 3 * u)) u :=
  (((hasDerivAt_id u).mul (((hasDerivAt_id u).const_sub 1).pow 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [id, Pi.pow_apply]; ring)

private lemma raneyThreeFun_comp_cubic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1 / 3) :
    raneyThreeFun (u * (1 - u) ^ 2) = 1 / (1 - u) := by
  have hcont : ContinuousOn (fun v : ℝ ↦ raneyThreeFun (v * (1 - v) ^ 2)) (Icc 0 u) := fun v hv ↦ by
    have hd1 : HasDerivAt raneyThreeFun (raneyThreeDeriv (v * (1 - v) ^ 2)) (v * (1 - v) ^ 2) :=
      (hasDerivAt_powerSeries_on_ball (fun n ↦ (Nat.raneyCatalan 3 n : ℝ)) (by norm_num)
        summable_raneyThreeDeriv (cubic_map_lt hv.1 (hv.2.trans_lt hu1))).2
    exact ((hd1.comp v (hasDerivAt_cubic_map v)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).continuousAt.continuousWithinAt
  have hlt32 : raneyThreeFun (u * (1 - u) ^ 2) < 3 / 2 := by
    by_contra hge; push Not at hge
    have h0_val : raneyThreeFun (0 * (1 - 0) ^ 2) = 1 := by
      rw [raneyThreeFun, zero_mul, show (fun n : ℕ ↦ (Nat.raneyCatalan 3 n : ℝ) * (0 : ℝ) ^ n) =
        fun n ↦ if n = 0 then 1 else 0 by ext n; rcases n with _ | n <;> simp, tsum_ite_eq]
    obtain ⟨v, hv, hv_eq⟩ := intermediate_value_Icc hu0 hcont
      (show (3 / 2 : ℝ) ∈ Icc (raneyThreeFun (0 * (1 - 0) ^ 2))
        (raneyThreeFun (u * (1 - u) ^ 2)) by rw [h0_val]; exact ⟨by norm_num, hge⟩)
    dsimp only at hv_eq
    have hcub := raneyThreeFun_cubic (cubic_map_lt hv.1 (hv.2.trans_lt hu1))
    rw [hv_eq] at hcub
    have hv_lt := cubic_map_lt hv.1 (hv.2.trans_lt hu1)
    rw [abs_of_nonneg (by have := hv.1; positivity)] at hv_lt; linarith
  have hcub := raneyThreeFun_cubic (cubic_map_lt hu0 hu1)
  set S₀ : ℝ := 1 / (1 - u); have h1u : 0 < 1 - u := by linarith
  have hS₀_cub : 1 + u * (1 - u) ^ 2 * S₀ ^ 3 = S₀ := by dsimp [S₀]; field_simp [h1u.ne']; ring
  have hfac : (raneyThreeFun (u * (1 - u) ^ 2) - S₀) *
      (u * (1 - u) ^ 2 * (raneyThreeFun (u * (1 - u) ^ 2) ^ 2 +
        raneyThreeFun (u * (1 - u) ^ 2) * S₀ + S₀ ^ 2) - 1) = 0 := by
    linear_combination hcub - hS₀_cub
  have hS₀_lt : S₀ < 3 / 2 := by dsimp [S₀]; rw [div_lt_iff₀ h1u]; linarith
  have hG_nn : 0 ≤ raneyThreeFun (u * (1 - u) ^ 2) :=
    tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) n)
  have hquad_lt : raneyThreeFun (u * (1 - u) ^ 2) ^ 2 +
      raneyThreeFun (u * (1 - u) ^ 2) * S₀ + S₀ ^ 2 < 27 / 4 := by
    nlinarith [hlt32, hS₀_lt, hG_nn, div_pos zero_lt_one h1u]
  have hψ_le : u * (1 - u) ^ 2 ≤ 4 / 27 := by
    have h := cubic_map_lt hu0 hu1; rw [abs_of_nonneg (by positivity)] at h; exact h.le
  have hlt1 := (mul_le_mul_of_nonneg_right hψ_le (by positivity)).trans_lt
    (show (4 / 27 : ℝ) * (raneyThreeFun (u * (1 - u) ^ 2) ^ 2 +
      raneyThreeFun (u * (1 - u) ^ 2) * S₀ + S₀ ^ 2) < 1 by linarith)
  rcases mul_eq_zero.mp hfac with h | h <;> linarith

private lemma cubicBinomLogDeriv_comp_cubic {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 3)) :
    cubicBinomLogDeriv (u * (1 - u) ^ 2) * ((1 - u) * (1 - 3 * u)) = 3 / (1 - u) := by
  set x : ℝ := u * (1 - u) ^ 2
  have hu_lt : |x| < 4 / 27 := cubic_map_lt hu.1.le hu.2
  have hx_pos : 0 < x := mul_pos hu.1 (sq_pos_of_pos (by linarith [hu.2]))
  have hd_pow : HasDerivAt raneyThreeFun (raneyThreeDeriv x) x :=
    (hasDerivAt_powerSeries_on_ball (fun n ↦ (Nat.raneyCatalan 3 n : ℝ)) (by norm_num)
      summable_raneyThreeDeriv hu_lt).2
  have hd_lhs : HasDerivAt (fun v ↦ raneyThreeFun (v * (1 - v) ^ 2))
      (raneyThreeDeriv x * ((1 - u) * (1 - 3 * u))) u :=
    (hd_pow.comp u (hasDerivAt_cubic_map u)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd_rhs : HasDerivAt (fun v : ℝ ↦ 1 / (1 - v)) (1 / (1 - u) ^ 2) u :=
    ((((hasDerivAt_id u).const_sub 1).inv (by linarith [hu.2] : 1 - u ≠ 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [one_div])).congr_deriv (by dsimp only [id]; ring)
  have hev : (fun v : ℝ ↦ 1 / (1 - v)) =ᶠ[𝓝 u] fun v ↦ raneyThreeFun (v * (1 - v) ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (raneyThreeFun_comp_cubic hv.1.le hv.2).symm
  have hGf'_u : raneyThreeDeriv x * ((1 - u) * (1 - 3 * u)) = 1 / (1 - u) ^ 2 :=
    (hd_lhs.congr_of_eventuallyEq hev).unique hd_rhs
  have hs_Gf : HasSum (fun n : ℕ ↦ (Nat.raneyCatalan 3 n : ℝ) * x ^ n) (raneyThreeFun x) :=
    (hasDerivAt_powerSeries_on_ball (fun n ↦ (Nat.raneyCatalan 3 n : ℝ)) (by norm_num)
      summable_raneyThreeDeriv hu_lt).1.hasSum
  have hs1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (Nat.raneyCatalan 3 (n + 1) : ℝ) * x ^ n)
      (raneyThreeDeriv x) :=
    ((summable_raneyThreeDeriv x hx_pos.le (by rwa [abs_of_pos hx_pos] at hu_lt)).congr fun n ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]).hasSum
  have hs_Gf' : HasSum (fun n : ℕ ↦ 2 * ((n : ℝ) * (Nat.raneyCatalan 3 n : ℝ) * x ^ n))
      (2 * x * raneyThreeDeriv x) := by
    have hmul := (hs1.mul_left (2 * x)).congr_fun
      (g := fun n : ℕ ↦ 2 * (((n + 1 : ℕ) : ℝ) * (Nat.raneyCatalan 3 (n + 1) : ℝ) * x ^ (n + 1)))
      fun n ↦ by rw [pow_succ]; ring
    rw [show 2 * x * raneyThreeDeriv x = 2 * x * raneyThreeDeriv x -
      ∑ i ∈ Finset.range 1, 2 * ((i : ℝ) * (Nat.raneyCatalan 3 i : ℝ) * x ^ i) by simp] at hmul
    exact (hasSum_nat_add_iff' 1).mp hmul
  have h3m_sum : HasSum (fun n : ℕ ↦ ((3 * n).choose n : ℝ) * x ^ n)
      (2 * x * raneyThreeDeriv x + raneyThreeFun x) :=
    (hs_Gf'.add hs_Gf).congr_fun fun n ↦ by
      have hrc := two_mul_add_one_mul_raneyCatalan_three n
      linear_combination x ^ n * (by exact_mod_cast hrc.symm :
        ((3 * n).choose n : ℝ) = (2 * (n : ℝ) + 1) * (Nat.raneyCatalan 3 n : ℝ))
  have hshift := (hasSum_nat_add_iff' 1).mpr h3m_sum
  simp only [Finset.sum_range_one, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    mul_one] at hshift
  have hs_sc : HasSum (fun p : ℕ ↦ ((p + 1 : ℕ) : ℝ) * cubicBinomLogCoeff (p + 1) * x ^ p)
      (cubicBinomLogDeriv x) :=
    ((summable_cubicBinomLogDeriv x hx_pos.le (by rwa [abs_of_pos hx_pos] at hu_lt)).congr
      fun p ↦ by
        have hnn : 0 ≤ cubicBinomLogCoeff (p + 1) := by
          rw [cubicBinomLogCoeff, ite_eq_right (Nat.succ_ne_zero p)]; positivity
        rw [abs_of_nonneg hnn]).hasSum
  have hSf'_u : cubicBinomLogDeriv x * x = 2 * x * raneyThreeDeriv x + raneyThreeFun x - 1 :=
    (hs_sc.mul_right x).unique (hshift.congr_fun fun p ↦ by
      rw [cubicBinomLogCoeff, ite_eq_right (Nat.succ_ne_zero p), pow_succ,
        mul_div_cancel₀ _ (by positivity : ((p + 1 : ℕ) : ℝ) ≠ 0), mul_assoc])
  rw [show raneyThreeFun x = 1 / (1 - u) from raneyThreeFun_comp_cubic hu.1.le hu.2] at hSf'_u
  have h1u_ne : 1 - u ≠ 0 := by linarith [hu.2]
  have hx_def : x = u * (1 - u) ^ 2 := rfl
  apply mul_left_cancel₀ hx_pos.ne'
  calc x * (cubicBinomLogDeriv x * ((1 - u) * (1 - 3 * u)))
      = 2 * x * (raneyThreeDeriv x * ((1 - u) * (1 - 3 * u))) +
          (1 / (1 - u) - 1) * ((1 - u) * (1 - 3 * u)) := by
            linear_combination ((1 - u) * (1 - 3 * u)) * hSf'_u
    _ = x * (3 / (1 - u)) := by rw [hGf'_u, hx_def]; field_simp [h1u_ne]; ring

/-- Cubic binomial logarithmic generating series at `w * (1 - w) ^ 2` for `0 ≤ w < 1 / 3`. -/
theorem hasSum_choose_three_mul_pow_div_of_cubic {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1 / 3) :
    HasSum (fun p : ℕ ↦ ((3 * (p + 1)).choose (p + 1) : ℝ) * (w * (1 - w) ^ 2) ^ (p + 1) /
      ((p + 1 : ℕ) : ℝ)) (-3 * log (1 - w)) := by
  rcases eq_or_lt_of_le hw0 with rfl | hw_pos
  · convert hasSum_zero using 1
    · ext p; simp [zero_pow]
    · simp
  · let H : ℝ → ℝ := fun u ↦ cubicBinomLogFun (u * (1 - u) ^ 2) + 3 * log (1 - u)
    have hSf_deriv {t : ℝ} (ht : |t| < 4 / 27) :
        HasDerivAt cubicBinomLogFun (cubicBinomLogDeriv t) t :=
      (hasDerivAt_powerSeries_on_ball cubicBinomLogCoeff (by norm_num)
        summable_cubicBinomLogDeriv ht).2
    have hH_deriv (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) w) : HasDerivAt H 0 u := by
      have hu' : u ∈ Ioo (0 : ℝ) (1 / 3) := ⟨hu.1, hu.2.trans hw1⟩
      have hd1 := ((hSf_deriv (cubic_map_lt hu'.1.le hu'.2)).comp u
        (hasDerivAt_cubic_map u)).congr_deriv (cubicBinomLogDeriv_comp_cubic hu')
      have hd2 : HasDerivAt (fun v ↦ 3 * log (1 - v)) (-3 / (1 - u)) u :=
        ((((hasDerivAt_id u).const_sub 1).log (by dsimp only [id]; linarith [hu'.2])).const_mul 3)
          |>.congr_deriv (by dsimp only [id]; ring)
      exact ((hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have hH_cont : ContinuousOn H (Icc 0 w) := fun u hu ↦ by
      have hd1 := ((hSf_deriv (cubic_map_lt hu.1 (hu.2.trans_lt hw1))).comp u
        (hasDerivAt_cubic_map u)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hd2 : HasDerivAt (fun v ↦ 3 * log (1 - v)) _ u :=
        (((hasDerivAt_id u).const_sub 1).log (by dsimp only [id]; linarith [hu.2, hw1])).const_mul 3
      exact ((hd1.add hd2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).continuousAt.continuousWithinAt
    obtain ⟨_, _, hc⟩ := exists_ratio_hasDerivAt_eq_ratio_slope H (fun _ ↦ 0) hw_pos hH_cont
      hH_deriv id (fun _ ↦ 1) continuousOn_id (fun x _ ↦ hasDerivAt_id x)
    have hH0 : H 0 = 0 := by
      have hz : (fun n : ℕ ↦ cubicBinomLogCoeff n * (0 : ℝ) ^ n) = fun _ ↦ 0 := by
        ext n; rcases n with _ | n <;> simp [cubicBinomLogCoeff]
      simp [H, cubicBinomLogFun, hz]
    have hHw : cubicBinomLogFun (w * (1 - w) ^ 2) = -3 * log (1 - w) := by
      dsimp [H] at hc hH0; linarith
    have hsum_w : HasSum (fun n : ℕ ↦ cubicBinomLogCoeff n * (w * (1 - w) ^ 2) ^ n)
        (cubicBinomLogFun (w * (1 - w) ^ 2)) :=
      (hasDerivAt_powerSeries_on_ball cubicBinomLogCoeff (by norm_num)
        summable_cubicBinomLogDeriv (cubic_map_lt hw0 hw1)).1.hasSum
    rw [hHw] at hsum_w; have hs := (hasSum_nat_add_iff' 1).mpr hsum_w
    simp only [Finset.sum_range_one, cubicBinomLogCoeff, ↓reduceIte, zero_mul, sub_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false] at hs
    exact hs.congr_fun fun p ↦ by ring

/-- Cubic binomial logarithmic generating series at `2 * (batirCosNode m k + 1) / 27` for
`k < m / 2`. -/
theorem hasSum_choose_three_mul_batirLambda_pow_div {m k : ℕ} (hk : k < m / 2) :
    HasSum (fun p : ℕ ↦ ((3 * (p + 1)).choose (p + 1) : ℝ) *
      (2 * (batirCosNode m k + 1) / 27) ^ (p + 1) / ((p + 1 : ℕ) : ℝ))
      (2 * log (sin (1 / 3 * arcsin √((1 + batirCosNode m k) / 2))) -
        log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode m k) / 2)) + 1) +
        log 2 + 3 * log 3 - log (batirCosNode m k + 1)) := by
  set c : ℝ := batirCosNode m k; set s : ℝ := √((1 + c) / 2)
  have hc_gt : -1 < c := neg_one_lt_batirCosNode hk; have hc_lt : c < 1 := batirCosNode_lt_one hk
  have hs_pos : 0 < s := sqrt_pos.mpr (by linarith)
  have hs_lt : s < 1 := by
    nlinarith [show s ^ 2 < 1 by dsimp [s]; rw [sq_sqrt (by linarith)]; linarith]
  set α : ℝ := 1 / 3 * arcsin s
  have hα_pos : 0 < α := by dsimp [α]; linarith [arcsin_pos.mpr hs_pos]
  have hα_lt : α < π / 6 := by dsimp [α]; linarith [arcsin_lt_pi_div_two.mpr hs_lt]
  have hsinα_pos : 0 < sin α := sin_pos_of_pos_of_lt_pi hα_pos (by linarith [pi_pos])
  have hsinα_lt : sin α < 1 / 2 := by
    rw [← sin_pi_div_six]
    exact strictMonoOn_sin ⟨by linarith [pi_pos], hα_lt.le.trans (by linarith [pi_pos])⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hα_lt
  set w : ℝ := 4 / 3 * sin α ^ 2
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : w < 1 / 3 := by dsimp [w]; nlinarith [hsinα_pos, hsinα_lt]
  have hcos2α : 2 * cos (2 * α) + 1 = 3 - 4 * sin α ^ 2 := by
    rw [show 2 * α = α + α by ring, cos_add, ← sq, ← sq]; linear_combination 2 * cos_sq_add_sin_sq α
  have h1w : 1 - w = (2 * cos (2 * α) + 1) / 3 := by rw [hcos2α]; dsimp [w]; ring
  have h2cos_pos : 0 < 2 * cos (2 * α) + 1 := by linarith [show 0 < 1 - w by linarith]
  have htriple : sin α * (2 * cos (2 * α) + 1) = s := by
    rw [hcos2α, ← sin_arcsin (by linarith : -1 ≤ s) hs_lt.le,
      ← show 3 * α = arcsin s by dsimp [α]; ring, sin_three_mul]; ring
  have hcubic : w * (1 - w) ^ 2 = 2 * (c + 1) / 27 := by
    rw [h1w]; dsimp [w, s]
    have ht2 : (sin α * (2 * cos (2 * α) + 1)) ^ 2 = s ^ 2 := by rw [htriple]
    rw [show 4 / 3 * sin α ^ 2 * ((2 * cos (2 * α) + 1) / 3) ^ 2 =
      4 / 27 * (sin α * (2 * cos (2 * α) + 1)) ^ 2 by ring, ht2]
    dsimp [s]; rw [sq_sqrt (by linarith)]; ring
  have hs_cub := hasSum_choose_three_mul_pow_div_of_cubic hw0 hw1
  rw [hcubic] at hs_cub; convert hs_cub using 1
  have hpow3 : (1 - w) ^ 3 = (2 * cos (2 * α) + 1) * (c + 1) / (54 * sin α ^ 2) := by
    have hs2 : s ^ 2 = (1 + c) / 2 := sq_sqrt (by linarith)
    calc (1 - w) ^ 3 = ((2 * cos (2 * α) + 1) / 3) *
          ((sin α * (2 * cos (2 * α) + 1)) ^ 2 / (9 * sin α ^ 2)) := by
            rw [h1w]; field_simp [hsinα_pos.ne']; ring
      _ = (2 * cos (2 * α) + 1) * (c + 1) / (54 * sin α ^ 2) := by
            rw [htriple, hs2]; field_simp [hsinα_pos.ne']; ring
  have hc1_pos : 0 < c + 1 := by linarith
  have hlog3 : 3 * log (1 - w) =
      log (2 * cos (2 * α) + 1) + log (c + 1) - log 2 - 3 * log 3 - 2 * log (sin α) := by
    rw [show 3 * log (1 - w) = log ((1 - w) ^ 3) by rw [log_pow]; push_cast; rfl, hpow3,
      log_div (mul_pos h2cos_pos hc1_pos).ne' (by positivity),
      log_mul h2cos_pos.ne' hc1_pos.ne', log_mul (by norm_num) (pow_ne_zero 2 hsinα_pos.ne'),
      show (54 : ℝ) = 2 * 3 ^ 3 by norm_num, log_mul two_ne_zero (by norm_num), log_pow, log_pow]
    push_cast; ring
  rw [show 2 / 3 * arcsin s = 2 * α by dsimp [α]; ring]; linarith

/-- Cubic binomial logarithmic generating series (`tsum` form) at
`2 * (batirCosNode m k + 1) / 27` for `k < m / 2`. -/
theorem tsum_choose_three_mul_batirLambda_pow_div {m k : ℕ} (hk : k < m / 2) :
    (∑' p : ℕ, ((3 * (p + 1)).choose (p + 1) : ℝ) *
      (2 * (batirCosNode m k + 1) / 27) ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) =
      2 * log (sin (1 / 3 * arcsin √((1 + batirCosNode m k) / 2))) -
        log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode m k) / 2)) + 1) +
        log 2 + 3 * log 3 - log (batirCosNode m k + 1) :=
  (hasSum_choose_three_mul_batirLambda_pow_div hk).tsum_eq

private lemma harmonic_two_mul_sub_bounds (k : ℕ) :
    0 ≤ (harmonic (2 * k) : ℝ) - (harmonic k : ℝ) ∧
      (harmonic (2 * k) : ℝ) - (harmonic k : ℝ) ≤ 1 := by
  have hsum : (harmonic (2 * k) : ℝ) - (harmonic k : ℝ) =
      ∑ i ∈ Finset.Ico k (2 * k), (((i + 1 : ℕ) : ℝ))⁻¹ := by
    rw [harmonic, harmonic, Rat.cast_sum, Rat.cast_sum,
      ← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ 2 * k)]; simp
  rw [hsum]; refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · calc ∑ i ∈ Finset.Ico k (2 * k), (((i + 1 : ℕ) : ℝ))⁻¹
        ≤ ∑ _ ∈ Finset.Ico k (2 * k), ((k : ℝ))⁻¹ :=
          Finset.sum_le_sum fun i hi ↦ inv_anti₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))
            (by exact_mod_cast (show k ≤ i + 1 by have := (Finset.mem_Ico.mp hi).1; omega))
      _ = 1 := by rw [Finset.sum_const, Nat.card_Ico, show 2 * k - k = k by omega, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk0)]

private lemma hasSum_catalan_mul_pow {t : ℝ} (ht : |t| < 1 / 4) :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) * t ^ k)
      (2 / (1 + √(1 - 4 * t))) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    · ext k; rcases k with _ | k <;> simp
    · norm_num
  · have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_ringChoose_one_half_mul_pow
      (show |-4 * t| < 1 by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]; linarith))
    simp only [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one,
      show 1 + -4 * t = 1 - 4 * t by ring] at hs
    have hmul := (hs.mul_left (-1 / (2 * t))).congr_fun
      (g := fun k : ℕ ↦ ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) * t ^ k) fun k ↦ by
      rw [choose_one_half_succ, centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, pow_succ,
        show (-4 * t : ℝ) ^ k = (-1 : ℝ) ^ k * (4 ^ k * t ^ k) by
          rw [show (-4 * t : ℝ) = (-1 : ℝ) * (4 * t) by ring, mul_pow, mul_pow]]
      have hsq : (-1 : ℝ) ^ (k * 2) = 1 := by rw [pow_mul']; norm_num
      field_simp [ht0, show (k : ℝ) + 1 ≠ 0 by positivity, show (4 : ℝ) ^ k ≠ 0 by positivity]
      ring_nf; rw [hsq]; ring
    convert hmul using 1
    field_simp [ht0, show 1 + √(1 - 4 * t) ≠ 0 by linarith [sqrt_nonneg (1 - 4 * t)]]
    nlinarith [sq_sqrt (by linarith [(abs_lt.mp ht).2] : 0 ≤ 1 - 4 * t)]

private noncomputable def chenHarmonicCoeff (k : ℕ) : ℝ :=
  ((2 * k).choose k : ℝ) * ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ))
private noncomputable def chenHarmonicFun (t : ℝ) : ℝ := ∑' k : ℕ, chenHarmonicCoeff k * t ^ k
private noncomputable def chenHarmonicDeriv (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * chenHarmonicCoeff (k + 1) * t ^ k

/-- Chen's harmonic central-binomial generating series (`HasSum` form) on `|x| < 1 / 4`. -/
theorem hasSum_centralBinom_mul_harmonic_sub_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum
      (fun k : ℕ ↦ ((2 * k).choose k : ℝ) * ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ)) * x ^ k)
      (-1 / √(1 - 4 * x) * log ((1 + √(1 - 4 * x)) / 2)) := by
  have ha0 : chenHarmonicCoeff 0 = 0 := by simp [chenHarmonicCoeff]
  have ha_le (k : ℕ) : 0 ≤ chenHarmonicCoeff k ∧ chenHarmonicCoeff k ≤ 4 ^ k := by
    obtain ⟨h0, h1⟩ := harmonic_two_mul_sub_bounds k
    exact ⟨mul_nonneg (Nat.cast_nonneg _) h0, (mul_le_mul_of_nonneg_left h1
      (Nat.cast_nonneg _)).trans (by rw [mul_one]; exact centralBinom_cast_le_four_pow k)⟩
  have ha_rec (k : ℕ) : ((k + 1 : ℕ) : ℝ) * chenHarmonicCoeff (k + 1) =
      2 * (2 * (k : ℝ) + 1) * chenHarmonicCoeff k + ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) := by
    have h := Nat.succ_mul_centralBinom_succ k; simp only [Nat.centralBinom_eq_two_mul_choose] at h
    have hcb : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by exact_mod_cast h
    have hh : (harmonic (2 * (k + 1)) : ℝ) - (harmonic (k + 1) : ℝ) =
        ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ)) +
          1 / (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, harmonic_succ, harmonic_succ, harmonic_succ]
      push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity,
        show 2 * (k : ℝ) + 1 ≠ 0 by positivity, show 2 * (k : ℝ) + 2 ≠ 0 by positivity]; ring
    rw [chenHarmonicCoeff, chenHarmonicCoeff, Nat.cast_add, Nat.cast_one,
      ← mul_assoc ((k : ℝ) + 1), hcb, hh, mul_add, mul_assoc (2 * (2 * (k : ℝ) + 1))]; congr 1
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  have hS'_sum (r : ℝ) (hr0 : 0 ≤ r) (hrr : r < 1 / 4) :
      Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * |chenHarmonicCoeff (k + 1)| * r ^ k :=
    summable_succ_mul_of_le_pow (b := chenHarmonicCoeff) 4 (by norm_num) hr0 (by linarith)
      fun k ↦ by rw [abs_of_nonneg (ha_le (k + 1)).1]; exact (ha_le (k + 1)).2
  have hode {t : ℝ} (ht : |t| < 1 / 4) :
      (1 - 4 * t) * chenHarmonicDeriv t - 2 * chenHarmonicFun t = 2 / (1 + √(1 - 4 * t)) := by
    have hs_S' : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * chenHarmonicCoeff (k + 1) * t ^ k)
        (chenHarmonicDeriv t) :=
      (Summable.of_norm_bounded (hS'_sum |t| (abs_nonneg t) ht) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ))]).hasSum
    have hs_tS' : HasSum (fun k : ℕ ↦ 4 * (k : ℝ) * chenHarmonicCoeff k * t ^ k)
        (4 * t * chenHarmonicDeriv t) := by
      have hmul := (hs_S'.mul_left (4 * t)).congr_fun
        (g := fun k : ℕ ↦ 4 * ((k + 1 : ℕ) : ℝ) * chenHarmonicCoeff (k + 1) * t ^ (k + 1))
        fun k ↦ by rw [pow_succ]; ring
      rw [show 4 * t * chenHarmonicDeriv t = 4 * t * chenHarmonicDeriv t -
        ∑ i ∈ Finset.range 1, 4 * (i : ℝ) * chenHarmonicCoeff i * t ^ i by simp [ha0]] at hmul
      exact (hasSum_nat_add_iff' 1).mp hmul
    have hs_2S : HasSum (fun k : ℕ ↦ 2 * chenHarmonicCoeff k * t ^ k) (2 * chenHarmonicFun t) :=
      (((hasDerivAt_powerSeries_on_ball chenHarmonicCoeff (by norm_num) hS'_sum ht).1.hasSum
        ).mul_left 2).congr_fun fun k ↦ by ring
    have hcomb := ((hs_S'.sub hs_tS').sub hs_2S).congr_fun
      (g := fun k : ℕ ↦ ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) * t ^ k)
      fun k ↦ by linear_combination -t ^ k * ha_rec k
    linarith [hcomb.unique (hasSum_catalan_mul_pow ht)]
  let F : ℝ → ℝ := fun t ↦ √(1 - 4 * t) * chenHarmonicFun t
  let G : ℝ → ℝ := fun t ↦ -log ((1 + √(1 - 4 * t)) / 2)
  have hFG : F x = G x := by
    refine eq_of_hasDerivAt_Ioo (by norm_num : (0 : ℝ) < 1 / 4)
      (f := fun t ↦ 2 / (√(1 - 4 * t) * (1 + √(1 - 4 * t)))) ?_ ?_ ?_ hx
    · have hz : (fun k : ℕ ↦ chenHarmonicCoeff k * (0 : ℝ) ^ k) = fun _ ↦ 0 := by
        ext k; rcases k with _ | k <;> simp [ha0]
      simp [F, G, chenHarmonicFun, hz]
    · intro t ht
      have ht_abs : |t| < 1 / 4 := abs_lt.mpr ht; have h1t : 0 < 1 - 4 * t := by linarith [ht.2]
      have hu : 0 < √(1 - 4 * t) := sqrt_pos.mpr h1t
      have hSd : HasDerivAt chenHarmonicFun (chenHarmonicDeriv t) t :=
        (hasDerivAt_powerSeries_on_ball chenHarmonicCoeff (by norm_num) hS'_sum ht_abs).2
      refine ((hasDerivAt_sqrt_one_sub_four t h1t).mul hSd).congr_deriv ?_
      have hcalc : (-2 / √(1 - 4 * t)) * chenHarmonicFun t +
          √(1 - 4 * t) * chenHarmonicDeriv t =
          ((1 - 4 * t) * chenHarmonicDeriv t - 2 * chenHarmonicFun t) / √(1 - 4 * t) := by
        field_simp [hu.ne']; linear_combination chenHarmonicDeriv t * sq_sqrt h1t.le
      rw [hcalc, hode ht_abs, div_div, mul_comm (1 + √(1 - 4 * t))]
    · intro t ht; have h1t : 0 < 1 - 4 * t := by linarith [ht.2]
      have hu : 0 < √(1 - 4 * t) := sqrt_pos.mpr h1t
      exact (((((hasDerivAt_sqrt_one_sub_four t h1t).const_add 1).div_const 2).log
        (by positivity : (1 + √(1 - 4 * t)) / 2 ≠ 0)).neg).congr_deriv
        (by field_simp [hu.ne', show 1 + √(1 - 4 * t) ≠ 0 by linarith])
  have hu_pos : 0 < √(1 - 4 * x) := sqrt_pos.mpr (by linarith [(abs_lt.mp hx).2])
  have hSx : chenHarmonicFun x = -1 / √(1 - 4 * x) * log ((1 + √(1 - 4 * x)) / 2) := by
    dsimp [F, G] at hFG
    rw [(eq_div_iff_mul_eq hu_pos.ne').mpr
      (by linarith : chenHarmonicFun x * √(1 - 4 * x) = -log ((1 + √(1 - 4 * x)) / 2))]; ring
  have hsum_x : HasSum (fun k : ℕ ↦ chenHarmonicCoeff k * x ^ k) (chenHarmonicFun x) :=
    (hasDerivAt_powerSeries_on_ball chenHarmonicCoeff (by norm_num) hS'_sum hx).1.hasSum
  rwa [hSx] at hsum_x

/-- Chen's harmonic central-binomial generating series (`tsum` form) on `|x| < 1 / 4`. -/
theorem tsum_centralBinom_mul_harmonic_sub_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) * ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ)) * x ^ k) =
      -1 / √(1 - 4 * x) * log ((1 + √(1 - 4 * x)) / 2) :=
  (hasSum_centralBinom_mul_harmonic_sub_mul_pow hx).tsum_eq


end Papers.arxiv_2302_06640
