module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17594.SinhWindowIntegrals

import PaperLib.Analysis.RadonTransform.BesselZero
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-!
# Half-Line Aliasing Estimates for `φ̂_sinh`

Outer-lobe integration-by-parts and uniform half-line aliasing tail bounds for the Fourier
transform `φ̂_sinh`, supporting `\label{Thm:error-sinhregShannon}` in Section 4 of Melanie
Kircheis, Daniel Potts, and Manfred Tasche, *On numerical realizations of Shannon's sampling
theorem* (`arXiv:2306.17594`), under standard Lean axioms.

## Main declarations

* `sinh_outer_small_le`: Gamma-bound estimate on outer intervals `[a, b]` (`1 ≤ a ≤ b`).
* `sinh_outer_ibp_le`: integration-by-parts estimate via `-J_0(β √(w² - 1)) / w` for `1 < a ≤ b`.
* `sinh_halfline_aliasing_le`: uniform `11 exp (-β)` half-line aliasing tail bound.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2306_17594

/-! ### 1. Outer-Lobe Bounds via Gamma Estimate and Integration by Parts -/

/-- Gamma-bound estimate on an outer interval `[a, b]` with `1 ≤ a ≤ b`. -/
theorem sinh_outer_small_le {β : ℝ} (hβ : 0 < β) {g_all : ℝ → ℝ}
    (hg_cont : Continuous g_all)
    (hg_out : ∀ w : ℝ, 1 < |w| →
      g_all w = Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
        Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)))
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |(β / (Real.pi * Real.sinh β)) * ∫ w in a..b, g_all w| ≤
      (b - a) * (β ^ 2 / (4 * Real.sinh β)) := by
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hpref_pos : 0 < β / (Real.pi * Real.sinh β) := by positivity
  rw [abs_mul, abs_of_pos hpref_pos]
  have hle : |∫ w in a..b, g_all w| ≤ (b - a) * (Real.pi * β / 4) := by
    calc |∫ w in a..b, g_all w|
        ≤ ∫ w in a..b, |g_all w| := intervalIntegral.abs_integral_le_integral_abs hab
      _ = ∫ w in Ioc a b, |g_all w| := intervalIntegral.integral_of_le hab
      _ ≤ ∫ _ in Ioc a b, (Real.pi * β / 4) := by
          refine setIntegral_mono_on
            (hg_cont.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc fun w hw ↦ ?_
          have hw1 : 1 < w := lt_of_le_of_lt ha hw.1
          have hwa : 1 < |w| := by rw [abs_of_pos (by linarith)]; exact hw1
          rw [hg_out w hwa]
          have hr_pos : 0 < Real.sqrt (w ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
          have hJ1 := Real.abs_besselJ_le_div_Gamma (ν := 1) (x := β * Real.sqrt (w ^ 2 - 1))
            (by norm_num) (mul_pos hβ hr_pos)
          have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
            simpa using Real.Gamma_nat_eq_factorial 1
          rw [hG2, Real.rpow_one, div_one] at hJ1
          rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (by positivity))]
          calc Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
                |Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))|
              ≤ Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) * (β * Real.sqrt (w ^ 2 - 1) / 2) :=
                mul_le_mul_of_nonneg_left hJ1 (by positivity)
            _ = Real.pi * β / 4 := by field_simp [hr_pos.ne']; ring
      _ = (b - a) * (Real.pi * β / 4) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  calc (β / (Real.pi * Real.sinh β)) * |∫ w in a..b, g_all w|
      ≤ (β / (Real.pi * Real.sinh β)) * ((b - a) * (Real.pi * β / 4)) :=
        mul_le_mul_of_nonneg_left hle hpref_pos.le
    _ = (b - a) * (β ^ 2 / (4 * Real.sinh β)) := by
        field_simp [Real.pi_ne_zero, hsinhβ_pos.ne']

/-- Integration-by-parts outer-lobe estimate via `F(w) = -J_0(β √(w² - 1)) / w` for `1 < a ≤ b`.
-/
theorem sinh_outer_ibp_le {β : ℝ} (hβ : 0 < β) {g_all : ℝ → ℝ}
    (hg_out : ∀ w : ℝ, 1 < |w| →
      g_all w = Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
        Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)))
    {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    let F : ℝ → ℝ := fun w ↦ -Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w
    |(β / (Real.pi * Real.sinh β)) * ∫ w in a..b, g_all w| ≤
      (1 / (2 * Real.sinh β)) * (|F a| + |F b| + (1 / a - 1 / b)) := by
  intro F
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hw_gt1 : ∀ w ∈ uIcc a b, 1 < w := fun w hw ↦ by
    rw [uIcc_of_le hab] at hw; exact lt_of_lt_of_le ha hw.1
  have hJ0_cont : Continuous (Real.besselJ 0) := by
    simpa [Nat.cast_zero] using Real.continuous_besselJ_natCast 0
  have hJ1_cont : Continuous (Real.besselJ 1) := by
    simpa [Nat.cast_one] using Real.continuous_besselJ_natCast 1
  have hF_deriv : ∀ w ∈ uIcc a b, HasDerivAt F
      (β / Real.sqrt (w ^ 2 - 1) * Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)) +
        Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w ^ 2) w := by
    intro w hw
    have hw1 : 1 < w := hw_gt1 w hw
    have hw0 : w ≠ 0 := by linarith
    have hw2_pos : 0 < w ^ 2 - 1 := by nlinarith
    have hr_pos : 0 < Real.sqrt (w ^ 2 - 1) := Real.sqrt_pos.mpr hw2_pos
    have hsq_deriv : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * w) w :=
      ((hasDerivAt_pow 2 w).sub_const (1 : ℝ)).congr_deriv (by norm_num)
    have hr_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - 1))
        (2 * w / (2 * Real.sqrt (w ^ 2 - 1))) w := hsq_deriv.sqrt hw2_pos.ne'
    have hbr_deriv : HasDerivAt (fun x : ℝ ↦ β * Real.sqrt (x ^ 2 - 1))
        (β * (2 * w / (2 * Real.sqrt (w ^ 2 - 1)))) w := hr_deriv.const_mul β
    have hJ0_deriv : HasDerivAt (fun x : ℝ ↦ Real.besselJ 0 (β * Real.sqrt (x ^ 2 - 1)))
        ((-Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))) *
          (β * (2 * w / (2 * Real.sqrt (w ^ 2 - 1))))) w :=
      (Real.hasDerivAt_besselJ_zero _).comp w hbr_deriv
    have hdiv := hJ0_deriv.fun_neg.fun_div (hasDerivAt_id w) hw0
    refine hdiv.congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hw0, hr_pos.ne']
    ring
  have hcont_dF : ContinuousOn (fun w : ℝ ↦
      β / Real.sqrt (w ^ 2 - 1) * Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)) +
        Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w ^ 2) (uIcc a b) := by
    refine ContinuousOn.add ?_ ?_
    · refine (continuousOn_const.div (by fun_prop) fun w hw ↦ ?_).mul
        (hJ1_cont.comp (by fun_prop)).continuousOn
      have hw1 := hw_gt1 w hw
      exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
    · refine (hJ0_cont.comp (by fun_prop)).continuousOn.div ((continuous_pow 2).continuousOn)
        fun w hw ↦ ?_
      have hw1 := hw_gt1 w hw
      exact pow_ne_zero 2 (by linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont_dF.intervalIntegrable
  have hrem_int : IntervalIntegrable
      (fun w : ℝ ↦ Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w ^ 2) volume a b := by
    refine ((hJ0_cont.comp (by fun_prop)).continuousOn.div ((continuous_pow 2).continuousOn)
      fun w hw ↦ pow_ne_zero 2 (by have := hw_gt1 w hw; linarith)).intervalIntegrable
  have hmain_int : IntervalIntegrable
      (fun w : ℝ ↦ β / Real.sqrt (w ^ 2 - 1) * Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)))
      volume a b := by
    refine ((continuousOn_const.div (by fun_prop) fun w hw ↦
      (Real.sqrt_pos.mpr (by have := hw_gt1 w hw; nlinarith)).ne').mul
      (hJ1_cont.comp (by fun_prop)).continuousOn).intervalIntegrable
  rw [intervalIntegral.integral_add hmain_int hrem_int] at hftc
  have hg_scaled : (β / (Real.pi * Real.sinh β)) * ∫ w in a..b, g_all w =
      (1 / (2 * Real.sinh β)) *
        ∫ w in a..b, β / Real.sqrt (w ^ 2 - 1) * Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)) := by
    have hint_eq : ∫ w in a..b, g_all w =
        (Real.pi / (2 * β)) *
          ∫ w in a..b,
            β / Real.sqrt (w ^ 2 - 1) * Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      have hw1 := hw_gt1 w hw
      have hwa : 1 < |w| := by rw [abs_of_pos (by linarith)]; exact hw1
      rw [hg_out w hwa]
      field_simp [hβ.ne']
    rw [hint_eq, ← mul_assoc]
    congr 1
    field_simp [hβ.ne', Real.pi_ne_zero, hsinhβ_pos.ne']
  rw [hg_scaled]
  have hmain_eq : (∫ w in a..b,
      β / Real.sqrt (w ^ 2 - 1) * Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))) =
      F b - F a - ∫ w in a..b, Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w ^ 2 := by
    linarith
  rw [hmain_eq, abs_mul, abs_of_pos (div_pos zero_lt_one (by positivity))]
  have hrem_le : |∫ w in a..b, Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w ^ 2| ≤
      1 / a - 1 / b := by
    have hcont_inv : ContinuousOn (fun w : ℝ ↦ 1 / w ^ 2) (uIcc a b) :=
      continuousOn_const.div ((continuous_pow 2).continuousOn)
        fun w hw ↦ pow_ne_zero 2 (by have := hw_gt1 w hw; linarith)
    have hftc_inv : ∫ w in a..b, (1 : ℝ) / w ^ 2 = 1 / a - 1 / b := by
      have hd : ∀ w ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / w ^ 2) w := by
        intro w hw
        have hw0 : w ≠ 0 := by have := hw_gt1 w hw; linarith
        refine ((hasDerivAt_const w (-1 : ℝ)).fun_div (hasDerivAt_id w) hw0).congr_deriv ?_
        simp only [id_eq]; field_simp [hw0]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_inv.intervalIntegrable]
      ring
    calc |∫ w in a..b, Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w ^ 2|
        ≤ ∫ w in a..b, |Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ w in a..b, (1 : ℝ) / w ^ 2 := by
          refine intervalIntegral.integral_mono_on hab hrem_int.abs hcont_inv.intervalIntegrable
            fun w hw ↦ ?_
          have hw_pos : 0 < w := by linarith [hw.1]
          rw [abs_div, abs_of_pos (sq_pos_of_pos hw_pos)]
          have hJ0 : |Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1))| ≤ 1 := by
            simpa using Real.abs_besselJ_natCast_le_one 0 (β * Real.sqrt (w ^ 2 - 1))
          exact div_le_div_of_nonneg_right hJ0 (sq_nonneg w)
      _ = 1 / a - 1 / b := hftc_inv
  have htri : |F b - F a - ∫ w in a..b, Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w ^ 2| ≤
      |F a| + |F b| + (1 / a - 1 / b) := by
    calc |F b - F a - ∫ w in a..b, Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w ^ 2|
        ≤ |F b - F a| + |∫ w in a..b, Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w ^ 2| :=
          abs_sub _ _
      _ ≤ (|F b| + |F a|) + (1 / a - 1 / b) := add_le_add (abs_sub _ _) hrem_le
      _ = |F a| + |F b| + (1 / a - 1 / b) := by ring
  exact mul_le_mul_of_nonneg_left htri (by positivity)

/-! ### 2. Telescoping and Bessel Decay Helpers -/

private lemma inv_sub_inv_ge_of_sq_diff {a b d c : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hba : b ≤ a) (hdiff : (a - b) * (a + b) = d) (hc : c = a ^ 2) :
    (d / 2) * (1 / (c * a)) ≤ 1 / b - 1 / a := by
  have hc_pos : 0 < c := by rw [hc]; positivity
  have hsub : 1 / b - 1 / a = (a - b) / (b * a) := by
    field_simp [ha.ne', hb.ne']
  have hmul_lhs : (d / 2) * (1 / (c * a)) = d / (2 * (c * a)) := by ring
  rw [hsub, hmul_lhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul : (a - b) * (2 * (c * a)) * (a + b) = d * (2 * (c * a)) := by
    calc (a - b) * (2 * (c * a)) * (a + b)
        = ((a - b) * (a + b)) * (2 * (c * a)) := by ring
      _ = d * (2 * (c * a)) := by rw [hdiff]
  have hprod : d * (b * a) * (a + b) ≤ d * (2 * (c * a)) := by
    have h1 : b * (a + b) ≤ 2 * c := by nlinarith
    have hda : 0 ≤ d * a := by positivity
    calc d * (b * a) * (a + b) = (d * a) * (b * (a + b)) := by ring
      _ ≤ (d * a) * (2 * c) := mul_le_mul_of_nonneg_left h1 hda
      _ = d * (2 * (c * a)) := by ring
  have hab_pos : 0 < a + b := by positivity
  nlinarith

private lemma rpow_neg_three_halves_le_sub_inv_sqrt {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : 1 ≤ n := by omega
    push_cast [this]; ring
  have hs1 : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hle_s : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by rw [hsub]; linarith)
  have hdiff_sq :
      (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
    nlinarith [Real.sq_sqrt hn_pos.le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ)), hsub]
  have hrp : (n : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow,
      show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
      ← one_div]
  have hkey := inv_sub_inv_ge_of_sq_diff hs0 hs1 zero_lt_one hle_s hdiff_sq
    (Real.sq_sqrt hn_pos.le).symm
  linarith

private lemma odd_rpow_neg_three_halves_le_sub_inv_sqrt {k : ℕ} (hk : 2 ≤ k) :
    ((2 * k - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      1 / Real.sqrt ((2 * k - 3 : ℕ) : ℝ) - 1 / Real.sqrt ((2 * k - 1 : ℕ) : ℝ) := by
  have hu_ge3 : (3 : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * k - 1)
  have hu_pos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by linarith
  have hv_pos : (0 : ℝ) < ((2 * k - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k - 3)
  have hsub : ((2 * k - 3 : ℕ) : ℝ) = ((2 * k - 1 : ℕ) : ℝ) - 2 := by
    exact_mod_cast (by omega : ((2 * k - 3 : ℕ) : ℤ) = ((2 * k - 1 : ℕ) : ℤ) - 2)
  have hsu : 0 < Real.sqrt ((2 * k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hu_pos
  have hsv : 0 < Real.sqrt ((2 * k - 3 : ℕ) : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hle_s : Real.sqrt ((2 * k - 3 : ℕ) : ℝ) ≤ Real.sqrt ((2 * k - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by rw [hsub]; linarith)
  have hdiff_sq :
      (Real.sqrt ((2 * k - 1 : ℕ) : ℝ) - Real.sqrt ((2 * k - 3 : ℕ) : ℝ)) *
          (Real.sqrt ((2 * k - 1 : ℕ) : ℝ) + Real.sqrt ((2 * k - 3 : ℕ) : ℝ)) = 2 := by
    nlinarith [Real.sq_sqrt hu_pos.le, Real.sq_sqrt hv_pos.le, hsub]
  have hrp : ((2 * k - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
      1 / (((2 * k - 1 : ℕ) : ℝ) * Real.sqrt ((2 * k - 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hu_pos.le, Real.sqrt_eq_rpow,
      show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hu_pos, Real.rpow_one,
      ← one_div]
  have hkey := inv_sub_inv_ge_of_sq_diff hsu hsv zero_lt_two hle_s hdiff_sq
    (Real.sq_sqrt hu_pos.le).symm
  linarith

private lemma sum_range_sub_rev (f : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ Finset.range M, (f j - f (j + 1))) = f 0 - f M := by
  have h1 : (fun j ↦ f j - f (j + 1)) = fun j ↦ (-f (j + 1)) - (-f j) := by
    ext j; ring
  rw [h1, Finset.sum_range_sub (fun j ↦ -f j) M]
  ring

private lemma sinh_W0_bessel_ge_one {β : ℝ} (hβ : 0 < β) (w : ℝ)
    (hw : (if 1 ≤ β then 1 + 1 / β ^ 2 else 1 + 1 / β) ≤ w) :
    1 ≤ β * Real.sqrt (w ^ 2 - 1) := by
  set W₀ : ℝ := if 1 ≤ β then 1 + 1 / β ^ 2 else 1 + 1 / β
  have hW₀_gt1 : 1 < W₀ := by
    dsimp only [W₀]
    split_ifs <;> linarith [show 0 < 1 / β ^ 2 by positivity, show 0 < 1 / β by positivity]
  have hw_gt1 : 1 < w := lt_of_lt_of_le hW₀_gt1 hw
  have hw2_sub : 1 / β ^ 2 ≤ w ^ 2 - 1 := by
    have hW_sq : 1 / β ^ 2 ≤ W₀ ^ 2 - 1 := by
      dsimp only [W₀]
      split_ifs
      · have hne : β ≠ 0 := hβ.ne'
        have heq : (1 + 1 / β ^ 2) ^ 2 - 1 = 1 / β ^ 2 + (1 / β ^ 2 + 1 / β ^ 4) := by
          field_simp [hne]; ring
        rw [heq]
        exact le_add_of_nonneg_right (by positivity)
      · have hne : β ≠ 0 := hβ.ne'
        have heq : (1 + 1 / β) ^ 2 - 1 = 1 / β ^ 2 + 2 / β := by
          field_simp [hne]; ring
        rw [heq]
        exact le_add_of_nonneg_right (by positivity)
    nlinarith
  have hsq : 1 / β ≤ Real.sqrt (w ^ 2 - 1) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / β), one_div, inv_pow, ← one_div]
    exact Real.sqrt_le_sqrt hw2_sub
  have hmul := mul_le_mul_of_nonneg_left hsq hβ.le
  rwa [mul_one_div_cancel hβ.ne'] at hmul

private lemma sinh_outer_besselJ0_decay {β : ℝ} (hβ : 0 < β) {w : ℝ} (hw2 : 2 ≤ w)
    (hwW : (if 1 ≤ β then 1 + 1 / β ^ 2 else 1 + 1 / β) ≤ w) :
    2 * |-Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w| ≤
      (7 / 2) * (1 / Real.sqrt β) * w ^ (-(3 / 2 : ℝ)) := by
  have hw_pos : 0 < w := by linarith
  have hw2_sub : ((4 / 5 : ℝ) * w) ^ 2 ≤ w ^ 2 - 1 := by nlinarith
  have hsq_ge : (4 / 5 : ℝ) * w ≤ Real.sqrt (w ^ 2 - 1) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (4 / 5 : ℝ) * w)]
    exact Real.sqrt_le_sqrt hw2_sub
  have hJ0 := abs_besselJ_zero_le_div_sqrt (sinh_W0_bessel_ge_one hβ w hwW)
  have hsqrt_ge : 2 / Real.sqrt 5 * (Real.sqrt β * Real.sqrt w) ≤
      Real.sqrt (β * Real.sqrt (w ^ 2 - 1)) := by
    have h1 : Real.sqrt (β * ((4 / 5 : ℝ) * w)) ≤ Real.sqrt (β * Real.sqrt (w ^ 2 - 1)) :=
      Real.sqrt_le_sqrt (by nlinarith [hβ])
    have h2 : Real.sqrt (β * ((4 / 5 : ℝ) * w)) =
        (2 / Real.sqrt 5) * (Real.sqrt β * Real.sqrt w) := by
      rw [Real.sqrt_mul hβ.le, Real.sqrt_mul (by positivity),
        show (4 / 5 : ℝ) = 2 ^ 2 / 5 by norm_num, Real.sqrt_div (by positivity),
        Real.sqrt_sq zero_le_two]
      ring
    linarith
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_lt : 3 * Real.sqrt 5 ≤ 7 := by
    have hsq9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hsq9, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hinv_le : 1 / Real.sqrt (β * Real.sqrt (w ^ 2 - 1)) ≤
      (Real.sqrt 5 / 2) / (Real.sqrt β * Real.sqrt w) := by
    have hr_pos : 0 < Real.sqrt (w ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hβ hr_pos)) (by positivity)]
    calc 1 * (Real.sqrt β * Real.sqrt w)
        = (Real.sqrt 5 / 2) * (2 / Real.sqrt 5 * (Real.sqrt β * Real.sqrt w)) := by
          field_simp [hsq5_pos.ne']
      _ ≤ (Real.sqrt 5 / 2) * Real.sqrt (β * Real.sqrt (w ^ 2 - 1)) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
  have hJ0_le : |Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1))| ≤
      (7 / 4) * (1 / Real.sqrt β) * (1 / Real.sqrt w) := by
    calc |Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1))|
        ≤ (3 / 2) * (1 / Real.sqrt (β * Real.sqrt (w ^ 2 - 1))) :=
          hJ0.trans_eq (by ring)
      _ ≤ (3 / 2) * ((Real.sqrt 5 / 2) / (Real.sqrt β * Real.sqrt w)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (3 * Real.sqrt 5 / 4) * (1 / Real.sqrt β) * (1 / Real.sqrt w) := by ring
      _ ≤ (7 / 4) * (1 / Real.sqrt β) * (1 / Real.sqrt w) := by
          have hnn : 0 ≤ (1 / Real.sqrt β) * (1 / Real.sqrt w) := by positivity
          nlinarith
  have hrp : w ^ (-(3 / 2 : ℝ)) = (1 / w) * (1 / Real.sqrt w) := by
    rw [Real.rpow_neg hw_pos.le, Real.sqrt_eq_rpow,
      show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hw_pos, Real.rpow_one]
    field_simp [hw_pos.ne']
  rw [abs_div, abs_neg, abs_of_pos hw_pos, hrp]
  calc 2 * (|Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1))| / w)
      ≤ 2 * (((7 / 4) * (1 / Real.sqrt β) * (1 / Real.sqrt w)) / w) := by gcongr
    _ = (7 / 2) * (1 / Real.sqrt β) * ((1 / w) * (1 / Real.sqrt w)) := by ring

/-! ### 3. Step Bound and Partial-Sum Regimes for Half-Line Aliasing -/

private lemma sinh_halfline_step_le {β : ℝ} (hβ : 0 < β) {g_all : ℝ → ℝ}
    (hg_cont : Continuous g_all)
    (hg_out : ∀ w : ℝ, 1 < |w| →
      g_all w = Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
        Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)))
    {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) :
    let W₀ : ℝ := if 1 ≤ β then 1 + 1 / β ^ 2 else 1 + 1 / β
    let F : ℝ → ℝ := fun w ↦ -Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w
    |(β / (Real.pi * Real.sinh β)) * ∫ w in x..y, g_all w| ≤
      (min y W₀ - min x W₀) * (β ^ 2 / (4 * Real.sinh β)) +
        (1 / (2 * Real.sinh β)) *
          ((if x < W₀ ∧ W₀ < y then |F W₀| else 0) +
            (if W₀ ≤ x then |F x| else 0) +
            (if W₀ < y then |F y| else 0) +
            (1 / max x W₀ - 1 / max y W₀)) := by
  intro W₀ F
  have hW₀_gt1 : 1 < W₀ := by
    dsimp only [W₀]
    split_ifs <;> linarith [show 0 < 1 / β ^ 2 by positivity, show 0 < 1 / β by positivity]
  by_cases hyW : y ≤ W₀
  · have hxW : x ≤ W₀ := le_trans hxy hyW
    have hm1 : min y W₀ = y := min_eq_left hyW
    have hm0 : min x W₀ = x := min_eq_left hxW
    have hM1 : max y W₀ = W₀ := max_eq_right hyW
    have hM0 : max x W₀ = W₀ := max_eq_right hxW
    have h1 : ¬(x < W₀ ∧ W₀ < y) := fun h ↦ absurd h.2 (not_lt.mpr hyW)
    have h3 : ¬(W₀ < y) := not_lt.mpr hyW
    by_cases hx_eq : x = W₀
    · have hxy_eq : x = y := le_antisymm hxy (hx_eq ▸ hyW)
      rw [hm1, hm0, hM1, hM0, hxy_eq, intervalIntegral.integral_same, mul_zero, abs_zero,
        sub_self, sub_self, zero_mul, zero_add, add_zero]
      split_ifs <;> positivity
    · have hx_lt : x < W₀ := lt_of_le_of_ne hxW hx_eq
      have h2 : ¬(W₀ ≤ x) := not_le.mpr hx_lt
      rw [hm1, hm0, hM1, hM0,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3), sub_self]
      simp only [add_zero, mul_zero]
      exact sinh_outer_small_le hβ hg_cont hg_out hx1 hxy
  · push Not at hyW
    by_cases hxW : W₀ ≤ x
    · have hm1 : min y W₀ = W₀ := min_eq_right hyW.le
      have hm0 : min x W₀ = W₀ := min_eq_right hxW
      have hM1 : max y W₀ = y := max_eq_left hyW.le
      have hM0 : max x W₀ = x := max_eq_left hxW
      have h1 : ¬(x < W₀ ∧ W₀ < y) := fun h ↦ absurd h.1 (not_lt.mpr hxW)
      rw [hm1, hm0, hM1, hM0, sub_self, zero_mul, zero_add,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd hxW h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hyW h), zero_add]
      exact sinh_outer_ibp_le hβ hg_out (lt_of_lt_of_le hW₀_gt1 hxW) hxy
    · push Not at hxW
      have hm1 : min y W₀ = W₀ := min_eq_right hyW.le
      have hm0 : min x W₀ = x := min_eq_left hxW.le
      have hM1 : max y W₀ = y := max_eq_left hyW.le
      have hM0 : max x W₀ = W₀ := max_eq_right hxW.le
      have h1 : x < W₀ ∧ W₀ < y := ⟨hxW, hyW⟩
      have h2 : ¬(W₀ ≤ x) := not_le.mpr hxW
      rw [hm1, hm0, hM1, hM0,
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_left_iff.mpr (fun h ↦ absurd hyW h), add_zero]
      have hsplit : ∫ w in x..y, g_all w =
          (∫ w in x..W₀, g_all w) + ∫ w in W₀..y, g_all w :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable x W₀) (hg_cont.intervalIntegrable W₀ y)).symm
      have htri : |(β / (Real.pi * Real.sinh β)) * ∫ w in x..y, g_all w| ≤
          |(β / (Real.pi * Real.sinh β)) * ∫ w in x..W₀, g_all w| +
            |(β / (Real.pi * Real.sinh β)) * ∫ w in W₀..y, g_all w| := by
        rw [hsplit, mul_add]
        exact abs_add_le _ _
      have hs1 := sinh_outer_small_le hβ hg_cont hg_out hx1 hxW.le
      have hs2 := sinh_outer_ibp_le hβ hg_out hW₀_gt1 hyW.le
      linarith

private lemma sinh_halfline_sum_step_le {β : ℝ} (hβ : 0 < β) {b : ℕ → ℝ}
    (hb0 : b 0 = 1) (hb_mono : ∀ k : ℕ, b k ≤ b (k + 1)) (hb_ge1 : ∀ k : ℕ, 1 ≤ b k)
    {g_all : ℝ → ℝ} (hg_cont : Continuous g_all)
    (hg_out : ∀ w : ℝ, 1 < |w| →
      g_all w = Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
        Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)))
    (K : ℕ) :
    let W₀ : ℝ := if 1 ≤ β then 1 + 1 / β ^ 2 else 1 + 1 / β
    let F : ℝ → ℝ := fun w ↦ -Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w
    ∑ k ∈ Finset.range (K + 1),
        |(β / (Real.pi * Real.sinh β)) * ∫ w in (b k)..(b (k + 1)), g_all w| ≤
      (W₀ - 1) * (β ^ 2 / (4 * Real.sinh β)) +
        (1 / (2 * Real.sinh β)) *
          (|F W₀| + 2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) +
        (1 / (2 * Real.sinh β)) * (1 / W₀) := by
  intro W₀ F
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hW₀_gt1 : 1 < W₀ := by
    dsimp only [W₀]
    split_ifs <;> linarith [show 0 < 1 / β ^ 2 by positivity, show 0 < 1 / β by positivity]
  have hsum1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (K + 1)) ↦
    sinh_halfline_step_le hβ hg_cont hg_out (hb_ge1 k) (hb_mono k)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum1
  have htele1 : (∑ k ∈ Finset.range (K + 1), (min (b (k + 1)) W₀ - min (b k) W₀)) =
      min (b (K + 1)) W₀ - min (b 0) W₀ :=
    Finset.sum_range_sub (fun k ↦ min (b k) W₀) (K + 1)
  have htele1_le : (∑ k ∈ Finset.range (K + 1), (min (b (k + 1)) W₀ - min (b k) W₀)) ≤
      W₀ - 1 := by
    rw [htele1, hb0, min_eq_left hW₀_gt1.le]
    linarith [min_le_right (b (K + 1)) W₀]
  have htele2_le :
      (∑ k ∈ Finset.range (K + 1), (1 / max (b k) W₀ - 1 / max (b (k + 1)) W₀)) ≤ 1 / W₀ := by
    rw [sum_range_sub_rev (fun k ↦ 1 / max (b k) W₀) (K + 1), hb0, max_eq_right hW₀_gt1.le]
    have hpos : 0 < 1 / max (b (K + 1)) W₀ :=
      one_div_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_right _ _))
    linarith
  have hmono_iter : ∀ {i j : ℕ}, i ≤ j → b i ≤ b j := fun {i j} hij ↦ by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih => exact le_trans ih (hb_mono r)
  have hW₀_uniq : (∑ k ∈ Finset.range (K + 1),
      if b k < W₀ ∧ W₀ < b (k + 1) then |F W₀| else 0) ≤ |F W₀| := by
    by_cases hex : ∃ k ∈ Finset.range (K + 1), b k < W₀ ∧ W₀ < b (k + 1)
    · obtain ⟨k₀, hk₀, hcond⟩ := hex
      have hsing : ∀ k ∈ Finset.range (K + 1), k ≠ k₀ →
          (if b k < W₀ ∧ W₀ < b (k + 1) then |F W₀| else 0) = 0 := by
        intro k _ hne
        rw [ite_eq_right_iff]
        intro hc
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hc.2, hcond.1, hmono_iter (by omega : k + 1 ≤ k₀)]
        · linarith [hc.1, hcond.2, hmono_iter (by omega : k₀ + 1 ≤ k)]
      rw [Finset.sum_eq_single k₀ hsing (fun h ↦ absurd hk₀ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    · push Not at hex
      have hz : (∑ k ∈ Finset.range (K + 1),
          if b k < W₀ ∧ W₀ < b (k + 1) then |F W₀| else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [ite_eq_right_iff]
        exact fun ⟨h1, h2⟩ ↦ absurd h2 (not_lt.mpr (hex k hk h1))
      rw [hz]
      exact abs_nonneg _
  have hF_sum_comb :
      (∑ k ∈ Finset.range (K + 1), if W₀ ≤ b k then |F (b k)| else 0) +
        (∑ k ∈ Finset.range (K + 1), if W₀ < b (k + 1) then |F (b (k + 1))| else 0) ≤
        2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0 := by
    have hleft : (∑ k ∈ Finset.range (K + 1), if W₀ ≤ b k then |F (b k)| else 0) ≤
        ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0 := by
      have h0 : (if W₀ ≤ b 0 then |F (b 0)| else 0) = 0 := by
        rw [hb0, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hW₀_gt1))]
      have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0_mem : 0 ∉ Finset.Icc 1 K := by simp
      rw [hsplit, Finset.sum_insert h0_mem, h0, zero_add]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ ↦ by split_ifs <;> positivity)
    have hright : (∑ k ∈ Finset.range (K + 1), if W₀ < b (k + 1) then |F (b (k + 1))| else 0) ≤
        ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0 := by
      have hbij : (∑ k ∈ Finset.range (K + 1),
          if W₀ < b (k + 1) then |F (b (k + 1))| else 0) =
          ∑ j ∈ Finset.Icc 1 (K + 1), if W₀ < b j then |F (b j)| else 0 := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
        · intro _ _ _ _ h; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hbij]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hlt hle
      · exact le_rfl
      · exact absurd hlt.le hle
      · positivity
      · exact le_rfl
    linarith
  have hp1 : (∑ k ∈ Finset.range (K + 1), (min (b (k + 1)) W₀ - min (b k) W₀)) *
        (β ^ 2 / (4 * Real.sinh β)) ≤ (W₀ - 1) * (β ^ 2 / (4 * Real.sinh β)) :=
    mul_le_mul_of_nonneg_right htele1_le (by positivity)
  have hp2 : (1 / (2 * Real.sinh β)) *
        ((∑ k ∈ Finset.range (K + 1), if b k < W₀ ∧ W₀ < b (k + 1) then |F W₀| else 0) +
          (∑ k ∈ Finset.range (K + 1), if W₀ ≤ b k then |F (b k)| else 0) +
          (∑ k ∈ Finset.range (K + 1), if W₀ < b (k + 1) then |F (b (k + 1))| else 0) +
          (∑ k ∈ Finset.range (K + 1), (1 / max (b k) W₀ - 1 / max (b (k + 1)) W₀))) ≤
      (1 / (2 * Real.sinh β)) *
        (|F W₀| + 2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) +
      (1 / (2 * Real.sinh β)) * (1 / W₀) := by
    have hcomb : (∑ k ∈ Finset.range (K + 1), if b k < W₀ ∧ W₀ < b (k + 1) then |F W₀| else 0) +
        (∑ k ∈ Finset.range (K + 1), if W₀ ≤ b k then |F (b k)| else 0) +
        (∑ k ∈ Finset.range (K + 1), if W₀ < b (k + 1) then |F (b (k + 1))| else 0) +
        (∑ k ∈ Finset.range (K + 1), (1 / max (b k) W₀ - 1 / max (b (k + 1)) W₀)) ≤
        (|F W₀| + 2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) +
        (1 / W₀) := by linarith
    calc (1 / (2 * Real.sinh β)) * _
        ≤ (1 / (2 * Real.sinh β)) *
            ((|F W₀| + 2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) +
              (1 / W₀)) := mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = _ := by ring
  linarith

private lemma sinh_halfline_large_beta_sum_le {β Δ a₀ : ℝ} (hβ1 : 1 ≤ β) (ha₀ : 1 ≤ a₀)
    (hΔ_ge2 : 2 ≤ Δ) (K : ℕ) :
    let b : ℕ → ℝ := fun k ↦ if k = 0 then 1 else a₀ + ((k - 1 : ℕ) : ℝ) * Δ
    let W₀ : ℝ := if 1 ≤ β then 1 + 1 / β ^ 2 else 1 + 1 / β
    let F : ℝ → ℝ := fun w ↦ -Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w
    (W₀ - 1) * (β ^ 2 / (4 * Real.sinh β)) +
      (1 / (2 * Real.sinh β)) *
        (|F W₀| + 2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) +
      (1 / (2 * Real.sinh β)) * (1 / W₀) ≤ 11 * Real.exp (-β) := by
  intro b W₀ F
  have hβ : 0 < β := by linarith
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hW₀_eq : W₀ = 1 + 1 / β ^ 2 := by
    dsimp only [W₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hβ1 h)]
  have hW₀_gt1 : 1 < W₀ := by rw [hW₀_eq]; linarith [show 0 < 1 / β ^ 2 by positivity]
  have hb_ge1 : ∀ k : ℕ, 1 ≤ b k := fun k ↦ by
    dsimp only [b]; split_ifs
    · exact le_rfl
    · have hnn : 0 ≤ ((k - 1 : ℕ) : ℝ) * Δ := by positivity
      linarith
  have hF_abs_le_inv : ∀ w : ℝ, 1 ≤ w → |F w| ≤ 1 / w := fun w hw ↦ by
    have hw_pos : 0 < w := by linarith
    have hJ0 : |Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1))| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 0 (β * Real.sqrt (w ^ 2 - 1))
    dsimp only [F]
    rw [abs_div, abs_neg, abs_of_pos hw_pos]
    exact div_le_div_of_nonneg_right hJ0 hw_pos.le
  have hexp2 : 7 < Real.exp 2 := by
    have h1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (27 / 10 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow; linarith
  have hexp2β : 7 < Real.exp (2 * β) := hexp2.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hinv_sinh : 1 / (2 * Real.sinh β) ≤ (7 / 6) * Real.exp (-β) := by
    have hid : 2 * Real.sinh β = Real.exp β * (1 - Real.exp (-2 * β)) := by
      rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
      have h1 : β + -2 * β = -β := by ring
      rw [h1]; ring
    have hneg2 : Real.exp (-2 * β) < 1 / 7 := by
      rw [show -2 * β = -(2 * β) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos (2 * β)) (by norm_num)]
      linarith
    have hdenom : (6 / 7 : ℝ) < 1 - Real.exp (-2 * β) := by linarith
    have hexp_id : (7 / 6 : ℝ) * Real.exp (-β) * (Real.exp β * (1 - Real.exp (-2 * β))) =
        (7 / 6 : ℝ) * (Real.exp (-β) * Real.exp β) * (1 - Real.exp (-2 * β)) := by ring
    rw [hid, div_le_iff₀ (mul_pos (Real.exp_pos β) (by linarith)), hexp_id, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have hsmall_le : (W₀ - 1) * (β ^ 2 / (4 * Real.sinh β)) ≤ (7 / 12) * Real.exp (-β) := by
    have h1 : (W₀ - 1) * (β ^ 2 / (4 * Real.sinh β)) = (1 / 2) * (1 / (2 * Real.sinh β)) := by
      rw [hW₀_eq]
      field_simp [hβ.ne', hsinhβ_pos.ne']; norm_num
    linarith
  have hint_le : (1 / (2 * Real.sinh β)) * (1 / W₀) ≤ (7 / 6) * Real.exp (-β) := by
    have h1W : 1 / W₀ ≤ 1 := (div_le_one (by positivity)).mpr hW₀_gt1.le
    calc (1 / (2 * Real.sinh β)) * (1 / W₀) ≤ (1 / (2 * Real.sinh β)) * 1 :=
          mul_le_mul_of_nonneg_left h1W (by positivity)
      _ = 1 / (2 * Real.sinh β) := mul_one _
      _ ≤ (7 / 6) * Real.exp (-β) := hinv_sinh
  have hF_tail : 2 * (∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) ≤
      2 + 7 / 2 := by
    have hIcc_split : (Finset.Icc 1 (K + 1)) = insert 1 (Finset.Icc 2 (K + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : 1 ∉ Finset.Icc 2 (K + 1) := by simp
    rw [hIcc_split, Finset.sum_insert h1_not]
    have hterm1 : (if W₀ ≤ b 1 then |F (b 1)| else 0) ≤ 1 := by
      split_ifs
      · exact (hF_abs_le_inv (b 1) (hb_ge1 1)).trans
          ((div_le_one (by linarith [hb_ge1 1])).mpr (hb_ge1 1))
      · norm_num
    have hsum_k2 : 2 * (∑ k ∈ Finset.Icc 2 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) ≤
        7 / 2 := by
      have hle_each : ∀ k ∈ Finset.Icc 2 (K + 1),
          2 * (if W₀ ≤ b k then |F (b k)| else 0) ≤
            (7 / 2) * (1 / Real.sqrt ((2 * k - 3 : ℕ) : ℝ) -
              1 / Real.sqrt ((2 * k - 1 : ℕ) : ℝ)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        split_ifs with hkW
        · have hbk_ge : ((2 * k - 1 : ℕ) : ℝ) ≤ b k := by
            have h2k : ((2 * k - 1 : ℕ) : ℝ) = 1 + 2 * (((k - 1 : ℕ) : ℝ)) := by
              have h1 : 1 ≤ k := by omega
              have h2 : 1 ≤ 2 * k := by omega
              push_cast [h1, h2]; ring
            rw [h2k]
            dsimp only [b]; rw [ite_eq_right_iff.mpr (by omega)]
            nlinarith [ha₀, hΔ_ge2, show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) by positivity]
          have hbk_ge3 : 3 ≤ b k := by
            have h3 : (3 : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 3 ≤ 2 * k - 1)
            linarith
          have hdec := sinh_outer_besselJ0_decay hβ (by linarith) hkW
          have hsqb : 1 / Real.sqrt β ≤ 1 := by
            rw [div_le_one (Real.sqrt_pos.mpr hβ), ← Real.sqrt_one]
            exact Real.sqrt_le_sqrt hβ1
          have hrp_mono : b k ^ (-(3 / 2 : ℝ)) ≤ ((2 * k - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            have hu_pos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < 2 * k - 1)
            exact Real.rpow_le_rpow_of_nonpos hu_pos hbk_ge (by norm_num)
          have hstep1 : 2 * |F (b k)| ≤ (7 / 2) * ((2 * k - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            calc 2 * |F (b k)| ≤ (7 / 2) * (1 / Real.sqrt β) * b k ^ (-(3 / 2 : ℝ)) := hdec
              _ ≤ (7 / 2) * 1 * ((2 * k - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
              _ = (7 / 2) * ((2 * k - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
          have htel := odd_rpow_neg_three_halves_le_sub_inv_sqrt hk.1
          nlinarith
        · have hv_pos : (0 : ℝ) < ((2 * k - 3 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < 2 * k - 3)
          have hle_v : ((2 * k - 3 : ℕ) : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * k - 3 ≤ 2 * k - 1)
          have hs_le : Real.sqrt ((2 * k - 3 : ℕ) : ℝ) ≤ Real.sqrt ((2 * k - 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt hle_v
          have hnn : 0 ≤ 1 / Real.sqrt ((2 * k - 3 : ℕ) : ℝ) -
              1 / Real.sqrt ((2 * k - 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hv_pos) hs_le)
          rw [mul_zero]; positivity
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hle_each).trans ?_
      rw [← Finset.mul_sum]
      have hshift_tele : (∑ k ∈ Finset.Icc 2 (K + 1),
          (1 / Real.sqrt ((2 * k - 3 : ℕ) : ℝ) - 1 / Real.sqrt ((2 * k - 1 : ℕ) : ℝ))) =
          ∑ j ∈ Finset.range K,
            (1 / Real.sqrt ((2 * j + 1 : ℕ) : ℝ) -
              1 / Real.sqrt ((2 * (j + 1) + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun k _ ↦ k - 2) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk
          have h1 : 2 * (k - 2) + 1 = 2 * k - 3 := by omega
          have h2 : 2 * ((k - 2) + 1) + 1 = 2 * k - 1 := by omega
          rw [h1, h2]
      rw [hshift_tele, sum_range_sub_rev (fun j ↦ 1 / Real.sqrt ((2 * j + 1 : ℕ) : ℝ)) K]
      simp only [mul_zero, zero_add, Nat.cast_one, Real.sqrt_one, div_one]
      have hpos : 0 ≤ 1 / Real.sqrt ((2 * K + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    linarith [hterm1, hsum_k2]
  have hFW₀ : |F W₀| ≤ 1 :=
    (hF_abs_le_inv W₀ hW₀_gt1.le).trans ((div_le_one (by positivity)).mpr hW₀_gt1.le)
  have hF_all : (1 / (2 * Real.sinh β)) *
        (|F W₀| + 2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) ≤
      (13 / 2) * (7 / 6) * Real.exp (-β) := by
    calc (1 / (2 * Real.sinh β)) *
          (|F W₀| + 2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0)
        ≤ (1 / (2 * Real.sinh β)) * (13 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ((7 / 6) * Real.exp (-β)) * (13 / 2) :=
          mul_le_mul_of_nonneg_right hinv_sinh (by positivity)
      _ = (13 / 2) * (7 / 6) * Real.exp (-β) := by ring
  linarith [Real.exp_pos (-β)]

private lemma sinh_halfline_small_beta_tail_le {β Δ a₀ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (ha₀ : 1 ≤ a₀) (hΔ_beta : 4 * Real.pi / β ≤ Δ) (K : ℕ) :
    let b : ℕ → ℝ := fun k ↦ if k = 0 then 1 else a₀ + ((k - 1 : ℕ) : ℝ) * Δ
    let W₀ : ℝ := if 1 ≤ β then 1 + 1 / β ^ 2 else 1 + 1 / β
    let F : ℝ → ℝ := fun w ↦ -Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w
    (1 / (2 * Real.sinh β)) *
        (2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) ≤ 5 / 4 := by
  intro b W₀ F
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hW₀_eq : W₀ = 1 + 1 / β := by
    dsimp only [W₀]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hβ1))]
  have hW₀_ge2 : 2 < W₀ := by
    rw [hW₀_eq]
    have : 1 < 1 / β := one_lt_one_div hβ hβ1
    linarith
  have hβ_div_sinh : β / (2 * Real.sinh β) ≤ 1 / 2 := by
    have hsinh_ge_β : β ≤ Real.sinh β := Real.self_le_sinh_iff.mpr hβ.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hb_ge1 : ∀ k : ℕ, 1 ≤ b k := fun k ↦ by
    dsimp only [b]; split_ifs
    · exact le_rfl
    · have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_beta
      have hnn : 0 ≤ ((k - 1 : ℕ) : ℝ) * Δ := by positivity
      linarith
  have hF_abs_le_inv : ∀ w : ℝ, 1 ≤ w → |F w| ≤ 1 / w := fun w hw ↦ by
    have hw_pos : 0 < w := by linarith
    have hJ0 : |Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1))| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 0 (β * Real.sqrt (w ^ 2 - 1))
    dsimp only [F]
    rw [abs_div, abs_neg, abs_of_pos hw_pos]
    exact div_le_div_of_nonneg_right hJ0 hw_pos.le
  let S : Finset ℕ := (Finset.Icc 1 (K + 1)).filter (fun k ↦ W₀ ≤ b k)
  have hS_eq : (∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) =
      ∑ k ∈ S, |F (b k)| := by
    rw [Finset.sum_filter]
  rw [hS_eq]
  by_cases hS : S.Nonempty
  · let k₀ : ℕ := S.min' hS
    have hk₀_mem : k₀ ∈ S := S.min'_mem hS
    have hk₀_Icc : k₀ ∈ Finset.Icc 1 (K + 1) := (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_ge1 : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀_Icc).1
    have hk₀_W : W₀ ≤ b k₀ := (Finset.mem_filter.mp hk₀_mem).2
    have hS_split : (∑ k ∈ S, |F (b k)|) = |F (b k₀)| + ∑ k ∈ S.erase k₀, |F (b k)| := by
      rw [← Finset.add_sum_erase S (fun k ↦ |F (b k)|) hk₀_mem]
    have hk₀_bound : (1 / (2 * Real.sinh β)) * (2 * |F (b k₀)|) ≤ 1 := by
      have h1 : |F (b k₀)| ≤ β := by
        refine (hF_abs_le_inv (b k₀) (hb_ge1 k₀)).trans ?_
        have hinv : 1 / b k₀ ≤ 1 / W₀ := one_div_le_one_div_of_le (by positivity) hk₀_W
        have hWβ : 1 / W₀ ≤ β := by
          rw [div_le_iff₀ (by positivity), hW₀_eq, mul_add, mul_one, mul_one_div_cancel hβ.ne']
          linarith
        linarith
      calc (1 / (2 * Real.sinh β)) * (2 * |F (b k₀)|)
          ≤ (1 / (2 * Real.sinh β)) * (2 * β) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (β / (2 * Real.sinh β)) := by ring
        _ ≤ 1 := by linarith
    have hrest_sub : S.erase k₀ ⊆ Finset.Icc (k₀ + 1) (K + 1) := by
      intro k hk
      have hk_mem : k ∈ S := (Finset.mem_erase.mp hk).2
      have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hk_ge : k₀ ≤ k := S.min'_le k hk_mem
      have hk_le : k ≤ K + 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).2
      exact Finset.mem_Icc.mpr ⟨by omega, hk_le⟩
    have hrest_le : (1 / (2 * Real.sinh β)) * (2 * ∑ k ∈ S.erase k₀, |F (b k)|) ≤ 1 / 4 := by
      have hsum_mono : (∑ k ∈ S.erase k₀, |F (b k)|) ≤
          ∑ k ∈ Finset.Icc (k₀ + 1) (K + 1), if W₀ ≤ b k then |F (b k)| else 0 := by
        calc (∑ k ∈ S.erase k₀, |F (b k)|)
            = ∑ k ∈ S.erase k₀, (if W₀ ≤ b k then |F (b k)| else 0) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [ite_eq_left_iff.mpr (fun h ↦
                absurd (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2 h)]
          _ ≤ ∑ k ∈ Finset.Icc (k₀ + 1) (K + 1), if W₀ ≤ b k then |F (b k)| else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg hrest_sub
                (fun _ _ _ ↦ by split_ifs <;> positivity)
      have hterm_le : ∀ k ∈ Finset.Icc (k₀ + 1) (K + 1),
          (1 / (2 * Real.sinh β)) * (2 * (if W₀ ≤ b k then |F (b k)| else 0)) ≤
            (7 / 144) * ((k - k₀ : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        split_ifs with hkW
        · set n : ℕ := k - k₀
          have hn1 : 1 ≤ n := by omega
          have hbk_eq : b k = b k₀ + (n : ℝ) * Δ := by
            dsimp only [b]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            have : (k - 1 : ℕ) = (k₀ - 1 : ℕ) + n := by omega
            rw [this, Nat.cast_add]; ring
          have hΔ_ge12 : 12 / β ≤ Δ := by
            have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have h1 : 12 / β ≤ 4 * Real.pi / β := by gcongr; linarith
            linarith
          have hbk_ge_n : (12 * (n : ℝ)) / β ≤ b k := by
            have hn_pos : (0 : ℝ) ≤ (n : ℝ) := by positivity
            have hmul : 12 * (n : ℝ) / β ≤ (n : ℝ) * Δ := by
              have h1 : 12 * (n : ℝ) / β = (n : ℝ) * (12 / β) := by ring
              rw [h1]
              exact mul_le_mul_of_nonneg_left hΔ_ge12 hn_pos
            linarith [hb_ge1 k₀]
          have hbk_ge2 : 2 ≤ b k := by linarith [hW₀_ge2]
          have hdec := sinh_outer_besselJ0_decay hβ hbk_ge2 hkW
          have hdn_pos : (0 : ℝ) < (12 * (n : ℝ)) / β := by
            have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            positivity
          have hrp_mono : b k ^ (-(3 / 2 : ℝ)) ≤ ((12 * (n : ℝ)) / β) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hdn_pos hbk_ge_n (by norm_num)
          have h12_eq : ((12 * (n : ℝ)) / β) ^ (-(3 / 2 : ℝ)) =
              (12 : ℝ) ^ (-(3 / 2 : ℝ)) * β ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) hn_pos.le, Real.inv_rpow hβ.le, ← Real.rpow_neg hβ.le]
            norm_num; ring
          have h12_le : (12 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 36 := by
            have h12_ge : (36 : ℝ) ≤ (12 : ℝ) ^ (3 / 2 : ℝ) := by
              rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
                Real.rpow_one, ← Real.sqrt_eq_rpow]
              have h3 : (3 : ℝ) ≤ Real.sqrt 12 := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
                exact Real.sqrt_le_sqrt (by norm_num)
              linarith
            rw [Real.rpow_neg (by norm_num), ← one_div]
            exact one_div_le_one_div_of_le (by norm_num) h12_ge
          have hβ_pow : (1 / Real.sqrt β) * β ^ (3 / 2 : ℝ) = β := by
            rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hβ, Real.rpow_one,
              ← Real.sqrt_eq_rpow]
            field_simp [(Real.sqrt_pos.mpr hβ).ne']
          calc (1 / (2 * Real.sinh β)) * (2 * |F (b k)|)
              ≤ (1 / (2 * Real.sinh β)) *
                  ((7 / 2) * (1 / Real.sqrt β) * b k ^ (-(3 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hdec (by positivity)
            _ ≤ (1 / (2 * Real.sinh β)) *
                  ((7 / 2) * (1 / Real.sqrt β) *
                    ((12 : ℝ) ^ (-(3 / 2 : ℝ)) * β ^ (3 / 2 : ℝ) *
                      (n : ℝ) ^ (-(3 / 2 : ℝ)))) := by
                gcongr
                linarith [h12_eq]
            _ = (β / (2 * Real.sinh β)) * ((7 / 2) * (12 : ℝ) ^ (-(3 / 2 : ℝ))) *
                  (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
                calc (1 / (2 * Real.sinh β)) *
                      ((7 / 2) * (1 / Real.sqrt β) *
                        ((12 : ℝ) ^ (-(3 / 2 : ℝ)) * β ^ (3 / 2 : ℝ) *
                          (n : ℝ) ^ (-(3 / 2 : ℝ))))
                    = (1 / (2 * Real.sinh β)) *
                        ((1 / Real.sqrt β) * β ^ (3 / 2 : ℝ)) *
                        ((7 / 2) * (12 : ℝ) ^ (-(3 / 2 : ℝ))) *
                        (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
                  _ = (β / (2 * Real.sinh β)) * ((7 / 2) * (12 : ℝ) ^ (-(3 / 2 : ℝ))) *
                        (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hβ_pow]; ring
            _ ≤ (1 / 2) * ((7 / 2) * (1 / 36)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
            _ = (7 / 144) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
        · rw [mul_zero, mul_zero]
          have hn_pos : (0 : ℝ) ≤ ((k - k₀ : ℕ) : ℝ) := by positivity
          positivity
      have hshift_n : (∑ k ∈ Finset.Icc (k₀ + 1) (K + 1),
          ((k - k₀ : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
        let M : ℕ := K + 1 - k₀
        have hbij : (∑ k ∈ Finset.Icc (k₀ + 1) (K + 1), ((k - k₀ : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
            ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine Finset.sum_bij (fun k _ ↦ k - k₀) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; dsimp only [M]; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro n hn; rw [Finset.mem_Icc] at hn
            exact ⟨k₀ + n, Finset.mem_Icc.mpr ⟨by omega, by dsimp only [M] at hn; omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hbij]
        by_cases hM : 1 ≤ M
        · have hsplit1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h1_not : 1 ∉ Finset.Icc 2 M := by simp
          rw [hsplit1, Finset.sum_insert h1_not, Nat.cast_one, Real.one_rpow]
          have h2M : ∑ n ∈ Finset.Icc 2 M, (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 := by
            calc ∑ n ∈ Finset.Icc 2 M, (n : ℝ) ^ (-(3 / 2 : ℝ))
                ≤ ∑ n ∈ Finset.Icc 2 M,
                    2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
                  Finset.sum_le_sum fun n hn ↦
                    rpow_neg_three_halves_le_sub_inv_sqrt (Finset.mem_Icc.mp hn).1
              _ = 2 * ∑ n ∈ Finset.Icc 2 M,
                    (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
                  rw [← Finset.mul_sum]
              _ ≤ 2 * 1 := by
                  gcongr
                  have hshift2 : (∑ n ∈ Finset.Icc 2 M,
                      (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) =
                      ∑ j ∈ Finset.range (M - 1),
                        (1 / Real.sqrt ((j + 1 : ℕ) : ℝ) -
                          1 / Real.sqrt ((j + 2 : ℕ) : ℝ)) := by
                    refine Finset.sum_bij (fun n _ ↦ n - 2) ?_ ?_ ?_ ?_
                    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
                    · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
                    · intro j hj; rw [Finset.mem_range] at hj
                      exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                    · intro n hn; rw [Finset.mem_Icc] at hn
                      rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega]
                  rw [hshift2,
                    sum_range_sub_rev (fun j ↦ 1 / Real.sqrt ((j + 1 : ℕ) : ℝ)) (M - 1)]
                  have hMsub : M - 1 + 1 = M := by omega
                  rw [hMsub]
                  simp only [zero_add, Nat.cast_one, Real.sqrt_one, div_one]
                  have hpos : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
                  linarith
              _ = 2 := by norm_num
          linarith
        · have hM0 : M = 0 := by omega
          rw [hM0, Finset.Icc_eq_empty_of_lt (by norm_num : 1 > 0), Finset.sum_empty]
          norm_num
      calc (1 / (2 * Real.sinh β)) * (2 * ∑ k ∈ S.erase k₀, |F (b k)|)
          ≤ (1 / (2 * Real.sinh β)) *
              (2 * ∑ k ∈ Finset.Icc (k₀ + 1) (K + 1), if W₀ ≤ b k then |F (b k)| else 0) := by
            gcongr
        _ = ∑ k ∈ Finset.Icc (k₀ + 1) (K + 1),
              (1 / (2 * Real.sinh β)) * (2 * (if W₀ ≤ b k then |F (b k)| else 0)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ k ∈ Finset.Icc (k₀ + 1) (K + 1),
              (7 / 144) * ((k - k₀ : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = (7 / 144) * ∑ k ∈ Finset.Icc (k₀ + 1) (K + 1),
              ((k - k₀ : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ (7 / 144) * 3 := mul_le_mul_of_nonneg_left hshift_n (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    rw [hS_split, mul_add, mul_add]
    linarith
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hS0, Finset.sum_empty, mul_zero, mul_zero]; norm_num

private lemma sinh_halfline_small_beta_sum_le {β Δ a₀ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (ha₀ : 1 ≤ a₀) (hΔ_beta : 4 * Real.pi / β ≤ Δ) (K : ℕ) :
    let b : ℕ → ℝ := fun k ↦ if k = 0 then 1 else a₀ + ((k - 1 : ℕ) : ℝ) * Δ
    let W₀ : ℝ := if 1 ≤ β then 1 + 1 / β ^ 2 else 1 + 1 / β
    let F : ℝ → ℝ := fun w ↦ -Real.besselJ 0 (β * Real.sqrt (w ^ 2 - 1)) / w
    (W₀ - 1) * (β ^ 2 / (4 * Real.sinh β)) +
      (1 / (2 * Real.sinh β)) *
        (|F W₀| + 2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) +
      (1 / (2 * Real.sinh β)) * (1 / W₀) ≤ 11 * Real.exp (-β) := by
  intro b W₀ F
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hW₀_eq : W₀ = 1 + 1 / β := by
    dsimp only [W₀]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hβ1))]
  have hW₀_gt1 : 1 < W₀ := by rw [hW₀_eq]; linarith [show 0 < 1 / β by positivity]
  have hβ_div_sinh : β / (2 * Real.sinh β) ≤ 1 / 2 := by
    have hsinh_ge_β : β ≤ Real.sinh β := Real.self_le_sinh_iff.mpr hβ.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hexp_ge_inv3 : 1 / 3 < Real.exp (-β) := by
    have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexpβ : Real.exp β < 3 := (Real.exp_lt_exp.mpr hβ1).trans hexp1
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos β)).mpr hexpβ
  have hsmall_le : (W₀ - 1) * (β ^ 2 / (4 * Real.sinh β)) ≤ 1 / 4 := by
    have h1 : (W₀ - 1) * (β ^ 2 / (4 * Real.sinh β)) = (1 / 2) * (β / (2 * Real.sinh β)) := by
      rw [hW₀_eq]; field_simp [hβ.ne', hsinhβ_pos.ne']; norm_num
    linarith
  have h1W_le_β : 1 / W₀ ≤ β := by
    rw [div_le_iff₀ (by positivity), hW₀_eq, mul_add, mul_one, mul_one_div_cancel hβ.ne']
    linarith
  have hint_le : (1 / (2 * Real.sinh β)) * (1 / W₀) ≤ 1 / 2 := by
    calc (1 / (2 * Real.sinh β)) * (1 / W₀) ≤ (1 / (2 * Real.sinh β)) * β :=
          mul_le_mul_of_nonneg_left h1W_le_β (by positivity)
      _ = β / (2 * Real.sinh β) := by ring
      _ ≤ 1 / 2 := hβ_div_sinh
  have hFW₀ : (1 / (2 * Real.sinh β)) * |F W₀| ≤ 1 / 2 := by
    have hJ0 : |Real.besselJ 0 (β * Real.sqrt (W₀ ^ 2 - 1))| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 0 (β * Real.sqrt (W₀ ^ 2 - 1))
    have h1 : |F W₀| ≤ 1 / W₀ := by
      dsimp only [F]
      rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < W₀)]
      exact div_le_div_of_nonneg_right hJ0 (by linarith : 0 ≤ W₀)
    calc (1 / (2 * Real.sinh β)) * |F W₀| ≤ (1 / (2 * Real.sinh β)) * (1 / W₀) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / 2 := hint_le
  have htail := sinh_halfline_small_beta_tail_le hβ hβ1 ha₀ hΔ_beta K
  have hsplit_rhs :
      (1 / (2 * Real.sinh β)) *
        (|F W₀| + 2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) =
      (1 / (2 * Real.sinh β)) * |F W₀| +
        (1 / (2 * Real.sinh β)) *
          (2 * ∑ k ∈ Finset.Icc 1 (K + 1), if W₀ ≤ b k then |F (b k)| else 0) := by ring
  have h11_exp : (5 / 2 : ℝ) ≤ 11 * Real.exp (-β) := by linarith
  linarith

/-! ### 4. Uniform Half-Line Aliasing Bound -/

/-- Uniform half-line aliasing tail bound: for `0 < β`, `1 ≤ a₀`, `2 ≤ Δ`, and `4 π / β ≤ Δ`,
the main-tail interval `[1, a₀]` plus the outer shifted intervals `[a₀ + (k-1)Δ, a₀ + kΔ]` (`k ≥ 1`)
are bounded unconditionally by `11 exp (-β)`. -/
theorem sinh_halfline_aliasing_le {β Δ a₀ : ℝ} (hβ : 0 < β) (ha₀ : 1 ≤ a₀)
    (hΔ_ge2 : 2 ≤ Δ) (hΔ_beta : 4 * Real.pi / β ≤ Δ)
    {g_all : ℝ → ℝ} (hg_cont : Continuous g_all)
    (hg_out : ∀ w : ℝ, 1 < |w| →
      g_all w = Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
        Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))) :
    |(β / (Real.pi * Real.sinh β)) * ∫ w in (1 : ℝ)..a₀, g_all w| +
      (∑' k : ℕ, if k = 0 then (0 : ℝ) else
        |(β / (Real.pi * Real.sinh β)) *
          ∫ w in (a₀ + ((k - 1 : ℕ) : ℝ) * Δ)..(a₀ + (k : ℝ) * Δ), g_all w|) ≤
      11 * Real.exp (-β) := by
  let b : ℕ → ℝ := fun k ↦ if k = 0 then 1 else a₀ + ((k - 1 : ℕ) : ℝ) * Δ
  have hb0 : b 0 = 1 := rfl
  have hb1 : b 1 = a₀ := by simp [b]
  have hb_succ : ∀ k : ℕ, 1 ≤ k → b (k + 1) = a₀ + (k : ℝ) * Δ := fun k hk ↦ by
    dsimp only [b]; rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel]
  have hb_mono : ∀ k : ℕ, b k ≤ b (k + 1) := fun k ↦ by
    cases k with
    | zero => rw [hb0, hb1]; exact ha₀
    | succ r =>
      rw [hb_succ (r + 1) (by omega)]
      dsimp only [b]; rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel]
      push_cast
      nlinarith [show (0 : ℝ) ≤ Δ by linarith]
  have hb_ge1 : ∀ k : ℕ, 1 ≤ b k := fun k ↦ by
    induction k with
    | zero => rw [hb0]
    | succ r ih => exact le_trans ih (hb_mono r)
  let term : ℕ → ℝ := fun k ↦
    |(β / (Real.pi * Real.sinh β)) * ∫ w in (b k)..(b (k + 1)), g_all w|
  have hpartial : ∀ K : ℕ, ∑ k ∈ Finset.range (K + 1), term k ≤ 11 * Real.exp (-β) := fun K ↦ by
    have hstep := sinh_halfline_sum_step_le hβ hb0 hb_mono hb_ge1 hg_cont hg_out K
    dsimp only at hstep
    by_cases hβ1 : 1 ≤ β
    · exact hstep.trans (sinh_halfline_large_beta_sum_le hβ1 ha₀ hΔ_ge2 K)
    · exact hstep.trans (sinh_halfline_small_beta_sum_le hβ (not_le.mp hβ1) ha₀ hΔ_beta K)
  have htsum := Real.tsum_le_of_sum_le
    (f := fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
      |(β / (Real.pi * Real.sinh β)) *
        ∫ w in (a₀ + ((k - 1 : ℕ) : ℝ) * Δ)..(a₀ + (k : ℝ) * Δ), g_all w|)
    (c := 11 * Real.exp (-β) - |(β / (Real.pi * Real.sinh β)) * ∫ w in (1 : ℝ)..a₀, g_all w|)
    (fun k ↦ by dsimp only; split_ifs <;> positivity)
    (fun u ↦ by
      let K : ℕ := u.sup id
      have hu_sub : u ⊆ Finset.range (K + 1) := by
        intro k hk
        rw [Finset.mem_range]
        have hle : k ≤ K := Finset.le_sup (f := id) hk
        omega
      have hsum_le : (∑ k ∈ u, if k = 0 then (0 : ℝ) else
          |(β / (Real.pi * Real.sinh β)) *
            ∫ w in (a₀ + ((k - 1 : ℕ) : ℝ) * Δ)..(a₀ + (k : ℝ) * Δ), g_all w|) ≤
          ∑ k ∈ Finset.range (K + 1), if k = 0 then (0 : ℝ) else
            |(β / (Real.pi * Real.sinh β)) *
              ∫ w in (a₀ + ((k - 1 : ℕ) : ℝ) * Δ)..(a₀ + (k : ℝ) * Δ), g_all w| :=
        Finset.sum_le_sum_of_subset_of_nonneg hu_sub (fun _ _ _ ↦ by split_ifs <;> positivity)
      have hsplit_K : ∑ k ∈ Finset.range (K + 1), term k =
          term 0 + ∑ k ∈ Finset.Icc 1 K, term k := by
        have h1 : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h1, Finset.sum_insert (by simp)]
      have hterm0 : term 0 = |(β / (Real.pi * Real.sinh β)) * ∫ w in (1 : ℝ)..a₀, g_all w| := by
        dsimp only [term]; rw [hb0, hb1]
      have htail_eq : (∑ k ∈ Finset.range (K + 1), if k = 0 then (0 : ℝ) else
          |(β / (Real.pi * Real.sinh β)) *
            ∫ w in (a₀ + ((k - 1 : ℕ) : ℝ) * Δ)..(a₀ + (k : ℝ) * Δ), g_all w|) =
          ∑ k ∈ Finset.Icc 1 K, term k := by
        have h1 : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h1, Finset.sum_insert (by simp), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [ite_eq_right_iff.mpr (by omega)]
        dsimp only [term, b]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel]
      linarith [hpartial K])
  linarith

end Papers.arxiv_2306_17594

end
