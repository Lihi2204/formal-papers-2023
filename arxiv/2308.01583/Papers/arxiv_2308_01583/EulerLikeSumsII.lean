module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Liu, Xinhua Xiong, "Values and
   recurrence relations for integrals of powers of arctan and logarithm and associated
   Euler-like sums", arXiv:2308.01583, https://arxiv.org/abs/2308.01583. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_01583/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ArctanSeries
public import PaperLib.Analysis.SpecialFunctions.LogRationalIntegral
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2308_01583.Defs

import PaperLib.NumberTheory.Harmonic.EulerSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2308_01583.DoubleSeries
import Papers.arxiv_2308_01583.EulerLikeSumsI
import Papers.arxiv_2308_01583.HigherClosedFormIntegrals
import Papers.arxiv_2308_01583.PolylogBase
import Papers.arxiv_2308_01583.StructureTheorems

/-!
# Euler-Like Sums Involving $h_n$ and $t_n$ (Part III: Theorems `TH6`–`TH8`)

Formalization of the second half of Section 3 of Xiaoyu Liu and Xinhua Xiong, *Values and
recurrence relations for integrals of powers of arctan and logarithm and associated Euler-like
sums* (`1-6.05.tex`, `arXiv:2308.01583v1`, lines 1079–1367;
public-domain dedication `CC0 1.0`):

* **Theorem `\label{TH6}`** (`\eqref{EQTH6}`, lines 1079–1137):
  closed-form double-series evaluation `theorem_TH6` for all $k \in \mathbb{N}$ (with corrected
  denominator $(2n + 2k + 5)^2$ on line 1082), counterexample `theorem_TH6_source_denom_ne_one`,
  and the three Example evaluations at $k = 0, 1, 2$ (`example_TH6_zero`, `example_TH6_one`,
  `example_TH6_two`, lines 1138–1160).
* **Theorem `\label{TH7}`** (`\eqref{EQTH7.1}` and `\eqref{EQTH7.2}`, lines 1162–1223):
  closed-form single- and double-series evaluations `theorem_TH7_1` and `theorem_TH7_2` for all
  $k \in \mathbb{N}$, counterexamples `theorem_TH7_1_source_denom_ne_one` and
  `theorem_TH7_2_source_denom_ne_one` for the shifted source denominators, and the four Example
  evaluations at $k = 1, 2$ (`example_TH7_1_one`, `example_TH7_2_one`, `example_TH7_1_two`,
  `example_TH7_2_two`, lines 1225–1247) together with the inequality
  `example_TH7_2_two_source_13824_ne` for the printed prefactor `1 / 13824` on line 1244.
* **Theorem `\label{TH8}`** (`\eqref{EQTH8.1}` and `\eqref{EQTH8.2}`, lines 1250–1337):
  closed-form evaluations `theorem_TH8_1` and `theorem_TH8_2` for all $k \in \mathbb{N}$,
  counterexamples `theorem_TH8_1_source_denom_ne_two` and
  `theorem_TH8_2_source_denom_ne_two` for the shifted source denominators, and the four Example
  evaluations at $k = 1, 2$ (`example_TH8_1_one`, `example_TH8_2_one`, `example_TH8_1_two`,
  `example_TH8_2_two`, lines 1338–1367) together with the inequality
  `example_TH8_1_two_source_30841_ne` for the printed integer `30841` on line 1359.

## Formalization Notes

- Throughout Section 3 (`1-6.05.tex`, lines 1131, 1216, 1332), rewriting
  $(\arctan x)^p = x^p (\arctan x / x)^p$ with $x^{a - p}$ instead of $x^{a + p}$ shifts the
  denominator parameter $2k$ in the $t_n$-series by $-6$ in `\eqref{EQTH6}` (line 1082), by $-2$
  in `\eqref{EQTH7.1}`–`\eqref{EQTH7.2}` (lines 1165, 1187), and by $-4$ in `\eqref{EQTH8.1}`–
  `\eqref{EQTH8.2}` (lines 1253, 1288).
- In the Example after Theorem `\label{TH7}` (line 1244, $k = 2$ odd), the overall prefactor is
  printed as `1 / 13824` instead of `1 / 6912` (`example_TH7_2_two_source_13824_ne`).
- In the Example after Theorem `\label{TH8}` (line 1359, $k = 2$ even), the constant term inside
  `-32(...)` is printed with transposed digits `30841` instead of `30481`
  (`example_TH8_1_two_source_30841_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set PaperLib
open scoped Interval Topology

/-! ### Abel Radial-Limit and Harmonic-Bound Helpers -/

private lemma summable_rpow_neg_five_halves :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
  refine ((Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (5 / 2 : ℝ))).comp_injective
    (add_left_injective 1)).congr fun n ↦ ?_
  rw [Function.comp_apply, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

private lemma milgramConst_two_le (n : ℕ) : Real.milgramConst n 2 ≤ 2 * ((n : ℝ) + 1) := by
  rw [Real.milgramConst_two_right]
  have hsum : (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) ≤
      ∑ _i ∈ Finset.Icc 1 (n + 1), (1 : ℝ) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
    have hodd : Harmonic.oddHarmonic i 1 ≤ (i : ℝ) := by
      rw [Harmonic.oddHarmonic_eq_sum_range]
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ ?_).trans_eq (by simp)
      rw [Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact (div_le_one hi0).mpr hodd
  have hcard : (∑ _i ∈ Finset.Icc 1 (n + 1), (1 : ℝ)) = (n : ℝ) + 1 := by
    simp
  linarith

private lemma hasSum_oddHarmonic_arctan_div_one_add_sq_integral (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
          (2 * (n : ℝ) + (m : ℝ) + 2) ^ 3)
      (paperI (m + 1) 1 2 1) := by
  let a : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) / (2 * (n : ℝ) + (m : ℝ) + 2) ^ 3
  have ha_bound (n : ℕ) : ‖a n‖ ≤ 4 * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
    dsimp [a]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (mul_nonneg zero_le_two (Harmonic.oddHarmonic_nonneg (n + 1) 1)),
      abs_of_pos (by positivity : (0 : ℝ) < (2 * (n : ℝ) + (m : ℝ) + 2) ^ 3)]
    have hden : (2 * ((n : ℝ) + 1)) ^ 3 ≤ (2 * (n : ℝ) + (m : ℝ) + 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]) 3
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc
      2 * Harmonic.oddHarmonic (n + 1) 1 / (2 * (n : ℝ) + (m : ℝ) + 2) ^ 3
        ≤ 2 * (3 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / (2 * ((n : ℝ) + 1)) ^ 3 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (oddHarmonic_succ_le_three_mul_rpow_half n) (by norm_num))
            (by positivity) hden
      _ = (3 / 4 : ℝ) * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
          field_simp [hn1.ne']; ring
      _ = (3 / 4 : ℝ) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
          congr 1; rw [← Real.rpow_natCast ((n : ℝ) + 1) 3, ← Real.rpow_sub hn1]; norm_num
      _ ≤ 4 * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
          have : 0 ≤ ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by positivity
          linarith
  have ha_sum : Summable a := (summable_rpow_neg_five_halves.mul_left 4).of_norm_bounded ha_bound
  have habel_lhs : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ (2 * n + 1)) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, a n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_rpow_neg_five_halves.mul_left 4) (fun n ↦ ?_) ?_
    · have hc : ContinuousAt (fun r : ℝ ↦ a n * r ^ (2 * n + 1)) 1 :=
        continuousAt_const.mul ((continuous_pow _).continuousAt)
      simpa only [one_pow, mul_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr n
      rw [norm_mul, Real.norm_eq_abs (r ^ (2 * n + 1)), abs_pow, abs_of_pos hr.1]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ hr.1.le hr.2.le)).trans (ha_bound n)
  let G : ℝ → ℝ → ℝ := fun r x ↦
    x ^ m * (Real.log x) ^ 2 * (Real.arctan (r * x) / (1 + (r * x) ^ 2))
  have hradial (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
      (∑' n : ℕ, a n * r ^ (2 * n + 1)) = ∫ x in (0 : ℝ)..1, G r x := by
    have hr := hasSum_integral_pow_mul_log_pow_mul_of_hasSum_even_power
      (c := fun n : ℕ ↦ (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * r ^ (2 * n + 1))
      (g := fun x : ℝ ↦ Real.arctan (r * x) / (1 + (r * x) ^ 2)) (d := 1) (C := 3 / (1 - r))
      (div_pos (by norm_num) (by linarith))
      (fun n ↦ by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Harmonic.oddHarmonic_nonneg (n + 1) 1), abs_pow, abs_of_pos hr0]
        have hr_le : ((n : ℝ) + 1) * r ^ (2 * n + 1) ≤ 1 / (1 - r) := by
          have hdiv_ge : (-2 : ℝ) ≤ (1 - r) / r := by
            have : 0 < (1 - r) / r := div_pos (by linarith) hr0
            linarith
          have hber := one_add_mul_le_pow hdiv_ge (n + 1)
          have hinv : ((1 + (1 - r) / r) * r) ^ (n + 1) = 1 := by
            have : (1 + (1 - r) / r) * r = 1 := by field_simp [hr0.ne']; ring
            rw [this, one_pow]
          rw [mul_pow] at hinv
          have h1 : (1 + ((n + 1 : ℕ) : ℝ) * ((1 - r) / r)) * r ^ (n + 1) ≤ 1 := by
            nlinarith [pow_nonneg hr0.le (n + 1)]
          have h3 : (1 + ((n + 1 : ℕ) : ℝ) * ((1 - r) / r)) * r ^ (n + 1) =
              r ^ (n + 1) + ((n : ℝ) + 1) * (1 - r) * r ^ n := by
            push_cast; rw [pow_succ]; field_simp [hr0.ne']
          have h2 : ((n : ℝ) + 1) * (1 - r) * r ^ n ≤ 1 := by nlinarith [pow_pos hr0 (n + 1)]
          have hpow_le : r ^ (2 * n + 1) ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
          refine (le_div_iff₀ (by linarith)).mpr ?_
          calc
            ((n : ℝ) + 1) * r ^ (2 * n + 1) * (1 - r)
              = ((n : ℝ) + 1) * (1 - r) * r ^ (2 * n + 1) := by ring
            _ ≤ ((n : ℝ) + 1) * (1 - r) * r ^ n :=
                mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by positivity) (by linarith))
            _ ≤ 1 := h2
        have hn1 : 0 < (n : ℝ) + 1 := by positivity
        have hrp : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) =
            ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
          nth_rw 1 [← Real.rpow_one ((n : ℝ) + 1)]
          rw [← Real.rpow_add hn1]
          norm_num
        calc
          Harmonic.oddHarmonic (n + 1) 1 * r ^ (2 * n + 1)
            ≤ 3 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * r ^ (2 * n + 1) :=
              mul_le_mul_of_nonneg_right (oddHarmonic_succ_le_three_mul_rpow_half n)
                (by positivity)
          _ = 3 * (((n : ℝ) + 1) * r ^ (2 * n + 1)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
              rw [← hrp]; ring
          _ ≤ 3 / (1 - r) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
              have h3 : 3 * (((n : ℝ) + 1) * r ^ (2 * n + 1)) ≤ 3 / (1 - r) := by
                rw [show (3 : ℝ) / (1 - r) = 3 * (1 / (1 - r)) by ring]
                linarith [hr_le]
              exact mul_le_mul_of_nonneg_right h3 (by positivity))
      (fun x hx ↦ by
        have hrx : |r * x| < 1 := abs_lt.mpr ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2]⟩
        refine (Real.hasSum_arctan_div_one_add_sq hrx).congr_fun fun n ↦ ?_
        rw [mul_pow]; ring)
      m 2
    refine (hr.congr_fun fun n ↦ ?_).tsum_eq
    dsimp [a]
    push_cast
    rw [show 2 * (n : ℝ) + 1 + (m : ℝ) + 1 = 2 * (n : ℝ) + (m : ℝ) + 2 by ring]
    ring
  have habel_rhs : Tendsto (fun r : ℝ ↦ ∫ x in (0 : ℝ)..1, G r x) (𝓝[<] 1)
      (𝓝 (paperI (m + 1) 1 2 1)) := by
    have hmeas : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] 1,
        AEStronglyMeasurable (G r) (volume.restrict (Ι (0 : ℝ) 1)) := by
      filter_upwards [self_mem_nhdsWithin] with r _
      rw [uIoc_of_le zero_le_one]
      refine (((continuousOn_id.pow m).mul
        ((Real.continuousOn_log.mono fun x (hx : x ∈ Ioc (0 : ℝ) 1) ↦ hx.1.ne').pow 2)).mul
        ((Real.continuous_arctan.comp (continuous_const.mul continuous_id)).continuousOn.div
          (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).pow 2))
          fun x _ ↦ by dsimp; positivity)).aestronglyMeasurable measurableSet_Ioc
    have hbound : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] 1,
        ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → ‖G r x‖ ≤ (Real.pi / 2) * |Real.log x| ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with r _
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [uIoc_of_le zero_le_one] at hx; dsimp [G]
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hx.1,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + (r * x) ^ 2)]
      have hxm : x ^ m ≤ 1 := pow_le_one₀ hx.1.le hx.2
      have hdiv : |Real.arctan (r * x)| / (1 + (r * x) ^ 2) ≤ Real.pi / 2 :=
        (div_le_self (abs_nonneg _) (by linarith [sq_nonneg (r * x)])).trans
          (abs_lt.mpr (Real.arctan_mem_Ioo (r * x))).le
      calc
        x ^ m * |Real.log x| ^ 2 * (|Real.arctan (r * x)| / (1 + (r * x) ^ 2))
          ≤ 1 * |Real.log x| ^ 2 * (Real.pi / 2) := by gcongr
        _ = (Real.pi / 2) * |Real.log x| ^ 2 := by ring
    have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ (Real.pi / 2) * |Real.log x| ^ 2) hmeas hbound
      ((intervalIntegrable_paperI_integrand 0 0 2 0).norm.const_mul (Real.pi / 2) |>.congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun _ _ ↦ by
          simp [Real.norm_eq_abs])))
      (Eventually.of_forall fun _ _ ↦ ContinuousAt.continuousWithinAt (by
        dsimp [G]; fun_prop (disch := positivity)))
    have hint_lim : (∫ x in (0 : ℝ)..1, G 1 x) = paperI (m + 1) 1 2 1 := by
      rw [paperI_add_eq_integral m 1 2 1]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [G]; simp; ring
    rw [hint_lim, nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at hdct; exact hdct
  have hev : (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ (2 * n + 1)) =ᶠ[𝓝[<] 1]
      fun r : ℝ ↦ ∫ x in (0 : ℝ)..1, G r x := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact hradial r hr.1 hr.2
  rw [← tendsto_nhds_unique (habel_lhs.congr' hev) habel_rhs]; exact ha_sum.hasSum

/-! ### Order-2 Polygamma and Zeta Evaluations -/

section SpecialEvaluations

private lemma polygamma_two_five_quarter_sub_three_quarter :
    Real.polygamma 2 (5 / 4 : ℝ) - Real.polygamma 2 (3 / 4 : ℝ) = 128 - 4 * Real.pi ^ 3 := by
  have hk := Real.polygamma_three_fourth_sub_polygamma_one_fourth_even (k := 1) le_rfl
  norm_num [Nat.factorial] at hk
  rw [DirichletBeta.dirichletBeta_three_re] at hk
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
    Real.polygamma_add_one_of_pos (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num [Nat.factorial]; linarith

private lemma polygamma_two_seven_quarter_sub_five_quarter :
    Real.polygamma 2 (7 / 4 : ℝ) - Real.polygamma 2 (5 / 4 : ℝ) =
      4 * Real.pi ^ 3 - 3328 / 27 := by
  have hk := Real.polygamma_three_fourth_sub_polygamma_one_fourth_even (k := 1) le_rfl
  norm_num [Nat.factorial] at hk
  rw [DirichletBeta.dirichletBeta_three_re] at hk
  rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
    Real.polygamma_add_one_of_pos (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 3 / 4),
    Real.polygamma_add_one_of_pos (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num [Nat.factorial]; linarith

private lemma polygamma_two_one : Real.polygamma 2 1 = -2 * (riemannZeta 3).re := by
  have h1 := (Real.hasSum_polygamma_of_pos (by decide : 1 ≤ 2) zero_lt_one).congr_fun fun k ↦ by
    norm_num [Nat.factorial]; rw [add_comm (1 : ℝ) (k : ℝ)]
  have h2 := (Harmonic.hasSum_one_div_nat_add_one_pow (by decide : 2 ≤ 3)).mul_left (-2 : ℝ)
  push_cast at h2
  exact (h1.congr_fun fun k ↦ by ring).unique h2

private lemma polygamma_two_two : Real.polygamma 2 2 = 2 - 2 * (riemannZeta 3).re := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num,
    Real.polygamma_add_one_of_pos (by decide : 1 ≤ 2) zero_lt_one, polygamma_two_one]
  norm_num [Nat.factorial]; ring

private lemma polygamma_two_one_half :
    Real.polygamma 2 (1 / 2 : ℝ) = -14 * (riemannZeta 3).re := by
  have h := Real.two_pow_mul_polygamma_two_mul_of_pos (by decide : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
  norm_num [polygamma_two_one] at h; linarith

private lemma polygamma_two_three_half :
    Real.polygamma 2 (3 / 2 : ℝ) = 16 - 14 * (riemannZeta 3).re := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.polygamma_add_one_of_pos (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2),
    polygamma_two_one_half]
  norm_num [Nat.factorial]; ring

private lemma riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  rw [riemannZeta_two]; norm_cast

private lemma riemannZeta_four_re : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by
  rw [riemannZeta_four]; norm_cast

private lemma dirichletBeta_four_re_eq_hurwitzZeta :
    (DirichletBeta.dirichletBeta 4).re =
      ((HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) 4).re -
        (HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) 4).re) / 256 := by
  linarith [hurwitzZeta_one_fourth_sub_three_fourth_four]

private lemma log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow 2 2]; norm_num

private lemma log_sixteen : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow 2 4]; norm_num

private lemma log_thirty_two : Real.log 32 = 5 * Real.log 2 := by
  rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow 2 5]; norm_num

private lemma log_sixty_four : Real.log 64 = 6 * Real.log 2 := by
  rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow 2 6]; norm_num

private lemma log_one_twenty_eight : Real.log 128 = 7 * Real.log 2 := by
  rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, Real.log_pow 2 7]; norm_num

private lemma eq_and_eq_of_congr {S₁ S₁' S₂ S₂' M F R : ℝ}
    (hc₁ : S₁ = S₁') (h₁ : S₁' = M) (hM : M = F)
    (hc₂ : S₂ = S₂') (h₂ : S₂' = F) (hF : F = R) :
    S₁ = R ∧ S₂ = R :=
  ⟨hc₁.trans (h₁.trans (hM.trans hF)), hc₂.trans (h₂.trans hF)⟩

end SpecialEvaluations

/-! ### Theorem `\label{TH6}` (`\eqref{EQTH6}`, Lines 1079–1160) -/

private lemma hasSum_TH6_oddHarmonic (k : ℕ) :
    HasSum
      (fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 (j + 1),
        (-1 : ℝ) ^ (j + 1) * 3 * Harmonic.oddHarmonic i 1 /
          ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2 * (k : ℝ) + 5) ^ 2))
      (paperI (2 * k + 4) 3 1 0) := by
  rw [show 2 * k + 4 = (2 * k + 1) + 3 by omega]
  refine (hasSum_nested_oddHarmonic_arctan_cube_integral (2 * k + 1) 1).congr_fun fun j ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; simp only [Nat.factorial_one, Nat.cast_one, mul_one]; ring

private lemma hasSum_TH6_milgram (k : ℕ) :
    HasSum
      (fun n : ℕ ↦ (3 / 4 : ℝ) * ((-1 : ℝ) ^ (n + 1) * Real.milgramConst n 2 /
        (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2 * (k : ℝ) + 5) ^ 2)))
      (paperI (2 * k + 4) 3 1 0) := by
  have h := (hasSum_milgram_two_of_nested (D := fun n : ℕ ↦ (2 * (n : ℝ) + 2 * (k : ℝ) + 5) ^ 2)
    (fun _ ↦ by positivity)
    ((hasSum_TH6_oddHarmonic k).neg.congr_fun fun j ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ (-1 : ℝ) j]; ring)).neg
  rw [neg_neg] at h
  exact h.congr_fun fun n ↦ by rw [pow_succ (-1 : ℝ) n]; ring

/-- Theorem `\label{TH6}` (`\eqref{EQTH6}`, `1-6.05.tex`, lines 1079–1137):
for all $k \in \mathbb{N}$,
$$\sum_{j=0}^\infty \sum_{i=1}^{j+1} \frac{(-1)^{j+1} 3 h_i}{i(2j + 3)(2j + 2k + 5)^2}
  = \frac{3}{4} \sum_{n=0}^\infty \frac{(-1)^{n+1} t_n(2)}{(n + \frac{3}{2})(2n + 2k + 5)^2}
  = I(2k + 4, 3, 1, 0).$$ -/
theorem theorem_TH6 (k : ℕ) :
    (∑' j : ℕ, ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ (j + 1) * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2 * (k : ℝ) + 5) ^ 2)) =
      paperI (2 * k + 4) 3 1 0 ∧
    (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 2 /
          (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2 * (k : ℝ) + 5) ^ 2) =
      -Real.pi ^ 3 / (128 * ((k : ℝ) + 1)) +
        (2 * (k : ℝ) + 1) * Real.pi ^ 3 / (256 * ((k : ℝ) + 1) ^ 2) -
        3 * (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1) ^ 2) *
          (∑ j ∈ Finset.Icc 1 (k + 1),
            (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
              (Real.pi ^ 2 / 8 -
                (∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                  (-1 : ℝ) ^ (j' + 1) *
                    (Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                    (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4)) -
                (-1 : ℝ) ^ (k + 1 - j) * 2 * DirichletBeta.catalanConstant +
                (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2)) -
        (2 * (k : ℝ) + 1) * Real.pi ^ 3 / (256 * ((k : ℝ) + 1) ^ 2) * (-1 : ℝ) ^ (k + 1) -
        3 / (2 * ((k : ℝ) + 1)) *
          (∑ j ∈ Finset.Icc 1 (k + 1),
            (-1 : ℝ) ^ (j + 1) / (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              (-Real.pi ^ 2 / 16 +
                ((k : ℝ) + 1 - (j : ℝ)) / (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                  (Real.pi ^ 2 / 8 -
                    (-1 : ℝ) ^ (k + 1 - j) * 2 * DirichletBeta.catalanConstant +
                    (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2 -
                    ∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                      (-1 : ℝ) ^ (j' + 1) *
                        (Real.pi +
                          fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                          fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                        (2 * ((k : ℝ) - (j : ℝ) - (j' : ℝ) + 2))) -
                2 *
                  (∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                    (-1 : ℝ) ^ (j' + 1) / (64 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)) ^ 2) *
                      (-4 * Real.pi +
                        4 *
                          Real.polygamma 0 ((2 * (k : ℝ) + 7 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                        4 *
                          Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                        2 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)) *
                          (Real.polygamma 1 ((2 * (k : ℝ) + 7 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                            Real.polygamma 1
                              ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)))) -
                (-1 : ℝ) ^ (k + 1 - j) / 48 *
                  (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3) +
                2 *
                  ((∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                      (-1 : ℝ) ^ (j' + 1) *
                        (Real.pi +
                          fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                          fracHarmonic ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
                        (8 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)))) +
                    (-1 : ℝ) ^ (k + 1 - j) *
                      ((4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) / 8)))) -
        (-1 : ℝ) ^ (k + 1) *
          ((-3 * DirichletBeta.catalanConstant * Real.pi ^ 2 +
              24 * (DirichletBeta.dirichletBeta 4).re) /
            (32 * ((k : ℝ) + 1))) +
        3 / (2 * ((k : ℝ) + 1)) *
          ((∑ j ∈ Finset.Icc 1 (k + 1),
              (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
                (Real.pi ^ 2 / 8 -
                  (-1 : ℝ) ^ (k + 1 - j) * 2 * DirichletBeta.catalanConstant -
                  (∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                    (-1 : ℝ) ^ (j' + 1) *
                      (Real.pi +
                        fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                        fracHarmonic ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
                      (2 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)))) +
                  (-1 : ℝ) ^ (k + 1 - j) / 2 * Real.pi * Real.log 2)) +
            (-1 : ℝ) ^ (k + 1) * (Real.pi ^ 3 / 192)) := by
  have hm := (hasSum_TH6_milgram k).tsum_eq
  rw [tsum_mul_left] at hm
  rw [(hasSum_TH6_oddHarmonic k).tsum_eq, hm, lemma_PTH6 k]
  exact ⟨rfl, rfl⟩

/-- Counterexample at $k = 1$ showing that the shifted denominator
$(n + \frac{3}{2})(2n + 2k - 1)^2$ on line 1082 of `1-6.05.tex` in `\eqref{EQTH6}` disagrees
with $I(6, 3, 1, 0)$. -/
theorem theorem_TH6_source_denom_ne_one :
    ((3 / 4 : ℝ) * ∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 2 /
        (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 1) ^ 2)) ≠
      paperI 6 3 1 0 := by
  let a : ℕ → ℝ := fun n ↦
    Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 1) ^ 2)
  let b : ℕ → ℝ := fun m ↦ 2 * (1 / ((m : ℝ) + 3) - 1 / ((m : ℝ) + 4))
  have hb_nonneg (m : ℕ) : 0 ≤ b m := by
    dsimp [b]; have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 3)
      (by linarith : (m : ℝ) + 3 ≤ (m : ℝ) + 4); linarith
  have hb_hasSum : HasSum b (2 / 3 : ℝ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hb_nonneg]
    have hsum (N : ℕ) : (∑ m ∈ Finset.range N, b m) = 2 / 3 - 2 / ((N : ℝ) + 3) := by
      have hcongr : (∑ m ∈ Finset.range N, b m) =
          ∑ m ∈ Finset.range N, (2 / ((m : ℝ) + 3) - 2 / (((m + 1 : ℕ) : ℝ) + 3)) :=
        Finset.sum_congr rfl fun m _ ↦ by dsimp [b]; push_cast; ring
      rw [hcongr, Finset.sum_range_sub' (fun m : ℕ ↦ 2 / ((m : ℝ) + 3)) N]; norm_num
    simp_rw [hsum]
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have ha_shift_bound (m : ℕ) : ‖(-1 : ℝ) ^ (m + 2) * a (m + 2)‖ ≤ b m := by
    dsimp [a, b]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (div_nonneg (Real.milgramConst_nonneg (m + 2) 2) (by positivity))]
    have hnum := milgramConst_two_le (m + 2)
    have hden1 : (m : ℝ) + 3 ≤ ((m + 2 : ℕ) : ℝ) + 3 / 2 := by push_cast; linarith
    have hden2 : ((m : ℝ) + 3) * ((m : ℝ) + 4) ≤ (2 * ((m + 2 : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have hm4 : (0 : ℝ) < (m : ℝ) + 4 := by positivity
    calc
      Real.milgramConst (m + 2) 2 /
          ((((m + 2 : ℕ) : ℝ) + 3 / 2) * (2 * ((m + 2 : ℕ) : ℝ) + 1) ^ 2)
        ≤ 2 * (((m + 2 : ℕ) : ℝ) + 1) / (((m : ℝ) + 3) * (((m : ℝ) + 3) * ((m : ℝ) + 4))) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul hden1 hden2 (by positivity) (by positivity))
      _ = 2 * (1 / ((m : ℝ) + 3) - 1 / ((m : ℝ) + 4)) := by
          push_cast; field_simp [hm3.ne', hm4.ne']; ring
  have htail_sum : Summable (fun m : ℕ ↦ (-1 : ℝ) ^ (m + 2) * a (m + 2)) :=
    hb_hasSum.summable.of_norm_bounded ha_shift_bound
  have htail_le : -(2 / 3 : ℝ) ≤ ∑' m : ℕ, (-1 : ℝ) ^ (m + 2) * a (m + 2) := by
    have h1 := (norm_tsum_le_tsum_norm htail_sum.norm).trans
      (htail_sum.norm.tsum_le_tsum ha_shift_bound hb_hasSum.summable)
    rw [hb_hasSum.tsum_eq, Real.norm_eq_abs, abs_le] at h1; exact h1.1
  have hsum : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * a n) := (summable_nat_add_iff 2).mp htail_sum
  have hsplit : ∑' n : ℕ, (-1 : ℝ) ^ n * a n =
      a 0 - a 1 + ∑' m : ℕ, (-1 : ℝ) ^ (m + 2) * a (m + 2) := by
    rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
    rw [tsum_congr fun m ↦ show (-1 : ℝ) ^ (m + 1 + 1) * a (m + 1 + 1) =
      (-1 : ℝ) ^ (m + 2) * a (m + 2) by rw [show m + 1 + 1 = m + 2 by omega] ]; ring
  have ha0 : a 0 = 4 / 3 := by
    dsimp [a]
    rw [Real.milgramConst_two_right, Finset.Icc_self, Finset.sum_singleton,
      Harmonic.oddHarmonic_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Real.rpow_neg_one]
  have ha1 : a 1 = 4 / 27 := by dsimp [a]; rw [milgramConst_one_two]; norm_num
  have hlow : -1 / 16 ≤ paperI 6 3 1 0 := by
    rw [paperI_add_eq_integral 3 3 1 0]; simp only [pow_one, pow_zero, div_one]
    have hle : ∫ x in (0 : ℝ)..1, x ^ 3 * Real.log x ≤
        ∫ x in (0 : ℝ)..1, x ^ 3 * Real.log x * (Real.arctan x) ^ 3 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegrable_paperI_integrand 3 0 1 0).congr fun _ _ ↦ by
          simp only [Nat.sub_zero, pow_one, pow_zero, mul_one, div_one])
        ((intervalIntegrable_paperI_integrand 6 3 1 0).congr fun _ _ ↦ by
          simp only [show 6 - 3 = 3 by decide, pow_one, pow_zero, div_one])
        fun x hx ↦ ?_
      have hlog : x ^ 3 * Real.log x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.1 3) (Real.log_nonpos hx.1 hx.2)
      have harc1 : (Real.arctan x) ^ 3 ≤ 1 := pow_le_one₀ (Real.arctan_nonneg.mpr hx.1)
        (by
          have h1 := Real.arctan_strictMono.monotone hx.2
          rw [Real.arctan_one] at h1
          linarith [Real.pi_le_four])
      nlinarith
    have hint3 := integral_pow_mul_log_pow 3 1
    push_cast at hint3; norm_num [Nat.factorial] at hint3; linarith
  have hcongr : (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 2 /
      (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 1) ^ 2)) = -(∑' n : ℕ, (-1 : ℝ) ^ n * a n) := by
    rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_; dsimp [a]; rw [pow_succ (-1 : ℝ) n]; ring
  rw [hcongr]; intro heq; linarith

/-- Example of Theorem `\label{TH6}` at $k = 0$ (lines 1140–1144). -/
theorem example_TH6_zero :
    (∑' j : ℕ, ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ (j + 1) * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) ^ 2)) =
      1 / 2048 * (176 * Real.pi ^ 3 + 1536 * (DirichletBeta.dirichletBeta 4).re +
        288 * Real.pi ^ 2 + 384 * Real.pi * Real.log 2 * (3 + Real.log 2) -
        192 * DirichletBeta.catalanConstant * (24 + Real.pi ^ 2) - 12288 * paperW3) ∧
    (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 2 /
          (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 5) ^ 2) =
      1 / 2048 * (176 * Real.pi ^ 3 + 1536 * (DirichletBeta.dirichletBeta 4).re +
        288 * Real.pi ^ 2 + 384 * Real.pi * Real.log 2 * (3 + Real.log 2) -
        192 * DirichletBeta.catalanConstant * (24 + Real.pi ^ 2) - 12288 * paperW3) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun j ↦ Finset.sum_congr rfl fun i _ ↦ by push_cast; ring)
    (theorem_TH6 0).1 (lemma_PTH6 0)
    (congrArg ((3 / 4 : ℝ) * ·) (tsum_congr fun n ↦ by push_cast; ring))
    (theorem_TH6 0).2 ?_
  simp only [Nat.cast_zero, zero_add, sub_zero, Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, pow_one,
    mul_one, mul_zero]
  norm_num; ring

/-- Example of Theorem `\label{TH6}` at $k = 1$ (lines 1146–1150). -/
theorem example_TH6_one :
    (∑' j : ℕ, ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ (j + 1) * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 7) ^ 2)) =
      1 / 12288 * (64 * DirichletBeta.catalanConstant * (160 + 9 * Real.pi ^ 2) -
        32 * (24 * Real.pi ^ 3 + 19 * Real.pi ^ 2 +
          4 * Real.pi * (13 + Real.log 4 * (13 + Real.log 64))) -
        4608 * (DirichletBeta.dirichletBeta 4).re + 256 * (25 + 192 * paperW3)) ∧
    (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 2 /
          (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 7) ^ 2) =
      1 / 12288 * (64 * DirichletBeta.catalanConstant * (160 + 9 * Real.pi ^ 2) -
        32 * (24 * Real.pi ^ 3 + 19 * Real.pi ^ 2 +
          4 * Real.pi * (13 + Real.log 4 * (13 + Real.log 64))) -
        4608 * (DirichletBeta.dirichletBeta 4).re + 256 * (25 + 192 * paperW3)) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun j ↦ Finset.sum_congr rfl fun i _ ↦ by push_cast; ring)
    (theorem_TH6 1).1 (lemma_PTH6 1)
    (congrArg ((3 / 4 : ℝ) * ·) (tsum_congr fun n ↦ by push_cast; ring))
    (theorem_TH6 1).2 ?_
  simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 by decide,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    eq_add_of_sub_eq polygamma_zero_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_one_five_quarter_sub_three_quarter, log_four, log_sixty_four]
  ring

/-- Example of Theorem `\label{TH6}` at $k = 2$ (lines 1151–1158). -/
theorem example_TH6_two :
    (∑' j : ℕ, ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ (j + 1) * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 9) ^ 2)) =
      1 / 460800 * (21680 * Real.pi ^ 3 -
        192 * DirichletBeta.catalanConstant * (928 + 75 * Real.pi ^ 2) +
        15456 * Real.pi ^ 2 + 384 * Real.pi * (152 + Real.log 2 * (211 + 115 * Real.log 2)) +
        115200 * (DirichletBeta.dirichletBeta 4).re - 192 * (1404 + 7360 * paperW3)) ∧
    (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 2 /
          (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 9) ^ 2) =
      1 / 460800 * (21680 * Real.pi ^ 3 -
        192 * DirichletBeta.catalanConstant * (928 + 75 * Real.pi ^ 2) +
        15456 * Real.pi ^ 2 + 384 * Real.pi * (152 + Real.log 2 * (211 + 115 * Real.log 2)) +
        115200 * (DirichletBeta.dirichletBeta 4).re - 192 * (1404 + 7360 * paperW3)) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun j ↦ Finset.sum_congr rfl fun i _ ↦ by push_cast; ring)
    (theorem_TH6 2).1 (lemma_PTH6 2)
    (congrArg ((3 / 4 : ℝ) * ·) (tsum_congr fun n ↦ by push_cast; ring))
    (theorem_TH6 2).2 ?_
  simp only [Nat.cast_ofNat, show (2 : ℕ) + 1 = 3 by decide,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    eq_add_of_sub_eq fracHarmonic_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_zero_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_zero_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_one_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_one_five_quarter_sub_three_quarter]
  ring

/-! ### Theorem `\label{TH7}` (`\eqref{EQTH7.1}`, `\eqref{EQTH7.2}`, Lines 1162–1247) -/

private lemma hasSum_TH7_double (m : ℕ) :
    HasSum
      (fun z : ℕ × ℕ ↦
        (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
          (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + (m : ℝ) + 2) ^ 3))
      (paperI (m + 1) 1 2 1) := by
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr
    (hasSum_doubleSeriesTerm_of_r_eq_one (a := m + 1) (p := 1) (q := 2)
      le_rfl (by omega) (by decide))).congr_fun fun z ↦ ?_
  dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [doubleSeriesTerm_def, show (2 : ℕ).factorial = 2 by decide,
    show 1 - 1 = 0 by decide, show 2 + 1 = 3 by decide]
  push_cast
  have hg_j : Real.Gamma (1 + (z.2 : ℝ)) = (z.2.factorial : ℝ) := by
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  have hzfac : (z.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero z.2)
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, hg_j, Real.Gamma_one,
    mul_one (z.2.factorial : ℝ), mul_div_cancel_right₀ ((-1 : ℝ) ^ z.2) hzfac,
    pow_add (-1 : ℝ) z.1 z.2,
    show (m : ℝ) + 1 + 2 * (z.2 : ℝ) + 2 * (z.1 : ℝ) + 1 =
      2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + (m : ℝ) + 2 by ring]
  ring

/-- Theorem `\label{TH7}`, equation `\eqref{EQTH7.1}` (`1-6.05.tex`, lines 1163–1184):
for all $k \in \mathbb{N}$,
$$\sum_{n=0}^\infty \frac{(-1)^n 2 h_{n+1}}{(2n + 2k + 2)^3}
  = \sum_{n=0}^\infty \sum_{j=0}^\infty
    \frac{(-1)^{n+j} t_n(0)}{(n + \frac{1}{2})(2n + 2j + 2k + 2)^3}
  = I(2k + 1, 1, 2, 1).$$ -/
theorem theorem_TH7_1 (k : ℕ) :
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (2 * (n : ℝ) + 2 * (k : ℝ) + 2) ^ 3) =
      paperI (2 * k + 1) 1 2 1 ∧
    (∑' z : ℕ × ℕ,
        (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
          (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2 * (k : ℝ) + 2) ^ 3)) =
      (∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (64 * (1 + 2 * (k : ℝ) - 2 * (j : ℝ)) ^ 3) *
          (32 * Real.pi - 32 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) +
            32 * Real.polygamma 0 ((1 + (k : ℝ) - (j : ℝ)) / 2) +
            8 * (1 + 2 * (k : ℝ) - 2 * (j : ℝ)) *
              Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
            8 * (1 + 2 * (k : ℝ) - 2 * (j : ℝ)) *
              Real.polygamma 1 ((1 + (k : ℝ) - (j : ℝ)) / 2) -
            (1 + 2 * (k : ℝ) - 2 * (j : ℝ)) ^ 2 *
              (Real.polygamma 2 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
                Real.polygamma 2 ((1 + (k : ℝ) - (j : ℝ)) / 2)))) +
        (-1 : ℝ) ^ k *
          (1 / 2 *
              (11 / 4 * (riemannZeta 4).re - 7 / 4 * (riemannZeta 3).re * Real.log 2 +
                1 / 2 * (riemannZeta 2).re * (Real.log 2) ^ 2 - 1 / 12 * (Real.log 2) ^ 4 -
                2 * MultipleZeta.polylog 4 (1 / 2 : ℝ)) -
            25 / 128 * (riemannZeta 4).re) := by
  have h1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
      (2 * (n : ℝ) + 2 * (k : ℝ) + 2) ^ 3) (paperI (2 * k + 1) 1 2 1) :=
    (hasSum_oddHarmonic_arctan_div_one_add_sq_integral (2 * k)).congr_fun fun n ↦ by
      push_cast; ring
  have h2 : HasSum (fun z : ℕ × ℕ ↦ (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
      (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2 * (k : ℝ) + 2) ^ 3))
      (paperI (2 * k + 1) 1 2 1) :=
    (hasSum_TH7_double (2 * k)).congr_fun fun z ↦ by push_cast; ring
  rw [h1.tsum_eq, h2.tsum_eq, lemma_PTH7_even k]
  exact ⟨rfl, rfl⟩

/-- Counterexample at $k = 1$ showing that the shifted denominator
$(n + \frac{1}{2})(2n + 2j + 2k)^3$ on line 1165 of `1-6.05.tex` in `\eqref{EQTH7.1}` disagrees
with $I(3, 1, 2, 1)$. -/
theorem theorem_TH7_1_source_denom_ne_one :
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
        (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2) ^ 3)) ≠
      paperI 3 1 2 1 := by
  have h0 :
      (∑' z : ℕ × ℕ,
        (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
          (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2) ^ 3)) =
        paperI 1 1 2 1 :=
    (tsum_congr fun z ↦ by push_cast; ring).trans (hasSum_TH7_double 0).tsum_eq
  rw [h0]; exact paperI_add_ne_of_lt (by decide : 0 < 2) 1 2 1 (by decide)

/-- Theorem `\label{TH7}`, equation `\eqref{EQTH7.2}` (`1-6.05.tex`, lines 1185–1203):
for all $k \in \mathbb{N}$,
$$\sum_{n=0}^\infty \frac{(-1)^n 2 h_{n+1}}{(2n + 2k + 3)^3}
  = \sum_{n=0}^\infty \sum_{j=0}^\infty
    \frac{(-1)^{n+j} t_n(0)}{(n + \frac{1}{2})(2n + 2j + 2k + 3)^3}
  = I(2k + 2, 1, 2, 1).$$ -/
theorem theorem_TH7_2 (k : ℕ) :
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ^ 3) =
      paperI (2 * k + 2) 1 2 1 ∧
    (∑' z : ℕ × ℕ,
        (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
          (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2 * (k : ℝ) + 3) ^ 3)) =
      (∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (512 * (1 + (k : ℝ) - (j : ℝ)) ^ 3) *
          (32 * Real.pi - 32 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
            32 * Real.polygamma 0 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4) +
            16 * (1 + (k : ℝ) - (j : ℝ)) *
              Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
            16 * (1 + (k : ℝ) - (j : ℝ)) *
              Real.polygamma 1 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4) -
            4 * (1 + (k : ℝ) - (j : ℝ)) ^ 2 *
              Real.polygamma 2 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
            4 * (1 + (k : ℝ) - (j : ℝ)) ^ 2 *
              Real.polygamma 2 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4))) +
        (-1 : ℝ) ^ k *
          (7 * Real.pi / 64 * (riemannZeta 3).re + (DirichletBeta.dirichletBeta 4).re -
            Real.pi ^ 3 / 16 * Real.log 2) := by
  have h1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
      (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ^ 3) (paperI (2 * k + 2) 1 2 1) := by
    convert hasSum_oddHarmonic_arctan_div_one_add_sq_integral (2 * k + 1) using 3; push_cast; ring
  have h2 : HasSum (fun z : ℕ × ℕ ↦ (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
      (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2 * (k : ℝ) + 3) ^ 3))
      (paperI (2 * k + 2) 1 2 1) := by
    convert hasSum_TH7_double (2 * k + 1) using 3; push_cast; ring
  rw [h1.tsum_eq, h2.tsum_eq, lemma_PTH7_odd k]
  exact ⟨rfl, rfl⟩

/-- Counterexample at $k = 1$ showing that the shifted denominator
$(n + \frac{1}{2})(2n + 2j + 2k + 1)^3$ on line 1187 of `1-6.05.tex` in `\eqref{EQTH7.2}`
disagrees with $I(4, 1, 2, 1)$. -/
theorem theorem_TH7_2_source_denom_ne_one :
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
        (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 3) ^ 3)) ≠
      paperI 4 1 2 1 := by
  have h0 :
      (∑' z : ℕ × ℕ,
        (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
          (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 3) ^ 3)) =
        paperI 2 1 2 1 := by convert (hasSum_TH7_double 1).tsum_eq using 3; push_cast; ring
  rw [h0]; exact paperI_add_ne_of_lt (by decide : 1 < 3) 1 2 1 (by decide)

/-- Example of Theorem `\label{TH7}` (`\eqref{EQTH7.1}`, $k = 1$, lines 1227–1230). -/
theorem example_TH7_1_one :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (2 * (n : ℝ) + 4) ^ 3) =
      Real.pi / 2 - 151 * Real.pi ^ 4 / 11520 -
        1 / 24 * Real.pi ^ 2 * (1 + (Real.log 2) ^ 2) +
        MultipleZeta.polylog 4 (1 / 2 : ℝ) - 3 / 16 * (riemannZeta 3).re +
        1 / 24 * Real.log 2 * (-24 + (Real.log 2) ^ 3 + 21 * (riemannZeta 3).re) ∧
    (∑' z : ℕ × ℕ,
        (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
          (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 4) ^ 3)) =
      Real.pi / 2 - 151 * Real.pi ^ 4 / 11520 -
        1 / 24 * Real.pi ^ 2 * (1 + (Real.log 2) ^ 2) +
        MultipleZeta.polylog 4 (1 / 2 : ℝ) - 3 / 16 * (riemannZeta 3).re +
        1 / 24 * Real.log 2 * (-24 + (Real.log 2) ^ 3 + 21 * (riemannZeta 3).re) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH7_1 1).1 (lemma_PTH7_even 1)
    (tsum_congr fun z ↦ by push_cast; ring) (theorem_TH7_1 1).2 ?_
  simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, pow_one, mul_one]
  norm_num
  simp only [← Real.polygamma_zero]
  rw [eq_add_of_sub_eq polygamma_zero_one_sub_half,
    Real.polygamma_one_one_half, polygamma_two_one, polygamma_two_one_half,
    riemannZeta_two_re, riemannZeta_four_re]
  ring

/-- Example of Theorem `\label{TH7}` (`\eqref{EQTH7.2}`, $k = 1$, lines 1231–1235). -/
theorem example_TH7_2_one :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (2 * (n : ℝ) + 5) ^ 3) =
      1 / 256 * ((HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) 4).re - 448 +
        8 * Real.pi ^ 3 * (1 + Real.log 4) + 4 * Real.pi * (8 - 7 * (riemannZeta 3).re) +
        128 * DirichletBeta.catalanConstant - (HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) 4).re) ∧
    (∑' z : ℕ × ℕ,
        (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
          (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 5) ^ 3)) =
      1 / 256 * ((HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) 4).re - 448 +
        8 * Real.pi ^ 3 * (1 + Real.log 4) + 4 * Real.pi * (8 - 7 * (riemannZeta 3).re) +
        128 * DirichletBeta.catalanConstant - (HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) 4).re) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH7_2 1).1 (lemma_PTH7_odd 1)
    (tsum_congr fun z ↦ by push_cast; ring) (theorem_TH7_2 1).2 ?_
  simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, pow_one, mul_one]
  norm_num
  simp only [← Real.polygamma_zero]
  rw [eq_add_of_sub_eq polygamma_zero_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_one_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_two_five_quarter_sub_three_quarter,
    dirichletBeta_four_re_eq_hurwitzZeta, log_four]
  ring

/-- Example of Theorem `\label{TH7}` (`\eqref{EQTH7.1}`, $k = 2$, lines 1237–1241). -/
theorem example_TH7_1_two :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (2 * (n : ℝ) + 6) ^ 3) =
      1 / 34560 * (-16640 * Real.pi + 453 * Real.pi ^ 4 +
        160 * Real.pi ^ 2 * (10 + 9 * (Real.log 2) ^ 2) -
        160 * (38 + 9 * (Real.log 2) ^ 4 - 112 * Real.log 4 +
          216 * MultipleZeta.polylog 4 (1 / 2 : ℝ) +
          27 * (-2 + Real.log 128) * (riemannZeta 3).re)) ∧
    (∑' z : ℕ × ℕ,
        (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
          (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 6) ^ 3)) =
      1 / 34560 * (-16640 * Real.pi + 453 * Real.pi ^ 4 +
        160 * Real.pi ^ 2 * (10 + 9 * (Real.log 2) ^ 2) -
        160 * (38 + 9 * (Real.log 2) ^ 4 - 112 * Real.log 4 +
          216 * MultipleZeta.polylog 4 (1 / 2 : ℝ) +
          27 * (-2 + Real.log 128) * (riemannZeta 3).re)) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH7_1 2).1 (lemma_PTH7_even 2)
    (tsum_congr fun z ↦ by push_cast; ring) (theorem_TH7_1 2).2 ?_
  simp only [Nat.cast_ofNat, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← Real.polygamma_zero]
  rw [eq_add_of_sub_eq polygamma_zero_three_half_sub_one,
    eq_add_of_sub_eq polygamma_zero_one_sub_half,
    polygamma_one_three_half, Real.polygamma_one_one_half,
    polygamma_two_three_half, polygamma_two_one, polygamma_two_one_half, riemannZeta_two_re,
    riemannZeta_four_re, log_four, log_one_twenty_eight]
  ring

/-- Corrected Example of Theorem `\label{TH7}` (`\eqref{EQTH7.2}`, $k = 2$, lines 1242–1246,
with prefactor `1 / 6912` instead of printed `1 / 13824` on line 1244). -/
theorem example_TH7_2_two :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (2 * (n : ℝ) + 7) ^ 3) =
      1 / 6912 * (27 * (HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) 4).re -
        108 * Real.pi * (8 + Real.pi ^ 2 * (3 + Real.log 16) - 7 * (riemannZeta 3).re) +
        16336 - 4320 * DirichletBeta.catalanConstant -
        27 * (HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) 4).re) ∧
    (∑' z : ℕ × ℕ,
        (-1 : ℝ) ^ (z.1 + z.2) * Real.milgramConst z.1 0 /
          (((z.1 : ℝ) + 1 / 2) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 7) ^ 3)) =
      1 / 6912 * (27 * (HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) 4).re -
        108 * Real.pi * (8 + Real.pi ^ 2 * (3 + Real.log 16) - 7 * (riemannZeta 3).re) +
        16336 - 4320 * DirichletBeta.catalanConstant -
        27 * (HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) 4).re) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH7_2 2).1 (lemma_PTH7_odd 2)
    (tsum_congr fun z ↦ by push_cast; ring) (theorem_TH7_2 2).2 ?_
  simp only [Nat.cast_ofNat, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← Real.polygamma_zero]
  rw [eq_add_of_sub_eq polygamma_zero_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_zero_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_one_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_one_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_two_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_two_five_quarter_sub_three_quarter,
    dirichletBeta_four_re_eq_hurwitzZeta, log_sixteen]
  ring

/-- Inequality showing that the printed prefactor `1 / 13824` on line 1244 of `1-6.05.tex` differs
from the true prefactor `1 / 6912` in `example_TH7_2_two`. -/
theorem example_TH7_2_two_source_13824_ne :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (2 * (n : ℝ) + 7) ^ 3) ≠
      1 / 13824 * (27 * (HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) 4).re -
        108 * Real.pi * (8 + Real.pi ^ 2 * (3 + Real.log 16) - 7 * (riemannZeta 3).re) +
        16336 - 4320 * DirichletBeta.catalanConstant -
        27 * (HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) 4).re) := by
  have hpos : 0 < paperI 6 1 2 1 := paperI_pos_of_even ⟨1, rfl⟩
  have hconv : (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
      (2 * (n : ℝ) + 7) ^ 3) = paperI 6 1 2 1 :=
    (tsum_congr fun n ↦ by push_cast; ring).trans (theorem_TH7_2 2).1
  have heq_I := hconv.symm.trans example_TH7_2_two.1
  intro heq; rw [example_TH7_2_two.1] at heq; linarith

/-! ### Theorem `\label{TH8}` (`\eqref{EQTH8.1}`, `\eqref{EQTH8.2}`, Lines 1250–1367) -/

private lemma hasSum_TH8_oddHarmonic (m : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + (m : ℝ) + 3) ^ 3)) (paperI (m + 2) 2 2 0) := by
  refine (hasSum_oddHarmonic_arctan_sq_integral m 2).congr_fun fun n ↦ ?_
  push_cast; simp only [Nat.factorial_two, Nat.cast_ofNat, pow_add, pow_two]; ring

private lemma hasSum_TH8_milgram (m : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.milgramConst n 1 /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + (m : ℝ) + 3) ^ 3)) (paperI (m + 2) 2 2 0) := by
  refine (hasSum_milgram_one_of_oddHarmonic
    (s := fun n : ℕ ↦ (-1 : ℝ) ^ n * 2) (D := fun n : ℕ ↦ (2 * (n : ℝ) + (m : ℝ) + 3) ^ 3)
    (fun _ ↦ by positivity) ((hasSum_TH8_oddHarmonic m).congr_fun fun _ ↦ by ring)).congr_fun
    fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hden : (2 * (n : ℝ) + (m : ℝ) + 3) ^ 3 ≠ 0 := by positivity
  field_simp [hn1, hden]

/-- Theorem `\label{TH8}`, equation `\eqref{EQTH8.1}` (`1-6.05.tex`, lines 1251–1284):
for all $k \in \mathbb{N}$,
$$\sum_{n=0}^\infty \frac{(-1)^n 2 h_{n+1}}{(n + 1)(2n + 2k + 3)^3}
  = \sum_{n=0}^\infty \frac{(-1)^n t_n(1)}{(n + 1)(2n + 2k + 3)^3}
  = I(2k + 2, 2, 2, 0).$$ -/
theorem theorem_TH8_1 (k : ℕ) :
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ^ 3)) =
      paperI (2 * k + 2) 2 2 0 ∧
    (∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 1 /
          (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ^ 3)) =
      -2 / (2 * (k : ℝ) + 1) *
          ((∑ j ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ (j + 1) / ((k : ℝ) + 1 - (j : ℝ)) ^ 3 *
                (1 / 512 *
                  (32 * Real.pi - 32 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
                    32 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) +
                    16 * ((k : ℝ) + 1 - (j : ℝ)) *
                      (Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                        Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4)) -
                    4 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2 *
                      (Real.polygamma 2 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                        Real.polygamma 2 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4))))) +
            (-1 : ℝ) ^ k *
              (7 * Real.pi / 64 * (riemannZeta 3).re + (DirichletBeta.dirichletBeta 4).re -
                Real.pi ^ 3 / 16 * Real.log 2)) -
        2 / (2 * (k : ℝ) + 1) ^ 2 *
          (-Real.pi ^ 2 / 16 +
            (k : ℝ) / (2 * (k : ℝ) + 1) *
              (Real.pi ^ 2 / 8 -
                (∑ j ∈ Finset.Icc 1 k,
                  (-1 : ℝ) ^ (j + 1) *
                    (Real.pi + fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
                    (2 * ((k : ℝ) + 1 - (j : ℝ)))) -
                (-1 : ℝ) ^ k * 2 * DirichletBeta.catalanConstant +
                (-1 : ℝ) ^ k * (Real.pi * Real.log 2 / 2)) -
            2 *
              ((∑ j ∈ Finset.Icc 1 k,
                  (-1 : ℝ) ^ (j + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2) *
                    (4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                      4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) -
                      4 * Real.pi -
                      2 * ((k : ℝ) + 1 - (j : ℝ)) *
                        (Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                          Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4)))) +
                (-1 : ℝ) ^ k / 96 *
                  (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3)) +
            2 *
              ((∑ j ∈ Finset.Icc 1 k,
                  (-1 : ℝ) ^ (j + 1) *
                    (Real.pi + fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
                      fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) / 4)) /
                    (8 * ((k : ℝ) + 1 - (j : ℝ)))) +
                (-1 : ℝ) ^ k / 8 *
                  (4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2))) := by
  have h1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ^ 3)) (paperI (2 * k + 2) 2 2 0) :=
    (hasSum_TH8_oddHarmonic (2 * k)).congr_fun fun n ↦ by push_cast; ring
  have h2 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.milgramConst n 1 /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ^ 3)) (paperI (2 * k + 2) 2 2 0) :=
    (hasSum_TH8_milgram (2 * k)).congr_fun fun n ↦ by push_cast; ring
  rw [h1.tsum_eq, h2.tsum_eq, lemma_PTH8_even k]; exact ⟨rfl, rfl⟩

/-- Counterexample at $k = 2$ showing that the shifted denominator
$(n + 1)(2n + 2k - 1)^3$ on line 1253 of `1-6.05.tex` in `\eqref{EQTH8.1}` disagrees with
$I(6, 2, 2, 0)$. -/
theorem theorem_TH8_1_source_denom_ne_two :
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * Real.milgramConst n 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 3)) ≠
      paperI 6 2 2 0 := by
  have h0 : (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 3)) = paperI 2 2 2 0 :=
    (tsum_congr fun n ↦ by push_cast; ring).trans (hasSum_TH8_milgram 0).tsum_eq
  rw [h0]; exact paperI_add_ne_of_lt (by decide : 0 < 4) 2 2 0 (by decide)

/-- Theorem `\label{TH8}`, equation `\eqref{EQTH8.2}` (`1-6.05.tex`, lines 1286–1322):
for all $k \in \mathbb{N}$,
$$\sum_{n=0}^\infty \frac{(-1)^n 2 h_{n+1}}{(n + 1)(2n + 2k + 4)^3}
  = \sum_{n=0}^\infty \frac{(-1)^n t_n(1)}{(n + 1)(2n + 2k + 4)^3}
  = I(2k + 3, 2, 2, 0).$$ -/
theorem theorem_TH8_2 (k : ℕ) :
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4) ^ 3)) =
      paperI (2 * k + 3) 2 2 0 ∧
    (∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 1 /
          (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4) ^ 3)) =
      -1 / ((k : ℝ) + 1) *
          ((∑ j ∈ Finset.Icc 1 (k + 1),
              (-1 : ℝ) ^ (j + 1) / (64 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 3) *
                (32 * Real.pi - 32 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
                   32 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) +
                  8 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                    (Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                      Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2)) -
                  (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2 *
                    (Real.polygamma 2 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                      Real.polygamma 2 ((2 + (k : ℝ) - (j : ℝ)) / 2)))) +
            (-1 : ℝ) ^ (k + 1) *
              (1 / 2 *
                  (11 / 4 * (riemannZeta 4).re - 7 / 4 * (riemannZeta 3).re * Real.log 2 +
                    1 / 2 * (riemannZeta 2).re * (Real.log 2) ^ 2 - 1 / 12 * (Real.log 2) ^ 4 -
                    2 * MultipleZeta.polylog 4 (1 / 2 : ℝ)) -
                25 / 128 * (riemannZeta 4).re)) -
        1 / (2 * ((k : ℝ) + 1) ^ 2) *
          (-Real.pi ^ 2 / 16 +
            (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) *
              (Real.pi ^ 2 / 8 -
                (∑ j ∈ Finset.Icc 1 (k + 1),
                  (-1 : ℝ) ^ (j + 1) *
                    (Real.pi + fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                      fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
                    (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) +
                (-1 : ℝ) ^ k * Real.pi ^ 2 / 8) -
            2 *
              ((∑ j ∈ Finset.Icc 1 (k + 1),
                  (-1 : ℝ) ^ (j + 1) *
                    (1 / (16 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2)) *
                    (-4 * Real.pi + 4 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                      4 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
                      (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                        Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
                      (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                        Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2))) +
                (-1 : ℝ) ^ (k + 1) / 16 *
                  (-4 * DirichletBeta.catalanConstant * Real.pi + 7 * (riemannZeta 3).re)) +
            2 *
              ((∑ j ∈ Finset.Icc 1 (k + 1),
                  (-1 : ℝ) ^ (j + 1) *
                    (Real.pi + fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                      fracHarmonic (((k : ℝ) + 1 - (j : ℝ)) / 2)) /
                    (4 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)))) +
                (-1 : ℝ) ^ (k + 1) * Real.pi ^ 2 / 32)) := by
  have h1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4) ^ 3)) (paperI (2 * k + 3) 2 2 0) := by
    convert hasSum_TH8_oddHarmonic (2 * k + 1) using 3; push_cast; ring
  have h2 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.milgramConst n 1 /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4) ^ 3)) (paperI (2 * k + 3) 2 2 0) := by
    convert hasSum_TH8_milgram (2 * k + 1) using 3; push_cast; ring
  rw [h1.tsum_eq, h2.tsum_eq, lemma_PTH8_odd k]; exact ⟨rfl, rfl⟩

/-- Counterexample at $k = 2$ showing that the shifted denominator $(n + 1)(2n + 2k)^3$ on line
1288 of `1-6.05.tex` in `\eqref{EQTH8.2}` disagrees with $I(7, 2, 2, 0)$. -/
theorem theorem_TH8_2_source_denom_ne_two :
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * Real.milgramConst n 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 4) ^ 3)) ≠
      paperI 7 2 2 0 := by
  have h0 : (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + 4) ^ 3)) = paperI 3 2 2 0 :=
    (tsum_congr fun n ↦ by push_cast; ring).trans (hasSum_TH8_milgram 1).tsum_eq
  rw [h0]; exact paperI_add_ne_of_lt (by decide : 1 < 5) 2 2 0 (by decide)

/-- Example of Theorem `\label{TH8}` (`\eqref{EQTH8.1}`, $k = 1$, lines 1340–1346). -/
theorem example_TH8_1_one :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 5) ^ 3)) =
      1 / 3456 * (9 * (HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) 4).re + 16 * Real.pi ^ 2 -
        32 * Real.pi * (19 + 3 * (Real.log 2) ^ 2 + Real.log 4) -
        24 * Real.pi ^ 3 * (5 + Real.log 64) + 3072 * paperW3 +
        252 * Real.pi * (riemannZeta 3).re + 5440 - 1664 * DirichletBeta.catalanConstant -
        9 * (HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) 4).re) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 5) ^ 3)) =
      1 / 3456 * (9 * (HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) 4).re + 16 * Real.pi ^ 2 -
        32 * Real.pi * (19 + 3 * (Real.log 2) ^ 2 + Real.log 4) -
        24 * Real.pi ^ 3 * (5 + Real.log 64) + 3072 * paperW3 +
        252 * Real.pi * (riemannZeta 3).re + 5440 - 1664 * DirichletBeta.catalanConstant -
        9 * (HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) 4).re) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH8_1 1).1 (lemma_PTH8_even 1)
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH8_1 1).2 ?_
  simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, pow_one, mul_one]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    eq_add_of_sub_eq polygamma_zero_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_one_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_two_five_quarter_sub_three_quarter,
    dirichletBeta_four_re_eq_hurwitzZeta, log_four, log_sixty_four]
  ring

/-- Example of Theorem `\label{TH8}` (`\eqref{EQTH8.2}`, $k = 1$, lines 1348–1352). -/
theorem example_TH8_2_one :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 6) ^ 3)) =
      1 / 69120 * (80 * (265 - 54 * DirichletBeta.catalanConstant) * Real.pi -
        453 * Real.pi ^ 4 - 160 * Real.pi ^ 2 * (13 + 9 * (Real.log 2) ^ 2) +
        40 * (230 + 864 * MultipleZeta.polylog 4 (1 / 2 : ℝ) - 27 * (riemannZeta 3).re +
          4 * Real.log 2 * (-302 + 9 * (Real.log 2) ^ 3 + 189 * (riemannZeta 3).re))) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 6) ^ 3)) =
      1 / 69120 * (80 * (265 - 54 * DirichletBeta.catalanConstant) * Real.pi -
        453 * Real.pi ^ 4 - 160 * Real.pi ^ 2 * (13 + 9 * (Real.log 2) ^ 2) +
        40 * (230 + 864 * MultipleZeta.polylog 4 (1 / 2 : ℝ) - 27 * (riemannZeta 3).re +
          4 * Real.log 2 * (-302 + 9 * (Real.log 2) ^ 3 + 189 * (riemannZeta 3).re))) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH8_2 1).1 (lemma_PTH8_odd 1)
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH8_2 1).2 ?_
  simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 by decide,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [fracHarmonic_one_half, fracHarmonic_neg_half,
    eq_add_of_sub_eq polygamma_zero_three_half_sub_one,
    eq_add_of_sub_eq polygamma_zero_one_sub_half, polygamma_one_three_half,
    Real.polygamma_one_one_half, polygamma_two_three_half,
    polygamma_two_one, polygamma_two_one_half, riemannZeta_two_re, riemannZeta_four_re]
  ring

/-- Corrected Example of Theorem `\label{TH8}` (`\eqref{EQTH8.1}`, $k = 2$, lines 1354–1360,
with integer `30481` instead of printed `30841` on line 1359). -/
theorem example_TH8_1_two :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 7) ^ 3)) =
      1 / 864000 * (305856 * DirichletBeta.catalanConstant -
        345600 * (DirichletBeta.dirichletBeta 4).re +
        72 * (12 * Real.pi ^ 2 + 15 * Real.pi ^ 3 * (19 + 20 * Real.log 2) +
          3 * Real.pi * (312 + 8 * Real.log 2 * (2 + Real.log 32) -
            175 * (riemannZeta 3).re)) -
        32 * (30481 + 8640 * paperW3)) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 7) ^ 3)) =
      1 / 864000 * (305856 * DirichletBeta.catalanConstant -
        345600 * (DirichletBeta.dirichletBeta 4).re +
        72 * (12 * Real.pi ^ 2 + 15 * Real.pi ^ 3 * (19 + 20 * Real.log 2) +
          3 * Real.pi * (312 + 8 * Real.log 2 * (2 + Real.log 32) -
            175 * (riemannZeta 3).re)) -
        32 * (30481 + 8640 * paperW3)) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH8_1 2).1 (lemma_PTH8_even 2)
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH8_1 2).2 ?_
  simp only [Nat.cast_ofNat, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    eq_add_of_sub_eq fracHarmonic_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_zero_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_zero_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_one_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_one_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_two_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_two_five_quarter_sub_three_quarter, log_thirty_two]
  ring

/-- Inequality showing that the printed integer `30841` on line 1359 of `1-6.05.tex` differs from
the true integer `30481` in `example_TH8_1_two`. -/
theorem example_TH8_1_two_source_30841_ne :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 7) ^ 3)) ≠
      1 / 864000 * (305856 * DirichletBeta.catalanConstant -
        345600 * (DirichletBeta.dirichletBeta 4).re +
        72 * (12 * Real.pi ^ 2 + 15 * Real.pi ^ 3 * (19 + 20 * Real.log 2) +
          3 * Real.pi * (312 + 8 * Real.log 2 * (2 + Real.log 32) -
            175 * (riemannZeta 3).re)) -
        32 * (30841 + 8640 * paperW3)) := by
  rw [example_TH8_1_two.1]; intro heq; linarith

/-- Example of Theorem `\label{TH8}` (`\eqref{EQTH8.2}`, $k = 2$, lines 1361–1365). -/
theorem example_TH8_2_two :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (2 * Harmonic.oddHarmonic (n + 1) 1) /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 8) ^ 3)) =
      1 / 2592000 * (32 * (-15523 + 2250 * DirichletBeta.catalanConstant) * Real.pi +
        11325 * Real.pi ^ 4 + 360 * Real.pi ^ 2 * (149 + 100 * (Real.log 2) ^ 2) -
        8 * (33787 - 138184 * Real.log 2 + 4500 * (Real.log 2) ^ 4 +
          108000 * MultipleZeta.polylog 4 (1 / 2 : ℝ) +
          900 * (-17 + 105 * Real.log 2) * (riemannZeta 3).re)) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 8) ^ 3)) =
      1 / 2592000 * (32 * (-15523 + 2250 * DirichletBeta.catalanConstant) * Real.pi +
        11325 * Real.pi ^ 4 + 360 * Real.pi ^ 2 * (149 + 100 * (Real.log 2) ^ 2) -
        8 * (33787 - 138184 * Real.log 2 + 4500 * (Real.log 2) ^ 4 +
          108000 * MultipleZeta.polylog 4 (1 / 2 : ℝ) +
          900 * (-17 + 105 * Real.log 2) * (riemannZeta 3).re)) := by
  refine eq_and_eq_of_congr
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH8_2 2).1 (lemma_PTH8_odd 2)
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH8_2 2).2 ?_
  simp only [Nat.cast_ofNat, show (2 : ℕ) + 1 = 3 by decide,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [fracHarmonic_one, fracHarmonic_one_half, fracHarmonic_neg_half,
    eq_add_of_sub_eq polygamma_zero_two_sub_three_half,
    eq_add_of_sub_eq polygamma_zero_three_half_sub_one,
    eq_add_of_sub_eq polygamma_zero_one_sub_half, polygamma_one_two, polygamma_one_three_half,
    Real.polygamma_one_one_half, polygamma_two_two, polygamma_two_three_half,
    polygamma_two_one, polygamma_two_one_half, riemannZeta_two_re, riemannZeta_four_re]
  ring

end Papers.arxiv_2308_01583
