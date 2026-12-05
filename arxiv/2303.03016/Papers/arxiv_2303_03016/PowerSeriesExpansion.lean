module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density of a strictly stable law at large $X$", arXiv:2303.03016,
   https://arxiv.org/abs/2303.03016v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03016.CauchyCase
public import Papers.arxiv_2303_03016.ContourDeformation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Large-`x` Power Series Expansion and Remainder Bounds (`theor:pdfExpansion`)

Formalizes Theorem `\ref{theor:pdfExpansion}` (`eq:g_expan`, `eq:g_NInf`, `eq:R_NInf`,
`pdf_x2inf_eng.tex:362-462`) for every admissible `(α, θ)` with `|θ| < 1`:

1. Complex exponential Taylor remainder `expTaylorRem` and uniform bound `‖w‖ ^ N / N!` on
   `w.re ≤ 0`.
2. Uniform-in-`x` remainder bounds on `(0, ∞)` via
   `Complex.integral_cpow_mul_exp_neg_mul_exp_I_mul` (`α ≠ 1`) and `hasSum_stableSeriesTerm_one`
   on `(1, ∞)` (`α = 1`).
3. Asymptotic `O(|x| ^ (-(α * max N 1 + 1)))` / `O(|x| ^ (-(α * N + 1)))` estimates and eventual
   `eq:R_NInf` validity in `cobounded ℝ`.
4. Counterexample at `α = 1, θ = 99 / 100, x = 101 / 100, N = 1` refuting universal `x > 0`
   validity of `eq:R_NInf`.
-/

public section

noncomputable section

open Asymptotics Bornology Complex Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2303_03016

/-! ### Complex exponential Taylor remainder on `w.re ≤ 0` -/

/-- The `N`-th Taylor remainder of `cexp` at `0`: `cexp w - ∑ n ∈ range N, w ^ n / n!`. -/
def expTaylorRem (N : ℕ) (w : ℂ) : ℂ :=
  cexp w - ∑ n ∈ Finset.range N, w ^ n / (n.factorial : ℂ)

/-- Unapplied definitional equality for `expTaylorRem`. -/
theorem expTaylorRem_def :
    expTaylorRem = fun N w ↦ cexp w - ∑ n ∈ Finset.range N, w ^ n / (n.factorial : ℂ) := by
  funext N w; rw [expTaylorRem]

/-- Applied unfolding of `expTaylorRem`. -/
@[simp] theorem expTaylorRem_apply (N : ℕ) (w : ℂ) :
    expTaylorRem N w = cexp w - ∑ n ∈ Finset.range N, w ^ n / (n.factorial : ℂ) := by
  rw [expTaylorRem]

theorem expTaylorRem_zero (w : ℂ) : expTaylorRem 0 w = cexp w := by
  simp [expTaylorRem]

private lemma expTaylorRem_succ_at_zero (N : ℕ) : expTaylorRem (N + 1) 0 = 0 := by
  rw [expTaylorRem_apply, Complex.exp_zero, Finset.sum_range_succ', pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one]
  simp

private lemma hasDerivAt_expTaylorRem_succ_mul (N : ℕ) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expTaylorRem (N + 1) ((s : ℂ) * w))
      (w * expTaylorRem N ((t : ℂ) * w)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
  have hexp : HasDerivAt (fun s : ℝ ↦ cexp ((s : ℂ) * w)) (cexp ((t : ℂ) * w) * w) t :=
    (Complex.hasDerivAt_exp ((t : ℂ) * w)).comp t hline
  have hterm : ∀ n ∈ Finset.range N, HasDerivAt
      (fun s : ℝ ↦ ((s : ℂ) * w) ^ (n + 1) / ((n + 1).factorial : ℂ))
      (w * ((t : ℂ) * w) ^ n / (n.factorial : ℂ)) t := fun n _ ↦ by
    have hpow := (hline.pow (n + 1)).div_const ((n + 1).factorial : ℂ)
    convert hpow using 1
    rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast
    have hfac : ((n.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hfac, hn1]
  have hfn : (fun s : ℝ ↦ expTaylorRem (N + 1) ((s : ℂ) * w)) =
      fun s : ℝ ↦ cexp ((s : ℂ) * w) - (1 +
        ∑ n ∈ Finset.range N, ((s : ℂ) * w) ^ (n + 1) / ((n + 1).factorial : ℂ)) := by
    ext s; rw [expTaylorRem_apply, Finset.sum_range_succ']; simp [add_comm]
  rw [hfn]
  convert hexp.sub ((HasDerivAt.fun_sum hterm).const_add 1) using 1
  rw [expTaylorRem_apply, mul_sub, Finset.mul_sum]
  have hrew : (∑ x ∈ Finset.range N, w * ((t : ℂ) * w) ^ x / (x.factorial : ℂ)) =
      ∑ x ∈ Finset.range N, w * (((t : ℂ) * w) ^ x / (x.factorial : ℂ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]; ring

/-- Integral recurrence for `expTaylorRem`. -/
theorem expTaylorRem_succ_eq_integral (N : ℕ) (w : ℂ) :
    expTaylorRem (N + 1) w = ∫ t in (0 : ℝ)..1, w * expTaylorRem N ((t : ℂ) * w) := by
  have hc : Continuous fun t : ℝ ↦ w * expTaylorRem N ((t : ℂ) * w) := by
    simp_rw [expTaylorRem_apply]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_expTaylorRem_succ_mul N w t) (hc.intervalIntegrable 0 1)
  rw [hftc, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    expTaylorRem_succ_at_zero, sub_zero]

/-- Uniform Taylor remainder bound on the closed left half-plane `w.re ≤ 0`. -/
theorem norm_expTaylorRem_le {N : ℕ} {w : ℂ} (hw : w.re ≤ 0) :
    ‖expTaylorRem N w‖ ≤ ‖w‖ ^ N / (N.factorial : ℝ) := by
  induction N generalizing w with
  | zero =>
    rw [expTaylorRem_zero, Complex.norm_exp, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact Real.exp_le_one_iff.mpr hw
  | succ N ih =>
    rw [expTaylorRem_succ_eq_integral]
    have hcont : Continuous fun t : ℝ ↦ w * expTaylorRem N ((t : ℂ) * w) := by
      simp_rw [expTaylorRem_apply]; fun_prop
    have hle : ∫ t in (0 : ℝ)..1, ‖w * expTaylorRem N ((t : ℂ) * w)‖ ≤
        ∫ t in (0 : ℝ)..1, (‖w‖ ^ (N + 1) / (N.factorial : ℝ)) * t ^ N := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcont.norm.intervalIntegrable 0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1)
        fun t ht ↦ ?_
      have htre : ((t : ℂ) * w).re ≤ 0 := by
        rw [Complex.re_ofReal_mul]; exact mul_nonpos_of_nonneg_of_nonpos ht.1 hw
      have hih := ih htre
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_pow] at hih
      rw [norm_mul]
      calc ‖w‖ * ‖expTaylorRem N ((t : ℂ) * w)‖
          ≤ ‖w‖ * (t ^ N * ‖w‖ ^ N / (N.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hih (norm_nonneg w)
        _ = (‖w‖ ^ (N + 1) / (N.factorial : ℝ)) * t ^ N := by rw [pow_succ']; ring
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (hle.trans_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero N),
      one_pow, sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-! ### Uniform-in-`x` remainder bounds for `x > 0` -/

private lemma abs_sub_stableSeriesPartial_le_of_ray {α θ x β : ℝ} {a c : ℂ}
    (hα : 0 < α) (hx : 0 < x) (hβ1 : -(π / 2) < β) (hβ2 : β < π / 2)
    (hare : a.re ≤ 0) (hanorm : ‖a‖ = 1) (hcnorm : ‖c‖ = 1)
    (hdens : stdStableDensity α θ x = (π * x)⁻¹ * (c * ∫ τ in Ioi (0 : ℝ),
      cexp (-((τ : ℂ) * cexp (I * (β : ℂ))) + a * (((τ / x : ℝ) ^ α : ℝ) : ℂ))).re)
    (hphase : ∀ n : ℕ, (c * a ^ n * cexp (-I * ((α * n + 1 : ℝ) : ℂ) * (β : ℂ))).re =
      (-1 : ℝ) ^ (n + 1) * Real.sin (π / 2 * α * n * (1 + θ))) (M : ℕ) :
    |stdStableDensity α θ x - stableSeriesPartial α θ x M| ≤
      (x ^ (-(α * M + 1)) / (π * (M.factorial : ℝ))) * Real.Gamma (α * M + 1) /
        (Real.cos β) ^ (α * M + 1) := by
  have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨hβ1, hβ2⟩
  let w : ℝ → ℂ := fun τ ↦ a * (((τ / x : ℝ) ^ α : ℝ) : ℂ)
  let termInt : ℕ → ℝ → ℂ := fun n τ ↦
    cexp (-((τ : ℂ) * cexp (I * (β : ℂ)))) * (w τ ^ n / (n.factorial : ℂ))
  let remInt : ℝ → ℂ := fun τ ↦ cexp (-((τ : ℂ) * cexp (I * (β : ℂ)))) * expTaylorRem M (w τ)
  have hnorm_exp : ∀ τ : ℝ, ‖cexp (-((τ : ℂ) * cexp (I * (β : ℂ))))‖ =
      Real.exp (-(Real.cos β * τ)) := fun τ ↦ by
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, mul_comm I (β : ℂ),
      Complex.exp_ofReal_mul_I_re]; ring_nf
  have hw_re : ∀ τ : ℝ, 0 < τ → (w τ).re ≤ 0 := fun τ hτ ↦ by
    dsimp [w]; rw [mul_comm, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (div_pos hτ hx).le _) hare
  have hw_norm : ∀ τ : ℝ, 0 < τ → ‖w τ‖ = (τ / x) ^ α := fun τ hτ ↦ by
    dsimp [w]; rw [norm_mul, hanorm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (div_pos hτ hx).le _)]
  have hw_rpow : ∀ (k : ℕ) {τ : ℝ}, 0 < τ → ((τ / x) ^ α) ^ k =
      x ^ (-(α * k)) * τ ^ (α * k) := fun k τ hτ ↦ by
    rw [← Real.rpow_natCast ((τ / x) ^ α) k, ← Real.rpow_mul (div_pos hτ hx).le,
      Real.div_rpow hτ.le hx.le, div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm]
  have hcont_w : ContinuousOn w (Ioi 0) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_id.div_const x).rpow_const fun _ _ ↦ Or.inr hα.le))
  have hdom_mk : ∀ k : ℕ, IntegrableOn (fun τ : ℝ ↦ (x ^ (-(α * k)) / (k.factorial : ℝ)) *
      (τ ^ (α * k) * Real.exp (-(Real.cos β * τ)))) (Ioi 0) := fun k ↦
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (show 0 < α * k + 1 by positivity)
      hcos).const_mul (x ^ (-(α * k)) / (k.factorial : ℝ))).congr
      (ae_of_all _ fun _ ↦ by simp only [add_sub_cancel_right])
  have hterm_int : ∀ n : ℕ, IntegrableOn (termInt n) (Ioi 0) := fun n ↦ by
    have hmeas : AEStronglyMeasurable (termInt n) (volume.restrict (Ioi 0)) :=
      ((by fun_prop : Continuous fun τ : ℝ ↦
        cexp (-((τ : ℂ) * cexp (I * (β : ℂ))))).continuousOn.mul
        ((hcont_w.pow n).div_const _)).aestronglyMeasurable measurableSet_Ioi
    refine (hdom_mk n).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    dsimp only [termInt]
    rw [norm_mul, hnorm_exp, norm_div, norm_pow, hw_norm τ hτ, Complex.norm_natCast,
      hw_rpow n hτ]
    exact le_of_eq (by ring)
  have hrem_int : IntegrableOn remInt (Ioi 0) := by
    have hcont_rem : ContinuousOn (fun τ ↦ expTaylorRem M (w τ)) (Ioi 0) := by
      simp_rw [expTaylorRem_apply]
      exact (Complex.continuous_exp.comp_continuousOn hcont_w).sub
        (continuousOn_finsetSum _ fun n _ ↦ (hcont_w.pow n).div_const _)
    have hmeas : AEStronglyMeasurable remInt (volume.restrict (Ioi 0)) :=
      ((by fun_prop : Continuous fun τ : ℝ ↦
        cexp (-((τ : ℂ) * cexp (I * (β : ℂ))))).continuousOn.mul hcont_rem).aestronglyMeasurable
        measurableSet_Ioi
    refine (hdom_mk M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    dsimp only [remInt]; rw [norm_mul, hnorm_exp]
    have hb := (norm_expTaylorRem_le (N := M) (hw_re τ hτ)).trans_eq
      (by rw [hw_norm τ hτ, hw_rpow M hτ])
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (by ring)
  have hsplit : ∫ τ in Ioi (0 : ℝ), cexp (-((τ : ℂ) * cexp (I * (β : ℂ))) + w τ) =
      (∑ n ∈ Finset.range M, ∫ τ in Ioi (0 : ℝ), termInt n τ) +
        ∫ τ in Ioi (0 : ℝ), remInt τ := by
    have hcongr : ∫ τ in Ioi (0 : ℝ), cexp (-((τ : ℂ) * cexp (I * (β : ℂ))) + w τ) =
        ∫ τ in Ioi (0 : ℝ), ((∑ n ∈ Finset.range M, termInt n τ) + remInt τ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      dsimp only [termInt, remInt]
      rw [Complex.exp_add, expTaylorRem_apply, ← Finset.mul_sum, ← mul_add, add_sub_cancel]
    rw [hcongr, integral_add (integrable_finsetSum _ fun n _ ↦ hterm_int n) hrem_int,
      integral_finsetSum _ fun n _ ↦ hterm_int n]
  have hsum_eval : (π * x)⁻¹ *
      (c * ∑ n ∈ Finset.range M, ∫ τ in Ioi (0 : ℝ), termInt n τ).re =
      stableSeriesPartial α θ x M := by
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, stableSeriesPartial_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hint_n : ∫ τ in Ioi (0 : ℝ), termInt n τ =
        a ^ n * ((x ^ (-(α * n)) / (n.factorial : ℝ) : ℝ) : ℂ) *
          (Complex.Gamma ((α * n + 1 : ℝ) : ℂ) * (1 : ℂ) ^ (-((α * n + 1 : ℝ) : ℂ)) *
            cexp (-I * ((α * n + 1 : ℝ) : ℂ) * (β : ℂ))) := by
      have hcongr : ∫ τ in Ioi (0 : ℝ), termInt n τ =
          ∫ τ in Ioi (0 : ℝ), (a ^ n * ((x ^ (-(α * n)) / (n.factorial : ℝ) : ℝ) : ℂ)) *
            ((τ : ℂ) ^ (((α * n + 1 : ℝ) : ℂ) - 1) *
              cexp (-(((1 : ℝ) : ℂ) * cexp (I * (β : ℂ))) * (τ : ℂ))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
        dsimp only [termInt, w]
        have hpow : (((τ / x : ℝ) ^ α : ℝ) : ℂ) ^ n =
            (τ : ℂ) ^ (((α * n + 1 : ℝ) : ℂ) - 1) * ((x ^ (-(α * n)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, hw_rpow n hτ, mul_comm (x ^ (-(α * n))), Complex.ofReal_mul,
            Complex.ofReal_cpow hτ.le]
          congr 2; push_cast; ring
        rw [mul_pow, hpow, Complex.ofReal_div]; push_cast; ring
      rw [hcongr, integral_const_mul,
        Complex.integral_cpow_mul_exp_neg_mul_exp_I_mul (c := (1 : ℝ)) zero_lt_one hβ1 hβ2
          (γ := ((α * n + 1 : ℝ) : ℂ)) (by simpa using show 0 < α * n + 1 by positivity),
        Complex.ofReal_one]
    rw [hint_n, Complex.one_cpow, mul_one, Complex.Gamma_ofReal,
      show c * (a ^ n * ((x ^ (-(α * n)) / (n.factorial : ℝ) : ℝ) : ℂ) *
        ((Real.Gamma (α * n + 1) : ℂ) * cexp (-I * ((α * n + 1 : ℝ) : ℂ) * (β : ℂ)))) =
        ((x ^ (-(α * n)) / (n.factorial : ℝ) * Real.Gamma (α * n + 1) : ℝ) : ℂ) *
          (c * a ^ n * cexp (-I * ((α * n + 1 : ℝ) : ℂ) * (β : ℂ))) by push_cast; ring,
      Complex.re_ofReal_mul, hphase n, stableSeriesTerm_def]
    have hxpow : x⁻¹ * x ^ (-(α * n)) = x ^ (-(α * n + 1)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; ring
    rw [mul_inv]
    trans π⁻¹ * (((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ)) * Real.Gamma (α * n + 1) *
        Real.sin (π / 2 * α * n * (1 + θ)) * (x⁻¹ * x ^ (-(α * n))))
    · ring
    · rw [hxpow]
  have hdiff : stdStableDensity α θ x - stableSeriesPartial α θ x M =
      (π * x)⁻¹ * (c * ∫ τ in Ioi (0 : ℝ), remInt τ).re := by
    rw [hdens, hsplit, mul_add, Complex.add_re, mul_add, ← hsum_eval]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_pos pi_pos hx).le)]
  have hre_le : |(c * ∫ τ in Ioi (0 : ℝ), remInt τ).re| ≤ ∫ τ in Ioi (0 : ℝ), ‖remInt τ‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hcnorm, one_mul]; exact norm_integral_le_integral_norm _
  have hint_le : ∫ τ in Ioi (0 : ℝ), ‖remInt τ‖ ≤
      ∫ τ in Ioi (0 : ℝ), (x ^ (-(α * M)) / (M.factorial : ℝ)) *
        (τ ^ (α * M) * Real.exp (-(Real.cos β * τ))) := by
    refine setIntegral_mono_on hrem_int.norm (hdom_mk M) measurableSet_Ioi
      fun τ (hτ : 0 < τ) ↦ ?_
    dsimp only [remInt]; rw [norm_mul, hnorm_exp]
    have hb := (norm_expTaylorRem_le (N := M) (hw_re τ hτ)).trans_eq
      (by rw [hw_norm τ hτ, hw_rpow M hτ])
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (by ring)
  have hint_val : ∫ τ in Ioi (0 : ℝ), (x ^ (-(α * M)) / (M.factorial : ℝ)) *
      (τ ^ (α * M) * Real.exp (-(Real.cos β * τ))) =
      (x ^ (-(α * M)) / (M.factorial : ℝ)) *
        ((1 / Real.cos β) ^ (α * M + 1) * Real.Gamma (α * M + 1)) := by
    rw [integral_const_mul]; congr 1
    simpa [add_sub_cancel_right] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < α * M + 1 by positivity) hcos
  refine (mul_le_mul_of_nonneg_left (hre_le.trans (hint_le.trans_eq hint_val))
    (inv_nonneg.mpr (mul_pos pi_pos hx).le)).trans_eq ?_
  have hxpow : x⁻¹ * x ^ (-(α * M)) = x ^ (-(α * M + 1)) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; ring
  rw [one_div, Real.inv_rpow hcos.le, mul_inv]
  calc π⁻¹ * x⁻¹ * (x ^ (-(α * M)) / (M.factorial : ℝ) *
        (((Real.cos β) ^ (α * M + 1))⁻¹ * Real.Gamma (α * M + 1)))
      = ((x⁻¹ * x ^ (-(α * M))) / (π * (M.factorial : ℝ))) * Real.Gamma (α * M + 1) /
          (Real.cos β) ^ (α * M + 1) := by ring
    _ = (x ^ (-(α * M + 1)) / (π * (M.factorial : ℝ))) * Real.Gamma (α * M + 1) /
          (Real.cos β) ^ (α * M + 1) := by rw [hxpow]

/-- Uniform-in-`x` Taylor remainder bound for `0 < α < 1`, `|θ| < 1`, and `x > 0`. -/
theorem abs_sub_stableSeriesPartial_le_of_lt_one {α θ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : |θ| < 1) (hx : 0 < x) (M : ℕ) :
    |stdStableDensity α θ x - stableSeriesPartial α θ x M| ≤
      (x ^ (-(α * M + 1)) / (π * (M.factorial : ℝ))) * Real.Gamma (α * M + 1) /
        (Real.cos (π / 2 * θ)) ^ (α * M + 1) := by
  have hθ_lt := abs_lt.mp hθ
  have hdens : stdStableDensity α θ x = (π * x)⁻¹ * (I * cexp (-(I * (π / 2 * θ))) *
      ∫ τ in Ioi (0 : ℝ), cexp (-((τ : ℂ) * cexp (I * ((-(π / 2 * θ) : ℝ) : ℂ))) +
        (-cexp (I * (α * π / 2 : ℝ))) * (((τ / x : ℝ) ^ α : ℝ) : ℂ))).re := by
    rw [stdStableDensity_eq_ray_integral_lt_one hα0 hα1 hθ hx]
    congr 3; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by congr 1; push_cast; ring
  have hare : (-cexp (I * (α * π / 2 : ℝ))).re ≤ 0 := by
    rw [Complex.neg_re, mul_comm I, Complex.exp_ofReal_mul_I_re, neg_nonpos]
    exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩).le
  have hcnorm : ‖I * cexp (-(I * (π / 2 * θ)))‖ = 1 := by
    rw [norm_mul, Complex.norm_I, one_mul,
      show -(I * ((π : ℂ) / 2 * (θ : ℂ))) = ((-(π / 2 * θ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hphase : ∀ n : ℕ, (I * cexp (-(I * (π / 2 * θ))) * (-cexp (I * (α * π / 2 : ℝ))) ^ n *
      cexp (-I * ((α * n + 1 : ℝ) : ℂ) * ((-(π / 2 * θ) : ℝ) : ℂ))).re =
      (-1 : ℝ) ^ (n + 1) * Real.sin (π / 2 * α * n * (1 + θ)) := fun n ↦ by
    have hpow : (-cexp (I * (α * π / 2 : ℝ))) ^ n =
        (-1 : ℂ) ^ n * cexp (I * ((α * n * π / 2 : ℝ) : ℂ)) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    have hexp : cexp (-(I * (π / 2 * θ))) * cexp (I * ((α * n * π / 2 : ℝ) : ℂ)) *
        cexp (-I * ((α * n + 1 : ℝ) : ℂ) * ((-(π / 2 * θ) : ℝ) : ℂ)) =
        cexp (((π / 2 * α * n * (1 + θ) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hprod : I * cexp (-(I * (π / 2 * θ))) * (-cexp (I * (α * π / 2 : ℝ))) ^ n *
        cexp (-I * ((α * n + 1 : ℝ) : ℂ) * ((-(π / 2 * θ) : ℝ) : ℂ)) =
        (-1 : ℂ) ^ n * (I * cexp (((π / 2 * α * n * (1 + θ) : ℝ) : ℂ) * I)) := by
      rw [hpow]
      calc I * cexp (-(I * (π / 2 * θ))) *
            ((-1 : ℂ) ^ n * cexp (I * ((α * n * π / 2 : ℝ) : ℂ))) *
            cexp (-I * ((α * n + 1 : ℝ) : ℂ) * ((-(π / 2 * θ) : ℝ) : ℂ))
          = (-1 : ℂ) ^ n * (I * (cexp (-(I * (π / 2 * θ))) *
              cexp (I * ((α * n * π / 2 : ℝ) : ℂ)) *
              cexp (-I * ((α * n + 1 : ℝ) : ℂ) * ((-(π / 2 * θ) : ℝ) : ℂ)))) := by ring
        _ = (-1 : ℂ) ^ n * (I * cexp (((π / 2 * α * n * (1 + θ) : ℝ) : ℂ) * I)) := by rw [hexp]
    rw [hprod, show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, pow_succ]
    ring
  simpa only [Real.cos_neg] using abs_sub_stableSeriesPartial_le_of_ray hα0 hx
    (by nlinarith [pi_pos, hθ_lt.2]) (by nlinarith [pi_pos, hθ_lt.1]) hare
    (by rw [norm_neg, mul_comm I, Complex.norm_exp_ofReal_mul_I]) hcnorm hdens hphase M

/-- Uniform-in-`x` Taylor remainder bound for `1 < α ≤ 2`, `|θ| ≤ 2 / α - 1`, and `x > 0`. -/
theorem abs_sub_stableSeriesPartial_le_of_one_lt {α θ x : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hθ : |θ| ≤ 2 / α - 1) (hx : 0 < x) (M : ℕ) :
    |stdStableDensity α θ x - stableSeriesPartial α θ x M| ≤
      (x ^ (-(α * M + 1)) / (π * (M.factorial : ℝ))) * Real.Gamma (α * M + 1) /
        (Real.sin (π / (2 * α) - π / 2 * θ)) ^ (α * M + 1) := by
  have hα0 := zero_lt_one.trans hα1
  set φ₁ := π / (2 * α) - π / 2 * θ
  set β₁ := φ₁ - π / 2
  have habs : |α * θ| ≤ 2 - α := by
    rw [abs_mul, abs_of_pos hα0]
    exact (mul_le_mul_of_nonneg_left hθ hα0.le).trans_eq (by field_simp [hα0.ne'])
  obtain ⟨hge, hle⟩ := abs_le.mp habs
  have hαφ : α * φ₁ = π / 2 - π / 2 * (α * θ) := by dsimp [φ₁]; field_simp [hα0.ne']
  have hφ0 : 0 < φ₁ := pos_of_mul_pos_right (by nlinarith [pi_pos]) hα0.le
  have hφπ : φ₁ < π := lt_of_mul_lt_mul_left (by nlinarith [pi_pos]) hα0.le
  have hdens : stdStableDensity α θ x = (π * x)⁻¹ * (cexp (I * (φ₁ : ℂ)) *
      ∫ τ in Ioi (0 : ℝ), cexp (-((τ : ℂ) * cexp (I * (β₁ : ℂ))) +
        (-I) * (((τ / x : ℝ) ^ α : ℝ) : ℂ))).re := by
    rw [stdStableDensity_eq_ray_integral_gt_one hα1 hα2 hθ hx]
    congr 3; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      dsimp [φ₁, β₁]; congr 1; ring
  have hphase : ∀ n : ℕ, (cexp (I * (φ₁ : ℂ)) * (-I) ^ n *
      cexp (-I * ((α * n + 1 : ℝ) : ℂ) * (β₁ : ℂ))).re =
      (-1 : ℝ) ^ (n + 1) * Real.sin (π / 2 * α * n * (1 + θ)) := fun n ↦ by
    have hI : I = cexp (I * ((π / 2 : ℝ) : ℂ)) := by
      rw [mul_comm I, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    have hpow : (-I) ^ n = (-1 : ℂ) ^ n * cexp (I * ((n * (π / 2) : ℝ) : ℂ)) := by
      rw [neg_eq_neg_one_mul, mul_pow]
      congr 1; conv_lhs => rw [hI]
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hαφC : (α : ℂ) * (φ₁ : ℂ) =
        ((π / 2 : ℝ) : ℂ) - ((π / 2 : ℝ) : ℂ) * ((α : ℂ) * (θ : ℂ)) := by exact_mod_cast hαφ
    have harg : I * (φ₁ : ℂ) + I * ((n * (π / 2) : ℝ) : ℂ) +
        -I * ((α * n + 1 : ℝ) : ℂ) * (β₁ : ℂ) =
        I * ((π / 2 : ℝ) : ℂ) + ((π / 2 * α * n * (1 + θ) : ℝ) : ℂ) * I := by
      calc I * (φ₁ : ℂ) + I * ((n * (π / 2) : ℝ) : ℂ) +
            -I * ((α * n + 1 : ℝ) : ℂ) * (β₁ : ℂ)
          = I * ((π / 2 : ℝ) : ℂ) + I * ((n : ℂ) * ((π / 2 : ℝ) : ℂ) +
              (n : ℂ) * ((α : ℂ) * ((π / 2 : ℝ) : ℂ)) - (n : ℂ) * ((α : ℂ) * (φ₁ : ℂ))) := by
              dsimp [β₁]; push_cast; ring
        _ = I * ((π / 2 : ℝ) : ℂ) + ((π / 2 * α * n * (1 + θ) : ℝ) : ℂ) * I := by
              rw [hαφC]; push_cast; ring
    have hprod : cexp (I * (φ₁ : ℂ)) * (-I) ^ n *
        cexp (-I * ((α * n + 1 : ℝ) : ℂ) * (β₁ : ℂ)) =
        (-1 : ℂ) ^ n * (I * cexp (((π / 2 * α * n * (1 + θ) : ℝ) : ℂ) * I)) := by
      rw [hpow]
      calc cexp (I * (φ₁ : ℂ)) * ((-1 : ℂ) ^ n * cexp (I * ((n * (π / 2) : ℝ) : ℂ))) *
            cexp (-I * ((α * n + 1 : ℝ) : ℂ) * (β₁ : ℂ))
          = (-1 : ℂ) ^ n * cexp (I * (φ₁ : ℂ) + I * ((n * (π / 2) : ℝ) : ℂ) +
              -I * ((α * n + 1 : ℝ) : ℂ) * (β₁ : ℂ)) := by
              rw [Complex.exp_add, Complex.exp_add]; ring
        _ = (-1 : ℂ) ^ n * (I * cexp (((π / 2 * α * n * (1 + θ) : ℝ) : ℂ) * I)) := by
              rw [harg, Complex.exp_add, ← hI]
    rw [hprod, show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, pow_succ]
    ring
  have hcos_eq : Real.cos β₁ = Real.sin φ₁ := by
    dsimp [β₁]; rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
  simpa only [hcos_eq] using abs_sub_stableSeriesPartial_le_of_ray hα0 hx (by dsimp [β₁]; linarith)
    (by dsimp [β₁]; linarith) (by simp) (by simp)
    (by rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]) hdens hphase M

private lemma abs_inv_pi_mul_stableSeriesTerm_one_le {θ x : ℝ} (hx : 0 < x) (M k : ℕ) :
    |π⁻¹ * stableSeriesTerm 1 θ x (M + k)| ≤ π⁻¹ * x ^ (-(M + 1 : ℝ)) * (x⁻¹) ^ k := by
  have hfac : (((M + k).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [stableSeriesTerm_def, show 1 * ((M + k : ℕ) : ℝ) + 1 = (((M + k : ℕ) : ℝ) + 1) by ring,
    Real.Gamma_nat_eq_factorial, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr pi_pos.le), abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (M + k))),
    div_mul_cancel₀ _ hfac, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  have hpow : x ^ (-(((M + k : ℕ) : ℝ) + 1)) = x ^ (-(M + 1 : ℝ)) * (x⁻¹) ^ k := by
    rw [show -(((M + k : ℕ) : ℝ) + 1) = -(M + 1 : ℝ) + -(k : ℝ) by push_cast; ring,
      Real.rpow_add hx, Real.rpow_neg hx.le (k : ℝ), Real.rpow_natCast, ← inv_pow]
  rw [hpow, one_mul]
  calc π⁻¹ * (|Real.sin (π / 2 * 1 * ((M + k : ℕ) : ℝ) * (1 + θ))| *
        (x ^ (-(M + 1 : ℝ)) * (x⁻¹) ^ k))
      ≤ π⁻¹ * (1 * (x ^ (-(M + 1 : ℝ)) * (x⁻¹) ^ k)) := by gcongr; exact Real.abs_sin_le_one _
    _ = π⁻¹ * x ^ (-(M + 1 : ℝ)) * (x⁻¹) ^ k := by ring

/-- Uniform-in-`x` Taylor remainder bound for `α = 1`, `|θ| < 1`, and `1 < x`. -/
theorem abs_sub_stableSeriesPartial_le_of_one {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < x) (M : ℕ) :
    |stdStableDensity 1 θ x - stableSeriesPartial 1 θ x M| ≤
      x ^ (-(M + 1 : ℝ)) / (π * (1 - x⁻¹)) := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hs := hasSum_stableSeriesTerm_one hθ (by rwa [abs_of_pos hxpos])
  simp only [thetaStar_of_pos hxpos, abs_of_pos hxpos] at hs
  have hs_tail : HasSum (fun k : ℕ ↦ π⁻¹ * stableSeriesTerm 1 θ x (M + k))
      (stdStableDensity 1 θ x - stableSeriesPartial 1 θ x M) := by
    rw [stableSeriesPartial_def, Finset.mul_sum]
    simpa only [add_comm M] using (hasSum_nat_add_iff' M).mpr hs
  have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hsum_val : π⁻¹ * x ^ (-(M + 1 : ℝ)) * (1 - x⁻¹)⁻¹ =
      x ^ (-(M + 1 : ℝ)) / (π * (1 - x⁻¹)) := by
    field_simp [pi_ne_zero, (sub_pos.mpr hinv_lt).ne']
  have hgeom : HasSum (fun k : ℕ ↦ π⁻¹ * x ^ (-(M + 1 : ℝ)) * (x⁻¹) ^ k)
      (x ^ (-(M + 1 : ℝ)) / (π * (1 - x⁻¹))) := by
    rw [← hsum_val]
    exact (hasSum_geometric_of_lt_one (inv_pos.mpr hxpos).le hinv_lt).mul_left _
  exact le_of_tendsto_of_tendsto hs_tail.norm hgeom
    (Eventually.of_forall fun s ↦ (norm_sum_le s _).trans
      (Finset.sum_le_sum fun k _ ↦ abs_inv_pi_mul_stableSeriesTerm_one_le hxpos M k))

/-! ### Theorem `\ref{theor:pdfExpansion}` (`eq:g_expan`, `eq:g_NInf`, `eq:R_NInf`) -/

private lemma eventually_abs_sub_le_const_rpow_atTop {α θ : ℝ} (h : IsAdmissible α θ)
    (hθ : |θ| < 1) (M : ℕ) : ∃ C ≥ 0, ∀ᶠ x in atTop,
      |stdStableDensity α θ x - stableSeriesPartial α θ x M| ≤ C * x ^ (-(α * M + 1)) := by
  have hα0 := h.alpha_pos
  rcases lt_trichotomy α 1 with hα1 | rfl | hα1
  · have hθ_lt := abs_lt.mp hθ
    have hcos : 0 < Real.cos (π / 2 * θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hθ_lt.1], by nlinarith [pi_pos, hθ_lt.2]⟩
    have hΓ := Real.Gamma_pos_of_pos (show 0 < α * M + 1 by positivity)
    have hpow := Real.rpow_pos_of_pos hcos (α * M + 1)
    refine ⟨(Real.Gamma (α * M + 1) / (π * (M.factorial : ℝ))) /
        (Real.cos (π / 2 * θ)) ^ (α * M + 1), by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (abs_sub_stableSeriesPartial_le_of_lt_one h.alpha_pos hα1 hθ hx M).trans_eq (by ring)
  · refine ⟨2 / π, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hinv : x⁻¹ < 1 / 2 :=
      (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
    refine (abs_sub_stableSeriesPartial_le_of_one hθ (by linarith) M).trans ?_
    rw [one_mul]
    calc x ^ (-(M + 1 : ℝ)) / (π * (1 - x⁻¹))
        ≤ x ^ (-(M + 1 : ℝ)) / (π * (1 / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [pi_pos])
      _ = (2 / π) * x ^ (-((M : ℝ) + 1)) := by ring
  · have hα0 := h.alpha_pos; have hθ2 := h.abs_theta_le_two_div_sub_one
    have habs : |α * θ| ≤ 2 - α := by
      rw [abs_mul, abs_of_pos hα0]
      exact (mul_le_mul_of_nonneg_left hθ2 hα0.le).trans_eq (by field_simp [hα0.ne'])
    obtain ⟨hge, hle⟩ := abs_le.mp habs
    have hαφ : α * (π / (2 * α) - π / 2 * θ) = π / 2 - π / 2 * (α * θ) := by
      field_simp [hα0.ne']
    have hsin : 0 < Real.sin (π / (2 * α) - π / 2 * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (pos_of_mul_pos_right (by nlinarith [pi_pos]) hα0.le)
        (lt_of_mul_lt_mul_left (by nlinarith [pi_pos]) hα0.le)
    have hΓ := Real.Gamma_pos_of_pos (show 0 < α * M + 1 by positivity)
    have hpow := Real.rpow_pos_of_pos hsin (α * M + 1)
    refine ⟨(Real.Gamma (α * M + 1) / (π * (M.factorial : ℝ))) /
        (Real.sin (π / (2 * α) - π / 2 * θ)) ^ (α * M + 1), by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (abs_sub_stableSeriesPartial_le_of_one_lt hα1 h.alpha_le_two hθ2 hx M).trans_eq (by ring)

/-- Remainder estimate at `atTop` of exact order `x ^ (-(α * max N 1 + 1))`. -/
theorem isBigO_sub_stableSeriesPartial_max_atTop {α θ : ℝ} (h : IsAdmissible α θ) (hθ : |θ| < 1)
    (N : ℕ) :
    (fun x : ℝ ↦ stdStableDensity α θ x - stableSeriesPartial α θ x N) =O[atTop]
      fun x : ℝ ↦ x ^ (-(α * ((max N 1 : ℕ) : ℝ) + 1)) := by
  obtain ⟨C, _, hev⟩ := eventually_abs_sub_le_const_rpow_atTop h hθ (max N 1)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with x hx hbd
  have hpart : stableSeriesPartial α θ x N = stableSeriesPartial α θ x (max N 1) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · simp [Nat.max_eq_left (Nat.pos_of_ne_zero hN)]
  rw [hpart, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx _).le]
  exact hbd

/-- Remainder estimate at `atTop` of order `x ^ (-(α * N + 1))` (`theor:pdfExpansion`). -/
theorem isBigO_sub_stableSeriesPartial_atTop {α θ : ℝ} (h : IsAdmissible α θ) (hθ : |θ| < 1)
    (N : ℕ) :
    (fun x : ℝ ↦ stdStableDensity α θ x - stableSeriesPartial α θ x N) =O[atTop]
      fun x : ℝ ↦ x ^ (-(α * N + 1)) := by
  refine (isBigO_sub_stableSeriesPartial_max_atTop h hθ N).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (by linarith) _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (by linarith) _).le]
  exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [h.alpha_pos,
    show (N : ℝ) ≤ ((max N 1 : ℕ) : ℝ) from Nat.cast_le.mpr (le_max_left N 1)])

private lemma eventually_abs_ge_cobounded (r : ℝ) : ∀ᶠ x : ℝ in cobounded ℝ, r ≤ |x| := by
  refine (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ)).eventually_iff.mpr
    ⟨max r 0, trivial, fun x hx ↦ ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  exact (le_max_left r 0).trans hx.le

/-- Remainder estimate on `cobounded ℝ` of exact order `|x| ^ (-(α * max N 1 + 1))`. -/
theorem isBigO_sub_stableSeriesPartial_max_cobounded {α θ : ℝ} (h : IsAdmissible α θ)
    (hθ : |θ| < 1) (N : ℕ) :
    (fun x : ℝ ↦ stdStableDensity α θ x -
      stableSeriesPartial α (thetaStar θ x) |x| N) =O[cobounded ℝ]
      fun x : ℝ ↦ |x| ^ (-(α * ((max N 1 : ℕ) : ℝ) + 1)) := by
  obtain ⟨C₁, hC₁⟩ := (isBigO_sub_stableSeriesPartial_max_atTop h hθ N).bound
  obtain ⟨C₂, hC₂⟩ := (isBigO_sub_stableSeriesPartial_max_atTop h.neg_theta
    (by simpa [abs_neg] using hθ) N).bound
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.mp hC₁
  obtain ⟨y₂, hy₂⟩ := eventually_atTop.mp hC₂
  refine IsBigO.of_bound (max C₁ C₂) ?_
  filter_upwards [eventually_abs_ge_cobounded (max (max y₁ y₂) 1)] with x hx
  have hnz : x ≠ 0 := by intro hz; subst hz; norm_num at hx
  rcases lt_or_gt_of_ne hnz with hxneg | hxpos
  · have hbd := hy₂ |x| ((le_max_right y₁ y₂).trans (le_max_left _ 1) |>.trans hx)
    rw [abs_of_neg hxneg] at hbd ⊢
    rw [thetaStar_of_neg hxneg]
    rw [show stdStableDensity α (-θ) (-x) = stdStableDensity α θ x by
      simpa only [neg_neg] using (stdStableDensity_neg_arg h (-x)).symm] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (norm_nonneg _))
  · have hbd := hy₁ |x| ((le_max_left y₁ y₂).trans (le_max_left _ 1) |>.trans hx)
    rw [abs_of_pos hxpos] at hbd ⊢
    rw [thetaStar_of_pos hxpos]
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg _))

/-- Remainder estimate on `cobounded ℝ` of order `|x| ^ (-(α * N + 1))` (`theor:pdfExpansion`). -/
theorem isBigO_sub_stableSeriesPartial_cobounded {α θ : ℝ} (h : IsAdmissible α θ) (hθ : |θ| < 1)
    (N : ℕ) :
    (fun x : ℝ ↦ stdStableDensity α θ x -
      stableSeriesPartial α (thetaStar θ x) |x| N) =O[cobounded ℝ]
      fun x : ℝ ↦ |x| ^ (-(α * N + 1)) := by
  refine (isBigO_sub_stableSeriesPartial_max_cobounded h hθ N).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_abs_ge_cobounded 1] with x hx
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (by linarith) _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (by linarith) _).le]
  exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [h.alpha_pos,
    show (N : ℝ) ≤ ((max N 1 : ℕ) : ℝ) from Nat.cast_le.mpr (le_max_left N 1)])

private lemma eventually_abs_sub_le_paperRemainderBound_atTop {α θ : ℝ} (h : IsAdmissible α θ)
    (hθ : |θ| < 1) (N : ℕ) :
    ∀ᶠ x in atTop, |stdStableDensity α θ x - stableSeriesPartial α θ x N| ≤
      paperRemainderBound α x N := by
  have hα := h.alpha_pos
  rcases eq_or_ne N 0 with rfl | hN
  · obtain ⟨C, _, hev⟩ := eventually_abs_sub_le_const_rpow_atTop h hθ 1
    have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (-α)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul C
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev,
      hlim.eventually (ge_mem_nhds (inv_pos.mpr pi_pos))] with x hx hbd hCx
    rw [stableSeriesPartial_zero, ← stableSeriesPartial_one α θ x, paperRemainderBound_def]
    simp only [Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one,
      Real.Gamma_one, div_eq_mul_inv]
    have hΓ := Real.Gamma_pos_of_pos (show 0 < α + 1 by positivity)
    have h2 : x ^ (-1 : ℝ) * π⁻¹ ≤
        x ^ (-1 : ℝ) * π⁻¹ * (1 + x ^ (-α) * Real.Gamma (α + 1)) :=
      le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (mul_nonneg (Real.rpow_pos_of_pos hx _).le hΓ.le))
    calc |stdStableDensity α θ x - stableSeriesPartial α θ x 1|
        ≤ C * x ^ (-(α * 1 + 1)) := by simpa using hbd
      _ = (C * x ^ (-α)) * x ^ (-1 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx]; congr 2; ring
      _ ≤ π⁻¹ * x ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right hCx (Real.rpow_pos_of_pos hx _).le
      _ ≤ x ^ (-1 : ℝ) * π⁻¹ * (1 + x ^ (-α) * Real.Gamma (α + 1)) := by linarith
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    obtain ⟨C, _, hev⟩ := eventually_abs_sub_le_const_rpow_atTop h hθ (N + 2)
    have hΓpos : 0 < Real.Gamma (α * (N + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    set M := (2 * π * (N.factorial : ℝ))⁻¹ * Real.Gamma (α * (N + 1) + 1)
    have hM : 0 < M := by positivity
    have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (-α)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul C
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev, hlim.eventually (ge_mem_nhds hM)]
      with x hx hbd hCx
    have hterm_le : ∀ k : ℕ, |π⁻¹ * stableSeriesTerm α θ x k| ≤
        x ^ (-(α * k + 1)) / (π * (k.factorial : ℝ)) * Real.Gamma (α * k + 1) := fun k ↦ by
      rw [stableSeriesTerm_def, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr pi_pos.le), abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)),
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
        abs_of_pos (Real.rpow_pos_of_pos hx _)]
      calc π⁻¹ * (1 / (k.factorial : ℝ) * Real.Gamma (α * k + 1) *
            |Real.sin (π / 2 * α * k * (1 + θ))| * x ^ (-(α * k + 1)))
          ≤ π⁻¹ * (1 / (k.factorial : ℝ) * Real.Gamma (α * k + 1) * 1 * x ^ (-(α * k + 1))) := by
            gcongr; exact Real.abs_sin_le_one _
        _ = x ^ (-(α * k + 1)) / (π * (k.factorial : ℝ)) * Real.Gamma (α * k + 1) := by ring
    have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ N + 1)
    have hfac1 : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hxN1 : x ^ (-(α * ((N + 1 : ℕ) : ℝ) + 1)) = x ^ (-(α * N + 1)) * x ^ (-α) := by
      rw [← Real.rpow_add hx]; congr 1; push_cast; ring
    have hxN2 : x ^ (-(α * ((N + 2 : ℕ) : ℝ) + 1)) =
        x ^ (-α) * (x ^ (-(α * N + 1)) * x ^ (-α)) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; push_cast; ring
    have ht1 : |π⁻¹ * stableSeriesTerm α θ x (N + 1)| ≤
        M * (x ^ (-(α * N + 1)) * x ^ (-α)) := by
      refine (hterm_le (N + 1)).trans ?_; rw [hxN1, hfac1]
      have hhalf : (π * (((N : ℝ) + 1) * (N.factorial : ℝ)))⁻¹ ≤
          (2 * π * (N.factorial : ℝ))⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        calc 2 * π * (N.factorial : ℝ) = π * (2 * (N.factorial : ℝ)) := by ring
          _ ≤ π * (((N : ℝ) + 1) * (N.factorial : ℝ)) := by gcongr
      calc x ^ (-(α * N + 1)) * x ^ (-α) / (π * (((N : ℝ) + 1) * (N.factorial : ℝ))) *
            Real.Gamma (α * ((N + 1 : ℕ) : ℝ) + 1)
          = (π * (((N : ℝ) + 1) * (N.factorial : ℝ)))⁻¹ *
              Real.Gamma (α * (N + 1) + 1) * (x ^ (-(α * N + 1)) * x ^ (-α)) := by
              push_cast; ring
        _ ≤ M * (x ^ (-(α * N + 1)) * x ^ (-α)) := by dsimp [M]; gcongr
    have ht2 : |stdStableDensity α θ x - stableSeriesPartial α θ x (N + 2)| ≤
        M * (x ^ (-(α * N + 1)) * x ^ (-α)) := by
      refine hbd.trans ?_; rw [hxN2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCx (by positivity)
    have hdecomp : stdStableDensity α θ x - stableSeriesPartial α θ x N =
        (stdStableDensity α θ x - stableSeriesPartial α θ x (N + 2)) +
          π⁻¹ * stableSeriesTerm α θ x N + π⁻¹ * stableSeriesTerm α θ x (N + 1) := by
      rw [stableSeriesPartial_succ α θ x (N + 1), stableSeriesPartial_succ α θ x N]; ring
    have htri := (abs_add_le
      (stdStableDensity α θ x - stableSeriesPartial α θ x (N + 2) + π⁻¹ * stableSeriesTerm α θ x N)
      (π⁻¹ * stableSeriesTerm α θ x (N + 1))).trans (add_le_add
      ((abs_add_le (stdStableDensity α θ x - stableSeriesPartial α θ x (N + 2))
        (π⁻¹ * stableSeriesTerm α θ x N)).trans_eq (add_comm _ _)) le_rfl)
    rw [hdecomp]
    refine htri.trans ?_
    have ht0 := hterm_le N
    have h2M : 2 * M = (π * (N.factorial : ℝ))⁻¹ * Real.Gamma (α * (N + 1) + 1) := by
      dsimp [M]; ring
    calc |π⁻¹ * stableSeriesTerm α θ x N| +
          |stdStableDensity α θ x - stableSeriesPartial α θ x (N + 2)| +
          |π⁻¹ * stableSeriesTerm α θ x (N + 1)|
        ≤ x ^ (-(α * N + 1)) / (π * (N.factorial : ℝ)) * Real.Gamma (α * N + 1) +
            M * (x ^ (-(α * N + 1)) * x ^ (-α)) + M * (x ^ (-(α * N + 1)) * x ^ (-α)) := by
            gcongr
      _ = paperRemainderBound α x N := by
            rw [paperRemainderBound_def]; dsimp [M]; ring

/-- Eventual validity of the remainder inequality `eq:R_NInf` (`theor:pdfExpansion`) in
`cobounded ℝ` for every admissible `(α, θ)` with `|θ| < 1` and every `N : ℕ`. -/
theorem eventually_abs_sub_stableSeriesPartial_le_paperRemainderBound {α θ : ℝ}
    (h : IsAdmissible α θ) (hθ : |θ| < 1) (N : ℕ) :
    ∀ᶠ x in cobounded ℝ,
      |stdStableDensity α θ x - stableSeriesPartial α (thetaStar θ x) |x| N| ≤
        paperRemainderBound α |x| N := by
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.mp (eventually_abs_sub_le_paperRemainderBound_atTop h hθ N)
  obtain ⟨y₂, hy₂⟩ := eventually_atTop.mp
    (eventually_abs_sub_le_paperRemainderBound_atTop h.neg_theta (by simpa [abs_neg] using hθ) N)
  filter_upwards [eventually_abs_ge_cobounded (max (max y₁ y₂) 1)] with x hx
  have hnz : x ≠ 0 := by intro hz; subst hz; norm_num at hx
  rcases lt_or_gt_of_ne hnz with hxneg | hxpos
  · have hbd := hy₂ |x| ((le_max_right y₁ y₂).trans (le_max_left _ 1) |>.trans hx)
    rw [abs_of_neg hxneg] at hbd ⊢
    rw [thetaStar_of_neg hxneg]
    rwa [show stdStableDensity α (-θ) (-x) = stdStableDensity α θ x by
      simpa only [neg_neg] using (stdStableDensity_neg_arg h (-x)).symm] at hbd
  · have hbd := hy₁ |x| ((le_max_left y₁ y₂).trans (le_max_left _ 1) |>.trans hx)
    rw [abs_of_pos hxpos] at hbd ⊢
    rwa [thetaStar_of_pos hxpos]

/-! ### Counterexample refuting universal `x > 0` validity of `eq:R_NInf` -/

/-- Explicit witness refuting universal `x > 0` validity of `eq:R_NInf`: at `α = 1`,
`θ = 99 / 100`, `x = 101 / 100`, and `N = 1`, the density exceeds `paperRemainderBound`. -/
theorem paperRemainderBound_lt_abs_sub_at_one_witness :
    paperRemainderBound 1 (101 / 100) 1 <
      |stdStableDensity 1 (99 / 100) (101 / 100) -
        stableSeriesPartial 1 (99 / 100) (101 / 100) 1| := by
  have hbound : paperRemainderBound 1 (101 / 100) 1 < 1 := by
    rw [paperRemainderBound_def]
    have hx1 : (101 / 100 : ℝ) ^ (-((1 : ℝ) * 1 + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hx2 : (101 / 100 : ℝ) ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hΓ2 : Real.Gamma ((1 : ℝ) * (1 : ℕ) + 1) = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    have hΓ3 : Real.Gamma ((1 : ℝ) * ((1 : ℕ) + 1) + 1) = 2 := by
      rw [show (1 : ℝ) * ((1 : ℕ) + 1) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]; norm_num
    rw [hΓ2, hΓ3]
    have h1 : (101 / 100 : ℝ) ^ (-((1 : ℝ) * (1 : ℕ) + 1)) /
        (π * ((1 : ℕ).factorial : ℝ)) ≤ 1 / π := by
      simpa using div_le_div_of_nonneg_right hx1 pi_pos.le
    have h2 : 1 + (101 / 100 : ℝ) ^ (-1 : ℝ) * 2 ≤ 3 := by linarith
    calc (101 / 100 : ℝ) ^ (-((1 : ℝ) * (1 : ℕ) + 1)) / (π * ((1 : ℕ).factorial : ℝ)) *
          (1 + (101 / 100 : ℝ) ^ (-1 : ℝ) * 2)
        ≤ (1 / π) * 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 3 / π := by ring
      _ < 1 := (div_lt_one pi_pos).mpr Real.pi_gt_three
  have hdens_gt : 1 < stdStableDensity 1 (99 / 100) (101 / 100) := by
    rw [stdStableDensity_one_eq (by norm_num : |(99 / 100 : ℝ)| < 1) (101 / 100)]
    set δ : ℝ := π / 200
    have hδ0 : 0 < δ := by dsimp [δ]; positivity
    have harg : π * (99 / 100 : ℝ) / 2 = π / 2 - δ := by dsimp [δ]; ring
    rw [harg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have hsin_lb : (1 / 100 : ℝ) ≤ Real.sin δ := by
      have h := Real.mul_le_sin hδ0.le (by dsimp [δ]; linarith [pi_pos])
      have hmul : 2 / π * δ = 1 / 100 := by dsimp [δ]; field_simp [pi_ne_zero]; norm_num
      linarith
    have hcos_lb : 1 - δ ^ 2 / 2 ≤ Real.cos δ := by
      have h2 := Real.sin_le (by positivity : 0 ≤ δ / 2)
      have hsq : Real.cos δ = 1 - 2 * (Real.sin (δ / 2)) ^ 2 := by
        have := Real.cos_two_mul (δ / 2); have hsc := Real.sin_sq_add_cos_sq (δ / 2)
        rw [show 2 * (δ / 2) = δ by ring] at this; linarith
      have hsin_nn : 0 ≤ Real.sin (δ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by dsimp [δ]; linarith [pi_pos])
      have hsin2 : (Real.sin (δ / 2)) ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith
      nlinarith
    have hδ_ub : δ < 315 / 20000 := by dsimp [δ]; linarith [Real.pi_lt_d2]
    have hden_pos : 0 < π * ((101 / 100 : ℝ) ^ 2 - 2 * (101 / 100) * Real.cos δ + 1) := by
      have hsq : (101 / 100 : ℝ) ^ 2 - 2 * (101 / 100) * Real.cos δ + 1 =
          (101 / 100 - Real.cos δ) ^ 2 + (Real.sin δ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq δ]
      rw [hsq]; exact mul_pos pi_pos (by nlinarith [sq_nonneg (101 / 100 - Real.cos δ), hsin_lb])
    have hden_ub : π * ((101 / 100 : ℝ) ^ 2 - 2 * (101 / 100) * Real.cos δ + 1) < 1 / 100 := by
      have hδ2 : δ ^ 2 / 2 < (315 / 20000 : ℝ) ^ 2 / 2 := by nlinarith
      have hq : (101 / 100 : ℝ) ^ 2 - 2 * (101 / 100) * Real.cos δ + 1 < 1 / 1000 := by
        nlinarith [hcos_lb, hδ2]
      have hq_pos : 0 < (101 / 100 : ℝ) ^ 2 - 2 * (101 / 100) * Real.cos δ + 1 :=
        pos_of_mul_pos_right hden_pos pi_pos.le
      nlinarith [Real.pi_lt_d2]
    exact (lt_div_iff₀ hden_pos).mpr (by linarith)
  rw [stableSeriesPartial_one, sub_zero, abs_of_pos (zero_lt_one.trans hdens_gt)]
  exact hbound.trans hdens_gt

/-- Refutation of universal `x > 0` validity of `eq:R_NInf`. -/
theorem not_forall_pos_abs_sub_le_paperRemainderBound :
    ¬ (∀ α θ : ℝ, IsAdmissible α θ → |θ| < 1 → ∀ (N : ℕ) (x : ℝ), 0 < x →
      |stdStableDensity α θ x - stableSeriesPartial α θ x N| ≤ paperRemainderBound α x N) := by
  intro hall
  have hadm : IsAdmissible 1 (99 / 100) := by rw [isAdmissible_iff]; norm_num
  have hle := hall 1 (99 / 100) hadm (by norm_num) 1 (101 / 100) (by norm_num)
  linarith [paperRemainderBound_lt_abs_sub_at_one_witness]

end Papers.arxiv_2303_03016

end
