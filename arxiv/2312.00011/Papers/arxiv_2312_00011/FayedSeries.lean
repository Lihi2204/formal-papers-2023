module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Komelj, "The Bivariate Normal
   Integral via Owen's T Function as a Modified Euler's Arctangent Series", arXiv:2312.00011
   (v2), https://arxiv.org/abs/2312.00011, DOI: https://doi.org/10.4236/ajcm.2023.134026.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00011.GammaSeries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf

/-!
# Owen's Classical Series and Fayed–Atiya Incomplete Gamma Series

This module formalizes Owen's classical alternating series representation (`\eqref{Owen1}`,
Eq. `(7)`) and the Fayed–Atiya lower and upper regularized incomplete gamma series representations
(Section 7, line 913), including unconditional convergence on $|a| < 1$, conditional partial-sum
convergence on $|a| \le 1$, and divergence for $|a| > 1$, for Janez Komelj, "The Bivariate Normal
Integral via Owen's $T$ Function as a Modified Euler's Arctangent Series", arXiv:2312.00011v2,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.00011».summable_owensT_fayed_lower`,
  `Papers.«arxiv-2312.00011».hasSum_owensT_fayed_lower`:
  global summability and `HasSum` identity for the Fayed–Atiya lower regularized gamma series.
* `Papers.«arxiv-2312.00011».hasSum_owensT_classical`,
  `Papers.«arxiv-2312.00011».owensT_eq_arctan_sub_tsum`:
  Owen's classical alternating series (`\eqref{Owen1}`, Eq. `(7)`) for all $h, a \in \mathbb{R}$.
* `Papers.«arxiv-2312.00011».hasSum_owensT_fayed_upper`,
  `Papers.«arxiv-2312.00011».tendsto_owensT_fayed_upper`,
  `Papers.«arxiv-2312.00011».not_tendsto_owensT_fayed_upper_term_zero`,
  `Papers.«arxiv-2312.00011».not_exists_tendsto_owensT_fayed_upper_partialSum`,
  `Papers.«arxiv-2312.00011».not_tendsto_owensT_fayed_upper`,
  `Papers.«arxiv-2312.00011».not_summable_owensT_fayed_upper`:
  Fayed–Atiya upper regularized gamma series on $|a| < 1$, partial-sum convergence on $|a| \le 1$,
  and partial-sum / unconditional divergence on $|a| > 1$.

## Source correspondence

* `OwenTjk.tex` (`arXiv:2312.00011v2`):
  - Section 1, Eq. `(7)` (`\eqref{Owen1}`): `hasSum_owensT_classical`,
    `owensT_eq_arctan_sub_tsum`.
  - Section 7, lines 911–915: `summable_owensT_fayed_lower`, `hasSum_owensT_fayed_lower`,
    `hasSum_owensT_fayed_upper`, `tendsto_owensT_fayed_upper`,
    `not_tendsto_owensT_fayed_upper_term_zero`,
    `not_exists_tendsto_owensT_fayed_upper_partialSum`, `not_tendsto_owensT_fayed_upper`,
    `not_summable_owensT_fayed_upper`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Nat Topology Interval NNReal

namespace Papers.arxiv_2312_00011

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have hfn : gaussianPDFReal 0 1 = fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
    funext gaussianPDFReal_zero_one
  rw [hfn]; fun_prop

/-- Summability of the Fayed–Atiya lower regularized gamma series for all `h, a : ℝ`. -/
theorem summable_owensT_fayed_lower (h a : ℝ) :
    Summable (fun k : ℕ ↦
      (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        regularizedGamma ((k : ℝ) + 1) (h ^ 2 / 2))) := by
  set q : ℝ := h ^ 2 / 2; have hq0 : 0 ≤ q := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * q)
  have hexp : Summable (fun k : ℕ ↦
      (2 * Real.pi)⁻¹ * (2 * |a| * q * ((a ^ 2 * q) ^ k / ((k + 1)! : ℝ)))) :=
    ((Real.summable_pow_div_factorial (a ^ 2 * q)).of_nonneg_of_le (fun _ ↦ by positivity)
      fun k ↦ div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mod_cast Nat.factorial_le (Nat.le_succ k))).mul_left (2 * |a| * q) |>.mul_left
      (2 * Real.pi)⁻¹
  refine (summable_nat_add_iff N).mp
    ((hexp.comp_injective (add_left_injective N)).of_norm_bounded fun j ↦ ?_)
  set k : ℕ := j + N
  have hqk : q ≤ ((k : ℝ) + 2) / 2 := by
    have : (N : ℝ) ≤ (k : ℝ) := mod_cast Nat.le_add_left N j; linarith
  have hP := (regularizedGamma_mitrinovic_bounds k hq0 hqk).2
  have hP0 : 0 ≤ regularizedGamma ((k : ℝ) + 1) q := regularizedGamma_nonneg _ _
  have hden : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hexp1 : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
    abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1), abs_of_nonneg hP0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpow2 : (a ^ 2) ^ k = |a| ^ (2 * k) := by rw [← sq_abs a, ← pow_mul]
  calc |a| ^ (2 * k + 1) / (2 * (k : ℝ) + 1) * regularizedGamma ((k : ℝ) + 1) q
      ≤ |a| ^ (2 * k + 1) * (2 * q ^ (k + 1) * Real.exp (-q) / ((k + 1)! : ℝ)) :=
        mul_le_mul (div_le_self (by positivity) hden) hP hP0 (by positivity)
    _ ≤ |a| ^ (2 * k + 1) * (2 * q ^ (k + 1) * 1 / ((k + 1)! : ℝ)) := by gcongr
    _ = 2 * |a| * q * ((a ^ 2 * q) ^ k / ((k + 1)! : ℝ)) := by
        rw [mul_pow, hpow2, pow_succ' |a| (2 * k), pow_succ' q k]; ring

private lemma hasDerivAt_regularizedGamma_nat_succ_half_sq (k : ℕ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ regularizedGamma ((k : ℝ) + 1) (u ^ 2 / 2))
      (s * (s ^ 2 / 2) ^ k * Real.exp (-s ^ 2 / 2) / (k ! : ℝ)) s := by
  have heq : (fun u : ℝ ↦ regularizedGamma ((k : ℝ) + 1) (u ^ 2 / 2)) = fun u : ℝ ↦
      1 - Real.exp (-(u ^ 2 / 2)) * ∑ i ∈ range (k + 1), (u ^ 2 / 2) ^ i / (i ! : ℝ) := by
    ext u
    have h := regularizedGamma_natCast (n := k + 1) (Nat.succ_ne_zero k)
      (by positivity : 0 ≤ u ^ 2 / 2)
    simpa [Nat.cast_succ] using h
  rw [heq]
  have hinner : ∀ i : ℕ, HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2) ^ i / (i ! : ℝ))
      (if i = 0 then 0 else s * (s ^ 2 / 2) ^ (i - 1) / ((i - 1)! : ℝ)) s := by
    intro i; cases i with
    | zero => simp [hasDerivAt_const]
    | succ m =>
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
      have hpow := (hp.pow (m + 1)).div_const ((m + 1)! : ℝ)
      refine hpow.congr_deriv ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hm_fac]
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ i ∈ range (k + 1), (u ^ 2 / 2) ^ i / (i ! : ℝ))
      (∑ i ∈ range (k + 1),
        if i = 0 then 0 else s * (s ^ 2 / 2) ^ (i - 1) / ((i - 1)! : ℝ)) s :=
    HasDerivAt.fun_sum fun i _ ↦ hinner i
  have hsum_val : (∑ i ∈ range (k + 1),
      if i = 0 then 0 else s * (s ^ 2 / 2) ^ (i - 1) / ((i - 1)! : ℝ)) =
      s * ∑ i ∈ range k, (s ^ 2 / 2) ^ i / (i ! : ℝ) := by
    rw [sum_range_succ', mul_sum]; simp only [↓reduceIte, Nat.add_sub_cancel, add_zero]
    refine sum_congr rfl fun i _ ↦ ?_; simp [mul_div_assoc]
  rw [hsum_val] at hsum
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)))
      (-s * Real.exp (-(s ^ 2 / 2))) s := by
    have hp : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-s) s := by
      have hp0 := ((hasDerivAt_pow 2 s).div_const 2).neg
      exact (hp0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact hp.exp.congr_deriv (by ring)
  refine ((hexp.mul hsum).const_sub 1).congr_deriv ?_
  rw [show -s ^ 2 / 2 = -(s ^ 2 / 2) by ring,
    sum_range_succ (f := fun i ↦ (s ^ 2 / 2) ^ i / (i ! : ℝ)) k]; ring

/-- Fayed–Atiya / Owen lower regularized incomplete gamma series (valid for all `h, a : ℝ`):
`(2π)⁻¹ ∑' k, ((-1)^k a^(2k + 1) / (2k + 1)) P(k + 1, h^2 / 2) = arctan a / (2π) - T(h, a)`. -/
theorem hasSum_owensT_fayed_lower (h a : ℝ) :
    HasSum (fun k : ℕ ↦
      (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        regularizedGamma ((k : ℝ) + 1) (h ^ 2 / 2)))
      (Real.arctan a / (2 * Real.pi) - Real.owensT h a) := by
  let F : ℕ → ℝ → ℝ := fun k s ↦
    (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
      (s * (s ^ 2 / 2) ^ k * Real.exp (-s ^ 2 / 2) / (k ! : ℝ)))
  have hterm : ∀ k : ℕ,
      (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        regularizedGamma ((k : ℝ) + 1) (h ^ 2 / 2)) = ∫ s in (0 : ℝ)..h, F k s := fun k ↦ by
    have hcont : Continuous (fun s : ℝ ↦
        s * (s ^ 2 / 2) ^ k * Real.exp (-s ^ 2 / 2) / (k ! : ℝ)) := by fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_regularizedGamma_nat_succ_half_sq k s)
      (hcont.intervalIntegrable (μ := volume) 0 h)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, sub_zero] at hint
    rw [← hint, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hpt : ∀ s ∈ Ι (0 : ℝ) h,
      HasSum (fun k : ℕ ↦ F k s)
        (gaussianPDFReal 0 1 s * (cdf (gaussianReal 0 1) (a * s) - 1 / 2)) := by
    intro s _
    have hmass : s * ∫ t in (0 : ℝ)..a, gaussianPDFReal 0 1 (s * t) =
        cdf (gaussianReal 0 1) (a * s) - 1 / 2 := by
      rcases eq_or_ne s 0 with rfl | hs
      · simp
      · have hcomp := intervalIntegral.integral_comp_mul_left (gaussianPDFReal 0 1) hs
          (a := 0) (b := a)
        rw [mul_zero, smul_eq_mul, mul_comm s a] at hcomp
        have hderiv : ∀ t ∈ [[(0 : ℝ), a * s]],
            HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t := fun t _ ↦
          hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
        have hint : (∫ t in (0 : ℝ)..(a * s), gaussianPDFReal 0 1 t) =
            cdf (gaussianReal 0 1) (a * s) - 1 / 2 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((continuous_gaussianPDFReal_zero_one).intervalIntegrable (μ := volume) 0 (a * s)),
            cdf_gaussianReal_zero_one 0]; simp
        rw [hcomp, hint, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    have hinner : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1) *
        (s ^ 2 / 2) ^ k / (k ! : ℝ)) (∫ t in (0 : ℝ)..a, Real.exp (-(s ^ 2 / 2) * t ^ 2)) := by
      let G : ℕ → ℝ → ℝ := fun k t ↦ (-((s ^ 2 / 2) * t ^ 2)) ^ k / (k ! : ℝ)
      let bG : ℕ → ℝ → ℝ := fun k _ ↦ ((s ^ 2 / 2) * a ^ 2) ^ k / (k ! : ℝ)
      have hGpt : ∀ t ∈ Ι (0 : ℝ) a,
          HasSum (fun k : ℕ ↦ G k t) (Real.exp (-(s ^ 2 / 2) * t ^ 2)) := fun t _ ↦ by
        rw [Real.exp_eq_exp_ℝ, show -(s ^ 2 / 2) * t ^ 2 = -((s ^ 2 / 2) * t ^ 2) by ring]
        exact NormedSpace.expSeries_div_hasSum_exp _
      have hbG_int : IntervalIntegrable (fun t : ℝ ↦ ∑' k : ℕ, bG k t) volume 0 a := by
        simp only [bG]; exact intervalIntegrable_const
      have hGdom := intervalIntegral.hasSum_integral_of_dominated_convergence bG
        (fun k ↦ (by fun_prop : Continuous (G k)).aestronglyMeasurable)
        (fun k ↦ ae_of_all _ fun t ht ↦ ?_)
        (ae_of_all _ fun _ _ ↦ Real.summable_pow_div_factorial _) hbG_int (ae_of_all _ hGpt)
      · refine hGdom.congr_fun fun k ↦ ?_; dsimp [G]
        have hrew : (fun t : ℝ ↦ (-((s ^ 2 / 2) * t ^ 2)) ^ k / (k ! : ℝ)) =
            fun t : ℝ ↦ ((-1 : ℝ) ^ k * (s ^ 2 / 2) ^ k / (k ! : ℝ)) * t ^ (2 * k) := by
          ext t; rw [show -((s ^ 2 / 2) * t ^ 2) = (-1) * (s ^ 2 / 2) * t ^ 2 by ring,
            mul_pow, mul_pow, pow_mul]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity),
          sub_zero]; push_cast; ring
      · dsimp [G, bG]
        have htabs : t ^ 2 ≤ a ^ 2 := by
          rcases le_or_gt 0 a with ha0 | ha0
          · rw [uIoc_of_le ha0] at ht; nlinarith [ht.1, ht.2]
          · rw [uIoc_of_ge ha0.le] at ht; nlinarith [ht.1, ht.2]
        change |(-((s ^ 2 / 2) * t ^ 2)) ^ k / (k ! : ℝ)| ≤ ((s ^ 2 / 2) * a ^ 2) ^ k / (k ! : ℝ)
        rw [abs_div, abs_pow, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2 * t ^ 2),
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htabs (by positivity)) k)
          (Nat.cast_nonneg _)
    have hinner_scaled := hinner.mul_left ((2 * Real.pi)⁻¹ * (s * Real.exp (-s ^ 2 / 2)))
    have htarget : (2 * Real.pi)⁻¹ * (s * Real.exp (-s ^ 2 / 2)) *
        ∫ t in (0 : ℝ)..a, Real.exp (-(s ^ 2 / 2) * t ^ 2) =
        gaussianPDFReal 0 1 s * (cdf (gaussianReal 0 1) (a * s) - 1 / 2) := by
      rw [← hmass, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have h2pi : (2 * Real.pi)⁻¹ = (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      rw [h2pi, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
      have hexp1 : Real.exp (-s ^ 2 / 2) = Real.exp (-(s ^ 2 / 2)) := by congr 1; ring
      have hexp2 : Real.exp (-(s ^ 2 / 2) * t ^ 2) = Real.exp (-((s * t) ^ 2 / 2)) := by
        congr 1; ring
      rw [hexp1, hexp2]; ring
    rw [htarget] at hinner_scaled
    refine hinner_scaled.congr_fun fun k ↦ by dsimp [F]; ring
  let bF : ℕ → ℝ → ℝ := fun k _ ↦
    (2 * Real.pi)⁻¹ * (|a| ^ (2 * k + 1) / (2 * (k : ℝ) + 1) *
      (|h| * (h ^ 2 / 2) ^ k / (k ! : ℝ)))
  have hbF_sum : ∀ s : ℝ, Summable (fun k : ℕ ↦ bF k s) := fun _ ↦ by
    dsimp [bF]
    have h0 := (Real.summable_pow_div_factorial (a ^ 2 * (h ^ 2 / 2))).mul_left
      ((2 * Real.pi)⁻¹ * (|a| * |h|))
    refine h0.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hden : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [mul_pow]
    calc (2 * Real.pi)⁻¹ * (|a| ^ (2 * k + 1) / (2 * (k : ℝ) + 1) *
          (|h| * (h ^ 2 / 2) ^ k / (k ! : ℝ)))
        ≤ (2 * Real.pi)⁻¹ * (|a| ^ (2 * k + 1) * (|h| * (h ^ 2 / 2) ^ k / (k ! : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (div_le_self (by positivity) hden) (by positivity)) (by positivity)
      _ = (2 * Real.pi)⁻¹ * (|a| * |h|) *
          (|a| ^ (2 * k) * (h ^ 2 / 2) ^ k / (k ! : ℝ)) := by rw [pow_succ |a|]; ring
      _ = (2 * Real.pi)⁻¹ * (|a| * |h|) * ((a ^ 2) ^ k * (h ^ 2 / 2) ^ k / (k ! : ℝ)) := by
          rw [pow_mul, sq_abs]
  have hbF_int : IntervalIntegrable (fun s : ℝ ↦ ∑' k : ℕ, bF k s) volume 0 h := by
    simp only [bF]; exact intervalIntegrable_const
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bF
    (fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun s hs ↦ ?_) (ae_of_all _ fun s _ ↦ hbF_sum s)
    hbF_int (ae_of_all _ hpt)
  · have hLHS_int : (∫ s in (0 : ℝ)..h,
        gaussianPDFReal 0 1 s * (cdf (gaussianReal 0 1) (a * s) - 1 / 2)) =
        Real.arctan a / (2 * Real.pi) - Real.owensT h a := by
      have hderiv : ∀ s ∈ [[(0 : ℝ), h]],
          HasDerivAt (fun u : ℝ ↦ -Real.owensT u a)
            (gaussianPDFReal 0 1 s * (cdf (gaussianReal 0 1) (a * s) - 1 / 2)) s := fun s _ ↦
        (Real.hasDerivAt_owensT_left s a).neg.congr_deriv (by ring)
      have hcont : Continuous (fun s : ℝ ↦
          gaussianPDFReal 0 1 s * (cdf (gaussianReal 0 1) (a * s) - 1 / 2)) := by
        have hno : NullSingletonClass (gaussianReal 0 1) :=
          ProbabilityTheory.nullSingletonClass_gaussianReal (by positivity)
        exact continuous_gaussianPDFReal_zero_one.mul
          (((MeasureTheory.Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).comp
            (continuous_const.mul continuous_id)).sub continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable (μ := volume) 0 h), Real.owensT_zero_left]
      ring
    rw [hLHS_int] at hdom
    exact hdom.congr_fun hterm
  · dsimp [F, bF]
    have hsabs : |s| ≤ |h| := by
      rcases le_or_gt 0 h with hh | hh
      · rw [uIoc_of_le hh] at hs; rw [abs_of_nonneg hs.1.le, abs_of_nonneg hh]; exact hs.2
      · rw [uIoc_of_ge hh.le] at hs
        rw [abs_of_nonpos hh.le]; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hexp1 : Real.exp (-s ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    change |(2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        (s * (s ^ 2 / 2) ^ k * Real.exp (-s ^ 2 / 2) / (k ! : ℝ)))| ≤
      (2 * Real.pi)⁻¹ * (|a| ^ (2 * k + 1) / (2 * (k : ℝ) + 1) *
        (|h| * (h ^ 2 / 2) ^ k / (k ! : ℝ)))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1), abs_div, abs_mul, abs_mul,
      abs_pow, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2), abs_of_pos (Real.exp_pos _),
      abs_of_pos (by exact_mod_cast Nat.factorial_pos k : (0 : ℝ) < (k ! : ℝ))]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    have hsq : s ^ 2 / 2 ≤ h ^ 2 / 2 := by
      have hssq : s ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs s, ← sq_abs h]; exact sq_le_sq' (by linarith [abs_nonneg s]) hsabs
      linarith
    calc |s| * (s ^ 2 / 2) ^ k * Real.exp (-s ^ 2 / 2) / (k ! : ℝ)
        ≤ |s| * (s ^ 2 / 2) ^ k * 1 / (k ! : ℝ) := by gcongr
      _ = |s| * (s ^ 2 / 2) ^ k / (k ! : ℝ) := by rw [mul_one]
      _ ≤ |h| * (h ^ 2 / 2) ^ k / (k ! : ℝ) := by gcongr

/-- Owen's classical series for all `h, a : ℝ`:
`T(h, a) = arctan a / (2 * π) - (2 * π)⁻¹ * ∑' k, ((-1)^k * a^(2k + 1) / (2k + 1)) *`
`(1 - exp(-h^2/2) ∑_{i=0}^k h^(2i)/(2^i i!))`. -/
theorem hasSum_owensT_classical (h a : ℝ) :
    HasSum (fun k : ℕ ↦
      (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        (1 - Real.exp (-(1 / 2 * h ^ 2)) *
          ∑ i ∈ range (k + 1), h ^ (2 * i) / ((2 : ℝ) ^ i * (i ! : ℝ)))))
      (Real.arctan a / (2 * Real.pi) - Real.owensT h a) := by
  refine (hasSum_owensT_fayed_lower h a).congr_fun fun k ↦ ?_
  have hP := regularizedGamma_natCast (n := k + 1) (Nat.succ_ne_zero k)
    (by positivity : 0 ≤ h ^ 2 / 2)
  rw [Nat.cast_succ] at hP; congr 2; rw [hP]; congr 1
  rw [show -(1 / 2 * h ^ 2) = -(h ^ 2 / 2) by ring]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_; rw [div_pow, pow_mul, div_div, mul_comm ((2 : ℝ) ^ i)]

/-- `T(h, a)` equality form of Owen's classical series for all `h, a : ℝ`. -/
theorem owensT_eq_arctan_sub_tsum (h a : ℝ) :
    Real.owensT h a = Real.arctan a / (2 * Real.pi) -
      (2 * Real.pi)⁻¹ * ∑' k : ℕ, ((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        (1 - Real.exp (-(1 / 2 * h ^ 2)) *
          ∑ i ∈ range (k + 1), h ^ (2 * i) / ((2 : ℝ) ^ i * (i ! : ℝ))) := by
  have hs := (hasSum_owensT_classical h a).tsum_eq
  have hpull :
      (∑' k : ℕ, (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        (1 - Real.exp (-(1 / 2 * h ^ 2)) *
          ∑ i ∈ range (k + 1), h ^ (2 * i) / ((2 : ℝ) ^ i * (i ! : ℝ))))) =
      (2 * Real.pi)⁻¹ * ∑' k : ℕ, (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        (1 - Real.exp (-(1 / 2 * h ^ 2)) *
          ∑ i ∈ range (k + 1), h ^ (2 * i) / ((2 : ℝ) ^ i * (i ! : ℝ)))) := tsum_mul_left
  linarith

/-- Fayed–Atiya upper regularized incomplete gamma series on `|a| < 1`
(unconditionally `HasSum`, and conditionally convergent at `|a| = 1`):
`HasSum (fun k ↦ (2 * π)⁻¹ * (((-1)^k * a^(2k + 1) / (2k + 1)) * Q(k + 1, h^2 / 2))) (T(h, a))`.
-/
theorem hasSum_owensT_fayed_upper (h : ℝ) {a : ℝ} (ha : |a| < 1) :
    HasSum (fun k : ℕ ↦
      (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2)))
      (Real.owensT h a) := by
  have harctan : HasSum (fun k : ℕ ↦
      (2 * Real.pi)⁻¹ * ((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)))
      (Real.arctan a / (2 * Real.pi)) := by
    have h0 := (Real.hasSum_arctan (by simpa [Real.norm_eq_abs] using ha)).mul_left (2 * Real.pi)⁻¹
    rw [inv_mul_eq_div] at h0; refine h0.congr_fun fun k ↦ ?_; push_cast; ring
  have hsub := harctan.sub (hasSum_owensT_fayed_lower h a)
  rw [sub_sub_cancel] at hsub; refine hsub.congr_fun fun k ↦ ?_
  rw [Real.regularizedUpperGamma_eq_one_sub (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; ring

/-- Conditional (partial-sum) convergence of the Fayed–Atiya upper regularized gamma series for
all `|a| ≤ 1` (including `a = ±1`, where unconditional `HasSum` fails). -/
theorem tendsto_owensT_fayed_upper (h : ℝ) {a : ℝ} (ha : |a| ≤ 1) :
    Tendsto (fun n : ℕ ↦
      ∑ k ∈ range n, (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2)))
      atTop (𝓝 (Real.owensT h a)) := by
  have harctan : Tendsto (fun n : ℕ ↦
      ∑ k ∈ range n, (2 * Real.pi)⁻¹ * ((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)))
      atTop (𝓝 (Real.arctan a / (2 * Real.pi))) := by
    rcases ha.eq_or_lt with ha1 | ha1
    · rcases abs_eq zero_le_one |>.mp ha1 with rfl | rfl
      · have hpi := Real.tendsto_sum_pi_div_four.const_mul (2 * Real.pi)⁻¹
        have hpi' : Tendsto (fun n : ℕ ↦ ∑ k ∈ range n,
            (2 * Real.pi)⁻¹ * ((-1 : ℝ) ^ k * (1 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)))
            atTop (𝓝 ((2 * Real.pi)⁻¹ * (Real.pi / 4))) := hpi.congr fun n ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp
        simpa [Real.arctan_one, div_eq_inv_mul, mul_assoc, mul_comm, mul_left_comm] using hpi'
      · have hpi := Real.tendsto_sum_pi_div_four.const_mul (-(2 * Real.pi)⁻¹)
        have hpi' : Tendsto (fun n : ℕ ↦ ∑ k ∈ range n,
            (2 * Real.pi)⁻¹ * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)))
            atTop (𝓝 (-(2 * Real.pi)⁻¹ * (Real.pi / 4))) := by
          refine hpi.congr fun n ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Odd.neg_one_pow (⟨k, rfl⟩ : Odd (2 * k + 1))]; ring
        have heq : -(2 * Real.pi)⁻¹ * (Real.pi / 4) = Real.arctan (-1) / (2 * Real.pi) := by
          rw [Real.arctan_neg, Real.arctan_one]; ring
        rwa [heq] at hpi'
    · have h0 := ((Real.hasSum_arctan (by simpa [Real.norm_eq_abs] using ha1)).tendsto_sum_nat
        |>.const_mul (2 * Real.pi)⁻¹)
      have h0' : Tendsto (fun n : ℕ ↦ ∑ k ∈ range n,
          (2 * Real.pi)⁻¹ * ((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)))
          atTop (𝓝 ((2 * Real.pi)⁻¹ * Real.arctan a)) := by
        refine h0.congr fun n ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
      simpa [div_eq_inv_mul] using h0'
  have hsub := harctan.sub (hasSum_owensT_fayed_lower h a).tendsto_sum_nat
  rw [sub_sub_cancel] at hsub; refine hsub.congr fun n ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.regularizedUpperGamma_eq_one_sub (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; ring

/-- For `|a| > 1`, the general term of the Fayed–Atiya upper regularized gamma series does not tend
to zero as `k → ∞`. -/
theorem not_tendsto_owensT_fayed_upper_term_zero (h : ℝ) {a : ℝ} (ha : 1 < |a|) :
    ¬ Tendsto (fun k : ℕ ↦
      (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2))) atTop (𝓝 0) := by
  intro hzero
  have hQ : Tendsto (fun k : ℕ ↦ Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2))
      atTop (𝓝 1) := tendsto_regularizedUpperGamma_nat_add_one (h ^ 2 / 2)
  set δ : ℝ := |a| ^ 2 - 1; have hδ : 0 < δ := by nlinarith [ha]
  have hlow : ∀ k : ℕ, 2 ≤ k →
      |a| * ((k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) / (2 * (k : ℝ) + 1) ≤
        |a| ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := fun k hk ↦ by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpow_rhs : |a| ^ (2 * k + 1) = |a| * (|a| ^ 2) ^ k := by
      rw [pow_succ', ← pow_mul, mul_comm 2 k]
    rw [hpow_rhs]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbin : (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := by
      have hmem : 2 ∈ range (k + 1) := mem_range.mpr (by omega)
      have hsum2 : (1 + δ) ^ k = ∑ i ∈ range (k + 1), δ ^ i * 1 ^ (k - i) * (k.choose i : ℝ) := by
        rw [add_comm 1 δ, add_pow δ 1 k]
      have hle2 := Finset.single_le_sum (f := fun i : ℕ ↦
        δ ^ i * 1 ^ (k - i) * (k.choose i : ℝ)) (fun i _ ↦ by positivity) hmem
      rw [← hsum2] at hle2
      have h1 : (Nat.choose k 2 : ℝ) * δ ^ 2 ≤ (1 + δ) ^ k := by
        simpa [one_pow, mul_one, mul_comm] using hle2
      rwa [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self k).two_dvd
        (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
        Nat.cast_ofNat] at h1
    have hbase : 1 + δ = |a| ^ 2 := by dsimp [δ]; ring
    rwa [hbase] at hbin
  have hlim_ratio : Tendsto (fun k : ℕ ↦ |a| ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) atTop atTop := by
    have hlow_ev : ∀ᶠ k : ℕ in atTop,
        |a| * (((k : ℝ) - 1) / 5 * δ ^ 2) ≤ |a| ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop 2] with k hk
      refine le_trans ?_ (hlow k hk)
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := mod_cast hk
      have hk_sub : 0 ≤ (k : ℝ) - 1 := by linarith
      have hineq : ((k : ℝ) - 1) / 5 * δ ^ 2 ≤
          ((k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) / (2 * (k : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hk21 : ((k : ℝ) - 1) / 5 * (2 * (k : ℝ) + 1) ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
          have h12 : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := mul_nonneg hk_sub (sub_nonneg.mpr hk2)
          linarith
        linarith [mul_le_mul_of_nonneg_right hk21 (sq_nonneg δ)]
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hineq (by positivity)
    have htend : Tendsto (fun k : ℕ ↦ |a| * (((k : ℝ) - 1) / 5 * δ ^ 2)) atTop atTop := by
      rw [tendsto_atTop]; intro B; have hc_pos : 0 < |a| * (δ ^ 2 / 5) := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (B / (|a| * (δ ^ 2 / 5)) + 1)
      filter_upwards [eventually_ge_atTop N] with k hk
      have hkN : (N : ℝ) ≤ (k : ℝ) := mod_cast hk
      have h1 : B / (|a| * (δ ^ 2 / 5)) ≤ (k : ℝ) - 1 := by linarith
      calc B = |a| * (δ ^ 2 / 5) * (B / (|a| * (δ ^ 2 / 5))) := by field_simp [hc_pos.ne']
        _ ≤ |a| * (δ ^ 2 / 5) * ((k : ℝ) - 1) := mul_le_mul_of_nonneg_left h1 hc_pos.le
        _ = |a| * (((k : ℝ) - 1) / 5 * δ ^ 2) := by ring
    exact tendsto_atTop_mono' atTop hlow_ev htend
  have habs_zero : Tendsto (fun k : ℕ ↦
      |(2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2))|) atTop (𝓝 0) := by
    have hcomp := (continuous_abs.tendsto 0).comp hzero; rwa [abs_zero] at hcomp
  have hQ_pos : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ≤
      |Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2)| := by
    filter_upwards [hQ.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
    exact (le_abs_self _).trans' hk.le
  have hbig : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤
      |(2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2))| := by
    have hev_rat : ∀ᶠ k : ℕ in atTop, 4 * Real.pi ≤ |a| ^ (2 * k + 1) / (2 * (k : ℝ) + 1) :=
      tendsto_atTop.mp hlim_ratio (4 * Real.pi)
    filter_upwards [hev_rat, hQ_pos] with k hk1 hk2
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)]
    have hmul : (4 * Real.pi) * (1 / 2 : ℝ) ≤
        |a| ^ (2 * k + 1) / (2 * (k : ℝ) + 1) *
          |Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2)| :=
      mul_le_mul hk1 hk2 (by norm_num) (by positivity)
    have h2pi_pos : 0 < (2 * Real.pi)⁻¹ := by positivity
    calc (1 : ℝ) = (2 * Real.pi)⁻¹ * (4 * Real.pi * (1 / 2 : ℝ)) := by
          field_simp [Real.pi_ne_zero]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul h2pi_pos.le
  obtain ⟨k, hlt1, hge1⟩ := ((habs_zero.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).and
    hbig).exists
  linarith

/-- Ordered partial-sum divergence of the Fayed–Atiya upper regularized gamma series outside
`[-1, 1]`: for `|a| > 1`, the partial sums fail to converge to any finite real limit `L`. -/
theorem not_exists_tendsto_owensT_fayed_upper_partialSum (h : ℝ) {a : ℝ} (ha : 1 < |a|) :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦
      ∑ k ∈ range n, (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2))) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hdiff := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  rw [sub_self] at hdiff
  refine not_tendsto_owensT_fayed_upper_term_zero h ha (hdiff.congr fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- Classical partial-sum counterexample for `|a| > 1`: the ordered partial sums of the
Fayed–Atiya upper regularized gamma series do not converge to `Real.owensT h a`. -/
theorem not_tendsto_owensT_fayed_upper (h : ℝ) {a : ℝ} (ha : 1 < |a|) :
    ¬ Tendsto (fun n : ℕ ↦
      ∑ k ∈ range n, (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2)))
      atTop (𝓝 (Real.owensT h a)) :=
  fun ht ↦ not_exists_tendsto_owensT_fayed_upper_partialSum h ha ⟨Real.owensT h a, ht⟩

/-- Unconditional (`Summable`) divergence of the Fayed–Atiya upper regularized gamma series for
`|a| > 1`. -/
theorem not_summable_owensT_fayed_upper (h : ℝ) {a : ℝ} (ha : 1 < |a|) :
    ¬ Summable (fun k : ℕ ↦
      (2 * Real.pi)⁻¹ * (((-1 : ℝ) ^ k * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        Real.regularizedUpperGamma ((k : ℝ) + 1) (h ^ 2 / 2))) :=
  fun hsum ↦ not_tendsto_owensT_fayed_upper_term_zero h ha hsum.tendsto_atTop_zero

end Papers.arxiv_2312_00011

end
