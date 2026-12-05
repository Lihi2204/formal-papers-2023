module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs

import Papers.arxiv_2301_07106.OscillatoryBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Riemann--Lebesgue Decay for Non-Oscillatory Functions of Very Moderate Decrease

This module formalizes improper Fourier convergence, uniform tail decay, `O(1 / |k|)` bounds,
improper integration by parts, and the `O(1 / |k|²)` decay estimate
for non-oscillatory functions of very moderate decrease.

## Main declarations

* `IsVeryModerateDecrease.hasImproperFourierAt_of_isEventuallyMonotone`,
  `IsVeryModerateDecrease.exists_tail_bound_symmTruncFourier`,
  `IsVeryModerateDecrease.hasImproperFourierAt_of_isNonOscillatory`,
  `IsVeryModerateDecrease.exists_bound_div_abs_of_isNonOscillatory`,
  `improperFourier_deriv_eq`: convergence, uniform tail decay, `O(1 / |k|)` bound, and
  integration by parts for improper Fourier integrals.
* `riemannlebesgue5`: boundedness on `{k | k₀ < |k|}` and `O(1 / |k|²)` decay of the improper
  Fourier transform when `f` and `deriv f` are non-oscillatory and of very moderate decrease.

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{riemannlebesgue5}`: `riemannlebesgue5`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2301_07106

/-! ### Convergence, tail bounds, and integration by parts for improper Fourier transforms -/

private lemma exists_tail_data_of_isVeryModerateDecrease_of_isEventuallyMonotone
    {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) (hf_ev : IsEventuallyMonotone f) :
    ∃ E : ℝ, 1 < E ∧ ∃ C > 0, (∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x|) ∧
      IsPiecewiseMonotoneOn f (Set.Ici E) ∧ IsPiecewiseMonotoneOn f (Set.Iic (-E)) := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  obtain ⟨y₀, _, hbot, htop⟩ := hf_ev
  refine ⟨max 2 (y₀ + 1), by linarith [le_max_left 2 (y₀ + 1)], C, hC, hbound, ?_, ?_⟩
  · refine htop.mono_subset fun x hx ↦ Set.mem_Ioi.mpr ?_
    have h1 : y₀ + 1 ≤ max 2 (y₀ + 1) := le_max_right _ _
    linarith [Set.mem_Ici.mp hx]
  · refine hbot.mono_subset fun x hx ↦ Set.mem_Iio.mpr ?_
    have h1 : y₀ + 1 ≤ max 2 (y₀ + 1) := le_max_right _ _
    linarith [Set.mem_Iic.mp hx]

private lemma symmTruncFourier_sub_norm_le_of_tail {f : ℝ → ℝ} {E C r₁ r₂ k : ℝ}
    (hE : 1 < E) (hEr₁ : E ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hk : k ≠ 0)
    (hbound : ∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x|)
    (hf_cont : Continuous f)
    (htop : IsPiecewiseMonotoneOn f (Set.Ici E))
    (hbot : IsPiecewiseMonotoneOn f (Set.Iic (-E)))
    (hlim_top : Tendsto f atTop (𝓝 0))
    (hlim_bot : Tendsto f atBot (𝓝 0)) :
    ‖symmTruncFourier (fun y ↦ (f y : ℂ)) r₂ k -
        symmTruncFourier (fun y ↦ (f y : ℂ)) r₁ k‖ ≤
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) * (4 * C / (|k| * r₁)) := by
  let φ : ℝ → ℂ := fun y ↦ (f y : ℂ) * Complex.exp (-(y * k : ℂ) * Complex.I)
  have hφ_cont : Continuous φ :=
    (Complex.continuous_ofReal.comp hf_cont).mul (by fun_prop)
  have hint : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b ↦ hφ_cont.intervalIntegrable a b
  have hdiff : symmTruncFourier (fun y ↦ (f y : ℂ)) r₂ k -
      symmTruncFourier (fun y ↦ (f y : ℂ)) r₁ k =
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
        ((∫ y in (-r₂)..(-r₁), φ y) + (∫ y in r₁..r₂, φ y)) := by
    simp only [symmTruncFourier_def, Complex.real_smul, ← mul_sub]
    congr 1
    have h1 : ∫ y in (-r₂)..r₂, Complex.exp (-(y * k : ℂ) * Complex.I) * (f y : ℂ) =
        ∫ y in (-r₂)..r₂, φ y := intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    have h2 : ∫ y in (-r₁)..r₁, Complex.exp (-(y * k : ℂ) * Complex.I) * (f y : ℂ) =
        ∫ y in (-r₁)..r₁, φ y := intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    rw [h1, h2]
    have hs1 := intervalIntegral.integral_add_adjacent_intervals (hint (-r₂) (-r₁)) (hint (-r₁) r₁)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals (hint (-r₂) r₁) (hint r₁ r₂)
    rw [← hs1] at hs2
    rw [← hs2]
    ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hr₁_pos : 0 < r₁ := by linarith
  have h1r₁ : 1 < |r₁| := by
    rw [abs_of_pos hr₁_pos]
    linarith
  have h1nr₁ : 1 < |-r₁| := by
    rw [abs_neg, abs_of_pos hr₁_pos]
    linarith
  have htop_bd := norm_integral_mul_exp_neg_mul_I_le_of_tendsto_atTop hEr₁ hr₁₂ hk htop hlim_top
  have hbot_bd := norm_integral_mul_exp_neg_mul_I_le_of_tendsto_atBot (neg_le_neg hr₁₂)
    (neg_le_neg hEr₁) hk hbot hlim_bot
  have hfr₁ : |f r₁| ≤ C / r₁ := by
    simpa [abs_of_pos hr₁_pos] using hbound r₁ h1r₁
  have hfnr₁ : |f (-r₁)| ≤ C / r₁ := by
    simpa [abs_neg, abs_of_pos hr₁_pos] using hbound (-r₁) h1nr₁
  have hcalc : (2 / |k|) * |f (-r₁)| + (2 / |k|) * |f r₁| ≤ 4 * C / (|k| * r₁) := by
    calc
      (2 / |k|) * |f (-r₁)| + (2 / |k|) * |f r₁|
          ≤ (2 / |k|) * (C / r₁) + (2 / |k|) * (C / r₁) := by
        gcongr
      _ = 4 * C / (|k| * r₁) := by ring
  exact (norm_add_le _ _).trans ((add_le_add hbot_bd htop_bd).trans hcalc)

/-- If `f` is eventually monotone and of very moderate decrease, its symmetric improper Fourier
integral converges at every nonzero frequency `k ≠ 0`. -/
theorem IsVeryModerateDecrease.hasImproperFourierAt_of_isEventuallyMonotone {f : ℝ → ℝ}
    (hf : IsVeryModerateDecrease f) (hf_ev : IsEventuallyMonotone f) {k : ℝ} (hk : k ≠ 0) :
    HasImproperFourierAt (fun y ↦ (f y : ℂ)) k (improperFourier (fun y ↦ (f y : ℂ)) k) := by
  obtain ⟨E, hE, C, _, hbound, htop, hbot⟩ :=
    exists_tail_data_of_isVeryModerateDecrease_of_isEventuallyMonotone hf hf_ev
  have hcauchy : CauchySeq (fun r : ℝ ↦ symmTruncFourier (fun y ↦ (f y : ℂ)) r k) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let B : ℝ := ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) * (4 * C / |k|)
    have hB_pos : 0 < B := by positivity
    let R : ℝ := max E (B / ε + 1)
    refine ⟨R, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
    have hstep : ∀ s₁ s₂ : ℝ, R ≤ s₁ → s₁ ≤ s₂ →
        ‖symmTruncFourier (fun y ↦ (f y : ℂ)) s₂ k -
            symmTruncFourier (fun y ↦ (f y : ℂ)) s₁ k‖ < ε := by
      intro s₁ s₂ hs₁ hs₁₂
      have hEs₁ : E ≤ s₁ := (le_max_left E (B / ε + 1)).trans hs₁
      have hs₁_gt : B / ε < s₁ := by
        have : B / ε + 1 ≤ s₁ := (le_max_right E (B / ε + 1)).trans hs₁
        linarith
      have hs₁_pos : 0 < s₁ := by linarith
      have hbd := symmTruncFourier_sub_norm_le_of_tail hE hEs₁ hs₁₂ hk hbound hf.continuous
        htop hbot hf.tendsto_zero_atTop hf.tendsto_zero_atBot
      have hlt : ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) * (4 * C / (|k| * s₁)) < ε := by
        rw [show ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) * (4 * C / (|k| * s₁)) = B / s₁ by
          dsimp [B]; ring]
        rw [div_lt_iff₀ hs₁_pos, mul_comm ε s₁]
        exact (div_lt_iff₀ hε).mp hs₁_gt
      exact hbd.trans_lt hlt
    rcases le_total r₁ r₂ with h₁₂ | h₂₁
    · rw [dist_eq_norm, norm_sub_rev]
      exact hstep r₁ r₂ hr₁ h₁₂
    · rw [dist_eq_norm]
      exact hstep r₂ r₁ hr₂ h₂₁
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL' : HasImproperFourierAt (fun y ↦ (f y : ℂ)) k L := hL
  simpa only [← hL'.eq_improperFourier] using hL'

/-- Uniform tail rate `O((|k| r)⁻¹)` for `symmTruncFourier` when `f` is eventually monotone and of
very moderate decrease. -/
theorem IsVeryModerateDecrease.exists_tail_bound_symmTruncFourier {f : ℝ → ℝ}
    (hf : IsVeryModerateDecrease f) (hf_ev : IsEventuallyMonotone f) :
    ∃ E : ℝ, 1 < E ∧ ∃ C > 0, ∀ r : ℝ, E ≤ r → ∀ k : ℝ, k ≠ 0 →
      ‖improperFourier (fun y ↦ (f y : ℂ)) k - symmTruncFourier (fun y ↦ (f y : ℂ)) r k‖ ≤
        C / (|k| * r) := by
  obtain ⟨E, hE, C₀, _, hbound, htop, hbot⟩ :=
    exists_tail_data_of_isVeryModerateDecrease_of_isEventuallyMonotone hf hf_ev
  let C : ℝ := ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) * (4 * C₀)
  refine ⟨E, hE, C, by positivity, fun r hr k hk ↦ ?_⟩
  have hlim : Tendsto (fun R : ℝ ↦
      ‖symmTruncFourier (fun y ↦ (f y : ℂ)) R k - symmTruncFourier (fun y ↦ (f y : ℂ)) r k‖)
      atTop (𝓝 ‖improperFourier (fun y ↦ (f y : ℂ)) k -
        symmTruncFourier (fun y ↦ (f y : ℂ)) r k‖) :=
    ((hf.hasImproperFourierAt_of_isEventuallyMonotone hf_ev hk).sub tendsto_const_nhds).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop r] with R hR
  have hbd := symmTruncFourier_sub_norm_le_of_tail hE hr hR hk hbound hf.continuous
    htop hbot hf.tendsto_zero_atTop hf.tendsto_zero_atBot
  simpa [C, mul_div_assoc'] using hbd

/-- A non-oscillatory function of very moderate decrease has a convergent improper Fourier transform
at every nonzero frequency `k ≠ 0`. -/
theorem IsVeryModerateDecrease.hasImproperFourierAt_of_isNonOscillatory {f : ℝ → ℝ}
    (hf : IsVeryModerateDecrease f) (hf_no : IsNonOscillatory f) {k : ℝ} (hk : k ≠ 0) :
    HasImproperFourierAt (fun y ↦ (f y : ℂ)) k (improperFourier (fun y ↦ (f y : ℂ)) k) :=
  hf.hasImproperFourierAt_of_isEventuallyMonotone hf_no.isEventuallyMonotone hk

private lemma monotoneOn_Icc_of_continuous_of_monotoneOn_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hg_cont : Continuous g) (hmono : MonotoneOn g (Set.Ioo a b)) :
    MonotoneOn g (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy_lt
  · rfl
  let u : ℕ → ℝ := fun n ↦ x + (y - x) / ((n + 3 : ℕ) : ℝ)
  let v : ℕ → ℝ := fun n ↦ y - (y - x) / ((n + 3 : ℕ) : ℝ)
  have hdiv_tend : Tendsto (fun n : ℕ ↦ (y - x) / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 3))
  have hu_lim : Tendsto u atTop (𝓝 x) := by
    simpa [u] using tendsto_const_nhds.add hdiv_tend
  have hv_lim : Tendsto v atTop (𝓝 y) := by
    simpa [v] using tendsto_const_nhds.sub hdiv_tend
  have hle : ∀ n : ℕ, g (u n) ≤ g (v n) := fun n ↦ by
    have hn3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
    have hpos : 0 < (y - x) / ((n + 3 : ℕ) : ℝ) := div_pos (sub_pos.mpr hxy_lt) (by linarith)
    have hsmall : (y - x) / ((n + 3 : ℕ) : ℝ) ≤ (y - x) / 3 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy_lt.le) (by norm_num) hn3
    have huv : u n ≤ v n := by dsimp [u, v]; linarith
    have hu_mem : u n ∈ Set.Ioo a b :=
      ⟨by dsimp [u]; linarith [hx.1], by dsimp [u]; linarith [hy.2]⟩
    have hv_mem : v n ∈ Set.Ioo a b :=
      ⟨by dsimp [v]; linarith [hx.1], by dsimp [v]; linarith [hy.2]⟩
    exact hmono hu_mem hv_mem huv
  exact le_of_tendsto_of_tendsto (hg_cont.continuousAt.tendsto.comp hu_lim)
    (hg_cont.continuousAt.tendsto.comp hv_lim) (Eventually.of_forall hle)

private lemma isPiecewiseMonotoneOn_Icc_of_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hg_cont : Continuous g) (hg_pm : IsPiecewiseMonotoneOn g (Set.Ioo a b)) :
    IsPiecewiseMonotoneOn g (Set.Icc a b) := by
  rcases hg_pm with hmono | hanti
  · exact Or.inl (monotoneOn_Icc_of_continuous_of_monotoneOn_Ioo hg_cont hmono)
  · have hmono_neg : MonotoneOn (-g) (Set.Icc a b) :=
      monotoneOn_Icc_of_continuous_of_monotoneOn_Ioo hg_cont.neg hanti.neg
    exact Or.inr fun x hx y hy hxy ↦ neg_le_neg_iff.mp (hmono_neg hx hy hxy)

/-- Global `O(1 / |k|)` bound for the improper Fourier transform of a non-oscillatory function of
very moderate decrease, valid for all `k ≠ 0`. -/
theorem IsVeryModerateDecrease.exists_bound_div_abs_of_isNonOscillatory {f : ℝ → ℝ}
    (hf : IsVeryModerateDecrease f) (hf_no : IsNonOscillatory f) :
    ∃ C > 0, ∀ k : ℝ, k ≠ 0 →
      ‖improperFourier (fun y ↦ (f y : ℂ)) k‖ ≤ C / |k| := by
  obtain ⟨E_tail, _, C_tail, _, htail⟩ :=
    hf.exists_tail_bound_symmTruncFourier hf_no.isEventuallyMonotone
  obtain ⟨M₀, hM₀⟩ := hf.bounded
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf_le_M : ∀ x : ℝ, |f x| ≤ M := fun x ↦ (hM₀ x).trans (le_max_right _ _)
  rcases hf_no with ⟨_, n, y, hy, h0, hi, hn⟩
  let E : ℝ := max E_tail (max (-(y 0) + 1) (y (Fin.last n) + 1))
  have hE_tail_le : E_tail ≤ E := le_max_left _ _
  have hE_pos : 0 < E := by linarith
  have hy0 : -E < y 0 := by
    have : -(y 0) + 1 ≤ E := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hyn : y (Fin.last n) < E := by
    have : y (Fin.last n) + 1 ≤ E := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  let z : ℕ → ℝ := fun j ↦
    if j = 0 then -E
    else if h : j - 1 ≤ n then y ⟨j - 1, Nat.lt_succ_of_le h⟩
    else E
  have hz0 : z 0 = -E := by simp [z]
  have hz_last : z (n + 2) = E := by
    simp [z]
  have hz_mono : ∀ j : ℕ, j < n + 2 → z j ≤ z (j + 1) := by
    intro j _
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [z, ↓reduceIte, Nat.add_sub_cancel, Nat.zero_le, ↓reduceDIte]
      exact hy0.le
    · by_cases hjn : j ≤ n
      · have h1 : ¬ (j = 0) := hj0
        have h2 : j - 1 ≤ n := by omega
        have h3 : ¬ (j + 1 = 0) := by omega
        have h4 : j + 1 - 1 ≤ n := by omega
        simp only [z, h1, ↓reduceIte, h2, ↓reduceDIte, h3, h4]
        exact (hy (show (⟨j - 1, _⟩ : Fin (n + 1)) < ⟨j, _⟩ by simp; omega)).le
      · have hjn_eq : j = n + 1 := by omega
        subst hjn_eq
        simp only [z, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          le_refl, ↓reduceDIte, show ¬ (n + 1 ≤ n) by omega]
        exact hyn.le
  have hz_pm : ∀ j : ℕ, j < n + 2 → IsPiecewiseMonotoneOn f (Set.Icc (z j) (z (j + 1))) := by
    intro j _
    refine isPiecewiseMonotoneOn_Icc_of_Ioo hf.continuous ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [z, ↓reduceIte, Nat.add_sub_cancel, Nat.zero_le, ↓reduceDIte]
      exact h0.mono_subset fun x hx ↦ hx.2
    · by_cases hjn : j ≤ n
      · have h1 : ¬ (j = 0) := hj0
        have h2 : j - 1 ≤ n := by omega
        have h3 : ¬ (j + 1 = 0) := by omega
        have h4 : j + 1 - 1 ≤ n := by omega
        simp only [z, h1, ↓reduceIte, h2, ↓reduceDIte, h3, h4]
        let i : Fin n := ⟨j - 1, by omega⟩
        have hcast : (⟨j - 1, Nat.lt_succ_of_le h2⟩ : Fin (n + 1)) = i.castSucc := by
          ext; simp [i]
        have hsucc : (⟨j + 1 - 1, Nat.lt_succ_of_le h4⟩ : Fin (n + 1)) = i.succ := by
          ext; simp [i]; omega
        rw [hcast, hsucc]
        exact hi i
      · have hjn_eq : j = n + 1 := by omega
        subst hjn_eq
        simp only [z, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          le_refl, ↓reduceDIte, show ¬ (n + 1 ≤ n) by omega]
        exact hn.mono_subset fun x hx ↦ hx.1
  let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let C : ℝ := c₀ * ((n + 2 : ℕ) : ℝ) * (6 * M) + C_tail / E
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  let φ : ℝ → ℂ := fun x ↦ (f x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)
  have hφ_cont : Continuous φ := (Complex.continuous_ofReal.comp hf.continuous).mul (by fun_prop)
  have hsum : symmTruncFourier (fun x ↦ (f x : ℂ)) E k =
      c₀ • ∑ j ∈ Finset.range (n + 2), ∫ x in z j..z (j + 1), φ x := by
    rw [symmTruncFourier_def]
    congr 1
    have hcomm : ∫ x in (-E)..E, Complex.exp (-(x * k : ℂ) * Complex.I) * (f x : ℂ) =
        ∫ x in z 0..z (n + 2), φ x := by
      rw [hz0, hz_last]
      exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hcomm, intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ ↦ hφ_cont.intervalIntegrable (z j) (z (j + 1)))]
  have hmid_bd : ‖symmTruncFourier (fun x ↦ (f x : ℂ)) E k‖ ≤
      c₀ * ((n + 2 : ℕ) : ℝ) * (6 * M) / |k| := by
    rw [hsum, norm_smul, Real.norm_of_nonneg hc₀_pos.le]
    have hsum_bd : ‖∑ j ∈ Finset.range (n + 2), ∫ x in z j..z (j + 1), φ x‖ ≤
        ((n + 2 : ℕ) : ℝ) * ((2 / |k|) * (3 * M)) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ j ∈ Finset.range (n + 2), ‖∫ x in z j..z (j + 1), φ x‖
            ≤ ∑ _j ∈ Finset.range (n + 2), (2 / |k|) * (3 * M) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < n + 2 := Finset.mem_range.mp hj
          have hpiece := norm_integral_mul_exp_neg_mul_I_le_of_isPiecewiseMonotoneOn
            (hz_mono j hj_lt) hk hf.continuous.continuousOn (hz_pm j hj_lt)
          have hmax_le : max |f (z j)| |f (z (j + 1))| + |f (z (j + 1)) - f (z j)| ≤ 3 * M := by
            have h1 : max |f (z j)| |f (z (j + 1))| ≤ M :=
              max_le (hf_le_M (z j)) (hf_le_M (z (j + 1)))
            have h2 : |f (z (j + 1)) - f (z j)| ≤ |f (z (j + 1))| + |f (z j)| :=
              abs_sub _ _
            linarith [hf_le_M (z (j + 1)), hf_le_M (z j)]
          exact hpiece.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
        _ = ((n + 2 : ℕ) : ℝ) * ((2 / |k|) * (3 * M)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      c₀ * ‖∑ j ∈ Finset.range (n + 2), ∫ x in z j..z (j + 1), φ x‖
          ≤ c₀ * (((n + 2 : ℕ) : ℝ) * ((2 / |k|) * (3 * M))) :=
        mul_le_mul_of_nonneg_left hsum_bd hc₀_pos.le
      _ = c₀ * ((n + 2 : ℕ) : ℝ) * (6 * M) / |k| := by ring
  have htail_bd := htail E hE_tail_le k hk
  calc
    ‖improperFourier (fun y ↦ (f y : ℂ)) k‖
        = ‖symmTruncFourier (fun y ↦ (f y : ℂ)) E k +
            (improperFourier (fun y ↦ (f y : ℂ)) k -
              symmTruncFourier (fun y ↦ (f y : ℂ)) E k)‖ := by
      ring_nf
    _ ≤ ‖symmTruncFourier (fun y ↦ (f y : ℂ)) E k‖ +
          ‖improperFourier (fun y ↦ (f y : ℂ)) k - symmTruncFourier (fun y ↦ (f y : ℂ)) E k‖ :=
      norm_add_le _ _
    _ ≤ c₀ * ((n + 2 : ℕ) : ℝ) * (6 * M) / |k| + C_tail / (|k| * E) :=
      add_le_add hmid_bd htail_bd
    _ = C / |k| := by dsimp [C]; ring

/-- Integration by parts for the improper Fourier transform:
`improperFourier (deriv f) k = i k * improperFourier f k` for `k ≠ 0`. -/
theorem improperFourier_deriv_eq {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf : IsVeryModerateDecrease f) (hf' : Continuous f')
    (hf_imp : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y ↦ (f y : ℂ)) k (improperFourier (fun y ↦ (f y : ℂ)) k))
    (hf'_imp : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y ↦ (f' y : ℂ)) k (improperFourier (fun y ↦ (f' y : ℂ)) k))
    {k : ℝ} (hk : k ≠ 0) :
    improperFourier (fun y ↦ (f' y : ℂ)) k =
      (k : ℂ) * Complex.I * improperFourier (fun y ↦ (f y : ℂ)) k := by
  let c₀ : ℂ := ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ)
  have hsymm_eq : ∀ r : ℝ,
      symmTruncFourier (fun y ↦ (f' y : ℂ)) r k =
        c₀ * ((f r : ℂ) * Complex.exp (-(r * k : ℂ) * Complex.I) -
          (f (-r) : ℂ) * Complex.exp (-((-r : ℝ) * k : ℂ) * Complex.I)) +
          (k : ℂ) * Complex.I * symmTruncFourier (fun y ↦ (f y : ℂ)) r k := by
    intro r
    let u : ℝ → ℂ := fun y ↦ (f y : ℂ)
    let u' : ℝ → ℂ := fun y ↦ (f' y : ℂ)
    let v : ℝ → ℂ := fun y ↦ Complex.exp (-(y * k : ℂ) * Complex.I)
    let v' : ℝ → ℂ := fun y ↦ (-(k : ℂ) * Complex.I) * Complex.exp (-(y * k : ℂ) * Complex.I)
    have hu : ∀ y ∈ Set.uIcc (-r) r, HasDerivAt u (u' y) y := fun y _ ↦
      (hf_deriv y).ofReal_comp
    have hv : ∀ y ∈ Set.uIcc (-r) r, HasDerivAt v (v' y) y := by
      intro y _
      have h1 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * (k : ℂ)) * Complex.I)
          (-(1 : ℂ) * (k : ℂ) * Complex.I) y := by
        have hid := Complex.ofRealCLM.hasDerivAt (x := y)
        simpa [Complex.ofRealCLM_apply] using ((hid.mul_const (k : ℂ)).neg).mul_const Complex.I
      convert h1.cexp using 1
      dsimp [v']
      ring
    have hu'_int : IntervalIntegrable u' volume (-r) r :=
      (Complex.continuous_ofReal.comp hf').intervalIntegrable (-r) r
    have hv'_int : IntervalIntegrable v' volume (-r) r :=
      (by fun_prop : Continuous v').intervalIntegrable (-r) r
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hcomm1 : ∫ y in (-r)..r, v y * u' y = ∫ y in (-r)..r, u' y * v y :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    have huv_eq : ∫ y in (-r)..r, u y * v' y =
        (-(k : ℂ) * Complex.I) * ∫ y in (-r)..r, v y * u y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp [u, v, v']
      ring
    have hmain : ∫ y in (-r)..r, v y * u' y =
        u r * v r - u (-r) * v (-r) + (k : ℂ) * Complex.I * ∫ y in (-r)..r, v y * u y := by
      rw [hcomm1]
      have h1 : ∫ y in (-r)..r, u y * v' y =
          u r * v r - u (-r) * v (-r) - ∫ y in (-r)..r, u' y * v y := hibp
      rw [huv_eq] at h1
      linear_combination h1
    rw [symmTruncFourier_def, symmTruncFourier_def]
    change c₀ * ∫ y in (-r)..r, v y * u' y =
      c₀ * (u r * v r - u (-r) * v (-r)) + (k : ℂ) * Complex.I * (c₀ * ∫ y in (-r)..r, v y * u y)
    rw [hmain]
    ring
  have hbd_zero : Tendsto (fun r : ℝ ↦
      c₀ * ((f r : ℂ) * Complex.exp (-(r * k : ℂ) * Complex.I) -
        (f (-r) : ℂ) * Complex.exp (-((-r : ℝ) * k : ℂ) * Complex.I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd_le : ∀ r : ℝ,
        ‖c₀ * ((f r : ℂ) * Complex.exp (-(r * k : ℂ) * Complex.I) -
            (f (-r) : ℂ) * Complex.exp (-((-r : ℝ) * k : ℂ) * Complex.I))‖ ≤
          ‖c₀‖ * (|f r| + |f (-r)|) := fun r ↦ by
      have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (-(x * k : ℂ) * Complex.I)‖ = 1 := fun x ↦ by
        rw [show -(x * k : ℂ) * Complex.I = (((-(x * k) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      calc
        ‖c₀ * ((f r : ℂ) * Complex.exp (-(r * k : ℂ) * Complex.I) -
            (f (-r) : ℂ) * Complex.exp (-((-r : ℝ) * k : ℂ) * Complex.I))‖
            ≤ ‖c₀‖ * (‖(f r : ℂ) * Complex.exp (-(r * k : ℂ) * Complex.I)‖ +
                ‖(f (-r) : ℂ) * Complex.exp (-((-r : ℝ) * k : ℂ) * Complex.I)‖) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ = ‖c₀‖ * (|f r| + |f (-r)|) := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp, mul_one]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd_le ?_
    have h1 : Tendsto (fun r : ℝ ↦ |f r|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using hf.tendsto_zero_atTop.abs
    have h2 : Tendsto (fun r : ℝ ↦ |f (-r)|) atTop (𝓝 0) := by
      have hbot : Tendsto (fun r : ℝ ↦ f (-r)) atTop (𝓝 0) :=
        hf.tendsto_zero_atBot.comp tendsto_neg_atTop_atBot
      simpa [Real.norm_eq_abs] using hbot.abs
    simpa using (tendsto_const_nhds (x := ‖c₀‖)).mul (h1.add h2)
  have hrhs : Tendsto (fun r : ℝ ↦ symmTruncFourier (fun y ↦ (f' y : ℂ)) r k) atTop
      (𝓝 (0 + (k : ℂ) * Complex.I * improperFourier (fun y ↦ (f y : ℂ)) k)) := by
    simp_rw [hsymm_eq]
    exact hbd_zero.add (tendsto_const_nhds.mul (hf_imp k hk))
  rw [zero_add] at hrhs
  exact tendsto_nhds_unique (hf'_imp k hk) hrhs

/-- **Lemma `riemannlebesgue5`**: if `f` is differentiable with `f` and `deriv f` both
non-oscillatory and of very moderate decrease, then `improperFourier f` and
`improperFourier (deriv f)` exist for all `k ≠ 0`, are bounded on `{k | k₀ < |k|}` for every
`k₀ > 0`, and satisfy `‖improperFourier f k‖ ≤ G / |k|²` for all `k ≠ 0` (and in particular for
sufficiently large `|k|`). -/
theorem riemannlebesgue5 {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf : IsVeryModerateDecrease f) (hf' : IsVeryModerateDecrease (deriv f))
    (hf_no : IsNonOscillatory f) (hf'_no : IsNonOscillatory (deriv f)) :
    (∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y ↦ (f y : ℂ)) k (improperFourier (fun y ↦ (f y : ℂ)) k) ∧
      HasImproperFourierAt (fun y ↦ ((deriv f y : ℝ) : ℂ)) k
        (improperFourier (fun y ↦ ((deriv f y : ℝ) : ℂ)) k)) ∧
    (∀ k₀ : ℝ, 0 < k₀ → ∃ M > 0, ∀ k : ℝ, k₀ < |k| →
      ‖improperFourier (fun y ↦ (f y : ℂ)) k‖ ≤ M ∧
      ‖improperFourier (fun y ↦ ((deriv f y : ℝ) : ℂ)) k‖ ≤ M) ∧
    (∃ G > 0, ∀ k : ℝ, k ≠ 0 →
      ‖improperFourier (fun y ↦ (f y : ℂ)) k‖ ≤ G / |k| ^ 2) := by
  have hf_imp : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y ↦ (f y : ℂ)) k (improperFourier (fun y ↦ (f y : ℂ)) k) :=
    fun k hk ↦ hf.hasImproperFourierAt_of_isNonOscillatory hf_no hk
  have hf'_imp : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y ↦ ((deriv f y : ℝ) : ℂ)) k
        (improperFourier (fun y ↦ ((deriv f y : ℝ) : ℂ)) k) :=
    fun k hk ↦ hf'.hasImproperFourierAt_of_isNonOscillatory hf'_no hk
  obtain ⟨C₁, _, hbd_f⟩ := hf.exists_bound_div_abs_of_isNonOscillatory hf_no
  obtain ⟨C₂, hC₂, hbd_f'⟩ := hf'.exists_bound_div_abs_of_isNonOscillatory hf'_no
  refine ⟨fun k hk ↦ ⟨hf_imp k hk, hf'_imp k hk⟩, ?_, ?_⟩
  · intro k₀ hk₀
    refine ⟨max C₁ C₂ / k₀, by positivity, fun k hk ↦ ?_⟩
    have hkne : k ≠ 0 := abs_pos.mp (hk₀.trans hk)
    constructor
    · exact (hbd_f k hkne).trans (div_le_div₀ (by positivity) (le_max_left _ _) hk₀ hk.le)
    · exact (hbd_f' k hkne).trans (div_le_div₀ (by positivity) (le_max_right _ _) hk₀ hk.le)
  · refine ⟨C₂, hC₂, fun k hk ↦ ?_⟩
    have hibp := improperFourier_deriv_eq (fun x ↦ (hf_diff x).hasDerivAt) hf hf'.continuous
      hf_imp hf'_imp hk
    have hnorm_eq : |k| * ‖improperFourier (fun y ↦ (f y : ℂ)) k‖ =
        ‖improperFourier (fun y ↦ ((deriv f y : ℝ) : ℂ)) k‖ := by
      rw [hibp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hle : |k| * ‖improperFourier (fun y ↦ (f y : ℂ)) k‖ ≤ C₂ / |k| := by
      rw [hnorm_eq]
      exact hbd_f' k hk
    have hk_pos : 0 < |k| := abs_pos.mpr hk
    rw [le_div_iff₀ (sq_pos_iff.mpr (abs_ne_zero.mpr hk))]
    calc
      ‖improperFourier (fun y ↦ (f y : ℂ)) k‖ * |k| ^ 2
          = (|k| * ‖improperFourier (fun y ↦ (f y : ℂ)) k‖) * |k| := by ring
      _ ≤ (C₂ / |k|) * |k| := mul_le_mul_of_nonneg_right hle hk_pos.le
      _ = C₂ := div_mul_cancel₀ C₂ hk_pos.ne'

end Papers.arxiv_2301_07106
