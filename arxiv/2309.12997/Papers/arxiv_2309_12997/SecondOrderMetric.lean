module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.BalancePerturbation
public import Papers.arxiv_2309_12997.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Matching Points, Two-Component Balancing Limits, and Second-Order Asymptotics

Density-matching points, Proposition 2, translated two-component scaling
limits, all-order Laplace exactness (`L-limit`, L711), repaired Lemma 1,
and the sharp `O(σ⁴)` second-order GMM Wasserstein expansion for `arXiv:2309.12997v1`
(`Scaling.tex`, L323–376, L469–554, L612–711).

## Formalization notes
- Lemma 1 (`\label{lem:approx}`, L636–645): full-line integral diverges
  (`Asymptotics.not_integrable_balancePerturb_integrand`); on `[-t, (k₂² / k₁) t]` the cubic
  coefficient is `Asymptotics.balancePerturbCoeff k₁ k₂` (agreeing with L641 at `k₁ = 1`).
- Theorem 4 (`\label{equ:2-metric}`, L616–629, L696–709): factoring `π / 2` cancels the linear
  `log(p_i / p_{i+1})` terms between `g'(1) = π / 4` and `σ / l`, leaving `secondOrderCoeff`.
-/

public section
noncomputable section

namespace Papers.arxiv_2309_12997

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

private lemma isBigO_of_tendsto_mul {F : Filter ℝ} {f g q : ℝ → ℝ} {L : ℝ}
    (hq : Tendsto q F (𝓝 L)) (hfg : f =ᶠ[F] fun x ↦ q x * g x) : f =O[F] g :=
  ((hq.isBigO_one ℝ).mul (Asymptotics.isBigO_refl g F)).congr'
    (hfg.mono fun _ hx ↦ hx.symm) (Eventually.of_forall fun x ↦ one_mul (g x))

private lemma isBigO_div_pow_four (num den : ℝ → ℝ) {f : ℝ → ℝ} (hn : Continuous num)
    (hd₀ : Continuous den) (h0 : den 0 ≠ 0)
    (hf : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), f σ = (num σ / den σ) * σ ^ 4) :
    f =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4) :=
  isBigO_of_tendsto_mul (q := fun σ ↦ num σ / den σ)
    ((hn.continuousAt.div hd₀.continuousAt h0).tendsto.mono_left nhdsWithin_le_nhds) hf

private lemma gaussianCompPDF_eq (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 ≤ σ₀) (x : ℝ) :
    gaussianCompPDF μ₀ σ₀ x =
      (Real.sqrt (2 * Real.pi) * σ₀)⁻¹ * Real.exp (-(x - μ₀) ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [gaussianCompPDF_apply]
  change (Real.sqrt (2 * Real.pi * σ₀ ^ 2))⁻¹ * Real.exp (-(x - μ₀) ^ 2 / (2 * σ₀ ^ 2)) = _
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ]

private lemma exp_half_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (Real.log (a / b) / 2) = Real.sqrt a / Real.sqrt b := by
  rw [← Real.sqrt_div ha.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos ha hb)]; ring_nf

private lemma integral_interval_comp {g : ℝ → ℝ} {a b m σ : ℝ} (hσ : σ ≠ 0) :
    (∫ x in a..b, g x) = σ * ∫ u in ((a - m) / σ)..((b - m) / σ), g (m + σ * u) := by
  have h := intervalIntegral.integral_comp_mul_add g hσ m (a := (a - m) / σ) (b := (b - m) / σ)
  rw [show σ * ((a - m) / σ) + m = a by field_simp; ring,
    show σ * ((b - m) / σ) + m = b by field_simp; ring, smul_eq_mul] at h
  have h1 := congrArg (σ * ·) h.symm; rw [mul_inv_cancel_left₀ hσ] at h1
  exact h1.trans (congrArg (σ * ·)
    (intervalIntegral.integral_congr_ae (ae_of_all _ fun u _ ↦ by ring_nf)))

/-! ### 1. Matching Points and Proposition 2 -/

/-- Exact Laplace density-matching point `d / (k + 1) + (k σ / (k + 1)) log(k p₁ / p₂)`. -/
def laplaceMatchPoint (d k p₁ p₂ σ : ℝ) : ℝ :=
  d / (k + 1) + k * σ / (k + 1) * Real.log (k * p₁ / p₂)
lemma laplaceMatchPoint_def (d k p₁ p₂ σ : ℝ) :
    laplaceMatchPoint d k p₁ p₂ σ =
      d / (k + 1) + k * σ / (k + 1) * Real.log (k * p₁ / p₂) := by rfl
@[simp, grind =] theorem laplaceMatchPoint_apply (d k p₁ p₂ σ : ℝ) :
    laplaceMatchPoint d k p₁ p₂ σ =
      d / (k + 1) + k * σ / (k + 1) * Real.log (k * p₁ / p₂) := by rfl

/-- Small-scale interior membership and exact Laplace density balance (`equ:match-cond-prop`). -/
theorem eventually_laplaceMatchPoint {d k p₁ p₂ : ℝ}
    (hd : 0 < d) (hk : 0 < k) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), laplaceMatchPoint d k p₁ p₂ σ ∈ Set.Ioo 0 d ∧
      p₁ * laplaceCompPDF 0 σ (laplaceMatchPoint d k p₁ p₂ σ) =
        p₂ * laplaceCompPDF 0 (k * σ) (d - laplaceMatchPoint d k p₁ p₂ σ) := by
  have hk1 : 0 < k + 1 := by linarith
  have hlt : d / (k + 1) < d := (div_lt_iff₀ hk1).mpr (by nlinarith)
  have hlim : Tendsto (laplaceMatchPoint d k p₁ p₂) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (d / (k + 1))) := by
    simpa [laplaceMatchPoint] using ((by unfold laplaceMatchPoint; fun_prop :
      Continuous (laplaceMatchPoint d k p₁ p₂)).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Ioo_mem_nhds (div_pos hd hk1) hlt)] with
    σ (hσ : 0 < σ) hl
  refine ⟨hl, ?_⟩
  rw [laplaceCompPDF_apply, laplaceCompPDF_apply, TauCeti.Probability.laplacePDFReal_of_pos hσ,
    TauCeti.Probability.laplacePDFReal_of_pos (mul_pos hk hσ), sub_zero, sub_zero,
    abs_of_pos hl.1, abs_of_pos (sub_pos.mpr hl.2), show -(d - laplaceMatchPoint d k p₁ p₂ σ) /
      (k * σ) = -laplaceMatchPoint d k p₁ p₂ σ / σ + Real.log (k * p₁ / p₂) by
      rw [laplaceMatchPoint_apply]; field_simp; ring,
    Real.exp_add, Real.exp_log (div_pos (mul_pos hk hp₁) hp₂)]
  field_simp

/-- Exact positive-branch Gaussian density-matching point (`equ:match-cond-prop`). -/
def gaussianMatchPoint (d k p₁ p₂ σ : ℝ) : ℝ :=
  (d ^ 2 + 2 * k ^ 2 * σ ^ 2 * Real.log (k * p₁ / p₂)) /
    (d + k * Real.sqrt (d ^ 2 + 2 * (k ^ 2 - 1) * σ ^ 2 * Real.log (k * p₁ / p₂)))
lemma gaussianMatchPoint_def (d k p₁ p₂ σ : ℝ) :
    gaussianMatchPoint d k p₁ p₂ σ = (d ^ 2 + 2 * k ^ 2 * σ ^ 2 * Real.log (k * p₁ / p₂)) /
      (d + k * Real.sqrt (d ^ 2 + 2 * (k ^ 2 - 1) * σ ^ 2 * Real.log (k * p₁ / p₂))) := by rfl
@[simp, grind =] theorem gaussianMatchPoint_apply (d k p₁ p₂ σ : ℝ) :
    gaussianMatchPoint d k p₁ p₂ σ = (d ^ 2 + 2 * k ^ 2 * σ ^ 2 * Real.log (k * p₁ / p₂)) /
      (d + k * Real.sqrt (d ^ 2 + 2 * (k ^ 2 - 1) * σ ^ 2 * Real.log (k * p₁ / p₂))) := by rfl

/-- Homogeneous specialization `gaussianMatchPoint d 1 p₁ p₂ σ = d / 2 + (σ² / d) log(p₁ / p₂)`.
-/
theorem gaussianMatchPoint_one {d : ℝ} (hd : 0 < d) (p₁ p₂ σ : ℝ) :
    gaussianMatchPoint d 1 p₁ p₂ σ = d / 2 + σ ^ 2 / d * Real.log (p₁ / p₂) := by
  rw [gaussianMatchPoint_apply, show d ^ 2 + 2 * ((1 : ℝ) ^ 2 - 1) * σ ^ 2 *
    Real.log (1 * p₁ / p₂) = d ^ 2 by ring, Real.sqrt_sq hd.le, one_mul, one_pow, one_mul]
  field_simp; ring

private lemma tendsto_gaussianMatchPoint {d k : ℝ} (hd : 0 < d) (hk : 0 < k) (p₁ p₂ : ℝ) :
    Tendsto (gaussianMatchPoint d k p₁ p₂) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (d / (k + 1))) := by
  let disc : ℝ → ℝ := fun σ ↦ d ^ 2 + 2 * (k ^ 2 - 1) * σ ^ 2 * Real.log (k * p₁ / p₂)
  have hR0 : Real.sqrt (disc 0) = d := by
    rw [show disc 0 = d ^ 2 by dsimp [disc]; ring, Real.sqrt_sq hd.le]
  have hcont : ContinuousAt (gaussianMatchPoint d k p₁ p₂) 0 := by
    unfold gaussianMatchPoint
    refine ContinuousAt.div (by fun_prop) (continuousAt_const.add (continuousAt_const.mul
      ((by dsimp [disc]; fun_prop : Continuous disc).continuousAt.sqrt))) ?_
    change d + k * Real.sqrt (disc 0) ≠ 0; rw [hR0]; positivity
  have hval : gaussianMatchPoint d k p₁ p₂ 0 = d / (k + 1) := by
    rw [gaussianMatchPoint_apply]; change (d ^ 2 + 2 * k ^ 2 * 0 ^ 2 * _) /
      (d + k * Real.sqrt (disc 0)) = _; rw [hR0]; field_simp; ring
  exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma gaussianCompPDF_balance_iff {d k p₁ p₂ σ l : ℝ}
    (hσ : 0 < σ) (hk : 0 < k) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    p₁ * gaussianCompPDF 0 σ l = p₂ * gaussianCompPDF 0 (k * σ) (d - l) ↔
      (d - l) ^ 2 - k ^ 2 * l ^ 2 = -2 * k ^ 2 * σ ^ 2 * Real.log (k * p₁ / p₂) := by
  rw [gaussianCompPDF_eq 0 hσ.le, gaussianCompPDF_eq 0 (mul_pos hk hσ).le, sub_zero, sub_zero]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have heq : p₁ * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-l ^ 2 / (2 * σ ^ 2))) =
      p₂ * ((Real.sqrt (2 * Real.pi) * (k * σ))⁻¹ *
        Real.exp (-(d - l) ^ 2 / (2 * (k * σ) ^ 2))) ↔
      Real.exp (-(d - l) ^ 2 / (2 * (k * σ) ^ 2)) =
        Real.exp (-l ^ 2 / (2 * σ ^ 2) + Real.log (k * p₁ / p₂)) := by
    rw [Real.exp_add, Real.exp_log (div_pos (mul_pos hk hp₁) hp₂)]
    exact ⟨fun h ↦ by field_simp at h ⊢; linarith, fun h ↦ by field_simp at h ⊢; linarith⟩
  rw [heq, Real.exp_injective.eq_iff]
  exact ⟨fun h ↦ by field_simp at h; linarith, fun h ↦ by field_simp; linarith⟩

/-- Small-scale interior membership and exact Gaussian density balance (`equ:match-cond-prop`). -/
theorem eventually_gaussianMatchPoint {d k p₁ p₂ : ℝ}
    (hd : 0 < d) (hk : 0 < k) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), gaussianMatchPoint d k p₁ p₂ σ ∈ Set.Ioo 0 d ∧
      p₁ * gaussianCompPDF 0 σ (gaussianMatchPoint d k p₁ p₂ σ) =
        p₂ * gaussianCompPDF 0 (k * σ) (d - gaussianMatchPoint d k p₁ p₂ σ) := by
  have hk1 : 0 < k + 1 := by linarith
  have hlt : d / (k + 1) < d := (div_lt_iff₀ hk1).mpr (by nlinarith)
  let disc : ℝ → ℝ := fun σ ↦ d ^ 2 + 2 * (k ^ 2 - 1) * σ ^ 2 * Real.log (k * p₁ / p₂)
  have hdisc_pos : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), 0 < disc σ :=
    (((by dsimp [disc]; fun_prop : Continuous disc).tendsto 0).mono_left
      nhdsWithin_le_nhds).eventually (by simpa [disc] using lt_mem_nhds (sq_pos_of_pos hd))
  filter_upwards [self_mem_nhdsWithin, hdisc_pos,
    (tendsto_gaussianMatchPoint hd hk p₁ p₂).eventually (Ioo_mem_nhds (div_pos hd hk1) hlt)] with
    σ (hσ : 0 < σ) hΔ hl
  refine ⟨hl, (gaussianCompPDF_balance_iff hσ hk hp₁ hp₂).mpr ?_⟩
  set Λ := Real.log (k * p₁ / p₂); set R := Real.sqrt (disc σ)
  have hR_sq : R ^ 2 = d ^ 2 + 2 * (k ^ 2 - 1) * σ ^ 2 * Λ := Real.sq_sqrt hΔ.le
  have hden : 0 < d + k * R := add_pos_of_pos_of_nonneg hd (mul_nonneg hk.le (Real.sqrt_nonneg _))
  rw [gaussianMatchPoint_apply]; change (d - (d ^ 2 + 2 * k ^ 2 * σ ^ 2 * Λ) / (d + k * R)) ^ 2 -
    k ^ 2 * ((d ^ 2 + 2 * k ^ 2 * σ ^ 2 * Λ) / (d + k * R)) ^ 2 = _
  field_simp; linear_combination (d ^ 2 + 2 * k ^ 2 * σ ^ 2 * Λ) * k ^ 2 * hR_sq

/-- Sharp `O(σ⁴)` asymptotic expansion of `gaussianMatchPoint` (`equ:l-gaussian`, L502). -/
theorem isBigO_gaussianMatchPoint_sub {d k p₁ p₂ : ℝ}
    (hd : 0 < d) (hk : 0 < k) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    (fun σ ↦ gaussianMatchPoint d k p₁ p₂ σ -
      (d / (k + 1) + k * σ ^ 2 / d * Real.log (k * p₁ / p₂)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4) := by
  let l := gaussianMatchPoint d k p₁ p₂; let Λ := Real.log (k * p₁ / p₂)
  let S : ℝ → ℝ := fun σ ↦ d - l σ + k * l σ; have hk1 : 0 < k + 1 := by linarith
  have hl_lim := tendsto_gaussianMatchPoint hd hk p₁ p₂
  have hS_lim : Tendsto S (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * k * d / (k + 1))) := by
    convert (tendsto_const_nhds.sub hl_lim).add (hl_lim.const_mul k) using 1
    congr 1; field_simp; ring
  refine isBigO_of_tendsto_mul
    (q := fun σ ↦ -(2 * k ^ 3 * (k - 1) * Λ ^ 2) / ((k + 1) * d * (S σ) ^ 2))
    ((tendsto_const_nhds (x := -(2 * k ^ 3 * (k - 1) * Λ ^ 2))).div
      ((hS_lim.pow 2).const_mul ((k + 1) * d)) (by positivity)) ?_
  filter_upwards [self_mem_nhdsWithin, eventually_gaussianMatchPoint hd hk hp₁ hp₂] with
    σ (hσ : 0 < σ) ⟨hl, hbal⟩
  have hS_pos : 0 < S σ := by dsimp [S]; nlinarith [hl.1, hl.2]
  have hquad := (gaussianCompPDF_balance_iff hσ hk hp₁ hp₂).mp hbal
  change l σ - (d / (k + 1) + k * σ ^ 2 / d * Λ) = _
  field_simp; dsimp only [S, l] at hquad ⊢
  linear_combination -(d * (d - l σ + k * l σ) - k * (k - 1) * σ ^ 2 * Λ) * hquad

/-- Proposition 2 (`\label{prop:Delta-2}`, Gaussian case) on `[0, d]`. -/
theorem tendsto_deltaTwo_gaussian {d k p₁ p₂ : ℝ}
    (hd : 0 < d) (hk : 0 < k) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    Tendsto (fun σ : ℝ ↦ (∫ x in (0 : ℝ)..d,
        (p₁ * gaussianCompPDF 0 σ x + p₂ * gaussianCompPDF 0 (k * σ) (d - x))⁻¹) /
      (Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * gaussianMatchPoint d k p₁ p₂ σ) *
        Real.exp ((gaussianMatchPoint d k p₁ p₂ σ / σ) ^ 2 / 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Asymptotics.balanceIntegral k)) := by
  simp_rw [gaussianCompPDF_apply]
  exact Asymptotics.tendsto_twoSidedGaussianBalance hd hp₁ hp₂ hk
    (by simpa only [gaussianCompPDF_apply] using eventually_gaussianMatchPoint hd hk hp₁ hp₂)

/-- Proposition 2 (`\label{prop:Delta-2}`, Laplace case) on `[0, d]`. -/
theorem tendsto_deltaTwo_laplace {d k p₁ p₂ : ℝ}
    (hd : 0 < d) (hk : 0 < k) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    Tendsto (fun σ : ℝ ↦ (∫ x in (0 : ℝ)..d,
        (p₁ * laplaceCompPDF 0 σ x + p₂ * laplaceCompPDF 0 (k * σ) (d - x))⁻¹) /
      (2 * σ ^ 2 / p₁ * Real.exp (laplaceMatchPoint d k p₁ p₂ σ / σ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Asymptotics.balanceIntegral k)) := by
  simp_rw [laplaceCompPDF_apply]
  exact Asymptotics.tendsto_twoSidedLaplaceBalance hd hp₁ hp₂ hk
    (by simpa only [laplaceCompPDF_apply] using eventually_laplaceMatchPoint hd hk hp₁ hp₂)

/-! ### 2. Translated Two-Component Asymptotics (`I_i` and `I_i^Lap`) -/

private lemma inhomog_exp_sub_eq {L d₀ d k s₁ σ Λ : ℝ} (hs₁ : s₁ ≠ 0) (hσ : σ ≠ 0)
    (hk1 : k + 1 ≠ 0) (hS : d₀ - L + k * L ≠ 0) (hd₀ : d₀ = (k + 1) * (s₁ * d))
    (hq : (d₀ - L) ^ 2 - k ^ 2 * L ^ 2 = -2 * k ^ 2 * (s₁ * σ) ^ 2 * Λ) :
    (L / (s₁ * σ)) ^ 2 / 2 - (d / σ) ^ 2 / 2 =
      k ^ 2 * Λ * (L + s₁ * d) / ((k + 1) * (d₀ - L + k * L)) := by
  rw [hd₀] at hS hq ⊢
  rw [eq_div_iff (mul_ne_zero hk1 hS)]
  field_simp [hs₁, hσ]
  linear_combination -(L + s₁ * d) * hq

/-- Scaling limit of `gmmTwoCompIntegral` under `IsInhomogeneousMatched μ s d` (L545–552). -/
theorem tendsto_gmmTwoCompIntegral_div_inhomog {n : ℕ} {p μ s : Fin (n + 1) → ℝ} {d : ℝ}
    (hm : IsInhomogeneousMatched μ s d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k)
    (i : Fin n) :
    Tendsto (fun σ ↦ gmmTwoCompIntegral p μ (fun k ↦ s k * σ) i / inhomogScalingFactor d σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (inhomogWassersteinLimitMatrix p s i i)) := by
  set p₁ := p i.castSucc; set p₂ := p i.succ; set s₁ := s i.castSucc; set s₂ := s i.succ
  have hp₁ : 0 < p₁ := hp i.castSucc; have hp₂ : 0 < p₂ := hp i.succ
  have hs₁ : 0 < s₁ := hs i.castSucc; have hs₂ : 0 < s₂ := hs i.succ
  let dᵢ := (s₁ + s₂) * d; let kᵢ := s₂ / s₁; let Λ := Real.log (kᵢ * p₁ / p₂)
  have hdᵢ : 0 < dᵢ := mul_pos (add_pos hs₁ hs₂) hd; have hkᵢ : 0 < kᵢ := div_pos hs₂ hs₁
  have hscale : Tendsto (fun σ ↦ s₁ * σ) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using
      ((by fun_prop : Continuous fun σ : ℝ ↦ s₁ * σ).tendsto 0).mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin fun _ (hσ : 0 < _) ↦ mul_pos hs₁ hσ⟩
  let lᵢ : ℝ → ℝ := fun σ ↦ gaussianMatchPoint dᵢ kᵢ p₁ p₂ (s₁ * σ)
  let pref : ℝ → ℝ := fun σ ↦
    Real.sqrt (2 * Real.pi) * (s₁ * σ) ^ 3 / (p₁ * lᵢ σ) * Real.exp ((lᵢ σ / (s₁ * σ)) ^ 2 / 2)
  have hI_lim : Tendsto (fun σ ↦ gmmTwoCompIntegral p μ (fun k ↦ s k * σ) i / pref σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Asymptotics.balanceIntegral kᵢ)) := by
    refine ((tendsto_deltaTwo_gaussian hdᵢ hkᵢ hp₁ hp₂).comp hscale).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 0 < σ) ↦ ?_)
    dsimp only [Function.comp_def, pref, lᵢ]; congr 1; symm
    rw [gmmTwoCompIntegral_apply, integral_interval_comp (m := μ i.castSucc) (σ := 1) one_ne_zero,
      one_mul, sub_self, zero_div, div_one, hm.sub_eq hs i]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ ↦ ?_)
    rw [one_mul, gaussianCompPDF_eq (μ i.castSucc) (mul_pos hs₁ hσ).le,
      gaussianCompPDF_eq (μ i.succ) (mul_pos hs₂ hσ).le,
      gaussianCompPDF_eq 0 (mul_pos hs₁ hσ).le,
      gaussianCompPDF_eq 0 (mul_pos hkᵢ (mul_pos hs₁ hσ)).le]
    simp only [sub_zero, show μ i.castSucc + x - μ i.castSucc = x by ring,
      show (μ i.castSucc + x - μ i.succ) ^ 2 = (dᵢ - x) ^ 2 by
        dsimp [dᵢ]; rw [← hm.sub_eq hs i]; ring,
      show kᵢ * (s₁ * σ) = s₂ * σ by dsimp [kᵢ]; field_simp [hs₁.ne']]
    rfl
  have hl_lim : Tendsto lᵢ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (s₁ * d)) := by
    have hdk : dᵢ / (kᵢ + 1) = s₁ * d := by
      dsimp [dᵢ, kᵢ]; have : s₁ + s₂ ≠ 0 := (add_pos hs₁ hs₂).ne'; field_simp [hs₁.ne']; ring
    simpa only [Function.comp_def, lᵢ, hdk] using
      (tendsto_gaussianMatchPoint hdᵢ hkᵢ p₁ p₂).comp hscale
  let ψ : ℝ → ℝ := fun L ↦ (s₁ ^ 3 * d / (p₁ * L)) *
    Real.exp (kᵢ ^ 2 * Λ * (L + s₁ * d) / ((kᵢ + 1) * (dᵢ - L + kᵢ * L)))
  have hS0 : (kᵢ + 1) * (dᵢ - s₁ * d + kᵢ * (s₁ * d)) ≠ 0 := by
    rw [show dᵢ - s₁ * d + kᵢ * (s₁ * d) = 2 * s₂ * d by dsimp [dᵢ, kᵢ]; field_simp [hs₁.ne']; ring]
    positivity
  have hψ : ContinuousAt ψ (s₁ * d) :=
    (continuousAt_const.div (continuousAt_id.const_mul p₁) (by dsimp; positivity)).mul
      (Real.continuous_exp.continuousAt.comp (((continuousAt_id.add continuousAt_const).const_mul
        (kᵢ ^ 2 * Λ)).div (((continuousAt_const.sub continuousAt_id).add
          (continuousAt_id.const_mul kᵢ)).const_mul (kᵢ + 1)) hS0))
  have htot : Tendsto
      (fun σ ↦ gmmTwoCompIntegral p μ (fun k ↦ s k * σ) i / inhomogScalingFactor d σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Asymptotics.balanceIntegral kᵢ * ψ (s₁ * d))) := by
    refine (hI_lim.mul (hψ.tendsto.comp hl_lim)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hl_lim.eventually (lt_mem_nhds (mul_pos hs₁ hd)),
      hscale.eventually (eventually_gaussianMatchPoint hdᵢ hkᵢ hp₁ hp₂)] with
      σ (hσ : 0 < σ) hlpos ⟨hl, hbal⟩
    have hS : 0 < dᵢ - lᵢ σ + kᵢ * lᵢ σ := by nlinarith [hl.1, hl.2]
    have hq := (gaussianCompPDF_balance_iff (mul_pos hs₁ hσ) hkᵢ hp₁ hp₂).mp hbal
    set L := lᵢ σ; set d₀ := dᵢ
    have hq' : (d₀ - L) ^ 2 - kᵢ ^ 2 * L ^ 2 = -2 * kᵢ ^ 2 * (s₁ * σ) ^ 2 * Λ := hq
    have hd₀ : d₀ = (kᵢ + 1) * (s₁ * d) := by dsimp [d₀, dᵢ, kᵢ]; field_simp [hs₁.ne']; ring
    have hexp := inhomog_exp_sub_eq hs₁.ne' hσ.ne' (by positivity) hS.ne' hd₀ hq'
    have hψ_eq : ψ L = pref σ / inhomogScalingFactor d σ := by
      dsimp only [ψ, pref]; rw [← hexp, Real.exp_sub, inhomogScalingFactor_apply]
      dsimp only [L]
      have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hp₁.ne', hs₁.ne', hσ.ne', hlpos.ne', hd.ne', hpi]
    dsimp only [Function.comp_def]; rw [hψ_eq]
    exact div_mul_div_cancel₀ (by dsimp [pref]; positivity)
  have htarget : Asymptotics.balanceIntegral kᵢ * ψ (s₁ * d) =
      inhomogWassersteinLimitMatrix p s i i := by
    have hsum : s₁ + s₂ ≠ 0 := (add_pos hs₁ hs₂).ne'
    have hψ0 : ψ (s₁ * d) = (s₁ ^ 2 / p₁) * Real.exp (s₂ / (s₁ + s₂) * Λ) := by
      dsimp only [ψ]
      rw [show dᵢ - s₁ * d + kᵢ * (s₁ * d) = 2 * s₂ * d by
        dsimp [dᵢ, kᵢ]; field_simp [hs₁.ne']; ring]
      congr 1
      · field_simp [hs₁.ne', hd.ne', hp₁.ne']
      · congr 1; dsimp [kᵢ]; field_simp [hs₁.ne', hsum]; ring
    have hΛ : Λ = Real.log (s₂ / p₂) - Real.log (s₁ / p₁) := by
      have h1 : kᵢ * p₁ / p₂ = (s₂ / p₂) / (s₁ / p₁) := by
        dsimp [kᵢ]; field_simp [hs₁.ne', hp₁.ne', hp₂.ne']
      dsimp [Λ]; rw [h1, Real.log_div (by positivity) (by positivity)]
    have hlog : Real.log (s₁ / p₁) + s₂ / (s₁ + s₂) * Λ =
        Real.log (s₂ / p₂) * (s₂ / (s₁ + s₂)) + Real.log (s₁ / p₁) * (s₁ / (s₁ + s₂)) := by
      rw [hΛ]; field_simp [hsum]; ring
    rw [hψ0, inhomogWassersteinLimitMatrix_apply_self, Real.rpow_def_of_pos (div_pos hs₂ hp₂),
      Real.rpow_def_of_pos (div_pos hs₁ hp₁),
      show s₁ ^ 2 / p₁ = s₁ * Real.exp (Real.log (s₁ / p₁)) by
        rw [Real.exp_log (div_pos hs₁ hp₁)]; field_simp [hp₁.ne'],
      mul_assoc s₁, ← Real.exp_add, mul_assoc (Asymptotics.balanceIntegral _), ← Real.exp_add,
      add_comm s₂ s₁, hlog]
    dsimp [p₁, p₂, s₁, s₂, kᵢ]; ring
  rwa [htarget] at htot

/-- Homogeneous scaling limit of `gmmTwoCompIntegral` (`Scaling.tex` L347–354). -/
theorem tendsto_gmmTwoCompIntegral_div_homog {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (i : Fin n) :
    Tendsto (fun σ ↦ gmmTwoCompIntegral p μ (fun _ ↦ σ) i / homogScalingFactor d σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / Real.sqrt (p i.castSucc * p i.succ))) := by
  have hm : IsInhomogeneousMatched μ (fun _ ↦ 1) (d / 2) :=
    isInhomogeneousMatched_iff.mpr fun j ↦ by rw [isHomogeneousMeans_iff.mp hμ j]; ring
  have h1 := tendsto_gmmTwoCompIntegral_div_inhomog hm (half_pos hd) hp (fun _ ↦ one_pos) i
  have hmat := congrFun (congrFun (inhomogWassersteinLimitMatrix_ones hp) i) i
  simp only [Matrix.smul_apply, wassersteinLimitMatrix_apply_self, smul_eq_mul, one_mul] at h1 hmat
  rw [hmat] at h1; convert h1.div_const (Real.pi / 2) using 1
  · ext σ; rw [div_div, mul_comm _ (Real.pi / 2), ← homogScalingFactor_two_mul_eq (d / 2) σ,
      show 2 * (d / 2) = d by ring]
  · congr 1; field_simp

/-- Remark 3 and all-order polynomial vanishing (`Scaling.tex` L711). -/
theorem isBigO_laplaceTwoCompIntegral_div_sub {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (i : Fin n) (m : ℕ) :
    (fun σ ↦ laplaceTwoCompIntegral p μ (fun _ ↦ σ) i / laplaceScalingFactor d σ -
      1 / Real.sqrt (p i.castSucc * p i.succ)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ m) := by
  set p₁ := p i.castSucc; set p₂ := p i.succ
  have hp₁ := hp i.castSucc; have hp₂ := hp i.succ
  let l := laplaceMatchPoint d 1 p₁ p₂
  have hl_lim : Tendsto l (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (d / 2)) :=
    (show l 0 = d / 2 by simp [l]; ring) ▸ ((by unfold l laplaceMatchPoint; fun_prop :
      Continuous l).tendsto 0).mono_left nhdsWithin_le_nhds
  let F0 : ℝ → ℝ := fun w ↦ (Real.exp (-w) + Real.exp w)⁻¹
  have hF0_le (w : ℝ) : F0 w ≤ Real.exp (-|w|) := by
    rw [Real.exp_neg]; refine inv_anti₀ (Real.exp_pos _) ?_
    rcases le_total 0 w with hw | hw
    · rw [abs_of_nonneg hw]; linarith [Real.exp_pos (-w)]
    · rw [abs_of_nonpos hw]; linarith [Real.exp_pos w]
  have hF0_int : Integrable F0 volume := (TauCeti.integrable_exp_neg_mul_abs one_pos).mono'
    (by fun_prop) (ae_of_all _ fun w ↦ by
      simpa [Real.norm_of_nonneg (by positivity : 0 ≤ F0 w)] using hF0_le w)
  have hdom_half : Integrable (fun w : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * |w|))) volume :=
    TauCeti.integrable_exp_neg_mul_abs (by norm_num)
  let C : ℝ := (2 / (Real.pi * Real.sqrt (p₁ * p₂))) * (Nat.factorial m : ℝ) * (8 / d) ^ m *
    ∫ w : ℝ, Real.exp (-((1 / 2 : ℝ) * |w|))
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hl_lim.eventually (Ioo_mem_nhds
    (by linarith : d / 4 < d / 2) (by linarith : d / 2 < 3 * d / 4))] with σ (hσ : 0 < σ) hl
  have ⟨hl0, hdl0⟩ : 0 < l σ ∧ 0 < d - l σ := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hl_eq : l σ = d / 2 + σ / 2 * Real.log (p₁ / p₂) := by
    simp only [l, laplaceMatchPoint_apply, one_mul]; ring
  have hgap : μ i.succ - μ i.castSucc = d := isHomogeneousMeans_iff.mp hμ i
  let sI : Set ℝ := Set.Ioc (-l σ / σ) ((d - l σ) / σ)
  have hI_eq : laplaceTwoCompIntegral p μ (fun _ ↦ σ) i / laplaceScalingFactor d σ =
      (1 / Real.sqrt (p₁ * p₂)) * ((2 / Real.pi) * ∫ w in sI, F0 w) := by
    rw [laplaceTwoCompIntegral_apply, integral_interval_comp (m := μ i.castSucc + l σ) hσ.ne',
      show (μ i.castSucc - (μ i.castSucc + l σ)) / σ = -l σ / σ by ring,
      show (μ i.succ - (μ i.castSucc + l σ)) / σ = (d - l σ) / σ by rw [← hgap]; ring,
      intervalIntegral.integral_of_le ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl0.le)
        hσ.le).trans (div_nonneg hdl0.le hσ.le))]
    have hterm (μ₀ a b u z y : ℝ) (ha : 0 < a) (hb : 0 < b) (hy : |y - μ₀| = u + σ * z)
        (hu : u = d / 2 + σ / 2 * Real.log (a / b)) : a * laplaceCompPDF μ₀ σ y =
          (Real.sqrt (a * b) / (2 * σ * Real.exp (d / (2 * σ)))) * Real.exp (-z) := by
      rw [laplaceCompPDF_apply, TauCeti.Probability.laplacePDFReal_of_pos hσ, hy,
        show -(u + σ * z) / σ = (-z - d / (2 * σ)) + Real.log (b / a) / 2 by
          rw [hu, ← inv_div a b, Real.log_inv]; field_simp; ring,
        Real.exp_add, Real.exp_sub, exp_half_log_div hb ha, Real.sqrt_mul ha.le]
      nth_rw 1 [← Real.mul_self_sqrt ha.le]; field_simp
    have hcongr : (∫ w in sI, (p₁ * laplaceCompPDF (μ i.castSucc) σ (μ i.castSucc + l σ + σ * w) +
          p₂ * laplaceCompPDF (μ i.succ) σ (μ i.castSucc + l σ + σ * w))⁻¹) =
        (2 * σ / Real.sqrt (p₁ * p₂) * Real.exp (d / (2 * σ))) * ∫ w in sI, F0 w := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
      have hx_nn : 0 ≤ l σ + σ * w := by have h1 := hw.1; rw [div_lt_iff₀ hσ] at h1; linarith
      have hdx_nn : 0 ≤ (d - l σ) + σ * (-w) := by
        have h1 := hw.2; rw [le_div_iff₀ hσ] at h1; linarith
      rw [hterm _ p₁ p₂ (l σ) w _ hp₁ hp₂
          (by rw [show μ i.castSucc + l σ + σ * w - μ i.castSucc = l σ + σ * w by ring,
            abs_of_nonneg hx_nn]) hl_eq,
        hterm _ p₂ p₁ (d - l σ) (-w) _ hp₂ hp₁ (by
          rw [show μ i.castSucc + l σ + σ * w - μ i.succ = -((d - l σ) + σ * (-w)) by
            linarith [hgap], abs_neg, abs_of_nonneg hdx_nn])
          (by rw [hl_eq, ← inv_div p₁ p₂, Real.log_inv]; ring),
        neg_neg, mul_comm p₂ p₁, ← mul_add, mul_inv, inv_div]; simp only [F0]; ring
    rw [hcongr, laplaceScalingFactor_apply]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; have hsqp : Real.sqrt (p₁ * p₂) ≠ 0 := by positivity
    field_simp
  have hfull : (∫ w : ℝ, F0 w) = Real.pi / 2 := by
    simpa [F0] using (Asymptotics.balanceIntegral_eq_integral_exp 1).symm.trans
      Asymptotics.balanceIntegral_one
  have hsplit : (∫ w in sI, F0 w) = Real.pi / 2 - ∫ w in sIᶜ, F0 w := by
    linarith [MeasureTheory.integral_add_compl (s := sI) measurableSet_Ioc hF0_int, hfull]
  have htail_eq : laplaceTwoCompIntegral p μ (fun _ ↦ σ) i / laplaceScalingFactor d σ -
      1 / Real.sqrt (p₁ * p₂) = -(2 / (Real.pi * Real.sqrt (p₁ * p₂))) * ∫ w in sIᶜ, F0 w := by
    rw [hI_eq, hsplit]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; ring
  have hexp_pow : Real.exp (-(d / (8 * σ))) ≤ (Nat.factorial m : ℝ) * (8 / d) ^ m * σ ^ m := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (d / (8 * σ)) (by positivity)
      m)).trans_eq (by rw [inv_div, div_eq_mul_inv, div_pow, inv_div, mul_pow]; ring)
  have htail_le : |∫ w in sIᶜ, F0 w| ≤
      (Nat.factorial m : ℝ) * (8 / d) ^ m * σ ^ m * ∫ w : ℝ, Real.exp (-((1 / 2 : ℝ) * |w|)) := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc.compl fun _ _ ↦ by positivity)]
    have hdom_c := hdom_half.const_mul (Real.exp (-(d / (8 * σ))))
    refine ((setIntegral_mono_on hF0_int.integrableOn hdom_c.integrableOn measurableSet_Ioc.compl
      fun w hw ↦ ?_).trans ((setIntegral_le_integral hdom_c (ae_of_all _ fun _ ↦ by positivity))
        |>.trans_eq (MeasureTheory.integral_const_mul _ _))).trans
      (mul_le_mul_of_nonneg_right hexp_pow (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
    rw [Set.mem_compl_iff, Set.mem_Ioc, not_and, not_le] at hw
    have hw_lb : d / (4 * σ) ≤ |w| := by
      rcases le_or_gt w (-l σ / σ) with hle | hgt
      · have h2 := div_le_div_of_nonneg_right hl.1.le hσ.le
        rw [div_div] at h2; rw [neg_div] at hle
        exact (by linarith : d / (4 * σ) ≤ -w).trans (neg_le_abs w)
      · have h2 := div_le_div_of_nonneg_right (by linarith [hl.2] : d / 4 ≤ d - l σ) hσ.le
        rw [div_div] at h2; exact (h2.trans (hw hgt).le).trans (le_abs_self w)
    exact (hF0_le w).trans ((Real.exp_le_exp.mpr (by
      linarith [hw_lb, show d / (8 * σ) = (d / (4 * σ)) / 2 by ring] :
        -|w| ≤ -(d / (8 * σ)) + -((1 / 2 : ℝ) * |w|))).trans_eq (Real.exp_add _ _))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hσ.le m), htail_eq, abs_mul, abs_neg,
    abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left htail_le (by positivity)).trans_eq (by simp only [C]; ring)

/-- Homogeneous scaling limit of `laplaceTwoCompIntegral` (`Remark L-limit`, L358–375). -/
theorem tendsto_laplaceTwoCompIntegral_div_homog {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (i : Fin n) :
    Tendsto (fun σ ↦ laplaceTwoCompIntegral p μ (fun _ ↦ σ) i / laplaceScalingFactor d σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / Real.sqrt (p i.castSucc * p i.succ))) := by
  have hlin : Tendsto (fun σ : ℝ ↦ σ ^ 1) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa using ((continuous_pow 1).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa using ((isBigO_laplaceTwoCompIntegral_div_sub hμ hd hp i 1).trans_tendsto hlin).add_const
    (1 / Real.sqrt (p i.castSucc * p i.succ))

/-! ### 3. Repaired Lemma 1 and Second-Order Scaling Metric -/

/-- Repaired Lemma 1 (`\label{lem:approx}`, L636–645) on `[-t, (k₂² / k₁) t]`. -/
theorem isBigO_lemma_approx {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₂ ≠ 0) :
    (fun t : ℝ ↦ (∫ u in (-t)..((k₂ ^ 2 / k₁) * t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) -
      Asymptotics.balancePerturbCoeff k₁ k₂ / t ^ 3) =O[Filter.atTop] (fun t ↦ t ^ (-4 : ℝ)) := by
  simpa only [mul_comm (k₂ ^ 2 / k₁), mul_div_assoc] using
    Asymptotics.isBigO_balancePerturb hk₁ hk₂

/-- Specialization of repaired Lemma 1 at `k₁ = 1`. -/
theorem isBigO_lemma_approx_one_left {k₂ : ℝ} (hk₂ : k₂ ≠ 0) :
    (fun t : ℝ ↦ (∫ u in (-t)..(k₂ ^ 2 * t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u - (u / k₂) ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u))⁻¹) -
      ((1 + k₂⁻¹ ^ 2) / 4 * Asymptotics.balanceLogSqIntegral 1) / t ^ 3)
      =O[Filter.atTop] (fun t ↦ t ^ (-4 : ℝ)) := by
  simpa [Asymptotics.balancePerturbCoeff_one_left hk₂, Asymptotics.balanceLogSqIntegral_one] using
    isBigO_lemma_approx zero_lt_one hk₂

/-- Specialization of repaired Lemma 1 at `k₂ = 1`. -/
theorem isBigO_lemma_approx_one_right {k₁ : ℝ} (hk₁ : 0 < k₁) :
    (fun t : ℝ ↦ (∫ u in (-t)..((1 / k₁) * t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - u ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) -
      ((1 / 2) * Asymptotics.balanceLogSqIntegral k₁) / t ^ 3)
      =O[Filter.atTop] (fun t ↦ t ^ (-4 : ℝ)) := by
  simpa [Asymptotics.balancePerturbCoeff_one_right hk₁] using isBigO_lemma_approx hk₁ one_ne_zero

/-- Symmetric second-order diagonal coefficient `π² / 2 + (log(p₁ / p₂))² / 2` (`equ:2-metric`). -/
def secondOrderCoeff (p₁ p₂ : ℝ) : ℝ := Real.pi ^ 2 / 2 + (Real.log (p₁ / p₂)) ^ 2 / 2
lemma secondOrderCoeff_def (p₁ p₂ : ℝ) :
    secondOrderCoeff p₁ p₂ = Real.pi ^ 2 / 2 + (Real.log (p₁ / p₂)) ^ 2 / 2 := by rfl
@[simp, grind =] theorem secondOrderCoeff_apply (p₁ p₂ : ℝ) :
    secondOrderCoeff p₁ p₂ = Real.pi ^ 2 / 2 + (Real.log (p₁ / p₂)) ^ 2 / 2 := by rfl

/-- Symmetry `secondOrderCoeff p₁ p₂ = secondOrderCoeff p₂ p₁` under swapping weights. -/
theorem secondOrderCoeff_comm (p₁ p₂ : ℝ) : secondOrderCoeff p₁ p₂ = secondOrderCoeff p₂ p₁ := by
  rw [secondOrderCoeff_apply, secondOrderCoeff_apply, ← inv_div p₂ p₁, Real.log_inv, neg_sq]

/-- Repaired second-order scaling Wasserstein matrix (`equ:2-metric`). -/
def secondOrderWassersteinMatrix {n : ℕ} (p : Fin (n + 1) → ℝ) (d σ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (1 + secondOrderCoeff (p i.castSucc) (p i.succ) * (σ ^ 2 / d ^ 2)) /
    Real.sqrt (p i.castSucc * p i.succ)
lemma secondOrderWassersteinMatrix_def {n : ℕ} (p : Fin (n + 1) → ℝ) (d σ : ℝ) :
    secondOrderWassersteinMatrix p d σ = Matrix.diagonal fun i ↦
      (1 + secondOrderCoeff (p i.castSucc) (p i.succ) * (σ ^ 2 / d ^ 2)) /
        Real.sqrt (p i.castSucc * p i.succ) := by rfl
@[simp, grind =] theorem secondOrderWassersteinMatrix_apply_self {n : ℕ} (p : Fin (n + 1) → ℝ)
    (d σ : ℝ) (i : Fin n) : secondOrderWassersteinMatrix p d σ i i =
      (1 + secondOrderCoeff (p i.castSucc) (p i.succ) * (σ ^ 2 / d ^ 2)) /
        Real.sqrt (p i.castSucc * p i.succ) := by simp [secondOrderWassersteinMatrix]
@[simp, grind =] theorem secondOrderWassersteinMatrix_apply_of_ne {n : ℕ} (p : Fin (n + 1) → ℝ)
    (d σ : ℝ) {i j : Fin n} (hij : i ≠ j) : secondOrderWassersteinMatrix p d σ i j = 0 := by
  simp [secondOrderWassersteinMatrix, hij]

/-- Additive decomposition into `wassersteinLimitMatrix p` plus the `(σ² / d²)` correction. -/
theorem secondOrderWassersteinMatrix_eq_add {n : ℕ} (p : Fin (n + 1) → ℝ) (d σ : ℝ) :
    secondOrderWassersteinMatrix p d σ = wassersteinLimitMatrix p +
      (σ ^ 2 / d ^ 2) • Matrix.diagonal (fun i ↦
        secondOrderCoeff (p i.castSucc) (p i.succ) / Real.sqrt (p i.castSucc * p i.succ)) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [secondOrderWassersteinMatrix_apply_self, Matrix.add_apply,
      wassersteinLimitMatrix_apply_self, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul]; ring
  · simp [hij]

private lemma isBigO_sub_one_sq {d c : ℝ} {f : ℝ → ℝ}
    (hf : (fun σ ↦ f σ - (1 + c * (σ ^ 2 / d ^ 2))) =O[nhdsWithin 0 (Set.Ioi 0)] fun σ ↦ σ ^ 4) :
    (fun σ ↦ f σ - 1) =O[nhdsWithin 0 (Set.Ioi 0)] fun σ ↦ σ ^ 2 := by
  have h42 : (fun σ : ℝ ↦ σ ^ 4) =O[nhdsWithin 0 (Set.Ioi 0)] fun σ ↦ σ ^ 2 :=
    isBigO_of_tendsto_mul (((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall fun σ ↦ by ring)
  have hlin : (fun σ : ℝ ↦ c * (σ ^ 2 / d ^ 2)) =O[nhdsWithin 0 (Set.Ioi 0)] fun σ ↦ σ ^ 2 :=
    isBigO_of_tendsto_mul (tendsto_const_nhds (x := c / d ^ 2))
      (Eventually.of_forall fun σ ↦ by ring)
  exact ((hf.trans h42).add hlin).congr' (Eventually.of_forall fun σ ↦ by ring) EventuallyEq.rfl

private lemma isBigO_mul_one_add_sq {d c₁ c₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : (fun σ ↦ f₁ σ - (1 + c₁ * (σ ^ 2 / d ^ 2))) =O[nhdsWithin 0 (Set.Ioi 0)] fun σ ↦ σ ^ 4)
    (hf₂ : (fun σ ↦ f₂ σ - (1 + c₂ * (σ ^ 2 / d ^ 2))) =O[nhdsWithin 0 (Set.Ioi 0)] fun σ ↦ σ ^ 4) :
    (fun σ ↦ f₁ σ * f₂ σ - (1 + (c₁ + c₂) * (σ ^ 2 / d ^ 2))) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun σ ↦ σ ^ 4 :=
  ((((isBigO_sub_one_sq hf₁).mul (isBigO_sub_one_sq hf₂)).congr' EventuallyEq.rfl
    (Eventually.of_forall fun σ ↦ by ring)).add hf₁ |>.add hf₂).congr'
      (Eventually.of_forall fun σ ↦ by ring) EventuallyEq.rfl

private lemma isBigO_drifting_ratio_rem (Λ : ℝ) :
    (fun t : ℝ ↦ t / Real.sqrt (t ^ 2 - 2 * Λ) - 1 - Λ / t ^ 2)
      =O[Filter.atTop] (fun t ↦ t ^ (-4 : ℝ)) := by
  let ρ : ℝ → ℝ := fun t ↦ Real.sqrt (1 - 2 * Λ / t ^ 2)
  have hρ_lim : Tendsto ρ Filter.atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - 2 * Λ / t ^ 2) Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
    rw [sub_zero] at h1; simpa [ρ, Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
  refine isBigO_of_tendsto_mul (q := fun t ↦ 2 * (2 + ρ t) * Λ ^ 2 / (ρ t * (1 + ρ t) ^ 2))
    ((((tendsto_const_nhds (x := 2)).add hρ_lim).const_mul 2 |>.mul_const (Λ ^ 2)).div
      (hρ_lim.mul (((tendsto_const_nhds (x := 1)).add hρ_lim).pow 2)) (by norm_num)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    hρ_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht1 hρ_pos
  have ht0 : 0 < t := by linarith
  have h1m : 0 ≤ 1 - 2 * Λ / t ^ 2 := by
    rcases le_or_gt 0 (1 - 2 * Λ / t ^ 2) with h | hlt
    · exact h
    · linarith [show ρ t = 0 from Real.sqrt_eq_zero_of_nonpos hlt.le]
  have hρ_sq' : t ^ 2 * (ρ t) ^ 2 = t ^ 2 - 2 * Λ := by
    have h := Real.sq_sqrt h1m; change (ρ t) ^ 2 = _ at h; rw [h]; field_simp
  rw [show Real.sqrt (t ^ 2 - 2 * Λ) = t * ρ t by
      rw [show t ^ 2 - 2 * Λ = t ^ 2 * (1 - 2 * Λ / t ^ 2) by field_simp,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le],
    show t ^ (-4 : ℝ) = (t ^ 4)⁻¹ by
      rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]]
  have ⟨hρ1, hρ_ne⟩ : 1 + ρ t ≠ 0 ∧ ρ t ≠ 0 := ⟨by positivity, hρ_pos.ne'⟩
  field_simp; rw [show Λ = (t ^ 2 - t ^ 2 * (ρ t) ^ 2) / 2 by linarith [hρ_sq']]; ring

private lemma mul_integral_exp_balance {t k₁ : ℝ} (ht : 0 < t) :
    t * (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) =
      Asymptotics.balanceIntegral k₁ := by
  have hcomp := Measure.integral_comp_div
    (fun w : ℝ ↦ (Real.exp (-w) + Real.exp (w / k₁))⁻¹) t⁻¹
  rw [abs_of_pos (inv_pos.mpr ht), smul_eq_mul] at hcomp
  have heq : (∫ x : ℝ, (Real.exp (-(x / t⁻¹)) + Real.exp ((x / t⁻¹) / k₁))⁻¹) =
      ∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹ :=
    integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [show -(u / t⁻¹) = -u * t by field_simp,
        show u / t⁻¹ / k₁ = t * u / k₁ by field_simp])
  rw [Asymptotics.balanceIntegral_eq_integral_exp, ← heq, hcomp, mul_inv_cancel_left₀ ht.ne']

/-- Sharp second-order asymptotic expansion of `gmmTwoCompIntegral` for a 1D homogeneous GMM
(repaired `Scaling.tex` L671–709, `equ:2-metric`). -/
theorem isBigO_gmmTwoCompIntegral_secondOrder {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (i : Fin n) :
    (fun σ ↦ gmmTwoCompIntegral p μ (fun _ ↦ σ) i / homogScalingFactor d σ -
      secondOrderWassersteinMatrix p d σ i i) =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4) := by
  set p₁ := p i.castSucc; set p₂ := p i.succ
  have hp₁ : 0 < p₁ := hp i.castSucc; have hp₂ : 0 < p₂ := hp i.succ
  let Λ := Real.log (p₁ / p₂); let l : ℝ → ℝ := fun σ ↦ d / 2 + σ ^ 2 / d * Λ
  let t : ℝ → ℝ := fun σ ↦ l σ / σ; let k₁ : ℝ → ℝ := fun σ ↦ l σ / (d - l σ)
  let J : ℝ → ℝ := fun σ ↦ ∫ u in (-t σ)..(t σ / k₁ σ),
    (Real.exp (-u ^ 2 / 2 - t σ * u) + Real.exp (t σ * u / k₁ σ - u ^ 2 / 2))⁻¹
  let B : ℝ → ℝ := fun σ ↦ (2 / Real.pi) * (t σ * J σ)
  let A : ℝ → ℝ := fun σ ↦ (d / (2 * l σ)) * Real.exp ((Λ ^ 2 / 2) * (σ ^ 2 / d ^ 2))
  have hl_cont : Continuous l := by dsimp [l]; fun_prop
  have hl0_val : l 0 = d / 2 := by dsimp [l]; ring
  have hl_lim : Tendsto l (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (d / 2)) :=
    hl0_val ▸ (hl_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl_mem : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), l σ ∈ Set.Ioo (d / 4) (3 * d / 4) :=
    hl_lim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have ht_atTop : Tendsto t (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [t, div_eq_mul_inv] using
      Filter.Tendsto.pos_mul_atTop (half_pos hd) hl_lim tendsto_inv_nhdsGT_zero
  have hgap : μ i.succ - μ i.castSucc = d := isHomogeneousMeans_iff.mp hμ i
  have hI_decomp : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0),
      gmmTwoCompIntegral p μ (fun _ ↦ σ) i / homogScalingFactor d σ =
        (1 / Real.sqrt (p₁ * p₂)) * (A σ * B σ) := by
    filter_upwards [self_mem_nhdsWithin, hl_mem] with σ (hσ : 0 < σ) hl
    have hl0 : 0 < l σ := by linarith [hl.1]
    have htk : t σ / k₁ σ = (d - l σ) / σ := by
      have : d - l σ ≠ 0 := by linarith [hl.2]
      simp only [t, k₁]; field_simp
    rw [gmmTwoCompIntegral_apply, integral_interval_comp (m := μ i.castSucc + l σ) hσ.ne',
      show (μ i.castSucc - (μ i.castSucc + l σ)) / σ = -t σ by simp [t]; ring,
      show (μ i.succ - (μ i.castSucc + l σ)) / σ = t σ / k₁ σ by rw [htk, ← hgap]; ring]
    have hcongr : (∫ u in (-t σ)..(t σ / k₁ σ),
        (p₁ * gaussianCompPDF (μ i.castSucc) σ (μ i.castSucc + l σ + σ * u) +
          p₂ * gaussianCompPDF (μ i.succ) σ (μ i.castSucc + l σ + σ * u))⁻¹) =
        (Real.sqrt (2 * Real.pi) * σ / p₁ * Real.exp ((l σ / σ) ^ 2 / 2)) * J σ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u _ ↦ ?_)
      set c₀ := p₁ * (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(l σ / σ) ^ 2 / 2)
      have h1 : p₁ * gaussianCompPDF (μ i.castSucc) σ (μ i.castSucc + l σ + σ * u) =
          c₀ * Real.exp (-u ^ 2 / 2 - t σ * u) := by
        rw [gaussianCompPDF_eq _ hσ.le, show -(μ i.castSucc + l σ + σ * u - μ i.castSucc) ^ 2 /
          (2 * σ ^ 2) = -(l σ / σ) ^ 2 / 2 + (-u ^ 2 / 2 - t σ * u) by
            simp only [t]; field_simp; ring, Real.exp_add]
        simp only [c₀]; ring
      have h2 : p₂ * gaussianCompPDF (μ i.succ) σ (μ i.castSucc + l σ + σ * u) =
          c₀ * Real.exp (t σ * u / k₁ σ - u ^ 2 / 2) := by
        rw [gaussianCompPDF_eq _ hσ.le, show -(μ i.castSucc + l σ + σ * u - μ i.succ) ^ 2 /
          (2 * σ ^ 2) = -(l σ / σ) ^ 2 / 2 + Λ + (t σ * u / k₁ σ - u ^ 2 / 2) by
            rw [show μ i.castSucc + l σ + σ * u - μ i.succ = -(d - (l σ + σ * u)) by
              linarith [hgap], neg_sq, show t σ * u / k₁ σ = (t σ / k₁ σ) * u by ring, htk]
            simp only [l]; field_simp; ring,
          Real.exp_add, Real.exp_add, show Real.exp Λ = p₁ / p₂ from Real.exp_log (div_pos hp₁ hp₂)]
        simp only [c₀]; field_simp [hp₂.ne']
      rw [h1, h2, ← mul_add, mul_inv, show c₀⁻¹ = Real.sqrt (2 * Real.pi) * σ / p₁ *
        Real.exp ((l σ / σ) ^ 2 / 2) by simp only [c₀]; rw [neg_div, Real.exp_neg]; field_simp]
    rw [hcongr, homogScalingFactor_apply, show Real.sqrt (2 * Real.pi ^ 3) =
        Real.pi * Real.sqrt (2 * Real.pi) by
        rw [show 2 * Real.pi ^ 3 = Real.pi ^ 2 * (2 * Real.pi) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le],
      show (l σ / σ) ^ 2 / 2 = d ^ 2 / (8 * σ ^ 2) + Λ / 2 + (Λ ^ 2 / 2) * (σ ^ 2 / d ^ 2) by
        simp only [l]; field_simp; ring,
      Real.exp_add, Real.exp_add, exp_half_log_div hp₁ hp₂]
    have hp_sqrt : (Real.sqrt p₁ / Real.sqrt p₂) / p₁ = 1 / Real.sqrt (p₁ * p₂) := by
      rw [Real.sqrt_mul hp₁.le]; nth_rw 2 [← Real.mul_self_sqrt hp₁.le]; field_simp
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    simp only [A, B, t]; rw [← hp_sqrt]; field_simp [hp₁.ne', hp₂.ne', hpi_ne, h2pi_ne]
  have htJ_pert : (fun σ ↦ t σ * J σ - Asymptotics.balanceIntegral (k₁ σ) -
      (Real.pi ^ 3 / 16) / (t σ) ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4) := by
    let K₁ : ℝ → ℝ := fun τ ↦ τ / Real.sqrt (τ ^ 2 - 2 * Λ)
    have hdrift := (Asymptotics.isBigO_refl t _).mul
      ((Asymptotics.isBigO_balancePerturb_drifting_rpow_neg_five (c := Λ) (k₁ := K₁)
        (r := fun τ ↦ K₁ τ - 1 - Λ / τ ^ 2) (Eventually.of_forall fun τ ↦ by ring)
        (isBigO_drifting_ratio_rem Λ)).comp_tendsto ht_atTop)
    have ht_rpow := isBigO_div_pow_four (f := fun σ ↦ t σ * (t σ) ^ (-5 : ℝ))
      (fun _ ↦ 1) (fun σ ↦ (l σ) ^ 4) continuous_const (hl_cont.pow 4)
      (by dsimp; rw [hl0_val]; positivity) (by
        filter_upwards [self_mem_nhdsWithin, hl_mem] with σ (hσ : 0 < σ) hl
        have ht0 : 0 < t σ := div_pos (by linarith [hl.1]) hσ
        rw [show (-5 : ℝ) = -(5 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
        simp only [t]; field_simp)
    refine (hdrift.trans ht_rpow).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, hl_mem] with σ (hσ : 0 < σ) hl
    have ⟨hl0, hdl0⟩ : 0 < l σ ∧ 0 < d - l σ := ⟨by linarith [hl.1], by linarith [hl.2]⟩
    have hKt : K₁ (t σ) = k₁ σ := by
      have hsq : (t σ) ^ 2 - 2 * Λ = ((d - l σ) / σ) ^ 2 := by simp only [t, l]; field_simp; ring
      dsimp only [K₁]; rw [hsq, Real.sqrt_sq (div_pos hdl0 hσ).le]; simp only [t, k₁]; field_simp
    have hbal := mul_integral_exp_balance (k₁ := k₁ σ) (div_pos hl0 hσ)
    simp only [Function.comp_def, hKt, mul_sub]; rw [← hbal]
    have hJ : J σ = ∫ u in (-t σ)..(t σ / k₁ σ),
        (Real.exp (-u ^ 2 / 2 - t σ * u) + Real.exp (t σ * u / k₁ σ - u ^ 2 / 2))⁻¹ := rfl
    rw [← hJ]; congr 1; field_simp
  have hk1_lim : Tendsto k₁ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
    (show k₁ 0 = 1 by simp only [k₁, hl0_val]; field_simp; ring) ▸
      ((hl_cont.continuousAt.div (continuousAt_const.sub hl_cont.continuousAt)
        (show d - l 0 ≠ 0 by rw [hl0_val]; linarith)).tendsto.mono_left nhdsWithin_le_nhds)
  have hk_lin := isBigO_div_pow_four (fun _ ↦ Real.pi * Λ ^ 2) (fun σ ↦ d ^ 3 * (d - l σ))
    (f := fun σ ↦ (Real.pi / 4) * (k₁ σ - 1) - Real.pi * Λ * (σ ^ 2 / d ^ 2)) continuous_const
    ((continuous_const.sub hl_cont).const_mul _)
    (ne_of_gt (by
      change 0 < d ^ 3 * (d - l 0); rw [hl0_val]; exact mul_pos (pow_pos hd 3) (by linarith)))
    (by
      filter_upwards [hl_mem] with σ hl
      have hdl_ne : d - l σ ≠ 0 := by linarith [hl.2]
      simp only [k₁]; rw [div_sub_one hdl_ne]; field_simp; simp only [l]; field_simp; ring)
  have hk_sq : (fun σ ↦ (k₁ σ - 1) ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4) :=
    isBigO_div_pow_four (fun _ ↦ (2 * Λ) ^ 2) (fun σ ↦ (d * (d - l σ)) ^ 2) continuous_const
      (((continuous_const.sub hl_cont).const_mul d).pow 2)
      (by dsimp; rw [hl0_val]; exact pow_ne_zero 2 (mul_ne_zero hd.ne' (by linarith))) (by
        filter_upwards [hl_mem] with σ hl
        have hdl_ne : d - l σ ≠ 0 := by linarith [hl.2]
        simp only [k₁]; rw [div_sub_one hdl_ne]; simp only [l]; field_simp; ring)
  have hbal_exp : (fun σ ↦ Asymptotics.balanceIntegral (k₁ σ) -
      (Real.pi / 2 + Real.pi * Λ * (σ ^ 2 / d ^ 2)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4) :=
    (((Asymptotics.isBigO_balanceIntegral_sub_linear_one.comp_tendsto hk1_lim).trans hk_sq).add
      hk_lin).congr' (Eventually.of_forall fun σ ↦ by simp only [Function.comp_def]; ring)
        EventuallyEq.rfl
  have ht2_exp := isBigO_div_pow_four (fun σ ↦ -(Real.pi ^ 3 * Λ * (d + 2 * l σ)))
    (fun σ ↦ 8 * d ^ 3 * (l σ) ^ 2)
    (f := fun σ ↦ (Real.pi ^ 3 / 16) / (t σ) ^ 2 - (Real.pi ^ 3 / 4) * (σ ^ 2 / d ^ 2))
    (((continuous_const.add (hl_cont.const_mul 2)).const_mul _).neg) ((hl_cont.pow 2).const_mul _)
    (by dsimp; rw [hl0_val]; positivity) (by
      filter_upwards [self_mem_nhdsWithin, hl_mem] with σ (hσ : 0 < σ) hl
      have hl_ne : l σ ≠ 0 := by linarith [hl.1]
      simp only [t]; field_simp; simp only [l]; field_simp; ring)
  have hB_exp : (fun σ ↦ B σ - (1 + (2 * Λ + Real.pi ^ 2 / 2) * (σ ^ 2 / d ^ 2)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4) :=
    (((htJ_pert.add hbal_exp).add ht2_exp).const_mul_left (2 / Real.pi)).congr'
      (Eventually.of_forall fun σ ↦ by
        simp only [B]; have : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; ring) EventuallyEq.rfl
  have hA1 := isBigO_div_pow_four (fun _ ↦ 2 * Λ ^ 2) (fun σ ↦ d ^ 3 * l σ)
    (f := fun σ ↦ d / (2 * l σ) - (1 + (-2 * Λ) * (σ ^ 2 / d ^ 2))) continuous_const
    (hl_cont.const_mul _) (by dsimp; rw [hl0_val]; positivity) (by
      filter_upwards [hl_mem] with σ hl
      have hl_ne : l σ ≠ 0 := by linarith [hl.1]
      field_simp; simp only [l]; field_simp; ring)
  have hA2 : (fun σ ↦ Real.exp ((Λ ^ 2 / 2) * (σ ^ 2 / d ^ 2)) -
      (1 + (Λ ^ 2 / 2) * (σ ^ 2 / d ^ 2))) =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(Λ ^ 2 / 2) ^ 2 / d ^ 4, ?_⟩
    have hsmall : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), |(Λ ^ 2 / 2) * (σ ^ 2 / d ^ 2)| ≤ 1 :=
      (((by fun_prop : Continuous fun σ ↦ |(Λ ^ 2 / 2) * (σ ^ 2 / d ^ 2)|).tendsto 0).mono_left
        nhdsWithin_le_nhds).eventually (by simpa using ge_mem_nhds zero_lt_one)
    filter_upwards [hsmall] with σ hx_le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← sub_sub]
    exact (Real.abs_exp_sub_one_sub_id_le hx_le).trans_eq (by ring)
  refine ((isBigO_mul_one_add_sq (isBigO_mul_one_add_sq hA1 hA2) hB_exp).const_mul_left
    (1 / Real.sqrt (p₁ * p₂))).congr' ?_ EventuallyEq.rfl
  filter_upwards [hI_decomp] with σ hdecomp
  rw [hdecomp, secondOrderWassersteinMatrix_apply_self, secondOrderCoeff_apply]
  simp only [p₁, p₂, Λ]; ring

end Papers.arxiv_2309_12997

end
