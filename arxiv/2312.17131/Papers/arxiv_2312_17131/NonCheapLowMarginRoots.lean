module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.NonCheapLowMarginThresholds
public import Papers.arxiv_2312_17131.NonCheapLowMarginHighGamma
public import Papers.arxiv_2312_17131.ReinsuranceGamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Low-`\gamma` Free-Boundary Roots and Unified Coordinate Inverse

This module formalizes the analytic root-existence, uniqueness, and coordinate-diffeomorphism
results for the low-intensity non-cheap reinsurance regime (`0 < \gamma < \gamma_1`,
`\eta < \mu < 2\eta`) of Kelbert, Moreno-Franco, and Pogorelov, *Optimal Risk Policies and Periodic
Dividend Strategies for an Insurance Company* (`arXiv:2312.17131v2`), under standard Lean axioms.

## Main declarations

* `lowMarginF6`, `lowMarginZeroGammaM`, `lowMarginBMax`, `lowMarginMCoeff`, `lowMarginBetaBar`,
  `lowMarginM2`, `lowMarginM2_spec`, `bUnderbarThreshold_spec`: monotonicity and asymptotic limit
  of `f_6(\beta)`, `C^1` strict monotonicity of `\bar{g}(\beta)` on `[0, \bar{\beta})`, the zero
  threshold `\underbar{b}`, and the unique root `M_2 \in [0, \underbar{b})` of `\eqref{e11}`
  together with `M_\gamma > M_2` and `\eqref{4}`.
* `c33Coeff`, `lowMarginZeroBarrierM`, `lowMarginZeroBarrierM_spec`: unique root `M_\gamma \in
  [0, \ln \alpha_\gamma)` of `\eqref{eqM1}` for `\gamma \in (0, \gamma_2]` and the unification
  identity `c_{3,3}(-M_\gamma) = c_{3,1}(-M_\gamma)`.
* `fBarInv`, `lowMarginF5`: `C^2` strict monotonicity and inverse `\bar{f}_\beta^{-1}` of the
  coordinate map `\bar{f}_\beta` on `[e^{-\beta}, \alpha_\gamma]`, and strict monotonicity of
  `f_5(y) = (\mu / \sigma^2) y \bar{f}'_\beta(y) < 1` on `[e^{-\beta}, \alpha_\gamma)`.

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: lines 642–650, 686–712,
  746–754 (`\eqref{e5.4}`, `\eqref{e5.6}`, `\eqref{c10}`–`\eqref{d1}`, `\eqref{eqM1}`), and
  Appendix `\ref{proof3}` (lines 1365–1383, 1463–1501, 1601–1616).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ContDiff

namespace Papers.arxiv_2312_17131

/-! ### Part 1: Properties of `f_6`, `\bar{g}`, `\underbar{b}`, and the Root `M_2` -/

/-- Auxiliary function `f_6(\beta) = e^{-\beta} g(e^{-\beta}) c_{3,1}(\beta) / c_{2,1}`
governing `\bar{g}` (`\eqref{e5.6}`) and the smooth-fit root `M_2` (`\eqref{e11}`). -/
def lowMarginF6 (δ σ μ η γ β : ℝ) : ℝ :=
  (Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) / c21Coeff δ σ μ η) *
    c31Coeff δ σ μ η γ β
/-- Definitional unfolding lemma for `lowMarginF6`. -/
theorem lowMarginF6_def : lowMarginF6 = fun δ σ μ η γ β ↦
    (Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) / c21Coeff δ σ μ η) *
      c31Coeff δ σ μ η γ β := by rfl
@[simp, grind =] theorem lowMarginF6_apply (δ σ μ η γ β : ℝ) : lowMarginF6 δ σ μ η γ β =
    (Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) / c21Coeff δ σ μ η) *
      c31Coeff δ σ μ η γ β := by rfl

/-- Optimal shift parameter `M_\gamma` (`\eqref{d1}`) at `M_2 = 0`. -/
def lowMarginZeroGammaM (δ σ μ η γ : ℝ) : ℝ :=
  (1 / (1 + δ * etaBar σ μ)) * Real.log ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ 0 - 1))
/-- Definitional unfolding lemma for `lowMarginZeroGammaM`. -/
theorem lowMarginZeroGammaM_def : lowMarginZeroGammaM = fun δ σ μ η γ ↦
    (1 / (1 + δ * etaBar σ μ)) *
      Real.log ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ 0 - 1)) := by rfl
@[simp, grind =] theorem lowMarginZeroGammaM_apply (δ σ μ η γ : ℝ) :
    lowMarginZeroGammaM δ σ μ η γ = (1 / (1 + δ * etaBar σ μ)) *
      Real.log ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ 0 - 1)) := by rfl

/-- Maximum admissible barrier `b_\gamma` (`\eqref{b_3}`) for `\gamma \in (\gamma_2, \gamma_1)`. -/
def lowMarginBMax (δ σ μ η γ : ℝ) : ℝ :=
  c21Coeff δ σ μ η * ((δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
      (Real.exp (lowMarginZeroGammaM δ σ μ η γ * (1 + δ * etaBar σ μ)) - 1) +
    lowMarginZeroGammaM δ σ μ η γ)
/-- Definitional unfolding lemma for `lowMarginBMax`. -/
theorem lowMarginBMax_def : lowMarginBMax = fun δ σ μ η γ ↦
    c21Coeff δ σ μ η * ((δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
        (Real.exp (lowMarginZeroGammaM δ σ μ η γ * (1 + δ * etaBar σ μ)) - 1) +
      lowMarginZeroGammaM δ σ μ η γ) := by rfl
@[simp, grind =] theorem lowMarginBMax_apply (δ σ μ η γ : ℝ) : lowMarginBMax δ σ μ η γ =
    c21Coeff δ σ μ η * ((δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
        (Real.exp (lowMarginZeroGammaM δ σ μ η γ * (1 + δ * etaBar σ μ)) - 1) +
      lowMarginZeroGammaM δ σ μ η γ) := by rfl

/-- Shift parameter `M_\gamma` (`\eqref{c10}`) as a function of `M_2`. -/
def lowMarginMCoeff (δ σ μ η γ M₂ : ℝ) : ℝ :=
  (1 / (1 + δ * etaBar σ μ)) *
    Real.log ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1)) + M₂
/-- Definitional unfolding lemma for `lowMarginMCoeff`. -/
theorem lowMarginMCoeff_def : lowMarginMCoeff = fun δ σ μ η γ M₂ ↦
    (1 / (1 + δ * etaBar σ μ)) *
      Real.log ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1)) + M₂ := by rfl
@[simp, grind =] theorem lowMarginMCoeff_apply (δ σ μ η γ M₂ : ℝ) :
    lowMarginMCoeff δ σ μ η γ M₂ = (1 / (1 + δ * etaBar σ μ)) *
      Real.log ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1)) + M₂ := by rfl
/-- Specialization `lowMarginMCoeff ... 0 = lowMarginZeroGammaM ...`. -/
theorem lowMarginMCoeff_zero (δ σ μ η γ : ℝ) :
    lowMarginMCoeff δ σ μ η γ 0 = lowMarginZeroGammaM δ σ μ η γ := by
  rw [lowMarginMCoeff_apply, lowMarginZeroGammaM_apply, add_zero]

/-- Expression of `\bar{g}(\beta)` (`\eqref{e5.6}`) in terms of `lowMarginF6`. -/
theorem gBarFunc_eq_lowMarginF6 (δ σ μ η γ β : ℝ) :
    gBarFunc δ σ μ η γ β = lowMarginF6 δ σ μ η γ β +
      Real.log ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ β - 1)) := by
  rw [gBarFunc_apply, lowMarginF6_apply]

private lemma uIcc_subset_Ioi_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.uIcc a b ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1

private lemma continuousOn_inv_sq_mul_gammaPdf {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) :
    ContinuousOn (fun y : ℝ ↦ 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)) (Set.Ioi 0) :=
  continuousOn_const.div ((continuousOn_pow 2).mul (continuousOn_reinsuranceGammaPdf δ σ μ γ))
    fun _ hy ↦ mul_ne_zero (pow_ne_zero 2 (Set.mem_Ioi.mp hy).ne')
      (reinsuranceGammaPdf_pos hδ hσ hμ hγ hy).ne'

private lemma exists_Ico_root_of_anti_val {f : ℝ → ℝ} {a b y : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (ha : y ≤ f a) (hb : f b < y) :
    ∃ x ∈ Set.Ico a b, f x = y := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hcont.neg
    (show -y ∈ Set.Icc (-f a) (-f b) from ⟨by linarith, by linarith⟩)
  have hval : f x = y := neg_inj.mp hfx
  exact ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 fun h ↦ by rw [h] at hval; linarith⟩, hval⟩

private lemma neg_on_Icc_of_hasDerivAt_neg_at_zero {g : ℝ → ℝ} {b : ℝ} (_hb : 0 ≤ b)
    (hcont : ContinuousOn g (Set.Icc 0 b)) (h0 : g 0 < 0)
    (hroot : ∀ x ∈ Set.Ioc 0 b, g x = 0 → ∃ d < 0, HasDerivAt g d x) :
    ∀ x ∈ Set.Icc 0 b, g x < 0 := by
  intro x hx; by_contra hge; push Not at hge
  set S : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 b ∧ 0 ≤ g t}
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hmem : sInf S ∈ S :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem ⟨x, hx, hge⟩ hS_bdd
  set xs := sInf S
  have hxs_pos : 0 < xs := lt_of_le_of_ne hmem.1.1 fun h ↦ by rw [← h] at hmem; linarith [hmem.2]
  have hxs_zero : g xs = 0 := by
    refine le_antisymm ?_ hmem.2
    by_contra hpos; push Not at hpos
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hmem.1.1
      (hcont.mono (Set.Icc_subset_Icc_right hmem.1.2)) ⟨h0.le, hpos.le⟩
    have ht_lt : t < xs := lt_of_le_of_ne ht.2 fun h ↦ by rw [h] at ht0; linarith
    exact (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans hmem.1.2⟩, ht0.ge⟩).not_gt ht_lt
  obtain ⟨d, hd_neg, hd_deriv⟩ := hroot xs ⟨hxs_pos, hmem.1.2⟩ hxs_zero
  have htend := hd_deriv.tendsto_slope_zero_left; rw [hxs_zero] at htend
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (htend (Iio_mem_nhds hd_neg)))
  set u := min (r / 2) (xs / 2); set s := xs - u
  have hu_pos : 0 < u := lt_min (half_pos hr_pos) (half_pos hxs_pos)
  have hs_pos : 0 < s := by dsimp only [s]; linarith [min_le_right (r / 2) (xs / 2)]
  have hs_lt : s < xs := sub_lt_self xs hu_pos; have hs_neg : s - xs < 0 := sub_neg.mpr hs_lt
  have hslope := hr (by
    rw [Real.dist_eq, sub_zero, abs_of_neg hs_neg]
    dsimp only [s]; linarith [min_le_left (r / 2) (xs / 2)]) hs_neg
  dsimp only at hslope; rw [add_sub_cancel, sub_zero, smul_eq_mul] at hslope
  have hgs_pos : 0 < g s := pos_of_mul_neg_right (Set.mem_Iio.mp hslope) (inv_lt_zero.mpr hs_neg).le
  exact (csInf_le hS_bdd ⟨⟨hs_pos.le, hs_lt.le.trans hmem.1.2⟩, hgs_pos.le⟩).not_gt hs_lt

/-- Strict positivity `1 < \alpha_\gamma` for `0 < \gamma < \gamma_1`. -/
theorem one_lt_alphaGamma_of_lt_gamma1Threshold {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ)
    (hγ1 : γ < gamma1Threshold δ σ μ η) : 1 < alphaGamma δ σ μ η γ := by
  obtain ⟨hf2_anti, _, hf2_lim, _, _, _, _, _, _⟩ := l4 hδ hσ hη hημ hμ2η
  set γ₁ := gamma1Threshold δ σ μ η; set γ' := (γ + γ₁) / 2
  have hγ'_mem : γ' ∈ Set.Ioo 0 γ₁ := ⟨by dsimp only [γ']; linarith, by dsimp only [γ']; linarith⟩
  have hlt := hf2_anti ⟨hγ, hγ1⟩ hγ'_mem (by dsimp only [γ']; linarith)
  have hle : 1 ≤ f2Func δ σ μ η γ' := le_of_tendsto hf2_lim (by
    filter_upwards [Ioo_mem_nhdsLT hγ'_mem.2,
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hγ'_mem.2)] with t ht _
    exact (hf2_anti hγ'_mem ⟨hγ'_mem.1.trans ht.1, ht.2⟩ ht.1).le)
  rw [← f2Func_apply]; linarith

private lemma gammaPdf_ratio_one_local {δ σ μ γ y : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (hy : 0 < y) :
    reinsuranceGammaPdf δ σ μ γ 1 / reinsuranceGammaPdf δ σ μ γ y =
      Real.exp (etaBar σ μ * γ * (y - 1)) / y ^ (etaBar σ μ * (δ + γ)) := by
  have := (Real.Gamma_pos_of_pos (zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ))).ne'
  have := (Real.rpow_pos_of_pos (reinsuranceGammaRate_pos hσ hμ hγ)
    (reinsuranceGammaShape δ σ μ γ)).ne'
  have := (Real.rpow_pos_of_pos hy (etaBar σ μ * (δ + γ))).ne'
  rw [reinsuranceGammaPdf_eq_of_pos zero_lt_one, reinsuranceGammaPdf_eq_of_pos hy, Real.one_rpow]
  rw [show Real.exp (-(γ * etaBar σ μ * 1)) =
      Real.exp (etaBar σ μ * γ * (y - 1)) * Real.exp (-(γ * etaBar σ μ * y)) by
    rw [← Real.exp_add]; congr 1; ring]; field_simp

/-- Exact identity `f_6(0) = (1 + \delta \bar{\eta}) f_3(\gamma) / f_4(\gamma)`. -/
theorem lowMarginF6_zero_eq {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) :
    lowMarginF6 δ σ μ η γ 0 =
      (1 + δ * etaBar σ μ) * (f3Func δ σ μ η γ / f4Func σ μ η γ) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have hα := alphaGamma_pos hδ hσ hη hμ2η hγ; have hgα := reinsuranceGammaPdf_pos hδ hσ hμ hγ hα
  have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  have hexp_s : ∀ y : ℝ, Real.exp (etaBar σ μ * γ * (y - 1)) =
      Real.exp (-etaBar σ μ * γ) * Real.exp (etaBar σ μ * γ * y) := fun y ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hratio_α : reinsuranceGammaPdf δ σ μ γ 1 /
      (alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) =
      Real.exp (-etaBar σ μ * γ) * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) /
        (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1) := by
    rw [mul_comm (alphaGamma δ σ μ η γ), ← div_div, gammaPdf_ratio_one_local hδ hσ hμ hγ hα,
      hexp_s, div_div, mul_comm (_ ^ _), f2Func_apply, Real.rpow_add hα, Real.rpow_one,
      mul_comm (alphaGamma δ σ μ η γ)]
  have hint_eq : reinsuranceGammaPdf δ σ μ γ 1 * lowMarginHFunc δ σ μ γ 0 (alphaGamma δ σ μ η γ) =
      Real.exp (-etaBar σ μ * γ) * ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ),
        Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2) := by
    rw [lowMarginHFunc_apply, neg_zero, Real.exp_zero, f2Func_apply,
      ← intervalIntegral.integral_const_mul]
    conv_rhs => rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (E := ℝ) fun y hy ↦ ?_
    have hy_pos : 0 < y := (uIcc_subset_Ioi_pos zero_lt_one hα) hy
    rw [show reinsuranceGammaPdf δ σ μ γ 1 * (1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)) =
        (reinsuranceGammaPdf δ σ μ γ 1 / reinsuranceGammaPdf δ σ μ γ y) / y ^ 2 by ring,
      gammaPdf_ratio_one_local hδ hσ hμ hγ hy_pos, hexp_s, div_div, mul_comm (y ^ _),
      ← Real.rpow_two, ← Real.rpow_add hy_pos, add_comm 2]; ring
  rw [lowMarginF6_apply, neg_zero, Real.exp_zero, one_mul, c31Coeff_apply, c21Coeff_apply,
    f4Func_apply, f3Func_apply,
    show (reinsuranceGammaPdf δ σ μ γ 1 / (etaBar σ μ * (μ - η) / (1 + δ * etaBar σ μ))) *
        (σ ^ 2 / (μ * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
          etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ 0 (alphaGamma δ σ μ η γ)) =
      (1 + δ * etaBar σ μ) * ((σ ^ 2 / (μ * etaBar σ μ * (μ - η))) *
          (reinsuranceGammaPdf δ σ μ γ 1 /
            (alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ))) +
        reinsuranceGammaPdf δ σ μ γ 1 * lowMarginHFunc δ σ μ γ 0 (alphaGamma δ σ μ η γ)) by
      field_simp, hratio_α, hint_eq, show Real.exp (-etaBar σ μ * γ) =
      (Real.exp (etaBar σ μ * γ))⁻¹ by rw [← Real.exp_neg]; ring_nf]
  field_simp

/-- Lower bound `1 + \delta \bar{\eta} < f_6(0)` under condition `\eqref{e12}`. -/
theorem one_add_delta_etaBar_lt_lowMarginF6_zero {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ)
    (hE12 : holdsE12 δ σ μ η γ) : 1 + δ * etaBar σ μ < lowMarginF6 δ σ μ η γ 0 := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  have hf4 : 0 < f4Func σ μ η γ := by rw [f4Func_apply]; have := sub_pos.mpr hημ; positivity
  rw [lowMarginF6_zero_eq hδ hσ hη hημ hμ2η hγ]
  exact lt_mul_of_one_lt_right h1δ
    ((one_lt_div hf4).mpr ((holdsE12_iff_f4_lt_f3 _ _ _ _ _).mp hE12))

/-- Matching identity `(1 + \delta \bar{\eta})(1 + b_\gamma / c_{2,1}) = \bar{g}(0)` when
`1 < f_6(0)` (`\eqref{b_3}` and `\eqref{d1}`). -/
theorem gBar_zero_eq_lowMarginBMax {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hf6 : 1 < lowMarginF6 δ σ μ η γ 0) :
    (1 + δ * etaBar σ μ) * (1 + lowMarginBMax δ σ μ η γ / c21Coeff δ σ μ η) =
      gBarFunc δ σ μ η γ 0 := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have hc21 := c21Coeff_pos hδ hσ hη hημ
  have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  have harg : 0 < (1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ 0 - 1) :=
    mul_pos (one_div_pos.mpr (mul_pos hδ hηb)) (sub_pos.mpr hf6)
  have hexp : Real.exp (lowMarginZeroGammaM δ σ μ η γ * (1 + δ * etaBar σ μ)) =
      (1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ 0 - 1) := by
    rw [lowMarginZeroGammaM_apply, show (1 / (1 + δ * etaBar σ μ)) * Real.log _ *
      (1 + δ * etaBar σ μ) = Real.log ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ 0 - 1)) by
        field_simp, Real.exp_log harg]
  rw [lowMarginBMax_apply, mul_div_cancel_left₀ _ hc21.ne', hexp, lowMarginZeroGammaM_apply,
    gBarFunc_eq_lowMarginF6]
  field_simp; ring

/-- Positivity of `lowMarginZeroGammaM` and `lowMarginBMax` under `\eqref{e12}`. -/
theorem lowMarginZeroGammaM_pos_and_lowMarginBMax_pos {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ)
    (hE12 : holdsE12 δ σ μ η γ) :
    0 < lowMarginZeroGammaM δ σ μ η γ ∧ 0 < lowMarginBMax δ σ μ η γ := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have hc21 := c21Coeff_pos hδ hσ hη hημ
  have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  have hf6 := one_add_delta_etaBar_lt_lowMarginF6_zero hδ hσ hη hημ hμ2η hγ hE12
  have harg : 1 < (1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ 0 - 1) := by
    rw [one_div_mul_eq_div, lt_div_iff₀ (mul_pos hδ hηb)]; linarith
  have hM : 0 < lowMarginZeroGammaM δ σ μ η γ := by
    rw [lowMarginZeroGammaM_apply]; exact mul_pos (one_div_pos.mpr h1δ) (Real.log_pos harg)
  have hexp := Real.one_lt_exp_iff.mpr (mul_pos hM h1δ)
  rw [lowMarginBMax_apply]
  exact ⟨hM, mul_pos hc21 (add_pos (mul_pos (div_pos (mul_pos hδ hηb) h1δ) (sub_pos.mpr hexp)) hM)⟩

/-- Strict positivity of `lowMarginF6` whenever `e^{-\beta} \le \alpha_\gamma`. -/
theorem lowMarginF6_pos {δ σ μ η γ β : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hβ : Real.exp (-β) ≤ alphaGamma δ σ μ η γ) :
    0 < lowMarginF6 δ σ μ η γ β := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have hα := alphaGamma_pos hδ hσ hη hμ2η hγ; have hc21 := c21Coeff_pos hδ hσ hη hημ
  have hpdf_β := reinsuranceGammaPdf_pos hδ hσ hμ hγ (Real.exp_pos (-β))
  have hpdf_α := reinsuranceGammaPdf_pos hδ hσ hμ hγ hα
  have hH_nn : 0 ≤ lowMarginHFunc δ σ μ γ β (alphaGamma δ σ μ η γ) := by
    rw [lowMarginHFunc_apply]
    exact intervalIntegral.integral_nonneg hβ fun y hy ↦ div_nonneg zero_le_one (mul_nonneg
      (sq_nonneg y) (reinsuranceGammaPdf_pos hδ hσ hμ hγ ((Real.exp_pos (-β)).trans_le hy.1)).le)
  have hc31 : 0 < c31Coeff δ σ μ η γ β := by
    rw [c31Coeff_apply]
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (mul_pos hηb hsub).le hH_nn)
  rw [lowMarginF6_apply]; positivity

/-- First derivative of `lowMarginF6` on `\mathbb{R}`. -/
theorem hasDerivAt_lowMarginF6 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β : ℝ) :
    HasDerivAt (lowMarginF6 δ σ μ η γ)
      (etaBar σ μ * (μ - η) / c21Coeff δ σ μ η -
        (etaBar σ μ * (δ + γ) + 1 - etaBar σ μ * γ * Real.exp (-β)) *
          lowMarginF6 δ σ μ η γ β) β := by
  have hμ := hη.trans hημ; have hc21 := c21Coeff_pos hδ hσ hη hημ
  have hexp_pos : 0 < Real.exp (-β) := Real.exp_pos (-β)
  have hpdf_pos := reinsuranceGammaPdf_pos hδ hσ hμ hγ hexp_pos
  have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-β)) β := by
    simpa using (hasDerivAt_id' β).neg.exp
  have hp_c := (deriv_mul_reinsuranceGammaPdf δ σ μ γ hexp_pos).comp β hexp_d
  have hprod := (hp_c.div_const (c21Coeff δ σ μ η)).mul (hasDerivAt_c31Coeff hδ hσ hη hημ hμ2η hγ β)
  refine (hprod.congr_of_eventuallyEq (.of_forall fun t ↦ by
    dsimp only [Pi.mul_apply, Function.comp_def]; rw [lowMarginF6_apply])).congr_deriv ?_
  dsimp only [Function.comp_def]
  rw [lowMarginF6_apply, show Real.exp β = (Real.exp (-β))⁻¹ by rw [Real.exp_neg, inv_inv]]
  field_simp; ring

/-- Factored first derivative of `lowMarginF6` for `\beta \ge 0`. -/
theorem hasDerivAt_lowMarginF6_of_nonneg {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivAt (lowMarginF6 δ σ μ η γ)
      ((etaBar σ μ * (δ + γ) + 1 - etaBar σ μ * γ * Real.exp (-β)) *
        ((etaBar σ μ * (μ - η)) /
            (c21Coeff δ σ μ η * (etaBar σ μ * (δ + γ) + 1 - etaBar σ μ * γ * Real.exp (-β))) -
          lowMarginF6 δ σ μ η γ β)) β := by
  have hηb := etaBar_pos hσ (hη.trans hημ)
  have hf7_pos : 0 < etaBar σ μ * (δ + γ) + 1 - etaBar σ μ * γ * Real.exp (-β) := by
    have := mul_le_of_le_one_right (mul_pos hηb hγ).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ))
    linarith [mul_pos hηb hδ]
  exact (hasDerivAt_lowMarginF6 hδ hσ hη hημ hμ2η hγ β).congr_deriv (by field_simp)

/-- Second derivative of `lowMarginF6` on `\mathbb{R}`. -/
theorem hasDerivAt_deriv_lowMarginF6 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β : ℝ) :
    HasDerivAt (deriv (lowMarginF6 δ σ μ η γ))
      (-(etaBar σ μ * γ * Real.exp (-β)) * lowMarginF6 δ σ μ η γ β -
        (etaBar σ μ * (δ + γ) + 1 - etaBar σ μ * γ * Real.exp (-β)) *
          deriv (lowMarginF6 δ σ μ η γ) β) β := by
  have h1 : HasDerivAt (fun t : ℝ ↦ etaBar σ μ * (δ + γ) + 1 - etaBar σ μ * γ * Real.exp (-t))
      (etaBar σ μ * γ * Real.exp (-β)) β :=
    (((hasDerivAt_id' β).neg.exp.const_mul (etaBar σ μ * γ)).const_sub _).congr_deriv
      (by dsimp only [Pi.neg_apply]; ring)
  have h2 := hasDerivAt_lowMarginF6 hδ hσ hη hημ hμ2η hγ β
  refine (((hasDerivAt_const β (etaBar σ μ * (μ - η) / c21Coeff δ σ μ η)).sub
    (h1.mul h2)).congr_of_eventuallyEq (.of_forall fun t ↦
      (hasDerivAt_lowMarginF6 hδ hσ hη hημ hμ2η hγ t).deriv)).congr_deriv ?_
  rw [h2.deriv]; ring

/-- Explicit second-derivative formula for `lowMarginF6`. -/
theorem deriv2_lowMarginF6 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β : ℝ) :
    deriv (deriv (lowMarginF6 δ σ μ η γ)) β =
      -(etaBar σ μ * γ * Real.exp (-β)) * lowMarginF6 δ σ μ η γ β -
        (etaBar σ μ * (δ + γ) + 1 - etaBar σ μ * γ * Real.exp (-β)) *
          deriv (lowMarginF6 δ σ μ η γ) β :=
  (hasDerivAt_deriv_lowMarginF6 hδ hσ hη hημ hμ2η hγ β).deriv

/-- Strict negativity of `deriv (lowMarginF6 δ σ μ η γ)` on `[0, \infty)` when `\alpha_\gamma \ge 1`
and `\eqref{e12}` holds. -/
theorem deriv_lowMarginF6_neg {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hα : 1 ≤ alphaGamma δ σ μ η γ)
    (hE12 : holdsE12 δ σ μ η γ) {β : ℝ} (hβ : 0 ≤ β) :
    deriv (lowMarginF6 δ σ μ η γ) β < 0 := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  have hf6_0 := one_add_delta_etaBar_lt_lowMarginF6_zero hδ hσ hη hημ hμ2η hγ hE12
  have h0_neg : deriv (lowMarginF6 δ σ μ η γ) 0 < 0 := by
    have hsub : 0 < μ - η := sub_pos.mpr hημ
    rw [(hasDerivAt_lowMarginF6 hδ hσ hη hημ hμ2η hγ 0).deriv, neg_zero, Real.exp_zero, mul_one,
      c21Coeff_apply,
      show etaBar σ μ * (μ - η) / (etaBar σ μ * (μ - η) / (1 + δ * etaBar σ μ)) =
        1 + δ * etaBar σ μ by field_simp,
      show etaBar σ μ * (δ + γ) + 1 - etaBar σ μ * γ = 1 + δ * etaBar σ μ by ring]
    have := mul_pos hδ hηb; nlinarith
  have hcont : Continuous (deriv (lowMarginF6 δ σ μ η γ)) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_deriv_lowMarginF6 hδ hσ hη hημ hμ2η hγ t).continuousAt
  refine neg_on_Icc_of_hasDerivAt_neg_at_zero hβ hcont.continuousOn h0_neg (fun βs hβs hzero ↦ ?_)
    β ⟨hβ, le_rfl⟩
  have hβs_f6 := lowMarginF6_pos hδ hσ hη hημ hμ2η hγ
    ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβs.1.le)).trans hα)
  have hd2_neg : deriv (deriv (lowMarginF6 δ σ μ η γ)) βs < 0 := by
    rw [deriv2_lowMarginF6 hδ hσ hη hημ hμ2η hγ βs, hzero, mul_zero, sub_zero]
    have := mul_pos (mul_pos hηb hγ) (Real.exp_pos (-βs)); nlinarith
  exact ⟨_, hd2_neg, (hasDerivAt_deriv_lowMarginF6 hδ hσ hη hημ hμ2η hγ βs).congr_deriv
    (deriv2_lowMarginF6 hδ hσ hη hημ hμ2η hγ βs).symm⟩

/-- Strict anti-monotonicity of `lowMarginF6` on `[0, \infty)` when `\alpha_\gamma \ge 1` and
`\eqref{e12}` holds. -/
theorem strictAntiOn_lowMarginF6 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hα : 1 ≤ alphaGamma δ σ μ η γ)
    (hE12 : holdsE12 δ σ μ η γ) : StrictAntiOn (lowMarginF6 δ σ μ η γ) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (fun β _ ↦
    (hasDerivAt_lowMarginF6 hδ hσ hη hημ hμ2η hγ β).continuousAt.continuousWithinAt)
    fun β hβ ↦ deriv_lowMarginF6_neg hδ hσ hη hημ hμ2η hγ hα hE12 (interior_subset hβ)

/-- Asymptotic limit `\lim_{\beta \to \infty} f_6(\beta) = (1 + \delta \bar{\eta}) /
(\bar{\eta}(\delta + \gamma) + 1) < 1`, proved without L'H\^opital's rule by splitting
`H_\beta(\alpha_\gamma) = \int_{e^{-\beta}}^\varepsilon + \int_\varepsilon^{\alpha_\gamma}`. -/
theorem tendsto_lowMarginF6_atTop {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) :
    Tendsto (lowMarginF6 δ σ μ η γ) atTop
      (𝓝 ((1 + δ * etaBar σ μ) / (etaBar σ μ * (δ + γ) + 1))) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have hα := alphaGamma_pos hδ hσ hη hμ2η hγ
  set α := alphaGamma δ σ μ η γ; set p := etaBar σ μ * (δ + γ); set r := γ * etaBar σ μ
  set K := (reinsuranceGammaRate σ μ γ) ^ (reinsuranceGammaShape δ σ μ γ) /
      Real.Gamma (reinsuranceGammaShape δ σ μ γ)
  have hp1_pos : 0 < p + 1 := by positivity
  have hr_pos : 0 < r := mul_pos hγ hηb
  have hK_pos : 0 < K := div_pos (Real.rpow_pos_of_pos (reinsuranceGammaRate_pos hσ hμ hγ) _)
    (Real.Gamma_pos_of_pos (zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ)))
  have hratio_c21 : etaBar σ μ * (μ - η) / c21Coeff δ σ μ η = 1 + δ * etaBar σ μ := by
    rw [c21Coeff_apply]; field_simp
  have hg_form : ∀ y > 0, y * reinsuranceGammaPdf δ σ μ γ y =
      K * y ^ (p + 1) * Real.exp (-r * y) := fun y hy ↦ by
    dsimp only [p, r, K]; rw [reinsuranceGammaPdf_eq_of_pos hy, Real.rpow_add hy, Real.rpow_one]
    ring
  have htail_zero : Tendsto (fun β : ℝ ↦ Real.exp (-β) *
      reinsuranceGammaPdf δ σ μ γ (Real.exp (-β))) atTop (𝓝 0) := by
    rw [show (fun β : ℝ ↦ Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β))) =
        fun β : ℝ ↦ K * Real.exp (-(p + 1) * β) * Real.exp (-r * Real.exp (-β)) by
      ext β; rw [hg_form _ (Real.exp_pos (-β)), ← Real.exp_mul]; congr 2; ring]
    simpa using ((tendsto_const_nhds (x := K)).mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id))).mul
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := -r)).mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)))
  have hcont_inv := continuousOn_inv_sq_mul_gammaPdf hδ hσ hμ hγ
  rw [Metric.tendsto_nhds]; intro ε hε
  set L := (1 + δ * etaBar σ μ) / (p + 1)
  have h1δ_pos : 0 < 1 + δ * etaBar σ μ := by positivity
  have hL_pos : 0 < L := div_pos h1δ_pos hp1_pos
  have hexp_lim : Tendsto (fun u : ℝ ↦ Real.exp (r * u) - 1) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : ContinuousAt (fun u : ℝ ↦ Real.exp (r * u) - 1) 0).tendsto
  obtain ⟨d, hd_pos, hd⟩ := Metric.eventually_nhds_iff.mp
    (hexp_lim (Metric.ball_mem_nhds 0 (show (0 : ℝ) < ε / (2 * L) by positivity)))
  set u₀ := min (d / 2) (α / 2); have hu₀_pos : 0 < u₀ := lt_min (half_pos hd_pos) (half_pos hα)
  have hru₀ : Real.exp (r * u₀) - 1 < ε / (2 * L) := by
    have h2 := hd (by rw [Real.dist_eq, sub_zero, abs_of_pos hu₀_pos]
                      exact (min_le_left _ _).trans_lt (half_lt_self hd_pos))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h2; exact (le_abs_self _).trans_lt h2
  set C := (σ ^ 2 / (μ * α * reinsuranceGammaPdf δ σ μ γ α) + etaBar σ μ * (μ - η) *
      ∫ y in u₀..α, 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)) / c21Coeff δ σ μ η
  have hterm1 : ∀ᶠ β in atTop,
      |Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) * C| < ε / 2 :=
    (Metric.tendsto_nhds.mp (by simpa only [zero_mul] using htail_zero.mul_const C) (ε / 2)
      (half_pos hε)).mono fun _ h ↦ by rwa [Real.dist_eq, sub_zero] at h
  have hterm2 : ∀ᶠ β in atTop, L * (Real.exp (-β) / u₀) ^ (p + 1) < ε / 2 := by
    have hpow : Tendsto (fun β : ℝ ↦ L * (Real.exp (-β) / u₀) ^ (p + 1)) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hp1_pos.ne'] using ((Real.continuousAt_rpow_const 0 (p + 1)
        (Or.inr hp1_pos.le)).tendsto.comp (by simpa using
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const u₀)).const_mul L
    exact hpow (Iio_mem_nhds (half_pos hε))
  have hsmall : ∀ᶠ β in atTop, Real.exp (-β) ≤ u₀ :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) (Iic_mem_nhds hu₀_pos)
  filter_upwards [hterm1, hterm2, hsmall] with β hβ1 hβ2 hβu₀
  set y₀ := Real.exp (-β); have hy₀_pos : 0 < y₀ := Real.exp_pos (-β)
  have hint1 : IntervalIntegrable (fun y ↦ 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
      volume y₀ u₀ := (hcont_inv.mono (uIcc_subset_Ioi_pos hy₀_pos hu₀_pos)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun y ↦ 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
      volume u₀ α := (hcont_inv.mono (uIcc_subset_Ioi_pos hu₀_pos hα)).intervalIntegrable
  have hf6_eq : lowMarginF6 δ σ μ η γ β = y₀ * reinsuranceGammaPdf δ σ μ γ y₀ * C +
      (1 + δ * etaBar σ μ) * (y₀ * reinsuranceGammaPdf δ σ μ γ y₀ *
        ∫ y in y₀..u₀, 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)) := by
    rw [lowMarginF6_apply, c31Coeff_apply, lowMarginHFunc_apply,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    dsimp only [C, y₀, α]; rw [← hratio_c21]; ring
  set M₁ := (1 - (y₀ / u₀) ^ (p + 1)) / (p + 1)
  have hint_rpow : y₀ ^ (p + 1) * ∫ y in y₀..u₀, y ^ (-(p + 2)) = M₁ := by
    have hnot : (0 : ℝ) ∉ Set.uIcc y₀ u₀ := fun h0 ↦ by
      rw [Set.uIcc_of_le hβu₀] at h0; linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨by linarith, hnot⟩), show -(p + 2) + 1 = -(p + 1) by ring,
      Real.rpow_neg hy₀_pos.le, Real.rpow_neg hu₀_pos.le]
    dsimp only [M₁]; rw [Real.div_rpow hy₀_pos.le hu₀_pos.le]
    field_simp [(Real.rpow_pos_of_pos hy₀_pos _).ne', (Real.rpow_pos_of_pos hu₀_pos _).ne']; ring
  have hker_eq : ∀ y ∈ Set.Icc y₀ u₀,
      y₀ * reinsuranceGammaPdf δ σ μ γ y₀ * (1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)) =
        Real.exp (r * (y - y₀)) * (y₀ ^ (p + 1) * y ^ (-(p + 2))) := fun y hy ↦ by
    have hy_pos : 0 < y := hy₀_pos.trans_le hy.1
    rw [hg_form y₀ hy₀_pos, reinsuranceGammaPdf_eq_of_pos hy_pos]
    calc K * y₀ ^ (p + 1) * Real.exp (-r * y₀) *
          (1 / (y ^ 2 * (K * y ^ p * Real.exp (-(γ * etaBar σ μ * y)))))
        = (K / K) * (Real.exp (-r * y₀) / Real.exp (-(γ * etaBar σ μ * y))) *
            (y₀ ^ (p + 1) * (y ^ 2 * y ^ p)⁻¹) := by dsimp only [p]; ring
      _ = Real.exp (r * (y - y₀)) * (y₀ ^ (p + 1) * y ^ (-(p + 2))) := by
        rw [div_self hK_pos.ne', one_mul, ← Real.exp_sub, ← Real.rpow_two, ← Real.rpow_add hy_pos,
          add_comm 2, Real.rpow_neg hy_pos.le]
        congr 2; dsimp only [r]; ring
  have hint_rpow_int : IntervalIntegrable (fun y : ℝ ↦ y₀ ^ (p + 1) * y ^ (-(p + 2)))
      volume y₀ u₀ := ((continuousOn_id.rpow_const fun y hy ↦ Or.inl
    (hy₀_pos.trans_le (Set.uIcc_of_le hβu₀ ▸ hy).1).ne').const_mul _).intervalIntegrable
  set J := y₀ * reinsuranceGammaPdf δ σ μ γ y₀ *
      ∫ y in y₀..u₀, 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)
  have hmain_low : M₁ ≤ J := by
    dsimp only [J]
    rw [← intervalIntegral.integral_const_mul, ← hint_rpow, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hβu₀ hint_rpow_int (hint1.const_mul _) fun y hy ↦ by
      rw [hker_eq y hy]; have := hy₀_pos.trans_le hy.1
      exact le_mul_of_one_le_left (by positivity)
        (Real.one_le_exp_iff.mpr (mul_nonneg hr_pos.le (sub_nonneg.mpr hy.1)))
  have hmain_high : J ≤ Real.exp (r * u₀) * M₁ := by
    dsimp only [J]
    rw [← intervalIntegral.integral_const_mul, ← hint_rpow, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hβu₀ (hint1.const_mul _)
      (hint_rpow_int.const_mul _) fun y hy ↦ by
      rw [hker_eq y hy]; have := hy₀_pos.trans_le hy.1
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [hy.2, hy₀_pos]) hr_pos.le)) (by positivity)
  set I₂ := (1 + δ * etaBar σ μ) * J
  have hL_low : L * (1 - (y₀ / u₀) ^ (p + 1)) ≤ I₂ :=
    (mul_le_mul_of_nonneg_left hmain_low h1δ_pos.le).trans_eq' (by dsimp only [L, M₁]; ring)
  have hM₁_le : M₁ ≤ 1 / (p + 1) := div_le_div_of_nonneg_right
    (sub_le_self 1 (Real.rpow_nonneg (div_nonneg hy₀_pos.le hu₀_pos.le) _)) hp1_pos.le
  have hL_high : I₂ ≤ Real.exp (r * u₀) * L :=
    (mul_le_mul_of_nonneg_left (hmain_high.trans (mul_le_mul_of_nonneg_left hM₁_le
      (Real.exp_pos _).le)) h1δ_pos.le).trans_eq (by dsimp only [L]; ring)
  have hB : |I₂ - L| < ε / 2 := by
    rw [abs_lt]; constructor <;> linarith [(mul_lt_mul_of_pos_right hru₀ hL_pos).trans_eq
      (by field_simp : (ε / (2 * L)) * L = ε / 2)]
  rw [Real.dist_eq, hf6_eq, add_sub_assoc]; exact (abs_add_le _ _).trans_lt (by linarith)

/-- Eventually `lowMarginF6 δ σ μ η γ β < 1` as `\beta \to \infty`. -/
theorem eventually_lowMarginF6_lt_one_atTop {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) :
    ∀ᶠ β in atTop, lowMarginF6 δ σ μ η γ β < 1 := by
  have hηb := etaBar_pos hσ (hη.trans hημ)
  have hlt : (1 + δ * etaBar σ μ) / (etaBar σ μ * (δ + γ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [mul_pos hηb hγ]
  exact (tendsto_lowMarginF6_atTop hδ hσ hη hημ hμ2η hγ) (Iio_mem_nhds hlt)

/-- Unique threshold `\bar{\beta} > 0` where `f_6(\bar{\beta}) = 1`. -/
def lowMarginBetaBar (δ σ μ η γ : ℝ) : ℝ :=
  Classical.epsilon (fun β : ℝ ↦ 0 < β ∧ lowMarginF6 δ σ μ η γ β = 1)
/-- Definitional unfolding lemma for `lowMarginBetaBar`. -/
theorem lowMarginBetaBar_def : lowMarginBetaBar = fun δ σ μ η γ ↦
    Classical.epsilon (fun β : ℝ ↦ 0 < β ∧ lowMarginF6 δ σ μ η γ β = 1) := by rfl

/-- Specification of `lowMarginBetaBar`: `\bar{\beta} > 0` is the unique nonnegative root of
`f_6(\beta) = 1`, with `1 < f_6(\beta)` on `[0, \bar{\beta})`. -/
theorem lowMarginBetaBar_spec {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hα : 1 ≤ alphaGamma δ σ μ η γ)
    (hE12 : holdsE12 δ σ μ η γ) :
    let βBar := lowMarginBetaBar δ σ μ η γ
    0 < βBar ∧ lowMarginF6 δ σ μ η γ βBar = 1 ∧
      (∀ β ≥ 0, lowMarginF6 δ σ μ η γ β = 1 → β = βBar) ∧
      (∀ β ∈ Set.Ico 0 βBar, 1 < lowMarginF6 δ σ μ η γ β) := by
  dsimp only; have hηb := etaBar_pos hσ (hη.trans hημ)
  have hf6_0 : 1 < lowMarginF6 δ σ μ η γ 0 := lt_trans (by linarith [mul_pos hδ hηb])
    (one_add_delta_etaBar_lt_lowMarginF6_zero hδ hσ hη hημ hμ2η hγ hE12)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_lowMarginF6_lt_one_atTop hδ hσ hη hημ hμ2η hγ)
  have hcont : ContinuousOn (lowMarginF6 δ σ μ η γ) (Set.Icc 0 (max B 1)) :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_lowMarginF6 hδ hσ hη hημ hμ2η hγ t).continuousAt).continuousOn
  obtain ⟨β₀, hβ₀_mem, hβ₀_val⟩ := exists_Ico_root_of_anti_val
    (zero_lt_one.trans_le (le_max_right B 1)) hcont hf6_0.le (hB _ (le_max_left B 1))
  have hspec := Classical.epsilon_spec (p := fun β : ℝ ↦ 0 < β ∧ lowMarginF6 δ σ μ η γ β = 1)
    ⟨β₀, lt_of_le_of_ne hβ₀_mem.1 fun h ↦ by rw [← h] at hβ₀_val; linarith, hβ₀_val⟩
  have hanti := strictAntiOn_lowMarginF6 hδ hσ hη hημ hμ2η hγ hα hE12
  exact ⟨hspec.1, hspec.2, fun β hβ heq ↦ hanti.injOn hβ hspec.1.le (heq.trans hspec.2.symm),
    fun β hβ ↦ hspec.2 ▸ hanti hβ.1 hspec.1.le hβ.2⟩

private lemma hasDerivAt_gBarFunc_of_one_lt {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β : ℝ}
    (hf6 : 1 < lowMarginF6 δ σ μ η γ β) :
    HasDerivAt (gBarFunc δ σ μ η γ)
      (deriv (lowMarginF6 δ σ μ η γ) β * (1 + 1 / (lowMarginF6 δ σ μ η γ β - 1))) β := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have hf6_pos := sub_pos.mpr hf6
  have hf6_d := hasDerivAt_lowMarginF6 hδ hσ hη hημ hμ2η hγ β
  refine ((hf6_d.add (((hf6_d.sub_const 1).const_mul (1 / (δ * etaBar σ μ))).log
    (mul_pos (one_div_pos.mpr (mul_pos hδ hηb)) hf6_pos).ne')).congr_of_eventuallyEq
      (.of_forall fun t ↦ gBarFunc_eq_lowMarginF6 δ σ μ η γ t)).congr_deriv ?_
  rw [hf6_d.deriv]; field_simp

/-- First derivative of `\bar{g}` (`\eqref{e5.6}`) on `[0, \bar{\beta})`. -/
theorem hasDerivAt_gBarFunc {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hα : 1 ≤ alphaGamma δ σ μ η γ)
    (hE12 : holdsE12 δ σ μ η γ) {β : ℝ} (hβ : β ∈ Set.Ico 0 (lowMarginBetaBar δ σ μ η γ)) :
    HasDerivAt (gBarFunc δ σ μ η γ)
      (deriv (lowMarginF6 δ σ μ η γ) β * (1 + 1 / (lowMarginF6 δ σ μ η γ β - 1))) β :=
  hasDerivAt_gBarFunc_of_one_lt hδ hσ hη hημ hμ2η hγ
    ((lowMarginBetaBar_spec hδ hσ hη hημ hμ2η hγ hα hE12).2.2.2 β hβ)

/-- `C^1` regularity, strict negativity of derivative, strict anti-monotonicity, and blow-up at
`\bar{\beta}-` for `\bar{g}` (`\eqref{e5.6}`) on `[0, \bar{\beta})`. -/
theorem gBarFunc_properties_on_Ico {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hα : 1 ≤ alphaGamma δ σ μ η γ)
    (hE12 : holdsE12 δ σ μ η γ) :
    let βBar := lowMarginBetaBar δ σ μ η γ
    ContDiffOn ℝ 1 (gBarFunc δ σ μ η γ) (Set.Ico 0 βBar) ∧
      (∀ β ∈ Set.Ico 0 βBar, deriv (gBarFunc δ σ μ η γ) β < 0) ∧
      StrictAntiOn (gBarFunc δ σ μ η γ) (Set.Ico 0 βBar) ∧
      Tendsto (gBarFunc δ σ μ η γ) (𝓝[<] βBar) atBot := by
  dsimp only; have hηb := etaBar_pos hσ (hη.trans hημ)
  obtain ⟨hβBar_pos, hβBar_eq, _, hf6_gt1⟩ := lowMarginBetaBar_spec hδ hσ hη hημ hμ2η hγ hα hE12
  set βBar := lowMarginBetaBar δ σ μ η γ
  have hf6_cont : Continuous (lowMarginF6 δ σ μ η γ) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_lowMarginF6 hδ hσ hη hημ hμ2η hγ t).continuousAt
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp
    (hf6_cont.continuousAt (Ioi_mem_nhds (hf6_gt1 0 ⟨le_rfl, hβBar_pos⟩)))
  set a := -r₀ / 2; have ha_neg : a < 0 := by dsimp only [a]; linarith
  have hf6_open : ∀ β ∈ Set.Ioo a βBar, 1 < lowMarginF6 δ σ μ η γ β := fun β hβ ↦ by
    rcases le_or_gt 0 β with h0 | hneg
    · exact hf6_gt1 β ⟨h0, hβ.2⟩
    · refine hr₀ ?_; rw [Real.dist_eq, sub_zero, abs_of_neg hneg]
      dsimp only [a] at hβ; linarith [hβ.1]
  have hg_d : ∀ β ∈ Set.Ioo a βBar, HasDerivAt (gBarFunc δ σ μ η γ)
      (deriv (lowMarginF6 δ σ μ η γ) β * (1 + 1 / (lowMarginF6 δ σ μ η γ β - 1))) β :=
    fun β hβ ↦ hasDerivAt_gBarFunc_of_one_lt hδ hσ hη hημ hμ2η hγ (hf6_open β hβ)
  have hc1_open : ContDiffOn ℝ 1 (gBarFunc δ σ μ η γ) (Set.Ioo a βBar) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    have hdf6_cont : Continuous (deriv (lowMarginF6 δ σ μ η γ)) := continuous_iff_continuousAt.mpr
      fun t ↦ (hasDerivAt_deriv_lowMarginF6 hδ hσ hη hημ hμ2η hγ t).continuousAt
    exact ⟨fun β hβ ↦ (hg_d β hβ).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ((hdf6_cont.continuousOn.mul (continuousOn_const.add
        (continuousOn_const.div (hf6_cont.continuousOn.sub continuousOn_const)
          fun β hβ ↦ (sub_pos.mpr (hf6_open β hβ)).ne'))).congr fun β hβ ↦ (hg_d β hβ).deriv)⟩
  have hd_neg : ∀ β ∈ Set.Ico 0 βBar, deriv (gBarFunc δ σ μ η γ) β < 0 := fun β hβ ↦ by
    rw [(hasDerivAt_gBarFunc hδ hσ hη hημ hμ2η hγ hα hE12 hβ).deriv]
    exact mul_neg_of_neg_of_pos (deriv_lowMarginF6_neg hδ hσ hη hημ hμ2η hγ hα hE12 hβ.1)
      (add_pos zero_lt_one (one_div_pos.mpr (sub_pos.mpr (hf6_gt1 β hβ))))
  have hanti : StrictAntiOn (gBarFunc δ σ μ η γ) (Set.Ico 0 βBar) :=
    strictAntiOn_of_deriv_neg (convex_Ico 0 βBar)
      (hc1_open.continuousOn.mono fun β hβ ↦ ⟨ha_neg.trans_le hβ.1, hβ.2⟩) fun β hβ ↦
      hd_neg β (interior_subset hβ)
  have htend : Tendsto (gBarFunc δ σ μ η γ) (𝓝[<] βBar) atBot := by
    have hf6_lim : Tendsto (lowMarginF6 δ σ μ η γ) (𝓝[<] βBar) (𝓝 1) :=
      hβBar_eq ▸ hf6_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have harg_lim : Tendsto (fun β ↦ (1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ β - 1))
        (𝓝[<] βBar) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (tendsto_const_nhds (x := 1 / (δ * etaBar σ μ))).mul (hf6_lim.sub_const 1),
        by filter_upwards [Ioo_mem_nhdsLT hβBar_pos] with β hβ
           exact mul_pos (one_div_pos.mpr (mul_pos hδ hηb))
             (sub_pos.mpr (hf6_gt1 β ⟨hβ.1.le, hβ.2⟩))⟩
    rw [show gBarFunc δ σ μ η γ = _ from funext (gBarFunc_eq_lowMarginF6 δ σ μ η γ)]
    exact hf6_lim.add_atBot (Real.tendsto_log_nhdsGT_zero.comp harg_lim)
  exact ⟨hc1_open.mono fun β hβ ↦ ⟨ha_neg.trans_le hβ.1, hβ.2⟩, hd_neg, hanti, htend⟩

/-- Exact characterization of `\underbar{b}` (`bUnderbarThreshold`) in `(0, \bar{\beta})` and the
threshold equivalence `1 + \delta \bar{\eta} < f_6(\beta) \iff 1 + \delta \bar{\eta} <
\bar{g}(\beta)` on `[0, \bar{\beta})`. -/
theorem bUnderbarThreshold_spec {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hα : 1 ≤ alphaGamma δ σ μ η γ)
    (hE12 : holdsE12 δ σ μ η γ) :
    let βBar := lowMarginBetaBar δ σ μ η γ
    let bU := bUnderbarThreshold δ σ μ η γ
    bU ∈ Set.Ioo 0 βBar ∧ gBarFunc δ σ μ η γ bU = 0 ∧
      (∀ β ∈ Set.Ico 0 bU, 0 < gBarFunc δ σ μ η γ β) ∧
      (∀ β ∈ Set.Icc 0 bU, 1 < lowMarginF6 δ σ μ η γ β) ∧
      (∀ β ∈ Set.Ico 0 βBar,
        1 + δ * etaBar σ μ < lowMarginF6 δ σ μ η γ β ↔
          1 + δ * etaBar σ μ < gBarFunc δ σ μ η γ β) := by
  dsimp only; have hηb := etaBar_pos hσ (hη.trans hημ)
  obtain ⟨hβBar_pos, _, _, hf6_gt1⟩ := lowMarginBetaBar_spec hδ hσ hη hημ hμ2η hγ hα hE12
  obtain ⟨hc1, _, hg_anti, hg_bot⟩ := gBarFunc_properties_on_Ico hδ hσ hη hημ hμ2η hγ hα hE12
  set βBar := lowMarginBetaBar δ σ μ η γ
  have hg0 : 0 < gBarFunc δ σ μ η γ 0 := by
    linarith [one_add_delta_etaBar_lt_gBar_zero_of_holdsE12 hδ hσ hη hημ hμ2η hγ hE12,
      mul_pos hδ hηb]
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hg_bot.eventually (eventually_lt_atBot 0)))
  set β₁ := max (βBar / 2) (βBar - r / 2)
  have hβ₁_pos : 0 < β₁ := lt_max_of_lt_left (half_pos hβBar_pos)
  have hβ₁_lt : β₁ < βBar := max_lt (half_lt_self hβBar_pos) (sub_lt_self βBar (half_pos hr_pos))
  have hβ₁_neg : gBarFunc δ σ μ η γ β₁ < 0 := hr (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ₁_lt)]
    linarith [le_max_right (βBar / 2) (βBar - r / 2)]) hβ₁_lt
  obtain ⟨b₀, hb₀_mem, hb₀_zero⟩ := exists_Ico_root_of_anti_val hβ₁_pos
    (hc1.continuousOn.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hβ₁_lt⟩) hg0.le hβ₁_neg
  have hb₀_mem_Ioo : b₀ ∈ Set.Ioo 0 βBar :=
    ⟨lt_of_le_of_ne hb₀_mem.1 fun h ↦ by rw [← h] at hb₀_zero; linarith, hb₀_mem.2.trans hβ₁_lt⟩
  have hbU_eq : bUnderbarThreshold δ σ μ η γ = b₀ := by
    rw [bUnderbarThreshold_def]; let S : Set ℝ := {β : ℝ | 0 < β ∧ gBarFunc δ σ μ η γ β < 0}
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf ⟨β₁, hβ₁_pos, hβ₁_neg⟩ fun β hβ ↦ ?_)
    · set t := min (b₀ + ε) ((b₀ + βBar) / 2)
      have ht_gt : b₀ < t := lt_min (by linarith) (by linarith [hb₀_mem_Ioo.2])
      have ht_mem : t ∈ S := ⟨hb₀_mem_Ioo.1.trans ht_gt,
        hb₀_zero ▸ hg_anti ⟨hb₀_mem_Ioo.1.le, hb₀_mem_Ioo.2⟩ ⟨(hb₀_mem_Ioo.1.trans ht_gt).le,
          (min_le_right _ _).trans_lt (by linarith [hb₀_mem_Ioo.2])⟩ ht_gt⟩
      exact (csInf_le (s := S) ⟨0, fun _ ht ↦ ht.1.le⟩ ht_mem).trans (min_le_left _ _)
    · by_contra hlt; push Not at hlt
      have := hg_anti ⟨hβ.1.le, hlt.trans hb₀_mem_Ioo.2⟩ ⟨hb₀_mem_Ioo.1.le, hb₀_mem_Ioo.2⟩ hlt
      linarith [hβ.2]
  rw [hbU_eq]
  refine ⟨hb₀_mem_Ioo, hb₀_zero, fun β hβ ↦ hb₀_zero ▸ hg_anti ⟨hβ.1, hβ.2.trans hb₀_mem_Ioo.2⟩
      ⟨hb₀_mem_Ioo.1.le, hb₀_mem_Ioo.2⟩ hβ.2,
    fun β hβ ↦ hf6_gt1 β ⟨hβ.1, hβ.2.trans_lt hb₀_mem_Ioo.2⟩, fun β hβ ↦ ?_⟩
  have harg_pos := mul_pos (one_div_pos.mpr (mul_pos hδ hηb)) (sub_pos.mpr (hf6_gt1 β hβ))
  have h1 : 1 < (1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ β - 1) ↔
      1 + δ * etaBar σ μ < lowMarginF6 δ σ μ η γ β := by
    rw [one_div_mul_eq_div, lt_div_iff₀ (mul_pos hδ hηb)]; constructor <;> intro <;> linarith
  rw [gBarFunc_eq_lowMarginF6]
  refine ⟨fun h ↦ by linarith [(Real.log_pos_iff harg_pos.le).mpr (h1.mpr h)], fun h ↦ ?_⟩
  by_contra hle
  linarith [not_lt.mp ((Real.log_pos_iff harg_pos.le).not.mpr (h1.not.mpr hle)), not_lt.mp hle]

/-- Unique root `M_2 \in [0, \underbar{b})` solving `\eqref{e11}`. -/
def lowMarginM2 (δ σ μ η γ b : ℝ) : ℝ :=
  Classical.epsilon (fun β : ℝ ↦
    β ∈ Set.Ico 0 (bUnderbarThreshold δ σ μ η γ) ∧
      gBarFunc δ σ μ η γ β = (1 + δ * etaBar σ μ) * (1 + b / c21Coeff δ σ μ η))
/-- Definitional unfolding lemma for `lowMarginM2`. -/
theorem lowMarginM2_def : lowMarginM2 = fun δ σ μ η γ b ↦
    Classical.epsilon (fun β : ℝ ↦
      β ∈ Set.Ico 0 (bUnderbarThreshold δ σ μ η γ) ∧
        gBarFunc δ σ μ η γ β = (1 + δ * etaBar σ μ) * (1 + b / c21Coeff δ σ μ η)) := by rfl

/-- Specification of `lowMarginM2` for `b \in (0, b_\gamma]`: `M_2 \in [0, \underbar{b})` is the
unique root of `\eqref{e11}`, satisfies `1 + \delta \bar{\eta} < f_6(M_2)`, `M_2 < M_\gamma`,
`\eqxoParam_{M_\gamma}(-M_2) = b`, and `M_\gamma = lowMarginZeroGammaM` at `b = lowMarginBMax`. -/
theorem lowMarginM2_spec {δ σ μ η γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hα : 1 ≤ alphaGamma δ σ μ η γ)
    (hE12 : holdsE12 δ σ μ η γ) (hb : b ∈ Set.Ioc 0 (lowMarginBMax δ σ μ η γ)) :
    let M₂ := lowMarginM2 δ σ μ η γ b
    let Mγ := lowMarginMCoeff δ σ μ η γ M₂
    let bU := bUnderbarThreshold δ σ μ η γ
    M₂ ∈ Set.Ico 0 bU ∧ (0 < M₂ ↔ b < lowMarginBMax δ σ μ η γ) ∧
      (M₂ = 0 ↔ b = lowMarginBMax δ σ μ η γ) ∧
      gBarFunc δ σ μ η γ M₂ = (1 + δ * etaBar σ μ) * (1 + b / c21Coeff δ σ μ η) ∧
      (∀ β ∈ Set.Ico 0 bU,
        gBarFunc δ σ μ η γ β = (1 + δ * etaBar σ μ) * (1 + b / c21Coeff δ σ μ η) → β = M₂) ∧
      1 + δ * etaBar σ μ < lowMarginF6 δ σ μ η γ M₂ ∧ M₂ < Mγ ∧
      eqxoParam δ σ μ η Mγ (-M₂) = b ∧
      (b = lowMarginBMax δ σ μ η γ → Mγ = lowMarginZeroGammaM δ σ μ η γ) := by
  dsimp only; have hηb := etaBar_pos hσ (hη.trans hημ); have hc21 := c21Coeff_pos hδ hσ hη hημ
  have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  obtain ⟨hc1, _, hg_anti, _⟩ := gBarFunc_properties_on_Ico hδ hσ hη hημ hμ2η hγ hα hE12
  obtain ⟨hbU_mem, hbU_zero, _, _, hiff⟩ :=
    bUnderbarThreshold_spec hδ hσ hη hημ hμ2η hγ hα hE12
  have hg0_eq := gBar_zero_eq_lowMarginBMax hδ hσ hη hημ (lt_trans (by linarith [mul_pos hδ hηb])
    (one_add_delta_etaBar_lt_lowMarginF6_zero hδ hσ hη hημ hμ2η hγ hE12))
  set target := (1 + δ * etaBar σ μ) * (1 + b / c21Coeff δ σ μ η)
  have htarget_gt : 1 + δ * etaBar σ μ < target := by
    dsimp only [target]; have := div_pos hb.1 hc21; nlinarith
  have htarget_le : target ≤ gBarFunc δ σ μ η γ 0 := by
    rw [← hg0_eq]; dsimp only [target]; gcongr; exact hb.2
  have hspec := Classical.epsilon_spec (exists_Ico_root_of_anti_val hbU_mem.1
    (hc1.continuousOn.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hbU_mem.2⟩) htarget_le
    (by rw [hbU_zero]; linarith [mul_pos hδ hηb]))
  set M₂ := lowMarginM2 δ σ μ η γ b; set Mγ := lowMarginMCoeff δ σ μ η γ M₂
  change M₂ ∈ Set.Ico 0 (bUnderbarThreshold δ σ μ η γ) ∧ gBarFunc δ σ μ η γ M₂ = target at hspec
  have hM₂_Ico : M₂ ∈ Set.Ico 0 (lowMarginBetaBar δ σ μ η γ) :=
    ⟨hspec.1.1, hspec.1.2.trans hbU_mem.2⟩
  have hf6_gt := (hiff M₂ hM₂_Ico).mpr (hspec.2.symm ▸ htarget_gt)
  have harg_gt1 : 1 < (1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1) := by
    rw [one_div_mul_eq_div, lt_div_iff₀ (mul_pos hδ hηb)]; linarith
  have hM_diff : M₂ < Mγ := by
    dsimp only [Mγ]; rw [lowMarginMCoeff_apply]
    linarith [mul_pos (one_div_pos.mpr h1δ) (Real.log_pos harg_gt1)]
  have heqxo : eqxoParam δ σ μ η Mγ (-M₂) = b := by
    have hmul_eq : (1 + δ * etaBar σ μ) * (-M₂ + Mγ) =
        Real.log ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1)) := by
      dsimp only [Mγ]; rw [lowMarginMCoeff_apply]; field_simp; ring
    rw [eqxoParam_apply, k21Coeff_apply, hmul_eq, Real.exp_log (zero_lt_one.trans harg_gt1),
      show (δ * etaBar σ μ * c21Coeff δ σ μ η / (1 + δ * etaBar σ μ)) *
            ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1)) + c21Coeff δ σ μ η * (-M₂) +
          c21Coeff δ σ μ η * (Mγ - δ * etaBar σ μ / (1 + δ * etaBar σ μ)) =
          c21Coeff δ σ μ η * (gBarFunc δ σ μ η γ M₂ / (1 + δ * etaBar σ μ) - 1) by
        dsimp only [Mγ]; rw [lowMarginMCoeff_apply, gBarFunc_eq_lowMarginF6]; field_simp; ring,
      hspec.2]
    dsimp only [target]; field_simp; ring
  have hzero_iff : M₂ = 0 ↔ b = lowMarginBMax δ σ μ η γ := ⟨fun h0 ↦ by
    have hg := hspec.2; rw [h0, ← hg0_eq] at hg; dsimp only [target] at hg
    exact (div_left_inj₀ hc21.ne').mp (by linarith [mul_left_cancel₀ h1δ.ne' hg.symm]), fun hbm ↦
    hg_anti.injOn hM₂_Ico ⟨le_rfl, hbU_mem.1.trans hbU_mem.2⟩
      (hspec.2.trans (by dsimp only [target]; rw [← hg0_eq, hbm]))⟩
  exact ⟨hspec.1, ⟨fun hpos ↦ lt_of_le_of_ne hb.2 fun hbm ↦ hpos.ne' (hzero_iff.mpr hbm),
      fun hblt ↦ lt_of_le_of_ne hspec.1.1 fun h0 ↦ hblt.ne (hzero_iff.mp h0.symm)⟩,
    hzero_iff, hspec.2,
    fun β hβ hβeq ↦ hg_anti.injOn ⟨hβ.1, hβ.2.trans hbU_mem.2⟩ hM₂_Ico (hβeq.trans hspec.2.symm),
    hf6_gt, hM_diff, heqxo, fun hbm ↦ by
      dsimp only [Mγ]; rw [hzero_iff.mpr hbm, lowMarginMCoeff_zero]⟩

/-! ### Part 2: Zero-Barrier Coefficient `c_{3,3}` and Unique Root `M_\gamma` of `\eqref{eqM1}` -/

/-- Zero-barrier normalization coefficient `c_{3,3}(\beta) = \bar{\eta}(\mu - \eta) /
(e^{-\beta} g(e^{-\beta}))` (`L750`). -/
def c33Coeff (δ σ μ η γ β : ℝ) : ℝ :=
  etaBar σ μ * (μ - η) / (Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)))
/-- Definitional unfolding lemma for `c33Coeff`. -/
theorem c33Coeff_def : c33Coeff = fun δ σ μ η γ β ↦
    etaBar σ μ * (μ - η) / (Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β))) := by rfl
@[simp, grind =] theorem c33Coeff_apply (δ σ μ η γ β : ℝ) : c33Coeff δ σ μ η γ β =
    etaBar σ μ * (μ - η) / (Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β))) := by rfl

/-- Strict positivity of `c33Coeff` for `\eta < \mu` and `\gamma > 0`. -/
theorem c33Coeff_pos {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hγ : 0 < γ) (β : ℝ) : 0 < c33Coeff δ σ μ η γ β := by
  have := etaBar_pos hσ (hη.trans hημ); have := sub_pos.mpr hημ
  have := reinsuranceGammaPdf_pos hδ hσ (hη.trans hημ) hγ (Real.exp_pos (-β))
  rw [c33Coeff_apply]; positivity

/-- Unique root `M_\gamma \in [0, \ln \alpha_\gamma)` of `\eqref{eqM1}` for `\gamma \in
(0, \gamma_2]`. -/
def lowMarginZeroBarrierM (δ σ μ η γ : ℝ) : ℝ :=
  Classical.epsilon (fun M : ℝ ↦
    M ∈ Set.Ico 0 (Real.log (alphaGamma δ σ μ η γ)) ∧
      (μ - η) / (Real.exp M * reinsuranceGammaPdf δ σ μ γ (Real.exp M)) =
        μ / (2 * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
          (μ - η) * lowMarginHFunc δ σ μ γ (-M) (alphaGamma δ σ μ η γ))
/-- Definitional unfolding lemma for `lowMarginZeroBarrierM`. -/
theorem lowMarginZeroBarrierM_def : lowMarginZeroBarrierM = fun δ σ μ η γ ↦
    Classical.epsilon (fun M : ℝ ↦
      M ∈ Set.Ico 0 (Real.log (alphaGamma δ σ μ η γ)) ∧
        (μ - η) / (Real.exp M * reinsuranceGammaPdf δ σ μ γ (Real.exp M)) =
          μ / (2 * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
            (μ - η) * lowMarginHFunc δ σ μ γ (-M) (alphaGamma δ σ μ η γ)) := by rfl

private noncomputable def zeroBarrierDiff (δ σ μ η γ M : ℝ) : ℝ :=
  (μ - η) / (Real.exp M * reinsuranceGammaPdf δ σ μ γ (Real.exp M)) -
    (μ / (2 * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
      (μ - η) * lowMarginHFunc δ σ μ γ (-M) (alphaGamma δ σ μ η γ))

private lemma gamma_mul_alphaGamma_lt {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hγ : 0 < γ) : γ * alphaGamma δ σ μ η γ < δ + γ := by
  rw [alphaGamma_eq hδ hσ hη.le]
  have hS := add_pos_of_pos_of_nonneg hη (Real.sqrt_nonneg (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))
  have hlt := mul_lt_mul_of_pos_left (sub_lt_self 1 (div_pos hμ hS)) (add_pos hγ hδ)
  calc γ * (((γ + δ) / γ) * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))))
      = (γ + δ) * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))) := by field_simp
    _ < δ + γ := by linarith

private lemma hasDerivAt_zeroBarrierDiff {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (M : ℝ) :
    HasDerivAt (zeroBarrierDiff δ σ μ η γ)
      (-((μ - η) * etaBar σ μ * (δ + γ - γ * Real.exp M)) /
        (Real.exp M * reinsuranceGammaPdf δ σ μ γ (Real.exp M))) M := by
  have hμ := hη.trans hημ; have hα := alphaGamma_pos hδ hσ hη hμ2η hγ
  have hexp := Real.exp_pos M; have hpdf := reinsuranceGammaPdf_pos hδ hσ hμ hγ hexp
  have hL_d := (hasDerivAt_const M (μ - η)).div
    ((deriv_mul_reinsuranceGammaPdf δ σ μ γ hexp).comp M (Real.hasDerivAt_exp M))
    (mul_pos hexp hpdf).ne'
  have hH_d := ((hasDerivAt_lowMarginHFunc_beta hδ hσ hμ hγ hα (-M)).comp M
    (hasDerivAt_id' M).neg).congr_deriv (by rw [neg_neg])
  refine (hL_d.sub ((hH_d.const_mul (μ - η)).const_add _)).congr_deriv ?_
  dsimp only [Function.comp_def]; rw [Real.exp_neg M]; field_simp; ring

/-- Specification of `lowMarginZeroBarrierM` for `\gamma \in (0, \gamma_2]`: `M_\gamma \in
[0, \ln \alpha_\gamma)` is the unique solution of `\eqref{eqM1}`, is strictly positive iff
`\gamma < \gamma_2` and zero iff `\gamma = \gamma_2`, and satisfies the unification identity
`c_{3,3}(-M_\gamma) = c_{3,1}(-M_\gamma)`. -/
theorem lowMarginZeroBarrierM_spec {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioc 0 (gamma2Threshold δ σ μ η)) :
    let Mγ := lowMarginZeroBarrierM δ σ μ η γ
    Mγ ∈ Set.Ico 0 (Real.log (alphaGamma δ σ μ η γ)) ∧
      (0 < Mγ ↔ γ < gamma2Threshold δ σ μ η) ∧
      (Mγ = 0 ↔ γ = gamma2Threshold δ σ μ η) ∧
      (μ - η) / (Real.exp Mγ * reinsuranceGammaPdf δ σ μ γ (Real.exp Mγ)) =
        μ / (2 * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
          (μ - η) * lowMarginHFunc δ σ μ γ (-Mγ) (alphaGamma δ σ μ η γ) ∧
      (∀ M ∈ Set.Ico 0 (Real.log (alphaGamma δ σ μ η γ)),
        (μ - η) / (Real.exp M * reinsuranceGammaPdf δ σ μ γ (Real.exp M)) =
          μ / (2 * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
            (μ - η) * lowMarginHFunc δ σ μ γ (-M) (alphaGamma δ σ μ η γ) → M = Mγ) ∧
      c33Coeff δ σ μ η γ (-Mγ) = c31Coeff δ σ μ η γ (-Mγ) := by
  dsimp only; have hμ := hη.trans hημ
  have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  obtain ⟨hγ₂_mem, hf3_γ₂, _, hf3_lt, _⟩ := rem3_13 hδ hσ hη hημ hμ2η
  have hα_gt1 := one_lt_alphaGamma_of_lt_gamma1Threshold hδ hσ hη hημ hμ2η hγ.1
    (hγ.2.trans_lt hγ₂_mem.2)
  have hα_pos : 0 < alphaGamma δ σ μ η γ := zero_lt_one.trans hα_gt1
  have hlog_pos : 0 < Real.log (alphaGamma δ σ μ η γ) := Real.log_pos hα_gt1
  have hg1 := reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 zero_lt_one
  have hgα := reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hα_pos
  have hf4 : 0 < f4Func σ μ η γ := by rw [f4Func_apply]; positivity
  have hcont : Continuous (zeroBarrierDiff δ σ μ η γ) := continuous_iff_continuousAt.mpr fun M ↦
    (hasDerivAt_zeroBarrierDiff hδ hσ hη hημ hμ2η hγ.1 M).continuousAt
  have hanti : StrictAntiOn (zeroBarrierDiff δ σ μ η γ)
      (Set.Icc 0 (Real.log (alphaGamma δ σ μ η γ))) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 _) hcont.continuousOn fun M hM ↦ ?_
    rw [interior_Icc] at hM; rw [(hasDerivAt_zeroBarrierDiff hδ hσ hη hημ hμ2η hγ.1 M).deriv]
    have hγexp_lt : γ * Real.exp M < δ + γ :=
      (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hM.2.le).trans_eq (Real.exp_log hα_pos))
        hγ.1.le).trans_lt (gamma_mul_alphaGamma_lt hδ hσ hη hμ hγ.1)
    have hpdf := reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 (Real.exp_pos M)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos hsub hηb) (sub_pos.mpr hγexp_lt)))
      (mul_pos (Real.exp_pos M) hpdf)
  have hD_zero_eq : zeroBarrierDiff δ σ μ η γ 0 =
      ((μ - η) / reinsuranceGammaPdf δ σ μ γ 1) * (1 - f3Func δ σ μ η γ / f4Func σ μ η γ) := by
    have hf6 := lowMarginF6_zero_eq hδ hσ hη hημ hμ2η hγ.1
    rw [lowMarginF6_apply, neg_zero, Real.exp_zero, one_mul, c21Coeff_apply, c31Coeff_apply] at hf6
    have h1δ : 1 + δ * etaBar σ μ ≠ 0 := by positivity
    have hmul : (1 + δ * etaBar σ μ) * (reinsuranceGammaPdf δ σ μ γ 1 *
        (μ / (2 * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
          (μ - η) * lowMarginHFunc δ σ μ γ 0 (alphaGamma δ σ μ η γ)) / (μ - η)) =
        (1 + δ * etaBar σ μ) * (f3Func δ σ μ η γ / f4Func σ μ η γ) := by
      rw [← hf6, etaBar_def]; field_simp
    have hdiv := mul_left_cancel₀ h1δ hmul
    dsimp only [zeroBarrierDiff]; rw [Real.exp_zero, one_mul, neg_zero]
    field_simp at hdiv ⊢; linarith
  have hD0_nonneg : 0 ≤ zeroBarrierDiff δ σ μ η γ 0 := by
    rw [hD_zero_eq]; rcases eq_or_lt_of_le hγ.2 with rfl | hlt
    · rw [hf3_γ₂, div_self hf4.ne', sub_self, mul_zero]
    · exact mul_nonneg (div_nonneg hsub.le hg1.le)
        (sub_nonneg.mpr ((div_le_one hf4).mpr (hf3_lt γ ⟨hγ.1, hlt⟩).le))
  have hD_log_neg : zeroBarrierDiff δ σ μ η γ (Real.log (alphaGamma δ σ μ η γ)) < 0 := by
    dsimp only [zeroBarrierDiff]
    rw [show lowMarginHFunc δ σ μ γ (-Real.log (alphaGamma δ σ μ η γ)) (alphaGamma δ σ μ η γ) = 0 by
        rw [lowMarginHFunc_apply, neg_neg, Real.exp_log hα_pos, intervalIntegral.integral_same],
      Real.exp_log hα_pos, mul_zero, add_zero,
      show (μ - η) / (alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) -
          μ / (2 * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) =
          (μ - 2 * η) / (2 * alphaGamma δ σ μ η γ *
            reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) by field_simp; ring]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hμ2η) (by positivity)
  have hspec := Classical.epsilon_spec (p := fun M : ℝ ↦
      M ∈ Set.Ico 0 (Real.log (alphaGamma δ σ μ η γ)) ∧
        (μ - η) / (Real.exp M * reinsuranceGammaPdf δ σ μ γ (Real.exp M)) =
          μ / (2 * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
            (μ - η) * lowMarginHFunc δ σ μ γ (-M) (alphaGamma δ σ μ η γ))
    ((exists_Ico_root_of_anti_val hlog_pos hcont.continuousOn hD0_nonneg hD_log_neg).imp
      fun _ hM ↦ ⟨hM.1, sub_eq_zero.mp hM.2⟩)
  set Mγ := lowMarginZeroBarrierM δ σ μ η γ
  have hMγ_mem : Mγ ∈ Set.Ico 0 (Real.log (alphaGamma δ σ μ η γ)) := hspec.1
  have hMγ_eq : (μ - η) / (Real.exp Mγ * reinsuranceGammaPdf δ σ μ γ (Real.exp Mγ)) =
      μ / (2 * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
        (μ - η) * lowMarginHFunc δ σ μ γ (-Mγ) (alphaGamma δ σ μ η γ) := hspec.2
  have hMγ_diff : zeroBarrierDiff δ σ μ η γ Mγ = 0 := sub_eq_zero.mpr hMγ_eq
  have hzero_iff : Mγ = 0 ↔ γ = gamma2Threshold δ σ μ η := ⟨fun h0 ↦ by
    have hD0 := h0 ▸ hMγ_diff; rw [hD_zero_eq, mul_eq_zero] at hD0
    have h1 := (div_eq_one_iff_eq hf4.ne').mp
      (sub_eq_zero.mp (hD0.resolve_left (div_pos hsub hg1).ne')).symm
    by_contra hne_γ₂; exact (hf3_lt γ ⟨hγ.1, lt_of_le_of_ne hγ.2 hne_γ₂⟩).ne h1, fun hγ₂ ↦ by
    have hD0 : zeroBarrierDiff δ σ μ η γ 0 = 0 := by
      rw [hD_zero_eq, hγ₂, hf3_γ₂,
        div_self (by rw [f4Func_apply]; positivity : f4Func σ μ η _ ≠ 0), sub_self, mul_zero]
    exact hanti.injOn ⟨hMγ_mem.1, hMγ_mem.2.le⟩ ⟨le_rfl, hlog_pos.le⟩ (hMγ_diff.trans hD0.symm)⟩
  have hc33 : c33Coeff δ σ μ η γ (-Mγ) = c31Coeff δ σ μ η γ (-Mγ) := by
    rw [c33Coeff_apply, neg_neg, c31Coeff_apply, mul_div_assoc, congrArg (etaBar σ μ * ·) hMγ_eq,
      mul_add, ← mul_assoc (etaBar σ μ), show etaBar σ μ * (μ / (2 * alphaGamma δ σ μ η γ *
        reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ))) = σ ^ 2 / (μ * alphaGamma δ σ μ η γ *
          reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) by rw [etaBar_def]; field_simp]
  exact ⟨hMγ_mem, ⟨fun hpos ↦ lt_of_le_of_ne hγ.2 fun heq ↦ hpos.ne' (hzero_iff.mpr heq),
      fun hlt ↦ lt_of_le_of_ne hMγ_mem.1 fun h0 ↦ hlt.ne (hzero_iff.mp h0.symm)⟩,
    hzero_iff, hMγ_eq, fun M hM hMeq ↦ hanti.injOn ⟨hM.1, hM.2.le⟩ ⟨hMγ_mem.1, hMγ_mem.2.le⟩
      ((sub_eq_zero.mpr hMeq).trans hMγ_diff.symm), hc33⟩

/-! ### Part 3: Unified Coordinate Map `\bar{f}_\beta`, Inverse `\bar{f}_\beta^{-1}`, and `f_5` -/

/-- Boundary evaluation `\bar{f}_\beta(e^{-\beta}) = 0`. -/
theorem fBarFunc_self (δ σ μ η γ β : ℝ) : fBarFunc δ σ μ η γ β (Real.exp (-β)) = 0 := by
  rw [fBarFunc_apply, fBarGeneral_self]

/-- First derivative of `\bar{f}_\beta` (`\eqref{e5.2}`) on `(0, \infty)`. -/
theorem hasDerivAt_fBarFunc {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ)
    (β : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fBarFunc δ σ μ η γ β)
      (reinsuranceGammaPdf δ σ μ γ z *
        (c31Coeff δ σ μ η γ β - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β z)) z := by
  rw [show fBarFunc δ σ μ η γ β = _ from funext (fBarFunc_apply δ σ μ η γ β)]
  exact hasDerivAt_fBarGeneral hδ hσ hμ hγ β (c31Coeff δ σ μ η γ β) hz

/-- Explicit formula for `deriv (fBarFunc δ σ μ η γ β)` on `(0, \infty)`. -/
theorem deriv_fBarFunc {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ)
    (β : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (fBarFunc δ σ μ η γ β) z =
      reinsuranceGammaPdf δ σ μ γ z *
        (c31Coeff δ σ μ η γ β - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β z) :=
  (hasDerivAt_fBarFunc hδ hσ hμ hγ β hz).deriv

/-- Strict positivity of `deriv (fBarFunc δ σ μ η γ β)` on `[e^{-\beta}, \alpha_\gamma]`. -/
theorem deriv_fBarFunc_pos {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β : ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ)) :
    0 < deriv (fBarFunc δ σ μ η γ β) z := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have hα := alphaGamma_pos hδ hσ hη hμ2η hγ; have hz_pos := (Real.exp_pos (-β)).trans_le hz.1
  have hpdf_z := reinsuranceGammaPdf_pos hδ hσ hμ hγ hz_pos
  have hpdf_α := reinsuranceGammaPdf_pos hδ hσ hμ hγ hα
  have hcont := continuousOn_inv_sq_mul_gammaPdf hδ hσ hμ hγ
  have hH_diff : 0 ≤ lowMarginHFunc δ σ μ γ β (alphaGamma δ σ μ η γ) -
      lowMarginHFunc δ σ μ γ β z := by
    rw [lowMarginHFunc_apply, lowMarginHFunc_apply,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (uIcc_subset_Ioi_pos (Real.exp_pos _) hz_pos)).intervalIntegrable)
        ((hcont.mono (uIcc_subset_Ioi_pos hz_pos hα)).intervalIntegrable), add_sub_cancel_left]
    exact intervalIntegral.integral_nonneg hz.2 fun y hy ↦ div_nonneg zero_le_one
      (mul_nonneg (sq_nonneg y) (reinsuranceGammaPdf_pos hδ hσ hμ hγ (hz_pos.trans_le hy.1)).le)
  rw [deriv_fBarFunc hδ hσ hμ hγ β hz_pos, c31Coeff_apply, add_sub_assoc, ← mul_sub]
  exact mul_pos hpdf_z (add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (mul_pos hηb hsub).le hH_diff))

/-- Second derivative of `\bar{f}_\beta` on `(0, \infty)`. -/
theorem hasDerivAt_deriv_fBarFunc {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hγ : 0 < γ) (β : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (deriv (fBarFunc δ σ μ η γ β))
      ((etaBar σ μ * (δ + γ) / z - γ * etaBar σ μ) * deriv (fBarFunc δ σ μ η γ β) z -
        etaBar σ μ * (μ - η) / z ^ 2) z := by
  have hμ := hη.trans hημ; have hpdf := reinsuranceGammaPdf_pos hδ hσ hμ hγ hz
  have hev : deriv (fBarFunc δ σ μ η γ β) =ᶠ[𝓝 z] fun t : ℝ ↦
      reinsuranceGammaPdf δ σ μ γ t *
        (c31Coeff δ σ μ η γ β - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hz] with t ht; exact deriv_fBarFunc hδ hσ hμ hγ β ht
  have hd := (hasDerivAt_reinsuranceGammaPdf δ σ μ γ hz).mul
    ((hasDerivAt_const z (c31Coeff δ σ μ η γ β)).sub
      ((hasDerivAt_lowMarginHFunc hδ hσ hμ hγ β hz).const_mul (etaBar σ μ * (μ - η))))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [deriv_fBarFunc hδ hσ hμ hγ β hz]; dsimp only [Pi.sub_apply]; field_simp; ring

/-- Explicit second derivative formula for `\bar{f}_\beta` on `(0, \infty)`. -/
theorem deriv2_fBarFunc {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hγ : 0 < γ) (β : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (deriv (fBarFunc δ σ μ η γ β)) z =
      (etaBar σ μ * (δ + γ) / z - γ * etaBar σ μ) * deriv (fBarFunc δ σ μ η γ β) z -
        etaBar σ μ * (μ - η) / z ^ 2 :=
  (hasDerivAt_deriv_fBarFunc hδ hσ hη hημ hγ β hz).deriv

private lemma deriv2_fBarFunc_continuousOn {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hγ : 0 < γ) (β : ℝ) :
    ContinuousOn (deriv (deriv (fBarFunc δ σ μ η γ β))) (Set.Ioi 0) :=
  ((((continuousOn_const.div continuousOn_id fun _ hz ↦ (Set.mem_Ioi.mp hz).ne').sub
    continuousOn_const).mul fun _ hz ↦
      (hasDerivAt_deriv_fBarFunc hδ hσ hη hημ hγ β hz).continuousAt.continuousWithinAt).sub
    (continuousOn_const.div (continuousOn_pow 2)
      fun _ hz ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hz).ne')).congr
    fun _ hz ↦ deriv2_fBarFunc hδ hσ hη hημ hγ β hz

/-- `C^2` regularity of `\bar{f}_\beta` on `(0, \infty)`. -/
theorem contDiffOn_fBarFunc {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hγ : 0 < γ) (β : ℝ) :
    ContDiffOn ℝ 2 (fBarFunc δ σ μ η γ β) (Set.Ioi 0) :=
  contDiffOn_Ioi_of_hasDerivAt
    (fun _ hz ↦ (hasDerivAt_fBarFunc hδ hσ (hη.trans hημ) hγ β hz).congr_deriv
      (deriv_fBarFunc hδ hσ (hη.trans hημ) hγ β hz).symm)
    (fun _ hz ↦ hasDerivAt_deriv_fBarFunc hδ hσ hη hημ hγ β hz)
    ((deriv2_fBarFunc_continuousOn hδ hσ hη hημ hγ β).congr
      fun _ hz ↦ (deriv2_fBarFunc hδ hσ hη hημ hγ β hz).symm)

/-- Strict monotonicity of `\bar{f}_\beta` on `[e^{-\beta}, \alpha_\gamma]` and positivity of
`\bar{f}_\beta(\alpha_\gamma)`. -/
theorem strictMonoOn_fBarFunc {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β : ℝ)
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    StrictMonoOn (fBarFunc δ σ μ η γ β) (Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ)) ∧
      0 < fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) := by
  have hmono : StrictMonoOn (fBarFunc δ σ μ η γ β)
      (Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun z hz ↦ (hasDerivAt_fBarFunc hδ hσ
      (hη.trans hημ) hγ β ((Real.exp_pos (-β)).trans_le hz.1)).continuousAt.continuousWithinAt)
      fun z hz ↦ deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β (interior_subset hz)
  exact ⟨hmono, fBarFunc_self δ σ μ η γ β ▸ hmono ⟨le_rfl, hβ.le⟩ ⟨hβ.le, le_rfl⟩ hβ⟩

/-- Coordinate inverse `\bar{f}_\beta^{-1}(x)` on `[0, \bar{f}_\beta(\alpha_\gamma)]`. -/
def fBarInv (δ σ μ η γ β x : ℝ) : ℝ :=
  Classical.epsilon (fun y : ℝ ↦
    y ∈ Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ) ∧ fBarFunc δ σ μ η γ β y = x)
/-- Definitional unfolding lemma for `fBarInv`. -/
theorem fBarInv_def : fBarInv = fun δ σ μ η γ β x ↦
    Classical.epsilon (fun y : ℝ ↦
      y ∈ Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ) ∧ fBarFunc δ σ μ η γ β y = x) := by rfl

/-- Right-inverse specification of `fBarInv` on `[0, \bar{f}_\beta(\alpha_\gamma)]`. -/
theorem fBarInv_spec {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hγ : 0 < γ) {β x : ℝ} (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Icc 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ))) :
    fBarInv δ σ μ η γ β x ∈ Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ) ∧
      fBarFunc δ σ μ η γ β (fBarInv δ σ μ η γ β x) = x :=
  Classical.epsilon_spec (p := fun y : ℝ ↦
    y ∈ Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ) ∧ fBarFunc δ σ μ η γ β y = x)
    (intermediate_value_Icc hβ.le (fun z hz ↦ (hasDerivAt_fBarFunc hδ hσ (hη.trans hημ) hγ β
      ((Real.exp_pos (-β)).trans_le hz.1)).continuousAt.continuousWithinAt)
      (by rwa [fBarFunc_self]))

/-- Open-interval mapping of `fBarInv` on `(0, \bar{f}_\beta(\alpha_\gamma))`. -/
theorem fBarInv_mem_Ioo {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hγ : 0 < γ) {β x : ℝ} (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Ioo 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ))) :
    fBarInv δ σ μ η γ β x ∈ Set.Ioo (Real.exp (-β)) (alphaGamma δ σ μ η γ) := by
  obtain ⟨hmem, heq⟩ := fBarInv_spec hδ hσ hη hημ hγ hβ ⟨hx.1.le, hx.2.le⟩
  exact ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ by rw [← h0, fBarFunc_self] at heq; linarith [hx.1],
    lt_of_le_of_ne hmem.2 fun htop ↦ by rw [htop] at heq; linarith [hx.2]⟩

/-- Left-inverse identity `\bar{f}_\beta^{-1}(\bar{f}_\beta(y)) = y` on
`[e^{-\beta}, \alpha_\gamma]`. -/
theorem fBarInv_fBarFunc {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β y : ℝ} (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hy : y ∈ Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ)) :
    fBarInv δ σ μ η γ β (fBarFunc δ σ μ η γ β y) = y := by
  have hmono := (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ β hβ).1
  obtain ⟨hmem, heq⟩ := fBarInv_spec hδ hσ hη hημ hγ hβ
    ⟨fBarFunc_self δ σ μ η γ β ▸ hmono.monotoneOn ⟨le_rfl, hβ.le⟩ hy hy.1,
      hmono.monotoneOn hy ⟨hβ.le, le_rfl⟩ hy.2⟩
  exact hmono.injOn hmem hy heq

/-- Boundary evaluation `\bar{f}_\beta^{-1}(0) = e^{-\beta}`. -/
theorem fBarInv_zero {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β : ℝ} (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    fBarInv δ σ μ η γ β 0 = Real.exp (-β) :=
  fBarFunc_self δ σ μ η γ β ▸ fBarInv_fBarFunc hδ hσ hη hημ hμ2η hγ hβ ⟨le_rfl, hβ.le⟩

/-- Boundary evaluation `\bar{f}_\beta^{-1}(\bar{f}_\beta(\alpha_\gamma)) = \alpha_\gamma`. -/
theorem fBarInv_top {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β : ℝ} (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    fBarInv δ σ μ η γ β (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)) = alphaGamma δ σ μ η γ :=
  fBarInv_fBarFunc hδ hσ hη hημ hμ2η hγ hβ ⟨hβ.le, le_rfl⟩

/-- Strict monotonicity of `fBarInv` on `[0, \bar{f}_\beta(\alpha_\gamma)]`. -/
theorem strictMonoOn_fBarInv {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    StrictMonoOn (fBarInv δ σ μ η γ β)
      (Set.Icc 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ))) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
  by_contra hle; push Not at hle
  have h1 := fBarInv_spec hδ hσ hη hημ hγ hβ hx₁; have h2 := fBarInv_spec hδ hσ hη hημ hγ hβ hx₂
  linarith [h1.2, h2.2, (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ β hβ).1.monotoneOn
    h2.1 h1.1 hle]

/-- Continuity of `fBarInv` on `[0, \bar{f}_\beta(\alpha_\gamma)]`. -/
theorem continuousOn_fBarInv {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    ContinuousOn (fBarInv δ σ μ η γ β)
      (Set.Icc 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ))) := by
  set α := alphaGamma δ σ μ η γ; set X := fBarFunc δ σ μ η γ β α
  have hf_mono := (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ β hβ).1
  have hg_mono := (strictMonoOn_fBarInv hδ hσ hη hημ hμ2η hγ hβ).monotoneOn
  have himg : ∀ {z}, z ∈ Set.Icc (Real.exp (-β)) α → fBarFunc δ σ μ η γ β z ∈ Set.Icc 0 X :=
    fun hz ↦ ⟨fBarFunc_self δ σ μ η γ β ▸ hf_mono.monotoneOn ⟨le_rfl, hβ.le⟩ hz hz.1,
      hf_mono.monotoneOn hz ⟨hβ.le, le_rfl⟩ hz.2⟩
  intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
  set y := fBarInv δ σ μ η γ β x; obtain ⟨hy_mem, hy_eq⟩ := fBarInv_spec hδ hσ hη hημ hγ hβ hx
  obtain ⟨δ₁, hδ₁, h1⟩ : ∃ δ₁ > 0, ∀ {t : ℝ}, t ∈ Set.Icc 0 X → dist t x < δ₁ →
      y - ε < fBarInv δ σ μ η γ β t := by
    rcases eq_or_lt_of_le hx.1 with rfl | _
    · exact ⟨1, one_pos, fun {t} ht _ ↦ by
        linarith [fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ, (fBarInv_spec hδ hσ hη hημ hγ hβ ht).1.1]⟩
    · set y₁ := max (Real.exp (-β)) (y - ε / 2)
      have hy₁ : y₁ ∈ Set.Icc (Real.exp (-β)) α :=
        ⟨le_max_left _ _, max_le hβ.le (by linarith [hy_mem.2])⟩
      have hy_gt : Real.exp (-β) < y := lt_of_le_of_ne hy_mem.1 fun h0 ↦ by
        dsimp only [y] at h0; rw [← h0, fBarFunc_self] at hy_eq; linarith
      refine ⟨x - fBarFunc δ σ μ η γ β y₁, sub_pos.mpr
        (hy_eq ▸ hf_mono hy₁ hy_mem (max_lt hy_gt (sub_lt_self y (half_pos hε)))),
        fun {t} ht hd ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hd
      linarith [le_max_right (Real.exp (-β)) (y - ε / 2),
        (fBarInv_fBarFunc hδ hσ hη hημ hμ2η hγ hβ hy₁).symm.trans_le
          (hg_mono (himg hy₁) ht (by linarith))]
  obtain ⟨δ₂, hδ₂, h2⟩ : ∃ δ₂ > 0, ∀ {t : ℝ}, t ∈ Set.Icc 0 X → dist t x < δ₂ →
      fBarInv δ σ μ η γ β t < y + ε := by
    rcases eq_or_lt_of_le hx.2 with rfl | _
    · exact ⟨1, one_pos, fun {t} ht _ ↦ by
        linarith [fBarInv_top hδ hσ hη hημ hμ2η hγ hβ, (fBarInv_spec hδ hσ hη hημ hγ hβ ht).1.2]⟩
    · set y₂ := min α (y + ε / 2)
      have hy₂ : y₂ ∈ Set.Icc (Real.exp (-β)) α :=
        ⟨le_min hβ.le (by linarith [hy_mem.1]), min_le_left _ _⟩
      have hy_lt : y < α := lt_of_le_of_ne hy_mem.2 fun htop ↦ by
        dsimp only [y] at htop; rw [htop] at hy_eq; linarith
      refine ⟨fBarFunc δ σ μ η γ β y₂ - x, sub_pos.mpr
        (hy_eq ▸ hf_mono hy_mem hy₂ (lt_min hy_lt (lt_add_of_pos_right y (half_pos hε)))),
        fun {t} ht hd ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hd
      linarith [min_le_right α (y + ε / 2),
        (hg_mono ht (himg hy₂) (by linarith)).trans_eq
          (fBarInv_fBarFunc hδ hσ hη hημ hμ2η hγ hβ hy₂)]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {t} ht hd ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [h1 ht (hd.trans_le (min_le_left _ _))],
    by linarith [h2 ht (hd.trans_le (min_le_right _ _))]⟩

/-- First derivative of `fBarInv` on `(0, \bar{f}_\beta(\alpha_\gamma))`. -/
theorem hasDerivAt_fBarInv {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β x : ℝ} (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Ioo 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ))) :
    HasDerivAt (fBarInv δ σ μ η γ β)
      (1 / (reinsuranceGammaPdf δ σ μ γ (fBarInv δ σ μ η γ β x) *
        (c31Coeff δ σ μ η γ β -
          etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β (fBarInv δ σ μ η γ β x)))) x := by
  have hμ := hη.trans hημ; set y := fBarInv δ σ μ η γ β x
  have hy_ioo := fBarInv_mem_Ioo hδ hσ hη hημ hγ hβ hx
  have hy_pos : 0 < y := (Real.exp_pos (-β)).trans hy_ioo.1
  have hcont := (continuousOn_fBarInv hδ hσ hη hημ hμ2η hγ hβ).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hf_ne : (reinsuranceGammaPdf δ σ μ γ y *
      (c31Coeff δ σ μ η γ β - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β y)) ≠ 0 := by
    rw [← deriv_fBarFunc hδ hσ hμ hγ β hy_pos]
    exact (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨hy_ioo.1.le, hy_ioo.2.le⟩).ne'
  have hev : ∀ᶠ t in 𝓝 x, fBarFunc δ σ μ η γ β (fBarInv δ σ μ η γ β t) = t :=
    eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
      (fBarInv_spec hδ hσ hη hημ hγ hβ ⟨ht.1.le, ht.2.le⟩).2
  simpa only [one_div] using
    HasDerivAt.of_local_left_inverse hcont (hasDerivAt_fBarFunc hδ hσ hμ hγ β hy_pos) hf_ne hev

/-- Explicit formula and strict positivity for `deriv (fBarInv δ σ μ η γ β)` on
`(0, \bar{f}_\beta(\alpha_\gamma))`. -/
theorem deriv_fBarInv_eq_and_pos {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β x : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Ioo 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ))) :
    deriv (fBarInv δ σ μ η γ β) x = 1 / deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β x) ∧
      0 < deriv (fBarInv δ σ μ η γ β) x := by
  have hy_ioo := fBarInv_mem_Ioo hδ hσ hη hημ hγ hβ hx
  have hd := (hasDerivAt_fBarInv hδ hσ hη hημ hμ2η hγ hβ hx).deriv
  rw [← deriv_fBarFunc hδ hσ (hη.trans hημ) hγ β ((Real.exp_pos (-β)).trans hy_ioo.1)] at hd
  exact ⟨hd, hd ▸ one_div_pos.mpr
    (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨hy_ioo.1.le, hy_ioo.2.le⟩)⟩

/-- Second derivative and `ContDiffOn ℝ 2` regularity of `fBarInv` on
`(0, \bar{f}_\beta(\alpha_\gamma))`. -/
theorem fBarInv_contDiffOn_and_deriv2 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    let X := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)
    ContDiffOn ℝ 2 (fBarInv δ σ μ η γ β) (Set.Ioo 0 X) ∧
      (∀ x ∈ Set.Ioo 0 X, HasDerivAt (deriv (fBarInv δ σ μ η γ β))
        (-deriv (deriv (fBarFunc δ σ μ η γ β)) (fBarInv δ σ μ η γ β x) /
          (deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β x)) ^ 3) x) ∧
      (∀ x ∈ Set.Ioo 0 X, deriv (deriv (fBarInv δ σ μ η γ β)) x =
        -deriv (deriv (fBarFunc δ σ μ η γ β)) (fBarInv δ σ μ η γ β x) /
          (deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β x)) ^ 3) := by
  dsimp only; have hμ := hη.trans hημ; set X := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)
  have hd1 : ∀ x ∈ Set.Ioo 0 X, HasDerivAt (fBarInv δ σ μ η γ β)
      (1 / deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β x)) x := fun x hx ↦ by
    rw [deriv_fBarFunc hδ hσ hμ hγ β
      ((Real.exp_pos (-β)).trans (fBarInv_mem_Ioo hδ hσ hη hημ hγ hβ hx).1)]
    exact hasDerivAt_fBarInv hδ hσ hη hημ hμ2η hγ hβ hx
  have hd2 : ∀ x ∈ Set.Ioo 0 X, HasDerivAt (deriv (fBarInv δ σ μ η γ β))
      (-deriv (deriv (fBarFunc δ σ μ η γ β)) (fBarInv δ σ μ η γ β x) /
        (deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β x)) ^ 3) x := fun x hx ↦ by
    have hy_ioo := fBarInv_mem_Ioo hδ hσ hη hημ hγ hβ hx
    have hy_pos : 0 < fBarInv δ σ μ η γ β x := (Real.exp_pos (-β)).trans hy_ioo.1
    have hf'_pos := deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨hy_ioo.1.le, hy_ioo.2.le⟩
    have hev : deriv (fBarInv δ σ μ η γ β) =ᶠ[𝓝 x]
        fun t ↦ (deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β t))⁻¹ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      simpa only [one_div] using (deriv_fBarInv_eq_and_pos hδ hσ hη hημ hμ2η hγ hβ ht).1
    have hcomp := ((hasDerivAt_deriv_fBarFunc hδ hσ hη hημ hγ β hy_pos).congr_deriv
      (deriv2_fBarFunc hδ hσ hη hημ hγ β hy_pos).symm).comp x (hd1 x hx)
    refine ((hcomp.inv hf'_pos.ne').congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [Function.comp_def]; field_simp
  have hc2 : ContDiffOn ℝ 2 (fBarInv δ σ μ η γ β) (Set.Ioo 0 X) := by
    have hc_inv := (continuousOn_fBarInv hδ hσ hη hημ hμ2η hγ hβ).mono Set.Ioo_subset_Icc_self
    have hc_f' : ContinuousOn (deriv (fBarFunc δ σ μ η γ β)) (Set.Ioi 0) := fun _ hz ↦
      (hasDerivAt_deriv_fBarFunc hδ hσ hη hημ hγ β hz).continuousAt.continuousWithinAt
    have hc_sub : ∀ x ∈ Set.Ioo 0 X, fBarInv δ σ μ η γ β x ∈ Set.Ioi 0 := fun x hx ↦
      (Real.exp_pos (-β)).trans (fBarInv_mem_Ioo hδ hσ hη hημ hγ hβ hx).1
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ((((deriv2_fBarFunc_continuousOn hδ hσ hη hημ hγ β).comp hc_inv
        hc_sub).neg.div ((hc_f'.comp hc_inv hc_sub).pow 3) fun x hx ↦ pow_ne_zero 3
          (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β
            (fBarInv_spec hδ hσ hη hημ hγ hβ ⟨hx.1.le, hx.2.le⟩).1).ne').congr
        fun x hx ↦ (hd2 x hx).deriv)⟩
  exact ⟨hc2, hd2, fun x hx ↦ (hd2 x hx).deriv⟩

/-- Auxiliary retention-ratio coordinate function `f_5(y) = (\mu / \sigma^2) y \bar{f}'_\beta(y)`
(`L1477`). -/
def lowMarginF5 (δ σ μ η γ β y : ℝ) : ℝ := (μ / σ ^ 2) * y * deriv (fBarFunc δ σ μ η γ β) y
/-- Definitional unfolding lemma for `lowMarginF5`. -/
theorem lowMarginF5_def : lowMarginF5 = fun δ σ μ η γ β y ↦
    (μ / σ ^ 2) * y * deriv (fBarFunc δ σ μ η γ β) y := by rfl
@[simp, grind =] theorem lowMarginF5_apply (δ σ μ η γ β y : ℝ) : lowMarginF5 δ σ μ η γ β y =
    (μ / σ ^ 2) * y * deriv (fBarFunc δ σ μ η γ β) y := by rfl

/-- Boundary evaluation `f_5(\alpha_\gamma) = 1`. -/
theorem lowMarginF5_alphaGamma {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β : ℝ) :
    lowMarginF5 δ σ μ η γ β (alphaGamma δ σ μ η γ) = 1 := by
  have hμ := hη.trans hημ; have hα := alphaGamma_pos hδ hσ hη hμ2η hγ
  have hgα := reinsuranceGammaPdf_pos hδ hσ hμ hγ hα
  rw [lowMarginF5_apply, deriv_fBarFunc hδ hσ hμ hγ β hα, c31Coeff_apply]
  field_simp [hσ.ne', hμ.ne', hα.ne', hgα.ne']; ring

/-- Strict positivity `f_5(y) > 0` on `[e^{-\beta}, \alpha_\gamma]`. -/
theorem lowMarginF5_pos {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ)) :
    0 < lowMarginF5 δ σ μ η γ β y := by
  rw [lowMarginF5_apply]
  exact mul_pos (mul_pos (div_pos (hη.trans hημ) (sq_pos_of_pos hσ))
    ((Real.exp_pos (-β)).trans_le hy.1)) (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β hy)

/-- First derivative of `f_5` on `(0, \infty)` (`\eqref{4.5}`). -/
theorem hasDerivAt_lowMarginF5 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hγ : 0 < γ) (β : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (lowMarginF5 δ σ μ η γ β)
      ((1 / y) * ((etaBar σ μ * (δ + γ) - etaBar σ μ * γ * y + 1) *
          lowMarginF5 δ σ μ η γ β y - μ * etaBar σ μ * (μ - η) / σ ^ 2)) y := by
  have hμ := hη.trans hημ; have hpdf := reinsuranceGammaPdf_pos hδ hσ hμ hγ hy
  have hev : lowMarginF5 δ σ μ η γ β =ᶠ[𝓝 y] fun t : ℝ ↦
      (μ / σ ^ 2) * (t * reinsuranceGammaPdf δ σ μ γ t) *
        (c31Coeff δ σ μ η γ β - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    rw [lowMarginF5_apply, deriv_fBarFunc hδ hσ hμ hγ β ht]; ring
  have h1 := (deriv_mul_reinsuranceGammaPdf δ σ μ γ hy).const_mul (μ / σ ^ 2)
  have h2 := (hasDerivAt_const y (c31Coeff δ σ μ η γ β)).sub
    ((hasDerivAt_lowMarginHFunc hδ hσ hμ hγ β hy).const_mul (etaBar σ μ * (μ - η)))
  refine ((h1.mul h2).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [lowMarginF5_apply, deriv_fBarFunc hδ hσ hμ hγ β hy]; dsimp only [Pi.sub_apply]
  field_simp; ring

/-- Second derivative of `f_5` on `(0, \infty)` (`L1485`, with the exact factor `\bar{\eta}`). -/
theorem hasDerivAt_deriv_lowMarginF5 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hγ : 0 < γ) (β : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (lowMarginF5 δ σ μ η γ β))
      ((1 / y) * ((etaBar σ μ * (δ + γ) - etaBar σ μ * γ * y) *
          deriv (lowMarginF5 δ σ μ η γ β) y - etaBar σ μ * γ * lowMarginF5 δ σ μ η γ β y)) y := by
  have hev : deriv (lowMarginF5 δ σ μ η γ β) =ᶠ[𝓝 y] fun t : ℝ ↦
      (1 / t) * ((etaBar σ μ * (δ + γ) - etaBar σ μ * γ * t + 1) *
        lowMarginF5 δ σ μ η γ β t - μ * etaBar σ μ * (μ - η) / σ ^ 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact (hasDerivAt_lowMarginF5 hδ hσ hη hημ hγ β ht).deriv
  have hf5_d := hasDerivAt_lowMarginF5 hδ hσ hη hημ hγ β hy
  have hc := (((hasDerivAt_id' y).const_mul (etaBar σ μ * γ)).const_sub
    (etaBar σ μ * (δ + γ))).add_const 1
  refine ((((hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id' y) hy.ne').mul
    ((hc.mul hf5_d).sub_const _)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hf5_d.deriv]; dsimp only [Pi.mul_apply, Pi.div_apply]; field_simp; ring

/-- Explicit second derivative formula for `f_5` on `(0, \infty)`. -/
theorem deriv2_lowMarginF5 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hγ : 0 < γ) (β : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (lowMarginF5 δ σ μ η γ β)) y =
      (1 / y) * ((etaBar σ μ * (δ + γ) - etaBar σ μ * γ * y) *
          deriv (lowMarginF5 δ σ μ η γ β) y - etaBar σ μ * γ * lowMarginF5 δ σ μ η γ β y) :=
  (hasDerivAt_deriv_lowMarginF5 hδ hσ hη hημ hγ β hy).deriv

/-- Strict positivity `f'_5(\alpha_\gamma) > 0` (`\eqref{A.38}`). -/
theorem deriv_lowMarginF5_alphaGamma_pos {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β : ℝ) :
    0 < deriv (lowMarginF5 δ σ μ η γ β) (alphaGamma δ σ μ η γ) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hα := alphaGamma_pos hδ hσ hη hμ2η hγ
  rw [(hasDerivAt_lowMarginF5 hδ hσ hη hημ hγ β hα).deriv,
    lowMarginF5_alphaGamma hδ hσ hη hημ hμ2η hγ β, mul_one]
  have h1 := mul_pos hηb (sub_pos.mpr (gamma_mul_alphaGamma_lt hδ hσ hη hμ hγ))
  have h2 : 0 < (2 * η - μ) / μ := div_pos (sub_pos.mpr hμ2η) hμ
  have h3 : 1 - μ * etaBar σ μ * (μ - η) / σ ^ 2 = (2 * η - μ) / μ := by
    rw [etaBar_def]; field_simp; ring
  exact mul_pos (one_div_pos.mpr hα) (by linarith)

/-- Strict positivity `f'_5(y) > 0` for all `y \in [e^{-\beta}, \alpha_\gamma]`, strict
monotonicity of `f_5` on `[e^{-\beta}, \alpha_\gamma]`, and `f_5(y) < 1` on
`[e^{-\beta}, \alpha_\gamma)`. -/
theorem lowMarginF5_strictMonoOn {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β : ℝ)
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    (∀ y ∈ Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ),
        0 < deriv (lowMarginF5 δ σ μ η γ β) y) ∧
      StrictMonoOn (lowMarginF5 δ σ μ η γ β) (Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ)) ∧
      (∀ y ∈ Set.Ico (Real.exp (-β)) (alphaGamma δ σ μ η γ), lowMarginF5 δ σ μ η γ β y < 1) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; set α := alphaGamma δ σ μ η γ
  let b := α - Real.exp (-β); let g : ℝ → ℝ := fun t ↦ -deriv (lowMarginF5 δ σ μ η γ β) (α - t)
  have hg_ioi : ContinuousOn (deriv (lowMarginF5 δ σ μ η γ β)) (Set.Ioi 0) := fun y hy ↦
    (hasDerivAt_deriv_lowMarginF5 hδ hσ hη hημ hγ β hy).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc 0 b) :=
    (hg_ioi.comp (continuous_const.sub continuous_id').continuousOn fun t ht ↦ by
      dsimp only [Pi.sub_apply]; exact (Real.exp_pos (-β)).trans_le (by linarith [ht.2])).neg
  have hg0 : g 0 < 0 := by
    dsimp only [g]; rw [sub_zero]
    exact neg_neg_of_pos (deriv_lowMarginF5_alphaGamma_pos hδ hσ hη hημ hμ2η hγ β)
  have hg_neg : ∀ t ∈ Set.Icc 0 b, g t < 0 :=
    neg_on_Icc_of_hasDerivAt_neg_at_zero (sub_nonneg.mpr hβ.le) hg_cont hg0 fun t ht hzero ↦ by
      have hy_mem : α - t ∈ Set.Icc (Real.exp (-β)) α := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hy_pos : 0 < α - t := (Real.exp_pos (-β)).trans_le hy_mem.1
      have hd2_neg : deriv (deriv (lowMarginF5 δ σ μ η γ β)) (α - t) < 0 := by
        rw [deriv2_lowMarginF5 hδ hσ hη hημ hγ β hy_pos,
          show deriv (lowMarginF5 δ σ μ η γ β) (α - t) = 0 by dsimp only [g] at hzero; linarith,
          mul_zero, zero_sub]
        exact mul_neg_of_pos_of_neg (one_div_pos.mpr hy_pos) (neg_neg_of_pos
          (mul_pos (mul_pos hηb hγ) (lowMarginF5_pos hδ hσ hη hημ hμ2η hγ β hy_mem)))
      exact ⟨_, hd2_neg, (((hasDerivAt_deriv_lowMarginF5 hδ hσ hη hημ hγ β hy_pos).congr_deriv
        (deriv2_lowMarginF5 hδ hσ hη hημ hγ β hy_pos).symm).comp t
        ((hasDerivAt_const t α).sub (hasDerivAt_id' t))).neg.congr_deriv (by ring)⟩
  have hd_pos : ∀ y ∈ Set.Icc (Real.exp (-β)) α, 0 < deriv (lowMarginF5 δ σ μ η γ β) y := by
    intro y hy; have h := hg_neg (α - y) ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
    dsimp only [g] at h; rw [sub_sub_cancel] at h; linarith
  have hmono : StrictMonoOn (lowMarginF5 δ σ μ η γ β) (Set.Icc (Real.exp (-β)) α) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy ↦ (hasDerivAt_lowMarginF5 hδ hσ hη
      hημ hγ β ((Real.exp_pos (-β)).trans_le hy.1)).continuousAt.continuousWithinAt) fun y hy ↦
      hd_pos y (interior_subset hy)
  exact ⟨hd_pos, hmono, fun y hy ↦ (lowMarginF5_alphaGamma hδ hσ hη hημ hμ2η hγ β) ▸
    hmono ⟨hy.1, hy.2.le⟩ ⟨hβ.le, le_rfl⟩ hy.2⟩

end Papers.arxiv_2312_17131

end
