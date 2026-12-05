module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Francisco Javier
   Fernández, Fernando Adrián F. Tojo, Carlos Villanueva, "Necessary and sufficient conditions
   for distances on the real line", arXiv:2305.13251 (v1), https://arxiv.org/abs/2305.13251.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13251.CrossPartialTriangle
public import Papers.arxiv_2305_13251.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Sufficient Criteria for Distances on the Real Line

Formalization of Section 4.2 of `arXiv:2305.13251v1` (`DR.tex` lines 1531–1696):
the initial sufficient conditions (`t_1`–`t_4` and Remark on H4D'), equivalence of the
Fréchet-gradient and coordinate-partial formulations of H4C, and a non-vacuity witness
`rootChordalDist` satisfying the hypotheses of `t_3`.

## Main declarations

- `isDistance_of_monotoneAwayFromDiag`: Theorem `t_1` (using H4A).
- `isDistance_of_hasAsymptoticDiffBound`: Theorem `t_2` (using H4B).
- `gradTendstoZeroAtInf_iff_partials`: equivalence of H4C in terms of `fderiv ℝ d` and
  `(partial1 d, partial2 d)` off `Δ`.
- `isDistance_of_gradTendstoZeroAtInf`: Theorem `t_3` (using H4C).
- `isDistance_of_hasEqualInfLimits`: Theorem `t_4` (using H4D).
- `hasEqualInfLimits_iff_hasEqualInfLimitsFirst`: Remark equating H4D and H4D' under H2.
- `rootChordalDist`, `isDistance_rootChordalDist`: non-vacuity witness for `t_3`.

## Source correspondence

- `DR.tex` lines 1535–1547: Theorem `t_1`.
- `DR.tex` lines 1549–1664: Theorem `t_2`.
- `DR.tex` lines 1666–1677: Theorem `t_3`.
- `DR.tex` lines 1679–1696: Theorem `t_4` and Remark on H4D'.
-/

public section

namespace Papers.arxiv_2305_13251

open Bornology Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Initial sufficient conditions (`t_1`–`t_4` and Remark, `DR.tex:1535–1696`) -/

/-- Theorem `t_1` (`DR.tex` lines 1535–1547): hypotheses H1, H2, H3, and H4A ensure `d` is a
distance on `ℝ`. -/
theorem isDistance_of_monotoneAwayFromDiag {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hpos : PosDefOffDiag d)
    (hsymm : IsSymmetricDist d) (hcross : CrossPartialNonnegOn d diagSetᶜ)
    (hmono : MonotoneAwayFromDiag d) :
    IsDistance d := by
  have hnonneg : ∀ p : ℝ × ℝ, 0 ≤ d p := nonneg_of_posDefOffDiag hpos
  have hsymm' := (isSymmetricDist_iff d).mp hsymm
  have hmono' := (monotoneAwayFromDiag_iff d).mp hmono
  refine isDistance_of_strictMono_triangle hpos hsymm ?_ ?_ ?_
  · intro x y z hxy hyz
    exact triangle_mid hd (fun p _ ↦ hnonneg p) hcross hxy hyz
  · intro x y z hxy hyz
    have h1 : d (y, x) ≤ d (z, x) := (hmono' x).2 hxy (hxy.trans hyz) hyz.le
    rw [hsymm' y x, hsymm' z x] at h1
    linarith [hnonneg (y, z)]
  · intro x y z hxy hyz
    have h1 : d (y, z) ≤ d (x, z) := (hmono' z).1 (hxy.trans hyz) hyz hxy.le
    linarith [hnonneg (x, y)]

/-- Theorem `t_2` (`DR.tex` lines 1549–1664): hypotheses H1, H2, H3, and H4B ensure `d` is a
distance on `ℝ`. -/
theorem isDistance_of_hasAsymptoticDiffBound {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hpos : PosDefOffDiag d)
    (hsymm : IsSymmetricDist d) (hcross : CrossPartialNonnegOn d diagSetᶜ)
    (hbound : HasAsymptoticDiffBound d) :
    IsDistance d := by
  have hnonneg : ∀ p : ℝ × ℝ, 0 ≤ d p := nonneg_of_posDefOffDiag hpos
  have hnonneg_off : ∀ p ∈ diagSetᶜ, 0 ≤ d p := fun p _ ↦ hnonneg p
  have hsymm' := (isSymmetricDist_iff d).mp hsymm
  have hbound' := (hasAsymptoticDiffBound_iff d).mp hbound
  refine isDistance_of_strictMono_triangle hpos hsymm ?_ ?_ ?_
  · intro x y z hxy hyz
    exact triangle_mid hd hnonneg_off hcross hxy hyz
  · intro x y z hxy hyz
    obtain ⟨Lpos, Lneg, htop, hbot, hle⟩ := hbound' y z hyz
    have hG_bot : Lneg ≤ d (z, x) - d (y, x) := by
      refine le_of_tendsto hbot ?_
      rw [eventually_atBot]
      refine ⟨x, fun lam hlam ↦ ?_⟩
      have hmem_lam : ∀ s ∈ uIcc y z, s ≠ lam := fun s hs ↦ by
        rw [uIcc_of_le hyz.le] at hs; exact (hlam.trans_lt (hxy.trans_le hs.1)).ne'
      have hmem_x : ∀ s ∈ uIcc y z, s ≠ x := fun s hs ↦ by
        rw [uIcc_of_le hyz.le] at hs; exact (hxy.trans_le hs.1).ne'
      have hmono := horizIntegral_monotoneOn_Iic hd hnonneg_off hcross hyz
        (hlam.trans hxy.le) hxy.le hlam
      rwa [horizIntegral_eq_sub hd hmem_lam, horizIntegral_eq_sub hd hmem_x] at hmono
    have hG_top : ∀ w > z, -d (y, w) ≤ Lpos := fun w hw ↦ by
      have hle_w : d (z, w) - d (y, w) ≤ Lpos := by
        refine ge_of_tendsto htop ?_
        rw [eventually_atTop]
        refine ⟨w, fun lam hlam ↦ ?_⟩
        have hmem_w : ∀ s ∈ uIcc y z, s ≠ w := fun s hs ↦ by
          rw [uIcc_of_le hyz.le] at hs; exact (hs.2.trans_lt hw).ne
        have hmem_lam : ∀ s ∈ uIcc y z, s ≠ lam := fun s hs ↦ by
          rw [uIcc_of_le hyz.le] at hs; exact (hs.2.trans_lt (hw.trans_le hlam)).ne
        have hmono := horizIntegral_monotoneOn_Ici hd hnonneg_off hcross hyz
          hw.le (hw.le.trans hlam) hlam
        rwa [horizIntegral_eq_sub hd hmem_w, horizIntegral_eq_sub hd hmem_lam] at hmono
      linarith [hnonneg (z, w)]
    have hcont_yz : ContinuousAt d (y, z) :=
      hd.continuousOn.continuousAt (isOpen_compl_diagSet.mem_nhds (mem_compl_diagSet.mpr hyz.ne))
    have htend : Tendsto (fun w ↦ -d (y, w)) (𝓝[>] z) (𝓝 (-d (y, z))) :=
      ((hcont_yz.tendsto.comp
        (continuousAt_const.prodMk continuousAt_id)).mono_left nhdsWithin_le_nhds).neg
    have hlim : -d (y, z) ≤ d (z, x) - d (y, x) := by
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hG_top w hw).trans (hle.trans hG_bot)
    rw [hsymm' z x, hsymm' y x] at hlim
    linarith
  · intro x y z hxy hyz
    obtain ⟨Lpos, Lneg, htop, hbot, hle⟩ := hbound' x y hxy
    have htop' : Tendsto (fun lam ↦ d (lam, y) - d (lam, x)) atTop (𝓝 Lpos) := by
      simpa only [hsymm' y, hsymm' x] using htop
    have hbot' : Tendsto (fun lam ↦ d (lam, y) - d (lam, x)) atBot (𝓝 Lneg) := by
      simpa only [hsymm' y, hsymm' x] using hbot
    have hG_top : d (z, y) - d (z, x) ≤ Lpos := by
      refine ge_of_tendsto htop' ?_
      rw [eventually_atTop]
      refine ⟨z, fun lam hlam ↦ ?_⟩
      have hmem_z : ∀ s ∈ uIcc x y, s ≠ z := fun s hs ↦ by
        rw [uIcc_of_le hxy.le] at hs; exact (hs.2.trans_lt hyz).ne
      have hmem_lam : ∀ s ∈ uIcc x y, s ≠ lam := fun s hs ↦ by
        rw [uIcc_of_le hxy.le] at hs; exact (hs.2.trans_lt (hyz.trans_le hlam)).ne
      have hmono := vertIntegral_monotoneOn_Ici hd hnonneg_off hcross hxy
        hyz.le (hyz.le.trans hlam) hlam
      simp only [vertIntegral_eq_horizIntegral_swap] at hmono
      rwa [horizIntegral_eq_sub (contDiffOn_swap_comp hd) hmem_z,
        horizIntegral_eq_sub (contDiffOn_swap_comp hd) hmem_lam] at hmono
    have hG_bot : ∀ w < x, Lneg ≤ d (w, y) := fun w hw ↦ by
      have hle_w : Lneg ≤ d (w, y) - d (w, x) := by
        refine le_of_tendsto hbot' ?_
        rw [eventually_atBot]
        refine ⟨w, fun lam hlam ↦ ?_⟩
        have hmem_lam : ∀ s ∈ uIcc x y, s ≠ lam := fun s hs ↦ by
          rw [uIcc_of_le hxy.le] at hs; exact (hlam.trans_lt (hw.trans_le hs.1)).ne'
        have hmem_w : ∀ s ∈ uIcc x y, s ≠ w := fun s hs ↦ by
          rw [uIcc_of_le hxy.le] at hs; exact (hw.trans_le hs.1).ne'
        have hmono := vertIntegral_monotoneOn_Iic hd hnonneg_off hcross hxy
          (hlam.trans hw.le) hw.le hlam
        simp only [vertIntegral_eq_horizIntegral_swap] at hmono
        rwa [horizIntegral_eq_sub (contDiffOn_swap_comp hd) hmem_lam,
          horizIntegral_eq_sub (contDiffOn_swap_comp hd) hmem_w] at hmono
      linarith [hnonneg (w, x)]
    have hcont_xy : ContinuousAt d (x, y) :=
      hd.continuousOn.continuousAt (isOpen_compl_diagSet.mem_nhds (mem_compl_diagSet.mpr hxy.ne))
    have htend : Tendsto (fun w ↦ d (w, y)) (𝓝[<] x) (𝓝 (d (x, y))) :=
      (hcont_xy.tendsto.comp
        (continuousAt_id.prodMk continuousAt_const)).mono_left nhdsWithin_le_nhds
    have hlim : d (z, y) - d (z, x) ≤ d (x, y) := by
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hG_top.trans hle).trans (hG_bot w hw)
    rw [hsymm' z y, hsymm' z x] at hlim
    linarith

/-- Equivalence of the Fréchet-gradient (`fderiv ℝ d`) and coordinate-partial
(`(partial1 d, partial2 d)`) formulations of H4C off the diagonal `Δ` (`DR.tex` line 1671). -/
theorem gradTendstoZeroAtInf_iff_partials {d : ℝ × ℝ → ℝ}
    (hd : DifferentiableOn ℝ d diagSetᶜ) :
    GradTendstoZeroAtInf d ↔
      Tendsto (fun p : ℝ × ℝ ↦ (partial1 d p, partial2 d p))
        (cocompact (ℝ × ℝ) ⊓ 𝓟 diagSetᶜ) (𝓝 (0, 0)) := by
  rw [gradTendstoZeroAtInf_iff]
  have hev_off : ∀ᶠ p : ℝ × ℝ in cocompact (ℝ × ℝ) ⊓ 𝓟 diagSetᶜ, p ∈ diagSetᶜ :=
    eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ hp ↦ hp)
  constructor
  · intro hgrad
    have hcont : Continuous (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ (L (1, 0), L (0, 1))) :=
      (continuous_id.clm_apply continuous_const).prodMk
        (continuous_id.clm_apply continuous_const)
    have htend : Tendsto (fun p : ℝ × ℝ ↦ (fderiv ℝ d p (1, 0), fderiv ℝ d p (0, 1)))
        (cocompact (ℝ × ℝ) ⊓ 𝓟 diagSetᶜ) (𝓝 (0, 0)) :=
      (hcont.tendsto 0).comp hgrad
    refine htend.congr' ?_
    filter_upwards [hev_off] with p hp
    have hdiff : DifferentiableAt ℝ d p := hd.differentiableAt (isOpen_compl_diagSet.mem_nhds hp)
    rw [partial1_eq_fderiv hdiff, partial2_eq_fderiv hdiff]
  · intro hpart
    have hcont : Continuous (fun q : ℝ × ℝ ↦
        q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have htend : Tendsto (fun p : ℝ × ℝ ↦
        partial1 d p • ContinuousLinearMap.fst ℝ ℝ ℝ +
          partial2 d p • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (cocompact (ℝ × ℝ) ⊓ 𝓟 diagSetᶜ) (𝓝 0) := by
      simpa only [Function.comp_def, zero_smul, add_zero] using (hcont.tendsto (0, 0)).comp hpart
    refine htend.congr' ?_
    filter_upwards [hev_off] with p hp
    have hdiff : DifferentiableAt ℝ d p := hd.differentiableAt (isOpen_compl_diagSet.mem_nhds hp)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_rhs => rw [hv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      map_add, map_smul, partial1_eq_fderiv hdiff, partial2_eq_fderiv hdiff]
    ring

private theorem dist_sub_lt_of_grad_bound {d : ℝ × ℝ → ℝ} (hd : ContDiffOn ℝ 2 d diagSetᶜ)
    {a b ε R lam : ℝ} (hab : a < b) (hε : 0 < ε)
    (hR : ∀ p ∈ (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ, p ∈ diagSetᶜ →
      ‖fderiv ℝ d p‖ < ε / (2 * (b - a)))
    (hlam : R < |lam|) (hmem : ∀ s ∈ uIcc a b, s ≠ lam) :
    dist (d (b, lam) - d (a, lam)) 0 < ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [← horizIntegral_eq_sub hd hmem, horizIntegral_def, Real.dist_eq, sub_zero]
  have hnorm : ∀ s ∈ Ι a b, ‖partial1 d (s, lam)‖ ≤ ε / (2 * (b - a)) := fun s hs ↦ by
    have hne : (s, lam) ∈ diagSetᶜ := mem_compl_diagSet.mpr (hmem s (uIoc_subset_uIcc hs))
    have hdiff : DifferentiableAt ℝ d (s, lam) :=
      (hd.contDiffAt (isOpen_compl_diagSet.mem_nhds hne)).differentiableAt (by norm_num)
    rw [partial1_eq_fderiv hdiff]
    have hlam_gt : (s, lam) ∈ (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ := by
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      exact hlam.trans_le (le_max_right ‖s‖ ‖lam‖)
    have hfd := (hR (s, lam) hlam_gt hne).le
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc ‖fderiv ℝ d (s, lam) (1, 0)‖
        ≤ ‖fderiv ℝ d (s, lam)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε / (2 * (b - a)) := by rw [h10, mul_one]; exact hfd
  calc ‖∫ s in a..b, partial1 d (s, lam)‖
      ≤ (ε / (2 * (b - a))) * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    _ = ε / 2 := by rw [abs_of_pos hba]; field_simp
    _ < ε := half_lt_self hε

private theorem hasAsymptoticDiffBound_of_gradTendstoZeroAtInf {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hgrad : GradTendstoZeroAtInf d) :
    HasAsymptoticDiffBound d := by
  rw [hasAsymptoticDiffBound_iff]
  intro a b hab
  refine ⟨0, 0, ?_, ?_, le_rfl⟩
  all_goals
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hgrad' : Tendsto (fderiv ℝ d) (cobounded (ℝ × ℝ) ⊓ 𝓟 diagSetᶜ) (𝓝 0) := by
      rw [Metric.cobounded_eq_cocompact]
      exact (gradTendstoZeroAtInf_iff d).mp hgrad
    have hev : ∀ᶠ p in cobounded (ℝ × ℝ) ⊓ 𝓟 diagSetᶜ,
        ‖fderiv ℝ d p‖ < ε / (2 * (b - a)) := by
      simpa only [dist_zero_right] using
        (Metric.tendsto_nhds.mp hgrad') (ε / (2 * (b - a))) (div_pos hε (by linarith))
    rw [Filter.eventually_inf_principal,
      (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ × ℝ)).eventually_iff] at hev
    obtain ⟨R, -, hR⟩ := hev
  · rw [eventually_atTop]
    refine ⟨max (b + 1) (R + 1), fun lam hlam ↦ by
      refine dist_sub_lt_of_grad_bound hd hab hε hR ?_ fun s hs ↦ ?_
      · linarith [le_max_right (b + 1) (R + 1), le_abs_self lam]
      · rw [uIcc_of_le hab.le] at hs
        linarith [hs.2, le_max_left (b + 1) (R + 1)]⟩
  · rw [eventually_atBot]
    refine ⟨min (a - 1) (-R - 1), fun lam hlam ↦ by
      refine dist_sub_lt_of_grad_bound hd hab hε hR ?_ fun s hs ↦ ?_
      · linarith [min_le_right (a - 1) (-R - 1), neg_le_abs lam]
      · rw [uIcc_of_le hab.le] at hs
        linarith [hs.1, min_le_left (a - 1) (-R - 1)]⟩

/-- Theorem `t_3` (`DR.tex` lines 1666–1677): hypotheses H1, H2, H3, and H4C ensure `d` is a
distance on `ℝ`. -/
theorem isDistance_of_gradTendstoZeroAtInf {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hpos : PosDefOffDiag d)
    (hsymm : IsSymmetricDist d) (hcross : CrossPartialNonnegOn d diagSetᶜ)
    (hgrad : GradTendstoZeroAtInf d) :
    IsDistance d :=
  isDistance_of_hasAsymptoticDiffBound hd hpos hsymm hcross
    (hasAsymptoticDiffBound_of_gradTendstoZeroAtInf hd hgrad)

/-- Theorem `t_4` (`DR.tex` lines 1679–1689): hypotheses H1, H2, H3, and H4D ensure `d` is a
distance on `ℝ`. -/
theorem isDistance_of_hasEqualInfLimits {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d diagSetᶜ) (hpos : PosDefOffDiag d)
    (hsymm : IsSymmetricDist d) (hcross : CrossPartialNonnegOn d diagSetᶜ)
    (hlim : HasEqualInfLimits d) :
    IsDistance d := by
  refine isDistance_of_hasAsymptoticDiffBound hd hpos hsymm hcross ?_
  rw [hasAsymptoticDiffBound_iff]
  intro a b _
  have hlim' := (hasEqualInfLimits_iff d).mp hlim
  obtain ⟨La, ha_bot, ha_top⟩ := hlim' a
  obtain ⟨Lb, hb_bot, hb_top⟩ := hlim' b
  exact ⟨Lb - La, Lb - La, hb_top.sub ha_top, hb_bot.sub ha_bot, le_rfl⟩

/-- Remark (`DR.tex` lines 1690–1696): under symmetry H2, hypothesis H4D is equivalent to H4D'.
-/
theorem hasEqualInfLimits_iff_hasEqualInfLimitsFirst {d : ℝ × ℝ → ℝ} (hsymm : IsSymmetricDist d) :
    HasEqualInfLimits d ↔ HasEqualInfLimitsFirst d := by
  have hsymm' := (isSymmetricDist_iff d).mp hsymm
  simp only [hasEqualInfLimits_iff, hasEqualInfLimitsFirst_iff]
  constructor <;> intro h c <;> obtain ⟨L, hbot, htop⟩ := h c <;>
    exact ⟨L, by simpa only [hsymm' c] using hbot, by simpa only [hsymm' c] using htop⟩

/-! ### Non-vacuity witness for Theorem `t_3`: `rootChordalDist` -/

/-- The root-chordal metric candidate on `ℝ`: `|y - x| / (√(1 + x²) + √(1 + y²))`. -/
noncomputable def rootChordalDist (p : ℝ × ℝ) : ℝ :=
  |p.2 - p.1| / (√(1 + p.1 ^ 2) + √(1 + p.2 ^ 2))

/-- Function-level unfolding lemma for `rootChordalDist`. -/
theorem rootChordalDist_def :
    rootChordalDist = fun p : ℝ × ℝ ↦ |p.2 - p.1| / (√(1 + p.1 ^ 2) + √(1 + p.2 ^ 2)) := by
  rfl

/-- Pointwise evaluation formula for `rootChordalDist`. -/
@[simp]
theorem rootChordalDist_apply (p : ℝ × ℝ) :
    rootChordalDist p = |p.2 - p.1| / (√(1 + p.1 ^ 2) + √(1 + p.2 ^ 2)) := by
  rfl

private noncomputable def signedRootChordal (p : ℝ × ℝ) : ℝ :=
  (p.2 - p.1) / (√(1 + p.1 ^ 2) + √(1 + p.2 ^ 2))

private theorem sqrt_one_add_sq_pos (t : ℝ) : 0 < √(1 + t ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

private theorem denom_pos (x y : ℝ) : 0 < √(1 + x ^ 2) + √(1 + y ^ 2) :=
  add_pos (sqrt_one_add_sq_pos x) (sqrt_one_add_sq_pos y)

private theorem contDiff_signedRootChordal : ContDiff ℝ 2 signedRootChordal := by
  have hsq : ContDiff ℝ 2 (fun t : ℝ ↦ √(1 + t ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity
  exact (contDiff_snd.sub contDiff_fst).div
    ((hsq.comp contDiff_fst).add (hsq.comp contDiff_snd)) fun p ↦ (denom_pos p.1 p.2).ne'

private theorem rootChordalDist_eventuallyEq_upper {p : ℝ × ℝ} (hp : p.1 < p.2) :
    rootChordalDist =ᶠ[𝓝 p] signedRootChordal := by
  filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hp] with q hq
  rw [rootChordalDist_apply, signedRootChordal, abs_of_pos (sub_pos.mpr hq)]

private theorem rootChordalDist_eventuallyEq_lower {p : ℝ × ℝ} (hp : p.2 < p.1) :
    rootChordalDist =ᶠ[𝓝 p] -signedRootChordal := by
  filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hp] with q hq
  rw [rootChordalDist_apply, Pi.neg_apply, signedRootChordal, abs_of_neg (sub_neg.mpr hq),
    neg_div]

/-- `rootChordalDist` is `C²` off the diagonal `Δ`. -/
theorem contDiffOn_rootChordalDist : ContDiffOn ℝ 2 rootChordalDist diagSetᶜ := by
  intro p hp
  rcases lt_or_gt_of_ne (mem_compl_diagSet.mp hp) with hlt | hgt
  · exact (contDiff_signedRootChordal.contDiffAt.congr_of_eventuallyEq
      (rootChordalDist_eventuallyEq_upper hlt)).contDiffWithinAt
  · exact (contDiff_signedRootChordal.neg.contDiffAt.congr_of_eventuallyEq
      (rootChordalDist_eventuallyEq_lower hgt)).contDiffWithinAt

/-- `rootChordalDist` satisfies H1 (`PosDefOffDiag`). -/
theorem posDefOffDiag_rootChordalDist : PosDefOffDiag rootChordalDist := by
  rw [posDefOffDiag_iff]
  refine ⟨fun x y hne ↦ ?_, fun x ↦ by simp⟩
  rw [rootChordalDist_apply]
  exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) (denom_pos x y)

/-- `rootChordalDist` satisfies H2 (`IsSymmetricDist`). -/
theorem isSymmetricDist_rootChordalDist : IsSymmetricDist rootChordalDist := by
  rw [isSymmetricDist_iff]
  intro x y
  rw [rootChordalDist_apply, rootChordalDist_apply, abs_sub_comm, add_comm]

private theorem hasDerivAt_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2)) (t / √(1 + t ^ 2)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have h2 := h1.sqrt (by positivity)
  have heq : (2 * t) / (2 * √(1 + t ^ 2)) = t / √(1 + t ^ 2) := by
    have hs := (sqrt_one_add_sq_pos t).ne'; field_simp
  rwa [heq] at h2

private theorem partial1_signedRootChordal (x y : ℝ) :
    partial1 signedRootChordal (x, y) =
      -(1 + x * y + √(1 + x ^ 2) * √(1 + y ^ 2)) /
        (√(1 + x ^ 2) * (√(1 + x ^ 2) + √(1 + y ^ 2)) ^ 2) := by
  rw [partial1_def]
  have hsx : √(1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hden : √(1 + x ^ 2) + √(1 + y ^ 2) ≠ 0 := (denom_pos x y).ne'
  have hnum : HasDerivAt (fun u : ℝ ↦ y - u) (-1) x := (hasDerivAt_id' x).const_sub y
  have hd : HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2) + √(1 + y ^ 2)) (x / √(1 + x ^ 2)) x :=
    (hasDerivAt_sqrt_one_add_sq x).add_const (√(1 + y ^ 2))
  have hq := hnum.fun_div hd hden
  simp only [signedRootChordal]
  rw [hq.deriv]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

private theorem one_add_mul_add_sqrt_pos (x y : ℝ) :
    0 < 1 + x * y + √(1 + x ^ 2) * √(1 + y ^ 2) := by
  have hmul : √(1 + x ^ 2) * √(1 + y ^ 2) = √((1 + x ^ 2) * (1 + y ^ 2)) :=
    (Real.sqrt_mul (by positivity) (1 + y ^ 2)).symm
  have hsq : (-x * y) ^ 2 < (1 + x ^ 2) * (1 + y ^ 2) := by nlinarith
  have hlt : -x * y < √((1 + x ^ 2) * (1 + y ^ 2)) := by
    by_cases hneg : -x * y ≤ 0
    · exact hneg.trans_lt (Real.sqrt_pos.mpr (by positivity))
    · have hpos : 0 < -x * y := not_le.mp hneg
      rw [← Real.sqrt_sq hpos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith [hmul]

private theorem crossPartial12_signedRootChordal (x y : ℝ) :
    crossPartial12 signedRootChordal (x, y) =
      (y - x) * (1 + x * y + √(1 + x ^ 2) * √(1 + y ^ 2)) /
        (√(1 + x ^ 2) * √(1 + y ^ 2) * (√(1 + x ^ 2) + √(1 + y ^ 2)) ^ 3) := by
  rw [crossPartial12_def, partial2_def]
  have heq : (fun t : ℝ ↦ partial1 signedRootChordal (x, t)) = fun t : ℝ ↦
      (-1 / √(1 + x ^ 2)) * ((1 + x * t + √(1 + x ^ 2) * √(1 + t ^ 2)) /
        (√(1 + x ^ 2) + √(1 + t ^ 2)) ^ 2) := by
    ext t; rw [partial1_signedRootChordal]
    have hsx := (sqrt_one_add_sq_pos x).ne'; have hden := (denom_pos x t).ne'; field_simp
  rw [heq]
  have hsx : √(1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hsy : √(1 + y ^ 2) ≠ 0 := (sqrt_one_add_sq_pos y).ne'
  have hden : √(1 + x ^ 2) + √(1 + y ^ 2) ≠ 0 := (denom_pos x y).ne'
  have hN : HasDerivAt (fun t : ℝ ↦ 1 + x * t + √(1 + x ^ 2) * √(1 + t ^ 2))
      (x + √(1 + x ^ 2) * (y / √(1 + y ^ 2))) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + x * t) x y := by
      simpa using ((hasDerivAt_id' y).const_mul x).const_add 1
    exact h1.add ((hasDerivAt_sqrt_one_add_sq y).const_mul _)
  have hD : HasDerivAt (fun t : ℝ ↦ (√(1 + x ^ 2) + √(1 + t ^ 2)) ^ 2)
      (2 * (√(1 + x ^ 2) + √(1 + y ^ 2)) * (y / √(1 + y ^ 2))) y := by
    have hsum := (hasDerivAt_sqrt_one_add_sq y).const_add (√(1 + x ^ 2))
    have hpow := (hasDerivAt_pow 2 (√(1 + x ^ 2) + √(1 + y ^ 2))).comp y hsum
    simpa [Function.comp_def, mul_assoc] using hpow
  have hfull := (hN.fun_div hD (pow_ne_zero 2 hden)).const_mul (-1 / √(1 + x ^ 2))
  rw [hfull.deriv]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

private theorem partial1_rootChordalDist_of_lt {x y : ℝ} (h : x < y) :
    partial1 rootChordalDist (x, y) = partial1 signedRootChordal (x, y) := by
  have hslice : (fun u ↦ rootChordalDist (u, y)) =ᶠ[𝓝 x] (fun u ↦ signedRootChordal (u, y)) :=
    (rootChordalDist_eventuallyEq_upper h).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)
  rw [partial1_def, partial1_def, hslice.deriv_eq]

private theorem partial1_rootChordalDist_of_gt {x y : ℝ} (h : y < x) :
    partial1 rootChordalDist (x, y) = -partial1 signedRootChordal (x, y) := by
  have hslice : (fun u ↦ rootChordalDist (u, y)) =ᶠ[𝓝 x] (fun u ↦ -signedRootChordal (u, y)) :=
    (rootChordalDist_eventuallyEq_lower h).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)
  rw [partial1_def, hslice.deriv_eq, deriv.fun_neg, partial1_def]

/-- `rootChordalDist` satisfies H3 (`CrossPartialNonnegOn` off `Δ`). -/
theorem crossPartialNonnegOn_rootChordalDist :
    CrossPartialNonnegOn rootChordalDist diagSetᶜ := by
  rw [crossPartialNonnegOn_iff]
  intro ⟨x, y⟩ hp
  have hnum_pos := one_add_mul_add_sqrt_pos x y
  have hsx := sqrt_one_add_sq_pos x
  have hsy := sqrt_one_add_sq_pos y
  have hden := denom_pos x y
  have hcp : crossPartial12 signedRootChordal (x, y) =
      deriv (fun t ↦ partial1 signedRootChordal (x, t)) y := by
    rw [crossPartial12_def, partial2_def]
  rcases lt_or_gt_of_ne (mem_compl_diagSet.mp hp) with hlt | hgt
  · have hslice2 : (fun t ↦ partial1 rootChordalDist (x, t)) =ᶠ[𝓝 y]
        (fun t ↦ partial1 signedRootChordal (x, t)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hlt] with t ht
      exact partial1_rootChordalDist_of_lt ht
    rw [crossPartial12_def, partial2_def, hslice2.deriv_eq, ← hcp,
      crossPartial12_signedRootChordal]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hlt.le) hnum_pos.le) (by positivity)
  · have hslice2 : (fun t ↦ partial1 rootChordalDist (x, t)) =ᶠ[𝓝 y]
        (fun t ↦ -partial1 signedRootChordal (x, t)) := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hgt] with t ht
      exact partial1_rootChordalDist_of_gt ht
    rw [crossPartial12_def, partial2_def, hslice2.deriv_eq, deriv.fun_neg, ← hcp,
      crossPartial12_signedRootChordal, ← neg_div]
    have hneg_num : 0 ≤ -(y - x) * (1 + x * y + √(1 + x ^ 2) * √(1 + y ^ 2)) := by
      have h1 : 0 ≤ x - y := sub_nonneg.mpr hgt.le; nlinarith
    have hdiv := div_nonneg hneg_num
      (mul_nonneg (mul_nonneg hsx.le hsy.le) (pow_nonneg hden.le 3))
    linarith [show -(y - x) * (1 + x * y + √(1 + x ^ 2) * √(1 + y ^ 2)) /
        (√(1 + x ^ 2) * √(1 + y ^ 2) * (√(1 + x ^ 2) + √(1 + y ^ 2)) ^ 3) =
      -((y - x) * (1 + x * y + √(1 + x ^ 2) * √(1 + y ^ 2))) /
        (√(1 + x ^ 2) * √(1 + y ^ 2) * (√(1 + x ^ 2) + √(1 + y ^ 2)) ^ 3) by ring]

private theorem abs_partial1_signedRootChordal_le (x y : ℝ) :
    |partial1 signedRootChordal (x, y)| ≤ 2 / (√(1 + x ^ 2) + √(1 + y ^ 2)) := by
  have hsx := sqrt_one_add_sq_pos x
  have hsy := sqrt_one_add_sq_pos y
  have hden := denom_pos x y
  have hx_le : |x| ≤ √(1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hy_le : |y| ≤ √(1 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hnum_le : |1 + x * y + √(1 + x ^ 2) * √(1 + y ^ 2)| ≤
      2 * √(1 + x ^ 2) * (√(1 + x ^ 2) + √(1 + y ^ 2)) := by
    rw [abs_of_pos (one_add_mul_add_sqrt_pos x y)]
    have hxy_le : x * y ≤ |x| * |y| := (le_abs_self (x * y)).trans (by rw [abs_mul])
    have hxy_bound : |x| * |y| ≤ √(1 + x ^ 2) * √(1 + y ^ 2) :=
      mul_le_mul hx_le hy_le (abs_nonneg y) hsx.le
    have hsqx : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg x]
  rw [partial1_signedRootChordal, abs_div, abs_neg, abs_of_pos (mul_pos hsx (pow_pos hden 2)),
    div_le_div_iff₀ (mul_pos hsx (pow_pos hden 2)) hden]
  calc |1 + x * y + √(1 + x ^ 2) * √(1 + y ^ 2)| * (√(1 + x ^ 2) + √(1 + y ^ 2))
      ≤ 2 * √(1 + x ^ 2) * (√(1 + x ^ 2) + √(1 + y ^ 2)) * (√(1 + x ^ 2) + √(1 + y ^ 2)) :=
        mul_le_mul_of_nonneg_right hnum_le hden.le
    _ = 2 * (√(1 + x ^ 2) * (√(1 + x ^ 2) + √(1 + y ^ 2)) ^ 2) := by ring

/-- `rootChordalDist` satisfies H4C (`GradTendstoZeroAtInf`). -/
theorem gradTendstoZeroAtInf_rootChordalDist : GradTendstoZeroAtInf rootChordalDist := by
  have hdiff_on : DifferentiableOn ℝ rootChordalDist diagSetᶜ :=
    contDiffOn_rootChordalDist.differentiableOn (by norm_num)
  rw [gradTendstoZeroAtInf_iff_partials hdiff_on, ← Metric.cobounded_eq_cocompact,
    Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_inf_principal,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ × ℝ)).eventually_iff]
  refine ⟨2 / ε, trivial, fun p hp_mem hp_off ↦ ?_⟩
  have hp_norm : 2 / ε < ‖p‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp_mem
  have hnorm_pos : 0 < ‖p‖ := (div_pos (by norm_num) hε).trans hp_norm
  have hsx := sqrt_one_add_sq_pos p.1
  have hsy := sqrt_one_add_sq_pos p.2
  have hnorm_le_den : ‖p‖ ≤ √(1 + p.1 ^ 2) + √(1 + p.2 ^ 2) := by
    have h1 : |p.1| ≤ √(1 + p.1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have h2 : |p.2| ≤ √(1 + p.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (h1.trans (le_add_of_nonneg_right hsy.le))
      (h2.trans (le_add_of_nonneg_left hsx.le))
  have hp1_le : |partial1 rootChordalDist p| ≤ 2 / (√(1 + p.1 ^ 2) + √(1 + p.2 ^ 2)) := by
    rcases lt_or_gt_of_ne (mem_compl_diagSet.mp hp_off) with hlt | hgt
    · rw [partial1_rootChordalDist_of_lt hlt]; exact abs_partial1_signedRootChordal_le p.1 p.2
    · rw [partial1_rootChordalDist_of_gt hgt, abs_neg]
      exact abs_partial1_signedRootChordal_le p.1 p.2
  have hp2_le : |partial2 rootChordalDist p| ≤ 2 / (√(1 + p.1 ^ 2) + √(1 + p.2 ^ 2)) := by
    have hsymm' := (isSymmetricDist_iff rootChordalDist).mp isSymmetricDist_rootChordalDist
    have hswap : (fun t ↦ rootChordalDist (p.1, t)) = fun t ↦ rootChordalDist (t, p.1) :=
      funext fun t ↦ hsymm' p.1 t
    have hp2_eq :
        deriv (fun s ↦ rootChordalDist (s, p.1)) p.2 = partial1 rootChordalDist (p.2, p.1) := by
      rw [partial1_def]
    rw [partial2_def, hswap, hp2_eq]
    rcases lt_or_gt_of_ne (mem_compl_diagSet.mp hp_off).symm with hlt | hgt
    · rw [partial1_rootChordalDist_of_lt hlt]
      simpa only [add_comm] using abs_partial1_signedRootChordal_le p.2 p.1
    · rw [partial1_rootChordalDist_of_gt hgt, abs_neg]
      simpa only [add_comm] using abs_partial1_signedRootChordal_le p.2 p.1
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
  calc max |partial1 rootChordalDist p| |partial2 rootChordalDist p|
      ≤ 2 / (√(1 + p.1 ^ 2) + √(1 + p.2 ^ 2)) := max_le hp1_le hp2_le
    _ ≤ 2 / ‖p‖ := div_le_div_of_nonneg_left (by norm_num) hnorm_pos hnorm_le_den
    _ < ε := by rw [div_lt_iff₀ hnorm_pos]; linarith [(div_lt_iff₀ hε).mp hp_norm]

/-- Non-vacuity witness for Theorem `t_3`: `rootChordalDist` is a distance on `ℝ`. -/
theorem isDistance_rootChordalDist : IsDistance rootChordalDist :=
  isDistance_of_gradTendstoZeroAtInf contDiffOn_rootChordalDist posDefOffDiag_rootChordalDist
    isSymmetricDist_rootChordalDist crossPartialNonnegOn_rootChordalDist
    gradTendstoZeroAtInf_rootChordalDist

end Papers.arxiv_2305_13251

end
