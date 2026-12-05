module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "The role of convection in the existence of wavefronts for biased movements",
   arXiv:2304.02305, https://arxiv.org/abs/2304.02305. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02305.Defs

import Papers.arxiv_2304_02305.BVPSubproblems
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict Monotonicity and Backward Reduction for Wavefront Profiles

This file proves that every decreasing wavefront profile of the forward-backward-forward bistable
reaction-diffusion-convection equation takes values strictly inside `(0, 1)`, has strictly
negative derivative wherever `D(φ(ξ)) ≠ 0`, is strictly decreasing on `ℝ`, and induces a solution
`z` of the reduced singular first-order boundary value problem on `[0, 1]` with the same speed.

## Main declarations

- `IsWavefront.mem_Ioo`: every wavefront profile satisfies `φ ξ ∈ Ioo 0 1` for all `ξ`.
- `IsWavefront.deriv_neg_of_D_ne_zero`: `deriv φ ξ < 0` whenever `D (φ ξ) ≠ 0`.
- `IsWavefront.strictAnti`: every wavefront profile is strictly decreasing on `ℝ`.
- `IsWavefront.exists_isSingularBVP`: backward reduction from a wavefront profile `φ` to a
  solution `z` of the singular first-order BVP on `[0, 1]`.

## Source correspondence

Formalizes the monotonicity remark and backward reduction from Section 3 (`\label{s:tools}`) of
`BCM5-arxiv-april2023.tex` (`arXiv:2304.02305`):
- Remark `\ref{r:phi-dec}`: `IsWavefront.mem_Ioo`, `IsWavefront.deriv_neg_of_D_ne_zero`,
  `IsWavefront.strictAnti`.
- Theorem `\ref{t:solvability}` (backward direction): `IsWavefront.exists_isSingularBVP`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Set Topology

namespace Papers.arxiv_2304_02305

/-! ## Section 1: Private Analytical Helpers -/

private lemma derivWithin_f_continuousOn {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
  (isForwardBackwardBistable_iff.mp hfb).2.2.2.2.1.continuousOn_derivWithin
    (uniqueDiffOn_Icc zero_lt_one) le_rfl

private lemma derivWithin_f_eq_deriv {f : ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    derivWithin f (Icc 0 1) u = deriv f u :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)

private lemma continuousOn_const_sub (c : ℝ) (s : Set ℝ) :
    ContinuousOn (fun t : ℝ ↦ c - t) s :=
  (continuous_const.sub continuous_id).continuousOn

private lemma exists_abs_le_mul_dist_of_contDiffOn {F : ℝ → ℝ} {p : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc (0 : ℝ) 1)) (hp : p ∈ Icc (0 : ℝ) 1) (hFp : F p = 0) :
    ∃ L ≥ 0, ∀ u ∈ Icc (0 : ℝ) 1, |F u| ≤ L * |u - p| := by
  have hd_cont : ContinuousOn (derivWithin F (Icc 0 1)) (Icc 0 1) :=
    hF.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  refine ⟨max M 0, le_max_right M 0, fun u hu ↦ ?_⟩
  rcases eq_or_ne u p with rfl | hne
  · simp [hFp]
  · have hbound : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
        |F b - F a| ≤ max M 0 * (b - a) := fun {a b} ha hb hab ↦ by
      have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
      obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hab
        (hF.continuousOn.mono hsub) fun x hx ↦
          ((hF.differentiableOn one_ne_zero).differentiableAt
            (Icc_mem_nhds (ha.1.trans_lt hx.1) (hx.2.trans_le hb.2))).hasDerivAt
      have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩
      have hdt : |deriv F t| ≤ max M 0 := by
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht_ioo.1 ht_ioo.2)]
        have h1 : |derivWithin F (Icc 0 1) t| ≤ M := by
          simpa [Real.norm_eq_abs] using hM t (Ioo_subset_Icc_self ht_ioo)
        exact h1.trans (le_max_left M 0)
      have heq : F b - F a = deriv F t * (b - a) := by
        have h1 := hslope.symm
        rwa [div_eq_iff (sub_pos.mpr hab).ne'] at h1
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right hdt (sub_pos.mpr hab).le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb := hbound hu hp hlt
      rw [hFp, zero_sub, abs_neg] at hb
      rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    · have hb := hbound hp hu hgt
      rw [hFp, sub_zero] at hb
      rwa [abs_of_pos (sub_pos.mpr hgt)]

private lemma continuousOn_Icc_of_tendsto {a b : ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hioo : ContinuousOn F (Ioo a b))
    (ha : Tendsto F (𝓝[>] a) (𝓝 (F a))) (hb : Tendsto F (𝓝[<] b) (𝓝 (F b))) :
    ContinuousOn F (Icc a b) := fun x hx ↦ by
  rcases hx.1.eq_or_lt with hax | hax
  · rw [← hax]
    have hnhds : 𝓝[Icc a b] a = 𝓝[≥] a := nhdsWithin_eq_iff_eventuallyEqSet.mpr <|
      Filter.eventually_of_mem (Iio_mem_nhds hab) fun y hy ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy.le⟩⟩
    have hIci : insert a (Ioi a) = Ici a := by ext y; simp [le_iff_eq_or_lt]
    rw [ContinuousWithinAt, hnhds, ← hIci, nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨tendsto_pure_nhds F a, ha⟩
  · rcases hx.2.eq_or_lt with hxb | hxb
    · rw [hxb]
      have hnhds : 𝓝[Icc a b] b = 𝓝[≤] b := nhdsWithin_eq_iff_eventuallyEqSet.mpr <|
        Filter.eventually_of_mem (Ioi_mem_nhds hab) fun y hy ↦
          ⟨fun h ↦ h.2, fun h ↦ ⟨hy.le, h⟩⟩
      have hIic : insert b (Iio b) = Iic b := by ext y; simp [le_iff_eq_or_lt]
      rw [ContinuousWithinAt, hnhds, ← hIic, nhdsWithin_insert]
      exact tendsto_sup.mpr ⟨tendsto_pure_nhds F b, hb⟩
    · exact (hioo.continuousAt (Ioo_mem_nhds hax hxb)).continuousWithinAt

private lemma not_tendsto_atTop_of_le_const_Ioo {a b C : ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hle : ∀ x ∈ Ioo a b, F x ≤ C) :
    ¬ Tendsto F (𝓝[<] b) atTop := fun ht ↦ by
  have hev := ht.eventually (eventually_gt_atTop C)
  obtain ⟨x, hx1, hx2⟩ := (hev.and (Ioo_mem_nhdsLT hab)).exists
  exact (hle x hx2).not_gt hx1

private lemma deriv_eq_zero_of_const_on_Iic {x₀ d : ℝ} {φ : ℝ → ℝ}
    (hd : HasDerivAt φ d x₀) (hconst : ∀ x ≤ x₀, φ x = φ x₀) : d = 0 := by
  have h1 : Tendsto (slope φ x₀) (𝓝[<] x₀) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_lt hx)
  have h0 : Tendsto (slope φ x₀) (𝓝[<] x₀) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [slope_def_field, hconst x (le_of_lt hx)]
  exact tendsto_nhds_unique h1 h0

private lemma deriv_eq_zero_of_const_on_Ici {x₀ d : ℝ} {φ : ℝ → ℝ}
    (hd : HasDerivAt φ d x₀) (hconst : ∀ x ≥ x₀, φ x = φ x₀) : d = 0 := by
  have h1 : Tendsto (slope φ x₀) (𝓝[>] x₀) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx)
  have h0 : Tendsto (slope φ x₀) (𝓝[>] x₀) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [slope_def_field, hconst x (le_of_lt hx)]
  exact tendsto_nhds_unique h1 h0

private lemma tendsto_sSup_of_strictAntiOn_bddAbove {a b M : ℝ} {ζ : ℝ → ℝ}
    (hab : a < b) (hanti : StrictAntiOn ζ (Ioo a b)) (hbdd : ∀ u ∈ Ioo a b, ζ u ≤ M) :
    Tendsto ζ (𝓝[>] a) (𝓝 (sSup (ζ '' Ioo a b))) := by
  have hne : (ζ '' Ioo a b).Nonempty :=
    ⟨ζ ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hba : BddAbove (ζ '' Ioo a b) := ⟨M, by rintro _ ⟨u, hu, rfl⟩; exact hbdd u hu⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨y, ⟨u₀, hu₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
  refine ⟨u₀ - a, sub_pos.mpr hu₀.1, fun u hu hdist ↦ ?_⟩
  have hu_ioo : u ∈ Ioo a u₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu)] at hdist
    exact ⟨hu, by linarith⟩
  have hu_ab : u ∈ Ioo a b := ⟨hu_ioo.1, hu_ioo.2.trans hu₀.2⟩
  have hgt : ζ u₀ < ζ u := hanti hu_ab hu₀ hu_ioo.2
  have hle : ζ u ≤ sSup (ζ '' Ioo a b) := le_csSup hba ⟨u, hu_ab, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_sInf_of_strictAntiOn_bddBelow {a b m : ℝ} {ζ : ℝ → ℝ}
    (hab : a < b) (hanti : StrictAntiOn ζ (Ioo a b)) (hbdd : ∀ u ∈ Ioo a b, m ≤ ζ u) :
    Tendsto ζ (𝓝[<] b) (𝓝 (sInf (ζ '' Ioo a b))) := by
  have hne : (ζ '' Ioo a b).Nonempty :=
    ⟨ζ ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hbb : BddBelow (ζ '' Ioo a b) := ⟨m, by rintro _ ⟨u, hu, rfl⟩; exact hbdd u hu⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨y, ⟨u₀, hu₀, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  refine ⟨b - u₀, sub_pos.mpr hu₀.2, fun u hu hdist ↦ ?_⟩
  have hu_ioo : u ∈ Ioo u₀ b := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu)] at hdist
    exact ⟨by linarith, hu⟩
  have hu_ab : u ∈ Ioo a b := ⟨hu₀.1.trans hu_ioo.1, hu_ioo.2⟩
  have hlt : ζ u < ζ u₀ := hanti hu₀ hu_ab hu_ioo.1
  have hge : sInf (ζ '' Ioo a b) ≤ ζ u := csInf_le hbb ⟨u, hu_ab, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_atBot_sSup_of_antitoneOn {ξ₀ B : ℝ} {I : ℝ → ℝ}
    (hanti : AntitoneOn I (Iic ξ₀)) (hbdd : ∀ a ≤ ξ₀, I a ≤ B) :
    ∃ L, Tendsto I atBot (𝓝 L) := by
  have hne : (I '' Iic ξ₀).Nonempty := ⟨I ξ₀, ξ₀, le_rfl, rfl⟩
  have hba : BddAbove (I '' Iic ξ₀) := ⟨B, by rintro _ ⟨a, ha, rfl⟩; exact hbdd a ha⟩
  refine ⟨sSup (I '' Iic ξ₀), Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_atBot.mpr ?_⟩
  obtain ⟨y, ⟨a₀, ha₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
  refine ⟨a₀, fun a ha ↦ ?_⟩
  have ha_le : a ≤ ξ₀ := ha.trans ha₀
  have hge : I a₀ ≤ I a := hanti ha_le ha₀ ha
  have hle : I a ≤ sSup (I '' Iic ξ₀) := le_csSup hba ⟨a, ha_le, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_atTop_sSup_of_monotoneOn {ξ₀ B : ℝ} {J : ℝ → ℝ}
    (hmono : MonotoneOn J (Ici ξ₀)) (hbdd : ∀ b ≥ ξ₀, J b ≤ B) :
    ∃ L, Tendsto J atTop (𝓝 L) := by
  have hne : (J '' Ici ξ₀).Nonempty := ⟨J ξ₀, ξ₀, le_rfl, rfl⟩
  have hba : BddAbove (J '' Ici ξ₀) := ⟨B, by rintro _ ⟨b, hb, rfl⟩; exact hbdd b hb⟩
  refine ⟨sSup (J '' Ici ξ₀), Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_atTop.mpr ?_⟩
  obtain ⟨y, ⟨b₀, hb₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
  refine ⟨b₀, fun b hb ↦ ?_⟩
  have hb_ge : ξ₀ ≤ b := hb₀.trans hb
  have hge : J b₀ ≤ J b := hmono hb₀ hb_ge hb
  have hle : J b ≤ sSup (J '' Ici ξ₀) := le_csSup hba ⟨b, hb_ge, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma isSingularSubSol_sub1_of_z {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcont : ContinuousOn z (Icc 0 α))
    (hspec : ∀ u ∈ Ioo 0 α, z u < 0 ∧ HasDerivAt z (deriv f u - c - D u * g u / z u) u) :
    IsSingularSubSol 0 α (hSub1 α f) (QSub1 α D g) (-c) (fun t ↦ z (α - t)) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have hα1 : α < 1 := h.2.1.trans (h.2.2.1.trans h.2.2.2.1)
  rw [IsSingularSubSol_iff]
  refine ⟨hcont.comp (continuousOn_const_sub α (Icc 0 α))
    (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩), fun t ht ↦ ?_⟩
  have hu : α - t ∈ Ioo 0 α := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨(hspec (α - t) hu).1, ?_⟩
  have hd := (hspec (α - t) hu).2.comp t (by simpa using (hasDerivAt_id t).const_sub α)
  have hval : (deriv f (α - t) - c - D (α - t) * g (α - t) / z (α - t)) * (-1) =
      hSub1 α f t - (-c) - QSub1 α D g t / z (α - t) := by
    rw [hSub1_def, QSub1_def, DSub1_def, gSub1_def,
      derivWithin_f_eq_deriv ⟨hu.1, hu.2.trans hα1⟩]; ring
  rwa [hval] at hd

private lemma isSingularSubSol_sub2_of_z {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcont : ContinuousOn z (Icc α γ))
    (hspec : ∀ u ∈ Ioo α γ, 0 < z u ∧ HasDerivAt z (deriv f u - c - D u * g u / z u) u) :
    IsSingularSubSol α γ (hSub2 f) (QSub2 D g) (-c) (fun t ↦ -z t) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have hγ1 : γ < 1 := h.2.2.1.trans h.2.2.2.1
  rw [IsSingularSubSol_iff]
  refine ⟨hcont.neg, fun t ht ↦ ⟨neg_lt_zero.mpr (hspec t ht).1, ?_⟩⟩
  have hd := (hspec t ht).2.neg
  have hval : -(deriv f t - c - D t * g t / z t) =
      hSub2 f t - (-c) - QSub2 D g t / (-z t) := by
    rw [hSub2_def, QSub2_def, DSub2_def, gSub2_def, neg_mul_neg,
      derivWithin_f_eq_deriv ⟨h.1.trans ht.1, ht.2.trans hγ1⟩, div_neg]; ring
  rwa [hval] at hd

private lemma isSingularSubSol_sub3_of_z {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcont : ContinuousOn z (Icc γ β))
    (hspec : ∀ u ∈ Ioo γ β, 0 < z u ∧ HasDerivAt z (deriv f u - c - D u * g u / z u) u) :
    IsSingularSubSol γ β (hSub3 γ β f) (QSub3 γ β D g) c (fun t ↦ -z (γ + β - t)) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0γ : 0 < γ := h.1.trans h.2.1
  rw [IsSingularSubSol_iff]
  refine ⟨(hcont.comp (continuousOn_const_sub (γ + β) (Icc γ β))
    (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)).neg, fun t ht ↦ ?_⟩
  have hu : γ + β - t ∈ Ioo γ β := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨neg_lt_zero.mpr (hspec (γ + β - t) hu).1, ?_⟩
  have hd := ((hspec (γ + β - t) hu).2.comp t
    (by simpa using (hasDerivAt_id t).const_sub (γ + β))).neg
  have hval : -((deriv f (γ + β - t) - c -
        D (γ + β - t) * g (γ + β - t) / z (γ + β - t)) * (-1)) =
      hSub3 γ β f t - c - QSub3 γ β D g t / (-z (γ + β - t)) := by
    rw [hSub3_def, QSub3_def, DSub3_def, gSub3_def, neg_mul,
      derivWithin_f_eq_deriv ⟨h0γ.trans hu.1, hu.2.trans h.2.2.2.1⟩, div_neg, neg_div]; ring
  rwa [hval] at hd

private lemma isSingularSubSol_sub4_of_z {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcont : ContinuousOn z (Icc β 1))
    (hspec : ∀ u ∈ Ioo β 1, z u < 0 ∧ HasDerivAt z (deriv f u - c - D u * g u / z u) u) :
    IsSingularSubSol β 1 (hSub4 f) (QSub4 D g) c z := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0β : 0 < β := h.1.trans (h.2.1.trans h.2.2.1)
  rw [IsSingularSubSol_iff]
  refine ⟨hcont, fun t ht ↦ ⟨(hspec t ht).1, ?_⟩⟩
  have hd := (hspec t ht).2
  have hval : deriv f t - c - D t * g t / z t = hSub4 f t - c - QSub4 D g t / z t := by
    rw [hSub4_def, QSub4_def, derivWithin_f_eq_deriv ⟨h0β.trans ht.1, ht.2⟩]
  rwa [hval] at hd

private lemma sub_h_cont {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn (hSub1 α f) (Icc 0 α) ∧ ContinuousOn (hSub2 f) (Icc α γ) ∧
      ContinuousOn (hSub3 γ β f) (Icc γ β) ∧ ContinuousOn (hSub4 f) (Icc β 1) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  have hfc := derivWithin_f_continuousOn hfb
  have h1 : hSub1 α f = fun t ↦ -derivWithin f (Icc 0 1) (α - t) := funext (hSub1_def α f)
  have h2 : hSub2 f = fun t ↦ -derivWithin f (Icc 0 1) t := funext (hSub2_def f)
  have h3 : hSub3 γ β f = fun t ↦ derivWithin f (Icc 0 1) (γ + β - t) := funext (hSub3_def γ β f)
  have h4 : hSub4 f = derivWithin f (Icc 0 1) := funext (hSub4_def f)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    exact (hfc.comp (continuousOn_const_sub α (Icc 0 α))
      (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, hαγ, hγβ, hβ1]⟩)).neg
  · rw [h2]
    exact (hfc.mono (Icc_subset_Icc h0α.le (hγβ.trans hβ1).le)).neg
  · rw [h3]
    exact hfc.comp (continuousOn_const_sub (γ + β) (Icc γ β))
      (fun t ht ↦ ⟨by linarith [ht.2, h0α, hαγ], by linarith [ht.1, hβ1]⟩)
  · rw [h4]
    exact hfc.mono (Icc_subset_Icc (h0α.trans (hαγ.trans hγβ)).le le_rfl)

private lemma sub_Q_linear_bounds {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    (∃ L ≥ 0, ∀ u ∈ Icc 0 α, QSub1 α D g u ≤ L * (α - u)) ∧
    (∃ L ≥ 0, ∀ u ∈ Icc γ β, QSub3 γ β D g u ≤ L * (β - u)) ∧
    (∃ L ≥ 0, ∀ u ∈ Icc β 1, QSub4 D g u ≤ L * (1 - u)) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  have hDg : ContDiffOn ℝ 1 (fun u ↦ D u * g u) (Icc 0 1) :=
    h.2.2.2.2.2.1.mul h.2.2.2.2.2.2.2.2.2.1
  obtain ⟨L0, hL0, hb0⟩ := exists_abs_le_mul_dist_of_contDiffOn hDg ⟨le_rfl, zero_le_one⟩
    (by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.1])
  obtain ⟨Lγ, hLγ, hbγ⟩ := exists_abs_le_mul_dist_of_contDiffOn hDg
    ⟨(h0α.trans hαγ).le, (hγβ.trans hβ1).le⟩ (by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
  obtain ⟨L1, hL1, hb1⟩ := exists_abs_le_mul_dist_of_contDiffOn hDg ⟨zero_le_one, le_rfl⟩
    (by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
  refine ⟨⟨L0, hL0, fun u hu ↦ ?_⟩, ⟨Lγ, hLγ, fun u hu ↦ ?_⟩, ⟨L1, hL1, fun u hu ↦ ?_⟩⟩
  · rw [QSub1_def, DSub1_def, gSub1_def, mul_neg]
    have hle := hb0 (α - u) ⟨by linarith [hu.2], by linarith [hu.1, hαγ, hγβ, hβ1]⟩
    rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr hu.2)] at hle
    exact (neg_le_abs _).trans hle
  · rw [QSub3_def, DSub3_def, gSub3_def, neg_mul]
    have hle := hbγ (γ + β - u) ⟨by linarith [hu.2, h0α, hαγ], by linarith [hu.1, hβ1]⟩
    rw [show γ + β - u - γ = β - u by ring, abs_of_nonneg (sub_nonneg.mpr hu.2)] at hle
    exact (neg_le_abs _).trans hle
  · rw [QSub4_def]
    have hle := hb1 u ⟨by linarith [hu.1, h0α, hαγ, hγβ], hu.2⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub] at hle
    exact (le_abs_self _).trans hle

/-! ## Section 2: Strict Monotonicity and Backward Reduction (`IsWavefront → IsSingularBVP`) -/

private lemma IsWavefront.deriv_nonpos {f D g φ : ℝ → ℝ} {c : ℝ}
    (hφ : IsWavefront f D g c φ) (x : ℝ) : deriv φ x ≤ 0 := by
  have hanti := (isWavefront_iff.mp hφ).2.1
  by_cases hd : DifferentiableAt ℝ φ x
  · have ht : Tendsto (slope φ x) (𝓝[>] x) (𝓝 (deriv φ x)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
        (nhdsWithin_mono x fun _ hy ↦ ne_of_gt hy)
    refine le_of_tendsto ht (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti hy.le)) (sub_pos.mpr hy).le
  · rw [deriv_zero_of_not_differentiableAt hd]

private lemma IsWavefront.deriv_neg_of_mem_ne {α γ β c : ℝ} {f D g φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hφ : IsWavefront f D g c φ)
    {ξ : ℝ} (hmem : φ ξ ∈ Ioo (0 : ℝ) 1) (hα : φ ξ ≠ α) (hγ : φ ξ ≠ γ) (hβ : φ ξ ≠ β) :
    deriv φ ξ < 0 := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have hD : D (φ ξ) ≠ 0 := by
    rcases lt_trichotomy (φ ξ) α with h1 | h1 | hgt
    · exact (h.2.2.2.2.2.2.1 (φ ξ) ⟨hmem.1.le, h1⟩).ne'
    · exact False.elim (hα h1)
    · rcases lt_trichotomy (φ ξ) β with h2 | h2 | h3
      · exact (h.2.2.2.2.2.2.2.1 (φ ξ) ⟨hgt, h2⟩).ne
      · exact False.elim (hβ h2)
      · exact (h.2.2.2.2.2.2.2.2.1 (φ ξ) ⟨h3, hmem.2.le⟩).ne'
  have hg_ne : g (φ ξ) ≠ 0 := by
    rcases lt_trichotomy (φ ξ) γ with h1 | h1 | h2
    · exact (h.2.2.2.2.2.2.2.2.2.2.1 (φ ξ) ⟨hmem.1, h1⟩).ne
    · exact False.elim (hγ h1)
    · exact (h.2.2.2.2.2.2.2.2.2.2.2.1 (φ ξ) ⟨h2, hmem.2⟩).ne'
  refine lt_of_le_of_ne (hφ.deriv_nonpos ξ) fun hzero ↦ ?_
  have hflux_d := hφ.hasDerivAt_flux_of_D_ne_zero h.2.2.2.2.1 hfb.continuousOn_g hD hmem
  rw [hzero, mul_zero, zero_sub] at hflux_d
  have hD_cont : Continuous (fun x ↦ D (φ x)) :=
    hfb.continuousOn_D.comp_continuous (isWavefront_iff.mp hφ).1 (isWavefront_iff.mp hφ).2.2.1
  have hd0 : -g (φ ξ) = 0 := by
    rcases lt_or_gt_of_ne hD with hDneg | hDpos
    · have hmin : IsLocalMin (fun x ↦ D (φ x) * deriv φ x) ξ := by
        filter_upwards [(isOpen_lt hD_cont continuous_const).mem_nhds hDneg] with x hx
        rw [hzero, mul_zero]
        exact mul_nonneg_of_nonpos_of_nonpos hx.le (hφ.deriv_nonpos x)
      exact hmin.hasDerivAt_eq_zero hflux_d
    · have hmax : IsLocalMax (fun x ↦ D (φ x) * deriv φ x) ξ := by
        filter_upwards [(isOpen_lt continuous_const hD_cont).mem_nhds hDpos] with x hx
        rw [hzero, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hx.le (hφ.deriv_nonpos x)
      exact hmax.hasDerivAt_eq_zero hflux_d
  exact hg_ne (neg_eq_zero.mp hd0)

private lemma IsWavefront.eq_gamma_of_eq_of_lt {α γ β c : ℝ} {f D g φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hφ : IsWavefront f D g c φ)
    {ξ₁ ξ₂ : ℝ} (hlt : ξ₁ < ξ₂) (heq : φ ξ₁ = φ ξ₂) (hmem : φ ξ₁ ∈ Ioo (0 : ℝ) 1) :
    φ ξ₁ = γ := by
  obtain ⟨_, hanti, _, _, _, _, _, hint⟩ := isWavefront_iff.mp hφ
  have hconst : ∀ x ∈ Icc ξ₁ ξ₂, φ x = φ ξ₁ := fun x hx ↦
    le_antisymm (hanti hx.1) (heq ▸ hanti hx.2)
  by_contra hγ
  by_cases hα : φ ξ₁ = α
  · have hid := hint ξ₁ ξ₂
    have hint_g : ∫ ξ in ξ₁..ξ₂, g (φ ξ) = (ξ₂ - ξ₁) * g α := by
      have hc : ∫ ξ in ξ₁..ξ₂, g (φ ξ) = ∫ _ in ξ₁..ξ₂, g α :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hlt.le] at hx; rw [hconst x hx, hα]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
    rw [← heq, hα, hfb.D_alpha_eq_zero, hint_g] at hid
    have hmul : (ξ₂ - ξ₁) * g α = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · exact hfb.g_alpha_neg.ne h2
  · by_cases hβ : φ ξ₁ = β
    · have hid := hint ξ₁ ξ₂
      have hint_g : ∫ ξ in ξ₁..ξ₂, g (φ ξ) = (ξ₂ - ξ₁) * g β := by
        have hc : ∫ ξ in ξ₁..ξ₂, g (φ ξ) = ∫ _ in ξ₁..ξ₂, g β :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le hlt.le] at hx; rw [hconst x hx, hβ]
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]
      rw [← heq, hβ, hfb.D_beta_eq_zero, hint_g] at hid
      have hmul : (ξ₂ - ξ₁) * g β = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · linarith
      · exact hfb.g_beta_pos.ne' h2
    · let m : ℝ := (ξ₁ + ξ₂) / 2
      have hm_icc : m ∈ Icc ξ₁ ξ₂ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hm_eq : φ m = φ ξ₁ := hconst m hm_icc
      have hneg := hφ.deriv_neg_of_mem_ne hfb (hm_eq ▸ hmem) (hm_eq ▸ hα) (hm_eq ▸ hγ)
        (hm_eq ▸ hβ)
      have hev : φ =ᶠ[𝓝 m] fun _ ↦ φ ξ₁ := Filter.eventually_of_mem
        (Ioo_mem_nhds (by dsimp [m]; linarith) (by dsimp [m]; linarith))
        fun x hx ↦ hconst x (Ioo_subset_Icc_self hx)
      have hzero : deriv φ m = 0 := by rw [hev.deriv_eq, deriv_const]
      linarith

private lemma IsWavefront.exists_eq_of_mem_Ioo {f D g φ : ℝ → ℝ} {c : ℝ}
    (hφ : IsWavefront f D g c φ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ ξ : ℝ, φ ξ = u := by
  obtain ⟨hcont, _, _, hbot, htop, _, _, _⟩ := isWavefront_iff.mp hφ
  obtain ⟨a, ha⟩ := (hbot.eventually (Ioi_mem_nhds hu.2)).exists
  obtain ⟨b, hb⟩ := ((htop.eventually (Iio_mem_nhds hu.1)).and (eventually_gt_atTop a)).exists
  obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc' hb.2.le hcont.continuousOn ⟨hb.1.le, ha.le⟩
  exact ⟨ξ, hξ⟩

private lemma IsWavefront.backward_inv_deriv {α γ β c : ℝ} {f D g φ ζ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hφ : IsWavefront f D g c φ)
    {a b u : ℝ} (hab : Ioo a b ⊆ Ioo (0 : ℝ) 1 \ {γ})
    (hD_ne : ∀ v ∈ Ioo a b, D v ≠ 0) (hu : u ∈ Ioo a b)
    (hφζ : ∀ v ∈ Ioo a b, φ (ζ v) = v)
    (hanti : StrictAntiOn ζ (Ioo a b)) :
    HasDerivAt ζ (deriv φ (ζ u))⁻¹ u ∧
      HasDerivAt (fun v ↦ D v * deriv φ (ζ v))
        (deriv f u - c - D u * g u / (D u * deriv φ (ζ u))) u := by
  have h := isForwardBackwardBistable_iff.mp hfb
  obtain ⟨hcont, hanti_φ, _, _, _, hreg, _, _⟩ := isWavefront_iff.mp hφ
  have hDu : D u ≠ 0 := hD_ne u hu
  have hφζu : φ (ζ u) = u := hφζ u hu
  have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := (hab hu).1
  have hu_ne : u ≠ α ∧ u ≠ γ ∧ u ≠ β :=
    ⟨fun he ↦ hDu (he ▸ hfb.D_alpha_eq_zero), (hab hu).2,
      fun he ↦ hDu (he ▸ hfb.D_beta_eq_zero)⟩
  have hderiv_neg : deriv φ (ζ u) < 0 :=
    hφ.deriv_neg_of_mem_ne hfb (by rw [hφζu]; exact hu_ioo) (by rw [hφζu]; exact hu_ne.1)
      (by rw [hφζu]; exact hu_ne.2.1) (by rw [hφζu]; exact hu_ne.2.2)
  have hζ_cont : ContinuousAt ζ u := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      (min (u - a) (b - u)) (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2))
    let δ : ℝ := min (ε / 2) (δ₀ / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hδ₀)
    have hmem_l : φ (ζ u - δ) ∈ Ioo a b := by
      have hd := hball (by
        rw [Real.dist_eq, show ζ u - δ - ζ u = -δ by ring, abs_neg, abs_of_pos hδ]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ₀))
      rw [hφζu, Real.dist_eq, abs_lt] at hd
      exact ⟨by linarith [min_le_left (u - a) (b - u)],
        by linarith [min_le_right (u - a) (b - u)]⟩
    have hmem_r : φ (ζ u + δ) ∈ Ioo a b := by
      have hd := hball (by
        rw [Real.dist_eq, show ζ u + δ - ζ u = δ by ring, abs_of_pos hδ]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ₀))
      rw [hφζu, Real.dist_eq, abs_lt] at hd
      exact ⟨by linarith [min_le_left (u - a) (b - u)],
        by linarith [min_le_right (u - a) (b - u)]⟩
    have hlt_r : φ (ζ u + δ) < u := by
      refine lt_of_le_of_ne (by simpa [hφζu] using hanti_φ (by linarith : ζ u ≤ ζ u + δ)) ?_
      intro heq
      have hγ := hφ.eq_gamma_of_eq_of_lt hfb (by linarith : ζ u < ζ u + δ)
        (hφζu.trans heq.symm) (by rw [hφζu]; exact hu_ioo)
      rw [hφζu, ← heq] at hγ
      exact (hab hmem_r).2 hγ
    have hgt_l : u < φ (ζ u - δ) := by
      refine lt_of_le_of_ne (by simpa [hφζu] using hanti_φ (by linarith : ζ u - δ ≤ ζ u)) ?_
      intro heq
      have hγ := hφ.eq_gamma_of_eq_of_lt hfb (by linarith : ζ u - δ < ζ u)
        (heq.symm.trans hφζu.symm) (hab hmem_l).1
      exact (hab hmem_l).2 hγ
    have hζ_l : ζ (φ (ζ u - δ)) = ζ u - δ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hγ := hφ.eq_gamma_of_eq_of_lt hfb h1 (hφζ _ hmem_l)
          (by rw [hφζ _ hmem_l]; exact (hab hmem_l).1)
        rw [hφζ _ hmem_l] at hγ
        exact (hab hmem_l).2 hγ
      · exact (hab hmem_l).2 (hφ.eq_gamma_of_eq_of_lt hfb h2 (hφζ _ hmem_l).symm (hab hmem_l).1)
    have hζ_r : ζ (φ (ζ u + δ)) = ζ u + δ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hγ := hφ.eq_gamma_of_eq_of_lt hfb h1 (hφζ _ hmem_r)
          (by rw [hφζ _ hmem_r]; exact (hab hmem_r).1)
        rw [hφζ _ hmem_r] at hγ
        exact (hab hmem_r).2 hγ
      · exact (hab hmem_r).2 (hφ.eq_gamma_of_eq_of_lt hfb h2 (hφζ _ hmem_r).symm (hab hmem_r).1)
    refine ⟨min (φ (ζ u - δ) - u) (u - φ (ζ u + δ)),
      lt_min (sub_pos.mpr hgt_l) (sub_pos.mpr hlt_r), fun v hv ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hv ⊢
    have hv1 : φ (ζ u + δ) < v := by
      linarith [min_le_right (φ (ζ u - δ) - u) (u - φ (ζ u + δ))]
    have hv2 : v < φ (ζ u - δ) := by
      linarith [min_le_left (φ (ζ u - δ) - u) (u - φ (ζ u + δ))]
    have hv_ab : v ∈ Ioo a b := ⟨hmem_r.1.trans hv1, hv2.trans hmem_l.2⟩
    have h1 : ζ u - δ < ζ v := by simpa [hζ_l] using hanti hv_ab hmem_l hv2
    have h2 : ζ v < ζ u + δ := by simpa [hζ_r] using hanti hmem_r hv_ab hv1
    exact ⟨by linarith [min_le_left (ε / 2) (δ₀ / 2)],
      by linarith [min_le_left (ε / 2) (δ₀ / 2)]⟩
  have hφd : HasDerivAt φ (deriv φ (ζ u)) (ζ u) :=
    ((hreg (ζ u) (by rw [hφζu]; exact hDu)).differentiableAt (by simp)).hasDerivAt
  have hζd : HasDerivAt ζ (deriv φ (ζ u))⁻¹ u :=
    hφd.of_local_left_inverse hζ_cont hderiv_neg.ne
      (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) hφζ)
  refine ⟨hζd, ?_⟩
  have hflux_d := hφ.hasDerivAt_flux_of_D_ne_zero h.2.2.2.2.1 hfb.continuousOn_g
    (by rw [hφζu]; exact hDu) (by rw [hφζu]; exact hu_ioo)
  have hcomp := hflux_d.comp u hζd
  rw [hφζu] at hcomp
  have hval : (-(c - deriv f u) * deriv φ (ζ u) - g u) * (deriv φ (ζ u))⁻¹ =
      deriv f u - c - D u * g u / (D u * deriv φ (ζ u)) := by
    field_simp [hDu, hderiv_neg.ne]; ring
  rw [hval] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
  dsimp only [Function.comp_apply]; rw [hφζ v hv]

private lemma IsWavefront.backward_core {α γ β c : ℝ} {f D g φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hφ : IsWavefront f D g c φ) :
    (∀ ξ, φ ξ ∈ Ioo (0 : ℝ) 1) ∧
    (∀ ξ, D (φ ξ) ≠ 0 → deriv φ ξ < 0) ∧
    StrictAnti φ := by
  classical
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  have hαβ : α < β := hαγ.trans hγβ
  obtain ⟨hcont, hanti_φ, hrange, _, _, hreg, hflux_cont, _⟩ := isWavefront_iff.mp hφ
  obtain ⟨hh1, _, hh3, hh4⟩ := sub_h_cont hfb
  obtain ⟨⟨L1, hL1, hQ1_le⟩, ⟨L3, hL3, hQ3_le⟩, ⟨L4, hL4, hQ4_le⟩⟩ := sub_Q_linear_bounds hfb
  let ζ : ℝ → ℝ := fun u ↦
    if hu : u ∈ Ioo (0 : ℝ) 1 then (hφ.exists_eq_of_mem_Ioo hu).choose else 0
  have hφζ : ∀ u ∈ Ioo (0 : ℝ) 1, φ (ζ u) = u := fun u hu ↦ by
    simp only [ζ, hu, ↓reduceDIte]
    exact (hφ.exists_eq_of_mem_Ioo hu).choose_spec
  have hζ_inj : ∀ {ξ u : ℝ}, u ∈ Ioo (0 : ℝ) 1 \ {γ} → φ ξ = u → ξ = ζ u :=
    fun {ξ u} hu hξ ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hγ := hφ.eq_gamma_of_eq_of_lt hfb h1 (hξ.trans (hφζ u hu.1).symm)
          (by rw [hξ]; exact hu.1)
        rw [hξ] at hγ
        exact hu.2 hγ
      · have hγ := hφ.eq_gamma_of_eq_of_lt hfb h2 ((hφζ u hu.1).trans hξ.symm)
          (by rw [hφζ u hu.1]; exact hu.1)
        rw [hφζ u hu.1] at hγ
        exact hu.2 hγ
  have hζ_anti : StrictAntiOn ζ (Ioo (0 : ℝ) 1 \ {γ}) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    by_contra hge; push Not at hge
    exact hlt.not_ge (by simpa [hφζ u₁ hu₁.1, hφζ u₂ hu₂.1] using hanti_φ hge)
  let Sγ : Set ℝ := {ξ | φ ξ = γ}
  have hSγ_ne : Sγ.Nonempty := hφ.exists_eq_of_mem_Ioo ⟨h0α.trans hαγ, hγβ.trans hβ1⟩
  have hSγ_cl : IsClosed Sγ := isClosed_singleton.preimage hcont
  let ξβ : ℝ := ζ β
  let ξα : ℝ := ζ α
  have hφξβ : φ ξβ = β := hφζ β ⟨h0α.trans hαβ, hβ1⟩
  have hφξα : φ ξα = α := hφζ α ⟨h0α, hαβ.trans hβ1⟩
  have hSγ_bdd_lo : BddBelow Sγ := ⟨ξβ, fun ξ hξ ↦ by
    by_contra hlt; push Not at hlt
    have : β ≤ γ := by simpa [hφξβ, show φ ξ = γ from hξ] using hanti_φ hlt.le
    linarith⟩
  let ξγ : ℝ := sInf Sγ
  have hξγ_mem : φ ξγ = γ := hSγ_cl.csInf_mem hSγ_ne hSγ_bdd_lo
  let F : ℝ → ℝ := fun x ↦ D (φ x) * deriv φ x
  let z : ℝ → ℝ := fun u ↦ if u ∈ Ioo (0 : ℝ) 1 \ {γ} then D u * deriv φ (ζ u)
    else if u = γ then D γ * deriv φ ξγ else 0
  have hz_eq_F : ∀ u ∈ Ioo (0 : ℝ) 1 \ {γ}, z u = F (ζ u) := fun u hu ↦ by
    simp only [z, F, hu, ↓reduceIte, hφζ u hu.1]
  have hz_γ_eq : z γ = F ξγ := by dsimp [z, F]; simp [hξγ_mem]
  have hz_β : z β = 0 := by
    rw [hz_eq_F β ⟨⟨h0α.trans hαβ, hβ1⟩, hγβ.ne'⟩]
    dsimp [F]; rw [hφξβ, hfb.D_beta_eq_zero, zero_mul]
  have hz_α : z α = 0 := by
    rw [hz_eq_F α ⟨⟨h0α, hαβ.trans hβ1⟩, hαγ.ne⟩]
    dsimp [F]; rw [hφξα, hfb.D_alpha_eq_zero, zero_mul]
  have hsub_γβ : Ioo γ β ⊆ Ioo (0 : ℝ) 1 \ {γ} := fun u hu ↦
    ⟨⟨(h0α.trans hαγ).trans hu.1, hu.2.trans hβ1⟩, hu.1.ne'⟩
  have hsub_β1 : Ioo β 1 ⊆ Ioo (0 : ℝ) 1 \ {γ} := fun u hu ↦
    ⟨⟨(h0α.trans hαβ).trans hu.1, hu.2⟩, (hγβ.trans hu.1).ne'⟩
  have hsub_0α : Ioo 0 α ⊆ Ioo (0 : ℝ) 1 \ {γ} := fun u hu ↦
    ⟨⟨hu.1, hu.2.trans (hαβ.trans hβ1)⟩, (hu.2.trans hαγ).ne⟩
  have hζ_lim_γR : Tendsto ζ (𝓝[>] γ) (𝓝 ξγ) := by
    have hle : ∀ u ∈ Ioo γ β, ζ u ≤ ξγ := fun u hu ↦ by
      by_contra hgt; push Not at hgt
      have : u ≤ γ := by simpa [hφζ u (hsub_γβ hu).1, hξγ_mem] using hanti_φ hgt.le
      linarith [hu.1]
    have ht := tendsto_sSup_of_strictAntiOn_bddAbove hγβ (hζ_anti.mono hsub_γβ) hle
    have hφL : φ (sSup (ζ '' Ioo γ β)) = γ := by
      have h1 : Tendsto (φ ∘ ζ) (𝓝[>] γ) (𝓝 (φ (sSup (ζ '' Ioo γ β)))) :=
        (hcont.continuousAt.tendsto).comp ht
      have h2 : Tendsto (φ ∘ ζ) (𝓝[>] γ) (𝓝 γ) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hγβ) fun u hu ↦ (hφζ u (hsub_γβ hu).1).symm)
      exact tendsto_nhds_unique h1 h2
    have hL_ge : ξγ ≤ sSup (ζ '' Ioo γ β) := csInf_le hSγ_bdd_lo hφL
    have hL_le : sSup (ζ '' Ioo γ β) ≤ ξγ :=
      csSup_le ⟨ζ ((γ + β) / 2), (γ + β) / 2, ⟨by linarith, by linarith⟩, rfl⟩
        (by rintro _ ⟨u, hu, rfl⟩; exact hle u hu)
    rwa [le_antisymm hL_le hL_ge] at ht
  have hζ_lim_βL : Tendsto ζ (𝓝[<] β) (𝓝 ξβ) := by
    have hge : ∀ u ∈ Ioo γ β, ξβ ≤ ζ u := fun u hu ↦ by
      by_contra hlt; push Not at hlt
      have : β ≤ u := by simpa [hφζ u (hsub_γβ hu).1, hφξβ] using hanti_φ hlt.le
      linarith [hu.2]
    have ht := tendsto_sInf_of_strictAntiOn_bddBelow hγβ (hζ_anti.mono hsub_γβ) hge
    have hφL : φ (sInf (ζ '' Ioo γ β)) = β := by
      have h1 : Tendsto (φ ∘ ζ) (𝓝[<] β) (𝓝 (φ (sInf (ζ '' Ioo γ β)))) :=
        (hcont.continuousAt.tendsto).comp ht
      have h2 : Tendsto (φ ∘ ζ) (𝓝[<] β) (𝓝 β) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hγβ) fun u hu ↦ (hφζ u (hsub_γβ hu).1).symm)
      exact tendsto_nhds_unique h1 h2
    rwa [hζ_inj ⟨⟨h0α.trans hαβ, hβ1⟩, hγβ.ne'⟩ hφL] at ht
  have hζ_lim_βR : Tendsto ζ (𝓝[>] β) (𝓝 ξβ) := by
    have hle : ∀ u ∈ Ioo β 1, ζ u ≤ ξβ := fun u hu ↦ by
      by_contra hgt; push Not at hgt
      have : u ≤ β := by simpa [hφζ u (hsub_β1 hu).1, hφξβ] using hanti_φ hgt.le
      linarith [hu.1]
    have ht := tendsto_sSup_of_strictAntiOn_bddAbove hβ1 (hζ_anti.mono hsub_β1) hle
    have hφL : φ (sSup (ζ '' Ioo β 1)) = β := by
      have h1 : Tendsto (φ ∘ ζ) (𝓝[>] β) (𝓝 (φ (sSup (ζ '' Ioo β 1)))) :=
        (hcont.continuousAt.tendsto).comp ht
      have h2 : Tendsto (φ ∘ ζ) (𝓝[>] β) (𝓝 β) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hβ1) fun u hu ↦ (hφζ u (hsub_β1 hu).1).symm)
      exact tendsto_nhds_unique h1 h2
    rwa [hζ_inj ⟨⟨h0α.trans hαβ, hβ1⟩, hγβ.ne'⟩ hφL] at ht
  have hζ_lim_αL : Tendsto ζ (𝓝[<] α) (𝓝 ξα) := by
    have hge : ∀ u ∈ Ioo 0 α, ξα ≤ ζ u := fun u hu ↦ by
      by_contra hlt; push Not at hlt
      have : α ≤ u := by simpa [hφζ u (hsub_0α hu).1, hφξα] using hanti_φ hlt.le
      linarith [hu.2]
    have ht := tendsto_sInf_of_strictAntiOn_bddBelow h0α (hζ_anti.mono hsub_0α) hge
    have hφL : φ (sInf (ζ '' Ioo 0 α)) = α := by
      have h1 : Tendsto (φ ∘ ζ) (𝓝[<] α) (𝓝 (φ (sInf (ζ '' Ioo 0 α)))) :=
        (hcont.continuousAt.tendsto).comp ht
      have h2 : Tendsto (φ ∘ ζ) (𝓝[<] α) (𝓝 α) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT h0α) fun u hu ↦ (hφζ u (hsub_0α hu).1).symm)
      exact tendsto_nhds_unique h1 h2
    rwa [hζ_inj ⟨⟨h0α, hαβ.trans hβ1⟩, hαγ.ne⟩ hφL] at ht
  have hderiv_γ : deriv φ ξγ < 0 := by
    refine lt_of_le_of_ne (hφ.deriv_nonpos ξγ) fun hzero ↦ ?_
    have hz_γβ : ∀ u ∈ Ioo γ β, 0 < z u ∧
        HasDerivAt z (deriv f u - c - D u * g u / z u) u ∧
        HasDerivAt ζ (D u / z u) u := fun u hu ↦ by
      have hd := hφ.backward_inv_deriv hfb hsub_γβ
        (fun v hv ↦ (h.2.2.2.2.2.2.2.1 v ⟨hαγ.trans hv.1, hv.2⟩).ne) hu
        (fun v hv ↦ hφζ v (hsub_γβ hv).1) (hζ_anti.mono hsub_γβ)
      have hz_u : z u = D u * deriv φ (ζ u) := by simp only [z, hsub_γβ hu, ↓reduceIte]
      have hDu : D u < 0 := h.2.2.2.2.2.2.2.1 u ⟨hαγ.trans hu.1, hu.2⟩
      have hφζu : φ (ζ u) = u := hφζ u (hsub_γβ hu).1
      have hφ'u : deriv φ (ζ u) < 0 := hφ.deriv_neg_of_mem_ne hfb
        (by rw [hφζu]; exact (hsub_γβ hu).1) (by rw [hφζu]; exact (hαγ.trans hu.1).ne')
        (by rw [hφζu]; exact hu.1.ne') (by rw [hφζu]; exact hu.2.ne)
      have hzu_pos : 0 < z u := by rw [hz_u]; exact mul_pos_of_neg_of_neg hDu hφ'u
      refine ⟨hzu_pos, ?_, ?_⟩
      · rw [hz_u]
        exact hd.2.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv ↦ by
            simp only [z, hsub_γβ hv, ↓reduceIte])
      · convert hd.1 using 1; rw [hz_u]; field_simp [hDu.ne, hφ'u.ne]
    have hz_cont_γβ : ContinuousOn z (Icc γ β) := by
      refine continuousOn_Icc_of_tendsto hγβ
        (fun u hu ↦ (hz_γβ u hu).2.1.continuousAt.continuousWithinAt) ?_ ?_
      · have ht : Tendsto (fun u ↦ F (ζ u)) (𝓝[>] γ) (𝓝 (z γ)) := by
          rw [hz_γ_eq]; exact hflux_cont.continuousAt.tendsto.comp hζ_lim_γR
        exact ht.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hγβ) fun u hu ↦
          (hz_eq_F u (hsub_γβ hu)).symm)
      · have hFβ : F ξβ = z β := by
          rw [hz_β]; dsimp [F]; rw [hφξβ, hfb.D_beta_eq_zero, zero_mul]
        have ht : Tendsto (fun u ↦ F (ζ u)) (𝓝[<] β) (𝓝 (z β)) := by
          rw [← hFβ]; exact hflux_cont.continuousAt.tendsto.comp hζ_lim_βL
        exact ht.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hγβ) fun u hu ↦
          (hz_eq_F u (hsub_γβ hu)).symm)
    have hw3 := isSingularSubSol_sub3_of_z hfb hz_cont_γβ fun u hu ↦
      ⟨(hz_γβ u hu).1, (hz_γβ u hu).2.1⟩
    have hD3 : ContinuousOn (DSub3 γ β D) (Icc γ β) := by
      have hrew : DSub3 γ β D = fun t ↦ -D (γ + β - t) := funext (DSub3_def γ β D)
      rw [hrew]
      exact (hfb.continuousOn_D.comp (continuousOn_const_sub (γ + β) (Icc γ β))
        (fun t ht ↦ ⟨by linarith [ht.2, h0α, hαγ], by linarith [ht.1, hβ1]⟩)).neg
    let m : ℝ := (γ + β) / 2
    have hm : m ∈ Ioo γ β := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hdiv := tendsto_integral_div_neg_atTop_of_pos_right (φ₀ := m) hγβ hh3 hL3 hQ3_le hD3
      (by
        rw [DSub3_def, show γ + β - β = γ by ring]
        exact neg_pos.mpr (h.2.2.2.2.2.2.2.1 γ ⟨hαγ, hγβ⟩))
      (fun t ht ↦ by
        rw [DSub3_def]
        exact neg_pos.mpr (h.2.2.2.2.2.2.2.1 (γ + β - t)
          ⟨by linarith [ht.2, hαγ], by linarith [ht.1]⟩))
      hw3 (by
        rw [show γ + β - β = γ by ring, hz_γ_eq]
        dsimp [F]; rw [hzero, mul_zero, neg_zero]) hm
    refine not_tendsto_atTop_of_le_const_Ioo hm.2 (C := ξγ - ζ m) (fun b hb ↦ ?_) hdiv
    let a : ℝ := γ + β - b
    have ha_ioo : a ∈ Ioo γ m :=
      ⟨by dsimp [a]; linarith [hb.2], by have h1 : m < b := hb.1; dsimp [a, m] at h1 ⊢; linarith⟩
    have hsub_eq : ∫ t in m..b, DSub3 γ β D t / (-(-z (γ + β - t))) =
        ∫ u in a..m, -(D u / z u) := by
      have hrew : (fun t ↦ DSub3 γ β D t / (-(-z (γ + β - t)))) =
          fun t ↦ (fun u ↦ -(D u / z u)) (γ + β - t) := funext fun t ↦ by
        dsimp only; rw [DSub3_def, neg_neg, neg_div]
      rw [hrew, intervalIntegral.integral_comp_sub_left (fun u ↦ -(D u / z u)) (γ + β),
        show γ + β - m = m by dsimp [m]; ring]
    rw [hsub_eq, intervalIntegral.integral_neg]
    have hftc : ∫ u in a..m, D u / z u = ζ m - ζ a :=
      integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
        rw [uIcc_of_le ha_ioo.2.le] at hu
        exact (hz_γβ u ⟨ha_ioo.1.trans_le hu.1, hu.2.trans_lt hm.2⟩).2.2)
        (((hfb.continuousOn_D.mono (Icc_subset_Icc ((h0α.trans hαγ).trans ha_ioo.1).le
          (hm.2.trans hβ1).le)).div (hz_cont_γβ.mono (Icc_subset_Icc ha_ioo.1.le hm.2.le))
          fun u hu ↦ (hz_γβ u ⟨ha_ioo.1.trans_le hu.1,
            hu.2.trans_lt hm.2⟩).1.ne').intervalIntegrable_of_Icc ha_ioo.2.le)
    have hζa_le : ζ a ≤ ξγ := by
      by_contra hgt; push Not at hgt
      have : a ≤ γ := by
        simpa [hφζ a (hsub_γβ ⟨ha_ioo.1, ha_ioo.2.trans hm.2⟩).1, hξγ_mem] using hanti_φ hgt.le
      linarith [ha_ioo.1]
    linarith
  have hSγ_eq : ∀ ξ, φ ξ = γ → ξ = ξγ := fun ξ hξ ↦ by
    have hge : ξγ ≤ ξ := csInf_le hSγ_bdd_lo hξ
    refine le_antisymm ?_ hge
    by_contra hgt; push Not at hgt
    have hd : HasDerivAt φ (deriv φ ξγ) ξγ :=
      ((hreg ξγ (by rw [hξγ_mem]; exact (h.2.2.2.2.2.2.2.1 γ ⟨hαγ, hγβ⟩).ne)).differentiableAt
        (by simp)).hasDerivAt
    have h1 : Tendsto (slope φ ξγ) (𝓝[>] ξγ) (𝓝 (deriv φ ξγ)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono ξγ fun _ hx ↦ ne_of_gt hx)
    have h0 : Tendsto (slope φ ξγ) (𝓝[>] ξγ) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hgt] with x hx
      have hφx : φ x = γ := le_antisymm (by simpa [hξγ_mem] using hanti_φ hx.1.le)
        (by simpa [hξ] using hanti_φ hx.2.le)
      simp [slope_def_field, hφx, hξγ_mem]
    exact hderiv_γ.ne (tendsto_nhds_unique h1 h0)
  have hlt1 : ∀ ξ, φ ξ < 1 := fun ξ₀ ↦ by
    by_contra hge; push Not at hge
    have h1 : φ ξ₀ = 1 := le_antisymm (hrange ξ₀).2 hge
    let S₁ : Set ℝ := {ξ | φ ξ = 1}
    have hS₁_bdd : BddAbove S₁ := ⟨ξβ, fun ξ hξ ↦ by
      by_contra hgt; push Not at hgt
      have : 1 ≤ β := by simpa [hφξβ, show φ ξ = 1 from hξ] using hanti_φ hgt.le
      linarith⟩
    let ξ₁ : ℝ := sSup S₁
    have hξ₁_mem : φ ξ₁ = 1 :=
      (isClosed_singleton.preimage hcont).csSup_mem ⟨ξ₀, h1⟩ hS₁_bdd
    have hd1 : HasDerivAt φ (deriv φ ξ₁) ξ₁ :=
      ((hreg ξ₁ (by
        rw [hξ₁_mem]; exact (h.2.2.2.2.2.2.2.2.1 1 (right_mem_Ioc.mpr hβ1)).ne')).differentiableAt
        (by simp)).hasDerivAt
    have hderiv1 : deriv φ ξ₁ = 0 := deriv_eq_zero_of_const_on_Iic hd1 fun x hx ↦
      le_antisymm (by rw [hξ₁_mem]; exact (hrange x).2) (hanti_φ hx)
    have hζ_lim1 : Tendsto ζ (𝓝[<] 1) (𝓝 ξ₁) := by
      have hge1 : ∀ u ∈ Ioo β 1, ξ₁ ≤ ζ u := fun u hu ↦ by
        by_contra hlt; push Not at hlt
        have : 1 ≤ u := by simpa [hφζ u (hsub_β1 hu).1, hξ₁_mem] using hanti_φ hlt.le
        linarith [hu.2]
      have ht := tendsto_sInf_of_strictAntiOn_bddBelow hβ1 (hζ_anti.mono hsub_β1) hge1
      have hφL : φ (sInf (ζ '' Ioo β 1)) = 1 := by
        have ht1 : Tendsto (φ ∘ ζ) (𝓝[<] 1) (𝓝 (φ (sInf (ζ '' Ioo β 1)))) :=
          (hcont.continuousAt.tendsto).comp ht
        have ht2 : Tendsto (φ ∘ ζ) (𝓝[<] 1) (𝓝 1) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
            (Filter.eventually_of_mem (Ioo_mem_nhdsLT hβ1) fun u hu ↦
              (hφζ u (hsub_β1 hu).1).symm)
        exact tendsto_nhds_unique ht1 ht2
      have hL_le : sInf (ζ '' Ioo β 1) ≤ ξ₁ := le_csSup hS₁_bdd hφL
      have hL_ge : ξ₁ ≤ sInf (ζ '' Ioo β 1) :=
        le_csInf ⟨ζ ((β + 1) / 2), (β + 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩
          (by rintro _ ⟨u, hu, rfl⟩; exact hge1 u hu)
      rwa [le_antisymm hL_le hL_ge] at ht
    have hz_β1 : ∀ u ∈ Ioo β 1, z u < 0 ∧
        HasDerivAt z (deriv f u - c - D u * g u / z u) u ∧
        HasDerivAt ζ (D u / z u) u := fun u hu ↦ by
      have hd := hφ.backward_inv_deriv hfb hsub_β1
        (fun v hv ↦ (h.2.2.2.2.2.2.2.2.1 v ⟨hv.1, hv.2.le⟩).ne') hu
        (fun v hv ↦ hφζ v (hsub_β1 hv).1) (hζ_anti.mono hsub_β1)
      have hz_u : z u = D u * deriv φ (ζ u) := by simp only [z, hsub_β1 hu, ↓reduceIte]
      have hDu : 0 < D u := h.2.2.2.2.2.2.2.2.1 u ⟨hu.1, hu.2.le⟩
      have hφζu : φ (ζ u) = u := hφζ u (hsub_β1 hu).1
      have hφ'u : deriv φ (ζ u) < 0 := hφ.deriv_neg_of_mem_ne hfb
        (by rw [hφζu]; exact (hsub_β1 hu).1) (by rw [hφζu]; exact (hαβ.trans hu.1).ne')
        (by rw [hφζu]; exact (hγβ.trans hu.1).ne') (by rw [hφζu]; exact hu.1.ne')
      refine ⟨by rw [hz_u]; exact mul_neg_of_pos_of_neg hDu hφ'u, ?_, ?_⟩
      · rw [hz_u]
        exact hd.2.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv ↦ by
            simp only [z, hsub_β1 hv, ↓reduceIte])
      · convert hd.1 using 1; rw [hz_u]; field_simp [hDu.ne', hφ'u.ne]
    have hz1_eq : z 1 = 0 := by dsimp [z]; simp [ne_of_gt (hγβ.trans hβ1)]
    have hz_cont_β1 : ContinuousOn z (Icc β 1) := by
      refine continuousOn_Icc_of_tendsto hβ1
        (fun u hu ↦ (hz_β1 u hu).2.1.continuousAt.continuousWithinAt) ?_ ?_
      · have hFβ : F ξβ = z β := by
          rw [hz_β]; dsimp [F]; rw [hφξβ, hfb.D_beta_eq_zero, zero_mul]
        have ht : Tendsto (fun u ↦ F (ζ u)) (𝓝[>] β) (𝓝 (z β)) := by
          rw [← hFβ]; exact hflux_cont.continuousAt.tendsto.comp hζ_lim_βR
        exact ht.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hβ1) fun u hu ↦
          (hz_eq_F u (hsub_β1 hu)).symm)
      · have hF1 : F ξ₁ = z 1 := by
          rw [hz1_eq]; dsimp [F]; rw [hderiv1, mul_zero]
        have ht : Tendsto (fun u ↦ F (ζ u)) (𝓝[<] 1) (𝓝 (z 1)) := by
          rw [← hF1]; exact hflux_cont.continuousAt.tendsto.comp hζ_lim1
        exact ht.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hβ1) fun u hu ↦
          (hz_eq_F u (hsub_β1 hu)).symm)
    have hw4 := isSingularSubSol_sub4_of_z hfb hz_cont_β1 fun u hu ↦
      ⟨(hz_β1 u hu).1, (hz_β1 u hu).2.1⟩
    let m : ℝ := (β + 1) / 2
    have hm : m ∈ Ioo β 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hdiv := tendsto_integral_div_neg_atTop_of_pos_right (φ₀ := m) hβ1 hh4 hL4 hQ4_le
      (hfb.continuousOn_D.mono (Icc_subset_Icc_left (h0α.trans hαβ).le))
      (h.2.2.2.2.2.2.2.2.1 1 (right_mem_Ioc.mpr hβ1))
      (fun t ht ↦ h.2.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.le⟩) hw4 hz1_eq hm
    refine not_tendsto_atTop_of_le_const_Ioo hm.2 (C := ζ m - ξ₁) (fun b hb ↦ ?_) hdiv
    have hftc : ∫ u in m..b, D u / z u = ζ b - ζ m :=
      integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
        rw [uIcc_of_le hb.1.le] at hu
        exact (hz_β1 u ⟨hm.1.trans_le hu.1, hu.2.trans_lt hb.2⟩).2.2)
        (((hfb.continuousOn_D.mono (Icc_subset_Icc ((h0α.trans hαβ).trans hm.1).le hb.2.le)).div
          (hz_cont_β1.mono (Icc_subset_Icc hm.1.le hb.2.le))
          fun u hu ↦ (hz_β1 u ⟨hm.1.trans_le hu.1,
            hu.2.trans_lt hb.2⟩).1.ne).intervalIntegrable_of_Icc hb.1.le)
    have heq : ∫ u in m..b, D u / (-z u) = -(∫ u in m..b, D u / z u) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by rw [div_neg]
    have hζb_ge : ξ₁ ≤ ζ b := by
      by_contra hlt; push Not at hlt
      have : 1 ≤ b := by
        simpa [hφζ b (hsub_β1 ⟨hm.1.trans hb.1, hb.2⟩).1, hξ₁_mem] using hanti_φ hlt.le
      linarith [hb.2]
    linarith
  have hgt0 : ∀ ξ, 0 < φ ξ := fun ξ₀ ↦ by
    by_contra hle; push Not at hle
    have h0 : φ ξ₀ = 0 := le_antisymm hle (hrange ξ₀).1
    let S₀ : Set ℝ := {ξ | φ ξ = 0}
    have hS₀_bdd : BddBelow S₀ := ⟨ξα, fun ξ hξ ↦ by
      by_contra hlt; push Not at hlt
      have : α ≤ 0 := by simpa [hφξα, show φ ξ = 0 from hξ] using hanti_φ hlt.le
      linarith⟩
    let ξ₀' : ℝ := sInf S₀
    have hξ₀_mem : φ ξ₀' = 0 :=
      (isClosed_singleton.preimage hcont).csInf_mem ⟨ξ₀, h0⟩ hS₀_bdd
    have hd0 : HasDerivAt φ (deriv φ ξ₀') ξ₀' :=
      ((hreg ξ₀' (by
        rw [hξ₀_mem]; exact (h.2.2.2.2.2.2.1 0 (left_mem_Ico.mpr h0α)).ne')).differentiableAt
        (by simp)).hasDerivAt
    have hderiv0 : deriv φ ξ₀' = 0 := deriv_eq_zero_of_const_on_Ici hd0 fun x hx ↦
      le_antisymm (hanti_φ hx) (by rw [hξ₀_mem]; exact (hrange x).1)
    have hζ_lim0 : Tendsto ζ (𝓝[>] 0) (𝓝 ξ₀') := by
      have hle0 : ∀ u ∈ Ioo 0 α, ζ u ≤ ξ₀' := fun u hu ↦ by
        by_contra hgt; push Not at hgt
        have : u ≤ 0 := by simpa [hφζ u (hsub_0α hu).1, hξ₀_mem] using hanti_φ hgt.le
        linarith [hu.1]
      have ht := tendsto_sSup_of_strictAntiOn_bddAbove h0α (hζ_anti.mono hsub_0α) hle0
      have hφL : φ (sSup (ζ '' Ioo 0 α)) = 0 := by
        have ht1 : Tendsto (φ ∘ ζ) (𝓝[>] 0) (𝓝 (φ (sSup (ζ '' Ioo 0 α)))) :=
          (hcont.continuousAt.tendsto).comp ht
        have ht2 : Tendsto (φ ∘ ζ) (𝓝[>] 0) (𝓝 0) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
            (Filter.eventually_of_mem (Ioo_mem_nhdsGT h0α) fun u hu ↦
              (hφζ u (hsub_0α hu).1).symm)
        exact tendsto_nhds_unique ht1 ht2
      have hL_ge : ξ₀' ≤ sSup (ζ '' Ioo 0 α) := csInf_le hS₀_bdd hφL
      have hL_le : sSup (ζ '' Ioo 0 α) ≤ ξ₀' :=
        csSup_le ⟨ζ (α / 2), α / 2, ⟨by linarith, by linarith⟩, rfl⟩
          (by rintro _ ⟨u, hu, rfl⟩; exact hle0 u hu)
      rwa [le_antisymm hL_le hL_ge] at ht
    have hz_0α : ∀ u ∈ Ioo 0 α, z u < 0 ∧
        HasDerivAt z (deriv f u - c - D u * g u / z u) u ∧
        HasDerivAt ζ (D u / z u) u := fun u hu ↦ by
      have hd := hφ.backward_inv_deriv hfb hsub_0α
        (fun v hv ↦ (h.2.2.2.2.2.2.1 v ⟨hv.1.le, hv.2⟩).ne') hu
        (fun v hv ↦ hφζ v (hsub_0α hv).1) (hζ_anti.mono hsub_0α)
      have hz_u : z u = D u * deriv φ (ζ u) := by simp only [z, hsub_0α hu, ↓reduceIte]
      have hDu : 0 < D u := h.2.2.2.2.2.2.1 u ⟨hu.1.le, hu.2⟩
      have hφζu : φ (ζ u) = u := hφζ u (hsub_0α hu).1
      have hφ'u : deriv φ (ζ u) < 0 := hφ.deriv_neg_of_mem_ne hfb
        (by rw [hφζu]; exact (hsub_0α hu).1) (by rw [hφζu]; exact hu.2.ne)
        (by rw [hφζu]; exact (hu.2.trans hαγ).ne) (by rw [hφζu]; exact (hu.2.trans hαβ).ne)
      refine ⟨by rw [hz_u]; exact mul_neg_of_pos_of_neg hDu hφ'u, ?_, ?_⟩
      · rw [hz_u]
        exact hd.2.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv ↦ by
            simp only [z, hsub_0α hv, ↓reduceIte])
      · convert hd.1 using 1; rw [hz_u]; field_simp [hDu.ne', hφ'u.ne]
    have hz0_eq : z 0 = 0 := by dsimp [z]; simp [ne_of_lt (h0α.trans hαγ)]
    have hz_cont_0α : ContinuousOn z (Icc 0 α) := by
      refine continuousOn_Icc_of_tendsto h0α
        (fun u hu ↦ (hz_0α u hu).2.1.continuousAt.continuousWithinAt) ?_ ?_
      · have hF0 : F ξ₀' = z 0 := by
          rw [hz0_eq]; dsimp [F]; rw [hderiv0, mul_zero]
        have ht : Tendsto (fun u ↦ F (ζ u)) (𝓝[>] 0) (𝓝 (z 0)) := by
          rw [← hF0]; exact hflux_cont.continuousAt.tendsto.comp hζ_lim0
        exact ht.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT h0α) fun u hu ↦
          (hz_eq_F u (hsub_0α hu)).symm)
      · have hFα : F ξα = z α := by
          rw [hz_α]; dsimp [F]; rw [hφξα, hfb.D_alpha_eq_zero, zero_mul]
        have ht : Tendsto (fun u ↦ F (ζ u)) (𝓝[<] α) (𝓝 (z α)) := by
          rw [← hFα]; exact hflux_cont.continuousAt.tendsto.comp hζ_lim_αL
        exact ht.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT h0α) fun u hu ↦
          (hz_eq_F u (hsub_0α hu)).symm)
    have hw1 := isSingularSubSol_sub1_of_z hfb hz_cont_0α fun u hu ↦
      ⟨(hz_0α u hu).1, (hz_0α u hu).2.1⟩
    have hD1 : ContinuousOn (DSub1 α D) (Icc 0 α) := by
      have hrew : DSub1 α D = fun t ↦ D (α - t) := funext (DSub1_def α D)
      rw [hrew]
      exact hfb.continuousOn_D.comp (continuousOn_const_sub α (Icc 0 α))
        (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, hαβ, hβ1]⟩)
    let m : ℝ := α / 2
    have hm : m ∈ Ioo 0 α := ⟨half_pos h0α, half_lt_self h0α⟩
    have hdiv := tendsto_integral_div_neg_atTop_of_pos_right (φ₀ := m) h0α hh1 hL1 hQ1_le hD1
      (by rw [DSub1_def, sub_self]; exact h.2.2.2.2.2.2.1 0 (left_mem_Ico.mpr h0α))
      (fun t ht ↦ by
        rw [DSub1_def]
        exact h.2.2.2.2.2.2.1 (α - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      hw1 (by simpa using hz0_eq) hm
    refine not_tendsto_atTop_of_le_const_Ioo hm.2 (C := ξ₀' - ζ m) (fun b hb ↦ ?_) hdiv
    let a : ℝ := α - b
    have ha_ioo : a ∈ Ioo 0 m :=
      ⟨by dsimp [a]; linarith [hb.2], by have h1 : m < b := hb.1; dsimp [a, m] at h1 ⊢; linarith⟩
    have hsub_eq : ∫ t in m..b, DSub1 α D t / (-z (α - t)) = ∫ u in a..m, -(D u / z u) := by
      have hrew : (fun t ↦ DSub1 α D t / (-z (α - t))) =
          fun t ↦ (fun u ↦ -(D u / z u)) (α - t) :=
        funext fun t ↦ by dsimp only; rw [DSub1_def, div_neg]
      rw [hrew, intervalIntegral.integral_comp_sub_left (fun u ↦ -(D u / z u)) α,
        show α - m = m by dsimp [m]; ring]
    rw [hsub_eq, intervalIntegral.integral_neg]
    have hftc : ∫ u in a..m, D u / z u = ζ m - ζ a :=
      integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
        rw [uIcc_of_le ha_ioo.2.le] at hu
        exact (hz_0α u ⟨ha_ioo.1.trans_le hu.1, hu.2.trans_lt hm.2⟩).2.2)
        (((hfb.continuousOn_D.mono
          (Icc_subset_Icc ha_ioo.1.le (hm.2.trans (hαβ.trans hβ1)).le)).div
          (hz_cont_0α.mono (Icc_subset_Icc ha_ioo.1.le hm.2.le))
          fun u hu ↦ (hz_0α u ⟨ha_ioo.1.trans_le hu.1,
            hu.2.trans_lt hm.2⟩).1.ne).intervalIntegrable_of_Icc ha_ioo.2.le)
    have hζa_le : ζ a ≤ ξ₀' := by
      by_contra hgt; push Not at hgt
      have : a ≤ 0 := by
        simpa [hφζ a (hsub_0α ⟨ha_ioo.1, ha_ioo.2.trans hm.2⟩).1, hξ₀_mem] using hanti_φ hgt.le
      linarith [ha_ioo.1]
    linarith
  have hmem : ∀ ξ, φ ξ ∈ Ioo (0 : ℝ) 1 := fun ξ ↦ ⟨hgt0 ξ, hlt1 ξ⟩
  refine ⟨hmem, fun ξ hD ↦ ?_, fun ξ₁ ξ₂ hlt ↦ ?_⟩
  · have hα : φ ξ ≠ α := fun he ↦ hD (he ▸ hfb.D_alpha_eq_zero)
    have hβ : φ ξ ≠ β := fun he ↦ hD (he ▸ hfb.D_beta_eq_zero)
    by_cases hγ : φ ξ = γ
    · rw [hSγ_eq ξ hγ]; exact hderiv_γ
    · exact hφ.deriv_neg_of_mem_ne hfb (hmem ξ) hα hγ hβ
  · refine lt_of_le_of_ne (hanti_φ hlt.le) fun heq ↦ ?_
    have hγ := hφ.eq_gamma_of_eq_of_lt hfb hlt heq.symm (hmem ξ₁)
    exact hlt.ne ((hSγ_eq ξ₁ hγ).trans (hSγ_eq ξ₂ (heq.trans hγ)).symm)

/-- Every decreasing wavefront profile takes values strictly inside `(0, 1)`. -/
theorem IsWavefront.mem_Ioo {α γ β c : ℝ} {f D g φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hφ : IsWavefront f D g c φ) :
    ∀ ξ, φ ξ ∈ Ioo (0 : ℝ) 1 :=
  (hφ.backward_core hfb).1

/-- At every point `ξ` where `D(φ(ξ)) ≠ 0`, a wavefront profile has strictly negative
derivative. -/
theorem IsWavefront.deriv_neg_of_D_ne_zero {α γ β c : ℝ} {f D g φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hφ : IsWavefront f D g c φ) :
    ∀ ξ, D (φ ξ) ≠ 0 → deriv φ ξ < 0 :=
  (hφ.backward_core hfb).2.1

/-- Every decreasing wavefront profile is strictly decreasing on `ℝ`. -/
theorem IsWavefront.strictAnti {α γ β c : ℝ} {f D g φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hφ : IsWavefront f D g c φ) :
    StrictAnti φ :=
  (hφ.backward_core hfb).2.2

private lemma IsWavefront.tendsto_flux_atBot_zero {α γ β c : ℝ} {f D g φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hφ : IsWavefront f D g c φ) {ξβ : ℝ} (hφξβ : φ ξβ = β) :
    Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) atBot (𝓝 0) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  obtain ⟨hcont, _, hrange, hbot, _, hreg, _, hint⟩ := isWavefront_iff.mp hφ
  have hstrict := hφ.strictAnti hfb
  have hmem := hφ.mem_Ioo hfb
  have hgc : Continuous (fun ξ ↦ g (φ ξ)) :=
    hfb.continuousOn_g.comp_continuous hcont hrange
  let I : ℝ → ℝ := fun a ↦ ∫ ξ in a..ξβ, g (φ ξ)
  have hI_anti : AntitoneOn I (Iic ξβ) := fun a₁ ha₁ a₂ ha₂ h12 ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := volume) a₁ a₂) (hgc.intervalIntegrable (μ := volume) a₂ ξβ)
    have hnn : 0 ≤ ∫ ξ in a₁..a₂, g (φ ξ) :=
      intervalIntegral.integral_nonneg h12 fun ξ hξ ↦ by
        have hgt : γ < φ ξ :=
          hγβ.trans_le (by simpa [hφξβ] using hstrict.antitone (hξ.2.trans ha₂))
        exact (h.2.2.2.2.2.2.2.2.2.2.2.1 (φ ξ) ⟨hgt, (hmem ξ).2⟩).le
    dsimp [I]; linarith
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfb.continuousOn_f
  have hI_bdd : ∀ a ≤ ξβ, I a ≤ |c| + 2 * Mf := fun a ha ↦ by
    have hid := hint a ξβ
    rw [hφξβ, hfb.D_beta_eq_zero, zero_mul, zero_sub] at hid
    have hFa : D (φ a) * deriv φ a ≤ 0 := by
      rcases eq_or_lt_of_le ha with rfl | hlt
      · rw [hφξβ, hfb.D_beta_eq_zero, zero_mul]
      · have hgt : β < φ a := by simpa [hφξβ] using hstrict hlt
        exact mul_nonpos_of_nonneg_of_nonpos
          (h.2.2.2.2.2.2.2.2.1 (φ a) ⟨hgt, (hmem a).2.le⟩).le (hφ.deriv_nonpos a)
    have hf1 : |f β| ≤ Mf := by
      simpa [Real.norm_eq_abs] using hMf β ⟨(h0α.trans (hαγ.trans hγβ)).le, hβ1.le⟩
    have hf2 : |f (φ a)| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf (φ a) (hrange a)
    have hc_b : -(c * (β - φ a)) ≤ |c| := by
      have h1 : |β - φ a| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hrange a).1, (hrange a).2]
      calc -(c * (β - φ a)) ≤ |c * (β - φ a)| := neg_le_abs _
        _ = |c| * |β - φ a| := abs_mul _ _
        _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
        _ = |c| := mul_one _
    dsimp [I]; linarith [le_abs_self (f β), neg_le_abs (f (φ a))]
  obtain ⟨LI, hLI⟩ := tendsto_atBot_sSup_of_antitoneOn hI_anti hI_bdd
  have hφ_bot_Icc : Tendsto φ atBot (𝓝[Icc (0 : ℝ) 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbot
      (Filter.Eventually.of_forall hrange)
  have hf_bot : Tendsto (fun a ↦ f (φ a)) atBot (𝓝 (f 1)) :=
    (hfb.continuousOn_f 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hφ_bot_Icc
  have hD_bot : Tendsto (fun a ↦ D (φ a)) atBot (𝓝 (D 1)) :=
    (hfb.continuousOn_D 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hφ_bot_Icc
  let L : ℝ := c * (β - 1) - (f β - f 1) + LI
  have hF_lim : Tendsto (fun a ↦ D (φ a) * deriv φ a) atBot (𝓝 L) := by
    have ht : Tendsto (fun a ↦ c * (β - φ a) - (f β - f (φ a)) + I a) atBot (𝓝 L) :=
      (((tendsto_const_nhds.sub hbot).const_mul c).sub
        (tendsto_const_nhds.sub hf_bot)).add hLI
    refine ht.congr' (Filter.Eventually.of_forall fun a ↦ ?_)
    have hid := hint a ξβ
    rw [hφξβ, hfb.D_beta_eq_zero, zero_mul, zero_sub] at hid
    dsimp [I]; linarith
  have hL_le : L ≤ 0 := le_of_tendsto hF_lim <|
    Filter.eventually_of_mem (Iio_mem_atBot ξβ) fun a ha ↦
      mul_nonpos_of_nonneg_of_nonpos
        (h.2.2.2.2.2.2.2.2.1 (φ a)
          ⟨by simpa [hφξβ] using hstrict ha, (hmem a).2.le⟩).le
        (hφ.deriv_nonpos a)
  suffices hL0 : L = 0 by rwa [hL0] at hF_lim
  by_contra hne
  have hL_neg : L < 0 := lt_of_le_of_ne hL_le hne
  have hD1_pos : 0 < D 1 := h.2.2.2.2.2.2.2.2.1 1 (right_mem_Ioc.mpr hβ1)
  have hd_lim : Tendsto (deriv φ) atBot (𝓝 (L / D 1)) := by
    refine (hF_lim.div hD_bot hD1_pos.ne').congr' ?_
    filter_upwards [Iio_mem_atBot ξβ] with a ha
    exact mul_div_cancel_left₀ _ (h.2.2.2.2.2.2.2.2.1 (φ a)
      ⟨by simpa [hφξβ] using hstrict ha, (hmem a).2.le⟩).ne'
  let δ : ℝ := -L / (2 * D 1)
  have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hL_neg) (by positivity)
  obtain ⟨A₀, hA₀⟩ := eventually_atBot.mp (hd_lim.eventually (Iio_mem_nhds (show L / D 1 < -δ by
    dsimp [δ]; rw [show -(-L / (2 * D 1)) = L / (2 * D 1) by ring]
    have : L / (2 * D 1) - L / D 1 = -L / (2 * D 1) := by field_simp [hD1_pos.ne']; ring
    linarith [div_pos (neg_pos.mpr hL_neg) (mul_pos two_pos hD1_pos)])))
  let A : ℝ := min A₀ (ξβ - 1)
  let B : ℝ := A - 2 / δ
  have hBA : B < A := by dsimp [B]; linarith [div_pos two_pos hδ_pos]
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hBA hcont.continuousOn
    fun x hx ↦ ((hreg x (h.2.2.2.2.2.2.2.2.1 (φ x)
      ⟨by
        have hlt : x < ξβ := hx.2.trans_le ((min_le_right A₀ (ξβ - 1)).trans (by linarith))
        simpa [hφξβ] using hstrict hlt,
        (hmem x).2.le⟩).ne').differentiableAt (by simp)).hasDerivAt
  have hdt : deriv φ t < -δ := hA₀ t ((ht.2.le).trans (min_le_left _ _))
  have hdiff : φ A - φ B = deriv φ t * (A - B) := by
    have h1 := hslope.symm; rwa [div_eq_iff (sub_pos.mpr hBA).ne'] at h1
  have hAB : A - B = 2 / δ := by dsimp [B]; ring
  have hmul : deriv φ t * (A - B) < -2 := by
    rw [hAB]; calc deriv φ t * (2 / δ) < (-δ) * (2 / δ) :=
        mul_lt_mul_of_pos_right hdt (div_pos two_pos hδ_pos)
      _ = -2 := by field_simp [hδ_pos.ne']
  linarith [(hrange A).1, (hrange B).2]

private lemma IsWavefront.tendsto_flux_atTop_zero {α γ β c : ℝ} {f D g φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hφ : IsWavefront f D g c φ) {ξα : ℝ} (hφξα : φ ξα = α) :
    Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) atTop (𝓝 0) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  obtain ⟨hcont, _, hrange, _, htop, hreg, _, hint⟩ := isWavefront_iff.mp hφ
  have hstrict := hφ.strictAnti hfb
  have hmem := hφ.mem_Ioo hfb
  have hgc : Continuous (fun ξ ↦ g (φ ξ)) :=
    hfb.continuousOn_g.comp_continuous hcont hrange
  let J : ℝ → ℝ := fun b ↦ -(∫ ξ in ξα..b, g (φ ξ))
  have hJ_mono : MonotoneOn J (Ici ξα) := fun b₁ hb₁ b₂ hb₂ h12 ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := volume) ξα b₁) (hgc.intervalIntegrable (μ := volume) b₁ b₂)
    have hnp : ∫ ξ in b₁..b₂, g (φ ξ) ≤ 0 := by
      have hnn : 0 ≤ ∫ ξ in b₁..b₂, -g (φ ξ) :=
        intervalIntegral.integral_nonneg h12 fun ξ hξ ↦ by
          have hle : φ ξ ≤ α := by simpa [hφξα] using hstrict.antitone (hb₁.trans hξ.1)
          have hlt : φ ξ < γ := hle.trans_lt hαγ
          exact neg_nonneg.mpr (h.2.2.2.2.2.2.2.2.2.2.1 (φ ξ) ⟨(hmem ξ).1, hlt⟩).le
      rw [intervalIntegral.integral_neg] at hnn; linarith
    dsimp [J]; linarith
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfb.continuousOn_f
  have hJ_bdd : ∀ b ≥ ξα, J b ≤ |c| + 2 * Mf := fun b hb ↦ by
    have hid := hint ξα b
    rw [hφξα, hfb.D_alpha_eq_zero, zero_mul, sub_zero] at hid
    have hFb : D (φ b) * deriv φ b ≤ 0 := by
      rcases eq_or_lt_of_le hb with rfl | hlt
      · rw [hφξα, hfb.D_alpha_eq_zero, zero_mul]
      · have hlt' : φ b < α := by simpa [hφξα] using hstrict hlt
        exact mul_nonpos_of_nonneg_of_nonpos
          (h.2.2.2.2.2.2.1 (φ b) ⟨(hmem b).1.le, hlt'⟩).le (hφ.deriv_nonpos b)
    have hf1 : |f α| ≤ Mf := by
      simpa [Real.norm_eq_abs] using hMf α ⟨h0α.le, (hαγ.trans (hγβ.trans hβ1)).le⟩
    have hf2 : |f (φ b)| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf (φ b) (hrange b)
    have hc_b : c * (φ b - α) ≤ |c| := by
      have h1 : |φ b - α| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hrange b).1, (hrange b).2]
      calc c * (φ b - α) ≤ |c * (φ b - α)| := le_abs_self _
        _ = |c| * |φ b - α| := abs_mul _ _
        _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
        _ = |c| := mul_one _
    dsimp [J]; linarith [le_abs_self (f α), neg_le_abs (f (φ b))]
  obtain ⟨LJ, hLJ⟩ := tendsto_atTop_sSup_of_monotoneOn hJ_mono hJ_bdd
  have hφ_top_Icc : Tendsto φ atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htop
      (Filter.Eventually.of_forall hrange)
  have hf_top : Tendsto (fun b ↦ f (φ b)) atTop (𝓝 (f 0)) :=
    (hfb.continuousOn_f 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hφ_top_Icc
  have hD_top : Tendsto (fun b ↦ D (φ b)) atTop (𝓝 (D 0)) :=
    (hfb.continuousOn_D 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hφ_top_Icc
  let L : ℝ := -c * (0 - α) + (f 0 - f α) + LJ
  have hF_lim : Tendsto (fun b ↦ D (φ b) * deriv φ b) atTop (𝓝 L) := by
    have ht : Tendsto (fun b ↦ -c * (φ b - α) + (f (φ b) - f α) + J b) atTop (𝓝 L) :=
      (((htop.sub tendsto_const_nhds).const_mul (-c)).add
        (hf_top.sub tendsto_const_nhds)).add hLJ
    refine ht.congr' (Filter.Eventually.of_forall fun b ↦ ?_)
    have hid := hint ξα b
    rw [hφξα, hfb.D_alpha_eq_zero, zero_mul, sub_zero] at hid
    dsimp [J]; linarith
  have hL_le : L ≤ 0 := le_of_tendsto hF_lim <|
    Filter.eventually_of_mem (Ioi_mem_atTop ξα) fun b hb ↦
      mul_nonpos_of_nonneg_of_nonpos
        (h.2.2.2.2.2.2.1 (φ b)
          ⟨(hmem b).1.le, by simpa [hφξα] using hstrict hb⟩).le
        (hφ.deriv_nonpos b)
  suffices hL0 : L = 0 by rwa [hL0] at hF_lim
  by_contra hne
  have hL_neg : L < 0 := lt_of_le_of_ne hL_le hne
  have hD0_pos : 0 < D 0 := h.2.2.2.2.2.2.1 0 (left_mem_Ico.mpr h0α)
  have hd_lim : Tendsto (deriv φ) atTop (𝓝 (L / D 0)) := by
    refine (hF_lim.div hD_top hD0_pos.ne').congr' ?_
    filter_upwards [Ioi_mem_atTop ξα] with b hb
    exact mul_div_cancel_left₀ _ (h.2.2.2.2.2.2.1 (φ b)
      ⟨(hmem b).1.le, by simpa [hφξα] using hstrict hb⟩).ne'
  let δ : ℝ := -L / (2 * D 0)
  have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hL_neg) (by positivity)
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp (hd_lim.eventually (Iio_mem_nhds (show L / D 0 < -δ by
    dsimp [δ]; rw [show -(-L / (2 * D 0)) = L / (2 * D 0) by ring]
    have : L / (2 * D 0) - L / D 0 = -L / (2 * D 0) := by field_simp [hD0_pos.ne']; ring
    linarith [div_pos (neg_pos.mpr hL_neg) (mul_pos two_pos hD0_pos)])))
  let A : ℝ := max A₀ (ξα + 1)
  let B : ℝ := A + 2 / δ
  have hAB : A < B := by dsimp [B]; linarith [div_pos two_pos hδ_pos]
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hAB hcont.continuousOn
    fun x hx ↦ ((hreg x (h.2.2.2.2.2.2.1 (φ x)
      ⟨(hmem x).1.le, by
        simpa [hφξα] using hstrict ((show ξα < A by linarith [le_max_right A₀ (ξα + 1)]).trans
          hx.1)⟩).ne').differentiableAt (by simp)).hasDerivAt
  have hdt : deriv φ t < -δ := hA₀ t ((le_max_left _ _).trans ht.1.le)
  have hdiff : φ B - φ A = deriv φ t * (B - A) := by
    have h1 := hslope.symm; rwa [div_eq_iff (sub_pos.mpr hAB).ne'] at h1
  have hBA : B - A = 2 / δ := by dsimp [B]; ring
  have hmul : deriv φ t * (B - A) < -2 := by
    rw [hBA]; calc deriv φ t * (2 / δ) < (-δ) * (2 / δ) :=
        mul_lt_mul_of_pos_right hdt (div_pos two_pos hδ_pos)
      _ = -2 := by field_simp [hδ_pos.ne']
  linarith [(hrange B).1, (hrange A).2]

private lemma integral_eq_on_subinterval {α γ β c a b : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b)
    (hz_cont : ContinuousOn z (Icc a b))
    (hint : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume a b)
    (hderiv : ∀ u ∈ Ioo a b, HasDerivAt z (deriv f u - c - D u * g u / z u) u) :
    ∀ φ ∈ Icc a b,
      z φ - z a = (f φ - f a) - c * (φ - a) - ∫ σ in a..φ, D σ * g σ / z σ := by
  intro φ hφ
  have hsub : uIcc a φ ⊆ uIcc a b := by
    rw [uIcc_of_le hφ.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hφ.2
  have hfc := derivWithin_f_continuousOn hfb
  have h1 : IntervalIntegrable (derivWithin f (Icc 0 1)) volume a φ :=
    (hfc.mono (Icc_subset_Icc ha.1 (hφ.2.trans hb.2))).intervalIntegrable_of_Icc hφ.1
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a φ := intervalIntegrable_const
  have h3 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume a φ := hint.mono_set hsub
  have hftc : ∫ u in a..φ, (derivWithin f (Icc 0 1) u - c - D u * g u / z u) = z φ - z a :=
    integral_eq_sub_of_hasDerivAt_of_le hφ.1 (hz_cont.mono (Icc_subset_Icc_right hφ.2))
      (fun u hu ↦ by
        have hu' : u ∈ Ioo (0 : ℝ) 1 :=
          ⟨ha.1.trans_lt hu.1, (hu.2.trans_le hφ.2).trans_le hb.2⟩
        rw [derivWithin_f_eq_deriv hu']; exact hderiv u ⟨hu.1, hu.2.trans_le hφ.2⟩)
      ((h1.sub h2).sub h3)
  have hf_int : ∫ u in a..φ, derivWithin f (Icc 0 1) u = f φ - f a :=
    integral_eq_sub_of_hasDerivAt_of_le hφ.1
      (hfb.continuousOn_f.mono (Icc_subset_Icc ha.1 (hφ.2.trans hb.2)))
      (fun u hu ↦ by
        have hu' : u ∈ Ioo (0 : ℝ) 1 :=
          ⟨ha.1.trans_lt hu.1, (hu.2.trans_le hφ.2).trans_le hb.2⟩
        rw [derivWithin_f_eq_deriv hu']; exact hfb.hasDerivAt_f hu') h1
  rw [← hftc, integral_sub (h1.sub h2) h3, integral_sub h1 h2, hf_int,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Backward reduction: every decreasing wavefront profile `φ` induces a solution `z` of the
singular first-order BVP on `[0, 1]` with the same wave speed `c`. -/
theorem IsWavefront.exists_isSingularBVP {α γ β c : ℝ} {f D g φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hφ : IsWavefront f D g c φ) :
    ∃ z, IsSingularBVP α β f D g c z := by
  classical
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  have hαβ : α < β := hαγ.trans hγβ
  obtain ⟨_, _, _, _, _, _, hflux_cont, _⟩ := isWavefront_iff.mp hφ
  have hmem := hφ.mem_Ioo hfb
  have hstrict := hφ.strictAnti hfb
  have hdneg := hφ.deriv_neg_of_D_ne_zero hfb
  obtain ⟨hh1, hh2, hh3, hh4⟩ := sub_h_cont hfb
  let ζ : ℝ → ℝ := fun u ↦
    if hu : u ∈ Ioo (0 : ℝ) 1 then (hφ.exists_eq_of_mem_Ioo hu).choose else 0
  have hφζ : ∀ u ∈ Ioo (0 : ℝ) 1, φ (ζ u) = u := fun u hu ↦ by
    simp only [ζ, hu, ↓reduceDIte]
    exact (hφ.exists_eq_of_mem_Ioo hu).choose_spec
  have hζ_anti : StrictAntiOn ζ (Ioo 0 1) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    by_contra hge; push Not at hge
    exact hlt.not_ge (by simpa [hφζ u₁ hu₁, hφζ u₂ hu₂] using hstrict.antitone hge)
  have hζ_unique : ∀ {ξ u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → φ ξ = u → ξ = ζ u :=
    fun {ξ u} hu hξ ↦ hstrict.injective (hξ.trans (hφζ u hu).symm)
  have hζ_cont_ioo : ContinuousOn ζ (Ioo 0 1) := fun u hu ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let a : ℝ := φ (ζ u + ε / 2)
    let b : ℝ := φ (ζ u - ε / 2)
    have ha_lt : a < u := by simpa [hφζ u hu] using hstrict (by linarith : ζ u < ζ u + ε / 2)
    have hb_gt : u < b := by simpa [hφζ u hu] using hstrict (by linarith : ζ u - ε / 2 < ζ u)
    refine ⟨min (u - a) (b - u), lt_min (sub_pos.mpr ha_lt) (sub_pos.mpr hb_gt),
      fun v hv hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have hv1 : a < v := by linarith [min_le_left (u - a) (b - u)]
    have hv2 : v < b := by linarith [min_le_right (u - a) (b - u)]
    have h1 : ζ u - ε / 2 < ζ v := by
      have hlt := hζ_anti hv (hmem (ζ u - ε / 2)) hv2
      rwa [← hζ_unique (hmem (ζ u - ε / 2)) rfl] at hlt
    have h2 : ζ v < ζ u + ε / 2 := by
      have hlt := hζ_anti (hmem (ζ u + ε / 2)) hv hv1
      rwa [← hζ_unique (hmem (ζ u + ε / 2)) rfl] at hlt
    exact ⟨by linarith, by linarith⟩
  let z : ℝ → ℝ := fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then D u * deriv φ (ζ u) else 0
  have hz0 : z 0 = 0 := by dsimp [z]; simp
  have hz1 : z 1 = 0 := by dsimp [z]; simp
  have hzα : z α = 0 := by
    simp [z, h0α, hαβ.trans hβ1, hfb.D_alpha_eq_zero]
  have hzβ : z β = 0 := by
    simp [z, h0α.trans hαβ, hβ1, hfb.D_beta_eq_zero]
  have hz_eq_F : ∀ u ∈ Ioo (0 : ℝ) 1, z u = D (φ (ζ u)) * deriv φ (ζ u) := fun u hu ↦ by
    simp only [z, hu, ↓reduceIte, hφζ u hu]
  have hz_cont_ioo : ContinuousOn z (Ioo 0 1) :=
    (hflux_cont.comp_continuousOn hζ_cont_ioo).congr hz_eq_F
  have hζ_atTop : Tendsto ζ (𝓝[>] 0) atTop := tendsto_atTop.mpr fun M ↦ by
    filter_upwards [Ioo_mem_nhdsGT (hmem M).1] with u hu
    have hlt : φ (ζ u) < φ M := by rw [hφζ u ⟨hu.1, hu.2.trans (hmem M).2⟩]; exact hu.2
    by_contra hlt'; push Not at hlt'
    exact hlt.not_ge (hstrict.antitone hlt'.le)
  have hζ_atBot : Tendsto ζ (𝓝[<] 1) atBot := tendsto_atBot.mpr fun M ↦ by
    filter_upwards [Ioo_mem_nhdsLT (hmem M).2] with u hu
    have hgt : φ M < φ (ζ u) := by rw [hφζ u ⟨(hmem M).1.trans hu.1, hu.2⟩]; exact hu.1
    by_contra hgt'; push Not at hgt'
    exact hgt.not_ge (hstrict.antitone hgt'.le)
  have hflux_top := hφ.tendsto_flux_atTop_zero hfb (hφζ α ⟨h0α, hαβ.trans hβ1⟩)
  have hflux_bot := hφ.tendsto_flux_atBot_zero hfb (hφζ β ⟨h0α.trans hαβ, hβ1⟩)
  have hz_cont : ContinuousOn z (Icc 0 1) := by
    refine continuousOn_Icc_of_tendsto zero_lt_one hz_cont_ioo ?_ ?_
    · have ht : Tendsto (fun u ↦ D (φ (ζ u)) * deriv φ (ζ u)) (𝓝[>] 0) (𝓝 (z 0)) := by
        rw [hz0]; exact hflux_top.comp hζ_atTop
      exact ht.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦
        (hz_eq_F u hu).symm)
    · have ht : Tendsto (fun u ↦ D (φ (ζ u)) * deriv φ (ζ u)) (𝓝[<] 1) (𝓝 (z 1)) := by
        rw [hz1]; exact hflux_bot.comp hζ_atBot
      exact ht.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦
        (hz_eq_F u hu).symm)
  have hz_neg1 : ∀ u ∈ Ioo 0 α, z u < 0 := fun u hu ↦ by
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (hαβ.trans hβ1)⟩
    have hDu : 0 < D u := h.2.2.2.2.2.2.1 u ⟨hu.1.le, hu.2⟩
    simp only [z, hu', ↓reduceIte]
    exact mul_neg_of_pos_of_neg hDu (hdneg (ζ u) (by rw [hφζ u hu']; exact hDu.ne'))
  have hz_pos2 : ∀ u ∈ Ioo α β, 0 < z u := fun u hu ↦ by
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨h0α.trans hu.1, hu.2.trans hβ1⟩
    have hDu : D u < 0 := h.2.2.2.2.2.2.2.1 u hu
    simp only [z, hu', ↓reduceIte]
    exact mul_pos_of_neg_of_neg hDu (hdneg (ζ u) (by rw [hφζ u hu']; exact hDu.ne))
  have hz_neg3 : ∀ u ∈ Ioo β 1, z u < 0 := fun u hu ↦ by
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨(h0α.trans hαβ).trans hu.1, hu.2⟩
    have hDu : 0 < D u := h.2.2.2.2.2.2.2.2.1 u ⟨hu.1, hu.2.le⟩
    simp only [z, hu', ↓reduceIte]
    exact mul_neg_of_pos_of_neg hDu (hdneg (ζ u) (by rw [hφζ u hu']; exact hDu.ne'))
  have hz_deriv : ∀ {a b : ℝ}, Ioo a b ⊆ Ioo (0 : ℝ) 1 \ {γ} → (∀ v ∈ Ioo a b, D v ≠ 0) →
      ∀ u ∈ Ioo a b, HasDerivAt z (deriv f u - c - D u * g u / z u) u :=
    fun {a b} hab hDne u hu ↦ by
      have hd := (hφ.backward_inv_deriv hfb hab hDne hu (fun v hv ↦ hφζ v (hab hv).1)
        (hζ_anti.mono (fun _ hv ↦ (hab hv).1))).2
      have hzu : z u = D u * deriv φ (ζ u) := by simp only [z, (hab hu).1, ↓reduceIte]
      rw [hzu]
      exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2)
        fun v hv ↦ by simp only [z, (hab hv).1, ↓reduceIte])
  have hd1 : ∀ u ∈ Ioo 0 α, HasDerivAt z (deriv f u - c - D u * g u / z u) u :=
    hz_deriv (fun u hu ↦ ⟨⟨hu.1, hu.2.trans (hαβ.trans hβ1)⟩, (hu.2.trans hαγ).ne⟩)
      (fun u hu ↦ (h.2.2.2.2.2.2.1 u ⟨hu.1.le, hu.2⟩).ne')
  have hd2 : ∀ u ∈ Ioo α γ, HasDerivAt z (deriv f u - c - D u * g u / z u) u :=
    hz_deriv (fun u hu ↦ ⟨⟨h0α.trans hu.1, hu.2.trans (hγβ.trans hβ1)⟩, hu.2.ne⟩)
      (fun u hu ↦ (h.2.2.2.2.2.2.2.1 u ⟨hu.1, hu.2.trans hγβ⟩).ne)
  have hd3 : ∀ u ∈ Ioo γ β, HasDerivAt z (deriv f u - c - D u * g u / z u) u :=
    hz_deriv (fun u hu ↦ ⟨⟨(h0α.trans hαγ).trans hu.1, hu.2.trans hβ1⟩, hu.1.ne'⟩)
      (fun u hu ↦ (h.2.2.2.2.2.2.2.1 u ⟨hαγ.trans hu.1, hu.2⟩).ne)
  have hd4 : ∀ u ∈ Ioo β 1, HasDerivAt z (deriv f u - c - D u * g u / z u) u :=
    hz_deriv (fun u hu ↦ ⟨⟨(h0α.trans hαβ).trans hu.1, hu.2⟩, (hγβ.trans hu.1).ne'⟩)
      (fun u hu ↦ (h.2.2.2.2.2.2.2.2.1 u ⟨hu.1, hu.2.le⟩).ne')
  have hw1 := isSingularSubSol_sub1_of_z hfb
    (hz_cont.mono (Icc_subset_Icc_right (hαβ.trans hβ1).le))
    fun u hu ↦ ⟨hz_neg1 u hu, hd1 u hu⟩
  have hw2 := isSingularSubSol_sub2_of_z hfb
    (hz_cont.mono (Icc_subset_Icc h0α.le (hγβ.trans hβ1).le))
    fun u hu ↦ ⟨hz_pos2 u ⟨hu.1, hu.2.trans hγβ⟩, hd2 u hu⟩
  have hw3 := isSingularSubSol_sub3_of_z hfb
    (hz_cont.mono (Icc_subset_Icc (h0α.trans hαγ).le hβ1.le))
    fun u hu ↦ ⟨hz_pos2 u ⟨hαγ.trans hu.1, hu.2⟩, hd3 u hu⟩
  have hw4 := isSingularSubSol_sub4_of_z hfb
    (hz_cont.mono (Icc_subset_Icc_left (h0α.trans hαβ).le))
    fun u hu ↦ ⟨hz_neg3 u hu, hd4 u hu⟩
  have hint1 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume 0 α := by
    have hQ1 : ContinuousOn (QSub1 α D g) (Icc 0 α) := by
      have hrew : QSub1 α D g = fun t ↦ -(D (α - t) * g (α - t)) := funext fun t ↦ by
        rw [QSub1_def, DSub1_def, gSub1_def, mul_neg]
      rw [hrew]
      exact ((hfb.continuousOn_D.comp (continuousOn_const_sub α (Icc 0 α))
        (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, hαβ, hβ1]⟩)).mul
        (hfb.continuousOn_g.comp (continuousOn_const_sub α (Icc 0 α))
          (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, hαβ, hβ1]⟩))).neg
    have hraw := ((hw1.intervalIntegrable_div h0α hh1 hQ1 fun t ht ↦ by
      rw [QSub1_def, DSub1_def, gSub1_def, mul_neg]
      exact neg_pos.mpr (hfb.mul_D_g_neg_on_Ioo_zero_alpha
        ⟨by linarith [ht.2], by linarith [ht.1]⟩)).comp_sub_left α).symm
    rw [sub_self, sub_zero] at hraw
    exact hraw.neg.congr fun σ _ ↦ by
      rw [Pi.neg_apply, QSub1_def, DSub1_def, gSub1_def, sub_sub_cancel, mul_neg, neg_div, neg_neg]
  have hint2 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume α γ := by
    have hQ2 : ContinuousOn (QSub2 D g) (Icc α γ) := by
      have hrew : QSub2 D g = fun t ↦ D t * g t := funext fun t ↦ by
        rw [QSub2_def, DSub2_def, gSub2_def, neg_mul_neg]
      rw [hrew]
      exact (hfb.continuousOn_D.mono (Icc_subset_Icc h0α.le (hγβ.trans hβ1).le)).mul
        (hfb.continuousOn_g.mono (Icc_subset_Icc h0α.le (hγβ.trans hβ1).le))
    exact (hw2.intervalIntegrable_div hαγ hh2 hQ2 fun t ht ↦ by
      rw [QSub2_def, DSub2_def, gSub2_def, neg_mul_neg]
      exact hfb.mul_D_g_pos_on_Ioo_alpha_gamma ht).neg.congr fun σ _ ↦ by
        rw [Pi.neg_apply, QSub2_def, DSub2_def, gSub2_def, neg_mul_neg, div_neg, neg_neg]
  have hint3 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume γ β := by
    have hQ3 : ContinuousOn (QSub3 γ β D g) (Icc γ β) := by
      have hrew : QSub3 γ β D g = fun t ↦ -(D (γ + β - t) * g (γ + β - t)) := funext fun t ↦ by
        rw [QSub3_def, DSub3_def, gSub3_def, neg_mul]
      rw [hrew]
      exact ((hfb.continuousOn_D.comp (continuousOn_const_sub (γ + β) (Icc γ β))
        (fun t ht ↦ ⟨by linarith [ht.2, h0α, hαγ], by linarith [ht.1, hβ1]⟩)).mul
        (hfb.continuousOn_g.comp (continuousOn_const_sub (γ + β) (Icc γ β))
          (fun t ht ↦ ⟨by linarith [ht.2, h0α, hαγ], by linarith [ht.1, hβ1]⟩))).neg
    have hraw := ((hw3.intervalIntegrable_div hγβ hh3 hQ3 fun t ht ↦ by
      rw [QSub3_def, DSub3_def, gSub3_def, neg_mul]
      exact neg_pos.mpr (hfb.mul_D_g_neg_on_Ioo_gamma_beta
        ⟨by linarith [ht.2], by linarith [ht.1]⟩)).comp_sub_left (γ + β)).symm
    rw [show γ + β - β = γ by ring, show γ + β - γ = β by ring] at hraw
    exact hraw.congr fun σ _ ↦ by
      rw [QSub3_def, DSub3_def, gSub3_def, show γ + β - (γ + β - σ) = σ by ring,
        neg_mul, neg_div, div_neg, neg_neg]
  have hint4 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume β 1 := by
    have hQ4 : ContinuousOn (QSub4 D g) (Icc β 1) := by
      have hrew : QSub4 D g = fun t ↦ D t * g t := funext (QSub4_def D g)
      rw [hrew]
      exact (hfb.continuousOn_D.mono (Icc_subset_Icc_left (h0α.trans hαβ).le)).mul
        (hfb.continuousOn_g.mono (Icc_subset_Icc_left (h0α.trans hαβ).le))
    exact (hw4.intervalIntegrable_div hβ1 hh4 hQ4 fun t ht ↦ by
      rw [QSub4_def]; exact hfb.mul_D_g_pos_on_Ioo_beta_one ht).congr fun σ _ ↦ by
        rw [QSub4_def]
  have hint01 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume 0 1 :=
    ((hint1.trans hint2).trans hint3).trans hint4
  have hint_sub : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume a b := fun {a b} ha hb ↦
    hint01.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hαI : α ∈ Icc (0 : ℝ) 1 := ⟨h0α.le, (hαβ.trans hβ1).le⟩
  have hγI : γ ∈ Icc (0 : ℝ) 1 := ⟨(h0α.trans hαγ).le, (hγβ.trans hβ1).le⟩
  have hβI : β ∈ Icc (0 : ℝ) 1 := ⟨(h0α.trans hαβ).le, hβ1.le⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs1 := integral_eq_on_subinterval hfb h0I hαI h0α
    (hz_cont.mono (Icc_subset_Icc_right (hαβ.trans hβ1).le)) hint1 hd1
  have hs2 := integral_eq_on_subinterval hfb hαI hγI hαγ
    (hz_cont.mono (Icc_subset_Icc h0α.le (hγβ.trans hβ1).le)) hint2 hd2
  have hs3 := integral_eq_on_subinterval hfb hγI hβI hγβ
    (hz_cont.mono (Icc_subset_Icc (h0α.trans hαγ).le hβ1.le)) hint3 hd3
  have hs4 := integral_eq_on_subinterval hfb hβI h1I hβ1
    (hz_cont.mono (Icc_subset_Icc_left (h0α.trans hαβ).le)) hint4 hd4
  have hstep : ∀ {a u : ℝ}, a ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      z a = (f a - f 0) - c * a - ∫ σ in (0 : ℝ)..a, D σ * g σ / z σ →
      z u - z a = (f u - f a) - c * (u - a) - ∫ σ in a..u, D σ * g σ / z σ →
      z u = (f u - f 0) - c * u - ∫ σ in (0 : ℝ)..u, D σ * g σ / z σ :=
    fun {a u} ha hu hza hseg ↦ by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub h0I ha) (hint_sub ha hu)
      linarith
  have hza0 : z 0 = (f 0 - f 0) - c * 0 - ∫ σ in (0 : ℝ)..0, D σ * g σ / z σ := by simp [hz0]
  have hzα_eq := hstep h0I hαI hza0 (hs1 α (right_mem_Icc.mpr h0α.le))
  have hzγ_eq := hstep hαI hγI hzα_eq (hs2 γ (right_mem_Icc.mpr hαγ.le))
  have hzβ_eq := hstep hγI hβI hzγ_eq (hs3 β (right_mem_Icc.mpr hγβ.le))
  refine ⟨z, isSingularBVP_iff.mpr
    ⟨hz_cont, hz0, hzα, hzβ, hz1, hz_neg1, hz_pos2, hz_neg3, ?_⟩⟩
  intro u hu; refine ⟨hint_sub h0I hu, ?_⟩
  rcases le_or_gt u α with h1 | h1; · exact hstep h0I hu hza0 (hs1 u ⟨hu.1, h1⟩)
  rcases le_or_gt u γ with h2 | h2; · exact hstep hαI hu hzα_eq (hs2 u ⟨h1.le, h2⟩)
  rcases le_or_gt u β with h3 | h3; · exact hstep hγI hu hzγ_eq (hs3 u ⟨h2.le, h3⟩)
  exact hstep hβI hu hzβ_eq (hs4 u ⟨h3.le, hu.2⟩)

end Papers.arxiv_2304_02305
