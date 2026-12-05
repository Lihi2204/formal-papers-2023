module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Estimates of size of cycle in a predator-prey system II", arXiv:2311.16735 (v1),
   https://arxiv.org/abs/2311.16735. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.16735/README.md.
-/

public import Papers.arxiv_2311_16735.System

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Phase-Plane Crossing Lemmas

Establishes the four transverse phase-plane crossing lemmas (`crossRegion1`, `crossRegion2`,
`crossRegion3`, `crossRegion4`) between the prey and predator isoclines `x = h(s)` and `s = λ`.

## Main declarations

* `Papers.«arxiv-2311.16735».Params.crossRegion1`, `Params.crossRegion2`,
  `Params.crossRegion3`, `Params.crossRegion4`.

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 1 ("The proof of Theorem A", lines 492–516): phase-plane transitions across
    Regions 1–4 (`P₀ → P₁ → P₂ → P₃ → P₄`).

-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2311_16735

namespace Params

/-! ### 1. First-Exit Barrier Calculus -/

private theorem exists_first_zero_of_lt_of_ge {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 ≤ f b) :
    ∃ tstar ∈ Ioc a b, f tstar = 0 ∧ ∀ t ∈ Ico a tstar, f t < 0 := by
  let S : Set ℝ := {t ∈ Icc a b | 0 ≤ f t}
  have hS_closed : IsClosed S :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ha_lt : a < tstar := lt_of_le_of_ne htstar_mem.1.1 (fun h ↦ by linarith [h ▸ htstar_mem.2])
  have hlt : ∀ t ∈ Ico a tstar, f t < 0 := fun t ht ↦ by
    by_contra hle
    exact (not_le_of_gt ht.2)
      (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩, not_lt.mp hle⟩)
  have hf_le : f tstar ≤ 0 := by
    have htend : Tendsto f (𝓝[<] tstar) (𝓝 (f tstar)) :=
      (hf tstar htstar_mem.1).mono_left (nhdsWithin_le_of_mem (mem_of_superset
        (Ioo_mem_nhdsLT ha_lt) fun t ht ↦ ⟨ht.1.le, ht.2.le.trans htstar_mem.1.2⟩))
    exact le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT ha_lt)
      fun t ht ↦ (hlt t ⟨ht.1.le, ht.2⟩).le)
  exact ⟨tstar, ⟨ha_lt, htstar_mem.1.2⟩, le_antisymm hf_le htstar_mem.2, hlt⟩

private theorem pos_on_Ioc_of_zero_imp_deriv_pos {g g' : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hg_cont : ContinuousOn g (Icc t₀ t₁))
    (hg_deriv : ∀ t ∈ Ioc t₀ t₁, HasDerivAt g (g' t) t)
    (h_init : ∀ᶠ t in 𝓝[>] t₀, 0 < g t)
    (h_bar : ∀ t ∈ Ioc t₀ t₁, g t = 0 → 0 < g' t) :
    ∀ t ∈ Ioc t₀ t₁, 0 < g t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad_mem, ht_bad_le⟩ := hnot
  obtain ⟨a, ha_gt, ha_pos⟩ := (nhdsGT_basis t₀).mem_iff.mp h_init
  let c : ℝ := min ((t₀ + min a t_bad) / 2) t_bad
  have hc_gt : t₀ < c := lt_min (by linarith [lt_min ha_gt ht_bad_mem.1]) ht_bad_mem.1
  have hc_lt_a : c < a := (min_le_left _ _).trans_lt (by linarith [min_le_left a t_bad, ha_gt])
  have hc_le_bad : c ≤ t_bad := min_le_right _ _
  have hc_pos : 0 < g c := ha_pos ⟨hc_gt, hc_lt_a⟩
  have hsub : Icc c t_bad ⊆ Icc t₀ t₁ := fun t ht ↦
    ⟨hc_gt.le.trans ht.1, ht.2.trans ht_bad_mem.2⟩
  obtain ⟨tstar, htstar_mem, htstar_zero, htstar_neg⟩ :=
    exists_first_zero_of_lt_of_ge hc_le_bad (hg_cont.neg.mono hsub)
      (neg_lt_zero.mpr hc_pos) (neg_nonneg.mpr ht_bad_le)
  have htstar_Ioc : tstar ∈ Ioc t₀ t₁ :=
    ⟨hc_gt.trans htstar_mem.1, htstar_mem.2.trans ht_bad_mem.2⟩
  have hg_zero : g tstar = 0 := neg_eq_zero.mp htstar_zero
  have hd_pos : 0 < g' tstar := h_bar tstar htstar_Ioc hg_zero
  have hslope : Tendsto (slope g tstar) (𝓝[<] tstar) (𝓝 (g' tstar)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hg_deriv tstar htstar_Ioc)).mono_left
      (nhdsWithin_mono tstar fun _ (hr : _ < tstar) ↦ ne_of_lt hr)
  obtain ⟨s, hs_pos, hs_Ioo⟩ :=
    ((hslope.eventually (Ioi_mem_nhds hd_pos)).and (Ioo_mem_nhdsLT htstar_mem.1)).exists
  have hgs_pos : 0 < g s := neg_lt_zero.mp (htstar_neg s ⟨hs_Ioo.1.le, hs_Ioo.2⟩)
  have hslope_neg : slope g tstar s < 0 := by
    rw [slope_def_field, hg_zero, sub_zero]
    exact div_neg_of_pos_of_neg hgs_pos (sub_neg.mpr hs_Ioo.2)
  linarith

private theorem hasDerivAt_const_posEquil (p : Params) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ p.posEquilibrium) (p.vectorField p.posEquilibrium) t :=
  (hasDerivAt_const t p.posEquilibrium).congr_deriv p.vectorField_posEquilibrium.symm

/-! ### 2. Region 1–4 Transverse Crossing Lemmas -/

/-- **Region 1 crossing (`P₀ → P₁`)**: starting at `P₀ = (s₀, h s₀)` with `λ < s₀ < 1`,
a positive solution `γ` of system `(*)` on `Ici t₀` enters Region 1 immediately for `t > t₀`,
crosses `s = λ` at a first time `t₁ > t₀` with `P₁ = (λ, x₁)` and `h λ < x₁`, and stays in
Region 1 (`h s < x ∧ λ < s`, with `s` strictly decreasing and `x` strictly increasing) on
`Ioo t₀ t₁`. -/
theorem crossRegion1 (p : Params) {γ : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Ici t₀))
    (hs₀_gt : p.lam < s₀) (hs₀_lt : s₀ < 1) (hinit : γ t₀ = (s₀, p.h s₀)) :
    ∃ t₁ > t₀,
      (γ t₁).1 = p.lam ∧ p.h p.lam < (γ t₁).2 ∧
      (∀ t ∈ Ioo t₀ t₁, p.inRegion1 (γ t)) ∧
      StrictAntiOn (fun t ↦ (γ t).1) (Icc t₀ t₁) ∧
      StrictMonoOn (fun t ↦ (γ t).2) (Icc t₀ t₁) := by
  let g : ℝ → ℝ := fun t ↦ (γ t).2 - p.h (γ t).1
  let g' : ℝ → ℝ := fun t ↦
    p.m * ((γ t).1 - p.lam) * (γ t).2 -
      (1 - p.a - 2 * (γ t).1) * ((p.h (γ t).1 - (γ t).2) * (γ t).1)
  have hg_deriv : ∀ t ∈ Ici t₀, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hh := (p.hasDerivAt_h (γ t).1).comp t (hγ.hasDerivAt_s ht)
    exact (hγ.hasDerivAt_x ht).sub hh
  have hg0 : g t₀ = 0 := by simp [g, hinit]
  have hg'0 : 0 < g' t₀ := by
    have hh_pos : 0 < p.h s₀ := p.h_pos_of_mem_Icc (p.hlam.le.trans hs₀_gt.le) hs₀_lt
    simp only [g', hinit, sub_self, zero_mul, mul_zero, sub_zero]
    exact mul_pos (mul_pos p.hm (sub_pos.mpr hs₀_gt)) hh_pos
  have hg_init : ∀ᶠ t in 𝓝[>] t₀, 0 < g t := by
    have hslope : Tendsto (slope g t₀) (𝓝[>] t₀) (𝓝 (g' t₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hg_deriv t₀ le_rfl)).mono_left
        (nhdsWithin_mono t₀ fun _ (hr : t₀ < _) ↦ ne_of_gt hr)
    filter_upwards [hslope.eventually (Ioi_mem_nhds hg'0), self_mem_nhdsWithin] with t ht_sl ht_gt
    have hgt : t₀ < t := ht_gt
    rw [slope_def_field, hg0, sub_zero, lt_div_iff₀ (sub_pos.mpr hgt)] at ht_sl
    linarith
  have hg_pos_Ioo : ∀ T > t₀, (∀ t ∈ Ioo t₀ T, p.lam < (γ t).1) →
      ∀ t ∈ Ioo t₀ T, 0 < g t := by
    intro T hT hs_gt t ht
    refine pos_on_Ioc_of_zero_imp_deriv_pos
      (fun r hr ↦ (hg_deriv r hr.1).continuousAt.continuousWithinAt)
      (fun r hr ↦ hg_deriv r hr.1.le) hg_init (fun r hr hgr0 ↦ ?_) t ⟨ht.1, le_rfl⟩
    have hr_s : p.lam < (γ r).1 := hs_gt r ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hr_x : (γ r).2 = p.h (γ r).1 := by linarith [show g r = 0 from hgr0]
    have hpos_x : 0 < (γ r).2 := hγ.x_pos hr.1.le
    rw [hr_x] at hpos_x
    simp only [g', hr_x, sub_self, zero_mul, mul_zero, sub_zero]
    exact mul_pos (mul_pos p.hm (sub_pos.mpr hr_s)) hpos_x
  have hconst_posEquil : ∀ T ≥ t₀, γ T = p.posEquilibrium → False := fun T hT hEq ↦ by
    have heq := p.eqOn_of_solOn_ordConnected ordConnected_Ici hT
      (fun r hr ↦ (hγ r hr).2) (fun r _ ↦ p.hasDerivAt_const_posEquil r)
      hEq (le_rfl : t₀ ∈ Ici t₀)
    have : s₀ = p.lam := by rw [hinit] at heq; exact congrArg Prod.fst heq
    linarith
  have hs_cross : ∃ T > t₀, (γ T).1 ≤ p.lam := by
    by_contra hnot
    push Not at hnot
    have hg_all : ∀ t > t₀, 0 < g t := fun t ht ↦
      hg_pos_Ioo (t + 1) (by linarith) (fun r hr ↦ hnot r hr.1) t ⟨ht, by linarith⟩
    have hs_anti : StrictAntiOn (fun t ↦ (γ t).1) (Ici t₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici t₀)
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      rw [(hγ.hasDerivAt_s hr.le).deriv]
      have hgr : 0 < g r := hg_all r hr
      exact mul_neg_of_neg_of_pos (by linarith [show g r = (γ r).2 - p.h (γ r).1 from rfl])
        (hγ.s_pos hr.le)
    have hx_mono : StrictMonoOn (fun t ↦ (γ t).2) (Ici t₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici t₀)
        (continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      rw [(hγ.hasDerivAt_x hr.le).deriv]
      exact mul_pos (mul_pos p.hm (sub_pos.mpr (hnot r hr))) (hγ.x_pos hr.le)
    by_cases hhalf : ∀ t ≥ t₀, (1 - p.a) / 2 ≤ (γ t).1
    · let Mh : ℝ := (1 + p.a) ^ 2 / 4
      let c : ℝ := p.m * ((1 - p.a) / 2 - p.lam) * (γ t₀).2
      have hc_pos : 0 < c := by
        have h1 : 0 < (1 - p.a) / 2 - p.lam := by linarith [p.hcond]
        exact mul_pos (mul_pos p.hm h1) (hγ.x_pos le_rfl)
      have hx_grow : ∀ t ≥ t₀, (γ t₀).2 + c * (t - t₀) ≤ (γ t).2 := fun t ht ↦ by
        have hlo : ∀ r ∈ interior (Icc t₀ t), c ≤ deriv (fun u ↦ (γ u).2) r := fun r hr ↦ by
          rw [interior_Icc] at hr
          rw [(hγ.hasDerivAt_x hr.1.le).deriv]
          have h1 : (1 - p.a) / 2 - p.lam ≤ (γ r).1 - p.lam := by linarith [hhalf r hr.1.le]
          have h2 : (γ t₀).2 ≤ (γ r).2 := hx_mono.monotoneOn le_rfl hr.1.le hr.1.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 p.hm.le) h2
            (hγ.x_pos le_rfl).le (mul_nonneg p.hm.le (by linarith [p.hcond]))
        have hmv := (convex_Icc t₀ t).mul_sub_le_image_sub_of_le_deriv
          (continuousOn_snd.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            exact (hγ.hasDerivAt_x hr.1.le).differentiableAt.differentiableWithinAt)
          hlo t₀ ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
        dsimp at hmv; linarith
      let T₁ : ℝ := t₀ + max 0 ((Mh + 1 - (γ t₀).2) / c) + 1
      have hT₁_gt : t₀ < T₁ := by
        have h1 : 0 ≤ max 0 ((Mh + 1 - (γ t₀).2) / c) := le_max_left _ _
        linarith
      have hT₁_x : Mh + 1 ≤ (γ T₁).2 := by
        have hg1 := hx_grow T₁ hT₁_gt.le
        have h2 : (Mh + 1 - (γ t₀).2) / c ≤ max 0 ((Mh + 1 - (γ t₀).2) / c) := le_max_right _ _
        have hc0 : c ≠ 0 := hc_pos.ne'
        have h3 : Mh + 1 - (γ t₀).2 ≤ c * (T₁ - t₀) := by
          calc Mh + 1 - (γ t₀).2 = c * ((Mh + 1 - (γ t₀).2) / c) := by field_simp
            _ ≤ c * (max 0 ((Mh + 1 - (γ t₀).2) / c) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
            _ = c * (T₁ - t₀) := by dsimp [T₁]; ring
        linarith
      have hs_dec : ∀ r ≥ T₁, deriv (fun u ↦ (γ u).1) r ≤ -p.lam := fun r hr ↦ by
        rw [(hγ.hasDerivAt_s (hT₁_gt.le.trans hr)).deriv]
        have hx_ge : (γ T₁).2 ≤ (γ r).2 := hx_mono.monotoneOn hT₁_gt.le (hT₁_gt.le.trans hr) hr
        have htop : p.h (γ r).1 ≤ Mh := p.h_le_top _
        have hdiff_le : p.h (γ r).1 - (γ r).2 ≤ -1 := by linarith
        have hs_gt : p.lam < (γ r).1 := hnot r (hT₁_gt.trans_le hr)
        nlinarith [p.hlam]
      let T₂ : ℝ := T₁ + ((γ T₁).1 - p.lam) / p.lam + 1
      have hT₂_gt : T₁ < T₂ := by
        have hnum : 0 < (γ T₁).1 - p.lam := sub_pos.mpr (hnot T₁ hT₁_gt)
        have : 0 < ((γ T₁).1 - p.lam) / p.lam := div_pos hnum p.hlam
        linarith
      have hmv := (convex_Icc T₁ T₂).image_sub_le_mul_sub_of_deriv_le
        (continuousOn_fst.comp (hγ.continuousOn.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT₁_gt.le))) (mapsTo_univ _ _))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hγ.hasDerivAt_s (hT₁_gt.le.trans hr.1.le)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by rw [interior_Icc] at hr; exact hs_dec r hr.1.le)
        T₁ ⟨le_rfl, hT₂_gt.le⟩ T₂ ⟨hT₂_gt.le, le_rfl⟩ hT₂_gt.le
      have hlam0 : p.lam ≠ 0 := p.hlam.ne'
      have heq : -p.lam * (T₂ - T₁) = -((γ T₁).1 - p.lam) - p.lam := by
        dsimp [T₂]; field_simp; ring
      dsimp at hmv
      linarith [hnot T₂ (hT₁_gt.trans hT₂_gt), p.hlam]
    · push Not at hhalf
      obtain ⟨τ, hτ_ge, hτ_lt⟩ := hhalf
      let τ₁ : ℝ := max τ (t₀ + 1)
      have hτ₁_gt : t₀ < τ₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hτ₁_lt : (γ τ₁).1 < (1 - p.a) / 2 :=
        (hs_anti.antitoneOn hτ_ge hτ₁_gt.le (le_max_left _ _)).trans_lt hτ_lt
      let δ : ℝ := g τ₁
      have hδ_pos : 0 < δ := hg_all τ₁ hτ₁_gt
      have hs_dec : ∀ r ≥ τ₁, deriv (fun u ↦ (γ u).1) r ≤ -(δ * p.lam) := fun r hr ↦ by
        rw [(hγ.hasDerivAt_s (hτ₁_gt.le.trans hr)).deriv]
        have hr_s_le : (γ r).1 ≤ (γ τ₁).1 := hs_anti.antitoneOn hτ₁_gt.le (hτ₁_gt.le.trans hr) hr
        have hh_le : p.h (γ r).1 ≤ p.h (γ τ₁).1 :=
          p.h_strictMonoOn.monotoneOn (hr_s_le.trans hτ₁_lt.le) hτ₁_lt.le hr_s_le
        have hx_ge : (γ τ₁).2 ≤ (γ r).2 := hx_mono.monotoneOn hτ₁_gt.le (hτ₁_gt.le.trans hr) hr
        have hdiff_le : p.h (γ r).1 - (γ r).2 ≤ -δ := by
          calc p.h (γ r).1 - (γ r).2 ≤ p.h (γ τ₁).1 - (γ τ₁).2 := by linarith
            _ = -δ := by dsimp [δ, g]; ring
        have hs_gt : p.lam < (γ r).1 := hnot r (hτ₁_gt.trans_le hr)
        nlinarith [p.hlam, hδ_pos]
      let T₂ : ℝ := τ₁ + ((γ τ₁).1 - p.lam) / (δ * p.lam) + 1
      have hT₂_gt : τ₁ < T₂ := by
        have hnum : 0 < (γ τ₁).1 - p.lam := sub_pos.mpr (hnot τ₁ hτ₁_gt)
        have hden : 0 < δ * p.lam := mul_pos hδ_pos p.hlam
        have : 0 < ((γ τ₁).1 - p.lam) / (δ * p.lam) := div_pos hnum hden
        linarith
      have hmv := (convex_Icc τ₁ T₂).image_sub_le_mul_sub_of_deriv_le
        (continuousOn_fst.comp (hγ.continuousOn.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ₁_gt.le))) (mapsTo_univ _ _))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hγ.hasDerivAt_s (hτ₁_gt.le.trans hr.1.le)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by rw [interior_Icc] at hr; exact hs_dec r hr.1.le)
        τ₁ ⟨le_rfl, hT₂_gt.le⟩ T₂ ⟨hT₂_gt.le, le_rfl⟩ hT₂_gt.le
      have hδ0 : δ ≠ 0 := hδ_pos.ne'
      have hlam0 : p.lam ≠ 0 := p.hlam.ne'
      have heq : -(δ * p.lam) * (T₂ - τ₁) = -((γ τ₁).1 - p.lam) - δ * p.lam := by
        dsimp [T₂]; field_simp; ring
      dsimp at hmv
      linarith [hnot T₂ (hτ₁_gt.trans hT₂_gt), mul_pos hδ_pos p.hlam]
  obtain ⟨T, hT_gt, hT_le⟩ := hs_cross
  obtain ⟨t₁, ht₁_mem, ht₁_zero, ht₁_neg⟩ := exists_first_zero_of_lt_of_ge hT_gt.le
    ((continuousOn_const (c := p.lam)).sub (continuousOn_fst.comp
      (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _)))
    (by dsimp; rw [hinit]; linarith) (by dsimp; linarith)
  have ht₁_eq : (γ t₁).1 = p.lam := by dsimp at ht₁_zero; linarith
  have hs_gt_Ioo : ∀ t ∈ Ioo t₀ t₁, p.lam < (γ t).1 := fun t ht ↦ by
    have := ht₁_neg t ⟨ht.1.le, ht.2⟩
    dsimp at this; linarith
  have hg_Ioo : ∀ t ∈ Ioo t₀ t₁, 0 < g t := hg_pos_Ioo t₁ ht₁_mem.1 hs_gt_Ioo
  have hg_t₁_ge : 0 ≤ g t₁ := by
    have htend : Tendsto g (𝓝[<] t₁) (𝓝 (g t₁)) :=
      (hg_deriv t₁ ht₁_mem.1.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT ht₁_mem.1)
      fun r hr ↦ (hg_Ioo r hr).le)
  have hg_t₁_pos : 0 < g t₁ := by
    rcases hg_t₁_ge.eq_or_lt with h0 | hpos
    · exfalso
      have hx_eq : (γ t₁).2 = p.h p.lam := by
        have hg_eq : g t₁ = (γ t₁).2 - p.h p.lam := by dsimp [g]; rw [ht₁_eq]
        linarith
      exact hconst_posEquil t₁ ht₁_mem.1.le (Prod.ext ht₁_eq hx_eq)
    · exact hpos
  have hx_t₁ : p.h p.lam < (γ t₁).2 := by
    have hg_eq : g t₁ = (γ t₁).2 - p.h p.lam := by dsimp [g]; rw [ht₁_eq]
    linarith
  have hs_anti : StrictAntiOn (fun t ↦ (γ t).1) (Icc t₀ t₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₀ t₁)
      (continuousOn_fst.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hγ.hasDerivAt_s hr.1.le).deriv]
    exact mul_neg_of_neg_of_pos (by linarith [hg_Ioo r hr]) (hγ.s_pos hr.1.le)
  have hx_mono : StrictMonoOn (fun t ↦ (γ t).2) (Icc t₀ t₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁)
      (continuousOn_snd.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hγ.hasDerivAt_x hr.1.le).deriv]
    exact mul_pos (mul_pos p.hm (sub_pos.mpr (hs_gt_Ioo r hr))) (hγ.x_pos hr.1.le)
  exact ⟨t₁, ht₁_mem.1, ht₁_eq, hx_t₁,
    fun t ht ↦ ⟨by linarith [hg_Ioo t ht], hs_gt_Ioo t ht⟩, hs_anti, hx_mono⟩

/-- **Region 2 crossing (`P₁ → P₂`)**: starting at `P₁ = (λ, x₁)` with `h λ < x₁`,
a positive solution `γ` on `Ici t₁` enters Region 2 (`h s < x ∧ s < λ`) immediately for `t > t₁`,
crosses `x = h(s)` at a first time `t₂ > t₁` with `0 < s₂ < λ` and `x₂ = h(s₂)`, with both
`s` and `x` strictly decreasing on `[t₁, t₂]`. -/
theorem crossRegion2 (p : Params) {γ : ℝ → ℝ × ℝ} {t₁ x₁ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Ici t₁))
    (hx₁_gt : p.h p.lam < x₁) (hinit : γ t₁ = (p.lam, x₁)) :
    ∃ t₂ > t₁,
      0 < (γ t₂).1 ∧ (γ t₂).1 < p.lam ∧ (γ t₂).2 = p.h (γ t₂).1 ∧
      (∀ t ∈ Ioo t₁ t₂, p.inRegion2 (γ t)) ∧
      StrictAntiOn (fun t ↦ (γ t).1) (Icc t₁ t₂) ∧
      StrictAntiOn (fun t ↦ (γ t).2) (Icc t₁ t₂) := by
  let g : ℝ → ℝ := fun t ↦ (γ t).2 - p.h (γ t).1
  have hg_cont : ContinuousOn g (Ici t₁) :=
    (continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)).sub
      (p.contDiff_h.continuous.comp_continuousOn
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)))
  have hs_lt_while : ∀ T > t₁, (∀ t ∈ Ioo t₁ T, 0 < g t) →
      ∀ t ∈ Ioc t₁ T, (γ t).1 < p.lam := by
    intro T hT hg_pos t ht
    have hs_anti : StrictAntiOn (fun r ↦ (γ r).1) (Icc t₁ t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t)
        (continuousOn_fst.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
        fun r hr ↦ ?_
      rw [interior_Icc] at hr
      rw [(hγ.hasDerivAt_s hr.1.le).deriv]
      have hgr : 0 < (γ r).2 - p.h (γ r).1 := hg_pos r ⟨hr.1, hr.2.trans_le ht.2⟩
      exact mul_neg_of_neg_of_pos (by linarith) (hγ.s_pos hr.1.le)
    have hlt := hs_anti (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
    simpa [hinit] using hlt
  have hg_cross : ∃ T > t₁, g T ≤ 0 := by
    by_contra hnot
    push Not at hnot
    have hg_all : ∀ t ≥ t₁, 0 < (γ t).2 - p.h (γ t).1 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_gt
      · rw [hinit]; linarith
      · exact hnot t ht_gt
    have hs_lt_all : ∀ t > t₁, (γ t).1 < p.lam := fun t ht ↦
      hs_lt_while (t + 1) (by linarith) (fun r hr ↦ hnot r hr.1) t ⟨ht, by linarith⟩
    let τ : ℝ := t₁ + 1
    have hτ_gt : t₁ < τ := by linarith
    have hs_τ_lt : (γ τ).1 < p.lam := hs_lt_all τ hτ_gt
    let c : ℝ := p.m * (p.lam - (γ τ).1)
    have hc_pos : 0 < c := mul_pos p.hm (sub_pos.mpr hs_τ_lt)
    have hs_anti : StrictAntiOn (fun t ↦ (γ t).1) (Ici t₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici t₁)
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      rw [(hγ.hasDerivAt_s hr.le).deriv]
      exact mul_neg_of_neg_of_pos (by linarith [hg_all r hr.le]) (hγ.s_pos hr.le)
    have hx_decay : ∀ t ≥ τ, (γ t).2 ≤ (γ τ).2 * Real.exp (-c * (t - τ)) := fun t ht ↦ by
      let φ : ℝ → ℝ := fun r ↦ (γ r).2 * Real.exp (c * (r - τ))
      have hφ_anti : AntitoneOn φ (Icc τ t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc τ t) ?_ ?_ fun r hr ↦ ?_
        · exact (continuousOn_snd.comp (hγ.continuousOn.mono
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ_gt.le)))
            (mapsTo_univ _ _)).mul ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
        · exact fun r hr ↦ by
            rw [interior_Icc] at hr
            exact ((hγ.hasDerivAt_x (hτ_gt.le.trans hr.1.le)).mul
              (((hasDerivAt_id' r).sub_const τ).const_mul c).exp)
                |>.differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hr
          have hdφ : HasDerivAt φ
              (p.m * ((γ r).1 - p.lam) * (γ r).2 * Real.exp (c * (r - τ)) +
                (γ r).2 * (Real.exp (c * (r - τ)) * (c * 1))) r :=
            (hγ.hasDerivAt_x (hτ_gt.le.trans hr.1.le)).mul
              (((hasDerivAt_id' r).sub_const τ).const_mul c).exp
          rw [hdφ.deriv]
          have hrs_le : (γ r).1 ≤ (γ τ).1 :=
            hs_anti.antitoneOn hτ_gt.le (hτ_gt.le.trans hr.1.le) hr.1.le
          have hpos_x : 0 < (γ r).2 := hγ.x_pos (hτ_gt.le.trans hr.1.le)
          have hpos_e : 0 < Real.exp (c * (r - τ)) := Real.exp_pos _
          have hm : 0 < p.m := p.hm
          have hsub : p.m * ((γ r).1 - p.lam) + c ≤ 0 := by dsimp [c]; nlinarith
          have hfac : p.m * ((γ r).1 - p.lam) * (γ r).2 * Real.exp (c * (r - τ)) +
              (γ r).2 * (Real.exp (c * (r - τ)) * (c * 1)) =
              (p.m * ((γ r).1 - p.lam) + c) * ((γ r).2 * Real.exp (c * (r - τ))) := by ring
          rw [hfac]
          exact mul_nonpos_of_nonpos_of_nonneg hsub (mul_pos hpos_x hpos_e).le
      have hφ_le := hφ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      simp only [φ, sub_self, mul_zero, Real.exp_zero, mul_one] at hφ_le
      have h_mul := mul_le_mul_of_nonneg_right hφ_le (Real.exp_pos (-c * (t - τ))).le
      rw [mul_assoc, ← Real.exp_add] at h_mul
      simpa [show c * (t - τ) + -c * (t - τ) = 0 by ring] using h_mul
    have hh_low : ∀ t ≥ τ, (1 - p.lam) * p.a < (γ t).2 := fun t ht ↦ by
      have hs_pos : 0 < (γ t).1 := hγ.s_pos (hτ_gt.le.trans ht)
      have hs_lt : (γ t).1 < p.lam := hs_lt_all t (hτ_gt.trans_le ht)
      have h1 : (1 - p.lam) * p.a < p.h (γ t).1 := by
        rw [h_apply]
        have hlam1 : 0 < 1 - p.lam := by linarith [p.hcond, p.ha, p.hlam]
        have ha : 0 < p.a := p.ha
        nlinarith
      linarith [hg_all t (hτ_gt.le.trans ht)]
    let K : ℝ := (1 - p.lam) * p.a
    have hK_pos : 0 < K := mul_pos (by linarith [p.hcond, p.ha, p.hlam]) p.ha
    let T_big : ℝ := τ + max 0 (Real.log ((γ τ).2 / K) / c) + 1
    have hT_big_ge : τ ≤ T_big := by
      have h1 : 0 ≤ max 0 (Real.log ((γ τ).2 / K) / c) := le_max_left _ _
      linarith
    have hdecay := hx_decay T_big hT_big_ge
    have hlow := hh_low T_big hT_big_ge
    have hlog : Real.log ((γ τ).2 / K) < c * (T_big - τ) := by
      have h1 : Real.log ((γ τ).2 / K) / c ≤ max 0 (Real.log ((γ τ).2 / K) / c) := le_max_right _ _
      have hc0 : c ≠ 0 := hc_pos.ne'
      calc Real.log ((γ τ).2 / K) = c * (Real.log ((γ τ).2 / K) / c) := by field_simp
        _ < c * (max 0 (Real.log ((γ τ).2 / K) / c) + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hc_pos
        _ = c * (T_big - τ) := by dsimp [T_big]; ring
    have hexp_lt : Real.exp (-c * (T_big - τ)) < K / (γ τ).2 := by
      have hxτ_pos : 0 < (γ τ).2 := hγ.x_pos hτ_gt.le
      rw [show -c * (T_big - τ) = -(c * (T_big - τ)) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (div_pos hK_pos hxτ_pos)]
      rw [← Real.exp_lt_exp, Real.exp_log (div_pos hxτ_pos hK_pos)] at hlog
      simpa [inv_div] using hlog
    have hxτ_pos : 0 < (γ τ).2 := hγ.x_pos hτ_gt.le
    have hmul : (γ τ).2 * Real.exp (-c * (T_big - τ)) < K := by
      calc (γ τ).2 * Real.exp (-c * (T_big - τ)) < (γ τ).2 * (K / (γ τ).2) :=
            mul_lt_mul_of_pos_left hexp_lt hxτ_pos
        _ = K := by field_simp [hxτ_pos.ne']
    linarith
  obtain ⟨T, hT_gt, hT_le⟩ := hg_cross
  obtain ⟨t₂, ht₂_mem, ht₂_zero, ht₂_neg⟩ := exists_first_zero_of_lt_of_ge hT_gt.le
    (hg_cont.neg.mono Icc_subset_Ici_self)
    (by change -((γ t₁).2 - p.h (γ t₁).1) < 0; rw [hinit]; linarith)
    (by change 0 ≤ -g T; linarith)
  have ht₂_eq : (γ t₂).2 = p.h (γ t₂).1 := by
    have h0 : -((γ t₂).2 - p.h (γ t₂).1) = 0 := ht₂_zero
    linarith
  have hg_Ioo : ∀ t ∈ Ioo t₁ t₂, 0 < (γ t).2 - p.h (γ t).1 := fun t ht ↦ by
    have hneg : -((γ t).2 - p.h (γ t).1) < 0 := ht₂_neg t ⟨ht.1.le, ht.2⟩
    linarith
  have hs_anti : StrictAntiOn (fun t ↦ (γ t).1) (Icc t₁ t₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂)
      (continuousOn_fst.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hγ.hasDerivAt_s hr.1.le).deriv]
    exact mul_neg_of_neg_of_pos (by linarith [hg_Ioo r hr]) (hγ.s_pos hr.1.le)
  have hs_lt_Ioc : ∀ t ∈ Ioc t₁ t₂, (γ t).1 < p.lam := fun t ht ↦ by
    have hlt := hs_anti (left_mem_Icc.mpr ht₂_mem.1.le) ⟨ht.1.le, ht.2⟩ ht.1
    simpa [hinit] using hlt
  have hx_anti : StrictAntiOn (fun t ↦ (γ t).2) (Icc t₁ t₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂)
      (continuousOn_snd.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hγ.hasDerivAt_x hr.1.le).deriv]
    have hrs := hs_lt_Ioc r ⟨hr.1, hr.2.le⟩
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.hm (sub_neg.mpr hrs)) (hγ.x_pos hr.1.le)
  exact ⟨t₂, ht₂_mem.1, hγ.s_pos ht₂_mem.1.le, hs_lt_Ioc t₂ ⟨ht₂_mem.1, le_rfl⟩, ht₂_eq,
    fun t ht ↦ ⟨by linarith [hg_Ioo t ht], hs_lt_Ioc t ⟨ht.1, ht.2.le⟩⟩, hs_anti, hx_anti⟩

/-- **Region 3 crossing (`P₂ → P₃`)**: starting at `P₂ = (s₂, h s₂)` with `0 < s₂ < λ`,
a positive solution `γ` on `Ici t₂` enters Region 3 (`x < h s ∧ s < λ`) immediately for `t > t₂`,
crosses `s = λ` at a first time `t₃ > t₂` with `0 < x₃ < h λ`, with `s` strictly increasing and
`x` strictly decreasing on `[t₂, t₃]`. -/
theorem crossRegion3 (p : Params) {γ : ℝ → ℝ × ℝ} {t₂ s₂ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Ici t₂))
    (hs₂_pos : 0 < s₂) (hs₂_lt : s₂ < p.lam) (hinit : γ t₂ = (s₂, p.h s₂)) :
    ∃ t₃ > t₂,
      (γ t₃).1 = p.lam ∧ 0 < (γ t₃).2 ∧ (γ t₃).2 < p.h p.lam ∧
      (∀ t ∈ Ioo t₂ t₃, p.inRegion3 (γ t)) ∧
      StrictMonoOn (fun t ↦ (γ t).1) (Icc t₂ t₃) ∧
      StrictAntiOn (fun t ↦ (γ t).2) (Icc t₂ t₃) := by
  let g : ℝ → ℝ := fun t ↦ p.h (γ t).1 - (γ t).2
  let g' : ℝ → ℝ := fun t ↦
    (1 - p.a - 2 * (γ t).1) * ((p.h (γ t).1 - (γ t).2) * (γ t).1) -
      p.m * ((γ t).1 - p.lam) * (γ t).2
  have hg_deriv : ∀ t ∈ Ici t₂, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hh := (p.hasDerivAt_h (γ t).1).comp t (hγ.hasDerivAt_s ht)
    exact hh.sub (hγ.hasDerivAt_x ht)
  have hg0 : g t₂ = 0 := by simp [g, hinit]
  have hg'0 : 0 < g' t₂ := by
    have hh_pos : 0 < p.h s₂ := p.h_pos_of_mem_Icc hs₂_pos.le
      (hs₂_lt.trans (by linarith [p.ha, p.hcond]))
    simp only [g', hinit, sub_self, zero_mul, mul_zero, zero_sub]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.hm
      (sub_neg.mpr hs₂_lt)) hh_pos)
  have hg_init : ∀ᶠ t in 𝓝[>] t₂, 0 < g t := by
    have hslope : Tendsto (slope g t₂) (𝓝[>] t₂) (𝓝 (g' t₂)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hg_deriv t₂ le_rfl)).mono_left
        (nhdsWithin_mono t₂ fun _ (hr : t₂ < _) ↦ ne_of_gt hr)
    filter_upwards [hslope.eventually (Ioi_mem_nhds hg'0), self_mem_nhdsWithin] with t ht_sl ht_gt
    have hgt : t₂ < t := ht_gt
    rw [slope_def_field, hg0, sub_zero, lt_div_iff₀ (sub_pos.mpr hgt)] at ht_sl
    linarith
  have hg_pos_Ioo : ∀ T > t₂, (∀ t ∈ Ioo t₂ T, (γ t).1 < p.lam) →
      ∀ t ∈ Ioo t₂ T, 0 < g t := by
    intro T hT hs_lt t ht
    refine pos_on_Ioc_of_zero_imp_deriv_pos
      (fun r hr ↦ (hg_deriv r hr.1).continuousAt.continuousWithinAt)
      (fun r hr ↦ hg_deriv r hr.1.le) hg_init (fun r hr hgr0 ↦ ?_) t ⟨ht.1, le_rfl⟩
    have hr_s : (γ r).1 < p.lam := hs_lt r ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hr_x : (γ r).2 = p.h (γ r).1 := by linarith [show g r = 0 from hgr0]
    have hpos_x : 0 < (γ r).2 := hγ.x_pos hr.1.le
    rw [hr_x] at hpos_x
    simp only [g', hr_x, sub_self, zero_mul, mul_zero, zero_sub]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.hm
      (sub_neg.mpr hr_s)) hpos_x)
  have hconst_posEquil : ∀ T ≥ t₂, γ T = p.posEquilibrium → False := fun T hT hEq ↦ by
    have heq := p.eqOn_of_solOn_ordConnected ordConnected_Ici hT
      (fun r hr ↦ (hγ r hr).2) (fun r _ ↦ p.hasDerivAt_const_posEquil r)
      hEq (le_rfl : t₂ ∈ Ici t₂)
    have : s₂ = p.lam := by rw [hinit] at heq; exact congrArg Prod.fst heq
    linarith
  have hs_cross : ∃ T > t₂, p.lam ≤ (γ T).1 := by
    by_contra hnot
    push Not at hnot
    have hg_all : ∀ t > t₂, 0 < p.h (γ t).1 - (γ t).2 := fun t ht ↦
      hg_pos_Ioo (t + 1) (by linarith) (fun r hr ↦ hnot r hr.1) t ⟨ht, by linarith⟩
    have hs_mono : StrictMonoOn (fun t ↦ (γ t).1) (Ici t₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici t₂)
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      rw [(hγ.hasDerivAt_s hr.le).deriv]
      exact mul_pos (hg_all r hr) (hγ.s_pos hr.le)
    have hx_anti : StrictAntiOn (fun t ↦ (γ t).2) (Ici t₂) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici t₂)
        (continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      rw [(hγ.hasDerivAt_x hr.le).deriv]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.hm (sub_neg.mpr (hnot r hr)))
        (hγ.x_pos hr.le)
    let τ : ℝ := t₂ + 1
    have hτ_gt : t₂ < τ := by linarith
    let δ : ℝ := p.h (γ τ).1 - (γ τ).2
    have hδ_pos : 0 < δ := hg_all τ hτ_gt
    have hs_inc : ∀ r ≥ τ, δ * s₂ ≤ deriv (fun u ↦ (γ u).1) r := fun r hr ↦ by
      rw [(hγ.hasDerivAt_s (hτ_gt.le.trans hr)).deriv]
      have hτ_le_r : (γ τ).1 ≤ (γ r).1 := hs_mono.monotoneOn hτ_gt.le (hτ_gt.le.trans hr) hr
      have hr_lt_lam : (γ r).1 < p.lam := hnot r (hτ_gt.trans_le hr)
      have hh_le : p.h (γ τ).1 ≤ p.h (γ r).1 :=
        p.h_strictMonoOn.monotoneOn
          (hτ_le_r.trans hr_lt_lam.le |>.trans (by linarith [p.hcond]))
          (hr_lt_lam.le.trans (by linarith [p.hcond])) hτ_le_r
      have hx_le : (γ r).2 ≤ (γ τ).2 := hx_anti.antitoneOn hτ_gt.le (hτ_gt.le.trans hr) hr
      have hdiff_ge : δ ≤ p.h (γ r).1 - (γ r).2 := by
        change p.h (γ τ).1 - (γ τ).2 ≤ p.h (γ r).1 - (γ r).2; linarith
      have hs_ge : s₂ ≤ (γ r).1 := by
        have h0 := hs_mono.monotoneOn le_rfl (hτ_gt.le.trans hr) (hτ_gt.le.trans hr)
        simpa [hinit] using h0
      exact mul_le_mul hdiff_ge hs_ge hs₂_pos.le (by linarith)
    let T₂ : ℝ := τ + (p.lam - (γ τ).1) / (δ * s₂) + 1
    have hT₂_gt : τ < T₂ := by
      have hnum : 0 < p.lam - (γ τ).1 := sub_pos.mpr (hnot τ hτ_gt)
      have hden : 0 < δ * s₂ := mul_pos hδ_pos hs₂_pos
      have : 0 < (p.lam - (γ τ).1) / (δ * s₂) := div_pos hnum hden
      linarith
    have hmv := (convex_Icc τ T₂).mul_sub_le_image_sub_of_le_deriv
      (continuousOn_fst.comp (hγ.continuousOn.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ_gt.le))) (mapsTo_univ _ _))
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact (hγ.hasDerivAt_s (hτ_gt.le.trans hr.1.le)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by rw [interior_Icc] at hr; exact hs_inc r hr.1.le)
      τ ⟨le_rfl, hT₂_gt.le⟩ T₂ ⟨hT₂_gt.le, le_rfl⟩ hT₂_gt.le
    have hδ0 : δ ≠ 0 := hδ_pos.ne'
    have hs0 : s₂ ≠ 0 := hs₂_pos.ne'
    have heq : (δ * s₂) * (T₂ - τ) = (p.lam - (γ τ).1) + δ * s₂ := by
      dsimp [T₂]; field_simp; ring
    dsimp at hmv
    linarith [hnot T₂ (hτ_gt.trans hT₂_gt), mul_pos hδ_pos hs₂_pos]
  obtain ⟨T, hT_gt, hT_ge⟩ := hs_cross
  obtain ⟨t₃, ht₃_mem, ht₃_zero, ht₃_neg⟩ := exists_first_zero_of_lt_of_ge hT_gt.le
    ((continuousOn_fst.comp (hγ.continuousOn.mono Icc_subset_Ici_self)
      (mapsTo_univ _ _)).sub (continuousOn_const (c := p.lam)))
    (by dsimp; rw [hinit]; linarith) (by dsimp; linarith)
  have ht₃_eq : (γ t₃).1 = p.lam := by dsimp at ht₃_zero; linarith
  have hs_lt_Ioo : ∀ t ∈ Ioo t₂ t₃, (γ t).1 < p.lam := fun t ht ↦ by
    have := ht₃_neg t ⟨ht.1.le, ht.2⟩
    dsimp at this; linarith
  have hg_Ioo : ∀ t ∈ Ioo t₂ t₃, 0 < g t := hg_pos_Ioo t₃ ht₃_mem.1 hs_lt_Ioo
  have hg_t₃_ge : 0 ≤ g t₃ := by
    have htend : Tendsto g (𝓝[<] t₃) (𝓝 (g t₃)) :=
      (hg_deriv t₃ ht₃_mem.1.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT ht₃_mem.1)
      fun r hr ↦ (hg_Ioo r hr).le)
  have hg_t₃_pos : 0 < g t₃ := by
    rcases hg_t₃_ge.eq_or_lt with h0 | hpos
    · exfalso
      have hx_eq : (γ t₃).2 = p.h p.lam := by
        have hg_eq : g t₃ = p.h p.lam - (γ t₃).2 := by dsimp [g]; rw [ht₃_eq]
        linarith
      exact hconst_posEquil t₃ ht₃_mem.1.le (Prod.ext ht₃_eq hx_eq)
    · exact hpos
  have hx_t₃ : (γ t₃).2 < p.h p.lam := by
    have hg_eq : g t₃ = p.h p.lam - (γ t₃).2 := by dsimp [g]; rw [ht₃_eq]
    linarith
  have hs_mono : StrictMonoOn (fun t ↦ (γ t).1) (Icc t₂ t₃) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₂ t₃)
      (continuousOn_fst.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hγ.hasDerivAt_s hr.1.le).deriv]
    exact mul_pos (by linarith [hg_Ioo r hr]) (hγ.s_pos hr.1.le)
  have hx_anti : StrictAntiOn (fun t ↦ (γ t).2) (Icc t₂ t₃) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₂ t₃)
      (continuousOn_snd.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hγ.hasDerivAt_x hr.1.le).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.hm (sub_neg.mpr (hs_lt_Ioo r hr)))
      (hγ.x_pos hr.1.le)
  exact ⟨t₃, ht₃_mem.1, ht₃_eq, hγ.x_pos ht₃_mem.1.le, hx_t₃,
    fun t ht ↦ ⟨by linarith [hg_Ioo t ht], hs_lt_Ioo t ht⟩, hs_mono, hx_anti⟩

/-- **Region 4 crossing (`P₃ → P₄`)**: starting at `P₃ = (λ, x₃)` with `0 < x₃ < h λ`,
a positive solution `γ` on `Ici t₃` enters Region 4 (`x < h s ∧ λ < s`) immediately for `t > t₃`,
crosses `x = h(s)` at a first time `t₄ > t₃` with `λ < s₄ < 1` and `x₄ = h(s₄)`, with both
`s` and `x` strictly increasing on `[t₃, t₄]`. -/
theorem crossRegion4 (p : Params) {γ : ℝ → ℝ × ℝ} {t₃ x₃ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Ici t₃))
    (hx₃_lt : x₃ < p.h p.lam) (hinit : γ t₃ = (p.lam, x₃)) :
    ∃ t₄ > t₃,
      p.lam < (γ t₄).1 ∧ (γ t₄).1 < 1 ∧ (γ t₄).2 = p.h (γ t₄).1 ∧
      (∀ t ∈ Ioo t₃ t₄, p.inRegion4 (γ t)) ∧
      StrictMonoOn (fun t ↦ (γ t).1) (Icc t₃ t₄) ∧
      StrictMonoOn (fun t ↦ (γ t).2) (Icc t₃ t₄) := by
  let g : ℝ → ℝ := fun t ↦ p.h (γ t).1 - (γ t).2
  have hg_cont : ContinuousOn g (Ici t₃) :=
    (p.contDiff_h.continuous.comp_continuousOn
      (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _))).sub
      (continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _))
  have hs_gt_while : ∀ T > t₃, (∀ t ∈ Ioo t₃ T, 0 < g t) →
      ∀ t ∈ Ioc t₃ T, p.lam < (γ t).1 := by
    intro T hT hg_pos t ht
    have hs_mono : StrictMonoOn (fun r ↦ (γ r).1) (Icc t₃ t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t₃ t)
        (continuousOn_fst.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
        fun r hr ↦ ?_
      rw [interior_Icc] at hr
      rw [(hγ.hasDerivAt_s hr.1.le).deriv]
      have hgr : 0 < p.h (γ r).1 - (γ r).2 := hg_pos r ⟨hr.1, hr.2.trans_le ht.2⟩
      exact mul_pos hgr (hγ.s_pos hr.1.le)
    have hlt := hs_mono (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
    simpa [hinit] using hlt
  have hg_cross : ∃ T > t₃, g T ≤ 0 := by
    by_contra hnot
    push Not at hnot
    have hg_all : ∀ t ≥ t₃, 0 < p.h (γ t).1 - (γ t).2 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_gt
      · rw [hinit]; linarith
      · exact hnot t ht_gt
    have hs_gt_all : ∀ t > t₃, p.lam < (γ t).1 := fun t ht ↦
      hs_gt_while (t + 1) (by linarith) (fun r hr ↦ hnot r hr.1) t ⟨ht, by linarith⟩
    let τ : ℝ := t₃ + 1
    have hτ_gt : t₃ < τ := by linarith
    have hs_τ_gt : p.lam < (γ τ).1 := hs_gt_all τ hτ_gt
    have hs_mono : StrictMonoOn (fun t ↦ (γ t).1) (Ici t₃) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici t₃)
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      rw [(hγ.hasDerivAt_s hr.le).deriv]
      exact mul_pos (hg_all r hr.le) (hγ.s_pos hr.le)
    have hx_mono : StrictMonoOn (fun t ↦ (γ t).2) (Ici t₃) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici t₃)
        (continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      rw [(hγ.hasDerivAt_x hr.le).deriv]
      exact mul_pos (mul_pos p.hm (sub_pos.mpr (hs_gt_all r hr))) (hγ.x_pos hr.le)
    let Mh : ℝ := (1 + p.a) ^ 2 / 4
    let c : ℝ := p.m * ((γ τ).1 - p.lam) * (γ τ).2
    have hc_pos : 0 < c := mul_pos (mul_pos p.hm (sub_pos.mpr hs_τ_gt)) (hγ.x_pos hτ_gt.le)
    have hx_grow : ∀ t ≥ τ, (γ τ).2 + c * (t - τ) ≤ (γ t).2 := fun t ht ↦ by
      have hlo : ∀ r ∈ interior (Icc τ t), c ≤ deriv (fun u ↦ (γ u).2) r := fun r hr ↦ by
        rw [interior_Icc] at hr
        rw [(hγ.hasDerivAt_x (hτ_gt.le.trans hr.1.le)).deriv]
        have h1 : (γ τ).1 - p.lam ≤ (γ r).1 - p.lam := by
          linarith [hs_mono.monotoneOn hτ_gt.le (hτ_gt.le.trans hr.1.le) hr.1.le]
        have h2 : (γ τ).2 ≤ (γ r).2 := hx_mono.monotoneOn hτ_gt.le (hτ_gt.le.trans hr.1.le) hr.1.le
        have hpos_diff : 0 ≤ (γ r).1 - p.lam := by linarith [sub_pos.mpr hs_τ_gt]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 p.hm.le) h2
          (hγ.x_pos hτ_gt.le).le (mul_nonneg p.hm.le hpos_diff)
      have hmv := (convex_Icc τ t).mul_sub_le_image_sub_of_le_deriv
        (continuousOn_snd.comp (hγ.continuousOn.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ_gt.le))) (mapsTo_univ _ _))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hγ.hasDerivAt_x (hτ_gt.le.trans hr.1.le)).differentiableAt.differentiableWithinAt)
        hlo τ ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
      dsimp at hmv; linarith
    let T₁ : ℝ := τ + max 0 ((Mh + 1 - (γ τ).2) / c) + 1
    have hT₁_ge : τ ≤ T₁ := by
      have h1 : 0 ≤ max 0 ((Mh + 1 - (γ τ).2) / c) := le_max_left _ _
      linarith
    have hT₁_x : Mh + 1 ≤ (γ T₁).2 := by
      have hg1 := hx_grow T₁ hT₁_ge
      have h2 : (Mh + 1 - (γ τ).2) / c ≤ max 0 ((Mh + 1 - (γ τ).2) / c) := le_max_right _ _
      have hc0 : c ≠ 0 := hc_pos.ne'
      have h3 : Mh + 1 - (γ τ).2 ≤ c * (T₁ - τ) := by
        calc Mh + 1 - (γ τ).2 = c * ((Mh + 1 - (γ τ).2) / c) := by field_simp
          _ ≤ c * (max 0 ((Mh + 1 - (γ τ).2) / c) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
          _ = c * (T₁ - τ) := by dsimp [T₁]; ring
      linarith
    have htop : p.h (γ T₁).1 ≤ Mh := p.h_le_top (γ T₁).1
    have hT₁_g := hg_all T₁ (hτ_gt.le.trans hT₁_ge)
    linarith
  obtain ⟨T, hT_gt, hT_le⟩ := hg_cross
  obtain ⟨t₄, ht₄_mem, ht₄_zero, ht₄_neg⟩ := exists_first_zero_of_lt_of_ge hT_gt.le
    (hg_cont.neg.mono Icc_subset_Ici_self)
    (by change -(p.h (γ t₃).1 - (γ t₃).2) < 0; rw [hinit]; linarith)
    (by change 0 ≤ -g T; linarith)
  have ht₄_eq : (γ t₄).2 = p.h (γ t₄).1 := by
    have h0 : -(p.h (γ t₄).1 - (γ t₄).2) = 0 := ht₄_zero
    linarith
  have hg_Ioo : ∀ t ∈ Ioo t₃ t₄, 0 < p.h (γ t).1 - (γ t).2 := fun t ht ↦ by
    have hneg : -(p.h (γ t).1 - (γ t).2) < 0 := ht₄_neg t ⟨ht.1.le, ht.2⟩
    linarith
  have hs_mono : StrictMonoOn (fun t ↦ (γ t).1) (Icc t₃ t₄) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₃ t₄)
      (continuousOn_fst.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hγ.hasDerivAt_s hr.1.le).deriv]
    exact mul_pos (hg_Ioo r hr) (hγ.s_pos hr.1.le)
  have hs_gt_Ioc : ∀ t ∈ Ioc t₃ t₄, p.lam < (γ t).1 := fun t ht ↦ by
    have hlt := hs_mono (left_mem_Icc.mpr ht₄_mem.1.le) ⟨ht.1.le, ht.2⟩ ht.1
    simpa [hinit] using hlt
  have hx_mono : StrictMonoOn (fun t ↦ (γ t).2) (Icc t₃ t₄) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₃ t₄)
      (continuousOn_snd.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hγ.hasDerivAt_x hr.1.le).deriv]
    exact mul_pos (mul_pos p.hm (sub_pos.mpr (hs_gt_Ioc r ⟨hr.1, hr.2.le⟩))) (hγ.x_pos hr.1.le)
  have hs₄_lt1 : (γ t₄).1 < 1 := by
    have hx_pos := hγ.x_pos ht₄_mem.1.le
    have hs_pos := hγ.s_pos ht₄_mem.1.le
    rw [ht₄_eq, h_apply] at hx_pos
    nlinarith [p.ha]
  exact ⟨t₄, ht₄_mem.1, hs_gt_Ioc t₄ ⟨ht₄_mem.1, le_rfl⟩, hs₄_lt1, ht₄_eq,
    fun t ht ↦ ⟨by linarith [hg_Ioo t ht], hs_gt_Ioc t ⟨ht.1, ht.2.le⟩⟩, hs_mono, hx_mono⟩

end Params

end Papers.arxiv_2311_16735
