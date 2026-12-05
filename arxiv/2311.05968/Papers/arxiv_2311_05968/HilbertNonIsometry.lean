module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_05968/README.md.
-/

public import Papers.arxiv_2311_05968.PrescribedGeodesics
public import Papers.arxiv_2311_05968.ParallelRaysBound
public import Papers.arxiv_2311_05968.HilbertBoundary

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Isometry with Planar Hilbert Geometries

This module formalizes Section 5 (Theorem `\ref{nonisometric}`) of Charalampos Charitos,
Ioannis Papadoperakis, and Georgios Tsapogas, *Geometries on Polygons in the unit disc*
(`arXiv:2311.05968`), under standard Lean axioms.

Given any convex polygon `P` in the unit disk equipped with the Euclidean-geodesic prescribed
metric `(PolyPoint P W, dist)` from Section 3 (`𝒞 = euclideanCurveSystem`) and any bounded open
convex domain `U ⊂ ℝ²` equipped with its Hilbert metric `(HilbertPoint U, dist)`, we prove that
`(PolyPoint P W, dist)` and `(HilbertPoint U, dist)` are not isometric:
- `not_isometric_hilbertDomain`: `IsEmpty (PolyPoint P W ≃ᵢ HilbertPoint U)`.
- `not_exists_isometryEquiv_hilbertDomain`: `¬ Nonempty (PolyPoint P W ≃ᵢ HilbertPoint U)`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2311_05968

/-! ### 1. Transfer of Unique Geodesicity Under Isometries -/

private lemma isGeodesicSegment_comp_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (F : X ≃ᵢ Y) {x y : X} {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    TauCeti.IsGeodesicSegment (F ∘ γ) (F x) (F y) := by
  refine ⟨by simp [hγ.source], by simp [hγ.target], fun s hs t ht ↦ ?_⟩
  simp only [Function.comp_apply, F.dist_eq]
  exact hγ.dist_eq s hs t ht

private lemma isUniquelyGeodesicSpace_of_isometryEquiv {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [hX : Metric.IsUniquelyGeodesicSpace X] (F : X ≃ᵢ Y) :
    Metric.IsUniquelyGeodesicSpace Y where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ, hγ⟩ := hX.exists_isGeodesicSegment (F.symm x) (F.symm y)
    refine ⟨F ∘ γ, ?_⟩
    have h := isGeodesicSegment_comp_isometryEquiv F hγ
    simpa using h
  unique_geodesic {x y γ₁ γ₂} hγ₁ hγ₂ t ht := by
    have h1 := isGeodesicSegment_comp_isometryEquiv F.symm hγ₁
    have h2 := isGeodesicSegment_comp_isometryEquiv F.symm hγ₂
    have heq := hX.unique_geodesic h1 h2 t ht
    exact F.symm.injective heq

/-! ### 2. Isometric Lines in a Uniquely Geodesic Hilbert Domain Are Open Euclidean Chords -/

private lemma isIsometricLine_comp_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (F : X ≃ᵢ Y) {γ : ℝ → X} (hγ : Metric.IsIsometricLine γ) :
    Metric.IsIsometricLine (fun t ↦ F (γ t)) := by
  rw [Metric.isIsometricLine_iff] at hγ ⊢
  intro s t
  rw [F.dist_eq]
  exact hγ s t

private lemma isIsometricLine_neg {X : Type*} [MetricSpace X] {γ : ℝ → X}
    (hγ : Metric.IsIsometricLine γ) : Metric.IsIsometricLine (fun t ↦ γ (-t)) := by
  rw [Metric.isIsometricLine_iff] at hγ ⊢
  intro s t
  rw [hγ (-s) (-t)]
  rw [show -s - -t = -(s - t) by ring, abs_neg]

private lemma isIsometricLine_continuous {X : Type*} [MetricSpace X] {γ : ℝ → X}
    (hγ : Metric.IsIsometricLine γ) : Continuous γ := by
  have h : Isometry γ := by
    rw [isometry_iff_dist_eq]
    intro s t
    rw [Metric.isIsometricLine_iff.mp hγ s t, Real.dist_eq]
  exact h.continuous

private lemma mem_segment_of_isIsometricLine_hilbert (U : BoundedOpenConvexDomain)
    [Metric.IsUniquelyGeodesicSpace (HilbertPoint U)]
    {γ : ℝ → HilbertPoint U} (hγ : Metric.IsIsometricLine γ)
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    (γ c).val ∈ segment ℝ (γ a).val (γ b).val := by
  rcases eq_or_lt_of_le (le_trans hac hcb) with hab | hab
  · have hca : c = a := le_antisymm (hab ▸ hcb) hac
    subst hca
    exact left_mem_segment ℝ (γ c).val (γ b).val
  · let σ : ℝ → HilbertPoint U := fun u ↦ γ ((1 - u) * a + u * b)
    have hσ : TauCeti.IsGeodesicSegment σ (γ a) (γ b) := by
      refine ⟨by simp [σ], by simp [σ], fun s _ t _ ↦ ?_⟩
      dsimp only [σ]
      rw [Metric.isIsometricLine_iff.mp hγ, Metric.isIsometricLine_iff.mp hγ]
      have h1 : (1 - s) * a + s * b - ((1 - t) * a + t * b) = (s - t) * (b - a) := by ring
      rw [h1, abs_mul, abs_of_pos (sub_pos.mpr hab), abs_sub_comm a b,
        abs_of_pos (sub_pos.mpr hab)]
    let u : ℝ := (c - a) / (b - a)
    have hu : u ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr hac) (sub_pos.mpr hab).le,
        (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hcb a)⟩
    have huniq := Metric.IsUniquelyGeodesicSpace.unique_geodesic hσ
      (isGeodesicSegment_hilbertSegment U (γ a) (γ b)) u hu
    have hcu : (1 - u) * a + u * b = c := by
      dsimp only [u]; field_simp [sub_ne_zero.mpr hab.ne']; ring
    have hγc : γ c = hilbertSegment U (γ a) (γ b) u := by
      simpa only [σ, hcu] using huniq
    rw [hγc]
    exact hilbertSegment_val_mem_segment U (γ a) (γ b) u

private lemma hilbert_isIsometricLine_chord_endpoints (U : BoundedOpenConvexDomain)
    [Metric.IsUniquelyGeodesicSpace (HilbertPoint U)]
    {γ : ℝ → HilbertPoint U} (hγ : Metric.IsIsometricLine γ) :
    let a := frontierNeg U (γ 0) (γ 1)
    let b := frontierPos U (γ 0) (γ 1)
    a ∈ frontier U.carrier ∧ b ∈ frontier U.carrier ∧ a ≠ b ∧
      Tendsto (fun t ↦ (γ t).val) atBot (𝓝 a) ∧
      Tendsto (fun t ↦ (γ t).val) atTop (𝓝 b) ∧
      (fun t ↦ (γ t).val) '' univ = openSegment ℝ a b := by
  intro a b
  have h01 : γ 0 ≠ γ 1 := by
    intro h
    have hd := Metric.isIsometricLine_iff.mp hγ 0 1
    rw [h, dist_self] at hd
    norm_num at hd
  have ha_fr : a ∈ frontier U.carrier := frontierNeg_mem_frontier U h01
  have hb_fr : b ∈ frontier U.carrier := frontierPos_mem_frontier U h01
  set x₀ : ℂ := (γ 0).val
  set x₁ : ℂ := (γ 1).val
  set d : ℂ := x₁ - x₀
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne h01.symm)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have htn_pos : 0 < tNeg U (γ 0) (γ 1) := tNeg_pos U h01
  have htp_gt : 1 < tPos U (γ 0) (γ 1) := one_lt_tPos U h01
  have hab_ne : a ≠ b := by
    intro h
    have hsub : b - a = (tPos U (γ 0) (γ 1) + tNeg U (γ 0) (γ 1)) • d := by
      change frontierPos U (γ 0) (γ 1) - frontierNeg U (γ 0) (γ 1) = _
      rw [frontierPos_def, frontierNeg_def]; module
    rw [h, sub_self] at hsub
    rcases smul_eq_zero.mp hsub.symm with h0 | h0
    · linarith
    · exact hd_ne h0
  let s : ℝ → ℝ := fun t ↦ inner ℝ ((γ t).val - x₀) d / ‖d‖ ^ 2
  have hparam : ∀ t : ℝ, (γ t).val = x₀ + s t • d := by
    intro t
    have hex : ∃ r : ℝ, (γ t).val = x₀ + r • d := by
      rcases le_total t 0 with ht0 | ht0
      · obtain ⟨u, v, hu, hv, huv, heq⟩ :=
          mem_segment_of_isIsometricLine_hilbert U hγ ht0 zero_le_one
        have hu_pos : 0 < u := by
          by_contra hu0
          have hu_eq : u = 0 := le_antisymm (not_lt.mp hu0) hu
          have hv_eq : v = 1 := by linarith
          rw [hu_eq, hv_eq, zero_smul, zero_add, one_smul] at heq
          exact HilbertPoint.val_ne_of_ne h01 heq.symm
        refine ⟨-v / u, ?_⟩
        have h1 : u • ((γ t).val - x₀) = (-v) • d := by
          have : u • (γ t).val + v • x₁ = x₀ := heq
          have hu1 : u + v = 1 := huv
          calc u • ((γ t).val - x₀) = (u • (γ t).val + v • x₁) - v • x₁ - u • x₀ := by module
            _ = x₀ - v • x₁ - u • x₀ := by rw [this]
            _ = (1 - u) • x₀ - v • x₁ := by module
            _ = v • x₀ - v • x₁ := by rw [show 1 - u = v by linarith]
            _ = (-v) • d := by dsimp only [d]; module
        have h2 : (γ t).val - x₀ = (-v / u) • d := by
          rw [← one_smul ℝ ((γ t).val - x₀), ← inv_mul_cancel₀ hu_pos.ne', mul_smul, h1,
            smul_smul, div_eq_inv_mul]
        exact eq_add_of_sub_eq' h2
      · rcases le_total t 1 with ht1 | ht1
        · obtain ⟨u, v, _, _, huv, heq⟩ :=
            mem_segment_of_isIsometricLine_hilbert U hγ ht0 ht1
          refine ⟨v, ?_⟩
          rw [← heq, show u = 1 - v by linarith]
          dsimp only [d]; module
        · obtain ⟨u, v, hu, hv, huv, heq⟩ :=
            mem_segment_of_isIsometricLine_hilbert U hγ zero_le_one ht1
          have hv_pos : 0 < v := by
            by_contra hv0
            have hv_eq : v = 0 := le_antisymm (not_lt.mp hv0) hv
            have hu_eq : u = 1 := by linarith
            rw [hu_eq, hv_eq, zero_smul, add_zero, one_smul] at heq
            exact HilbertPoint.val_ne_of_ne h01 heq
          refine ⟨1 / v, ?_⟩
          have h1 : v • ((γ t).val - x₀) = d := by
            have : u • x₀ + v • (γ t).val = x₁ := heq
            calc v • ((γ t).val - x₀) = (u • x₀ + v • (γ t).val) - (u + v) • x₀ := by module
              _ = x₁ - (1 : ℝ) • x₀ := by rw [this, huv]
              _ = d := by dsimp only [d]; module
          have h2 : (γ t).val - x₀ = (1 / v) • d := by
            calc (γ t).val - x₀ = (1 / v) • (v • ((γ t).val - x₀)) := by
                  rw [smul_smul, one_div_mul_cancel hv_pos.ne', one_smul]
              _ = (1 / v) • d := by rw [h1]
          exact eq_add_of_sub_eq' h2
    obtain ⟨r, hr⟩ := hex
    have hsr : s t = r := by
      dsimp only [s]
      rw [hr, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hd_pos.ne')]
    rw [hsr, hr]
  have hs0 : s 0 = 0 := by simp [s, x₀]
  have hs1 : s 1 = 1 := by
    dsimp only [s, d, x₁, x₀]
    rw [real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 hd_pos.ne')]
  have hs_inj : Function.Injective s := by
    intro t₁ t₂ hst
    have hval : (γ t₁).val = (γ t₂).val := by rw [hparam t₁, hparam t₂, hst]
    have hpt : γ t₁ = γ t₂ := HilbertPoint.val_injective hval
    have hd0 := Metric.isIsometricLine_iff.mp hγ t₁ t₂
    rw [hpt, dist_self] at hd0
    exact sub_eq_zero.mp (abs_eq_zero.mp hd0.symm)
  have hs_cont : Continuous s := by
    have hγc : Continuous (fun t ↦ (γ t).val) :=
      (continuous_hilbertPoint_val U).comp (isIsometricLine_continuous hγ)
    exact ((hγc.sub continuous_const).inner continuous_const).div_const _
  have hs_between : ∀ {t₁ t₂ t₃ : ℝ}, t₁ ≤ t₂ → t₂ ≤ t₃ →
      ∃ u ∈ Icc (0 : ℝ) 1, s t₂ = (1 - u) * s t₁ + u * s t₃ := by
    intro t₁ t₂ t₃ h12 h23
    obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, heq⟩ :=
      mem_segment_of_isIsometricLine_hilbert U hγ h12 h23
    refine ⟨b₀, ⟨hb₀, by linarith⟩, ?_⟩
    rw [hparam t₁, hparam t₂, hparam t₃, show a₀ = 1 - b₀ by linarith] at heq
    have hdiff : ((1 - b₀) * s t₁ + b₀ * s t₃ - s t₂) • d = 0 := by
      have : ((1 - b₀) • (x₀ + s t₁ • d) + b₀ • (x₀ + s t₃ • d)) - (x₀ + s t₂ • d) = 0 :=
        sub_eq_zero.mpr heq
      convert this using 1; module
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hd_ne)).symm
  have hs_neg : ∀ {t : ℝ}, t < 0 → s t < 0 := by
    intro t ht
    obtain ⟨u, hu, heq⟩ := hs_between ht.le zero_le_one
    rw [hs0, hs1] at heq
    have hne : s t ≠ 0 := fun h ↦ ht.ne (hs_inj (h.trans hs0.symm))
    by_contra hnot
    push Not at hnot
    have hst_pos : 0 < s t := lt_of_le_of_ne hnot hne.symm
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · linarith
    · nlinarith [hu.2, mul_nonneg (sub_nonneg.mpr hu.2) hst_pos.le]
  have hs_pos : ∀ {t : ℝ}, 0 < t → 0 < s t := by
    intro t ht
    rcases le_total t 1 with ht1 | ht1
    · obtain ⟨u, hu, heq⟩ := hs_between ht.le ht1
      rw [hs0, hs1] at heq
      have hne : s t ≠ 0 := fun h ↦ ht.ne' (hs_inj (h.trans hs0.symm))
      have hge : 0 ≤ s t := by nlinarith [hu.1, hu.2]
      exact lt_of_le_of_ne hge hne.symm
    · obtain ⟨u, hu, heq⟩ := hs_between zero_le_one ht1
      rw [hs0, hs1] at heq
      nlinarith [hu.1, hu.2]
  have hs_mono : StrictMono s := by
    intro t₁ t₂ hlt
    have hne : s t₁ ≠ s t₂ := fun h ↦ hlt.ne (hs_inj h)
    rcases lt_trichotomy 0 t₁ with ht₁ | rfl | ht₁
    · obtain ⟨u, hu, heq⟩ := hs_between ht₁.le hlt.le
      rw [hs0] at heq
      have h2 : 0 < s t₂ := hs_pos (lt_trans ht₁ hlt)
      have hle : s t₁ ≤ s t₂ := by nlinarith [hu.1, hu.2]
      exact lt_of_le_of_ne hle hne
    · rw [hs0]; exact hs_pos hlt
    · rcases lt_trichotomy t₂ 0 with ht₂ | rfl | ht₂
      · obtain ⟨u, hu, heq⟩ := hs_between hlt.le ht₂.le
        rw [hs0] at heq
        have h1 : s t₁ < 0 := hs_neg ht₁
        have hle : s t₁ ≤ s t₂ := by nlinarith [hu.1, hu.2]
        exact lt_of_le_of_ne hle hne
      · rw [hs0]; exact hs_neg ht₁
      · exact lt_trans (hs_neg ht₁) (hs_pos ht₂)
  have hs_bounds : ∀ t : ℝ, -tNeg U (γ 0) (γ 1) < s t ∧ s t < tPos U (γ 0) (γ 1) := by
    intro t
    have hmem : x₀ + s t • d ∈ U.carrier := hparam t ▸ (γ t).mem
    constructor
    · rcases le_total 0 (s t) with hst | hst
      · linarith
      · have hneg : x₀ + (-s t) • (x₀ - x₁) ∈ U.carrier := by
          convert hmem using 1; dsimp only [d]; module
        have hlt := (U.mem_iff_lt_rayExitTime (γ 0).mem
          (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne h01)) (neg_nonneg.mpr hst)).mp hneg
        rw [← tNeg_def] at hlt
        linarith
    · rcases le_total 0 (s t) with hst | hst
      · have hlt := (U.mem_iff_lt_rayExitTime (γ 0).mem hd_ne hst).mp hmem
        rwa [← tPos_def] at hlt
      · linarith
  have hs_top : Tendsto s atTop (𝓝 (tPos U (γ 0) (γ 1))) := by
    have hbdd : BddAbove (Set.range s) :=
      ⟨tPos U (γ 0) (γ 1), by rintro _ ⟨t, rfl⟩; exact (hs_bounds t).2.le⟩
    have htend : Tendsto s atTop (𝓝 (⨆ t, s t)) := tendsto_atTop_ciSup hs_mono.monotone hbdd
    have hle : ⨆ t, s t ≤ tPos U (γ 0) (γ 1) := ciSup_le fun t ↦ (hs_bounds t).2.le
    have hge1 : 1 ≤ ⨆ t, s t := hs1 ▸ le_ciSup hbdd 1
    have heq : ⨆ t, s t = tPos U (γ 0) (γ 1) := by
      rcases eq_or_lt_of_le hle with h | hlt
      · exact h
      · exfalso
        have hpU : x₀ + (⨆ t, s t) • d ∈ U.carrier :=
          (U.mem_iff_lt_rayExitTime (γ 0).mem hd_ne (by linarith)).mpr
            (tPos_def U (γ 0) (γ 1) ▸ hlt)
        have hval_lim : Tendsto (fun t ↦ (γ t).val) atTop (𝓝 (x₀ + (⨆ t, s t) • d)) := by
          have := (tendsto_const_nhds (x := x₀)).add (htend.smul (tendsto_const_nhds (x := d)))
          exact this.congr fun t ↦ (hparam t).symm
        have hsub : Tendsto (fun t ↦ (⟨(γ t).val, (γ t).mem⟩ : ↥U.carrier)) atTop
            (𝓝 (⟨x₀ + (⨆ t, s t) • d, hpU⟩ : ↥U.carrier)) :=
          tendsto_subtype_rng.mpr hval_lim
        have hpt_lim : Tendsto γ atTop (𝓝 (⟨x₀ + (⨆ t, s t) • d, hpU⟩ : HilbertPoint U)) :=
          ((continuous_mk_hilbertPoint U).tendsto _).comp hsub
        have hd_lim : Tendsto (fun t ↦ dist (γ 0) (γ t)) atTop
            (𝓝 (dist (γ 0) ⟨x₀ + (⨆ t, s t) • d, hpU⟩)) :=
          ((continuous_const.dist continuous_id).tendsto _).comp hpt_lim
        have hd_inf : Tendsto (fun t ↦ dist (γ 0) (γ t)) atTop atTop := by
          refine tendsto_atTop_mono' atTop ?_ tendsto_id
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          rw [Metric.isIsometricLine_iff.mp hγ 0 t, zero_sub, abs_neg, abs_of_nonneg ht]
          exact le_rfl
        exact not_tendsto_atTop_of_tendsto_nhds hd_lim hd_inf
    rwa [heq] at htend
  have hs_bot : Tendsto s atBot (𝓝 (-tNeg U (γ 0) (γ 1))) := by
    have hbdd : BddBelow (Set.range s) :=
      ⟨-tNeg U (γ 0) (γ 1), by rintro _ ⟨t, rfl⟩; exact (hs_bounds t).1.le⟩
    have htend : Tendsto s atBot (𝓝 (⨅ t, s t)) := tendsto_atBot_ciInf hs_mono.monotone hbdd
    have hge : -tNeg U (γ 0) (γ 1) ≤ ⨅ t, s t := le_ciInf fun t ↦ (hs_bounds t).1.le
    have hle0 : ⨅ t, s t ≤ 0 := hs0 ▸ ciInf_le hbdd 0
    have heq : ⨅ t, s t = -tNeg U (γ 0) (γ 1) := by
      rcases eq_or_lt_of_le hge with h | hlt
      · exact h.symm
      · exfalso
        have hpU : x₀ + (⨅ t, s t) • d ∈ U.carrier := by
          have h1 : x₀ + (-(⨅ t, s t)) • (x₀ - x₁) ∈ U.carrier :=
            (U.mem_iff_lt_rayExitTime (γ 0).mem
              (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne h01)) (by linarith)).mpr
              (by rw [← tNeg_def]; linarith)
          convert h1 using 1; dsimp only [d]; module
        have hval_lim : Tendsto (fun t ↦ (γ t).val) atBot (𝓝 (x₀ + (⨅ t, s t) • d)) := by
          have := (tendsto_const_nhds (x := x₀)).add (htend.smul (tendsto_const_nhds (x := d)))
          exact this.congr fun t ↦ (hparam t).symm
        have hsub : Tendsto (fun t ↦ (⟨(γ t).val, (γ t).mem⟩ : ↥U.carrier)) atBot
            (𝓝 (⟨x₀ + (⨅ t, s t) • d, hpU⟩ : ↥U.carrier)) :=
          tendsto_subtype_rng.mpr hval_lim
        have hpt_lim : Tendsto γ atBot (𝓝 (⟨x₀ + (⨅ t, s t) • d, hpU⟩ : HilbertPoint U)) :=
          ((continuous_mk_hilbertPoint U).tendsto _).comp hsub
        have hd_lim : Tendsto (fun t ↦ dist (γ 0) (γ t)) atBot
            (𝓝 (dist (γ 0) ⟨x₀ + (⨅ t, s t) • d, hpU⟩)) :=
          ((continuous_const.dist continuous_id).tendsto _).comp hpt_lim
        have hd_inf : Tendsto (fun t ↦ dist (γ 0) (γ t)) atBot atTop := by
          refine tendsto_atTop_mono' atBot ?_ tendsto_neg_atBot_atTop
          filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
          rw [Metric.isIsometricLine_iff.mp hγ 0 t, zero_sub, abs_neg, abs_of_nonpos ht]
        exact not_tendsto_atTop_of_tendsto_nhds hd_lim hd_inf
    rwa [heq] at htend
  have hlim_bot : Tendsto (fun t ↦ (γ t).val) atBot (𝓝 a) := by
    have h1 := (tendsto_const_nhds (x := x₀)).add (hs_bot.smul (tendsto_const_nhds (x := d)))
    have ha_eq : x₀ + (-tNeg U (γ 0) (γ 1)) • d = a := by
      change x₀ + _ = frontierNeg U (γ 0) (γ 1)
      rw [frontierNeg_def]; module
    rw [ha_eq] at h1
    exact h1.congr fun t ↦ (hparam t).symm
  have hlim_top : Tendsto (fun t ↦ (γ t).val) atTop (𝓝 b) := by
    have h1 := (tendsto_const_nhds (x := x₀)).add (hs_top.smul (tendsto_const_nhds (x := d)))
    have hb_eq : x₀ + (tPos U (γ 0) (γ 1)) • d = b := by
      change x₀ + _ = frontierPos U (γ 0) (γ 1)
      rw [frontierPos_def]
    rw [hb_eq] at h1
    exact h1.congr fun t ↦ (hparam t).symm
  have hrange_s : Set.range s = Ioo (-tNeg U (γ 0) (γ 1)) (tPos U (γ 0) (γ 1)) := by
    ext r
    constructor
    · rintro ⟨t, rfl⟩; exact hs_bounds t
    · rintro ⟨hr1, hr2⟩
      obtain ⟨t₁, ht₁⟩ := ((tendsto_order.mp hs_bot).2 r hr1).exists
      obtain ⟨t₂, ht₂⟩ := ((tendsto_order.mp hs_top).1 r hr2).exists
      have h12 : t₁ ≤ t₂ := le_of_lt (hs_mono.lt_iff_lt.mp (lt_trans ht₁ ht₂))
      obtain ⟨t, _, rfl⟩ := intermediate_value_Icc h12 hs_cont.continuousOn ⟨ht₁.le, ht₂.le⟩
      exact ⟨t, rfl⟩
  have hrange_val : (fun t ↦ (γ t).val) '' univ = openSegment ℝ a b := by
    ext z
    simp only [image_univ, mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      rw [hparam t]
      have hbt := hs_bounds t
      set L := tPos U (γ 0) (γ 1) + tNeg U (γ 0) (γ 1)
      have hL : 0 < L := by linarith
      refine ⟨(tPos U (γ 0) (γ 1) - s t) / L, (s t + tNeg U (γ 0) (γ 1)) / L,
        div_pos (by linarith) hL, div_pos (by linarith) hL, by
          field_simp [hL.ne']; dsimp only [L]; ring, ?_⟩
      change ((tPos U (γ 0) (γ 1) - s t) / L) • frontierNeg U (γ 0) (γ 1) +
        ((s t + tNeg U (γ 0) (γ 1)) / L) • frontierPos U (γ 0) (γ 1) = x₀ + s t • d
      rw [frontierNeg_def, frontierPos_def]
      have h1 : (tPos U (γ 0) (γ 1) - s t) / L + (s t + tNeg U (γ 0) (γ 1)) / L = 1 := by
        field_simp [hL.ne']; dsimp only [L]; ring
      have h2 : -((tPos U (γ 0) (γ 1) - s t) / L) * tNeg U (γ 0) (γ 1) +
          ((s t + tNeg U (γ 0) (γ 1)) / L) * tPos U (γ 0) (γ 1) = s t := by
        field_simp [hL.ne']; dsimp only [L]; ring
      calc ((tPos U (γ 0) (γ 1) - s t) / L) • (x₀ - tNeg U (γ 0) (γ 1) • d) +
            ((s t + tNeg U (γ 0) (γ 1)) / L) • (x₀ + tPos U (γ 0) (γ 1) • d)
          = ((tPos U (γ 0) (γ 1) - s t) / L + (s t + tNeg U (γ 0) (γ 1)) / L) • x₀ +
            (-((tPos U (γ 0) (γ 1) - s t) / L) * tNeg U (γ 0) (γ 1) +
              ((s t + tNeg U (γ 0) (γ 1)) / L) * tPos U (γ 0) (γ 1)) • d := by module
        _ = x₀ + s t • d := by rw [h1, h2, one_smul]
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      set r := v * tPos U (γ 0) (γ 1) - u * tNeg U (γ 0) (γ 1)
      have hr : r ∈ Ioo (-tNeg U (γ 0) (γ 1)) (tPos U (γ 0) (γ 1)) := by
        constructor <;> dsimp only [r] <;> nlinarith
      obtain ⟨t, ht⟩ : r ∈ Set.range s := hrange_s.symm ▸ hr
      refine ⟨t, ?_⟩
      rw [hparam t, ht]
      change x₀ + r • d = u • frontierNeg U (γ 0) (γ 1) + v • frontierPos U (γ 0) (γ 1)
      rw [frontierNeg_def, frontierPos_def]
      calc x₀ + r • d = (u + v) • x₀ + (v * tPos U (γ 0) (γ 1) - u * tNeg U (γ 0) (γ 1)) • d := by
            rw [huv, one_smul]
        _ = u • (x₀ - tNeg U (γ 0) (γ 1) • d) + v • (x₀ + tPos U (γ 0) (γ 1) • d) := by module
  exact ⟨ha_fr, hb_fr, hab_ne, hlim_bot, hlim_top, hrange_val⟩

/-! ### 3. Hilbert Distance Lower Bound and Euclidean Limit Equality -/

private lemma exists_diam_bound (U : BoundedOpenConvexDomain) :
    ∃ D : ℝ, 0 < D ∧ ∀ z ∈ closure U.carrier, ∀ w ∈ closure U.carrier, ‖z - w‖ ≤ D := by
  obtain ⟨R, hR⟩ := U.isBounded.subset_closedBall (0 : ℂ)
  have hR_cl : closure U.carrier ⊆ Metric.closedBall (0 : ℂ) R :=
    closure_minimal hR Metric.isClosed_closedBall
  refine ⟨2 * max R 1, by positivity, fun z hz w hw ↦ ?_⟩
  have hz' : ‖z‖ ≤ max R 1 := by
    have := Metric.mem_closedBall.mp (hR_cl hz)
    rw [dist_zero_right] at this
    exact le_trans this (le_max_left R 1)
  have hw' : ‖w‖ ≤ max R 1 := by
    have := Metric.mem_closedBall.mp (hR_cl hw)
    rw [dist_zero_right] at this
    exact le_trans this (le_max_left R 1)
  calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
    _ ≤ max R 1 + max R 1 := add_le_add hz' hw'
    _ = 2 * max R 1 := by ring

private lemma hilbertDist_ge_half_log_one_add (U : BoundedOpenConvexDomain)
    {D : ℝ} (hD : 0 < D)
    (hbound : ∀ z ∈ closure U.carrier, ∀ w ∈ closure U.carrier, ‖z - w‖ ≤ D)
    (x y : HilbertPoint U) :
    (1 / 2 : ℝ) * Real.log (1 + ‖x.val - y.val‖ / D) ≤ dist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [dist_eq_hilbertDist, hilbertDist_eq_half_log_crossRatio, hilbertCrossRatio_def]
    rw [@ite_eq_right_iff _ _ (Classical.dec _) _ _ |>.mpr (fun h ↦ False.elim (hxy h))]
    have htn : 0 < tNeg U x y := tNeg_pos U hxy
    have htp : 1 < tPos U x y := one_lt_tPos U hxy
    have htp1 : 0 < tPos U x y - 1 := sub_pos.mpr htp
    have hfp_sub : frontierPos U x y - y.val = (tPos U x y - 1) • (y.val - x.val) := by
      rw [frontierPos_def]; module
    have hfp_le : (tPos U x y - 1) * ‖y.val - x.val‖ ≤ D := by
      have h1 := hbound (frontierPos U x y)
        (frontier_subset_closure (frontierPos_mem_frontier U hxy)) y.val (subset_closure y.mem)
      rwa [hfp_sub, norm_smul, Real.norm_of_nonneg htp1.le] at h1
    have hdiv_ge : ‖x.val - y.val‖ / D ≤ 1 / (tPos U x y - 1) := by
      rw [div_le_div_iff₀ hD htp1, one_mul, norm_sub_rev]
      linarith
    have hcr1 : 1 ≤ (1 + tNeg U x y) / tNeg U x y := by
      rw [le_div_iff₀ htn]; linarith
    have hcr2 : 1 + ‖x.val - y.val‖ / D ≤ tPos U x y / (tPos U x y - 1) := by
      have heq : tPos U x y / (tPos U x y - 1) = 1 + 1 / (tPos U x y - 1) := by
        field_simp [htp1.ne']; ring
      rw [heq]; linarith
    have hcr_eq : ((1 + tNeg U x y) * tPos U x y) / (tNeg U x y * (tPos U x y - 1)) =
        ((1 + tNeg U x y) / tNeg U x y) * (tPos U x y / (tPos U x y - 1)) :=
      (div_mul_div_comm _ _ _ _).symm
    rw [hcr_eq]
    have hpos1 : 0 < 1 + ‖x.val - y.val‖ / D := by positivity
    have hmul : 1 + ‖x.val - y.val‖ / D ≤
        ((1 + tNeg U x y) / tNeg U x y) * (tPos U x y / (tPos U x y - 1)) := by
      calc 1 + ‖x.val - y.val‖ / D = 1 * (1 + ‖x.val - y.val‖ / D) := (one_mul _).symm
        _ ≤ ((1 + tNeg U x y) / tNeg U x y) * (tPos U x y / (tPos U x y - 1)) :=
          mul_le_mul hcr1 hcr2 hpos1.le (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos1 hmul) (by norm_num)

private lemma eq_of_tendsto_hilbertDist_zero (U : BoundedOpenConvexDomain)
    {c d : ℕ → HilbertPoint U} {b₁ b₂ : ℂ}
    (hc : Tendsto (fun n ↦ (c n).val) atTop (𝓝 b₁))
    (hd : Tendsto (fun n ↦ (d n).val) atTop (𝓝 b₂))
    (hdist : Tendsto (fun n ↦ dist (c n) (d n)) atTop (𝓝 0)) : b₁ = b₂ := by
  obtain ⟨D, hD, hbound⟩ := exists_diam_bound U
  have hlim : Tendsto (fun n ↦ (1 / 2 : ℝ) * Real.log (1 + ‖(c n).val - (d n).val‖ / D))
      atTop (𝓝 ((1 / 2 : ℝ) * Real.log (1 + ‖b₁ - b₂‖ / D))) := by
    have h1 : Tendsto (fun n ↦ 1 + ‖(c n).val - (d n).val‖ / D) atTop
        (𝓝 (1 + ‖b₁ - b₂‖ / D)) :=
      tendsto_const_nhds.add (((hc.sub hd).norm).div_const D)
    exact tendsto_const_nhds.mul
      ((Real.continuousAt_log (show 1 + ‖b₁ - b₂‖ / D ≠ 0 by positivity)).tendsto.comp h1)
  have hle : (1 / 2 : ℝ) * Real.log (1 + ‖b₁ - b₂‖ / D) ≤ 0 :=
    le_of_tendsto_of_tendsto hlim hdist
      (Eventually.of_forall fun n ↦ hilbertDist_ge_half_log_one_add U hD hbound (c n) (d n))
  have hlog : Real.log (1 + ‖b₁ - b₂‖ / D) ≤ 0 := by linarith
  have h1 : 1 + ‖b₁ - b₂‖ / D ≤ 1 := by
    have := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by positivity), Real.exp_zero] at this
  have hnorm0 : ‖b₁ - b₂‖ = 0 :=
    le_antisymm (by nlinarith [div_nonneg (norm_nonneg (b₁ - b₂)) hD.le,
      (div_le_iff₀ hD).mp (show ‖b₁ - b₂‖ / D ≤ 0 by linarith)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-! ### 4. Two Distinct Sides of a Euclidean Convex Polygon and Transverse Chords -/

private lemma convex_carrier_poly (P : ConvexPolygonInDisk euclideanCurveSystem) :
    Convex ℝ P.carrier := fun x hx y hy a b ha hb hab ↦ by
  let xPt : DiskPt := ⟨x, P.subset_disk hx⟩
  let yPt : DiskPt := ⟨y, P.subset_disk hy⟩
  have hseg : euclideanCurveSystem.seg xPt yPt ⊆ P.carrier := P.isConvex.2 xPt yPt hx hy
  by_cases hxy : xPt = yPt
  · have heq : x = y := congrArg Subtype.val hxy
    subst heq
    have : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    rwa [this]
  · set c := euclideanCurveSystem.curveThrough hxy
    have hrep := euclideanCurveSystem.curveThrough_represents hxy
    obtain ⟨tx, htx⟩ := euclideanCurveSystem.left_mem_curveThrough hxy
    obtain ⟨ty, hty⟩ := euclideanCurveSystem.right_mem_curveThrough hxy
    have hx_tr : x ∈ c.diskTrace := ⟨⟨tx, htx⟩, xPt.2⟩
    have hy_tr : y ∈ c.diskTrace := ⟨⟨ty, hty⟩, yPt.2⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, hdet⟩ :=
      euclidean_chord_endpoints_coords hrep hxy hx_tr hy_tr
    have htx_ioo : tx ∈ Ioo (0 : unitInterval) 1 :=
      (c.toFun_mem_disk_iff tx).mp (htx.symm ▸ xPt.2)
    have hty_ioo : ty ∈ Ioo (0 : unitInterval) 1 :=
      (c.toFun_mem_disk_iff ty).mp (hty.symm ▸ yPt.2)
    set e := sideUnitDir xPt yPt
    have he : ‖e‖ = 1 := norm_sideUnitDir hxy
    let n : ℂ := Complex.I * e
    have hn : ‖n‖ = 1 := by dsimp only [n]; rw [norm_mul, Complex.norm_I, he, one_mul]
    have horth : inner ℝ e n = 0 := by
      dsimp only [n]; rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    let f : unitInterval → ℝ := fun u ↦ inner ℝ (c.toFun u - x) e
    have hf_cont : Continuous f :=
      (c.continuous_toFun.sub continuous_const).inner continuous_const
    have hftx : f tx = 0 := by dsimp only [f]; rw [htx, sub_self, inner_zero_left]
    have hfty : f ty = ‖y - x‖ := by
      dsimp only [f]
      have hsub : y - x = ‖y - x‖ • e := sub_eq_norm_smul_sideUnitDir hxy
      rw [hty]
      calc inner ℝ (y - x) e = inner ℝ (‖y - x‖ • e) e := congrArg (fun z ↦ inner ℝ z e) hsub
        _ = ‖y - x‖ * inner ℝ e e := real_inner_smul_left _ _ _
        _ = ‖y - x‖ := by rw [real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hmem_uIcc : b * ‖y - x‖ ∈ uIcc (f tx) (f ty) := by
      rw [hftx, hfty, uIcc_of_le (norm_nonneg _)]
      exact ⟨mul_nonneg hb (norm_nonneg _), by nlinarith [norm_nonneg (y - x)]⟩
    obtain ⟨u, hu_uIcc, hfu⟩ :=
      intermediate_value_uIcc (a := tx) (b := ty) hf_cont.continuousOn hmem_uIcc
    have hu_ioo : u ∈ Ioo (0 : unitInterval) 1 := by
      rcases mem_uIcc.mp hu_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le htx_ioo.1 h1, lt_of_le_of_lt h2 hty_ioo.2⟩
      · exact ⟨lt_of_lt_of_le hty_ioo.1 h1, lt_of_le_of_lt h2 htx_ioo.2⟩
    have hcu_tr : c.toFun u ∈ c.diskTrace := ⟨⟨u, rfl⟩, c.toFun_mem_disk_of_mem_Ioo hu_ioo⟩
    have hdet0 : det2 e (c.toFun u - x) = 0 :=
      (hdet _ (c.toFun_mem_disk_of_mem_Ioo hu_ioo)).mp hcu_tr
    have hinn_n : inner ℝ (c.toFun u - x) n = 0 := by
      have : inner ℝ (c.toFun u - x) n = det2 e (c.toFun u - x) := by
        dsimp only [n]; rw [Complex.inner, det2_eq_re_im, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
      rw [this, hdet0]
    have hdec := (orth_decomp he hn horth).2.2 (c.toFun u - x)
    rw [hinn_n, zero_smul, add_zero] at hdec
    have hcu_eq : c.toFun u = a • x + b • y := by
      have h1 : c.toFun u - x = b • (y - x) := by
        have hsub : y - x = ‖y - x‖ • e := sub_eq_norm_smul_sideUnitDir hxy
        calc c.toFun u - x = inner ℝ (c.toFun u - x) e • e := hdec
          _ = (b * ‖y - x‖) • e := by rw [show inner ℝ (c.toFun u - x) e = b * ‖y - x‖ from hfu]
          _ = b • (‖y - x‖ • e) := by rw [mul_smul]
          _ = b • (y - x) := by rw [← hsub]
      calc c.toFun u = x + (c.toFun u - x) := by abel
        _ = x + b • (y - x) := by rw [h1]
        _ = a • x + b • y := by rw [show a = 1 - b by linarith]; module
    have hmem_seg : c.toFun u ∈ euclideanCurveSystem.seg xPt yPt := by
      rw [euclideanCurveSystem.seg_eq_subsegment_of_represents hrep htx hty,
        ProperDiskCurve.subsegment_def]
      exact ⟨u, hu_uIcc, rfl⟩
    exact hseg (hcu_eq ▸ hmem_seg)

private lemma sideLine_diskTrace_iff_inner_zero (P : ConvexPolygonInDisk euclideanCurveSystem)
    (i : Fin P.numSides) {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {n_in : ℂ} (hn_norm : ‖n_in‖ = 1) (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0)
    {z : ℂ} (hz : z ∈ Disk2D) :
    z ∈ (P.sideLine i).diskTrace ↔ inner ℝ (z - u.1) n_in = 0 := by
  have hu_tr : u.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ left_mem_segment ℝ u.1 v.1).2
  have hv_tr : v.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ right_mem_segment ℝ u.1 v.1).2
  obtain ⟨_, _, _, _, _, _, _, _, _, hdet_iff⟩ :=
    euclidean_chord_endpoints_coords (P.sideLine_represents i) huv hu_tr hv_tr
  rw [hdet_iff z hz]
  have horth := orth_decomp (norm_sideUnitDir huv) hn_norm hn_orth
  have hdet_ne : det2 (sideUnitDir u v) n_in ≠ 0 := by
    rcases horth.2.1 with h1 | h1 <;> rw [h1] <;> norm_num
  have hval : det2 (sideUnitDir u v) (z - u.1) =
      inner ℝ (z - u.1) n_in * det2 (sideUnitDir u v) n_in := by
    conv_lhs => rw [horth.2.2 (z - u.1)]
    rw [det2_eq_re_im, det2_eq_re_im]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero]
    ring
  rw [hval, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hdet_ne, fun h ↦ Or.inl h⟩

private lemma inner_nonneg_of_mem_closure (P : ConvexPolygonInDisk euclideanCurveSystem)
    {u : DiskPt} {n_in : ℂ} (hn_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u.1) n_in)
    {z : ℂ} (hz : z ∈ closure P.carrier) : 0 ≤ inner ℝ (z - u.1) n_in := by
  have hcl : IsClosed {w : ℂ | 0 ≤ inner ℝ (w - u.1) n_in} :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  exact closure_minimal (fun w hw ↦ (hn_pos w hw).le) hcl hz

private lemma exists_two_distinct_sideLines (P : ConvexPolygonInDisk euclideanCurveSystem) :
    ∃ i j : Fin P.numSides, (P.sideLine i).diskTrace ≠ (P.sideLine j).diskTrace := by
  let i₀ : Fin P.numSides := ⟨0, by have := P.three_le; omega⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, v₀, hu₀v₀, hface₀, _⟩ := exists_extreme_side_endpoints P i₀
  obtain ⟨n₀, hn₀_norm, hn₀_orth, hn₀_pos⟩ := exists_inward_unit_normal P i₀ hu₀v₀ hface₀
  have hfr_sub : frontier P.carrier ⊆ (P.sideLine i₀).diskTrace := by
    rw [P.frontier_eq]
    refine iUnion_subset fun j ↦ ?_
    obtain ⟨uj, vj, _, hfacej, hsegj⟩ := exists_extreme_side_endpoints P j
    have htrj : (P.sideLine j).diskTrace = (P.sideLine i₀).diskTrace := hnot j i₀
    rw [P.sideSeg_def, P.nextIdx_def] at hsegj
    exact hsegj.trans (hfacej ▸ inter_subset_right.trans htrj.subset)
  obtain ⟨z₀, hz₀P⟩ := P.nonempty
  have h0_pos : 0 < inner ℝ (z₀ - u₀.1) n₀ := hn₀_pos z₀ hz₀P
  let S : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 2 ∧ z₀ + t • n₀ ∈ P.carrier}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, by norm_num⟩, by simpa using hz₀P⟩
  have hbdd : BddAbove S := ⟨2, fun t ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 2 :=
    ⟨le_csSup hbdd h0S, csSup_le ⟨0, h0S⟩ fun t ht ↦ ht.1.2⟩
  have h2_not : z₀ + (2 : ℝ) • n₀ ∉ P.carrier := by
    intro hmem
    have hlt1 : ‖z₀ + (2 : ℝ) • n₀‖ < 1 := mem_ball_zero_iff.mp (P.subset_disk hmem)
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (P.subset_disk hz₀P)
    have h2n : ‖(2 : ℝ) • n₀‖ = 2 := by rw [norm_smul, hn₀_norm]; norm_num
    have htri := norm_sub_le (z₀ + (2 : ℝ) • n₀) z₀
    rw [add_sub_cancel_left, h2n] at htri
    linarith
  have hfr_mem : z₀ + t₀ • n₀ ∈ frontier P.carrier := by
    rw [frontier, P.isOpen.interior_eq]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t, htS, ht_gt⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp (sub_lt_self t₀ hε)
      refine ⟨z₀ + t • n₀, htS.2, ?_⟩
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hn₀_norm, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_csSup hbdd htS))]
      linarith
    · intro hP
      have ht₀_lt2 : t₀ < 2 := lt_of_le_of_ne ht₀_mem.2 (fun h ↦ h2_not (h ▸ hP))
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp P.isOpen (z₀ + t₀ • n₀) hP
      set δ := min (r / 2) ((2 - t₀) / 2)
      have hδ : 0 < δ := lt_min (by positivity) (by linarith)
      have hmemP : z₀ + (t₀ + δ) • n₀ ∈ P.carrier := by
        refine hball ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
          show t₀ + δ - t₀ = δ by ring, norm_smul, hn₀_norm, mul_one,
          Real.norm_of_nonneg hδ.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hmemS : t₀ + δ ∈ S :=
        ⟨⟨by linarith [ht₀_mem.1], by linarith [min_le_right (r / 2) ((2 - t₀) / 2)]⟩, hmemP⟩
      linarith [le_csSup hbdd hmemS]
  have hzero : inner ℝ ((z₀ + t₀ • n₀) - u₀.1) n₀ = 0 :=
    (sideLine_diskTrace_iff_inner_zero P i₀ hu₀v₀ hface₀ hn₀_norm hn₀_orth
      (P.closure_subset_disk (frontier_subset_closure hfr_mem))).mp (hfr_sub hfr_mem)
  have hpos : 0 < inner ℝ ((z₀ + t₀ • n₀) - u₀.1) n₀ := by
    rw [show (z₀ + t₀ • n₀) - u₀.1 = (z₀ - u₀.1) + t₀ • n₀ by abel, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hn₀_norm, one_pow, mul_one]
    linarith [ht₀_mem.1]
  linarith

private lemma inner_pos_of_mem_openSegment_other_side
    (P : ConvexPolygonInDisk euclideanCurveSystem)
    {i j : Fin P.numSides} (hij : (P.sideLine i).diskTrace ≠ (P.sideLine j).diskTrace)
    {u₁ v₁ u₂ v₂ : DiskPt} (hu₁v₁ : u₁ ≠ v₁) (hu₂v₂ : u₂ ≠ v₂)
    (hface₁ : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u₁.1 v₁.1)
    (hface₂ : closure P.carrier ∩ (P.sideLine j).diskTrace = segment ℝ u₂.1 v₂.1)
    {n₂ : ℂ} (hn₂_norm : ‖n₂‖ = 1) (hn₂_orth : inner ℝ (sideUnitDir u₂ v₂) n₂ = 0)
    (hn₂_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u₂.1) n₂)
    {p : ℂ} (hp : p ∈ openSegment ℝ u₁.1 v₁.1) :
    0 < inner ℝ (p - u₂.1) n₂ := by
  have hu₁_cl : u₁.1 ∈ closure P.carrier := (hface₁.symm ▸ left_mem_segment ℝ u₁.1 v₁.1).1
  have hv₁_cl : v₁.1 ∈ closure P.carrier := (hface₁.symm ▸ right_mem_segment ℝ u₁.1 v₁.1).1
  have hu₁_tr : u₁.1 ∈ (P.sideLine i).diskTrace := (hface₁.symm ▸ left_mem_segment ℝ u₁.1 v₁.1).2
  have hv₁_tr : v₁.1 ∈ (P.sideLine i).diskTrace := (hface₁.symm ▸ right_mem_segment ℝ u₁.1 v₁.1).2
  have h1 : 0 ≤ inner ℝ (u₁.1 - u₂.1) n₂ := inner_nonneg_of_mem_closure P hn₂_pos hu₁_cl
  have h2 : 0 ≤ inner ℝ (v₁.1 - u₂.1) n₂ := inner_nonneg_of_mem_closure P hn₂_pos hv₁_cl
  have hnotboth : ¬ (inner ℝ (u₁.1 - u₂.1) n₂ = 0 ∧ inner ℝ (v₁.1 - u₂.1) n₂ = 0) := by
    rintro ⟨hu0, hv0⟩
    have hu_j : u₁.1 ∈ (P.sideLine j).diskTrace :=
      (sideLine_diskTrace_iff_inner_zero P j hu₂v₂ hface₂ hn₂_norm hn₂_orth u₁.2).mpr hu0
    have hv_j : v₁.1 ∈ (P.sideLine j).diskTrace :=
      (sideLine_diskTrace_iff_inner_zero P j hu₂v₂ hface₂ hn₂_norm hn₂_orth v₁.2).mpr hv0
    have himg_eq : (P.sideLine i).image = (P.sideLine j).image := by
      by_contra hne
      have hsub := euclideanCurveSystem.inter_diskTrace_subsingleton_of_image_ne
        (P.sideLine_represents i) (P.sideLine_represents j) hne
      exact hu₁v₁ (Subtype.ext (hsub ⟨hu₁_tr, hu_j⟩ ⟨hv₁_tr, hv_j⟩))
    exact hij (ProperDiskCurve.diskTrace_eq_of_image_eq himg_eq)
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hcomb : (a • u₁.1 + b • v₁.1) - u₂.1 = a • (u₁.1 - u₂.1) + b • (v₁.1 - u₂.1) := by
    rw [show a = 1 - b by linarith]; module
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le h1 with h10 | h1pos
  · have h2pos : 0 < inner ℝ (v₁.1 - u₂.1) n₂ :=
      lt_of_le_of_ne h2 fun h20 ↦ hnotboth ⟨h10.symm, h20.symm⟩
    nlinarith
  · nlinarith

private lemma openSegment_between_sides_subset_carrier
    (P : ConvexPolygonInDisk euclideanCurveSystem)
    {i j : Fin P.numSides} (hij : (P.sideLine i).diskTrace ≠ (P.sideLine j).diskTrace)
    {u₁ v₁ u₂ v₂ : DiskPt} (hu₁v₁ : u₁ ≠ v₁) (hu₂v₂ : u₂ ≠ v₂)
    (hface₁ : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u₁.1 v₁.1)
    (hface₂ : closure P.carrier ∩ (P.sideLine j).diskTrace = segment ℝ u₂.1 v₂.1)
    {n₁ : ℂ} (hn₁_norm : ‖n₁‖ = 1) (hn₁_orth : inner ℝ (sideUnitDir u₁ v₁) n₁ = 0)
    (hn₁_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u₁.1) n₁)
    {p q : ℂ} (hp : p ∈ openSegment ℝ u₁.1 v₁.1) (hq : q ∈ openSegment ℝ u₂.1 v₂.1) :
    openSegment ℝ p q ⊆ P.carrier := by
  have hp_cl : p ∈ closure P.carrier :=
    (hface₁.symm ▸ openSegment_subset_segment ℝ u₁.1 v₁.1 hp).1
  have hq_cl : q ∈ closure P.carrier :=
    (hface₂.symm ▸ openSegment_subset_segment ℝ u₂.1 v₂.1 hq).1
  have hq_pos : 0 < inner ℝ (q - u₁.1) n₁ :=
    inner_pos_of_mem_openSegment_other_side P hij.symm hu₂v₂ hu₁v₁ hface₂ hface₁
      hn₁_norm hn₁_orth hn₁_pos hq
  rintro m ⟨a, b, ha, hb, hab, rfl⟩
  have hm_cl : a • p + b • q ∈ closure P.carrier :=
    (convex_carrier_poly P).closure hp_cl hq_cl ha.le hb.le hab
  by_contra hm_notP
  have hm_fr : a • p + b • q ∈ frontier P.carrier := by
    rw [frontier, P.isOpen.interior_eq]; exact ⟨hm_cl, hm_notP⟩
  rw [P.frontier_eq] at hm_fr
  obtain ⟨k, hm_segk⟩ := mem_iUnion.mp hm_fr
  obtain ⟨uk, vk, hukvk, hfacek, hsubk⟩ := exists_extreme_side_endpoints P k
  obtain ⟨nk, hnk_norm, hnk_orth, hnk_pos⟩ := exists_inward_unit_normal P k hukvk hfacek
  rw [P.sideSeg_def, P.nextIdx_def] at hsubk
  have hm_trk : a • p + b • q ∈ (P.sideLine k).diskTrace := (hfacek.symm ▸ hsubk hm_segk).2
  have hm_zero : inner ℝ ((a • p + b • q) - uk.1) nk = 0 :=
    (sideLine_diskTrace_iff_inner_zero P k hukvk hfacek hnk_norm hnk_orth
      (P.closure_subset_disk hm_cl)).mp hm_trk
  have hp_nn : 0 ≤ inner ℝ (p - uk.1) nk := inner_nonneg_of_mem_closure P hnk_pos hp_cl
  have hq_nn : 0 ≤ inner ℝ (q - uk.1) nk := inner_nonneg_of_mem_closure P hnk_pos hq_cl
  have hcomb : (a • p + b • q) - uk.1 = a • (p - uk.1) + b • (q - uk.1) := by
    rw [show a = 1 - b by linarith]; module
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hm_zero
  have hp_zero : inner ℝ (p - uk.1) nk = 0 := by nlinarith
  have hq_zero : inner ℝ (q - uk.1) nk = 0 := by nlinarith
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hp_eq⟩ := hp
  have hu₁_cl : u₁.1 ∈ closure P.carrier := (hface₁.symm ▸ left_mem_segment ℝ u₁.1 v₁.1).1
  have hv₁_cl : v₁.1 ∈ closure P.carrier := (hface₁.symm ▸ right_mem_segment ℝ u₁.1 v₁.1).1
  have hu₁_nn : 0 ≤ inner ℝ (u₁.1 - uk.1) nk := inner_nonneg_of_mem_closure P hnk_pos hu₁_cl
  have hv₁_nn : 0 ≤ inner ℝ (v₁.1 - uk.1) nk := inner_nonneg_of_mem_closure P hnk_pos hv₁_cl
  have hcomb₁ : p - uk.1 = a₁ • (u₁.1 - uk.1) + b₁ • (v₁.1 - uk.1) := by
    rw [← hp_eq, show a₁ = 1 - b₁ by linarith]; module
  rw [hcomb₁, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hp_zero
  have hu₁_zero : inner ℝ (u₁.1 - uk.1) nk = 0 := by nlinarith
  have hv₁_zero : inner ℝ (v₁.1 - uk.1) nk = 0 := by nlinarith
  have hu₁_trk : u₁.1 ∈ (P.sideLine k).diskTrace :=
    (sideLine_diskTrace_iff_inner_zero P k hukvk hfacek hnk_norm hnk_orth u₁.2).mpr hu₁_zero
  have hv₁_trk : v₁.1 ∈ (P.sideLine k).diskTrace :=
    (sideLine_diskTrace_iff_inner_zero P k hukvk hfacek hnk_norm hnk_orth v₁.2).mpr hv₁_zero
  have hu₁_tri : u₁.1 ∈ (P.sideLine i).diskTrace := (hface₁.symm ▸ left_mem_segment ℝ u₁.1 v₁.1).2
  have hv₁_tri : v₁.1 ∈ (P.sideLine i).diskTrace := (hface₁.symm ▸ right_mem_segment ℝ u₁.1 v₁.1).2
  have hki_img : (P.sideLine k).image = (P.sideLine i).image := by
    by_contra hne
    have hsub := euclideanCurveSystem.inter_diskTrace_subsingleton_of_image_ne
      (P.sideLine_represents k) (P.sideLine_represents i) hne
    exact hu₁v₁ (Subtype.ext (hsub ⟨hu₁_trk, hu₁_tri⟩ ⟨hv₁_trk, hv₁_tri⟩))
  have hq_trk : q ∈ (P.sideLine k).diskTrace :=
    (sideLine_diskTrace_iff_inner_zero P k hukvk hfacek hnk_norm hnk_orth
      (P.closure_subset_disk hq_cl)).mpr hq_zero
  have hq_tri : q ∈ (P.sideLine i).diskTrace :=
    ProperDiskCurve.diskTrace_eq_of_image_eq hki_img ▸ hq_trk
  have hq_zero₁ : inner ℝ (q - u₁.1) n₁ = 0 :=
    (sideLine_diskTrace_iff_inner_zero P i hu₁v₁ hface₁ hn₁_norm hn₁_orth
      (P.closure_subset_disk hq_cl)).mp hq_tri
  linarith

private lemma exists_line_between_sides (P : ConvexPolygonInDisk euclideanCurveSystem)
    (W : WeightedBoundarySet P)
    {i j : Fin P.numSides} (hij : (P.sideLine i).diskTrace ≠ (P.sideLine j).diskTrace)
    {u₁ v₁ u₂ v₂ : DiskPt} (hu₁v₁ : u₁ ≠ v₁) (hu₂v₂ : u₂ ≠ v₂)
    (hface₁ : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u₁.1 v₁.1)
    (hface₂ : closure P.carrier ∩ (P.sideLine j).diskTrace = segment ℝ u₂.1 v₂.1)
    {n₁ n₂ : ℂ} (hn₁_norm : ‖n₁‖ = 1) (hn₁_orth : inner ℝ (sideUnitDir u₁ v₁) n₁ = 0)
    (hn₁_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u₁.1) n₁)
    (hn₂_norm : ‖n₂‖ = 1) (hn₂_orth : inner ℝ (sideUnitDir u₂ v₂) n₂ = 0)
    (hn₂_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u₂.1) n₂)
    {p q : ℂ} (hp : p ∈ openSegment ℝ u₁.1 v₁.1) (hq : q ∈ openSegment ℝ u₂.1 v₂.1) :
    ∃ γ : ℝ → PolyPoint P W,
      Metric.IsIsometricLine γ ∧
      (fun t ↦ (γ t).val) '' univ = openSegment ℝ p q ∧
      Tendsto (fun t ↦ (γ t).val) atBot (𝓝 p) ∧
      Tendsto (fun t ↦ (γ t).val) atTop (𝓝 q) := by
  have hp_pair := hface₁.symm ▸ openSegment_subset_segment ℝ u₁.1 v₁.1 hp
  have hq_pair := hface₂.symm ▸ openSegment_subset_segment ℝ u₂.1 v₂.1 hq
  have hp_fr : p ∈ frontier P.carrier := by
    rw [frontier, P.isOpen.interior_eq]
    exact ⟨hp_pair.1, disjoint_left.mp (P.sideLine_disjoint_carrier i)
      (ProperDiskCurve.mem_image_of_mem_diskTrace hp_pair.2)⟩
  have hq_fr : q ∈ frontier P.carrier := by
    rw [frontier, P.isOpen.interior_eq]
    exact ⟨hq_pair.1, disjoint_left.mp (P.sideLine_disjoint_carrier j)
      (ProperDiskCurve.mem_image_of_mem_diskTrace hq_pair.2)⟩
  have hp_zero₁ : inner ℝ (p - u₁.1) n₁ = 0 :=
    (sideLine_diskTrace_iff_inner_zero P i hu₁v₁ hface₁ hn₁_norm hn₁_orth
      (P.closure_subset_disk hp_pair.1)).mp hp_pair.2
  have hq_zero₂ : inner ℝ (q - u₂.1) n₂ = 0 :=
    (sideLine_diskTrace_iff_inner_zero P j hu₂v₂ hface₂ hn₂_norm hn₂_orth
      (P.closure_subset_disk hq_pair.1)).mp hq_pair.2
  have hq_pos₁ : 0 < inner ℝ (q - u₁.1) n₁ :=
    inner_pos_of_mem_openSegment_other_side P hij.symm hu₂v₂ hu₁v₁ hface₂ hface₁
      hn₁_norm hn₁_orth hn₁_pos hq
  have hp_pos₂ : 0 < inner ℝ (p - u₂.1) n₂ :=
    inner_pos_of_mem_openSegment_other_side P hij hu₁v₁ hu₂v₂ hface₁ hface₂
      hn₂_norm hn₂_orth hn₂_pos hp
  have hpq : p ≠ q := fun h ↦ by rw [h] at hp_zero₁; linarith
  have hsub : openSegment ℝ p q ⊆ P.carrier :=
    openSegment_between_sides_subset_carrier P hij hu₁v₁ hu₂v₂ hface₁ hface₂
      hn₁_norm hn₁_orth hn₁_pos hp hq
  let pPt : DiskPt := ⟨p, P.mem_disk_of_mem_closure (frontier_subset_closure hp_fr)⟩
  let qPt : DiskPt := ⟨q, P.mem_disk_of_mem_closure (frontier_subset_closure hq_fr)⟩
  have hpq' : pPt ≠ qPt := fun h ↦ hpq (congrArg Subtype.val h)
  set c := euclideanCurveSystem.curveThrough hpq'
  have hp_tr : p ∈ c.diskTrace :=
    ⟨euclideanCurveSystem.left_mem_curveThrough hpq', pPt.2⟩
  have hq_tr : q ∈ c.diskTrace :=
    ⟨euclideanCurveSystem.right_mem_curveThrough hpq', qPt.2⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hdet_iff⟩ :=
    euclidean_chord_endpoints_coords (euclideanCurveSystem.curveThrough_represents hpq')
      hpq' hp_tr hq_tr
  have htrace_eq : c.diskTrace ∩ P.carrier = openSegment ℝ p q := by
    ext z
    constructor
    · rintro ⟨hz_tr, hz_P⟩
      have hdet0 : det2 (sideUnitDir pPt qPt) (z - p) = 0 :=
        (hdet_iff z (P.subset_disk hz_P)).mp hz_tr
      have he := norm_sideUnitDir hpq'
      have hsub_eq : z - p = inner ℝ (z - p) (sideUnitDir pPt qPt) • sideUnitDir pPt qPt := by
        let e := sideUnitDir pPt qPt
        let n := Complex.I * e
        have hn : ‖n‖ = 1 := by dsimp only [n]; rw [norm_mul, Complex.norm_I, he, one_mul]
        have horth : inner ℝ e n = 0 := by
          dsimp only [n]; rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
        have hdec := (orth_decomp he hn horth).2.2 (z - p)
        have hinn : inner ℝ (z - p) n = 0 := by
          have : inner ℝ (z - p) n = det2 e (z - p) := by
            dsimp only [n]; rw [Complex.inner, det2_eq_re_im, Complex.mul_re, Complex.conj_re,
              Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
          rw [this, hdet0]
        rw [hinn, zero_smul, add_zero] at hdec
        exact hdec
      set t : ℝ := inner ℝ (z - p) (sideUnitDir pPt qPt) / ‖q - p‖
      have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
      have hz_eq : z = (1 - t) • p + t • q := by
        have h1 : t • (q - p) = z - p := by
          have hdir : q - p = ‖q - p‖ • sideUnitDir pPt qPt := sub_eq_norm_smul_sideUnitDir hpq'
          calc t • (q - p) = t • (‖q - p‖ • sideUnitDir pPt qPt) := congrArg (t • ·) hdir
            _ = (t * ‖q - p‖) • sideUnitDir pPt qPt := by rw [smul_smul]
            _ = inner ℝ (z - p) (sideUnitDir pPt qPt) • sideUnitDir pPt qPt := by
              dsimp only [t]; rw [div_mul_cancel₀ _ hqp_pos.ne']
            _ = z - p := hsub_eq.symm
        calc z = p + (z - p) := by abel
          _ = p + t • (q - p) := by rw [h1]
          _ = (1 - t) • p + t • q := by module
      have ht0 : 0 < t := by
        have hz1 : 0 < inner ℝ (z - u₁.1) n₁ := hn₁_pos z hz_P
        have heq1 : z - u₁.1 = (1 - t) • (p - u₁.1) + t • (q - u₁.1) := by rw [hz_eq]; module
        rw [heq1, inner_add_left, real_inner_smul_left, real_inner_smul_left, hp_zero₁,
          mul_zero, zero_add] at hz1
        exact pos_of_mul_pos_left hz1 hq_pos₁.le
      have ht1 : t < 1 := by
        have hz2 : 0 < inner ℝ (z - u₂.1) n₂ := hn₂_pos z hz_P
        have heq2 : z - u₂.1 = (1 - t) • (p - u₂.1) + t • (q - u₂.1) := by rw [hz_eq]; module
        rw [heq2, inner_add_left, real_inner_smul_left, real_inner_smul_left, hq_zero₂,
          mul_zero, add_zero] at hz2
        have h1t : 0 < 1 - t := pos_of_mul_pos_left hz2 hp_pos₂.le
        linarith
      exact ⟨1 - t, t, sub_pos.mpr ht1, ht0, sub_add_cancel 1 t, hz_eq.symm⟩
    · intro hz
      have hz_P : z ∈ P.carrier := hsub hz
      refine ⟨?_, hz_P⟩
      obtain ⟨a, b, _, _, hab, rfl⟩ := hz
      refine (hdet_iff _ (P.subset_disk hz_P)).mpr ?_
      have h1 : a • p + b • q - p = b • (q - p) := by rw [show a = 1 - b by linarith]; module
      rw [h1, sub_eq_norm_smul_sideUnitDir hpq', smul_smul, det2_smul_right, det2_self, mul_zero]
  have hne : (c.diskTrace ∩ P.carrier).Nonempty := by
    rw [htrace_eq]
    exact ⟨(1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q,
      1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨γ, hγ_line, hγ_img, hγ_bot, hγ_top⟩ :=
    exists_isIsometricLine_between_frontier (W := W) hp_fr hq_fr hpq hne
  exact ⟨γ, hγ_line, htrace_eq ▸ hγ_img, hγ_bot, hγ_top⟩

/-! ### 5. Comparing Asymptotic Lines and Proof of Theorem `\ref{nonisometric}` -/

private lemma tendsto_param_atBot_of_tendsto_val {P : ConvexPolygonInDisk euclideanCurveSystem}
    {W : WeightedBoundarySet P} {γ : ℝ → PolyPoint P W} (hγ : Metric.IsIsometricLine γ)
    {p q : ℂ} (hp_fr : p ∈ frontier P.carrier) (hpq : p ≠ q)
    (hγ_top : Tendsto (fun t ↦ (γ t).val) atTop (𝓝 q))
    {t : ℕ → ℝ} (ht : Tendsto (fun n ↦ (γ (t n)).val) atTop (𝓝 p)) :
    Tendsto t atTop atBot := by
  have hp_notP : p ∉ P.carrier := by
    rw [frontier, P.isOpen.interior_eq] at hp_fr; exact hp_fr.2
  have hγ_cont : Continuous (fun s ↦ (γ s).val) :=
    (continuous_subtype_val.comp ((polyPointHomeomorph P W).continuous.comp
      (isIsometricLine_continuous hγ))).congr fun s ↦ by
        simp [polyPointHomeomorph_apply]
  have hr : 0 < ‖p - q‖ / 2 := by
    have : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    linarith
  obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp hγ_top) (‖p - q‖ / 2) hr
  rw [tendsto_atBot]
  intro A
  set B' := max A B
  have hcomp : IsCompact (Icc A B') := isCompact_Icc
  have hne : (Icc A B').Nonempty := ⟨A, left_mem_Icc.mpr (le_max_left A B)⟩
  obtain ⟨s₀, _, hs₀_min⟩ :=
    hcomp.exists_isMinOn hne (hγ_cont.sub continuous_const).norm.continuousOn
  have hm_pos : 0 < ‖(γ s₀).val - p‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hp_notP (h ▸ (γ s₀).mem))
  set ε := min (‖p - q‖ / 2) ‖(γ s₀).val - p‖
  have hε : 0 < ε := lt_min hr hm_pos
  filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht) ε hε)] with n hn
  by_contra hgt
  push Not at hgt
  rw [dist_eq_norm] at hn
  rcases le_total (t n) B' with hle | hge
  · have hmin : ‖(γ s₀).val - p‖ ≤ ‖(γ (t n)).val - p‖ := hs₀_min ⟨hgt.le, hle⟩
    linarith [min_le_right (‖p - q‖ / 2) ‖(γ s₀).val - p‖]
  · have hq_lt : ‖(γ (t n)).val - q‖ < ‖p - q‖ / 2 := by
      simpa only [dist_eq_norm] using hB (t n) (le_trans (le_max_right A B) hge)
    have hp_lt : ‖(γ (t n)).val - p‖ < ‖p - q‖ / 2 :=
      lt_of_lt_of_le hn (min_le_left _ _)
    have htri : ‖p - q‖ ≤ ‖(γ (t n)).val - p‖ + ‖(γ (t n)).val - q‖ := by
      calc ‖p - q‖ = ‖(p - (γ (t n)).val) + ((γ (t n)).val - q)‖ := by abel_nf
        _ ≤ ‖p - (γ (t n)).val‖ + ‖(γ (t n)).val - q‖ := norm_add_le _ _
        _ = ‖(γ (t n)).val - p‖ + ‖(γ (t n)).val - q‖ := by rw [norm_sub_rev]
    linarith

private lemma exists_same_height_pair_on_lines
    (P : ConvexPolygonInDisk euclideanCurveSystem) (W : WeightedBoundarySet P)
    (i : Fin P.numSides) {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {n_in : ℂ} (hn_norm : ‖n_in‖ = 1) (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0)
    {p₁ p₂ q₁ q₂ : ℂ} (hp₁ : p₁ ∈ openSegment ℝ u.1 v.1) (hp₂ : p₂ ∈ openSegment ℝ u.1 v.1)
    (hq₁_pos : 0 < inner ℝ (q₁ - u.1) n_in) (hq₂_pos : 0 < inner ℝ (q₂ - u.1) n_in)
    {γ₁ γ₂ : ℝ → PolyPoint P W}
    (hγ₁_line : Metric.IsIsometricLine γ₁) (hγ₂_line : Metric.IsIsometricLine γ₂)
    (hγ₁_img : (fun t ↦ (γ₁ t).val) '' univ = openSegment ℝ p₁ q₁)
    (hγ₂_img : (fun t ↦ (γ₂ t).val) '' univ = openSegment ℝ p₂ q₂)
    (hγ₁_top : Tendsto (fun t ↦ (γ₁ t).val) atTop (𝓝 q₁))
    (hγ₂_top : Tendsto (fun t ↦ (γ₂ t).val) atTop (𝓝 q₂)) :
    ∃ t₁ t₂ : ℕ → ℝ,
      Tendsto t₁ atTop atBot ∧
      Tendsto t₂ atTop atBot ∧
      (∀ n, inner ℝ ((γ₁ (t₁ n)).val - u.1) n_in = inner ℝ ((γ₂ (t₂ n)).val - u.1) n_in) ∧
      Tendsto (fun n ↦ (γ₁ (t₁ n)).val) atTop (𝓝 p₁) ∧
      Tendsto (fun n ↦ (γ₂ (t₂ n)).val) atTop (𝓝 p₂) := by
  have hp₁_pair := hface.symm ▸ openSegment_subset_segment ℝ u.1 v.1 hp₁
  have hp₂_pair := hface.symm ▸ openSegment_subset_segment ℝ u.1 v.1 hp₂
  have hp₁_fr : p₁ ∈ frontier P.carrier := by
    rw [frontier, P.isOpen.interior_eq]
    exact ⟨hp₁_pair.1, disjoint_left.mp (P.sideLine_disjoint_carrier i)
      (ProperDiskCurve.mem_image_of_mem_diskTrace hp₁_pair.2)⟩
  have hp₂_fr : p₂ ∈ frontier P.carrier := by
    rw [frontier, P.isOpen.interior_eq]
    exact ⟨hp₂_pair.1, disjoint_left.mp (P.sideLine_disjoint_carrier i)
      (ProperDiskCurve.mem_image_of_mem_diskTrace hp₂_pair.2)⟩
  have hp₁_zero : inner ℝ (p₁ - u.1) n_in = 0 :=
    (sideLine_diskTrace_iff_inner_zero P i huv hface hn_norm hn_orth
      (P.closure_subset_disk hp₁_pair.1)).mp hp₁_pair.2
  have hp₂_zero : inner ℝ (p₂ - u.1) n_in = 0 :=
    (sideLine_diskTrace_iff_inner_zero P i huv hface hn_norm hn_orth
      (P.closure_subset_disk hp₂_pair.1)).mp hp₂_pair.2
  have hpq₁ : p₁ ≠ q₁ := fun h ↦ by rw [h] at hp₁_zero; linarith
  have hpq₂ : p₂ ≠ q₂ := fun h ↦ by rw [h] at hp₂_zero; linarith
  set H₁ := inner ℝ (q₁ - u.1) n_in
  set H₂ := inner ℝ (q₂ - u.1) n_in
  set H := min H₁ H₂
  have hH : 0 < H := lt_min hq₁_pos hq₂_pos
  let h : ℕ → ℝ := fun n ↦ H / (n + 2 : ℝ)
  let lam₁ : ℕ → ℝ := fun n ↦ h n / H₁
  let lam₂ : ℕ → ℝ := fun n ↦ h n / H₂
  have hlam₁_mem : ∀ n, lam₁ n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨div_pos (div_pos hH (by positivity)) hq₁_pos, ?_⟩
    rw [div_lt_one hq₁_pos]
    calc H / (n + 2 : ℝ) < H / 1 := div_lt_div_of_pos_left hH zero_lt_one (by linarith)
      _ = H := div_one H
      _ ≤ H₁ := min_le_left _ _
  have hlam₂_mem : ∀ n, lam₂ n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨div_pos (div_pos hH (by positivity)) hq₂_pos, ?_⟩
    rw [div_lt_one hq₂_pos]
    calc H / (n + 2 : ℝ) < H / 1 := div_lt_div_of_pos_left hH zero_lt_one (by linarith)
      _ = H := div_one H
      _ ≤ H₂ := min_le_right _ _
  have hex₁ : ∀ n, ∃ t : ℝ, (γ₁ t).val = (1 - lam₁ n) • p₁ + lam₁ n • q₁ := fun n ↦ by
    have hmem : (1 - lam₁ n) • p₁ + lam₁ n • q₁ ∈ openSegment ℝ p₁ q₁ :=
      ⟨1 - lam₁ n, lam₁ n, sub_pos.mpr (hlam₁_mem n).2, (hlam₁_mem n).1, sub_add_cancel 1 _, rfl⟩
    rw [← hγ₁_img] at hmem
    obtain ⟨t, _, ht⟩ := hmem
    exact ⟨t, ht⟩
  have hex₂ : ∀ n, ∃ t : ℝ, (γ₂ t).val = (1 - lam₂ n) • p₂ + lam₂ n • q₂ := fun n ↦ by
    have hmem : (1 - lam₂ n) • p₂ + lam₂ n • q₂ ∈ openSegment ℝ p₂ q₂ :=
      ⟨1 - lam₂ n, lam₂ n, sub_pos.mpr (hlam₂_mem n).2, (hlam₂_mem n).1, sub_add_cancel 1 _, rfl⟩
    rw [← hγ₂_img] at hmem
    obtain ⟨t, _, ht⟩ := hmem
    exact ⟨t, ht⟩
  choose t₁ ht₁ using hex₁
  choose t₂ ht₂ using hex₂
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlam₁_zero : Tendsto lam₁ atTop (𝓝 0) := by
    simpa [lam₁] using hh_zero.div_const H₁
  have hlam₂_zero : Tendsto lam₂ atTop (𝓝 0) := by
    simpa [lam₂] using hh_zero.div_const H₂
  have hval₁_lim : Tendsto (fun n ↦ (γ₁ (t₁ n)).val) atTop (𝓝 p₁) := by
    have h1 : Tendsto (fun n ↦ (1 - lam₁ n) • p₁ + lam₁ n • q₁) atTop
        (𝓝 ((1 - (0 : ℝ)) • p₁ + (0 : ℝ) • q₁)) :=
      ((tendsto_const_nhds.sub hlam₁_zero).smul tendsto_const_nhds).add
        (hlam₁_zero.smul tendsto_const_nhds)
    simpa using h1.congr fun n ↦ (ht₁ n).symm
  have hval₂_lim : Tendsto (fun n ↦ (γ₂ (t₂ n)).val) atTop (𝓝 p₂) := by
    have h2 : Tendsto (fun n ↦ (1 - lam₂ n) • p₂ + lam₂ n • q₂) atTop
        (𝓝 ((1 - (0 : ℝ)) • p₂ + (0 : ℝ) • q₂)) :=
      ((tendsto_const_nhds.sub hlam₂_zero).smul tendsto_const_nhds).add
        (hlam₂_zero.smul tendsto_const_nhds)
    simpa using h2.congr fun n ↦ (ht₂ n).symm
  have hsame : ∀ n, inner ℝ ((γ₁ (t₁ n)).val - u.1) n_in =
      inner ℝ ((γ₂ (t₂ n)).val - u.1) n_in := fun n ↦ by
    rw [ht₁ n, ht₂ n,
      show (1 - lam₁ n) • p₁ + lam₁ n • q₁ - u.1 =
        (1 - lam₁ n) • (p₁ - u.1) + lam₁ n • (q₁ - u.1) by module,
      show (1 - lam₂ n) • p₂ + lam₂ n • q₂ - u.1 =
        (1 - lam₂ n) • (p₂ - u.1) + lam₂ n • (q₂ - u.1) by module,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hp₁_zero, hp₂_zero,
      mul_zero, mul_zero, zero_add, zero_add]
    dsimp only [lam₁, lam₂]
    rw [div_mul_cancel₀ _ hq₁_pos.ne', div_mul_cancel₀ _ hq₂_pos.ne']
  refine ⟨t₁, t₂,
    tendsto_param_atBot_of_tendsto_val hγ₁_line hp₁_fr hpq₁ hγ₁_top hval₁_lim,
    tendsto_param_atBot_of_tendsto_val hγ₂_line hp₂_fr hpq₂ hγ₂_top hval₂_lim,
    hsame, hval₁_lim, hval₂_lim⟩

private lemma hilbert_endpoints_eq_of_same_side_limit
    (P : ConvexPolygonInDisk euclideanCurveSystem) (W : WeightedBoundarySet P)
    (U : BoundedOpenConvexDomain) (F : PolyPoint P W ≃ᵢ HilbertPoint U)
    (i : Fin P.numSides) {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {n_in : ℂ} (hn_norm : ‖n_in‖ = 1) (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0)
    (hn_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u.1) n_in)
    {p q₁ q₂ : ℂ} (hp : p ∈ openSegment ℝ u.1 v.1)
    (hq₁_pos : 0 < inner ℝ (q₁ - u.1) n_in) (hq₂_pos : 0 < inner ℝ (q₂ - u.1) n_in)
    {γ₁ γ₂ : ℝ → PolyPoint P W}
    (hγ₁_line : Metric.IsIsometricLine γ₁) (hγ₂_line : Metric.IsIsometricLine γ₂)
    (hγ₁_img : (fun t ↦ (γ₁ t).val) '' univ = openSegment ℝ p q₁)
    (hγ₂_img : (fun t ↦ (γ₂ t).val) '' univ = openSegment ℝ p q₂)
    (hγ₁_top : Tendsto (fun t ↦ (γ₁ t).val) atTop (𝓝 q₁))
    (hγ₂_top : Tendsto (fun t ↦ (γ₂ t).val) atTop (𝓝 q₂))
    {a₁ a₂ : ℂ}
    (hF₁_bot : Tendsto (fun t ↦ (F (γ₁ t)).val) atBot (𝓝 a₁))
    (hF₂_bot : Tendsto (fun t ↦ (F (γ₂ t)).val) atBot (𝓝 a₂)) : a₁ = a₂ := by
  obtain ⟨t₁, t₂, ht₁_bot, ht₂_bot, hsame, hval₁_lim, hval₂_lim⟩ :=
    exists_same_height_pair_on_lines P W i huv hface hn_norm hn_orth hp hp hq₁_pos hq₂_pos
      hγ₁_line hγ₂_line hγ₁_img hγ₂_img hγ₁_top hγ₂_top
  have hp_cl : p ∈ closure P.carrier := (hface.symm ▸ openSegment_subset_segment ℝ u.1 v.1 hp).1
  let pPt : DiskPt := ⟨p, P.closure_subset_disk hp_cl⟩
  have hdist0 : Tendsto (fun n ↦ dist (γ₁ (t₁ n)) (γ₂ (t₂ n))) atTop (𝓝 0) :=
    tendsto_polyDist_zero_of_same_height_same_limit P W i huv hface hn_norm hn_orth hn_pos
      (x_inf := pPt) hp hsame hval₁_lim hval₂_lim
  have hdistF0 : Tendsto (fun n ↦ dist (F (γ₁ (t₁ n))) (F (γ₂ (t₂ n)))) atTop (𝓝 0) := by
    simpa only [F.dist_eq] using hdist0
  exact eq_of_tendsto_hilbertDist_zero U (hF₁_bot.comp ht₁_bot) (hF₂_bot.comp ht₂_bot) hdistF0

private lemma segment_subset_frontier_of_distinct_side_limits
    (P : ConvexPolygonInDisk euclideanCurveSystem) (W : WeightedBoundarySet P)
    (U : BoundedOpenConvexDomain) (F : PolyPoint P W ≃ᵢ HilbertPoint U)
    (i : Fin P.numSides) {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {n_in : ℂ} (hn_norm : ‖n_in‖ = 1) (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0)
    (hn_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u.1) n_in)
    {p₁ p₂ q₁ q₂ : ℂ} (hp₁ : p₁ ∈ openSegment ℝ u.1 v.1) (hp₂ : p₂ ∈ openSegment ℝ u.1 v.1)
    (hq₁_pos : 0 < inner ℝ (q₁ - u.1) n_in) (hq₂_pos : 0 < inner ℝ (q₂ - u.1) n_in)
    {γ₁ γ₂ : ℝ → PolyPoint P W}
    (hγ₁_line : Metric.IsIsometricLine γ₁) (hγ₂_line : Metric.IsIsometricLine γ₂)
    (hγ₁_img : (fun t ↦ (γ₁ t).val) '' univ = openSegment ℝ p₁ q₁)
    (hγ₂_img : (fun t ↦ (γ₂ t).val) '' univ = openSegment ℝ p₂ q₂)
    (hγ₁_top : Tendsto (fun t ↦ (γ₁ t).val) atTop (𝓝 q₁))
    (hγ₂_top : Tendsto (fun t ↦ (γ₂ t).val) atTop (𝓝 q₂))
    {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ frontier U.carrier) (ha₂ : a₂ ∈ frontier U.carrier) (ha₁₂ : a₁ ≠ a₂)
    (hF₁_bot : Tendsto (fun t ↦ (F (γ₁ t)).val) atBot (𝓝 a₁))
    (hF₂_bot : Tendsto (fun t ↦ (F (γ₂ t)).val) atBot (𝓝 a₂)) :
    segment ℝ a₁ a₂ ⊆ frontier U.carrier := by
  obtain ⟨t₁, t₂, ht₁_bot, ht₂_bot, hsame, hval₁_lim, hval₂_lim⟩ :=
    exists_same_height_pair_on_lines P W i huv hface hn_norm hn_orth hp₁ hp₂ hq₁_pos hq₂_pos
      hγ₁_line hγ₂_line hγ₁_img hγ₂_img hγ₁_top hγ₂_top
  obtain ⟨r₁, hr₁, hp₁_eq⟩ := (mem_openSegment_coords huv).mp hp₁
  obtain ⟨r₂, hr₂, hp₂_eq⟩ := (mem_openSegment_coords huv).mp hp₂
  have hL : 0 < ‖v.1 - u.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv.symm))
  have hs₁_eq : inner ℝ (p₁ - u.1) (sideUnitDir u v) = r₁ * ‖v.1 - u.1‖ := by
    rw [hp₁_eq, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_sideUnitDir huv, one_pow, mul_one]
  have hs₂_eq : inner ℝ (p₂ - u.1) (sideUnitDir u v) = r₂ * ‖v.1 - u.1‖ := by
    rw [hp₂_eq, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_sideUnitDir huv, one_pow, mul_one]
  set s₁ := inner ℝ (p₁ - u.1) (sideUnitDir u v)
  set s₂ := inner ℝ (p₂ - u.1) (sideUnitDir u v)
  have hs₁_ioo : 0 < s₁ ∧ s₁ < ‖v.1 - u.1‖ := by
    rw [show s₁ = r₁ * ‖v.1 - u.1‖ from hs₁_eq]
    exact ⟨mul_pos hr₁.1 hL, by nlinarith [hr₁.2]⟩
  have hs₂_ioo : 0 < s₂ ∧ s₂ < ‖v.1 - u.1‖ := by
    rw [show s₂ = r₂ * ‖v.1 - u.1‖ from hs₂_eq]
    exact ⟨mul_pos hr₂.1 hL, by nlinarith [hr₂.2]⟩
  set M := min (min s₁ (‖v.1 - u.1‖ - s₁)) (min s₂ (‖v.1 - u.1‖ - s₂))
  have hM : 0 < M :=
    lt_min (lt_min hs₁_ioo.1 (sub_pos.mpr hs₁_ioo.2))
      (lt_min hs₂_ioo.1 (sub_pos.mpr hs₂_ioo.2))
  set δ := M / 2
  have hδ : 0 < δ := half_pos hM
  have hs₁_lim : Tendsto (fun n ↦ inner ℝ ((γ₁ (t₁ n)).val - u.1) (sideUnitDir u v))
      atTop (𝓝 s₁) := ((hval₁_lim.sub tendsto_const_nhds).inner tendsto_const_nhds)
  have hs₂_lim : Tendsto (fun n ↦ inner ℝ ((γ₂ (t₂ n)).val - u.1) (sideUnitDir u v))
      atTop (𝓝 s₂) := ((hval₂_lim.sub tendsto_const_nhds).inner tendsto_const_nhds)
  have hev₁ : ∀ᶠ n in atTop, inner ℝ ((γ₁ (t₁ n)).val - u.1) (sideUnitDir u v) ∈
      Icc δ (‖v.1 - u.1‖ - δ) := by
    have h1 : δ < s₁ := by
      have hle : M ≤ s₁ := le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp only [δ]; linarith
    have h2 : s₁ < ‖v.1 - u.1‖ - δ := by
      have hle : M ≤ ‖v.1 - u.1‖ - s₁ := le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp only [δ]; linarith
    filter_upwards [(tendsto_order.mp hs₁_lim).1 δ h1,
      (tendsto_order.mp hs₁_lim).2 (‖v.1 - u.1‖ - δ) h2] with n ha hb
    exact ⟨ha.le, hb.le⟩
  have hev₂ : ∀ᶠ n in atTop, inner ℝ ((γ₂ (t₂ n)).val - u.1) (sideUnitDir u v) ∈
      Icc δ (‖v.1 - u.1‖ - δ) := by
    have h1 : δ < s₂ := by
      have hle : M ≤ s₂ := le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [δ]; linarith
    have h2 : s₂ < ‖v.1 - u.1‖ - δ := by
      have hle : M ≤ ‖v.1 - u.1‖ - s₂ := le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp only [δ]; linarith
    filter_upwards [(tendsto_order.mp hs₂_lim).1 δ h1,
      (tendsto_order.mp hs₂_lim).2 (‖v.1 - u.1‖ - δ) h2] with n ha hb
    exact ⟨ha.le, hb.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev₁.and hev₂)
  have hp₁_zero : inner ℝ (p₁ - u.1) n_in = 0 := by
    rw [hp₁_eq, add_sub_cancel_left, real_inner_smul_left, hn_orth, mul_zero]
  have hh_lim : Tendsto (fun n ↦ inner ℝ ((γ₁ (t₁ (n + N))).val - u.1) n_in) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ inner ℝ ((γ₁ (t₁ (n + N))).val - u.1) n_in) atTop
        (𝓝 (inner ℝ (p₁ - u.1) n_in)) :=
      ((hval₁_lim.comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds).inner tendsto_const_nhds
    rwa [hp₁_zero] at h0
  obtain ⟨C, hC⟩ := polyDist_bounded_of_same_height P W i huv hface hn_norm hn_orth hn_pos hδ
    (x := fun n ↦ γ₁ (t₁ (n + N))) (y := fun n ↦ γ₂ (t₂ (n + N)))
    (fun n ↦ hsame (n + N)) hh_lim
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).1)
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2)
  rcases openSegment_subset_or_subset_frontier_of_mem_frontier U ha₁ ha₂ with hopen | hseg
  · exfalso
    have hinf := tendsto_hilbertDist_chord_atTop_of_interior U ha₂ ha₁₂ hopen
      ((hF₁_bot.comp ht₁_bot).comp (tendsto_add_atTop_nat N))
      ((hF₂_bot.comp ht₂_bot).comp (tendsto_add_atTop_nat N))
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hinf (C + 1)).exists
    have hle : hilbertDist U (F (γ₁ (t₁ (n + N)))) (F (γ₂ (t₂ (n + N)))) ≤ C := by
      rw [← dist_eq_hilbertDist, F.dist_eq]; exact hC n
    linarith
  · exact hseg

private lemma not_collinear_of_boundary_segment_and_chord (U : BoundedOpenConvexDomain)
    {a₁ a₂ b₂ b₃ : ℂ} (ha₁ : a₁ ∈ frontier U.carrier) (ha₂ : a₂ ∈ frontier U.carrier)
    (ha₁₂ : a₁ ≠ a₂) (hseg₁ : segment ℝ a₁ a₂ ⊆ frontier U.carrier)
    (hchord : openSegment ℝ a₂ b₂ ⊆ U.carrier) :
    ¬ Collinear ℝ ({a₁, a₂, b₂, b₃} : Set ℂ) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, d, hd⟩ := hcol
  obtain ⟨t₁, ht₁⟩ := hd a₁ (by simp)
  obtain ⟨t₂, ht₂⟩ := hd a₂ (by simp)
  obtain ⟨tb, htb⟩ := hd b₂ (by simp)
  have ht₁₂ : t₁ ≠ t₂ := fun h ↦ ha₁₂ (by rw [ht₁, ht₂, h])
  set m : ℂ := (1 / 2 : ℝ) • a₂ + (1 / 2 : ℝ) • b₂
  have hmU : m ∈ U.carrier := hchord ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  set s : ℝ := (((t₂ + tb) / 2) - t₁) / (t₂ - t₁)
  have hm_eq : m = a₁ + s • (a₂ - a₁) := by
    have ha₂₁ : a₂ - a₁ = (t₂ - t₁) • d := by
      rw [ht₂, ht₁, vadd_eq_add, vadd_eq_add, sub_smul]; abel
    have hma₁ : m - a₁ = ((t₂ + tb) / 2 - t₁) • d := by
      dsimp only [m]; rw [ht₁, ht₂, htb, vadd_eq_add, vadd_eq_add, vadd_eq_add]
      module
    rw [ha₂₁, smul_smul, show s * (t₂ - t₁) = (t₂ + tb) / 2 - t₁ by
      dsimp only [s]; field_simp [sub_ne_zero.mpr ht₁₂.symm]]
    exact eq_add_of_sub_eq' hma₁
  rcases lt_or_ge s 0 with hs0 | hs0
  · have ha₁_comb : (1 - (-s) / (1 - s)) • m + ((-s) / (1 - s)) • a₂ = a₁ := by
      rw [hm_eq]
      have h1 : 1 - (-s) / (1 - s) = 1 / (1 - s) := by field_simp [show 1 - s ≠ 0 by linarith]; ring
      have h2 : (1 - (-s) / (1 - s)) * s + (-s) / (1 - s) = 0 := by
        field_simp [show 1 - s ≠ 0 by linarith]; ring
      calc (1 - (-s) / (1 - s)) • (a₁ + s • (a₂ - a₁)) + ((-s) / (1 - s)) • a₂
          = ((1 - (-s) / (1 - s)) + (-s) / (1 - s)) • a₁ +
            ((1 - (-s) / (1 - s)) * s + (-s) / (1 - s)) • (a₂ - a₁) := by module
        _ = a₁ := by rw [sub_add_cancel, h2, one_smul, zero_smul, add_zero]
    have ha₁U : a₁ ∈ U.carrier := by
      rw [← ha₁_comb]
      exact U.mem_of_mem_of_mem_closure hmU (frontier_subset_closure ha₂)
        (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
    rw [U.frontier_eq] at ha₁; exact ha₁.2 ha₁U
  · rcases le_or_gt s 1 with hs1 | hs1
    · have hm_seg : m ∈ segment ℝ a₁ a₂ :=
        ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, sub_add_cancel 1 s, by rw [hm_eq]; module⟩
      have hm_fr := hseg₁ hm_seg
      rw [U.frontier_eq] at hm_fr; exact hm_fr.2 hmU
    · have ha₂_comb : (1 - (1 - 1 / s)) • m + (1 - 1 / s) • a₁ = a₂ := by
        rw [hm_eq]
        have h1 : (1 - (1 - 1 / s)) * s = 1 := by field_simp [show s ≠ 0 by linarith]; ring
        calc (1 - (1 - 1 / s)) • (a₁ + s • (a₂ - a₁)) + (1 - 1 / s) • a₁
            = a₁ + ((1 - (1 - 1 / s)) * s) • (a₂ - a₁) := by module
          _ = a₂ := by rw [h1, one_smul]; abel
      have ha₂U : a₂ ∈ U.carrier := by
        rw [← ha₂_comb]
        exact U.mem_of_mem_of_mem_closure hmU (frontier_subset_closure ha₁)
          (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hs1.le))
          (sub_lt_self 1 (div_pos zero_lt_one (by linarith)))
      rw [U.frontier_eq] at ha₂; exact ha₂.2 ha₂U

/-- For any convex polygon `P ⊂ 𝔻²` equipped with its Euclidean-geodesic prescribed metric
`(PolyPoint P W, dist)` and any bounded open convex domain `U ⊂ ℝ²` equipped with its Hilbert
metric `(HilbertPoint U, dist)`, there is no isometry equivalence between
`(PolyPoint P W, dist)` and `(HilbertPoint U, dist)`. -/
theorem not_isometric_hilbertDomain (P : ConvexPolygonInDisk euclideanCurveSystem)
    (W : WeightedBoundarySet P) (U : BoundedOpenConvexDomain) :
    IsEmpty (PolyPoint P W ≃ᵢ HilbertPoint U) := by
  refine ⟨fun F ↦ ?_⟩
  have hU_uniq : Metric.IsUniquelyGeodesicSpace (HilbertPoint U) :=
    isUniquelyGeodesicSpace_of_isometryEquiv F
  obtain ⟨i, j, hij⟩ := exists_two_distinct_sideLines P
  obtain ⟨u₁, v₁, hu₁v₁, hface₁, _⟩ := exists_extreme_side_endpoints P i
  obtain ⟨u₂, v₂, hu₂v₂, hface₂, _⟩ := exists_extreme_side_endpoints P j
  obtain ⟨n₁, hn₁_norm, hn₁_orth, hn₁_pos⟩ := exists_inward_unit_normal P i hu₁v₁ hface₁
  obtain ⟨n₂, hn₂_norm, hn₂_orth, hn₂_pos⟩ := exists_inward_unit_normal P j hu₂v₂ hface₂
  set x_inf : ℂ := (2 / 3 : ℝ) • u₁.1 + (1 / 3 : ℝ) • v₁.1
  set y_inf : ℂ := (1 / 3 : ℝ) • u₁.1 + (2 / 3 : ℝ) • v₁.1
  set z_inf : ℂ := (2 / 3 : ℝ) • u₂.1 + (1 / 3 : ℝ) • v₂.1
  set w_inf : ℂ := (1 / 3 : ℝ) • u₂.1 + (2 / 3 : ℝ) • v₂.1
  have hx_mem : x_inf ∈ openSegment ℝ u₁.1 v₁.1 :=
    ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, rfl⟩
  have hy_mem : y_inf ∈ openSegment ℝ u₁.1 v₁.1 :=
    ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, rfl⟩
  have hz_mem : z_inf ∈ openSegment ℝ u₂.1 v₂.1 :=
    ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, rfl⟩
  have hw_mem : w_inf ∈ openSegment ℝ u₂.1 v₂.1 :=
    ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, rfl⟩
  have hxy_ne : x_inf ≠ y_inf := by
    intro h
    have : (1 / 3 : ℝ) • (v₁.1 - u₁.1) = 0 := by
      have h0 : y_inf - x_inf = 0 := sub_eq_zero.mpr h.symm
      convert h0 using 1; dsimp only [x_inf, y_inf]; module
    rcases smul_eq_zero.mp this with h1 | h1
    · norm_num at h1
    · exact hu₁v₁ (Subtype.ext (sub_eq_zero.mp h1).symm)
  have hzw_ne : z_inf ≠ w_inf := by
    intro h
    have : (1 / 3 : ℝ) • (v₂.1 - u₂.1) = 0 := by
      have h0 : w_inf - z_inf = 0 := sub_eq_zero.mpr h.symm
      convert h0 using 1; dsimp only [z_inf, w_inf]; module
    rcases smul_eq_zero.mp this with h1 | h1
    · norm_num at h1
    · exact hu₂v₂ (Subtype.ext (sub_eq_zero.mp h1).symm)
  have hx_pos₂ : 0 < inner ℝ (x_inf - u₂.1) n₂ :=
    inner_pos_of_mem_openSegment_other_side P hij hu₁v₁ hu₂v₂ hface₁ hface₂
      hn₂_norm hn₂_orth hn₂_pos hx_mem
  have hy_pos₂ : 0 < inner ℝ (y_inf - u₂.1) n₂ :=
    inner_pos_of_mem_openSegment_other_side P hij hu₁v₁ hu₂v₂ hface₁ hface₂
      hn₂_norm hn₂_orth hn₂_pos hy_mem
  have hz_pos₁ : 0 < inner ℝ (z_inf - u₁.1) n₁ :=
    inner_pos_of_mem_openSegment_other_side P hij.symm hu₂v₂ hu₁v₁ hface₂ hface₁
      hn₁_norm hn₁_orth hn₁_pos hz_mem
  have hw_pos₁ : 0 < inner ℝ (w_inf - u₁.1) n₁ :=
    inner_pos_of_mem_openSegment_other_side P hij.symm hu₂v₂ hu₁v₁ hface₂ hface₁
      hn₁_norm hn₁_orth hn₁_pos hw_mem
  obtain ⟨L₁, hL₁_line, hL₁_img, hL₁_bot, hL₁_top⟩ :=
    exists_line_between_sides P W hij hu₁v₁ hu₂v₂ hface₁ hface₂
      hn₁_norm hn₁_orth hn₁_pos hn₂_norm hn₂_orth hn₂_pos hx_mem hz_mem
  obtain ⟨L₂, hL₂_line, hL₂_img, hL₂_bot, hL₂_top⟩ :=
    exists_line_between_sides P W hij hu₁v₁ hu₂v₂ hface₁ hface₂
      hn₁_norm hn₁_orth hn₁_pos hn₂_norm hn₂_orth hn₂_pos hy_mem hz_mem
  obtain ⟨L₃, hL₃_line, hL₃_img, hL₃_bot, hL₃_top⟩ :=
    exists_line_between_sides P W hij hu₁v₁ hu₂v₂ hface₁ hface₂
      hn₁_norm hn₁_orth hn₁_pos hn₂_norm hn₂_orth hn₂_pos hy_mem hw_mem
  obtain ⟨ha₁_fr, hb₁_fr, hab₁_ne, hF₁_bot, hF₁_top, hF₁_img⟩ :=
    hilbert_isIsometricLine_chord_endpoints U (isIsometricLine_comp_isometryEquiv F hL₁_line)
  obtain ⟨ha₂_fr, hb₂_fr, hab₂_ne, hF₂_bot, hF₂_top, hF₂_img⟩ :=
    hilbert_isIsometricLine_chord_endpoints U (isIsometricLine_comp_isometryEquiv F hL₂_line)
  obtain ⟨ha₃_fr, hb₃_fr, hab₃_ne, hF₃_bot, hF₃_top, hF₃_img⟩ :=
    hilbert_isIsometricLine_chord_endpoints U (isIsometricLine_comp_isometryEquiv F hL₃_line)
  set a₁ := frontierNeg U (F (L₁ 0)) (F (L₁ 1))
  set b₁ := frontierPos U (F (L₁ 0)) (F (L₁ 1))
  set a₂ := frontierNeg U (F (L₂ 0)) (F (L₂ 1))
  set b₂ := frontierPos U (F (L₂ 0)) (F (L₂ 1))
  set a₃ := frontierNeg U (F (L₃ 0)) (F (L₃ 1))
  set b₃ := frontierPos U (F (L₃ 0)) (F (L₃ 1))
  have hrev_img : ∀ (γ : ℝ → PolyPoint P W) (p q : ℂ),
      (fun t ↦ (γ t).val) '' univ = openSegment ℝ p q →
      (fun t ↦ (γ (-t)).val) '' univ = openSegment ℝ q p := fun γ p q himg ↦ by
    rw [openSegment_symm, ← himg]
    ext z; simp only [image_univ, mem_range]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩
  have hb₁₂ : b₁ = b₂ :=
    hilbert_endpoints_eq_of_same_side_limit P W U F j hu₂v₂ hface₂ hn₂_norm hn₂_orth hn₂_pos
      hz_mem hx_pos₂ hy_pos₂ (isIsometricLine_neg hL₁_line) (isIsometricLine_neg hL₂_line)
      (hrev_img L₁ x_inf z_inf hL₁_img) (hrev_img L₂ y_inf z_inf hL₂_img)
      (hL₁_bot.comp tendsto_neg_atTop_atBot) (hL₂_bot.comp tendsto_neg_atTop_atBot)
      (hF₁_top.comp tendsto_neg_atBot_atTop) (hF₂_top.comp tendsto_neg_atBot_atTop)
  have ha₂₃ : a₂ = a₃ :=
    hilbert_endpoints_eq_of_same_side_limit P W U F i hu₁v₁ hface₁ hn₁_norm hn₁_orth hn₁_pos
      hy_mem hz_pos₁ hw_pos₁ hL₂_line hL₃_line hL₂_img hL₃_img hL₂_top hL₃_top
      hF₂_bot hF₃_bot
  have ha₁₂ : a₁ ≠ a₂ := by
    intro heq
    have hF_img_eq : (fun t ↦ (F (L₁ t)).val) '' univ = (fun t ↦ (F (L₂ t)).val) '' univ := by
      rw [hF₁_img, hF₂_img, heq, hb₁₂]
    have hL_img_eq : (fun t ↦ (L₁ t).val) '' univ = (fun t ↦ (L₂ t).val) '' univ := by
      ext z; simp only [image_univ, mem_range]
      constructor
      · rintro ⟨t, rfl⟩
        have hmem : (F (L₁ t)).val ∈ (fun s ↦ (F (L₂ s)).val) '' univ :=
          hF_img_eq ▸ ⟨t, mem_univ t, rfl⟩
        obtain ⟨s, _, hs⟩ := hmem
        exact ⟨s, congrArg PolyPoint.val (F.injective (HilbertPoint.val_injective hs))⟩
      · rintro ⟨t, rfl⟩
        have hmem : (F (L₂ t)).val ∈ (fun s ↦ (F (L₁ s)).val) '' univ :=
          hF_img_eq.symm ▸ ⟨t, mem_univ t, rfl⟩
        obtain ⟨s, _, hs⟩ := hmem
        exact ⟨s, congrArg PolyPoint.val (F.injective (HilbertPoint.val_injective hs))⟩
    rw [hL₁_img, hL₂_img] at hL_img_eq
    have hmid : (1 / 2 : ℝ) • x_inf + (1 / 2 : ℝ) • z_inf ∈ openSegment ℝ y_inf z_inf :=
      hL_img_eq ▸ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    obtain ⟨c, d, _, _, hcd, hmeq⟩ := hmid
    have hx_zero : inner ℝ (x_inf - u₁.1) n₁ = 0 :=
      (sideLine_diskTrace_iff_inner_zero P i hu₁v₁ hface₁ hn₁_norm hn₁_orth
        (P.closure_subset_disk (hface₁.symm ▸ openSegment_subset_segment ℝ u₁.1 v₁.1 hx_mem).1)).mp
        (hface₁.symm ▸ openSegment_subset_segment ℝ u₁.1 v₁.1 hx_mem).2
    have hy_zero : inner ℝ (y_inf - u₁.1) n₁ = 0 :=
      (sideLine_diskTrace_iff_inner_zero P i hu₁v₁ hface₁ hn₁_norm hn₁_orth
        (P.closure_subset_disk (hface₁.symm ▸ openSegment_subset_segment ℝ u₁.1 v₁.1 hy_mem).1)).mp
        (hface₁.symm ▸ openSegment_subset_segment ℝ u₁.1 v₁.1 hy_mem).2
    have hinner : inner ℝ ((c • y_inf + d • z_inf) - u₁.1) n₁ =
        inner ℝ (((1 / 2 : ℝ) • x_inf + (1 / 2 : ℝ) • z_inf) - u₁.1) n₁ := by rw [hmeq]
    have hlhs : (c • y_inf + d • z_inf) - u₁.1 = c • (y_inf - u₁.1) + d • (z_inf - u₁.1) := by
      rw [show c = 1 - d by linarith]; module
    have hrhs : ((1 / 2 : ℝ) • x_inf + (1 / 2 : ℝ) • z_inf) - u₁.1 =
        (1 / 2 : ℝ) • (x_inf - u₁.1) + (1 / 2 : ℝ) • (z_inf - u₁.1) := by module
    rw [hlhs, hrhs, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hx_zero, hy_zero,
      mul_zero, mul_zero, zero_add, zero_add] at hinner
    have hd_eq : d = 1 / 2 := mul_right_cancel₀ hz_pos₁.ne' hinner
    have hc_eq : c = 1 / 2 := by linarith
    rw [hc_eq, hd_eq] at hmeq
    have hxy0 : (1 / 2 : ℝ) • (y_inf - x_inf) = 0 := by
      have : ((1 / 2 : ℝ) • y_inf + (1 / 2 : ℝ) • z_inf) -
          ((1 / 2 : ℝ) • x_inf + (1 / 2 : ℝ) • z_inf) = 0 := sub_eq_zero.mpr hmeq
      convert this using 1; module
    exact hxy_ne (sub_eq_zero.mp ((smul_eq_zero.mp hxy0).resolve_left (by norm_num))).symm
  have hb₂₃ : b₂ ≠ b₃ := by
    intro heq
    have hF_img_eq : (fun t ↦ (F (L₂ t)).val) '' univ = (fun t ↦ (F (L₃ t)).val) '' univ := by
      rw [hF₂_img, hF₃_img, ha₂₃, heq]
    have hL_img_eq : (fun t ↦ (L₂ t).val) '' univ = (fun t ↦ (L₃ t).val) '' univ := by
      ext z; simp only [image_univ, mem_range]
      constructor
      · rintro ⟨t, rfl⟩
        have hmem : (F (L₂ t)).val ∈ (fun s ↦ (F (L₃ s)).val) '' univ :=
          hF_img_eq ▸ ⟨t, mem_univ t, rfl⟩
        obtain ⟨s, _, hs⟩ := hmem
        exact ⟨s, congrArg PolyPoint.val (F.injective (HilbertPoint.val_injective hs))⟩
      · rintro ⟨t, rfl⟩
        have hmem : (F (L₃ t)).val ∈ (fun s ↦ (F (L₂ s)).val) '' univ :=
          hF_img_eq.symm ▸ ⟨t, mem_univ t, rfl⟩
        obtain ⟨s, _, hs⟩ := hmem
        exact ⟨s, congrArg PolyPoint.val (F.injective (HilbertPoint.val_injective hs))⟩
    rw [hL₂_img, hL₃_img] at hL_img_eq
    have hmid : (1 / 2 : ℝ) • y_inf + (1 / 2 : ℝ) • z_inf ∈ openSegment ℝ y_inf w_inf :=
      hL_img_eq ▸ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    obtain ⟨c, d, _, _, hcd, hmeq⟩ := hmid
    have hz_zero : inner ℝ (z_inf - u₂.1) n₂ = 0 :=
      (sideLine_diskTrace_iff_inner_zero P j hu₂v₂ hface₂ hn₂_norm hn₂_orth
        (P.closure_subset_disk (hface₂.symm ▸ openSegment_subset_segment ℝ u₂.1 v₂.1 hz_mem).1)).mp
        (hface₂.symm ▸ openSegment_subset_segment ℝ u₂.1 v₂.1 hz_mem).2
    have hw_zero : inner ℝ (w_inf - u₂.1) n₂ = 0 :=
      (sideLine_diskTrace_iff_inner_zero P j hu₂v₂ hface₂ hn₂_norm hn₂_orth
        (P.closure_subset_disk (hface₂.symm ▸ openSegment_subset_segment ℝ u₂.1 v₂.1 hw_mem).1)).mp
        (hface₂.symm ▸ openSegment_subset_segment ℝ u₂.1 v₂.1 hw_mem).2
    have hinner : inner ℝ ((c • y_inf + d • w_inf) - u₂.1) n₂ =
        inner ℝ (((1 / 2 : ℝ) • y_inf + (1 / 2 : ℝ) • z_inf) - u₂.1) n₂ := by rw [hmeq]
    have hlhs : (c • y_inf + d • w_inf) - u₂.1 = c • (y_inf - u₂.1) + d • (w_inf - u₂.1) := by
      rw [show c = 1 - d by linarith]; module
    have hrhs : ((1 / 2 : ℝ) • y_inf + (1 / 2 : ℝ) • z_inf) - u₂.1 =
        (1 / 2 : ℝ) • (y_inf - u₂.1) + (1 / 2 : ℝ) • (z_inf - u₂.1) := by module
    rw [hlhs, hrhs, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hz_zero, hw_zero,
      mul_zero, mul_zero, add_zero, add_zero] at hinner
    have hc_eq : c = 1 / 2 := mul_right_cancel₀ hy_pos₂.ne' hinner
    have hd_eq : d = 1 / 2 := by linarith
    rw [hc_eq, hd_eq] at hmeq
    have hzw0 : (1 / 2 : ℝ) • (w_inf - z_inf) = 0 := by
      have : ((1 / 2 : ℝ) • y_inf + (1 / 2 : ℝ) • w_inf) -
          ((1 / 2 : ℝ) • y_inf + (1 / 2 : ℝ) • z_inf) = 0 := sub_eq_zero.mpr hmeq
      convert this using 1; module
    exact hzw_ne (sub_eq_zero.mp ((smul_eq_zero.mp hzw0).resolve_left (by norm_num))).symm
  have hseg₁ : segment ℝ a₁ a₂ ⊆ frontier U.carrier :=
    segment_subset_frontier_of_distinct_side_limits P W U F i hu₁v₁ hface₁
      hn₁_norm hn₁_orth hn₁_pos hx_mem hy_mem hz_pos₁ hz_pos₁ hL₁_line hL₂_line
      hL₁_img hL₂_img hL₁_top hL₂_top ha₁_fr ha₂_fr ha₁₂ hF₁_bot hF₂_bot
  have hseg₂ : segment ℝ b₂ b₃ ⊆ frontier U.carrier :=
    segment_subset_frontier_of_distinct_side_limits P W U F j hu₂v₂ hface₂
      hn₂_norm hn₂_orth hn₂_pos hz_mem hw_mem hy_pos₂ hy_pos₂
      (isIsometricLine_neg hL₂_line) (isIsometricLine_neg hL₃_line)
      (hrev_img L₂ y_inf z_inf hL₂_img) (hrev_img L₃ y_inf w_inf hL₃_img)
      (hL₂_bot.comp tendsto_neg_atTop_atBot) (hL₃_bot.comp tendsto_neg_atTop_atBot)
      hb₂_fr hb₃_fr hb₂₃
      (hF₂_top.comp tendsto_neg_atBot_atTop) (hF₃_top.comp tendsto_neg_atBot_atTop)
  have hchord₂ : openSegment ℝ a₂ b₂ ⊆ U.carrier := by
    rw [← hF₂_img]; rintro _ ⟨t, _, rfl⟩; exact (F (L₂ t)).mem
  have hnc : ¬ Collinear ℝ ({a₁, a₂, b₂, b₃} : Set ℂ) :=
    not_collinear_of_boundary_segment_and_chord U ha₁_fr ha₂_fr ha₁₂ hseg₁ hchord₂
  exact not_isUniquelyGeodesicSpace_of_two_noncollinear_boundary_segments U
    ha₁₂ hb₂₃ hseg₁ hseg₂ hnc hU_uniq

/-- There is no isometry equivalence between `(PolyPoint P W, dist)` and
`(HilbertPoint U, dist)` for any convex polygon `P ⊂ 𝔻²` with Euclidean geodesics and any
bounded open convex domain `U ⊂ ℝ²`. -/
theorem not_exists_isometryEquiv_hilbertDomain (P : ConvexPolygonInDisk euclideanCurveSystem)
    (W : WeightedBoundarySet P) (U : BoundedOpenConvexDomain) :
    ¬ Nonempty (PolyPoint P W ≃ᵢ HilbertPoint U) :=
  not_nonempty_iff.mpr (not_isometric_hilbertDomain P W U)

end Papers.arxiv_2311_05968
