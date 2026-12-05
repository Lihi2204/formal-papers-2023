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

public import Papers.arxiv_2311_05968.CurveModels
public import Papers.arxiv_2311_05968.CurveSeparation

import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic

/-!
# Local Straightening, Transversality `(C4)`, and Projection Cyclic Order

Formalizes local straightening of proper disk curves via planar Schoenflies homeomorphisms,
transversality property `(C4)`, the alternating-endpoints characterization of interior
intersections, and cyclic-order preservation for boundary projections from Section 2 of
Charalampos Charitos, Ioannis Papadoperakis, and Georgios Tsapogas, *Geometries on Polygons in the
unit disc* (`arXiv:2311.05968`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_05968.convex_sides_euclideanChord`,
  `Papers.arxiv_2311_05968.exists_nhds_inter_side_connected`: convexity of Euclidean chord sides
  and local one-sided connectivity along any proper disk curve.
- `Papers.arxiv_2311_05968.IntersectsTransversely`,
  `Papers.arxiv_2311_05968.CurveSystem.property_C4`: transversality property `(C4)` for curve
  systems.
- `Papers.arxiv_2311_05968.CurveSystem.alternatingOnCircle_of_inter_diskTrace_nonempty`,
  `Papers.arxiv_2311_05968.CurveSystem.inter_diskTrace_nonempty_iff_alternatingOnCircle`:
  equivalence between interior curve intersection and alternating boundary endpoints.
- `Papers.arxiv_2311_05968.CurveSystem.alternatingOnCircle_projPt`,
  `Papers.arxiv_2311_05968.CurveSystem.projPt_mem_openCwArc`,
  `Papers.arxiv_2311_05968.CurveSystem.projPt_strictCyclicOrder`: cyclic-order preservation for
  boundary projections.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

/-! ### 1. Local Straightening and One-Sided Neighborhoods -/

/-- Both open sides of a Euclidean chord in the open unit disk are convex. -/
theorem convex_sides_euclideanChord (ξ η : CirclePt) (h : ξ ≠ η) :
    Convex ℝ (euclideanChord ξ η h).cwSide ∧ Convex ℝ (euclideanChord ξ η h).ccwSide := by
  let f : ℂ → ℝ := fun w ↦ ((w - ξ.1) * star (η.1 - ξ.1)).im
  have hf_cont : Continuous f :=
    Complex.continuous_im.comp ((continuous_id.sub continuous_const).mul continuous_const)
  have hf_affine : ∀ (a b : ℝ) (u v : ℂ), a + b = 1 →
      f (a • u + b • v) = a * f u + b * f v := by
    intro a b u v hab
    dsimp only [f]
    have h1 : a • u + b • v - ξ.1 = a • (u - ξ.1) + b • (v - ξ.1) := by
      rw [smul_sub, smul_sub]
      calc a • u + b • v - ξ.1 = a • u + b • v - (a + b) • ξ.1 := by rw [hab, one_smul]
        _ = a • u - a • ξ.1 + (b • v - b • ξ.1) := by rw [add_smul]; abel
    rw [h1, add_mul, Complex.add_im]
    simp only [Complex.real_smul, mul_assoc, Complex.im_ofReal_mul]
  let P : Set ℂ := Disk2D ∩ {w | 0 < f w}
  let N : Set ℂ := Disk2D ∩ {w | f w < 0}
  have hP_conv : Convex ℝ P :=
    (convex_ball (0 : ℂ) 1).inter fun u hu v hv a b ha hb hab ↦ by
      change 0 < f (a • u + b • v)
      have hu' : 0 < f u := hu
      have hv' : 0 < f v := hv
      rw [hf_affine a b u v hab]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hv'
      · nlinarith
  have hN_conv : Convex ℝ N :=
    (convex_ball (0 : ℂ) 1).inter fun u hu v hv a b ha hb hab ↦ by
      change f (a • u + b • v) < 0
      have hu' : f u < 0 := hu
      have hv' : f v < 0 := hv
      rw [hf_affine a b u v hab]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hv'
      · nlinarith
  have hf_zero : ∀ w ∈ Disk2D, f w = 0 ↔ w ∈ (euclideanChord ξ η h).image := by
    intro w hw
    have hne : η.1 - ξ.1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr h.symm)
    have hnsq : 0 < Complex.normSq (η.1 - ξ.1) := Complex.normSq_pos.mpr hne
    constructor
    · intro hfw
      let t : ℝ := ((w - ξ.1) * star (η.1 - ξ.1)).re / Complex.normSq (η.1 - ξ.1)
      have hw_eq : w = (1 - t) • ξ.1 + t • η.1 := by
        have hmul : (w - ξ.1) * star (η.1 - ξ.1) =
            ((t * Complex.normSq (η.1 - ξ.1) : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [t, div_mul_cancel₀ _ hnsq.ne']
          · simpa [f] using hfw
        have hmul2 : (w - ξ.1) * ((Complex.normSq (η.1 - ξ.1) : ℝ) : ℂ) =
            ((t * Complex.normSq (η.1 - ξ.1) : ℝ) : ℂ) * (η.1 - ξ.1) := by
          calc (w - ξ.1) * ((Complex.normSq (η.1 - ξ.1) : ℝ) : ℂ)
              = (w - ξ.1) * (star (η.1 - ξ.1) * (η.1 - ξ.1)) := by
                rw [mul_comm (star _), Complex.star_def, Complex.mul_conj]
            _ = ((w - ξ.1) * star (η.1 - ξ.1)) * (η.1 - ξ.1) := by ring
            _ = _ := by rw [hmul]
        have hsub : w - ξ.1 = t • (η.1 - ξ.1) := by
          apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hnsq.ne')
          rw [hmul2, Complex.real_smul, Complex.ofReal_mul]; ring
        rw [sub_smul, one_smul]
        calc w = ξ.1 + (w - ξ.1) := by abel
          _ = ξ.1 + t • (η.1 - ξ.1) := by rw [hsub]
          _ = ξ.1 - t • ξ.1 + t • η.1 := by rw [smul_sub]; abel
      have hsq : ‖w‖ ^ 2 < 1 := by
        have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        nlinarith [norm_nonneg w]
      rw [hw_eq, norm_sq_affineCombo_circlePt] at hsq
      have hprod : t * (t - 1) < 0 := by
        have hpos : 0 < ‖η.1 - ξ.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        nlinarith
      have ht0 : 0 ≤ t := by nlinarith
      have ht1 : t ≤ 1 := by nlinarith
      exact ⟨⟨t, ht0, ht1⟩, by rw [euclideanChord_apply]; exact hw_eq.symm⟩
    · rintro ⟨t, rfl⟩
      dsimp only [f]
      have hsub : (1 - (t : ℝ)) • ξ.1 + (t : ℝ) • η.1 - ξ.1 = (t : ℝ) • (η.1 - ξ.1) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [euclideanChord_apply, hsub, Complex.real_smul, mul_assoc, Complex.star_def,
        Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hcov : Disk2D \ (euclideanChord ξ η h).image = P ∪ N := by
    ext w
    simp only [Set.mem_sdiff, mem_union, P, N, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hwD, hwI⟩
      have hne0 : f w ≠ 0 := fun h0 ↦ hwI ((hf_zero w hwD).mp h0)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr ⟨hwD, hlt⟩
      · exact Or.inl ⟨hwD, hgt⟩
    · rintro (⟨hwD, hgt⟩ | ⟨hwD, hlt⟩)
      · exact ⟨hwD, fun hI ↦ hgt.ne' ((hf_zero w hwD).mpr hI)⟩
      · exact ⟨hwD, fun hI ↦ hlt.ne ((hf_zero w hwD).mpr hI)⟩
  have hP_open : IsOpen P := Metric.isOpen_ball.inter (isOpen_lt continuous_const hf_cont)
  have hN_open : IsOpen N := Metric.isOpen_ball.inter (isOpen_lt hf_cont continuous_const)
  have hPN_disj : Disjoint P N :=
    disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (show 0 < f _ from h1.2) (show f _ < 0 from h2.2)
  have hcw_sub : (euclideanChord ξ η h).cwSide ⊆ P ∨ (euclideanChord ξ η h).cwSide ⊆ N :=
    (euclideanChord ξ η h).cwSide_isConnected.isPreconnected.subset_or_subset
      hP_open hN_open hPN_disj
      (by rw [← hcov, (euclideanChord ξ η h).disk_sdiff_image_eq_union]; exact subset_union_left)
  have hccw_sub : (euclideanChord ξ η h).ccwSide ⊆ P ∨ (euclideanChord ξ η h).ccwSide ⊆ N :=
    (euclideanChord ξ η h).ccwSide_isConnected.isPreconnected.subset_or_subset
      hP_open hN_open hPN_disj
      (by rw [← hcov, (euclideanChord ξ η h).disk_sdiff_image_eq_union]; exact subset_union_right)
  have hP_sub : P ⊆ (euclideanChord ξ η h).cwSide ∨ P ⊆ (euclideanChord ξ η h).ccwSide :=
    hP_conv.isPreconnected.subset_or_subset
      (euclideanChord ξ η h).cwSide_isOpen (euclideanChord ξ η h).ccwSide_isOpen
      (euclideanChord ξ η h).disjoint_cwSide_ccwSide
      (by rw [← (euclideanChord ξ η h).disk_sdiff_image_eq_union, hcov]; exact subset_union_left)
  have hN_sub : N ⊆ (euclideanChord ξ η h).cwSide ∨ N ⊆ (euclideanChord ξ η h).ccwSide :=
    hN_conv.isPreconnected.subset_or_subset
      (euclideanChord ξ η h).cwSide_isOpen (euclideanChord ξ η h).ccwSide_isOpen
      (euclideanChord ξ η h).disjoint_cwSide_ccwSide
      (by rw [← (euclideanChord ξ η h).disk_sdiff_image_eq_union, hcov]; exact subset_union_right)
  have hdisj := (euclideanChord ξ η h).disjoint_cwSide_ccwSide
  obtain ⟨z₁, hz₁⟩ := (euclideanChord ξ η h).cwSide_nonempty
  obtain ⟨z₂, hz₂⟩ := (euclideanChord ξ η h).ccwSide_nonempty
  rcases hcw_sub with hcwP | hcwN
  · have hPcw : P ⊆ (euclideanChord ξ η h).cwSide := hP_sub.resolve_right fun hPccw ↦
      disjoint_left.mp hdisj hz₁ (hPccw (hcwP hz₁))
    have hcw_eq : (euclideanChord ξ η h).cwSide = P := Subset.antisymm hcwP hPcw
    have hccwN : (euclideanChord ξ η h).ccwSide ⊆ N := hccw_sub.resolve_left fun hccwP ↦
      disjoint_right.mp hdisj hz₂ (hPcw (hccwP hz₂))
    have hNccw : N ⊆ (euclideanChord ξ η h).ccwSide := hN_sub.resolve_left fun hNcw ↦
      disjoint_right.mp hdisj hz₂ (hNcw (hccwN hz₂))
    have hccw_eq : (euclideanChord ξ η h).ccwSide = N := Subset.antisymm hccwN hNccw
    rw [hcw_eq, hccw_eq]; exact ⟨hP_conv, hN_conv⟩
  · have hNcw : N ⊆ (euclideanChord ξ η h).cwSide := hN_sub.resolve_right fun hNccw ↦
      disjoint_left.mp hdisj hz₁ (hNccw (hcwN hz₁))
    have hcw_eq : (euclideanChord ξ η h).cwSide = N := Subset.antisymm hcwN hNcw
    have hccwP : (euclideanChord ξ η h).ccwSide ⊆ P := hccw_sub.resolve_right fun hccwN ↦
      disjoint_right.mp hdisj hz₂ (hNcw (hccwN hz₂))
    have hPccw : P ⊆ (euclideanChord ξ η h).ccwSide := hP_sub.resolve_left fun hPcw ↦
      disjoint_right.mp hdisj hz₂ (hPcw (hccwP hz₂))
    have hccw_eq : (euclideanChord ξ η h).ccwSide = P := Subset.antisymm hccwP hPccw
    rw [hcw_eq, hccw_eq]; exact ⟨hN_conv, hP_conv⟩

/-- Around every interior point of a proper disk curve `c`, arbitrarily small open neighborhoods
intersect `c.ccwSide` in a preconnected set. -/
theorem exists_nhds_inter_side_connected (c : ProperDiskCurve) {z : ℂ}
    (hz : z ∈ c.diskTrace) {U : Set ℂ} (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∩ Disk2D ∧
      IsPreconnected (V ∩ c.ccwSide) := by
  let e : ProperDiskCurve := euclideanChord c.startPt c.endPt c.startPt_ne_endPt
  obtain ⟨φ, hφ_fix, hφ_map⟩ := TauCeti.exists_homeomorph_closedBall_crosscut_rel_boundary
    c.continuous_toFun c.injective_toFun e.continuous_toFun e.injective_toFun
    (by simp [e]) (by simp [e]) c.start_mem_circle c.end_mem_circle
    (by rintro _ ⟨t, ht, rfl⟩; exact c.toFun_mem_disk_of_mem_Ioo ht)
    (by rintro _ ⟨t, ht, rfl⟩; exact e.toFun_mem_disk_of_mem_Ioo ht)
  have hφ_bd : ∀ u : ClosedDiskPt, u.1 ∈ Circle2D ↔ (φ u).1 ∈ Circle2D := fun u ↦ by
    constructor
    · intro hu; rw [hφ_fix u hu]; exact hu
    · intro hφu
      have hfix' : φ (φ u) = φ u := hφ_fix (φ u) hφu
      have hu_eq : φ u = u := φ.injective hfix'
      rwa [← hu_eq]
  have hφ_disk : ∀ u : ClosedDiskPt, u.1 ∈ Disk2D ↔ (φ u).1 ∈ Disk2D := fun u ↦ by
    have hD : ∀ v : ClosedDiskPt, v.1 ∈ Disk2D ↔ v.1 ∉ Circle2D := fun v ↦ by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm]
      exact ⟨fun h ↦ h.ne, fun h ↦ lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) h⟩
    rw [hD, hD, hφ_bd]
  have hφ_img : ∀ u : ClosedDiskPt, u.1 ∈ c.image ↔ (φ u).1 ∈ e.image := fun u ↦ by
    constructor
    · rintro ⟨t, ht⟩
      have hu : u = ⟨c.toFun t, c.toFun_mem_closedDisk t⟩ := Subtype.ext ht.symm
      rw [hu]; exact ⟨t, (hφ_map t _).symm⟩
    · rintro ⟨t, ht⟩
      have hu : φ u = φ ⟨c.toFun t, c.toFun_mem_closedDisk t⟩ := Subtype.ext (by
        rw [hφ_map t _]; exact ht.symm)
      exact ⟨t, (congrArg Subtype.val (φ.injective hu)).symm⟩
  have hφ_side : ∀ (d : ProperDiskCurve), d.startPt = c.startPt → d.endPt = c.endPt →
      (∀ u : ClosedDiskPt, u.1 ∈ c.cwSide → (φ u).1 ∈ e.cwSide) ∧
      (∀ u : ClosedDiskPt, u.1 ∈ c.ccwSide → (φ u).1 ∈ e.ccwSide) := by
    intro _ _ _
    have hmap_side : ∀ (S T₁ T₂ : Set ℂ) (θ : CirclePt),
        IsConnected S → IsOpen T₁ → IsOpen T₂ → Disjoint T₁ T₂ →
        S ⊆ Disk2D \ c.image → Disk2D \ e.image = T₁ ∪ T₂ →
        (∃ r₁ > 0, Metric.ball θ.1 r₁ ∩ Disk2D ⊆ S) →
        (∃ r₂ > 0, Metric.ball θ.1 r₂ ∩ Disk2D ⊆ T₁) →
        ∀ u : ClosedDiskPt, u.1 ∈ S → (φ u).1 ∈ T₁ := by
      intro S T₁ T₂ θ hSc hT₁ hT₂ hTdisj hSD hTcov ⟨r₁, hr₁, hb₁⟩ ⟨r₂, hr₂, hb₂⟩
      let imgS : Set ℂ := Subtype.val '' (φ '' (Subtype.val ⁻¹' S))
      have himg_conn : IsPreconnected imgS := by
        have hpre : IsPreconnected ((Subtype.val : ClosedDiskPt → ℂ) ⁻¹' S) := by
          rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
          have : Subtype.val '' ((Subtype.val : ClosedDiskPt → ℂ) ⁻¹' S) = S :=
            image_preimage_eq_of_subset (by
              rw [Subtype.range_coe]
              exact hSD.trans (sdiff_subset.trans Metric.ball_subset_closedBall))
          rw [this]; exact hSc.isPreconnected
        exact (hpre.image φ φ.continuous.continuousOn).image _
          continuous_subtype_val.continuousOn
      have himg_sub : imgS ⊆ T₁ ∪ T₂ := by
        rintro _ ⟨_, ⟨u, huS, rfl⟩, rfl⟩
        rw [← hTcov]
        have huD := hSD huS
        exact ⟨(hφ_disk u).mp huD.1, fun hI ↦ huD.2 ((hφ_img u).mpr hI)⟩
      have hmeet : (imgS ∩ T₁).Nonempty := by
        let θD : ClosedDiskPt := ⟨θ.1, Metric.sphere_subset_closedBall θ.2⟩
        have hcont : ContinuousAt (fun u : ClosedDiskPt ↦ (φ u).1) θD :=
          continuous_subtype_val.continuousAt.comp φ.continuous.continuousAt
        have hφθ : (φ θD).1 = θ.1 := congrArg Subtype.val (hφ_fix θD θ.2)
        obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcont r₂ hr₂
        let ρ : ℝ := min (min r₁ δ) 1 / 2
        have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
        have hρ_lt1 : ρ < 1 := by
          dsimp only [ρ]
          have : min (min r₁ δ) 1 ≤ 1 := min_le_right _ _
          linarith
        let w : ℂ := (1 - ρ) • θ.1
        have hwD : w ∈ Disk2D := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith), circlePt_norm,
            mul_one]
          linarith
        have hw_dist : dist w θ.1 = ρ := by
          rw [dist_eq_norm]
          have : w - θ.1 = (-ρ) • θ.1 := by
            dsimp only [w]; rw [sub_smul, one_smul, neg_smul]; abel
          rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hρ_pos, circlePt_norm,
            mul_one]
        have hρ_lt : ρ < min r₁ δ := by
          have hle : min (min r₁ δ) 1 ≤ min r₁ δ := min_le_left _ _
          have hpos : 0 < min (min r₁ δ) 1 := lt_min (lt_min hr₁ hδ) zero_lt_one
          dsimp only [ρ]; linarith
        have hwS : w ∈ S := hb₁ ⟨by
          rw [Metric.mem_ball, hw_dist]
          exact lt_of_lt_of_le hρ_lt (min_le_left _ _), hwD⟩
        let wD : ClosedDiskPt := ⟨w, Metric.ball_subset_closedBall hwD⟩
        have hφw_ball : (φ wD).1 ∈ Metric.ball θ.1 r₂ := by
          rw [Metric.mem_ball, ← hφθ]
          apply hδball
          rw [Subtype.dist_eq, hw_dist]
          exact lt_of_lt_of_le hρ_lt (min_le_right _ _)
        exact ⟨(φ wD).1, ⟨φ wD, ⟨wD, hwS, rfl⟩, rfl⟩, hb₂ ⟨hφw_ball, (hφ_disk wD).mp hwD⟩⟩
      have hsubT₁ : imgS ⊆ T₁ :=
        himg_conn.subset_left_of_subset_union hT₁ hT₂ hTdisj himg_sub hmeet
      intro u hu
      exact hsubT₁ ⟨φ u, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨θ₁, hθ₁⟩ := exists_mem_openCwArc c.startPt_ne_endPt
    obtain ⟨θ₂, hθ₂⟩ := exists_mem_openCwArc c.startPt_ne_endPt.symm
    exact ⟨hmap_side c.cwSide e.cwSide e.ccwSide θ₁ c.cwSide_isConnected e.cwSide_isOpen
        e.ccwSide_isOpen e.disjoint_cwSide_ccwSide
        (c.disk_sdiff_image_eq_union ▸ subset_union_left) e.disk_sdiff_image_eq_union
        (c.mem_cwSide_near_openCwArc hθ₁)
        (e.mem_cwSide_near_openCwArc (by simpa [e] using hθ₁)),
      hmap_side c.ccwSide e.ccwSide e.cwSide θ₂ c.ccwSide_isConnected e.ccwSide_isOpen
        e.cwSide_isOpen e.disjoint_cwSide_ccwSide.symm
        (c.disk_sdiff_image_eq_union ▸ subset_union_right)
        (by rw [union_comm, e.disk_sdiff_image_eq_union])
        (c.mem_ccwSide_near_openCwArc hθ₂)
        (e.mem_ccwSide_near_openCwArc (by simpa [e] using hθ₂))⟩
  obtain ⟨hφ_cw, hφ_ccw⟩ := hφ_side c rfl rfl
  have hφ_ccw_iff : ∀ u : ClosedDiskPt, u.1 ∈ c.ccwSide ↔ (φ u).1 ∈ e.ccwSide := fun u ↦ by
    refine ⟨hφ_ccw u, fun h2 ↦ ?_⟩
    have huD : u.1 ∈ Disk2D := (hφ_disk u).mpr (e.ccwSide_subset_disk h2)
    have huI : u.1 ∉ c.image := fun hI ↦
      disjoint_left.mp e.ccwSide_disjoint_image h2 ((hφ_img u).mp hI)
    rcases c.disk_sdiff_image_eq_union.subset ⟨huD, huI⟩ with h1 | h2'
    · exact (disjoint_left.mp e.disjoint_cwSide_ccwSide (hφ_cw u h1) h2).elim
    · exact h2'
  let zD : ClosedDiskPt := ⟨z, Metric.ball_subset_closedBall hz.2⟩
  let w₀ : ℂ := (φ zD).1
  have hw₀D : w₀ ∈ Disk2D := (hφ_disk zD).mp hz.2
  have hopen_pre : IsOpen ((Subtype.val : ClosedDiskPt → ℂ) ⁻¹' (U ∩ Disk2D)) :=
    (hU.inter Metric.isOpen_ball).preimage continuous_subtype_val
  have hopen_img : IsOpen (φ.symm ⁻¹' ((Subtype.val : ClosedDiskPt → ℂ) ⁻¹' (U ∩ Disk2D))) :=
    hopen_pre.preimage φ.symm.continuous
  have hw₀_mem : φ zD ∈ φ.symm ⁻¹' ((Subtype.val : ClosedDiskPt → ℂ) ⁻¹' (U ∩ Disk2D)) := by
    simp [zD, hzU, hz.2]
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hopen_img
  have hw₀W : w₀ ∈ W ∩ Disk2D := by
    refine ⟨?_, hw₀D⟩
    have : φ zD ∈ Subtype.val ⁻¹' W := hW_eq ▸ hw₀_mem
    exact this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hW_open.inter Metric.isOpen_ball) w₀ hw₀W
  let B : Set ℂ := Metric.ball w₀ r
  have hB_sub_D : B ⊆ Disk2D := hball.trans inter_subset_right
  let V : Set ℂ := Disk2D ∩ {y | ∃ hy : y ∈ ClosedDisk2D, (φ ⟨y, hy⟩).1 ∈ B}
  have hV_sub : V ⊆ U ∩ Disk2D := fun y ⟨hyD, hyC, hyB⟩ ↦ by
    have hmemW : φ ⟨y, hyC⟩ ∈ Subtype.val ⁻¹' W := (hball hyB).1
    rw [hW_eq] at hmemW
    simpa [φ.symm_apply_apply] using hmemW
  have hV_open : IsOpen V := by
    have hopen_sub : IsOpen (φ ⁻¹' ((Subtype.val : ClosedDiskPt → ℂ) ⁻¹' B)) :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).preimage φ.continuous
    obtain ⟨V', hV'_open, hV'_eq⟩ := isOpen_induced_iff.mp hopen_sub
    have hV_eq : V = Disk2D ∩ V' := by
      ext y
      simp only [V, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hyD, hyC, hyB⟩
        have h1 : (⟨y, hyC⟩ : ClosedDiskPt) ∈ φ ⁻¹' (Subtype.val ⁻¹' B) := hyB
        rw [← hV'_eq] at h1
        exact ⟨hyD, h1⟩
      · rintro ⟨hyD, hyV'⟩
        have hyC : y ∈ ClosedDisk2D := Metric.ball_subset_closedBall hyD
        have h1 : (⟨y, hyC⟩ : ClosedDiskPt) ∈ Subtype.val ⁻¹' V' := hyV'
        rw [hV'_eq] at h1
        exact ⟨hyD, hyC, h1⟩
    rw [hV_eq]; exact Metric.isOpen_ball.inter hV'_open
  have hzV : z ∈ V := ⟨hz.2, Metric.ball_subset_closedBall hz.2, Metric.mem_ball_self hr⟩
  have hBccw_conn : IsPreconnected (B ∩ e.ccwSide) :=
    ((convex_ball w₀ r).inter (convex_sides_euclideanChord _ _ _).2).isPreconnected
  have hVccw_eq : V ∩ c.ccwSide =
      Subtype.val '' (φ.symm '' ((Subtype.val : ClosedDiskPt → ℂ) ⁻¹' (B ∩ e.ccwSide))) := by
    ext y
    simp only [mem_inter_iff, mem_image, mem_preimage, V]
    constructor
    · rintro ⟨⟨hyD, hyC, hyB⟩, hyccw⟩
      refine ⟨⟨y, hyC⟩, ⟨φ ⟨y, hyC⟩, ⟨hyB, (hφ_ccw_iff ⟨y, hyC⟩).mp hyccw⟩,
        φ.symm_apply_apply _⟩, rfl⟩
    · rintro ⟨_, ⟨w, ⟨hwB, hwccw⟩, rfl⟩, rfl⟩
      have hccw : (φ.symm w).1 ∈ c.ccwSide := by
        rw [hφ_ccw_iff (φ.symm w), φ.apply_symm_apply]; exact hwccw
      exact ⟨⟨c.ccwSide_subset_disk hccw, (φ.symm w).2, by simpa using hwB⟩, hccw⟩
  refine ⟨V, hV_open, hzV, hV_sub, ?_⟩
  rw [hVccw_eq]
  have hpre : IsPreconnected ((Subtype.val : ClosedDiskPt → ℂ) ⁻¹' (B ∩ e.ccwSide)) := by
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
    have : Subtype.val '' ((Subtype.val : ClosedDiskPt → ℂ) ⁻¹' (B ∩ e.ccwSide)) =
        B ∩ e.ccwSide := image_preimage_eq_of_subset (by
      rw [Subtype.range_coe]
      exact inter_subset_left.trans (hB_sub_D.trans Metric.ball_subset_closedBall))
    rw [this]; exact hBccw_conn
  exact (hpre.image φ.symm φ.symm.continuous.continuousOn).image _
    continuous_subtype_val.continuousOn

/-! ### 2. Transversality `(C4)` and Projection Cyclic Order -/

/-- Two properly embedded disk curves `c` and `c'` intersect transversely if the interior trace of
`c` meets both open sides of `c'`. -/
def IntersectsTransversely (c c' : ProperDiskCurve) : Prop :=
  (c.diskTrace ∩ c'.cwSide).Nonempty ∧ (c.diskTrace ∩ c'.ccwSide).Nonempty

theorem intersectsTransversely_def (c c' : ProperDiskCurve) :
    IntersectsTransversely c c' ↔
      (c.diskTrace ∩ c'.cwSide).Nonempty ∧ (c.diskTrace ∩ c'.ccwSide).Nonempty := by
  rfl

private lemma side_exit_contradiction {L b c : ProperDiskCurve} {K : Set ℂ} {t₁ : I}
    (ht₁ : t₁ ∈ Ioo (0 : I) 1) (hz₁_c : L.toFun t₁ ∈ c.diskTrace)
    (hz₁_cl : L.toFun t₁ ∈ closure b.cwSide)
    (hlast : ∀ t : I, t₁ < t → L.toFun t ∉ b.cwSide)
    (htail : L.toFun '' Ioo t₁ 1 ⊆ c.ccwSide)
    (hside_sub : c.cwSide ⊆ b.ccwSide)
    (hK_closed : IsClosed K) (hz₁K : L.toFun t₁ ∉ K)
    (hb_sub : b.image ⊆ c.image ∪ K) (hc_sub : c.image ⊆ b.image ∪ K) : False := by
  obtain ⟨V, hV_open, hzV, hV_sub, hV_conn⟩ :=
    exists_nhds_inter_side_connected c hz₁_c hK_closed.isOpen_compl hz₁K
  have hVccw_sub : V ∩ c.ccwSide ⊆ b.cwSide ∪ b.ccwSide := fun w ⟨hwV, hwccw⟩ ↦ by
    rw [← b.disk_sdiff_image_eq_union]
    refine ⟨(hV_sub hwV).2, fun hwb ↦ ?_⟩
    rcases hb_sub hwb with hwc | hwK
    · exact disjoint_left.mp c.ccwSide_disjoint_image hwccw hwc
    · exact (hV_sub hwV).1 hwK
  have hmeet : ((V ∩ c.ccwSide) ∩ b.cwSide).Nonempty := by
    obtain ⟨w, hwV, hwb⟩ := mem_closure_iff.mp hz₁_cl V hV_open hzV
    refine ⟨w, ⟨hwV, ?_⟩, hwb⟩
    have hw_not_c : w ∉ c.image := fun hwc ↦ by
      rcases hc_sub hwc with hwb' | hwK
      · exact disjoint_left.mp b.cwSide_disjoint_image hwb hwb'
      · exact (hV_sub hwV).1 hwK
    rcases c.disk_sdiff_image_eq_union.subset ⟨(hV_sub hwV).2, hw_not_c⟩ with hcw | hccw
    · exact (disjoint_left.mp b.disjoint_cwSide_ccwSide hwb (hside_sub hcw)).elim
    · exact hccw
  have hVccw_in_b : V ∩ c.ccwSide ⊆ b.cwSide :=
    hV_conn.subset_left_of_subset_union b.cwSide_isOpen b.ccwSide_isOpen
      b.disjoint_cwSide_ccwSide hVccw_sub hmeet
  have hcont : ContinuousAt L.toFun t₁ := L.continuous_toFun.continuousAt
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp (hV_open.preimage L.continuous_toFun) t₁ hzV
  let r : ℝ := min ((t₁ : ℝ) + δ / 2) (((t₁ : ℝ) + 1) / 2)
  have ht₁_lt1 : (t₁ : ℝ) < 1 := ht₁.2
  have hr_gt : (t₁ : ℝ) < r := lt_min (by linarith) (by linarith)
  have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let t : I := ⟨r, le_trans t₁.2.1 hr_gt.le, hr_lt1.le⟩
  have ht_dist : dist t t₁ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]
    have : r ≤ (t₁ : ℝ) + δ / 2 := min_le_left _ _
    linarith
  have ht_memV : L.toFun t ∈ V := hδV (Metric.mem_ball.mpr ht_dist)
  have ht_memC : L.toFun t ∈ c.ccwSide := htail ⟨t, ⟨hr_gt, hr_lt1⟩, rfl⟩
  exact hlast t hr_gt (hVccw_in_b ⟨ht_memV, ht_memC⟩)

namespace CurveSystem

private lemma openCwArc_subset_openCwArc_of_le {a b c d : CirclePt}
    (hb : b ∈ openCwArc a d) (hc : c ∈ openCwArc a d)
    (hle : cwArcLen a b ≤ cwArcLen a c) :
    openCwArc b c ⊆ openCwArc a d := by
  intro θ hθ
  have h1 := mem_openCwArc_iff.mp hb
  have h2 := mem_openCwArc_iff.mp hc
  have h3 := mem_openCwArc_iff.mp hθ
  have hadd_bc := cwArcLen_add_of_le hle
  have hle_bθ : cwArcLen a b ≤ cwArcLen a θ := by
    by_contra hlt; push Not at hlt
    have hadd_θb := cwArcLen_add_of_le hlt.le
    have hsymm := cwArcLen_add_symm (openCwArc.ne_left hθ).symm
    have hlt2 := cwArcLen_lt_two_pi a d
    linarith [cwArcLen_nonneg a θ]
  have hadd_aθ := cwArcLen_add_of_le hle_bθ
  exact mem_openCwArc_iff.mpr ⟨by linarith, by linarith⟩

private lemma alternatingOnCircle_of_inter_diskTrace_nonempty_aux (𝒞 : CurveSystem)
    {c₁ c₂ : ProperDiskCurve} (hc₁ : 𝒞.Represents c₁) (hc₂ : 𝒞.Represents c₂)
    (hne : c₁.image ≠ c₂.image) (x : DiskPt) (hx₁ : x.1 ∈ c₁.image) (hx₂ : x.1 ∈ c₂.image)
    (hξ : c₁.startPt ∈ openCwArc c₂.startPt c₂.endPt)
    (hξ' : c₁.endPt ∈ openCwArc c₂.startPt c₂.endPt)
    (hord : cwArcLen c₂.startPt c₁.startPt < cwArcLen c₂.startPt c₁.endPt) : False := by
  set η := c₂.startPt
  set η' := c₂.endPt
  set ξ := c₁.startPt
  set ξ' := c₁.endPt
  have hηξ : η ≠ ξ := (openCwArc.ne_left hξ).symm
  have hξ'η' : ξ' ≠ η' := openCwArc.ne_right hξ'
  have hηξ_pos := (mem_openCwArc_iff.mp hξ).1
  have hξ'η'_lt := (mem_openCwArc_iff.mp hξ').2
  have hsub_c₁ : c₁.image ∩ c₂.image = {x.1} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hx₁, hx₂⟩, fun z hz ↦
      𝒞.inter_subsingleton_of_image_ne hc₁ hc₂ hne hz ⟨hx₁, hx₂⟩⟩
  have hη_open : η ∈ openCwArc ξ' ξ := by
    have h1 := cwArcLen_add_of_le hord.le
    have h2 := cwArcLen_add_of_le hξ'η'_lt.le
    have hs1 := cwArcLen_add_symm c₁.startPt_ne_endPt
    have hs2 := cwArcLen_add_symm hηξ
    have hadd_ξ'η : cwArcLen ξ' η = 2 * Real.pi - cwArcLen η ξ' := by
      have hs3 := cwArcLen_add_symm (openCwArc.ne_left hξ').symm; linarith
    exact mem_openCwArc_iff.mpr ⟨by linarith [cwArcLen_lt_two_pi η η'], by linarith⟩
  have hη'_open : η' ∈ openCwArc ξ' ξ := by
    have h1 := cwArcLen_add_of_le hord.le
    have h2 := cwArcLen_add_of_le hξ'η'_lt.le
    have hs1 := cwArcLen_add_symm c₁.startPt_ne_endPt
    have hlt2 := cwArcLen_lt_two_pi η η'
    exact mem_openCwArc_iff.mpr ⟨by linarith, by linarith⟩
  have hsub_ξξ'_ξη : openCwArc ξ ξ' ⊆ openCwArc ξ η := by
    intro w hw
    have h1 := cwArcLen_add_of_le hord.le
    have hs := cwArcLen_add_symm hηξ
    have hw' := mem_openCwArc_iff.mp hw
    have hlt2 := cwArcLen_lt_two_pi η η'
    exact mem_openCwArc_iff.mpr ⟨hw'.1, by linarith⟩
  have hsub_η'η_ξη : openCwArc η' η ⊆ openCwArc ξ η := by
    intro w hw
    have hs1 := cwArcLen_add_symm hηξ
    have hs2 := cwArcLen_add_symm c₂.startPt_ne_endPt
    have hw' := mem_openCwArc_iff.mp hw
    have hadd_η'w := cwArcLen_add_of_le hw'.2.le
    have hle_w : cwArcLen ξ η' ≤ cwArcLen ξ w := by
      have h1 := cwArcLen_add_of_le hord.le
      have h2 := cwArcLen_add_of_le hξ'η'_lt.le
      have h3 := cwArcLen_add_of_le (mem_openCwArc_iff.mp hξ).2.le
      have h4 := cwArcLen_add_of_le (show cwArcLen ξ η' ≤ cwArcLen ξ η by linarith)
      by_contra hlt; push Not at hlt
      have h5 := cwArcLen_add_of_le hlt.le
      have hsymm := cwArcLen_add_symm (openCwArc.ne_left hw).symm
      linarith [cwArcLen_nonneg ξ w, cwArcLen_lt_two_pi η η']
    have hadd_ξw := cwArcLen_add_of_le hle_w
    have h3 := cwArcLen_add_of_le (mem_openCwArc_iff.mp hξ).2.le
    exact mem_openCwArc_iff.mpr ⟨by linarith, by linarith⟩
  have hsub_ξ'η'_ξη : openCwArc ξ' η' ⊆ openCwArc ξ η := by
    intro w hw
    have h1 := cwArcLen_add_of_le hξ'η'_lt.le
    have hw' := mem_openCwArc_iff.mp hw
    have hle : cwArcLen η ξ' ≤ cwArcLen η w := by
      by_contra hlt; push Not at hlt
      have h2 := cwArcLen_add_of_le hlt.le
      have hs := cwArcLen_add_symm (openCwArc.ne_left hw).symm
      linarith [cwArcLen_nonneg η w, cwArcLen_lt_two_pi η η']
    have h3 := cwArcLen_add_of_le hle
    have hle2 : cwArcLen η ξ ≤ cwArcLen η w := by linarith
    have h4 := cwArcLen_add_of_le hle2
    have hs := cwArcLen_add_symm hηξ
    have hlt2 := cwArcLen_lt_two_pi η η'
    exact mem_openCwArc_iff.mpr ⟨by linarith, by linarith⟩
  have hsub_ξ'η'_ξ'ξ : openCwArc ξ' η' ⊆ openCwArc ξ' ξ := by
    intro w hw
    have hw' := mem_openCwArc_iff.mp hw
    have hη'' := mem_openCwArc_iff.mp hη'_open
    exact mem_openCwArc_iff.mpr ⟨hw'.1, hw'.2.trans hη''.2⟩
  have hsub_ξ'η'_ηη' : openCwArc ξ' η' ⊆ openCwArc η η' := by
    intro w hw
    have h1 := cwArcLen_add_of_le hξ'η'_lt.le
    have hw' := mem_openCwArc_iff.mp hw
    have hle : cwArcLen η ξ' ≤ cwArcLen η w := by
      by_contra hlt; push Not at hlt
      have h2 := cwArcLen_add_of_le hlt.le
      have hs := cwArcLen_add_symm (openCwArc.ne_left hw).symm
      linarith [cwArcLen_nonneg η w, cwArcLen_lt_two_pi η η']
    have h3 := cwArcLen_add_of_le hle
    exact mem_openCwArc_iff.mpr ⟨by linarith, by linarith⟩
  have hray_in_side : ∀ {d e : ProperDiskCurve} {θ : CirclePt},
      𝒞.Represents d → d.image ∩ e.image = {x.1} → x.1 ∈ d.image →
      θ ∈ d.endpoints → θ ∈ openCwArc e.startPt e.endPt →
      𝒞.halfOpenRay x θ \ {x.1} ⊆ e.cwSide := by
    intro d e θ hd hde hxd hθd hθe
    let g := 𝒞.curveFrom x θ
    let s := Classical.choose (𝒞.mem_curveFrom x θ)
    have hs_eq : g.toFun s = x.1 := Classical.choose_spec (𝒞.mem_curveFrom x θ)
    have hs_ioo : s ∈ Ioo (0 : I) 1 := (g.toFun_mem_disk_iff s).mp (hs_eq ▸ x.2)
    have hs_pos : (0 : ℝ) < s := hs_ioo.1
    have hg_img : g.image = d.image :=
      𝒞.unique_of_disk_circle' (𝒞.curveFrom_represents x θ) hd x.2 (𝒞.mem_curveFrom x θ)
        (by rw [ProperDiskCurve.endpoints_def, curveFrom_startPt]; exact Or.inl rfl) hxd hθd
    have hray_eq : 𝒞.halfOpenRay x θ \ {x.1} = g.toFun '' Ioo (0 : I) s := by
      ext z
      change z ∈ g.halfOpenSubrayToStart s \ {x.1} ↔ z ∈ g.toFun '' Ioo (0 : I) s
      simp only [ProperDiskCurve.halfOpenSubrayToStart_def, Set.mem_sdiff, mem_image, mem_Ioc,
        mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨⟨u, ⟨hu0, hus⟩, rfl⟩, hne'⟩
        exact ⟨u, ⟨hu0, lt_of_le_of_ne hus (fun e ↦ hne' (e ▸ hs_eq))⟩, rfl⟩
      · rintro ⟨u, ⟨hu0, hus⟩, rfl⟩
        exact ⟨⟨u, ⟨hu0, hus.le⟩, rfl⟩, fun e ↦ hus.ne (g.injective_toFun (e.trans hs_eq.symm))⟩
    rw [hray_eq]
    have hconn : IsPreconnected (g.toFun '' Ioo (0 : I) s) :=
      (isConnected_Ioo hs_ioo.1).isPreconnected.image g.toFun g.continuous_toFun.continuousOn
    have hsub : g.toFun '' Ioo (0 : I) s ⊆ e.cwSide ∪ e.ccwSide := by
      rintro _ ⟨u, ⟨hu0, hus⟩, rfl⟩
      rw [← e.disk_sdiff_image_eq_union]
      refine ⟨g.toFun_mem_disk_of_mem_Ioo ⟨hu0, hus.trans hs_ioo.2⟩, fun hze ↦ ?_⟩
      have hzd : g.toFun u ∈ d.image := hg_img ▸ ⟨u, rfl⟩
      have hzx : g.toFun u = x.1 := mem_singleton_iff.mp (hde ▸ ⟨hzd, hze⟩)
      exact hus.ne (g.injective_toFun (hzx.trans hs_eq.symm))
    obtain ⟨δ, hδ, hzero⟩ := ProperDiskCurve.eventually_mem_cwSide_at_zero (c₁ := e) (c₂ := g)
      (by dsimp only [g]; rw [curveFrom_startPt]; exact hθe)
    let u₀ : I := ⟨min (δ / 2) ((s : ℝ) / 2), by positivity,
      le_trans (min_le_right _ _) (by linarith [s.2.2])⟩
    have hu₀0 : (0 : ℝ) < u₀ := lt_min (by linarith) (by linarith)
    have hu₀s : (u₀ : ℝ) < s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hmeet : (g.toFun '' Ioo (0 : I) s ∩ e.cwSide).Nonempty :=
      ⟨g.toFun u₀, ⟨u₀, ⟨hu₀0, hu₀s⟩, rfl⟩,
        hzero u₀ hu₀0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
    exact hconn.subset_left_of_subset_union e.cwSide_isOpen e.ccwSide_isOpen
      e.disjoint_cwSide_ccwSide hsub hmeet
  have hray_ξ_in : 𝒞.halfOpenRay x ξ \ {x.1} ⊆ c₂.cwSide :=
    hray_in_side hc₁ hsub_c₁ hx₁ c₁.startPt_mem_endpoints hξ
  have hray_η_in : 𝒞.halfOpenRay x η \ {x.1} ⊆ c₁.ccwSide := by
    have h := hray_in_side (d := c₂) (e := c₁.reverse) hc₂
      (by rw [ProperDiskCurve.image_reverse, inter_comm]; exact hsub_c₁) hx₂
      c₂.startPt_mem_endpoints (by simpa using hη_open)
    simpa using h
  let b : ProperDiskCurve := 𝒞.bentCurve x hηξ
  have hb_start : b.startPt = η := 𝒞.bentCurve_startPt x hηξ
  have hb_end : b.endPt = ξ := 𝒞.bentCurve_endPt x hηξ
  have hb_img : b.image = 𝒞.closedRay x η ∪ 𝒞.closedRay x ξ := 𝒞.bentCurve_image x hηξ
  have hray_sub_img : ∀ {d : ProperDiskCurve} {θ : CirclePt}, 𝒞.Represents d → x.1 ∈ d.image →
      θ ∈ d.endpoints → 𝒞.closedRay x θ ⊆ d.image := by
    intro d θ hd hxd hθd z hz
    have hg : (𝒞.curveFrom x θ).image = d.image :=
      𝒞.unique_of_disk_circle' (𝒞.curveFrom_represents x θ) hd x.2 (𝒞.mem_curveFrom x θ)
        (by rw [ProperDiskCurve.endpoints_def, curveFrom_startPt]; exact Or.inl rfl) hxd hθd
    obtain ⟨u, _, rfl⟩ := hz
    exact hg ▸ ⟨u, rfl⟩
  have hray_η_c₂ : 𝒞.closedRay x η ⊆ c₂.image :=
    hray_sub_img hc₂ hx₂ c₂.startPt_mem_endpoints
  have hray_η'_c₂ : 𝒞.closedRay x η' ⊆ c₂.image :=
    hray_sub_img hc₂ hx₂ c₂.endPt_mem_endpoints
  have hray_ξ_c₁ : 𝒞.closedRay x ξ ⊆ c₁.image :=
    hray_sub_img hc₁ hx₁ c₁.startPt_mem_endpoints
  have hray_ξ'_c₁ : 𝒞.closedRay x ξ' ⊆ c₁.image :=
    hray_sub_img hc₁ hx₁ c₁.endPt_mem_endpoints
  have hc₁_eq_rays : c₁.image = 𝒞.closedRay x ξ ∪ 𝒞.closedRay x ξ' := by
    have hproj : 𝒞.projPt x ξ = ξ' :=
      𝒞.projPt_eq_of_represents hc₁ hx₁ c₁.endpoints_def
    have hg : (𝒞.curveFrom x ξ).image = c₁.image :=
      𝒞.unique_of_disk_circle' (𝒞.curveFrom_represents x ξ) hc₁ x.2 (𝒞.mem_curveFrom x ξ)
        (by rw [ProperDiskCurve.endpoints_def, curveFrom_startPt]; exact Or.inl rfl)
        hx₁ c₁.startPt_mem_endpoints
    rw [← hg, 𝒞.curveFrom_image_eq_union_closedRays x ξ, hproj]
  have hc₂_eq_rays : c₂.image = 𝒞.closedRay x η ∪ 𝒞.closedRay x η' := by
    have hproj : 𝒞.projPt x η = η' :=
      𝒞.projPt_eq_of_represents hc₂ hx₂ c₂.endpoints_def
    have hg : (𝒞.curveFrom x η).image = c₂.image :=
      𝒞.unique_of_disk_circle' (𝒞.curveFrom_represents x η) hc₂ x.2 (𝒞.mem_curveFrom x η)
        (by rw [ProperDiskCurve.endpoints_def, curveFrom_startPt]; exact Or.inl rfl)
        hx₂ c₂.startPt_mem_endpoints
    rw [← hg, 𝒞.curveFrom_image_eq_union_closedRays x η, hproj]
  have hdisk_near : ∀ (w : CirclePt) (r : ℝ), 0 < r →
      (Metric.ball w.1 r ∩ Disk2D).Nonempty := by
    intro w r hr
    let ρ := min r 1 / 2
    have hρ0 : 0 < ρ := by dsimp only [ρ]; positivity
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith [min_le_right r 1]
    refine ⟨(1 - ρ) • w.1, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : (1 - ρ) • w.1 - w.1 = (-ρ) • w.1 := by rw [sub_smul, one_smul, neg_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hρ0, circlePt_norm, mul_one]
      dsimp only [ρ]; linarith [min_le_left r 1]
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith), circlePt_norm,
        mul_one]
      linarith
  have hc₁cw_sub : c₁.cwSide ⊆ b.ccwSide := by
    have hsub : c₁.cwSide ⊆ b.cwSide ∪ b.ccwSide := fun w hw ↦ by
      rw [← b.disk_sdiff_image_eq_union]
      refine ⟨c₁.cwSide_subset_disk hw, fun hwb ↦ ?_⟩
      rcases hb_img ▸ hwb with hwη | hwξ
      · by_cases hwx : w = x.1
        · exact disjoint_left.mp c₁.cwSide_disjoint_image hw (hwx ▸ hx₁)
        · have hw_half : w ∈ 𝒞.halfOpenRay x η := by
            rw [𝒞.halfOpenRay_eq_closedRay_sdiff]
            refine ⟨hwη, fun hwe ↦ ?_⟩
            have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (c₁.cwSide_subset_disk hw)
            have h2 : ‖w‖ = 1 := (mem_singleton_iff.mp hwe) ▸ circlePt_norm η
            linarith
          exact disjoint_left.mp c₁.disjoint_cwSide_ccwSide hw (hray_η_in ⟨hw_half, hwx⟩)
      · exact disjoint_left.mp c₁.cwSide_disjoint_image hw (hray_ξ_c₁ hwξ)
    obtain ⟨w, hw⟩ := exists_mem_openCwArc c₁.startPt_ne_endPt
    obtain ⟨r₁, hr₁, hb₁⟩ := c₁.mem_cwSide_near_openCwArc hw
    obtain ⟨r₂, hr₂, hb₂⟩ := b.mem_ccwSide_near_openCwArc (by
      rw [hb_start, hb_end]; exact hsub_ξξ'_ξη hw)
    obtain ⟨p, hpB, hpD⟩ := hdisk_near w (min r₁ r₂) (lt_min hr₁ hr₂)
    have hmeet : (c₁.cwSide ∩ b.ccwSide).Nonempty :=
      ⟨p, hb₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hpB, hpD⟩,
        hb₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hpB, hpD⟩⟩
    exact c₁.cwSide_isConnected.isPreconnected.subset_right_of_subset_union
      b.cwSide_isOpen b.ccwSide_isOpen b.disjoint_cwSide_ccwSide hsub hmeet
  have hc₂ccw_sub : c₂.ccwSide ⊆ b.ccwSide := by
    have hsub : c₂.ccwSide ⊆ b.cwSide ∪ b.ccwSide := fun w hw ↦ by
      rw [← b.disk_sdiff_image_eq_union]
      refine ⟨c₂.ccwSide_subset_disk hw, fun hwb ↦ ?_⟩
      rcases hb_img ▸ hwb with hwη | hwξ
      · exact disjoint_left.mp c₂.ccwSide_disjoint_image hw (hray_η_c₂ hwη)
      · by_cases hwx : w = x.1
        · exact disjoint_left.mp c₂.ccwSide_disjoint_image hw (hwx ▸ hx₂)
        · have hw_half : w ∈ 𝒞.halfOpenRay x ξ := by
            rw [𝒞.halfOpenRay_eq_closedRay_sdiff]
            refine ⟨hwξ, fun hwe ↦ ?_⟩
            have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (c₂.ccwSide_subset_disk hw)
            have h2 : ‖w‖ = 1 := (mem_singleton_iff.mp hwe) ▸ circlePt_norm ξ
            linarith
          exact disjoint_right.mp c₂.disjoint_cwSide_ccwSide hw (hray_ξ_in ⟨hw_half, hwx⟩)
    obtain ⟨w, hw⟩ := exists_mem_openCwArc c₂.startPt_ne_endPt.symm
    obtain ⟨r₁, hr₁, hb₁⟩ := c₂.mem_ccwSide_near_openCwArc hw
    obtain ⟨r₂, hr₂, hb₂⟩ := b.mem_ccwSide_near_openCwArc (by
      rw [hb_start, hb_end]; exact hsub_η'η_ξη hw)
    obtain ⟨p, hpB, hpD⟩ := hdisk_near w (min r₁ r₂) (lt_min hr₁ hr₂)
    have hmeet : (c₂.ccwSide ∩ b.ccwSide).Nonempty :=
      ⟨p, hb₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hpB, hpD⟩,
        hb₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hpB, hpD⟩⟩
    exact c₂.ccwSide_isConnected.isPreconnected.subset_right_of_subset_union
      b.cwSide_isOpen b.ccwSide_isOpen b.disjoint_cwSide_ccwSide hsub hmeet
  have hclaim : ∀ {θ θ' : CirclePt}, θ ∈ openCwArc η ξ → θ' ∈ openCwArc ξ' η' →
      ∀ hθθ' : θ ≠ θ', x.1 ∈ (𝒞.line hθθ').image := by
    intro θ θ' hθ hθ' hθθ'
    let L := 𝒞.line hθθ'
    have hL_rep : 𝒞.Represents L := 𝒞.line_represents hθθ'
    have hL_start : L.startPt = θ := 𝒞.line_startPt hθθ'
    have hL_end : L.endPt = θ' := 𝒞.line_endPt hθθ'
    obtain ⟨δ₁, hδ₁, hzero⟩ := ProperDiskCurve.eventually_mem_cwSide_at_zero (c₁ := b) (c₂ := L)
      (by rw [hb_start, hb_end, hL_start]; exact hθ)
    obtain ⟨δ₂, hδ₂, hone⟩ := ProperDiskCurve.eventually_mem_ccwSide_at_one (c₁ := b) (c₂ := L)
      (by rw [hb_start, hb_end, hL_end]; exact hsub_ξ'η'_ξη hθ')
    let S : Set ℝ := Subtype.val '' {t : I | L.toFun t ∈ b.cwSide}
    have hS_ne : S.Nonempty := by
      let u : I := ⟨min (δ₁ / 2) (1 / 2), by positivity,
        le_trans (min_le_right _ _) (by norm_num)⟩
      have hu0 : (0 : ℝ) < u := lt_min (by linarith) (by norm_num)
      exact ⟨u.1, u, hzero u hu0 (lt_of_le_of_lt (min_le_left _ _) (by linarith)), rfl⟩
    have hS_ub : ∀ r ∈ S, r ≤ 1 - min (δ₂ / 2) (1 / 2) := by
      rintro _ ⟨t, ht, rfl⟩
      by_contra hgt; push Not at hgt
      have ht1 : (t : ℝ) < 1 := (L.toFun_mem_disk_iff t).mp (b.cwSide_subset_disk ht) |>.2
      have ht_lo : 1 - δ₂ < (t : ℝ) := by linarith [min_le_left (δ₂ / 2) (1 / 2)]
      exact disjoint_left.mp b.disjoint_cwSide_ccwSide ht (hone t ht_lo ht1)
    let r₁ : ℝ := sSup S
    have hr₁_pos : 0 < r₁ := by
      obtain ⟨r, ⟨t, ht, rfl⟩⟩ := hS_ne
      have ht0 : 0 < (t : ℝ) := ((L.toFun_mem_disk_iff t).mp (b.cwSide_subset_disk ht)).1
      exact lt_of_lt_of_le ht0 (le_csSup ⟨_, hS_ub⟩ ⟨t, ht, rfl⟩)
    have hr₁_lt1 : r₁ < 1 := by
      have hle : r₁ ≤ 1 - min (δ₂ / 2) (1 / 2) := csSup_le hS_ne hS_ub
      have hpos : 0 < min (δ₂ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      linarith
    let t₁ : I := ⟨r₁, hr₁_pos.le, hr₁_lt1.le⟩
    have ht₁_ioo : t₁ ∈ Ioo (0 : I) 1 := ⟨hr₁_pos, hr₁_lt1⟩
    have hlast : ∀ t : I, t₁ < t → L.toFun t ∉ b.cwSide := fun t ht hmem ↦
      not_lt.mpr (le_csSup ⟨_, hS_ub⟩ ⟨t, hmem, rfl⟩) ht
    have hz₁_cl : L.toFun t₁ ∈ closure b.cwSide := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδball⟩ :=
        Metric.continuousAt_iff.mp L.continuous_toFun.continuousAt ε hε
      obtain ⟨r, ⟨t, ht, rfl⟩, hr_gt⟩ := (lt_csSup_iff ⟨_, hS_ub⟩ hS_ne).mp
        (show r₁ - δ < r₁ by linarith)
      have hr_le : (t : ℝ) ≤ r₁ := le_csSup ⟨_, hS_ub⟩ ⟨t, ht, rfl⟩
      refine ⟨L.toFun t, ht, ?_⟩
      rw [dist_comm]
      exact hδball (by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
    have hz₁_not : L.toFun t₁ ∉ b.cwSide := by
      intro hmem
      obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp
        (b.cwSide_isOpen.preimage L.continuous_toFun) t₁ hmem
      let u : I := ⟨min (r₁ + δ / 2) ((r₁ + 1) / 2), by positivity,
        le_trans (min_le_right _ _) (by linarith)⟩
      have hu_gt : r₁ < (u : ℝ) := lt_min (by linarith) (by linarith)
      have hu_mem : L.toFun u ∈ b.cwSide := hδball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
        linarith [min_le_left (r₁ + δ / 2) ((r₁ + 1) / 2)])
      exact hlast u hu_gt hu_mem
    have hz₁_fr : L.toFun t₁ ∈ frontier b.cwSide :=
      ⟨hz₁_cl, by rwa [b.cwSide_isOpen.interior_eq]⟩
    have hz₁_D : L.toFun t₁ ∈ Disk2D := L.toFun_mem_disk_of_mem_Ioo ht₁_ioo
    have hz₁_b : L.toFun t₁ ∈ b.image := by
      rcases b.frontier_cwSide ▸ hz₁_fr with ⟨w, _, hweq⟩ | hb_mem
      · exfalso
        have h1 : ‖L.toFun t₁‖ < 1 := mem_ball_zero_iff.mp hz₁_D
        have h2 : ‖L.toFun t₁‖ = 1 := hweq ▸ circlePt_norm w
        linarith
      · exact hb_mem
    by_contra hx_not
    have hz₁_ne_x : L.toFun t₁ ≠ x.1 := fun e ↦ hx_not ⟨t₁, e⟩
    have hclosedRay_closed : ∀ θ₀ : CirclePt, IsClosed (𝒞.closedRay x θ₀) := fun θ₀ ↦
      (isCompact_Icc.image (𝒞.curveFrom x θ₀).continuous_toFun).isClosed
    have hL_ne_c₁ : L.image ≠ c₁.image := fun heq ↦ by
      have hm : θ ∈ c₁.endpoints := by
        rw [← ProperDiskCurve.endpoints_eq_of_image_eq heq, ProperDiskCurve.endpoints_def,
          hL_start]
        exact Or.inl rfl
      rcases hm with rfl | rfl
      · exact openCwArc.ne_right hθ rfl
      · have h1 := (mem_openCwArc_iff.mp hθ).2
        linarith
    have hL_ne_c₂ : L.image ≠ c₂.image := fun heq ↦ by
      have hm : θ ∈ c₂.endpoints := by
        rw [← ProperDiskCurve.endpoints_eq_of_image_eq heq, ProperDiskCurve.endpoints_def,
          hL_start]
        exact Or.inl rfl
      rcases hm with rfl | rfl
      · exact openCwArc.ne_left hθ rfl
      · have h1 := (mem_openCwArc_iff.mp hθ).2
        have h2 := (mem_openCwArc_iff.mp hξ).2
        linarith
    have htail_in : ∀ (d : ProperDiskCurve), 𝒞.Represents d → L.image ≠ d.image →
        L.toFun t₁ ∈ d.image → θ' ∈ openCwArc d.endPt d.startPt →
        L.toFun '' Ioo t₁ 1 ⊆ d.ccwSide := by
      intro d hd hLd hz₁d hθ'd
      have hconn : IsPreconnected (L.toFun '' Ioo t₁ 1) :=
        (isConnected_Ioo ht₁_ioo.2).isPreconnected.image L.toFun L.continuous_toFun.continuousOn
      have hsub : L.toFun '' Ioo t₁ 1 ⊆ d.cwSide ∪ d.ccwSide := by
        rintro _ ⟨u, hu, rfl⟩
        rw [← d.disk_sdiff_image_eq_union]
        refine ⟨L.toFun_mem_disk_of_mem_Ioo ⟨ht₁_ioo.1.trans hu.1, hu.2⟩, fun hud ↦ ?_⟩
        have heq := 𝒞.inter_subsingleton_of_image_ne hL_rep hd hLd ⟨⟨u, rfl⟩, hud⟩
          ⟨⟨t₁, rfl⟩, hz₁d⟩
        exact hu.1.ne' (L.injective_toFun heq)
      obtain ⟨δ, hδ, hnear⟩ := ProperDiskCurve.eventually_mem_ccwSide_at_one (c₁ := d) (c₂ := L)
        (by rw [hL_end]; exact hθ'd)
      let u : I := ⟨max (1 - δ / 2) ((r₁ + 1) / 2), by
        have : (0 : ℝ) ≤ (r₁ + 1) / 2 := by linarith
        exact le_trans this (le_max_right _ _),
        max_le (by linarith) (by linarith)⟩
      have hu_gt : (t₁ : ℝ) < u := lt_of_lt_of_le (by change r₁ < (r₁ + 1) / 2; linarith)
        (le_max_right _ _)
      have hu_lt1 : (u : ℝ) < 1 := max_lt (by linarith) (by linarith)
      have hmeet : (L.toFun '' Ioo t₁ 1 ∩ d.ccwSide).Nonempty :=
        ⟨L.toFun u, ⟨u, ⟨hu_gt, hu_lt1⟩, rfl⟩,
          hnear u (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hu_lt1⟩
      exact hconn.subset_right_of_subset_union d.cwSide_isOpen d.ccwSide_isOpen
        d.disjoint_cwSide_ccwSide hsub hmeet
    rcases hb_img ▸ hz₁_b with hz₁η | hz₁ξ
    · have hK_cl : IsClosed (𝒞.closedRay x ξ ∪ 𝒞.closedRay x η') :=
        (hclosedRay_closed ξ).union (hclosedRay_closed η')
      have hz₁_notK : L.toFun t₁ ∉ 𝒞.closedRay x ξ ∪ 𝒞.closedRay x η' := by
        rintro (hξm | hη'm)
        · exact hz₁_ne_x (mem_singleton_iff.mp
            (𝒞.closedRay_inter_closedRay_eq_singleton x hηξ ▸ ⟨hz₁η, hξm⟩))
        · exact hz₁_ne_x (mem_singleton_iff.mp
            (𝒞.closedRay_inter_closedRay_eq_singleton x c₂.startPt_ne_endPt ▸ ⟨hz₁η, hη'm⟩))
      exact side_exit_contradiction (c := c₂.reverse) ht₁_ioo
        ⟨by simpa using hray_η_c₂ hz₁η, hz₁_D⟩ hz₁_cl hlast
        (htail_in c₂.reverse hc₂.reverse (by simpa using hL_ne_c₂) (by simpa using hray_η_c₂ hz₁η)
          (by simpa using hsub_ξ'η'_ηη' hθ'))
        (by simpa using hc₂ccw_sub) hK_cl hz₁_notK
        (by
          rw [hb_img, ProperDiskCurve.image_reverse]
          exact union_subset (hray_η_c₂.trans subset_union_left)
            (subset_union_left.trans subset_union_right))
        (by
          rw [ProperDiskCurve.image_reverse, hc₂_eq_rays, hb_img]
          exact union_subset (subset_union_left.trans subset_union_left)
            (subset_union_right.trans subset_union_right))
    · have hK_cl : IsClosed (𝒞.closedRay x η ∪ 𝒞.closedRay x ξ') :=
        (hclosedRay_closed η).union (hclosedRay_closed ξ')
      have hz₁_notK : L.toFun t₁ ∉ 𝒞.closedRay x η ∪ 𝒞.closedRay x ξ' := by
        rintro (hηm | hξ'm)
        · exact hz₁_ne_x (mem_singleton_iff.mp
            (𝒞.closedRay_inter_closedRay_eq_singleton x hηξ ▸ ⟨hηm, hz₁ξ⟩))
        · exact hz₁_ne_x (mem_singleton_iff.mp
            (𝒞.closedRay_inter_closedRay_eq_singleton x c₁.startPt_ne_endPt ▸ ⟨hz₁ξ, hξ'm⟩))
      exact side_exit_contradiction (c := c₁) ht₁_ioo ⟨hray_ξ_c₁ hz₁ξ, hz₁_D⟩ hz₁_cl hlast
        (htail_in c₁ hc₁ hL_ne_c₁ (hray_ξ_c₁ hz₁ξ) (hsub_ξ'η'_ξ'ξ hθ'))
        hc₁cw_sub hK_cl hz₁_notK
        (by
          rw [hb_img]
          exact union_subset (subset_union_left.trans subset_union_right)
            (hray_ξ_c₁.trans subset_union_left))
        (by
          rw [hc₁_eq_rays, hb_img]
          exact union_subset (subset_union_right.trans subset_union_left)
            (subset_union_right.trans subset_union_right))
  obtain ⟨θ, hθ⟩ := exists_mem_openCwArc hηξ
  obtain ⟨θ₁, θ₂, hθ₁, hθ₂, h₁₂⟩ := exists_two_mem_openCwArc hξ'η'
  have hθ_ne : ∀ θ' ∈ openCwArc ξ' η', θ ≠ θ' := fun θ' hθ' heq ↦ by
    subst heq
    have h1 := (mem_openCwArc_iff.mp hθ).2
    have h2 := (mem_openCwArc_iff.mp (hsub_ξ'η'_ηη' hθ')).1
    have h3 := (mem_openCwArc_iff.mp hθ').2
    have hle : cwArcLen η ξ' ≤ cwArcLen η θ := by
      have h4 := cwArcLen_add_of_le hξ'η'_lt.le
      by_contra hlt; push Not at hlt
      have h5 := cwArcLen_add_of_le hlt.le
      have hs := cwArcLen_add_symm (openCwArc.ne_left hθ').symm
      linarith [cwArcLen_lt_two_pi η η']
    linarith
  have hne₁ : θ ≠ θ₁ := hθ_ne θ₁ hθ₁
  have hne₂ : θ ≠ θ₂ := hθ_ne θ₂ hθ₂
  have hxL₁ : x.1 ∈ (𝒞.line hne₁).diskTrace := ⟨hclaim hθ hθ₁ hne₁, x.2⟩
  have hxL₂ : x.1 ∈ (𝒞.line hne₂).diskTrace := ⟨hclaim hθ hθ₂ hne₂, x.2⟩
  have hemp := (𝒞.property_C5 hne₁ hne₂ h₁₂).1
  exact Set.eq_empty_iff_forall_notMem.mp hemp x.1 ⟨hxL₁, hxL₂⟩

theorem alternatingOnCircle_of_inter_diskTrace_nonempty (𝒞 : CurveSystem)
    {c₁ c₂ : ProperDiskCurve} (hc₁ : 𝒞.Represents c₁) (hc₂ : 𝒞.Represents c₂)
    (hne : c₁.image ≠ c₂.image) (hinter : (c₁.diskTrace ∩ c₂.diskTrace).Nonempty) :
    AlternatingOnCircle c₁.startPt c₁.endPt c₂.startPt c₂.endPt := by
  obtain ⟨x, ⟨hx₁, hxD⟩, ⟨hx₂, _⟩⟩ := hinter
  let xPt : DiskPt := ⟨x, hxD⟩
  have hsub := 𝒞.inter_subsingleton_of_image_ne hc₁ hc₂ hne
  have hdisj_end : ∀ ξ ∈ c₁.endpoints, ξ ∉ c₂.endpoints := fun ξ hξ₁ hξ₂ ↦ by
    have h1 : ξ.1 ∈ c₁.image := c₁.mem_image_circle_iff.mpr hξ₁
    have h2 : ξ.1 ∈ c₂.image := c₂.mem_image_circle_iff.mpr hξ₂
    have hxeq : ξ.1 = x := hsub ⟨h1, h2⟩ ⟨hx₁, hx₂⟩
    have hn1 : ‖x‖ = 1 := hxeq ▸ circlePt_norm ξ
    have hn2 : ‖x‖ < 1 := mem_ball_zero_iff.mp hxD
    linarith
  have hmem_open : ∀ ξ ∈ c₁.endpoints,
      ξ ∈ openCwArc c₂.startPt c₂.endPt ∨ ξ ∈ openCwArc c₂.endPt c₂.startPt := fun ξ hξ ↦ by
    have hns : ξ ≠ c₂.startPt := fun e ↦ hdisj_end ξ hξ (e ▸ c₂.startPt_mem_endpoints)
    have hne' : ξ ≠ c₂.endPt := fun e ↦ hdisj_end ξ hξ (e ▸ c₂.endPt_mem_endpoints)
    rcases (cwArc_union_cwArc_symm c₂.startPt_ne_endPt ▸ mem_univ ξ) with h1 | h2
    · exact Or.inl ⟨h1, by simp [hns, hne']⟩
    · exact Or.inr ⟨h2, by simp [hns, hne']⟩
  have hfail_same : ∀ (d₁ d₂ : ProperDiskCurve), 𝒞.Represents d₁ → 𝒞.Represents d₂ →
      d₁.image ≠ d₂.image → x ∈ d₁.image → x ∈ d₂.image →
      d₁.startPt ∈ openCwArc d₂.startPt d₂.endPt → d₁.endPt ∈ openCwArc d₂.startPt d₂.endPt →
      False := by
    intro d₁ d₂ hd₁ hd₂ hdne hxd₁ hxd₂ hs he
    rcases lt_trichotomy (cwArcLen d₂.startPt d₁.startPt) (cwArcLen d₂.startPt d₁.endPt) with
        hlt | heq | hgt
    · exact 𝒞.alternatingOnCircle_of_inter_diskTrace_nonempty_aux hd₁ hd₂ hdne xPt hxd₁ hxd₂
        hs he hlt
    · have hadd := cwArcLen_add_of_le heq.le
      have h0 : cwArcLen d₁.startPt d₁.endPt = 0 := by linarith
      exact d₁.startPt_ne_endPt (cwArcLen_eq_zero_iff.mp h0)
    · exact 𝒞.alternatingOnCircle_of_inter_diskTrace_nonempty_aux hd₁.reverse hd₂
        (by simpa using hdne) xPt (by simpa using hxd₁) hxd₂ (by simpa using he)
        (by simpa using hs) (by simpa using hgt)
  rcases hmem_open c₁.startPt c₁.startPt_mem_endpoints with hs1 | hs2 <;>
    rcases hmem_open c₁.endPt c₁.endPt_mem_endpoints with he1 | he2
  · exact (hfail_same c₁ c₂ hc₁ hc₂ hne hx₁ hx₂ hs1 he1).elim
  · exact AlternatingOnCircle.symm_pairs (Or.inl ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mpr
      ⟨c₂.startPt_ne_endPt, hs1, he2⟩))
  · exact AlternatingOnCircle.symm_pairs (Or.inr ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mpr
      ⟨c₂.startPt_ne_endPt, he1, hs2⟩))
  · exact (hfail_same c₁ c₂.reverse hc₁ hc₂.reverse (by simpa using hne) hx₁
      (by simpa using hx₂) (by simpa using hs2) (by simpa using he2)).elim

/-- Property `(C4)`: any two distinct curves in a curve system that intersect inside
$\mathbb{D}^2$ intersect transversely. -/
theorem property_C4 (𝒞 : CurveSystem) {c₁ c₂ : ProperDiskCurve}
    (hc₁ : 𝒞.Represents c₁) (hc₂ : 𝒞.Represents c₂) (hne : c₁.image ≠ c₂.image)
    (hinter : (c₁.diskTrace ∩ c₂.diskTrace).Nonempty) :
    IntersectsTransversely c₁ c₂ := by
  have halt := (𝒞.alternatingOnCircle_of_inter_diskTrace_nonempty hc₁ hc₂ hne hinter).symm_pairs
  have hmeets : ∀ {d : ProperDiskCurve},
      d.startPt ∈ openCwArc c₂.startPt c₂.endPt → d.endPt ∈ openCwArc c₂.endPt c₂.startPt →
        (d.diskTrace ∩ c₂.cwSide).Nonempty ∧ (d.diskTrace ∩ c₂.ccwSide).Nonempty := by
    intro d hs he
    obtain ⟨δ₁, hδ₁, h1⟩ := ProperDiskCurve.eventually_mem_cwSide_at_zero hs
    obtain ⟨δ₂, hδ₂, h2⟩ := ProperDiskCurve.eventually_mem_ccwSide_at_one he
    let t₁ : I := ⟨min (δ₁ / 2) (1 / 2), by positivity, le_trans (min_le_right _ _) (by norm_num)⟩
    let t₂ : I := ⟨max (1 - δ₂ / 2) (1 / 2), le_trans (by norm_num) (le_max_right _ _),
      max_le (by linarith) (by norm_num)⟩
    have ht₁0 : 0 < (t₁ : ℝ) := lt_min (by linarith) (by norm_num)
    have ht₁1 : (t₁ : ℝ) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht₂0 : 0 < (t₂ : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have ht₂1 : (t₂ : ℝ) < 1 := max_lt (by linarith) (by norm_num)
    refine ⟨⟨d.toFun t₁, ⟨⟨t₁, rfl⟩, d.toFun_mem_disk_of_mem_Ioo ⟨ht₁0, ht₁1⟩⟩,
        h1 t₁ ht₁0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩,
      ⟨d.toFun t₂, ⟨⟨t₂, rfl⟩, d.toFun_mem_disk_of_mem_Ioo ⟨ht₂0, ht₂1⟩⟩,
        h2 t₂ (lt_of_lt_of_le (by linarith) (le_max_left _ _)) ht₂1⟩⟩
  rcases halt with h1 | h2
  · obtain ⟨-, hs, he⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h1
    exact hmeets hs he
  · obtain ⟨-, hs, he⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h2
    simpa [IntersectsTransversely] using hmeets (d := c₁.reverse) (by simpa) (by simpa)

theorem inter_diskTrace_nonempty_iff_alternatingOnCircle (𝒞 : CurveSystem)
    {c₁ c₂ : ProperDiskCurve} (hc₁ : 𝒞.Represents c₁) (hc₂ : 𝒞.Represents c₂)
    (hne : c₁.image ≠ c₂.image) :
    (c₁.diskTrace ∩ c₂.diskTrace).Nonempty ↔
      AlternatingOnCircle c₁.startPt c₁.endPt c₂.startPt c₂.endPt :=
  ⟨𝒞.alternatingOnCircle_of_inter_diskTrace_nonempty hc₁ hc₂ hne,
    ProperDiskCurve.inter_diskTrace_nonempty_of_alternating⟩

theorem alternatingOnCircle_projPt (𝒞 : CurveSystem) (x : DiskPt) {θ₁ θ₂ : CirclePt}
    (h₁ : θ₂ ≠ θ₁) (h₂ : θ₂ ≠ 𝒞.projPt x θ₁) :
    AlternatingOnCircle θ₁ (𝒞.projPt x θ₁) θ₂ (𝒞.projPt x θ₂) := by
  have hne : (𝒞.curveFrom x θ₁).image ≠ (𝒞.curveFrom x θ₂).image := by
    intro himg
    have hend := ProperDiskCurve.endpoints_eq_of_image_eq himg
    have hm : θ₂ ∈ (𝒞.curveFrom x θ₁).endpoints := by
      rw [hend, ProperDiskCurve.endpoints_def, curveFrom_startPt]; exact Or.inl rfl
    rw [ProperDiskCurve.endpoints_def, curveFrom_startPt, ← projPt_def] at hm
    rcases hm with h | h
    · exact h₁ h
    · exact h₂ h
  have hinter : ((𝒞.curveFrom x θ₁).diskTrace ∩ (𝒞.curveFrom x θ₂).diskTrace).Nonempty :=
    ⟨x.1, ⟨𝒞.mem_curveFrom x θ₁, x.2⟩, ⟨𝒞.mem_curveFrom x θ₂, x.2⟩⟩
  simpa [projPt_def] using 𝒞.alternatingOnCircle_of_inter_diskTrace_nonempty
    (𝒞.curveFrom_represents x θ₁) (𝒞.curveFrom_represents x θ₂) hne hinter

theorem projPt_mem_openCwArc (𝒞 : CurveSystem) (x : DiskPt) {θ₁ θ₂ : CirclePt}
    (h : θ₂ ∈ openCwArc θ₁ (𝒞.projPt x θ₁)) :
    𝒞.projPt x θ₂ ∈ openCwArc (𝒞.projPt x θ₁) θ₁ := by
  have halt := 𝒞.alternatingOnCircle_projPt x (openCwArc.ne_left h) (openCwArc.ne_right h)
  rcases halt with h1 | h2
  · exact ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h1).2.2
  · exfalso
    have h2' := ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h2).2.2
    exact (not_mem_cwArc_iff (𝒞.projPt_ne_self x θ₁).symm (openCwArc.ne_left h)
      (openCwArc.ne_right h)).mpr h2'.1 h.1

theorem projPt_strictCyclicOrder (𝒞 : CurveSystem) (x : DiskPt) {θ₁ θ₂ θ₃ : CirclePt}
    (h₁₂ : θ₂ ∈ openCwArc θ₁ (𝒞.projPt x θ₁))
    (h₂₃ : θ₃ ∈ openCwArc θ₂ (𝒞.projPt x θ₁)) :
    𝒞.projPt x θ₃ ∈ openCwArc (𝒞.projPt x θ₂) θ₁ := by
  set y₁ := 𝒞.projPt x θ₁
  set y₂ := 𝒞.projPt x θ₂
  set y₃ := 𝒞.projPt x θ₃
  have hy₂ : y₂ ∈ openCwArc y₁ θ₁ := 𝒞.projPt_mem_openCwArc x h₁₂
  have hcyc : StrictCyclicOrder4 θ₁ θ₂ y₁ y₂ :=
    (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mpr ⟨(𝒞.projPt_ne_self x θ₁).symm, h₁₂, hy₂⟩
  have hθ₃_1 : θ₃ ∈ openCwArc θ₁ y₁ := by
    have h1 := mem_openCwArc_iff.mp h₁₂
    have h2 := mem_openCwArc_iff.mp h₂₃
    have hadd1 := cwArcLen_add_of_le h1.2.le
    have hle : cwArcLen θ₁ θ₂ ≤ cwArcLen θ₁ θ₃ := by
      by_contra hlt; push Not at hlt
      have hadd := cwArcLen_add_of_le hlt.le
      have hs := cwArcLen_add_symm (openCwArc.ne_left h₂₃).symm
      linarith [cwArcLen_nonneg θ₁ θ₃, cwArcLen_lt_two_pi θ₁ y₁]
    have hadd2 := cwArcLen_add_of_le hle
    exact mem_openCwArc_iff.mpr ⟨by linarith, by linarith⟩
  have hθ₃_2 : θ₃ ∈ openCwArc θ₂ y₂ := by
    have hy₁_in : y₁ ∈ openCwArc θ₂ y₂ :=
      ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp hcyc.rotate).2.1
    have h1 := mem_openCwArc_iff.mp h₂₃
    have h2 := mem_openCwArc_iff.mp hy₁_in
    exact mem_openCwArc_iff.mpr ⟨h1.1, h1.2.trans h2.2⟩
  have hy₃_1 : y₃ ∈ openCwArc y₁ θ₁ := 𝒞.projPt_mem_openCwArc x hθ₃_1
  have hy₃_2 : y₃ ∈ openCwArc y₂ θ₂ := 𝒞.projPt_mem_openCwArc x hθ₃_2
  have h1 := mem_openCwArc_iff.mp hy₂
  have h2 := mem_openCwArc_iff.mp hy₃_1
  have h3 := mem_openCwArc_iff.mp hy₃_2
  have hθ₁_in : θ₁ ∈ openCwArc y₂ θ₂ :=
    ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp hcyc.rotate.rotate.rotate).2.1
  have hgt : cwArcLen y₁ y₂ < cwArcLen y₁ y₃ := by
    by_contra hle; push Not at hle
    have hadd := cwArcLen_add_of_le hle
    have hadd_y2 := cwArcLen_add_of_le h1.2.le
    have hadd_θ1 := cwArcLen_add_of_le (mem_openCwArc_iff.mp hθ₁_in).2.le
    have hs_y2y3 : cwArcLen y₂ y₃ + cwArcLen y₃ y₂ = 2 * Real.pi :=
      cwArcLen_add_symm (openCwArc.ne_left hy₃_2).symm
    have hadd_y3y2 : cwArcLen y₁ y₃ + cwArcLen y₃ y₂ = cwArcLen y₁ y₂ := hadd
    have hlt2 := cwArcLen_lt_two_pi y₂ θ₂
    have hadd_y1y2 := cwArcLen_add_of_le h1.2.le
    have hsum_cyc : cwArcLen θ₁ θ₂ + cwArcLen θ₂ y₁ + cwArcLen y₁ y₂ + cwArcLen y₂ θ₁ =
        2 * Real.pi := hcyc.1
    have hlt_y2θ2 : cwArcLen y₂ θ₂ = cwArcLen y₂ θ₁ + cwArcLen θ₁ θ₂ := by
      have hle' := (mem_openCwArc_iff.mp hθ₁_in).2.le
      exact (cwArcLen_add_of_le hle').symm
    linarith [hcyc.2.2.1, hcyc.2.1]
  have hadd_a := cwArcLen_add_of_le hgt.le
  have hadd_b := cwArcLen_add_of_le h1.2.le
  exact mem_openCwArc_iff.mpr ⟨h3.1, by linarith⟩

end CurveSystem

end Papers.arxiv_2311_05968
