module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2311_05968.SurroundingPolygonSupport

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact

/-!
# Surrounding-Polygon Metric from Piecewise-Geodesic Boundary Arc-Length

Formalizes Subsection 4.1 (`polygon_metic_charitos_etal_final.tex:913-938`) of
`arXiv:2311.05968` for a surrounding-polygon setup `S : SurroundingPolygonData X` on a
`(G1)` geodesic plane `(X, ρ)` without assuming property `(C2)` on `∂K`.

## Main declarations

- `SurroundingPolygonData.geoThetaPseudoDist`: the directional pseudometric `d_θ(x, y)` on `S.K`
  defined using `S.boundary.geoArcCrossRatioDist` (piecewise-geodesic `ρ`-arc-lengths along `∂K`),
  proved scale-invariant via `geoArcCrossRatioDist_eq_arcCrossRatioDist`, nonnegative, symmetric,
  satisfying the triangle inequality, vanishing characterization, additivity along `ρ`-geodesic
  segments, joint continuity, and boundary divergence (`Lemma 4`).
- `SurroundingWeightedBoundarySet`, `nonempty_surroundingWeightedBoundarySet`: countable dense
  subsets `Θ ⊂ ∂K` containing the endpoints of every side line of `P` with positive summable
  weights (`Definition 5`).
- `SurroundingPolyPoint`, `surroundingDist`, `instMetricSpaceSurroundingPolyPoint`: the metric
  space `(P, d)` (`Proposition 6`).
- `surroundingPolyPointHomeomorph`: topological equivalence `SurroundingPolyPoint S W ≃ₜ ↥S.P`
  (`Proposition 7`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

/-! ### 1. Private Circle-Order and Divergence Helpers -/

section Helpers

private lemma cwArcLen_inj_right {θ u v : CirclePt} (h : cwArcLen θ u = cwArcLen θ v) :
    u = v := by
  have hadd := cwArcLen_add_of_le (le_of_eq h)
  exact cwArcLen_eq_zero_iff.mp (by linarith)

private lemma mem_cwArc_iff_cwArcLen_between {θ u v w : CirclePt}
    (huv : cwArcLen θ u ≤ cwArcLen θ v) :
    w ∈ cwArc u v ↔ cwArcLen θ u ≤ cwArcLen θ w ∧ cwArcLen θ w ≤ cwArcLen θ v := by
  have hadd_uv := cwArcLen_add_of_le huv
  rw [mem_cwArc_iff_le]
  constructor
  · intro hle
    have hge : cwArcLen θ u ≤ cwArcLen θ w := by
      by_contra hlt; push Not at hlt
      have hadd_wu := cwArcLen_add_of_le hlt.le
      have hsymm := cwArcLen_add_symm (show u ≠ w from fun e ↦ by subst e; exact hlt.false)
      linarith [cwArcLen_nonneg θ w, cwArcLen_lt_two_pi θ v]
    have hadd_uw := cwArcLen_add_of_le hge
    exact ⟨hge, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hadd_uw := cwArcLen_add_of_le h1
    linarith

private lemma mem_openCwArc_symm_iff {θ u w : CirclePt} (h : θ ≠ u) :
    w ∈ openCwArc u θ ↔ cwArcLen θ u < cwArcLen θ w := by
  have hne : u ≠ θ := h.symm
  constructor
  · intro hw
    have hnot : w ∉ cwArc θ u := (not_mem_cwArc_iff h (openCwArc.ne_right hw)
      (openCwArc.ne_left hw)).mpr hw.1
    rw [mem_cwArc_iff_le, not_le] at hnot
    exact hnot
  · intro hlt
    have hwθ : w ≠ θ := fun e ↦ by
      rw [e, cwArcLen_self] at hlt; linarith [cwArcLen_nonneg θ u]
    have hwu : w ≠ u := fun e ↦ by rw [e] at hlt; exact hlt.false
    have hnot : w ∉ cwArc θ u := by rw [mem_cwArc_iff_le]; exact not_le.mpr hlt
    exact ⟨(not_mem_cwArc_iff h hwθ hwu).mp hnot, by simp [hwu, hwθ]⟩

private lemma tendsto_arcCrossRatioDist_atTop_of_tendsto_endpoint {ι : Type*} {l : Filter ι}
    {θ ξ η x ζ : CirclePt} (hx : x ∈ openCwArc η ξ) (hθ : θ ∉ cwArc η ξ)
    {w : ι → CirclePt} (hw : ∀ n, w n ∈ openCwArc η ξ)
    (hζ : ζ = η ∨ ζ = ξ) (htend : Tendsto w l (𝓝 ζ)) :
    Tendsto (fun n ↦ arcCrossRatioDist θ ξ η x (w n)) l atTop := by
  have hηξ : η ≠ ξ := openCwArc.ne hx
  have hL_pos : 0 < cwArcLen η ξ := cwArcLen_pos_iff.mpr hηξ
  have hx_pos : 0 < cwArcLen η x := (mem_openCwArc_iff.mp hx).1
  have hx_lt : cwArcLen η x < cwArcLen η ξ := (mem_openCwArc_iff.mp hx).2
  have hxξ_pos : 0 < cwArcLen x ξ := by linarith [mem_cwArc_iff.mp hx.1]
  have hηx_ξ : arcLenAvoiding η x ξ = cwArcLen η x := by
    rw [arcLenAvoiding_def, ite_eq_right (by rw [mem_cwArc_iff_le, not_le]; exact hx_lt)]
  have hξx_η : arcLenAvoiding ξ x η = cwArcLen x ξ := by
    have hη_not : η ∉ cwArc x ξ := fun hmem ↦ by
      have h1 := mem_cwArc_iff.mp hx.1
      have h2 := mem_cwArc_iff_le.mp hmem
      have hsymm := cwArcLen_add_symm (openCwArc.ne_left hx).symm
      linarith [cwArcLen_lt_two_pi η ξ]
    rw [arcLenAvoiding_symm (openCwArc.ne_right hx).symm hηξ (openCwArc.ne_left hx).symm,
      arcLenAvoiding_def, ite_eq_right hη_not]
  have harc_end : ∀ n, arcLenAvoiding η (w n) ξ = cwArcLen η (w n) ∧
      arcLenAvoiding ξ (w n) η = cwArcLen (w n) ξ := fun n ↦ by
    refine ⟨?_, ?_⟩
    · rw [arcLenAvoiding_def,
        ite_eq_right (by rw [mem_cwArc_iff_le, not_le]; exact (mem_openCwArc_iff.mp (hw n)).2)]
    · have hη_not : η ∉ cwArc (w n) ξ := fun hmem ↦ by
        have h1 := mem_cwArc_iff.mp (hw n).1
        have h2 := mem_cwArc_iff_le.mp hmem
        have hsymm := cwArcLen_add_symm (openCwArc.ne_left (hw n)).symm
        linarith [cwArcLen_lt_two_pi η ξ]
      rw [arcLenAvoiding_symm (openCwArc.ne_right (hw n)).symm hηξ
          (openCwArc.ne_left (hw n)).symm,
        arcLenAvoiding_def, ite_eq_right hη_not]
  rcases hζ with hζη | hζξ
  · rw [hζη] at htend
    have ht_right : Tendsto (fun n ↦ cwArcLen (w n) ξ) l (𝓝 (cwArcLen η ξ)) :=
      (continuousAt_cwArcLen hηξ).tendsto.comp (htend.prodMk_nhds tendsto_const_nhds)
    have hsub_eq : ∀ n, cwArcLen η (w n) = cwArcLen η ξ - cwArcLen (w n) ξ := fun n ↦ by
      linarith [mem_cwArc_iff.mp (hw n).1]
    have ht_left : Tendsto (fun n ↦ cwArcLen η (w n)) l (𝓝 0) := by
      simp_rw [hsub_eq]
      simpa [sub_self] using (tendsto_const_nhds (x := cwArcLen η ξ)).sub ht_right
    have hev_lt : ∀ᶠ n in l, cwArcLen η (w n) < cwArcLen η x :=
      ht_left.eventually (gt_mem_nhds hx_pos)
    have hinv : Tendsto (fun n ↦ (cwArcLen η (w n))⁻¹) l atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_left
          (Filter.Eventually.of_forall fun n ↦ (mem_openCwArc_iff.mp (hw n)).1))
    have hconst : 0 < cwArcLen η x / cwArcLen x ξ := div_pos hx_pos hxξ_pos
    have hprod : Tendsto (fun n ↦
        (cwArcLen η x * cwArcLen (w n) ξ) / (cwArcLen η (w n) * cwArcLen x ξ)) l atTop := by
      have h1 : Tendsto (fun n ↦ (cwArcLen η x / cwArcLen x ξ) * cwArcLen (w n) ξ) l
          (𝓝 ((cwArcLen η x / cwArcLen x ξ) * cwArcLen η ξ)) :=
        tendsto_const_nhds.mul ht_right
      have h2 := Filter.Tendsto.pos_mul_atTop (mul_pos hconst hL_pos) h1 hinv
      exact h2.congr fun n ↦ by ring
    have hlog := Real.tendsto_log_atTop.comp hprod
    refine hlog.congr' (hev_lt.mono fun n hn ↦ ?_)
    have hwx : x ∈ cwArc (w n) ξ := by
      have hadd := cwArcLen_add_of_le hn.le
      exact mem_cwArc_iff.mpr (by linarith [mem_cwArc_iff.mp hx.1, mem_cwArc_iff.mp (hw n).1])
    dsimp only [Function.comp_apply]
    rw [arcCrossRatioDist_eq_log_boundaryCrossRatio hx (hw n) hθ hwx, boundaryCrossRatio_def,
      hηx_ξ, hξx_η, (harc_end n).1, (harc_end n).2]
  · rw [hζξ] at htend
    have ht_left : Tendsto (fun n ↦ cwArcLen η (w n)) l (𝓝 (cwArcLen η ξ)) :=
      (continuousAt_cwArcLen hηξ).tendsto.comp (tendsto_const_nhds.prodMk_nhds htend)
    have hsub_eq : ∀ n, cwArcLen (w n) ξ = cwArcLen η ξ - cwArcLen η (w n) := fun n ↦ by
      linarith [mem_cwArc_iff.mp (hw n).1]
    have ht_right : Tendsto (fun n ↦ cwArcLen (w n) ξ) l (𝓝 0) := by
      simp_rw [hsub_eq]
      simpa [sub_self] using (tendsto_const_nhds (x := cwArcLen η ξ)).sub ht_left
    have hev_gt : ∀ᶠ n in l, cwArcLen η x < cwArcLen η (w n) :=
      ht_left.eventually (lt_mem_nhds hx_lt)
    have hinv : Tendsto (fun n ↦ (cwArcLen (w n) ξ)⁻¹) l atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_right
          (Filter.Eventually.of_forall fun n ↦ show 0 < cwArcLen (w n) ξ by
            linarith [mem_cwArc_iff.mp (hw n).1, (mem_openCwArc_iff.mp (hw n)).2]))
    have hconst : 0 < cwArcLen x ξ / cwArcLen η x := div_pos hxξ_pos hx_pos
    have hprod : Tendsto (fun n ↦
        (cwArcLen η (w n) * cwArcLen x ξ) / (cwArcLen η x * cwArcLen (w n) ξ)) l atTop := by
      have h1 : Tendsto (fun n ↦ (cwArcLen x ξ / cwArcLen η x) * cwArcLen η (w n)) l
          (𝓝 ((cwArcLen x ξ / cwArcLen η x) * cwArcLen η ξ)) :=
        tendsto_const_nhds.mul ht_left
      have h2 := Filter.Tendsto.pos_mul_atTop (mul_pos hconst hL_pos) h1 hinv
      exact h2.congr fun n ↦ by ring
    have hlog := Real.tendsto_log_atTop.comp hprod
    refine hlog.congr' (hev_gt.mono fun n hn ↦ ?_)
    have hxw : w n ∈ cwArc x ξ := by
      have hadd := cwArcLen_add_of_le hn.le
      exact mem_cwArc_iff.mpr (by linarith [mem_cwArc_iff.mp hx.1, mem_cwArc_iff.mp (hw n).1])
    dsimp only [Function.comp_apply]
    rw [arcCrossRatioDist_symm, arcCrossRatioDist_eq_log_boundaryCrossRatio (hw n) hx hθ hxw,
      boundaryCrossRatio_def, hηx_ξ, hξx_η, (harc_end n).1, (harc_end n).2]

end Helpers

/-! ### 2. Directional Pseudometric `geoThetaPseudoDist` (`d_θ`, Lemma 4) -/

namespace SurroundingPolygonData

variable {X : Type*} [MetricSpace X] (S : SurroundingPolygonData X)

/-- The canonical `ρ`-isometric line through distinct points `x, y : ↥S.K`. -/
noncomputable def lineThrough {x y : ↥S.K} (hxy : x ≠ y) : ℝ → X :=
  Classical.choose (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight
    x.1 y.1 (Subtype.coe_ne_coe.mpr hxy))

theorem lineThrough_spec {x y : ↥S.K} (hxy : x ≠ y) :
    Metric.IsIsometricLine (S.lineThrough hxy) ∧
      S.lineThrough hxy 0 = x.1 ∧ S.lineThrough hxy (dist x.1 y.1) = y.1 :=
  Classical.choose_spec (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight
    x.1 y.1 (Subtype.coe_ne_coe.mpr hxy))

theorem lineThrough_isIsometricLine {x y : ↥S.K} (hxy : x ≠ y) :
    Metric.IsIsometricLine (S.lineThrough hxy) :=
  (S.lineThrough_spec hxy).1

theorem lineThrough_hne_K {x y : ↥S.K} (hxy : x ≠ y) :
    (range (S.lineThrough hxy) ∩ S.K).Nonempty :=
  ⟨x.1, ⟨0, (S.lineThrough_spec hxy).2.1⟩, x.2⟩

/-- The `ProperDiskCurve` corresponding to the unique `ρ`-isometric line through `x` and `y`. -/
noncomputable def curveThrough {x y : ↥S.K} (hxy : x ≠ y) : ProperDiskCurve :=
  S.curveOfLine (S.lineThrough_isIsometricLine hxy) (S.lineThrough_hne_K hxy)

theorem curveThrough_eq {x y : ↥S.K} (hxy : x ≠ y) :
    S.curveThrough hxy =
      S.curveOfLine (S.lineThrough_isIsometricLine hxy) (S.lineThrough_hne_K hxy) := by
  rfl

private lemma projCircle_mem_openCwArc_supports (α : CirclePt) {x : ↥S.K} (hx : x.1 ∈ S.P) :
    S.projCircle x α ∈ openCwArc (S.supportRight α) (S.supportLeft α) ∧
      α ∉ cwArc (S.supportRight α) (S.supportLeft α) := by
  have hcyc := (S.strictCyclicOrder4_support_projCircle α hx).rotate
  obtain ⟨hηξ, hx_arc, hα_arc⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp hcyc
  refine ⟨hx_arc, ?_⟩
  exact (not_mem_cwArc_iff hηξ (openCwArc.ne_right hα_arc) (openCwArc.ne_left hα_arc)).mpr
    hα_arc.1

/-- Directional logarithmic cross-ratio pseudometric `d_θ(x, y)` computed with piecewise-geodesic
`ρ`-arc-lengths along `∂K` (Eq. (4) and Subsection 4.1 of `arXiv:2311.05968`). -/
noncomputable def geoThetaPseudoDist (θ : S.boundary.BoundaryPt) (x y : ↥S.K) : ℝ :=
  S.boundary.geoArcCrossRatioDist θ
    (S.boundary.toCircle.symm (S.supportLeft (S.boundary.toCircle θ)))
    (S.boundary.toCircle.symm (S.supportRight (S.boundary.toCircle θ)))
    (S.projBoundary x θ) (S.projBoundary y θ)

theorem geoThetaPseudoDist_def (θ : S.boundary.BoundaryPt) (x y : ↥S.K) :
    S.geoThetaPseudoDist θ x y =
      S.boundary.geoArcCrossRatioDist θ
        (S.boundary.toCircle.symm (S.supportLeft (S.boundary.toCircle θ)))
        (S.boundary.toCircle.symm (S.supportRight (S.boundary.toCircle θ)))
        (S.projBoundary x θ) (S.projBoundary y θ) := by
  rfl

/-- Exact scale-invariance relating `geoThetaPseudoDist` on `∂K` to `arcCrossRatioDist` on `S¹`
(Subsection 4.1, lines 921-929 of `arXiv:2311.05968`). -/
theorem geoThetaPseudoDist_eq_arcCrossRatioDist (θ : S.boundary.BoundaryPt) (x y : ↥S.K) :
    S.geoThetaPseudoDist θ x y =
      arcCrossRatioDist (S.boundary.toCircle θ)
        (S.supportLeft (S.boundary.toCircle θ))
        (S.supportRight (S.boundary.toCircle θ))
        (S.projCircle x (S.boundary.toCircle θ))
        (S.projCircle y (S.boundary.toCircle θ)) := by
  rw [geoThetaPseudoDist_def, S.boundary.geoArcCrossRatioDist_eq_arcCrossRatioDist,
    S.boundary.toCircle.apply_symm_apply, S.boundary.toCircle.apply_symm_apply,
    S.projCircle_def, S.projCircle_def, S.boundary.toCircle.symm_apply_apply]

/-- Directional logarithmic cross-ratio pseudometric on `S.K` expressed in unit-circle
arc-length coordinates via `S.boundary.toCircle : ∂K ≃ₜ S¹`. -/
noncomputable def thetaPseudoDist (α : CirclePt) (x y : ↥S.K) : ℝ :=
  arcCrossRatioDist α (S.supportLeft α) (S.supportRight α)
    (S.projCircle x α) (S.projCircle y α)

theorem thetaPseudoDist_def (α : CirclePt) (x y : ↥S.K) :
    S.thetaPseudoDist α x y =
      arcCrossRatioDist α (S.supportLeft α) (S.supportRight α)
        (S.projCircle x α) (S.projCircle y α) := by
  rfl

/-- By exact scale-invariance, the `∂K` `ρ`-arc-length directional pseudometric agrees
identically with the `S¹` arc-length directional pseudometric `S.thetaPseudoDist`. -/
theorem geoThetaPseudoDist_eq_thetaPseudoDist (θ : S.boundary.BoundaryPt) (x y : ↥S.K) :
    S.geoThetaPseudoDist θ x y = S.thetaPseudoDist (S.boundary.toCircle θ) x y :=
  S.geoThetaPseudoDist_eq_arcCrossRatioDist θ x y

theorem geoThetaPseudoDist_nonneg (θ : S.boundary.BoundaryPt) (x y : ↥S.K) :
    0 ≤ S.geoThetaPseudoDist θ x y := by
  rw [S.geoThetaPseudoDist_eq_arcCrossRatioDist]
  exact arcCrossRatioDist_nonneg _ _ _ _ _

@[simp]
theorem geoThetaPseudoDist_self (θ : S.boundary.BoundaryPt) (x : ↥S.K) :
    S.geoThetaPseudoDist θ x x = 0 := by
  rw [S.geoThetaPseudoDist_eq_arcCrossRatioDist]
  exact arcCrossRatioDist_self _ _ _ _

theorem geoThetaPseudoDist_symm (θ : S.boundary.BoundaryPt) (x y : ↥S.K) :
    S.geoThetaPseudoDist θ x y = S.geoThetaPseudoDist θ y x := by
  rw [S.geoThetaPseudoDist_eq_arcCrossRatioDist, S.geoThetaPseudoDist_eq_arcCrossRatioDist]
  exact arcCrossRatioDist_symm _ _ _ _ _

theorem geoThetaPseudoDist_triangle (θ : S.boundary.BoundaryPt) (x y z : ↥S.K) :
    S.geoThetaPseudoDist θ x y ≤
      S.geoThetaPseudoDist θ x z + S.geoThetaPseudoDist θ z y := by
  rw [S.geoThetaPseudoDist_eq_arcCrossRatioDist, S.geoThetaPseudoDist_eq_arcCrossRatioDist,
    S.geoThetaPseudoDist_eq_arcCrossRatioDist]
  exact arcCrossRatioDist_triangle _ _ _

/-- Explicit cross-ratio logarithm formula matching Eq. (4) in Subsection 4.1 when `x_θ` lies
clockwise between `y_θ` and `ξ_θ = g₁(θ)`. -/
theorem geoThetaPseudoDist_eq_log_geoBoundaryCrossRatio (θ : S.boundary.BoundaryPt)
    {x y : ↥S.K} (hx : x.1 ∈ S.P) (hy : y.1 ∈ S.P)
    (hyx : S.projCircle x (S.boundary.toCircle θ) ∈
      cwArc (S.projCircle y (S.boundary.toCircle θ)) (S.supportLeft (S.boundary.toCircle θ))) :
    S.geoThetaPseudoDist θ x y =
      Real.log (S.boundary.geoBoundaryCrossRatio
        (S.boundary.toCircle.symm (S.supportRight (S.boundary.toCircle θ)))
        (S.projBoundary y θ) (S.projBoundary x θ)
        (S.boundary.toCircle.symm (S.supportLeft (S.boundary.toCircle θ)))) := by
  set α := S.boundary.toCircle θ
  obtain ⟨hx_arc, hθ_not⟩ := S.projCircle_mem_openCwArc_supports α hx
  obtain ⟨hy_arc, _⟩ := S.projCircle_mem_openCwArc_supports α hy
  rw [S.geoThetaPseudoDist_eq_arcCrossRatioDist,
    arcCrossRatioDist_eq_log_boundaryCrossRatio hx_arc hy_arc hθ_not hyx,
    S.boundary.geoBoundaryCrossRatio_eq_boundaryCrossRatio,
    S.boundary.toCircle.apply_symm_apply, S.boundary.toCircle.apply_symm_apply,
    S.projCircle_def, S.projCircle_def, S.boundary.toCircle.symm_apply_apply]

theorem projBoundary_eq_iff_eq_or_mem_endpoints (θ : S.boundary.BoundaryPt) (x y : ↥S.K) :
    S.projBoundary x θ = S.projBoundary y θ ↔
      x = y ∨ ∃ h : x ≠ y, S.boundary.toCircle θ ∈ (S.curveThrough h).endpoints := by
  constructor
  · intro heq
    by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr ⟨hxy, ?_⟩
      let hxθ := S.mem_K_ne_mem_frontier_K x.2 θ.2
      let hyθ := S.mem_K_ne_mem_frontier_K y.2 θ.2
      let σx := Classical.choose
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hxθ)
      have hspecx := Classical.choose_spec
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hxθ)
      let σy := Classical.choose
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight y.1 θ.1 hyθ)
      have hspecy := Classical.choose_spec
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight y.1 θ.1 hyθ)
      have hrange_xy : range σx = range σy := by
        by_contra hne_r
        have hη_ne : (S.projBoundary x θ).1 ≠ θ.1 := fun e ↦
          S.projBoundary_ne_self x θ (Subtype.ext e)
        have hηx : (S.projBoundary x θ).1 ∈ range σx := S.projBoundary_mem_range x θ
        have hηy : (S.projBoundary x θ).1 ∈ range σy := by
          rw [heq]; exact S.projBoundary_mem_range y θ
        exact hη_ne (S.inter_subsingleton_of_isIsometricLine_ne hspecx.1 hspecy.1 hne_r
          ⟨hηx, hηy⟩ ⟨⟨dist x.1 θ.1, hspecx.2.2⟩, ⟨dist y.1 θ.1, hspecy.2.2⟩⟩)
      have hrange_line : range (S.lineThrough hxy) = range σx := by
        by_contra hne_r
        have hspecL := S.lineThrough_spec hxy
        exact Subtype.coe_ne_coe.mpr hxy
          (S.inter_subsingleton_of_isIsometricLine_ne hspecL.1 hspecx.1 hne_r
            ⟨⟨0, hspecL.2.1⟩, ⟨0, hspecx.2.1⟩⟩
            ⟨⟨dist x.1 y.1, hspecL.2.2⟩, hrange_xy ▸ ⟨0, hspecy.2.1⟩⟩)
      have hθ_in : θ.1 ∈ range (S.lineThrough hxy) :=
        hrange_line ▸ ⟨dist x.1 θ.1, hspecx.2.2⟩
      exact (S.endpoints_curveOfLine (S.lineThrough_isIsometricLine hxy)
        (S.lineThrough_hne_K hxy) θ).mpr hθ_in
  · rintro (rfl | ⟨hxy, hθ⟩)
    · rfl
    · have hθ_in : θ.1 ∈ range (S.lineThrough hxy) :=
        (S.endpoints_curveOfLine (S.lineThrough_isIsometricLine hxy)
          (S.lineThrough_hne_K hxy) θ).mp hθ
      have hspecL := S.lineThrough_spec hxy
      let hxθ := S.mem_K_ne_mem_frontier_K x.2 θ.2
      let hyθ := S.mem_K_ne_mem_frontier_K y.2 θ.2
      let σx := Classical.choose
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hxθ)
      have hspecx := Classical.choose_spec
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hxθ)
      let σy := Classical.choose
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight y.1 θ.1 hyθ)
      have hspecy := Classical.choose_spec
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight y.1 θ.1 hyθ)
      have hr_x : range (S.lineThrough hxy) = range σx := by
        by_contra hne_r
        exact hxθ (S.inter_subsingleton_of_isIsometricLine_ne hspecL.1 hspecx.1 hne_r
          ⟨⟨0, hspecL.2.1⟩, ⟨0, hspecx.2.1⟩⟩ ⟨hθ_in, ⟨dist x.1 θ.1, hspecx.2.2⟩⟩)
      have hr_y : range (S.lineThrough hxy) = range σy := by
        by_contra hne_r
        exact hyθ (S.inter_subsingleton_of_isIsometricLine_ne hspecL.1 hspecy.1 hne_r
          ⟨⟨dist x.1 y.1, hspecL.2.2⟩, ⟨0, hspecy.2.1⟩⟩ ⟨hθ_in, ⟨dist y.1 θ.1, hspecy.2.2⟩⟩)
      have hy_on : y.1 ∈ range σx := hr_x ▸ ⟨dist x.1 y.1, hspecL.2.2⟩
      have hx_on : x.1 ∈ range σy := hr_y ▸ ⟨0, hspecL.2.1⟩
      have hηx_in : (S.projBoundary x θ).1 ∈ range (S.lineThrough hxy) :=
        hr_x.symm ▸ S.projBoundary_mem_range x θ
      have hηy_in : (S.projBoundary y θ).1 ∈ range (S.lineThrough hxy) :=
        hr_y.symm ▸ S.projBoundary_mem_range y θ
      have hc_x := (S.endpoints_curveOfLine (S.lineThrough_isIsometricLine hxy)
        (S.lineThrough_hne_K hxy) (S.projBoundary x θ)).mpr hηx_in
      have hc_y := (S.endpoints_curveOfLine (S.lineThrough_isIsometricLine hxy)
        (S.lineThrough_hne_K hxy) (S.projBoundary y θ)).mpr hηy_in
      have hne_x : S.boundary.toCircle (S.projBoundary x θ) ≠ S.boundary.toCircle θ :=
        fun e ↦ S.projBoundary_ne_self x θ (S.boundary.toCircle.injective e)
      have hne_y : S.boundary.toCircle (S.projBoundary y θ) ≠ S.boundary.toCircle θ :=
        fun e ↦ S.projBoundary_ne_self y θ (S.boundary.toCircle.injective e)
      rw [ProperDiskCurve.endpoints_def] at hθ hc_x hc_y
      apply S.boundary.toCircle.injective
      rcases hθ with hs | hs
      · have h1 := hc_x.resolve_left (fun e ↦ hne_x (e.trans hs.symm))
        have h2 := hc_y.resolve_left (fun e ↦ hne_y (e.trans hs.symm))
        exact h1.trans h2.symm
      · have h1 := hc_x.resolve_right (fun e ↦ hne_x (e.trans hs.symm))
        have h2 := hc_y.resolve_right (fun e ↦ hne_y (e.trans hs.symm))
        exact h1.trans h2.symm

/-- For `x, y ∈ P`, `d_θ(x, y) = 0` iff `x_θ = y_θ` (Eq. (5)). -/
theorem geoThetaPseudoDist_eq_zero_iff (θ : S.boundary.BoundaryPt) {x y : ↥S.K}
    (hx : x.1 ∈ S.P) (hy : y.1 ∈ S.P) :
    S.geoThetaPseudoDist θ x y = 0 ↔ S.projBoundary x θ = S.projBoundary y θ := by
  set α := S.boundary.toCircle θ
  obtain ⟨hx_arc, hα_not⟩ := S.projCircle_mem_openCwArc_supports α hx
  obtain ⟨hy_arc, _⟩ := S.projCircle_mem_openCwArc_supports α hy
  rw [S.geoThetaPseudoDist_eq_arcCrossRatioDist,
    arcCrossRatioDist_eq_zero_iff hx_arc hy_arc hα_not,
    S.projCircle_def, S.projCircle_def, S.boundary.toCircle.symm_apply_apply]
  exact ⟨fun e ↦ S.boundary.toCircle.injective e, fun e ↦ congrArg S.boundary.toCircle e⟩

theorem geoThetaPseudoDist_eq_zero_iff_eq_or_mem_endpoints (θ : S.boundary.BoundaryPt)
    {x y : ↥S.K} (hx : x.1 ∈ S.P) (hy : y.1 ∈ S.P) :
    S.geoThetaPseudoDist θ x y = 0 ↔
      x = y ∨ ∃ h : x ≠ y, S.boundary.toCircle θ ∈ (S.curveThrough h).endpoints := by
  rw [S.geoThetaPseudoDist_eq_zero_iff θ hx hy, S.projBoundary_eq_iff_eq_or_mem_endpoints]

theorem geoThetaPseudoDist_pos_of_ne_of_not_endpoint (θ : S.boundary.BoundaryPt)
    {x y : ↥S.K} (hx : x.1 ∈ S.P) (hy : y.1 ∈ S.P) (hxy : x ≠ y)
    (hθ : S.boundary.toCircle θ ∉ (S.curveThrough hxy).endpoints) :
    0 < S.geoThetaPseudoDist θ x y := by
  refine lt_of_le_of_ne (S.geoThetaPseudoDist_nonneg θ x y) (Ne.symm fun h0 ↦ ?_)
  rw [S.geoThetaPseudoDist_eq_zero_iff_eq_or_mem_endpoints θ hx hy] at h0
  rcases h0 with rfl | ⟨_, hmem⟩
  · exact hxy rfl
  · exact hθ hmem

/-- Additivity of `geoThetaPseudoDist` along `ρ`-geodesic segments in `S.P` (Eqs. (6) and (13)). -/
theorem geoThetaPseudoDist_add_of_mem_geoSeg (θ : S.boundary.BoundaryPt) {x y z : ↥S.K}
    (hx : x.1 ∈ S.P) (hy : y.1 ∈ S.P) (hz : z.1 ∈ S.geoSeg x.1 y.1) :
    S.geoThetaPseudoDist θ x z + S.geoThetaPseudoDist θ z y = S.geoThetaPseudoDist θ x y := by
  have := S.isStraight
  have hzP : z.1 ∈ S.P := by
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.1 y.1
    obtain ⟨t, ht, htz⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg hz hγ
    exact htz ▸ (Metric.isGeodesicallyConvex_iff.mp S.isConvex_P) hγ hx hy t ht
  set α := S.boundary.toCircle θ
  have hθ_eq : S.boundary.toCircle θ = α := rfl
  by_cases hxy : x = y
  · subst hxy
    have hzx : z = x := by
      have : dist x.1 z.1 = 0 := by
        rw [S.mem_geoSeg_iff, dist_self, dist_comm z.1 x.1] at hz
        linarith [dist_nonneg (x := x.1) (y := z.1)]
      exact Subtype.ext (dist_eq_zero.mp this).symm
    subst hzx; simp
  · by_cases hθ_end : α ∈ (S.curveThrough hxy).endpoints
    · have hxy_proj : S.projBoundary x θ = S.projBoundary y θ :=
        (S.projBoundary_eq_iff_eq_or_mem_endpoints θ x y).mpr (Or.inr ⟨hxy, hθ_end⟩)
      have hxz_proj : S.projBoundary x θ = S.projBoundary z θ := by
        by_cases hxz : x = z
        · subst hxz; rfl
        · refine (S.projBoundary_eq_iff_eq_or_mem_endpoints θ x z).mpr (Or.inr ⟨hxz, ?_⟩)
          have hθ_on : θ.1 ∈ range (S.lineThrough hxy) :=
            (S.endpoints_curveOfLine (S.lineThrough_isIsometricLine hxy)
              (S.lineThrough_hne_K hxy) θ).mp hθ_end
          have hz_on : z.1 ∈ range (S.lineThrough hxy) := by
            have hspecL := S.lineThrough_spec hxy
            let γ : ℝ → X := fun u ↦ S.lineThrough hxy (u * dist x.1 y.1)
            have hγ : TauCeti.IsGeodesicSegment γ x.1 y.1 := by
              refine ⟨by simpa [γ] using hspecL.2.1, by simpa [γ] using hspecL.2.2,
                fun u₁ _ u₂ _ ↦ ?_⟩
              dsimp only [γ]
              rw [Metric.isIsometricLine_iff.mp hspecL.1, ← sub_mul, abs_mul,
                abs_of_nonneg dist_nonneg]
            obtain ⟨t, _, ht⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg hz hγ
            exact ⟨t * dist x.1 y.1, ht⟩
          have hrange_eq : range (S.lineThrough hxy) = range (S.lineThrough hxz) := by
            by_contra hne_r
            have hspecL := S.lineThrough_spec hxy
            have hspecZ := S.lineThrough_spec hxz
            exact Subtype.coe_ne_coe.mpr hxz
              (S.inter_subsingleton_of_isIsometricLine_ne hspecL.1 hspecZ.1 hne_r
                ⟨⟨0, hspecL.2.1⟩, ⟨0, hspecZ.2.1⟩⟩ ⟨hz_on, ⟨dist x.1 z.1, hspecZ.2.2⟩⟩)
          exact (S.endpoints_curveOfLine (S.lineThrough_isIsometricLine hxz)
            (S.lineThrough_hne_K hxz) θ).mpr (hrange_eq ▸ hθ_on)
      have h1 : S.geoThetaPseudoDist θ x z = 0 :=
        (S.geoThetaPseudoDist_eq_zero_iff θ hx hzP).mpr hxz_proj
      have h2 : S.geoThetaPseudoDist θ z y = 0 :=
        (S.geoThetaPseudoDist_eq_zero_iff θ hzP hy).mpr (hxz_proj.symm.trans hxy_proj)
      have h3 : S.geoThetaPseudoDist θ x y = 0 :=
        (S.geoThetaPseudoDist_eq_zero_iff θ hx hy).mpr hxy_proj
      linarith
    · have hproj_ne : S.projCircle x α ≠ S.projCircle y α := by
        intro heq
        have hαθ : S.boundary.toCircle.symm α = θ := S.boundary.toCircle.symm_apply_apply θ
        have heq_bd : S.projBoundary x θ = S.projBoundary y θ := by
          apply S.boundary.toCircle.injective
          rw [S.projCircle_def, S.projCircle_def, hαθ] at heq
          exact heq
        rcases (S.projBoundary_eq_iff_eq_or_mem_endpoints θ x y).mp heq_bd with
            rfl | ⟨_, hmem⟩
        · exact hxy rfl
        · exact hθ_end hmem
      have hbetween : ∀ {a b : ↥S.K}, a.1 ∈ S.P → b.1 ∈ S.P → z.1 ∈ S.geoSeg a.1 b.1 →
          cwArcLen α (S.projCircle a α) < cwArcLen α (S.projCircle b α) →
          S.projCircle z α ∈ arcAvoiding (S.projCircle a α) (S.projCircle b α) α := by
        intro a b _ _ hzab hlt
        obtain ⟨σa, hσa, hnea, hsa, hea⟩ := S.exists_oriented_curveOfLine_through a θ
        obtain ⟨σb, hσb, hneb, hsb, heb⟩ := S.exists_oriented_curveOfLine_through b θ
        set ca := S.curveOfLine hσa hnea
        set cb := S.curveOfLine hσb hneb
        have ha_end : ca.endPt = S.projCircle a α := by
          rw [hea, S.projCircle_def, S.boundary.toCircle.symm_apply_apply]
        have hb_end : cb.endPt = S.projCircle b α := by
          rw [heb, S.projCircle_def, S.boundary.toCircle.symm_apply_apply]
        have ha_ccw : (S.KDiskPt a).1 ∈ ca.ccwClosedSide := by
          have htr := (S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσa hnea a).mpr
            (by rw [hsa, ha_end])
          exact ca.closure_ccwSide ▸ frontier_subset_closure (ca.frontier_ccwSide ▸ Or.inr htr.1)
        have hb_ccw : (S.KDiskPt b).1 ∈ ca.ccwClosedSide := by
          have hccw := (S.mem_ccwSide_curveOfLine_iff_projCircle_mem_openCwArc hσa hnea b).mpr
            ((mem_openCwArc_symm_iff ca.startPt_ne_endPt).mpr (by rw [hsa, ha_end]; exact hlt))
          exact ca.closure_ccwSide ▸ subset_closure hccw
        have hz_ccw : (S.KDiskPt z).1 ∈ ca.ccwClosedSide := by
          obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a.1 b.1
          obtain ⟨t, ht, hzt⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg hzab hγ
          have hmem := (Metric.isGeodesicallyConvex_iff.mp
            (S.isConvex_K_ccwClosedSide hσa hnea)) hγ ⟨a.2, ha_ccw⟩ ⟨b.2, hb_ccw⟩ t ht
          have hmem' : (S.KDiskPt ⟨γ t, hmem.1⟩).1 ∈ ca.ccwClosedSide := hmem.2
          have hzeq : (⟨γ t, hmem.1⟩ : ↥S.K) = z := Subtype.ext hzt
          rwa [← hzeq]
        have ha_cw : (S.KDiskPt a).1 ∈ cb.cwClosedSide := by
          have hcw := (S.mem_cwSide_curveOfLine_iff_projCircle_mem_openCwArc hσb hneb a).mpr
            (mem_openCwArc_iff.mpr ⟨cwArcLen_pos_iff.mpr (by
              rw [hsb]; exact (S.projCircle_ne_self a α).symm),
              by rw [hsb, hb_end]; exact hlt⟩)
          exact cb.closure_cwSide ▸ subset_closure hcw
        have hb_cw : (S.KDiskPt b).1 ∈ cb.cwClosedSide := by
          have htr := (S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσb hneb b).mpr
            (by rw [hsb, hb_end])
          exact cb.closure_cwSide ▸ frontier_subset_closure (cb.frontier_cwSide ▸ Or.inr htr.1)
        have hz_cw : (S.KDiskPt z).1 ∈ cb.cwClosedSide := by
          obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a.1 b.1
          obtain ⟨t, ht, hzt⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg hzab hγ
          have hmem := (Metric.isGeodesicallyConvex_iff.mp
            (S.isConvex_K_cwClosedSide hσb hneb)) hγ ⟨a.2, ha_cw⟩ ⟨b.2, hb_cw⟩ t ht
          have hmem' : (S.KDiskPt ⟨γ t, hmem.1⟩).1 ∈ cb.cwClosedSide := hmem.2
          have hzeq : (⟨γ t, hmem.1⟩ : ↥S.K) = z := Subtype.ext hzt
          rwa [← hzeq]
        have hle_left : cwArcLen α (S.projCircle a α) ≤ cwArcLen α (S.projCircle z α) := by
          have h1 : (S.KDiskPt z).1 ∈ ca.ccwClosedSide ∩ Disk2D := ⟨hz_ccw, (S.KDiskPt z).2⟩
          rw [← ca.closure_ccwSide, closure_eq_interior_union_frontier,
            ca.ccwSide_isOpen.interior_eq, ca.frontier_ccwSide] at h1
          rcases h1 with ⟨hccw | (⟨θ₀, _, hθ₀⟩ | him), hzD⟩
          · have harc := (S.mem_ccwSide_curveOfLine_iff_projCircle_mem_openCwArc hσa hnea z).mp
              hccw
            rw [hsa, ha_end] at harc
            exact ((mem_openCwArc_symm_iff (S.projCircle_ne_self a α).symm).mp harc).le
          · exfalso; linarith [circlePt_norm θ₀, mem_ball_zero_iff.mp (hθ₀ ▸ hzD)]
          · have htr := (S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσa hnea z).mp ⟨him, hzD⟩
            rw [hsa, ha_end] at htr; rw [htr]
        have hle_right : cwArcLen α (S.projCircle z α) ≤ cwArcLen α (S.projCircle b α) := by
          have h1 : (S.KDiskPt z).1 ∈ cb.cwClosedSide ∩ Disk2D := ⟨hz_cw, (S.KDiskPt z).2⟩
          rw [← cb.closure_cwSide, closure_eq_interior_union_frontier,
            cb.cwSide_isOpen.interior_eq, cb.frontier_cwSide] at h1
          rcases h1 with ⟨hcw | (⟨θ₀, _, hθ₀⟩ | him), hzD⟩
          · have harc := (S.mem_cwSide_curveOfLine_iff_projCircle_mem_openCwArc hσb hneb z).mp
              hcw
            rw [hsb, hb_end] at harc
            exact (mem_openCwArc_iff.mp harc).2.le
          · exfalso; linarith [circlePt_norm θ₀, mem_ball_zero_iff.mp (hθ₀ ▸ hzD)]
          · have htr := (S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσb hneb z).mp ⟨him, hzD⟩
            rw [hsb, hb_end] at htr; rw [htr]
        have hnotα : α ∉ cwArc (S.projCircle a α) (S.projCircle b α) := by
          rw [mem_cwArc_iff_cwArcLen_between hlt.le, cwArcLen_self]
          rintro ⟨h1, _⟩
          linarith [cwArcLen_pos_iff.mpr (S.projCircle_ne_self a α).symm]
        rw [arcAvoiding_def, ite_eq_right hnotα]
        exact (mem_cwArc_iff_cwArcLen_between hlt.le).mpr ⟨hle_left, hle_right⟩
      obtain ⟨hx_arc, hα_not⟩ := S.projCircle_mem_openCwArc_supports α hx
      obtain ⟨hy_arc, _⟩ := S.projCircle_mem_openCwArc_supports α hy
      obtain ⟨hz_arc, _⟩ := S.projCircle_mem_openCwArc_supports α hzP
      rw [S.geoThetaPseudoDist_eq_arcCrossRatioDist, S.geoThetaPseudoDist_eq_arcCrossRatioDist,
        S.geoThetaPseudoDist_eq_arcCrossRatioDist]
      rcases lt_or_gt_of_ne (fun heq ↦ hproj_ne (cwArcLen_inj_right heq)) with hlt | hgt
      · exact arcCrossRatioDist_add_of_mem_arcAvoiding hx_arc hy_arc hz_arc hα_not
          (hbetween hx hy hz hlt)
      · rw [arcCrossRatioDist_symm _ _ _ (S.projCircle x α) (S.projCircle z α),
          arcCrossRatioDist_symm _ _ _ (S.projCircle z α) (S.projCircle y α),
          arcCrossRatioDist_symm _ _ _ (S.projCircle x α) (S.projCircle y α), add_comm]
        exact arcCrossRatioDist_add_of_mem_arcAvoiding hy_arc hx_arc hz_arc hα_not
          (hbetween hy hx (S.geoSeg_symm x.1 y.1 ▸ hz) hgt)

/-- Joint continuity of `(θ, x, y) ↦ d_θ(x, y)` on `∂K × P × P`. -/
theorem continuous_geoThetaPseudoDist :
    Continuous (fun p : S.boundary.BoundaryPt × ↥S.P × ↥S.P ↦
      S.geoThetaPseudoDist p.1 ⟨p.2.1.1, S.P_subset_K p.2.1.2⟩
        ⟨p.2.2.1, S.P_subset_K p.2.2.2⟩) := by
  let toK : ↥S.P → ↥S.K := fun x ↦ ⟨x.1, S.P_subset_K x.2⟩
  have htoK : Continuous toK := continuous_subtype_val.subtype_mk _
  let F : S.boundary.BoundaryPt × ↥S.P × ↥S.P →
      CirclePt × CirclePt × CirclePt × CirclePt × CirclePt := fun p ↦
    let α := S.boundary.toCircle p.1
    (α, S.supportLeft α, S.supportRight α,
      S.projCircle (toK p.2.1) α, S.projCircle (toK p.2.2) α)
  have hα_cont : Continuous (fun p : S.boundary.BoundaryPt × ↥S.P × ↥S.P ↦
      S.boundary.toCircle p.1) := S.boundary.toCircle.continuous.comp continuous_fst
  have hproj1 : Continuous (fun p : S.boundary.BoundaryPt × ↥S.P × ↥S.P ↦
      S.projCircle (toK p.2.1) (S.boundary.toCircle p.1)) :=
    S.continuous_projCircle.comp ((htoK.comp (continuous_fst.comp continuous_snd)).prodMk hα_cont)
  have hproj2 : Continuous (fun p : S.boundary.BoundaryPt × ↥S.P × ↥S.P ↦
      S.projCircle (toK p.2.2) (S.boundary.toCircle p.1)) :=
    S.continuous_projCircle.comp ((htoK.comp (continuous_snd.comp continuous_snd)).prodMk hα_cont)
  have hF_cont : Continuous F :=
    hα_cont.prodMk ((S.continuous_supportLeft.comp hα_cont).prodMk
      ((S.continuous_supportRight.comp hα_cont).prodMk (hproj1.prodMk hproj2)))
  rw [continuous_iff_continuousAt]
  rintro ⟨θ, x, y⟩
  obtain ⟨hx_arc, hθ_not⟩ :=
    S.projCircle_mem_openCwArc_supports (S.boundary.toCircle θ) (x := toK x) x.2
  obtain ⟨hy_arc, _⟩ :=
    S.projCircle_mem_openCwArc_supports (S.boundary.toCircle θ) (x := toK y) y.2
  have hc : ContinuousAt
      (fun p : S.boundary.BoundaryPt × ↥S.P × ↥S.P ↦
        arcCrossRatioDist (F p).1 (F p).2.1 (F p).2.2.1 (F p).2.2.2.1 (F p).2.2.2.2)
      (θ, x, y) :=
    ContinuousAt.comp
      (g := fun q : CirclePt × CirclePt × CirclePt × CirclePt × CirclePt ↦
        arcCrossRatioDist q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (f := F) (continuousAt_arcCrossRatioDist hx_arc hy_arc hθ_not) hF_cont.continuousAt
  refine hc.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  exact (S.geoThetaPseudoDist_eq_arcCrossRatioDist p.1 (toK p.2.1) (toK p.2.2)).symm

/-- Boundary divergence (`Lemma 4`): if `v` lies on the `i`-th side segment `[v_i, v_{i+1}]` of
`∂P` and `θ ∈ ∂K` is an endpoint of the `i`-th side line `σ_i`, then `d_θ(x, y_n) → +∞` as
`y_n → v`. -/
theorem tendsto_geoThetaPseudoDist_atTop_of_tendsto_sideSeg {ι : Type*} {l : Filter ι}
    (i : Fin S.numSides) {θ : S.boundary.BoundaryPt}
    (hθ : S.boundary.toCircle θ ∈ (S.sideCurve i).endpoints)
    {x : ↥S.K} (hx : x.1 ∈ S.P) {v : X} (hv : v ∈ S.sideSeg i)
    {y : ι → ↥S.K} (hyP : ∀ n, (y n).1 ∈ S.P) (hy : Tendsto (fun n ↦ (y n).1) l (𝓝 v)) :
    Tendsto (fun n ↦ S.geoThetaPseudoDist θ x (y n)) l atTop := by
  set L := S.sideCurve i
  set α := S.boundary.toCircle θ
  have hother : ∃ ζ : CirclePt, L.endpoints = {α, ζ} := by
    rcases hθ with h | h
    · exact ⟨L.endPt, by rw [L.endpoints_def, h]⟩
    · exact ⟨L.startPt, by rw [L.endpoints_def, pair_comm, h]⟩
  obtain ⟨ζ, hζ_end⟩ := hother
  have hζ_sup : ζ = S.supportRight α ∨ ζ = S.supportLeft α :=
    S.sideCurve_other_endpoint_eq_support i hζ_end
  have hvK : v ∈ S.K :=
    S.closure_P_subset_K (frontier_subset_closure (S.sideSeg_subset_frontier_P i hv))
  let vK : ↥S.K := ⟨v, hvK⟩
  have hv_in : v ∈ range (S.sideLineFn i) := by
    have hspec := S.sideLineFn_spec i
    let d₀ := dist (S.verts i)
      (S.verts ⟨(i.val + 1) % S.numSides, Nat.mod_lt _ (by have := S.three_le; omega)⟩)
    let γ : ℝ → X := fun u ↦ S.sideLineFn i (u * d₀)
    have hγ : TauCeti.IsGeodesicSegment γ (S.verts i)
        (S.verts ⟨(i.val + 1) % S.numSides, Nat.mod_lt _ (by have := S.three_le; omega)⟩) := by
      refine ⟨by simpa [γ] using hspec.2.1, by simpa [γ] using hspec.2.2, fun u₁ _ u₂ _ ↦ ?_⟩
      dsimp only [γ]
      rw [Metric.isIsometricLine_iff.mp hspec.1, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    have hv_seg : v ∈ S.geoSeg (S.verts i)
        (S.verts ⟨(i.val + 1) % S.numSides, Nat.mod_lt _ (by have := S.three_le; omega)⟩) := by
      rw [← S.sideSeg_eq i]; exact hv
    obtain ⟨t, _, ht⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg hv_seg hγ
    exact ⟨t * d₀, ht⟩
  have hv_proj : S.projCircle vK α = ζ := by
    let hne_vθ := S.mem_K_ne_mem_frontier_K vK.2 θ.2
    let σ_vθ := Classical.choose
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight vK.1 θ.1 hne_vθ)
    have hspec := Classical.choose_spec
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight vK.1 θ.1 hne_vθ)
    have hθ_in : θ.1 ∈ range (S.sideLineFn i) := by
      rw [← S.endpoints_curveOfLine (S.sideLineFn_isIsometricLine i) (S.sideLineFn_hne_K i) θ,
        ← S.sideCurve_eq i]
      change α ∈ L.endpoints
      rw [hζ_end]; exact Or.inl rfl
    have hrange_eq : range (S.sideLineFn i) = range σ_vθ := by
      by_contra hne_r
      exact hne_vθ (S.inter_subsingleton_of_isIsometricLine_ne (S.sideLineFn_isIsometricLine i)
        hspec.1 hne_r ⟨hv_in, ⟨0, hspec.2.1⟩⟩ ⟨hθ_in, ⟨dist vK.1 θ.1, hspec.2.2⟩⟩)
    let η := S.projBoundary vK θ
    have hη_in : η.1 ∈ range (S.sideLineFn i) := hrange_eq ▸ S.projBoundary_mem_range vK θ
    have hη_end : S.boundary.toCircle η ∈ ({α, ζ} : Set CirclePt) := by
      rw [← hζ_end]
      change S.boundary.toCircle η ∈ (S.sideCurve i).endpoints
      rw [S.sideCurve_eq i]
      exact (S.endpoints_curveOfLine (S.sideLineFn_isIsometricLine i)
        (S.sideLineFn_hne_K i) η).mpr hη_in
    have hne_ηα : S.boundary.toCircle η ≠ α := fun e ↦
      S.projBoundary_ne_self vK θ (S.boundary.toCircle.injective e)
    have hαθ : S.boundary.toCircle.symm α = θ := S.boundary.toCircle.symm_apply_apply θ
    rw [S.projCircle_def, hαθ]
    rcases hη_end with h1 | h2
    · exact absurd h1 hne_ηα
    · exact mem_singleton_iff.mp h2
  have hyK : Tendsto y l (𝓝 vK) := tendsto_subtype_rng.mpr hy
  have hy_proj : Tendsto (fun n ↦ S.projCircle (y n) α) l (𝓝 ζ) := by
    rw [← hv_proj]
    have hpf : ContinuousAt (fun z : ↥S.K ↦ S.projCircle z α) vK :=
      (S.continuous_projCircle.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact hpf.tendsto.comp hyK
  obtain ⟨hx_arc, hα_not⟩ := S.projCircle_mem_openCwArc_supports α hx
  simp_rw [S.geoThetaPseudoDist_eq_arcCrossRatioDist]
  exact tendsto_arcCrossRatioDist_atTop_of_tendsto_endpoint hx_arc hα_not
    (fun n ↦ (S.projCircle_mem_openCwArc_supports α (hyP n)).1) hζ_sup hy_proj

end SurroundingPolygonData

/-! ### 3. Weighted Boundary Sets (Definition 5) -/

/-- A countable dense subset `Θ = {θ_i | i ∈ ℕ} ⊂ ∂K` containing the endpoints of every side line
of `P`, equipped with positive summable weights `w_i > 0` (Definition 5 of `arXiv:2311.05968`). -/
structure SurroundingWeightedBoundarySet {X : Type*} [MetricSpace X]
    (S : SurroundingPolygonData X) where
  /-- Enumeration of the dense boundary subset `Θ ⊂ ∂K`. -/
  theta : ℕ → S.boundary.BoundaryPt
  /-- Density of `Θ` in `∂K`. -/
  dense_range : DenseRange theta
  /-- Both endpoints of every side line `σ_i` lie in `Θ`. -/
  side_endpoints_mem : ∀ i : Fin S.numSides,
    S.boundary.toCircle.symm (S.sideCurve i).startPt ∈ Set.range theta ∧
    S.boundary.toCircle.symm (S.sideCurve i).endPt ∈ Set.range theta
  /-- Positive weights `w_i`. -/
  weight : ℕ → ℝ
  /-- Strict positivity of every weight. -/
  weight_pos : ∀ i : ℕ, 0 < weight i
  /-- Convergence of `∑_{i=0}^∞ w_i`. -/
  summable_weight : Summable weight

/-- Every surrounding-polygon setup admits a `SurroundingWeightedBoundarySet`. -/
theorem nonempty_surroundingWeightedBoundarySet {X : Type*} [MetricSpace X]
    (S : SurroundingPolygonData X) :
    Nonempty (SurroundingWeightedBoundarySet S) := by
  obtain ⟨dC, hdC⟩ := TopologicalSpace.exists_dense_seq CirclePt
  let d₀ : ℕ → S.boundary.BoundaryPt := fun k ↦ S.boundary.toCircle.symm (dC k)
  have hd₀ : DenseRange d₀ := fun θ ↦ by
    rw [mem_closure_iff]
    intro U hU hθU
    obtain ⟨_, hkU, k, rfl⟩ := mem_closure_iff.mp (hdC (S.boundary.toCircle θ))
      (S.boundary.toCircle.symm ⁻¹' U) (hU.preimage S.boundary.toCircle.symm.continuous)
      (by simpa using hθU)
    exact ⟨d₀ k, hkU, k, rfl⟩
  let m := S.numSides
  let theta : ℕ → S.boundary.BoundaryPt := fun k ↦
    if hk₁ : k < m then S.boundary.toCircle.symm (S.sideCurve ⟨k, hk₁⟩).startPt
    else if hk₂ : k < 2 * m then
      S.boundary.toCircle.symm (S.sideCurve ⟨k - m, by omega⟩).endPt
    else d₀ (k - 2 * m)
  have hdense : DenseRange theta := by
    refine hd₀.mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨k + 2 * m, ?_⟩
    simp only [theta, show ¬ k + 2 * m < m by omega, show ¬ k + 2 * m < 2 * m by omega,
      ↓reduceDIte, Nat.add_sub_cancel]
  have hside : ∀ i : Fin S.numSides,
      S.boundary.toCircle.symm (S.sideCurve i).startPt ∈ Set.range theta ∧
      S.boundary.toCircle.symm (S.sideCurve i).endPt ∈ Set.range theta := by
    intro i
    have hi : i.1 < m := i.2
    refine ⟨⟨i.1, ?_⟩, ⟨i.1 + m, ?_⟩⟩
    · simp only [theta, hi, ↓reduceDIte]
    · simp only [theta, show ¬ i.1 + m < m by omega, show i.1 + m < 2 * m by omega,
        ↓reduceDIte, Nat.add_sub_cancel]
  exact ⟨{
    theta := theta
    dense_range := hdense
    side_endpoints_mem := hside
    weight := fun i ↦ (1 / 2 : ℝ) ^ i
    weight_pos := fun i ↦ by positivity
    summable_weight := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  }⟩

/-! ### 4. The Metric Space `(P, d)` and Topological Equivalence (Propositions 6 and 7) -/

/-- A point of the inner open convex polygon `P ⊂ K ⊂ X`, equipped with the weighted
cross-ratio metric determined by `W : SurroundingWeightedBoundarySet S`. -/
@[ext]
structure SurroundingPolyPoint {X : Type*} [MetricSpace X] (S : SurroundingPolygonData X)
    (W : SurroundingWeightedBoundarySet S) where
  /-- The underlying point in `X`. -/
  val : X
  /-- Membership in the open inner polygon interior `P`. -/
  mem : val ∈ S.P

namespace SurroundingPolyPoint

variable {X : Type*} [MetricSpace X] {S : SurroundingPolygonData X}
  {W : SurroundingWeightedBoundarySet S}

/-- View a `SurroundingPolyPoint` as a point of `↥S.K`. -/
def toK (x : SurroundingPolyPoint S W) : ↥S.K := ⟨x.val, S.P_subset_K x.mem⟩

@[simp]
theorem toK_val (x : SurroundingPolyPoint S W) : x.toK.1 = x.val := by rfl

/-- View a `SurroundingPolyPoint` as a point of the subspace `↥S.P`. -/
def toCarrier (x : SurroundingPolyPoint S W) : ↥S.P := ⟨x.val, x.mem⟩

@[simp]
theorem toCarrier_val (x : SurroundingPolyPoint S W) : x.toCarrier.1 = x.val := by rfl

end SurroundingPolyPoint

/-- The weighted cross-ratio metric `d(x, y) = ∑_{i=0}^∞ w_i d_{θ_i}(x, y)` on `P`
(Definition 5 and Subsection 4.1 of `arXiv:2311.05968`). -/
noncomputable def surroundingDist {X : Type*} [MetricSpace X] {S : SurroundingPolygonData X}
    {W : SurroundingWeightedBoundarySet S} (x y : SurroundingPolyPoint S W) : ℝ :=
  ∑' i : ℕ, W.weight i * S.geoThetaPseudoDist (W.theta i) x.toK y.toK

theorem surroundingDist_def {X : Type*} [MetricSpace X] {S : SurroundingPolygonData X}
    {W : SurroundingWeightedBoundarySet S} (x y : SurroundingPolyPoint S W) :
    surroundingDist x y =
      ∑' i : ℕ, W.weight i * S.geoThetaPseudoDist (W.theta i) x.toK y.toK := by
  rfl

namespace SurroundingPolyPoint

/-- The `S¹`-rescaled weighted cross-ratio metric `∑' i, w_i d_{toCircle θ_i}(x, y)` on `P`
corresponding to `surroundingDist` under `S.boundary.toCircle : ∂K ≃ₜ S¹`. -/
noncomputable def polyDist {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonData X} {W : SurroundingWeightedBoundarySet S}
    (x y : SurroundingPolyPoint S W) : ℝ :=
  ∑' i : ℕ, W.weight i * S.thetaPseudoDist (S.boundary.toCircle (W.theta i)) x.toK y.toK

/-- Exact scale-invariance: the `∂K` `ρ`-arc-length weighted metric `surroundingDist` equals
the `S¹`-rescaled weighted cross-ratio metric `SurroundingPolyPoint.polyDist`. -/
theorem surroundingDist_eq_polyDist {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonData X} {W : SurroundingWeightedBoundarySet S}
    (x y : SurroundingPolyPoint S W) :
    surroundingDist x y = x.polyDist y := by
  rw [surroundingDist_def, polyDist]
  refine tsum_congr fun i ↦ ?_
  rw [S.geoThetaPseudoDist_eq_thetaPseudoDist]

end SurroundingPolyPoint

/-- Summability of the weighted series defining `surroundingDist` (Definition 5). -/
theorem summable_surroundingDistTerm {X : Type*} [MetricSpace X] {S : SurroundingPolygonData X}
    {W : SurroundingWeightedBoundarySet S} (x y : SurroundingPolyPoint S W) :
    Summable (fun i : ℕ ↦ W.weight i * S.geoThetaPseudoDist (W.theta i) x.toK y.toK) := by
  have : CompactSpace S.boundary.BoundaryPt := isCompact_iff_compactSpace.mp S.isCompact_boundary
  have hcont : Continuous (fun θ : S.boundary.BoundaryPt ↦
      S.geoThetaPseudoDist θ x.toK y.toK) :=
    Continuous.comp
      (g := fun p : S.boundary.BoundaryPt × ↥S.P × ↥S.P ↦
        S.geoThetaPseudoDist p.1 ⟨p.2.1.1, S.P_subset_K p.2.1.2⟩
          ⟨p.2.2.1, S.P_subset_K p.2.2.2⟩)
      (f := fun θ : S.boundary.BoundaryPt ↦ (θ, x.toCarrier, y.toCarrier))
      S.continuous_geoThetaPseudoDist
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (W.weight_pos i).le (S.geoThetaPseudoDist_nonneg _ _ _))
    (fun i ↦ ?_) (W.summable_weight.mul_right M)
  have hle : S.geoThetaPseudoDist (W.theta i) x.toK y.toK ≤ M := by
    have h1 := hM (W.theta i) (mem_univ _)
    rwa [Real.norm_of_nonneg (S.geoThetaPseudoDist_nonneg _ _ _)] at h1
  exact mul_le_mul_of_nonneg_left hle (W.weight_pos i).le

/-- Each weighted directional pseudometric term is bounded above by `surroundingDist`. -/
theorem weight_mul_geoThetaPseudoDist_le_surroundingDist {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonData X} {W : SurroundingWeightedBoundarySet S}
    (i : ℕ) (x y : SurroundingPolyPoint S W) :
    W.weight i * S.geoThetaPseudoDist (W.theta i) x.toK y.toK ≤ surroundingDist x y := by
  rw [surroundingDist_def]
  exact (summable_surroundingDistTerm x y).le_tsum i fun j _ ↦
    mul_nonneg (W.weight_pos j).le (S.geoThetaPseudoDist_nonneg _ _ _)

private lemma surroundingDist_self {X : Type*} [MetricSpace X] {S : SurroundingPolygonData X}
    {W : SurroundingWeightedBoundarySet S} (x : SurroundingPolyPoint S W) :
    surroundingDist x x = 0 := by
  simp [surroundingDist_def]

private lemma surroundingDist_symm {X : Type*} [MetricSpace X] {S : SurroundingPolygonData X}
    {W : SurroundingWeightedBoundarySet S} (x y : SurroundingPolyPoint S W) :
    surroundingDist x y = surroundingDist y x := by
  simp only [surroundingDist_def, SurroundingPolygonData.geoThetaPseudoDist_symm]

private lemma surroundingDist_triangle {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonData X} {W : SurroundingWeightedBoundarySet S}
    (x z y : SurroundingPolyPoint S W) :
    surroundingDist x y ≤ surroundingDist x z + surroundingDist z y := by
  rw [surroundingDist_def, surroundingDist_def, surroundingDist_def,
    ← (summable_surroundingDistTerm x z).tsum_add (summable_surroundingDistTerm z y)]
  refine (summable_surroundingDistTerm x y).tsum_le_tsum (fun i ↦ ?_)
    ((summable_surroundingDistTerm x z).add (summable_surroundingDistTerm z y))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (S.geoThetaPseudoDist_triangle _ _ _ _) (W.weight_pos i).le

private lemma eq_of_surroundingDist_eq_zero {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonData X} {W : SurroundingWeightedBoundarySet S}
    {x y : SurroundingPolyPoint S W} (h : surroundingDist x y = 0) : x = y := by
  by_contra hxy
  have hxy' : x.toK ≠ y.toK := fun e ↦
    hxy (SurroundingPolyPoint.ext (congrArg Subtype.val e))
  set c := S.curveThrough hxy'
  have hopen : IsOpen ((S.boundary.toCircle ⁻¹' c.endpoints)ᶜ : Set S.boundary.BoundaryPt) := by
    rw [ProperDiskCurve.endpoints_def]
    refine (IsClosed.preimage S.boundary.toCircle.continuous ?_).isOpen_compl
    exact isClosed_singleton.union isClosed_singleton
  have hne : ((S.boundary.toCircle ⁻¹' c.endpoints)ᶜ : Set S.boundary.BoundaryPt).Nonempty := by
    obtain ⟨α, hα⟩ := exists_mem_openCwArc c.startPt_ne_endPt
    refine ⟨S.boundary.toCircle.symm α, fun hmem ↦ ?_⟩
    rw [mem_preimage, S.boundary.toCircle.apply_symm_apply] at hmem
    rcases hmem with h1 | h2
    · exact openCwArc.ne_left hα h1
    · exact openCwArc.ne_right hα h2
  obtain ⟨k, hk⟩ := W.dense_range.exists_mem_open hopen hne
  have hpos : 0 < S.geoThetaPseudoDist (W.theta k) x.toK y.toK :=
    S.geoThetaPseudoDist_pos_of_ne_of_not_endpoint (W.theta k) x.mem y.mem hxy' hk
  have hle := weight_mul_geoThetaPseudoDist_le_surroundingDist k x y
  linarith [mul_pos (W.weight_pos k) hpos]

/-- Proposition 6 of `arXiv:2311.05968` (Subsection 4.1): `(P, d)` is a metric space. -/
noncomputable instance instMetricSpaceSurroundingPolyPoint {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonData X} {W : SurroundingWeightedBoundarySet S} :
    MetricSpace (SurroundingPolyPoint S W) where
  dist := surroundingDist
  dist_self x := by exact surroundingDist_self x
  dist_comm x y := by exact surroundingDist_symm x y
  dist_triangle x z y := by exact surroundingDist_triangle x z y
  eq_of_dist_eq_zero h := by exact eq_of_surroundingDist_eq_zero h

@[simp]
theorem dist_surroundingPolyPoint_eq {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonData X} {W : SurroundingWeightedBoundarySet S}
    (x y : SurroundingPolyPoint S W) : dist x y = surroundingDist x y := by
  rfl

private lemma continuous_mk_surroundingPolyPoint {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonData X} {W : SurroundingWeightedBoundarySet S} :
    Continuous (fun z : ↥S.P ↦ (⟨z.1, z.2⟩ : SurroundingPolyPoint S W)) := by
  have : CompactSpace S.boundary.BoundaryPt := isCompact_iff_compactSpace.mp S.isCompact_boundary
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set Wsum := ∑' i : ℕ, W.weight i
  have hW_pos : 0 < Wsum := lt_of_lt_of_le (W.weight_pos 0)
    (W.summable_weight.le_tsum 0 fun j _ ↦ (W.weight_pos j).le)
  set ε' := ε / (2 * Wsum)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  let F : S.boundary.BoundaryPt × ↥S.P → ℝ := fun p ↦
    S.geoThetaPseudoDist p.1 ⟨z₀.1, S.P_subset_K z₀.2⟩ ⟨p.2.1, S.P_subset_K p.2.2⟩
  have hF_cont : Continuous F :=
    Continuous.comp
      (g := fun q : S.boundary.BoundaryPt × ↥S.P × ↥S.P ↦
        S.geoThetaPseudoDist q.1 ⟨q.2.1.1, S.P_subset_K q.2.1.2⟩ ⟨q.2.2.1, S.P_subset_K q.2.2.2⟩)
      (f := fun p : S.boundary.BoundaryPt × ↥S.P ↦ (p.1, z₀, p.2))
      S.continuous_geoThetaPseudoDist
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hopen : IsOpen (F ⁻¹' Iio ε') := isOpen_Iio.preimage hF_cont
  have hsub : (univ : Set S.boundary.BoundaryPt) ×ˢ ({z₀} : Set ↥S.P) ⊆ F ⁻¹' Iio ε' := by
    rintro ⟨θ, z⟩ ⟨_, rfl⟩
    simpa [F] using hε'_pos
  obtain ⟨U, V, _, hVopen, hUsub, hz₀V, htube⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVopen z₀ (hz₀V rfl)
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hzV : z ∈ V := hball hz
  have hterm : ∀ i : ℕ,
      W.weight i * S.geoThetaPseudoDist (W.theta i)
        ⟨z₀.1, S.P_subset_K z₀.2⟩ ⟨z.1, S.P_subset_K z.2⟩ ≤ W.weight i * ε' := fun i ↦ by
    have hlt : F (W.theta i, z) < ε' :=
      htube (Set.mk_mem_prod (hUsub (mem_univ (W.theta i))) hzV)
    exact mul_le_mul_of_nonneg_left hlt.le (W.weight_pos i).le
  rw [dist_comm, dist_surroundingPolyPoint_eq, surroundingDist_def]
  calc ∑' i : ℕ, W.weight i * S.geoThetaPseudoDist (W.theta i)
        ⟨z₀.1, S.P_subset_K z₀.2⟩ ⟨z.1, S.P_subset_K z.2⟩
      ≤ ∑' i : ℕ, W.weight i * ε' :=
        (summable_surroundingDistTerm (⟨z₀.1, z₀.2⟩ : SurroundingPolyPoint S W)
          ⟨z.1, z.2⟩).tsum_le_tsum hterm (W.summable_weight.mul_right ε')
    _ = Wsum * ε' := tsum_mul_right
    _ = ε / 2 := by dsimp only [ε']; field_simp [hW_pos.ne']
    _ < ε := by linarith

private lemma continuous_surroundingPolyPoint_val {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonData X} {W : SurroundingWeightedBoundarySet S} :
    Continuous (fun x : SurroundingPolyPoint S W ↦ x.val) := by
  rw [continuous_iff_seqContinuous]
  intro z z₀ hz
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  have hex : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ε₀ ≤ dist (z m).val z₀.val := hfreq
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
    (fun _ prev ↦ Classical.choose (hex (prev + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (φ n + 1))).1
  have hφ_dist : ∀ n : ℕ, ε₀ ≤ dist (z (φ n)).val z₀.val := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k => exact (Classical.choose_spec (hex (φ k + 1))).2
  obtain ⟨z', hz'_cl, ψ, hψ_strict, hz'_tend⟩ :=
    S.isCompact_closure_P.tendsto_subseq (fun n ↦ subset_closure (z (φ n)).mem)
  have hsub_tend_metric : Tendsto (fun n ↦ z (φ (ψ n))) atTop (𝓝 z₀) :=
    hz.comp (hφ_strict.comp hψ_strict).tendsto_atTop
  have hdist0 : Tendsto (fun n ↦ dist z₀ (z (φ (ψ n)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hsub_tend_metric ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsub_tend_metric ε hε
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
      exact hN n hn⟩
  have hz'_ne : z' ≠ z₀.val := by
    intro heq
    have hle : ε₀ ≤ dist z' z₀.val :=
      ge_of_tendsto (hz'_tend.dist tendsto_const_nhds)
        (Filter.Eventually.of_forall fun n ↦ hφ_dist (ψ n))
    rw [heq, dist_self] at hle
    linarith
  have hcl_eq : closure S.P = S.P ∪ frontier S.P := by
    rw [closure_eq_interior_union_frontier, S.isOpen_P.interior_eq]
  rcases hcl_eq ▸ hz'_cl with hz'P | hz'fr
  · let z'Pt : SurroundingPolyPoint S W := ⟨z', hz'P⟩
    have hne' : z₀.toK ≠ z'Pt.toK := fun e ↦
      hz'_ne (congrArg Subtype.val e).symm
    set c := S.curveThrough hne'
    have hopen : IsOpen ((S.boundary.toCircle ⁻¹' c.endpoints)ᶜ : Set S.boundary.BoundaryPt) := by
      rw [ProperDiskCurve.endpoints_def]
      refine (IsClosed.preimage S.boundary.toCircle.continuous ?_).isOpen_compl
      exact isClosed_singleton.union isClosed_singleton
    have hne_c :
        ((S.boundary.toCircle ⁻¹' c.endpoints)ᶜ : Set S.boundary.BoundaryPt).Nonempty := by
      obtain ⟨α, hα⟩ := exists_mem_openCwArc c.startPt_ne_endPt
      refine ⟨S.boundary.toCircle.symm α, fun hmem ↦ ?_⟩
      rw [mem_preimage, S.boundary.toCircle.apply_symm_apply] at hmem
      rcases hmem with h1 | h2
      · exact openCwArc.ne_left hα h1
      · exact openCwArc.ne_right hα h2
    obtain ⟨k, hk⟩ := W.dense_range.exists_mem_open hopen hne_c
    have hpos : 0 < S.geoThetaPseudoDist (W.theta k) z₀.toK z'Pt.toK :=
      S.geoThetaPseudoDist_pos_of_ne_of_not_endpoint (W.theta k) z₀.mem z'Pt.mem hne' hk
    have hcont_k : Continuous (fun w : ↥S.P ↦
        S.geoThetaPseudoDist (W.theta k) ⟨z₀.toCarrier.1, S.P_subset_K z₀.toCarrier.2⟩
          ⟨w.1, S.P_subset_K w.2⟩) :=
      Continuous.comp
        (g := fun q : S.boundary.BoundaryPt × ↥S.P × ↥S.P ↦
          S.geoThetaPseudoDist q.1 ⟨q.2.1.1, S.P_subset_K q.2.1.2⟩
            ⟨q.2.2.1, S.P_subset_K q.2.2.2⟩)
        (f := fun w : ↥S.P ↦ (W.theta k, z₀.toCarrier, w))
        S.continuous_geoThetaPseudoDist
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have ht_sub : Tendsto (fun n ↦ (z (φ (ψ n))).toCarrier) atTop (𝓝 z'Pt.toCarrier) :=
      tendsto_subtype_rng.mpr hz'_tend
    have ht_gk : Tendsto (fun n ↦
        S.geoThetaPseudoDist (W.theta k) ⟨z₀.toCarrier.1, S.P_subset_K z₀.toCarrier.2⟩
          ⟨(z (φ (ψ n))).toCarrier.1, S.P_subset_K (z (φ (ψ n))).toCarrier.2⟩)
        atTop (𝓝 (S.geoThetaPseudoDist (W.theta k) ⟨z₀.toCarrier.1, S.P_subset_K z₀.toCarrier.2⟩
          ⟨z'Pt.toCarrier.1, S.P_subset_K z'Pt.toCarrier.2⟩)) :=
      (hcont_k.continuousAt (x := z'Pt.toCarrier)).tendsto.comp ht_sub
    have hgk_eq : ∀ w : SurroundingPolyPoint S W,
        S.geoThetaPseudoDist (W.theta k) ⟨z₀.toCarrier.1, S.P_subset_K z₀.toCarrier.2⟩
          ⟨w.toCarrier.1, S.P_subset_K w.toCarrier.2⟩ =
        S.geoThetaPseudoDist (W.theta k) z₀.toK w.toK := fun _ ↦ rfl
    have ht_pos : Tendsto (fun n ↦
        W.weight k * S.geoThetaPseudoDist (W.theta k) z₀.toK (z (φ (ψ n))).toK)
        atTop (𝓝 (W.weight k * S.geoThetaPseudoDist (W.theta k) z₀.toK z'Pt.toK)) := by
      simpa only [hgk_eq] using tendsto_const_nhds.mul ht_gk
    have hle_zero : W.weight k * S.geoThetaPseudoDist (W.theta k) z₀.toK z'Pt.toK ≤ 0 :=
      le_of_tendsto_of_tendsto ht_pos hdist0
        (Filter.Eventually.of_forall fun n ↦
          weight_mul_geoThetaPseudoDist_le_surroundingDist k z₀ (z (φ (ψ n))))
    linarith [mul_pos (W.weight_pos k) hpos]
  · rw [S.frontier_P_eq, mem_iUnion] at hz'fr
    obtain ⟨i, hi⟩ := hz'fr
    obtain ⟨k, hk⟩ := (W.side_endpoints_mem i).1
    have hv_side : z' ∈ S.sideSeg i := by
      rw [S.sideSeg_eq i, S.mem_geoSeg_iff]; exact hi
    have htop : Tendsto (fun n ↦
        S.geoThetaPseudoDist (W.theta k) z₀.toK (z (φ (ψ n))).toK) atTop atTop := by
      refine S.tendsto_geoThetaPseudoDist_atTop_of_tendsto_sideSeg i ?_ z₀.mem hv_side
        (fun n ↦ (z (φ (ψ n))).mem) hz'_tend
      rw [hk, S.boundary.toCircle.apply_symm_apply]
      exact (S.sideCurve i).startPt_mem_endpoints
    have hdist_top : Tendsto (fun n ↦ dist z₀ (z (φ (ψ n)))) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ weight_mul_geoThetaPseudoDist_le_surroundingDist k z₀
          (z (φ (ψ n))))
        (Filter.Tendsto.const_mul_atTop (W.weight_pos k) htop)
    have hgt1 : ∀ᶠ n in atTop, (1 : ℝ) ≤ dist z₀ (z (φ (ψ n))) :=
      hdist_top.eventually_ge_atTop 1
    have hlt1 : ∀ᶠ n in atTop, dist z₀ (z (φ (ψ n))) < 1 :=
      (Metric.tendsto_nhds.mp hdist0 1 zero_lt_one).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn; exact hn
    obtain ⟨n, h1, h2⟩ := (hgt1.and hlt1).exists
    linarith

/-- Proposition 7 of `arXiv:2311.05968` (Subsection 4.1): the metric topology on `(P, d)` is
homeomorphic to the ambient `(X, ρ)` subspace topology on `S.P`. -/
noncomputable def surroundingPolyPointHomeomorph {X : Type*} [MetricSpace X]
    (S : SurroundingPolygonData X) (W : SurroundingWeightedBoundarySet S) :
    SurroundingPolyPoint S W ≃ₜ ↥S.P where
  toFun x := x.toCarrier
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_surroundingPolyPoint_val.subtype_mk _
  continuous_invFun := continuous_mk_surroundingPolyPoint

@[simp]
theorem surroundingPolyPointHomeomorph_apply {X : Type*} [MetricSpace X]
    (S : SurroundingPolygonData X) (W : SurroundingWeightedBoundarySet S)
    (x : SurroundingPolyPoint S W) :
    surroundingPolyPointHomeomorph S W x = x.toCarrier := by rfl

@[simp]
theorem surroundingPolyPointHomeomorph_symm_apply {X : Type*} [MetricSpace X]
    (S : SurroundingPolygonData X) (W : SurroundingWeightedBoundarySet S) (z : ↥S.P) :
    (surroundingPolyPointHomeomorph S W).symm z = ⟨z.1, z.2⟩ := by rfl

end Papers.arxiv_2311_05968
