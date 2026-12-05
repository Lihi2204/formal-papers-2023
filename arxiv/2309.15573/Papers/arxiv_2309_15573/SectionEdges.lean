module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Potapov, Jason Ralph, Theofilos
   Triommatis, "The Maximum Cover with Rotating Field of View", arXiv:2309.15573 (v1),
   https://arxiv.org/abs/2309.15573. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_15573/README.md.
-/

public import Papers.arxiv_2309_15573.GlobalObjectiveAndEdges

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski

/-!
# Repaired Per-Section Upper and Lower Edges (`arXiv:2309.15573v1`)

Formalization of the unique upper (far) and lower (near) edge assignment per angular vertex
section repairing `Alg:Upper_Lower` (`archive.tex:1514-1534`) for strictly positively convex
polygons in `EuclideanSpace ℝ (Fin 2)` with exterior center `C ∉ poly.hull ℝ`, proved under
standard Lean axioms:

* **Unique upper and lower edges per section**: `IsSectionUpperEdge`, `IsSectionLowerEdge`,
  `existsUnique_sectionUpperEdge`, `existsUnique_sectionLowerEdge`, `sectionUpperEdge`, and
  `sectionLowerEdge`.
* **Exact ray-entry/exit parameters and section characterization**: `section_ray_params` and
  `closedVertexSection_eq_inter_closedEdgeHalfPlanes`, showing every vertex section `S_i` is
  precisely the intersection of its angular sector with the two closed edge half-planes
  `sectionLowerEdge` and `sectionUpperEdge`.

## Main declarations

* `IsSectionUpperEdge`, `IsSectionLowerEdge`, `existsUnique_sectionUpperEdge`,
  `existsUnique_sectionLowerEdge`, `sectionUpperEdge`, `sectionUpperEdge_def`,
  `sectionUpperEdge_spec`, `sectionLowerEdge`, `sectionLowerEdge_def`, `sectionLowerEdge_spec`,
  `section_ray_params`, `closedVertexSection_eq_inter_closedEdgeHalfPlanes`.

## Source correspondence

* `archive.tex` (`arXiv:2309.15573v1`):
  - Section 4 (`Definition 4`, L1170-1176) & Section 5 (`Alg:Upper_Lower`, L1514-1534):
    repaired per-section `(sectionLowerEdge, sectionUpperEdge)` assignment, ray-entry/exit bounds
    `section_ray_params`, and half-plane representation
    `closedVertexSection_eq_inter_closedEdgeHalfPlanes`.

## Formalization Notes

* `Alg:Upper_Lower` (`archive.tex:1514-1534`) outputs flat vertex lists and fails with collinear
  vertices or on the final vertex step (refuted in `GlobalObjectiveAndEdges.lean`).
  `sectionLowerEdge` and `sectionUpperEdge` resolve this using `sortedVertexAngles` and exact
  boundary-ray crossings.
-/

public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set Filter
open scoped Real EuclideanGeometry Topology

/-! ### Section 1: Boundary Crossings and Unique Section Edges -/

section RepairedSectionEdges

private lemma edgeSet_eq_segment {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (e : Fin n) :
    poly.edgeSet ℝ e = segment ℝ (poly e) (poly (finRotate n e)) := by
  rw [Polygon.edgeSet_eq_image_edgePath, segment_eq_image_lineMap]
  rfl

private lemma add_smul_mem_segment_ray {C u : EuclideanSpace ℝ (Fin 2)} {t_l t_u t : ℝ}
    (hl : t_l ≤ t) (hu : t ≤ t_u) (hlt : t_l < t_u) :
    C + t • u ∈ segment ℝ (C + t_l • u) (C + t_u • u) := by
  refine ⟨(t_u - t) / (t_u - t_l), (t - t_l) / (t_u - t_l),
    div_nonneg (sub_nonneg.mpr hu) (by linarith), div_nonneg (sub_nonneg.mpr hl) (by linarith),
    by field_simp [show t_u - t_l ≠ 0 by linarith]; ring, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_smul]
  have h1 : (t_u - t) / (t_u - t_l) + (t - t_l) / (t_u - t_l) = 1 := by
    field_simp [show t_u - t_l ≠ 0 by linarith]; ring
  have h2 : (t_u - t) / (t_u - t_l) * t_l + (t - t_l) / (t_u - t_l) * t_u = t := by
    field_simp [show t_u - t_l ≠ 0 by linarith]; ring
  calc ((t_u - t) / (t_u - t_l)) • C + (((t_u - t) / (t_u - t_l)) * t_l) • u +
        (((t - t_l) / (t_u - t_l)) • C + (((t - t_l) / (t_u - t_l)) * t_u) • u)
      = ((t_u - t) / (t_u - t_l) + (t - t_l) / (t_u - t_l)) • C +
          ((t_u - t) / (t_u - t_l) * t_l + (t - t_l) / (t_u - t_l) * t_u) • u := by module
    _ = C + t • u := by rw [h1, h2, one_smul]

private lemma line_inter_hull_segment_bounds {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ) {α : ℝ}
    (hlo : (sortedVertexAngles poly C hconv hC)[0]'(by
      have := two_le_sortedVertexAngles_length poly C hconv hC; omega) < α)
    (hhi : α < (sortedVertexAngles poly C hconv hC)[(sortedVertexAngles poly C hconv hC).length -
      1]'(by have := two_le_sortedVertexAngles_length poly C hconv hC; omega)) :
    ∃ t_l t_u : ℝ, 0 < t_l ∧ t_l < t_u ∧
      (∀ t : ℝ, C + t • unitDir (exteriorRefAngle poly C hconv hC + α) ∈ poly.hull ℝ ↔
        t ∈ Icc t_l t_u) ∧
      C + t_l • unitDir (exteriorRefAngle poly C hconv hC + α) ∈ poly.boundary ℝ ∧
      C + t_u • unitDir (exteriorRefAngle poly C hconv hC + α) ∈ poly.boundary ℝ := by
  have h2 := two_le_sortedVertexAngles_length poly C hconv hC
  let θ₀ := exteriorRefAngle poly C hconv hC
  have hm0 := sortedVertexAngles_mem_Ioo poly C hconv hC
    (List.getElem_mem (l := sortedVertexAngles poly C hconv hC) (n := 0) (by omega))
  have hml := sortedVertexAngles_mem_Ioo poly C hconv hC
    (List.getElem_mem (l := sortedVertexAngles poly C hconv hC)
      (n := (sortedVertexAngles poly C hconv hC).length - 1) (by omega))
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (hm0.1.trans hlo) (hhi.trans hml.2)
  let ray : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ C + t • unitDir (θ₀ + α)
  have hray_cont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have hray_pos : ∀ t : ℝ, ray t ∈ poly.hull ℝ → 0 < t := fun t ht ↦ by
    have him := exteriorRefAngle_spec poly C hconv hC ht
    rw [show (planeToComplexL2 (ray t - C) / planeToComplexL2 (unitDir θ₀)).im =
        stdPlaneOrientation.areaForm (unitDir θ₀) (t • unitDir (θ₀ + α)) by
      rw [Complex.div_im, stdPlaneOrientation_areaForm_apply]
      simp [ray, Complex.normSq_apply, show Real.cos θ₀ * Real.cos θ₀ +
        Real.sin θ₀ * Real.sin θ₀ = 1 by simpa [sq] using Real.cos_sq_add_sin_sq θ₀]; ring,
      map_smul, areaForm_unitDir_unitDir, add_sub_cancel_left, smul_eq_mul] at him
    exact (mul_pos_iff_of_pos_right hsinα).mp him
  obtain ⟨x_int, hx_int, hx_ang⟩ := exists_mem_interior_hull_on_ray poly C hconv hC hlo hhi
  let t_int : ℝ := ‖x_int - C‖
  have ht_int_pos : 0 < t_int :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC (interior_subset hx_int)))
  have hray_int : ray t_int = x_int := by
    have hs := sub_eq_norm_smul_unitDir C x_int θ₀
    rw [hx_ang] at hs; exact (eq_add_of_sub_eq' hs).symm
  let T : Set ℝ := {t : ℝ | ray t ∈ poly.hull ℝ}
  have hT_cl : IsClosed T := poly.isCompact_hull.isClosed.preimage hray_cont
  have hT_ne : T.Nonempty := ⟨t_int, by
    change ray t_int ∈ poly.hull ℝ; rw [hray_int]; exact interior_subset hx_int⟩
  have hT_bddL : BddBelow T := ⟨0, fun t ht ↦ (hray_pos t ht).le⟩
  have hT_bddU : BddAbove T := by
    obtain ⟨R, hR⟩ := poly.isBounded_hull.subset_ball C
    refine ⟨max R 0, fun t htm ↦ ?_⟩
    have hd := Metric.mem_ball.mp (hR htm)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hray_pos t htm).le,
      norm_unitDir, mul_one] at hd
    exact hd.le.trans (le_max_left _ _)
  let t_l := sInf T; let t_u := sSup T
  have htl_mem : t_l ∈ T := hT_cl.csInf_mem hT_ne hT_bddL
  have htu_mem : t_u ∈ T := hT_cl.csSup_mem hT_ne hT_bddU
  have htl_pos : 0 < t_l := hray_pos t_l htl_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_int)
  have htl_lt : t_l < t_int := by
    have ht' : t_int - min (δ / 2) (t_int / 2) ∈ T :=
      interior_subset (s := poly.hull ℝ) <| hball <| by
        rw [Metric.mem_ball, ← hray_int, dist_eq_norm,
          show ray (t_int - min (δ / 2) (t_int / 2)) - ray t_int =
            -(min (δ / 2) (t_int / 2)) • unitDir (θ₀ + α) by dsimp [ray]; module,
          norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), norm_unitDir, mul_one]
        exact (min_le_left _ _).trans_lt (by linarith)
    exact (csInf_le hT_bddL ht').trans_lt (by linarith [lt_min (half_pos hδ) (half_pos ht_int_pos)])
  have htu_gt : t_int < t_u := by
    have ht' : t_int + δ / 2 ∈ T := interior_subset (s := poly.hull ℝ) <| hball <| by
      rw [Metric.mem_ball, ← hray_int, dist_eq_norm,
        show ray (t_int + δ / 2) - ray t_int = (δ / 2) • unitDir (θ₀ + α) by dsimp [ray]; module,
        norm_smul, Real.norm_of_nonneg (by positivity), norm_unitDir, mul_one]; linarith
    exact (by linarith : t_int < t_int + δ / 2).trans_le (le_csSup hT_bddU ht')
  have h_not_int : ∀ {s : ℝ}, (∀ t ∈ T, s ≤ t) ∨ (∀ t ∈ T, t ≤ s) →
      ray s ∉ interior (poly.hull ℝ) := by
    intro s hs_ext hint
    obtain ⟨ε, hε, hsb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    rcases hs_ext with hl | hu
    · have hs' : s - ε / 2 ∈ T := interior_subset (s := poly.hull ℝ) <| hsb <| by
        rw [Metric.mem_ball, dist_eq_norm,
          show ray (s - ε / 2) - ray s = -(ε / 2) • unitDir (θ₀ + α) by dsimp [ray]; module,
          norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), norm_unitDir, mul_one]
        linarith
      linarith [hl _ hs']
    · have hs' : s + ε / 2 ∈ T := interior_subset (s := poly.hull ℝ) <| hsb <| by
        rw [Metric.mem_ball, dist_eq_norm,
          show ray (s + ε / 2) - ray s = (ε / 2) • unitDir (θ₀ + α) by dsimp [ray]; module,
          norm_smul, Real.norm_of_nonneg (by positivity), norm_unitDir, mul_one]; linarith
      linarith [hu _ hs']
  refine ⟨t_l, t_u, htl_pos, htl_lt.trans htu_gt, fun t ↦ ⟨fun ht ↦ ⟨csInf_le hT_bddL ht,
      le_csSup hT_bddU ht⟩, fun ⟨hl, hu⟩ ↦ ?_⟩, ?_, ?_⟩
  · exact (poly.convex_hull ℝ).segment_subset htl_mem htu_mem
      (add_smul_mem_segment_ray hl hu (htl_lt.trans htu_gt))
  · rw [← hconv.frontier_hull_eq_boundary, frontier_eq_closure_inter_closure,
      poly.isCompact_hull.isClosed.closure_eq, closure_compl, mem_inter_iff, mem_compl_iff]
    exact ⟨htl_mem, h_not_int (Or.inl fun _ ht ↦ csInf_le hT_bddL ht)⟩
  · rw [← hconv.frontier_hull_eq_boundary, frontier_eq_closure_inter_closure,
      poly.isCompact_hull.isClosed.closure_eq, closure_compl, mem_inter_iff, mem_compl_iff]
    exact ⟨htu_mem, h_not_int (Or.inr fun _ ht ↦ le_csSup hT_bddU ht)⟩

private lemma ccwAngle_add_smul_unitDir {θ₀ γ t : ℝ} (ht : 0 < t) (hγ : γ ∈ Ioo 0 π) :
    ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (t • unitDir (θ₀ + γ))) = γ := by
  have heq : planeToComplexL2 (t • unitDir (θ₀ + γ)) =
      t • (planeToComplexL2 (unitDir θ₀) * Complex.exp ((γ : ℂ) * Complex.I)) := by
    rw [map_smul, planeToComplexL2_unitDir, Complex.ofReal_add, add_mul, Complex.exp_add,
      ← planeToComplexL2_unitDir]
  rw [heq]
  exact ccwAngle_smul_mul_exp (planeToComplexL2_unitDir_ne_zero θ₀) ht hγ.1.le
    (hγ.2.trans (by linarith [Real.pi_pos]))

private lemma section_midpoint_bounds {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    have h2 : 2 ≤ (sortedVertexAngles poly C hconv hC).length :=
      two_le_sortedVertexAngles_length poly C hconv hC
    let a_i := (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))
    let b_i := (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)
    let γ := (a_i + b_i) / 2
    γ ∈ Ioo 0 π ∧ (a_i < γ ∧ γ < b_i) ∧
      (sortedVertexAngles poly C hconv hC)[0]'(by omega) < γ ∧
      γ < (sortedVertexAngles poly C hconv hC)[
        (sortedVertexAngles poly C hconv hC).length - 1]'(by omega) := by
  have h2 := two_le_sortedVertexAngles_length poly C hconv hC
  have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  have hslt := sortedLT_sortedVertexAngles poly C hconv hC
  let a_i := (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))
  let b_i := (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)
  let γ := (a_i + b_i) / 2
  have hγ : γ ∈ Ioo 0 π := ⟨by dsimp [γ]; linarith [hb.1.1, hb.2.2.1],
    by dsimp [γ]; linarith [hb.2.1.2, hb.2.2.1]⟩
  have hγab : a_i < γ ∧ γ < b_i := ⟨by dsimp [γ]; linarith [hb.2.2.1],
    by dsimp [γ]; linarith [hb.2.2.1]⟩
  have hlo : (sortedVertexAngles poly C hconv hC)[0]'(by omega) < γ := lt_of_le_of_lt
    ((hslt.getElem_le_getElem_iff (hi := by omega)
      (hj := lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))).mpr (Nat.zero_le i.1)) hγab.1
  have hhi : γ < (sortedVertexAngles poly C hconv hC)[
      (sortedVertexAngles poly C hconv hC).length - 1]'(by omega) := lt_of_lt_of_le hγab.2
    ((hslt.getElem_le_getElem_iff (hi := Nat.add_lt_of_lt_sub i.isLt)
      (hj := by omega)).mpr (Nat.le_sub_one_of_lt (Nat.add_lt_of_lt_sub i.isLt)))
  exact ⟨hγ, hγab, hlo, hhi⟩

private lemma areaForm_edge_from_center {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2)) (e : Fin n) :
    stdPlaneOrientation.areaForm (poly e - C) (poly (finRotate n e) - C) =
      stdPlaneOrientation.areaForm (poly.edgeVec e) (C - poly e) := by
  rw [edgeVec_def, vsub_eq_sub, show poly (finRotate n e) - C =
      (poly (finRotate n e) - poly e) + (poly e - C) by module,
    map_add, stdPlaneOrientation.areaForm_apply_self, add_zero,
    stdPlaneOrientation.areaForm_swap,
    show C - poly e = -(poly e - C) by module, map_neg]

private lemma areaForm_pos_of_ccwAngle_lt {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ poly.hull ℝ) (hq : q ∈ poly.hull ℝ)
    (hlt : ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (p - C)) <
      ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (q - C))) :
    0 < stdPlaneOrientation.areaForm (p - C) (q - C) := by
  let θ₀ := exteriorRefAngle poly C hconv hC
  have hr1 : 0 < ‖p - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hp))
  have hr2 : 0 < ‖q - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hq))
  have hI1 := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hp
  have hI2 := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hq
  conv_rhs => rw [sub_eq_norm_smul_unitDir C p θ₀, sub_eq_norm_smul_unitDir C q θ₀]
  rw [map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    areaForm_unitDir_unitDir, add_sub_add_left_eq_sub]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [hI1.1, hI2.2])
  exact mul_pos hr2 (mul_pos hr1 hsin)

private lemma boundary_edge_spanning_section {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) {t : ℝ}
    (hmem : C + t • unitDir (exteriorRefAngle poly C hconv hC +
        ((sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) +
          (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)) / 2) ∈
      poly.boundary ℝ) :
    ∃ e : Fin n,
      C + t • unitDir (exteriorRefAngle poly C hconv hC +
          ((sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) +
            (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)) / 2) ∈
        poly.edgeSet ℝ e ∧
      stdPlaneOrientation.areaForm (poly.edgeVec e)
        (C + t • unitDir (exteriorRefAngle poly C hconv hC +
            ((sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) +
              (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)) / 2) -
          poly e) = 0 ∧
      ((ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
          (planeToComplexL2 (poly e - C)) ≤
          (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) ∧
        (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ≤
          ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
            (planeToComplexL2 (poly (finRotate n e) - C))) ∨
       (ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
          (planeToComplexL2 (poly (finRotate n e) - C)) ≤
          (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) ∧
        (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ≤
          ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
            (planeToComplexL2 (poly e - C)))) := by
  let θ₀ := exteriorRefAngle poly C hconv hC
  let ang := sortedVertexAngles poly C hconv hC
  have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  let a_i := ang[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))
  let b_i := ang[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)
  let γ := (a_i + b_i) / 2
  obtain ⟨hγ, hγab, _, _⟩ := section_midpoint_bounds poly C hconv hC i
  rw [Polygon.mem_boundary_iff] at hmem
  obtain ⟨e, u_p, hu_p, he_eq⟩ := hmem
  have he : C + t • unitDir (θ₀ + γ) ∈ poly.edgeSet ℝ e :=
    (Polygon.edgeSet_eq_image_edgePath ℝ poly e).symm ▸ ⟨u_p, hu_p, he_eq⟩
  rw [edgeSet_eq_segment] at he
  obtain ⟨u, v, hu0, hv0, huv, heq⟩ := he
  let d : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ stdPlaneOrientation.areaForm (unitDir (θ₀ + γ)) (y - C)
  have hd_x : d (C + t • unitDir (θ₀ + γ)) = 0 := by
    dsimp [d]
    rw [add_sub_cancel_left, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero]
  have hd_sgn : ∀ y ∈ poly.hull ℝ,
      (0 < d y ↔ γ < ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (y - C))) ∧
      (d y < 0 ↔ ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (y - C)) < γ) := by
    intro y hy
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hy))
    have hψ := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hy
    have hdx : d y = ‖y - C‖ * Real.sin
        (ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (y - C)) - γ) := by
      dsimp [d]; conv_lhs => rw [sub_eq_norm_smul_unitDir C y θ₀]
      rw [map_smul, areaForm_unitDir_unitDir, smul_eq_mul, add_sub_add_left_eq_sub]
    have hdx' : -d y = ‖y - C‖ * Real.sin
        (γ - ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (y - C))) := by
      rw [hdx, ← mul_neg, ← Real.sin_neg]; congr 2; ring
    have hdI : ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (y - C)) - γ ∈
        Ioo (-π) π := by
      dsimp only [θ₀, γ, a_i, b_i, ang] at *
      exact ⟨by linarith [hψ.1, hγ.2], by linarith [hψ.2, hγ.1]⟩
    have hdI' : γ - ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (y - C)) ∈
        Ioo (-π) π := by
      dsimp only [θ₀, γ, a_i, b_i, ang] at *
      exact ⟨by linarith [hψ.2, hγ.1], by linarith [hψ.1, hγ.2]⟩
    exact ⟨by rw [hdx, mul_pos_iff_of_pos_left hr, sin_pos_iff_pos_of_mem_Ioo_neg_pi_pi hdI,
        sub_pos],
      by rw [← neg_pos, hdx', mul_pos_iff_of_pos_left hr,
        sin_pos_iff_pos_of_mem_Ioo_neg_pi_pi hdI', sub_pos]⟩
  have hno_γ : ∀ k : Fin n,
      ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (poly k - C)) ≠ γ := by
    intro k hk
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (mem_sortedVertexAngles_iff.mpr ⟨k, hk⟩)
    rcases le_or_gt j i.1 with hji | hij
    · have hle := ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_le_getElem_iff
        (hi := hj) (hj := lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))).mpr hji
      dsimp only [θ₀, γ, a_i, b_i, ang] at *; linarith [hγab.1, hj_eq]
    · have hle := ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_le_getElem_iff
        (hi := Nat.add_lt_of_lt_sub i.isLt) (hj := hj)).mpr hij
      dsimp only [θ₀, γ, a_i, b_i, ang] at *; linarith [hγab.2, hj_eq]
  have hd_ne : ∀ k : Fin n, d (poly k) ≠ 0 := fun k h0 ↦ hno_γ k <|
    le_antisymm (not_lt.mp ((hd_sgn _ (poly.apply_mem_hull ℝ k)).1.not.mp h0.not_gt))
      (not_lt.mp ((hd_sgn _ (poly.apply_mem_hull ℝ k)).2.not.mp h0.not_lt))
  have hlin : u * d (poly e) + v * d (poly (finRotate n e)) = 0 := by
    have hs : u • poly e + v • poly (finRotate n e) - C =
        u • (poly e - C) + v • (poly (finRotate n e) - C) := by
      calc u • poly e + v • poly (finRotate n e) - C
          = u • poly e + v • poly (finRotate n e) - (u + v) • C := by rw [huv, one_smul]
        _ = u • (poly e - C) + v • (poly (finRotate n e) - C) := by rw [add_smul]; module
    have hx := congrArg d heq
    rw [hd_x] at hx
    change stdPlaneOrientation.areaForm (unitDir (θ₀ + γ))
      (u • poly e + v • poly (finRotate n e) - C) = 0 at hx
    rw [hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hx
    exact hx
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 fun h0 ↦ by
    rw [← h0, zero_mul, zero_add] at hlin
    rcases mul_eq_zero.mp hlin with rfl | hd0
    · linarith
    · exact hd_ne _ hd0
  have hv_pos : 0 < v := lt_of_le_of_ne hv0 fun h0 ↦ by
    rw [← h0, zero_mul, add_zero] at hlin
    rcases mul_eq_zero.mp hlin with rfl | hd0
    · linarith
    · exact hd_ne _ hd0
  have haf : stdPlaneOrientation.areaForm (poly.edgeVec e)
      (C + t • unitDir (θ₀ + γ) - poly e) = 0 := by
    have hs : C + t • unitDir (θ₀ + γ) - poly e = v • poly.edgeVec e := by
      rw [← heq, edgeVec_def, vsub_eq_sub, show (u • poly e + v • poly (finRotate n e)) - poly e =
          v • (poly (finRotate n e) - poly e) + (u + v - 1) • poly e by module,
        huv, sub_self, zero_smul, add_zero]
    rw [hs, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero]
  have hclamp : ∀ k : Fin n,
      (d (poly k) < 0 → ccwAngle (planeToComplexL2 (unitDir θ₀))
        (planeToComplexL2 (poly k - C)) ≤ a_i) ∧
      (0 < d (poly k) → b_i ≤ ccwAngle (planeToComplexL2 (unitDir θ₀))
        (planeToComplexL2 (poly k - C))) := fun k ↦ by
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (mem_sortedVertexAngles_iff.mpr ⟨k, rfl⟩)
    refine ⟨fun hn ↦ ?_, fun hp ↦ ?_⟩
    · have hlt := (hd_sgn _ (poly.apply_mem_hull ℝ k)).2.mp hn
      rcases le_or_gt j i.1 with hji | hij
      · exact hj_eq ▸ ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_le_getElem_iff
          (hi := hj) (hj := lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))).mpr hji
      · have hle := ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_le_getElem_iff
          (hi := Nat.add_lt_of_lt_sub i.isLt) (hj := hj)).mpr hij
        dsimp only [θ₀, γ, a_i, b_i, ang] at *; linarith [hγab.2, hj_eq]
    · have hlt := (hd_sgn _ (poly.apply_mem_hull ℝ k)).1.mp hp
      rcases le_or_gt j i.1 with hji | hij
      · have hle := ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_le_getElem_iff
          (hi := hj) (hj := lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))).mpr hji
        dsimp only [θ₀, γ, a_i, b_i, ang] at *; linarith [hγab.1, hj_eq]
      · exact hj_eq ▸ ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_le_getElem_iff
          (hi := Nat.add_lt_of_lt_sub i.isLt) (hj := hj)).mpr hij
  refine ⟨e, edgeSet_eq_segment poly e ▸ ⟨u, v, hu0, hv0, huv, heq⟩, haf, ?_⟩
  rcases lt_or_gt_of_ne (hd_ne e) with hn | hp
  · exact Or.inl ⟨(hclamp e).1 hn, (hclamp (finRotate n e)).2 (by nlinarith)⟩
  · exact Or.inr ⟨(hclamp (finRotate n e)).1 (by nlinarith), (hclamp e).2 hp⟩

private lemma two_edges_inter_open_eq {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {e₁ e₂ : Fin n} {x : EuclideanSpace ℝ (Fin 2)}
    (hx1 : stdPlaneOrientation.areaForm (poly.edgeVec e₁) (x - poly e₁) = 0)
    (hx2 : x ∈ poly.edgeSet ℝ e₂) (hne1 : x ≠ poly e₂) (hne2 : x ≠ poly (finRotate n e₂)) :
    e₁ = e₂ := by
  by_contra hne
  rw [edgeSet_eq_segment] at hx2
  obtain ⟨u, v, hu0, hv0, huv, hx_eq⟩ := hx2
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 fun h0 ↦ hne2 <| by
    rw [← hx_eq, ← h0, zero_smul, zero_add, show v = 1 by linarith, one_smul]
  have hv_pos : 0 < v := lt_of_le_of_ne hv0 fun h0 ↦ hne1 <| by
    rw [← hx_eq, ← h0, zero_smul, add_zero, show u = 1 by linarith, one_smul]
  have h1 := mem_closedEdgeHalfPlane_iff.mp
    (hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex (poly.apply_mem_hull ℝ e₂)
      |> mem_iInter.mp |> (· e₁))
  have h2 := mem_closedEdgeHalfPlane_iff.mp
    (hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex
      (poly.apply_mem_hull ℝ (finRotate n e₂)) |> mem_iInter.mp |> (· e₁))
  have hn3 := hconv.three_le
  have h_open : 0 < stdPlaneOrientation.areaForm (poly.edgeVec e₁) (poly e₂ - poly e₁) ∨
      0 < stdPlaneOrientation.areaForm (poly.edgeVec e₁) (poly (finRotate n e₂) - poly e₁) := by
    by_cases ha : e₂ ≠ e₁ ∧ e₂ ≠ finRotate n e₁
    · exact Or.inl (mem_openEdgeHalfPlane_iff.mp
        (hconv.vertex_mem_openEdgeHalfPlane e₁ e₂ ha.1 ha.2))
    · have hne_r : finRotate n e₂ ≠ e₁ ∧ finRotate n e₂ ≠ finRotate n e₁ := by
        refine ⟨fun heq ↦ ?_, fun heq ↦ hne ((finRotate n).injective heq).symm⟩
        rw [not_and_or, not_ne_iff, not_ne_iff] at ha
        have : NeZero n := ⟨by omega⟩
        rcases ha with rfl | rfl
        · exact hne rfl
        · have heq' : (1 : Fin n) + 1 = 0 := add_left_cancel (a := e₁)
            (by rw [add_zero]; simpa [finRotate_apply, add_assoc] using heq)
          have h2v := congrArg Fin.val heq'
          simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega),
            Nat.mod_eq_of_lt (show 2 < n by omega)] at h2v
      exact Or.inr (mem_openEdgeHalfPlane_iff.mp
        (hconv.vertex_mem_openEdgeHalfPlane e₁ (finRotate n e₂) hne_r.1 hne_r.2))
  have h_lin : stdPlaneOrientation.areaForm (poly.edgeVec e₁) (x - poly e₁) =
      u * stdPlaneOrientation.areaForm (poly.edgeVec e₁) (poly e₂ - poly e₁) +
      v * stdPlaneOrientation.areaForm (poly.edgeVec e₁) (poly (finRotate n e₂) - poly e₁) := by
    rw [← hx_eq, show u • poly e₂ + v • poly (finRotate n e₂) - poly e₁ =
        u • (poly e₂ - poly e₁) + v • (poly (finRotate n e₂) - poly e₁) by
      calc u • poly e₂ + v • poly (finRotate n e₂) - poly e₁
          = u • poly e₂ + v • poly (finRotate n e₂) - (u + v) • poly e₁ := by rw [huv, one_smul]
        _ = u • (poly e₂ - poly e₁) + v • (poly (finRotate n e₂) - poly e₁) := by
            rw [add_smul]; module,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [vsub_eq_sub] at h1 h2
  rcases h_open with hp | hp <;> nlinarith

private lemma ccw_edge_crossing_ray {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ poly.hull ℝ) (hq : q ∈ poly.hull ℝ) {γ : ℝ}
    (hpγ : ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
      (planeToComplexL2 (p - C)) ≤ γ)
    (hqγ : γ ≤ ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
      (planeToComplexL2 (q - C))) :
    ∃ t : ℝ, 0 < t ∧ C + t • unitDir (exteriorRefAngle poly C hconv hC + γ) ∈ segment ℝ p q := by
  let θ₀ := exteriorRefAngle poly C hconv hC
  have hpI := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hp
  have hqI := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hq
  have hγ : γ ∈ Ioo 0 π := ⟨hpI.1.trans_le hpγ, hqγ.trans_lt hqI.2⟩
  let d : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ stdPlaneOrientation.areaForm (unitDir (θ₀ + γ)) (y - C)
  have hdp : d p ≤ 0 := by
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hp))
    have hd : d p = ‖p - C‖ * Real.sin
        (ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (p - C)) - γ) := by
      dsimp [d]; conv_lhs => rw [sub_eq_norm_smul_unitDir C p θ₀]
      rw [map_smul, areaForm_unitDir_unitDir, smul_eq_mul, add_sub_add_left_eq_sub]
    rw [hd]; refine mul_nonpos_of_nonneg_of_nonpos hr.le ?_
    rw [← neg_nonneg, ← Real.sin_neg, neg_sub]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hpγ) (by linarith [hpI.1, hγ.2])
  have hdq : 0 ≤ d q := by
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hq))
    have hd : d q = ‖q - C‖ * Real.sin
        (ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (q - C)) - γ) := by
      dsimp [d]; conv_lhs => rw [sub_eq_norm_smul_unitDir C q θ₀]
      rw [map_smul, areaForm_unitDir_unitDir, smul_eq_mul, add_sub_add_left_eq_sub]
    rw [hd]; exact mul_nonneg hr.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hqγ) (by linarith [hqI.2, hγ.1]))
  by_cases hp0 : d p = 0
  · have hr := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hp))
    have hψ : ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (p - C)) = γ := by
      have hd : -d p = ‖p - C‖ * Real.sin
          (γ - ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (p - C))) := by
        dsimp [d]; conv_lhs => rw [sub_eq_norm_smul_unitDir C p θ₀]
        rw [map_smul, areaForm_unitDir_unitDir, smul_eq_mul, add_sub_add_left_eq_sub, ← mul_neg,
          ← Real.sin_neg, neg_sub]
      rw [hp0, neg_zero, zero_eq_mul] at hd
      have hsin0 : Real.sin
          (γ - ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (p - C))) = 0 :=
        hd.resolve_left hr.ne'
      have hle : ¬ 0 < γ - ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (p - C)) :=
        fun hpos ↦ by
          have := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hpI.1, hγ.2])
          linarith
      linarith
    have hpt : C + ‖p - C‖ • unitDir (θ₀ + γ) = p := by
      have hs := sub_eq_norm_smul_unitDir C p θ₀
      rw [hψ] at hs; exact (eq_add_of_sub_eq' hs).symm
    refine ⟨‖p - C‖, hr, ?_⟩
    change C + ‖p - C‖ • unitDir (θ₀ + γ) ∈ segment ℝ p q
    rw [hpt]; exact left_mem_segment ℝ p q
  · have hdp_lt : d p < 0 := lt_of_le_of_ne hdp hp0
    have hden : 0 < d q - d p := by linarith
    let s : ℝ := (-d p) / (d q - d p)
    have hs0 : 0 < s := div_pos (by linarith) hden
    have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    let x := (1 - s) • p + s • q
    have hx_seg : x ∈ segment ℝ p q := ⟨1 - s, s, by linarith, hs0.le, by ring, rfl⟩
    have hx_hull : x ∈ poly.hull ℝ := (poly.convex_hull ℝ).segment_subset hp hq hx_seg
    have hdx0 : d x = 0 := by
      have hs : x - C = (1 - s) • (p - C) + s • (q - C) := by
        dsimp [x]; simp only [smul_sub, sub_smul, one_smul]; abel
      dsimp [d] at *; rw [hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change (1 - s) * d p + s * d q = 0
      have h1 : 1 - s = d q / (d q - d p) := by
        dsimp [s]; rw [one_sub_div hden.ne']; ring
      rw [h1]; dsimp [s]; ring
    have hψ_x : ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) = γ := by
      have hxI := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hx_hull
      have hr := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hx_hull))
      have hd : d x = ‖x - C‖ * Real.sin
          (ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) - γ) := by
        dsimp [d]; conv_lhs => rw [sub_eq_norm_smul_unitDir C x θ₀]
        rw [map_smul, areaForm_unitDir_unitDir, smul_eq_mul, add_sub_add_left_eq_sub]
      rw [hdx0, zero_eq_mul] at hd
      have hsin0 := hd.resolve_left hr.ne'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hs := Real.sin_pos_of_pos_of_lt_pi
          (show 0 < γ - ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) by
            linarith) (by linarith [hxI.1, hγ.2])
        rw [show γ - ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) =
          -(ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) - γ) by ring,
          Real.sin_neg, hsin0, neg_zero] at hs
        linarith
      · have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < ccwAngle (planeToComplexL2 (unitDir θ₀))
            (planeToComplexL2 (x - C)) - γ by linarith) (by linarith [hxI.2, hγ.1])
        linarith
    have hx_ray : C + ‖x - C‖ • unitDir (θ₀ + γ) = x := by
      have hs := sub_eq_norm_smul_unitDir C x θ₀
      rw [hψ_x] at hs; exact (eq_add_of_sub_eq' hs).symm
    refine ⟨‖x - C‖, norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hx_hull)), ?_⟩
    change C + ‖x - C‖ • unitDir (θ₀ + γ) ∈ segment ℝ p q
    rw [hx_ray]; exact hx_seg

/-- Predicate identifying the unique upper (far) edge spanning section `i`. -/
def IsSectionUpperEdge {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1))
    (e : Fin n) : Prop :=
  edgeNormalDist poly C e < 0 ∧
    ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (poly e - C)) ≤
      (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) ∧
    (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ≤
      ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (poly (finRotate n e) - C))

/-- Predicate identifying the unique lower (near) edge spanning section `i`. -/
def IsSectionLowerEdge {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1))
    (e : Fin n) : Prop :=
  0 < edgeNormalDist poly C e ∧
    ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (poly (finRotate n e) - C)) ≤
      (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) ∧
    (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ≤
      ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (poly e - C))

/-- Every vertex section `i` admits a unique upper (far) edge `e : Fin n`. -/
theorem existsUnique_sectionUpperEdge {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    ∃! e : Fin n, IsSectionUpperEdge poly C hconv hC i e := by
  have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  let θ₀ := exteriorRefAngle poly C hconv hC
  let ang := sortedVertexAngles poly C hconv hC
  let a_i := ang[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))
  let b_i := ang[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)
  let γ := (a_i + b_i) / 2
  obtain ⟨hγ, hγab, hlo, hhi⟩ := section_midpoint_bounds poly C hconv hC i
  obtain ⟨t_l, t_u, htl_pos, htl_u, h_hull, _, htu_bd⟩ :=
    line_inter_hull_segment_bounds poly C hconv hC hlo hhi
  obtain ⟨x_int, hx_int, hx_ang⟩ := exists_mem_interior_hull_on_ray poly C hconv hC hlo hhi
  let t_int : ℝ := ‖x_int - C‖
  have ht_int_ray : C + t_int • unitDir (θ₀ + γ) = x_int := by
    have hs := sub_eq_norm_smul_unitDir C x_int θ₀
    rw [hx_ang] at hs; exact (eq_add_of_sub_eq' hs).symm
  have ht_int_le : t_int ≤ t_u := ((h_hull t_int).mp (ht_int_ray ▸ interior_subset hx_int)).2
  have ht_int_lt : t_int < t_u := lt_of_le_of_ne ht_int_le fun he ↦ by
    rw [← he, ht_int_ray] at htu_bd
    have hfront : x_int ∈ frontier (poly.hull ℝ) := hconv.frontier_hull_eq_boundary.symm ▸ htu_bd
    exact hfront.2 hx_int
  obtain ⟨e, he_edge, haf0, hord⟩ :=
    boundary_edge_spanning_section poly C hconv hC i htu_bd
  have h_in_e : 0 < stdPlaneOrientation.areaForm (poly.edgeVec e) (x_int - poly e) :=
    mem_openEdgeHalfPlane_iff.mp (mem_iInter.mp
      (hconv.interior_hull_eq_iInter_openEdgeHalfPlane ▸ hx_int) e)
  have h_dir_neg : stdPlaneOrientation.areaForm (poly.edgeVec e) (unitDir (θ₀ + γ)) < 0 := by
    have heq : x_int - poly e = (C + t_u • unitDir (θ₀ + γ) - poly e) +
        (t_int - t_u) • unitDir (θ₀ + γ) := by rw [← ht_int_ray]; module
    rw [heq, map_add, haf0, zero_add, map_smul, smul_eq_mul] at h_in_e
    nlinarith [sub_neg.mpr ht_int_lt]
  have hC_pos : 0 < stdPlaneOrientation.areaForm (poly.edgeVec e) (C - poly e) := by
    have heq : C - poly e = (C + t_u • unitDir (θ₀ + γ) - poly e) +
        (-t_u) • unitDir (θ₀ + γ) := by module
    rw [heq, map_add, haf0, zero_add, map_smul, smul_eq_mul]
    nlinarith [htl_pos.trans htl_u]
  have hed_neg : edgeNormalDist poly C e < 0 := by
    rw [edgeVec_eq_norm_smul_unitDir poly e, map_smul, LinearMap.smul_apply, smul_eq_mul,
      show C - poly e = -(poly e - C) by module, map_neg] at hC_pos
    have hn : 0 < ‖poly.edgeVec e‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges e).symm)
    rw [edgeNormalDist_def]; nlinarith
  have h_ord_e : ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (poly e - C)) ≤ a_i ∧
      b_i ≤ ccwAngle (planeToComplexL2 (unitDir θ₀))
        (planeToComplexL2 (poly (finRotate n e) - C)) := by
    refine hord.elim id fun ⟨h1, h2'⟩ ↦ False.elim ?_
    have hdet_pos : 0 < stdPlaneOrientation.areaForm (poly e - C) (poly (finRotate n e) - C) := by
      rw [areaForm_edge_from_center]; exact hC_pos
    have hdet_neg := areaForm_pos_of_ccwAngle_lt poly C hconv hC
      (poly.apply_mem_hull ℝ (finRotate n e)) (poly.apply_mem_hull ℝ e)
      (by linarith [hb.2.2.1])
    rw [stdPlaneOrientation.areaForm_swap] at hdet_neg
    linarith
  refine ⟨e, ⟨hed_neg, h_ord_e⟩, fun e' ⟨he'_neg, h1', h2'⟩ ↦ ?_⟩
  obtain ⟨t', ht', hx'_seg⟩ := ccw_edge_crossing_ray poly C hconv hC (poly.apply_mem_hull ℝ e')
    (poly.apply_mem_hull ℝ (finRotate n e')) (h1'.trans hγab.1.le) (hγab.2.le.trans h2')
  have hx'_edge : C + t' • unitDir (θ₀ + γ) ∈ poly.edgeSet ℝ e' :=
    (edgeSet_eq_segment poly e').symm ▸ hx'_seg
  have ht'_le : t' ≤ t_u := ((h_hull t').mp (poly.edgeSet_subset_hull ℝ e' hx'_edge)).2
  have haf' : stdPlaneOrientation.areaForm (poly.edgeVec e')
      (C + t' • unitDir (θ₀ + γ) - poly e') = 0 := by
    rw [edgeSet_eq_segment] at hx'_edge
    obtain ⟨u, v, _, _, huv, hu_eq⟩ := hx'_edge
    rw [← hu_eq, show u • poly e' + v • poly (finRotate n e') - poly e' =
        v • poly.edgeVec e' + (u + v - 1) • poly e' by
      rw [edgeVec_def, vsub_eq_sub]; module, huv, sub_self, zero_smul, add_zero, map_smul,
      stdPlaneOrientation.areaForm_apply_self, smul_zero]
  have hC'_pos : 0 < stdPlaneOrientation.areaForm (poly.edgeVec e') (C - poly e') := by
    rw [edgeVec_eq_norm_smul_unitDir poly e', map_smul, LinearMap.smul_apply, smul_eq_mul,
      show C - poly e' = -(poly e' - C) by module, map_neg]
    have hn : 0 < ‖poly.edgeVec e'‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges e').symm)
    rw [← edgeNormalDist_def]; nlinarith
  have ht'_ge : t_u ≤ t' := by
    by_contra hlt'
    have hdir' : stdPlaneOrientation.areaForm (poly.edgeVec e') (unitDir (θ₀ + γ)) < 0 := by
      have heq : C - poly e' = (C + t' • unitDir (θ₀ + γ) - poly e') +
          (-t') • unitDir (θ₀ + γ) := by module
      rw [heq, map_add, haf', zero_add, map_smul, smul_eq_mul] at hC'_pos
      nlinarith [ht']
    have htu_bad : stdPlaneOrientation.areaForm (poly.edgeVec e')
        (C + t_u • unitDir (θ₀ + γ) - poly e') < 0 := by
      have heq : C + t_u • unitDir (θ₀ + γ) - poly e' =
          (C + t' • unitDir (θ₀ + γ) - poly e') + (t_u - t') • unitDir (θ₀ + γ) := by module
      rw [heq, map_add, haf', zero_add, map_smul, smul_eq_mul]
      nlinarith [sub_pos.mpr (not_le.mp hlt')]
    have htu_mem := mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp
      (hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex
        (poly.boundary_subset_hull ℝ htu_bd)) e')
    rw [vsub_eq_sub] at htu_mem; linarith
  have ht'_eq : t' = t_u := le_antisymm ht'_le ht'_ge
  have hx_eq : C + t_u • unitDir (θ₀ + γ) = C + t' • unitDir (θ₀ + γ) := by rw [ht'_eq]
  have hψ_tu : ccwAngle (planeToComplexL2 (unitDir θ₀))
      (planeToComplexL2 ((C + t_u • unitDir (θ₀ + γ)) - C)) = γ := by
    rw [add_sub_cancel_left]; exact ccwAngle_add_smul_unitDir (htl_pos.trans htl_u) hγ
  have hne_v : C + t_u • unitDir (θ₀ + γ) ≠ poly e ∧
      C + t_u • unitDir (θ₀ + γ) ≠ poly (finRotate n e) := ⟨fun he ↦ by
    have := hψ_tu; rw [he] at this
    dsimp only [θ₀, γ, a_i, b_i, ang] at this h_ord_e hγab; linarith [h_ord_e.1, hγab.1],
    fun he ↦ by
    have := hψ_tu; rw [he] at this
    dsimp only [θ₀, γ, a_i, b_i, ang] at this h_ord_e hγab; linarith [h_ord_e.2, hγab.2]⟩
  exact two_edges_inter_open_eq poly hconv (hx_eq ▸ haf') he_edge hne_v.1 hne_v.2

/-- Every vertex section `i` admits a unique lower (near) edge `e : Fin n`. -/
theorem existsUnique_sectionLowerEdge {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    ∃! e : Fin n, IsSectionLowerEdge poly C hconv hC i e := by
  have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  let θ₀ := exteriorRefAngle poly C hconv hC
  let ang := sortedVertexAngles poly C hconv hC
  let a_i := ang[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))
  let b_i := ang[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)
  let γ := (a_i + b_i) / 2
  obtain ⟨hγ, hγab, hlo, hhi⟩ := section_midpoint_bounds poly C hconv hC i
  obtain ⟨t_l, t_u, htl_pos, htl_u, h_hull, htl_bd, _⟩ :=
    line_inter_hull_segment_bounds poly C hconv hC hlo hhi
  obtain ⟨x_int, hx_int, hx_ang⟩ := exists_mem_interior_hull_on_ray poly C hconv hC hlo hhi
  let t_int : ℝ := ‖x_int - C‖
  have ht_int_ray : C + t_int • unitDir (θ₀ + γ) = x_int := by
    have hs := sub_eq_norm_smul_unitDir C x_int θ₀
    rw [hx_ang] at hs; exact (eq_add_of_sub_eq' hs).symm
  have ht_int_ge : t_l ≤ t_int := ((h_hull t_int).mp (ht_int_ray ▸ interior_subset hx_int)).1
  have ht_int_gt : t_l < t_int := lt_of_le_of_ne ht_int_ge fun he ↦ by
    rw [he, ht_int_ray] at htl_bd
    have hfront : x_int ∈ frontier (poly.hull ℝ) := hconv.frontier_hull_eq_boundary.symm ▸ htl_bd
    exact hfront.2 hx_int
  obtain ⟨e, he_edge, haf0, hord⟩ :=
    boundary_edge_spanning_section poly C hconv hC i htl_bd
  have h_in_e : 0 < stdPlaneOrientation.areaForm (poly.edgeVec e) (x_int - poly e) :=
    mem_openEdgeHalfPlane_iff.mp (mem_iInter.mp
      (hconv.interior_hull_eq_iInter_openEdgeHalfPlane ▸ hx_int) e)
  have h_dir_pos : 0 < stdPlaneOrientation.areaForm (poly.edgeVec e) (unitDir (θ₀ + γ)) := by
    have heq : x_int - poly e = (C + t_l • unitDir (θ₀ + γ) - poly e) +
        (t_int - t_l) • unitDir (θ₀ + γ) := by rw [← ht_int_ray]; module
    rw [heq, map_add, haf0, zero_add, map_smul, smul_eq_mul] at h_in_e
    nlinarith [sub_pos.mpr ht_int_gt]
  have hC_neg : stdPlaneOrientation.areaForm (poly.edgeVec e) (C - poly e) < 0 := by
    have heq : C - poly e = (C + t_l • unitDir (θ₀ + γ) - poly e) +
        (-t_l) • unitDir (θ₀ + γ) := by module
    rw [heq, map_add, haf0, zero_add, map_smul, smul_eq_mul]
    nlinarith [htl_pos]
  have hed_pos : 0 < edgeNormalDist poly C e := by
    rw [edgeVec_eq_norm_smul_unitDir poly e, map_smul, LinearMap.smul_apply, smul_eq_mul,
      show C - poly e = -(poly e - C) by module, map_neg] at hC_neg
    have hn : 0 < ‖poly.edgeVec e‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges e).symm)
    rw [edgeNormalDist_def]; nlinarith
  have h_ord_e : ccwAngle (planeToComplexL2 (unitDir θ₀))
        (planeToComplexL2 (poly (finRotate n e) - C)) ≤ a_i ∧
      b_i ≤ ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (poly e - C)) := by
    refine hord.elim (fun ⟨h1', h2'⟩ ↦ False.elim ?_) id
    have hdet_neg : stdPlaneOrientation.areaForm (poly e - C) (poly (finRotate n e) - C) < 0 := by
      rw [areaForm_edge_from_center]; exact hC_neg
    have hdet_pos := areaForm_pos_of_ccwAngle_lt poly C hconv hC
      (poly.apply_mem_hull ℝ e) (poly.apply_mem_hull ℝ (finRotate n e))
      (by linarith [hb.2.2.1])
    linarith
  refine ⟨e, ⟨hed_pos, h_ord_e⟩, fun e' ⟨he'_pos, h1', h2'⟩ ↦ ?_⟩
  obtain ⟨t', ht', hx'_seg⟩ := ccw_edge_crossing_ray poly C hconv hC
    (poly.apply_mem_hull ℝ (finRotate n e')) (poly.apply_mem_hull ℝ e')
    (h1'.trans hγab.1.le) (hγab.2.le.trans h2')
  have hx'_edge : C + t' • unitDir (θ₀ + γ) ∈ poly.edgeSet ℝ e' := by
    rw [edgeSet_eq_segment, segment_symm]; exact hx'_seg
  have ht'_ge : t_l ≤ t' := ((h_hull t').mp (poly.edgeSet_subset_hull ℝ e' hx'_edge)).1
  have haf' : stdPlaneOrientation.areaForm (poly.edgeVec e')
      (C + t' • unitDir (θ₀ + γ) - poly e') = 0 := by
    rw [edgeSet_eq_segment] at hx'_edge
    obtain ⟨u, v, _, _, huv, hu_eq⟩ := hx'_edge
    rw [← hu_eq, show u • poly e' + v • poly (finRotate n e') - poly e' =
        v • poly.edgeVec e' + (u + v - 1) • poly e' by
      rw [edgeVec_def, vsub_eq_sub]; module, huv, sub_self, zero_smul, add_zero, map_smul,
      stdPlaneOrientation.areaForm_apply_self, smul_zero]
  have hC'_neg : stdPlaneOrientation.areaForm (poly.edgeVec e') (C - poly e') < 0 := by
    rw [edgeVec_eq_norm_smul_unitDir poly e', map_smul, LinearMap.smul_apply, smul_eq_mul,
      show C - poly e' = -(poly e' - C) by module, map_neg]
    have hn : 0 < ‖poly.edgeVec e'‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges e').symm)
    rw [← edgeNormalDist_def]; nlinarith
  have ht'_le : t' ≤ t_l := by
    by_contra hlt'
    have hdir' : 0 < stdPlaneOrientation.areaForm (poly.edgeVec e') (unitDir (θ₀ + γ)) := by
      have heq : C - poly e' = (C + t' • unitDir (θ₀ + γ) - poly e') +
          (-t') • unitDir (θ₀ + γ) := by module
      rw [heq, map_add, haf', zero_add, map_smul, smul_eq_mul] at hC'_neg
      nlinarith [ht']
    have htl_bad : stdPlaneOrientation.areaForm (poly.edgeVec e')
        (C + t_l • unitDir (θ₀ + γ) - poly e') < 0 := by
      have heq : C + t_l • unitDir (θ₀ + γ) - poly e' =
          (C + t' • unitDir (θ₀ + γ) - poly e') + (t_l - t') • unitDir (θ₀ + γ) := by module
      rw [heq, map_add, haf', zero_add, map_smul, smul_eq_mul]
      nlinarith [sub_neg.mpr (not_le.mp hlt')]
    have htl_mem := mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp
      (hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex
        (poly.boundary_subset_hull ℝ htl_bd)) e')
    rw [vsub_eq_sub] at htl_mem; linarith
  have ht'_eq : t' = t_l := le_antisymm ht'_le ht'_ge
  have hx_eq : C + t_l • unitDir (θ₀ + γ) = C + t' • unitDir (θ₀ + γ) := by rw [ht'_eq]
  have hψ_tl : ccwAngle (planeToComplexL2 (unitDir θ₀))
      (planeToComplexL2 ((C + t_l • unitDir (θ₀ + γ)) - C)) = γ := by
    rw [add_sub_cancel_left]; exact ccwAngle_add_smul_unitDir htl_pos hγ
  have hne_v : C + t_l • unitDir (θ₀ + γ) ≠ poly e ∧
      C + t_l • unitDir (θ₀ + γ) ≠ poly (finRotate n e) := ⟨fun he ↦ by
    have := hψ_tl; rw [he] at this
    dsimp only [θ₀, γ, a_i, b_i, ang] at this h_ord_e hγab; linarith [h_ord_e.2, hγab.2],
    fun he ↦ by
    have := hψ_tl; rw [he] at this
    dsimp only [θ₀, γ, a_i, b_i, ang] at this h_ord_e hγab; linarith [h_ord_e.1, hγab.1]⟩
  exact two_edges_inter_open_eq poly hconv (hx_eq ▸ haf') he_edge hne_v.1 hne_v.2

/-- Repaired lower (near) edge index `sectionLowerEdge poly C hconv hC i` for section `i`. -/
noncomputable def sectionLowerEdge {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    Fin n :=
  Classical.choose (existsUnique_sectionLowerEdge poly C hconv hC i).exists

/-- Definitional unfolding of `sectionLowerEdge`. -/
theorem sectionLowerEdge_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    sectionLowerEdge poly C hconv hC i =
      Classical.choose (existsUnique_sectionLowerEdge poly C hconv hC i).exists := by rfl

/-- Specification satisfied by `sectionLowerEdge`. -/
theorem sectionLowerEdge_spec {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    IsSectionLowerEdge poly C hconv hC i (sectionLowerEdge poly C hconv hC i) :=
  Classical.choose_spec (existsUnique_sectionLowerEdge poly C hconv hC i).exists

/-- Repaired upper (far) edge index `sectionUpperEdge poly C hconv hC i` for section `i`. -/
noncomputable def sectionUpperEdge {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    Fin n :=
  Classical.choose (existsUnique_sectionUpperEdge poly C hconv hC i).exists

/-- Definitional unfolding of `sectionUpperEdge`. -/
theorem sectionUpperEdge_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    sectionUpperEdge poly C hconv hC i =
      Classical.choose (existsUnique_sectionUpperEdge poly C hconv hC i).exists := by rfl

/-- Specification satisfied by `sectionUpperEdge`. -/
theorem sectionUpperEdge_spec {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    IsSectionUpperEdge poly C hconv hC i (sectionUpperEdge poly C hconv hC i) :=
  Classical.choose_spec (existsUnique_sectionUpperEdge poly C hconv hC i).exists

/-- Exact ray-entry and ray-exit parameters on `sectionLowerEdge` and `sectionUpperEdge` for any
direction `θ₀ + γ` in the closed angular interval of section `i`. -/
theorem section_ray_params {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) {γ : ℝ}
    (hγ_lo : (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) ≤ γ)
    (hγ_hi : γ ≤ (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)) :
    let θ₀ := exteriorRefAngle poly C hconv hC
    let e_l := sectionLowerEdge poly C hconv hC i
    let e_u := sectionUpperEdge poly C hconv hC i
    let d_l := edgeNormalDist poly C e_l
    let h_u := -edgeNormalDist poly C e_u
    let α_l := edgeAngle poly e_l
    let α_u := edgeAngle poly e_u
    0 < d_l ∧ 0 < h_u ∧
      0 < Real.sin (θ₀ + γ - α_l) ∧ 0 < Real.sin (α_u - (θ₀ + γ)) ∧
      C + (d_l / Real.sin (θ₀ + γ - α_l)) • unitDir (θ₀ + γ) ∈ poly.edgeSet ℝ e_l ∧
      C + (h_u / Real.sin (α_u - (θ₀ + γ))) • unitDir (θ₀ + γ) ∈ poly.edgeSet ℝ e_u ∧
      d_l / Real.sin (θ₀ + γ - α_l) ≤ h_u / Real.sin (α_u - (θ₀ + γ)) ∧
      (((sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) < γ ∧
          γ < (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)) →
        d_l / Real.sin (θ₀ + γ - α_l) < h_u / Real.sin (α_u - (θ₀ + γ))) := by
  intro θ₀ e_l e_u d_l h_u α_l α_u
  have hsl := sectionLowerEdge_spec poly C hconv hC i
  have hsu := sectionUpperEdge_spec poly C hconv hC i
  have hd_l : 0 < d_l := hsl.1
  have hh_u : 0 < h_u := neg_pos.mpr hsu.1
  have hγ_Ioo : γ ∈ Ioo 0 π := by
    have hb := sortedVertexAngles_section_bounds poly C hconv hC i
    exact ⟨lt_of_lt_of_le hb.1.1 hγ_lo, lt_of_le_of_lt hγ_hi hb.2.1.2⟩
  have haf_of_edge : ∀ (e : Fin n) {t : ℝ}, 0 < t →
      C + t • unitDir (θ₀ + γ) ∈ poly.edgeSet ℝ e →
      stdPlaneOrientation.areaForm (unitDir (edgeAngle poly e))
        ((C + t • unitDir (θ₀ + γ)) - poly e) = 0 := by
    intro e t _ ht
    rw [edgeSet_eq_segment] at ht
    obtain ⟨u, v, _, _, huv, hu_eq⟩ := ht
    have haf : stdPlaneOrientation.areaForm (poly.edgeVec e)
        (C + t • unitDir (θ₀ + γ) - poly e) = 0 := by
      rw [← hu_eq, show u • poly e + v • poly (finRotate n e) - poly e =
          v • poly.edgeVec e + (u + v - 1) • poly e by
        rw [edgeVec_def, vsub_eq_sub]; module, huv, sub_self, zero_smul, add_zero, map_smul,
        stdPlaneOrientation.areaForm_apply_self, smul_zero]
    rw [edgeVec_eq_norm_smul_unitDir poly e, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_eq_zero] at haf
    have hn : ‖poly.edgeVec e‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges e).symm)
    exact haf.resolve_left hn
  obtain ⟨t_l, htl_pos, htl_seg⟩ := ccw_edge_crossing_ray poly C hconv hC
    (poly.apply_mem_hull ℝ (finRotate n e_l)) (poly.apply_mem_hull ℝ e_l)
    (hsl.2.1.trans hγ_lo) (hγ_hi.trans hsl.2.2)
  have htl_edge : C + t_l • unitDir (θ₀ + γ) ∈ poly.edgeSet ℝ e_l := by
    rw [edgeSet_eq_segment, segment_symm]; exact htl_seg
  have htl_eq : t_l * Real.sin (θ₀ + γ - α_l) = d_l := by
    have := haf_of_edge e_l htl_pos htl_edge
    rw [areaForm_edgeAngle_ray] at this
    change t_l * Real.sin (θ₀ + γ - α_l) - d_l = 0 at this
    linarith
  have hsin_l : 0 < Real.sin (θ₀ + γ - α_l) := by
    by_contra hle
    have : t_l * Real.sin (θ₀ + γ - α_l) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos htl_pos.le (not_lt.mp hle)
    linarith
  have htl_div : t_l = d_l / Real.sin (θ₀ + γ - α_l) := (eq_div_iff hsin_l.ne').mpr htl_eq
  obtain ⟨t_u, htu_pos, htu_seg⟩ := ccw_edge_crossing_ray poly C hconv hC
    (poly.apply_mem_hull ℝ e_u) (poly.apply_mem_hull ℝ (finRotate n e_u))
    (hsu.2.1.trans hγ_lo) (hγ_hi.trans hsu.2.2)
  have htu_edge : C + t_u • unitDir (θ₀ + γ) ∈ poly.edgeSet ℝ e_u :=
    (edgeSet_eq_segment poly e_u).symm ▸ htu_seg
  have htu_eq : t_u * Real.sin (α_u - (θ₀ + γ)) = h_u := by
    have := haf_of_edge e_u htu_pos htu_edge
    rw [areaForm_edgeAngle_ray] at this
    have hsin_neg : Real.sin (θ₀ + γ - α_u) = -Real.sin (α_u - (θ₀ + γ)) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [hsin_neg] at this
    change t_u * (-Real.sin (α_u - (θ₀ + γ))) - edgeNormalDist poly C e_u = 0 at this
    dsimp [h_u]; linarith
  have hsin_u : 0 < Real.sin (α_u - (θ₀ + γ)) := by
    by_contra hle
    have : t_u * Real.sin (α_u - (θ₀ + γ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos htu_pos.le (not_lt.mp hle)
    linarith
  have htu_div : t_u = h_u / Real.sin (α_u - (θ₀ + γ)) := (eq_div_iff hsin_u.ne').mpr htu_eq
  have hle_t : t_l ≤ t_u := by
    have hmem_u := (mem_closedEdgeHalfPlane_iff_unitDir hconv e_u _).mp
      (mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex
        (poly.edgeSet_subset_hull ℝ e_l htl_edge)) e_u)
    rw [areaForm_edgeAngle_ray] at hmem_u
    have hsin_neg : Real.sin (θ₀ + γ - α_u) = -Real.sin (α_u - (θ₀ + γ)) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [hsin_neg] at hmem_u
    have hmul : t_l * Real.sin (α_u - (θ₀ + γ)) ≤ t_u * Real.sin (α_u - (θ₀ + γ)) := by
      change 0 ≤ t_l * -Real.sin (α_u - (θ₀ + γ)) - edgeNormalDist poly C e_u at hmem_u
      dsimp [h_u] at htu_eq; linarith
    exact le_of_mul_le_mul_right hmul hsin_u
  refine ⟨hd_l, hh_u, hsin_l, hsin_u, htl_div ▸ htl_edge, htu_div ▸ htu_edge,
    by rw [← htl_div, ← htu_div]; exact hle_t, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [← htl_div, ← htu_div]
  refine lt_of_le_of_ne hle_t fun heq ↦ ?_
  have hx_eq : C + t_l • unitDir (θ₀ + γ) = C + t_u • unitDir (θ₀ + γ) := by rw [heq]
  have hψ_tl : ccwAngle (planeToComplexL2 (unitDir θ₀))
      (planeToComplexL2 ((C + t_l • unitDir (θ₀ + γ)) - C)) = γ := by
    rw [add_sub_cancel_left]; exact ccwAngle_add_smul_unitDir htl_pos hγ_Ioo
  have hne_v : C + t_l • unitDir (θ₀ + γ) ≠ poly e_l ∧
      C + t_l • unitDir (θ₀ + γ) ≠ poly (finRotate n e_l) := ⟨fun h ↦ by
    have := hψ_tl; rw [h] at this; linarith [hsl.2.2, h2], fun h ↦ by
    have := hψ_tl; rw [h] at this; linarith [hsl.2.1, h1]⟩
  have haf_u : stdPlaneOrientation.areaForm (poly.edgeVec e_u)
      (C + t_l • unitDir (θ₀ + γ) - poly e_u) = 0 := by
    rw [edgeVec_eq_norm_smul_unitDir poly e_u, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hx_eq, haf_of_edge e_u htu_pos htu_edge, mul_zero]
  have hee := two_edges_inter_open_eq poly hconv haf_u htl_edge hne_v.1 hne_v.2
  linarith [show edgeNormalDist poly C e_u = edgeNormalDist poly C e_l by rw [hee]]

/-- Exact half-plane characterization of the `i`-th closed vertex section `S_i`:
`S_i = closedSector C (θ₀ + a_i) (b_i - a_i) ∩ closedEdgeHalfPlane e_l ∩ closedEdgeHalfPlane e_u`.
-/
theorem closedVertexSection_eq_inter_closedEdgeHalfPlanes {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    let θ₀ := exteriorRefAngle poly C hconv hC
    let ang := sortedVertexAngles poly C hconv hC
    let a_i := ang[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))
    let b_i := ang[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)
    closedVertexSection poly C hconv hC i =
      closedSector C (θ₀ + a_i) (b_i - a_i) ∩
        poly.closedEdgeHalfPlane stdPlaneOrientation (sectionLowerEdge poly C hconv hC i) ∩
        poly.closedEdgeHalfPlane stdPlaneOrientation (sectionUpperEdge poly C hconv hC i) := by
  intro θ₀ ang a_i b_i
  let e_l := sectionLowerEdge poly C hconv hC i
  let e_u := sectionUpperEdge poly C hconv hC i
  have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  have hsl := sectionLowerEdge_spec poly C hconv hC i
  have hsu := sectionUpperEdge_spec poly C hconv hC i
  ext x
  simp only [mem_closedVertexSection_iff, mem_inter_iff]
  constructor
  · rintro ⟨hxS, hxH⟩
    have hmem := mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex hxH)
    exact ⟨⟨hxS, hmem e_l⟩, hmem e_u⟩
  · rintro ⟨⟨hxS, hxel⟩, hxeu⟩
    refine ⟨hxS, ?_⟩
    have hxC : x ≠ C := by
      intro hx_eq
      have h0 := (mem_closedEdgeHalfPlane_iff_unitDir hconv e_l C).mp (hx_eq ▸ hxel)
      rw [show C - poly e_l = -(poly e_l - C) by module, map_neg, neg_nonneg,
        ← edgeNormalDist_def] at h0
      linarith [hsl.1]
    have hψ : ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) ∈ Ioo 0 π := by
      obtain ⟨p, q, hp0, hq0, hvec⟩ := mem_closedSector_iff.mp hxS
      have hsin_a : 0 < Real.sin a_i := Real.sin_pos_of_pos_of_lt_pi hb.1.1 hb.1.2
      have hsin_b : 0 < Real.sin b_i := Real.sin_pos_of_pos_of_lt_pi hb.2.1.1 hb.2.1.2
      have hpq : 0 < p ∨ 0 < q := by_contra fun h0 ↦ by
        push Not at h0
        rw [le_antisymm h0.1 hp0, le_antisymm h0.2 hq0, zero_smul, zero_smul, add_zero,
          sub_eq_zero] at hvec
        exact hxC hvec
      have him : 0 < stdPlaneOrientation.areaForm (unitDir θ₀) (x - C) := by
        rw [hvec, add_assoc, add_sub_cancel, map_add, map_smul, map_smul,
          areaForm_unitDir_unitDir, areaForm_unitDir_unitDir, add_sub_cancel_left,
          add_sub_cancel_left, smul_eq_mul, smul_eq_mul]
        rcases hpq with hp | hq
        · exact add_pos_of_pos_of_nonneg (mul_pos hp hsin_a) (mul_nonneg hq0 hsin_b.le)
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hp0 hsin_a.le) (mul_pos hq hsin_b)
      refine (ccwAngle_mem_Ioo_pi_iff _ _).mpr ?_
      have hnorm_sq : (planeToComplexL2 (unitDir θ₀)).normSq = 1 := by
        simp [Complex.normSq_apply, show Real.cos θ₀ * Real.cos θ₀ +
          Real.sin θ₀ * Real.sin θ₀ = 1 by simpa [sq] using Real.cos_sq_add_sin_sq θ₀]
      rw [Complex.div_im, hnorm_sq, div_one, planeToComplexL2_apply, planeToComplexL2_apply,
        unitDir_apply_zero, unitDir_apply_one]
      rw [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one] at him
      linarith
    have hγ := (mem_sector_rel_iff_ccwAngle hxC hb.1 hb.2.1 hb.2.2.1 hψ).1.mp hxS
    let γ := ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C))
    obtain ⟨_, _, hsin_l, hsin_u, hxl, hxu, _, _⟩ :=
      section_ray_params poly C hconv hC i hγ.1 hγ.2
    let t := ‖x - C‖
    have hx_eq : x = C + t • unitDir (θ₀ + γ) := by
      dsimp [t, γ]
      exact eq_add_of_sub_eq' (sub_eq_norm_smul_unitDir C x θ₀)
    let t_l := edgeNormalDist poly C e_l / Real.sin (θ₀ + γ - edgeAngle poly e_l)
    let t_u := (-edgeNormalDist poly C e_u) / Real.sin (edgeAngle poly e_u - (θ₀ + γ))
    have htl_le : t_l ≤ t := by
      have hm := (mem_closedEdgeHalfPlane_iff_unitDir hconv e_l x).mp hxel
      rw [hx_eq, areaForm_edgeAngle_ray] at hm
      exact (div_le_iff₀ hsin_l).mpr (by linarith)
    have htu_ge : t ≤ t_u := by
      have hm := (mem_closedEdgeHalfPlane_iff_unitDir hconv e_u x).mp hxeu
      rw [hx_eq, areaForm_edgeAngle_ray] at hm
      have hsin_neg : Real.sin (θ₀ + γ - edgeAngle poly e_u) =
          -Real.sin (edgeAngle poly e_u - (θ₀ + γ)) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [hsin_neg] at hm
      exact (le_div_iff₀ hsin_u).mpr (by linarith)
    by_cases heqt : t_l = t_u
    · have htx : t = t_l := le_antisymm (heqt ▸ htu_ge) htl_le
      rw [hx_eq, htx]
      exact poly.edgeSet_subset_hull ℝ e_l hxl
    · have hlt_tu : t_l < t_u := lt_of_le_of_ne (htl_le.trans htu_ge) heqt
      have hseg : x ∈ segment ℝ (C + t_l • unitDir (θ₀ + γ)) (C + t_u • unitDir (θ₀ + γ)) :=
        hx_eq ▸ add_smul_mem_segment_ray htl_le htu_ge hlt_tu
      exact (poly.convex_hull ℝ).segment_subset
        (poly.edgeSet_subset_hull ℝ e_l hxl) (poly.edgeSet_subset_hull ℝ e_u hxu) hseg

end RepairedSectionEdges

end Papers.arxiv_2309_15573
