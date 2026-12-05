module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry
public import Papers.arxiv_2303_00147.HullBoundaryCycle
public import Papers.arxiv_2303_00147.CrossingFreeDefs
public import Papers.arxiv_2303_00147.CrossingFreeBound
public import Papers.arxiv_2303_00147.PathUpper
public import Papers.arxiv_2303_00147.PathRadial
public import Papers.arxiv_2303_00147.CycleEdges

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on Surrounding Polygons (Section 4.1)

Formalizes the cyclic edge encoding of surrounding polygons, Lemma `lem:cycle-upper`, and
Corollary `cor:cycle-upper` of Eppstein (2023):

$$\log \#\mathrm{surround}(S) = O\!\left(h\left(\log\frac{n}{h} + 1\right)\right), \qquad
  \log \#\mathrm{surround}(S) = O\!\left(m\left(\log\frac{n}{m} + 1\right)\right),$$

where $n = |S|$, $h = \mathrm{inhull}(S)$, and $m = \min(\mathrm{offline}(S), \mathrm{inhull}(S))$.

## Main results

* `cycleEdges`, `isRotated_or_reverse_of_cycleEdges_eq`, `cycleEdges_mem_crossingFreeGraphs`.
* `hull_edge_mem_cycleEdges_hullBoundaryCycle`: every edge of a surrounding polygon between two
  hull-boundary points is an edge of `hullBoundaryCycle S`.
* `numSurroundingPolygons_le_numNoncrossingPaths`: dropping an edge injects surrounding polygons
  into non-crossing paths.
* `exists_log_numSurroundingPolygons_le_inhull` (`lem:cycle-upper`).
* `exists_log_numSurroundingPolygons_le_min` (`cor:cycle-upper`).
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Boundary Edges of Surrounding Polygons Lie on `hullBoundaryCycle S` -/

/-- Every edge of a surrounding polygon whose endpoints both lie on `hullBoundaryPoints S` is an
edge of `hullBoundaryCycle S`. -/
theorem hull_edge_mem_cycleEdges_hullBoundaryCycle {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsSurroundingPolygonSeq S l)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ hullBoundaryPoints S) (hv : v ∈ hullBoundaryPoints S)
    (huv : s(u, v) ∈ cycleEdges l) :
    s(u, v) ∈ cycleEdges (hullBoundaryCycle S) := by
  let C := hullBoundaryCycle S
  have hC_simp := isSimplePolygonSeq_hullBoundaryCycle hnc
  have hC_len : 3 ≤ C.length := three_le_length_hullBoundaryCycle hnc
  obtain ⟨_, hC_fill, _⟩ := polygonFilledHull_hullBoundaryCycle hnc
  rcases isSurroundingPolygonSeq_iff.mp hl with ⟨hsimp_l, _⟩
  rcases isSimplePolygonSeq_iff.mp hsimp_l with ⟨hl_len, hl_nd, _, _, hl_open⟩
  obtain ⟨i, hi, hpair⟩ := (mem_cycleEdges_getElem_iff hl_len).mp huv
  have : NeZero l.length := ⟨by omega⟩
  have hrot_i : (finRotate l.length ⟨i, hi⟩).1 = (i + 1) % l.length := finRotate_val_eq ⟨i, hi⟩
  have hseg_fr : segment ℝ u v ⊆ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have he := edge_subset_frontier_of_mem_hullBoundaryPoints hl ⟨i, hi⟩
    have hp1 : polyOfList l ⟨i, hi⟩ = l[i]'hi := polyOfList_apply l ⟨i, hi⟩
    have hp2 : polyOfList l (finRotate l.length ⟨i, hi⟩) =
        l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
      rw [polyOfList_apply]; congr 1
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hp1, ← hp2]; exact he (hp1.symm ▸ hu) (hp2.symm ▸ hv)
    · rw [segment_symm, ← hp1, ← hp2]; exact he (hp1.symm ▸ hv) (hp2.symm ▸ hu)
  have hopen_uv : Disjoint (openSegment ℝ u v) (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    have ho := hl_open ⟨i, hi⟩
    have hp1 : polyOfList l ⟨i, hi⟩ = l[i]'hi := polyOfList_apply l ⟨i, hi⟩
    have hp2 : polyOfList l (finRotate l.length ⟨i, hi⟩) =
        l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
      rw [polyOfList_apply]; congr 1
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [hp1, hp2] at ho
    · rw [openSegment_symm]; rwa [hp1, hp2] at ho
  have huv_ne : u ≠ v := by
    intro hEq
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hmod := (List.Nodup.getElem_inj_iff hl_nd).mp hEq
      by_cases hlast : i + 1 = l.length
      · rw [hlast, Nat.mod_self] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · have hmod := (List.Nodup.getElem_inj_iff hl_nd).mp hEq.symm
      by_cases hlast : i + 1 = l.length
      · rw [hlast, Nat.mod_self] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
  -- The midpoint `m` of `u v` lies in `frontier (convexHull ℝ S) ⊆ (polyOfList C).boundary`.
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hm_open : m ∈ openSegment ℝ u v := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm_fr : m ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hseg_fr (openSegment_subset_segment ℝ u v hm_open)
  have hm_bd : m ∈ (polyOfList C).boundary ℝ := by
    have hch_closed : IsClosed (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (isCompact_convexHull_finset S).isClosed
    have hm_fill : m ∈ polygonFilledHull C := by
      rw [hC_fill, ← hch_closed.closure_eq]; exact hm_fr.1
    have hm_not_int : m ∉ polygonInterior C := by
      intro hint
      have hsub_int : polygonInterior C ⊆
          interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
        interior_maximal ((polygonInterior_subset_polygonFilledHull C).trans hC_fill.le)
          hC_simp.toSimplePolygonList.isOpen_polygonInterior
      exact hm_fr.2 (hsub_int hint)
    by_contra hnot
    exact hm_not_int (mem_polygonInterior_iff.mpr ⟨hm_fill, hnot⟩)
  simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment] at hm_bd
  obtain ⟨k, hk_seg⟩ := hm_bd
  have : NeZero C.length := ⟨by omega⟩
  obtain ⟨hsupp, _, hopen_k⟩ := hullBoundaryCycle_edge_spec hnc k
  let a := polyOfList C k
  let b := polyOfList C (finRotate C.length k)
  have haS : a ∈ S := (isSimplePolygonSeq_iff.mp hC_simp).2.2.1 a (by
    dsimp only [a]; rw [polyOfList_apply]; exact List.getElem_mem k.isLt)
  have hbS : b ∈ S := (isSimplePolygonSeq_iff.mp hC_simp).2.2.1 b (by
    dsimp only [b]; rw [polyOfList_apply]; exact List.getElem_mem (finRotate C.length k).isLt)
  have hab : a ≠ b := by
    intro hEq
    dsimp only [a, b] at hEq
    rw [polyOfList_apply, polyOfList_apply] at hEq
    have hndC := nodup_hullBoundaryCycle hnc
    have hki := (List.Nodup.getElem_inj_iff hndC).mp hEq
    have hrot : (finRotate C.length k).1 = (k.1 + 1) % C.length := finRotate_val_eq k
    rw [hrot] at hki
    by_cases hlast : k.1 + 1 = C.length
    · rw [hlast, Nat.mod_self] at hki; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hki; omega
  have hu_ge : 0 ≤ orient2D a b u :=
    hsupp u (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hu).1))
  have hv_ge : 0 ≤ orient2D a b v :=
    hsupp v (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hv).1))
  have hm_or0 : orient2D a b m = 0 := by
    obtain ⟨t₁, t₂, _, _, hsum, hcomb⟩ := hk_seg
    rw [← hcomb, orient2D_combo a b a b hsum, orient2D_self_outer, orient2D_self_right]; ring
  have hm_uv : orient2D a b m = (1 / 2 : ℝ) * orient2D a b u + (1 / 2 : ℝ) * orient2D a b v :=
    orient2D_combo a b u v (by norm_num)
  have hu0 : orient2D a b u = 0 := by linarith
  have hv0 : orient2D a b v = 0 := by linarith
  have ha0 : orient2D a b a = 0 := orient2D_self_outer a b
  have hb0 : orient2D a b b = 0 := orient2D_self_right a b
  have hpa : lineProj a b a = 0 := by rw [lineProj_eq]; ring
  have hpb_pos : 0 < lineProj a b b := by
    rw [lineProj_eq]
    by_contra hle; push Not at hle
    exact hab (eq_of_coord_eq (by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)])
      (by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)])).symm
  -- Helper: on the supporting line `a → b`, strict intermediate `lineProj` gives `openSegment`!
  have hopen_of_proj : ∀ {x y z : EuclideanSpace ℝ (Fin 2)},
      orient2D a b x = 0 → orient2D a b y = 0 → orient2D a b z = 0 →
      lineProj a b x < lineProj a b z → lineProj a b z < lineProj a b y →
      z ∈ openSegment ℝ x y := by
    intro x y z hx0 hy0 hz0 hxz hzy
    let t := (lineProj a b z - lineProj a b x) / (lineProj a b y - lineProj a b x)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    have horc : orient2D a b ((1 - t) • x + t • y) = 0 := by
      rw [orient2D_combo a b x y (by ring), hx0, hy0]; ring
    have hprojc : lineProj a b ((1 - t) • x + t • y) = lineProj a b z := by
      rw [lineProj_combo a b x y (by ring)]
      dsimp only [t]; field_simp [(by linarith : lineProj a b y - lineProj a b x ≠ 0)]; ring
    exact eq_of_orient2D_zero_of_lineProj_eq hab horc hz0 hprojc
  have hm_proj_bounds : lineProj a b a ≤ lineProj a b m ∧ lineProj a b m ≤ lineProj a b b := by
    obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ := hk_seg
    rw [← hcomb, lineProj_combo a b a b hsum, hpa]
    have ht2 : t₂ ≤ 1 := by linarith
    constructor <;> nlinarith
  have hm_proj_mid : lineProj a b m = (1 / 2 : ℝ) * lineProj a b u + (1 / 2 : ℝ) * lineProj a b v :=
    lineProj_combo a b u v (by norm_num)
  have hpu_ne_pv : lineProj a b u ≠ lineProj a b v := fun h ↦
    huv_ne (eq_of_orient2D_zero_of_lineProj_eq hab hu0 hv0 h)
  have hno_u_open : ¬ (lineProj a b a < lineProj a b u ∧ lineProj a b u < lineProj a b b) := by
    rintro ⟨h1, h2⟩
    exact Set.disjoint_left.mp hopen_k (hopen_of_proj ha0 hb0 hu0 h1 h2)
      (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hu).1)
  have hno_v_open : ¬ (lineProj a b a < lineProj a b v ∧ lineProj a b v < lineProj a b b) := by
    rintro ⟨h1, h2⟩
    exact Set.disjoint_left.mp hopen_k (hopen_of_proj ha0 hb0 hv0 h1 h2)
      (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hv).1)
  have hno_a_open : ¬ (lineProj a b u < lineProj a b a ∧ lineProj a b a < lineProj a b v) ∧
      ¬ (lineProj a b v < lineProj a b a ∧ lineProj a b a < lineProj a b u) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact Set.disjoint_left.mp hopen_uv (hopen_of_proj hu0 hv0 ha0 h1 h2) (Finset.mem_coe.mpr haS)
    · rintro ⟨h1, h2⟩
      have hmem := hopen_of_proj hv0 hu0 ha0 h1 h2
      rw [openSegment_symm] at hmem
      exact Set.disjoint_left.mp hopen_uv hmem (Finset.mem_coe.mpr haS)
  have hno_b_open : ¬ (lineProj a b u < lineProj a b b ∧ lineProj a b b < lineProj a b v) ∧
      ¬ (lineProj a b v < lineProj a b b ∧ lineProj a b b < lineProj a b u) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact Set.disjoint_left.mp hopen_uv (hopen_of_proj hu0 hv0 hb0 h1 h2) (Finset.mem_coe.mpr hbS)
    · rintro ⟨h1, h2⟩
      have hmem := hopen_of_proj hv0 hu0 hb0 h1 h2
      rw [openSegment_symm] at hmem
      exact Set.disjoint_left.mp hopen_uv hmem (Finset.mem_coe.mpr hbS)
  have hpair_eq : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    rcases lt_or_gt_of_ne hpu_ne_pv with hlt | hgt
    · left
      have hpa_le_u : lineProj a b a ≤ lineProj a b u := by
        by_contra h; push Not at h; exact hno_a_open.1 ⟨h, by linarith⟩
      have hu_eq_a : lineProj a b u = lineProj a b a := by
        by_contra h
        have h1 : lineProj a b a < lineProj a b u := lt_of_le_of_ne hpa_le_u (Ne.symm h)
        exact hno_u_open ⟨h1, by linarith⟩
      have hv_le_b : lineProj a b v ≤ lineProj a b b := by
        by_contra h; push Not at h; exact hno_b_open.1 ⟨by linarith, h⟩
      have hv_eq_b : lineProj a b v = lineProj a b b := by
        by_contra h
        have h2 : lineProj a b v < lineProj a b b := lt_of_le_of_ne hv_le_b h
        exact hno_v_open ⟨by linarith, h2⟩
      exact ⟨eq_of_orient2D_zero_of_lineProj_eq hab hu0 ha0 hu_eq_a,
        eq_of_orient2D_zero_of_lineProj_eq hab hv0 hb0 hv_eq_b⟩
    · right
      have hpa_le_v : lineProj a b a ≤ lineProj a b v := by
        by_contra h; push Not at h; exact hno_a_open.2 ⟨h, by linarith⟩
      have hv_eq_a : lineProj a b v = lineProj a b a := by
        by_contra h
        have h1 : lineProj a b a < lineProj a b v := lt_of_le_of_ne hpa_le_v (Ne.symm h)
        exact hno_v_open ⟨h1, by linarith⟩
      have hu_le_b : lineProj a b u ≤ lineProj a b b := by
        by_contra h; push Not at h; exact hno_b_open.2 ⟨by linarith, h⟩
      have hu_eq_b : lineProj a b u = lineProj a b b := by
        by_contra h
        have h2 : lineProj a b u < lineProj a b b := lt_of_le_of_ne hu_le_b h
        exact hno_u_open ⟨by linarith, h2⟩
      exact ⟨eq_of_orient2D_zero_of_lineProj_eq hab hu0 hb0 hu_eq_b,
        eq_of_orient2D_zero_of_lineProj_eq hab hv0 ha0 hv_eq_a⟩
  rw [mem_cycleEdges_getElem_iff hC_len]
  refine ⟨k.1, k.isLt, ?_⟩
  have ha_eq : C[k.1]'k.isLt = a := (polyOfList_apply C k).symm
  have hb_eq : C[(k.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = b := by
    dsimp only [b]; rw [polyOfList_apply]; congr 1
    exact (finRotate_val_eq k).symm
  rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨ha_eq, hb_eq⟩
  · exact Or.inr ⟨ha_eq, hb_eq⟩

/-! ### 2. Combinatorial Encoding and Lemma `lem:cycle-upper` -/

/-- A collinear planar point set has empty convex-hull interior. -/
private theorem interior_convexHull_eq_empty_of_collinear
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcol : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let y₁ : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • !₂[1, 0]
  let y₂ : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • !₂[0, 1]
  have hy₁_mem : y₁ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply interior_subset; apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y₁ - x = (r / 2) • !₂[(1 : ℝ), 0] := by simp [y₁]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hn1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [hn1, mul_one]; linarith
  have hy₂_mem : y₂ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply interior_subset; apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y₂ - x = (r / 2) • !₂[(0 : ℝ), 1] := by simp [y₂]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hn2 : ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [hn2, mul_one]; linarith
  have hx_mem : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := interior_subset hx
  by_cases h2 : 2 ≤ S.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | orient2D a b z = 0} := by
      intro u hu v hv t₁ t₂ _ _ hsum
      change orient2D a b (t₁ • u + t₂ • v) = 0
      rw [orient2D_combo a b u v hsum, hu, hv]; ring
    have hch_sub : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {z : EuclideanSpace ℝ (Fin 2) | orient2D a b z = 0} :=
      convexHull_min (fun p hp ↦ by
        change orient2D a b p = 0
        rw [← collinear_triple_iff_orient2D_eq_zero]
        refine hcol.subset fun z hz ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_coe.mpr ha
        · exact Finset.mem_coe.mpr hb
        · exact hp) hconv
    have h0x : orient2D a b x = 0 := hch_sub hx_mem
    have h01 : orient2D a b y₁ = 0 := hch_sub hy₁_mem
    have h02 : orient2D a b y₂ = 0 := hch_sub hy₂_mem
    rw [orient2D_eq] at h0x h01 h02
    have h1' : (b 1 - a 1) * (r / 2) = 0 := by simp [y₁] at h01; linarith
    have h2' : (b 0 - a 0) * (r / 2) = 0 := by simp [y₂] at h02; linarith
    have hb0 : b 0 = a 0 := by nlinarith
    have hb1 : b 1 = a 1 := by nlinarith
    exact hab (eq_of_coord_eq hb0 hb1).symm
  · have hsub : (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).Subsingleton := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show S.card ≤ 1 by omega) with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, convexHull_empty]
        exact Set.subsingleton_empty
      · obtain ⟨p₀, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.coe_singleton, convexHull_singleton]
        exact Set.subsingleton_singleton
    have hxy : x = y₁ := hsub hx_mem hy₁_mem
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hxy
    simp [y₁] at h0; linarith

/-- Exact combinatorial upper bound on `#surround(S)` in terms of `h = inhull S` and the
crossing-free graph base constant `C`. When `h = 0`, `#surround(S) ≤ 1`. -/
theorem numSurroundingPolygons_le_combinatorial {C_cf : ℕ} (hC_pos : 1 ≤ C_cf)
    (hC_cf : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), (crossingFreeGraphs P).card ≤ C_cf ^ P.card)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    numSurroundingPolygons S ≤
      1 + (if inhull S = 0 then 0 else
        (∑ j ∈ Finset.range (2 * inhull S + 1), Nat.choose (S.card - inhull S) j) *
          2 ^ (2 * inhull S) * C_cf ^ (3 * inhull S)) := by
  classical
  let allP : Finset (SurroundingPolygon S) :=
    (Set.toFinite (Set.univ : Set (SurroundingPolygon S))).toFinset
  have hnum_eq : numSurroundingPolygons S = allP.card := by
    rw [numSurroundingPolygons_eq, ← Set.ncard_univ,
      Set.ncard_eq_toFinset_card (Set.univ : Set (SurroundingPolygon S))
        (Set.toFinite (Set.univ : Set (SurroundingPolygon S)))]
  by_cases hcol : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  · -- Collinear point set has NO surrounding polygon (since `polygonInterior` is nonempty open).
    have hempty : allP = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P _
      obtain ⟨l, hl, _⟩ := P.exists_rep
      have hsimp_l := (isSurroundingPolygonSeq_iff.mp hl).1
      rcases isSimplePolygonSeq_iff.mp hsimp_l with ⟨hl_len, _, hl_mem, _, _⟩
      have hne_int := hsimp_l.toSimplePolygonList.nonempty_polygonInterior
      obtain ⟨x, hx⟩ := hne_int
      have hsub : polygonInterior l ⊆ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
        (polygonInterior_subset_polygonFilledHull l).trans
          (polygonFilledHull_subset_convexHull (by intro h; simp [h] at hl_len) hl_mem)
      have hsub_int : polygonInterior l ⊆
          interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
        interior_maximal hsub hsimp_l.toSimplePolygonList.isOpen_polygonInterior
      have hint_empty := interior_convexHull_eq_empty_of_collinear hcol
      rw [hint_empty] at hsub_int
      exact hsub_int hx
    rw [hnum_eq, hempty, Finset.card_empty]; exact Nat.zero_le _
  · let C := hullBoundaryCycle S
    have hC_len : 3 ≤ C.length := three_le_length_hullBoundaryCycle hcol
    have hC_nd : C.Nodup := nodup_hullBoundaryCycle hcol
    let H := hullBoundaryPoints S
    let I := interiorPoints S
    have hC_mem : ∀ p, p ∈ C ↔ p ∈ H := fun p ↦ mem_hullBoundaryCycle_iff hcol
    have hC_card : C.length = H.card := length_hullBoundaryCycle hcol
    have hHI_disj : Disjoint H I := by
      rw [Finset.disjoint_left]; intro p hpH hpI
      exact (mem_hullBoundaryPoints_iff.mp hpH).2.2 (mem_interiorPoints_iff.mp hpI).2
    have hHI_union : H ∪ I = S := by
      ext p; simp only [Finset.mem_union, H, I, mem_hullBoundaryPoints_iff, mem_interiorPoints_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp
        by_cases hint : p ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
        · exact Or.inr ⟨hp, hint⟩
        · exact Or.inl ⟨hp, subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp)), hint⟩
    have hH_card : H.card = S.card - inhull S := by
      have hsum : H.card + I.card = S.card := by
        rw [← Finset.card_union_of_disjoint hHI_disj, hHI_union]
      have hI : I.card = inhull S := (inhull_eq_card_interiorPoints S).symm
      omega
    let cycEdgeSet : SurroundingPolygon S → Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
      SurroundingPolygon.lift (fun l _ ↦ cycleEdges l) fun a _ b _ hab ↦ by
        rcases hab with h | h
        · exact cycleEdges_of_isRotated h
        · exact (cycleEdges_of_isRotated h).trans (cycleEdges_reverse b)
    have hEdge_inj : Function.Injective cycEdgeSet := by
      intro P₁ P₂ heq
      obtain ⟨l₁, hl₁, rfl⟩ := P₁.exists_rep
      obtain ⟨l₂, hl₂, rfl⟩ := P₂.exists_rep
      simp only [cycEdgeSet, SurroundingPolygon.lift_mk] at heq
      rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hl₁).1 with
        ⟨hlen₁, hnd₁, _, _, _⟩
      rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hl₂).1 with
        ⟨hlen₂, hnd₂, _, _, _⟩
      exact (SurroundingPolygon.mk_eq_mk_iff hl₁ hl₂).mpr
        (isRotated_or_reverse_of_cycleEdges_eq hnd₁ hnd₂ hlen₁ hlen₂ heq)
    -- Split `allP` into `P0` (those with `cycEdgeSet P = cycleEdges C`) and `P1` (the rest).
    let P0 := allP.filter (fun P ↦ cycEdgeSet P = cycleEdges C)
    let P1 := allP.filter (fun P ↦ cycEdgeSet P ≠ cycleEdges C)
    have hP0_le : P0.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      exact hEdge_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hP_sub : allP ⊆ P0 ∪ P1 := by
      intro P hP; by_cases h : cycEdgeSet P = cycleEdges C
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h⟩)
    -- Every `P ∈ P1` has nonempty `Q ⊆ H` (`Q.card ≤ 2 * inhull S`, forcing `inhull S ≠ 0`),
    -- and is deterministically reconstructed from `(Q, E_{I ∪ Q}, flags)`!
    let h := inhull S
    let QSet := H.powerset.filter (fun Q ↦ Q.card ≤ 2 * h)
    let CodeSet := QSet.sigma fun Q ↦
      (crossingFreeGraphs (I ∪ Q)) ×ˢ (Finset.univ : Finset ({q // q ∈ Q} → Bool))
    -- Cyclic backward walk: for each `r < C.length`, find the smallest `d < C.length` such that
    -- `C[(r + C.length - d) % C.length] ∈ Q`!
    let prevInQ (Q : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℕ) : Option ℕ :=
      if hne : ((Finset.range C.length).filter (fun d ↦
          C[(r + C.length - d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ Q)).Nonempty then
        let d := ((Finset.range C.length).filter (fun d ↦
          C[(r + C.length - d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ Q)).min' hne
        some ((r + C.length - d) % C.length)
      else none
    let reconEdges : (c : (_ : Finset (EuclideanSpace ℝ (Fin 2))) ×
        (Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) × ({q // q ∈ _} → Bool))) →
        Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := fun ⟨Q, E_IQ, flags⟩ ↦
      E_IQ ∪ (Finset.range C.length).biUnion fun r ↦
        if hr : r < C.length then
          match prevInQ Q r with
          | none => ∅
          | some idx =>
              if hmem : ∃ (hidx : idx < C.length), C[idx]'hidx ∈ Q then
                if flags ⟨C[idx]'hmem.choose, hmem.choose_spec⟩ then
                  {s(C[r]'hr, C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega)))}
                else ∅
              else ∅
        else ∅
    have hex_code : ∀ P ∈ P1, h ≠ 0 ∧ ∃ c ∈ CodeSet, reconEdges c = cycEdgeSet P := by
      intro P hP1
      have hne_C : cycEdgeSet P ≠ cycleEdges C := (Finset.mem_filter.mp hP1).2
      obtain ⟨l, hl, rfl⟩ := P.exists_rep
      simp only [cycEdgeSet, SurroundingPolygon.lift_mk] at hne_C ⊢
      let E := cycleEdges l
      rcases isSurroundingPolygonSeq_iff.mp hl with ⟨hsimp_l, _⟩
      rcases isSimplePolygonSeq_iff.mp hsimp_l with ⟨hl_len, hl_nd, hl_mem, _, _⟩
      let Q : Finset (EuclideanSpace ℝ (Fin 2)) :=
        H.filter (fun q ↦ (H.filter (fun u ↦ s(q, u) ∈ E)).card < 2)
      -- Helper: every `q ∈ H` lies in `l`, and has 2 distinct neighbors in `l`; if `q ∈ Q`, one
      -- neighbor lies in `I`!
      have hQ_card : Q.card ≤ 2 * h := by
        let B : Finset (EuclideanSpace ℝ (Fin 2)) :=
          (Finset.range l.length).biUnion fun i ↦
            if hi : i < l.length then
              if l[i]'hi ∈ I then
                {l[(i + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega)),
                 l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))}
              else ∅
            else ∅
        have hQ_sub : Q ⊆ B := by
          intro q hq
          obtain ⟨hqH, hlt2⟩ := Finset.mem_filter.mp hq
          have hq_l : q ∈ l := hullBoundaryPoints_subset_of_isSurroundingPolygonSeq hl hqH
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hq_l
          let p_prev := l[(idx + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega))
          let p_next := l[(idx + 1) % l.length]'(Nat.mod_lt _ (by omega))
          have hne_pn : p_prev ≠ p_next := by
            intro hEq
            have hmi := (List.Nodup.getElem_inj_iff hl_nd).mp hEq
            have h1 : (idx + l.length - 1) % l.length ≠ (idx + 1) % l.length := by
              by_cases h0 : idx = 0
              · subst h0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega),
                  Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              · by_cases hlast : idx + 1 = l.length
                · rw [hlast, Nat.mod_self,
                    show idx + l.length - 1 = (idx - 1) + l.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                · rw [show idx + l.length - 1 = (idx - 1) + l.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]; omega
            exact h1 hmi
          have hprev_E : s(q, p_prev) ∈ E := by
            rw [← hidx_eq, mem_cycleEdges_neighbors_iff hl_nd hl_len hidx_lt]; exact Or.inr rfl
          have hnext_E : s(q, p_next) ∈ E := by
            rw [← hidx_eq, mem_cycleEdges_neighbors_iff hl_nd hl_len hidx_lt]; exact Or.inl rfl
          have hor_I : p_prev ∈ I ∨ p_next ∈ I := by
            by_contra hboth; push Not at hboth
            have hp1H : p_prev ∈ H := (Finset.mem_union.mp (hHI_union.symm ▸
              hl_mem _ (List.getElem_mem _))).resolve_right hboth.1
            have hp2H : p_next ∈ H := (Finset.mem_union.mp (hHI_union.symm ▸
              hl_mem _ (List.getElem_mem _))).resolve_right hboth.2
            have hsub2 : ({p_prev, p_next} : Finset _) ⊆ H.filter (fun u ↦ s(q, u) ∈ E) := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hp1H, hprev_E⟩
              · exact Finset.mem_filter.mpr ⟨hp2H, hnext_E⟩
            have hge2 := (Finset.card_pair hne_pn).symm.trans_le (Finset.card_le_card hsub2)
            omega
          refine Finset.mem_biUnion.mpr ?_
          rcases hor_I with hprevI | hnextI
          · refine ⟨(idx + l.length - 1) % l.length,
              Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
            have hlt' : (idx + l.length - 1) % l.length < l.length := Nat.mod_lt _ (by omega)
            dsimp only [p_prev] at hprevI
            simp only [hlt', hprevI, ↓reduceDIte, ↓reduceIte, Finset.mem_insert,
              Finset.mem_singleton]
            right; rw [← hidx_eq]; congr 1
            by_cases h0 : idx = 0
            · subst h0
              have h1 : (0 + l.length - 1) % l.length = l.length - 1 := by
                rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
            · have h1 : (idx + l.length - 1) % l.length = idx - 1 := by
                rw [show idx + l.length - 1 = (idx - 1) + l.length by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hidx_lt]
          · refine ⟨(idx + 1) % l.length, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
            have hlt' : (idx + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
            dsimp only [p_next] at hnextI
            simp only [hlt', hnextI, ↓reduceDIte, ↓reduceIte, Finset.mem_insert,
              Finset.mem_singleton]
            left; rw [← hidx_eq]; congr 1
            by_cases hlast : idx + 1 = l.length
            · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · have h1 : (idx + 1) % l.length = idx + 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1, show idx + 1 + l.length - 1 = idx + l.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hidx_lt]
        let IIdx := (Finset.range l.length).filter (fun i ↦
          if hi : i < l.length then l[i]'hi ∈ I else False)
        have hIIdx_le : IIdx.card ≤ h := by
          have hmaps : ∀ i ∈ IIdx,
            (if hi : i < l.length then l[i]'hi else l[0]'(by omega)) ∈ I := by
            intro i hi; have hm := Finset.mem_filter.mp hi
            have hilt := Finset.mem_range.mp hm.1
            simpa only [hilt, ↓reduceDIte] using hm.2
          have hinj : Set.InjOn (fun i ↦ if hi : i < l.length then l[i]'hi else l[0]'(by omega))
              (IIdx : Set ℕ) := by
            intro i hi j hj heq
            have hi' : i < l.length :=
              Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
            have hj' : j < l.length :=
              Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
            simp only [hi', hj', ↓reduceDIte] at heq
            exact (List.Nodup.getElem_inj_iff hl_nd).mp heq
          exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq
            (inhull_eq_card_interiorPoints S).symm
        have hB_le : B.card ≤ 2 * IIdx.card := by
          calc B.card
              ≤ ∑ i ∈ Finset.range l.length,
                  (if hi : i < l.length then
                    if l[i]'hi ∈ I then
                      ({l[(i + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega)),
                        l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))} : Finset _).card
                    else 0 else 0) := by
                refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
                split_ifs <;> simp
            _ ≤ ∑ i ∈ Finset.range l.length, (if i ∈ IIdx then 2 else 0) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hilt : i < l.length := Finset.mem_range.mp hi
                by_cases hI : l[i]'hilt ∈ I
                · have hiI : i ∈ IIdx := Finset.mem_filter.mpr
                    ⟨hi, by simp only [hilt, ↓reduceDIte]; exact hI⟩
                  simp only [hilt, hI, hiI, ↓reduceDIte, ↓reduceIte]
                  exact (Finset.card_insert_le _ _).trans (by simp)
                · simp only [hilt, hI, ↓reduceDIte, ↓reduceIte]; exact Nat.zero_le _
            _ = 2 * IIdx.card := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                  Finset.sum_const, smul_eq_mul, mul_comm]
        exact (Finset.card_le_card hQ_sub).trans (hB_le.trans (by omega))
      -- Every `C[r] ∉ Q` has BOTH hull neighbors `C[(r + C.length - 1) % C.length]` and
      -- `C[(r + 1) % C.length]` adjacent to it in `E`!
      have hnotQ_both : ∀ (r : ℕ) (hr : r < C.length), C[r]'hr ∉ Q →
          s(C[(r + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega)), C[r]'hr) ∈ E ∧
          s(C[r]'hr, C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ E := by
        intro r hr hnotQ
        have hrH : C[r]'hr ∈ H := (hC_mem _).mp (List.getElem_mem hr)
        have hge2 : 2 ≤ (H.filter (fun u ↦ s(C[r]'hr, u) ∈ E)).card := by
          by_contra hlt; push Not at hlt
          exact hnotQ (Finset.mem_filter.mpr ⟨hrH, hlt⟩)
        obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp
          (show 1 < (H.filter (fun u ↦ s(C[r]'hr, u) ∈ E)).card by omega)
        obtain ⟨hu₁H, hu₁E⟩ := Finset.mem_filter.mp hu₁
        obtain ⟨hu₂H, hu₂E⟩ := Finset.mem_filter.mp hu₂
        have h1C := hull_edge_mem_cycleEdges_hullBoundaryCycle hcol hl hrH hu₁H hu₁E
        have h2C := hull_edge_mem_cycleEdges_hullBoundaryCycle hcol hl hrH hu₂H hu₂E
        rw [mem_cycleEdges_neighbors_iff hC_nd hC_len hr] at h1C h2C
        rcases h1C with h1f | h1b <;> rcases h2C with h2f | h2b
        · exact False.elim (hu12 (h1f.trans h2f.symm))
        · exact ⟨by rw [Sym2.eq_swap, ← h2b]; exact hu₂E, by rw [← h1f]; exact hu₁E⟩
        · exact ⟨by rw [Sym2.eq_swap, ← h1b]; exact hu₁E, by rw [← h2f]; exact hu₂E⟩
        · exact False.elim (hu12 (h1b.trans h2b.symm))
      -- Therefore `Q` MUST be nonempty (else `cycleEdges C ⊆ E`, forcing `E = cycleEdges C`!)
      have hQ_ne : Q.Nonempty := by
        by_contra hQ_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hQ_empty
        have hsub_C : cycleEdges C ⊆ E := by
          intro e he
          obtain ⟨r, hr, rfl⟩ := (mem_cycleEdges_iff hC_len).mp he
          have hnotQ : C[r]'hr ∉ Q := by rw [hQ_empty]; simp
          exact (hnotQ_both r hr hnotQ).2
        -- Since `l` is a single simple cycle and every vertex of `C` already has degree 2 in
        -- `cycleEdges C ⊆ E`,
        -- `l` can only visit `C` (`E = cycleEdges C`)!
        have hl_sub_C : ∀ x ∈ l, x ∈ C := by
          -- Every vertex of `l` is connected to `C[0]` along `l`; walk by index distance from
          -- `C[0]`.
          have hC0_in_l : C[0]'(by omega) ∈ l :=
            hullBoundaryPoints_subset_of_isSurroundingPolygonSeq hl
              ((hC_mem _).mp (List.getElem_mem (by omega)))
          obtain ⟨k₀, hk₀, hk₀_eq⟩ := List.getElem_of_mem hC0_in_l
          have hwalk : ∀ d : ℕ, l[(k₀ + d) % l.length]'(Nat.mod_lt _ (by omega)) ∈ C := by
            intro d; induction d with
            | zero =>
                simp [Nat.mod_eq_of_lt hk₀, hk₀_eq]
            | succ d ih =>
                obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem ih
                have hnotQ : C[r]'hr ∉ Q := by rw [hQ_empty]; simp
                have hnb_E : s(l[(k₀ + d) % l.length]'(Nat.mod_lt _ (by omega)),
                    l[(k₀ + (d + 1)) % l.length]'(Nat.mod_lt _ (by omega))) ∈ E := by
                  rw [mem_cycleEdges_neighbors_iff hl_nd hl_len (Nat.mod_lt _ (by omega))]
                  left; congr 1
                  rw [Nat.mod_add_mod, Nat.add_assoc]
                -- The 2 neighbors of `C[r]` in `E` are ALREADY its 2 neighbors in `C`!
                obtain ⟨hprevE, hnextE⟩ := hnotQ_both r hr hnotQ
                rw [hr_eq] at hprevE hnextE
                rw [mem_cycleEdges_neighbors_iff hl_nd hl_len (Nat.mod_lt _ (by omega))] at hnextE
                -- The 2 neighbors in `C` are distinct, so the set of 2 neighbors of `C[r]` in `l`
                -- equals `{C[(r-1)%len], C[(r+1)%len]}`!
                have hne_C : C[(r + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega)) ≠
                    C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
                  intro hEq; have hmi := (List.Nodup.getElem_inj_iff hC_nd).mp hEq
                  by_cases h0 : r = 0
                  · subst h0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega),
                      Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hmi; omega
                  · by_cases hlast : r + 1 = C.length
                    · rw [hlast, Nat.mod_self,
                        show r + C.length - 1 = (r - 1) + C.length by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmi; omega
                    · rw [show r + C.length - 1 = (r - 1) + C.length by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_of_lt (by omega)] at hmi; omega
                have hnext_eq : l[(k₀ + (d + 1)) % l.length]'(Nat.mod_lt _ (by omega)) =
                    l[((k₀ + d) % l.length + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
                  congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]
                rw [hnext_eq]
                rw [Sym2.eq_swap] at hprevE
                rw [mem_cycleEdges_neighbors_iff hl_nd hl_len (Nat.mod_lt _ (by omega))] at hprevE
                rcases hprevE with hp1 | hp2 <;> rcases hnextE with hn1 | hn2
                · exact False.elim (hne_C (hp1.trans hn1.symm))
                · rw [← hp1]; exact List.getElem_mem _
                · rw [← hn1]; exact List.getElem_mem _
                · exact False.elim (hne_C (hp2.trans hn2.symm))
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hmod : (k₀ + (j + l.length - k₀)) % l.length = j := by
            rw [show k₀ + (j + l.length - k₀) = j + l.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          have := hwalk (j + l.length - k₀)
          convert this using 1; congr 1; exact hmod.symm
        have hE_sub_C : E ⊆ cycleEdges C := by
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
              have huH := (hC_mem u).mp (hl_sub_C u (mem_of_mem_cycleEdges he).1)
              have hvH := (hC_mem v).mp (hl_sub_C v (mem_of_mem_cycleEdges he).2)
              exact hull_edge_mem_cycleEdges_hullBoundaryCycle hcol hl huH hvH he
        exact hne_C (Finset.Subset.antisymm hE_sub_C hsub_C)
      have hh_ne0 : h ≠ 0 := by
        have hpos : 0 < Q.card := Finset.card_pos.mpr hQ_ne
        omega
      -- Define `E_IQ` and `flags` and verify `reconEdges ⟨Q, E_IQ, flags⟩ = E`!
      let E_IQ : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
        E.filter (fun e ↦ ∀ x ∈ e, x ∈ I ∪ Q)
      have hE_IQ_cf : E_IQ ∈ crossingFreeGraphs (I ∪ Q) := by
        rw [mem_crossingFreeGraphs_iff, isCrossingFreeGraph_iff]
        have hcfE := isCrossingFreeGraph_iff.mp (mem_crossingFreeGraphs_iff.mp
          (cycleEdges_mem_crossingFreeGraphs hsimp_l))
        have hIQ_sub_S : (I ∪ Q : Finset _) ⊆ S := Finset.union_subset
          (hHI_union ▸ Finset.subset_union_right)
          ((Finset.filter_subset _ _).trans (hHI_union ▸ Finset.subset_union_left))
        refine ⟨fun e he ↦ ?_, fun u v huv ↦ ?_, fun u₁ v₁ u₂ v₂ h1 h2 hne ↦
          hcfE.2.2 u₁ v₁ u₂ v₂ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne⟩
        · obtain ⟨heE, heIQ⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | _ x y =>
              exact mem_allPairs_iff.mpr ⟨heIQ x (Sym2.mem_mk_left x y),
                heIQ y (Sym2.mem_mk_right x y), (mem_allPairs_iff.mp (hcfE.1 heE)).2.2⟩
        · exact (hcfE.2.1 u v (Finset.mem_filter.mp huv).1).mono_right
            (Finset.coe_subset.mpr hIQ_sub_S)
      let flags : {q // q ∈ Q} → Bool := fun q ↦
        decide (∃ (r : ℕ) (hr : r < C.length),
          C[r]'hr = q.1 ∧ s(C[r]'hr, C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ E)
      -- Cyclic gap propagation: if `d < C.length` and none of the intermediate points
      -- `C[(r + C.length - m) % C.length]` for `0 ≤ m < d` lie in `Q`, then the edge at `r`
      -- is in `E` iff the edge at `(r + C.length - d) % C.length` is in `E`!
      have hgap_cyc : ∀ (d : ℕ) (hd : d < C.length) (r : ℕ) (hr : r < C.length),
          (∀ m < d, C[(r + C.length - m) % C.length]'(Nat.mod_lt _ (by omega)) ∉ Q) →
          (s(C[r]'hr, C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ E ↔
            s(C[(r + C.length - d) % C.length]'(Nat.mod_lt _ (by omega)),
              C[((r + C.length - d) % C.length +
                1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ E) := by
        intro d; induction d with
        | zero =>
            intro _ r hr _
            have h1 : (r + C.length - 0) % C.length = r := by
              rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
            simp only [h1]
        | succ d ih =>
            intro hd r hr hno
            have h0_notQ : C[r]'hr ∉ Q := by
              have h0 := hno 0 (by omega)
              have hr0 : (r + C.length - 0) % C.length = r := by
                rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
              convert h0 using 2; congr 1; exact hr0.symm
            obtain ⟨hprev, hnext⟩ := hnotQ_both r hr h0_notQ
            have hboth : s(C[r]'hr, C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ E ↔
                s(C[(r + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega)),
                  C[((r + C.length - 1) % C.length +
                    1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ E := by
              have hmod1 : ((r + C.length - 1) % C.length + 1) % C.length = r := by
                by_cases hr0 : r = 0
                · subst hr0
                  have h1 : (0 + C.length - 1) % C.length = C.length - 1 := by
                    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                  rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
                · have h1 : (r + C.length - 1) % C.length = r - 1 := by
                    rw [show r + C.length - 1 = (r - 1) + C.length by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hr]
              have hprev' : s(C[(r + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega)),
                  C[((r + C.length - 1) % C.length +
                    1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ E := by
                convert hprev using 2; congr 1
              exact ⟨fun _ ↦ hprev', fun _ ↦ hnext⟩
            rw [hboth]
            let r' := (r + C.length - 1) % C.length
            have hr' : r' < C.length := Nat.mod_lt _ (by omega)
            have hstep_mod : ∀ m ≤ d, (r' + C.length - m) % C.length =
                (r + C.length - (m + 1)) % C.length := by
              intro m hm
              dsimp only [r']
              by_cases hr0 : r = 0
              · subst hr0
                have h1 : (0 + C.length - 1) % C.length = C.length - 1 := by
                  rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                rw [h1, show C.length - 1 + C.length - m = (C.length - (m + 1)) + C.length by omega,
                  Nat.add_mod_right, Nat.zero_add]
              · have h1 : (r + C.length - 1) % C.length = r - 1 := by
                  rw [show r + C.length - 1 = (r - 1) + C.length by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                rw [h1]; congr 1; omega
            have hih := ih (by omega) r' hr' (fun m hm ↦ by
              convert hno (m + 1) (by omega) using 2
              congr 1; exact hstep_mod m (by omega))
            refine hih.trans ?_
            have hs := hstep_mod d le_rfl
            have he1 : C[(r' + C.length - d) % C.length]'(Nat.mod_lt _ (by omega)) =
                C[(r + C.length - (d + 1)) % C.length]'(Nat.mod_lt _ (by omega)) := by congr 1
            have he2 : C[((r' + C.length - d) % C.length +
              1) % C.length]'(Nat.mod_lt _ (by omega)) =
                C[((r + C.length - (d + 1)) % C.length +
                  1) % C.length]'(Nat.mod_lt _ (by omega)) := by
              congr 1; rw [hs]
            rw [he1, he2]
      -- Every `r < C.length` has a unique minimal `d < C.length` with `C[(r + C.length - d) %
      -- C.length] ∈ Q`.
      have hprev_some : ∀ (r : ℕ) (hr : r < C.length),
          ∃ (d : ℕ) (hd : d < C.length),
            prevInQ Q r = some ((r + C.length - d) % C.length) ∧
            C[(r + C.length - d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ Q ∧
            ∀ m < d, C[(r + C.length - m) % C.length]'(Nat.mod_lt _ (by omega)) ∉ Q := by
        intro r hr
        obtain ⟨q₀, hq₀Q⟩ := hQ_ne
        have hq₀C : q₀ ∈ C := (hC_mem q₀).mpr (Finset.mem_filter.mp hq₀Q).1
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hq₀C
        let d₀ := (r + C.length - j) % C.length
        have hd₀_lt : d₀ < C.length := Nat.mod_lt _ (by omega)
        have hd₀_eq : (r + C.length - d₀) % C.length = j := by
          dsimp only [d₀]
          by_cases hjr : j ≤ r
          · have h1 : (r + C.length - j) % C.length = r - j := by
              rw [show r + C.length - j = (r - j) + C.length by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, show r + C.length - (r - j) = j + C.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have h1 : (r + C.length - j) % C.length = r + C.length - j :=
              Nat.mod_eq_of_lt (by omega)
            rw [h1, show r + C.length - (r + C.length - j) = j by omega,
              Nat.mod_eq_of_lt hj]
        have hne_f : ((Finset.range C.length).filter (fun d ↦
            C[(r + C.length - d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ Q)).Nonempty :=
          ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd₀_lt, by
            convert hq₀Q using 1; rw [← hj_eq]; congr 1⟩⟩
        let d := ((Finset.range C.length).filter (fun d ↦
          C[(r + C.length - d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ Q)).min' hne_f
        have hd_mem := Finset.min'_mem _ hne_f
        have hd_lt : d < C.length := Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1
        refine ⟨d, hd_lt, ?_, (Finset.mem_filter.mp hd_mem).2, fun m hm hmQ ↦ ?_⟩
        · dsimp only [prevInQ]; simp only [hne_f, ↓reduceDIte]; rfl
        · have hmf : m ∈ (Finset.range C.length).filter (fun d ↦
              C[(r + C.length - d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ Q) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmQ⟩
          have := Finset.min'_le _ m hmf; omega
      refine ⟨hh_ne0, ⟨Q, E_IQ, flags⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hQ_card⟩,
          Finset.mem_product.mpr ⟨hE_IQ_cf, Finset.mem_univ _⟩⟩, ?_⟩
      ext e
      dsimp only [reconEdges]
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro (heIQ | ⟨r, hr, hcond⟩)
        · exact (Finset.mem_filter.mp heIQ).1
        · simp only [hr, ↓reduceDIte] at hcond
          obtain ⟨d, hd, hprev_eq, hdQ, hno⟩ := hprev_some r hr
          rw [hprev_eq] at hcond
          dsimp only at hcond
          split_ifs at hcond with hmem_idx hflag
          · rw [Finset.mem_singleton.mp hcond]
            obtain ⟨r', hr', hr'_eq, hr'_E⟩ := of_decide_eq_true hflag
            have hreq : r' = (r + C.length - d) % C.length :=
              (List.Nodup.getElem_inj_iff hC_nd).mp hr'_eq
            subst hreq
            exact (hgap_cyc d hd r hr hno).mpr hr'_E
          · exact False.elim (Finset.notMem_empty _ hcond)
          · exact False.elim (Finset.notMem_empty _ hcond)
      · intro heE
        by_cases heIQ : ∀ x ∈ e, x ∈ I ∪ Q
        · exact Or.inl (Finset.mem_filter.mpr ⟨heE, heIQ⟩)
        · right
          induction e using Sym2.ind with
          | _ u v =>
              have huS : u ∈ S := hl_mem u (mem_of_mem_cycleEdges heE).1
              have hvS : v ∈ S := hl_mem v (mem_of_mem_cycleEdges heE).2
              -- Any `H`-neighbor of an `I`-point belongs to `Q`, so both `u, v ∈ H`!
              have hnb_Q : ∀ a b, a ∈ I → b ∈ H → s(a, b) ∈ E → b ∈ Q := by
                intro a b haI hbH habE
                refine Finset.mem_filter.mpr ⟨hbH, ?_⟩
                obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem
                  (hullBoundaryPoints_subset_of_isSurroundingPolygonSeq hl hbH)
                let nb : Finset (EuclideanSpace ℝ (Fin 2)) :=
                  {l[(j + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega)),
                   l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega))}
                have ha_nb : a ∈ nb := by
                  rw [Sym2.eq_swap, ← hj_eq, mem_cycleEdges_neighbors_iff hl_nd hl_len hj] at habE
                  rcases habE with h | h <;> simp [nb, h]
                have hsub : H.filter (fun w ↦ s(b, w) ∈ E) ⊆ nb.erase a := by
                  intro w hw; obtain ⟨hwH, hbwE⟩ := Finset.mem_filter.mp hw
                  have hwa : w ≠ a := fun h ↦ Finset.disjoint_left.mp hHI_disj hwH (h ▸ haI)
                  refine Finset.mem_erase.mpr ⟨hwa, ?_⟩
                  rw [← hj_eq, mem_cycleEdges_neighbors_iff hl_nd hl_len hj] at hbwE
                  rcases hbwE with h | h <;> simp [nb, h]
                have hnb_le : nb.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
                have hle1 : (H.filter (fun w ↦ s(b, w) ∈ E)).card ≤ 1 :=
                  (Finset.card_le_card hsub).trans
                    (by rw [Finset.card_erase_of_mem ha_nb]; omega)
                omega
              have hnotI : u ∉ I ∧ v ∉ I := by
                constructor
                · intro huI; apply heIQ; intro x hx
                  rcases Sym2.mem_iff.mp hx with rfl | rfl
                  · exact Finset.mem_union_left _ huI
                  · by_cases hvI : x ∈ I
                    · exact Finset.mem_union_left _ hvI
                    · exact Finset.mem_union_right _ (hnb_Q u x huI
                        ((Finset.mem_union.mp (hHI_union.symm ▸ hvS)).resolve_right hvI) heE)
                · intro hvI; apply heIQ; intro x hx
                  rcases Sym2.mem_iff.mp hx with rfl | rfl
                  · by_cases huI : x ∈ I
                    · exact Finset.mem_union_left _ huI
                    · exact Finset.mem_union_right _ (hnb_Q v x hvI
                        ((Finset.mem_union.mp (hHI_union.symm ▸ huS)).resolve_right huI)
                        (Sym2.eq_swap ▸ heE))
                  · exact Finset.mem_union_left _ hvI
              have huH : u ∈ H := (Finset.mem_union.mp (hHI_union.symm ▸ huS)).resolve_right hnotI.1
              have hvH : v ∈ H := (Finset.mem_union.mp (hHI_union.symm ▸ hvS)).resolve_right hnotI.2
              have huvC := hull_edge_mem_cycleEdges_hullBoundaryCycle hcol hl huH hvH heE
              obtain ⟨r, hr, hr_eq⟩ := (mem_cycleEdges_iff hC_len).mp huvC
              have hrE : s(C[r]'hr, C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ E :=
                hr_eq ▸ heE
              obtain ⟨d, hd, hprev_eq, hdQ, hno⟩ := hprev_some r hr
              have hidx_E := (hgap_cyc d hd r hr hno).mp hrE
              have hmem_idx : ∃ (hidx : (r + C.length - d) % C.length < C.length),
                  C[(r + C.length - d) % C.length]'hidx ∈ Q := ⟨Nat.mod_lt _ (by omega), hdQ⟩
              have hflag_t : flags ⟨C[(r + C.length - d) % C.length]'hmem_idx.choose,
                  hmem_idx.choose_spec⟩ = true :=
                decide_eq_true ⟨(r + C.length - d) % C.length, Nat.mod_lt _ (by omega), rfl, hidx_E⟩
              refine ⟨r, hr, ?_⟩
              simp only [hr, hprev_eq, ↓reduceDIte]
              simp only [hmem_idx, hflag_t, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton]
              exact hr_eq
    by_cases hh0 : h = 0
    · have hP1_empty : P1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP1; exact (hex_code P hP1).1 hh0
      dsimp only [h] at hh0
      rw [hnum_eq]; simp only [hh0, ↓reduceIte, add_zero]
      calc allP.card ≤ (P0 ∪ P1).card := Finset.card_le_card hP_sub
        _ = P0.card := by rw [hP1_empty, Finset.union_empty]
        _ ≤ 1 := hP0_le
    · have hh0' : inhull S ≠ 0 := hh0
      rw [hnum_eq]; simp only [hh0', ↓reduceIte]
      have hP1_le : P1.card ≤ CodeSet.card := by
        refine Finset.card_le_card_of_injOn
          (fun P ↦ if hP : P ∈ P1 then (hex_code P hP).2.choose else ⟨∅, ∅, fun _ ↦ false⟩)
          (fun P hP ↦ by
            have hP' : P ∈ P1 := Finset.mem_coe.mp hP
            simp only [hP', ↓reduceDIte]
            exact Finset.mem_coe.mpr (hex_code P hP').2.choose_spec.1)
          (fun P₁ h1 P₂ h2 heq ↦ by
            have h1' : P₁ ∈ P1 := Finset.mem_coe.mp h1
            have h2' : P₂ ∈ P1 := Finset.mem_coe.mp h2
            simp only [h1', h2', ↓reduceDIte] at heq
            exact hEdge_inj (by rw [← (hex_code P₁ h1').2.choose_spec.2,
              ← (hex_code P₂ h2').2.choose_spec.2, heq]))
      have hQSet_card : QSet.card ≤ ∑ j ∈ Finset.range (2 * h + 1), Nat.choose (S.card - h) j := by
        have hsub : QSet ⊆ (Finset.range (2 * h + 1)).biUnion (fun j ↦ H.powersetCard j) := by
          intro Q hQ; obtain ⟨hQp, hQc⟩ := Finset.mem_filter.mp hQ
          exact Finset.mem_biUnion.mpr ⟨Q.card, Finset.mem_range.mpr (by omega),
            Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hQp, rfl⟩⟩
        calc QSet.card
            ≤ ((Finset.range (2 * h + 1)).biUnion (fun j ↦ H.powersetCard j)).card :=
                Finset.card_le_card hsub
          _ ≤ ∑ j ∈ Finset.range (2 * h + 1), (H.powersetCard j).card := Finset.card_biUnion_le
          _ = ∑ j ∈ Finset.range (2 * h + 1), Nat.choose (S.card - h) j :=
                Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_powersetCard, hH_card]
      have hCode_le : CodeSet.card ≤
          (∑ j ∈ Finset.range (2 * h + 1), Nat.choose (S.card - h) j) *
            2 ^ (2 * h) * C_cf ^ (3 * h) := by
        rw [Finset.card_sigma]
        calc ∑ Q ∈ QSet, ((crossingFreeGraphs (I ∪ Q)) ×ˢ
                (Finset.univ : Finset ({q // q ∈ Q} → Bool))).card
            ≤ ∑ _Q ∈ QSet, (2 ^ (2 * h) * C_cf ^ (3 * h)) := by
                refine Finset.sum_le_sum fun Q hQ ↦ ?_
                have hQc : Q.card ≤ 2 * h := (Finset.mem_filter.mp hQ).2
                rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_coe, mul_comm]
                have hcf_le : (crossingFreeGraphs (I ∪ Q)).card ≤ C_cf ^ (3 * h) := by
                  refine (hC_cf (I ∪ Q)).trans (Nat.pow_le_pow_right hC_pos ?_)
                  have h1 := Finset.card_union_le I Q
                  have h2 : I.card = h := (inhull_eq_card_interiorPoints S).symm
                  omega
                exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hQc) hcf_le
          _ = QSet.card * (2 ^ (2 * h) * C_cf ^ (3 * h)) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (∑ j ∈ Finset.range (2 * h + 1), Nat.choose (S.card - h) j) *
                (2 ^ (2 * h) * C_cf ^ (3 * h)) := Nat.mul_le_mul_right _ hQSet_card
          _ = _ := by ring
      exact ((Finset.card_le_card hP_sub).trans (Finset.card_union_le P0 P1)).trans
        (Nat.add_le_add hP0_le (hP1_le.trans hCode_le))

/-- Dropping the closing edge of a surrounding polygon gives a non-crossing path sequence, yielding
`#surround(S) ≤ #path(S)`. -/
theorem numSurroundingPolygons_le_numNoncrossingPaths
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    numSurroundingPolygons S ≤ numNoncrossingPaths S := by
  classical
  let allC : Finset (SurroundingPolygon S) :=
    (Set.toFinite (Set.univ : Set (SurroundingPolygon S))).toFinset
  let allP : Finset (NoncrossingPath S) :=
    (Set.toFinite (Set.univ : Set (NoncrossingPath S))).toFinset
  have hnc_of_simp : ∀ {l : List (EuclideanSpace ℝ (Fin 2))},
      IsSimplePolygonSeq S l → l ≠ [] ∧ IsNoncrossingPathSeq S l := by
    intro l hl
    have hcf := isCrossingFreeGraph_iff.mp (mem_crossingFreeGraphs_iff.mp
      (cycleEdges_mem_crossingFreeGraphs hl))
    rcases isSimplePolygonSeq_iff.mp hl with ⟨hlen, hnd, hmem, _, _⟩
    refine ⟨by intro h; simp [h] at hlen, isNoncrossingPathSeq_iff.mpr ⟨hnd, hmem, ?_, ?_⟩⟩
    · intro i hi
      have hedge : s(l[i]'(by omega), l[i + 1]'hi) ∈ cycleEdges l := by
        rw [mem_cycleEdges_iff hlen]
        exact ⟨i, by omega, by congr 2; exact (Nat.mod_eq_of_lt hi).symm⟩
      exact hcf.2.1 _ _ hedge
    · intro i j hi hj hij
      have h1 : s(l[i]'(by omega), l[i + 1]'hi) ∈ cycleEdges l := by
        rw [mem_cycleEdges_iff hlen]
        exact ⟨i, by omega, by congr 2; exact (Nat.mod_eq_of_lt hi).symm⟩
      have h2 : s(l[j]'(by omega), l[j + 1]'hj) ∈ cycleEdges l := by
        rw [mem_cycleEdges_iff hlen]
        exact ⟨j, by omega, by congr 2; exact (Nat.mod_eq_of_lt hj).symm⟩
      have hne : s(l[i]'(by omega), l[i + 1]'hi) ≠ s(l[j]'(by omega), l[j + 1]'hj) := by
        intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, hb⟩
        · exact hij ((List.Nodup.getElem_inj_iff hnd).mp ha)
        · have h1' := (List.Nodup.getElem_inj_iff hnd).mp ha
          have h2' := (List.Nodup.getElem_inj_iff hnd).mp hb
          omega
      exact hcf.2.2 _ _ _ _ h1 h2 hne
  let f : SurroundingPolygon S → NoncrossingPath S := fun P ↦
    let l := P.exists_rep.choose
    let hl := P.exists_rep.choose_spec.choose
    let hsimp := (isSurroundingPolygonSeq_iff.mp hl).1
    NoncrossingPath.mk l (hnc_of_simp hsimp).1 (hnc_of_simp hsimp).2
  have hinj : Function.Injective f := by
    intro P₁ P₂ heq
    set l₁ := P₁.exists_rep.choose
    set hl₁ := P₁.exists_rep.choose_spec.choose
    set hP₁ := P₁.exists_rep.choose_spec.choose_spec
    set l₂ := P₂.exists_rep.choose
    set hl₂ := P₂.exists_rep.choose_spec.choose
    set hP₂ := P₂.exists_rep.choose_spec.choose_spec
    have hrel := (NoncrossingPath.mk_eq_mk_iff _ _ _ _).mp heq
    rw [hP₁, hP₂, SurroundingPolygon.mk_eq_mk_iff hl₁ hl₂]
    rcases hrel with h | h
    · exact Or.inl (h ▸ List.IsRotated.refl _)
    · exact Or.inr (h ▸ List.IsRotated.refl _)
  have hle : allC.card ≤ allP.card :=
    Finset.card_le_card_of_injOn f (fun _ _ ↦ by simp [allP]) (fun a _ b _ h ↦ hinj h)
  have h1 : numSurroundingPolygons S = allC.card := by
    rw [numSurroundingPolygons_eq, ← Set.ncard_univ,
      Set.ncard_eq_toFinset_card (Set.univ : Set (SurroundingPolygon S))
        (Set.toFinite (Set.univ : Set (SurroundingPolygon S)))]
  have h2 : numNoncrossingPaths S = allP.card := by
    rw [numNoncrossingPaths_eq, ← Set.ncard_univ,
      Set.ncard_eq_toFinset_card (Set.univ : Set (NoncrossingPath S))
        (Set.toFinite (Set.univ : Set (NoncrossingPath S)))]
  omega

/-- **Lemma `lem:cycle-upper`** (Section 4.1, L396–411): There exists a universal constant
`C_up > 0` such that for every finite planar point set `S`,
$$\log \#\mathrm{surround}(S) \le C_{\mathrm{up}} \cdot \mathrm{inhull}(S)
  \left(\log\frac{|S|}{\mathrm{inhull}(S)} + 1\right).$$ -/
theorem exists_log_numSurroundingPolygons_le_inhull :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      Real.log (numSurroundingPolygons S : ℝ) ≤
        C_up * ((inhull S : ℝ) * (Real.log ((S.card : ℝ) / (inhull S : ℝ)) + 1)) := by
  obtain ⟨C_cf, hC_pos, hC_cf⟩ := card_crossingFreeGraphs_le_pow
  have hC_rpos : (0 : ℝ) < C_cf := by exact_mod_cast hC_pos
  have hlogC_nn : 0 ≤ Real.log (C_cf : ℝ) := Real.log_nonneg (by exact_mod_cast hC_pos)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let B : ℝ := 10 + 4 * Real.log 2 + 4 * Real.log (C_cf : ℝ)
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  refine ⟨B, hB_pos, fun S ↦ ?_⟩
  let n := S.card
  let h := inhull S
  have hcomb := numSurroundingPolygons_le_combinatorial hC_pos hC_cf S
  by_cases hh0 : h = 0
  · dsimp only [h] at hh0
    simp only [hh0, ↓reduceIte, add_zero] at hcomb
    have hlog0 : Real.log (numSurroundingPolygons S : ℝ) ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcomb with h0 | h1
      · simp [h0]
      · simp [h1]
    have hrhs0 : B * ((h : ℝ) * (Real.log ((n : ℝ) / (h : ℝ)) + 1)) = 0 := by
      dsimp only [h]; simp [hh0]
    exact hlog0.trans hrhs0.ge
  · have hh_pos : 1 ≤ h := Nat.pos_of_ne_zero hh0
    have hh_le : h ≤ n := inhull_le_card S
    have hn1 : 1 ≤ n := by omega
    have hh_rpos : (0 : ℝ) < h := by exact_mod_cast hh_pos
    have hratio_ge1 : (1 : ℝ) ≤ (n : ℝ) / (h : ℝ) :=
      (one_le_div hh_rpos).mpr (by exact_mod_cast hh_le)
    have hlog_nh_nn : 0 ≤ Real.log ((n : ℝ) / (h : ℝ)) := Real.log_nonneg hratio_ge1
    by_cases hnum0 : numSurroundingPolygons S = 0
    · rw [hnum0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg hB_pos.le (mul_nonneg (Nat.cast_nonneg h) (by linarith))
    · have hnum_pos : (0 : ℝ) < (numSurroundingPolygons S : ℝ) :=
        by exact_mod_cast Nat.pos_of_ne_zero hnum0
      dsimp only [h] at hh0
      simp only [hh0, ↓reduceIte] at hcomb
      have hcomb_r : (numSurroundingPolygons S : ℝ) ≤ 1 +
          (∑ j ∈ Finset.range (2 * h + 1), (Nat.choose (n - h) j : ℝ)) *
            (2 : ℝ) ^ (2 * h) * (C_cf : ℝ) ^ (3 * h) := by exact_mod_cast hcomb
      have hlog_cmp : Real.log ((n : ℝ) / ((h : ℝ) + 1)) ≤ Real.log ((n : ℝ) / (h : ℝ)) :=
        Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_left (by positivity) hh_rpos (by linarith))
      have hsum_le : (∑ j ∈ Finset.range (2 * h + 1), (Nat.choose (n - h) j : ℝ)) ≤
          ((2 * h + 1 : ℕ) : ℝ) *
            Real.exp (((2 * h : ℕ) : ℝ) * (Real.log ((n : ℝ) / (h : ℝ)) + 2)) := by
        calc ∑ j ∈ Finset.range (2 * h + 1), (Nat.choose (n - h) j : ℝ)
            ≤ ∑ _j ∈ Finset.range (2 * h + 1),
                Real.exp (((2 * h : ℕ) : ℝ) * (Real.log ((n : ℝ) / (h : ℝ)) + 2)) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjle : j ≤ 2 * h + 0 := by have := Finset.mem_range.mp hj; omega
                have h1 : (Nat.choose (n - h) j : ℝ) ≤ (Nat.choose n j : ℝ) := by
                  exact_mod_cast Nat.choose_le_choose j (Nat.sub_le n h)
                have h2 := choose_le_exp_of_le_mul_add hn1 hh_le hjle (by norm_num)
                  (Or.inl (by norm_num))
                refine (h1.trans h2).trans (Real.exp_le_exp.mpr ?_)
                simp only [add_zero]
                exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          _ = ((2 * h + 1 : ℕ) : ℝ) *
                Real.exp (((2 * h : ℕ) : ℝ) * (Real.log ((n : ℝ) / (h : ℝ)) + 2)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      let E_arg : ℝ := ((2 * h + 1 : ℕ) : ℝ) +
        ((2 * h : ℕ) : ℝ) * (Real.log ((n : ℝ) / (h : ℝ)) + 2) +
        ((2 * h : ℕ) : ℝ) * Real.log 2 +
        ((3 * h : ℕ) : ℝ) * Real.log (C_cf : ℝ) + 1
      have h2h1_le : ((2 * h + 1 : ℕ) : ℝ) ≤ Real.exp ((2 * h + 1 : ℕ) : ℝ) := by
        linarith [Real.add_one_le_exp ((2 * h + 1 : ℕ) : ℝ)]
      have hpow2 : (2 : ℝ) ^ (2 * h) = Real.exp (((2 * h : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have hpowC : (C_cf : ℝ) ^ (3 * h) = Real.exp (((3 * h : ℕ) : ℝ) * Real.log (C_cf : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hC_rpos]
      have hterm_le : (∑ j ∈ Finset.range (2 * h + 1), (Nat.choose (n - h) j : ℝ)) *
          (2 : ℝ) ^ (2 * h) * (C_cf : ℝ) ^ (3 * h) ≤ Real.exp (E_arg - 1) := by
        have h1 : (∑ j ∈ Finset.range (2 * h + 1), (Nat.choose (n - h) j : ℝ)) *
            (2 : ℝ) ^ (2 * h) * (C_cf : ℝ) ^ (3 * h) ≤
            Real.exp ((2 * h + 1 : ℕ) : ℝ) *
            Real.exp (((2 * h : ℕ) : ℝ) * (Real.log ((n : ℝ) / (h : ℝ)) + 2)) *
            Real.exp (((2 * h : ℕ) : ℝ) * Real.log 2) *
            Real.exp (((3 * h : ℕ) : ℝ) * Real.log (C_cf : ℝ)) := by
          have ha : (∑ j ∈ Finset.range (2 * h + 1), (Nat.choose (n - h) j : ℝ)) *
              (2 : ℝ) ^ (2 * h) * (C_cf : ℝ) ^ (3 * h) ≤
              ((2 * h + 1 : ℕ) : ℝ) *
              Real.exp (((2 * h : ℕ) : ℝ) * (Real.log ((n : ℝ) / (h : ℝ)) + 2)) *
              (2 : ℝ) ^ (2 * h) * (C_cf : ℝ) ^ (3 * h) := by gcongr
          refine ha.trans ?_
          rw [hpow2, hpowC]; gcongr
        refine h1.trans ?_
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp only [E_arg]; linarith)
      have h1_le_exp : (1 : ℝ) ≤ Real.exp (E_arg - 1) :=
        Real.one_le_exp (by
          dsimp only [E_arg]
          have : 0 ≤ ((2 * h : ℕ) : ℝ) * (Real.log ((n : ℝ) / (h : ℝ)) + 2) :=
            mul_nonneg (Nat.cast_nonneg _) (by linarith)
          have : 0 ≤ ((2 * h : ℕ) : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hlog2_nn
          have : 0 ≤ ((3 * h : ℕ) : ℝ) * Real.log (C_cf : ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) hlogC_nn
          linarith)
      have htotal : (numSurroundingPolygons S : ℝ) ≤ Real.exp E_arg := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (numSurroundingPolygons S : ℝ)
            ≤ Real.exp (E_arg - 1) + Real.exp (E_arg - 1) := by linarith
          _ = 2 * Real.exp (E_arg - 1) := by ring
          _ ≤ Real.exp 1 * Real.exp (E_arg - 1) :=
              mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
          _ = Real.exp E_arg := by rw [← Real.exp_add]; congr 1; ring
      have hlog_le : Real.log (numSurroundingPolygons S : ℝ) ≤ E_arg :=
        (Real.log_le_log hnum_pos htotal).trans_eq (Real.log_exp E_arg)
      refine hlog_le.trans ?_
      change E_arg ≤ B * ((h : ℝ) * (Real.log ((n : ℝ) / (h : ℝ)) + 1))
      dsimp only [E_arg, B]
      push_cast
      have hh1_r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
      have h1 : 0 ≤ (h : ℝ) * Real.log ((n : ℝ) / (h : ℝ)) := mul_nonneg (by linarith) hlog_nh_nn
      have h2 : 0 ≤ (h : ℝ) * Real.log 2 * Real.log ((n : ℝ) / (h : ℝ)) :=
        mul_nonneg (mul_nonneg (by linarith) hlog2_nn) hlog_nh_nn
      have h3 : 0 ≤ (h : ℝ) * Real.log (C_cf : ℝ) * Real.log ((n : ℝ) / (h : ℝ)) :=
        mul_nonneg (mul_nonneg (by linarith) hlogC_nn) hlog_nh_nn
      nlinarith only [hh1_r, hlog_nh_nn, hlog2_nn, hlogC_nn, h1, h2, h3]

/-- **Corollary `cor:cycle-upper`** (Section 4.1, L414–424): There exists a universal constant
`C_up > 0` such that for every finite planar point set `S`, with
`m = min (offline S) (inhull S)`,
$$\log \#\mathrm{surround}(S) \le C_{\mathrm{up}} \cdot m \left(\log\frac{|S|}{m} + 1\right).$$ -/
theorem exists_log_numSurroundingPolygons_le_min :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      let m := min (offline S) (inhull S)
      Real.log (numSurroundingPolygons S : ℝ) ≤
        C_up * ((m : ℝ) * (Real.log ((S.card : ℝ) / (m : ℝ)) + 1)) := by
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_log_numSurroundingPolygons_le_inhull
  obtain ⟨C2, hC2_pos, hC2⟩ := exists_log_numNoncrossingPaths_le
  refine ⟨max C1 (2 * C2), lt_of_lt_of_le hC1_pos (le_max_left _ _), fun S ↦ ?_⟩
  intro m
  rcases min_cases (offline S) (inhull S) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
  · -- `m = offline S`: use `#surround(S) ≤ #path(S)` and `lem:path-upper`!
    dsimp only [m]; rw [hm_eq]
    let k := offline S
    by_cases hk0 : k = 0
    · -- `offline S = 0` means `S` is collinear, so `#surround(S) = 0`!
      have hcol : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
        obtain ⟨K, _, hKcard, hKcol⟩ := exists_subset_card_offline S
        have hKe : K = ∅ := Finset.card_eq_zero.mp (hKcard.trans hk0)
        simpa [hKe] using hKcol
      have h0 : numSurroundingPolygons S = 0 := by
        rw [numSurroundingPolygons_eq]
        have : IsEmpty (SurroundingPolygon S) := ⟨fun P ↦ by
          obtain ⟨l, hl, _⟩ := P.exists_rep
          have hsimp_l := (isSurroundingPolygonSeq_iff.mp hl).1
          rcases isSimplePolygonSeq_iff.mp hsimp_l with ⟨hl_len, _, hl_mem, _, _⟩
          obtain ⟨x, hx⟩ := hsimp_l.toSimplePolygonList.nonempty_polygonInterior
          have hsub : polygonInterior l ⊆
              interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
            interior_maximal ((polygonInterior_subset_polygonFilledHull l).trans
              (polygonFilledHull_subset_convexHull
                (by intro h; simp [h] at hl_len) hl_mem))
              hsimp_l.toSimplePolygonList.isOpen_polygonInterior
          rw [interior_convexHull_eq_empty_of_collinear hcol] at hsub
          exact hsub hx⟩
        exact Nat.card_eq_zero.mpr (Or.inl this)
      dsimp only [k] at hk0; simp [h0, hk0]
    · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_le : k ≤ S.card := offline_le_card S
      have hS2 : 2 ≤ S.card := by
        by_contra hlt; push Not at hlt
        have hcol : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
          collinear_of_subsingleton (Finset.card_le_one.mp (by omega))
        have hle := offline_le_card_of_collinear (Finset.empty_subset S) (by simpa using hcol)
        simp at hle; omega
      have hk_rpos : (0 : ℝ) < k := by exact_mod_cast hk_pos
      have hratio_ge1 : (1 : ℝ) ≤ (S.card : ℝ) / (k : ℝ) :=
        (one_le_div hk_rpos).mpr (by exact_mod_cast hk_le)
      have hlog_nk_nn : 0 ≤ Real.log ((S.card : ℝ) / (k : ℝ)) := Real.log_nonneg hratio_ge1
      by_cases hnum0 : numSurroundingPolygons S = 0
      · rw [hnum0, Nat.cast_zero, Real.log_zero]
        exact mul_nonneg (lt_of_lt_of_le hC1_pos (le_max_left _ _)).le
          (mul_nonneg (Nat.cast_nonneg k) (by linarith))
      · have hnum_pos : (0 : ℝ) < (numSurroundingPolygons S : ℝ) :=
          by exact_mod_cast Nat.pos_of_ne_zero hnum0
        have hle_path : Real.log (numSurroundingPolygons S : ℝ) ≤
            Real.log (numNoncrossingPaths S : ℝ) :=
          Real.log_le_log hnum_pos
            (by exact_mod_cast numSurroundingPolygons_le_numNoncrossingPaths S)
        have hup := hC2 S hS2
        have hlog_n_le : Real.log (S.card : ℝ) ≤
            (k : ℝ) * (Real.log ((S.card : ℝ) / (k : ℝ)) + 1) := by
          have hsplit : Real.log (S.card : ℝ) = Real.log (k : ℝ) +
              Real.log ((S.card : ℝ) / (k : ℝ)) := by
            rw [← Real.log_mul hk_rpos.ne' (by positivity)]
            congr 1; field_simp [hk_rpos.ne']
          have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos hk_rpos
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith
        have hlog_cmp : Real.log ((S.card : ℝ) / ((k : ℝ) + 1)) ≤
            Real.log ((S.card : ℝ) / (k : ℝ)) :=
          Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_left (by positivity) hk_rpos (by linarith))
        have h2 : Real.log (numSurroundingPolygons S : ℝ) ≤
            2 * C2 * ((k : ℝ) * (Real.log ((S.card : ℝ) / (k : ℝ)) + 1)) := by
          have hkr_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hstep : Real.log (S.card : ℝ) +
              (k : ℝ) * (Real.log ((S.card : ℝ) / ((k : ℝ) + 1)) + 1) ≤
              2 * ((k : ℝ) * (Real.log ((S.card : ℝ) / (k : ℝ)) + 1)) := by
            have : (k : ℝ) * (Real.log ((S.card : ℝ) / ((k : ℝ) + 1)) + 1) ≤
                (k : ℝ) * (Real.log ((S.card : ℝ) / (k : ℝ)) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hkr_nn
            linarith
          nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (Nat.cast_nonneg k) (by linarith)))
  · -- `m = inhull S`: immediate from `lem:cycle-upper`!
    dsimp only [m]; rw [hm_eq]
    have h1 := hC1 S
    have hrhs_nn : 0 ≤ (inhull S : ℝ) * (Real.log ((S.card : ℝ) / (inhull S : ℝ)) + 1) := by
      by_cases hh0 : inhull S = 0
      · simp [hh0]
      · have hh_pos : 1 ≤ inhull S := Nat.pos_of_ne_zero hh0
        have h1' : (1 : ℝ) ≤ (S.card : ℝ) / (inhull S : ℝ) :=
          (one_le_div (by exact_mod_cast hh_pos)).mpr (by exact_mod_cast inhull_le_card S)
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.log_nonneg h1'])
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn)

end Papers.arxiv_2303_00147
