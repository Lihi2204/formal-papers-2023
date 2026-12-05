module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.TreePolygonSimple

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enclosing Simple Polygon Around a Noncrossing Geometric Tree (Lemma 3, `arXiv:2303.04350`)

This module proves **Lemma 3** (`\label{tree-polygon-lemma}`, `main.tex:446-449`, originally due to
Flores-Peñaloza et al.) and its stronger thickening variant `tree_enclosing_polygon_thickening`:

* `tree_enclosing_polygon_thickening`: for any finite noncrossing geometric tree `T` with a minimal
  segment partition `M` of `s ≥ 2` segments and total fork multiplicity `t`, and any `R > 0`, there
  exists a simple planar polygon of exact size `2 * s + t` whose open Jordan interior contains
  `T.pointSet` and whose closed Jordan region lies inside `closedThickening R T.pointSet`.
* `tree_polygon_lemma` (**Lemma 3**): for every `ε > 0`, there exists a simple polygon of size
  `2 * s + t` and area at most `ε` enclosing `T`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set MeasureTheory
open scoped EuclideanSpace Real

/-! ### Isometric Invariance of `filledHull` and Segment Partitions -/

section IsometricInvariance

private lemma connectedComponentIn_image_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (F : Set X) (x : X) :
    connectedComponentIn (h '' F) (h x) = h '' connectedComponentIn F x := by
  apply Subset.antisymm
  · intro y hy
    have hpre : IsPreconnected (h.symm '' connectedComponentIn (h '' F) (h x)) :=
      isPreconnected_connectedComponentIn.image _ h.symm.continuous.continuousOn
    have hsub : h.symm '' connectedComponentIn (h '' F) (h x) ⊆ F := by
      rintro _ ⟨z, hz, rfl⟩
      rcases connectedComponentIn_subset _ _ hz with ⟨w, hw, rfl⟩
      simpa using hw
    have hxmem : x ∈ h.symm '' connectedComponentIn (h '' F) (h x) :=
      ⟨h x, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩),
        h.symm_apply_apply x⟩
    have hyF : h.symm y ∈ connectedComponentIn F x :=
      hpre.subset_connectedComponentIn hxmem hsub ⟨y, hy, rfl⟩
    exact ⟨h.symm y, hyF, h.apply_symm_apply y⟩
  · have himg : IsPreconnected (h '' connectedComponentIn F x) :=
      isPreconnected_connectedComponentIn.image _ h.continuous.continuousOn
    rintro _ ⟨u, hu, rfl⟩
    have hxF : x ∈ F := connectedComponentIn_nonempty_iff.mp ⟨u, hu⟩
    exact himg.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hxF, rfl⟩
      (Set.image_mono (connectedComponentIn_subset F x)) ⟨u, hu, rfl⟩

/-- `TauCeti.filledHull` commutes with planar linear isometry equivalences. -/
theorem image_filledHull_linearIsometryEquiv
    (f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) :
    f '' TauCeti.filledHull K = TauCeti.filledHull (f '' K) := by
  let h := f.toHomeomorph
  have hcompl : h '' Kᶜ = (f '' K)ᶜ := by
    ext z; simp only [Set.mem_image, Set.mem_compl_iff, h]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩; exact hx (f.injective hyx ▸ hy)
    · intro hz; exact ⟨f.symm z, fun hm ↦ hz ⟨_, hm, f.apply_symm_apply z⟩, f.apply_symm_apply z⟩
  ext z; simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [TauCeti.mem_filledHull_iff] at hx ⊢
    change Bornology.IsBounded (connectedComponentIn (f '' K)ᶜ (h x))
    rw [← hcompl, connectedComponentIn_image_homeomorph h Kᶜ x]
    exact f.isometry.lipschitzWith.isBounded_image hx
  · intro hz
    refine ⟨f.symm z, ?_, f.apply_symm_apply z⟩
    rw [TauCeti.mem_filledHull_iff] at hz ⊢
    have hcomp_eq : connectedComponentIn Kᶜ (f.symm z) =
        f.symm '' connectedComponentIn (f '' K)ᶜ z := by
      have h1 := connectedComponentIn_image_homeomorph h Kᶜ (f.symm z)
      rw [hcompl, show h (f.symm z) = z from f.apply_symm_apply z] at h1
      rw [h1, Set.image_image]; simp [h]
    rw [hcomp_eq]
    exact f.symm.isometry.lipschitzWith.isBounded_image hz

/-- Segment partitions are invariant under planar rotation `rot2 θ`. -/
theorem isSegmentPartition_map_rot2 {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (θ : ℝ) :
    IsSegmentPartition (T.map (rot2 θ)) M ↔ IsSegmentPartition T M := by
  let haff := (rot2 θ).toAffineEquiv.toAffineMap
  have hinj := (rot2 θ).injective
  have hsym2 : ∀ e : Sym2 V, (T.map (rot2 θ)).sym2Segment e = (rot2 θ) '' T.sym2Segment e := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [GeometricTree.sym2Segment_mk, GeometricTree.map_pos]
      exact (image_segment ℝ haff (T.pos u) (T.pos v)).symm
  have hseg : ∀ u v : V,
      segment ℝ ((T.map (rot2 θ)).pos u) ((T.map (rot2 θ)).pos v) =
        (rot2 θ) '' segment ℝ (T.pos u) (T.pos v) := fun u v ↦ by
    simp only [GeometricTree.map_pos]
    exact (image_segment ℝ haff (T.pos u) (T.pos v)).symm
  have hop : ∀ u v : V,
      openSegment ℝ ((T.map (rot2 θ)).pos u) ((T.map (rot2 θ)).pos v) =
        (rot2 θ) '' openSegment ℝ (T.pos u) (T.pos v) := fun u v ↦ by
    simp only [GeometricTree.map_pos]
    exact (image_openSegment ℝ haff (T.pos u) (T.pos v)).symm
  simp only [isSegmentPartition_iff, GeometricTree.map_graph]
  refine and_congr (forall_congr' fun i ↦ and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl ?_))) (and_congr Iff.rfl (forall_congr' fun i ↦ forall_congr' fun j ↦
    imp_congr Iff.rfl ?_))
  · simp_rw [hsym2, hseg, ← Set.image_iUnion]
    exact ⟨fun h ↦ Set.image_injective.mpr hinj h, fun h ↦ congrArg (Set.image (rot2 θ)) h⟩
  · simp_rw [hop, ← Set.image_inter hinj]
    exact ⟨fun h ↦ Set.image_eq_empty.mp h, fun h ↦ by rw [h, Set.image_empty]⟩

/-- Minimal segment partitions are invariant under planar rotation `rot2 θ`. -/
theorem isMinimalSegmentPartition_map_rot2 {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (θ : ℝ) :
    IsMinimalSegmentPartition (T.map (rot2 θ)) M ↔ IsMinimalSegmentPartition T M := by
  simp only [isMinimalSegmentPartition_iff, isSegmentPartition_map_rot2]

/-- Total fork multiplicity is invariant under planar rotation `rot2 θ`. -/
theorem totalForkMultiplicity_map_rot2 {V : Type*} [Fintype V] {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hM : IsSegmentPartition T M) (θ : ℝ) :
    totalForkMultiplicity (T.map (rot2 θ)) M = totalForkMultiplicity T M := by
  let haff := (rot2 θ).toAffineEquiv.toAffineMap
  have hinj := (rot2 θ).injective
  have hM' : IsSegmentPartition (T.map (rot2 θ)) M := (isSegmentPartition_map_rot2 θ).mpr hM
  have hop : ∀ (v a b : V),
      (T.map (rot2 θ)).pos v ∈ openSegment ℝ ((T.map (rot2 θ)).pos a) ((T.map (rot2 θ)).pos b) ↔
        T.pos v ∈ openSegment ℝ (T.pos a) (T.pos b) := by
    intro v a b
    simp only [GeometricTree.map_pos]
    have h1 : openSegment ℝ (rot2 θ (T.pos a)) (rot2 θ (T.pos b)) =
        rot2 θ '' openSegment ℝ (T.pos a) (T.pos b) :=
      (image_openSegment ℝ haff (T.pos a) (T.pos b)).symm
    rw [h1]
    exact hinj.mem_set_image
  have hfork : ∀ v : V, IsFork (T.map (rot2 θ)) M v ↔ IsFork T M v := fun v ↦ by
    simp only [isFork_iff, hop]
  have hpos : ∀ i v, HasForkBranchPos (T.map (rot2 θ)) M i v ↔ HasForkBranchPos T M i v := by
    intro i v; simp only [hasForkBranchPos_iff, GeometricTree.map_pos, orient2_rot2]
  have hneg : ∀ i v, HasForkBranchNeg (T.map (rot2 θ)) M i v ↔ HasForkBranchNeg T M i v := by
    intro i v; simp only [hasForkBranchNeg_iff, GeometricTree.map_pos, orient2_rot2]
  simp only [totalForkMultiplicity_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  classical
  by_cases hf : IsFork T M v
  · rcases (isFork_iff T M v).mp hf with ⟨i, hi_in, hbr⟩
    have hi_in' := (hop v (M i).startV (M i).endV).mpr hi_in
    by_cases h2 : HasForkBranchPos T M i v ∧ HasForkBranchNeg T M i v
    · rw [forkMultiplicity_eq_two hM' hi_in' ((hpos i v).mpr h2.1) ((hneg i v).mpr h2.2),
        forkMultiplicity_eq_two hM hi_in h2.1 h2.2]
    · have h2' : ¬ (HasForkBranchPos (T.map (rot2 θ)) M i v ∧
          HasForkBranchNeg (T.map (rot2 θ)) M i v) :=
        fun h ↦ h2 ⟨(hpos i v).mp h.1, (hneg i v).mp h.2⟩
      rw [forkMultiplicity_eq_one hM' hi_in' hbr h2', forkMultiplicity_eq_one hM hi_in hbr h2]
  · have hf' : ¬ IsFork (T.map (rot2 θ)) M v := fun h ↦ hf ((hfork v).mp h)
    rw [forkMultiplicity_eq_zero hf', forkMultiplicity_eq_zero hf]

end IsometricInvariance

/-! ### Enclosure of `T.pointSet` and Proof of Lemma 3 -/

section EnclosureAndMain

/-- Helper: every dart entering the unique rightmost vertex `G.v₀` is a corner dart. -/
private lemma isCornerDart_at_rightmost {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} {CT : CornerTour T m} (G : TreeGeomConsts T CT)
    (hnc : T.IsNoncrossing) {d : TreeDart T} (hd : d.1.2 = G.v₀) :
    IsCornerDart T d := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  rw [isCornerDart_iff, isStraightCorner_iff, hd]
  intro hEq
  have h1 : (unitDir (T.pos G.v₀) (T.pos (nextDart T d).1.2)) 0 < 0 := by
    have hadj : T.graph.Adj G.v₀ (nextDart T d).1.2 := by
      have h := (nextDart T d).2; rwa [nextDart_src, hd] at h
    linarith [G.hx_slope_le _ hadj, G.hx_slope]
  have h2 : (unitDir (T.pos G.v₀) (T.pos d.1.1)) 0 < 0 := by
    have hadj : T.graph.Adj G.v₀ d.1.1 := hd ▸ d.2.symm
    linarith [G.hx_slope_le _ hadj, G.hx_slope]
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
  simp only [PiLp.neg_apply] at h0
  linarith

/-- Lower bound on the `x`-displacement of an offset polygon corner at a rightmost leaf vertex. -/
theorem leaf_rightmost_x_lb {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R)
    {i₀ : Fin m} (hvi₀ : CT.vert i₀ = G.v₀) (hleaf0 : IsLeafVertex T G.v₀) :
    3 * P.δ * G.x_slope / 4 ≤ (offsetPoly CT P i₀) 0 - (T.pos G.v₀) 0 := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hpoly := offsetPoly_of_isLeaf CT P (hvi₀.symm ▸ hleaf0)
  dsimp only at hpoly
  set d_in := unitDir (T.pos (CT.vert i₀)) (T.pos (CT.dart i₀).1.1)
  have hdin_x : G.x_slope ≤ -d_in 0 := by
    have hadj : T.graph.Adj G.v₀ (CT.dart i₀).1.1 := hvi₀ ▸ (CT.dart i₀).2.symm
    simpa only [d_in, hvi₀] using G.hx_slope_le _ hadj
  have hdin_n : ‖d_in‖ = 1 := norm_unitDir (fun h ↦ (CT.dart i₀).2.ne' (hnc_raw.2.1 h))
  have hrot_x : |(rot90 d_in) 0| ≤ 1 := by
    calc |(rot90 d_in) 0| ≤ ‖rot90 d_in‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (rot90 d_in) (0 : Fin 2)
      _ = 1 := by rw [norm_rot90, hdin_n]
  rw [hpoly]
  change 3 * P.δ * G.x_slope / 4 ≤ (if IsLeafToLeafChain CT i₀ then
      T.pos (CT.vert i₀) + P.δ • (-d_in) + P.η • (-rot90 d_in)
    else if IsLeafToLeafChain CT ((finRotate m).symm i₀) then
      T.pos (CT.vert i₀) + P.δ • (-d_in) + P.η • (rot90 d_in)
    else T.pos (CT.vert i₀) + P.δ • (-d_in)) 0 - (T.pos G.v₀) 0
  split_ifs
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, hvi₀]
    nlinarith [P.hη_slope, P.hη_pos, P.hδ_pos, G.hx_slope, hdin_x, (abs_le.mp hrot_x).2]
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, hvi₀]
    nlinarith [P.hη_slope, P.hη_pos, P.hδ_pos, G.hx_slope, hdin_x, (abs_le.mp hrot_x).1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, hvi₀]
    nlinarith [P.hδ_pos, G.hx_slope, hdin_x]

private lemma offsetPoly_x_dist_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R) (j : Fin m) :
    (T.pos G.v₀) 0 - (offsetPoly CT P j) 0 ≤ G.D_max + 2 * P.δ := by
  have h1 : (T.pos G.v₀) 0 - (T.pos (CT.vert j)) 0 ≤ G.D_max := by
    have hle : |(T.pos G.v₀) 0 - (T.pos (CT.vert j)) 0| ≤ ‖T.pos G.v₀ - T.pos (CT.vert j)‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le (T.pos G.v₀ - T.pos (CT.vert j)) (0 : Fin 2)
    linarith [(abs_le.mp hle).2, G.hD G.v₀ (CT.vert j)]
  have h2 : |(offsetPoly CT P j) 0 - (T.pos (CT.vert j)) 0| ≤ 2 * P.δ := by
    have hle : |(offsetPoly CT P j - T.pos (CT.vert j)) 0| ≤
        ‖offsetPoly CT P j - T.pos (CT.vert j)‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (offsetPoly CT P j - T.pos (CT.vert j)) (0 : Fin 2)
    simp only [PiLp.sub_apply] at hle
    linarith [offsetPoly_vert_dist_lt_two_delta CT hnc P j]
  linarith [(abs_le.mp h2).1]

/-- Unique rightmost-crossing corner `i₀` of `offsetPoly CT P`: `(offsetPoly CT P i₀) 0 > p₀ 0`
while every other corner `j ≠ i₀` satisfies `(offsetPoly CT P j) 0 < p₀ 0`. -/
theorem exists_unique_right_corner {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R)
    (hcard2 : 2 ≤ Fintype.card V) :
    ∃ i₀ : Fin m, CT.vert i₀ = G.v₀ ∧
      (T.pos G.v₀) 0 < (offsetPoly CT P i₀) 0 ∧
      ∀ j : Fin m, j ≠ i₀ → (offsetPoly CT P j) 0 < (T.pos G.v₀) 0 := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set p₀ := T.pos G.v₀
  -- Every corner NOT at `G.v₀` has `x < p₀ 0`:
  have hother_v : ∀ j : Fin m, CT.vert j ≠ G.v₀ → (offsetPoly CT P j) 0 < p₀ 0 := by
    intro j hj
    have hgap := G.hx_gap (CT.vert j) hj
    have hdist := offsetPoly_vert_dist_lt_two_delta CT hnc P j
    have hcoord : |(offsetPoly CT P j - T.pos (CT.vert j)) 0| ≤
        ‖offsetPoly CT P j - T.pos (CT.vert j)‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (offsetPoly CT P j - T.pos (CT.vert j)) (0 : Fin 2)
    simp only [PiLp.sub_apply] at hcoord
    linarith [(abs_le.mp hcoord).2, P.hδ_gapx, P.hδ_pos]
  -- Every vertex in a connected tree with `≥ 2` vertices has at least one neighbor:
  have ⟨w_ex, hw_adj⟩ : ∃ w : V, T.graph.Adj G.v₀ w := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    by_cases hva : G.v₀ = a
    · cases p : (hnc_raw.1.connected G.v₀ b).some with
      | nil => exact (hab hva.symm).elim
      | cons h1 _ => exact ⟨_, h1⟩
    · cases p : (hnc_raw.1.connected G.v₀ a).some with
      | nil => exact (hva rfl).elim
      | cons h1 _ => exact ⟨_, h1⟩
  by_cases hleaf0 : IsLeafVertex T G.v₀
  · -- Leaf `G.v₀`: unique incoming dart `⟨(w_ex, G.v₀), hw_adj.symm⟩`, hence unique corner `i₀`!
    let d₀ : TreeDart T := ⟨(w_ex, G.v₀), hw_adj.symm⟩
    have hd₀_cor : IsCornerDart T d₀ := isCornerDart_at_rightmost G hnc rfl
    obtain ⟨i₀, hi₀⟩ := CT.dart_surj_corner d₀ hd₀_cor
    have hvi₀ : CT.vert i₀ = G.v₀ := congrArg (fun d : TreeDart T ↦ d.1.2) hi₀
    refine ⟨i₀, hvi₀, ?_, ?_⟩
    · -- `(offsetPoly CT P i₀) 0 > p₀ 0` via `P.hη_slope`:
      have hlb := leaf_rightmost_x_lb CT hnc P hvi₀ hleaf0
      have hpos : 0 < P.δ * G.x_slope := mul_pos P.hδ_pos G.hx_slope
      linarith
    · intro j hj
      by_cases hvj : CT.vert j = G.v₀
      · exfalso
        obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T G.v₀).mp hleaf0
        have h1 : (CT.dart j).1.1 = (CT.dart i₀).1.1 :=
          (huniq _ (hvj ▸ (CT.dart j).2.symm)).trans (huniq _ (hvi₀ ▸ (CT.dart i₀).2.symm)).symm
        exact hj (CT.dart_injective (Subtype.ext (Prod.ext h1 (hvj.trans hvi₀.symm))))
      · exact hother_v j hvj
  · -- Non-leaf `G.v₀`: find unique neighbor `u_in` straddling angle `0`:
    let nbrs : Finset V := Finset.univ.filter (T.graph.Adj G.v₀)
    have hnbrs_ne : nbrs.Nonempty := ⟨w_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj⟩⟩
    have hdir_ne0 : ∀ u ∈ nbrs, dirAngle p₀ (T.pos u) ≠ 0 := by
      intro u hu h0
      have hadj : T.graph.Adj G.v₀ u := (Finset.mem_filter.mp hu).2
      have hne : p₀ ≠ T.pos u := fun h ↦ hadj.ne (hnc_raw.2.1 h)
      have harg : Complex.arg (planeToComplex (unitDir p₀ (T.pos u))) = 0 := by
        rw [← dirAngle_eq_arg_unitDir hne, h0]
      have hre_nn : 0 ≤ (unitDir p₀ (T.pos u)) 0 := by
        have hnn := (Complex.arg_eq_zero_iff.mp harg).1
        simpa using hnn
      have hneg : G.x_slope ≤ -(unitDir p₀ (T.pos u)) 0 := G.hx_slope_le u hadj
      linarith [G.hx_slope]
    have ⟨u_in, hu_adj, hccw_in⟩ : ∃ u : V, T.graph.Adj G.v₀ u ∧
        IsCCWBetween (dirAngle p₀ (T.pos u)) (dirAngle p₀ (T.pos (ccwNext T G.v₀ u))) 0 := by
      let negN := nbrs.filter (fun u ↦ dirAngle p₀ (T.pos u) < 0)
      let posN := nbrs.filter (fun u ↦ 0 < dirAngle p₀ (T.pos u))
      by_cases hboth : negN.Nonempty ∧ posN.Nonempty
      · obtain ⟨u, hu, humax⟩ :=
        Finset.exists_max_image negN (fun w ↦ dirAngle p₀ (T.pos w)) hboth.1
        have hu_nbr : u ∈ nbrs := (Finset.mem_filter.mp hu).1
        have hu_adj : T.graph.Adj G.v₀ u := (Finset.mem_filter.mp hu_nbr).2
        have hu_neg : dirAngle p₀ (T.pos u) < 0 := (Finset.mem_filter.mp hu).2
        set w := ccwNext T G.v₀ u
        have hw_adj : T.graph.Adj G.v₀ w := ccwNext_adj T hu_adj
        have hspec := (ccwNext_eq_iff hnc hu_adj hw_adj).mp rfl
        rcases hspec with ⟨hall, _⟩ | ⟨hne_uw, hno⟩
        · exact (hleaf0 ((isLeafVertex_iff T G.v₀).mpr ⟨u, hu_adj, hall⟩)).elim
        · have hw_pos : 0 < dirAngle p₀ (T.pos w) := by
            by_contra hle; push Not at hle
            have hw_neg : dirAngle p₀ (T.pos w) < 0 :=
              lt_of_le_of_ne hle (hdir_ne0 w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj⟩))
            have hw_le_u : dirAngle p₀ (T.pos w) ≤ dirAngle p₀ (T.pos u) :=
              humax w (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj⟩,
                hw_neg⟩)
            have hw_lt_u : dirAngle p₀ (T.pos w) < dirAngle p₀ (T.pos u) :=
              lt_of_le_of_ne hw_le_u (fun h ↦ hne_uw (noncrossing_dirAngle_inj hnc hw_adj hu_adj h))
            obtain ⟨up, hup⟩ := hboth.2
            have hup_adj : T.graph.Adj G.v₀ up :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hup).1).2
            have hup_pos : 0 < dirAngle p₀ (T.pos up) := (Finset.mem_filter.mp hup).2
            exact hno up hup_adj ((isCCWBetween_iff ..).mpr (Or.inr ⟨hw_lt_u,
              Or.inl (by linarith)⟩))
          exact ⟨u, hu_adj, (isCCWBetween_iff ..).mpr (Or.inl ⟨by linarith, hu_neg, hw_pos⟩)⟩
      · -- All neighbors have the SAME sign of `dirAngle`: take max `dirAngle` in `nbrs`!
        obtain ⟨u, hu, humax⟩ :=
          Finset.exists_max_image nbrs (fun w ↦ dirAngle p₀ (T.pos w)) hnbrs_ne
        have hu_adj : T.graph.Adj G.v₀ u := (Finset.mem_filter.mp hu).2
        set w := ccwNext T G.v₀ u
        have hw_adj : T.graph.Adj G.v₀ w := ccwNext_adj T hu_adj
        have hspec := (ccwNext_eq_iff hnc hu_adj hw_adj).mp rfl
        rcases hspec with ⟨hall, _⟩ | ⟨hne_uw, _⟩
        · exact (hleaf0 ((isLeafVertex_iff T G.v₀).mpr ⟨u, hu_adj, hall⟩)).elim
        · have hw_le : dirAngle p₀ (T.pos w) ≤ dirAngle p₀ (T.pos u) :=
            humax w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj⟩)
          have hw_lt : dirAngle p₀ (T.pos w) < dirAngle p₀ (T.pos u) :=
            lt_of_le_of_ne hw_le (fun h ↦ hne_uw (noncrossing_dirAngle_inj hnc hw_adj hu_adj h))
          rw [not_and_or, Finset.not_nonempty_iff_eq_empty,
            Finset.not_nonempty_iff_eq_empty] at hboth
          rcases hboth with hno_neg | hno_pos
          · have hw_pos : 0 < dirAngle p₀ (T.pos w) := by
              rcases lt_or_gt_of_ne (hdir_ne0 w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj⟩))
                with hlt | hgt
              · exfalso
                have : w ∈ negN := Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj⟩, hlt⟩
                rw [hno_neg] at this; simp at this
              · exact hgt
            exact ⟨u, hu_adj, (isCCWBetween_iff ..).mpr (Or.inr ⟨hw_lt, Or.inr hw_pos⟩)⟩
          · have hu_neg : dirAngle p₀ (T.pos u) < 0 := by
              rcases lt_or_gt_of_ne (hdir_ne0 u hu) with hlt | hgt
              · exact hlt
              · exfalso
                have : u ∈ posN := Finset.mem_filter.mpr ⟨hu, hgt⟩
                rw [hno_pos] at this; simp at this
            exact ⟨u, hu_adj, (isCCWBetween_iff ..).mpr (Or.inr ⟨hw_lt, Or.inl hu_neg⟩)⟩
    let d₀ : TreeDart T := ⟨(u_in, G.v₀), hu_adj.symm⟩
    obtain ⟨i₀, hi₀⟩ := CT.dart_surj_corner d₀ (isCornerDart_at_rightmost G hnc rfl)
    have hvi₀ : CT.vert i₀ = G.v₀ := congrArg (fun d : TreeDart T ↦ d.1.2) hi₀
    have hsign_at_v₀ : ∀ (j : Fin m), CT.vert j = G.v₀ →
        (0 < (offsetPoly CT P j) 0 - p₀ 0 ↔
          IsCCWBetween (dirAngle p₀ (T.pos (CT.dart j).1.1))
            (dirAngle p₀ (T.pos (nextDart T (CT.dart j)).1.2)) 0) ∧
        ((offsetPoly CT P j) 0 - p₀ 0 < 0 ↔
          ¬ IsCCWBetween (dirAngle p₀ (T.pos (CT.dart j).1.1))
            (dirAngle p₀ (T.pos (nextDart T (CT.dart j)).1.2)) 0) := by
      intro j hvj
      have hdvj : (CT.dart j).1.2 = G.v₀ := hvj
      have hpoly := offsetPoly_of_not_isLeaf CT P (hvj.symm ▸ hleaf0)
      have hsub_x : (offsetPoly CT P j) 0 - p₀ 0 =
          (miterVec (unitDir p₀ (T.pos (CT.dart j).1.1))
            (unitDir p₀ (T.pos (nextDart T (CT.dart j)).1.2)) P.ε) 0 := by
        rw [hpoly]; simp only [PiLp.add_apply, hvj, CornerTour.chainDir_eq]; ring
      rw [hsub_x]
      have hadj1 : T.graph.Adj G.v₀ (CT.dart j).1.1 := hdvj ▸ (CT.dart j).2.symm
      have hadj2 : T.graph.Adj G.v₀ (nextDart T (CT.dart j)).1.2 := by
        have h := (nextDart T (CT.dart j)).2; rwa [nextDart_src, hdvj] at h
      have hne1 : p₀ ≠ T.pos (CT.dart j).1.1 := fun h ↦ hadj1.ne (hnc_raw.2.1 h)
      have hne2 : p₀ ≠ T.pos (nextDart T (CT.dart j)).1.2 := fun h ↦ hadj2.ne (hnc_raw.2.1 h)
      have hdst_ne : (CT.dart j).1.1 ≠ (nextDart T (CT.dart j)).1.2 := fun hEq ↦ by
        have hccw : ccwNext T (CT.dart j).1.2 (CT.dart j).1.1 = (CT.dart j).1.1 := by
          rw [← nextDart_dst T (CT.dart j), ← hEq]
        exact hleaf0 (hdvj ▸ (ccwNext_eq_self_iff_isLeaf hnc).mp hccw)
      have hdir_ne : unitDir p₀ (T.pos (CT.dart j).1.1) ≠
          unitDir p₀ (T.pos (nextDart T (CT.dart j)).1.2) := fun h ↦
        hdst_ne (noncrossing_dirAngle_inj hnc hadj1 hadj2
          ((unitDir_eq_iff_dirAngle_eq hne1 hne2).mp h))
      have h1x : (unitDir p₀ (T.pos (CT.dart j).1.1)) 0 < 0 := by
        linarith [G.hx_slope_le _ hadj1, G.hx_slope]
      have h2x : (unitDir p₀ (T.pos (nextDart T (CT.dart j)).1.2)) 0 < 0 := by
        linarith [G.hx_slope_le _ hadj2, G.hx_slope]
      have hiff := miterVec_zero_pos_iff_ccw_east (norm_unitDir hne1) (norm_unitDir hne2)
        hdir_ne h1x h2x P.hε_pos
      rwa [← dirAngle_eq_arg_unitDir hne1, ← dirAngle_eq_arg_unitDir hne2] at hiff
    refine ⟨i₀, hvi₀, ?_, ?_⟩
    · have h1 := (hsign_at_v₀ i₀ hvi₀).1
      have hdst : (nextDart T (CT.dart i₀)).1.2 = ccwNext T G.v₀ u_in := by
        rw [hi₀, nextDart_dst]
      have hsrc : (CT.dart i₀).1.1 = u_in := congrArg (fun d : TreeDart T ↦ d.1.1) hi₀
      rw [hsrc, hdst] at h1
      linarith [h1.mpr hccw_in]
    · intro j hj
      by_cases hvj : CT.vert j = G.v₀
      · have hdvj : (CT.dart j).1.2 = G.v₀ := hvj
        have h2 := (hsign_at_v₀ j hvj).2
        have hnot_ccw : ¬ IsCCWBetween (dirAngle p₀ (T.pos (CT.dart j).1.1))
            (dirAngle p₀ (T.pos (nextDart T (CT.dart j)).1.2)) 0 := by
          intro hccw_j
          have hsrc_ne : (CT.dart j).1.1 ≠ u_in := fun hEq ↦
            hj (CT.dart_injective (hi₀.symm ▸ Subtype.ext (Prod.ext hEq hdvj)))
          have hadj_j : T.graph.Adj G.v₀ (CT.dart j).1.1 := hdvj ▸ (CT.dart j).2.symm
          have hdst_j : (nextDart T (CT.dart j)).1.2 = ccwNext T G.v₀ (CT.dart j).1.1 := by
            rw [nextDart_dst, hdvj]
          rw [hdst_j] at hccw_j
          -- Point `p₀ + mkPt 1 0` lies in BOTH open wedges around `p₀`, contradicting disjointness!
          let zE : EuclideanSpace ℝ (Fin 2) := p₀ + mkPt 1 0
          have hzE_ang : dirAngle p₀ zE = 0 := by
            have hne : p₀ ≠ zE := fun h ↦ by
              have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
              simp [zE] at h0
            have hu : unitDir p₀ zE = mkPt 1 0 := by
              rw [unitDir_eq, show zE - p₀ = mkPt 1 0 by dsimp only [zE]; abel]
              have hn : ‖mkPt 1 0‖ = 1 := by
                have hsq : ‖mkPt 1 0‖ ^ 2 = 1 := by
                  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
                nlinarith [norm_nonneg (mkPt 1 0)]
              rw [hn, inv_one, one_smul]
            rw [dirAngle_eq_arg_unitDir hne, hu]
            exact Complex.arg_eq_zero_iff.mpr ⟨by simp, by simp⟩
          have hzE_ne : zE ≠ p₀ := fun h ↦ by
            have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
            simp [zE] at h0
          have hm1 : zE ∈ OpenWedge p₀ (unitDir p₀ (T.pos (CT.dart j).1.1))
              (unitDir p₀ (T.pos (ccwNext T G.v₀ (CT.dart j).1.1))) := by
            rw [mem_openWedge_iff, ← dirAngle_eq_arg_unitDir (fun h ↦ hadj_j.ne (hnc_raw.2.1 h)),
              ← dirAngle_eq_arg_unitDir (fun h ↦ (ccwNext_adj T hadj_j).ne (hnc_raw.2.1 h)),
              hzE_ang]
            exact ⟨hzE_ne, hccw_j⟩
          have hm2 : zE ∈ OpenWedge p₀ (unitDir p₀ (T.pos u_in))
              (unitDir p₀ (T.pos (ccwNext T G.v₀ u_in))) := by
            rw [mem_openWedge_iff, ← dirAngle_eq_arg_unitDir (fun h ↦ hu_adj.ne (hnc_raw.2.1 h)),
              ← dirAngle_eq_arg_unitDir (fun h ↦ (ccwNext_adj T hu_adj).ne (hnc_raw.2.1 h)),
              hzE_ang]
            exact ⟨hzE_ne, hccw_in⟩
          exact Set.disjoint_left.mp (openWedge_disjoint_of_ccwNext hnc hadj_j hu_adj hsrc_ne)
            hm1 hm2
        linarith [h2.mpr hnot_ccw]
      · exact hother_v j hvj

/-- Iterating `finRotate m` adds `k` modulo `m` on `Fin.val`. -/
theorem finRotate_iterate_val {m : ℕ} (x : Fin m) (k : ℕ) :
    ((finRotate m)^[k] x).1 = (x.1 + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases m with
    | zero => exact x.elim0
    | succ m' =>
      rw [coe_finRotate]
      split_ifs with hlast
      · have h2 : (x.1 + k) % (m' + 1) = m' := ih.symm.trans (congrArg Fin.val hlast)
        have h3 : (x.1 + (k + 1)) % (m' + 1) = 0 := by
          rw [← add_assoc, Nat.add_mod, h2]; simp
        exact h3.symm
      · have hne : ((finRotate (m' + 1))^[k] x).1 ≠ m' := fun h ↦ hlast (Fin.ext h)
        have hlt : ((finRotate (m' + 1))^[k] x).1 + 1 < m' + 1 := by
          have := ((finRotate (m' + 1))^[k] x).2; omega
        have hlt' : (x.1 + k) % (m' + 1) + 1 < m' + 1 := ih ▸ hlt
        rw [ih, ← Nat.mod_eq_of_lt hlt', Nat.mod_add_mod, add_assoc]

/-- `offsetPoly CT P` encloses `T.pointSet` in its open Jordan interior. -/
private lemma offsetPoly_encloses_tree {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R) :
    T.pointSet ⊆ polygonInterior (offsetPoly CT P) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set poly := offsetPoly CT P
  have hdisj : Disjoint T.pointSet (poly.boundary ℝ) :=
    offsetPoly_disjoint_tree CT hnc hmin hs P
  have hM_part := ((isMinimalSegmentPartition_iff T M).mp hmin).1
  have hm_pos : 0 < m := by
    obtain ⟨e, he⟩ := ((isSegmentPartition_iff T M).mp hM_part).1 ⟨0, by omega⟩ |>.2.2.1
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.graph.Adj u v := (SimpleGraph.mem_edgeSet ..).mp
        ((((isSegmentPartition_iff T M).mp hM_part).1 ⟨0, by omega⟩).2.1 he)
      obtain ⟨p, _, _⟩ := CT.dart_mem_unique_chain ⟨(u, v), huv⟩
      exact Fin.pos p.1
  have hcard2 : 2 ≤ Fintype.card V := by
    let i_any : Fin m := ⟨0, hm_pos⟩
    have hne := (CT.chain_endpoints_dir hnc i_any).1
    have hsub : ({CT.vert i_any, CT.vert (finRotate m i_any)} : Finset V) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h ↦ hne (congrArg T.pos h)), Finset.card_univ] at hc; exact hc
  obtain ⟨i₀, hvi₀, hi₀_gt, hother_lt⟩ := exists_unique_right_corner CT hnc P hcard2
  have hdvi₀ : (CT.dart i₀).1.2 = G.v₀ := hvi₀
  set p₀ := T.pos G.v₀
  set i_prev := (finRotate m).symm i₀
  set i_next := finRotate m i₀
  have hprev_ne : i_prev ≠ i₀ := fun h ↦ by
    have h1 : finRotate m i_prev = i₀ := Equiv.apply_symm_apply _ _
    rw [h] at h1
    exact (CT.chain_endpoints_dir hnc i₀).1 (by rw [h1])
  have hnext_ne : i_next ≠ i₀ := fun h ↦
    (CT.chain_endpoints_dir hnc i₀).1 (congrArg (fun k ↦ T.pos (CT.vert k)) h.symm)
  have hx_prev : (poly i_prev) 0 < p₀ 0 := hother_lt i_prev hprev_ne
  have hx_next : (poly i_next) 0 < p₀ 0 := hother_lt i_next hnext_ne
  -- Compute unique crossings `q₁` on edge `i_prev` and `q₂` on edge `i₀` with `x = p₀ 0`:
  let t₁ : ℝ := (p₀ 0 - (poly i_prev) 0) / ((poly i₀) 0 - (poly i_prev) 0)
  have ht₁_0 : 0 < t₁ := div_pos (by linarith) (by linarith)
  have ht₁_1 : t₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let q₁ : EuclideanSpace ℝ (Fin 2) := (1 - t₁) • poly i_prev + t₁ • poly i₀
  have hq₁_x : q₁ 0 = p₀ 0 := by
    simp only [q₁, t₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hne : (poly i₀) 0 - (poly i_prev) 0 ≠ 0 := by linarith
    field_simp [hne]; ring
  have hq₁_edge : q₁ ∈ poly.edgeSet ℝ i_prev := by
    rw [Polygon.edgeSet, affineSegment_eq_segment,
      show finRotate m i_prev = i₀ from Equiv.apply_symm_apply _ _]
    exact ⟨1 - t₁, t₁, by linarith, ht₁_0.le, by ring, rfl⟩
  let t₂ : ℝ := ((poly i₀) 0 - p₀ 0) / ((poly i₀) 0 - (poly i_next) 0)
  have ht₂_0 : 0 < t₂ := div_pos (by linarith) (by linarith)
  have ht₂_1 : t₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let q₂ : EuclideanSpace ℝ (Fin 2) := (1 - t₂) • poly i₀ + t₂ • poly i_next
  have hq₂_x : q₂ 0 = p₀ 0 := by
    simp only [q₂, t₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hne : (poly i₀) 0 - (poly i_next) 0 ≠ 0 := by linarith
    field_simp [hne]; ring
  have hq₂_edge : q₂ ∈ poly.edgeSet ℝ i₀ := by
    rw [Polygon.edgeSet, affineSegment_eq_segment]
    exact ⟨1 - t₂, t₂, by linarith, ht₂_0.le, by ring, rfl⟩
  -- Check `q₁ 1 < p₀ 1` and `p₀ 1 < q₂ 1`!
  have hq₁_y : q₁ 1 < p₀ 1 := by
    set u_p := CT.chainDir i_prev
    set n_p := CT.rightNormal i_prev
    have hup_eq : u_p = -unitDir p₀ (T.pos (CT.dart i₀).1.1) := by
      have h1 := CT.chainDart_unitDir i_prev (CT.chainLen_pos i_prev) le_rfl
      rw [CornerTour.chainDart_eq, CT.chain_end i_prev, Equiv.apply_symm_apply] at h1
      rw [show u_p = CT.chainDir i_prev from rfl, ← h1, hdvi₀, unitDir_symm]
    have hnp_1 : n_p 1 < 0 := by
      have hadj : T.graph.Adj G.v₀ (CT.dart i₀).1.1 := hdvi₀ ▸ (CT.dart i₀).2.symm
      have h1 : n_p 1 = -u_p 0 := by
        change (-rot90 u_p) 1 = -u_p 0; rw [PiLp.neg_apply, rot90_one]
      rw [h1, hup_eq, PiLp.neg_apply, neg_neg]
      linarith [G.hx_slope_le _ hadj, G.hx_slope]
    have hinner_eq : inner ℝ (q₁ - p₀) n_p = (q₁ 1 - p₀ 1) * n_p 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [hq₁_x]; ring
    -- Show `0 < inner (q₁ - p₀) n_p`:
    have hpos_inner : 0 < inner ℝ (q₁ - p₀) n_p := by
      have hshift_pt : ∀ w : EuclideanSpace ℝ (Fin 2),
          inner ℝ (w - p₀) n_p = inner ℝ (w - T.pos (CT.vert i_prev)) n_p := by
        intro w
        have hba : p₀ - T.pos (CT.vert i_prev) = ‖p₀ - T.pos (CT.vert i_prev)‖ • u_p := by
          have h := (CT.chain_endpoints_dir hnc i_prev).2
          rw [Equiv.apply_symm_apply, hvi₀] at h
          rw [show u_p = CT.chainDir i_prev from rfl, ← h, ← sub_eq_norm_smul_unitDir]
        have hun : inner ℝ u_p n_p = 0 := by
          rw [show n_p = -rot90 u_p from rfl, inner_neg_right, inner_self_rot90, neg_zero]
        have : w - T.pos (CT.vert i_prev) = (w - p₀) + (p₀ - T.pos (CT.vert i_prev)) := by abel
        rw [this, inner_add_left, hba, real_inner_smul_left, hun, mul_zero, add_zero]
      by_cases hleaf0 : IsLeafVertex T G.v₀
      · -- Leaf `G.v₀`: compute directly via `q₁ = (1 - t₁) • poly i_prev + t₁ • poly i₀`!
        have hcomb : q₁ - p₀ = (1 - t₁) • (poly i_prev - p₀) + t₁ • (poly i₀ - p₀) := by
          dsimp only [q₁]; module
        rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hcp := offsetPoly_chain_endpoints_coords CT hnc hmin hs P i_prev
        rw [hshift_pt (poly i_prev), hshift_pt (poly i₀)]
        by_cases hL2L : IsLeafToLeafChain CT i_prev
        · have hL2L_raw := (isLeafToLeafChain_iff CT i_prev).mp hL2L
          have hc0 := hcp.1; simp only [hL2L_raw.1, hL2L, ↓reduceIte] at hc0
          have hc1 := hcp.2; rw [Equiv.apply_symm_apply] at hc1
          simp only [hvi₀, hleaf0, hL2L, ↓reduceIte] at hc1
          rw [hc0.2, hc1.2]; linarith [P.hη_pos]
        · have hnot_lp : ¬ IsLeafVertex T (CT.vert i_prev) := fun h ↦
            hL2L ((isLeafToLeafChain_iff CT i_prev).mpr
              ⟨h, by rw [Equiv.apply_symm_apply, hvi₀]; exact hleaf0⟩)
          have hc0 := hcp.1; simp only [hnot_lp, ↓reduceIte] at hc0
          have hc1 := hcp.2; rw [Equiv.apply_symm_apply] at hc1
          simp only [hvi₀, hleaf0, hL2L, ↓reduceIte] at hc1
          have hh1_ge : -P.η ≤ inner ℝ (poly i₀ - T.pos (CT.vert i_prev)) n_p := by
            split_ifs at hc1 with h
            · linarith [hc1.2]
            · linarith [hc1.2, P.hη_pos]
          rw [hc0.2]
          have hdx_hi : 3 * P.δ * G.x_slope / 4 ≤ (poly i₀) 0 - p₀ 0 :=
            leaf_rightmost_x_lb CT hnc P hvi₀ hleaf0
          have hdx_lo : p₀ 0 - (poly i_prev) 0 ≤ G.D_max + 2 * P.δ :=
            offsetPoly_x_dist_le CT hnc P i_prev
          have hden_pos : 0 < (poly i₀) 0 - (poly i_prev) 0 := by linarith
          have h1mt : 1 - t₁ = ((poly i₀) 0 - p₀ 0) / ((poly i₀) 0 - (poly i_prev) 0) := by
            dsimp only [t₁]; field_simp [hden_pos.ne']; ring
          have hnum : (p₀ 0 - (poly i_prev) 0) * P.η < ((poly i₀) 0 - p₀ 0) * P.ε := by
            have hL : (p₀ 0 - (poly i_prev) 0) * P.η ≤ 2 * (G.D_max + P.δ) * P.η :=
              mul_le_mul_of_nonneg_right (by linarith only [hdx_lo, G.hD_max, P.hδ_pos]) P.hη_pos.le
            have hR' : 2 * (G.D_max + P.δ) * P.η ≤ P.ε * P.δ * G.x_slope / 4 := by
              linarith only [P.hη_encl]
            have hR2 : 3 * P.ε * P.δ * G.x_slope / 4 ≤ ((poly i₀) 0 - p₀ 0) * P.ε := by
              have h := mul_le_mul_of_nonneg_right hdx_hi P.hε_pos.le
              linarith only [h]
            have hpos_prod : 0 < P.ε * P.δ * G.x_slope :=
              mul_pos (mul_pos P.hε_pos P.hδ_pos) G.hx_slope
            linarith only [hL, hR', hR2, hpos_prod]
          have hgt : t₁ * P.η < (1 - t₁) * P.ε := by
            rw [h1mt]; dsimp only [t₁]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hden_pos]
            exact hnum
          have hterm : -(t₁ * P.η) ≤ t₁ * inner ℝ (poly i₀ - T.pos (CT.vert i_prev)) n_p := by
            have h := mul_le_mul_of_nonneg_left hh1_ge ht₁_0.le
            linarith only [h]
          linarith only [hgt, hterm]
      · -- Non-leaf `G.v₀`: `offsetPoly_edge_height_or_leaf` gives `0 < inner` directly!
        rw [hshift_pt q₁]
        rcases offsetPoly_edge_height_or_leaf CT hnc hmin hs P i_prev hq₁_edge with
          hpos | ⟨_, _, _, hdist⟩ | ⟨hl1, _, _, _⟩
        · exact hpos
        · exfalso
          have hv_ne : CT.vert i_prev ≠ G.v₀ := fun h ↦ by
            have h1 := (CT.chain_endpoints_dir hnc i_prev).1
            rw [Equiv.apply_symm_apply, hvi₀, h] at h1; exact h1 rfl
          have hgap := G.hx_gap (CT.vert i_prev) hv_ne
          have hle : |q₁ 0 - (T.pos (CT.vert i_prev)) 0| ≤ ‖q₁ - T.pos (CT.vert i_prev)‖ := by
            simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (q₁ - T.pos (CT.vert i_prev)) (0 : Fin 2)
          linarith [(abs_le.mp hle).2, hq₁_x, P.hδ_gapx, P.hδ_pos]
        · exfalso
          rw [Equiv.apply_symm_apply, hvi₀] at hl1; exact hleaf0 hl1
    rw [hinner_eq] at hpos_inner
    nlinarith
  have hq₂_y : p₀ 1 < q₂ 1 := by
    set u_n := CT.chainDir i₀
    set n_n := CT.rightNormal i₀
    have hnn_1 : 0 < n_n 1 := by
      have hadj : T.graph.Adj G.v₀ (nextDart T (CT.dart i₀)).1.2 := by
        have h := (nextDart T (CT.dart i₀)).2; rwa [nextDart_src, hdvi₀] at h
      have h1 : n_n 1 = -u_n 0 := by
        change (-rot90 u_n) 1 = -u_n 0; rw [PiLp.neg_apply, rot90_one]
      rw [h1]
      have hu0 : G.x_slope ≤ -u_n 0 := by
        simpa only [u_n, CornerTour.chainDir_eq, hvi₀] using G.hx_slope_le _ hadj
      linarith [G.hx_slope]
    have hinner_eq : inner ℝ (q₂ - p₀) n_n = (q₂ 1 - p₀ 1) * n_n 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [hq₂_x]; ring
    have hpos_inner : 0 < inner ℝ (q₂ - p₀) n_n := by
      by_cases hleaf0 : IsLeafVertex T G.v₀
      · have hcomb : q₂ - p₀ = (1 - t₂) • (poly i₀ - p₀) + t₂ • (poly i_next - p₀) := by
          dsimp only [q₂]; module
        rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hc := offsetPoly_chain_endpoints_coords CT hnc hmin hs P i₀
        by_cases hL2L : IsLeafToLeafChain CT i₀
        · have hL2L_raw := (isLeafToLeafChain_iff CT i₀).mp hL2L
          have hc0 := hc.1; simp only [hvi₀, hleaf0, hL2L, ↓reduceIte] at hc0
          have hc1 := hc.2; simp only [hL2L_raw.2, hL2L, hvi₀, ↓reduceIte] at hc1
          rw [hc0.2, hc1.2]; linarith [P.hη_pos]
        · have hnot_ln : ¬ IsLeafVertex T (CT.vert i_next) := fun h ↦
            hL2L ((isLeafToLeafChain_iff CT i₀).mpr ⟨hvi₀.symm ▸ hleaf0, h⟩)
          have hc0 := hc.1; simp only [hvi₀, hleaf0, hL2L, ↓reduceIte] at hc0
          have hc1 := hc.2
          change (if IsLeafVertex T (CT.vert i_next) then _ else _) at hc1
          simp only [hnot_ln, hvi₀, ↓reduceIte] at hc1
          have hh0_ge : -P.η ≤ inner ℝ (poly i₀ - p₀) n_n := by
            split_ifs at hc0 with h
            · linarith only [hc0.2]
            · linarith only [hc0.2, P.hη_pos]
          rw [hc1.2]
          have hdx_hi : 3 * P.δ * G.x_slope / 4 ≤ (poly i₀) 0 - p₀ 0 :=
            leaf_rightmost_x_lb CT hnc P hvi₀ hleaf0
          have hdx_lo : p₀ 0 - (poly i_next) 0 ≤ G.D_max + 2 * P.δ :=
            offsetPoly_x_dist_le CT hnc P i_next
          have hden_pos : 0 < (poly i₀) 0 - (poly i_next) 0 := by linarith only [hi₀_gt, hx_next]
          have h1mt : 1 - t₂ = (p₀ 0 - (poly i_next) 0) / ((poly i₀) 0 - (poly i_next) 0) := by
            dsimp only [t₂]; field_simp [hden_pos.ne']; ring
          have hnum : (p₀ 0 - (poly i_next) 0) * P.η < ((poly i₀) 0 - p₀ 0) * P.ε := by
            have hL : (p₀ 0 - (poly i_next) 0) * P.η ≤ 2 * (G.D_max + P.δ) * P.η :=
              mul_le_mul_of_nonneg_right (by linarith only [hdx_lo, G.hD_max, P.hδ_pos]) P.hη_pos.le
            have hR' : 2 * (G.D_max + P.δ) * P.η ≤ P.ε * P.δ * G.x_slope / 4 := by
              linarith only [P.hη_encl]
            have hR2 : 3 * P.ε * P.δ * G.x_slope / 4 ≤ ((poly i₀) 0 - p₀ 0) * P.ε := by
              have h := mul_le_mul_of_nonneg_right hdx_hi P.hε_pos.le
              linarith only [h]
            have hpos_prod : 0 < P.ε * P.δ * G.x_slope :=
              mul_pos (mul_pos P.hε_pos P.hδ_pos) G.hx_slope
            linarith only [hL, hR', hR2, hpos_prod]
          have hgt : (1 - t₂) * P.η < t₂ * P.ε := by
            rw [h1mt]; dsimp only [t₂]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hden_pos]
            exact hnum
          have hterm : -((1 - t₂) * P.η) ≤ (1 - t₂) * inner ℝ (poly i₀ - p₀) n_n := by
            have h := mul_le_mul_of_nonneg_left hh0_ge
              (show (0 : ℝ) ≤ 1 - t₂ by linarith only [ht₂_1])
            linarith only [h]
          linarith only [hgt, hterm]
      · rcases offsetPoly_edge_height_or_leaf CT hnc hmin hs P i₀ hq₂_edge with
          hpos | ⟨hl0, _, _, _⟩ | ⟨_, _, _, hdist⟩
        · simpa only [hvi₀] using hpos
        · exfalso; rw [hvi₀] at hl0; exact hleaf0 hl0
        · exfalso
          have hv_ne : CT.vert i_next ≠ G.v₀ := fun h ↦ by
            have h1 := (CT.chain_endpoints_dir hnc i₀).1
            rw [hvi₀, h] at h1; exact h1 rfl
          have hgap := G.hx_gap (CT.vert i_next) hv_ne
          have hle : |q₂ 0 - (T.pos (CT.vert i_next)) 0| ≤ ‖q₂ - T.pos (CT.vert i_next)‖ := by
            simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (q₂ - T.pos (CT.vert i_next)) (0 : Fin 2)
          linarith [(abs_le.mp hle).2, hq₂_x, P.hδ_gapx, P.hδ_pos]
    rw [hinner_eq] at hpos_inner
    nlinarith
  -- Construct the two boundary arcs `γR` and `γL` connecting `q₁` and `q₂`!
  let γR : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ q₁ (poly i₀) ∪ segment ℝ (poly i₀) q₂
  have hR_sub : γR ⊆ poly.boundary ℝ := by
    refine Set.union_subset ?_ ?_
    · refine Set.Subset.trans ?_ (fun z hz ↦ Set.mem_iUnion.mpr ⟨i_prev, hz⟩)
      rw [Polygon.edgeSet, affineSegment_eq_segment,
        show finRotate m i_prev = i₀ from Equiv.apply_symm_apply _ _]
      refine (convex_segment _ _).segment_subset ?_ (right_mem_segment ℝ _ _)
      rwa [Polygon.edgeSet, affineSegment_eq_segment,
        show finRotate m i_prev = i₀ from Equiv.apply_symm_apply _ _] at hq₁_edge
    · refine Set.Subset.trans ?_ (fun z hz ↦ Set.mem_iUnion.mpr ⟨i₀, hz⟩)
      rw [Polygon.edgeSet, affineSegment_eq_segment]
      refine (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) ?_
      rwa [Polygon.edgeSet, affineSegment_eq_segment] at hq₂_edge
  have hR_conn : IsPreconnected γR :=
    (convex_segment _ _).isPreconnected.union (poly i₀) (right_mem_segment ℝ _ _)
      (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
  have hR_side : ∀ z ∈ γR, p₀ 0 < z 0 ∨ z = q₁ ∨ z = q₂ := by
    rintro z (⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩)
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · right; left; have : a = 1 := by linarith
        rw [this, one_smul, zero_smul, add_zero]
      · left; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq₁_x]
        have hrel : a * p₀ 0 + b * (poly i₀) 0 - p₀ 0 = b * ((poly i₀) 0 - p₀ 0) := by
          linear_combination p₀ 0 * hab
        linarith [mul_pos hb_pos (sub_pos.mpr hi₀_gt)]
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · right; right; have : b = 1 := by linarith
        rw [this, zero_smul, one_smul, zero_add]
      · left; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq₂_x]
        have hrel : a * (poly i₀) 0 + b * p₀ 0 - p₀ 0 = a * ((poly i₀) 0 - p₀ 0) := by
          linear_combination p₀ 0 * hab
        linarith [mul_pos ha_pos (sub_pos.mpr hi₀_gt)]
  have hm_ge2 : 2 ≤ m := by
    have hsub : ({i₀, i_next} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hnext_ne.symm, Finset.card_fin] at hc; exact hc
  let walkEdge : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    poly.edgeSet ℝ ((finRotate m)^[k] i_next)
  let walkPrefix : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun r ↦
    segment ℝ q₂ (poly i_next) ∪ ⋃ k ∈ Finset.range r, walkEdge k
  have hwalk_end : (finRotate m)^[m - 2] i_next = i_prev := by
    have hpow : (finRotate m)^[m] i_prev = i_prev := by
      apply Fin.ext; rw [finRotate_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt i_prev.2]
    have hstep2 : (finRotate m)^[2] i_prev = i_next := by
      rw [Function.iterate_succ_apply', Function.iterate_one, Equiv.apply_symm_apply]
    rw [← hstep2, ← Function.iterate_add_apply, show m - 2 + 2 = m by omega, hpow]
  have hwalk_conn : ∀ r : ℕ, r ≤ m - 2 →
      IsPreconnected (walkPrefix r) ∧ poly ((finRotate m)^[r] i_next) ∈ walkPrefix r := by
    intro r
    induction r with
    | zero =>
      intro _
      have heq : walkPrefix 0 = segment ℝ q₂ (poly i_next) := by simp [walkPrefix]
      rw [heq, Function.iterate_zero_apply]
      exact ⟨(convex_segment _ _).isPreconnected, right_mem_segment ℝ _ _⟩
    | succ r ih =>
      intro hr
      obtain ⟨hconn_r, hmem_r⟩ := ih (by omega)
      have heq : walkPrefix (r + 1) = walkPrefix r ∪ walkEdge r := by
        dsimp only [walkPrefix]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro (h | ⟨k, hk, hxk⟩)
          · exact Or.inl (Or.inl h)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact Or.inl (Or.inr ⟨k, hlt, hxk⟩)
            · exact Or.inr hxk
        · rintro ((h | ⟨k, hk, hxk⟩) | hxr)
          · exact Or.inl h
          · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
          · exact Or.inr ⟨r, Nat.lt_succ_self r, hxr⟩
      rw [heq]
      have hedge_seg : walkEdge r =
          segment ℝ (poly ((finRotate m)^[r] i_next)) (poly ((finRotate m)^[r + 1] i_next)) := by
        dsimp only [walkEdge]
        rw [Polygon.edgeSet, affineSegment_eq_segment, Function.iterate_succ_apply']
      have hstart : poly ((finRotate m)^[r] i_next) ∈ walkEdge r := by
        rw [hedge_seg]; exact left_mem_segment ℝ _ _
      have hend : poly ((finRotate m)^[r + 1] i_next) ∈ walkEdge r := by
        rw [hedge_seg]; exact right_mem_segment ℝ _ _
      exact ⟨hconn_r.union _ hmem_r hstart (hedge_seg ▸ (convex_segment _ _).isPreconnected),
        Or.inr hend⟩
  let γL : Set (EuclideanSpace ℝ (Fin 2)) := walkPrefix (m - 2) ∪ segment ℝ (poly i_prev) q₁
  have hL_conn : IsPreconnected γL := by
    obtain ⟨hc, hm⟩ := hwalk_conn (m - 2) le_rfl
    rw [hwalk_end] at hm
    exact hc.union (poly i_prev) hm (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
  have hL_sub : γL ⊆ poly.boundary ℝ := by
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · refine Set.Subset.trans ?_ (fun z hz ↦ Set.mem_iUnion.mpr ⟨i₀, hz⟩)
      rw [Polygon.edgeSet, affineSegment_eq_segment]
      refine (convex_segment _ _).segment_subset ?_ (right_mem_segment ℝ _ _)
      rwa [Polygon.edgeSet, affineSegment_eq_segment] at hq₂_edge
    · intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      rcases hz with ⟨k, _, hzk⟩
      exact Set.mem_iUnion.mpr ⟨(finRotate m)^[k] i_next, hzk⟩
    · refine Set.Subset.trans ?_ (fun z hz ↦ Set.mem_iUnion.mpr ⟨i_prev, hz⟩)
      rw [Polygon.edgeSet, affineSegment_eq_segment,
        show finRotate m i_prev = i₀ from Equiv.apply_symm_apply _ _]
      refine (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) ?_
      rwa [Polygon.edgeSet, affineSegment_eq_segment,
        show finRotate m i_prev = i₀ from Equiv.apply_symm_apply _ _] at hq₁_edge
  have hL_side : ∀ z ∈ γL, z 0 ≤ p₀ 0 ∧ z ≠ p₀ := by
    intro z hz
    refine ⟨?_, fun hEq ↦ Set.disjoint_left.mp hdisj (hEq ▸ T.pos_mem_pointSet G.v₀) (hL_sub hz)⟩
    have hseg_le : ∀ a b : EuclideanSpace ℝ (Fin 2), a 0 ≤ p₀ 0 → b 0 ≤ p₀ 0 →
        z ∈ segment ℝ a b → z 0 ≤ p₀ 0 := by
      rintro a b ha hb ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hrel : s₁ * a 0 + t₁ * b 0 - p₀ 0 = s₁ * (a 0 - p₀ 0) + t₁ * (b 0 - p₀ 0) := by
        linear_combination p₀ 0 * hst₁
      linarith [mul_nonpos_of_nonneg_of_nonpos hs₁ (sub_nonpos.mpr ha),
        mul_nonpos_of_nonneg_of_nonpos ht₁ (sub_nonpos.mpr hb)]
    rcases hz with (h1 | h2) | h3
    · exact hseg_le _ _ hq₂_x.le hx_next.le h1
    · simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at h2
      rcases h2 with ⟨k, hk, hzk⟩
      have hne_start : (finRotate m)^[k] i_next ≠ i₀ := by
        intro hEq
        have hval := congrArg Fin.val hEq
        have hstep : (finRotate m)^[k] i_next = (finRotate m)^[k + 1] i₀ := by
          rw [Function.iterate_succ_apply]
        rw [hstep, finRotate_iterate_val] at hval
        have hmod : (i₀.1 + (k + 1)) % m ≠ i₀.1 := by
          by_cases hwrap : i₀.1 + (k + 1) < m
          · rw [Nat.mod_eq_of_lt hwrap]; omega
          · have h1 : i₀.1 + (k + 1) = m + (i₀.1 + (k + 1) - m) := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        exact hmod hval
      have hne_end : finRotate m ((finRotate m)^[k] i_next) ≠ i₀ := by
        intro hEq
        have h1 : (finRotate m)^[k] i_next = i_prev := by
          apply (finRotate m).injective; rw [hEq, Equiv.apply_symm_apply]
        have hval := congrArg Fin.val (h1.trans hwalk_end.symm)
        rw [finRotate_iterate_val, finRotate_iterate_val] at hval
        have hdiff : ((i_next.1 + k) % m + (m - 2 - k)) % m = (i_next.1 + (m - 2)) % m := by
          rw [Nat.mod_add_mod]; congr 1; omega
        rw [hval] at hdiff
        have hmod_lt : (i_next.1 + (m - 2)) % m < m := Nat.mod_lt _ hm_pos
        have h0 : (m - 2 - k) % m = 0 := by
          by_cases hwrap : (i_next.1 + (m - 2)) % m + (m - 2 - k) < m
          · rw [Nat.mod_eq_of_lt hwrap] at hdiff; omega
          · have h1' : (i_next.1 + (m - 2)) % m + (m - 2 - k) =
                m + ((i_next.1 + (m - 2)) % m + (m - 2 - k) - m) := by omega
            conv_lhs at hdiff => rw [h1']
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hdiff; omega
        rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      dsimp only [walkEdge] at hzk
      rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
      exact hseg_le _ _ (hother_lt _ hne_start).le (hother_lt _ hne_end).le hzk
    · exact hseg_le _ _ hx_prev.le hq₁_x.le h3
  -- Apply `mem_filledHull_of_two_arcs` to deduce `p₀ ∈ TauCeti.filledHull (poly.boundary ℝ)`!
  have hK_comp : IsCompact (poly.boundary ℝ) := by
    rw [Polygon.boundary]
    exact isCompact_iUnion fun i ↦ by
      rw [Polygon.edgeSet, affineSegment_eq_segment]; exact isCompact_segment_fin2 _ _
  have hp₀_hull : p₀ ∈ TauCeti.filledHull (poly.boundary ℝ) :=
    mem_filledHull_of_two_arcs hK_comp.isClosed hK_comp.isBounded hR_sub hL_sub hR_conn hL_conn
      (Or.inl (left_mem_segment ℝ _ _)) (Or.inr (right_mem_segment ℝ _ _))
      (Or.inr (right_mem_segment ℝ _ _))
      (Or.inl (Or.inl (left_mem_segment ℝ _ _)))
      hq₁_x hq₁_y hq₂_x hq₂_y hR_side hL_side
  -- Propagate from `p₀` to ALL of `T.pointSet` via connectedness + disjointness!
  intro w hw
  rw [polygonInterior_eq]
  refine ⟨?_, fun hbd ↦ Set.disjoint_left.mp hdisj hw hbd⟩
  have hsub_compl : T.pointSet ⊆ (poly.boundary ℝ)ᶜ := hdisj.subset_compl_right
  have hw_comp : w ∈ connectedComponentIn (poly.boundary ℝ)ᶜ p₀ :=
    (isPreconnected_tree_pointSet hnc).subset_connectedComponentIn (T.pos_mem_pointSet G.v₀)
      hsub_compl hw
  rw [TauCeti.mem_filledHull_iff] at hp₀_hull ⊢
  rw [← connectedComponentIn_eq hw_comp]
  exact hp₀_hull

/-- **Thickening Form of Lemma 3**: for any finite noncrossing geometric tree `T` with a minimal
segment partition `M` of `s ≥ 2` segments and total fork multiplicity `t`, and any `R > 0`, there
exists a simple polygon of exact size `2 * s + t` whose open Jordan interior encloses `T.pointSet`
and whose closed Jordan region lies inside `closedThickening R T.pointSet`. -/
theorem tree_enclosing_polygon_thickening {V : Type*} [Fintype V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M) (hs : 2 ≤ s)
    {R : ℝ} (hR : 0 < R) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * s + totalForkMultiplicity T M),
      poly.IsSimple ℝ ∧
      T.pointSet ⊆ polygonInterior poly ∧
      polygonClosure poly ⊆ closedThickening R T.pointSet := by
  classical
  -- Rotate `T` so all vertex positions have distinct `x`-coordinates (`exists_rot2_distinctX`):
  obtain ⟨θ, _, hdx⟩ := exists_rot2_distinctX (Finset.univ.image T.pos)
  let T' : GeometricTree V := T.map (rot2 θ)
  have hnc' : T'.IsNoncrossing :=
    hnc.map_affine (rot2 θ).toAffineEquiv.toAffineMap (rot2 θ).injective
  have hmin' : IsMinimalSegmentPartition T' M := (isMinimalSegmentPartition_map_rot2 θ).mpr hmin
  have hM'_part := ((isMinimalSegmentPartition_iff T' M).mp hmin').1
  have htf' : totalForkMultiplicity T' M = totalForkMultiplicity T M :=
    totalForkMultiplicity_map_rot2 ((isMinimalSegmentPartition_iff T M).mp hmin).1 θ
  have hdx' : DistinctX (Finset.univ.image T'.pos) := by
    convert hdx using 1; ext x; simp [T']
  -- Extract a base dart `d₀` from segment `0` of `M`:
  obtain ⟨e₀, he₀⟩ := (((isSegmentPartition_iff T' M).mp hM'_part).1 ⟨0, by omega⟩).2.2.1
  have ⟨d₀⟩ : Nonempty (TreeDart T') := by
    induction e₀ using Sym2.ind with
    | _ u v =>
      exact ⟨⟨(u, v), (SimpleGraph.mem_edgeSet ..).mp
        ((((isSegmentPartition_iff T' M).mp hM'_part).1 ⟨0, by omega⟩).2.1 he₀)⟩⟩
  obtain ⟨CT'⟩ := exists_cornerTour hnc' d₀
  have hcard_eq : Nat.card { d : TreeDart T' // IsCornerDart T' d } =
      2 * s + totalForkMultiplicity T' M := card_cornerDarts_eq hnc' hmin'
  let CT : CornerTour T' (2 * s + totalForkMultiplicity T M) :=
    (hcard_eq.trans (by rw [htf'])) ▸ CT'
  obtain ⟨G⟩ := exists_treeGeomConsts CT hnc' hdx' ⟨d₀.1.1⟩
  obtain ⟨P⟩ := exists_offsetParams G hR
  let poly' := offsetPoly CT P
  have hsimple' : poly'.IsSimple ℝ := offsetPoly_isSimple CT hnc' hmin' hs P
  have hencl' : T'.pointSet ⊆ polygonInterior poly' :=
    offsetPoly_encloses_tree CT hnc' hmin' hs P
  have hbd_thick' : poly'.boundary ℝ ⊆ closedThickening (2 * P.δ) T'.pointSet := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hzi⟩
    obtain ⟨y, hy, hzy⟩ :=
      mem_closedThickening_iff.mp (offsetPoly_edge_subset_thickening CT hnc' P i hzi)
    refine mem_closedThickening_iff.mpr ⟨y, ?_, hzy⟩
    rw [CT.chainSeg_eq_biUnion hnc' i] at hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    rcases hy with ⟨r, _, hyr⟩
    exact T'.segment_subset_pointSet (CT.chainDart i r).2 hyr
  have hfh_eq' : TauCeti.filledHull (closedThickening (2 * P.δ) T'.pointSet) =
      closedThickening (2 * P.δ) T'.pointSet :=
    filledHull_closedThickening_tree_eq_self hnc' (by linarith [P.hδ_pos])
      (fun e₁ he₁ e₂ he₂ hdj x hx y hy ↦ by
      have hsep := G.hsep e₁ he₁ e₂ he₂ hdj x hx y hy
      linarith [P.hδ_sep, P.hδ_pos])
  have hclos_thick' : polygonClosure poly' ⊆ closedThickening R T'.pointSet := by
    rw [polygonClosure_eq]
    calc TauCeti.filledHull (poly'.boundary ℝ)
        ⊆ TauCeti.filledHull (closedThickening (2 * P.δ) T'.pointSet) :=
          TauCeti.filledHull_mono hbd_thick'
      _ = closedThickening (2 * P.δ) T'.pointSet := hfh_eq'
      _ ⊆ closedThickening R T'.pointSet := closedThickening_mono (by linarith [P.hδ_R, P.hδ_pos])
          Subset.rfl
  -- Rotate back via `(rot2 θ).symm`!
  let f := (rot2 θ).symm
  let poly := poly'.map f.toAffineEquiv.toAffineMap
  have hT_eq : T.pointSet = f '' T'.pointSet := by
    have h1 : T'.pointSet = rot2 θ '' T.pointSet :=
      GeometricTree.pointSet_map_affine (rot2 θ).toAffineEquiv.toAffineMap T
    rw [h1, Set.image_image]
    ext x; simp [f]
  have hbd_eq : poly.boundary ℝ = f '' poly'.boundary ℝ :=
    Polygon.boundary_map f.toAffineEquiv.toAffineMap poly'
  have hclos_eq : polygonClosure poly = f '' polygonClosure poly' := by
    rw [polygonClosure_eq, polygonClosure_eq, hbd_eq, image_filledHull_linearIsometryEquiv f]
  have hint_eq : polygonInterior poly = f '' polygonInterior poly' := by
    rw [polygonInterior_eq, polygonInterior_eq, hbd_eq,
      ← image_filledHull_linearIsometryEquiv f, Set.image_sdiff f.injective]
  refine ⟨poly, (Polygon.isSimple_map_iff f.injective).mpr hsimple', ?_, ?_⟩
  · rw [hT_eq, hint_eq]; exact Set.image_mono hencl'
  · rw [hclos_eq]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hzy⟩ := mem_closedThickening_iff.mp (hclos_thick' hz)
    refine mem_closedThickening_iff.mpr ⟨f y, by rw [hT_eq]; exact Set.mem_image_of_mem f hy, ?_⟩
    rw [← map_sub, f.norm_map]; exact hzy

/-- **Lemma 3** (`\label{tree-polygon-lemma}`, `main.tex:446-449`, Flores-Peñaloza et al.):
If `T` is a finite noncrossing geometric tree and `M` is a minimal partition of its edges into
`s ≥ 2` pairwise noncrossing segments with total fork multiplicity `t`, then for every `ε > 0`
there exists a simple planar polygon of exact size `2 * s + t` and area at most `ε` whose open
interior encloses `T`. -/
theorem tree_polygon_lemma {V : Type*} [Fintype V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M) (hs : 2 ≤ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * s + totalForkMultiplicity T M),
      poly.IsSimple ℝ ∧
      T.pointSet ⊆ polygonInterior poly ∧
      polygonArea poly ≤ ε := by
  obtain ⟨r₀, hr₀, hvol⟩ := exists_closedThickening_volume_le T hε
  obtain ⟨poly, hsimple, hencl, hclos⟩ :=
    tree_enclosing_polygon_thickening hnc hmin hs hr₀
  refine ⟨poly, hsimple, hencl, ?_⟩
  rw [polygonArea_eq]
  have hsub : polygonInterior poly ⊆ closedThickening r₀ T.pointSet := by
    rw [polygonInterior_eq]
    exact Set.sdiff_subset.trans (polygonClosure_eq poly ▸ hclos)
  have hfin : volume (closedThickening r₀ T.pointSet) ≠ ⊤ :=
    (isCompact_closedThickening (isCompact_tree_pointSet T)).measure_lt_top.ne
  exact (ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub)).trans (hvol r₀ hr₀ le_rfl)

end EnclosureAndMain

end Papers.arxiv_2303_04350
