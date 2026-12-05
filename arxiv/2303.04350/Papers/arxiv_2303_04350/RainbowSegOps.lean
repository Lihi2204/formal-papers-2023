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

public import Papers.arxiv_2303_04350.TreeDefs
public import Papers.arxiv_2303_04350.CoveringTreesHelpers
public import Papers.arxiv_2303_04350.TreeThickening

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Segment-Partition Operations and Left-Ray First-Hit Primitive (`arXiv:2303.04350`, Section 4)

This module provides the geometric tree and segment-partition primitives used in the proof of
Theorem 4 and Theorem 3:

* `left_not_mem_openSegment` and `right_not_mem_openSegment`: endpoint non-membership helpers for
  nondegenerate planar open segments.
* `isSegmentPartition_map_reflectY` and `totalForkMultiplicity_map_reflectY`: vertical reflection
  invariance of segment partitions and total fork multiplicity.
* `GeometricTree.attachNewSegAtVertex`: attaches a new single-edge segment `attach—p` to `T` via
  `GeometricTree.addLeaf`, increasing the segment count by `1`, keeping `totalForkMultiplicity`
  unchanged when `attach` is not in the open interior of any existing segment, and increasing
  `totalForkMultiplicity` by at most `1` unconditionally.
* `GeometricTree.subdivideEdge`: inserts an interior vertex `f ∈ openSegment ℝ (T.pos a) (T.pos b)`
  into an existing tree edge `s(a, b)`, preserving `T.pointSet`, `IsNoncrossing`, the segment count
  `s`, and `totalForkMultiplicity`.
* `GeometricTree.attachSegAtPoint`: attaches a new segment `f—q` at any point `f ∈ T.pointSet`
  whose closed segment to `q` meets `T.pointSet` only at `f`.
* `GeometricTree.moveLeaf_segPart`: extends a rightmost degree-1 leaf `vl` outward along its
  incident edge via `GeometricTree.moveLeaf`, preserving `IsSegmentPartition` and exact
  `totalForkMultiplicity`.
* `exists_firstHit_leftRay`: shoots a leftward ray from `p_start` through `p_dir` to a vertical
  barrier inside `T.pointSet`, returning the first intersection point `f ∈ T.pointSet`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Auxiliary Bounds and Reflection Invariance -/

section Helpers

/-- An endpoint `a` does not lie in `openSegment ℝ a b` when `a ≠ b`. -/
theorem left_not_mem_openSegment {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    a ∉ openSegment ℝ a b := by
  rw [openSegment_eq_segment_sdiff hab]; simp

/-- An endpoint `b` does not lie in `openSegment ℝ a b` when `a ≠ b`. -/
theorem right_not_mem_openSegment {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    b ∉ openSegment ℝ a b := by
  rw [openSegment_eq_segment_sdiff hab]; simp

/-- `forkMultiplicity` is always at most `2` under a segment partition. -/
theorem forkMultiplicity_le_two {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hM : IsSegmentPartition T M) (v : V) :
    forkMultiplicity T M v ≤ 2 := by
  classical
  by_cases hf : IsFork T M v
  · rcases (isFork_iff T M v).mp hf with ⟨i, hi_in, hbr⟩
    by_cases h2 : HasForkBranchPos T M i v ∧ HasForkBranchNeg T M i v
    · rw [forkMultiplicity_eq_two hM hi_in h2.1 h2.2]
    · rw [forkMultiplicity_eq_one hM hi_in hbr h2]; omega
  · rw [forkMultiplicity_eq_zero hf]; omega

/-- `forkMultiplicity` is at least `1` whenever `IsFork T M v` under a segment partition. -/
theorem one_le_forkMultiplicity {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hM : IsSegmentPartition T M) {v : V} (hf : IsFork T M v) :
    1 ≤ forkMultiplicity T M v := by
  classical
  rcases (isFork_iff T M v).mp hf with ⟨i, hi_in, hbr⟩
  by_cases h2 : HasForkBranchPos T M i v ∧ HasForkBranchNeg T M i v
  · rw [forkMultiplicity_eq_two hM hi_in h2.1 h2.2]; omega
  · rw [forkMultiplicity_eq_one hM hi_in hbr h2]

/-- Reflection `reflectY` preserves `IsSegmentPartition`. -/
theorem isSegmentPartition_map_reflectY {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} :
    IsSegmentPartition (T.map reflectY) M ↔ IsSegmentPartition T M := by
  let haff := reflectY.toAffineEquiv.toAffineMap
  have hinj := reflectY.injective
  have hsym2 : ∀ e : Sym2 V, (T.map reflectY).sym2Segment e = reflectY '' T.sym2Segment e := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [GeometricTree.sym2Segment_mk, GeometricTree.map_pos]
      exact (image_segment ℝ haff (T.pos u) (T.pos v)).symm
  have hseg : ∀ u v : V,
      segment ℝ ((T.map reflectY).pos u) ((T.map reflectY).pos v) =
        reflectY '' segment ℝ (T.pos u) (T.pos v) := fun u v ↦ by
    simp only [GeometricTree.map_pos]
    exact (image_segment ℝ haff (T.pos u) (T.pos v)).symm
  have hop : ∀ u v : V,
      openSegment ℝ ((T.map reflectY).pos u) ((T.map reflectY).pos v) =
        reflectY '' openSegment ℝ (T.pos u) (T.pos v) := fun u v ↦ by
    simp only [GeometricTree.map_pos]
    exact (image_openSegment ℝ haff (T.pos u) (T.pos v)).symm
  simp only [isSegmentPartition_iff, GeometricTree.map_graph]
  refine and_congr (forall_congr' fun i ↦ and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl ?_))) (and_congr Iff.rfl (forall_congr' fun i ↦ forall_congr' fun j ↦
    imp_congr Iff.rfl ?_))
  · simp_rw [hsym2, hseg, ← Set.image_iUnion]
    exact ⟨fun h ↦ Set.image_injective.mpr hinj h, fun h ↦ congrArg (Set.image reflectY) h⟩
  · simp_rw [hop, ← Set.image_inter hinj]
    exact ⟨fun h ↦ Set.image_eq_empty.mp h, fun h ↦ by rw [h, Set.image_empty]⟩

/-- Reflection `reflectY` preserves `totalForkMultiplicity` on any segment partition `M`. -/
theorem totalForkMultiplicity_map_reflectY {V : Type*} [Fintype V] {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hM : IsSegmentPartition T M) :
    totalForkMultiplicity (T.map reflectY) M = totalForkMultiplicity T M := by
  let haff := reflectY.toAffineEquiv.toAffineMap
  have hinj := reflectY.injective
  have hM' : IsSegmentPartition (T.map reflectY) M := isSegmentPartition_map_reflectY.mpr hM
  have hop : ∀ (v a b : V),
      (T.map reflectY).pos v ∈ openSegment ℝ ((T.map reflectY).pos a) ((T.map reflectY).pos b) ↔
        T.pos v ∈ openSegment ℝ (T.pos a) (T.pos b) := by
    intro v a b
    simp only [GeometricTree.map_pos]
    have h1 : openSegment ℝ (reflectY (T.pos a)) (reflectY (T.pos b)) =
        reflectY '' openSegment ℝ (T.pos a) (T.pos b) :=
      (image_openSegment ℝ haff (T.pos a) (T.pos b)).symm
    rw [h1]
    exact hinj.mem_set_image
  have hfork : ∀ v : V, IsFork (T.map reflectY) M v ↔ IsFork T M v := fun v ↦ by
    simp only [isFork_iff, hop]
  have hpos_neg : ∀ i v, HasForkBranchPos (T.map reflectY) M i v ↔ HasForkBranchNeg T M i v := by
    intro i v
    simp only [hasForkBranchPos_iff, hasForkBranchNeg_iff, GeometricTree.map_pos, orient2_reflectY,
      Left.neg_pos_iff]
  have hneg_pos : ∀ i v, HasForkBranchNeg (T.map reflectY) M i v ↔ HasForkBranchPos T M i v := by
    intro i v
    simp only [hasForkBranchPos_iff, hasForkBranchNeg_iff, GeometricTree.map_pos, orient2_reflectY,
      Left.neg_neg_iff]
  simp only [totalForkMultiplicity_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  classical
  by_cases hf : IsFork T M v
  · rcases (isFork_iff T M v).mp hf with ⟨i, hi_in, hbr⟩
    have hi_in' := (hop v (M i).startV (M i).endV).mpr hi_in
    by_cases h2 : HasForkBranchPos T M i v ∧ HasForkBranchNeg T M i v
    · rw [forkMultiplicity_eq_two hM' hi_in' ((hpos_neg i v).mpr h2.2) ((hneg_pos i v).mpr h2.1),
        forkMultiplicity_eq_two hM hi_in h2.1 h2.2]
    · have h2' : ¬ (HasForkBranchPos (T.map reflectY) M i v ∧
          HasForkBranchNeg (T.map reflectY) M i v) :=
        fun h ↦ h2 ⟨(hneg_pos i v).mp h.2, (hpos_neg i v).mp h.1⟩
      rw [forkMultiplicity_eq_one hM' hi_in' hbr h2', forkMultiplicity_eq_one hM hi_in hbr h2]
  · have hf' : ¬ IsFork (T.map reflectY) M v := fun h ↦ hf ((hfork v).mp h)
    rw [forkMultiplicity_eq_zero hf', forkMultiplicity_eq_zero hf]

/-- In a segment partition `M`, every closed segment of `M` is contained in `T.pointSet`. -/
theorem segPart_segment_subset_pointSet {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hM : IsSegmentPartition T M) (i : Fin s) :
    segment ℝ (T.pos (M i).startV) (T.pos (M i).endV) ⊆ T.pointSet := by
  have hi := ((isSegmentPartition_iff T M).mp hM).1 i
  rw [← hi.2.2.2]
  intro z hz
  simp only [Set.mem_iUnion, exists_prop] at hz
  rcases hz with ⟨e, he, hze⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [GeometricTree.sym2Segment_mk] at hze
    exact T.segment_subset_pointSet ((SimpleGraph.mem_edgeSet ..).mp (hi.2.1 he)) hze

end Helpers

/-! ### Attaching a New Segment at an Existing Vertex -/

section AttachNewSeg

/-- In a noncrossing geometric tree `T`, no vertex lies in the open interior of any tree edge. -/
theorem notMem_openSegment_edge_of_isNoncrossing {V : Type*} {T : GeometricTree V}
    (hnc : T.IsNoncrossing) {u v w : V} (huv : T.graph.Adj u v) :
    T.pos w ∉ openSegment ℝ (T.pos u) (T.pos v) := by
  intro hw
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hwu : w ≠ u := fun h ↦ by
    subst h; exact left_not_mem_openSegment (fun h' ↦ huv.ne (hnc_raw.2.1 h')) hw
  have hwv : w ≠ v := fun h ↦ by
    subst h; exact right_not_mem_openSegment (fun h' ↦ huv.ne (hnc_raw.2.1 h')) hw
  -- Walk from `w` to `u` in the connected tree gives a neighbor `z` of `w`.
  cases p : (hnc_raw.1.connected.preconnected w u).some with
  | nil => exact hwu rfl
  | cons hwz _ =>
    rename_i z _
    have hne_e : s(u, v) ≠ s(w, z) := fun hEq ↦ by
      have hmem : w ∈ s(u, v) := by rw [hEq]; exact Sym2.mem_mk_left w z
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact hwu rfl
      · exact hwv rfl
    have hseg := (segmentsNoncrossing_iff ..).mp (hnc_raw.2.2 u v w z huv hwz hne_e)
    have hmem := hseg ⟨openSegment_subset_segment ℝ _ _ hw, left_mem_segment ℝ _ _⟩
    rcases hmem.1 with h1 | h1
    · exact hwu (hnc_raw.2.1 h1)
    · exact hwv (hnc_raw.2.1 h1)

/-- Lifting a `TreeSegment (Fin (e + 1))` into `Fin (e + 2)` via `Fin.castSucc`. -/
def TreeSegment.castSucc {e : ℕ} (seg : TreeSegment (Fin (e + 1))) : TreeSegment (Fin (e + 2)) where
  startV := seg.startV.castSucc
  endV := seg.endV.castSucc
  edges := Sym2.map Fin.castSucc '' seg.edges

/-- Segment partition obtained from `M` after attaching a new single-edge segment `attach—p`
via `T.addLeaf attach p`. -/
def attachNewSegPart {e s : ℕ} (M : Fin s → TreeSegment (Fin (e + 1)))
    (attach : Fin (e + 1)) : Fin (s + 1) → TreeSegment (Fin (e + 2)) :=
  Fin.snoc (fun i ↦ (M i).castSucc)
    ⟨attach.castSucc, Fin.last (e + 1), {s(attach.castSucc, Fin.last (e + 1))}⟩

/-- Attaching a new single-edge segment from an existing vertex `attach` to `p` (with
`segment ℝ (T.pos attach) p ∩ T.pointSet = {T.pos attach}`) preserves `IsNoncrossing` and
`IsSegmentPartition`, keeps `totalForkMultiplicity` unchanged when `attach` is not in any
`openSegment` of `M`, and increases `totalForkMultiplicity` by at most `1` in all cases. -/
theorem attachNewSegAtVertex_spec {e s : ℕ} {T : GeometricTree (Fin (e + 1))}
    {M : Fin s → TreeSegment (Fin (e + 1))} (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M)
    {attach : Fin (e + 1)} {p : EuclideanSpace ℝ (Fin 2)}
    (hne : T.pos attach ≠ p) (hinter : segment ℝ (T.pos attach) p ∩ T.pointSet = {T.pos attach}) :
    let T' := T.addLeaf attach p
    let M' := attachNewSegPart M attach
    T'.IsNoncrossing ∧
    IsSegmentPartition T' M' ∧
    T'.pointSet = T.pointSet ∪ segment ℝ (T.pos attach) p ∧
    totalForkMultiplicity T' M' ≤ totalForkMultiplicity T M + 1 ∧
    ((∀ i : Fin s, T.pos attach ∉ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV)) →
      totalForkMultiplicity T' M' = totalForkMultiplicity T M) := by
  classical
  let T' := T.addLeaf attach p
  let M' := attachNewSegPart M attach
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  have hp_not : p ∉ T.pointSet := fun hp ↦ by
    have hmem : p ∈ segment ℝ (T.pos attach) p ∩ T.pointSet := ⟨right_mem_segment ℝ _ _, hp⟩
    rw [hinter, Set.mem_singleton_iff] at hmem
    exact hne hmem.symm
  have hopen_disj : Disjoint (openSegment ℝ (T.pos attach) p) T.pointSet := by
    rw [Set.disjoint_left]
    intro z hz hzt
    have hmem : z ∈ segment ℝ (T.pos attach) p ∩ T.pointSet :=
      ⟨openSegment_subset_segment ℝ _ _ hz, hzt⟩
    rw [hinter, Set.mem_singleton_iff] at hmem
    subst hmem
    exact left_not_mem_openSegment hne hz
  have hnc' : T'.IsNoncrossing := by
    refine hnc.addLeaf (fun i hEq ↦ hp_not (hEq ▸ T.pos_mem_pointSet i)) fun a b hab ↦ ?_
    rw [segmentsNoncrossing_iff]
    intro z ⟨hz1, hz2⟩
    have hmem : z ∈ segment ℝ (T.pos attach) p ∩ T.pointSet :=
      ⟨hz2, T.segment_subset_pointSet hab hz1⟩
    rw [hinter, Set.mem_singleton_iff] at hmem
    subst hmem
    refine ⟨?_, Or.inl rfl⟩
    by_contra hnot
    have hopen : T.pos attach ∈ openSegment ℝ (T.pos a) (T.pos b) := by
      rw [openSegment_eq_segment_sdiff (fun h ↦ hab.ne (hnc_raw.2.1 h))]
      exact ⟨hz1, hnot⟩
    exact notMem_openSegment_edge_of_isNoncrossing hnc hab hopen
  have hsym2_lift : ∀ e₀ : Sym2 (Fin (e + 1)),
      T'.sym2Segment (Sym2.map Fin.castSucc e₀) = T.sym2Segment e₀ := by
    intro e₀
    induction e₀ using Sym2.ind with
    | _ u v => simp [T']
  have hM' : IsSegmentPartition T' M' := by
    rw [isSegmentPartition_iff]
    refine ⟨fun i ↦ ?_, fun e₀ he₀ ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · simp only [M', attachNewSegPart, Fin.snoc_last]
        refine ⟨(Fin.castSucc_lt_last attach).ne, ?_, Set.singleton_nonempty _, ?_⟩
        · intro e₀ he₀
          rw [Set.mem_singleton_iff] at he₀; subst he₀
          exact (SimpleGraph.mem_edgeSet ..).mpr
            ((GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · simp [T']
      · simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc]
        have hi₀ := hM_raw.1 i₀
        refine ⟨fun h ↦ hi₀.1 (Fin.castSucc_injective _ h), ?_, hi₀.2.2.1.image _, ?_⟩
        · rintro _ ⟨e₀, he₀, rfl⟩
          induction e₀ using Sym2.ind with
          | _ u v =>
            have huv : T.graph.Adj u v := (SimpleGraph.mem_edgeSet ..).mp (hi₀.2.1 he₀)
            exact (SimpleGraph.mem_edgeSet ..).mpr
              ((GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨u, v, rfl, rfl, huv⟩))
        · simp only [Set.biUnion_image, hsym2_lift, GeometricTree.addLeaf_pos_castSucc, T']
          exact hi₀.2.2.2
    · induction e₀ using Sym2.ind with
      | _ u v =>
        have huv : T'.graph.Adj u v := (SimpleGraph.mem_edgeSet ..).mp he₀
        rw [GeometricTree.addLeaf_adj_iff] at huv
        rcases huv with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨i₀, hi₀_mem, hi₀_uniq⟩ :=
          hM_raw.2.1 s(a, b) ((SimpleGraph.mem_edgeSet ..).mpr hab)
          refine ⟨i₀.castSucc, ?_, fun j hj ↦ ?_⟩
          · simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc]
            exact ⟨s(a, b), hi₀_mem, rfl⟩
          · refine Fin.lastCases (fun hj ↦ ?_) (fun j₀ hj ↦ ?_) j hj
            · simp only [M', attachNewSegPart, Fin.snoc_last, Set.mem_singleton_iff] at hj
              have hmem : Fin.last (e + 1) ∈ s(a.castSucc, b.castSucc) :=
                hj ▸ Sym2.mem_mk_right _ _
              rcases Sym2.mem_iff.mp hmem with h1 | h1 <;>
                exact ((Fin.castSucc_lt_last _).ne' h1).elim
            · simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc,
                Set.mem_image] at hj
              rcases hj with ⟨e₁, he₁, hEq⟩
              have he₁_eq : e₁ = s(a, b) :=
                Sym2.map.injective (Fin.castSucc_injective _) hEq
              exact congrArg Fin.castSucc (hi₀_uniq j₀ (he₁_eq ▸ he₁))
        · refine ⟨Fin.last s, ?_, fun j hj ↦ ?_⟩
          · simp [M', attachNewSegPart]
          · refine Fin.lastCases (fun _ ↦ rfl) (fun j₀ hj ↦ ?_) j hj
            simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc,
              Set.mem_image] at hj
            rcases hj with ⟨e₁, _, hEq⟩
            induction e₁ using Sym2.ind with
            | _ a b =>
              have hmem : Fin.last (e + 1) ∈ s(a.castSucc, b.castSucc) := by
                change Fin.last (e + 1) ∈ Sym2.map Fin.castSucc s(a, b)
                rw [hEq]; exact Sym2.mem_mk_right _ _
              rcases Sym2.mem_iff.mp hmem with h1 | h1 <;>
                exact ((Fin.castSucc_lt_last _).ne' h1).elim
        · refine ⟨Fin.last s, ?_, fun j hj ↦ ?_⟩
          · simp [M', attachNewSegPart, Sym2.eq_swap]
          · refine Fin.lastCases (fun _ ↦ rfl) (fun j₀ hj ↦ ?_) j hj
            simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc,
              Set.mem_image] at hj
            rcases hj with ⟨e₁, _, hEq⟩
            induction e₁ using Sym2.ind with
            | _ a b =>
              have hmem : Fin.last (e + 1) ∈ s(a.castSucc, b.castSucc) := by
                change Fin.last (e + 1) ∈ Sym2.map Fin.castSucc s(a, b)
                rw [hEq]; exact Sym2.mem_mk_left _ _
              rcases Sym2.mem_iff.mp hmem with h1 | h1 <;>
                exact ((Fin.castSucc_lt_last _).ne' h1).elim
    · revert hij
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases (fun hij ↦ ?_)
        (fun j₀ hij ↦ ?_) j
      · exact (hij rfl).elim
      · simp only [M', attachNewSegPart, Fin.snoc_last, Fin.snoc_castSucc, TreeSegment.castSucc,
          GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, T']
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hz1, hz2⟩
        exact Set.disjoint_left.mp hopen_disj hz1
          (segPart_segment_subset_pointSet hM j₀ (openSegment_subset_segment ℝ _ _ hz2))
      · simp only [M', attachNewSegPart, Fin.snoc_last, Fin.snoc_castSucc, TreeSegment.castSucc,
          GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, T']
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hz1, hz2⟩
        exact Set.disjoint_left.mp hopen_disj hz2
          (segPart_segment_subset_pointSet hM i₀ (openSegment_subset_segment ℝ _ _ hz1))
      · simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc,
          GeometricTree.addLeaf_pos_castSucc, T']
        exact hM_raw.2.2 i₀ j₀ (fun h ↦ hij (congrArg Fin.castSucc h))
  -- Fork multiplicity comparisons:
  have hfork_last : ¬ IsFork T' M' (Fin.last (e + 1)) := by
    intro hf
    rcases (isFork_iff T' M' _).mp hf with ⟨i, hi_in, _⟩
    refine Fin.lastCases (fun hi_in ↦ ?_) (fun i₀ hi_in ↦ ?_) i hi_in
    · simp only [M', attachNewSegPart, Fin.snoc_last, GeometricTree.addLeaf_pos_castSucc,
        GeometricTree.addLeaf_pos_last, T'] at hi_in
      exact right_not_mem_openSegment hne hi_in
    · simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc,
        GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, T'] at hi_in
      exact hp_not (segPart_segment_subset_pointSet hM i₀ (openSegment_subset_segment ℝ _ _ hi_in))
  have hfork_ne : ∀ u : Fin (e + 1), u ≠ attach →
      forkMultiplicity T' M' u.castSucc = forkMultiplicity T M u := by
    intro u hu
    have hnot_open_last : T'.pos u.castSucc ∉
        openSegment ℝ (T'.pos (M' (Fin.last s)).startV) (T'.pos (M' (Fin.last s)).endV) := by
      simp only [M', attachNewSegPart, Fin.snoc_last, GeometricTree.addLeaf_pos_castSucc,
        GeometricTree.addLeaf_pos_last, T']
      exact fun h ↦ Set.disjoint_left.mp hopen_disj h (T.pos_mem_pointSet u)
    have hnot_end_last : u.castSucc ≠ (M' (Fin.last s)).startV ∧
        u.castSucc ≠ (M' (Fin.last s)).endV := by
      simp only [M', attachNewSegPart, Fin.snoc_last]
      exact ⟨fun h ↦ hu (Fin.castSucc_injective _ h), (Fin.castSucc_lt_last u).ne⟩
    have hpos_iff : ∀ i : Fin s,
        HasForkBranchPos T' M' i.castSucc u.castSucc ↔ HasForkBranchPos T M i u := by
      intro i
      rw [hasForkBranchPos_iff, hasForkBranchPos_iff]
      constructor
      · rintro ⟨j, hji, hj⟩
        refine Fin.lastCases (fun hji hj ↦ ?_) (fun j₀ hji hj ↦ ?_) j hji hj
        · rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hnot_end_last.1 h1).elim
          · exact (hnot_end_last.2 h1).elim
        · refine ⟨j₀, fun h ↦ hji (congrArg Fin.castSucc h), ?_⟩
          simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc,
            GeometricTree.addLeaf_pos_castSucc, T'] at hj
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.castSucc_injective _ h1, h2⟩
          · exact Or.inr ⟨Fin.castSucc_injective _ h1, h2⟩
      · rintro ⟨j₀, hji, hj⟩
        refine ⟨j₀.castSucc, fun h ↦ hji (Fin.castSucc_injective _ h), ?_⟩
        simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc,
          GeometricTree.addLeaf_pos_castSucc, T']
        rcases hj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact Or.inl ⟨rfl, h2⟩
        · exact Or.inr ⟨rfl, h2⟩
    have hneg_iff : ∀ i : Fin s,
        HasForkBranchNeg T' M' i.castSucc u.castSucc ↔ HasForkBranchNeg T M i u := by
      intro i
      rw [hasForkBranchNeg_iff, hasForkBranchNeg_iff]
      constructor
      · rintro ⟨j, hji, hj⟩
        refine Fin.lastCases (fun hji hj ↦ ?_) (fun j₀ hji hj ↦ ?_) j hji hj
        · rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hnot_end_last.1 h1).elim
          · exact (hnot_end_last.2 h1).elim
        · refine ⟨j₀, fun h ↦ hji (congrArg Fin.castSucc h), ?_⟩
          simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc,
            GeometricTree.addLeaf_pos_castSucc, T'] at hj
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.castSucc_injective _ h1, h2⟩
          · exact Or.inr ⟨Fin.castSucc_injective _ h1, h2⟩
      · rintro ⟨j₀, hji, hj⟩
        refine ⟨j₀.castSucc, fun h ↦ hji (Fin.castSucc_injective _ h), ?_⟩
        simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc,
          GeometricTree.addLeaf_pos_castSucc, T']
        rcases hj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact Or.inl ⟨rfl, h2⟩
        · exact Or.inr ⟨rfl, h2⟩
    by_cases hf : IsFork T M u
    · rcases (isFork_iff T M u).mp hf with ⟨i₀, hi₀_in, j₀, hji₀, hj₀⟩
      have hi₀_in' : T'.pos u.castSucc ∈
          openSegment ℝ (T'.pos (M' i₀.castSucc).startV) (T'.pos (M' i₀.castSucc).endV) := by
        simpa [M', attachNewSegPart, TreeSegment.castSucc, T'] using hi₀_in
      have hbr' : ∃ j : Fin (s + 1), j ≠ i₀.castSucc ∧
          (u.castSucc = (M' j).startV ∨ u.castSucc = (M' j).endV) :=
        ⟨j₀.castSucc, fun h ↦ hji₀ (Fin.castSucc_injective _ h), by
          simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc]
          exact hj₀.imp (congrArg Fin.castSucc) (congrArg Fin.castSucc)⟩
      by_cases h2 : HasForkBranchPos T M i₀ u ∧ HasForkBranchNeg T M i₀ u
      · rw [forkMultiplicity_eq_two hM' hi₀_in' ((hpos_iff i₀).mpr h2.1) ((hneg_iff i₀).mpr h2.2),
          forkMultiplicity_eq_two hM hi₀_in h2.1 h2.2]
      · have h2' : ¬ (HasForkBranchPos T' M' i₀.castSucc u.castSucc ∧
            HasForkBranchNeg T' M' i₀.castSucc u.castSucc) :=
          fun h ↦ h2 ⟨(hpos_iff i₀).mp h.1, (hneg_iff i₀).mp h.2⟩
        rw [forkMultiplicity_eq_one hM' hi₀_in' hbr' h2',
          forkMultiplicity_eq_one hM hi₀_in ⟨j₀, hji₀, hj₀⟩ h2]
    · have hf' : ¬ IsFork T' M' u.castSucc := by
        intro h'
        rcases (isFork_iff T' M' _).mp h' with ⟨i, hi_in, j, hji, hj⟩
        refine Fin.lastCases (fun hi_in _ _ ↦ hnot_open_last hi_in) (fun i₀ hi_in hji hj ↦ ?_)
          i hi_in hji hj
        refine Fin.lastCases (fun _ hj ↦ hj.elim hnot_end_last.1 hnot_end_last.2)
          (fun j₀ hji hj ↦ ?_) j hji hj
        apply hf
        rw [isFork_iff]
        refine ⟨i₀, by simpa [M', attachNewSegPart, TreeSegment.castSucc, T'] using hi_in,
          j₀, fun h ↦ hji (congrArg Fin.castSucc h), ?_⟩
        simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc] at hj
        exact hj.imp (fun h ↦ Fin.castSucc_injective _ h) (fun h ↦ Fin.castSucc_injective _ h)
      rw [forkMultiplicity_eq_zero hf', forkMultiplicity_eq_zero hf]
  have hatt_le : forkMultiplicity T' M' attach.castSucc ≤ forkMultiplicity T M attach + 1 := by
    by_cases hf : IsFork T M attach
    · exact (forkMultiplicity_le_two hM' _).trans (by linarith [one_le_forkMultiplicity hM hf])
    · by_cases hf' : IsFork T' M' attach.castSucc
      · rcases (isFork_iff T' M' _).mp hf' with ⟨i, hi_in, hbr⟩
        refine Fin.lastCases (fun hi_in _ ↦ ?_) (fun i₀ hi_in hbr ↦ ?_) i hi_in hbr
        · simp only [M', attachNewSegPart, Fin.snoc_last, GeometricTree.addLeaf_pos_castSucc,
            GeometricTree.addLeaf_pos_last, T'] at hi_in
          exact (left_not_mem_openSegment hne hi_in).elim
        · -- Every branch at `attach.castSucc` must be `Fin.last s` (else `IsFork T M attach`).
          have huniq_br : ∀ j : Fin (s + 1), j ≠ i₀.castSucc →
              (attach.castSucc = (M' j).startV ∨ attach.castSucc = (M' j).endV) →
              j = Fin.last s := by
            intro j hji hj
            refine Fin.lastCases (fun _ _ ↦ rfl) (fun j₀ hji hj ↦ ?_) j hji hj
            exfalso; apply hf; rw [isFork_iff]
            refine ⟨i₀, by simpa [M', attachNewSegPart, TreeSegment.castSucc, T'] using hi_in,
              j₀, fun h ↦ hji (congrArg Fin.castSucc h), ?_⟩
            simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc] at hj
            exact hj.imp (fun h ↦ Fin.castSucc_injective _ h) (fun h ↦ Fin.castSucc_injective _ h)
          have hnot_both : ¬ (HasForkBranchPos T' M' i₀.castSucc attach.castSucc ∧
              HasForkBranchNeg T' M' i₀.castSucc attach.castSucc) := by
            rintro ⟨hp, hn⟩
            rcases (hasForkBranchPos_iff ..).mp hp with ⟨j₁, hj₁i, hj₁⟩
            rcases (hasForkBranchNeg_iff ..).mp hn with ⟨j₂, hj₂i, hj₂⟩
            have hj₁_eq : j₁ = Fin.last s :=
              huniq_br j₁ hj₁i (hj₁.imp And.left And.left)
            have hj₂_eq : j₂ = Fin.last s :=
              huniq_br j₂ hj₂i (hj₂.imp And.left And.left)
            subst hj₁_eq; subst hj₂_eq
            simp only [M', attachNewSegPart, Fin.snoc_last, Fin.snoc_castSucc, TreeSegment.castSucc,
              GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, T'] at hj₁ hj₂
            have hne_end : attach.castSucc ≠ Fin.last (e + 1) := (Fin.castSucc_lt_last attach).ne
            rcases hj₁ with ⟨_, hpos⟩ | ⟨hbad, _⟩
            · rcases hj₂ with ⟨_, hneg⟩ | ⟨hbad, _⟩
              · linarith
              · exact hne_end hbad
            · exact hne_end hbad
          rw [forkMultiplicity_eq_one hM' hi_in hbr hnot_both, forkMultiplicity_eq_zero hf]
      · rw [forkMultiplicity_eq_zero hf']; omega
  have hsum_diff : ∀ c : ℕ, forkMultiplicity T' M' attach.castSucc ≤
      forkMultiplicity T M attach + c →
      totalForkMultiplicity T' M' ≤ totalForkMultiplicity T M + c := by
    intro c hc
    rw [totalForkMultiplicity_eq_sum, totalForkMultiplicity_eq_sum, Fin.sum_univ_castSucc,
      forkMultiplicity_eq_zero hfork_last, add_zero]
    have hsplit' := Finset.add_sum_erase Finset.univ
      (fun u : Fin (e + 1) ↦ forkMultiplicity T' M' u.castSucc) (Finset.mem_univ attach)
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun u : Fin (e + 1) ↦ forkMultiplicity T M u) (Finset.mem_univ attach)
    have hrest : ∑ x ∈ Finset.univ.erase attach, forkMultiplicity T' M' x.castSucc =
        ∑ x ∈ Finset.univ.erase attach, forkMultiplicity T M x :=
      Finset.sum_congr rfl fun x hx ↦ hfork_ne x (Finset.ne_of_mem_erase hx)
    omega
  refine ⟨hnc', hM', T.pointSet_addLeaf attach p, hsum_diff 1 hatt_le, fun hno_open ↦ ?_⟩
  have hnot_old : ¬ IsFork T M attach := by
    intro hf; rcases (isFork_iff T M attach).mp hf with ⟨i, hi, _⟩; exact hno_open i hi
  have hnot_new : ¬ IsFork T' M' attach.castSucc := by
    intro hf
    rcases (isFork_iff T' M' _).mp hf with ⟨i, hi, _⟩
    refine Fin.lastCases (fun hi ↦ ?_) (fun i₀ hi ↦ ?_) i hi
    · simp only [M', attachNewSegPart, Fin.snoc_last, GeometricTree.addLeaf_pos_castSucc,
        GeometricTree.addLeaf_pos_last, T'] at hi
      exact left_not_mem_openSegment hne hi
    · simp only [M', attachNewSegPart, Fin.snoc_castSucc, TreeSegment.castSucc,
        GeometricTree.addLeaf_pos_castSucc, T'] at hi
      exact hno_open i₀ hi
  rw [totalForkMultiplicity_eq_sum, totalForkMultiplicity_eq_sum, Fin.sum_univ_castSucc,
    forkMultiplicity_eq_zero hfork_last, add_zero]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u = attach
  · subst hu; rw [forkMultiplicity_eq_zero hnot_new, forkMultiplicity_eq_zero hnot_old]
  · exact hfork_ne u hu

end AttachNewSeg

/-! ### Subdividing an Edge at an Interior Point -/

section SubdivideEdge

/-- Subdivide an undirected edge `(a, b)` of `T : GeometricTree (Fin (e + 1))` by inserting a new
vertex `Fin.last (e + 1)` at position `f ∈ openSegment ℝ (T.pos a) (T.pos b)`. -/
def GeometricTree.subdivideEdge {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (a b : Fin (e + 1)) (f : EuclideanSpace ℝ (Fin 2)) : GeometricTree (Fin (e + 2)) where
  graph :=
    { Adj := fun u v ↦
        (∃ x y : Fin (e + 1), u = x.castSucc ∧ v = y.castSucc ∧
          T.graph.Adj x y ∧ s(x, y) ≠ s(a, b)) ∨
        (u = a.castSucc ∧ v = Fin.last (e + 1)) ∨
        (u = Fin.last (e + 1) ∧ v = a.castSucc) ∨
        (u = b.castSucc ∧ v = Fin.last (e + 1)) ∨
        (u = Fin.last (e + 1) ∧ v = b.castSucc)
      symm := ⟨by
        rintro u v (⟨x, y, rfl, rfl, hxy, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨y, x, rfl, rfl, hxy.symm, by rwa [Sym2.eq_swap]⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      loopless := ⟨by
        rintro u (⟨x, y, h1, h2, hxy, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hxy.ne (Fin.castSucc_injective _ (h1.symm.trans h2))
        · exact (Fin.castSucc_lt_last a).ne (h1.symm.trans h2)
        · exact (Fin.castSucc_lt_last a).ne' (h1.symm.trans h2)
        · exact (Fin.castSucc_lt_last b).ne (h1.symm.trans h2)
        · exact (Fin.castSucc_lt_last b).ne' (h1.symm.trans h2)⟩ }
  pos := Fin.snoc T.pos f

/-- Positions of existing vertices in `T.subdivideEdge a b f`. -/
@[simp]
theorem GeometricTree.subdivideEdge_pos_castSucc {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (a b : Fin (e + 1)) (f : EuclideanSpace ℝ (Fin 2)) (i : Fin (e + 1)) :
    (T.subdivideEdge a b f).pos i.castSucc = T.pos i := by
  simp [GeometricTree.subdivideEdge]

/-- Position of the subdivision vertex `Fin.last (e + 1)` in `T.subdivideEdge a b f`. -/
@[simp]
theorem GeometricTree.subdivideEdge_pos_last {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (a b : Fin (e + 1)) (f : EuclideanSpace ℝ (Fin 2)) :
    (T.subdivideEdge a b f).pos (Fin.last (e + 1)) = f := by
  simp [GeometricTree.subdivideEdge]

/-- Adjacency characterization for `T.subdivideEdge a b f`. -/
theorem GeometricTree.subdivideEdge_adj_iff {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (a b : Fin (e + 1)) (f : EuclideanSpace ℝ (Fin 2)) (u v : Fin (e + 2)) :
    (T.subdivideEdge a b f).graph.Adj u v ↔
      (∃ x y : Fin (e + 1), u = x.castSucc ∧ v = y.castSucc ∧
        T.graph.Adj x y ∧ s(x, y) ≠ s(a, b)) ∨
      (u = a.castSucc ∧ v = Fin.last (e + 1)) ∨
      (u = Fin.last (e + 1) ∧ v = a.castSucc) ∨
      (u = b.castSucc ∧ v = Fin.last (e + 1)) ∨
      (u = Fin.last (e + 1) ∧ v = b.castSucc) := by rfl

/-- Neighbors of `Fin.last (e + 1)` in `T.subdivideEdge a b f` are exactly `a.castSucc` and
`b.castSucc`. -/
theorem GeometricTree.subdivideEdge_adj_last_iff {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (a b : Fin (e + 1)) (f : EuclideanSpace ℝ (Fin 2)) (u : Fin (e + 2)) :
    (T.subdivideEdge a b f).graph.Adj u (Fin.last (e + 1)) ↔
      u = a.castSucc ∨ u = b.castSucc := by
  rw [GeometricTree.subdivideEdge_adj_iff]
  constructor
  · rintro (⟨_, y, _, hy, _, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩)
    · exact ((Fin.castSucc_lt_last y).ne hy.symm).elim
    · exact Or.inl rfl
    · exact ((Fin.castSucc_lt_last a).ne h.symm).elim
    · exact Or.inr rfl
    · exact ((Fin.castSucc_lt_last b).ne h.symm).elim
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- Segment decomposition `segment ℝ p q = segment ℝ p f ∪ segment ℝ f q` for
`f ∈ segment ℝ p q`. -/
theorem segment_eq_union_of_mem_segment {p q f : EuclideanSpace ℝ (Fin 2)}
    (hf : f ∈ segment ℝ p q) :
    segment ℝ p q = segment ℝ p f ∪ segment ℝ f q := by
  apply Subset.antisymm
  · rcases hf with ⟨a, b, ha, hb, hab, rfl⟩
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    by_cases htb : t ≤ b
    · left
      by_cases hb0 : b = 0
      · subst hb0
        have ha1 : a = 1 := by linarith
        have ht0 : t = 0 := by linarith
        have hs1 : s = 1 := by linarith
        subst ha1; subst ht0; subst hs1
        simp
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        refine ⟨1 - t / b, t / b, ?_, div_nonneg ht hb, by ring, ?_⟩
        · rw [sub_nonneg, div_le_one hb_pos]; exact htb
        · apply pt_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hb0]; linear_combination -p 0 * (b * hst - t * hab)
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hb0]; linear_combination -p 1 * (b * hst - t * hab)
    · right
      push Not at htb
      have ha_pos : 0 < a := by linarith
      have ha0 : a ≠ 0 := ha_pos.ne'
      refine ⟨s / a, 1 - s / a, div_nonneg hs ha, ?_, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one ha_pos]; linarith
      · apply pt_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [ha0]; linear_combination -q 0 * (a * hst - s * hab)
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [ha0]; linear_combination -q 1 * (a * hst - s * hab)
  · exact Set.union_subset
      ((convex_segment p q).segment_subset (left_mem_segment ℝ p q) hf)
      ((convex_segment p q).segment_subset hf (right_mem_segment ℝ p q))

/-- Lifting a walk from `T.graph` to `(T.subdivideEdge a b f).graph`. -/
private def walkLiftSubdiv {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {a b : Fin (e + 1)} {f : EuclideanSpace ℝ (Fin 2)} :
    ∀ {u v : Fin (e + 1)}, T.graph.Walk u v →
      (T.subdivideEdge a b f).graph.Walk u.castSucc v.castSucc
  | _, _, .nil => .nil
  | u, _, .cons (v := z) h w => by
      classical
      by_cases he : s(u, z) = s(a, b)
      · have h2 : (T.subdivideEdge a b f).graph.Adj u.castSucc (Fin.last (e + 1)) ∧
            (T.subdivideEdge a b f).graph.Adj (Fin.last (e + 1)) z.castSucc := by
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), Or.inr (Or.inr (Or.inl ⟨rfl,
            rfl⟩))⟩
        exact .cons h2.1 (.cons h2.2 (walkLiftSubdiv w))
      · exact .cons (Or.inl ⟨u, z, rfl, rfl, h, he⟩) (walkLiftSubdiv w)

/-- Projecting a walk in `(T.subdivideEdge a b f).graph` that avoids `Fin.last (e + 1)` down to
`T.graph` (avoiding edge `s(a, b)`). -/
private def walkDownSubdiv {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {a b : Fin (e + 1)} {f : EuclideanSpace ℝ (Fin 2)} :
    ∀ {u v : Fin (e + 2)} (w : (T.subdivideEdge a b f).graph.Walk u v),
      Fin.last (e + 1) ∉ w.support →
      (hu : u ≠ Fin.last (e + 1)) → (hv : v ≠ Fin.last (e + 1)) →
      T.graph.Walk (u.castPred hu) (v.castPred hv)
  | _, _, .nil, _, _, _ => .nil
  | u, v, .cons (v := z) h w, hnot, hu, hv =>
      have hz_ne : z ≠ Fin.last (e + 1) := fun hEq ↦ by
        apply hnot; rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (hEq ▸ w.start_mem_support)
      have hnot' : Fin.last (e + 1) ∉ w.support := fun hm ↦
        hnot (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
      have hadj : T.graph.Adj (u.castPred hu) (z.castPred hz_ne) := by
        rw [GeometricTree.subdivideEdge_adj_iff] at h
        rcases h with ⟨x, y, rfl, rfl, hxy, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · simpa [Fin.castPred_castSucc] using hxy
        · exact (hz_ne h2).elim
        · exact (hu h1).elim
        · exact (hz_ne h2).elim
        · exact (hu h1).elim
      .cons hadj (walkDownSubdiv w hnot' hz_ne hv)

private lemma walk_cons_tail_avoid {V : Type*} {G : SimpleGraph V} {u z v x : V}
    {h : G.Adj u z} {w : G.Walk z v} (hnot : x ∉ (SimpleGraph.Walk.cons h w).support) :
    z ≠ x ∧ x ∉ w.support :=
  ⟨fun hEq ↦ hnot (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (hEq ▸ w.start_mem_support)),
    fun hm ↦ hnot (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm)⟩

private lemma walkDownSubdiv_edges_map {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {a b : Fin (e + 1)} {f : EuclideanSpace ℝ (Fin 2)} :
    ∀ {u v : Fin (e + 2)} (w : (T.subdivideEdge a b f).graph.Walk u v)
      (hnot : Fin.last (e + 1) ∉ w.support) (hu : u ≠ Fin.last (e + 1)) (hv : v ≠ Fin.last (e + 1)),
      (walkDownSubdiv w hnot hu hv).edges.map (Sym2.map Fin.castSucc) = w.edges ∧
      s(a, b) ∉ (walkDownSubdiv w hnot hu hv).edges
  | _, _, .nil, _, _, _ => ⟨rfl, by simp [walkDownSubdiv]⟩
  | u, _, .cons (v := z) h w, hnot, hu, hv => by
      obtain ⟨hz_ne, hnot'⟩ := walk_cons_tail_avoid hnot
      have hne_ab : s(u.castPred hu, z.castPred hz_ne) ≠ s(a, b) := by
        rw [GeometricTree.subdivideEdge_adj_iff] at h
        rcases h with ⟨x, y, rfl, rfl, _, hne⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · simpa [Fin.castPred_castSucc] using hne
        · exact (hz_ne h2).elim
        · exact (hu h1).elim
        · exact (hz_ne h2).elim
        · exact (hu h1).elim
      have ih := walkDownSubdiv_edges_map w hnot' hz_ne hv
      refine ⟨?_, ?_⟩
      · simp only [walkDownSubdiv, SimpleGraph.Walk.edges_cons, List.map_cons, ih.1]
        simp [Fin.castSucc_castPred]
      · simp only [walkDownSubdiv, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨hne_ab.symm, ih.2⟩

private lemma walkDownSubdiv_support_map {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {a b : Fin (e + 1)} {f : EuclideanSpace ℝ (Fin 2)} :
    ∀ {u v : Fin (e + 2)} (w : (T.subdivideEdge a b f).graph.Walk u v)
      (hnot : Fin.last (e + 1) ∉ w.support) (hu : u ≠ Fin.last (e + 1)) (hv : v ≠ Fin.last (e + 1)),
      (walkDownSubdiv w hnot hu hv).support.map Fin.castSucc = w.support
  | _, _, .nil, _, _, _ => by simp [walkDownSubdiv, Fin.castSucc_castPred]
  | _, _, .cons _ w, hnot, _, hv => by
      obtain ⟨hz_ne, hnot'⟩ := walk_cons_tail_avoid hnot
      simp only [walkDownSubdiv, SimpleGraph.Walk.support_cons, List.map_cons,
        Fin.castSucc_castPred]
      rw [walkDownSubdiv_support_map w hnot' hz_ne hv]

private lemma walkDownSubdiv_length {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {a b : Fin (e + 1)} {f : EuclideanSpace ℝ (Fin 2)} :
    ∀ {u v : Fin (e + 2)} (w : (T.subdivideEdge a b f).graph.Walk u v)
      (hnot : Fin.last (e + 1) ∉ w.support) (hu : u ≠ Fin.last (e + 1)) (hv : v ≠ Fin.last (e + 1)),
      (walkDownSubdiv w hnot hu hv).length = w.length
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ w, hnot, _, hv => by
      obtain ⟨hz_ne, hnot'⟩ := walk_cons_tail_avoid hnot
      simp only [walkDownSubdiv, SimpleGraph.Walk.length_cons,
        walkDownSubdiv_length w hnot' hz_ne hv]

/-- Subdividing an existing edge `(a, b)` preserves `SimpleGraph.IsTree`. -/
theorem GeometricTree.isTree_subdivideEdge {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    (hT : T.graph.IsTree) {a b : Fin (e + 1)} (hab : T.graph.Adj a b)
    (f : EuclideanSpace ℝ (Fin 2)) :
    (T.subdivideEdge a b f).graph.IsTree := by
  let G := (T.subdivideEdge a b f).graph
  have ha_last : G.Adj a.castSucc (Fin.last (e + 1)) := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach : ∀ w : Fin (e + 2), G.Reachable w a.castSucc := fun w ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) w
      · exact SimpleGraph.Adj.reachable ha_last.symm
      · exact ⟨walkLiftSubdiv (hT.connected.preconnected i a).some⟩
    exact (hreach u).trans (hreach v).symm
  refine ⟨hconn, fun u c hc ↦ ?_⟩
  by_cases hmem : Fin.last (e + 1) ∈ c.support
  · -- Rotate cycle `c` to start at `Fin.last (e + 1)`, peel off first and last steps to get a path
    -- in `T.graph` between `a` and `b` avoiding `s(a, b)`, contradicting `hT.existsUnique_path`.
    generalize hc'_eq : c.rotate (Fin.last (e + 1)) hmem = c'
    have hc' : c'.IsCycle := hc'_eq ▸ hc.rotate hmem
    cases c' with
    | nil => exact hc'.ne_nil rfl
    | cons h1 w1 =>
      rename_i v1
      have hv1_ab : v1 = a.castSucc ∨ v1 = b.castSucc :=
        (GeometricTree.subdivideEdge_adj_last_iff T a b f v1).mp h1.symm
      -- Reverse `w1` to peel off the final edge entering `Fin.last (e + 1)`.
      cases hr : w1.reverse with
      | nil =>
        have hw1_nil : w1 = .nil := by
          have := congrArg SimpleGraph.Walk.reverse hr; simpa using this
        subst hw1_nil
        exact h1.ne rfl
      | cons h2 w2 =>
        rename_i v2
        have hv2_ab : v2 = a.castSucc ∨ v2 = b.castSucc :=
          (GeometricTree.subdivideEdge_adj_last_iff T a b f v2).mp h2.symm
        have hw1_eq : w1 = w2.reverse.concat h2.symm := by
          have h1 := congrArg SimpleGraph.Walk.reverse hr
          simpa [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.concat_eq_append] using h1
        -- `v1 ≠ v2` because `c'` is a cycle (edges nodup).
        have hv12 : v1 ≠ v2 := by
          intro hEq
          have hnd := hc'.edges_nodup
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons, hw1_eq,
            SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hnd
          exact hnd.1 (Or.inr (by rw [hEq, Sym2.eq_swap]))
        -- `w2` has support avoiding `Fin.last (e + 1)` (since `c'.support.tail` is nodup and ends
        -- at `Fin.last (e + 1)`).
        have hnot_last_w2 : Fin.last (e + 1) ∉ w2.support := by
          intro hm
          have hnd := hc'.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.tail_cons, hw1_eq,
            SimpleGraph.Walk.support_concat, List.nodup_append] at hnd
          have hm_rev : Fin.last (e + 1) ∈ w2.reverse.support := by
            rw [SimpleGraph.Walk.support_reverse]; exact List.mem_reverse.mpr hm
          exact hnd.2.2 _ hm_rev _ (List.mem_singleton_self _) rfl
        have hv2_ne : v2 ≠ Fin.last (e + 1) :=
          hv2_ab.elim (fun h ↦ h ▸ (Fin.castSucc_lt_last a).ne)
            (fun h ↦ h ▸ (Fin.castSucc_lt_last b).ne)
        have hv1_ne : v1 ≠ Fin.last (e + 1) :=
          hv1_ab.elim (fun h ↦ h ▸ (Fin.castSucc_lt_last a).ne)
            (fun h ↦ h ▸ (Fin.castSucc_lt_last b).ne)
        let p0 := walkDownSubdiv w2 hnot_last_w2 hv2_ne hv1_ne
        have hp0_path : p0.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          have hnd := hc'.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.tail_cons, hw1_eq,
            SimpleGraph.Walk.support_concat, List.nodup_append] at hnd
          have hnd_w2 : w2.support.Nodup := by
            have := hnd.1
            rw [SimpleGraph.Walk.support_reverse, List.nodup_reverse] at this; exact this
          rw [← walkDownSubdiv_support_map w2 hnot_last_w2 hv2_ne hv1_ne] at hnd_w2
          exact List.Nodup.of_map _ hnd_w2
        have hno_ab : s(a, b) ∉ p0.edges :=
          (walkDownSubdiv_edges_map w2 hnot_last_w2 hv2_ne hv1_ne).2
        rcases hv2_ab with rfl | rfl <;> rcases hv1_ab with rfl | rfl
        · exact hv12 rfl
        · have huniq := (hT.existsUnique_path a b).unique
            (y₁ := p0.copy (Fin.castPred_castSucc ..) (Fin.castPred_castSucc ..))
            (y₂ := SimpleGraph.Walk.cons hab .nil)
            ((SimpleGraph.Walk.isPath_def _).mpr (by
              rw [SimpleGraph.Walk.support_copy]; exact hp0_path.support_nodup))
            (by simp [hab.ne])
          have he : s(a, b) ∈ p0.edges := by
            rw [← SimpleGraph.Walk.edges_copy p0 (Fin.castPred_castSucc ..)
              (Fin.castPred_castSucc ..), huniq]
            simp
          exact hno_ab he
        · have huniq := (hT.existsUnique_path b a).unique
            (y₁ := p0.copy (Fin.castPred_castSucc ..) (Fin.castPred_castSucc ..))
            (y₂ := SimpleGraph.Walk.cons hab.symm .nil)
            ((SimpleGraph.Walk.isPath_def _).mpr (by
              rw [SimpleGraph.Walk.support_copy]; exact hp0_path.support_nodup))
            (by simp [hab.ne'])
          have he : s(a, b) ∈ p0.edges := by
            rw [← SimpleGraph.Walk.edges_copy p0 (Fin.castPred_castSucc ..)
              (Fin.castPred_castSucc ..), huniq]
            simp [Sym2.eq_swap]
          exact hno_ab he
        · exact hv12 rfl
  · have hu_ne : u ≠ Fin.last (e + 1) := fun hEq ↦ hmem (hEq ▸ c.start_mem_support)
    let c0 := walkDownSubdiv c hmem hu_ne hu_ne
    have hc0_ne_nil : c0 ≠ .nil := by
      intro h0
      have hlen0 : c0.length = 0 := by rw [h0]; rfl
      rw [walkDownSubdiv_length] at hlen0
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at hlen0
    have hc0_edges_nd : c0.edges.Nodup := by
      have hnd := hc.edges_nodup
      rw [← (walkDownSubdiv_edges_map c hmem hu_ne hu_ne).1] at hnd
      exact List.Nodup.of_map _ hnd
    have hc0_supp_nd : c0.support.tail.Nodup := by
      have hnd := hc.support_nodup
      have hmap : c0.support.tail.map Fin.castSucc = c.support.tail := by
        rw [List.map_tail, walkDownSubdiv_support_map c hmem hu_ne hu_ne]
      rw [← hmap] at hnd
      exact List.Nodup.of_map _ hnd
    exact hT.isAcyclic c0 ⟨⟨⟨hc0_edges_nd⟩, hc0_ne_nil⟩, hc0_supp_nd⟩

/-- Segment partition obtained from `M` after subdividing edge `s(a, b) ∈ (M i₀).edges` at
`Fin.last (e + 1)`. -/
def subdivideSegPart {e s : ℕ} [DecidableEq (Fin s)]
    (M : Fin s → TreeSegment (Fin (e + 1))) (a b : Fin (e + 1)) (i₀ : Fin s) :
    Fin s → TreeSegment (Fin (e + 2)) :=
  fun i ↦
    if i = i₀ then
      ⟨(M i).startV.castSucc, (M i).endV.castSucc,
        (Sym2.map Fin.castSucc '' ((M i).edges \ {s(a, b)})) ∪
          {s(a.castSucc, Fin.last (e + 1)), s(Fin.last (e + 1), b.castSucc)}⟩
    else
      (M i).castSucc

/-- Subdividing an edge `(a, b)` of `M i₀` at an interior point
`f ∈ openSegment ℝ (T.pos a) (T.pos b)` preserves `IsNoncrossing`, `T.pointSet`,
`IsSegmentPartition`, and `totalForkMultiplicity`. -/
theorem subdivideEdge_spec {e s : ℕ} {T : GeometricTree (Fin (e + 1))}
    {M : Fin s → TreeSegment (Fin (e + 1))} (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M)
    {a b : Fin (e + 1)} (hab : T.graph.Adj a b) {i₀ : Fin s} (he_in : s(a, b) ∈ (M i₀).edges)
    {f : EuclideanSpace ℝ (Fin 2)} (hf : f ∈ openSegment ℝ (T.pos a) (T.pos b)) :
    let T' := T.subdivideEdge a b f
    let M' := subdivideSegPart M a b i₀
    T'.IsNoncrossing ∧
    IsSegmentPartition T' M' ∧
    T'.pointSet = T.pointSet ∧
    totalForkMultiplicity T' M' = totalForkMultiplicity T M := by
  classical
  let T' := T.subdivideEdge a b f
  let M' := subdivideSegPart M a b i₀
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  have hab_pos : T.pos a ≠ T.pos b := fun h ↦ hab.ne (hnc_raw.2.1 h)
  have hf_seg : f ∈ segment ℝ (T.pos a) (T.pos b) := openSegment_subset_segment ℝ _ _ hf
  have hseg_ab : segment ℝ (T.pos a) (T.pos b) =
      segment ℝ (T.pos a) f ∪ segment ℝ f (T.pos b) :=
    segment_eq_union_of_mem_segment hf_seg
  have hf_not_vert : ∀ u : Fin (e + 1), T.pos u ≠ f := fun u hEq ↦
    notMem_openSegment_edge_of_isNoncrossing hnc hab (hEq ▸ hf)
  have hnc_sub : ∀ (x y : Fin (e + 1)), T.graph.Adj x y → s(x, y) ≠ s(a, b) →
      SegmentsNoncrossing (T.pos x) (T.pos y) (T.pos a) f ∧
      SegmentsNoncrossing (T.pos x) (T.pos y) f (T.pos b) := by
    intro x y hxy hne
    have hbase := (segmentsNoncrossing_iff ..).mp (hnc_raw.2.2 x y a b hxy hab hne)
    have hsub : ∀ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
        segment ℝ p₁ p₂ ⊆ segment ℝ (T.pos a) (T.pos b) →
        (T.pos a ∈ ({p₁, p₂} : Set _) ∨ T.pos a ∉ segment ℝ p₁ p₂) →
        (T.pos b ∈ ({p₁, p₂} : Set _) ∨ T.pos b ∉ segment ℝ p₁ p₂) →
        SegmentsNoncrossing (T.pos x) (T.pos y) p₁ p₂ := by
      intro p₁ p₂ hsub ha_ok hb_ok
      rw [segmentsNoncrossing_iff]
      intro z ⟨hz1, hz2⟩
      have hmem := hbase ⟨hz1, hsub hz2⟩
      refine ⟨hmem.1, ?_⟩
      rcases hmem.2 with rfl | rfl
      · exact ha_ok.elim id (fun hn ↦ (hn hz2).elim)
      · exact hb_ok.elim id (fun hn ↦ (hn hz2).elim)
    have hb_not_af : T.pos b ∉ segment ℝ (T.pos a) f := by
      intro hb_in
      rcases hf with ⟨s₁, t₁, hs₁, ht₁, hst₁, hf_eq⟩
      rcases hb_in with ⟨s₂, t₂, hs₂, ht₂, hst₂, hb_eq⟩
      have hcomb : (s₂ + t₂ * s₁) • T.pos a + (t₂ * t₁) • T.pos b = T.pos b := by
        calc (s₂ + t₂ * s₁) • T.pos a + (t₂ * t₁) • T.pos b
            = s₂ • T.pos a + t₂ • (s₁ • T.pos a + t₁ • T.pos b) := by module
          _ = s₂ • T.pos a + t₂ • f := by rw [hf_eq]
          _ = T.pos b := hb_eq
      have hsub0 : (s₂ + t₂ * s₁) • (T.pos a - T.pos b) = 0 := by
        have hsum : s₂ + t₂ * s₁ + t₂ * t₁ = 1 := by linear_combination hst₂ + t₂ * hst₁
        have : (s₂ + t₂ * s₁) • (T.pos a - T.pos b) =
            ((s₂ + t₂ * s₁) • T.pos a + (t₂ * t₁) • T.pos b) - T.pos b := by
          have : t₂ * t₁ = 1 - (s₂ + t₂ * s₁) := by linarith
          rw [this]; module
        rw [this, hcomb, sub_self]
      have hc0 : s₂ + t₂ * s₁ = 0 :=
        (smul_eq_zero.mp hsub0).resolve_right (sub_ne_zero.mpr hab_pos)
      have hs2_0 : s₂ = 0 := by nlinarith
      have ht2_1 : t₂ = 1 := by linarith
      nlinarith
    have ha_not_fb : T.pos a ∉ segment ℝ f (T.pos b) := by
      intro ha_in
      rcases hf with ⟨s₁, t₁, hs₁, ht₁, hst₁, hf_eq⟩
      rcases ha_in with ⟨s₂, t₂, hs₂, ht₂, hst₂, ha_eq⟩
      have hcomb : (s₂ * s₁) • T.pos a + (s₂ * t₁ + t₂) • T.pos b = T.pos a := by
        calc (s₂ * s₁) • T.pos a + (s₂ * t₁ + t₂) • T.pos b
            = s₂ • (s₁ • T.pos a + t₁ • T.pos b) + t₂ • T.pos b := by module
          _ = s₂ • f + t₂ • T.pos b := by rw [hf_eq]
          _ = T.pos a := ha_eq
      have hsub0 : (s₂ * t₁ + t₂) • (T.pos b - T.pos a) = 0 := by
        have hsum : s₂ * s₁ + (s₂ * t₁ + t₂) = 1 := by linear_combination hst₂ + s₂ * hst₁
        have : (s₂ * t₁ + t₂) • (T.pos b - T.pos a) =
            ((s₂ * s₁) • T.pos a + (s₂ * t₁ + t₂) • T.pos b) - T.pos a := by
          have : s₂ * s₁ = 1 - (s₂ * t₁ + t₂) := by linarith
          rw [this]; module
        rw [this, hcomb, sub_self]
      have hc0 : s₂ * t₁ + t₂ = 0 :=
        (smul_eq_zero.mp hsub0).resolve_right (sub_ne_zero.mpr hab_pos.symm)
      have ht2_0 : t₂ = 0 := by nlinarith
      have hs2_1 : s₂ = 1 := by linarith
      nlinarith
    exact ⟨hsub (T.pos a) f (hseg_ab ▸ Set.subset_union_left) (Or.inl (Or.inl rfl))
        (Or.inr hb_not_af),
      hsub f (T.pos b) (hseg_ab ▸ Set.subset_union_right) (Or.inr ha_not_fb)
        (Or.inl (Or.inr rfl))⟩
  have hnc_af_fb : SegmentsNoncrossing (T.pos a) f f (T.pos b) := by
    rw [segmentsNoncrossing_iff]
    intro z ⟨hz1, hz2⟩
    rcases hf with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
    rcases hz1 with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
    rcases hz2 with ⟨s₂, t₂, hs₂, ht₂, hst₂, hz_eq⟩
    have hcoeff : (s₁ + t₁ * s₀ - s₂ * s₀) • (T.pos a - T.pos b) = 0 := by
      have hsum1 : (s₁ + t₁ * s₀) + t₁ * t₀ = 1 := by linear_combination hst₁ + t₁ * hst₀
      have hsum2 : s₂ * s₀ + (s₂ * t₀ + t₂) = 1 := by linear_combination hst₂ + s₂ * hst₀
      have hlhs : s₁ • T.pos a + t₁ • (s₀ • T.pos a + t₀ • T.pos b) =
          (s₁ + t₁ * s₀) • (T.pos a - T.pos b) + T.pos b := by
        have : t₁ * t₀ = 1 - (s₁ + t₁ * s₀) := by linarith
        rw [show s₁ • T.pos a + t₁ • (s₀ • T.pos a + t₀ • T.pos b) =
          (s₁ + t₁ * s₀) • T.pos a + (t₁ * t₀) • T.pos b by module, this]; module
      have hrhs : s₂ • (s₀ • T.pos a + t₀ • T.pos b) + t₂ • T.pos b =
          (s₂ * s₀) • (T.pos a - T.pos b) + T.pos b := by
        have : s₂ * t₀ + t₂ = 1 - s₂ * s₀ := by linarith
        rw [show s₂ • (s₀ • T.pos a + t₀ • T.pos b) + t₂ • T.pos b =
          (s₂ * s₀) • T.pos a + (s₂ * t₀ + t₂) • T.pos b by module, this]; module
      have heq' : (s₁ + t₁ * s₀) • (T.pos a - T.pos b) = (s₂ * s₀) • (T.pos a - T.pos b) := by
        have h := hz_eq.symm; rw [hlhs, hrhs] at h; exact add_right_cancel h
      rw [sub_smul, heq', sub_self]
    have hc0 : s₁ + t₁ * s₀ = s₂ * s₀ :=
      sub_eq_zero.mp ((smul_eq_zero.mp hcoeff).resolve_right (sub_ne_zero.mpr hab_pos))
    -- Since `t₁ ≤ 1`, `s₂ ≤ 1`, `s₁ = 1 - t₁ ≥ 0`, `s₁ + t₁ * s₀ ≥ s₀ ≥ s₂ * s₀` forces `s₁ = 0`,
    -- `t₁ = 1`, `s₂ = 1`, `t₂ = 0`, hence `z = f`!
    have hs1_0 : s₁ = 0 := by nlinarith
    have ht1_1 : t₁ = 1 := by linarith
    subst hs1_0; subst ht1_1
    simp
  have hnc' : T'.IsNoncrossing := by
    rw [GeometricTree.isNoncrossing_iff]
    refine ⟨GeometricTree.isTree_subdivideEdge hnc_raw.1 hab f, ?_, ?_⟩
    · intro u v hEq
      refine Fin.lastCases (fun hEq ↦ ?_) (fun i hEq ↦ ?_) u hEq
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j hEq ↦ ?_) v hEq
        simp only [GeometricTree.subdivideEdge_pos_last,
          GeometricTree.subdivideEdge_pos_castSucc, T'] at hEq
        exact (hf_not_vert j hEq.symm).elim
      · refine Fin.lastCases (fun hEq ↦ ?_) (fun j hEq ↦ ?_) v hEq
        · simp only [GeometricTree.subdivideEdge_pos_last,
            GeometricTree.subdivideEdge_pos_castSucc, T'] at hEq
          exact (hf_not_vert i hEq).elim
        · simp only [GeometricTree.subdivideEdge_pos_castSucc, T'] at hEq
          exact congrArg Fin.castSucc (hnc_raw.2.1 hEq)
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
      rw [GeometricTree.subdivideEdge_adj_iff] at h₁ h₂
      rcases h₁ with ⟨x₁, y₁, rfl, rfl, hxy₁, hne₁⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨x₂, y₂, rfl, rfl, hxy₂, hne₂⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, T']
        exact hnc_raw.2.2 x₁ y₁ x₂ y₂ hxy₁ hxy₂ (fun hEq ↦ hne (by
          simpa using congrArg (Sym2.map Fin.castSucc) hEq))
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact (hnc_sub x₁ y₁ hxy₁ hne₁).1
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact (hnc_sub x₁ y₁ hxy₁ hne₁).1.swap_right
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact (hnc_sub x₁ y₁ hxy₁ hne₁).2.swap_right
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact (hnc_sub x₁ y₁ hxy₁ hne₁).2
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact (hnc_sub x₂ y₂ hxy₂ hne₂).1.symm
      · exact (hne rfl).elim
      · exact (hne Sym2.eq_swap).elim
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact hnc_af_fb.swap_right
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact hnc_af_fb
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact (hnc_sub x₂ y₂ hxy₂ hne₂).1.symm.swap_left
      · exact (hne Sym2.eq_swap).elim
      · exact (hne rfl).elim
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact hnc_af_fb.swap_left.swap_right
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact hnc_af_fb.swap_left
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact (hnc_sub x₂ y₂ hxy₂ hne₂).2.symm.swap_left
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact hnc_af_fb.symm.swap_left
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact hnc_af_fb.symm.swap_left.swap_right
      · exact (hne rfl).elim
      · exact (hne Sym2.eq_swap).elim
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact (hnc_sub x₂ y₂ hxy₂ hne₂).2.symm
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact hnc_af_fb.symm
      · simp only [GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_last,
          T']
        exact hnc_af_fb.symm.swap_right
      · exact (hne Sym2.eq_swap).elim
      · exact (hne rfl).elim
  have hpts : T'.pointSet = T.pointSet := by
    ext z
    simp only [GeometricTree.mem_pointSet_iff]
    constructor
    · rintro (⟨v, rfl⟩ | ⟨u, v, huv, hz⟩)
      · refine Fin.lastCases ?_ (fun i ↦ Or.inl ⟨i, by simp [T']⟩) v
        exact Or.inr ⟨a, b, hab, by simpa [T'] using hf_seg⟩
      · rw [GeometricTree.subdivideEdge_adj_iff] at huv
        rcases huv with ⟨x, y, rfl, rfl, hxy, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨x, y, hxy, by simpa [T'] using hz⟩
        · exact Or.inr ⟨a, b, hab, hseg_ab ▸ Or.inl (by simpa [T'] using hz)⟩
        · exact Or.inr ⟨a, b, hab, hseg_ab ▸ Or.inl (by simpa [T', segment_symm] using hz)⟩
        · exact Or.inr ⟨a, b, hab, hseg_ab ▸ Or.inr (by simpa [T', segment_symm] using hz)⟩
        · exact Or.inr ⟨a, b, hab, hseg_ab ▸ Or.inr (by simpa [T'] using hz)⟩
    · rintro (⟨i, rfl⟩ | ⟨x, y, hxy, hz⟩)
      · exact Or.inl ⟨i.castSucc, by simp [T']⟩
      · by_cases hEq : s(x, y) = s(a, b)
        · have hseg_eq : segment ℝ (T.pos x) (T.pos y) = segment ℝ (T.pos a) (T.pos b) := by
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact segment_symm ℝ _ _
          rw [hseg_eq, hseg_ab] at hz
          rcases hz with hz1 | hz2
          · exact Or.inr ⟨a.castSucc, Fin.last (e + 1), Or.inr (Or.inl ⟨rfl, rfl⟩),
              by simpa [T'] using hz1⟩
          · exact Or.inr ⟨Fin.last (e +
            1), b.castSucc, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
              by simpa [T'] using hz2⟩
        · exact Or.inr ⟨x.castSucc, y.castSucc, Or.inl ⟨x, y, rfl, rfl, hxy, hEq⟩,
            by simpa [T'] using hz⟩
  have hsym2_lift : ∀ e₀ : Sym2 (Fin (e + 1)),
      T'.sym2Segment (Sym2.map Fin.castSucc e₀) = T.sym2Segment e₀ := by
    intro e₀
    induction e₀ using Sym2.ind with
    | _ u v => simp [T']
  have hM'_start : ∀ i : Fin s, (M' i).startV = (M i).startV.castSucc := fun i ↦ by
    dsimp only [M', subdivideSegPart]; split_ifs <;> rfl
  have hM'_end : ∀ i : Fin s, (M' i).endV = (M i).endV.castSucc := fun i ↦ by
    dsimp only [M', subdivideSegPart]; split_ifs <;> rfl
  have hM' : IsSegmentPartition T' M' := by
    rw [isSegmentPartition_iff]
    refine ⟨fun i ↦ ?_, fun e₀ he₀ ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi := hM_raw.1 i
      refine ⟨by rw [hM'_start, hM'_end]; exact fun h ↦ hi.1 (Fin.castSucc_injective _ h),
        ?_, ?_, ?_⟩
      · dsimp only [M', subdivideSegPart]
        split_ifs with hi0
        · rintro e₁ (⟨e₂, ⟨he₂, hne₂⟩, rfl⟩ | he₁)
          · induction e₂ using Sym2.ind with
            | _ x y =>
              exact (SimpleGraph.mem_edgeSet ..).mpr
                (Or.inl ⟨x, y, rfl, rfl, (SimpleGraph.mem_edgeSet ..).mp (hi.2.1 he₂), hne₂⟩)
          · rcases he₁ with rfl | rfl
            · exact (SimpleGraph.mem_edgeSet ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact (SimpleGraph.mem_edgeSet ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
        · rintro _ ⟨e₂, he₂, rfl⟩
          have hne₂ : e₂ ≠ s(a, b) := fun hEq ↦ by
            subst hEq
            have hu := (hM_raw.2.1 s(a, b) ((SimpleGraph.mem_edgeSet ..).mpr hab)).unique he₂ he_in
            exact hi0 hu
          induction e₂ using Sym2.ind with
          | _ x y =>
            exact (SimpleGraph.mem_edgeSet ..).mpr
              (Or.inl ⟨x, y, rfl, rfl, (SimpleGraph.mem_edgeSet ..).mp (hi.2.1 he₂), hne₂⟩)
      · dsimp only [M', subdivideSegPart]
        split_ifs
        · exact ⟨s(a.castSucc, Fin.last (e + 1)), Or.inr (Or.inl rfl)⟩
        · exact hi.2.2.1.image _
      · rw [hM'_start, hM'_end, GeometricTree.subdivideEdge_pos_castSucc,
          GeometricTree.subdivideEdge_pos_castSucc, ← hi.2.2.2]
        dsimp only [M', subdivideSegPart]
        split_ifs with hi0
        · subst hi0
          ext z
          simp only [Set.mem_iUnion, Set.mem_union, Set.mem_image, Set.mem_sdiff,
            Set.mem_singleton_iff, Set.mem_insert_iff, exists_prop]
          constructor
          · rintro ⟨e₁, (⟨e₂, ⟨he₂, _⟩, rfl⟩ | (rfl | rfl)), hz⟩
            · exact ⟨e₂, he₂, by rwa [hsym2_lift] at hz⟩
            · exact ⟨s(a, b), he_in, by
                rw [GeometricTree.sym2Segment_mk, hseg_ab]
                exact Or.inl (by simpa [T'] using hz)⟩
            · exact ⟨s(a, b), he_in, by
                rw [GeometricTree.sym2Segment_mk, hseg_ab]
                exact Or.inr (by simpa [T'] using hz)⟩
          · rintro ⟨e₂, he₂, hz⟩
            by_cases hEq : e₂ = s(a, b)
            · subst hEq
              rw [GeometricTree.sym2Segment_mk, hseg_ab] at hz
              rcases hz with hz1 | hz2
              · exact ⟨s(a.castSucc, Fin.last (e + 1)), Or.inr (Or.inl rfl),
                  by simpa [T'] using hz1⟩
              · exact ⟨s(Fin.last (e + 1), b.castSucc), Or.inr (Or.inr rfl),
                  by simpa [T'] using hz2⟩
            · exact ⟨Sym2.map Fin.castSucc e₂, Or.inl ⟨e₂, ⟨he₂, hEq⟩, rfl⟩,
                by rwa [hsym2_lift]⟩
        · simp only [TreeSegment.castSucc, Set.biUnion_image, hsym2_lift]
    · induction e₀ using Sym2.ind with
      | _ u v =>
        have huv : T'.graph.Adj u v := (SimpleGraph.mem_edgeSet ..).mp he₀
        rw [GeometricTree.subdivideEdge_adj_iff] at huv
        rcases huv with ⟨x, y, rfl, rfl, hxy, hne_ab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨j₀, hj₀_mem, hj₀_uniq⟩ :=
            hM_raw.2.1 s(x, y) ((SimpleGraph.mem_edgeSet ..).mpr hxy)
          refine ⟨j₀, ?_, fun k hk ↦ ?_⟩
          · dsimp only [M', subdivideSegPart]
            split_ifs
            · exact Or.inl ⟨s(x, y), ⟨hj₀_mem, hne_ab⟩, rfl⟩
            · exact ⟨s(x, y), hj₀_mem, rfl⟩
          · dsimp only [M', subdivideSegPart] at hk
            split_ifs at hk
            · rcases hk with ⟨e₂, ⟨he₂, _⟩, hEq⟩ | (hEq | hEq)
              · have hEq' : Sym2.map Fin.castSucc e₂ = Sym2.map Fin.castSucc s(x, y) := hEq
                exact hj₀_uniq k (Sym2.map.injective (Fin.castSucc_injective _) hEq' ▸ he₂)
              · have hm : Fin.last (e + 1) ∈ s(x.castSucc, y.castSucc) := by
                  rw [hEq]; exact Sym2.mem_mk_right _ _
                rcases Sym2.mem_iff.mp hm with h1 | h1 <;>
                  exact ((Fin.castSucc_lt_last _).ne' h1).elim
              · rw [Set.mem_singleton_iff] at hEq
                have hm : Fin.last (e + 1) ∈ s(x.castSucc, y.castSucc) := by
                  rw [hEq]; exact Sym2.mem_mk_left _ _
                rcases Sym2.mem_iff.mp hm with h1 | h1 <;>
                  exact ((Fin.castSucc_lt_last _).ne' h1).elim
            · rcases hk with ⟨e₂, he₂, hEq⟩
              have hEq' : Sym2.map Fin.castSucc e₂ = Sym2.map Fin.castSucc s(x, y) := hEq
              exact hj₀_uniq k (Sym2.map.injective (Fin.castSucc_injective _) hEq' ▸ he₂)
        · refine ⟨i₀, by simp [M', subdivideSegPart], fun k hk ↦ ?_⟩
          by_contra hne
          simp only [M', subdivideSegPart, hne, ↓reduceIte, TreeSegment.castSucc,
            Set.mem_image] at hk
          rcases hk with ⟨e₂, _, hEq⟩
          induction e₂ using Sym2.ind with
          | _ x y =>
            have hm : Fin.last (e + 1) ∈ s(x.castSucc, y.castSucc) := by
              change Fin.last (e + 1) ∈ Sym2.map Fin.castSucc s(x, y)
              rw [hEq]; exact Sym2.mem_mk_right _ _
            rcases Sym2.mem_iff.mp hm with h1 | h1 <;> exact ((Fin.castSucc_lt_last _).ne' h1).elim
        · refine ⟨i₀, by simp [M', subdivideSegPart, Sym2.eq_swap], fun k hk ↦ ?_⟩
          by_contra hne
          simp only [M', subdivideSegPart, hne, ↓reduceIte, TreeSegment.castSucc,
            Set.mem_image] at hk
          rcases hk with ⟨e₂, _, hEq⟩
          induction e₂ using Sym2.ind with
          | _ x y =>
            have hm : Fin.last (e + 1) ∈ s(x.castSucc, y.castSucc) := by
              change Fin.last (e + 1) ∈ Sym2.map Fin.castSucc s(x, y)
              rw [hEq]; exact Sym2.mem_mk_left _ _
            rcases Sym2.mem_iff.mp hm with h1 | h1 <;> exact ((Fin.castSucc_lt_last _).ne' h1).elim
        · refine ⟨i₀, by simp [M', subdivideSegPart, Sym2.eq_swap], fun k hk ↦ ?_⟩
          by_contra hne
          simp only [M', subdivideSegPart, hne, ↓reduceIte, TreeSegment.castSucc,
            Set.mem_image] at hk
          rcases hk with ⟨e₂, _, hEq⟩
          induction e₂ using Sym2.ind with
          | _ x y =>
            have hm : Fin.last (e + 1) ∈ s(x.castSucc, y.castSucc) := by
              change Fin.last (e + 1) ∈ Sym2.map Fin.castSucc s(x, y)
              rw [hEq]; exact Sym2.mem_mk_right _ _
            rcases Sym2.mem_iff.mp hm with h1 | h1 <;> exact ((Fin.castSucc_lt_last _).ne' h1).elim
        · refine ⟨i₀, by simp [M', subdivideSegPart], fun k hk ↦ ?_⟩
          by_contra hne
          simp only [M', subdivideSegPart, hne, ↓reduceIte, TreeSegment.castSucc,
            Set.mem_image] at hk
          rcases hk with ⟨e₂, _, hEq⟩
          induction e₂ using Sym2.ind with
          | _ x y =>
            have hm : Fin.last (e + 1) ∈ s(x.castSucc, y.castSucc) := by
              change Fin.last (e + 1) ∈ Sym2.map Fin.castSucc s(x, y)
              rw [hEq]; exact Sym2.mem_mk_left _ _
            rcases Sym2.mem_iff.mp hm with h1 | h1 <;> exact ((Fin.castSucc_lt_last _).ne' h1).elim
    · rw [hM'_start, hM'_end, hM'_start, hM'_end, GeometricTree.subdivideEdge_pos_castSucc,
        GeometricTree.subdivideEdge_pos_castSucc, GeometricTree.subdivideEdge_pos_castSucc,
        GeometricTree.subdivideEdge_pos_castSucc]
      exact hM_raw.2.2 i j hij
  have hfork_last : ¬ IsFork T' M' (Fin.last (e + 1)) := by
    intro hf
    rcases (isFork_iff T' M' _).mp hf with ⟨_, _, j, _, hj⟩
    rw [hM'_start, hM'_end] at hj
    exact hj.elim (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne'
  have htf : totalForkMultiplicity T' M' = totalForkMultiplicity T M := by
    rw [totalForkMultiplicity_eq_sum, totalForkMultiplicity_eq_sum, Fin.sum_univ_castSucc,
      forkMultiplicity_eq_zero hfork_last, add_zero]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpos_iff : ∀ i : Fin s,
        HasForkBranchPos T' M' i u.castSucc ↔ HasForkBranchPos T M i u := by
      intro i
      simp only [hasForkBranchPos_iff, hM'_start, hM'_end,
        GeometricTree.subdivideEdge_pos_castSucc, Fin.castSucc_inj, T']
    have hneg_iff : ∀ i : Fin s,
        HasForkBranchNeg T' M' i u.castSucc ↔ HasForkBranchNeg T M i u := by
      intro i
      simp only [hasForkBranchNeg_iff, hM'_start, hM'_end,
        GeometricTree.subdivideEdge_pos_castSucc, Fin.castSucc_inj, T']
    have hfork_iff : IsFork T' M' u.castSucc ↔ IsFork T M u := by
      simp only [isFork_iff, hM'_start, hM'_end, GeometricTree.subdivideEdge_pos_castSucc,
        Fin.castSucc_inj, T']
    by_cases hf : IsFork T M u
    · rcases (isFork_iff T M u).mp hf with ⟨i, hi_in, j, hji, hj⟩
      have hi_in' : T'.pos u.castSucc ∈ openSegment ℝ (T'.pos (M' i).startV) (T'.pos (M' i).endV)
        := by
        simpa only [hM'_start, hM'_end, GeometricTree.subdivideEdge_pos_castSucc, T'] using hi_in
      have hbr' : ∃ j : Fin s, j ≠ i ∧ (u.castSucc = (M' j).startV ∨ u.castSucc = (M' j).endV) :=
        ⟨j, hji, by simpa only [hM'_start, hM'_end, Fin.castSucc_inj] using hj⟩
      by_cases h2 : HasForkBranchPos T M i u ∧ HasForkBranchNeg T M i u
      · rw [forkMultiplicity_eq_two hM' hi_in' ((hpos_iff i).mpr h2.1) ((hneg_iff i).mpr h2.2),
          forkMultiplicity_eq_two hM hi_in h2.1 h2.2]
      · have h2' : ¬ (HasForkBranchPos T' M' i u.castSucc ∧ HasForkBranchNeg T' M' i u.castSucc) :=
          fun h ↦ h2 ⟨(hpos_iff i).mp h.1, (hneg_iff i).mp h.2⟩
        rw [forkMultiplicity_eq_one hM' hi_in' hbr' h2',
          forkMultiplicity_eq_one hM hi_in ⟨j, hji, hj⟩ h2]
    · rw [forkMultiplicity_eq_zero (mt hfork_iff.mp hf), forkMultiplicity_eq_zero hf]
  exact ⟨hnc', hM', hpts, htf⟩

/-- Unified attachment of a new segment `f—q` at any point `f ∈ T.pointSet` whose closed segment
`segment ℝ f q` meets `T.pointSet` only at `f`: either `f` is already a vertex of `T` (calling
`attachNewSegAtVertex_spec`) or `f` lies in the open interior of a tree edge (subdividing it first).
Returns a noncrossing tree `T'` with `s + 1` segments, `totalForkMultiplicity ≤ old + 1`,
`T'.pointSet = T.pointSet ∪ segment ℝ f q`, and a vertex-embedding `ι` preserving all old vertex
positions (plus `vq` at `q` with unique neighbor at `f`). -/
theorem attachSegAtPoint_spec {e s : ℕ} {T : GeometricTree (Fin (e + 1))}
    {M : Fin s → TreeSegment (Fin (e + 1))} (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M)
    {f q : EuclideanSpace ℝ (Fin 2)} (hf : f ∈ T.pointSet) (hfq : f ≠ q)
    (hinter : segment ℝ f q ∩ T.pointSet = {f}) :
    ∃ (e' : ℕ) (T' : GeometricTree (Fin (e' + 1))) (M' : Fin (s + 1) → TreeSegment (Fin (e' + 1)))
      (vq vf : Fin (e' + 1)) (ι : Fin (e + 1) → Fin (e' + 1)),
      T'.IsNoncrossing ∧
      IsSegmentPartition T' M' ∧
      T'.pointSet = T.pointSet ∪ segment ℝ f q ∧
      totalForkMultiplicity T' M' ≤ totalForkMultiplicity T M + 1 ∧
      T'.pos vq = q ∧ T'.pos vf = f ∧
      T'.graph.Adj vf vq ∧ (∀ u, T'.graph.Adj u vq → u = vf) ∧
      (∀ i : Fin (e + 1), T'.pos (ι i) = T.pos i) ∧
      (∀ w : Fin (e' + 1), T'.pos w = q ∨ T'.pos w = f ∨ ∃ i : Fin (e + 1), T'.pos w = T.pos i) ∧
      (∀ (v : Fin (e + 1)) (w : Fin (e + 1)), T.pos v ≠ f →
        T.graph.Adj w v → (∀ u, T.graph.Adj u v → u = w) →
        ∃ w' : Fin (e' + 1), T'.graph.Adj w' (ι v) ∧ (∀ u', T'.graph.Adj u' (ι v) → u' = w') ∧
          T'.pos w' ∈ segment ℝ (T.pos w) (T.pos v) ∧ T'.pos w' ≠ T.pos v) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  by_cases hv : ∃ u : Fin (e + 1), T.pos u = f
  · obtain ⟨u, rfl⟩ := hv
    have hsp := attachNewSegAtVertex_spec hnc hM hfq hinter
    refine ⟨e + 1, T.addLeaf u q, attachNewSegPart M u, Fin.last (e + 1), u.castSucc,
      Fin.castSucc, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, by simp, by simp,
      (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      fun w hw ↦ (GeometricTree.addLeaf_adj_last_iff T u q w).mp hw,
      fun i ↦ by simp, fun w ↦ Fin.lastCases (Or.inl (by simp)) (fun i ↦ Or.inr (Or.inr ⟨i,
        by simp⟩)) w,
      fun v w hvf hwv hdeg ↦ ?_⟩
    refine ⟨w.castSucc, (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨w, v, rfl, rfl, hwv⟩),
      fun u' hu' ↦ ?_, by simp [left_mem_segment], by
        simp only [GeometricTree.addLeaf_pos_castSucc, ne_eq]
        exact fun h ↦ hwv.ne (hnc_raw.2.1 h)⟩
    rw [GeometricTree.addLeaf_adj_iff] at hu'
    rcases hu' with ⟨a, b, rfl, hb, hab⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩
    · have hbv : b = v := Fin.castSucc_injective _ hb.symm
      subst hbv; exact congrArg Fin.castSucc (hdeg a hab)
    · exact ((Fin.castSucc_lt_last v).ne hbad).elim
    · exact (hvf (congrArg T.pos (Fin.castSucc_injective _ hbad))).elim
  · push Not at hv
    rcases (T.mem_pointSet_iff f).mp hf with ⟨u, hu⟩ | ⟨a, b, hab, hf_seg⟩
    · exact (hv u hu).elim
    · have hf_open : f ∈ openSegment ℝ (T.pos a) (T.pos b) := by
        rw [openSegment_eq_segment_sdiff (fun h ↦ hab.ne (hnc_raw.2.1 h))]
        exact ⟨hf_seg, by simp [Ne.symm (hv a), Ne.symm (hv b)]⟩
      obtain ⟨i₀, hi₀, _⟩ := hM_raw.2.1 s(a, b) ((SimpleGraph.mem_edgeSet ..).mpr hab)
      have hsub := subdivideEdge_spec hnc hM hab hi₀ hf_open
      let T1 := T.subdivideEdge a b f
      let M1 := subdivideSegPart M a b i₀
      have hinter1 : segment ℝ (T1.pos (Fin.last (e + 1))) q ∩ T1.pointSet =
          {T1.pos (Fin.last (e + 1))} := by
        simpa [T1, hsub.2.2.1] using hinter
      have hsp := attachNewSegAtVertex_spec hsub.1 hsub.2.1 (by simpa [T1] using hfq) hinter1
      refine ⟨e + 2, T1.addLeaf (Fin.last (e + 1)) q, attachNewSegPart M1 (Fin.last (e + 1)),
        Fin.last (e + 2), (Fin.last (e + 1)).castSucc, fun i ↦ i.castSucc.castSucc,
        hsp.1, hsp.2.1, ?_, by linarith [hsp.2.2.2.1, hsub.2.2.2], by simp, by simp [T1],
        (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        fun w hw ↦ (GeometricTree.addLeaf_adj_last_iff ..).mp hw,
        fun i ↦ by simp [T1], fun w ↦ ?_, fun v w hvf hwv hdeg ↦ ?_⟩
      · simpa [T1, hsub.2.2.1] using hsp.2.2.1
      · refine Fin.lastCases (Or.inl (by simp)) (fun w1 ↦
          Fin.lastCases (Or.inr (Or.inl (by simp [T1])))
            (fun i ↦ Or.inr (Or.inr ⟨i, by simp [T1]⟩)) w1) w
      · by_cases heq_ab : s(w, v) = s(a, b)
        · have hf_wv : f ∈ segment ℝ (T.pos w) (T.pos v) := by
            rcases Sym2.eq_iff.mp heq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hf_seg
            · rwa [segment_symm]
          have hadj_f : T1.graph.Adj (Fin.last (e + 1)) v.castSucc := by
            rcases Sym2.eq_iff.mp heq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          refine ⟨(Fin.last (e + 1)).castSucc,
            (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨_, _, rfl, rfl, hadj_f⟩),
            fun u' hu' ↦ ?_, by simpa [T1] using hf_wv, by simpa [T1] using hvf.symm⟩
          rw [GeometricTree.addLeaf_adj_iff] at hu'
          rcases hu' with ⟨x1, y1, rfl, hy1, hxy1⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩
          · have hy1_eq : y1 = v.castSucc := Fin.castSucc_injective _ hy1.symm
            subst hy1_eq
            rw [GeometricTree.subdivideEdge_adj_iff] at hxy1
            rcases hxy1 with ⟨x0, y0, rfl, hy0, hxy0, hne_e⟩ | ⟨_, hbad⟩ | ⟨rfl, _⟩ |
              ⟨_, hbad⟩ | ⟨rfl, _⟩
            · have hy0_eq : y0 = v := Fin.castSucc_injective _ hy0.symm
              subst hy0_eq
              exact (hne_e (hdeg x0 hxy0 ▸ heq_ab)).elim
            · exact ((Fin.castSucc_lt_last v).ne hbad).elim
            · rfl
            · exact ((Fin.castSucc_lt_last v).ne hbad).elim
            · rfl
          · exact ((Fin.castSucc_lt_last _).ne hbad).elim
          · exact ((Fin.castSucc_lt_last v).ne (Fin.castSucc_injective _ hbad)).elim
        · have hadj_w : T1.graph.Adj w.castSucc v.castSucc :=
            Or.inl ⟨w, v, rfl, rfl, hwv, heq_ab⟩
          refine ⟨w.castSucc.castSucc,
            (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨_, _, rfl, rfl, hadj_w⟩),
            fun u' hu' ↦ ?_, by simp [T1, left_mem_segment], by
              simp only [GeometricTree.addLeaf_pos_castSucc,
                GeometricTree.subdivideEdge_pos_castSucc, T1, ne_eq]
              exact fun h ↦ hwv.ne (hnc_raw.2.1 h)⟩
          rw [GeometricTree.addLeaf_adj_iff] at hu'
          rcases hu' with ⟨x1, y1, rfl, hy1, hxy1⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩
          · have hy1_eq : y1 = v.castSucc := Fin.castSucc_injective _ hy1.symm
            subst hy1_eq
            rw [GeometricTree.subdivideEdge_adj_iff] at hxy1
            rcases hxy1 with ⟨x0, y0, rfl, hy0, hxy0, _⟩ | ⟨_, hbad⟩ | ⟨rfl, hv_eq⟩ |
              ⟨_, hbad⟩ | ⟨rfl, hv_eq⟩
            · have hy0_eq : y0 = v := Fin.castSucc_injective _ hy0.symm
              subst hy0_eq
              exact congrArg (fun k : Fin (e + 1) ↦ k.castSucc.castSucc) (hdeg x0 hxy0)
            · exact ((Fin.castSucc_lt_last v).ne hbad).elim
            · have hva : v = a := Fin.castSucc_injective _ hv_eq
              subst hva
              exact (heq_ab (by rw [hdeg b hab.symm, Sym2.eq_swap])).elim
            · exact ((Fin.castSucc_lt_last v).ne hbad).elim
            · have hvb : v = b := Fin.castSucc_injective _ hv_eq
              subst hvb
              exact (heq_ab (by rw [hdeg a hab])).elim
          · exact ((Fin.castSucc_lt_last _).ne hbad).elim
          · exact ((Fin.castSucc_lt_last v).ne (Fin.castSucc_injective _ hbad)).elim

end SubdivideEdge

end Papers.arxiv_2303_04350
