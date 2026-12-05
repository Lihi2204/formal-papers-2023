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

public import Papers.arxiv_2303_04350.TreeEulerTour

import Papers.arxiv_2303_04350.CoveringPathsGPHelpers
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Segment Incidence and Exact Corner Count (`2s + t`) (`arXiv:2303.04350`, Section 4)

This module proves the exact corner-count identity along the planar Euler tour of a finite
noncrossing geometric tree `T` equipped with a minimal segment partition `M` into `s` segments
(`main.tex:446-449`):

* `IsStraightCorner`, `IsCornerDart`: characterizes straight (`180°`) vs. corner transitions in
  `nextDart T`.
* `noncrossing_pos_notMem_openSegment`, `treeSegment_edge_unitDir`, `treeSegment_incidence_at`:
  exact local incidence of each segment `M i` at every vertex `v`.
* `card_cornerDarts_at_vertex`, `card_cornerDarts_eq`: proves that the total number of corner
  darts equals `2 * s + totalForkMultiplicity T M`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

private lemma notMem_openSegment_left {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    a ∉ openSegment ℝ a b := fun h ↦ by
  rw [openSegment_eq_segment_sdiff hab] at h
  simp at h

private lemma notMem_openSegment_right {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    b ∉ openSegment ℝ a b := fun h ↦ by
  rw [openSegment_eq_segment_sdiff hab] at h
  simp at h

/-! ### Segment Incidence and Exact Corner Count (`2s + t`) -/

section CornerCount

/-- A dart `d = (u, v)` makes a **straight (`180°`) corner** at `v` if the next dart `(v, w)`
continues straight (`unitDir (T.pos v) (T.pos w) = -unitDir (T.pos v) (T.pos u)`). -/
def IsStraightCorner {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    (d : TreeDart T) : Prop :=
  unitDir (T.pos d.1.2) (T.pos (nextDart T d).1.2) = -unitDir (T.pos d.1.2) (T.pos d.1.1)

/-- Characterization of `IsStraightCorner`. -/
theorem isStraightCorner_iff {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    (d : TreeDart T) :
    IsStraightCorner T d ↔
      unitDir (T.pos d.1.2) (T.pos (nextDart T d).1.2) =
        -unitDir (T.pos d.1.2) (T.pos d.1.1) := Iff.rfl

/-- A dart `d = (u, v)` is a **corner dart** (produces a polygon vertex at `v`) if its transition
at `v` is not straight. -/
def IsCornerDart {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    (d : TreeDart T) : Prop :=
  ¬ IsStraightCorner T d

/-- Characterization of `IsCornerDart`. -/
theorem isCornerDart_iff {V : Type*} [Fintype V] [DecidableEq V] (T : GeometricTree V)
    (d : TreeDart T) :
    IsCornerDart T d ↔ ¬ IsStraightCorner T d := Iff.rfl

/-- In a noncrossing tree, no vertex position lies in the open segment of any edge. -/
theorem noncrossing_pos_notMem_openSegment {V : Type*} {T : GeometricTree V}
    (hnc : T.IsNoncrossing) {v x y : V} (hxy : T.graph.Adj x y) :
    T.pos v ∉ openSegment ℝ (T.pos x) (T.pos y) := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  intro hv
  have hvx : v ≠ x :=
    fun h ↦ by subst h; exact notMem_openSegment_left (fun hE ↦ hxy.ne (hnc_raw.2.1 hE)) hv
  have hvy : v ≠ y :=
    fun h ↦ by subst h; exact notMem_openSegment_right (fun hE ↦ hxy.ne (hnc_raw.2.1 hE)) hv
  -- Since `T` is connected and `v ≠ x`, `v` has at least one neighbor `u`.
  have ⟨u, hvu⟩ : ∃ u : V, T.graph.Adj v u := by
    cases p : (hnc_raw.1.connected v x).some with
    | nil => exact (hvx rfl).elim
    | cons h1 _ => exact ⟨_, h1⟩
  have hne_e : s(v, u) ≠ s(x, y) := fun hEq ↦ by
    have hmem : v ∈ s(x, y) := hEq ▸ Sym2.mem_mk_left v u
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact hvx rfl
    · exact hvy rfl
  have hseg := (segmentsNoncrossing_iff ..).mp (hnc_raw.2.2 v u x y hvu hxy hne_e)
  have hmem := hseg ⟨left_mem_segment ℝ _ _, openSegment_subset_segment ℝ _ _ hv⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem.2 with hEq | hEq
  · exact hvx (hnc_raw.2.1 hEq)
  · exact hvy (hnc_raw.2.1 hEq)

/-- Every edge `s(x, y)` belonging to segment `M i` lies on `segment (startV) (endV)` and has
direction `± unitDir (startV) (endV)`. -/
theorem treeSegment_edge_unitDir {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M)
    {i : Fin s} {x y : V} (hxy : s(x, y) ∈ (M i).edges) :
    T.pos x ∈ segment ℝ (T.pos (M i).startV) (T.pos (M i).endV) ∧
    T.pos y ∈ segment ℝ (T.pos (M i).startV) (T.pos (M i).endV) ∧
    (unitDir (T.pos x) (T.pos y) = unitDir (T.pos (M i).startV) (T.pos (M i).endV) ∨
     unitDir (T.pos x) (T.pos y) = -unitDir (T.pos (M i).startV) (T.pos (M i).endV)) := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  have hsub : segment ℝ (T.pos x) (T.pos y) ⊆ segment ℝ (T.pos (M i).startV) (T.pos (M i).endV)
    := by
    rw [← (hM_raw.1 i).2.2.2, ← GeometricTree.sym2Segment_mk]
    exact Set.subset_biUnion_of_mem (u := fun e ↦ T.sym2Segment e) hxy
  have hx : T.pos x ∈ segment ℝ (T.pos (M i).startV) (T.pos (M i).endV) :=
    hsub (left_mem_segment ℝ _ _)
  have hy : T.pos y ∈ segment ℝ (T.pos (M i).startV) (T.pos (M i).endV) :=
    hsub (right_mem_segment ℝ _ _)
  refine ⟨hx, hy, ?_⟩
  have hadj : T.graph.Adj x y := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 hxy)
  have hxy_ne : T.pos x ≠ T.pos y := fun h ↦ hadj.ne (hnc_raw.2.1 h)
  have hab_ne : T.pos (M i).startV ≠ T.pos (M i).endV := fun h ↦ (hM_raw.1 i).1 (hnc_raw.2.1 h)
  rcases hx with ⟨sx, tx, _, _, hsx, hxeq⟩
  rcases hy with ⟨sy, ty, _, _, hsy, hyeq⟩
  have hdiff : T.pos y - T.pos x = (ty - tx) • (T.pos (M i).endV - T.pos (M i).startV) := by
    rw [← hyeq, ← hxeq]
    have h1 : sy - sx = -(ty - tx) := by linarith
    calc sy • T.pos (M i).startV + ty • T.pos (M i).endV -
          (sx • T.pos (M i).startV + tx • T.pos (M i).endV)
        = (sy - sx) • T.pos (M i).startV + (ty - tx) • T.pos (M i).endV := by module
      _ = (ty - tx) • (T.pos (M i).endV - T.pos (M i).startV) := by rw [h1]; module
  have hdt_ne : ty - tx ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hdiff; exact hxy_ne (sub_eq_zero.mp hdiff).symm
  have hnorm_ab : 0 < ‖T.pos (M i).endV - T.pos (M i).startV‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne.symm)
  rcases lt_or_gt_of_ne hdt_ne with hneg | hpos
  · right
    rw [unitDir_eq, unitDir_eq, hdiff, norm_smul, Real.norm_of_nonpos hneg.le, smul_smul,
      ← neg_smul]
    congr 1
    field_simp [hneg.ne, hnorm_ab.ne']
  · left
    rw [unitDir_eq, unitDir_eq, hdiff, norm_smul, Real.norm_of_nonneg hpos.le, smul_smul]
    congr 1
    field_simp [hpos.ne', hnorm_ab.ne']

/-- Local existence of an edge of `M i` incident to `v` in direction `dir` whenever
`T.pos v + t • dir` lies in `segment (startV) (endV)` for all sufficiently small `t > 0`. -/
private lemma exists_edge_in_dir_of_segment {V : Type*} [Finite V] {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M)
    {i : Fin s} {v : V} {dir : EuclideanSpace ℝ (Fin 2)} (hdir : ‖dir‖ = 1)
    (hray : ∃ ε₀ > 0, ∀ t : ℝ, 0 < t → t < ε₀ →
      T.pos v + t • dir ∈ segment ℝ (T.pos (M i).startV) (T.pos (M i).endV)) :
    ∃ w : V, s(v, w) ∈ (M i).edges ∧ unitDir (T.pos v) (T.pos w) = dir := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  obtain ⟨ε₀, hε₀, hmem_ray⟩ := hray
  -- Every edge `e ∈ (M i).edges` not incident to `v` is closed and misses `T.pos v`!
  let badEdges : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ e ∈ (M i).edges ∧ v ∉ e)
  have hdist_pos : ∃ δ > 0, ∀ e ∈ badEdges, ∀ z ∈ T.sym2Segment e, δ ≤ ‖z - T.pos v‖ := by
    have heach : ∀ e ∈ badEdges, ∃ δe > 0, ∀ z ∈ T.sym2Segment e, δe ≤ ‖z - T.pos v‖ := by
      intro e he
      obtain ⟨heM, hv_not⟩ := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : T.graph.Adj x y := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 heM)
        have hvx : v ≠ x := fun h ↦ hv_not (h ▸ Sym2.mem_mk_left x y)
        have hvy : v ≠ y := fun h ↦ hv_not (h ▸ Sym2.mem_mk_right x y)
        have hv_not_seg : T.pos v ∉ segment ℝ (T.pos x) (T.pos y) := by
          intro hmem
          have hxy_ne : T.pos x ≠ T.pos y := fun h ↦ hxy.ne (hnc_raw.2.1 h)
          have hopen : T.pos v ∈ openSegment ℝ (T.pos x) (T.pos y) := by
            rw [openSegment_eq_segment_sdiff hxy_ne]
            refine ⟨hmem, ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨fun h ↦ hvx (hnc_raw.2.1 h), fun h ↦ hvy (hnc_raw.2.1 h)⟩
          exact noncrossing_pos_notMem_openSegment hnc hxy hopen
        have hclosed : IsClosed (segment ℝ (T.pos x) (T.pos y)) := by
          have hseg_eq : segment ℝ (T.pos x) (T.pos y) =
              (fun t : ℝ ↦ (1 - t) • T.pos x + t • T.pos y) '' Set.Icc (0 : ℝ) 1 := by
            ext z; constructor
            · rintro ⟨s₀, t₀, hs₀, ht₀, hst, rfl⟩
              exact ⟨t₀, ⟨ht₀, by linarith⟩, by dsimp only; rw [show 1 - t₀ = s₀ by linarith]⟩
            · rintro ⟨t₀, ⟨ht0, ht1⟩, rfl⟩
              exact ⟨1 - t₀, t₀, by linarith, ht0, by ring, rfl⟩
          rw [hseg_eq]
          exact (isCompact_Icc.image (by fun_prop)).isClosed
        -- `Metric.isOpen_iff.mp hclosed.isOpen_compl` gives a ball around `T.pos v` disjoint from
        -- `segment`!
        obtain ⟨δe, hδe, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (T.pos v) hv_not_seg
        refine ⟨δe, hδe, fun z hz ↦ ?_⟩
        rw [GeometricTree.sym2Segment_mk] at hz
        by_contra hlt; push Not at hlt
        exact hball (Metric.mem_ball.mpr (by rwa [dist_eq_norm])) hz
    by_cases hempty : badEdges.Nonempty
    · choose f hf using heach
      let Sδ : Finset ℝ := badEdges.attach.image fun x ↦ f x.1 x.2
      have hSδ_ne : Sδ.Nonempty := by simpa [Sδ] using hempty.attach
      let δ : ℝ := Sδ.min' hSδ_ne
      have hδ_pos : 0 < δ := by
        obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem Sδ hSδ_ne)
        dsimp only [δ]; rw [← hEq]; exact (hf x.1 x.2).1
      refine ⟨δ, hδ_pos, fun e he z hz ↦ ?_⟩
      have hle : δ ≤ f e he := Finset.min'_le Sδ _ (Finset.mem_image.mpr
        ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩)
      exact hle.trans ((hf e he).2 z hz)
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact ⟨1, zero_lt_one, fun e he ↦ by rw [hempty] at he; exact (Finset.notMem_empty e he).elim⟩
  obtain ⟨δ, hδ, hbad⟩ := hdist_pos
  let t : ℝ := min (ε₀ / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε₀) (half_pos hδ)
  have ht_lt_ε : t < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have ht_lt_δ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hpt_mem : T.pos v + t • dir ∈ ⋃ e ∈ (M i).edges, T.sym2Segment e := by
    rw [(hM_raw.1 i).2.2.2]; exact hmem_ray t ht_pos ht_lt_ε
  rw [Set.mem_iUnion₂] at hpt_mem
  obtain ⟨e, heM, hz_e⟩ := hpt_mem
  have hv_in_e : v ∈ e := by
    by_contra hnot
    have hge := hbad e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heM, hnot⟩) _ hz_e
    have hnorm : ‖(T.pos v + t • dir) - T.pos v‖ = t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hdir, mul_one]
    linarith
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv_in_e
  refine ⟨w, heM, ?_⟩
  simp only [GeometricTree.sym2Segment_mk] at hz_e
  have hvw : T.graph.Adj v w := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 heM)
  have hv_ne_w : T.pos v ≠ T.pos w := fun h ↦ hvw.ne (hnc_raw.2.1 h)
  rcases hz_e with ⟨a, b, ha, hb, hab, hEq⟩
  have hdiff : t • dir = b • (T.pos w - T.pos v) := by
    have h1 : a • T.pos v + b • T.pos w - T.pos v = t • dir := by rw [hEq]; abel
    have h2 : a - 1 = -b := by linarith
    calc t • dir = a • T.pos v + b • T.pos w - T.pos v := h1.symm
      _ = (a - 1) • T.pos v + b • T.pos w := by module
      _ = b • (T.pos w - T.pos v) := by rw [h2]; module
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [zero_smul] at hdiff
      have h0 : ‖t • dir‖ = 0 := by rw [hdiff, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hdir, mul_one] at h0; linarith
    · exact hb'
  have hnorm_eq : t = b * ‖T.pos w - T.pos v‖ := by
    have h1 := congrArg norm hdiff
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hdir, mul_one, norm_smul,
      Real.norm_of_nonneg hb_pos.le] at h1
    exact h1
  have hwv : T.pos w - T.pos v = (b⁻¹ * t) • dir := by
    rw [mul_smul, hdiff, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
  rw [unitDir_eq, hwv, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hb_pos.le) ht_pos.le),
    hdir, mul_one, smul_smul, inv_mul_cancel₀ (mul_pos (inv_pos.mpr hb_pos) ht_pos).ne', one_smul]


/-- Exact incidence classification of a segment `M i` at a vertex `v`:
1. If `T.pos v ∈ openSegment a b`, `M i` has exactly 2 incident edges at `v`, in directions `±u_i`.
2. If `v = startV` (resp. `endV`), `M i` has exactly 1 incident edge at `v`, in direction `+u_i`
   (resp. `-u_i`).
3. Otherwise, `M i` has 0 incident edges at `v`. -/
theorem treeSegment_incidence_at {V : Type*} [Finite V] {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M)
    (i : Fin s) (v : V) :
    let a := T.pos (M i).startV
    let b := T.pos (M i).endV
    let u := unitDir a b
    (T.pos v ∈ openSegment ℝ a b →
      ∃ w₁ w₂ : V, s(v, w₁) ∈ (M i).edges ∧ s(v, w₂) ∈ (M i).edges ∧
        unitDir (T.pos v) (T.pos w₁) = u ∧ unitDir (T.pos v) (T.pos w₂) = -u ∧
        ∀ w : V, s(v, w) ∈ (M i).edges → w = w₁ ∨ w = w₂) ∧
    (v = (M i).startV →
      ∃ w₁ : V, s(v, w₁) ∈ (M i).edges ∧ unitDir (T.pos v) (T.pos w₁) = u ∧
        ∀ w : V, s(v, w) ∈ (M i).edges → w = w₁) ∧
    (v = (M i).endV →
      ∃ w₂ : V, s(v, w₂) ∈ (M i).edges ∧ unitDir (T.pos v) (T.pos w₂) = -u ∧
        ∀ w : V, s(v, w) ∈ (M i).edges → w = w₂) ∧
    (v ≠ (M i).startV → v ≠ (M i).endV → T.pos v ∉ openSegment ℝ a b →
      ∀ w : V, s(v, w) ∉ (M i).edges) := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  intro a b u
  have hab_ne : a ≠ b := fun h ↦ (hM_raw.1 i).1 (hnc_raw.2.1 h)
  have hnorm_ab : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne.symm)
  have hu_norm : ‖u‖ = 1 := norm_unitDir hab_ne
  have huneg_norm : ‖-u‖ = 1 := by rw [norm_neg, hu_norm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv_open
    rcases hv_open with ⟨s₀, t₀, hs₀, ht₀, hst, hveq⟩
    have hv_ray_pos :
        ∃ ε₀ : ℝ, ε₀ > 0 ∧ ∀ t : ℝ, 0 < t → t < ε₀ → T.pos v + t • u ∈ segment ℝ a b := by
      refine ⟨s₀ * ‖b - a‖, mul_pos hs₀ hnorm_ab, fun t ht hlt ↦ ?_⟩
      let δ := t / ‖b - a‖
      have hδ_pos : 0 < δ := div_pos ht hnorm_ab
      have hδ_lt : δ < s₀ := (div_lt_iff₀ hnorm_ab).mpr hlt
      refine ⟨s₀ - δ, t₀ + δ, by linarith, by linarith, by linarith, ?_⟩
      rw [← hveq]
      have h1 : t • u = δ • (b - a) := by
        rw [show u = (‖b - a‖)⁻¹ • (b - a) from unitDir_eq a b, smul_smul]
        congr 1
      rw [h1]; module
    have hv_ray_neg :
        ∃ ε₀ : ℝ, ε₀ > 0 ∧ ∀ t : ℝ, 0 < t → t < ε₀ → T.pos v + t • (-u) ∈ segment ℝ a b := by
      refine ⟨t₀ * ‖b - a‖, mul_pos ht₀ hnorm_ab, fun t ht hlt ↦ ?_⟩
      let δ := t / ‖b - a‖
      have hδ_pos : 0 < δ := div_pos ht hnorm_ab
      have hδ_lt : δ < t₀ := (div_lt_iff₀ hnorm_ab).mpr hlt
      refine ⟨s₀ + δ, t₀ - δ, by linarith, by linarith, by linarith, ?_⟩
      rw [← hveq]
      have h1 : t • (-u) = (-δ) • (b - a) := by
        rw [show u = (‖b - a‖)⁻¹ • (b - a) from unitDir_eq a b, smul_neg, smul_smul, ← neg_smul]
        congr 1
      rw [h1]; module
    obtain ⟨w₁, hw₁M, hw₁u⟩ := exists_edge_in_dir_of_segment hnc hM hu_norm hv_ray_pos
    obtain ⟨w₂, hw₂M, hw₂u⟩ := exists_edge_in_dir_of_segment hnc hM huneg_norm hv_ray_neg
    refine ⟨w₁, w₂, hw₁M, hw₂M, hw₁u, hw₂u, fun w hwM ↦ ?_⟩
    have hadj : T.graph.Adj v w := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 hwM)
    have hadj1 : T.graph.Adj v w₁ := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 hw₁M)
    have hadj2 : T.graph.Adj v w₂ := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 hw₂M)
    rcases (treeSegment_edge_unitDir hnc hM hwM).2.2 with hdir | hdir
    · left
      exact noncrossing_dirAngle_inj hnc hadj hadj1
        ((unitDir_eq_iff_dirAngle_eq (fun h ↦ hadj.ne (hnc_raw.2.1 h))
          (fun h ↦ hadj1.ne (hnc_raw.2.1 h))).mp (hdir.trans hw₁u.symm))
    · right
      exact noncrossing_dirAngle_inj hnc hadj hadj2
        ((unitDir_eq_iff_dirAngle_eq (fun h ↦ hadj.ne (hnc_raw.2.1 h))
          (fun h ↦ hadj2.ne (hnc_raw.2.1 h))).mp (hdir.trans hw₂u.symm))
  · rintro rfl
    have hv_ray : ∃ ε₀ : ℝ, ε₀ > 0 ∧ ∀ t : ℝ, 0 < t → t < ε₀ → a + t • u ∈ segment ℝ a b := by
      refine ⟨‖b - a‖, hnorm_ab, fun t ht hlt ↦ ?_⟩
      let δ := t / ‖b - a‖
      refine ⟨1 - δ, δ, by linarith [(div_lt_one hnorm_ab).mpr hlt],
        (div_pos ht hnorm_ab).le, by ring, ?_⟩
      have h1 : t • u = δ • (b - a) := by
        rw [show u = (‖b - a‖)⁻¹ • (b - a) from unitDir_eq a b, smul_smul]
        congr 1
      rw [h1]; module
    obtain ⟨w₁, hw₁M, hw₁u⟩ := exists_edge_in_dir_of_segment hnc hM hu_norm hv_ray
    refine ⟨w₁, hw₁M, hw₁u, fun w hwM ↦ ?_⟩
    have hadj : T.graph.Adj (M i).startV w := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 hwM)
    have hadj1 : T.graph.Adj (M i).startV w₁ :=
      (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 hw₁M)
    rcases (treeSegment_edge_unitDir hnc hM hwM).2.2 with hdir | hdir
    · exact noncrossing_dirAngle_inj hnc hadj hadj1
        ((unitDir_eq_iff_dirAngle_eq (fun h ↦ hadj.ne (hnc_raw.2.1 h))
          (fun h ↦ hadj1.ne (hnc_raw.2.1 h))).mp (hdir.trans hw₁u.symm))
    · -- `unitDir a (T.pos w) = -u` impossible since `T.pos w ∈ segment a b`!
      exfalso
      rcases (treeSegment_edge_unitDir hnc hM hwM).2.1 with ⟨s₀, t₀, hs₀, ht₀, hst, hweq⟩
      have hdiff : T.pos w - a = t₀ • (b - a) := by
        rw [← hweq]; have : s₀ - 1 = -t₀ := by linarith
        calc s₀ • a + t₀ • b - a = (s₀ - 1) • a + t₀ • b := by module
          _ = t₀ • (b - a) := by rw [this]; module
      have h1 : inner ℝ (T.pos w - a) u = t₀ * ‖b - a‖ := by
        conv_lhs => rw [hdiff, sub_eq_norm_smul_unitDir a b]
        rw [smul_smul, real_inner_smul_left, show unitDir a b = u from rfl,
          real_inner_self_eq_norm_sq, hu_norm]; ring
      have h2 : inner ℝ (T.pos w - a) u = -‖T.pos w - a‖ := by
        conv_lhs => rw [sub_eq_norm_smul_unitDir a (T.pos w), hdir]
        rw [real_inner_smul_left, inner_neg_left,
          show unitDir (T.pos (M i).startV) (T.pos (M i).endV) = u from rfl,
          real_inner_self_eq_norm_sq, hu_norm]; ring
      have hpos : 0 < ‖T.pos w - a‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hadj.ne' (hnc_raw.2.1 h))
      nlinarith [mul_nonneg ht₀ hnorm_ab.le]
  · rintro rfl
    have hv_ray : ∃ ε₀ : ℝ, ε₀ > 0 ∧ ∀ t : ℝ, 0 < t → t < ε₀ → b + t • (-u) ∈ segment ℝ a b := by
      refine ⟨‖b - a‖, hnorm_ab, fun t ht hlt ↦ ?_⟩
      let δ := t / ‖b - a‖
      refine ⟨δ, 1 - δ, (div_pos ht hnorm_ab).le,
        by linarith [(div_lt_one hnorm_ab).mpr hlt], by ring, ?_⟩
      have h1 : t • (-u) = (-δ) • (b - a) := by
        rw [show u = (‖b - a‖)⁻¹ • (b - a) from unitDir_eq a b, smul_neg, smul_smul, ← neg_smul]
        congr 1
      rw [h1]; module
    obtain ⟨w₂, hw₂M, hw₂u⟩ := exists_edge_in_dir_of_segment hnc hM huneg_norm hv_ray
    refine ⟨w₂, hw₂M, hw₂u, fun w hwM ↦ ?_⟩
    have hadj : T.graph.Adj (M i).endV w := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 hwM)
    have hadj2 : T.graph.Adj (M i).endV w₂ :=
      (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 hw₂M)
    rcases (treeSegment_edge_unitDir hnc hM hwM).2.2 with hdir | hdir
    · exfalso
      rcases (treeSegment_edge_unitDir hnc hM hwM).2.1 with ⟨s₀, t₀, hs₀, ht₀, hst, hweq⟩
      have hdiff : T.pos w - b = (-s₀) • (b - a) := by
        rw [← hweq]; have : t₀ - 1 = -s₀ := by linarith
        calc s₀ • a + t₀ • b - b = s₀ • a + (t₀ - 1) • b := by module
          _ = (-s₀) • (b - a) := by rw [this]; module
      have h1 : inner ℝ (T.pos w - b) u = -s₀ * ‖b - a‖ := by
        conv_lhs => rw [hdiff, sub_eq_norm_smul_unitDir a b]
        rw [smul_smul, real_inner_smul_left, show unitDir a b = u from rfl,
          real_inner_self_eq_norm_sq, hu_norm]; ring
      have h2 : inner ℝ (T.pos w - b) u = ‖T.pos w - b‖ := by
        conv_lhs => rw [sub_eq_norm_smul_unitDir b (T.pos w), hdir]
        rw [real_inner_smul_left,
          show unitDir (T.pos (M i).startV) (T.pos (M i).endV) = u from rfl,
          real_inner_self_eq_norm_sq, hu_norm]; ring
      have hpos : 0 < ‖T.pos w - b‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hadj.ne' (hnc_raw.2.1 h))
      nlinarith [mul_nonneg hs₀ hnorm_ab.le]
    · exact noncrossing_dirAngle_inj hnc hadj hadj2
        ((unitDir_eq_iff_dirAngle_eq (fun h ↦ hadj.ne (hnc_raw.2.1 h))
          (fun h ↦ hadj2.ne (hnc_raw.2.1 h))).mp (hdir.trans hw₂u.symm))
  · intro hne1 hne2 hnot_open w hwM
    have hmem := (treeSegment_edge_unitDir hnc hM hwM).1
    have hopen : T.pos v ∈ openSegment ℝ a b := by
      rw [openSegment_eq_segment_sdiff hab_ne]
      refine ⟨hmem, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hne1 (hnc_raw.2.1 h), fun h ↦ hne2 (hnc_raw.2.1 h)⟩
    exact hnot_open hopen

/-- Merging two collinear segments `M i` and `M j` (`i ≠ j`) meeting at a shared endpoint `v`
(which does not lie in the open interior of any segment `M k`) produces a valid segment partition
of `T` with `s - 1` segments — impossible under `IsMinimalSegmentPartition`. -/
private lemma not_collinear_endpoints_of_minimal {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M)
    {v u w : V} {i j : Fin s} (hij : i ≠ j)
    (hvu : s(v, u) ∈ (M i).edges) (hvw : s(v, w) ∈ (M j).edges)
    (hnot_in : ∀ k : Fin s, T.pos v ∉ openSegment ℝ (T.pos (M k).startV) (T.pos (M k).endV))
    (hopp : unitDir (T.pos v) (T.pos w) = -unitDir (T.pos v) (T.pos u)) : False := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hmin_raw := (isMinimalSegmentPartition_iff T M).mp hmin
  have hM := hmin_raw.1
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  -- Extract the other endpoints `a` of `M i` and `b` of `M j` (since `v` is an endpoint of both).
  have hvi : v = (M i).startV ∨ v = (M i).endV := by
    have hmem := (treeSegment_edge_unitDir hnc hM hvu).1
    have hab : T.pos (M i).startV ≠ T.pos (M i).endV := fun h ↦ (hM_raw.1 i).1 (hnc_raw.2.1 h)
    by_contra hnot; push Not at hnot
    refine hnot_in i ?_
    rw [openSegment_eq_segment_sdiff hab]
    refine ⟨hmem, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hnot.1 (hnc_raw.2.1 h), fun h ↦ hnot.2 (hnc_raw.2.1 h)⟩
  have hvj : v = (M j).startV ∨ v = (M j).endV := by
    have hmem := (treeSegment_edge_unitDir hnc hM hvw).1
    have hab : T.pos (M j).startV ≠ T.pos (M j).endV := fun h ↦ (hM_raw.1 j).1 (hnc_raw.2.1 h)
    by_contra hnot; push Not at hnot
    refine hnot_in j ?_
    rw [openSegment_eq_segment_sdiff hab]
    refine ⟨hmem, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hnot.1 (hnc_raw.2.1 h), fun h ↦ hnot.2 (hnc_raw.2.1 h)⟩
  let a : V := if v = (M i).startV then (M i).endV else (M i).startV
  let b : V := if v = (M j).startV then (M j).endV else (M j).startV
  have ha_ne : a ≠ v := by
    rcases hvi with h1 | h1 <;> simp [a, h1, (hM_raw.1 i).1, (hM_raw.1 i).1.symm]
  have hb_ne : b ≠ v := by
    rcases hvj with h1 | h1 <;> simp [b, h1, (hM_raw.1 j).1, (hM_raw.1 j).1.symm]
  have hseg_i : segment ℝ (T.pos (M i).startV) (T.pos (M i).endV) =
    segment ℝ (T.pos v) (T.pos a) := by
    rcases hvi with h1 | h1
    · simp [a, h1]
    · have hne : v ≠ (M i).startV := fun h ↦ (hM_raw.1 i).1 (h.symm.trans h1)
      simp [a, hne, ← h1, segment_symm]
  have hseg_j : segment ℝ (T.pos (M j).startV) (T.pos (M j).endV) =
    segment ℝ (T.pos v) (T.pos b) := by
    rcases hvj with h1 | h1
    · simp [b, h1]
    · have hne : v ≠ (M j).startV := fun h ↦ (hM_raw.1 j).1 (h.symm.trans h1)
      simp [b, hne, ← h1, segment_symm]
  -- `unitDir v a = unitDir v u` and `unitDir v b = unitDir v w = -unitDir v u`!
  have hdir_a : unitDir (T.pos v) (T.pos a) = unitDir (T.pos v) (T.pos u) := by
    have hu_mem : T.pos u ∈ segment ℝ (T.pos v) (T.pos a) :=
      hseg_i ▸ (treeSegment_edge_unitDir hnc hM hvu).2.1
    have hva_ne : T.pos v ≠ T.pos a := fun h ↦ ha_ne (hnc_raw.2.1 h.symm)
    have hvu_ne : T.pos v ≠ T.pos u :=
      fun h ↦ ((SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 hvu)).ne (hnc_raw.2.1 h)
    rcases hu_mem with ⟨s₀, t₀, _, ht₀, hst, hueq⟩
    have hdiff : T.pos u - T.pos v = t₀ • (T.pos a - T.pos v) := by
      rw [← hueq]; have : s₀ - 1 = -t₀ := by linarith
      calc s₀ • T.pos v + t₀ • T.pos a - T.pos v = (s₀ - 1) • T.pos v + t₀ • T.pos a := by module
        _ = t₀ • (T.pos a - T.pos v) := by rw [this]; module
    have ht_pos : 0 < t₀ := lt_of_le_of_ne ht₀ (fun h0 ↦ by
      rw [← h0, zero_smul] at hdiff; exact hvu_ne (sub_eq_zero.mp hdiff).symm)
    rw [unitDir_eq, unitDir_eq, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le, smul_smul]
    congr 1; field_simp [ht_pos.ne', (norm_pos_iff.mpr (sub_ne_zero.mpr hva_ne.symm)).ne']
  have hdir_b : unitDir (T.pos v) (T.pos b) = -unitDir (T.pos v) (T.pos u) := by
    have hw_mem : T.pos w ∈ segment ℝ (T.pos v) (T.pos b) :=
      hseg_j ▸ (treeSegment_edge_unitDir hnc hM hvw).2.1
    have hvb_ne : T.pos v ≠ T.pos b := fun h ↦ hb_ne (hnc_raw.2.1 h.symm)
    have hvw_ne : T.pos v ≠ T.pos w :=
      fun h ↦ ((SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 j).2.1 hvw)).ne (hnc_raw.2.1 h)
    rcases hw_mem with ⟨s₀, t₀, _, ht₀, hst, hweq⟩
    have hdiff : T.pos w - T.pos v = t₀ • (T.pos b - T.pos v) := by
      rw [← hweq]; have : s₀ - 1 = -t₀ := by linarith
      calc s₀ • T.pos v + t₀ • T.pos b - T.pos v = (s₀ - 1) • T.pos v + t₀ • T.pos b := by module
        _ = t₀ • (T.pos b - T.pos v) := by rw [this]; module
    have ht_pos : 0 < t₀ := lt_of_le_of_ne ht₀ (fun h0 ↦ by
      rw [← h0, zero_smul] at hdiff; exact hvw_ne (sub_eq_zero.mp hdiff).symm)
    rw [← hopp, unitDir_eq, unitDir_eq, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le, smul_smul]
    congr 1; field_simp [ht_pos.ne', (norm_pos_iff.mpr (sub_ne_zero.mpr hvb_ne.symm)).ne']
  -- Hence `T.pos v ∈ openSegment (T.pos a) (T.pos b)` and
  -- `segment a b = segment v a ∪ segment v b`!
  have hva_pos : 0 < ‖T.pos a - T.pos v‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ha_ne (hnc_raw.2.1 h))
  have hvb_pos : 0 < ‖T.pos b - T.pos v‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hb_ne (hnc_raw.2.1 h))
  have hsum_pos : 0 < ‖T.pos a - T.pos v‖ + ‖T.pos b - T.pos v‖ := add_pos hva_pos hvb_pos
  have hv_in_ab : T.pos v ∈ openSegment ℝ (T.pos a) (T.pos b) := by
    let α := ‖T.pos b - T.pos v‖ / (‖T.pos a - T.pos v‖ + ‖T.pos b - T.pos v‖)
    let β := ‖T.pos a - T.pos v‖ / (‖T.pos a - T.pos v‖ + ‖T.pos b - T.pos v‖)
    refine ⟨α, β, div_pos hvb_pos hsum_pos, div_pos hva_pos hsum_pos,
      by simp only [α, β]; field_simp [hsum_pos.ne']; ring, ?_⟩
    have ha_eq : T.pos a - T.pos v = ‖T.pos a - T.pos v‖ • unitDir (T.pos v) (T.pos u) := by
      conv_lhs => rw [sub_eq_norm_smul_unitDir (T.pos v) (T.pos a), hdir_a]
    have hb_eq : T.pos b - T.pos v = (-‖T.pos b - T.pos v‖) • unitDir (T.pos v) (T.pos u) := by
      conv_lhs => rw [sub_eq_norm_smul_unitDir (T.pos v) (T.pos b), hdir_b]
      rw [smul_neg, neg_smul]
    have h0 : α • (T.pos a - T.pos v) + β • (T.pos b - T.pos v) = 0 := by
      rw [ha_eq, hb_eq, smul_smul, smul_smul, ← add_smul]
      have hcoef : α * ‖T.pos a - T.pos v‖ + β * (-‖T.pos b - T.pos v‖) = 0 := by
        simp only [α, β]; ring
      rw [hcoef, zero_smul]
    have hαβ : α + β = 1 := by simp only [α, β]; field_simp [hsum_pos.ne']; ring
    calc α • T.pos a + β • T.pos b
        = (α + β) • T.pos v + (α • (T.pos a - T.pos v) + β • (T.pos b - T.pos v)) := by module
      _ = T.pos v := by rw [hαβ, one_smul, h0, add_zero]
  have hab_ne : a ≠ b := fun hEq ↦ by
    rw [hEq, openSegment_same] at hv_in_ab
    exact hb_ne (hnc_raw.2.1 (Set.mem_singleton_iff.mp hv_in_ab).symm)
  have hseg_union : segment ℝ (T.pos v) (T.pos a) ∪ segment ℝ (T.pos v) (T.pos b) =
      segment ℝ (T.pos a) (T.pos b) := by
    apply Subset.antisymm
    · refine Set.union_subset ?_ ?_
      · rw [segment_symm]
        exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
          (openSegment_subset_segment ℝ _ _ hv_in_ab)
      · exact (convex_segment _ _).segment_subset (openSegment_subset_segment ℝ _ _ hv_in_ab)
          (right_mem_segment ℝ _ _)
    · intro z hz
      rcases hv_in_ab with ⟨α, β, hα, hβ, hαβ, hv_eq⟩
      rcases hz with ⟨s₀, t₀, hs₀, ht₀, hst, rfl⟩
      by_cases hle : t₀ ≤ β
      · -- `s₀ • a + t₀ • b ∈ segment v a`!
        refine Or.inl ⟨t₀ / β, 1 - t₀ / β, div_nonneg ht₀ hβ.le,
          by linarith [(div_le_one hβ).mpr hle], by ring, ?_⟩
        rw [← hv_eq]
        have h1 : t₀ / β * α + (1 - t₀ / β) = s₀ := by
          rw [show α = 1 - β by linarith, show s₀ = 1 - t₀ by linarith]
          field_simp [hβ.ne']; ring
        have h2 : t₀ / β * β = t₀ := div_mul_cancel₀ t₀ hβ.ne'
        calc (t₀ / β) • (α • T.pos a + β • T.pos b) + (1 - t₀ / β) • T.pos a
            = (t₀ / β * α + (1 - t₀ / β)) • T.pos a + (t₀ / β * β) • T.pos b := by module
          _ = s₀ • T.pos a + t₀ • T.pos b := by rw [h1, h2]
      · push Not at hle
        refine Or.inr ⟨s₀ / α, 1 - s₀ / α, div_nonneg hs₀ hα.le,
          by linarith [(div_le_one hα).mpr (by linarith : s₀ ≤ α)], by ring, ?_⟩
        rw [← hv_eq]
        have h1 : s₀ / α * α = s₀ := div_mul_cancel₀ s₀ hα.ne'
        have h2 : s₀ / α * β + (1 - s₀ / α) = t₀ := by
          rw [show β = 1 - α by linarith, show t₀ = 1 - s₀ by linarith]
          field_simp [hα.ne']; ring
        calc (s₀ / α) • (α • T.pos a + β • T.pos b) + (1 - s₀ / α) • T.pos b
            = (s₀ / α * α) • T.pos a + (s₀ / α * β + (1 - s₀ / α)) • T.pos b := by module
          _ = s₀ • T.pos a + t₀ • T.pos b := by rw [h1, h2]
  have hopen_ab : openSegment ℝ (T.pos a) (T.pos b) ⊆
      openSegment ℝ (T.pos v) (T.pos a) ∪ openSegment ℝ (T.pos v) (T.pos b) ∪ {T.pos v} := by
    intro z hz
    have hne_a : z ≠ T.pos a :=
      fun h ↦ by subst h; exact notMem_openSegment_left (fun hE ↦ hab_ne (hnc_raw.2.1 hE)) hz
    have hne_b : z ≠ T.pos b :=
      fun h ↦ by subst h; exact notMem_openSegment_right (fun hE ↦ hab_ne (hnc_raw.2.1 hE)) hz
    by_cases hzv : z = T.pos v
    · exact Or.inr hzv
    · have hz_u : z ∈ segment ℝ (T.pos v) (T.pos a) ∪ segment ℝ (T.pos v) (T.pos b) := by
        rw [hseg_union]; exact openSegment_subset_segment ℝ _ _ hz
      rcases hz_u with hza | hzb
      · refine Or.inl (Or.inl ?_)
        rw [openSegment_eq_segment_sdiff (fun h ↦ ha_ne (hnc_raw.2.1 h.symm))]
        exact ⟨hza, by simp [hzv, hne_a]⟩
      · refine Or.inl (Or.inr ?_)
        rw [openSegment_eq_segment_sdiff (fun h ↦ hb_ne (hnc_raw.2.1 h.symm))]
        exact ⟨hzb, by simp [hzv, hne_b]⟩
  -- Build a partition `M'` of size `s - 1` by dropping `j` and merging `M j` into `M i`!
  have hs_ge2 : 2 ≤ s := by
    have : ({i, j} : Finset (Fin s)).card ≤ Fintype.card (Fin s) :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hij, Fintype.card_fin] at this; exact this
  -- Reindex `Fin s \ {j}` via `j.succAbove` on `Fin (s - 1)`.
  let s' := s - 1
  have hs_eq : s' + 1 = s := by omega
  let eFin : Fin (s' + 1) ≃ Fin s := finCongr hs_eq
  let j0 : Fin (s' + 1) := eFin.symm j
  let i0 : Fin (s' + 1) := eFin.symm i
  have hij0 : i0 ≠ j0 := fun h ↦ hij (eFin.symm.injective h)
  let emb : Fin s' → Fin s := fun k ↦ eFin (j0.succAbove k)
  have hemb_inj : Function.Injective emb := eFin.injective.comp (Fin.succAbove_right_injective)
  have hemb_ne_j : ∀ k : Fin s', emb k ≠ j := fun k h ↦
    Fin.succAbove_ne j0 k (eFin.injective (h.trans (eFin.apply_symm_apply j).symm))
  have hi_in_range : ∃ k_i : Fin s', emb k_i = i := by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij0
    exact ⟨k, by simp [emb, hk, i0]⟩
  obtain ⟨k_i, hk_i⟩ := hi_in_range
  let M' : Fin s' → TreeSegment V := fun k ↦
    if k = k_i then ⟨a, b, (M i).edges ∪ (M j).edges⟩ else M (emb k)
  refine hmin_raw.2 s' (by omega) M' ((isSegmentPartition_iff T M').mpr ⟨?_, ?_, ?_⟩)
  · intro k
    by_cases hk : k = k_i
    · subst hk
      simp only [M', ite_true]
      refine ⟨hab_ne, Set.union_subset (hM_raw.1 i).2.1 (hM_raw.1 j).2.1,
        (hM_raw.1 i).2.2.1.mono Set.subset_union_left, ?_⟩
      rw [Set.biUnion_union, (hM_raw.1 i).2.2.2, (hM_raw.1 j).2.2.2, hseg_i, hseg_j, hseg_union]
    · simp only [M', ite_false, hk]; exact hM_raw.1 (emb k)
  · intro e he
    obtain ⟨idx, hidx, huniq⟩ := hM_raw.2.1 e he
    by_cases hidx_j : idx = j
    · subst hidx_j
      refine ⟨k_i, by simp [M', hidx], fun k hk ↦ ?_⟩
      by_cases hk' : k = k_i
      · exact hk'
      · simp only [M', ite_false, hk'] at hk
        exact (hemb_ne_j k (huniq (emb k) hk)).elim
    · have hidx_ne : eFin.symm idx ≠ j0 := fun h ↦ hidx_j (eFin.symm.injective h)
      obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hidx_ne
      have hemb_k0 : emb k₀ = idx := by simp [emb, hk₀]
      refine ⟨k₀, ?_, fun k hk ↦ ?_⟩
      · by_cases hk : k₀ = k_i
        · subst hk; simp only [M', ite_true]; exact Or.inl (by rw [← hk_i, hemb_k0]; exact hidx)
        · simp only [M', ite_false, hk]; rw [hemb_k0]; exact hidx
      · by_cases hkk : k = k_i
        · subst hkk; simp only [M', ite_true] at hk
          rcases hk with hi' | hj'
          · exact hemb_inj (hk_i.trans ((huniq i hi').trans hemb_k0.symm))
          · exact (hidx_j (huniq j hj').symm).elim
        · simp only [M', ite_false, hkk] at hk
          exact hemb_inj ((huniq (emb k) hk).trans hemb_k0.symm)
  · intro k₁ k₂ hne
    have hdisj_ki : ∀ k : Fin s', k ≠ k_i →
        openSegment ℝ (T.pos a) (T.pos b) ∩
          openSegment ℝ (T.pos (M (emb k)).startV) (T.pos (M (emb k)).endV) = ∅ := by
      intro k hk
      have hki : emb k ≠ i := fun h ↦ hk (hemb_inj (h.trans hk_i.symm))
      have hkj : emb k ≠ j := hemb_ne_j k
      ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz1 hz2
      rcases hopen_ab hz1 with (hza | hzb) | hzv
      · have hopen_i : openSegment ℝ (T.pos v) (T.pos a) =
            openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) := by
          rcases hvi with h1 | h1
          · simp [a, h1]
          · have hne' : v ≠ (M i).startV := fun h ↦ (hM_raw.1 i).1 (h.symm.trans h1)
            simp [a, hne', ← h1, openSegment_symm]
        have : z ∈ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) ∩
            openSegment ℝ (T.pos (M (emb k)).startV) (T.pos (M (emb k)).endV) :=
          ⟨hopen_i ▸ hza, hz2⟩
        rw [hM_raw.2.2 i (emb k) hki.symm] at this; exact this
      · have hopen_j : openSegment ℝ (T.pos v) (T.pos b) =
            openSegment ℝ (T.pos (M j).startV) (T.pos (M j).endV) := by
          rcases hvj with h1 | h1
          · simp [b, h1]
          · have hne' : v ≠ (M j).startV := fun h ↦ (hM_raw.1 j).1 (h.symm.trans h1)
            simp [b, hne', ← h1, openSegment_symm]
        have : z ∈ openSegment ℝ (T.pos (M j).startV) (T.pos (M j).endV) ∩
            openSegment ℝ (T.pos (M (emb k)).startV) (T.pos (M (emb k)).endV) :=
          ⟨hopen_j ▸ hzb, hz2⟩
        rw [hM_raw.2.2 j (emb k) hkj.symm] at this; exact this
      · exact hnot_in (emb k) (hzv ▸ hz2)
    by_cases h1 : k₁ = k_i
    · subst h1; simp only [M', ite_true, ite_false, hne.symm]; exact hdisj_ki k₂ hne.symm
    · by_cases h2 : k₂ = k_i
      · subst h2; simp only [M', ite_true, ite_false, h1]
        rw [Set.inter_comm]; exact hdisj_ki k₁ h1
      · simp only [M', ite_false, h1, h2]
        exact hM_raw.2.2 (emb k₁) (emb k₂) (fun h ↦ hne (hemb_inj h))

private lemma existsUnique_seg_of_adj {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hM : IsSegmentPartition T M) {u v : V} (huv : T.graph.Adj u v) :
    ∃! i : Fin s, s(u, v) ∈ (M i).edges :=
  ((isSegmentPartition_iff T M).mp hM).2.1 s(u, v) ((SimpleGraph.mem_edgeSet ..).mpr huv)

/-- **Case 1 of Per-Vertex Corner Count**: if `T.pos v` lies in the open segment of `M i₀`
(for ANY segment partition `M`, not necessarily minimal), then the number of corner darts ending
at `v` equals `#{i | v is an endpoint of M i} + forkMultiplicity T M v`. -/
private lemma card_cornerDarts_at_vertex_open {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M) (v : V)
    {i₀ : Fin s} (hi₀_open : T.pos v ∈ openSegment ℝ (T.pos (M i₀).startV) (T.pos (M i₀).endV)) :
    Nat.card { d : TreeDart T // d.1.2 = v ∧ IsCornerDart T d } =
      (Finset.univ.filter (fun i : Fin s ↦ v = (M i).startV ∨ v = (M i).endV)).card +
        forkMultiplicity T M v := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  let endSegs : Finset (Fin s) :=
    Finset.univ.filter (fun i : Fin s ↦ v = (M i).startV ∨ v = (M i).endV)
  have hseg_of := fun u huv ↦ existsUnique_seg_of_adj hM (u := u) (v := v) huv
  have hi₀_uniq : ∀ j : Fin s,
      T.pos v ∈ openSegment ℝ (T.pos (M j).startV) (T.pos (M j).endV) → j = i₀ := by
    intro j hj
    by_contra hne
    have : T.pos v ∈ openSegment ℝ (T.pos (M j).startV) (T.pos (M j).endV) ∩
        openSegment ℝ (T.pos (M i₀).startV) (T.pos (M i₀).endV) := ⟨hj, hi₀_open⟩
    rw [hM_raw.2.2 j i₀ hne] at this; exact this
  obtain ⟨w₁, w₂, hw₁M, hw₂M, hw₁u, hw₂u, hi₀_all⟩ :=
    (treeSegment_incidence_at hnc hM i₀ v).1 hi₀_open
  have hw₁_adj : T.graph.Adj v w₁ := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i₀).2.1 hw₁M)
  have hw₂_adj : T.graph.Adj v w₂ := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i₀).2.1 hw₂M)
  have hw₁₂_ne : w₁ ≠ w₂ := fun hEq ↦ by
    rw [hEq, hw₂u] at hw₁u
    have h0 : unitDir (T.pos (M i₀).startV) (T.pos (M i₀).endV) = 0 := by
      have h2 : (2 : ℝ) • unitDir (T.pos (M i₀).startV) (T.pos (M i₀).endV) = 0 := by
        have : unitDir (T.pos (M i₀).startV) (T.pos (M i₀).endV) +
            unitDir (T.pos (M i₀).startV) (T.pos (M i₀).endV) = 0 := by
          conv_lhs => rhs; rw [← hw₁u]
          exact add_neg_cancel _
        rw [two_smul]; exact this
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hn1 := norm_unitDir (fun h ↦ (hM_raw.1 i₀).1 (hnc_raw.2.1 h))
    rw [h0, norm_zero] at hn1; norm_num at hn1
  have hi₀_not_end : i₀ ∉ endSegs := by
    simp only [endSegs, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨fun h ↦ notMem_openSegment_left (fun hE ↦ (hM_raw.1 i₀).1 (hnc_raw.2.1 hE))
      (h ▸ hi₀_open),
      fun h ↦ notMem_openSegment_right (fun hE ↦ (hM_raw.1 i₀).1 (hnc_raw.2.1 hE)) (h ▸ hi₀_open)⟩
  have hdeg_eq : (Finset.univ.filter (T.graph.Adj v)).card = endSegs.card + 2 := by
    let otherN := (Finset.univ.filter (T.graph.Adj v)).erase w₁ |>.erase w₂
    have hw1_in : w₁ ∈ Finset.univ.filter (T.graph.Adj v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁_adj⟩
    have hw2_in : w₂ ∈ (Finset.univ.filter (T.graph.Adj v)).erase w₁ :=
      Finset.mem_erase.mpr ⟨hw₁₂_ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂_adj⟩⟩
    have hcard_other : otherN.card + 2 = (Finset.univ.filter (T.graph.Adj v)).card := by
      have h1 := Finset.card_erase_add_one hw2_in
      have h2 := Finset.card_erase_add_one hw1_in
      dsimp only [otherN]; omega
    have hbij : otherN.card = endSegs.card := by
      refine Finset.card_bij (fun u hu ↦ (hseg_of u (Finset.mem_filter.mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).2.symm).choose) ?_ ?_ ?_
      · intro u hu
        have hu_ne2 : u ≠ w₂ := (Finset.mem_erase.mp hu).1
        have hu_ne1 : u ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have huv : T.graph.Adj u v :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).2.symm
        let j := (hseg_of u huv).choose
        have hjM : s(v, u) ∈ (M j).edges := by
          rw [Sym2.eq_swap]; exact (hseg_of u huv).choose_spec.1
        have hji : j ≠ i₀ := fun hEq ↦ by
          rcases hi₀_all u (hEq ▸ hjM) with rfl | rfl
          · exact hu_ne1 rfl
          · exact hu_ne2 rfl
        have hnot_open : T.pos v ∉ openSegment ℝ (T.pos (M j).startV) (T.pos (M j).endV) :=
          fun h ↦ hji (hi₀_uniq j h)
        by_contra hnot
        simp only [endSegs, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        exact (treeSegment_incidence_at hnc hM j v).2.2.2 hnot.1 hnot.2 hnot_open u hjM
      · intro u₁ hu₁ u₂ hu₂ hEq
        have huv₁ : T.graph.Adj u₁ v :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₁))).2.symm
        have huv₂ : T.graph.Adj u₂ v :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₂))).2.symm
        let j := (hseg_of u₁ huv₁).choose
        have hj1 : s(v, u₁) ∈ (M j).edges := by
          rw [Sym2.eq_swap]; exact (hseg_of u₁ huv₁).choose_spec.1
        have hj2 : s(v, u₂) ∈ (M j).edges := by
          have hj_eq : j = (hseg_of u₂ huv₂).choose := hEq
          have hspec : s(u₂, v) ∈ (M (hseg_of u₂ huv₂).choose).edges :=
            (hseg_of u₂ huv₂).choose_spec.1
          rw [Sym2.eq_swap, hj_eq]; exact hspec
        have hji : j ≠ i₀ := fun hE ↦ by
          have hne2 : u₁ ≠ w₂ := (Finset.mem_erase.mp hu₁).1
          have hne1 : u₁ ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₁).2).1
          rcases hi₀_all u₁ (hE ▸ hj1) with rfl | rfl
          · exact hne1 rfl
          · exact hne2 rfl
        have hnot_open : T.pos v ∉ openSegment ℝ (T.pos (M j).startV) (T.pos (M j).endV) :=
          fun h ↦ hji (hi₀_uniq j h)
        have hinc := treeSegment_incidence_at hnc hM j v
        by_cases hs1 : v = (M j).startV
        · obtain ⟨w₀, _, _, huniq⟩ := hinc.2.1 hs1
          exact (huniq u₁ hj1).trans (huniq u₂ hj2).symm
        · by_cases hs2 : v = (M j).endV
          · obtain ⟨w₀, _, _, huniq⟩ := hinc.2.2.1 hs2
            exact (huniq u₁ hj1).trans (huniq u₂ hj2).symm
          · exact (hinc.2.2.2 hs1 hs2 hnot_open u₁ hj1).elim
      · intro j hj
        have hji : j ≠ i₀ := fun hEq ↦ hi₀_not_end (hEq ▸ hj)
        have hinc := treeSegment_incidence_at hnc hM j v
        simp only [endSegs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have ⟨u, huM⟩ : ∃ u : V, s(v, u) ∈ (M j).edges := by
          rcases hj with h1 | h1
          · obtain ⟨u, huM, _⟩ := hinc.2.1 h1; exact ⟨u, huM⟩
          · obtain ⟨u, huM, _⟩ := hinc.2.2.1 h1; exact ⟨u, huM⟩
        have huv : T.graph.Adj v u := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 j).2.1 huM)
        have hu_ne1 : u ≠ w₁ := fun hEq ↦ hji ((hseg_of u huv.symm).unique
          (by rw [Sym2.eq_swap]; exact huM) (by rw [Sym2.eq_swap, hEq]; exact hw₁M))
        have hu_ne2 : u ≠ w₂ := fun hEq ↦ hji ((hseg_of u huv.symm).unique
          (by rw [Sym2.eq_swap]; exact huM) (by rw [Sym2.eq_swap, hEq]; exact hw₂M))
        refine ⟨u, Finset.mem_erase.mpr ⟨hu_ne2, Finset.mem_erase.mpr ⟨hu_ne1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩⟩, ?_⟩
        exact (hseg_of u huv.symm).unique (hseg_of u huv.symm).choose_spec.1
          (by rw [Sym2.eq_swap]; exact huM)
    omega
  let a := T.pos (M i₀).startV
  let b := T.pos (M i₀).endV
  have hab_ne : a ≠ b := fun h ↦ (hM_raw.1 i₀).1 (hnc_raw.2.1 h)
  have hnorm_ab : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne.symm)
  have hw₁u' : unitDir (T.pos v) (T.pos w₁) = unitDir a b := hw₁u
  have hv_on : orient2 a b (T.pos v) = 0 :=
    orient2_eq_zero_of_mem_segment (orient2_self_outer a b) (orient2_self_right a b)
      (openSegment_subset_segment ℝ a b hi₀_open)
  -- Helper: `orient2 a b p = ‖b - a‖ * ‖p - T.pos v‖ * cross2 (unitDir v w₁) (unitDir v p)`.
  have hor_pt : ∀ p : EuclideanSpace ℝ (Fin 2),
      orient2 a b p = ‖b - a‖ * ‖p - T.pos v‖ *
        cross2 (unitDir (T.pos v) (T.pos w₁)) (unitDir (T.pos v) p) := by
    intro p
    have h1 : orient2 a b p = cross2 (b - a) (p - T.pos v) := by
      rw [orient2_eq] at hv_on
      simp only [orient2_eq, cross2_eq, PiLp.sub_apply]
      linear_combination hv_on
    rw [h1]
    conv_lhs =>
      rw [sub_eq_norm_smul_unitDir a b, sub_eq_norm_smul_unitDir (T.pos v) p, ← hw₁u']
    simp only [cross2_eq, PiLp.smul_apply, smul_eq_mul]; ring
  -- Helper: for any edge `s(v, x) ∈ (M j).edges` (`j ≠ i₀`), `M j` has endpoint `v` and
  -- the sign of `orient2 a b (otherEnd)` matches `cross2 (unitDir v w₁) (unitDir v x)`.
  have hbranch_of_cross : ∀ (x : V), T.graph.Adj v x →
      cross2 (unitDir (T.pos v) (T.pos w₁)) (unitDir (T.pos v) (T.pos x)) ≠ 0 →
      ∃ j : Fin s, j ≠ i₀ ∧
        ((v = (M j).startV ∧
            orient2 a b (T.pos (M j).endV) =
              ‖b - a‖ * ‖T.pos (M j).endV - T.pos (M j).startV‖ *
                cross2 (unitDir (T.pos v) (T.pos w₁)) (unitDir (T.pos v) (T.pos x))) ∨
         (v = (M j).endV ∧
            orient2 a b (T.pos (M j).startV) =
              ‖b - a‖ * ‖T.pos (M j).startV - T.pos (M j).endV‖ *
                cross2 (unitDir (T.pos v) (T.pos w₁)) (unitDir (T.pos v) (T.pos x)))) := by
    intro x hvx hcr_ne
    let j := (hseg_of x hvx.symm).choose
    have hjM : s(v, x) ∈ (M j).edges := by
      rw [Sym2.eq_swap]; exact (hseg_of x hvx.symm).choose_spec.1
    have hji : j ≠ i₀ := fun hEq ↦ by
      rcases hi₀_all x (hEq ▸ hjM) with rfl | rfl
      · exact hcr_ne (by simp)
      · exact hcr_ne (by rw [hw₂u, ← hw₁u, cross2_eq]; simp only [PiLp.neg_apply]; ring)
    have hnot_open : T.pos v ∉ openSegment ℝ (T.pos (M j).startV) (T.pos (M j).endV) :=
      fun h ↦ hji (hi₀_uniq j h)
    have hinc := treeSegment_incidence_at hnc hM j v
    by_cases hs1 : v = (M j).startV
    · obtain ⟨w₀, _, hw0_dir, huniq⟩ := hinc.2.1 hs1
      have hdir_x : unitDir (T.pos v) (T.pos (M j).endV) = unitDir (T.pos v) (T.pos x) := by
        rw [hs1, ← hw0_dir, ← huniq x hjM, ← hs1]
      refine ⟨j, hji, Or.inl ⟨hs1, ?_⟩⟩
      rw [hor_pt, hdir_x, hs1]
    · by_cases hs2 : v = (M j).endV
      · obtain ⟨w₀, _, hw0_dir, huniq⟩ := hinc.2.2.1 hs2
        have hdir_x : unitDir (T.pos v) (T.pos (M j).startV) = unitDir (T.pos v) (T.pos x) := by
          rw [hs2, unitDir_symm, ← hw0_dir, ← huniq x hjM, ← hs2]
        refine ⟨j, hji, Or.inr ⟨hs2, ?_⟩⟩
        rw [hor_pt, hdir_x, hs2]
      · exact (hinc.2.2.2 hs1 hs2 hnot_open x hjM).elim
  have hpos_iff : HasForkBranchPos T M i₀ v ↔
      ∃ x : V, T.graph.Adj v x ∧ 0 < cross2 (unitDir (T.pos v) (T.pos w₁))
        (unitDir (T.pos v) (T.pos x)) := by
    rw [hasForkBranchPos_iff]
    constructor
    · rintro ⟨j, _, ⟨hvs, hor⟩ | ⟨hve, hor⟩⟩
      · obtain ⟨u, huM, hu_dir, _⟩ := (treeSegment_incidence_at hnc hM j v).2.1 hvs
        have huv : T.graph.Adj v u := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 j).2.1 huM)
        have hnorm_j : 0 < ‖T.pos (M j).endV - T.pos v‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (hM_raw.1 j).1 (hvs ▸ (hnc_raw.2.1 h.symm)))
        have hdir_u : unitDir (T.pos v) (T.pos (M j).endV) = unitDir (T.pos v) (T.pos u) := by
          rw [hvs, ← hu_dir, ← hvs]
        rw [hor_pt, hdir_u] at hor
        exact ⟨u, huv, pos_of_mul_pos_right hor (mul_pos hnorm_ab hnorm_j).le⟩
      · obtain ⟨u, huM, hu_dir, _⟩ := (treeSegment_incidence_at hnc hM j v).2.2.1 hve
        have huv : T.graph.Adj v u := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 j).2.1 huM)
        have hnorm_j : 0 < ‖T.pos (M j).startV - T.pos v‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (hM_raw.1 j).1 (hve ▸ hnc_raw.2.1 h))
        have hdir_u : unitDir (T.pos v) (T.pos (M j).startV) = unitDir (T.pos v) (T.pos u) := by
          rw [hve, unitDir_symm, ← hu_dir, ← hve]
        rw [hor_pt, hdir_u] at hor
        exact ⟨u, huv, pos_of_mul_pos_right hor (mul_pos hnorm_ab hnorm_j).le⟩
    · rintro ⟨x, hvx, hcr_pos⟩
      obtain ⟨j, hji, ⟨hs1, hEq⟩ | ⟨hs2, hEq⟩⟩ := hbranch_of_cross x hvx hcr_pos.ne'
      · have hnorm_j : 0 < ‖T.pos (M j).endV - T.pos (M j).startV‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (hM_raw.1 j).1 (hnc_raw.2.1 h.symm))
        exact ⟨j, hji, Or.inl ⟨hs1, hEq ▸ mul_pos (mul_pos hnorm_ab hnorm_j) hcr_pos⟩⟩
      · have hnorm_j : 0 < ‖T.pos (M j).startV - T.pos (M j).endV‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (hM_raw.1 j).1 (hnc_raw.2.1 h))
        exact ⟨j, hji, Or.inr ⟨hs2, hEq ▸ mul_pos (mul_pos hnorm_ab hnorm_j) hcr_pos⟩⟩
  have hcr_neg : ∀ x : V, cross2 (unitDir (T.pos v) (T.pos w₂)) (unitDir (T.pos v) (T.pos x)) =
      -cross2 (unitDir (T.pos v) (T.pos w₁)) (unitDir (T.pos v) (T.pos x)) := fun x ↦ by
    rw [hw₂u, ← hw₁u]; simp only [cross2_eq, PiLp.neg_apply]; ring
  have hneg_iff : HasForkBranchNeg T M i₀ v ↔
      ∃ x : V, T.graph.Adj v x ∧ 0 < cross2 (unitDir (T.pos v) (T.pos w₂))
        (unitDir (T.pos v) (T.pos x)) := by
    rw [hasForkBranchNeg_iff]
    constructor
    · rintro ⟨j, _, ⟨hvs, hor⟩ | ⟨hve, hor⟩⟩
      · obtain ⟨u, huM, hu_dir, _⟩ := (treeSegment_incidence_at hnc hM j v).2.1 hvs
        have huv : T.graph.Adj v u := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 j).2.1 huM)
        have hnorm_j : 0 < ‖T.pos (M j).endV - T.pos v‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (hM_raw.1 j).1 (hvs ▸ (hnc_raw.2.1 h.symm)))
        have hdir_u : unitDir (T.pos v) (T.pos (M j).endV) = unitDir (T.pos v) (T.pos u) := by
          rw [hvs, ← hu_dir, ← hvs]
        rw [hor_pt, hdir_u] at hor
        refine ⟨u, huv, ?_⟩
        rw [hcr_neg]
        linarith [neg_of_mul_neg_right hor (mul_pos hnorm_ab hnorm_j).le]
      · obtain ⟨u, huM, hu_dir, _⟩ := (treeSegment_incidence_at hnc hM j v).2.2.1 hve
        have huv : T.graph.Adj v u := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 j).2.1 huM)
        have hnorm_j : 0 < ‖T.pos (M j).startV - T.pos v‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (hM_raw.1 j).1 (hve ▸ hnc_raw.2.1 h))
        have hdir_u : unitDir (T.pos v) (T.pos (M j).startV) = unitDir (T.pos v) (T.pos u) := by
          rw [hve, unitDir_symm, ← hu_dir, ← hve]
        rw [hor_pt, hdir_u] at hor
        refine ⟨u, huv, ?_⟩
        rw [hcr_neg]
        linarith [neg_of_mul_neg_right hor (mul_pos hnorm_ab hnorm_j).le]
    · rintro ⟨x, hvx, hcr_pos⟩
      rw [hcr_neg] at hcr_pos
      have hcr_neg' : cross2 (unitDir (T.pos v) (T.pos w₁)) (unitDir (T.pos v) (T.pos x)) < 0 := by
        linarith
      obtain ⟨j, hji, ⟨hs1, hEq⟩ | ⟨hs2, hEq⟩⟩ := hbranch_of_cross x hvx hcr_neg'.ne
      · have hnorm_j : 0 < ‖T.pos (M j).endV - T.pos (M j).startV‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (hM_raw.1 j).1 (hnc_raw.2.1 h.symm))
        exact ⟨j, hji, Or.inl ⟨hs1,
          hEq ▸ mul_neg_of_pos_of_neg (mul_pos hnorm_ab hnorm_j) hcr_neg'⟩⟩
      · have hnorm_j : 0 < ‖T.pos (M j).startV - T.pos (M j).endV‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (hM_raw.1 j).1 (hnc_raw.2.1 h))
        exact ⟨j, hji, Or.inr ⟨hs2,
          hEq ▸ mul_neg_of_pos_of_neg (mul_pos hnorm_ab hnorm_j) hcr_neg'⟩⟩
  -- Characterize straight darts `(u, v)` at `v`.
  have hvw1 : T.pos v ≠ T.pos w₁ := fun h ↦ hw₁_adj.ne (hnc_raw.2.1 h)
  have hvw2 : T.pos v ≠ T.pos w₂ := fun h ↦ hw₂_adj.ne (hnc_raw.2.1 h)
  have hopp12 : unitDir (T.pos v) (T.pos w₂) = -unitDir (T.pos v) (T.pos w₁) := by rw [hw₂u, hw₁u]
  have hopp21 : unitDir (T.pos v) (T.pos w₁) = -unitDir (T.pos v) (T.pos w₂) := by
    rw [hw₂u, hw₁u, neg_neg]
  have hstraight_w1 : IsStraightCorner T ⟨(w₁, v), hw₁_adj.symm⟩ ↔
      ¬ HasForkBranchPos T M i₀ v := by
    rw [hpos_iff, IsStraightCorner, nextDart_dst]
    have hnext_eq : unitDir (T.pos v) (T.pos (ccwNext T v w₁)) = -unitDir (T.pos v) (T.pos w₁) ↔
        ccwNext T v w₁ = w₂ := by
      constructor
      · intro h
        exact noncrossing_dirAngle_inj hnc (ccwNext_adj T hw₁_adj) hw₂_adj
          ((unitDir_eq_iff_dirAngle_eq (fun h' ↦ (ccwNext_adj T hw₁_adj).ne (hnc_raw.2.1 h'))
            hvw2).mp (h.trans hopp12.symm))
      · intro h; rw [h, hopp12]
    rw [hnext_eq, ccwNext_eq_iff hnc hw₁_adj hw₂_adj]
    push Not
    constructor
    · rintro (⟨_, hEq⟩ | ⟨_, hno⟩)
      · exact (hw₁₂_ne hEq.symm).elim
      · intro x hvx
        have hvx_ne : T.pos v ≠ T.pos x := fun h ↦ hvx.ne (hnc_raw.2.1 h)
        have h1 := hno x hvx
        rw [isCCWBetween_neg_iff hvw1 hvx_ne hvw2 hopp12] at h1
        linarith
    · intro hno
      refine Or.inr ⟨hw₁₂_ne.symm, fun x hvx ↦ ?_⟩
      have hvx_ne : T.pos v ≠ T.pos x := fun h ↦ hvx.ne (hnc_raw.2.1 h)
      rw [isCCWBetween_neg_iff hvw1 hvx_ne hvw2 hopp12]
      exact not_lt.mpr (hno x hvx)
  have hstraight_w2 : IsStraightCorner T ⟨(w₂, v), hw₂_adj.symm⟩ ↔
      ¬ HasForkBranchNeg T M i₀ v := by
    rw [hneg_iff, IsStraightCorner, nextDart_dst]
    have hnext_eq : unitDir (T.pos v) (T.pos (ccwNext T v w₂)) = -unitDir (T.pos v) (T.pos w₂) ↔
        ccwNext T v w₂ = w₁ := by
      constructor
      · intro h
        exact noncrossing_dirAngle_inj hnc (ccwNext_adj T hw₂_adj) hw₁_adj
          ((unitDir_eq_iff_dirAngle_eq (fun h' ↦ (ccwNext_adj T hw₂_adj).ne (hnc_raw.2.1 h'))
            hvw1).mp (h.trans hopp21.symm))
      · intro h; rw [h, hopp21]
    rw [hnext_eq, ccwNext_eq_iff hnc hw₂_adj hw₁_adj]
    push Not
    constructor
    · rintro (⟨_, hEq⟩ | ⟨_, hno⟩)
      · exact (hw₁₂_ne hEq).elim
      · intro x hvx
        have hvx_ne : T.pos v ≠ T.pos x := fun h ↦ hvx.ne (hnc_raw.2.1 h)
        have h1 := hno x hvx
        rw [isCCWBetween_neg_iff hvw2 hvx_ne hvw1 hopp21] at h1
        linarith
    · intro hno
      refine Or.inr ⟨hw₁₂_ne, fun x hvx ↦ ?_⟩
      have hvx_ne : T.pos v ≠ T.pos x := fun h ↦ hvx.ne (hnc_raw.2.1 h)
      rw [isCCWBetween_neg_iff hvw2 hvx_ne hvw1 hopp21]
      exact not_lt.mpr (hno x hvx)
  have hstraight_other : ∀ (u : V) (huv : T.graph.Adj v u), u ≠ w₁ → u ≠ w₂ →
      ¬ IsStraightCorner T ⟨(u, v), huv.symm⟩ := by
    intro u huv hne1 hne2 hstr
    rw [IsStraightCorner, nextDart_dst] at hstr
    have hnext_adj := ccwNext_adj T huv
    rcases (ccwNext_eq_iff hnc huv hnext_adj).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
    · exact hne1 (hall w₁ hw₁_adj).symm
    · have hvu : T.pos v ≠ T.pos u := fun h ↦ huv.ne (hnc_raw.2.1 h)
      have hvn : T.pos v ≠ T.pos (ccwNext T v u) := fun h ↦ hnext_adj.ne (hnc_raw.2.1 h)
      have h1 := hno w₁ hw₁_adj
      have h2 := hno w₂ hw₂_adj
      rw [isCCWBetween_neg_iff hvu hvw1 hvn hstr] at h1
      rw [isCCWBetween_neg_iff hvu hvw2 hvn hstr] at h2
      have hsum : cross2 (unitDir (T.pos v) (T.pos u)) (unitDir (T.pos v) (T.pos w₂)) =
          -cross2 (unitDir (T.pos v) (T.pos u)) (unitDir (T.pos v) (T.pos w₁)) := by
        rw [hopp12]; simp only [cross2_eq, PiLp.neg_apply]; ring
      have hzero : cross2 (unitDir (T.pos v) (T.pos w₁)) (unitDir (T.pos v) (T.pos u)) = 0 := by
        have : cross2 (unitDir (T.pos v) (T.pos u)) (unitDir (T.pos v) (T.pos w₁)) = 0 := by
          linarith
        rw [cross2_eq] at this ⊢; linarith
      rcases (cross2_unitDir_eq_zero_iff hvw1 hvu).mp hzero with hEq | hEq
      · exact hne1 (noncrossing_dirAngle_inj hnc huv hw₁_adj
          ((unitDir_eq_iff_dirAngle_eq hvu hvw1).mp hEq))
      · exact hne2 (noncrossing_dirAngle_inj hnc huv hw₂_adj
          ((unitDir_eq_iff_dirAngle_eq hvu hvw2).mp (hEq.trans hopp12.symm)))
  -- Compute `#corner(v) = deg(v) - #straight(v)`.
  let allD := Finset.univ.filter (fun u : V ↦ T.graph.Adj v u)
  let strD := allD.filter (fun u : V ↦
    if h : T.graph.Adj v u then IsStraightCorner T ⟨(u, v), h.symm⟩ else False)
  have hcard_corner : Fintype.card { d : TreeDart T // d.1.2 = v ∧ IsCornerDart T d } =
      allD.card - strD.card := by
    have h1 : Fintype.card { d : TreeDart T // d.1.2 = v ∧ IsCornerDart T d } =
        (allD \ strD).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun d ↦ (⟨d.1.1.1, by
        have hv_eq : d.1.1.2 = v := d.2.1
        have hadj : T.graph.Adj v d.1.1.1 := by
          have h := d.1.2; rw [hv_eq] at h; exact h.symm
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
        simp only [strD, Finset.mem_filter, not_and]
        intro _; simp only [hadj, ↓reduceDIte]
        have hd_eq : (⟨(d.1.1.1, v), hadj.symm⟩ : TreeDart T) = d.1 :=
          Subtype.ext (Prod.ext rfl hv_eq.symm)
        rw [hd_eq]; exact d.2.2⟩ : { x // x ∈ allD \ strD })) ⟨?_, ?_⟩
      · intro d₁ d₂ hEq
        have hsrc : d₁.1.1.1 = d₂.1.1.1 := congrArg Subtype.val hEq
        exact Subtype.ext (Subtype.ext (Prod.ext hsrc (d₁.2.1.trans d₂.2.1.symm)))
      · rintro ⟨u, hu⟩
        obtain ⟨hu_all, hu_nstr⟩ := Finset.mem_sdiff.mp hu
        have hadj : T.graph.Adj v u := (Finset.mem_filter.mp hu_all).2
        have hcor : IsCornerDart T ⟨(u, v), hadj.symm⟩ := by
          intro hstr
          exact hu_nstr (Finset.mem_filter.mpr ⟨hu_all, by
            simp only [hadj, ↓reduceDIte]; exact hstr⟩)
        exact ⟨⟨⟨(u, v), hadj.symm⟩, rfl, hcor⟩, rfl⟩
    rw [h1, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have hstr_sub : strD ⊆ {w₁, w₂} := by
    intro u hu
    obtain ⟨hu_all, hstr⟩ := Finset.mem_filter.mp hu
    have hadj : T.graph.Adj v u := (Finset.mem_filter.mp hu_all).2
    simp only [hadj, ↓reduceDIte] at hstr
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hstraight_other u hadj hnot.1 hnot.2 hstr
  have hw1_str : w₁ ∈ strD ↔ ¬ HasForkBranchPos T M i₀ v := by
    simp only [strD, allD, Finset.mem_filter, Finset.mem_univ, true_and, hw₁_adj, ↓reduceDIte,
      true_and]
    exact hstraight_w1
  have hw2_str : w₂ ∈ strD ↔ ¬ HasForkBranchNeg T M i₀ v := by
    simp only [strD, allD, Finset.mem_filter, Finset.mem_univ, true_and, hw₂_adj, ↓reduceDIte,
      true_and]
    exact hstraight_w2
  rw [hcard_corner, show allD.card = endSegs.card + 2 from hdeg_eq]
  by_cases hp : HasForkBranchPos T M i₀ v <;> by_cases hn : HasForkBranchNeg T M i₀ v
  · have hstr_empty : strD = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]
      intro hu; rcases Finset.mem_insert.mp (hstr_sub hu) with rfl | h2
      · exact (hw1_str.mp hu) hp
      · rw [Finset.mem_singleton.mp h2] at hu; exact (hw2_str.mp hu) hn
    rw [hstr_empty, Finset.card_empty, Nat.sub_zero,
      forkMultiplicity_eq_two hM hi₀_open hp hn]
  · have hstr_eq : strD = {w₂} := by
      ext u; simp only [Finset.mem_singleton]
      exact ⟨fun hu ↦ by
        rcases Finset.mem_insert.mp (hstr_sub hu) with rfl | h2
        · exact ((hw1_str.mp hu) hp).elim
        · exact Finset.mem_singleton.mp h2,
        fun hEq ↦ hEq ▸ hw2_str.mpr hn⟩
    have hbr : ∃ j, j ≠ i₀ ∧ (v = (M j).startV ∨ v = (M j).endV) := by
      rcases (hasForkBranchPos_iff ..).mp hp with ⟨j, hji, h⟩
      exact ⟨j, hji, h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
    rw [hstr_eq, Finset.card_singleton,
      forkMultiplicity_eq_one hM hi₀_open hbr (fun h ↦ hn h.2)]; dsimp only [endSegs]; omega
  · have hstr_eq : strD = {w₁} := by
      ext u; simp only [Finset.mem_singleton]
      exact ⟨fun hu ↦ by
        rcases Finset.mem_insert.mp (hstr_sub hu) with rfl | h2
        · rfl
        · rw [Finset.mem_singleton.mp h2] at hu; exact ((hw2_str.mp hu) hn).elim,
        fun hEq ↦ hEq ▸ hw1_str.mpr hp⟩
    have hbr : ∃ j, j ≠ i₀ ∧ (v = (M j).startV ∨ v = (M j).endV) := by
      rcases (hasForkBranchNeg_iff ..).mp hn with ⟨j, hji, h⟩
      exact ⟨j, hji, h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
    rw [hstr_eq, Finset.card_singleton,
      forkMultiplicity_eq_one hM hi₀_open hbr (fun h ↦ hp h.1)]; dsimp only [endSegs]; omega
  · have hstr_eq : strD = {w₁, w₂} := by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hu ↦ by simpa using hstr_sub hu,
        fun h ↦ h.elim (fun hEq ↦ hEq ▸ hw1_str.mpr hp) (fun hEq ↦ hEq ▸ hw2_str.mpr hn)⟩
    have hnot_fork : ¬ IsFork T M v := by
      rw [isFork_iff]
      rintro ⟨i', hi', j, hji', hjv⟩
      have hEq := hi₀_uniq i' hi'; subst hEq
      have hinc := treeSegment_incidence_at hnc hM j v
      have ⟨u, huM⟩ : ∃ u : V, s(v, u) ∈ (M j).edges := by
        rcases hjv with h1 | h1
        · obtain ⟨u, huM, _⟩ := hinc.2.1 h1; exact ⟨u, huM⟩
        · obtain ⟨u, huM, _⟩ := hinc.2.2.1 h1; exact ⟨u, huM⟩
      have huv : T.graph.Adj v u := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 j).2.1 huM)
      have hu_ne1 : u ≠ w₁ := fun hE ↦ hji' ((hseg_of u huv.symm).unique
        (by rw [Sym2.eq_swap]; exact huM) (by rw [Sym2.eq_swap, hE]; exact hw₁M))
      have hu_ne2 : u ≠ w₂ := fun hE ↦ hji' ((hseg_of u huv.symm).unique
        (by rw [Sym2.eq_swap]; exact huM) (by rw [Sym2.eq_swap, hE]; exact hw₂M))
      have hvu : T.pos v ≠ T.pos u := fun h ↦ huv.ne (hnc_raw.2.1 h)
      have hcr_ne : cross2 (unitDir (T.pos v) (T.pos w₁)) (unitDir (T.pos v) (T.pos u)) ≠ 0 := by
        intro h0
        rcases (cross2_unitDir_eq_zero_iff hvw1 hvu).mp h0 with hEq | hEq
        · exact hu_ne1 (noncrossing_dirAngle_inj hnc huv hw₁_adj
            ((unitDir_eq_iff_dirAngle_eq hvu hvw1).mp hEq))
        · exact hu_ne2 (noncrossing_dirAngle_inj hnc huv hw₂_adj
            ((unitDir_eq_iff_dirAngle_eq hvu hvw2).mp (hEq.trans hopp12.symm)))
      rcases lt_or_gt_of_ne hcr_ne with hlt | hgt
      · refine hn (hneg_iff.mpr ⟨u, huv, ?_⟩)
        rw [hcr_neg]; linarith
      · exact hp (hpos_iff.mpr ⟨u, huv, hgt⟩)
    rw [hstr_eq, Finset.card_pair hw₁₂_ne, forkMultiplicity_eq_zero hnot_fork]
    dsimp only [endSegs]; omega

/-- **Case 2 upper bound of Per-Vertex Corner Count**: if `T.pos v` lies in NO open segment of `M`
(for ANY segment partition `M`), the number of corner darts ending at `v` is at most
`#{i | v is an endpoint of M i} + forkMultiplicity T M v`. -/
private lemma card_cornerDarts_at_vertex_not_open_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M) (v : V)
    (hopen : ∀ i : Fin s, T.pos v ∉ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV)) :
    Nat.card { d : TreeDart T // d.1.2 = v ∧ IsCornerDart T d } ≤
      (Finset.univ.filter (fun i : Fin s ↦ v = (M i).startV ∨ v = (M i).endV)).card +
        forkMultiplicity T M v := by
  classical
  rw [Nat.card_eq_fintype_card]
  let endSegs : Finset (Fin s) :=
    Finset.univ.filter (fun i : Fin s ↦ v = (M i).startV ∨ v = (M i).endV)
  have hseg_of := fun u huv ↦ existsUnique_seg_of_adj hM (u := u) (v := v) huv
  have hnot_fork : ¬ IsFork T M v :=
    fun hf ↦ by rcases (isFork_iff ..).mp hf with ⟨i, hi, _⟩; exact hopen i hi
  rw [forkMultiplicity_eq_zero hnot_fork, add_zero, ← Fintype.card_coe]
  have hd_adj : ∀ d : { d : TreeDart T // d.1.2 = v ∧ IsCornerDart T d },
      T.graph.Adj d.1.1.1 v := fun d ↦ by
    have h := d.1.2; rw [d.2.1] at h; exact h
  refine Fintype.card_le_of_injective (fun d ↦
    (⟨(hseg_of d.1.1.1 (hd_adj d)).choose, by
      let j := (hseg_of d.1.1.1 (hd_adj d)).choose
      have hjM : s(v, d.1.1.1) ∈ (M j).edges := by
        have hspec : s(d.1.1.1, v) ∈ (M j).edges := (hseg_of d.1.1.1 (hd_adj d)).choose_spec.1
        rwa [Sym2.eq_swap]
      by_contra hnot
      simp only [endSegs, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
      exact (treeSegment_incidence_at hnc hM j v).2.2.2 hnot.1 hnot.2 (hopen j) d.1.1.1 hjM⟩ :
        { j // j ∈ endSegs })) ?_
  intro d₁ d₂ hEq
  let j := (hseg_of d₁.1.1.1 (hd_adj d₁)).choose
  have hj1 : s(v, d₁.1.1.1) ∈ (M j).edges := by
    have hspec : s(d₁.1.1.1, v) ∈ (M j).edges := (hseg_of d₁.1.1.1 (hd_adj d₁)).choose_spec.1
    rwa [Sym2.eq_swap]
  have hj2 : s(v, d₂.1.1.1) ∈ (M j).edges := by
    have hj_eq : j = (hseg_of d₂.1.1.1 (hd_adj d₂)).choose := congrArg Subtype.val hEq
    have hspec : s(d₂.1.1.1, v) ∈ (M (hseg_of d₂.1.1.1 (hd_adj d₂)).choose).edges :=
      (hseg_of d₂.1.1.1 (hd_adj d₂)).choose_spec.1
    rw [Sym2.eq_swap, hj_eq]; exact hspec
  have hinc := treeSegment_incidence_at hnc hM j v
  have hsrc : d₁.1.1.1 = d₂.1.1.1 := by
    by_cases hs1 : v = (M j).startV
    · obtain ⟨w₀, _, _, huniq⟩ := hinc.2.1 hs1
      exact (huniq _ hj1).trans (huniq _ hj2).symm
    · by_cases hs2 : v = (M j).endV
      · obtain ⟨w₀, _, _, huniq⟩ := hinc.2.2.1 hs2
        exact (huniq _ hj1).trans (huniq _ hj2).symm
      · exact (hinc.2.2.2 hs1 hs2 (hopen j) _ hj1).elim
  exact Subtype.ext (Subtype.ext (Prod.ext hsrc (d₁.2.1.trans d₂.2.1.symm)))

/-- **Case 2 exact equality of Per-Vertex Corner Count**: under `IsMinimalSegmentPartition`,
if `T.pos v` lies in NO open segment of `M`, every dart ending at `v` is a corner dart. -/
private lemma card_cornerDarts_at_vertex_not_open {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M) (v : V)
    (hopen : ∀ i : Fin s, T.pos v ∉ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV)) :
    Nat.card { d : TreeDart T // d.1.2 = v ∧ IsCornerDart T d } =
      (Finset.univ.filter (fun i : Fin s ↦ v = (M i).startV ∨ v = (M i).endV)).card +
        forkMultiplicity T M v := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM := ((isMinimalSegmentPartition_iff T M).mp hmin).1
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  let endSegs : Finset (Fin s) :=
    Finset.univ.filter (fun i : Fin s ↦ v = (M i).startV ∨ v = (M i).endV)
  have hseg_of := fun u huv ↦ existsUnique_seg_of_adj hM (u := u) (v := v) huv
  have hnot_fork : ¬ IsFork T M v :=
    fun hf ↦ by rcases (isFork_iff ..).mp hf with ⟨i, hi, _⟩; exact hopen i hi
  rw [forkMultiplicity_eq_zero hnot_fork, add_zero]
  have hno_str : ∀ d : TreeDart T, d.1.2 = v → IsCornerDart T d := by
    intro d hd hstr
    have h1 := d.2
    have h2 := (nextDart T d).2
    rw [hd] at h1
    have hd_next_src : (nextDart T d).1.1 = v := by rw [nextDart_src, hd]
    rw [hd_next_src] at h2
    let u := d.1.1
    let w := (nextDart T d).1.2
    have hopp : unitDir (T.pos v) (T.pos w) = -unitDir (T.pos v) (T.pos u) := by
      rw [IsStraightCorner, hd] at hstr; exact hstr
    obtain ⟨i, hiM, _⟩ := hseg_of u h1
    obtain ⟨j, hjM, _⟩ := hseg_of w h2.symm
    have hiM' : s(v, u) ∈ (M i).edges := by rw [Sym2.eq_swap]; exact hiM
    have hjM' : s(v, w) ∈ (M j).edges := by rw [Sym2.eq_swap]; exact hjM
    have hij : i ≠ j := by
      intro hEq; subst hEq
      have hinc := treeSegment_incidence_at hnc hM i v
      have huw : u = w := by
        by_cases hs1 : v = (M i).startV
        · obtain ⟨w₀, _, _, huniq⟩ := hinc.2.1 hs1
          exact (huniq u hiM').trans (huniq w hjM').symm
        · by_cases hs2 : v = (M i).endV
          · obtain ⟨w₀, _, _, huniq⟩ := hinc.2.2.1 hs2
            exact (huniq u hiM').trans (huniq w hjM').symm
          · exact (hinc.2.2.2 hs1 hs2 (hopen i) u hiM').elim
      rw [← huw] at hopp
      have h0 : unitDir (T.pos v) (T.pos u) = 0 := by
        have h2' : (2 : ℝ) • unitDir (T.pos v) (T.pos u) = 0 := by
          have : unitDir (T.pos v) (T.pos u) + unitDir (T.pos v) (T.pos u) = 0 := by
            conv_lhs => rhs; rw [hopp]
            exact add_neg_cancel _
          rw [two_smul]; exact this
        exact (smul_eq_zero.mp h2').resolve_left two_ne_zero
      have hn1 := norm_unitDir (fun h ↦ h1.ne' (hnc_raw.2.1 h))
      rw [h0, norm_zero] at hn1; norm_num at hn1
    exact not_collinear_endpoints_of_minimal hnc hmin hij hiM' hjM' hopen hopp
  rw [← Fintype.card_coe]
  have hd_adj : ∀ d : { d : TreeDart T // d.1.2 = v ∧ IsCornerDart T d },
      T.graph.Adj d.1.1.1 v := fun d ↦ by
    have h := d.1.2; rw [d.2.1] at h; exact h
  refine Fintype.card_of_bijective (f := fun d ↦
    (⟨(hseg_of d.1.1.1 (hd_adj d)).choose, by
      let j := (hseg_of d.1.1.1 (hd_adj d)).choose
      have hjM : s(v, d.1.1.1) ∈ (M j).edges := by
        have hspec : s(d.1.1.1, v) ∈ (M j).edges := (hseg_of d.1.1.1 (hd_adj d)).choose_spec.1
        rwa [Sym2.eq_swap]
      by_contra hnot
      simp only [endSegs, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
      exact (treeSegment_incidence_at hnc hM j v).2.2.2 hnot.1 hnot.2 (hopen j) d.1.1.1 hjM⟩ :
        { j // j ∈ endSegs }))
    ⟨?_, ?_⟩
  · intro d₁ d₂ hEq
    let j := (hseg_of d₁.1.1.1 (hd_adj d₁)).choose
    have hj1 : s(v, d₁.1.1.1) ∈ (M j).edges := by
      have hspec : s(d₁.1.1.1, v) ∈ (M j).edges := (hseg_of d₁.1.1.1 (hd_adj d₁)).choose_spec.1
      rwa [Sym2.eq_swap]
    have hj2 : s(v, d₂.1.1.1) ∈ (M j).edges := by
      have hj_eq : j = (hseg_of d₂.1.1.1 (hd_adj d₂)).choose := congrArg Subtype.val hEq
      have hspec : s(d₂.1.1.1, v) ∈ (M (hseg_of d₂.1.1.1 (hd_adj d₂)).choose).edges :=
        (hseg_of d₂.1.1.1 (hd_adj d₂)).choose_spec.1
      rw [Sym2.eq_swap, hj_eq]; exact hspec
    have hinc := treeSegment_incidence_at hnc hM j v
    have hsrc : d₁.1.1.1 = d₂.1.1.1 := by
      by_cases hs1 : v = (M j).startV
      · obtain ⟨w₀, _, _, huniq⟩ := hinc.2.1 hs1
        exact (huniq _ hj1).trans (huniq _ hj2).symm
      · by_cases hs2 : v = (M j).endV
        · obtain ⟨w₀, _, _, huniq⟩ := hinc.2.2.1 hs2
          exact (huniq _ hj1).trans (huniq _ hj2).symm
        · exact (hinc.2.2.2 hs1 hs2 (hopen j) _ hj1).elim
    exact Subtype.ext (Subtype.ext (Prod.ext hsrc (d₁.2.1.trans d₂.2.1.symm)))
  · rintro ⟨j, hj⟩
    have hj' : v = (M j).startV ∨ v = (M j).endV := (Finset.mem_filter.mp hj).2
    have hinc := treeSegment_incidence_at hnc hM j v
    have ⟨u, huM⟩ : ∃ u : V, s(v, u) ∈ (M j).edges := by
      rcases hj' with h1 | h1
      · obtain ⟨u, huM, _⟩ := hinc.2.1 h1; exact ⟨u, huM⟩
      · obtain ⟨u, huM, _⟩ := hinc.2.2.1 h1; exact ⟨u, huM⟩
    have huv : T.graph.Adj u v := ((SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 j).2.1 huM)).symm
    let d : TreeDart T := ⟨(u, v), huv⟩
    refine ⟨⟨d, rfl, hno_str d rfl⟩, Subtype.ext ?_⟩
    exact (hseg_of u huv).unique (hseg_of u huv).choose_spec.1 (by rw [Sym2.eq_swap]; exact huM)

/-- **Exact Per-Vertex Corner Count**: for a minimal segment partition `M` of a finite noncrossing
tree `T`, the number of corner darts ending at `v` equals the number of segments of `M` having `v`
as an endpoint plus `forkMultiplicity T M v`. -/
theorem card_cornerDarts_at_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M) (v : V) :
    Nat.card { d : TreeDart T // d.1.2 = v ∧ IsCornerDart T d } =
      (Finset.univ.filter (fun i : Fin s ↦ v = (M i).startV ∨ v = (M i).endV)).card +
        forkMultiplicity T M v := by
  by_cases hopen : ∃ i₀ : Fin s,
      T.pos v ∈ openSegment ℝ (T.pos (M i₀).startV) (T.pos (M i₀).endV)
  · obtain ⟨i₀, hi₀⟩ := hopen
    exact card_cornerDarts_at_vertex_open hnc ((isMinimalSegmentPartition_iff T M).mp hmin).1 v hi₀
  · push Not at hopen
    exact card_cornerDarts_at_vertex_not_open hnc hmin v hopen

private lemma sum_endSegs_card_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hM : IsSegmentPartition T M) :
    ∑ v : V, (Finset.univ.filter (fun i : Fin s ↦ v = (M i).startV ∨ v = (M i).endV)).card =
      2 * s := by
  classical
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  calc ∑ v : V, (Finset.univ.filter (fun i : Fin s ↦ v = (M i).startV ∨ v = (M i).endV)).card
      = ∑ v : V, ∑ i : Fin s, if v = (M i).startV ∨ v = (M i).endV then 1 else 0 := by
          simp_rw [Finset.card_filter]
    _ = ∑ i : Fin s, ∑ v : V, if v = (M i).startV ∨ v = (M i).endV then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ i : Fin s, 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.card_filter]
          have heq : Finset.univ.filter (fun v : V ↦ v = (M i).startV ∨ v = (M i).endV) =
              {(M i).startV, (M i).endV} := by
            ext v; simp
          rw [heq, Finset.card_pair (hM_raw.1 i).1]
    _ = 2 * s := by simp [mul_comm]

private lemma card_cornerDarts_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (T : GeometricTree V) :
    Nat.card { d : TreeDart T // IsCornerDart T d } =
      ∑ v : V, Nat.card { d : TreeDart T // d.1.2 = v ∧ IsCornerDart T d } := by
  classical
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨d, hd⟩ ↦ ⟨d.1.2, ⟨d, rfl, hd⟩⟩
      invFun := fun ⟨_, ⟨d, _, hd⟩⟩ ↦ ⟨d, hd⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨v, ⟨d, hdv, hd⟩⟩ ↦ by subst hdv; rfl }

/-- **Exact Global Corner Count (`2s + t`)**: for a minimal segment partition `M` of a finite
noncrossing geometric tree `T` into `s` segments, the total number of corner darts in the Euler
tour equals `2 * s + totalForkMultiplicity T M`. -/
theorem card_cornerDarts_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M) :
    Nat.card { d : TreeDart T // IsCornerDart T d } =
      2 * s + totalForkMultiplicity T M := by
  rw [card_cornerDarts_eq_sum T]
  simp_rw [card_cornerDarts_at_vertex hnc hmin, Finset.sum_add_distrib,
    totalForkMultiplicity_eq_sum]
  rw [sum_endSegs_card_eq_two_mul ((isMinimalSegmentPartition_iff T M).mp hmin).1]

/-- **General Upper Bound on Corner Count**: for ANY segment partition `M` (not necessarily minimal)
of a finite noncrossing geometric tree `T` into `s` segments, the total number of corner darts is
at most `2 * s + totalForkMultiplicity T M`. -/
theorem card_cornerDarts_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M) :
    Nat.card { d : TreeDart T // IsCornerDart T d } ≤
      2 * s + totalForkMultiplicity T M := by
  rw [card_cornerDarts_eq_sum T, ← sum_endSegs_card_eq_two_mul hM, totalForkMultiplicity_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hopen : ∃ i₀ : Fin s,
      T.pos v ∈ openSegment ℝ (T.pos (M i₀).startV) (T.pos (M i₀).endV)
  · obtain ⟨i₀, hi₀⟩ := hopen
    exact (card_cornerDarts_at_vertex_open hnc hM v hi₀).le
  · push Not at hopen
    exact card_cornerDarts_at_vertex_not_open_le hnc hM v hopen

/-- Every segment partition `M` of a finite noncrossing geometric tree `T` admits a minimal
segment partition `M'` with `s' ≤ s` segments and `2 * s' + totalForkMultiplicity T M' ≤
2 * s + totalForkMultiplicity T M`. -/
theorem exists_minimalSegmentPartition {V : Type*} [Fintype V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M) :
    ∃ (s' : ℕ) (M' : Fin s' → TreeSegment V),
      IsMinimalSegmentPartition T M' ∧ s' ≤ s ∧
      2 * s' + totalForkMultiplicity T M' ≤ 2 * s + totalForkMultiplicity T M := by
  classical
  have hex : ∃ k : ℕ, ∃ M' : Fin k → TreeSegment V, IsSegmentPartition T M' := ⟨s, M, hM⟩
  let s' := Nat.find hex
  obtain ⟨M', hM'⟩ := Nat.find_spec hex
  have hs'_le : s' ≤ s := Nat.find_min' hex ⟨M, hM⟩
  have hmin' : IsMinimalSegmentPartition T M' :=
    (isMinimalSegmentPartition_iff T M').mpr
      ⟨hM', fun k hk M'' hM'' ↦ Nat.find_min hex hk ⟨M'', hM''⟩⟩
  refine ⟨s', M', hmin', hs'_le, ?_⟩
  rw [← card_cornerDarts_eq hnc hmin']
  exact card_cornerDarts_le hnc hM

end CornerCount

end Papers.arxiv_2303_04350
