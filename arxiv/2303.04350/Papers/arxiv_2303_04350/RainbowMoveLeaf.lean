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

public import Papers.arxiv_2303_04350.RainbowSegOps

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Leaf Extension Segment-Partition Invariance and Left-Ray First Hit (`arXiv:2303.04350`, Section 4)

This module complements `RainbowSegOps.lean` with:

* `GeometricTree.moveLeaf_segPart`: extending a rightmost degree-1 leaf `vl` outward along its
  incident edge via `GeometricTree.moveLeaf` preserves `IsSegmentPartition` and exact
  `totalForkMultiplicity` with the same segment family `M`.
* `exists_firstHit_leftRay`: shoots a leftward ray from `p_start` through `p_dir` to a vertical
  barrier inside `T.pointSet`, returning the first intersection point `f ∈ T.pointSet`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Extending a Rightmost Degree-1 Leaf Preserves Segment Partition and Fork Multiplicity -/

section MoveLeafSegPart

private lemma orient2_same_sign_extend_right {a b c z : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hb_seg : b ∈ segment ℝ a c) :
    (0 < orient2 a c z ↔ 0 < orient2 a b z) ∧ (orient2 a c z < 0 ↔ orient2 a b z < 0) := by
  have hcol : orient2 a c b = 0 :=
    orient2_eq_zero_of_mem_segment (orient2_self_outer a c) (orient2_self_right a c) hb_seg
  have hrel : (b 0 - a 0) * orient2 a c z = (c 0 - a 0) * orient2 a b z := by
    rw [orient2_eq] at hcol
    simp only [orient2_eq]
    linear_combination (z 0 - a 0) * hcol
  have hba : 0 < b 0 - a 0 := sub_pos.mpr hab
  have hca : 0 < c 0 - a 0 := sub_pos.mpr (hab.trans hbc)
  constructor
  · exact ⟨fun h ↦ pos_of_mul_pos_right (hrel ▸ mul_pos hba h) hca.le,
      fun h ↦ pos_of_mul_pos_right (hrel.symm ▸ mul_pos hca h) hba.le⟩
  · exact ⟨fun h ↦ neg_of_mul_neg_right (hrel ▸ mul_neg_of_pos_of_neg hba h) hca.le,
      fun h ↦ neg_of_mul_neg_right (hrel.symm ▸ mul_neg_of_pos_of_neg hca h) hba.le⟩

/-- Extending a rightmost degree-1 leaf `vl` (adjacent only to `vl'`, with all other vertices
strictly left of `(T.pos vl) 0`) outward along `vl' → vl` to `x`
(`T.pos vl ∈ segment ℝ (T.pos vl') x`, `(T.pos vl) 0 < x 0`) preserves `IsSegmentPartition T M`
and exact `totalForkMultiplicity T M` with the **same** segment family `M`. -/
theorem GeometricTree.moveLeaf_segPart {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s : ℕ} {M : Fin s → TreeSegment V}
    (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M)
    {vl vl' : V} (hadj : T.graph.Adj vl' vl) (hdeg : ∀ u, T.graph.Adj u vl → u = vl')
    (hleft : ∀ u, u ≠ vl → (T.pos u) 0 < (T.pos vl) 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hl_seg : T.pos vl ∈ segment ℝ (T.pos vl') x)
    (hx_gt : (T.pos vl) 0 < x 0) :
    IsSegmentPartition (T.moveLeaf vl x) M ∧
      totalForkMultiplicity (T.moveLeaf vl x) M = totalForkMultiplicity T M := by
  classical
  let T' := T.moveLeaf vl x
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  let l := T.pos vl
  let l' := T.pos vl'
  have hl'_lt : l' 0 < l 0 := hleft vl' hadj.ne
  -- Locate the unique segment `i₀` containing edge `s(vl', vl)`.
  obtain ⟨i₀, hi₀_mem, hi₀_uniq⟩ := hM_raw.2.1 s(vl', vl) ((SimpleGraph.mem_edgeSet ..).mpr hadj)
  have hno_vl_edge : ∀ i : Fin s, i ≠ i₀ → ∀ e ∈ (M i).edges, vl ∉ e := by
    intro i hi e he hvl
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.graph.Adj u v := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 he)
      rcases Sym2.mem_iff.mp hvl with rfl | rfl
      · have hv : v = vl' := hdeg v huv.symm
        subst hv; exact hi (hi₀_uniq i (by rwa [Sym2.eq_swap]))
      · have hu : u = vl' := hdeg u huv
        subst hu; exact hi (hi₀_uniq i he)
  have hno_vl_end : ∀ i : Fin s, i ≠ i₀ → (M i).startV ≠ vl ∧ (M i).endV ≠ vl := by
    intro i hi
    have hi_seg := (hM_raw.1 i).2.2.2
    have hlt_all : ∀ z ∈ segment ℝ (T.pos (M i).startV) (T.pos (M i).endV), z 0 < l 0 := by
      rw [← hi_seg]
      intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      rcases hz with ⟨e, he, hze⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [GeometricTree.sym2Segment_mk] at hze
        have hu : u ≠ vl := fun h ↦ hno_vl_edge i hi s(u, v) he (h ▸ Sym2.mem_mk_left u v)
        have hv : v ≠ vl := fun h ↦ hno_vl_edge i hi s(u, v) he (h ▸ Sym2.mem_mk_right u v)
        rcases hze with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hrel : s₁ * (T.pos u) 0 + t₁ * (T.pos v) 0 - l 0 =
            s₁ * ((T.pos u) 0 - l 0) + t₁ * ((T.pos v) 0 - l 0) := by
          linear_combination l 0 * hst₁
        rcases eq_or_lt_of_le hs₁ with rfl | hs_pos
        · have ht1 : t₁ = 1 := by linarith
          subst ht1; linarith [hleft v hv]
        · linarith [mul_neg_of_pos_of_neg hs_pos (sub_neg.mpr (hleft u hu)),
            mul_nonpos_of_nonneg_of_nonpos ht₁ (sub_nonpos.mpr (hleft v hv).le)]
    exact ⟨fun h ↦ (hlt_all _ (left_mem_segment ℝ _ _)).ne (congrArg (· 0) (congrArg T.pos h)),
      fun h ↦ (hlt_all _ (right_mem_segment ℝ _ _)).ne (congrArg (· 0) (congrArg T.pos h))⟩
  have hvl_end : (M i₀).startV = vl ∨ (M i₀).endV = vl := by
    have hmem : l ∈ segment ℝ (T.pos (M i₀).startV) (T.pos (M i₀).endV) := by
      rw [← (hM_raw.1 i₀).2.2.2]
      exact Set.mem_biUnion hi₀_mem
        (by rw [GeometricTree.sym2Segment_mk]; exact right_mem_segment ℝ _ _)
    by_contra hnot; push Not at hnot
    rcases hmem with ⟨s₁, t₁, hs₁, ht₁, hst₁, heq⟩
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    have hrel : s₁ * (T.pos (M i₀).startV) 0 + t₁ * (T.pos (M i₀).endV) 0 - l 0 =
        s₁ * ((T.pos (M i₀).startV) 0 - l 0) + t₁ * ((T.pos (M i₀).endV) 0 - l 0) := by
      linear_combination l 0 * hst₁
    rcases eq_or_lt_of_le hs₁ with rfl | hs_pos
    · have ht1 : t₁ = 1 := by linarith
      subst ht1; linarith [hleft _ hnot.2]
    · linarith [mul_neg_of_pos_of_neg hs_pos (sub_neg.mpr (hleft _ hnot.1)),
        mul_nonpos_of_nonneg_of_nonpos ht₁ (sub_nonpos.mpr (hleft _ hnot.2).le)]
  let w₀ : V := if (M i₀).startV = vl then (M i₀).endV else (M i₀).startV
  have hw₀_ne : w₀ ≠ vl := by
    dsimp only [w₀]; split_ifs with h
    · exact h ▸ (hM_raw.1 i₀).1.symm
    · exact h
  have hw₀_lt : (T.pos w₀) 0 < l 0 := hleft w₀ hw₀_ne
  have hseg_i₀_eq : segment ℝ (T.pos (M i₀).startV) (T.pos (M i₀).endV) =
      segment ℝ (T.pos w₀) l := by
    dsimp only [w₀]
    rcases hvl_end with h | h
    · simp only [h, ↓reduceIte]; exact segment_symm ℝ _ _
    · have hne : (M i₀).startV ≠ vl := h ▸ (hM_raw.1 i₀).1
      simp only [hne, ↓reduceIte, h]; rfl
  have hseg_i₀'_eq : segment ℝ (T'.pos (M i₀).startV) (T'.pos (M i₀).endV) =
      segment ℝ (T.pos w₀) x := by
    dsimp only [w₀]
    rcases hvl_end with h | h
    · have hne : (M i₀).endV ≠ vl := h ▸ (hM_raw.1 i₀).1.symm
      simp only [h, ↓reduceIte, GeometricTree.moveLeaf_pos_self,
        GeometricTree.moveLeaf_pos_ne _ _ hne, T']
      exact segment_symm ℝ _ _
    · have hne : (M i₀).startV ≠ vl := h ▸ (hM_raw.1 i₀).1
      simp only [hne, ↓reduceIte, h, GeometricTree.moveLeaf_pos_self,
        GeometricTree.moveLeaf_pos_ne _ _ hne, T']
  have hl'_mem_w0l : l' ∈ segment ℝ (T.pos w₀) l := by
    rw [← hseg_i₀_eq, ← (hM_raw.1 i₀).2.2.2]
    exact Set.mem_biUnion hi₀_mem
      (by rw [GeometricTree.sym2Segment_mk]; exact left_mem_segment ℝ _ _)
  have hl_mem_w0x : l ∈ segment ℝ (T.pos w₀) x := by
    have hor1 : orient2 (T.pos w₀) l l' = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hl'_mem_w0l
    have hor2 : orient2 l' x l = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hl_seg
    have hor3 : orient2 (T.pos w₀) x l = 0 := by
      have hrel : (l 0 - l' 0) * orient2 (T.pos w₀) x l =
          (x 0 - l 0) * orient2 (T.pos w₀) l l' + (l 0 - (T.pos w₀) 0) * orient2 l' x l := by
        simp only [orient2_eq]; ring
      rw [hor1, hor2, mul_zero, mul_zero, add_zero] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr hl'_lt.ne')
    exact mem_segment_of_orient2_zero hw₀_lt.le hx_gt.le (hw₀_lt.trans hx_gt) hor3
  have hseg_w0x : segment ℝ (T.pos w₀) x = segment ℝ (T.pos w₀) l ∪ segment ℝ l x :=
    segment_eq_union_of_mem_segment hl_mem_w0x
  have hseg_l'x : segment ℝ l' x = segment ℝ l' l ∪ segment ℝ l x :=
    segment_eq_union_of_mem_segment hl_seg
  have hM' : IsSegmentPartition T' M := by
    rw [isSegmentPartition_iff]
    refine ⟨fun i ↦ ?_, by simpa [T'] using hM_raw.2.1, fun i j hij ↦ ?_⟩
    · have hi := hM_raw.1 i
      refine ⟨hi.1, by simpa [T'] using hi.2.1, hi.2.2.1, ?_⟩
      by_cases hi0 : i = i₀
      · rw [hi0, hseg_i₀'_eq, hseg_w0x, ← hseg_i₀_eq, ← (hM_raw.1 i₀).2.2.2]
        ext z
        simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨e, he, hze⟩
          by_cases hEq : e = s(vl', vl)
          · subst hEq
            simp only [GeometricTree.sym2Segment_mk, GeometricTree.moveLeaf_pos_self,
              GeometricTree.moveLeaf_pos_ne _ _ hadj.ne, T'] at hze
            rw [hseg_l'x] at hze
            rcases hze with h1 | h2
            · exact Or.inl ⟨s(vl', vl), hi₀_mem, by simpa [l', l] using h1⟩
            · exact Or.inr h2
          · induction e using Sym2.ind with
            | _ u v =>
              have hu : u ≠ vl := fun h ↦ by
                subst h
                have hv' : v = vl' :=
                  hdeg v ((SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i₀).2.1 he)).symm
                subst hv'; exact hEq Sym2.eq_swap
              have hv : v ≠ vl := fun h ↦ by
                subst h
                have hu' : u = vl' :=
                  hdeg u ((SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i₀).2.1 he))
                subst hu'; exact hEq rfl
              simp only [GeometricTree.sym2Segment_mk, GeometricTree.moveLeaf_pos_ne _ _ hu,
                GeometricTree.moveLeaf_pos_ne _ _ hv, T'] at hze
              exact Or.inl ⟨s(u, v), he, by simpa using hze⟩
        · rintro (⟨e, he, hze⟩ | h2)
          · by_cases hEq : e = s(vl', vl)
            · subst hEq
              refine ⟨s(vl', vl), hi₀_mem, ?_⟩
              simp only [GeometricTree.sym2Segment_mk, GeometricTree.moveLeaf_pos_self,
                GeometricTree.moveLeaf_pos_ne _ _ hadj.ne, T']
              rw [hseg_l'x]; exact Or.inl (by simpa [l', l] using hze)
            · induction e using Sym2.ind with
              | _ u v =>
                have hu : u ≠ vl := fun h ↦ by
                  subst h
                  have hv' : v = vl' :=
                    hdeg v ((SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i₀).2.1 he)).symm
                  subst hv'; exact hEq Sym2.eq_swap
                have hv : v ≠ vl := fun h ↦ by
                  subst h
                  have hu' : u = vl' :=
                    hdeg u ((SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i₀).2.1 he))
                  subst hu'; exact hEq rfl
                exact ⟨s(u, v), he, by
                  simpa [GeometricTree.moveLeaf_pos_ne _ _ hu,
                    GeometricTree.moveLeaf_pos_ne _ _ hv, T'] using hze⟩
          · refine ⟨s(vl', vl), hi₀_mem, ?_⟩
            simp only [GeometricTree.sym2Segment_mk, GeometricTree.moveLeaf_pos_self,
              GeometricTree.moveLeaf_pos_ne _ _ hadj.ne, T']
            rw [hseg_l'x]; exact Or.inr h2
      · have hne_end := hno_vl_end i hi0
        rw [GeometricTree.moveLeaf_pos_ne _ _ hne_end.1,
          GeometricTree.moveLeaf_pos_ne _ _ hne_end.2, ← hi.2.2.2]
        refine Set.iUnion₂_congr fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          have hu : u ≠ vl := fun h ↦ hno_vl_edge i hi0 s(u, v) he (h ▸ Sym2.mem_mk_left u v)
          have hv : v ≠ vl := fun h ↦ hno_vl_edge i hi0 s(u, v) he (h ▸ Sym2.mem_mk_right u v)
          simp [GeometricTree.moveLeaf_pos_ne _ _ hu, GeometricTree.moveLeaf_pos_ne _ _ hv, T']
    · have hcase_i0 : ∀ k : Fin s, k ≠ i₀ →
          openSegment ℝ (T'.pos (M i₀).startV) (T'.pos (M i₀).endV) ∩
            openSegment ℝ (T'.pos (M k).startV) (T'.pos (M k).endV) = ∅ := by
        intro k hk
        have hk_end := hno_vl_end k hk
        rw [GeometricTree.moveLeaf_pos_ne _ _ hk_end.1, GeometricTree.moveLeaf_pos_ne _ _ hk_end.2]
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hz1, hz2⟩
        have hz_lt : z 0 < l 0 := by
          rcases openSegment_subset_segment ℝ _ _ hz2 with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hrel : s₁ * (T.pos (M k).startV) 0 + t₁ * (T.pos (M k).endV) 0 - l 0 =
              s₁ * ((T.pos (M k).startV) 0 - l 0) + t₁ * ((T.pos (M k).endV) 0 - l 0) := by
            linear_combination l 0 * hst₁
          rcases eq_or_lt_of_le hs₁ with rfl | hs_pos
          · have ht1 : t₁ = 1 := by linarith
            subst ht1; linarith [hleft _ hk_end.2]
          · linarith [mul_neg_of_pos_of_neg hs_pos (sub_neg.mpr (hleft _ hk_end.1)),
              mul_nonpos_of_nonneg_of_nonpos ht₁ (sub_nonpos.mpr (hleft _ hk_end.2).le)]
        have hz_seg1 : z ∈ segment ℝ (T.pos w₀) x :=
          hseg_i₀'_eq ▸ openSegment_subset_segment ℝ _ _ hz1
        have hz_ne_w0 : z ≠ T.pos w₀ := by
          intro hEq
          rcases hvl_end with h | h
          · have hne : (M i₀).endV ≠ vl := h ▸ (hM_raw.1 i₀).1.symm
            have hEq' : z = T'.pos (M i₀).endV := by
              simpa [w₀, h, GeometricTree.moveLeaf_pos_ne _ _ hne, T'] using hEq
            rw [hEq'] at hz1
            exact right_not_mem_openSegment (fun heq ↦ by
              have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
              simp only [h, GeometricTree.moveLeaf_pos_self,
                GeometricTree.moveLeaf_pos_ne _ _ hne, T'] at h0
              linarith [hleft _ hne]) hz1
          · have hne : (M i₀).startV ≠ vl := h ▸ (hM_raw.1 i₀).1
            have hEq' : z = T'.pos (M i₀).startV := by
              simpa [w₀, hne, GeometricTree.moveLeaf_pos_ne _ _ hne, T'] using hEq
            rw [hEq'] at hz1
            exact left_not_mem_openSegment (fun heq ↦ by
              have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
              simp only [h, GeometricTree.moveLeaf_pos_self,
                GeometricTree.moveLeaf_pos_ne _ _ hne, T'] at h0
              linarith [hleft _ hne]) hz1
        rw [hseg_w0x] at hz_seg1
        rcases hz_seg1 with h1 | h2
        · have hz_open1 : z ∈ openSegment ℝ (T.pos (M i₀).startV) (T.pos (M i₀).endV) := by
            rw [openSegment_eq_segment_sdiff (fun h ↦ (hM_raw.1 i₀).1 (hnc_raw.2.1 h)), hseg_i₀_eq]
            refine ⟨h1, ?_⟩
            intro hm
            rcases hm with hm1 | hm2
            · rcases hvl_end with h | h
              · linarith [congrArg (· 0) (hm1.trans (congrArg T.pos h))]
              · have hne : (M i₀).startV ≠ vl := h ▸ (hM_raw.1 i₀).1
                exact hz_ne_w0 (hm1.trans (by simp [w₀, hne]))
            · rcases hvl_end with h | h
              · exact hz_ne_w0 (hm2.trans (by simp [w₀, h]))
              · linarith [congrArg (· 0) (hm2.trans (congrArg T.pos h))]
          have hmem : z ∈ openSegment ℝ (T.pos (M i₀).startV) (T.pos (M i₀).endV) ∩
              openSegment ℝ (T.pos (M k).startV) (T.pos (M k).endV) := ⟨hz_open1, hz2⟩
          rw [hM_raw.2.2 i₀ k hk.symm] at hmem; exact hmem
        · linarith [(x_bounds_of_mem_segment hx_gt.le h2).1]
      by_cases hi0 : i = i₀
      · rw [hi0]; exact hcase_i0 j (hi0 ▸ hij.symm)
      · by_cases hj0 : j = i₀
        · rw [hj0, Set.inter_comm]; exact hcase_i0 i (hj0 ▸ hij)
        · have hi_end := hno_vl_end i hi0
          have hj_end := hno_vl_end j hj0
          rw [GeometricTree.moveLeaf_pos_ne _ _ hi_end.1,
            GeometricTree.moveLeaf_pos_ne _ _ hi_end.2,
            GeometricTree.moveLeaf_pos_ne _ _ hj_end.1, GeometricTree.moveLeaf_pos_ne _ _ hj_end.2]
          exact hM_raw.2.2 i j hij
  have htf : totalForkMultiplicity T' M = totalForkMultiplicity T M := by
    rw [totalForkMultiplicity_eq_sum, totalForkMultiplicity_eq_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v = vl
    · rw [hv]
      have hno_open : ∀ (U : GeometricTree V), IsSegmentPartition U M →
          (∀ u, u ≠ vl → (U.pos u) 0 < (U.pos vl) 0) → ¬ IsFork U M vl := by
        intro U hMU hmax hf
        rcases (isFork_iff U M vl).mp hf with ⟨i, ⟨s₁, t₁, hs₁, ht₁, hst₁, heq⟩, _⟩
        have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
        have hne_end := ((isSegmentPartition_iff U M).mp hMU).1 i |>.1
        have hrel : s₁ * (U.pos (M i).startV) 0 + t₁ * (U.pos (M i).endV) 0 - (U.pos vl) 0 =
            s₁ * ((U.pos (M i).startV) 0 - (U.pos vl) 0) +
            t₁ * ((U.pos (M i).endV) 0 - (U.pos vl) 0) := by
          linear_combination (U.pos vl) 0 * hst₁
        have hs_le : (U.pos (M i).startV) 0 ≤ (U.pos vl) 0 := by
          by_cases h : (M i).startV = vl
          · rw [h]
          · exact (hmax _ h).le
        have he_le : (U.pos (M i).endV) 0 ≤ (U.pos vl) 0 := by
          by_cases h : (M i).endV = vl
          · rw [h]
          · exact (hmax _ h).le
        by_cases h1 : (M i).startV = vl
        · have h2 : (M i).endV ≠ vl := h1 ▸ hne_end.symm
          linarith [mul_nonpos_of_nonneg_of_nonpos hs₁.le (sub_nonpos.mpr hs_le),
            mul_neg_of_pos_of_neg ht₁ (sub_neg.mpr (hmax _ h2))]
        · linarith [mul_neg_of_pos_of_neg hs₁ (sub_neg.mpr (hmax _ h1)),
            mul_nonpos_of_nonneg_of_nonpos ht₁.le (sub_nonpos.mpr he_le)]
      have hleft' : ∀ u, u ≠ vl → (T'.pos u) 0 < (T'.pos vl) 0 := fun u hu ↦ by
        rw [GeometricTree.moveLeaf_pos_ne _ _ hu, GeometricTree.moveLeaf_pos_self]
        exact (hleft u hu).trans hx_gt
      rw [forkMultiplicity_eq_zero (hno_open T' hM' hleft'),
        forkMultiplicity_eq_zero (hno_open T hM hleft)]
    · have hopen_iff : ∀ i : Fin s,
          T'.pos v ∈ openSegment ℝ (T'.pos (M i).startV) (T'.pos (M i).endV) ↔
          T.pos v ∈ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) := by
        intro i
        rw [GeometricTree.moveLeaf_pos_ne _ _ hv]
        by_cases hi0 : i = i₀
        · rw [hi0]
          have hv_lt : (T.pos v) 0 < l 0 := hleft v hv
          constructor
          · intro h'
            have hseg' : T.pos v ∈ segment ℝ (T.pos w₀) x :=
              hseg_i₀'_eq ▸ openSegment_subset_segment ℝ _ _ h'
            rw [hseg_w0x] at hseg'
            rcases hseg' with h1 | h2
            · rw [openSegment_eq_segment_sdiff (fun h ↦ (hM_raw.1 i₀).1 (hnc_raw.2.1 h)),
                hseg_i₀_eq]
              refine ⟨h1, ?_⟩
              intro hm
              rcases hm with hm1 | hm2
              · rcases hvl_end with h | h
                · linarith [congrArg (· 0) (hm1.trans (congrArg T.pos h))]
                · have hne : (M i₀).startV ≠ vl := h ▸ (hM_raw.1 i₀).1
                  have hv_eq : T.pos v = T'.pos (M i₀).startV := by
                    simpa [GeometricTree.moveLeaf_pos_ne _ _ hne, T'] using hm1
                  rw [hv_eq] at h'
                  exact left_not_mem_openSegment (fun heq ↦ by
                    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
                    simp only [h, GeometricTree.moveLeaf_pos_self,
                      GeometricTree.moveLeaf_pos_ne _ _ hne, T'] at h0
                    linarith [hleft _ hne]) h'
              · rcases hvl_end with h | h
                · have hne : (M i₀).endV ≠ vl := h ▸ (hM_raw.1 i₀).1.symm
                  have hv_eq : T.pos v = T'.pos (M i₀).endV := by
                    simpa [GeometricTree.moveLeaf_pos_ne _ _ hne, T'] using hm2
                  rw [hv_eq] at h'
                  exact right_not_mem_openSegment (fun heq ↦ by
                    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
                    simp only [h, GeometricTree.moveLeaf_pos_self,
                      GeometricTree.moveLeaf_pos_ne _ _ hne, T'] at h0
                    linarith [hleft _ hne]) h'
                · linarith [congrArg (· 0) (hm2.trans (congrArg T.pos h))]
            · linarith [(x_bounds_of_mem_segment hx_gt.le h2).1]
          · intro h_open
            have hseg : T.pos v ∈ segment ℝ (T.pos w₀) l :=
              hseg_i₀_eq ▸ openSegment_subset_segment ℝ _ _ h_open
            rw [openSegment_eq_segment_sdiff]
            · refine ⟨hseg_i₀'_eq ▸ hseg_w0x ▸ Or.inl hseg, ?_⟩
              intro hm
              rcases hm with hm1 | hm2
              · rcases hvl_end with h | h
                · simp only [h, GeometricTree.moveLeaf_pos_self, T'] at hm1
                  linarith [congrArg (· 0) hm1]
                · have hne : (M i₀).startV ≠ vl := h ▸ (hM_raw.1 i₀).1
                  simp only [GeometricTree.moveLeaf_pos_ne _ _ hne, T'] at hm1
                  rw [hm1] at h_open
                  exact left_not_mem_openSegment (fun heq ↦ (hM_raw.1 i₀).1 (hnc_raw.2.1 heq))
                    h_open
              · rw [Set.mem_singleton_iff] at hm2
                rcases hvl_end with h | h
                · have hne : (M i₀).endV ≠ vl := h ▸ (hM_raw.1 i₀).1.symm
                  simp only [GeometricTree.moveLeaf_pos_ne _ _ hne, T'] at hm2
                  rw [hm2] at h_open
                  exact right_not_mem_openSegment (fun heq ↦ (hM_raw.1 i₀).1 (hnc_raw.2.1 heq))
                    h_open
                · simp only [h, GeometricTree.moveLeaf_pos_self, T'] at hm2
                  linarith [congrArg (· 0) hm2]
            · intro heq
              have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
              rcases hvl_end with h | h
              · have hne : (M i₀).endV ≠ vl := h ▸ (hM_raw.1 i₀).1.symm
                simp only [h, GeometricTree.moveLeaf_pos_self,
                  GeometricTree.moveLeaf_pos_ne _ _ hne, T'] at h0
                linarith [hleft _ hne]
              · have hne : (M i₀).startV ≠ vl := h ▸ (hM_raw.1 i₀).1
                simp only [h, GeometricTree.moveLeaf_pos_self,
                  GeometricTree.moveLeaf_pos_ne _ _ hne, T'] at h0
                linarith [hleft _ hne]
        · have hi_end := hno_vl_end i hi0
          rw [GeometricTree.moveLeaf_pos_ne _ _ hi_end.1,
            GeometricTree.moveLeaf_pos_ne _ _ hi_end.2]
      have hor_same : ∀ (i : Fin s) (z : EuclideanSpace ℝ (Fin 2)),
          (0 < orient2 (T'.pos (M i).startV) (T'.pos (M i).endV) z ↔
            0 < orient2 (T.pos (M i).startV) (T.pos (M i).endV) z) ∧
          (orient2 (T'.pos (M i).startV) (T'.pos (M i).endV) z < 0 ↔
            orient2 (T.pos (M i).startV) (T.pos (M i).endV) z < 0) := by
        intro i z
        by_cases hi0 : i = i₀
        · rw [hi0]
          rcases hvl_end with h | h
          · have hne : (M i₀).endV ≠ vl := h ▸ (hM_raw.1 i₀).1.symm
            have hw : w₀ = (M i₀).endV := by simp [w₀, h]
            rw [h, GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hne]
            have hsign := orient2_same_sign_extend_right (hw ▸ hw₀_lt) hx_gt
              (hw ▸ hl_mem_w0x) (z := z)
            have hsw1 : orient2 x (T.pos (M i₀).endV) z = -orient2 (T.pos (M i₀).endV) x z := by
              simp only [orient2_eq]; ring
            have hsw2 : orient2 (T.pos vl) (T.pos (M i₀).endV) z =
                -orient2 (T.pos (M i₀).endV) (T.pos vl) z := by
              simp only [orient2_eq]; ring
            constructor
            · rw [hsw1, hsw2, Left.neg_pos_iff, Left.neg_pos_iff]
              exact hsign.2
            · rw [hsw1, hsw2, Left.neg_neg_iff, Left.neg_neg_iff]
              exact hsign.1
          · have hne : (M i₀).startV ≠ vl := h ▸ (hM_raw.1 i₀).1
            have hw : w₀ = (M i₀).startV := by simp [w₀, hne]
            rw [h, GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hne]
            exact orient2_same_sign_extend_right (hw ▸ hw₀_lt) hx_gt (hw ▸ hl_mem_w0x)
        · have hi_end := hno_vl_end i hi0
          rw [GeometricTree.moveLeaf_pos_ne _ _ hi_end.1,
            GeometricTree.moveLeaf_pos_ne _ _ hi_end.2]
          exact ⟨Iff.rfl, Iff.rfl⟩
      have hl_open_w0x : l ∈ openSegment ℝ (T.pos w₀) x := by
        rw [openSegment_eq_segment_sdiff (fun h ↦ (hw₀_lt.trans hx_gt).ne (congrArg (· 0) h))]
        exact ⟨hl_mem_w0x, by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h ↦ hw₀_lt.ne' (congrArg (· 0) h), fun h ↦ hx_gt.ne (congrArg (· 0) h)⟩⟩
      have hbranch_same : ∀ (a b : EuclideanSpace ℝ (Fin 2)),
          orient2 a b (T.pos w₀) = 0 →
          (0 < orient2 a b x ↔ 0 < orient2 a b l) ∧ (orient2 a b x < 0 ↔ orient2 a b l < 0) := by
        intro a b hw0_col
        rcases hl_open_w0x with ⟨s₁, t₁, hs₁, ht₁, hst₁, hl_eq⟩
        have hor_lin : orient2 a b l = s₁ * orient2 a b (T.pos w₀) + t₁ * orient2 a b x := by
          rw [← hl_eq]; simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hst₁
        rw [hw0_col, mul_zero, zero_add] at hor_lin
        constructor
        · rw [hor_lin]; exact (mul_pos_iff_of_pos_left ht₁).symm
        · rw [hor_lin]
          exact ⟨fun h ↦ mul_neg_of_pos_of_neg ht₁ h, fun h ↦ neg_of_mul_neg_right h ht₁.le⟩
      have hpos_iff : ∀ i : Fin s,
          T.pos v ∈ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) →
          (HasForkBranchPos T' M i v ↔ HasForkBranchPos T M i v) := by
        intro i hv_in
        have hv_col : orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos v) = 0 :=
          orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _)
            (openSegment_subset_segment ℝ _ _ hv_in)
        rw [hasForkBranchPos_iff, hasForkBranchPos_iff]
        refine exists_congr fun j ↦ and_congr Iff.rfl ?_
        by_cases hj0 : j = i₀
        · rw [hj0]
          rcases hvl_end with h | h
          · have hw : w₀ = (M i₀).endV := by simp [w₀, h]
            simp only [h, hv, false_and, false_or, GeometricTree.moveLeaf_pos_self, T']
            refine and_congr_right fun hv_eq ↦ ?_
            have hw0_col : orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos w₀) = 0 := by
              rwa [hw, ← hv_eq]
            exact ⟨fun h1 ↦ (hbranch_same _ _ hw0_col).1.mp ((hor_same i x).1.mp h1),
              fun h1 ↦ (hor_same i x).1.mpr ((hbranch_same _ _ hw0_col).1.mpr h1)⟩
          · have hne : (M i₀).startV ≠ vl := h ▸ (hM_raw.1 i₀).1
            have hw : w₀ = (M i₀).startV := by simp [w₀, hne]
            simp only [h, hv, false_and, or_false, GeometricTree.moveLeaf_pos_self, T']
            refine and_congr_right fun hv_eq ↦ ?_
            have hw0_col : orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos w₀) = 0 := by
              rwa [hw, ← hv_eq]
            exact ⟨fun h1 ↦ (hbranch_same _ _ hw0_col).1.mp ((hor_same i x).1.mp h1),
              fun h1 ↦ (hor_same i x).1.mpr ((hbranch_same _ _ hw0_col).1.mpr h1)⟩
        · have hj_end := hno_vl_end j hj0
          rw [GeometricTree.moveLeaf_pos_ne _ _ hj_end.1,
            GeometricTree.moveLeaf_pos_ne _ _ hj_end.2]
          exact or_congr (and_congr Iff.rfl (hor_same i _).1) (and_congr Iff.rfl (hor_same i _).1)
      have hneg_iff : ∀ i : Fin s,
          T.pos v ∈ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) →
          (HasForkBranchNeg T' M i v ↔ HasForkBranchNeg T M i v) := by
        intro i hv_in
        have hv_col : orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos v) = 0 :=
          orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _)
            (openSegment_subset_segment ℝ _ _ hv_in)
        rw [hasForkBranchNeg_iff, hasForkBranchNeg_iff]
        refine exists_congr fun j ↦ and_congr Iff.rfl ?_
        by_cases hj0 : j = i₀
        · rw [hj0]
          rcases hvl_end with h | h
          · have hw : w₀ = (M i₀).endV := by simp [w₀, h]
            simp only [h, hv, false_and, false_or, GeometricTree.moveLeaf_pos_self, T']
            refine and_congr_right fun hv_eq ↦ ?_
            have hw0_col : orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos w₀) = 0 := by
              rwa [hw, ← hv_eq]
            exact ⟨fun h1 ↦ (hbranch_same _ _ hw0_col).2.mp ((hor_same i x).2.mp h1),
              fun h1 ↦ (hor_same i x).2.mpr ((hbranch_same _ _ hw0_col).2.mpr h1)⟩
          · have hne : (M i₀).startV ≠ vl := h ▸ (hM_raw.1 i₀).1
            have hw : w₀ = (M i₀).startV := by simp [w₀, hne]
            simp only [h, hv, false_and, or_false, GeometricTree.moveLeaf_pos_self, T']
            refine and_congr_right fun hv_eq ↦ ?_
            have hw0_col : orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos w₀) = 0 := by
              rwa [hw, ← hv_eq]
            exact ⟨fun h1 ↦ (hbranch_same _ _ hw0_col).2.mp ((hor_same i x).2.mp h1),
              fun h1 ↦ (hor_same i x).2.mpr ((hbranch_same _ _ hw0_col).2.mpr h1)⟩
        · have hj_end := hno_vl_end j hj0
          rw [GeometricTree.moveLeaf_pos_ne _ _ hj_end.1,
            GeometricTree.moveLeaf_pos_ne _ _ hj_end.2]
          exact or_congr (and_congr Iff.rfl (hor_same i _).2) (and_congr Iff.rfl (hor_same i _).2)
      by_cases hf : IsFork T M v
      · rcases (isFork_iff T M v).mp hf with ⟨i, hi_in, hbr⟩
        have hi_in' := (hopen_iff i).mpr hi_in
        by_cases h2 : HasForkBranchPos T M i v ∧ HasForkBranchNeg T M i v
        · rw [forkMultiplicity_eq_two hM' hi_in' ((hpos_iff i hi_in).mpr h2.1)
              ((hneg_iff i hi_in).mpr h2.2),
            forkMultiplicity_eq_two hM hi_in h2.1 h2.2]
        · have h2' : ¬ (HasForkBranchPos T' M i v ∧ HasForkBranchNeg T' M i v) :=
            fun h ↦ h2 ⟨(hpos_iff i hi_in).mp h.1, (hneg_iff i hi_in).mp h.2⟩
          rw [forkMultiplicity_eq_one hM' hi_in' hbr h2', forkMultiplicity_eq_one hM hi_in hbr h2]
      · have hf' : ¬ IsFork T' M v := by
          intro h'; apply hf
          rcases (isFork_iff T' M v).mp h' with ⟨i, hi_in', hbr⟩
          exact (isFork_iff T M v).mpr ⟨i, (hopen_iff i).mp hi_in', hbr⟩
        rw [forkMultiplicity_eq_zero hf', forkMultiplicity_eq_zero hf]
  exact ⟨hM', htf⟩

end MoveLeafSegPart

/-! ### Left-Ray First-Hit Primitive -/

section FirstHit

/-- Given a finite noncrossing tree `T` containing a vertical barrier
`segment ℝ (mkPt x₀ Y_lo) (mkPt x₀ Y_hi)` and two points `p_start, p_dir` with
`x₀ < p_dir 0 < p_start 0`, `segment ℝ p_start p_dir ∩ T.pointSet = ∅`, and the line
`ℓ(p_start, p_dir)` crossing `x = x₀` strictly inside `(Y_lo, Y_hi)`, there exists a first hit
point `f ∈ T.pointSet` on the leftward ray `p_start → p_dir` such that
`p_dir ∈ openSegment ℝ f p_start`, `segment ℝ f p_start ∩ T.pointSet = {f}`, `f 0 < p_dir 0`,
and `orient2 p_start p_dir f = 0`. -/
theorem exists_firstHit_leftRay {V : Type*} [Finite V] {T : GeometricTree V}
    {x₀ Y_lo Y_hi : ℝ} {p_start p_dir : EuclideanSpace ℝ (Fin 2)}
    (hbar : segment ℝ (mkPt x₀ Y_lo) (mkPt x₀ Y_hi) ⊆ T.pointSet)
    (hx₀ : x₀ < p_dir 0) (hpd : p_dir 0 < p_start 0)
    (hdisj : segment ℝ p_start p_dir ∩ T.pointSet = ∅)
    (hy_lo : Y_lo < p_start 1 + ((p_start 0 - x₀) / (p_start 0 - p_dir 0)) * (p_dir 1 - p_start 1))
    (hy_hi : p_start 1 +
      ((p_start 0 - x₀) / (p_start 0 - p_dir 0)) * (p_dir 1 - p_start 1) < Y_hi) :
    ∃ f : EuclideanSpace ℝ (Fin 2),
      f ∈ T.pointSet ∧
      p_dir ∈ openSegment ℝ f p_start ∧
      segment ℝ f p_start ∩ T.pointSet = {f} ∧
      f 0 < p_dir 0 ∧
      orient2 p_start p_dir f = 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p_start + t • (p_dir - p_start)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := { t : ℝ | 0 ≤ t ∧ γ t ∈ T.pointSet }
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter ((isCompact_tree_pointSet T).isClosed.preimage hγ_cont)
  let t₀ : ℝ := (p_start 0 - x₀) / (p_start 0 - p_dir 0)
  have ht₀_gt1 : 1 < t₀ := (one_lt_div (sub_pos.mpr hpd)).mpr (by linarith)
  have hγ_t₀_x : (γ t₀) 0 = x₀ := by
    simp only [γ, t₀, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hne : p_start 0 - p_dir 0 ≠ 0 := by linarith
    field_simp [hne]; ring
  have hγ_t₀_bar : γ t₀ ∈ segment ℝ (mkPt x₀ Y_lo) (mkPt x₀ Y_hi) := by
    have hY_pos : 0 < Y_hi - Y_lo := by linarith
    let s : ℝ := ((γ t₀) 1 - Y_lo) / (Y_hi - Y_lo)
    have hy_eq : (γ t₀) 1 = p_start 1 + t₀ * (p_dir 1 - p_start 1) := by
      simp [γ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    have hs0 : 0 ≤ s := div_nonneg (by rw [hy_eq]; linarith) hY_pos.le
    have hs1 : s ≤ 1 := (div_le_one hY_pos).mpr (by rw [hy_eq]; linarith)
    refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
    apply pt_ext
    · rw [hγ_t₀_x]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one, s]
      field_simp [hY_pos.ne']; ring
  have hS_ne : S.Nonempty := ⟨t₀, by linarith, hbar hγ_t₀_bar⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
  let t_min : ℝ := sInf S
  have ht_mem : t_min ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_le : ∀ t ∈ S, t_min ≤ t := fun t ht ↦ csInf_le hS_bdd ht
  have ht_gt1 : 1 < t_min := by
    by_contra hle; push Not at hle
    have hmem_seg : γ t_min ∈ segment ℝ p_start p_dir := by
      refine ⟨1 - t_min, t_min, by linarith, ht_mem.1, by ring, ?_⟩
      dsimp only [γ]; module
    have hmem_inter : γ t_min ∈ segment ℝ p_start p_dir ∩ T.pointSet := ⟨hmem_seg, ht_mem.2⟩
    rw [hdisj] at hmem_inter; exact hmem_inter
  let f := γ t_min
  have hf_x : f 0 < p_dir 0 := by
    simp only [f, γ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    nlinarith
  have hpd_open : p_dir ∈ openSegment ℝ f p_start := by
    refine ⟨1 / t_min, 1 - 1 / t_min, div_pos one_pos (by linarith), ?_, by ring, ?_⟩
    · rw [sub_pos, div_lt_one (by linarith)]; exact ht_gt1
    · apply pt_ext <;>
        (simp only [f, γ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul];
         field_simp [(by linarith : t_min ≠ 0)]; ring)
  have hor_f : orient2 p_start p_dir f = 0 := by
    simp only [f, γ, orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  refine ⟨f, ht_mem.2, hpd_open, ?_, hf_x, hor_f⟩
  apply Subset.antisymm
  · rintro z ⟨⟨a, b, ha, hb, hab, rfl⟩, hzt⟩
    rw [Set.mem_singleton_iff]
    have hz_eq : a • f + b • p_start = γ (a * t_min) := by
      dsimp only [f, γ]
      have : b = 1 - a := by linarith
      rw [this]; module
    have hat_mem : a * t_min ∈ S := ⟨mul_nonneg ha ht_mem.1, hz_eq ▸ hzt⟩
    have hat_ge : t_min ≤ a * t_min := ht_le _ hat_mem
    have ha1 : a = 1 := by nlinarith
    have hb0 : b = 0 := by linarith
    rw [ha1, hb0, one_smul, zero_smul, add_zero]
  · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    exact ⟨left_mem_segment ℝ f p_start, ht_mem.2⟩

end FirstHit

end Papers.arxiv_2303_04350
