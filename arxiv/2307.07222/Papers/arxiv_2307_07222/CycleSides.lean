module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.DipathTree
public import Papers.arxiv_2307_07222.Triangulation

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Fundamental Cycles and Jordan Face-Side Partitions (Section 2)

Given a finite planar digraph `G` equipped with a `PlanarTriangulation` `Tri` of
`G.toSimpleGraphInclusive` and a `DipathSpanningTree` `T` of `G`, this module develops fundamental
cycles of non-tree triangulation edges, their `≤ 6`-piece strict directed-path decompositions, and
the Jordan inside/outside face partition (`facesIn` / `facesOut`) induced by simple cycles of
`Tri.M`.

## Main definitions

* `Papers.arxiv_2307_07222.treePath` and `Papers.arxiv_2307_07222.fundamentalCycle`: the unique
  fundamental simple cycle `C_e` of a non-tree triangulation edge `e = s(u, v)`.
* `Papers.arxiv_2307_07222.facesIn` and `Papers.arxiv_2307_07222.facesOut`: the Jordan
  inside/outside face partition induced by a simple cycle `C` in `Tri.M`.

## Main results

* `Papers.arxiv_2307_07222.fundamentalCycle_strict_sliceCover`: every fundamental cycle `C_e`
  partitions into at most `6` pairwise-disjoint nonempty directed paths of `G` (forward or
  reversed), each strictly smaller than `C_e`.
* `Papers.arxiv_2307_07222.edge_same_side_of_notMem_cycleEdgeSet` and
  `Papers.arxiv_2307_07222.edge_opposite_sides_of_mem_cycleEdgeSet`: side preservation across
  non-cycle edges and side reversal across cycle edges.
* `Papers.arxiv_2307_07222.vertex_mem_cycle_of_both_sides` and
  `Papers.arxiv_2307_07222.two_sector_same_side_at_shared_degree_two`: local topological
  separation lemmas bounding boundary subpaths and apices in `DecompositionTree`.

## References

* Gary L. Miller, *"Finding small simple cycle separators for 2-connected planar graphs"*,
  Journal of Computer and System Sciences **32**(3) (1986), 265--279.
* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Complex Function Set SimpleGraph TauCeti ChenYuPlanar
open scoped unitInterval

section FundamentalCycles

variable {V : Type*} {G : Digraph V}

/-- The unique simple path in `T.tree` between `u` and `v`. -/
noncomputable def treePath (T : DipathSpanningTree G) (u v : V) :
    {p : T.tree.Walk u v // p.IsPath} :=
  ⟨(T.isTree.existsUnique_path u v).choose, (T.isTree.existsUnique_path u v).choose_spec.1⟩

/-- The fundamental cycle of a non-tree edge `s(u, v) ∈ E(Tri.M) \ E(T.tree)`, given as the vertex
support of the unique tree path from `u` to `v`. -/
noncomputable def fundamentalCycle (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) {u v : V} (_huv : Tri.M.Adj u v) (_hnT : ¬ T.tree.Adj u v) :
    List V :=
  (treePath T u v).1.support

lemma fundamentalCycle_eq (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) {u v : V} (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v) :
    fundamentalCycle Tri T huv hnT = (treePath T u v).1.support := by rfl

lemma tree_le_triangulation (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) : T.tree ≤ Tri.M :=
  T.tree_le.trans Tri.le_M

/-- Helper: `walkOfAdjChain` on a walk's support recovers its exact edge list. -/
private lemma edges_walkOfAdjChain {H : SimpleGraph V} {u v : V} (p : H.Walk u v) :
    (walkOfAdjChain p.support (Walk.support_ne_nil p) (isAdjChain_support p)).edges = p.edges := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    cases q with
    | nil => rfl
    | cons hbd r =>
      change s(a, b) :: (walkOfAdjChain (b :: r.support) _ _).edges =
        s(a, b) :: (Walk.cons hbd r).edges
      exact congrArg (s(a, b) :: ·) ih

lemma fundamentalCycle_isSimpleCycle (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) {u v : V} (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v) :
    IsSimpleCycle Tri.M (fundamentalCycle Tri T huv hnT) := by
  dsimp only [fundamentalCycle]
  set p := (treePath T u v).1
  have hp : p.IsPath := (treePath T u v).2
  have hle : T.tree ≤ Tri.M := tree_le_triangulation Tri T
  have hlen2 : 2 ≤ p.length := by
    cases p with
    | nil => exact (huv.ne rfl).elim
    | cons h1 q =>
      cases q with
      | nil => exact (hnT h1).elim
      | cons _ _ => simp
  have hsupp_len : 3 ≤ p.support.length := by rw [Walk.length_support]; omega
  refine ⟨hp.support_nodup, hsupp_len, fun i hi ↦ ?_⟩
  by_cases hlast : i + 1 = p.support.length
  · have hmod : (i + 1) % p.support.length = 0 := by rw [hlast, Nat.mod_self]
    have hi_last : p.support[i]'hi = v := by
      have hgl := Walk.getLast_support p
      rw [List.getLast_eq_getElem] at hgl
      have hidx : i = p.support.length - 1 := by omega
      cases hidx
      exact hgl
    have h0 : p.support[(i + 1) % p.support.length]'(Nat.mod_lt _ (by omega)) = u := by
      simp only [hmod]
      have hh := Walk.head_support p
      simp [← List.head_eq_getElem_zero, hh]
    rw [hi_last, h0]
    exact huv.symm
  · have hmod : (i + 1) % p.support.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hadj := List.isChain_iff_getElem.mp p.isChain_adj_support i (by omega)
    simpa only [hmod] using hle hadj

lemma cycleEdgeSet_fundamentalCycle (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) {u v : V} (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v) :
    cycleEdgeSet (fundamentalCycle Tri T huv hnT) =
      insert s(u, v) {e | e ∈ (treePath T u v).1.edges} := by
  dsimp only [fundamentalCycle]
  set p := (treePath T u v).1
  have hlen3 : 3 ≤ p.support.length := (fundamentalCycle_isSimpleCycle Tri T huv hnT).2.1
  have hedges : ∀ e : Sym2 V, e ∈ p.edges ↔
      ∃ i, ∃ hi : i + 1 < p.support.length,
        e = s(p.support[i]'(by omega), p.support[i + 1]'hi) := by
    intro e
    rw [← edges_walkOfAdjChain p, mem_edges_walkOfAdjChain_iff]
  ext e
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, hedges]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hlast : i + 1 = p.support.length
    · left
      have hmod : (i + 1) % p.support.length = 0 := by rw [hlast, Nat.mod_self]
      have hi_last : p.support[i]'hi = v := by
        have hgl := Walk.getLast_support p
        rw [List.getLast_eq_getElem] at hgl
        have hidx : i = p.support.length - 1 := by omega
        cases hidx
        exact hgl
      have h0 : p.support[(i + 1) % p.support.length]'(Nat.mod_lt _ (by omega)) = u := by
        simp only [hmod]
        have hh := Walk.head_support p
        simp [← List.head_eq_getElem_zero, hh]
      rw [hi_last, h0, Sym2.eq_swap]
    · right
      have hmod : (i + 1) % p.support.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨i, by omega, ?_⟩
      simp only [hmod]
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · refine ⟨p.support.length - 1, by omega, ?_⟩
      have hmod : (p.support.length - 1 + 1) % p.support.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hi_last : p.support[p.support.length - 1]'(by omega) = v := by
        have hgl := Walk.getLast_support p
        rw [List.getLast_eq_getElem] at hgl
        exact hgl
      have h0 : p.support[(p.support.length - 1 + 1) % p.support.length]'(Nat.mod_lt _ (by omega)) =
          u := by
        simp only [hmod]
        have hh := Walk.head_support p
        simp [← List.head_eq_getElem_zero, hh]
      rw [hi_last, h0, Sym2.eq_swap]
    · refine ⟨i, by omega, ?_⟩
      have hmod : (i + 1) % p.support.length = i + 1 := Nat.mod_eq_of_lt hi
      simp only [hmod]

/-- Every fundamental cycle `C_e` decomposes into at most `6` pairwise-disjoint nonempty contiguous
directed paths of `G` (forward or reversed), each strictly shorter than `C_e` (so `V(s) ⊊ V(C_e)`).
-/
theorem fundamentalCycle_strict_sliceCover (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) {u v : V} (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v) :
    ∃ slices : List (List V × Bool),
      slices.length ≤ 6 ∧
      (slices.map Prod.fst).flatten = fundamentalCycle Tri T huv hnT ∧
      ∀ s ∈ slices, s.1 ≠ [] ∧ s.1.length < (fundamentalCycle Tri T huv hnT).length ∧
        (if s.2 then s.1.IsChain G.Adj else s.1.reverse.IsChain G.Adj) := by
  dsimp only [fundamentalCycle]
  set C := (treePath T u v).1.support
  have hC3 : 3 ≤ C.length := (fundamentalCycle_isSimpleCycle Tri T huv hnT).2.1
  obtain ⟨slices, hlen, hflat, hprops⟩ := T.sliceCover u v (treePath T u v).1 (treePath T u v).2
  by_cases h1 : slices.length ≤ 1
  · cases slices with
    | nil =>
      simp only [List.map_nil, List.flatten_nil] at hflat
      have : C.length = 0 := by dsimp only [C]; rw [← hflat]; rfl
      omega
    | cons a tl =>
      cases tl with
      | nil =>
        have ha_eq : a.1 = C := by simpa using hflat
        have ha_chain := (hprops a (List.mem_cons_self ..)).2
        let s1 : List V × Bool := (a.1.take 1, a.2)
        let s2 : List V × Bool := (a.1.drop 1, a.2)
        refine ⟨[s1, s2], by simp, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, s1, s2, List.take_append_drop, ha_eq]
        · intro s hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · have hlen1 : s1.1.length = 1 := by simp [s1, ha_eq]; omega
            refine ⟨?_, by omega, ?_⟩
            · intro h0; rw [h0] at hlen1; simp at hlen1
            · split_ifs
              · rw [List.isChain_iff_getElem]; intro i hi; omega
              · rw [List.isChain_iff_getElem]; intro i hi
                simp only [List.length_reverse] at hi; omega
          · have hlen2 : s2.1.length = C.length - 1 := by simp [s2, ha_eq]
            refine ⟨?_, by omega, ?_⟩
            · intro h0; rw [h0] at hlen2; simp at hlen2; omega
            · split_ifs at ha_chain ⊢
              · rw [List.isChain_iff_getElem] at ha_chain ⊢
                intro i hi
                simp only [s2, List.length_drop] at hi
                simp only [s2, List.getElem_drop]
                simpa [Nat.add_assoc] using ha_chain (1 + i) (by omega)
              · have hrev : s2.1.reverse = a.1.reverse.take (a.1.length - 1) := by
                  have hsplit := congrArg List.reverse (List.take_append_drop 1 a.1)
                  rw [List.reverse_append] at hsplit
                  have hlen_d : (a.1.drop 1).reverse.length = a.1.length - 1 := by simp
                  simpa [s2] using (by rw [← hsplit, List.take_left' hlen_d] :
                    (a.1.drop 1).reverse = a.1.reverse.take (a.1.length - 1))
                rw [hrev, List.isChain_iff_getElem]
                rw [List.isChain_iff_getElem] at ha_chain
                intro i hi
                simp only [List.length_take, List.length_reverse,
                  Nat.min_eq_left (Nat.sub_le _ _)] at hi
                simp only [List.getElem_take]
                exact ha_chain i (by simp; omega)
      | cons _ _ => simp at h1
  · refine ⟨slices, hlen, hflat, fun s hs ↦ ?_⟩
    have ⟨hne, hch⟩ := hprops s hs
    refine ⟨hne, ?_, hch⟩
    -- Since `slices.length ≥ 2` and every other slice is nonempty, `s.1.length < C.length`
    have hsum : (slices.map (fun x ↦ x.1.length)).sum = C.length := by
      dsimp only [C]; rw [← hflat, List.length_flatten, List.map_map]; rfl
    obtain ⟨k, hk, hsk⟩ := List.getElem_of_mem hs
    have hother : ∃ j, ∃ hj : j < slices.length, j ≠ k := by
      by_cases hk0 : k = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    obtain ⟨j, hj, hjk⟩ := hother
    have hpos_j : 1 ≤ (slices[j]'hj).1.length :=
      List.length_pos_of_ne_nil (hprops _ (List.getElem_mem hj)).1
    -- Sum of two distinct positions `k, j` in a list of nats is `≤ sum`
    have hpair_le : ∀ (l : List ℕ) (a b : ℕ) (ha : a < l.length) (hb : b < l.length),
        a ≠ b → l[a]'ha + l[b]'hb ≤ l.sum := by
      intro l
      induction l with
      | nil => intro _ _ ha; simp at ha
      | cons x tl ih =>
        intro a b ha hb hab
        cases a with
        | zero =>
          cases b with
          | zero => exact (hab rfl).elim
          | succ b' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
            have := List.le_sum_of_mem (List.getElem_mem (l := tl) (by simpa using hb))
            omega
        | succ a' =>
          cases b with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
            have := List.le_sum_of_mem (List.getElem_mem (l := tl) (by simpa using ha))
            omega
          | succ b' =>
            simp only [List.getElem_cons_succ, List.sum_cons]
            have := ih a' b' (by simpa using ha) (by simpa using hb) (by omega)
            omega
    have hle_sum := hpair_le (slices.map (fun x ↦ x.1.length)) k j (by simpa using hk)
      (by simpa using hj) (Ne.symm hjk)
    simp only [List.getElem_map, hsk] at hle_sum
    omega

end FundamentalCycles

section FacePartitionByCycle

variable {V : Type*} {G : SimpleGraph V}

/-- Faces lying strictly inside the Jordan curve of a simple cycle `C` in `Tri.M`. -/
def facesIn (Tri : PlanarTriangulation G) (C : List V) : Set Tri.Face :=
  {f | Tri.faceRegion f ⊆ jordanInside (cycleCurve Tri.D.ν Tri.edgePath C)}

/-- Faces lying strictly outside the Jordan curve of a simple cycle `C` in `Tri.M`. -/
def facesOut (Tri : PlanarTriangulation G) (C : List V) : Set Tri.Face :=
  {f | Tri.faceRegion f ⊆ jordanOutside (cycleCurve Tri.D.ν Tri.edgePath C)}

lemma mem_facesIn_iff (Tri : PlanarTriangulation G) (C : List V) {f : Tri.Face} :
    f ∈ facesIn Tri C ↔ Tri.faceRegion f ⊆ jordanInside (cycleCurve Tri.D.ν Tri.edgePath C) := by
  rfl

lemma mem_facesOut_iff (Tri : PlanarTriangulation G) (C : List V) {f : Tri.Face} :
    f ∈ facesOut Tri C ↔ Tri.faceRegion f ⊆ jordanOutside (cycleCurve Tri.D.ν Tri.edgePath C) := by
  rfl

lemma cycleCurve_subset_drawingSet (Tri : PlanarTriangulation G) (C : List V) :
    cycleCurve Tri.D.ν Tri.edgePath C ⊆ planarDrawingSet Tri.M Tri.D.ν Tri.edgePath := by
  intro z hz
  rw [mem_cycleCurve_iff] at hz
  rcases hz with ⟨u, v, huv, _, hz⟩
  exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hz⟩)

lemma mem_facesIn_or_facesOut [Finite V] (Tri : PlanarTriangulation G) {C : List V}
    (hC : IsSimpleCycle Tri.M C) (f : Tri.Face) :
    f ∈ facesIn Tri C ∨ f ∈ facesOut Tri C := by
  have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar hC
  have hdisj : Disjoint (Tri.faceRegion f) (cycleCurve Tri.D.ν Tri.edgePath C) :=
    (Tri.faceRegion_disjoint_drawingSet f).mono_right (cycleCurve_subset_drawingSet Tri C)
  exact hJC.subset_jordanInside_or_jordanOutside (Tri.isConnected_faceRegion f).isPreconnected hdisj

lemma disjoint_facesIn_facesOut (Tri : PlanarTriangulation G) (C : List V) :
    Disjoint (facesIn Tri C) (facesOut Tri C) := by
  refine Set.disjoint_left.mpr fun f hin hout ↦ ?_
  obtain ⟨z, hz⟩ := Tri.nonempty_faceRegion f
  exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _) (hin hz) (hout hz)

lemma not_mem_facesIn_iff_mem_facesOut [Finite V] (Tri : PlanarTriangulation G) {C : List V}
    (hC : IsSimpleCycle Tri.M C) (f : Tri.Face) :
    f ∉ facesIn Tri C ↔ f ∈ facesOut Tri C := by
  constructor
  · intro hnot
    rcases mem_facesIn_or_facesOut Tri hC f with hin | hout
    · exact (hnot hin).elim
    · exact hout
  · intro hout hin
    exact Set.disjoint_left.mp (disjoint_facesIn_facesOut Tri C) hin hout

/-- Two faces sharing an edge `s(x, y) ∉ cycleEdgeSet C` lie on the same side of `C`. -/
lemma edge_same_side_of_notMem_cycleEdgeSet [Finite V] (Tri : PlanarTriangulation G)
    {C : List V} (hC : IsSimpleCycle Tri.M C)
    {x y : V} (hxy : Tri.M.Adj x y) (hnot : s(x, y) ∉ cycleEdgeSet C)
    {f₁ f₂ : Tri.Face} (hf₁ : Tri.edgeOnFace f₁ x y) (hf₂ : Tri.edgeOnFace f₂ x y) :
    f₁ ∈ facesIn Tri C ↔ f₂ ∈ facesIn Tri C := by
  set J := cycleCurve Tri.D.ν Tri.edgePath C
  have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar hC
  let t0 : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  have ht0 : t0 ∈ Ioo (0 : unitInterval) 1 :=
    ⟨show (0 : ℝ) < 2⁻¹ by norm_num, show (2⁻¹ : ℝ) < 1 by norm_num⟩
  let m : ℂ := Tri.edgePath hxy t0
  have hm_ioo : m ∈ Tri.edgePath hxy '' Ioo (0 : unitInterval) 1 := ⟨t0, ht0, rfl⟩
  have hm_notJ : m ∉ J :=
    Set.disjoint_left.mp
      (ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve Tri.D.planar hxy hnot) hm_ioo
  have hm_fr : ∀ f : Tri.Face, Tri.edgeOnFace f x y → m ∈ frontier (Tri.faceRegion f) := by
    intro f hf
    rw [Tri.frontier_faceRegion_eq_cycleCurve f]
    exact edge_range_subset_cycleCurve hxy ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp hf) ⟨t0, rfl⟩
  have hm_cl1 : m ∈ closure (Tri.faceRegion f₁) := (hm_fr f₁ hf₁).1
  have hm_cl2 : m ∈ closure (Tri.faceRegion f₂) := (hm_fr f₂ hf₂).1
  have hmeet : ∀ (U : Set ℂ), IsOpen U → m ∈ U → ∀ f : Tri.Face, m ∈ closure (Tri.faceRegion f) →
      (Tri.faceRegion f ∩ U).Nonempty := fun U hU hmU f hmcl ↦ by
    rcases mem_closure_iff.mp hmcl U hU hmU with ⟨z, hzU, hzf⟩
    exact ⟨z, hzf, hzU⟩
  have hm_or : m ∈ jordanInside J ∨ m ∈ jordanOutside J := by
    have : m ∈ Jᶜ := hm_notJ
    rwa [← jordanInside_union_jordanOutside J] at this
  rcases hm_or with hmin | hmout
  · have h1 : f₁ ∈ facesIn Tri C := by
      rcases mem_facesIn_or_facesOut Tri hC f₁ with hin | hout
      · exact hin
      · obtain ⟨z, hz1, hzin⟩ := hmeet _ hJC.isOpen_jordanInside hmin f₁ hm_cl1
        exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) hzin (hout hz1)).elim
    have h2 : f₂ ∈ facesIn Tri C := by
      rcases mem_facesIn_or_facesOut Tri hC f₂ with hin | hout
      · exact hin
      · obtain ⟨z, hz2, hzin⟩ := hmeet _ hJC.isOpen_jordanInside hmin f₂ hm_cl2
        exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) hzin (hout hz2)).elim
    exact iff_of_true h1 h2
  · have h1 : f₁ ∉ facesIn Tri C := by
      intro hin
      obtain ⟨z, hz1, hzout⟩ := hmeet _ hJC.isOpen_jordanOutside hmout f₁ hm_cl1
      exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) (hin hz1) hzout
    have h2 : f₂ ∉ facesIn Tri C := by
      intro hin
      obtain ⟨z, hz2, hzout⟩ := hmeet _ hJC.isOpen_jordanOutside hmout f₂ hm_cl2
      exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) (hin hz2) hzout
    exact iff_of_false h1 h2

/-- Two distinct faces sharing an edge `s(x, y) ∈ cycleEdgeSet C` lie on opposite sides of `C`. -/
lemma edge_opposite_sides_of_mem_cycleEdgeSet [Finite V] (Tri : PlanarTriangulation G)
    {C : List V} (hC : IsSimpleCycle Tri.M C)
    {x y : V} (hxy : Tri.M.Adj x y) (hmem : s(x, y) ∈ cycleEdgeSet C)
    {f₁ f₂ : Tri.Face} (hne : f₁ ≠ f₂)
    (hf₁ : Tri.edgeOnFace f₁ x y) (hf₂ : Tri.edgeOnFace f₂ x y) :
    (f₁ ∈ facesIn Tri C ∧ f₂ ∈ facesOut Tri C) ∨ (f₁ ∈ facesOut Tri C ∧ f₂ ∈ facesIn Tri C) := by
  classical
  set J := cycleCurve Tri.D.ν Tri.edgePath C
  have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar hC
  let t0 : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  have ht0 : t0 ∈ Ioo (0 : unitInterval) 1 :=
    ⟨show (0 : ℝ) < 2⁻¹ by norm_num, show (2⁻¹ : ℝ) < 1 by norm_num⟩
  let m : ℂ := Tri.edgePath hxy t0
  have hm_ioo : m ∈ Tri.edgePath hxy '' Ioo (0 : unitInterval) 1 := ⟨t0, ht0, rfl⟩
  have hm_J : m ∈ J := edge_range_subset_cycleCurve hxy hmem ⟨t0, rfl⟩
  -- Build a closed set `K` containing `planarDrawingSet (M \ {e})` and `closure (faceRegion f)`
  -- for all `f ∉ {f₁, f₂}`, and show `m ∉ K`!
  let Mdel := Tri.M.deleteEdges {s(x, y)}
  let Ddel := planarDrawingSet Mdel Tri.D.ν (fun _ _ h ↦ Tri.edgePath (deleteEdges_le _ h))
  have hDdel_closed : IsClosed Ddel := isCompact_planarDrawingSet.isClosed
  have hm_not_Ddel : m ∉ Ddel := by
    intro hm
    rw [mem_planarDrawingSet_iff] at hm
    rcases hm with ⟨w, hw⟩ | ⟨a, b, hab, t, ht⟩
    · exact Tri.D.planar.vertex_notMem_image_Ioo hxy w (hw.symm ▸ hm_ioo)
    · have habM : Tri.M.Adj a b := deleteEdges_le _ hab
      have hne_ab : s(x, y) ≠ s(a, b) := Ne.symm (deleteEdges_adj.mp hab).2
      by_cases ht_end : t = 0 ∨ t = 1
      · rcases ht_end with rfl | rfl
        · have hma : m = Tri.D.ν a := by simpa using ht.symm
          exact Tri.D.planar.vertex_notMem_image_Ioo hxy a (hma ▸ hm_ioo)
        · have hmb : m = Tri.D.ν b := by simpa using ht.symm
          exact Tri.D.planar.vertex_notMem_image_Ioo hxy b (hmb ▸ hm_ioo)
      · push Not at ht_end
        have ht_ioo : t ∈ Ioo (0 : unitInterval) 1 :=
          ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht_end.1), lt_of_le_of_ne t.2.2 ht_end.2⟩
        exact Set.disjoint_left.mp (Tri.D.planar.disjoint_image_Ioo hxy habM hne_ab)
          hm_ioo ⟨t, ht_ioo, ht⟩
  have : Fintype Tri.Face := Fintype.ofFinite Tri.Face
  let otherFaces : Set Tri.Face := {f | f ≠ f₁ ∧ f ≠ f₂}
  have hother_closed : IsClosed (⋃ f ∈ otherFaces, closure (Tri.faceRegion f)) :=
    (Set.toFinite otherFaces).isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hm_not_other : m ∉ ⋃ f ∈ otherFaces, closure (Tri.faceRegion f) := by
    simp only [Set.mem_iUnion]
    rintro ⟨f, ⟨hfne1, hfne2⟩, hmcl⟩
    have hm_not_reg : m ∉ Tri.faceRegion f := fun hreg ↦
      Set.disjoint_left.mp (Tri.faceRegion_disjoint_drawingSet f) hreg
        (mem_planarDrawingSet_iff.mpr (Or.inr ⟨x, y, hxy, ⟨t0, rfl⟩⟩))
    have hm_fr : m ∈ frontier (Tri.faceRegion f) := by
      rw [frontier, (Tri.isOpen_faceRegion f).interior_eq]; exact ⟨hmcl, hm_not_reg⟩
    have hinc : Tri.edgeOnFace f x y := by
      rw [← Tri.edgeInterior_inter_frontier_nonempty_iff hxy f]
      exact ⟨m, by rw [Tri.D.planar.edgeInterior_mk hxy]; exact hm_ioo, hm_fr⟩
    obtain ⟨g₁, g₂, _, hiff⟩ := Tri.edge_incident_two_faces hxy
    have h1 := (hiff f₁).mp hf₁
    have h2 := (hiff f₂).mp hf₂
    have hf := (hiff f).mp hinc
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hne rfl).elim
    · rcases hf with rfl | rfl <;> contradiction
    · rcases hf with rfl | rfl <;> contradiction
    · exact (hne rfl).elim
  let U : Set ℂ := (Ddel ∪ ⋃ f ∈ otherFaces, closure (Tri.faceRegion f))ᶜ
  have hU_open : IsOpen U := (hDdel_closed.union hother_closed).isOpen_compl
  have hm_U : m ∈ U := fun h ↦ h.elim hm_not_Ddel hm_not_other
  -- Every point of `U \ J` lies in `Tri.faceRegion f₁ ∪ Tri.faceRegion f₂`!
  have hU_sdiff_J : ∀ z ∈ U, z ∉ J → z ∈ Tri.faceRegion f₁ ∨ z ∈ Tri.faceRegion f₂ := by
    intro z hzU hzJ
    have hz_notD : z ∉ planarDrawingSet Tri.M Tri.D.ν Tri.edgePath := by
      intro hzD
      rw [mem_planarDrawingSet_iff] at hzD
      rcases hzD with ⟨w, rfl⟩ | ⟨a, b, hab, hz_seg⟩
      · exact hzU (Or.inl (mem_planarDrawingSet_iff.mpr (Or.inl ⟨w, rfl⟩)))
      · by_cases heq : s(a, b) = s(x, y)
        · have hab_in : s(a, b) ∈ cycleEdgeSet C := heq ▸ hmem
          exact hzJ (edge_range_subset_cycleCurve hab hab_in hz_seg)
        · have hab_del : Mdel.Adj a b := (deleteEdges_adj).mpr ⟨hab, heq⟩
          exact hzU (Or.inl (mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab_del, hz_seg⟩)))
    have hz_u : z ∈ ⋃ f : Tri.Face, Tri.faceRegion f := by
      rw [Tri.iUnion_faceRegion_eq_compl_drawingSet]; exact hz_notD
    rcases Set.mem_iUnion.mp hz_u with ⟨f, hzf⟩
    by_cases hf1 : f = f₁
    · left; exact hf1 ▸ hzf
    · by_cases hf2 : f = f₂
      · right; exact hf2 ▸ hzf
      · exfalso
        exact hzU (Or.inr (Set.mem_iUnion₂.mpr ⟨f, ⟨hf1, hf2⟩, subset_closure hzf⟩))
  -- Since `m ∈ J = frontier (jordanInside J) = frontier (jordanOutside J)`, `U` meets both!
  have hm_cl_in : m ∈ closure (jordanInside J) := by
    have : m ∈ frontier (jordanInside J) := by rw [hJC.frontier_jordanInside]; exact hm_J
    exact this.1
  have hm_cl_out : m ∈ closure (jordanOutside J) := by
    have : m ∈ frontier (jordanOutside J) := by rw [hJC.frontier_jordanOutside]; exact hm_J
    exact this.1
  obtain ⟨z_in, hz_in_U, hz_in⟩ := mem_closure_iff.mp hm_cl_in U hU_open hm_U
  obtain ⟨z_out, hz_out_U, hz_out⟩ := mem_closure_iff.mp hm_cl_out U hU_open hm_U
  have hz_in_notJ : z_in ∉ J := Set.disjoint_left.mp (disjoint_jordanInside_self J) hz_in
  have hz_out_notJ : z_out ∉ J := Set.disjoint_right.mp (disjoint_self_jordanOutside J) hz_out
  have h12_in : f₁ ∈ facesIn Tri C ∨ f₂ ∈ facesIn Tri C := by
    rcases hU_sdiff_J z_in hz_in_U hz_in_notJ with h1 | h2
    · left
      rcases mem_facesIn_or_facesOut Tri hC f₁ with hin | hout
      · exact hin
      · exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) hz_in (hout h1)).elim
    · right
      rcases mem_facesIn_or_facesOut Tri hC f₂ with hin | hout
      · exact hin
      · exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) hz_in (hout h2)).elim
  have h12_out : f₁ ∈ facesOut Tri C ∨ f₂ ∈ facesOut Tri C := by
    rcases hU_sdiff_J z_out hz_out_U hz_out_notJ with h1 | h2
    · left
      rcases mem_facesIn_or_facesOut Tri hC f₁ with hin | hout
      · exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) (hin h1) hz_out).elim
      · exact hout
    · right
      rcases mem_facesIn_or_facesOut Tri hC f₂ with hin | hout
      · exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) (hin h2) hz_out).elim
      · exact hout
  rcases h12_in with h1i | h2i <;> rcases h12_out with h1o | h2o
  · exact (Set.disjoint_left.mp (disjoint_facesIn_facesOut Tri C) h1i h1o).elim
  · exact Or.inl ⟨h1i, h2o⟩
  · exact Or.inr ⟨h1o, h2i⟩
  · exact (Set.disjoint_left.mp (disjoint_facesIn_facesOut Tri C) h2i h2o).elim

/-- If vertex `v` belongs to a face inside `C` and a face outside `C`, then `v ∈ C`. -/
theorem vertex_mem_cycle_of_both_sides (Tri : PlanarTriangulation G) {C : List V}
    (hC : IsSimpleCycle Tri.M C) {f₁ f₂ : Tri.Face}
    (hf₁ : f₁ ∈ facesIn Tri C) (hf₂ : f₂ ∈ facesOut Tri C)
    {v : V} (hv₁ : v ∈ Tri.faceVerts f₁) (hv₂ : v ∈ Tri.faceVerts f₂) : v ∈ C := by
  set J := cycleCurve Tri.D.ν Tri.edgePath C
  have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar hC
  have hv_cl : ∀ f : Tri.Face, v ∈ Tri.faceVerts f → Tri.D.ν v ∈ closure (Tri.faceRegion f) := by
    intro f hvf
    have hv_fr : Tri.D.ν v ∈ frontier (Tri.faceRegion f) := by
      rw [Tri.frontier_faceRegion_eq_cycleCurve f]
      exact (isSimpleCycle_of_isCycleList (Tri.faceVerts_isCycleList f)).vertex_mem_cycleCurve hvf
    exact hv_fr.1
  have h1 : Tri.D.ν v ∈ filledHull J := by
    rw [← hJC.closure_jordanInside]
    exact closure_mono hf₁ (hv_cl f₁ hv₁)
  have h2 : Tri.D.ν v ∈ J ∪ jordanOutside J := by
    rw [← hJC.closure_jordanOutside_eq_union]
    exact closure_mono hf₂ (hv_cl f₂ hv₂)
  have hv_J : Tri.D.ν v ∈ J := by
    rcases h2 with hj | hout
    · exact hj
    · rw [jordanOutside_def] at hout; exact (hout h1).elim
  exact (ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff Tri.D.planar hC).mp hv_J

/-- **Two-sector local consistency at a shared degree-2 vertex**: if two distinct edges `s(v, w)`
and `s(v, y)` of `Tri.M` share vertex `v`, and `f_L ≠ f_R` are the two faces incident to `s(v, y)`,
then every face `f` containing `v` agrees on side (`facesIn`) with either `f_L` uniformly across
ALL simple cycles containing both `s(v, w)` and `s(v, y)`, or with `f_R` uniformly across ALL such
cycles. -/
theorem two_sector_same_side_at_shared_degree_two [Finite V] (Tri : PlanarTriangulation G)
    {v w y : V} (hvw : Tri.M.Adj v w) (hvy : Tri.M.Adj v y) (hwy : w ≠ y)
    {f_L f_R : Tri.Face} (hfLR : f_L ≠ f_R)
    (hfL : Tri.edgeOnFace f_L v y) (hfR : Tri.edgeOnFace f_R v y)
    {f : Tri.Face} (hvf : v ∈ Tri.faceVerts f) :
    (∀ C : List V, IsSimpleCycle Tri.M C → s(v, w) ∈ cycleEdgeSet C → s(v, y) ∈ cycleEdgeSet C →
      (f ∈ facesIn Tri C ↔ f_L ∈ facesIn Tri C)) ∨
    (∀ C : List V, IsSimpleCycle Tri.M C → s(v, w) ∈ cycleEdgeSet C → s(v, y) ∈ cycleEdgeSet C →
      (f ∈ facesIn Tri C ↔ f_R ∈ facesIn Tri C)) := by
  classical
  -- Choose a ball `B(D.ν v, ε)` avoiding all other vertices and all edges not incident to `v`
  let M_nonv : SimpleGraph V :=
    { Adj := fun a b ↦ Tri.M.Adj a b ∧ a ≠ v ∧ b ≠ v
      symm := ⟨fun _ _ ⟨h, ha, hb⟩ ↦ ⟨h.symm, hb, ha⟩⟩
      loopless := ⟨fun _ ⟨h, _, _⟩ ↦ h.ne rfl⟩ }
  let K_verts : Set ℂ := Tri.D.ν '' {x : V | x ≠ v}
  let K_edges : Set ℂ := ⋃ (a : V) (b : V) (h : M_nonv.Adj a b),
    Set.range (Tri.edgePath h.1)
  have hKv_closed : IsClosed K_verts := (Set.toFinite _).image Tri.D.ν |>.isClosed
  have hKe_closed : IsClosed K_edges := by
    have : Fintype V := Fintype.ofFinite V
    refine isClosed_iUnion_of_finite fun a ↦ isClosed_iUnion_of_finite fun b ↦ ?_
    by_cases h : M_nonv.Adj a b
    · simp only [h, Set.iUnion_true]
      exact (isCompact_range (Tri.edgePath h.1).continuous).isClosed
    · simp only [h, Set.iUnion_false]; exact isClosed_empty
  have hv_not_Kv : Tri.D.ν v ∉ K_verts := by
    rintro ⟨x, hxne, hx⟩
    exact hxne (Tri.D.planar.injective_vertex hx)
  have hv_not_Ke : Tri.D.ν v ∉ K_edges := by
    simp only [K_edges, Set.mem_iUnion, Set.mem_range]
    rintro ⟨a, b, ⟨hab, hav, hbv⟩, t, ht⟩
    by_cases ht0 : t = 0
    · subst ht0
      exact hav (Tri.D.planar.injective_vertex (by simpa using ht))
    · by_cases ht1 : t = 1
      · subst ht1
        exact hbv (Tri.D.planar.injective_vertex (by simpa using ht))
      · exact Tri.D.planar.vertex_notMem_image_Ioo hab v
          ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩, ht⟩
  have hK_open : IsOpen (K_verts ∪ K_edges)ᶜ := (hKv_closed.union hKe_closed).isOpen_compl
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hK_open (Tri.D.ν v)
    (fun h ↦ h.elim hv_not_Kv hv_not_Ke)
  have hnw : 0 < ‖Tri.D.ν w - Tri.D.ν v‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Tri.D.planar.injective_vertex.ne hvw.ne.symm))
  have hny : 0 < ‖Tri.D.ν y - Tri.D.ν v‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Tri.D.planar.injective_vertex.ne hvy.ne.symm))
  let ε : ℝ := min ε₀ (min ‖Tri.D.ν w - Tri.D.ν v‖ ‖Tri.D.ν y - Tri.D.ν v‖)
  have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min hnw hny)
  -- Unit direction vectors `u1` (along `v → w`) and `u2` (along `v → y`)
  let u1 : ℂ := ((‖Tri.D.ν w - Tri.D.ν v‖ : ℂ)⁻¹) * (Tri.D.ν w - Tri.D.ν v)
  have hu1_norm : ‖u1‖ = 1 := by
    dsimp only [u1]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnw.le, inv_mul_cancel₀ hnw.ne']
  have hu1_ne : u1 ≠ 0 := by intro h; rw [h, norm_zero] at hu1_norm; norm_num at hu1_norm
  let dir_y : ℂ := (Tri.D.ν y - Tri.D.ν v) / u1
  have hdir_y_ne : dir_y ≠ 0 := div_ne_zero (sub_ne_zero.mpr
    (Tri.D.planar.injective_vertex.ne hvy.ne.symm)) hu1_ne
  have hdir_y_arg_ne : dir_y.arg ≠ 0 := by
    intro harg0
    have h1 : ((Tri.D.ν w - Tri.D.ν v) / u1).arg = 0 := by
      have heq : (Tri.D.ν w - Tri.D.ν v) / u1 = (‖Tri.D.ν w - Tri.D.ν v‖ : ℂ) := by
        dsimp only [u1]
        have hne : (Tri.D.ν w - Tri.D.ν v) ≠ 0 :=
          sub_ne_zero.mpr (Tri.D.planar.injective_vertex.ne hvw.ne.symm)
        field_simp [hnw.ne', hne]
      rw [heq, Complex.arg_ofReal_of_nonneg hnw.le]
    exact hwy (rel_arg_inj_on_neighbors Tri.D.planar hu1_ne hvw hvy (h1.trans harg0.symm))
  let α : ℝ := cyclicGap 0 dir_y.arg
  have hα_bounds : 0 < α ∧ α < 2 * Real.pi :=
    cyclicGap_pos_and_lt_two_pi (by linarith [Real.pi_pos]) Real.pi_pos.le
      (Complex.neg_pi_lt_arg dir_y) (Complex.arg_le_pi dir_y) hdir_y_arg_ne.symm
  -- Two open polar sectors inside `Metric.ball (Tri.D.ν v) ε`
  let φ : ℝ × ℝ → ℂ := fun p ↦ Tri.D.ν v + u1 * ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const))))
  let S1 : Set ℂ := φ '' (Ioo 0 ε ×ˢ Ioo 0 α)
  let S2 : Set ℂ := φ '' (Ioo 0 ε ×ˢ Ioo α (2 * Real.pi))
  have hS1_conn : IsPreconnected S1 :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image φ hφ_cont.continuousOn
  have hS2_conn : IsPreconnected S2 :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image φ hφ_cont.continuousOn
  -- Show `S1` and `S2` are disjoint from `cycleCurve C` for ANY simple cycle `C` containing both
  -- `s(v, w)` and `s(v, y)`!
  have hS_disj_C : ∀ C : List V, IsSimpleCycle Tri.M C →
      s(v, w) ∈ cycleEdgeSet C → s(v, y) ∈ cycleEdgeSet C →
      Disjoint S1 (cycleCurve Tri.D.ν Tri.edgePath C) ∧
      Disjoint S2 (cycleCurve Tri.D.ν Tri.edgePath C) := by
    intro C hC hvwC hvyC
    -- Any edge of `C` incident to `v` MUST be `s(v, w)` or `s(v, y)` (since `C` is a simple cycle!)
    have hC_inc_v : ∀ a b, s(a, b) ∈ cycleEdgeSet C → (a = v ∨ b = v) →
        s(a, b) = s(v, w) ∨ s(a, b) = s(v, y) := by
      -- Every vertex in a simple cycle has exactly 2 incident edges in `cycleEdgeSet C`
      have hmem_v : v ∈ C := (mem_of_mem_cycleEdgeSet hvwC).1
      obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hmem_v
      let prev := C[(k + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega))
      let next := C[(k + 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega))
      have hinc_pair : ∀ x, s(v, x) ∈ cycleEdgeSet C → x = prev ∨ x = next := by
        rintro x ⟨i, hi, heq⟩
        have hlen := hC.2.1
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hik : i = k := (List.Nodup.getElem_inj_iff hC.1).mp (h1.symm.trans hkv.symm)
          right; subst hik; exact h2
        · have hi_succ : (i + 1) % C.length = k :=
            (List.Nodup.getElem_inj_iff hC.1).mp (h1.symm.trans hkv.symm)
          have hi_eq : i = (k + C.length - 1) % C.length := by
            by_cases hk0 : k = 0
            · subst hk0
              have hi_l : i + 1 = C.length := by
                by_contra hlt
                have := Nat.mod_eq_of_lt (show i + 1 < C.length by omega)
                omega
              rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · have hi_l : i + 1 < C.length := by
                by_contra hge
                have heq' : i + 1 = C.length := by omega
                rw [heq', Nat.mod_self] at hi_succ
                omega
              rw [Nat.mod_eq_of_lt hi_l] at hi_succ
              rw [show k + C.length - 1 = C.length + (k - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)]
              omega
          left; subst hi_eq; exact h2
      have hw_or := hinc_pair w hvwC
      have hy_or := hinc_pair y hvyC
      intro a b hab hor
      rcases hor with hav | hbv
      · subst a
        rcases hinc_pair b hab with rfl | rfl <;>
          rcases hw_or with hw1 | hw2 <;> rcases hy_or with hy1 | hy2
        · exact (hwy (hw1.trans hy1.symm)).elim
        · left; rw [hw1]
        · right; rw [hy1]
        · exact (hwy (hw2.trans hy2.symm)).elim
        · exact (hwy (hw1.trans hy1.symm)).elim
        · right; rw [hy2]
        · left; rw [hw2]
        · exact (hwy (hw2.trans hy2.symm)).elim
      · subst b
        have hab' : s(v, a) ∈ cycleEdgeSet C := by rwa [Sym2.eq_swap]
        rw [Sym2.eq_swap]
        rcases hinc_pair a hab' with rfl | rfl <;>
          rcases hw_or with hw1 | hw2 <;> rcases hy_or with hy1 | hy2
        · exact (hwy (hw1.trans hy1.symm)).elim
        · left; rw [hw1]
        · right; rw [hy1]
        · exact (hwy (hw2.trans hy2.symm)).elim
        · exact (hwy (hw1.trans hy1.symm)).elim
        · right; rw [hy2]
        · left; rw [hw2]
        · exact (hwy (hw2.trans hy2.symm)).elim
    have hnot_on_C : ∀ r θ : ℝ, 0 < r → r < ε → 0 < θ → θ < 2 * Real.pi → θ ≠ α →
        φ (r, θ) ∉ cycleCurve Tri.D.ν Tri.edgePath C := by
      intro r θ hr0 hrε hθ0 hθ2π hθα hmem
      have hdist : dist (φ (r, θ)) (Tri.D.ν v) < ε₀ := by
        rw [dist_eq_norm]
        have hsub : φ (r, θ) - Tri.D.ν v = u1 * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          dsimp only [φ]; abel
        rw [hsub, norm_mul, hu1_norm, one_mul, norm_mul, Complex.norm_real,
          Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr0.le]
        exact lt_of_lt_of_le hrε (min_le_left _ _)
      have hnot_K := hε₀_sub hdist
      rw [mem_cycleCurve_iff] at hmem
      rcases hmem with ⟨a, b, hab, habC, t, ht⟩
      by_cases hv_ab : a = v ∨ b = v
      · -- Edge is `s(v, w)` or `s(v, y)`: compare arguments!
        have hor := hC_inc_v a b habC hv_ab
        have hseg_param : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
            (φ (r, θ) - Tri.D.ν v = s • (Tri.D.ν w - Tri.D.ν v) ∨
             φ (r, θ) - Tri.D.ν v = s • (Tri.D.ν y - Tri.D.ν v)) := by
          have hseg : φ (r, θ) ∈ segment ℝ (Tri.D.ν a) (Tri.D.ν b) := by
            refine ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, ?_⟩
            rw [← ht]
            change _ = _root_.Path.segment (Tri.D.ν a) (Tri.D.ν b) t
            rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
          rcases hor with heq | heq
          · have hseg' : φ (r, θ) ∈ segment ℝ (Tri.D.ν v) (Tri.D.ν w) := by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hseg
              · rwa [segment_symm]
            rcases hseg' with ⟨p1, p2, hp1, hp2, hp12, hp⟩
            refine ⟨p2, hp2, by linarith, Or.inl ?_⟩
            have hp1' : p1 = 1 - p2 := by linarith
            rw [← hp, hp1']; module
          · have hseg' : φ (r, θ) ∈ segment ℝ (Tri.D.ν v) (Tri.D.ν y) := by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hseg
              · rwa [segment_symm]
            rcases hseg' with ⟨p1, p2, hp1, hp2, hp12, hp⟩
            refine ⟨p2, hp2, by linarith, Or.inr ?_⟩
            have hp1' : p1 = 1 - p2 := by linarith
            rw [← hp, hp1']; module
        rcases hseg_param with ⟨s, hs0, _, hsw | hsy⟩
        · have hsub : φ (r, θ) - Tri.D.ν v =
              u1 * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            dsimp only [φ]; abel
          have hw_eq : Tri.D.ν w - Tri.D.ν v = u1 * (‖Tri.D.ν w - Tri.D.ν v‖ : ℂ) := by
            dsimp only [u1]
            have hne : (Tri.D.ν w - Tri.D.ν v) ≠ 0 :=
              sub_ne_zero.mpr (Tri.D.planar.injective_vertex.ne hvw.ne.symm)
            field_simp [hnw.ne']
          rw [hsub, hw_eq, Complex.real_smul] at hsw
          have hmul : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
              ((s * ‖Tri.D.ν w - Tri.D.ν v‖ : ℝ) : ℂ) := by
            apply mul_left_cancel₀ hu1_ne
            simpa [mul_assoc, mul_left_comm, Complex.ofReal_mul] using hsw
          have him := congrArg Complex.im hmul
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at him
          have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp him).resolve_left hr0.ne'
          have hθpi : θ = Real.pi := by
            rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
            have hk1 : k = 1 := by
              have hpi := Real.pi_pos
              have : (0 : ℝ) < (k : ℝ) * Real.pi ∧ (k : ℝ) * Real.pi < 2 * Real.pi := by
                rw [hk]; exact ⟨hθ0, hθ2π⟩
              have h0k : (0 : ℝ) < k := by nlinarith
              have hk2 : (k : ℝ) < 2 := by nlinarith
              have h0k' : (0 : ℤ) < k := by exact_mod_cast h0k
              have hk2' : k < (2 : ℤ) := by exact_mod_cast hk2
              omega
            rw [← hk, hk1]; simp
          have hre := congrArg Complex.re hmul
          simp only [hθpi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, Real.cos_pi, mul_neg_one, zero_mul, sub_zero] at hre
          have hnonneg : 0 ≤ s * ‖Tri.D.ν w - Tri.D.ν v‖ := mul_nonneg hs0 hnw.le
          linarith
        · have hsub : φ (r, θ) - Tri.D.ν v =
              u1 * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            dsimp only [φ]; abel
          have hy_eq : Tri.D.ν y - Tri.D.ν v = u1 * dir_y := by
            dsimp only [dir_y]; exact (mul_div_cancel₀ _ hu1_ne).symm
          rw [hsub, hy_eq, Complex.real_smul] at hsy
          have hmul : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = (s : ℂ) * dir_y := by
            apply mul_left_cancel₀ hu1_ne
            simpa [mul_assoc, mul_left_comm] using hsy
          have hdir_polar : dir_y = (‖dir_y‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
            have h1 := Complex.norm_mul_exp_arg_mul_I dir_y
            by_cases harg : 0 < dir_y.arg
            · rw [show α = dir_y.arg - 0 from cyclicGap_of_lt harg, sub_zero]; exact h1.symm
            · rw [show α = dir_y.arg - 0 + 2 * Real.pi from cyclicGap_of_le (le_of_not_gt harg)]
              have : ((dir_y.arg - 0 + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
                  (dir_y.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
              rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
              exact h1.symm
          rw [hdir_polar] at hmul
          have hndir : 0 < ‖dir_y‖ := norm_pos_iff.mpr hdir_y_ne
          have hnorm_eq : r = s * ‖dir_y‖ := by
            have hn := congrArg norm hmul
            simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
              Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hs0,
              Real.norm_of_nonneg hndir.le] at hn
            exact hn
          have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((α : ℂ) * Complex.I) := by
            apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne')
            rw [hmul, hnorm_eq]; push_cast; ring
          rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
          obtain ⟨k, hk⟩ := hexp_eq
          have hdiff : θ - α = (k : ℝ) * (2 * Real.pi) := by
            have him := congrArg Complex.im hk
            simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
              Complex.re_ofNat, Complex.im_ofNat] at him
            linarith
          have hk0 : k = 0 := by
            have hpi := Real.pi_pos
            have h1 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hα_bounds.2]
            have h2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hα_bounds.1]
            have hk_gt : (-1 : ℝ) < k := by nlinarith
            have hk_lt : (k : ℝ) < 1 := by nlinarith
            have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
            have hk_lt' : k < (1 : ℤ) := by exact_mod_cast hk_lt
            omega
          rw [hk0, Int.cast_zero, zero_mul] at hdiff
          exact hθα (by linarith)
      · push Not at hv_ab
        exact hnot_K (Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b,
          Set.mem_iUnion.mpr ⟨⟨hab, hv_ab.1, hv_ab.2⟩, ⟨t, ht⟩⟩⟩⟩))
    exact ⟨Set.disjoint_left.mpr fun z ⟨⟨r, θ⟩, ⟨⟨hr0, hrε⟩, ⟨hθ0, hθα⟩⟩, hz⟩ ↦
        hz ▸ hnot_on_C r θ hr0 hrε hθ0 (lt_trans hθα hα_bounds.2) hθα.ne,
      Set.disjoint_left.mpr fun z ⟨⟨r, θ⟩, ⟨⟨hr0, hrε⟩, ⟨hαθ, hθ2π⟩⟩, hz⟩ ↦
        hz ▸ hnot_on_C r θ hr0 hrε (lt_trans hα_bounds.1 hαθ) hθ2π hαθ.ne'⟩
  -- Every face `g` containing `v` meets EITHER `S1` OR `S2`!
  have hface_meets_S : ∀ g : Tri.Face, v ∈ Tri.faceVerts g →
      (Tri.faceRegion g ∩ S1).Nonempty ∨ (Tri.faceRegion g ∩ S2).Nonempty := by
    intro g hvg
    have hv_cl : Tri.D.ν v ∈ closure (Tri.faceRegion g) := by
      have hv_fr : Tri.D.ν v ∈ frontier (Tri.faceRegion g) := by
        rw [Tri.frontier_faceRegion_eq_cycleCurve g]
        exact (isSimpleCycle_of_isCycleList (Tri.faceVerts_isCycleList g)).vertex_mem_cycleCurve hvg
      exact hv_fr.1
    obtain ⟨z, hz_ball, hz_g⟩ :=
      mem_closure_iff.mp hv_cl (Metric.ball (Tri.D.ν v) ε) Metric.isOpen_ball
        (Metric.mem_ball_self hε_pos)
    have hz_ne_v : z ≠ Tri.D.ν v := fun heq ↦
      Set.disjoint_left.mp (Tri.faceRegion_disjoint_drawingSet g) hz_g
        (heq ▸ mem_planarDrawingSet_iff.mpr (Or.inl ⟨v, rfl⟩))
    let z' : ℂ := (z - Tri.D.ν v) / u1
    have hz'_ne : z' ≠ 0 := div_ne_zero (sub_ne_zero.mpr hz_ne_v) hu1_ne
    have hnorm_z' : 0 < ‖z'‖ ∧ ‖z'‖ < ε := by
      refine ⟨norm_pos_iff.mpr hz'_ne, ?_⟩
      dsimp only [z']
      rw [norm_div, hu1_norm, div_one, ← dist_eq_norm]
      exact Metric.mem_ball.mp hz_ball
    -- `z` cannot lie on ray `0` (edge `v → w`) or ray `α` (edge `v → y`) since `z ∈ faceRegion g`!
    have harg_ne0 : z'.arg ≠ 0 := by
      intro h0
      have hz'_real : z' = (‖z'‖ : ℂ) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I z'
        simpa [h0] using h1.symm
      have hz_eq : z = Tri.D.ν v + (‖z'‖ / ‖Tri.D.ν w - Tri.D.ν v‖) • (Tri.D.ν w - Tri.D.ν v) := by
        have hz1 : z - Tri.D.ν v = u1 * z' := (mul_div_cancel₀ _ hu1_ne).symm
        have hw1 : u1 * (‖z'‖ : ℂ) =
            (‖z'‖ / ‖Tri.D.ν w - Tri.D.ν v‖) • (Tri.D.ν w - Tri.D.ν v) := by
          dsimp only [u1]; rw [Complex.real_smul]; push_cast; ring
        calc z = Tri.D.ν v + (z - Tri.D.ν v) := by abel
          _ = Tri.D.ν v + u1 * z' := by rw [hz1]
          _ = Tri.D.ν v + u1 * (‖z'‖ : ℂ) := by conv_lhs => rw [hz'_real]
          _ = _ := by rw [hw1]
      have hs_le : ‖z'‖ / ‖Tri.D.ν w - Tri.D.ν v‖ ≤ 1 := by
        rw [div_le_one hnw]
        exact le_trans hnorm_z'.2.le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hs_nonneg : 0 ≤ ‖z'‖ / ‖Tri.D.ν w - Tri.D.ν v‖ := div_nonneg hnorm_z'.1.le hnw.le
      let t_seg : unitInterval := ⟨‖z'‖ / ‖Tri.D.ν w - Tri.D.ν v‖, hs_nonneg, hs_le⟩
      have hz_on : Tri.edgePath hvw t_seg = z := by
        change _root_.Path.segment (Tri.D.ν v) (Tri.D.ν w) t_seg = z
        rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, hz_eq]
        dsimp only [t_seg]; module
      exact Set.disjoint_left.mp (Tri.faceRegion_disjoint_drawingSet g) hz_g
        (mem_planarDrawingSet_iff.mpr (Or.inr ⟨v, w, hvw, ⟨t_seg, hz_on⟩⟩))
    have harg_ne_dir : z'.arg ≠ dir_y.arg := by
      intro heq
      have hratio : z' = (‖z'‖ / ‖dir_y‖) • dir_y := by
        have h1 := Complex.norm_mul_exp_arg_mul_I z'
        have h2 := Complex.norm_mul_exp_arg_mul_I dir_y
        rw [← heq] at h2
        have hndir : ‖dir_y‖ ≠ 0 := norm_ne_zero_iff.mpr hdir_y_ne
        have hexp : Complex.exp ((z'.arg : ℂ) * Complex.I) = dir_y / (‖dir_y‖ : ℂ) := by
          rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hndir), mul_comm]; exact h2
        rw [hexp] at h1
        rw [Complex.real_smul]; push_cast
        calc z' = (‖z'‖ : ℂ) * (dir_y / (‖dir_y‖ : ℂ)) := h1.symm
          _ = (‖z'‖ : ℂ) / (‖dir_y‖ : ℂ) * dir_y := by ring
      have hndir_eq : ‖dir_y‖ = ‖Tri.D.ν y - Tri.D.ν v‖ := by
        dsimp only [dir_y]; rw [norm_div, hu1_norm, div_one]
      have hz_eq : z = Tri.D.ν v + (‖z'‖ / ‖Tri.D.ν y - Tri.D.ν v‖) • (Tri.D.ν y - Tri.D.ν v) := by
        have hz1 : z - Tri.D.ν v = u1 * z' := (mul_div_cancel₀ _ hu1_ne).symm
        have hy1 : u1 * dir_y = Tri.D.ν y - Tri.D.ν v := mul_div_cancel₀ _ hu1_ne
        calc z = Tri.D.ν v + (z - Tri.D.ν v) := by abel
          _ = Tri.D.ν v + u1 * z' := by rw [hz1]
          _ = Tri.D.ν v + u1 * ((‖z'‖ / ‖dir_y‖) • dir_y) := by conv_lhs => rw [hratio]
          _ = Tri.D.ν v + (‖z'‖ / ‖Tri.D.ν y - Tri.D.ν v‖) • (u1 * dir_y) := by
            rw [hndir_eq, Complex.real_smul, Complex.real_smul]; ring
          _ = _ := by rw [hy1]
      have hs_le : ‖z'‖ / ‖Tri.D.ν y - Tri.D.ν v‖ ≤ 1 := by
        rw [div_le_one hny]
        exact le_trans hnorm_z'.2.le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hs_nonneg : 0 ≤ ‖z'‖ / ‖Tri.D.ν y - Tri.D.ν v‖ := div_nonneg hnorm_z'.1.le hny.le
      let t_seg : unitInterval := ⟨‖z'‖ / ‖Tri.D.ν y - Tri.D.ν v‖, hs_nonneg, hs_le⟩
      have hz_on : Tri.edgePath hvy t_seg = z := by
        change _root_.Path.segment (Tri.D.ν v) (Tri.D.ν y) t_seg = z
        rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, hz_eq]
        dsimp only [t_seg]; module
      exact Set.disjoint_left.mp (Tri.faceRegion_disjoint_drawingSet g) hz_g
        (mem_planarDrawingSet_iff.mpr (Or.inr ⟨v, y, hvy, ⟨t_seg, hz_on⟩⟩))
    let θ : ℝ := cyclicGap 0 z'.arg
    have hθ_bounds : 0 < θ ∧ θ < 2 * Real.pi :=
      cyclicGap_pos_and_lt_two_pi (by linarith [Real.pi_pos]) Real.pi_pos.le
        (Complex.neg_pi_lt_arg z') (Complex.arg_le_pi z') harg_ne0.symm
    have hθ_ne_α : θ ≠ α := by
      intro heq
      have h1 := Complex.neg_pi_lt_arg z'; have h2 := Complex.arg_le_pi z'
      have h3 := Complex.neg_pi_lt_arg dir_y; have h4 := Complex.arg_le_pi dir_y
      by_cases hz : 0 < z'.arg <;> by_cases hd : 0 < dir_y.arg
      · rw [show θ = z'.arg - 0 from cyclicGap_of_lt hz,
            show α = dir_y.arg - 0 from cyclicGap_of_lt hd] at heq
        exact harg_ne_dir (by linarith)
      · rw [show θ = z'.arg - 0 from cyclicGap_of_lt hz,
            show α = dir_y.arg - 0 + 2 * Real.pi from cyclicGap_of_le (le_of_not_gt hd)] at heq
        exact harg_ne_dir (by linarith)
      · rw [show θ = z'.arg - 0 + 2 * Real.pi from cyclicGap_of_le (le_of_not_gt hz),
            show α = dir_y.arg - 0 from cyclicGap_of_lt hd] at heq
        exact harg_ne_dir (by linarith)
      · rw [show θ = z'.arg - 0 + 2 * Real.pi from cyclicGap_of_le (le_of_not_gt hz),
            show α = dir_y.arg - 0 + 2 * Real.pi from cyclicGap_of_le (le_of_not_gt hd)] at heq
        exact harg_ne_dir (by linarith)
    have hφ_eq : φ (‖z'‖, θ) = z := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z'
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((z'.arg : ℂ) * Complex.I) := by
        by_cases hz : 0 < z'.arg
        · rw [show θ = z'.arg - 0 from cyclicGap_of_lt hz, sub_zero]
        · rw [show θ = z'.arg - 0 + 2 * Real.pi from cyclicGap_of_le (le_of_not_gt hz)]
          have : ((z'.arg - 0 + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
              (z'.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
          rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      dsimp only [φ]
      rw [hexp, h1]
      dsimp only [z']
      rw [mul_div_cancel₀ _ hu1_ne]
      abel
    rcases lt_or_gt_of_ne hθ_ne_α with hlt | hgt
    · left; exact ⟨z, hz_g, ⟨(‖z'‖, θ), ⟨hnorm_z', ⟨hθ_bounds.1, hlt⟩⟩, hφ_eq⟩⟩
    · right; exact ⟨z, hz_g, ⟨(‖z'‖, θ), ⟨hnorm_z', ⟨hgt, hθ_bounds.2⟩⟩, hφ_eq⟩⟩
  -- Key property: if `faceRegion g₁` and `faceRegion g₂` BOTH meet `S1` (or BOTH meet `S2`),
  -- then for EVERY cycle `C` containing `s(v, w), s(v, y)`, `g₁ ∈ facesIn C ↔ g₂ ∈ facesIn C`!
  have hsame_of_sector : ∀ (S : Set ℂ), IsPreconnected S →
      (∀ C : List V, IsSimpleCycle Tri.M C → s(v, w) ∈ cycleEdgeSet C → s(v, y) ∈ cycleEdgeSet C →
        Disjoint S (cycleCurve Tri.D.ν Tri.edgePath C)) →
      ∀ g₁ g₂ : Tri.Face, (Tri.faceRegion g₁ ∩ S).Nonempty → (Tri.faceRegion g₂ ∩ S).Nonempty →
      ∀ C : List V, IsSimpleCycle Tri.M C → s(v, w) ∈ cycleEdgeSet C → s(v, y) ∈ cycleEdgeSet C →
        (g₁ ∈ facesIn Tri C ↔ g₂ ∈ facesIn Tri C) := by
    intro S hSconn hSdisj g₁ g₂ ⟨z₁, hz1g, hz1S⟩ ⟨z₂, hz2g, hz2S⟩ C hC hvwC hvyC
    have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar hC
    rcases hJC.subset_jordanInside_or_jordanOutside hSconn (hSdisj C hC hvwC hvyC) with hSin | hSout
    · have h1 : g₁ ∈ facesIn Tri C := by
        rcases mem_facesIn_or_facesOut Tri hC g₁ with hin | hout
        · exact hin
        · exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
            (hSin hz1S) (hout hz1g)).elim
      have h2 : g₂ ∈ facesIn Tri C := by
        rcases mem_facesIn_or_facesOut Tri hC g₂ with hin | hout
        · exact hin
        · exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
            (hSin hz2S) (hout hz2g)).elim
      exact iff_of_true h1 h2
    · have h1 : g₁ ∉ facesIn Tri C := fun hin ↦
        Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _) (hin hz1g) (hSout hz1S)
      have h2 : g₂ ∉ facesIn Tri C := fun hin ↦
        Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _) (hin hz2g) (hSout hz2S)
      exact iff_of_false h1 h2
  have hv_fL : v ∈ Tri.faceVerts f_L :=
    (mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp hfL)).1
  have hv_fR : v ∈ Tri.faceVerts f_R :=
    (mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp hfR)).1
  -- Case split on whether ANY simple cycle `C` contains both `s(v, w)` and `s(v, y)`
  by_cases hexC : ∃ C : List V, IsSimpleCycle Tri.M C ∧
      s(v, w) ∈ cycleEdgeSet C ∧ s(v, y) ∈ cycleEdgeSet C
  · obtain ⟨C0, hC0, hvwC0, hvyC0⟩ := hexC
    -- `f_L` and `f_R` lie on opposite sides of `C0`, so they CANNOT meet the same sector!
    have hopp0 := edge_opposite_sides_of_mem_cycleEdgeSet Tri hC0 hvy hvyC0 hfLR hfL hfR
    have hnot_same : ¬ (f_L ∈ facesIn Tri C0 ↔ f_R ∈ facesIn Tri C0) := by
      rcases hopp0 with ⟨hLi, hRo⟩ | ⟨hLo, hRi⟩
      · intro hiff
        exact Set.disjoint_left.mp (disjoint_facesIn_facesOut Tri C0) (hiff.mp hLi) hRo
      · intro hiff
        exact Set.disjoint_left.mp (disjoint_facesIn_facesOut Tri C0) (hiff.mpr hRi) hLo
    rcases hface_meets_S f_L hv_fL with hL1 | hL2 <;> rcases hface_meets_S f_R hv_fR with hR1 | hR2
    · exact (hnot_same (hsame_of_sector S1 hS1_conn (fun C hC h1 h2 ↦ (hS_disj_C C hC h1 h2).1)
        f_L f_R hL1 hR1 C0 hC0 hvwC0 hvyC0)).elim
    · rcases hface_meets_S f hvf with hf1 | hf2
      · left; exact hsame_of_sector S1 hS1_conn (fun C hC h1 h2 ↦ (hS_disj_C C hC h1 h2).1)
          f f_L hf1 hL1
      · right; exact hsame_of_sector S2 hS2_conn (fun C hC h1 h2 ↦ (hS_disj_C C hC h1 h2).2)
          f f_R hf2 hR2
    · rcases hface_meets_S f hvf with hf1 | hf2
      · right; exact hsame_of_sector S1 hS1_conn (fun C hC h1 h2 ↦ (hS_disj_C C hC h1 h2).1)
          f f_R hf1 hR1
      · left; exact hsame_of_sector S2 hS2_conn (fun C hC h1 h2 ↦ (hS_disj_C C hC h1 h2).2)
          f f_L hf2 hL2
    · exact (hnot_same (hsame_of_sector S2 hS2_conn (fun C hC h1 h2 ↦ (hS_disj_C C hC h1 h2).2)
        f_L f_R hL2 hR2 C0 hC0 hvwC0 hvyC0)).elim
  · left; intro C hC h1 h2; exact (hexC ⟨C, hC, h1, h2⟩).elim

end FacePartitionByCycle

end Papers.arxiv_2307_07222
