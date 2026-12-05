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

public import Papers.arxiv_2307_07222.Cor41
public import Papers.arxiv_2307_07222.SinglePathLabeling

import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
import PaperLib.Topology.JordanCurve.ArcCrossing

/-!
# Claim 1 (`claim:z`): Two-Interval Planar Reachability (Section 3.2)

This module formalizes Claim 1 (`\label{claim:z}`, `main.tex` lines 334--340) on planar
internally-disjoint reachability onto a separator path $P \in Q(H_{tf})$.

## Main definitions

* `Papers.arxiv_2307_07222.IntDisjReach`: reachability from `x ∈ U` to `y` via a path in `U`
  followed by a single edge into `y` (internally disjoint from `V \ U`).
* `Papers.arxiv_2307_07222.inOptInterval`: membership predicate for an optional closed index
  interval.

## Main results

* `Papers.arxiv_2307_07222.claim_z_no_alternating_four`: planar 4-point alternating-forbidding
  lemma via `ArcCrossing` on `cycleCurve C(H_tf)`.
* `Papers.arxiv_2307_07222.claim_z_two_intervals`: **Claim 1**: for any
  `z, p ∈ U` with `ReachableIn Ge U z p`, the indices on `P` reachable from `p` form a union of at
  most two intervals of consecutive indices among those reachable from `z`.

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Complex Function Set SimpleGraph TauCeti ChenYuPlanar
open scoped unitInterval

section ClaimZ

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Reachability from `x` to `y` in `Ge` via a walk staying inside `U` followed by a single edge
into `y` (i.e., internally inside `U`). -/
def IntDisjReach (Ge : Digraph V) (U : Set V) (x y : V) : Prop :=
  ∃ w ∈ U, ReachableIn Ge U x w ∧ Ge.Adj w y

lemma intDisjReach_iff {Ge : Digraph V} {U : Set V} {x y : V} :
    IntDisjReach Ge U x y ↔ ∃ w ∈ U, ReachableIn Ge U x w ∧ Ge.Adj w y := by rfl

lemma IntDisjReach.of_reachable_trans {Ge : Digraph V} {U : Set V} {a b y : V}
    (hab : ReachableIn Ge U a b) (hby : IntDisjReach Ge U b y) : IntDisjReach Ge U a y := by
  obtain ⟨w, hw, hbw, hwy⟩ := hby
  exact ⟨w, hw, hab.trans hbw, hwy⟩

/-- Every vertex `w ∈ DT.interior (htf ++ [b_s])` lies strictly inside `jordanInside J`
(`b_s = true`) or `jordanOutside J` (`b_s = false`), where `J = cycleCurve C(htf)`. -/
lemma DecompTree.mem_jordanSide_of_mem_child_interior [Finite V]
    (DT : DecompTree Tri T Finset.univ) {htf : PieceId}
    {C : List V} (hC : DT.nodeCycle htf = some C) (b_s : Bool)
    {w : V} (hw : w ∈ DT.interior (htf ++ [b_s])) :
    Tri.D.ν w ∈ if b_s then jordanInside (cycleCurve Tri.D.ν Tri.edgePath C)
      else jordanOutside (cycleCurve Tri.D.ν Tri.edgePath C) := by
  classical
  obtain ⟨_, _, _, _, _, hSC, _, hL, hR, _, _⟩ := DT.nodeCycle_spec hC
  set J := cycleCurve Tri.D.ν Tri.edgePath C
  have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar hSC
  obtain ⟨hw_v, hw_nc⟩ := DT.mem_interior_iff.mp hw
  have hw_notC : w ∉ C := hw_nc htf (mem_strictAncestors_iff.mpr ⟨⟨[b_s], rfl⟩, fun heq ↦ by
    have := congrArg List.length heq; simp at this⟩) C hC
  have hw_notJ : Tri.D.ν w ∉ J :=
    fun h ↦ hw_notC ((ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff Tri.D.planar hSC).mp h)
  obtain ⟨f, hf_c, hwf⟩ := DT.mem_pieceVerts_iff.mp hw_v
  have hv_cl : Tri.D.ν w ∈ closure (Tri.faceRegion f) := by
    have hv_fr : Tri.D.ν w ∈ frontier (Tri.faceRegion f) := by
      rw [Tri.frontier_faceRegion_eq_cycleCurve f]
      exact (isSimpleCycle_of_isCycleList (Tri.faceVerts_isCycleList f)).vertex_mem_cycleCurve hwf
    exact hv_fr.1
  cases b_s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hf_out : Tri.faceRegion f ⊆ jordanOutside J :=
      (mem_facesOut_iff Tri C).mp ((hR f).mp hf_c).2
    have hcl : Tri.D.ν w ∈ J ∪ jordanOutside J := by
      rw [← hJC.closure_jordanOutside_eq_union]
      exact closure_mono hf_out hv_cl
    exact hcl.resolve_left hw_notJ
  · simp only [↓reduceIte]
    have hf_in : Tri.faceRegion f ⊆ jordanInside J :=
      (mem_facesIn_iff Tri C).mp ((hL f).mp hf_c).2
    have hcl : Tri.D.ν w ∈ filledHull J :=
      hJC.closure_jordanInside ▸ closure_mono hf_in hv_cl
    exact (jordanInside_def J).symm ▸ ⟨hcl, hw_notJ⟩

/-- Every `Tri.M`-edge incident to a vertex `x ∈ DT.interior (htf ++ [b_s])` has its open interior
strictly in the `b_s`-side of `J = cycleCurve C(htf)`. -/
lemma DecompTree.edge_ioo_in_jordanSide_of_mem_child_interior [Finite V]
    (DT : DecompTree Tri T Finset.univ) {htf : PieceId}
    {C : List V} (hC : DT.nodeCycle htf = some C) (b_s : Bool)
    {x y : V} (hx : x ∈ DT.interior (htf ++ [b_s])) (hxy : Tri.M.Adj x y) :
    Tri.edgePath hxy '' Ioo (0 : unitInterval) 1 ⊆
      if b_s then jordanInside (cycleCurve Tri.D.ν Tri.edgePath C)
      else jordanOutside (cycleCurve Tri.D.ν Tri.edgePath C) := by
  obtain ⟨_, _, _, _, _, hSC, _, _, _, _, _⟩ := DT.nodeCycle_spec hC
  set J := cycleCurve Tri.D.ν Tri.edgePath C
  have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar hSC
  have hx_notC : x ∉ C := (DT.mem_interior_iff.mp hx).2 htf
    (mem_strictAncestors_iff.mpr ⟨⟨[b_s], rfl⟩, fun heq ↦ by
      have := congrArg List.length heq; simp at this⟩) C hC
  have hnot_edge : s(x, y) ∉ cycleEdgeSet C := fun hmem ↦ hx_notC (mem_of_mem_cycleEdgeSet hmem).1
  have hdisj : Disjoint (Tri.edgePath hxy '' Ioo (0 : unitInterval) 1) J :=
    ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve Tri.D.planar hxy hnot_edge
  have hconn : IsPreconnected (Tri.edgePath hxy '' Ioo (0 : unitInterval) 1) :=
    isPreconnected_Ioo.image (Tri.edgePath hxy) (Tri.edgePath hxy).continuous.continuousOn
  have hx_cl : Tri.D.ν x ∈ closure (Tri.edgePath hxy '' Ioo (0 : unitInterval) 1) := by
    have h0 : (0 : unitInterval) ∈ closure (Ioo (0 : unitInterval) 1) := by
      rw [closure_Ioo (zero_ne_one : (0 : unitInterval) ≠ 1)]
      exact ⟨le_rfl, zero_le_one⟩
    have himg := image_closure_subset_closure_image (Tri.edgePath hxy).continuous ⟨0, h0, rfl⟩
    simpa using himg
  have hx_side := DT.mem_jordanSide_of_mem_child_interior hC b_s hx
  rcases hJC.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
  · cases b_s
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx_side ⊢
      obtain ⟨z, hz_out, hz_img⟩ :=
        mem_closure_iff.mp hx_cl (jordanOutside J) hJC.isOpen_jordanOutside hx_side
      exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) (hin hz_img) hz_out).elim
    · exact hin
  · cases b_s
    · exact hout
    · simp only [↓reduceIte] at hx_side ⊢
      obtain ⟨z, hz_in, hz_img⟩ :=
        mem_closure_iff.mp hx_cl (jordanInside J) hJC.isOpen_jordanInside hx_side
      exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) hz_in (hout hz_img)).elim

/-- Helper: convert a `Ge`-chain (`Ge = dirDigraph G rev`) into a `Tri.M.Walk`, with every vertex
and edge coming from the chain. -/
private lemma exists_triWalk_of_dirList (rev : Bool) {l : List V} (hnd : l.Nodup)
    (hch : l.IsChain (dirDigraph G rev).Adj) (hne : l ≠ []) :
    ∃ w : Tri.M.Walk (l.head hne) (l.getLast hne),
      w.support = l := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨Walk.nil, rfl⟩
    | cons b bs =>
      have hne_tl : b :: bs ≠ [] := List.cons_ne_nil _ _
      have ⟨hab_dir, hch_tl⟩ := List.isChain_cons_cons.mp hch
      have ⟨ha_not, hnd_tl⟩ := List.nodup_cons.mp hnd
      have hab_ne : a ≠ b := fun h ↦ ha_not (h ▸ List.mem_cons_self ..)
      have hab_or : G.Adj a b ∨ G.Adj b a := dirDigraph_adj_or hab_dir
      have hab_M : Tri.M.Adj a b :=
        Tri.le_M (by rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]; exact ⟨hab_ne,
          hab_or⟩)
      obtain ⟨w_tl, hw_supp⟩ := ih hnd_tl hch_tl hne_tl
      refine ⟨Walk.cons hab_M w_tl, ?_⟩
      change a :: w_tl.support = a :: b :: bs
      rw [hw_supp]

/-- **4-Point Alternating-Forbidding Lemma (core of Claim 1, `claim:z`)**:
given an internal piece `htf`, a separator path `P = (DT.sepPaths htf)[j].path`, a child interior
`U = DT.interior (htf ++ [b_s])`, `rev : Bool`, and `z, p ∈ U`, there are NO four indices
`a₁, b₁, a₂, b₂ < P.verts.length` with `a₁ < b₁ < a₂ < b₂` (or `b₁ < a₁ < b₂ < a₂`) such that
`a₁, a₂` are `IntDisjReach`-reachable from `p` while `b₁, b₂` are `IntDisjReach`-reachable from
`z` and NOT from `p`. -/
theorem claim_z_no_alternating_four [Finite V] (DT : DecompTree Tri T Finset.univ)
    {htf : PieceId} {C : List V} (hC : DT.nodeCycle htf = some C)
    {j : ℕ} (hj : j < (DT.sepPaths htf).length) (b_s : Bool) (rev : Bool)
    {z p : V} (hz_U : z ∈ DT.interior (htf ++ [b_s])) (hp_U : p ∈ DT.interior (htf ++ [b_s]))
    {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ < ((DT.sepPaths htf)[j]'hj).path.verts.length)
    (ha₂ : a₂ < ((DT.sepPaths htf)[j]'hj).path.verts.length)
    (hb₁ : b₁ < ((DT.sepPaths htf)[j]'hj).path.verts.length)
    (hb₂ : b₂ < ((DT.sepPaths htf)[j]'hj).path.verts.length)
    (hsep_ord : (a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂) ∨ (b₁ < a₁ ∧ a₁ < b₂ ∧ b₂ < a₂))
    (hpa₁ : IntDisjReach (dirDigraph G rev) (DT.interior (htf ++ [b_s]) : Set V) p
      (((DT.sepPaths htf)[j]'hj).path.verts[a₁]'ha₁))
    (hpa₂ : IntDisjReach (dirDigraph G rev) (DT.interior (htf ++ [b_s]) : Set V) p
      (((DT.sepPaths htf)[j]'hj).path.verts[a₂]'ha₂))
    (hzb₁ : IntDisjReach (dirDigraph G rev) (DT.interior (htf ++ [b_s]) : Set V) z
      (((DT.sepPaths htf)[j]'hj).path.verts[b₁]'hb₁))
    (hzb₂ : IntDisjReach (dirDigraph G rev) (DT.interior (htf ++ [b_s]) : Set V) z
      (((DT.sepPaths htf)[j]'hj).path.verts[b₂]'hb₂))
    (hnpb₁ : ¬ IntDisjReach (dirDigraph G rev) (DT.interior (htf ++ [b_s]) : Set V) p
      (((DT.sepPaths htf)[j]'hj).path.verts[b₁]'hb₁))
    (hnpb₂ : ¬ IntDisjReach (dirDigraph G rev) (DT.interior (htf ++ [b_s]) : Set V) p
      (((DT.sepPaths htf)[j]'hj).path.verts[b₂]'hb₂)) : False := by
  classical
  set Ge := dirDigraph G rev
  set U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
  set P := ((DT.sepPaths htf)[j]'hj).path
  obtain ⟨_, _, _, _, _, hSC, _, _, _, _, _⟩ := DT.nodeCycle_spec hC
  obtain ⟨C', off', hC'_or, hP_lt, hoff'_le, hP_get⟩ :=
    ((DT.sepPaths htf)[j]'hj).embed_in_cycle C hC
  have hP_disj_U : ∀ x ∈ P.verts, x ∉ U := by
    intro x hx hxU
    have hxC : x ∈ C :=
      ((DT.mem_sepVerts_iff_of_nodeCycle hC).mp
        (((DT.sepPaths htf)[j]'hj).subset_sepVerts x hx)).2
    exact (DT.mem_interior_iff.mp hxU).2 htf
      (mem_strictAncestors_iff.mpr ⟨⟨[b_s], rfl⟩, fun heq ↦ by
        have := congrArg List.length heq; simp at this⟩) C hC hxC
  -- Build an undirected `Tri.M.Walk` from `x ∈ U` to `y ∈ P.verts` from `IntDisjReach Ge U x y`,
  -- whose support (other than `y`) lies in `U`, is reachable from `x` in `U`, and can reach `y` via
  -- `IntDisjReach Ge U`!
  have hmk_leg : ∀ (x : V) (y : V), x ∈ U → y ∈ P.verts → IntDisjReach Ge U x y →
      ∃ m : Tri.M.Walk x y,
        (∀ v ∈ m.support, v = y ∨ (v ∈ U ∧ ReachableIn Ge U x v ∧ IntDisjReach Ge U v y)) ∧
        (∀ e ∈ m.edges, ∃ u₁ u₂, e = s(u₁, u₂) ∧ (u₁ ∈ U ∨ u₂ ∈ U)) := by
    intro x y hxU hyP ⟨w, hwU, hxw, hwy⟩
    obtain ⟨l, hnd, hch, hh, hl, hU⟩ := reachableIn_iff_exists_simple_list.mp hxw
    have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
    have hhead : l.head hne = x := by
      have := List.head?_eq_some_head hne; rw [hh] at this; exact Option.some.inj this.symm
    have hlast : l.getLast hne = w := by
      have := List.getLast?_eq_some_getLast hne; rw [hl] at this; exact Option.some.inj this.symm
    obtain ⟨mw, hmw_supp⟩ := exists_triWalk_of_dirList (Tri := Tri) rev hnd hch hne
    have hwy_ne : w ≠ y := fun heq ↦ hP_disj_U y hyP (heq ▸ hwU)
    have hwy_or : G.Adj w y ∨ G.Adj y w := dirDigraph_adj_or hwy
    have hwy_M : Tri.M.Adj w y :=
      Tri.le_M (by rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]; exact ⟨hwy_ne,
        hwy_or⟩)
    let m : Tri.M.Walk x y := (mw.copy hhead hlast).append (Walk.cons hwy_M Walk.nil)
    refine ⟨m, ?_, ?_⟩
    · intro v hv
      simp only [m, Walk.support_append, Walk.support_copy, hmw_supp, Walk.support_cons,
        Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hv
      rcases hv with hvl | rfl
      · right
        obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hvl
        have hvU : v ∈ U := hU v hvl
        have hxv : ReachableIn Ge U x v := by
          rw [reachableIn_iff_exists_list]
          have hlen_t : (l.take (k + 1)).length = k + 1 := by
            rw [List.length_take, Nat.min_eq_left (by omega)]
          refine ⟨l.take (k + 1), ?_, ?_, ?_, fun q hq ↦ hU q (List.mem_of_mem_take hq)⟩
          · rw [List.isChain_iff_getElem] at hch ⊢
            intro i hi; rw [hlen_t] at hi; simp only [List.getElem_take]; exact hch i (by omega)
          · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
          · rw [List.getLast?_eq_getElem?, hlen_t, Nat.add_sub_cancel,
              List.getElem?_eq_getElem (by omega : k < (l.take (k + 1)).length),
              List.getElem_take, hvk]
        have hvw : ReachableIn Ge U v w := by
          rw [reachableIn_iff_exists_list]
          refine ⟨l.drop k, ?_, ?_, ?_, fun q hq ↦ hU q (List.mem_of_mem_drop hq)⟩
          · rw [List.isChain_iff_getElem] at hch ⊢
            intro i hi; simp only [List.length_drop] at hi; simp only [List.getElem_drop]
            simpa [Nat.add_assoc] using hch (k + i) (by omega)
          · rw [List.head?_drop, List.getElem?_eq_getElem hk, hvk]
          · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl]
        exact ⟨hvU, hxv, ⟨w, hwU, hvw, hwy⟩⟩
      · exact Or.inl rfl
    · intro e he
      simp only [m, Walk.edges_append, Walk.edges_copy, Walk.edges_cons, Walk.edges_nil,
        List.mem_append, List.mem_singleton] at he
      rcases he with hew | rfl
      · induction e using Sym2.ind with
        | _ u₁ u₂ =>
          have hu1 : u₁ ∈ mw.support := mw.fst_mem_support_of_mem_edges hew
          exact ⟨u₁, u₂, rfl, Or.inl (hU u₁ (hmw_supp ▸ hu1))⟩
      · exact ⟨w, y, rfl, Or.inl hwU⟩
  -- Build simple paths `wp : Tri.M.Walk P[a₁] P[a₂]` and `wz : Tri.M.Walk P[b₁] P[b₂]`
  obtain ⟨mp1, hmp1_v, hmp1_e⟩ := hmk_leg p _ hp_U (List.getElem_mem ha₁) hpa₁
  obtain ⟨mp2, hmp2_v, hmp2_e⟩ := hmk_leg p _ hp_U (List.getElem_mem ha₂) hpa₂
  obtain ⟨mz1, hmz1_v, hmz1_e⟩ := hmk_leg z _ hz_U (List.getElem_mem hb₁) hzb₁
  obtain ⟨mz2, hmz2_v, hmz2_e⟩ := hmk_leg z _ hz_U (List.getElem_mem hb₂) hzb₂
  let wp := (mp1.reverse.append mp2).toPath
  let wz := (mz1.reverse.append mz2).toPath
  have ha12_ne : P.verts[a₁]'ha₁ ≠ P.verts[a₂]'ha₂ := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff P.nodup).mp h; omega
  have hb12_ne : P.verts[b₁]'hb₁ ≠ P.verts[b₂]'hb₂ := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff P.nodup).mp h; omega
  have hab_disj_ends : ∀ x, x ∈ ({P.verts[a₁]'ha₁, P.verts[a₂]'ha₂} : Set V) →
      x ∉ ({P.verts[b₁]'hb₁, P.verts[b₂]'hb₂} : Set V) := by
    intro x h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with heq | heq <;>
      have := (List.Nodup.getElem_inj_iff P.nodup).mp heq <;> omega
  -- Helper: open interior of `wp` and `wz` lies inside the `b_s`-side of `J`!
  set J := cycleCurve Tri.D.ν Tri.edgePath C
  have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar hSC
  have hwalk_in_side : ∀ {x₁ x₂ : V} (q : Tri.M.Walk x₁ x₂), q.IsPath → x₁ ≠ x₂ →
      (∀ v ∈ q.support, v ≠ x₁ → v ≠ x₂ → v ∈ U) →
      (∀ e ∈ q.edges, ∃ u₁ u₂, e = s(u₁, u₂) ∧ (u₁ ∈ U ∨ u₂ ∈ U)) →
      walkPath Tri.edgePath q '' Ioo (0 : unitInterval) 1 ⊆
        if b_s then jordanInside J else jordanOutside J := by
    intro x₁ x₂ q hq hne hint hedge pt hpt
    rcases (Tri.D.planar.mem_walkPath_image_Ioo_iff hq hne).mp hpt with
      ⟨v, hv_supp, hv1, hv2, rfl⟩ | ⟨u₁, u₂, hu12, he_q, hpt_ioo⟩
    · exact DT.mem_jordanSide_of_mem_child_interior hC b_s (hint v hv_supp hv1 hv2)
    · obtain ⟨w₁, w₂, heq_e, hor_U⟩ := hedge s(u₁, u₂) he_q
      rcases Sym2.eq_iff.mp heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hor_U with hu1U | hu2U
        · exact DT.edge_ioo_in_jordanSide_of_mem_child_interior hC b_s hu1U hu12 hpt_ioo
        · have hpt_symm : pt ∈ Tri.edgePath hu12.symm '' Ioo (0 : unitInterval) 1 := by
            rcases hpt_ioo with ⟨t, ht, rfl⟩
            have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
            have ht1 : (t : ℝ) < 1 := ht.2
            refine ⟨unitInterval.symm t,
              ⟨show (0 : ℝ) < (unitInterval.symm t : ℝ) by rw [unitInterval.coe_symm_eq]; linarith,
               show (unitInterval.symm t : ℝ) < 1 by rw [unitInterval.coe_symm_eq]; linarith⟩, ?_⟩
            change _root_.Path.segment (Tri.D.ν u₂) (Tri.D.ν u₁) (unitInterval.symm t) =
              _root_.Path.segment (Tri.D.ν u₁) (Tri.D.ν u₂) t
            simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module,
              unitInterval.coe_symm_eq]
            ring
          exact DT.edge_ioo_in_jordanSide_of_mem_child_interior hC b_s hu2U hu12.symm hpt_symm
      · rcases hor_U with hu2U | hu1U
        · have hpt_symm : pt ∈ Tri.edgePath hu12.symm '' Ioo (0 : unitInterval) 1 := by
            rcases hpt_ioo with ⟨t, ht, rfl⟩
            have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
            have ht1 : (t : ℝ) < 1 := ht.2
            refine ⟨unitInterval.symm t,
              ⟨show (0 : ℝ) < (unitInterval.symm t : ℝ) by rw [unitInterval.coe_symm_eq]; linarith,
               show (unitInterval.symm t : ℝ) < 1 by rw [unitInterval.coe_symm_eq]; linarith⟩, ?_⟩
            change _root_.Path.segment (Tri.D.ν u₂) (Tri.D.ν u₁) (unitInterval.symm t) =
              _root_.Path.segment (Tri.D.ν u₁) (Tri.D.ν u₂) t
            simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module,
              unitInterval.coe_symm_eq]
            ring
          exact DT.edge_ioo_in_jordanSide_of_mem_child_interior hC b_s hu2U hu12.symm hpt_symm
        · exact DT.edge_ioo_in_jordanSide_of_mem_child_interior hC b_s hu1U hu12 hpt_ioo
  have hwp_int : ∀ v ∈ wp.1.support, v ≠ P.verts[a₁]'ha₁ → v ≠ P.verts[a₂]'ha₂ →
      v ∈ U ∧ ReachableIn Ge U p v := by
    intro v hv h1 h2
    have hsub := Walk.support_toPath_subset_support (mp1.reverse.append mp2) hv
    rw [Walk.support_append, Walk.support_reverse, List.mem_append, List.mem_reverse] at hsub
    rcases hsub with hv1 | hv2
    · rcases hmp1_v v hv1 with rfl | ⟨hvU, hpr, _⟩
      · exact (h1 rfl).elim
      · exact ⟨hvU, hpr⟩
    · rcases hmp2_v v (List.mem_of_mem_tail hv2) with rfl | ⟨hvU, hpr, _⟩
      · exact (h2 rfl).elim
      · exact ⟨hvU, hpr⟩
  have hwz_int : ∀ v ∈ wz.1.support, v ≠ P.verts[b₁]'hb₁ → v ≠ P.verts[b₂]'hb₂ →
      v ∈ U ∧ (IntDisjReach Ge U v (P.verts[b₁]'hb₁) ∨ IntDisjReach Ge U v (P.verts[b₂]'hb₂)) := by
    intro v hv h1 h2
    have hsub := Walk.support_toPath_subset_support (mz1.reverse.append mz2) hv
    rw [Walk.support_append, Walk.support_reverse, List.mem_append, List.mem_reverse] at hsub
    rcases hsub with hv1 | hv2
    · rcases hmz1_v v hv1 with rfl | ⟨hvU, _, hvr⟩
      · exact (h1 rfl).elim
      · exact ⟨hvU, Or.inl hvr⟩
    · rcases hmz2_v v (List.mem_of_mem_tail hv2) with rfl | ⟨hvU, _, hvr⟩
      · exact (h2 rfl).elim
      · exact ⟨hvU, Or.inr hvr⟩
  have hwp_edges : ∀ e ∈ wp.1.edges, ∃ u₁ u₂, e = s(u₁, u₂) ∧ (u₁ ∈ U ∨ u₂ ∈ U) := by
    intro e he
    have hsub := Walk.edges_toPath_subset_edges (mp1.reverse.append mp2) he
    rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hsub
    rcases hsub with h1 | h2
    · exact hmp1_e e h1
    · exact hmp2_e e h2
  have hwz_edges : ∀ e ∈ wz.1.edges, ∃ u₁ u₂, e = s(u₁, u₂) ∧ (u₁ ∈ U ∨ u₂ ∈ U) := by
    intro e he
    have hsub := Walk.edges_toPath_subset_edges (mz1.reverse.append mz2) he
    rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hsub
    rcases hsub with h1 | h2
    · exact hmz1_e e h1
    · exact hmz2_e e h2
  have hwp_side :=
    hwalk_in_side wp.1 wp.2 ha12_ne (fun v hv h1 h2 ↦ (hwp_int v hv h1 h2).1) hwp_edges
  have hwz_side :=
    hwalk_in_side wz.1 wz.2 hb12_ne (fun v hv h1 h2 ↦ (hwz_int v hv h1 h2).1) hwz_edges
  -- Prove `CurveSeparates J (ν P[a₁]) (ν P[a₂]) (ν P[b₁]) (ν P[b₂])`!
  have hsep_curve : CurveSeparates J (Tri.D.ν (P.verts[a₁]'ha₁)) (Tri.D.ν (P.verts[a₂]'ha₂))
      (Tri.D.ν (P.verts[b₁]'hb₁)) (Tri.D.ν (P.verts[b₂]'hb₂)) := by
    change off' + P.verts.length ≤ C'.length at hoff'_le
    have hsep_on_C' : ∀ {i₁ i₂ i₃ i₄ : ℕ} (hi₁ : i₁ < P.verts.length) (hi₂ : i₂ < P.verts.length)
        (hi₃ : i₃ < P.verts.length) (hi₄ : i₄ < P.verts.length),
        i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
        CurveSeparates J (Tri.D.ν (P.verts[i₁]'hi₁)) (Tri.D.ν (P.verts[i₃]'hi₃))
          (Tri.D.ν (P.verts[i₂]'hi₂)) (Tri.D.ν (P.verts[i₄]'hi₄)) := by
      intro i₁ i₂ i₃ i₄ hi₁ hi₂ hi₃ hi₄ h12 h23 h34
      rcases hC'_or with rfl | rfl
      · have h := ChenYuPlanar.IsPlanarDrawing.curveSeparates_cycleCurve Tri.D.planar hSC
          (i := off' + i₁) (j := off' + i₂) (k := off' + i₃) (l := off' + i₄)
          (by omega) (by omega) (by omega) (by omega)
        simpa only [J, hP_get i₁ hi₁ (by omega), hP_get i₂ hi₂ (by omega),
          hP_get i₃ hi₃ (by omega), hP_get i₄ hi₄ (by omega)] using h
      · simp only [List.length_reverse] at hoff'_le
        have h1 := hP_get i₁ hi₁ (by simp only [List.length_reverse]; omega)
        have h2 := hP_get i₂ hi₂ (by simp only [List.length_reverse]; omega)
        have h3 := hP_get i₃ hi₃ (by simp only [List.length_reverse]; omega)
        have h4 := hP_get i₄ hi₄ (by simp only [List.length_reverse]; omega)
        rw [List.getElem_reverse] at h1 h2 h3 h4
        have h := ChenYuPlanar.IsPlanarDrawing.curveSeparates_cycleCurve Tri.D.planar hSC
          (i := C.length - 1 - (off' + i₄)) (j := C.length - 1 - (off' + i₃))
          (k := C.length - 1 - (off' + i₂)) (l := C.length - 1 - (off' + i₁))
          (by omega) (by omega) (by omega) (by omega)
        rw [h1, h2, h3, h4] at h
        rw [curveSeparates_swap_left, curveSeparates_swap_right] at h
        exact hJC.curveSeparates_comm.mp h
    rcases hsep_ord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hsep_on_C' ha₁ hb₁ ha₂ hb₂ h1 h2 h3
    · exact hJC.curveSeparates_comm.mp (hsep_on_C' hb₁ ha₁ hb₂ ha₂ h1 h2 h3)
  -- Apply `ArcCrossing`!
  have hex_ioo : ∃ s ∈ Ioo (0 : unitInterval) 1, ∃ t ∈ Ioo (0 : unitInterval) 1,
      walkPath Tri.edgePath wp.1 s = walkPath Tri.edgePath wz.1 t := by
    cases b_s
    · simp only [Bool.false_eq_true, ↓reduceIte, jordanOutside_def] at hwp_side hwz_side
      obtain ⟨s, hs, t, ht, heq⟩ :=
        hJC.exists_mem_Ioo_eq_of_curveSeparates_compl_filledHull hsep_curve hwp_side hwz_side
      exact ⟨s, hs, t, ht, heq.1⟩
    · simp only [↓reduceIte, jordanInside_def] at hwp_side hwz_side
      obtain ⟨s, hs, t, ht, heq⟩ :=
        hJC.exists_mem_Ioo_eq_of_curveSeparates_filledHull_sdiff hsep_curve hwp_side hwz_side
      exact ⟨s, hs, t, ht, heq.1⟩
  obtain ⟨s0, _, t0, _, heq0⟩ := hex_ioo
  obtain ⟨v, hv_p, hv_z⟩ :=
    ChenYuPlanar.IsPlanarDrawing.exists_mem_support_of_range_walkPath_inter_nonempty Tri.D.planar
      (p := wp.1) (q := wz.1) ⟨walkPath Tri.edgePath wp.1 s0, ⟨s0, rfl⟩, ⟨t0, heq0.symm⟩⟩
  -- Note `v` CANNOT be any of the 4 endpoints `P[a₁], P[a₂], P[b₁], P[b₂]`!
  have hv_ne_a1 : v ≠ P.verts[a₁]'ha₁ := fun heq ↦ by
    subst heq
    have : P.verts[a₁]'ha₁ ∈ U := by
      have hne1 : P.verts[a₁]'ha₁ ≠ P.verts[b₁]'hb₁ := fun h ↦
        hab_disj_ends _ (Or.inl rfl) (Or.inl h)
      have hne2 : P.verts[a₁]'ha₁ ≠ P.verts[b₂]'hb₂ := fun h ↦
        hab_disj_ends _ (Or.inl rfl) (Or.inr h)
      exact (hwz_int _ hv_z hne1 hne2).1
    exact hP_disj_U _ (List.getElem_mem ha₁) this
  have hv_ne_a2 : v ≠ P.verts[a₂]'ha₂ := fun heq ↦ by
    subst heq
    have : P.verts[a₂]'ha₂ ∈ U := by
      have hne1 : P.verts[a₂]'ha₂ ≠ P.verts[b₁]'hb₁ := fun h ↦
        hab_disj_ends _ (Or.inr rfl) (Or.inl h)
      have hne2 : P.verts[a₂]'ha₂ ≠ P.verts[b₂]'hb₂ := fun h ↦
        hab_disj_ends _ (Or.inr rfl) (Or.inr h)
      exact (hwz_int _ hv_z hne1 hne2).1
    exact hP_disj_U _ (List.getElem_mem ha₂) this
  have hv_ne_b1 : v ≠ P.verts[b₁]'hb₁ := fun heq ↦ by
    subst heq
    have : P.verts[b₁]'hb₁ ∈ U := (hwp_int _ hv_p hv_ne_a1 hv_ne_a2).1
    exact hP_disj_U _ (List.getElem_mem hb₁) this
  have hv_ne_b2 : v ≠ P.verts[b₂]'hb₂ := fun heq ↦ by
    subst heq
    have : P.verts[b₂]'hb₂ ∈ U := (hwp_int _ hv_p hv_ne_a1 hv_ne_a2).1
    exact hP_disj_U _ (List.getElem_mem hb₂) this
  have hpv : ReachableIn Ge U p v := (hwp_int v hv_p hv_ne_a1 hv_ne_a2).2
  rcases (hwz_int v hv_z hv_ne_b1 hv_ne_b2).2 with hvb1 | hvb2
  · exact hnpb₁ (hvb1.of_reachable_trans hpv)
  · exact hnpb₂ (hvb2.of_reachable_trans hpv)

/-- Membership test for an optional closed interval `Option (ℕ × ℕ)`. -/
def inOptInterval (iv : Option (ℕ × ℕ)) (i : ℕ) : Bool :=
  match iv with
  | none => false
  | some (a, b) => decide (a ≤ i ∧ i ≤ b)

lemma inOptInterval_none (i : ℕ) : inOptInterval none i = false := by rfl

lemma inOptInterval_some (a b i : ℕ) :
    inOptInterval (some (a, b)) i = decide (a ≤ i ∧ i ≤ b) := by rfl

/-- **Pure combinatorics of Claim 1 (`claim:z`)**: if `A ⊆ B : Finset ℕ` has no alternating
`a₁ < b₁ < a₂ < b₂` with `a₁, a₂ ∈ A` and `b₁, b₂ ∈ B \ A`, then `A` is the intersection of `B`
with a union of at most two closed intervals `I₁, I₂` whose endpoints belong to `A`. -/
theorem exists_two_intervals_of_no_alternating_four {A B : Finset ℕ}
    (hno : ∀ a₁ b₁ a₂ b₂, a₁ < b₁ → b₁ < a₂ → a₂ < b₂ →
      a₁ ∈ A → a₂ ∈ A → b₁ ∈ B → b₁ ∉ A → b₂ ∈ B → b₂ ∉ A → False) :
    ∃ I₁ I₂ : Option (ℕ × ℕ),
      (∀ i ∈ B, i ∈ A ↔ inOptInterval I₁ i = true ∨ inOptInterval I₂ i = true) ∧
      (∀ a b, I₁ = some (a, b) → a ≤ b ∧ a ∈ A ∧ b ∈ A) ∧
      (∀ a b, I₂ = some (a, b) → a ≤ b ∧ a ∈ A ∧ b ∈ A) := by
  classical
  let S : List ℕ := B.sort (· ≤ ·)
  have hS_mem : ∀ x, x ∈ S ↔ x ∈ B := fun x ↦ Finset.mem_sort _
  have hS_nd : S.Nodup := B.sort_nodup _
  have hS_sorted : S.Pairwise (· < ·) := by
    have hle := B.pairwise_sort (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hle) i j hi hj hij)
        (fun heq ↦ absurd ((List.Nodup.getElem_inj_iff hS_nd).mp heq) (by omega)))
  let pred : ℕ → Bool := fun x ↦ decide (x ∈ A)
  have hruns_spec := contiguousRunsAux_spec pred S 0
  rw [← contiguousRuns_eq pred S] at hruns_spec
  set runs := contiguousRuns pred S with hruns_eq
  obtain ⟨hr1, hr2, hr3⟩ := hruns_spec
  -- Prove `runs.length ≤ 2`!
  have hlen_le2 : runs.length ≤ 2 := by
    by_contra hgt
    have h3 : 2 < runs.length := by omega
    have hr0_spec := hr1 (runs[0]'(by omega)) (List.getElem_mem (by omega))
    have hr1_spec := hr1 (runs[1]'(by omega)) (List.getElem_mem (by omega))
    obtain ⟨hgap0, j1, hj1, h1le, h1lt, h1f⟩ :=
      contiguousRuns_gap_false pred S 0
        (show 0 + 1 < (contiguousRuns pred S).length by rw [← hruns_eq]; omega)
    obtain ⟨hgap1, j2, hj2, h2le, h2lt, h2f⟩ :=
      contiguousRuns_gap_false pred S 1
        (show 1 + 1 < (contiguousRuns pred S).length by rw [← hruns_eq]; omega)
    simp only [← hruns_eq] at hgap0 h1le h1lt hgap1 h2le h2lt
    have hr0_pos : 0 < runs[0].2.length := List.length_pos_of_ne_nil hr0_spec.1
    have hr1_pos : 0 < runs[1].2.length := List.length_pos_of_ne_nil hr1_spec.1
    set i1 := runs[0].1
    set i2 := runs[1].1
    have hi1_lt : i1 < S.length := by omega
    have hi2_lt : i2 < S.length := by omega
    have hget_i1 : S[i1]'hi1_lt = runs[0].2[0]'hr0_pos := by
      simpa [i1, Nat.sub_zero, add_zero] using hr0_spec.2.2.2.1 0 hr0_pos (by omega)
    have hget_i2 : S[i2]'hi2_lt = runs[1].2[0]'hr1_pos := by
      simpa [i2, Nat.sub_zero, add_zero] using hr1_spec.2.2.2.1 0 hr1_pos (by omega)
    have ha1_A : S[i1]'hi1_lt ∈ A := by
      rw [hget_i1]; exact of_decide_eq_true (hr0_spec.2.2.2.2 _ (List.getElem_mem hr0_pos))
    have ha2_A : S[i2]'hi2_lt ∈ A := by
      rw [hget_i2]; exact of_decide_eq_true (hr1_spec.2.2.2.2 _ (List.getElem_mem hr1_pos))
    have hb1_B : S[j1]'hj1 ∈ B := (hS_mem _).mp (List.getElem_mem hj1)
    have hb2_B : S[j2]'hj2 ∈ B := (hS_mem _).mp (List.getElem_mem hj2)
    have hb1_nA : S[j1]'hj1 ∉ A := by simpa [pred] using h1f
    have hb2_nA : S[j2]'hj2 ∉ A := by simpa [pred] using h2f
    have hord1 : S[i1]'hi1_lt < S[j1]'hj1 :=
      (List.pairwise_iff_getElem.mp hS_sorted) i1 j1 hi1_lt hj1 (by omega)
    have hord2 : S[j1]'hj1 < S[i2]'hi2_lt :=
      (List.pairwise_iff_getElem.mp hS_sorted) j1 i2 hj1 hi2_lt (by omega)
    have hord3 : S[i2]'hi2_lt < S[j2]'hj2 :=
      (List.pairwise_iff_getElem.mp hS_sorted) i2 j2 hi2_lt hj2 (by omega)
    exact hno _ _ _ _ hord1 hord2 hord3 ha1_A ha2_A hb1_B hb1_nA hb2_B hb2_nA
  -- Helper: interval of a run `e ∈ runs`
  have hrun_int : ∀ e ∈ runs, ∃ a b : ℕ,
      a ≤ b ∧ a ∈ A ∧ b ∈ A ∧
      (∀ x ∈ e.2, a ≤ x ∧ x ≤ b) ∧
      (∀ x ∈ B, a ≤ x → x ≤ b → x ∈ A) := by
    intro e he
    have hspec := hr1 e he
    have hne := hspec.1
    have hpos : 0 < e.2.length := List.length_pos_of_ne_nil hne
    set a := e.2[0]'hpos
    set b := e.2[e.2.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)
    have hget_a : S[e.1]'(by omega) = a := by
      simpa [Nat.sub_zero, add_zero] using hspec.2.2.2.1 0 hpos (by omega)
    have hget_b : S[e.1 + (e.2.length - 1)]'(by omega) = b := by
      simpa [Nat.sub_zero] using
        hspec.2.2.2.1 (e.2.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one) (by omega)
    have ha_A : a ∈ A := of_decide_eq_true (hspec.2.2.2.2 a (List.getElem_mem hpos))
    have hb_A : b ∈ A := of_decide_eq_true (hspec.2.2.2.2 b (List.getElem_mem _))
    have hab : a ≤ b := by
      by_cases h0 : e.2.length = 1
      · have heq : a = b := by dsimp only [a, b]; congr 1; omega
        omega
      · exact Nat.le_of_lt (hget_a ▸ hget_b ▸ (List.pairwise_iff_getElem.mp hS_sorted) e.1
          (e.1 + (e.2.length - 1)) (by omega) (by omega) (by omega))
    refine ⟨a, b, hab, ha_A, hb_A, ?_, ?_⟩
    · intro x hx
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
      have hget_m : S[e.1 + m]'(by omega) = e.2[m]'hm := by
        simpa [Nat.sub_zero] using hspec.2.2.2.1 m hm (by omega)
      constructor
      · by_cases hm0 : m = 0
        · subst hm0; exact le_rfl
        · exact Nat.le_of_lt (hget_a ▸ hget_m ▸ (List.pairwise_iff_getElem.mp hS_sorted) e.1
            (e.1 + m) (by omega) (by omega) (by omega))
      · by_cases hml : m = e.2.length - 1
        · subst hml; exact le_rfl
        · exact Nat.le_of_lt (hget_m ▸ hget_b ▸ (List.pairwise_iff_getElem.mp hS_sorted) (e.1 + m)
            (e.1 + (e.2.length - 1)) (by omega) (by omega) (by omega))
    · intro x hxB hax hxb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hS_mem x).mpr hxB)
      have hj_ge : e.1 ≤ j := by
        by_contra hlt
        have := (List.pairwise_iff_getElem.mp hS_sorted) j e.1 hj (by omega) (by omega)
        rw [hget_a] at this; omega
      have hj_le : j ≤ e.1 + (e.2.length - 1) := by
        by_contra hgt
        have := (List.pairwise_iff_getElem.mp hS_sorted) (e.1 + (e.2.length - 1)) j
          (by omega) hj (by omega)
        rw [hget_b] at this; omega
      have hget_j := hspec.2.2.2.1 (j - e.1) (by omega) (by omega)
      have hidx : e.1 - 0 + (j - e.1) = j := by omega
      simp only [hidx] at hget_j
      rw [hget_j]
      exact of_decide_eq_true (hspec.2.2.2.2 _ (List.getElem_mem (by omega)))
  -- Case split on `runs` (0, 1, or 2 elements)!
  cases hruns : runs with
  | nil =>
    refine ⟨none, none, fun i hi ↦ ?_, by simp, by simp⟩
    simp only [inOptInterval, Bool.false_eq_true, or_self, iff_false]
    intro hiA
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hS_mem i).mpr hi)
    obtain ⟨e, he, _, _⟩ := hr2 j hj (decide_eq_true hiA)
    rw [hruns] at he; simp at he
  | cons e₁ rest =>
    cases rest with
    | nil =>
      obtain ⟨a₁, b₁, hab₁, ha₁, hb₁, hsub₁, hback₁⟩ := hrun_int e₁ (by rw [hruns]; simp)
      refine ⟨some (a₁, b₁), none, fun i hi ↦ ?_, ?_, by simp⟩
      · simp only [inOptInterval, decide_eq_true_eq, Bool.false_eq_true, or_false]
        constructor
        · intro hiA
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hS_mem i).mpr hi)
          obtain ⟨e, he, hle, hlt⟩ := hr2 j hj (decide_eq_true hiA)
          rw [hruns] at he; simp only [List.mem_singleton] at he; subst e
          have hget := (hr1 e₁ (by rw [hruns]; simp)).2.2.2.1 (j - e₁.1) (by omega) (by omega)
          have hidx : e₁.1 - 0 + (j - e₁.1) = j := by omega
          simp only [hidx] at hget
          exact hsub₁ _ (hget ▸ List.getElem_mem (by omega))
        · rintro ⟨h1, h2⟩; exact hback₁ i hi h1 h2
      · intro a b h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; exact ⟨hab₁, ha₁, hb₁⟩
    | cons e₂ rest' =>
      cases rest' with
      | nil =>
        obtain ⟨a₁, b₁, hab₁, ha₁, hb₁, hsub₁, hback₁⟩ := hrun_int e₁ (by rw [hruns]; simp)
        obtain ⟨a₂, b₂, hab₂, ha₂, hb₂, hsub₂, hback₂⟩ := hrun_int e₂ (by rw [hruns]; simp)
        refine ⟨some (a₁, b₁), some (a₂, b₂), fun i hi ↦ ?_, ?_, ?_⟩
        · simp only [inOptInterval, decide_eq_true_eq]
          constructor
          · intro hiA
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hS_mem i).mpr hi)
            obtain ⟨e, he, hle, hlt⟩ := hr2 j hj (decide_eq_true hiA)
            rw [hruns] at he
            rcases List.mem_cons.mp he with h1 | h2
            · subst e
              left
              have hget := (hr1 e₁ (by rw [hruns]; simp)).2.2.2.1 (j - e₁.1) (by omega) (by omega)
              have hidx : e₁.1 - 0 + (j - e₁.1) = j := by omega
              simp only [hidx] at hget
              exact hsub₁ _ (hget ▸ List.getElem_mem (by omega))
            · right
              simp only [List.mem_singleton] at h2; subst e
              have hget := (hr1 e₂ (by rw [hruns]; simp)).2.2.2.1 (j - e₂.1) (by omega) (by omega)
              have hidx : e₂.1 - 0 + (j - e₂.1) = j := by omega
              simp only [hidx] at hget
              exact hsub₂ _ (hget ▸ List.getElem_mem (by omega))
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hback₁ i hi h1 h2
            · exact hback₂ i hi h1 h2
        · intro a b h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; exact ⟨hab₁, ha₁,
          hb₁⟩
        · intro a b h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; exact ⟨hab₂, ha₂,
          hb₂⟩
      | cons _ _ =>
        rw [hruns] at hlen_le2; simp at hlen_le2

/-- **Claim 1 (`\label{claim:z}`, `main.tex` L334--340)** on `dirPath P rev`:
for any internal piece `htf`, separator path `P = (DT.sepPaths htf)[j].path`, child interior
`U = DT.interior (htf ++ [b_s])`, and `z, p ∈ U` with `ReachableIn (dirDigraph G rev) U z p`,
the indices on `dirPath P rev` reachable from `p` via `IntDisjReach` form a union of at most two
intervals of consecutive indices among those reachable from `z`. -/
theorem claim_z_two_intervals [Finite V] (DT : DecompTree Tri T Finset.univ)
    {htf : PieceId} {C : List V} (hC : DT.nodeCycle htf = some C)
    {j : ℕ} (hj : j < (DT.sepPaths htf).length) (b_s : Bool) (rev : Bool)
    {z p : V} (hz_U : z ∈ DT.interior (htf ++ [b_s])) (hp_U : p ∈ DT.interior (htf ++ [b_s]))
    (hzp : ReachableIn (dirDigraph G rev) (DT.interior (htf ++ [b_s]) : Set V) z p) :
    let Ge := dirDigraph G rev
    let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
    let Pe := dirPath ((DT.sepPaths htf)[j]'hj).path rev
    let Pz_p := @Finset.filter ℕ
      (fun i ↦ ∃ hi : i < Pe.verts.length, IntDisjReach Ge U p (Pe.verts[i]'hi))
      (fun _ ↦ @exists_prop_decidable _ _ _ fun _ ↦ Classical.propDecidable _)
      (Finset.range Pe.verts.length)
    let Pz_z := @Finset.filter ℕ
      (fun i ↦ ∃ hi : i < Pe.verts.length, IntDisjReach Ge U z (Pe.verts[i]'hi))
      (fun _ ↦ @exists_prop_decidable _ _ _ fun _ ↦ Classical.propDecidable _)
      (Finset.range Pe.verts.length)
    ∃ I₁ I₂ : Option (ℕ × ℕ),
      (∀ i ∈ Pz_z, i ∈ Pz_p ↔ inOptInterval I₁ i = true ∨ inOptInterval I₂ i = true) ∧
      (∀ a b, I₁ = some (a, b) → a ≤ b ∧ a ∈ Pz_p ∧ b ∈ Pz_p) ∧
      (∀ a b, I₂ = some (a, b) → a ≤ b ∧ a ∈ Pz_p ∧ b ∈ Pz_p) ∧
      Pz_p ⊆ Pz_z := by
  classical
  set Ge := dirDigraph G rev
  set U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
  set P := ((DT.sepPaths htf)[j]'hj).path
  set Pe := dirPath P rev
  let Pz_p := (Finset.range Pe.verts.length).filter fun i ↦
    ∃ hi : i < Pe.verts.length, IntDisjReach Ge U p (Pe.verts[i]'hi)
  let Pz_z := (Finset.range Pe.verts.length).filter fun i ↦
    ∃ hi : i < Pe.verts.length, IntDisjReach Ge U z (Pe.verts[i]'hi)
  have hsub : Pz_p ⊆ Pz_z := by
    intro i hi
    obtain ⟨hr, hi_lt, hpi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hr, hi_lt, hpi.of_reachable_trans hzp⟩
  have hno : ∀ a₁ b₁ a₂ b₂, a₁ < b₁ → b₁ < a₂ → a₂ < b₂ →
      a₁ ∈ Pz_p → a₂ ∈ Pz_p → b₁ ∈ Pz_z → b₁ ∉ Pz_p → b₂ ∈ Pz_z → b₂ ∉ Pz_p → False := by
    intro a₁ b₁ a₂ b₂ h1 h2 h3 ha1 ha2 hb1 hnb1 hb2 hnb2
    obtain ⟨_, ha1_lt, hpa1⟩ := Finset.mem_filter.mp ha1
    obtain ⟨_, ha2_lt, hpa2⟩ := Finset.mem_filter.mp ha2
    obtain ⟨_, hb1_lt, hzb1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨_, hb2_lt, hzb2⟩ := Finset.mem_filter.mp hb2
    have hnpb1 : ¬ IntDisjReach Ge U p (Pe.verts[b₁]'hb1_lt) := fun hr ↦
      hnb1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb1_lt, hb1_lt, hr⟩)
    have hnpb2 : ¬ IntDisjReach Ge U p (Pe.verts[b₂]'hb2_lt) := fun hr ↦
      hnb2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb2_lt, hb2_lt, hr⟩)
    cases rev
    · simp only [Pe, dirPath_verts_false] at ha1_lt ha2_lt hb1_lt hb2_lt
      simp only [Pe, dirPath_verts_false] at hpa1 hpa2 hzb1 hzb2 hnpb1 hnpb2
      exact claim_z_no_alternating_four DT hC hj b_s false hz_U hp_U
        ha1_lt ha2_lt hb1_lt hb2_lt (Or.inl ⟨h1, h2, h3⟩) hpa1 hpa2 hzb1 hzb2 hnpb1 hnpb2
    · simp only [Pe, dirPath_verts_true, List.length_reverse] at ha1_lt ha2_lt hb1_lt hb2_lt
      simp only [Pe, dirPath_verts_true, List.getElem_reverse] at hpa1 hpa2 hzb1 hzb2 hnpb1 hnpb2
      exact claim_z_no_alternating_four DT hC hj b_s true hz_U hp_U
        (a₁ := P.verts.length - 1 - a₂) (a₂ := P.verts.length - 1 - a₁)
        (b₁ := P.verts.length - 1 - b₂) (b₂ := P.verts.length - 1 - b₁)
        (show P.verts.length - 1 - a₂ < P.verts.length by omega)
        (show P.verts.length - 1 - a₁ < P.verts.length by omega)
        (show P.verts.length - 1 - b₂ < P.verts.length by omega)
        (show P.verts.length - 1 - b₁ < P.verts.length by omega)
        (Or.inr ⟨by omega, by omega, by omega⟩)
        hpa2 hpa1 hzb2 hzb1 hnpb2 hnpb1
  obtain ⟨I₁, I₂, h1, h2, h3⟩ := exists_two_intervals_of_no_alternating_four hno
  exact ⟨I₁, I₂, h1, h2, h3, hsub⟩

/-- First index on `Pe` reachable from `x` via `IntDisjReach Ge U`. -/
noncomputable def firstIntDisj (Ge : Digraph V) (U : Set V) (x : V) (Pe : DirectedPath Ge) :
    Option ℕ := by
  classical
  exact if h : ∃ i, ∃ hi : i < Pe.verts.length, IntDisjReach Ge U x (Pe.verts[i]'hi) then
    some (Nat.find h)
  else none

/-- First index strictly `> fi` on `Pe` reachable from `x` via `IntDisjReach Ge U`. -/
noncomputable def firstIntDisjAfter (Ge : Digraph V) (U : Set V) (x : V) (Pe : DirectedPath Ge)
    (fi : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ i, ∃ hi : i < Pe.verts.length, fi < i ∧ IntDisjReach Ge U x (Pe.verts[i]'hi) then
    some (Nat.find h)
  else none

lemma firstIntDisj_eq_some_iff {Ge : Digraph V} {U : Set V} {x : V} {Pe : DirectedPath Ge} {i : ℕ} :
    firstIntDisj Ge U x Pe = some i ↔
      ∃ hi : i < Pe.verts.length, IntDisjReach Ge U x (Pe.verts[i]'hi) ∧
        ∀ q, ∀ hq : q < Pe.verts.length, IntDisjReach Ge U x (Pe.verts[q]'hq) → i ≤ q := by
  classical
  by_cases h : ∃ m, ∃ hm : m < Pe.verts.length, IntDisjReach Ge U x (Pe.verts[m]'hm)
  · simp only [firstIntDisj, h, ↓reduceDIte, Option.some.injEq]
    constructor
    · rintro rfl
      obtain ⟨hi, hr⟩ := Nat.find_spec h
      exact ⟨hi, hr, fun q hq hrq ↦ Nat.find_min' h ⟨hq, hrq⟩⟩
    · rintro ⟨hi, hr, hmin⟩
      exact le_antisymm (Nat.find_min' h ⟨hi, hr⟩)
        (hmin _ (Nat.find_spec h).1 (Nat.find_spec h).2)
  · simp only [firstIntDisj, h, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨hi, hr, _⟩; exact h ⟨i, hi, hr⟩

lemma firstIntDisj_eq_none_iff {Ge : Digraph V} {U : Set V} {x : V} {Pe : DirectedPath Ge} :
    firstIntDisj Ge U x Pe = none ↔
      ∀ q, ∀ hq : q < Pe.verts.length, ¬ IntDisjReach Ge U x (Pe.verts[q]'hq) := by
  classical
  by_cases h : ∃ m, ∃ hm : m < Pe.verts.length, IntDisjReach Ge U x (Pe.verts[m]'hm)
  · simp [firstIntDisj, h]
  · simp only [firstIntDisj, h, ↓reduceDIte, true_iff]; intro q hq hr; exact h ⟨q, hq, hr⟩

lemma firstIntDisjAfter_eq_some_iff {Ge : Digraph V} {U : Set V} {x : V} {Pe : DirectedPath Ge}
    {fi i : ℕ} :
    firstIntDisjAfter Ge U x Pe fi = some i ↔
      ∃ hi : i < Pe.verts.length, fi < i ∧ IntDisjReach Ge U x (Pe.verts[i]'hi) ∧
        ∀ q, ∀ hq : q < Pe.verts.length, fi < q → IntDisjReach Ge U x (Pe.verts[q]'hq) → i ≤ q := by
  classical
  by_cases h : ∃ m, ∃ hm : m < Pe.verts.length, fi < m ∧ IntDisjReach Ge U x (Pe.verts[m]'hm)
  · simp only [firstIntDisjAfter, h, ↓reduceDIte, Option.some.injEq]
    constructor
    · rintro rfl
      obtain ⟨hi, hlt, hr⟩ := Nat.find_spec h
      exact ⟨hi, hlt, hr, fun q hq hql hrq ↦ Nat.find_min' h ⟨hq, hql, hrq⟩⟩
    · rintro ⟨hi, hlt, hr, hmin⟩
      exact le_antisymm (Nat.find_min' h ⟨hi, hlt, hr⟩)
        (hmin _ (Nat.find_spec h).1 (Nat.find_spec h).2.1 (Nat.find_spec h).2.2)
  · simp only [firstIntDisjAfter, h, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨hi, hlt, hr, _⟩; exact h ⟨i, hi, hlt, hr⟩

lemma firstIntDisjAfter_eq_none_iff {Ge : Digraph V} {U : Set V} {x : V} {Pe : DirectedPath Ge}
    {fi : ℕ} :
    firstIntDisjAfter Ge U x Pe fi = none ↔
      ∀ q, ∀ hq : q < Pe.verts.length, fi < q → ¬ IntDisjReach Ge U x (Pe.verts[q]'hq) := by
  classical
  by_cases h : ∃ m, ∃ hm : m < Pe.verts.length, fi < m ∧ IntDisjReach Ge U x (Pe.verts[m]'hm)
  · simp only [firstIntDisjAfter, h, ↓reduceDIte, reduceCtorEq, false_iff, not_forall, not_not]
    obtain ⟨m, hm, hlt, hr⟩ := h
    exact ⟨m, hm, hlt, hr⟩
  · simp only [firstIntDisjAfter, h, ↓reduceDIte, true_iff]
    intro q hq hlt hr; exact h ⟨q, hq, hlt, hr⟩

/-- Pick the smaller of two optional `(index, payload)` pairs. -/
def optMinPayload {α : Type*} (a b : Option (ℕ × α)) : Option (ℕ × α) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some (i, pa), some (j, pb) => if i ≤ j then some (i, pa) else some (j, pb)

@[simp] lemma optMinPayload_none_left {α : Type*} (b : Option (ℕ × α)) :
    optMinPayload none b = b := by rfl

@[simp] lemma optMinPayload_none_right {α : Type*} (a : Option (ℕ × α)) :
    optMinPayload a none = a := by cases a <;> rfl

@[simp] lemma optMinPayload_some_some {α : Type*} (i j : ℕ) (pa pb : α) :
    optMinPayload (some (i, pa)) (some (j, pb)) =
      if i ≤ j then some (i, pa) else some (j, pb) := by rfl

lemma optMinPayload_le_left {α : Type*} {a b : Option (ℕ × α)} {i : ℕ} {p : α}
    (h : a = some (i, p)) : ∃ i' p', optMinPayload a b = some (i', p') ∧ i' ≤ i := by
  subst h; cases b with
  | none => exact ⟨i, p, optMinPayload_none_right _, le_rfl⟩
  | some q =>
    rw [optMinPayload_some_some]
    split_ifs with hle <;> [exact ⟨i, p, rfl, le_rfl⟩; exact ⟨q.1, q.2, rfl, by omega⟩]

lemma optMinPayload_le_right {α : Type*} {a b : Option (ℕ × α)} {i : ℕ} {p : α}
    (h : b = some (i, p)) : ∃ i' p', optMinPayload a b = some (i', p') ∧ i' ≤ i := by
  subst h; cases a with
  | none => exact ⟨i, p, optMinPayload_none_left _, le_rfl⟩
  | some q =>
    rw [optMinPayload_some_some]
    split_ifs with hle <;> [exact ⟨q.1, q.2, rfl, hle⟩; exact ⟨i, p, rfl, le_rfl⟩]

lemma optMinPayload_eq_some {α : Type*} {a b : Option (ℕ × α)} {i : ℕ} {p : α}
    (h : optMinPayload a b = some (i, p)) : a = some (i, p) ∨ b = some (i, p) := by
  cases a <;> cases b <;> dsimp only [optMinPayload] at h
  · cases h
  · exact Or.inr h
  · exact Or.inl h
  · split_ifs at h
    · exact Or.inl h
    · exact Or.inr h

/-- Fold specification for `optMinPayload` over any candidate list. -/
lemma optMinPayload_foldl_spec {α β : Type*} (stepOf : β → Option (ℕ × α)) :
    ∀ (l : List β) (acc : Option (ℕ × α)),
      (∀ i p, l.foldl (fun a e ↦ optMinPayload a (stepOf e)) acc = some (i, p) →
        (acc = some (i, p) ∨ ∃ e ∈ l, stepOf e = some (i, p))) ∧
      (∀ e ∈ l, ∀ i p, stepOf e = some (i, p) →
        ∃ i' p', l.foldl (fun a x ↦ optMinPayload a (stepOf x)) acc = some (i', p') ∧ i' ≤ i) ∧
      (∀ i p, acc = some (i, p) →
        ∃ i' p', l.foldl (fun a x ↦ optMinPayload a (stepOf x)) acc = some (i', p') ∧ i' ≤ i) := by
  intro l
  induction l with
  | nil =>
    intro acc
    exact ⟨fun _ _ h ↦ Or.inl h, fun _ h ↦ by simp at h, fun i p h ↦ ⟨i, p, h, le_rfl⟩⟩
  | cons x xs ih =>
    intro acc
    have hopt_le1 : ∀ {a b : Option (ℕ × α)} {i p}, a = some (i, p) →
        ∃ i' p', optMinPayload a b = some (i', p') ∧ i' ≤ i := by
      rintro _ b i p rfl; cases b with
      | none => exact ⟨i, p, rfl, le_rfl⟩
      | some q => simp only [optMinPayload]; split_ifs with hle <;> [exact ⟨i, p, rfl, le_rfl⟩;
        exact ⟨q.1, q.2, rfl, by omega⟩]
    have hopt_le2 : ∀ {a b : Option (ℕ × α)} {i p}, b = some (i, p) →
        ∃ i' p', optMinPayload a b = some (i', p') ∧ i' ≤ i := by
      rintro a _ i p rfl; cases a with
      | none => exact ⟨i, p, rfl, le_rfl⟩
      | some q => simp only [optMinPayload]; split_ifs with hle <;> [exact ⟨q.1, q.2, rfl, hle⟩;
        exact ⟨i, p, rfl, le_rfl⟩]
    obtain ⟨h1, h2, h3⟩ := ih (optMinPayload acc (stepOf x))
    refine ⟨fun i p hm ↦ ?_, fun e he i p hst ↦ ?_, fun i p hacc ↦ ?_⟩
    · rcases h1 i p hm with hacc' | ⟨e, he, hst⟩
      · rcases optMinPayload_eq_some hacc' with ha | hb
        · exact Or.inl ha
        · exact Or.inr ⟨x, List.mem_cons_self .., hb⟩
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hst⟩
    · rcases List.mem_cons.mp he with rfl | htl
      · obtain ⟨i1, p1, h1', hle1⟩ := hopt_le2 (a := acc) hst
        obtain ⟨i2, p2, h2', hle2⟩ := h3 i1 p1 h1'
        exact ⟨i2, p2, h2', le_trans hle2 hle1⟩
      · exact h2 e htl i p hst
    · obtain ⟨i1, p1, h1', hle1⟩ := hopt_le1 (b := stepOf x) hacc
      obtain ⟨i2, p2, h2', hle2⟩ := h3 i1 p1 h1'
      exact ⟨i2, p2, h2', le_trans hle2 hle1⟩

/-- Helper: if `x` is a vertex of `dirPath eb.path rev` at index `m`, then `x` equals
`dirPath P rev` at index `if rev then L - (eb.offset + eb.path.verts.length) + m else eb.offset + m`
whenever `eb.ancPiece = htf` and `eb.sepIdx = j`. -/
lemma bdrySubPath_dirPath_getElem [Finite V] (DT : DecompTree Tri T Finset.univ)
    {htf hsf : PieceId} {j k : ℕ} (hj : j < (DT.sepPaths htf).length)
    (hk : k < (DT.bdrySubPaths hsf).length)
    (hanc : ((DT.bdrySubPaths hsf)[k]'hk).ancPiece = htf)
    (hsep : ((DT.bdrySubPaths hsf)[k]'hk).sepIdx = j) (rev : Bool)
    {m : ℕ} (hm : m < (dirPath ((DT.bdrySubPaths hsf)[k]'hk).path rev).verts.length) :
    let eb := (DT.bdrySubPaths hsf)[k]'hk
    let Pe := dirPath ((DT.sepPaths htf)[j]'hj).path rev
    let idx := if rev then Pe.verts.length - (eb.offset + eb.path.verts.length) + m else eb.offset +
      m
    ∃ hidx : idx < Pe.verts.length,
      Pe.verts[idx]'hidx = (dirPath eb.path rev).verts[m]'hm := by
  let eb := (DT.bdrySubPaths hsf)[k]'hk
  have hsub := eb.sub_sep
  have hget := eb.get_eq
  dsimp only [eb] at hsub hget
  cases hanc; cases hsep
  cases rev
  · simp only [dirPath_verts_false, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    exact ⟨by omega, hget m hm⟩
  · simp only [dirPath_verts_true, List.length_reverse, ↓reduceIte] at hm ⊢
    let anc := ((DT.bdrySubPaths hsf)[k]'hk).ancPiece
    let sidx := ((DT.bdrySubPaths hsf)[k]'hk).sepIdx
    set Psep := ((DT.sepPaths anc)[sidx]'hj).path
    have hidx_lt : Psep.verts.length -
        (((DT.bdrySubPaths hsf)[k]'hk).offset +
          ((DT.bdrySubPaths hsf)[k]'hk).path.verts.length) + m < Psep.verts.length := by omega
    refine ⟨hidx_lt, ?_⟩
    rw [List.getElem_reverse, List.getElem_reverse]
    have heq : Psep.verts.length - 1 -
        (Psep.verts.length -
          (((DT.bdrySubPaths hsf)[k]'hk).offset +
            ((DT.bdrySubPaths hsf)[k]'hk).path.verts.length) + m) =
        ((DT.bdrySubPaths hsf)[k]'hk).offset +
          (((DT.bdrySubPaths hsf)[k]'hk).path.verts.length - 1 - m) := by
      omega
    simpa [heq] using hget (((DT.bdrySubPaths hsf)[k]'hk).path.verts.length - 1 - m) (by omega)

end ClaimZ


end Papers.arxiv_2307_07222
