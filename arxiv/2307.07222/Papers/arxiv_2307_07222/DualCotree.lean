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

public import Papers.arxiv_2307_07222.CycleSides

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Dual Cotree and Balanced Fundamental Cycle Separators (Section 2)

Constructs the dual cotree `T*` on `Tri.Face` for a `PlanarTriangulation` `Tri` and
`DipathSpanningTree` `T`, proves `dualCotree_isTree` (max degree `≤ 3`), and proves
`exists_balanced_fundamentalCycle` via weighted centroid edges.

## Main definitions

* `Papers.arxiv_2307_07222.dualCotree`: dual graph `T*` on `Tri.Face` from `E(Tri.M) \ E(T.tree)`.

## Main results

* `Papers.arxiv_2307_07222.dualCotree_isTree`: `dualCotree Tri T` is a tree of max degree `≤ 3`.
* `Papers.arxiv_2307_07222.exists_balanced_edge_of_isTree_deg_le_three`: weighted centroid-edge
  theorem on max-degree-3 trees.
* `Papers.arxiv_2307_07222.exists_balanced_fundamentalCycle`: balanced fundamental cycle split.

## References

* Gary L. Miller, *"Finding small simple cycle separators for 2-connected planar graphs"*,
  Journal of Computer and System Sciences **32**(3) (1986), 265--279.
* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Complex Function Set SimpleGraph TauCeti ChenYuPlanar

section DualCotreeGraph

variable {V : Type*} {G : Digraph V}

/-- Two distinct faces of a triangulation on `|V| ≥ 5` vertices share at most one edge of `Tri.M`.
-/
lemma edge_unique_of_two_faces [Fintype V] (hcard5 : 5 ≤ Fintype.card V)
    (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    {f₁ f₂ : Tri.Face} (hne : f₁ ≠ f₂) {u₁ v₁ u₂ v₂ : V}
    (h1a : Tri.edgeOnFace f₁ u₁ v₁) (h1b : Tri.edgeOnFace f₂ u₁ v₁)
    (h2a : Tri.edgeOnFace f₁ u₂ v₂) (h2b : Tri.edgeOnFace f₂ u₂ v₂) :
    s(u₁, v₁) = s(u₂, v₂) := by
  by_contra hne_e
  -- Both `f₁` and `f₂` are triangles (length 3), so sharing 2 distinct edges forces the same 3
  -- verts
  have hsub_verts : ∀ x ∈ Tri.faceVerts f₁, x ∈ Tri.faceVerts f₂ := by
    have h1_mem1 := mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp h1a)
    have h1_mem2 := mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp h1b)
    have h2_mem1 := mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp h2a)
    have h2_mem2 := mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp h2b)
    have hlen1 := Tri.faceVerts_length f₁
    have hnd1 := (Tri.faceVerts_isCycleList f₁).2.1
    have h1ne : u₁ ≠ v₁ :=
      ((isSimpleCycle_of_isCycleList (Tri.faceVerts_isCycleList f₁)).adj_of_mem_cycleEdgeSet
        ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp h1a)).ne
    have h2ne : u₂ ≠ v₂ :=
      ((isSimpleCycle_of_isCycleList (Tri.faceVerts_isCycleList f₁)).adj_of_mem_cycleEdgeSet
      ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp h2a)).ne
    -- One of `u₂, v₂` is distinct from both `u₁` and `v₁` (else `s(u₁, v₁) = s(u₂, v₂)`)
    have hex3 : ∃ w, w ∈ Tri.faceVerts f₁ ∧ w ∈ Tri.faceVerts f₂ ∧ w ≠ u₁ ∧ w ≠ v₁ := by
      by_cases hu2 : u₂ ≠ u₁ ∧ u₂ ≠ v₁
      · exact ⟨u₂, h2_mem1.1, h2_mem2.1, hu2.1, hu2.2⟩
      · by_cases hv2 : v₂ ≠ u₁ ∧ v₂ ≠ v₁
        · exact ⟨v₂, h2_mem1.2, h2_mem2.2, hv2.1, hv2.2⟩
        · exfalso
          push Not at hu2 hv2
          by_cases ha : u₂ = u₁
          · have hb : v₂ = v₁ := by
              by_cases hb1 : v₂ = u₁
              · exact (h2ne (ha.trans hb1.symm)).elim
              · exact hv2 hb1
            exact hne_e (by rw [ha, hb])
          · have ha' : u₂ = v₁ := hu2 ha
            have hb : v₂ = u₁ := by
              by_contra hb1
              exact h2ne (ha'.trans (hv2 hb1).symm)
            exact hne_e (by rw [ha', hb, Sym2.eq_swap])
    obtain ⟨w, hw1, hw2, hwu1, hwv1⟩ := hex3
    -- Now `u₁, v₁, w` are 3 distinct elements of `Tri.faceVerts f₁`, which has length 3!
    classical
    have h3sub : ({u₁, v₁, w} : Finset V) ⊆ (Tri.faceVerts f₁).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset]
      rcases hx with rfl | rfl | rfl
      · exact h1_mem1.1
      · exact h1_mem1.2
      · exact hw1
    have h3card : ({u₁, v₁, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hwv1.symm]
      · simp [h1ne, hwu1.symm]
    have hcard1 : (Tri.faceVerts f₁).toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup hnd1, hlen1]
    have heq_set : ({u₁, v₁, w} : Finset V) = (Tri.faceVerts f₁).toFinset :=
      Finset.eq_of_subset_of_card_le h3sub (by omega)
    intro x hx
    have hx' : x ∈ ({u₁, v₁, w} : Finset V) := heq_set.symm ▸ List.mem_toFinset.mpr hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact h1_mem2.1
    · exact h1_mem2.2
    · exact hw2
  -- Same 3 vertices ⇒ identical `cycleCurve`, hence identical `polyOpen` / `polyClosed`!
  have hsame_poly : ∀ {L₁ L₂ : List V},
      Tri.M.IsCycleList L₁ → Tri.M.IsCycleList L₂ → L₁.length = 3 → L₂.length = 3 →
      (∀ x ∈ L₁, x ∈ L₂) →
      cycleCurve Tri.D.ν Tri.edgePath L₁ = cycleCurve Tri.D.ν Tri.edgePath L₂ := by
    intro L₁ L₂ hC1 hC2 hlen1 hlen2 hsub
    classical
    have hcard_eq : L₁.toFinset = L₂.toFinset :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
        (by rw [List.toFinset_card_of_nodup hC1.2.1, List.toFinset_card_of_nodup hC2.2.1, hlen1,
          hlen2])
    have hmem_iff : ∀ x, x ∈ L₁ ↔ x ∈ L₂ := fun x ↦ by
      rw [← List.mem_toFinset, hcard_eq, List.mem_toFinset]
    have hedge_iff : ∀ {a b : V}, s(a, b) ∈ cycleEdgeSet L₁ ↔ s(a, b) ∈ cycleEdgeSet L₂ := by
      -- On a 3-cycle, `s(a, b) ∈ cycleEdgeSet L ↔ a ∈ L ∧ b ∈ L ∧ a ≠ b`!
      have h3 : ∀ (L : List V), L.length = 3 → L.Nodup → ∀ a b : V,
          s(a, b) ∈ cycleEdgeSet L ↔ a ∈ L ∧ b ∈ L ∧ a ≠ b := by
        intro L hlen hnd a b
        match L with
        | [x, y, z] =>
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
          constructor
          · rintro ⟨i, hi, heq⟩
            have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
            rcases hi3 with rfl | rfl | rfl <;>
              (rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hnd.1.1, hnd.1.2,
                hnd.2.1, Ne.symm hnd.1.1, Ne.symm hnd.1.2, Ne.symm hnd.2.1])
          · rintro ⟨ha, hb, hab⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact (hab rfl).elim
            · exact ⟨0, by simp, rfl⟩
            · exact ⟨2, by simp, by simp [Sym2.eq_swap]⟩
            · exact ⟨0, by simp, Sym2.eq_swap⟩
            · exact (hab rfl).elim
            · exact ⟨1, by simp, rfl⟩
            · exact ⟨2, by simp, by simp⟩
            · exact ⟨1, by simp, Sym2.eq_swap⟩
            · exact (hab rfl).elim
      intro a b
      rw [h3 L₁ hlen1 hC1.2.1, h3 L₂ hlen2 hC2.2.1, hmem_iff a, hmem_iff b]
    ext z
    simp only [mem_cycleCurve_iff, hedge_iff]
  have hC_eq := hsame_poly (Tri.faceVerts_isCycleList f₁) (Tri.faceVerts_isCycleList f₂)
    (Tri.faceVerts_length f₁) (Tri.faceVerts_length f₂) hsub_verts
  have hdeg : ∀ v : V, ∃ w : V, Tri.M.Adj v w :=
    fun v ↦ exists_adj_of_isVertexConnected_three Tri.isVertexConnected_three v
  have hpart := Tri.D.partition hdeg
  -- Now rule out `(some, some)`, `(none, some)`, and `(some, none)`!
  cases f₁ with
  | some F₁ =>
    cases f₂ with
    | some F₂ =>
      have ⟨hop1, _, _⟩ := convexPoly_eq_jordanRegions Tri.D.planar (Tri.D.faces_cycle F₁.1 F₁.2)
        (Tri.D.faces_convex F₁.1 F₁.2)
      have ⟨hop2, _, _⟩ := convexPoly_eq_jordanRegions Tri.D.planar (Tri.D.faces_cycle F₂.1 F₂.2)
        (Tri.D.faces_convex F₂.1 F₂.2)
      have heq_reg : Tri.faceRegion (some F₁) = Tri.faceRegion (some F₂) := by
        rw [Tri.faceRegion_some, Tri.faceRegion_some, hop1, hop2]
        rw [Tri.faceVerts_some, Tri.faceVerts_some] at hC_eq
        exact congrArg jordanInside hC_eq
      obtain ⟨z, hz⟩ := Tri.nonempty_faceRegion (some F₁)
      exact Set.disjoint_left.mp (Tri.faceRegion_pairwise_disjoint hne) hz (heq_reg ▸ hz)
    | none =>
      have ⟨hop1, hcl1, _⟩ := convexPoly_eq_jordanRegions Tri.D.planar (Tri.D.faces_cycle F₁.1 F₁.2)
        (Tri.D.faces_convex F₁.1 F₁.2)
      have ⟨_, hcl2, _⟩ := convexPoly_eq_jordanRegions Tri.D.planar Tri.D.outer_cycle
        Tri.D.outer_convex
      have heq_cl : polyClosed Tri.D.ν F₁.1 = polyClosed Tri.D.ν Tri.D.outer := by
        rw [Tri.faceVerts_some, Tri.faceVerts_none] at hC_eq
        rw [hcl1, hcl2]; exact congrArg filledHull hC_eq
      -- Since `5 ≤ |V|` and `F₁.1.length = 3`, pick `x ∉ F₁.1`!
      classical
      have hex_out : ∃ x : V, x ∉ F₁.1 := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ F₁.1.toFinset :=
          fun x _ ↦ List.mem_toFinset.mpr (hall x)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, List.toFinset_card_of_nodup (Tri.D.faces_cycle F₁.1 F₁.2).2.1,
          Tri.faces_length F₁.1 F₁.2] at hle
        omega
      obtain ⟨x, hx⟩ := hex_out
      have hx_cl : Tri.D.ν x ∈ polyClosed Tri.D.ν F₁.1 := heq_cl ▸ Tri.D.verts_in_outer x
      have hx_notC : Tri.D.ν x ∉ cycleCurve Tri.D.ν Tri.edgePath F₁.1 := by
        rw [ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff Tri.D.planar
          (isSimpleCycle_of_isCycleList (Tri.D.faces_cycle F₁.1 F₁.2))]
        exact hx
      have hx_op : Tri.D.ν x ∈ polyOpen Tri.D.ν F₁.1 := by
        by_contra hnot
        have : Tri.D.ν x ∈ polyClosed Tri.D.ν F₁.1 \ polyOpen Tri.D.ν F₁.1 := ⟨hx_cl, hnot⟩
        rw [← cycleCurve_eq_polyClosed_sdiff_polyOpen (Tri.D.faces_cycle F₁.1 F₁.2)
          (Tri.D.faces_convex F₁.1 F₁.2)] at this
        exact hx_notC this
      exact hpart.2.2.1 F₁.1 F₁.2 x hx_op
  | none =>
    cases f₂ with
    | none => exact (hne rfl).elim
    | some F₂ =>
      have ⟨_, hcl1, _⟩ := convexPoly_eq_jordanRegions Tri.D.planar Tri.D.outer_cycle
        Tri.D.outer_convex
      have ⟨_, hcl2, _⟩ := convexPoly_eq_jordanRegions Tri.D.planar (Tri.D.faces_cycle F₂.1 F₂.2)
        (Tri.D.faces_convex F₂.1 F₂.2)
      have heq_cl : polyClosed Tri.D.ν F₂.1 = polyClosed Tri.D.ν Tri.D.outer := by
        rw [Tri.faceVerts_none, Tri.faceVerts_some] at hC_eq
        rw [hcl1, hcl2]; exact congrArg filledHull hC_eq.symm
      classical
      have hex_out : ∃ x : V, x ∉ F₂.1 := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ F₂.1.toFinset :=
          fun x _ ↦ List.mem_toFinset.mpr (hall x)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, List.toFinset_card_of_nodup (Tri.D.faces_cycle F₂.1 F₂.2).2.1,
          Tri.faces_length F₂.1 F₂.2] at hle
        omega
      obtain ⟨x, hx⟩ := hex_out
      have hx_cl : Tri.D.ν x ∈ polyClosed Tri.D.ν F₂.1 := heq_cl ▸ Tri.D.verts_in_outer x
      have hx_notC : Tri.D.ν x ∉ cycleCurve Tri.D.ν Tri.edgePath F₂.1 := by
        rw [ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff Tri.D.planar
          (isSimpleCycle_of_isCycleList (Tri.D.faces_cycle F₂.1 F₂.2))]
        exact hx
      have hx_op : Tri.D.ν x ∈ polyOpen Tri.D.ν F₂.1 := by
        by_contra hnot
        have : Tri.D.ν x ∈ polyClosed Tri.D.ν F₂.1 \ polyOpen Tri.D.ν F₂.1 := ⟨hx_cl, hnot⟩
        rw [← cycleCurve_eq_polyClosed_sdiff_polyOpen (Tri.D.faces_cycle F₂.1 F₂.2)
          (Tri.D.faces_convex F₂.1 F₂.2)] at this
        exact hx_notC this
      exact hpart.2.2.1 F₂.1 F₂.2 x hx_op

/-- The dual cotree graph `T*` on `Tri.Face`: two distinct faces are adjacent iff they share a
non-tree edge `s(u, v) ∈ E(Tri.M) \ E(T.tree)`. -/
def dualCotree (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) : SimpleGraph Tri.Face where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ u v : V,
    Tri.M.Adj u v ∧ ¬ T.tree.Adj u v ∧ Tri.edgeOnFace f₁ u v ∧ Tri.edgeOnFace f₂ u v
  symm := ⟨fun _ _ ⟨hne, u, v, hM, hnT, h1, h2⟩ ↦ ⟨hne.symm, u, v, hM, hnT, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Every face has degree at most `3` in `dualCotree Tri T`. -/
lemma dualCotree_degree_le_three [Finite V] (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) (f : Tri.Face) :
    let _ := Classical.decRel (dualCotree Tri T).Adj
    ((dualCotree Tri T).neighborFinset f).card ≤ 3 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let E_f : Finset (Sym2 V) := Finset.univ.filter fun e ↦ e ∈ cycleEdgeSet (Tri.faceVerts f)
  have hEf : E_f.card ≤ 3 := Tri.card_edges_on_face_le_three f
  -- Map each neighbor `g` of `f` to a shared edge `e ∈ E_f` (injective since each edge has ≤ 2
  -- faces)
  have hex_e : ∀ g ∈ (dualCotree Tri T).neighborFinset f,
      ∃ e ∈ E_f, ∀ u v, e = s(u, v) →
        Tri.M.Adj u v ∧ Tri.edgeOnFace f u v ∧ Tri.edgeOnFace g u v := by
    intro g hg
    rw [SimpleGraph.mem_neighborFinset] at hg
    rcases hg with ⟨_, u, v, hM, _, h1, h2⟩
    refine ⟨s(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp h1⟩, fun a b heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hM, h1, h2⟩
    · exact ⟨hM.symm, (Tri.edgeOnFace_symm).mp h1, (Tri.edgeOnFace_symm).mp h2⟩
  have : Nonempty V := by
    obtain ⟨a, _⟩ := List.exists_mem_of_ne_nil (Tri.faceVerts f)
      (by intro h0; have := Tri.faceVerts_length f; rw [h0] at this; simp at this)
    exact ⟨a⟩
  let φ : Tri.Face → Sym2 V := fun g ↦
    if hg : g ∈ (dualCotree Tri T).neighborFinset f then (hex_e g hg).choose
    else s(Classical.arbitrary V, Classical.arbitrary V)
  have hinj : Set.InjOn φ ((dualCotree Tri T).neighborFinset f) := by
    intro g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_coe] at hg₁ hg₂
    have hspec1 := (hex_e g₁ hg₁).choose_spec
    have hspec2 := (hex_e g₂ hg₂).choose_spec
    have he12 : (hex_e g₁ hg₁).choose = (hex_e g₂ hg₂).choose := by
      simp only [φ, hg₁, hg₂, ↓reduceDIte] at heq
      exact heq
    let e := (hex_e g₁ hg₁).choose
    obtain ⟨u, v, huv_eq⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) e
    have ⟨hM, hf1, hg1⟩ := hspec1.2 u v huv_eq
    have ⟨_, _, hg2⟩ := hspec2.2 u v (he12.symm.trans huv_eq)
    obtain ⟨a, b, hab, hiff⟩ := Tri.edge_incident_two_faces hM
    have hf_ne1 : f ≠ g₁ := ((SimpleGraph.mem_neighborFinset ..).mp hg₁).1
    have hf_ne2 : f ≠ g₂ := ((SimpleGraph.mem_neighborFinset ..).mp hg₂).1
    rcases (hiff f).mp hf1 with rfl | rfl <;>
      rcases (hiff g₁).mp hg1 with rfl | rfl <;>
      rcases (hiff g₂).mp hg2 with rfl | rfl <;> first | rfl | contradiction
  calc ((dualCotree Tri T).neighborFinset f).card
      = (((dualCotree Tri T).neighborFinset f).image φ).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ E_f.card := Finset.card_le_card fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨g, hg, rfl⟩
        simp only [φ, hg, ↓reduceDIte]
        exact (hex_e g hg).choose_spec.1
    _ ≤ 3 := hEf

/-- Walking in `dualCotree Tri T` without crossing edge `s(u, v)` stays on the same side of
`fundamentalCycle Tri T huv hnT`. -/
lemma dualCotree_walk_same_side [Finite V]
    (Tri : PlanarTriangulation G.toSimpleGraphInclusive) (T : DipathSpanningTree G)
    {u v : V} (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v)
    {f_u f_v : Tri.Face} (hfu : Tri.edgeOnFace f_u u v) (hfv : Tri.edgeOnFace f_v u v)
    (hfne : f_u ≠ f_v)
    {a b : Tri.Face} (p : ((dualCotree Tri T).deleteEdges {s(f_u, f_v)}).Walk a b) :
    a ∈ facesIn Tri (fundamentalCycle Tri T huv hnT) ↔
      b ∈ facesIn Tri (fundamentalCycle Tri T huv hnT) := by
  set C := fundamentalCycle Tri T huv hnT
  have hC := fundamentalCycle_isSimpleCycle Tri T huv hnT
  induction p with
  | nil => rfl
  | @cons x y z hxy _ ih =>
    rcases (deleteEdges_adj).mp hxy with ⟨⟨hxy_ne, a', b', hM, hnT', hx, hy⟩, hne_edge⟩
    have hnot_C : s(a', b') ∉ cycleEdgeSet C := by
      rw [cycleEdgeSet_fundamentalCycle]
      rintro (heq | hedge)
      · -- `s(a', b') = s(u, v)` forces `{x, y} = {f_u, f_v}`!
        have hx' : Tri.edgeOnFace x u v := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hx
          · exact (Tri.edgeOnFace_symm).mp hx
        have hy' : Tri.edgeOnFace y u v := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy
          · exact (Tri.edgeOnFace_symm).mp hy
        obtain ⟨g₁, g₂, _, hiff⟩ := Tri.edge_incident_two_faces huv
        have hpair : s(x, y) = s(f_u, f_v) := by
          rcases (hiff f_u).mp hfu with rfl | rfl <;>
            rcases (hiff f_v).mp hfv with rfl | rfl <;>
            rcases (hiff x).mp hx' with rfl | rfl <;>
            rcases (hiff y).mp hy' with rfl | rfl <;>
            first | rfl | exact Sym2.eq_swap | contradiction
        exact hne_edge (Set.mem_singleton_iff.mpr hpair)
      · -- `s(a', b') ∈ (treePath T u v).edges ⟹ T.tree.Adj a' b'`, contradicting `hnT'`!
        exact hnT' ((treePath T u v).1.adj_of_mem_edges hedge)
    exact (edge_same_side_of_notMem_cycleEdgeSet Tri hC hM hnot_C hx hy).trans ih

/-- The dual cotree `dualCotree Tri T` is acyclic! -/
theorem dualCotree_isAcyclic [Finite V]
    (Tri : PlanarTriangulation G.toSimpleGraphInclusive) (T : DipathSpanningTree G) :
    (dualCotree Tri T).IsAcyclic := by
  intro f c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ f₂ _ h12 q =>
    rcases h12 with ⟨hfne, u, v, huv, hnT, hf1, hf2⟩
    have hnot_mem : s(f, f₂) ∉ q.edges := by
      have hnd : (s(f, f₂) :: q.edges).Nodup := hc.edges_nodup
      exact (List.nodup_cons.mp hnd).1
    -- Lift `q` into `(dualCotree Tri T).deleteEdges {s(f, f₂)}`
    have hq_del : ((dualCotree Tri T).deleteEdges {s(f, f₂)}).Reachable f₂ f := by
      refine ⟨q.toDeleteEdges {s(f, f₂)} (by
        intro e he hmem
        exact hnot_mem (Set.mem_singleton_iff.mp hmem ▸ he))⟩
    obtain ⟨q'⟩ := hq_del
    have hsame := dualCotree_walk_same_side Tri T huv hnT hf1 hf2 hfne q'
    have hC := fundamentalCycle_isSimpleCycle Tri T huv hnT
    have huvC : s(u, v) ∈ cycleEdgeSet (fundamentalCycle Tri T huv hnT) := by
      rw [cycleEdgeSet_fundamentalCycle]; exact Set.mem_insert _ _
    rcases edge_opposite_sides_of_mem_cycleEdgeSet Tri hC huv huvC hfne hf1 hf2 with
      ⟨h1i, h2o⟩ | ⟨h1o, h2i⟩
    · exact Set.disjoint_left.mp (disjoint_facesIn_facesOut Tri _) (hsame.mpr h1i) h2o
    · exact Set.disjoint_left.mp (disjoint_facesIn_facesOut Tri _) (hsame.mp h2i) h1o

/-- Helper: an acyclic finite graph `H` on `W` with `|W| ≤ |E(H)| + 1` is a tree. -/
private lemma isTree_of_isAcyclic_of_card_le_edges {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hacyc : H.IsAcyclic) (hne : Nonempty W) (hcard : Fintype.card W ≤ H.edgeSet.ncard + 1) :
    H.IsTree := by
  have hle : H.edgeSet.ncard + 1 ≤ Nat.card W := hacyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card] at hle
  exact (SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card).mpr
    ⟨hacyc, by rw [Nat.card_eq_fintype_card]; omega⟩

/-- The dual cotree `dualCotree Tri T` is a tree! -/
theorem dualCotree_isTree [Fintype V] (hcard5 : 5 ≤ Fintype.card V)
    (Tri : PlanarTriangulation G.toSimpleGraphInclusive) (T : DipathSpanningTree G) :
    (dualCotree Tri T).IsTree := by
  classical
  have hacyc := dualCotree_isAcyclic Tri T
  -- Count `|(dualCotree Tri T).edgeSet| = |E(Tri.M) \ E(T.tree)|`!
  let nonTreeEdges : Set (Sym2 V) := Tri.M.edgeSet \ T.tree.edgeSet
  -- Map each non-tree edge `e` to its unordered pair of incident faces `s(f₁, f₂)`!
  have hex_pair : ∀ e ∈ nonTreeEdges, ∃ p : Sym2 Tri.Face, p ∈ (dualCotree Tri T).edgeSet ∧
      ∀ u v, e = s(u, v) → ∀ f₁ f₂, p = s(f₁, f₂) →
        f₁ ≠ f₂ ∧ Tri.edgeOnFace f₁ u v ∧ Tri.edgeOnFace f₂ u v := by
    intro e he
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) e
    have huv : Tri.M.Adj u v := he.1
    have hnT : ¬ T.tree.Adj u v := he.2
    obtain ⟨f₁, f₂, hfne, hiff⟩ := Tri.edge_incident_two_faces huv
    have hf1 : Tri.edgeOnFace f₁ u v := (hiff f₁).mpr (Or.inl rfl)
    have hf2 : Tri.edgeOnFace f₂ u v := (hiff f₂).mpr (Or.inr rfl)
    refine ⟨s(f₁, f₂), ⟨hfne, u, v, huv, hnT, hf1, hf2⟩, fun a b heq g₁ g₂ hpeq ↦ ?_⟩
    have h1' : Tri.edgeOnFace f₁ a b := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hf1
      · exact (Tri.edgeOnFace_symm).mp hf1
    have h2' : Tri.edgeOnFace f₂ a b := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hf2
      · exact (Tri.edgeOnFace_symm).mp hf2
    rcases Sym2.eq_iff.mp hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hfne, h1', h2'⟩
    · exact ⟨hfne.symm, h2', h1'⟩
  let φ : nonTreeEdges → (dualCotree Tri T).edgeSet :=
    fun e ↦ ⟨(hex_pair e.1 e.2).choose, (hex_pair e.1 e.2).choose_spec.1⟩
  have hφ_inj : Injective φ := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    apply Subtype.ext
    have hp : (hex_pair e₁ he₁).choose = (hex_pair e₂ he₂).choose := congrArg Subtype.val hEq
    obtain ⟨u₁, v₁, rfl⟩ : ∃ u v, e₁ = s(u, v) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) e₁
    obtain ⟨u₂, v₂, rfl⟩ : ∃ u v, e₂ = s(u, v) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) e₂
    let p := (hex_pair s(u₁, v₁) he₁).choose
    obtain ⟨f₁, f₂, hp_eq⟩ : ∃ a b, p = s(a, b) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) p
    have ⟨hfne, h1a, h1b⟩ := (hex_pair s(u₁, v₁) he₁).choose_spec.2 u₁ v₁ rfl f₁ f₂ hp_eq
    have ⟨_, h2a, h2b⟩ :=
      (hex_pair s(u₂, v₂) he₂).choose_spec.2 u₂ v₂ rfl f₁ f₂ (hp.symm.trans hp_eq)
    exact edge_unique_of_two_faces hcard5 Tri hfne h1a h1b h2a h2b
  have hle_edges : nonTreeEdges.ncard ≤ (dualCotree Tri T).edgeSet.ncard := by
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_le_card_of_injective φ hφ_inj
  have hT_sub : T.tree.edgeSet ⊆ Tri.M.edgeSet :=
    SimpleGraph.edgeSet_mono (tree_le_triangulation Tri T)
  have hnonTree_card : nonTreeEdges.ncard + T.tree.edgeSet.ncard = Tri.M.edgeSet.ncard := by
    rw [Set.ncard_sdiff hT_sub (Set.toFinite _)]
    have hle := Set.ncard_le_ncard hT_sub (Set.toFinite _)
    omega
  have hT_card : T.tree.edgeSet.ncard + 1 = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using T.isTree.ncard_edgeSet_add_one
  have hEuler : Fintype.card V + Fintype.card Tri.Face = Tri.M.edgeSet.ncard + 2 :=
    Tri.euler_card_face
  exact isTree_of_isAcyclic_of_card_le_edges hacyc ⟨none⟩ (by omega)

/-- Abstract weighted centroid-edge lemma on any finite tree of maximum degree `≤ 3`:
for any subset `S` of vertices with `2 ≤ S.card`, there exists an edge `u — v` of the tree such
that both components after deleting `s(u, v)` contain at most `(2 * S.card + 1) / 3` vertices of
`S`. -/
theorem exists_balanced_edge_of_isTree_deg_le_three {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hTree : H.IsTree)
    (hdeg : ∀ x : W, let _ := Classical.decRel H.Adj; (H.neighborFinset x).card ≤ 3)
    (S : Finset W) (hS2 : 2 ≤ S.card) :
    ∃ u v : W, H.Adj u v ∧
      (let _ := Classical.decPred (fun w ↦ (H.deleteEdges {s(u, v)}).Reachable w u);
        (S.filter fun w ↦ (H.deleteEdges {s(u, v)}).Reachable w u).card ≤ (2 * S.card + 1) / 3) ∧
      (let _ := Classical.decPred (fun w ↦ (H.deleteEdges {s(u, v)}).Reachable w v);
        (S.filter fun w ↦ (H.deleteEdges {s(u, v)}).Reachable w v).card ≤
          (2 * S.card + 1) / 3) := by
  classical
  -- Side of `v` when edge `s(u, v)` is deleted: `{w | (H \ {s(u, v)}).Reachable w v}`
  let side : W → W → Finset W := fun u v ↦
    Finset.univ.filter fun w ↦ (H.deleteEdges {s(u, v)}).Reachable w v
  let wt : W → W → ℕ := fun u v ↦ (S ∩ side u v).card
  -- For any edge `H.Adj u v`, `side v u` and `side u v` partition `Finset.univ`!
  have hside_part : ∀ {u v : W}, H.Adj u v →
      Disjoint (side v u) (side u v) ∧ side v u ∪ side u v = Finset.univ := by
    intro u v huv
    have hbr : H.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic huv
    have hnr : ¬ (H.deleteEdges {s(u, v)}).Reachable u v :=
      (SimpleGraph.isBridge_iff).mp hbr
    constructor
    · rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      have hsw : s(v, u) = s(u, v) := Sym2.eq_swap
      rw [hsw] at hw1
      exact hnr (hw1.2.symm.trans hw2.2)
    · ext w
      simp only [Finset.mem_union, side, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨p, hp, _⟩ := hTree.existsUnique_path w u
      by_cases hmem : s(u, v) ∈ p.edges
      · right
        -- Walk from `w` to `v` via `p.takeUntil v` avoids `s(u, v)` (since `u` is only at the end!)
        have hv_supp : v ∈ p.support := p.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hmem)
        let q := p.takeUntil v hv_supp
        have hq_path : q.IsPath := hp.takeUntil hv_supp
        have hu_not_q : u ∉ q.support := by
          intro huq
          have hv_ne_u : v ≠ u := huv.ne.symm
          have hlast_q : q.support.getLast (Walk.support_ne_nil q) = v := Walk.getLast_support q
          -- `p = q.append (p.dropUntil v hv_supp)`; `u` is the endpoint of `p`, and
          -- `p.support.Nodup`!
          have hspec := p.take_spec hv_supp
          have hdrop_ne : (p.dropUntil v hv_supp).length ≠ 0 := by
            intro h0
            have := Walk.eq_of_length_eq_zero h0
            exact hv_ne_u this
          -- Since `u` is in `q.support` and `u` is the last element of `p.dropUntil v`, `p.support`
          -- would contain `u` twice!
          have hsupp_app : p.support = q.support ++ (p.dropUntil v hv_supp).support.tail := by
            rw [← Walk.support_append, hspec]
          have hu_tail : u ∈ (p.dropUntil v hv_supp).support.tail := by
            cases hdr : (p.dropUntil v hv_supp) with
            | nil => simp [hdr] at hdrop_ne
            | cons _ r =>
              simp only [Walk.support_cons, List.tail_cons]
              exact Walk.end_mem_support r
          have hnd := hp.support_nodup
          rw [hsupp_app, List.nodup_append] at hnd
          exact hnd.2.2 u huq u hu_tail rfl
        refine ⟨q.toDeleteEdges {s(u, v)} fun e he hsing ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hsing] at he
        exact hu_not_q (q.fst_mem_support_of_mem_edges he)
      · left
        rw [Sym2.eq_swap]
        refine ⟨p.toDeleteEdges {s(u, v)} fun e he hsing ↦ ?_⟩
        exact hmem (Set.mem_singleton_iff.mp hsing ▸ he)
  have hwt_sum_pair : ∀ {u v : W}, H.Adj u v → wt u v + wt v u = S.card := by
    intro u v huv
    obtain ⟨hdisj, hunion⟩ := hside_part huv
    dsimp only [wt]
    rw [← Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right).symm,
      ← Finset.inter_union_distrib_left, Finset.union_comm, hunion, Finset.inter_univ]
  -- For any vertex `x`, `{side x y | y ∈ N(x)}` partitions `Finset.univ.erase x`!
  have hside_neighbors_part : ∀ (x : W),
      (∀ y₁ ∈ H.neighborFinset x, ∀ y₂ ∈ H.neighborFinset x, y₁ ≠ y₂ →
        Disjoint (side x y₁) (side x y₂)) ∧
      (∀ y ∈ H.neighborFinset x, x ∉ side x y) ∧
      (∀ w : W, w ≠ x → ∃ y ∈ H.neighborFinset x, w ∈ side x y) := by
    intro x
    refine ⟨?_, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hne
      rw [SimpleGraph.mem_neighborFinset] at hy₁ hy₂
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      obtain ⟨p1⟩ := hw1.2
      obtain ⟨p2⟩ := hw2.2
      -- Lift `p1, p2` to `H`, form two paths from `x` to `w` starting with `y₁` and `y₂`!
      have hx_not1 : x ∉ (p1.map (Hom.ofLE (deleteEdges_le _))).support := by
        intro hx
        rw [Walk.support_map] at hx; simp only [Hom.ofLE_apply, List.mem_map, exists_eq_right] at hx
        have hreach := (p1.takeUntil x hx).reachable
        have hbr :=
          (SimpleGraph.isBridge_iff).mp (isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic hy₁)
        exact hbr (hreach.symm.trans hw1.2)
      have hx_not2 : x ∉ (p2.map (Hom.ofLE (deleteEdges_le _))).support := by
        intro hx
        rw [Walk.support_map] at hx; simp only [Hom.ofLE_apply, List.mem_map, exists_eq_right] at hx
        have hreach := (p2.takeUntil x hx).reachable
        have hbr :=
          (SimpleGraph.isBridge_iff).mp (isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic hy₂)
        exact hbr (hreach.symm.trans hw2.2)
      let q1 := (p1.map (Hom.ofLE (deleteEdges_le _))).reverse.toPath
      let q2 := (p2.map (Hom.ofLE (deleteEdges_le _))).reverse.toPath
      have hx_not_q1 : x ∉ q1.1.support := fun hx ↦ by
        have h1 := Walk.support_toPath_subset_support _ hx
        rw [Walk.support_reverse, List.mem_reverse] at h1
        exact hx_not1 h1
      have hx_not_q2 : x ∉ q2.1.support := fun hx ↦ by
        have h2 := Walk.support_toPath_subset_support _ hx
        rw [Walk.support_reverse, List.mem_reverse] at h2
        exact hx_not2 h2
      have hpath1 : (Walk.cons hy₁ q1.1).IsPath := Walk.IsPath.cons q1.2 hx_not_q1
      have hpath2 : (Walk.cons hy₂ q2.1).IsPath := Walk.IsPath.cons q2.2 hx_not_q2
      have heq := (hTree.existsUnique_path x w).unique hpath1 hpath2
      have hsnd := congrArg Walk.snd heq
      exact hne (by simpa [Walk.snd] using hsnd)
    · intro y hy hx
      rw [SimpleGraph.mem_neighborFinset] at hy
      rw [Finset.mem_filter] at hx
      exact
        (SimpleGraph.isBridge_iff).mp (isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic hy) hx.2
    · intro w hwx
      obtain ⟨p, hp, _⟩ := hTree.existsUnique_path x w
      cases p with
      | nil => exact (hwx rfl).elim
      | @cons _ y _ hxy q =>
        refine ⟨y, (SimpleGraph.mem_neighborFinset ..).mpr hxy, Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, ?_⟩⟩
        have hnot_e : s(x, y) ∉ q.edges := by
          have hnd : (s(x, y) :: q.edges).Nodup := hp.edges_nodup
          exact (List.nodup_cons.mp hnd).1
        exact ⟨(q.toDeleteEdges {s(x,
          y)} fun e he hs ↦ hnot_e (Set.mem_singleton_iff.mp hs ▸ he)).reverse⟩
  -- For any edge `x — y`, `side y z ⊂ side x y` for every `z ∈ (N(y)).erase x`, and their disjoint
  -- union is `(side x y).erase y`!
  have hside_child : ∀ {x y z : W}, H.Adj x y → H.Adj y z → z ≠ x →
      side y z ⊆ (side x y).erase y := by
    intro x y z hxy hyz hzx w hw
    have hnot_y : w ≠ y :=
      fun h ↦ (hside_neighbors_part y).2.1 z ((SimpleGraph.mem_neighborFinset ..).mpr hyz) (h ▸ hw)
    refine Finset.mem_erase.mpr ⟨hnot_y, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
    obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
    -- `p` is a walk from `w` to `z` avoiding `s(y, z)`; also `s(x, y) ∉ p.edges` (else `y` on `p`)!
    have hq_path := p.toPath
    have hy_not : y ∉ hq_path.1.support := by
      intro hy
      have hreach := (hq_path.1.dropUntil y hy).reachable
      exact (SimpleGraph.isBridge_iff).mp
        (isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic hyz) hreach
    have hw_to_z : (H.deleteEdges {s(x, y)}).Reachable w z := by
      refine ⟨(hq_path.1.map (Hom.ofLE (deleteEdges_le _))).toDeleteEdges {s(x,
        y)} fun e he hs ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hs] at he
      have hy_supp : y ∈ (hq_path.1.map (Hom.ofLE (deleteEdges_le _))).support :=
        Walk.snd_mem_support_of_mem_edges _ he
      rw [Walk.support_map] at hy_supp
      exact hy_not (by simpa using hy_supp)
    have hzy_del : (H.deleteEdges {s(x, y)}).Adj z y := by
      refine (deleteEdges_adj).mpr ⟨hyz.symm, fun hs ↦ ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hs) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hzx h1
      · exact hxy.ne.symm h2
    exact hw_to_z.trans hzy_del.reachable
  have hwt_children_sum : ∀ {x y : W}, H.Adj x y →
      ∑ z ∈ (H.neighborFinset y).erase x, wt y z + (if y ∈ S then 1 else 0) = wt x y := by
    intro x y hxy
    have hpart_y := hside_neighbors_part y
    have hdisj_sub : Set.PairwiseDisjoint (((H.neighborFinset y).erase x) : Set W)
        (fun z ↦ S ∩ side y z) := by
      intro z₁ hz₁ z₂ hz₂ hne
      exact (hpart_y.1 z₁ (Finset.mem_of_mem_erase hz₁) z₂ (Finset.mem_of_mem_erase hz₂) hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hunion_eq : ((H.neighborFinset y).erase x).biUnion (fun z ↦ S ∩ side y z) =
        (S ∩ side x y).erase y := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter]
      constructor
      · rintro ⟨z, ⟨hzx, hzy⟩, hwS, hwz⟩
        have hsub := hside_child hxy ((SimpleGraph.mem_neighborFinset ..).mp hzy) hzx hwz
        rw [Finset.mem_erase] at hsub
        exact ⟨hsub.1, hwS, hsub.2⟩
      · rintro ⟨hwy, hwS, hwx⟩
        obtain ⟨z, hzy, hwz⟩ := hpart_y.2.2 w hwy
        have hzx : z ≠ x := by
          intro rfl
          -- `w ∈ side y x` AND `w ∈ side x y`, impossible by `hside_part hxy`!
          exact Finset.disjoint_left.mp (hside_part hxy).1 hwz hwx
        exact ⟨z, ⟨hzx, hzy⟩, hwS, hwz⟩
    have hsum_eq : ∑ z ∈ (H.neighborFinset y).erase x, wt y z = ((S ∩ side x y).erase y).card := by
      rw [← hunion_eq, Finset.card_biUnion hdisj_sub]
    rw [hsum_eq]
    have hy_in_side : y ∈ side x y := Finset.mem_filter.mpr ⟨Finset.mem_univ y, Reachable.refl y⟩
    by_cases hyS : y ∈ S
    · have hy_inter : y ∈ S ∩ side x y := Finset.mem_inter.mpr ⟨hyS, hy_in_side⟩
      simp only [hyS, ↓reduceIte]
      exact Finset.card_erase_add_one hy_inter
    · have hy_not : y ∉ S ∩ side x y := fun h ↦ hyS (Finset.mem_inter.mp h).1
      simp only [hyS, ↓reduceIte, add_zero, Finset.erase_eq_of_notMem hy_not]
      rfl
  -- Define threshold `B := (2 * S.card + 1) / 3` and heavy directed edges `wt x y > B`
  let B : ℕ := (2 * S.card + 1) / 3
  let heavy : Finset (W × W) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ H.Adj p.1 p.2 ∧ B < wt p.1 p.2
  by_cases hheavy : heavy.Nonempty
  · -- Pick heavy directed edge `(x, y)` minimizing `(side x y).card`!
    obtain ⟨⟨x, y⟩, hxy_mem, hxy_min⟩ :=
      Finset.exists_min_image heavy (fun p ↦ (side p.1 p.2).card) hheavy
    have ⟨hxy_adj, hxy_gt⟩ := (Finset.mem_filter.mp hxy_mem).2
    dsimp only at hxy_adj hxy_gt hxy_min
    let N' := (H.neighborFinset y).erase x
    have hx_in_Ny : x ∈ H.neighborFinset y := (SimpleGraph.mem_neighborFinset ..).mpr hxy_adj.symm
    have hN'_le2 : N'.card ≤ 2 := by
      have h3 := hdeg y
      have h1 := Finset.card_erase_add_one hx_in_Ny
      dsimp only [N']
      omega
    -- Every `z ∈ N'` is NOT heavy (since `(side y z).card < (side x y).card`)!
    have hN'_leB : ∀ z ∈ N', wt y z ≤ B := by
      intro z hz
      by_contra hgt
      push Not at hgt
      have hzx : z ≠ x := Finset.ne_of_mem_erase hz
      have hyz : H.Adj y z := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase hz)
      have hz_heavy : (y, z) ∈ heavy :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hyz,
          hgt⟩
      have hsub := hside_child hxy_adj hyz hzx
      have hy_in : y ∈ side x y := Finset.mem_filter.mpr ⟨Finset.mem_univ y, Reachable.refl y⟩
      have hlt : (side y z).card < (side x y).card :=
        lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hy_in)
      have hmin := hxy_min (y, z) hz_heavy
      dsimp only at hmin
      omega
    have hsum_geB : B ≤ ∑ z ∈ N', wt y z := by
      have hsum := hwt_children_sum hxy_adj
      dsimp only [N']
      split_ifs at hsum <;> omega
    have hN'_ne : N'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum_geB
      have : 1 ≤ B := by dsimp only [B]; omega
      omega
    obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_max_image N' (fun w ↦ wt y w) hN'_ne
    have hsum_le : ∑ w ∈ N', wt y w ≤ N'.card * wt y z := by
      calc ∑ w ∈ N', wt y w ≤ ∑ _w ∈ N', wt y z := Finset.sum_le_sum fun w hw ↦ hz_max w hw
        _ = N'.card * wt y z := by rw [Finset.sum_const, smul_eq_mul]
    have h2wt : B ≤ 2 * wt y z := by
      have : N'.card * wt y z ≤ 2 * wt y z := Nat.mul_le_mul_right _ hN'_le2
      omega
    have hyz : H.Adj y z := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase hz_mem)
    have hwt_yz_le : wt y z ≤ B := hN'_leB z hz_mem
    have hwt_zy_le : wt z y ≤ B := by
      have hsum2 := hwt_sum_pair hyz
      dsimp only [B] at h2wt ⊢
      omega
    refine ⟨y, z, hyz, ?_, ?_⟩
    · convert hwt_zy_le using 2; ext w; simp [side, Sym2.eq_swap]
    · convert hwt_yz_le using 2; ext w; simp [side]
  · -- No heavy edge exists: pick ANY edge `u — v` of `H` (exists since `2 ≤ S.card ≤ |W|`)!
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨p, _, _⟩ := hTree.existsUnique_path a b
    cases p with
    | nil => exact (hab rfl).elim
    | @cons _ v _ hav _ =>
      have hnot1 : (a, v) ∉ heavy := fun h ↦ hheavy ⟨_, h⟩
      have hnot2 : (v, a) ∉ heavy := fun h ↦ hheavy ⟨_, h⟩
      have h1 : wt a v ≤ B := by
        by_contra hgt; push Not at hgt
        exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, hav, hgt⟩)
      have h2 : wt v a ≤ B := by
        by_contra hgt; push Not at hgt
        exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, hav.symm, hgt⟩)
      refine ⟨a, v, hav, ?_, ?_⟩
      · convert h2 using 2; ext w; simp [side, Sym2.eq_swap]
      · convert h1 using 2; ext w; simp [side]

/-- **Balanced Fundamental Cycle Separator Theorem (Miller 1986 / Section 2)**:
for any subset `S ⊆ Tri.Face` with `2 ≤ S.card`, there is a non-tree triangulation edge
`s(u, v) ∈ E(Tri.M) \ E(T.tree)` whose fundamental cycle `C` splits `S` into `facesIn Tri C` and
`facesOut Tri C`, each containing at most `(2 * S.card + 1) / 3` faces of `S`. -/
theorem exists_balanced_fundamentalCycle [Fintype V] (hcard5 : 5 ≤ Fintype.card V)
    (Tri : PlanarTriangulation G.toSimpleGraphInclusive) (T : DipathSpanningTree G)
    (S : Finset Tri.Face) (hS2 : 2 ≤ S.card) :
    ∃ (u v : V) (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v),
      let C := fundamentalCycle Tri T huv hnT
      let _ := Classical.decPred (· ∈ facesIn Tri C)
      let _ := Classical.decPred (· ∈ facesOut Tri C)
      (S.filter (· ∈ facesIn Tri C)).card ≤ (2 * S.card + 1) / 3 ∧
      (S.filter (· ∈ facesOut Tri C)).card ≤ (2 * S.card + 1) / 3 := by
  classical
  have hTree := dualCotree_isTree hcard5 Tri T
  have hdeg := dualCotree_degree_le_three Tri T
  obtain ⟨f₁, f₂, hadj, hcard1, hcard2⟩ :=
    exists_balanced_edge_of_isTree_deg_le_three hTree hdeg S hS2
  rcases hadj with ⟨hfne, u, v, huv, hnT, hf1, hf2⟩
  refine ⟨u, v, huv, hnT, ?_⟩
  set C := fundamentalCycle Tri T huv hnT
  have hC := fundamentalCycle_isSimpleCycle Tri T huv hnT
  have huvC : s(u, v) ∈ cycleEdgeSet C := by
    rw [cycleEdgeSet_fundamentalCycle]; exact Set.mem_insert _ _
  -- Every face reachable from `f₁` in `T* \ {s(f₁, f₂)}` is on the same side of `C` as `f₁`!
  have hside1 : ∀ f : Tri.Face,
      ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable f f₁ →
      (f ∈ facesIn Tri C ↔ f₁ ∈ facesIn Tri C) := fun f ⟨p⟩ ↦
    dualCotree_walk_same_side Tri T huv hnT hf1 hf2 hfne p
  have hside2 : ∀ f : Tri.Face,
      ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable f f₂ →
      (f ∈ facesIn Tri C ↔ f₂ ∈ facesIn Tri C) := fun f ⟨p⟩ ↦ by
    have hsym : s(f₁, f₂) = s(f₂, f₁) := Sym2.eq_swap
    exact dualCotree_walk_same_side Tri T huv hnT hf2 hf1 hfne.symm (hsym ▸ p)
  have hcover : ∀ f : Tri.Face,
      ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable f f₁ ∨
      ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable f f₂ := by
    intro f
    obtain ⟨p, hp, _⟩ := hTree.existsUnique_path f f₁
    by_cases hmem : s(f₁, f₂) ∈ p.edges
    · right
      have hf2_supp : f₂ ∈ p.support := p.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hmem)
      let q := p.takeUntil f₂ hf2_supp
      have hf1_not_q : f₁ ∉ q.support := by
        intro hf1q
        have hdrop_ne : (p.dropUntil f₂ hf2_supp).length ≠ 0 := fun h0 ↦
          hfne.symm (Walk.eq_of_length_eq_zero h0)
        have hsupp_app : p.support = q.support ++ (p.dropUntil f₂ hf2_supp).support.tail := by
          rw [← Walk.support_append, p.take_spec hf2_supp]
        have hf1_tail : f₁ ∈ (p.dropUntil f₂ hf2_supp).support.tail := by
          cases hdr : (p.dropUntil f₂ hf2_supp) with
          | nil => simp [hdr] at hdrop_ne
          | cons _ r => simp only [Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support r
        have hnd := hp.support_nodup
        rw [hsupp_app, List.nodup_append] at hnd
        exact hnd.2.2 f₁ hf1q f₁ hf1_tail rfl
      exact ⟨q.toDeleteEdges {s(f₁, f₂)} fun e he hs ↦
        hf1_not_q (q.fst_mem_support_of_mem_edges (Set.mem_singleton_iff.mp hs ▸ he))⟩
    · left
      exact ⟨p.toDeleteEdges {s(f₁, f₂)} fun e he hs ↦ hmem (Set.mem_singleton_iff.mp hs ▸ he)⟩
  rcases edge_opposite_sides_of_mem_cycleEdgeSet Tri hC huv huvC hfne hf1 hf2 with
    ⟨h1i, h2o⟩ | ⟨h1o, h2i⟩
  · have h2ni : f₂ ∉ facesIn Tri C := (not_mem_facesIn_iff_mem_facesOut Tri hC f₂).mpr h2o
    have hin_eq : (S.filter (· ∈ facesIn Tri C)) =
        (S.filter fun w ↦ ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable w f₁) := by
      ext f
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rcases hcover f with hr1 | hr2
      · exact iff_of_true ((hside1 f hr1).mpr h1i) hr1
      · have hnr1 : ¬ ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable f f₁ := fun hr1 ↦
          (SimpleGraph.isBridge_iff).mp (isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic
            ⟨hfne, u, v, huv, hnT, hf1, hf2⟩) (hr1.symm.trans hr2)
        exact iff_of_false (fun h ↦ h2ni ((hside2 f hr2).mp h)) hnr1
    have hout_eq : (S.filter (· ∈ facesOut Tri C)) =
        (S.filter fun w ↦ ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable w f₂) := by
      ext f
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [← not_mem_facesIn_iff_mem_facesOut Tri hC f]
      rcases hcover f with hr1 | hr2
      · have hnr2 : ¬ ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable f f₂ := fun hr2 ↦
          (SimpleGraph.isBridge_iff).mp (isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic
            ⟨hfne, u, v, huv, hnT, hf1, hf2⟩) (hr1.symm.trans hr2)
        exact iff_of_false (not_not.mpr ((hside1 f hr1).mpr h1i)) hnr2
      · exact iff_of_true (fun h ↦ h2ni ((hside2 f hr2).mp h)) hr2
    dsimp only
    rw [hin_eq, hout_eq]
    exact ⟨by convert hcard1, by convert hcard2⟩
  · have h1ni : f₁ ∉ facesIn Tri C := (not_mem_facesIn_iff_mem_facesOut Tri hC f₁).mpr h1o
    have hin_eq : (S.filter (· ∈ facesIn Tri C)) =
        (S.filter fun w ↦ ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable w f₂) := by
      ext f
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rcases hcover f with hr1 | hr2
      · have hnr2 : ¬ ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable f f₂ := fun hr2 ↦
          (SimpleGraph.isBridge_iff).mp (isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic
            ⟨hfne, u, v, huv, hnT, hf1, hf2⟩) (hr1.symm.trans hr2)
        exact iff_of_false (fun h ↦ h1ni ((hside1 f hr1).mp h)) hnr2
      · exact iff_of_true ((hside2 f hr2).mpr h2i) hr2
    have hout_eq : (S.filter (· ∈ facesOut Tri C)) =
        (S.filter fun w ↦ ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable w f₁) := by
      ext f
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [← not_mem_facesIn_iff_mem_facesOut Tri hC f]
      rcases hcover f with hr1 | hr2
      · exact iff_of_true (fun h ↦ h1ni ((hside1 f hr1).mp h)) hr1
      · have hnr1 : ¬ ((dualCotree Tri T).deleteEdges {s(f₁, f₂)}).Reachable f f₁ := fun hr1 ↦
          (SimpleGraph.isBridge_iff).mp (isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic
            ⟨hfne, u, v, huv, hnT, hf1, hf2⟩) (hr1.symm.trans hr2)
        exact iff_of_false (not_not.mpr ((hside2 f hr2).mpr h2i)) hnr1
    dsimp only
    rw [hin_eq, hout_eq]
    exact ⟨by convert hcard2, by convert hcard1⟩

end DualCotreeGraph

end Papers.arxiv_2307_07222
