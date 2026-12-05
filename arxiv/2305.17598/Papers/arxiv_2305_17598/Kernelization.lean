module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17598.Defs
public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
import Papers.arxiv_2305_17598.FPTCore
import Papers.arxiv_2305_17598.FPT
import Papers.arxiv_2305_17598.FPTGlobal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Finset.Card

/-!
# Easy-node kernelization for Local, Global, and Robust ECC (Section 5.3)

This module formalizes **Theorem 5.7 (`thm:kernels`)** of Crane–Lavallee–Sullivan–Veldt
(`arXiv:2305.17598`), unconditionally under standard Lean axioms:

* Removing all *easy nodes* — vertices with chromatic degree `≤ b` for Local ECC, or `≤ 1` for
  Global and Robust ECC — runs in polynomial time, preserves exact membership in `LocalECC`,
  `GlobalECC`, and `RobustECC`, and bounds the surviving vertex count on every YES-instance by
  `r * t` for Local ECC and `r * t + b` for Global and Robust ECC, where `r = H.maxRank`.
* Wrapping the easy-node reduction with the polynomial-time size test (`|V'| ≤ r * t` or
  `|V'| ≤ r * t + b`) yields total polynomial-time vertex-bounded kernels (`localVertexKernel`,
  `globalVertexKernel`) whose output always has at most `max (r * t) 1` (and `≤ r * t` whenever
  `1 ≤ r * t` or on every YES-instance) and `max (r * t + b) 1` (and `≤ r * t + b` whenever
  `1 ≤ r * t + b` or on every YES-instance) vertices, respectively.
* Combining Theorems 5.4–5.6 with `Cslib.Complexity.hasKernel_of_mem_FPT` also yields formal
  bit-length `Cslib.Complexity.HasKernel` certificates in `t + b` for all three problems.
* Concrete non-degenerate triangle-hypergraph YES/NO witnesses demonstrate joint non-vacuity.

## Main definitions

* `Papers.arxiv_2305_17598.restrictVerts`: vertex restriction of an `EncodedHypergraph`.
* `Papers.arxiv_2305_17598.removeEasyNodesLocal`,
  `Papers.arxiv_2305_17598.removeEasyNodesGlobalRobust`: easy-node removal rules (Section 5.3).
* `Papers.arxiv_2305_17598.localVertexKernel`,
  `Papers.arxiv_2305_17598.globalVertexKernel`: total vertex-bounded kernels (Theorem 5.7).

## Main results

* `Papers.arxiv_2305_17598.removeEasyNodesLocal_mem_iff`,
  `Papers.arxiv_2305_17598.removeEasyNodesLocal_verts_card_le`,
  `Papers.arxiv_2305_17598.localVertexKernel_mem_iff`,
  `Papers.arxiv_2305_17598.localVertexKernel_verts_card_le`,
  `Papers.arxiv_2305_17598.computableInPolyTime_localVertexKernel` (Theorem 5.7, Local ECC).
* `Papers.arxiv_2305_17598.removeEasyNodesGlobalRobust_mem_GlobalECC_iff`,
  `Papers.arxiv_2305_17598.removeEasyNodesGlobalRobust_verts_card_le_of_GlobalECC`,
  `Papers.arxiv_2305_17598.removeEasyNodesGlobalRobust_mem_RobustECC_iff`,
  `Papers.arxiv_2305_17598.removeEasyNodesGlobalRobust_verts_card_le_of_RobustECC`,
  `Papers.arxiv_2305_17598.globalVertexKernel_mem_GlobalECC_iff`,
  `Papers.arxiv_2305_17598.globalVertexKernel_mem_RobustECC_iff`,
  `Papers.arxiv_2305_17598.globalVertexKernel_verts_card_le`,
  `Papers.arxiv_2305_17598.computableInPolyTime_globalVertexKernel`
  (Theorem 5.7, Global & Robust ECC).
* `Papers.arxiv_2305_17598.LocalECC_hasKernel`,
  `Papers.arxiv_2305_17598.GlobalECC_hasKernel`,
  `Papers.arxiv_2305_17598.RobustECC_hasKernel`.
-/

public section

namespace Papers.arxiv_2305_17598

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Vertex restriction and easy-node removal rules (Section 5.3) -/

/-- Restrict an `EncodedHypergraph` to a vertex list `V'`, intersecting every hyperedge with `V'`
while preserving edge indices and colors. -/
def restrictVerts (H : EncodedHypergraph) (V' : List ℕ) : EncodedHypergraph :=
  ⟨V', H.edges.map fun e ↦ (e.1.filter fun v ↦ decide (v ∈ V'), e.2)⟩

/-- Easy-node removal rule for Local ECC: retain only vertices of chromatic degree strictly greater
than `b`. -/
def removeEasyNodesLocal (x : ECCInstance) : ECCInstance :=
  let V' := (distinctVerts x.graph).filter fun v ↦
    decide (x.b < (activeIncColors x.graph [] v).length)
  ⟨restrictVerts x.graph V', x.t, x.b⟩

/-- Easy-node removal rule for Global ECC and Robust ECC: retain only vertices of chromatic degree
at least `2`. -/
def removeEasyNodesGlobalRobust (x : ECCInstance) : ECCInstance :=
  let V' := (distinctVerts x.graph).filter fun v ↦
    decide (2 ≤ (activeIncColors x.graph [] v).length)
  ⟨restrictVerts x.graph V', x.t, x.b⟩

/-- Minimal 1-vertex NO-instance with budget `b` (`1` for Local ECC, `0` for Global/Robust ECC). -/
private def kernelTrivialNo (b : ℕ) : ECCInstance :=
  ⟨⟨[0], [([0], 0), ([0], 1)]⟩, 0, b⟩

/-- Total vertex-bounded kernel for Local ECC (Theorem 5.7): removes easy nodes and rejects
instances with more than `r * t` surviving vertices. -/
def localVertexKernel (x : ECCInstance) : ECCInstance :=
  let x' := removeEasyNodesLocal x
  let n' := x'.graph.vertices.length
  let ok := decide (n' = 0) || x.graph.edges.any fun e ↦
    decide (n' ≤ ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t)
  if ok then x' else kernelTrivialNo 1

/-- Total vertex-bounded kernel for Global ECC and Robust ECC (Theorem 5.7): removes easy nodes
and rejects instances with more than `r * t + b` surviving vertices. -/
def globalVertexKernel (x : ECCInstance) : ECCInstance :=
  let x' := removeEasyNodesGlobalRobust x
  let n' := x'.graph.vertices.length
  let ok := decide (n' ≤ x.b) || x.graph.edges.any fun e ↦
    decide (n' ≤ ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t + x.b)
  if ok then x' else kernelTrivialNo 0

/-! ### Chromatic-degree preservation under vertex restriction -/

private theorem maskToEdgeSet_nil (H : EncodedHypergraph) :
    maskToEdgeSet H [] = ∅ := by
  ext e
  simp [mem_maskToEdgeSet_iff]

private theorem deleteEdges_empty_incColors {V E C : Type*} (H : EdgeColoredHypergraph V E C)
    (v : V) : (H.deleteEdges ∅).incColors v = H.incColors v := by
  ext c
  rw [EdgeColoredHypergraph.mem_incColors_iff, EdgeColoredHypergraph.mem_incColors_iff]
  constructor
  · rintro ⟨e, he_del, hv_inc, hcol⟩
    have he_mem : e ∈ H.edges := ((H.mem_deleteEdges_edges_iff ∅).1 he_del).1
    rw [H.deleteEdges_inc_of_mem ∅ he_del] at hv_inc
    rw [EdgeColoredHypergraph.deleteEdges_color] at hcol
    exact ⟨e, he_mem, hv_inc, hcol⟩
  · rintro ⟨e, he_mem, hv_inc, hcol⟩
    have he_del : e ∈ (H.deleteEdges ∅).edges :=
      (H.mem_deleteEdges_edges_iff ∅).2 ⟨he_mem, Finset.notMem_empty e⟩
    refine ⟨e, he_del, ?_, ?_⟩
    · rw [H.deleteEdges_inc_of_mem ∅ he_del]; exact hv_inc
    · rw [EdgeColoredHypergraph.deleteEdges_color]; exact hcol

private theorem deleteEdges_empty_chromaticDegree {V E C : Type*} (H : EdgeColoredHypergraph V E C)
    (v : V) : (H.deleteEdges ∅).chromaticDegree v = H.chromaticDegree v := by
  rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors,
    EdgeColoredHypergraph.chromaticDegree_eq_card_incColors, deleteEdges_empty_incColors]

private theorem length_activeIncColors_nil {H : EncodedHypergraph} {v : ℕ} (hv : v ∈ H.vertices) :
    (activeIncColors H [] v).length = H.toEdgeColoredHypergraph.chromaticDegree v := by
  rw [length_activeIncColors_eq_chromaticDegree hv, maskToEdgeSet_nil,
    deleteEdges_empty_chromaticDegree]

private theorem deleteEdges_chromaticDegree_le {V E C : Type*} (H : EdgeColoredHypergraph V E C)
    (X : Finset E) (v : V) :
    (H.deleteEdges X).chromaticDegree v ≤ H.chromaticDegree v := by
  rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors,
    EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
  refine Finset.card_le_card fun c hc ↦ ?_
  rw [EdgeColoredHypergraph.mem_incColors_iff] at hc ⊢
  obtain ⟨e, he_del, hv_inc, hcol⟩ := hc
  rw [H.deleteEdges_inc_of_mem X he_del] at hv_inc
  rw [EdgeColoredHypergraph.deleteEdges_color] at hcol
  exact ⟨e, ((H.mem_deleteEdges_edges_iff X).1 he_del).1, hv_inc, hcol⟩

private theorem restrictVerts_edges_length (H : EncodedHypergraph) (V' : List ℕ) :
    (restrictVerts H V').edges.length = H.edges.length := by
  simp [restrictVerts]

/-- Edge-index bijection between `H` and `restrictVerts H V'`. -/
private def restrictEdgeEquiv (H : EncodedHypergraph) (V' : List ℕ) :
    Fin H.edges.length ≃ Fin (restrictVerts H V').edges.length :=
  Fin.castOrderIso (restrictVerts_edges_length H V').symm |>.toEquiv

private theorem restrictVerts_incColors_eq (H : EncodedHypergraph) (V' : List ℕ)
    (hsub : ∀ v ∈ V', v ∈ H.vertices) (X : Finset (Fin H.edges.length))
    {v : ℕ} (hv : v ∈ V') :
    ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
        (X.map (restrictEdgeEquiv H V').toEmbedding)).incColors v =
      (H.toEdgeColoredHypergraph.deleteEdges X).incColors v := by
  let e := restrictEdgeEquiv H V'
  ext c
  rw [EdgeColoredHypergraph.mem_incColors_iff, EdgeColoredHypergraph.mem_incColors_iff]
  constructor
  · rintro ⟨f', hf'_del, hv_inc', hcol'⟩
    obtain ⟨-, hf'_not⟩ := (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 hf'_del
    rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ hf'_del,
      EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hv_inc'
    rw [EdgeColoredHypergraph.deleteEdges_color,
      EncodedHypergraph.toEdgeColoredHypergraph_color] at hcol'
    let f : Fin H.edges.length := e.symm f'
    have hf_not : f ∉ X := fun hfX ↦ hf'_not (Finset.mem_map.2 ⟨f, hfX, by simp [f, e]⟩)
    have hf_mem : f ∈ H.toEdgeColoredHypergraph.edges := by
      rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _
    have hf_del : f ∈ (H.toEdgeColoredHypergraph.deleteEdges X).edges :=
      (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2 ⟨hf_mem, hf_not⟩
    have hget : (restrictVerts H V').edges[f'] =
        (H.edges[f].1.filter fun u ↦ decide (u ∈ V'), H.edges[f].2) := by
      change (H.edges.map fun g ↦ (g.1.filter fun u ↦ decide (u ∈ V'), g.2))[f'.1] = _
      rw [List.getElem_map]
      rfl
    rw [hget] at hv_inc' hcol'
    refine ⟨f, hf_del, ?_, ?_⟩
    · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ hf_del,
        EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
      exact ⟨(List.mem_filter.1 hv_inc'.1).1, hsub v hv⟩
    · rw [EdgeColoredHypergraph.deleteEdges_color,
        EncodedHypergraph.toEdgeColoredHypergraph_color]
      exact hcol'
  · rintro ⟨f, hf_del, hv_inc, hcol⟩
    obtain ⟨-, hf_not⟩ := (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 hf_del
    rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ hf_del,
      EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hv_inc
    rw [EdgeColoredHypergraph.deleteEdges_color,
      EncodedHypergraph.toEdgeColoredHypergraph_color] at hcol
    let f' : Fin (restrictVerts H V').edges.length := e f
    have hf'_not : f' ∉ X.map e.toEmbedding := by
      intro hm
      obtain ⟨g, hgX, hgf⟩ := Finset.mem_map.1 hm
      exact hf_not (e.injective hgf ▸ hgX)
    have hf'_mem : f' ∈ (restrictVerts H V').toEdgeColoredHypergraph.edges := by
      rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _
    have hf'_del : f' ∈ ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
        (X.map e.toEmbedding)).edges :=
      (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2 ⟨hf'_mem, hf'_not⟩
    have hget : (restrictVerts H V').edges[f'] =
        (H.edges[f].1.filter fun u ↦ decide (u ∈ V'), H.edges[f].2) := by
      change (H.edges.map fun g ↦ (g.1.filter fun u ↦ decide (u ∈ V'), g.2))[f'.1] = _
      rw [List.getElem_map]
      rfl
    refine ⟨f', hf'_del, ?_, ?_⟩
    · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ hf'_del,
        EncodedHypergraph.mem_toEdgeColoredHypergraph_inc, hget]
      exact ⟨List.mem_filter.2 ⟨hv_inc.1, decide_eq_true hv⟩, hv⟩
    · rw [EdgeColoredHypergraph.deleteEdges_color,
        EncodedHypergraph.toEdgeColoredHypergraph_color, hget]
      exact hcol

private theorem restrictVerts_chromaticDegree_eq (H : EncodedHypergraph) (V' : List ℕ)
    (hsub : ∀ v ∈ V', v ∈ H.vertices) (X : Finset (Fin H.edges.length))
    {v : ℕ} (hv : v ∈ V') :
    ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
        (X.map (restrictEdgeEquiv H V').toEmbedding)).chromaticDegree v =
      (H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v := by
  rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors,
    EdgeColoredHypergraph.chromaticDegree_eq_card_incColors,
    restrictVerts_incColors_eq H V' hsub X hv]

/-! ### Exact membership preservation and YES-instance vertex bounds (Theorem 5.7) -/

private theorem subset_verts_of_filter_distinctVerts (H : EncodedHypergraph) (p : ℕ → Bool) :
    ∀ v ∈ (distinctVerts H).filter p, v ∈ H.vertices := fun _ hv ↦
  mem_distinctVerts.1 (List.mem_filter.1 hv).1

private theorem exists_deleteEdges_restrictVerts_iff (H : EncodedHypergraph) (V' : List ℕ) (t : ℕ)
    (P : ∀ {E : Type}, EdgeColoredHypergraph ℕ E ℕ → Prop)
    (hsat : ∀ X : Finset (Fin H.edges.length),
      P ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
          (X.map (restrictEdgeEquiv H V').toEmbedding)) ↔
        P (H.toEdgeColoredHypergraph.deleteEdges X)) :
    (∃ X' ⊆ (restrictVerts H V').toEdgeColoredHypergraph.edges,
        X'.card ≤ t ∧ P ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges X')) ↔
      (∃ X ⊆ H.toEdgeColoredHypergraph.edges,
        X.card ≤ t ∧ P (H.toEdgeColoredHypergraph.deleteEdges X)) := by
  let e := restrictEdgeEquiv H V'
  constructor
  · rintro ⟨X', -, hX't, hsat'⟩
    let X : Finset (Fin H.edges.length) := X'.map e.symm.toEmbedding
    have hmap : X.map e.toEmbedding = X' := by
      dsimp only [X]
      rw [Finset.map_map]
      ext f'
      simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.apply_symm_apply]
      exact ⟨fun ⟨_, hg, hgf⟩ ↦ hgf ▸ hg, fun hf' ↦ ⟨f', hf', rfl⟩⟩
    have hXsub : X ⊆ H.toEdgeColoredHypergraph.edges := by
      rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.subset_univ _
    have hXcard : X.card ≤ t := by dsimp only [X]; rw [Finset.card_map]; exact hX't
    exact ⟨X, hXsub, hXcard, (hsat X).1 (hmap.symm ▸ hsat')⟩
  · rintro ⟨X, -, hXt, hsatX⟩
    have hX'sub : X.map e.toEmbedding ⊆ (restrictVerts H V').toEdgeColoredHypergraph.edges := by
      rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.subset_univ _
    have hX'card : (X.map e.toEmbedding).card ≤ t := by rw [Finset.card_map]; exact hXt
    exact ⟨X.map e.toEmbedding, hX'sub, hX'card, (hsat X).2 hsatX⟩

/-- **Theorem 5.7 (Local ECC soundness & completeness)**: removing easy nodes preserves `LocalECC`
membership. -/
theorem removeEasyNodesLocal_mem_iff (x : ECCInstance) :
    removeEasyNodesLocal x ∈ LocalECC ↔ x ∈ LocalECC := by
  let H := x.graph
  let V' := (distinctVerts H).filter fun v ↦ decide (x.b < (activeIncColors H [] v).length)
  have hsubV : ∀ v ∈ V', v ∈ H.vertices := subset_verts_of_filter_distinctVerts H _
  unfold removeEasyNodesLocal
  dsimp only
  rw [mem_LocalECC_iff, mem_LocalECC_iff,
    EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges,
    EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges]
  refine exists_deleteEdges_restrictVerts_iff H V' x.t (fun G ↦ G.CanSatisfyLocal x.b) fun X ↦ ?_
  rw [EdgeColoredHypergraph.canSatisfyLocal_iff, EdgeColoredHypergraph.canSatisfyLocal_iff]
  constructor
  · intro h v hv
    rw [EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv
    by_cases hv' : v ∈ V'
    · rw [← restrictVerts_chromaticDegree_eq H V' hsubV X hv']
      refine h v ?_
      rw [EdgeColoredHypergraph.deleteEdges_verts,
        EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset]
      exact hv'
    · have hle : H.toEdgeColoredHypergraph.chromaticDegree v ≤ x.b := by
        by_contra hgt
        have hmem : v ∈ V' := List.mem_filter.2 ⟨mem_distinctVerts.2 hv,
          decide_eq_true (by rw [length_activeIncColors_nil hv]; omega)⟩
        exact hv' hmem
      exact (deleteEdges_chromaticDegree_le H.toEdgeColoredHypergraph X v).trans hle
  · intro h v hv'
    rw [EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv'
    rw [restrictVerts_chromaticDegree_eq H V' hsubV X hv']
    refine h v ?_
    rw [EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset]
    exact hsubV v hv'

/-- **Theorem 5.7 (Global ECC soundness & completeness)**: removing easy nodes preserves
`GlobalECC` membership. -/
theorem removeEasyNodesGlobalRobust_mem_GlobalECC_iff (x : ECCInstance) :
    removeEasyNodesGlobalRobust x ∈ GlobalECC ↔ x ∈ GlobalECC := by
  let H := x.graph
  let V' := (distinctVerts H).filter fun v ↦ decide (2 ≤ (activeIncColors H [] v).length)
  have hsubV : ∀ v ∈ V', v ∈ H.vertices := subset_verts_of_filter_distinctVerts H _
  unfold removeEasyNodesGlobalRobust
  dsimp only
  rw [mem_GlobalECC_iff, mem_GlobalECC_iff,
    EdgeColoredHypergraph.hasGlobalSolution_iff_exists_deleteEdges,
    EdgeColoredHypergraph.hasGlobalSolution_iff_exists_deleteEdges]
  refine exists_deleteEdges_restrictVerts_iff H V' x.t (fun G ↦ G.CanSatisfyGlobal x.b) fun X ↦ ?_
  have hne1 : ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
      (X.map (restrictEdgeEquiv H V').toEmbedding)).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]; exact (restrictVerts H V').colors_nonempty
  have hne2 : (H.toEdgeColoredHypergraph.deleteEdges X).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]; exact H.colors_nonempty
  rw [EdgeColoredHypergraph.canSatisfyGlobal_iff _ _ hne1,
    EdgeColoredHypergraph.canSatisfyGlobal_iff _ _ hne2]
  have hsum_eq :
      ∑ v ∈ ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
          (X.map (restrictEdgeEquiv H V').toEmbedding)).verts,
        (((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
            (X.map (restrictEdgeEquiv H V').toEmbedding)).chromaticDegree v - 1) =
      ∑ v ∈ (H.toEdgeColoredHypergraph.deleteEdges X).verts,
        ((H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v - 1) := by
    rw [EdgeColoredHypergraph.deleteEdges_verts, EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts]
    have hV'sub : V'.toFinset ⊆ H.vertices.toFinset := fun v hv ↦
      List.mem_toFinset.2 (hsubV v (List.mem_toFinset.1 hv))
    have hcongr : ∑ v ∈ V'.toFinset,
        (((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
            (X.map (restrictEdgeEquiv H V').toEmbedding)).chromaticDegree v - 1) =
        ∑ v ∈ V'.toFinset, ((H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v - 1) :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [restrictVerts_chromaticDegree_eq H V' hsubV X (List.mem_toFinset.1 hv)]
    rw [show (restrictVerts H V').vertices = V' from rfl, hcongr]
    refine Finset.sum_subset hV'sub fun v hv hv' ↦ ?_
    have hvH : v ∈ H.vertices := List.mem_toFinset.1 hv
    have hle1 : H.toEdgeColoredHypergraph.chromaticDegree v ≤ 1 := by
      by_contra h2
      have hmem : v ∈ V' := List.mem_filter.2 ⟨mem_distinctVerts.2 hvH,
        decide_eq_true (by rw [length_activeIncColors_nil hvH]; omega)⟩
      exact hv' (List.mem_toFinset.2 hmem)
    have hle' := (deleteEdges_chromaticDegree_le H.toEdgeColoredHypergraph X v).trans hle1
    omega
  rw [hsum_eq]

/-- **Theorem 5.7 (Robust ECC soundness & completeness)**: removing easy nodes preserves
`RobustECC` membership. -/
theorem removeEasyNodesGlobalRobust_mem_RobustECC_iff (x : ECCInstance) :
    removeEasyNodesGlobalRobust x ∈ RobustECC ↔ x ∈ RobustECC := by
  let H := x.graph
  let V' := (distinctVerts H).filter fun v ↦ decide (2 ≤ (activeIncColors H [] v).length)
  have hsubV : ∀ v ∈ V', v ∈ H.vertices := subset_verts_of_filter_distinctVerts H _
  unfold removeEasyNodesGlobalRobust
  dsimp only
  rw [mem_RobustECC_iff, mem_RobustECC_iff,
    EdgeColoredHypergraph.hasRobustSolution_iff_exists_deleteEdges,
    EdgeColoredHypergraph.hasRobustSolution_iff_exists_deleteEdges]
  refine exists_deleteEdges_restrictVerts_iff H V' x.t (fun G ↦ G.CanSatisfyRobust x.b) fun X ↦ ?_
  have hne1 : ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
      (X.map (restrictEdgeEquiv H V').toEmbedding)).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]; exact (restrictVerts H V').colors_nonempty
  have hne2 : (H.toEdgeColoredHypergraph.deleteEdges X).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]; exact H.colors_nonempty
  rw [EdgeColoredHypergraph.canSatisfyRobust_iff _ _ hne1,
    EdgeColoredHypergraph.canSatisfyRobust_iff _ _ hne2]
  have hflt_eq :
      @Finset.filter ℕ
        (fun v ↦ 2 ≤ ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
          (X.map (restrictEdgeEquiv H V').toEmbedding)).chromaticDegree v)
        (Classical.decPred _)
        ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
          (X.map (restrictEdgeEquiv H V').toEmbedding)).verts =
      @Finset.filter ℕ
        (fun v ↦ 2 ≤ (H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v)
        (Classical.decPred _)
        (H.toEdgeColoredHypergraph.deleteEdges X).verts := by
    ext v
    rw [@Finset.mem_filter _ _ (Classical.decPred _),
      @Finset.mem_filter _ _ (Classical.decPred _),
      EdgeColoredHypergraph.deleteEdges_verts, EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts,
      List.mem_toFinset, List.mem_toFinset]
    change (v ∈ V' ∧ 2 ≤ ((restrictVerts H V').toEdgeColoredHypergraph.deleteEdges
      (X.map (restrictEdgeEquiv H V').toEmbedding)).chromaticDegree v) ↔
      (v ∈ H.vertices ∧ 2 ≤ (H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v)
    constructor
    · rintro ⟨hv', h2⟩
      rw [restrictVerts_chromaticDegree_eq H V' hsubV X hv'] at h2
      exact ⟨hsubV v hv', h2⟩
    · rintro ⟨hvH, h2⟩
      have h2H : 2 ≤ H.toEdgeColoredHypergraph.chromaticDegree v :=
        h2.trans (deleteEdges_chromaticDegree_le H.toEdgeColoredHypergraph X v)
      have hv' : v ∈ V' := List.mem_filter.2 ⟨mem_distinctVerts.2 hvH,
        decide_eq_true (by rw [length_activeIncColors_nil hvH]; exact h2H)⟩
      exact ⟨hv', by rwa [restrictVerts_chromaticDegree_eq H V' hsubV X hv']⟩
  rw [hflt_eq]

/-- Deleting a set `X` of edges does not change the chromatic degree of any vertex outside
`X.biUnion H.inc`. -/
private theorem deleteEdges_chromaticDegree_of_not_mem_biUnion {V E C : Type*} [DecidableEq V]
    (H : EdgeColoredHypergraph V E C) (X : Finset E) {v : V} (hv : v ∉ X.biUnion H.inc) :
    (H.deleteEdges X).chromaticDegree v = H.chromaticDegree v := by
  rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors,
    EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
  congr 1
  ext c
  rw [EdgeColoredHypergraph.mem_incColors_iff, EdgeColoredHypergraph.mem_incColors_iff]
  constructor
  · rintro ⟨e, he_del, hv_inc, hcol⟩
    rw [H.deleteEdges_inc_of_mem X he_del] at hv_inc
    rw [EdgeColoredHypergraph.deleteEdges_color] at hcol
    exact ⟨e, ((H.mem_deleteEdges_edges_iff X).1 he_del).1, hv_inc, hcol⟩
  · rintro ⟨e, he_mem, hv_inc, hcol⟩
    have he_not : e ∉ X := fun heX ↦ hv (Finset.mem_biUnion.2 ⟨e, heX, hv_inc⟩)
    have he_del : e ∈ (H.deleteEdges X).edges :=
      (H.mem_deleteEdges_edges_iff X).2 ⟨he_mem, he_not⟩
    refine ⟨e, he_del, ?_, ?_⟩
    · rw [H.deleteEdges_inc_of_mem X he_del]; exact hv_inc
    · rw [EdgeColoredHypergraph.deleteEdges_color]; exact hcol

private theorem card_biUnion_inc_le {V E C : Type*} [DecidableEq V]
    (H : EdgeColoredHypergraph V E C) {X : Finset E} (hX : X ⊆ H.edges) :
    (X.biUnion H.inc).card ≤ H.maxRank * X.card := by
  calc (X.biUnion H.inc).card
      ≤ ∑ e ∈ X, (H.inc e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ X, H.maxRank := Finset.sum_le_sum fun e he ↦ H.card_inc_le_maxRank (hX he)
    _ = X.card * H.maxRank := by rw [Finset.sum_const, smul_eq_mul]
    _ = H.maxRank * X.card := Nat.mul_comm _ _

/-- **Theorem 5.7 (`thm:kernels`, Local ECC vertex bound)**: on every YES-instance of `LocalECC`,
removing easy nodes leaves at most `r * t` vertices. -/
theorem removeEasyNodesLocal_verts_card_le {x : ECCInstance} (hx : x ∈ LocalECC) :
    (removeEasyNodesLocal x).graph.toEdgeColoredHypergraph.verts.card ≤
      x.graph.toEdgeColoredHypergraph.maxRank * x.t := by
  rw [mem_LocalECC_iff, EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges] at hx
  obtain ⟨X, hXsub, hXt, hsat⟩ := hx
  rw [EdgeColoredHypergraph.canSatisfyLocal_iff] at hsat
  set H := x.graph.toEdgeColoredHypergraph
  have hsub : (removeEasyNodesLocal x).graph.toEdgeColoredHypergraph.verts ⊆ X.biUnion H.inc := by
    intro v hv
    rw [EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv
    change v ∈ (distinctVerts x.graph).filter fun u ↦
      decide (x.b < (activeIncColors x.graph [] u).length) at hv
    obtain ⟨hv_dv, hv_gt⟩ := List.mem_filter.1 hv
    have hvH : v ∈ x.graph.vertices := mem_distinctVerts.1 hv_dv
    rw [decide_eq_true_eq, length_activeIncColors_nil hvH] at hv_gt
    change x.b < H.chromaticDegree v at hv_gt
    by_contra hnot
    have heq := deleteEdges_chromaticDegree_of_not_mem_biUnion H X hnot
    have hle := hsat v (by
      rw [EdgeColoredHypergraph.deleteEdges_verts,
        EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset]
      exact hvH)
    omega
  calc (removeEasyNodesLocal x).graph.toEdgeColoredHypergraph.verts.card
      ≤ (X.biUnion H.inc).card := Finset.card_le_card hsub
    _ ≤ H.maxRank * X.card := card_biUnion_inc_le H hXsub
    _ ≤ H.maxRank * x.t := Nat.mul_le_mul_left _ hXt

/-- **Theorem 5.7 (`thm:kernels`, Global ECC vertex bound)**: on every YES-instance of `GlobalECC`,
removing easy nodes leaves at most `r * t + b` vertices. -/
theorem removeEasyNodesGlobalRobust_verts_card_le_of_GlobalECC {x : ECCInstance}
    (hx : x ∈ GlobalECC) :
    (removeEasyNodesGlobalRobust x).graph.toEdgeColoredHypergraph.verts.card ≤
      x.graph.toEdgeColoredHypergraph.maxRank * x.t + x.b := by
  rw [mem_GlobalECC_iff, EdgeColoredHypergraph.hasGlobalSolution_iff_exists_deleteEdges] at hx
  obtain ⟨X, hXsub, hXt, hsat⟩ := hx
  have hne : (x.graph.toEdgeColoredHypergraph.deleteEdges X).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]; exact x.graph.colors_nonempty
  rw [EdgeColoredHypergraph.canSatisfyGlobal_iff _ _ hne] at hsat
  set H := x.graph.toEdgeColoredHypergraph
  let V' := (removeEasyNodesGlobalRobust x).graph.toEdgeColoredHypergraph.verts
  let touched := X.biUnion H.inc
  let rem := V' \ touched
  have hrem_sub : rem ⊆ (H.deleteEdges X).verts := by
    intro v hv
    have hv' := (Finset.mem_sdiff.1 hv).1
    dsimp only [V'] at hv'
    rw [EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv'
    change v ∈ (distinctVerts x.graph).filter fun u ↦
      decide (2 ≤ (activeIncColors x.graph [] u).length) at hv'
    rw [EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset]
    exact mem_distinctVerts.1 (List.mem_filter.1 hv').1
  have hrem_card : rem.card ≤ x.b := by
    calc rem.card
        = ∑ _v ∈ rem, 1 := by simp
      _ ≤ ∑ v ∈ rem, ((H.deleteEdges X).chromaticDegree v - 1) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          obtain ⟨hv', hnot⟩ := Finset.mem_sdiff.1 hv
          dsimp only [V'] at hv'
          rw [EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv'
          change v ∈ (distinctVerts x.graph).filter fun u ↦
            decide (2 ≤ (activeIncColors x.graph [] u).length) at hv'
          obtain ⟨hv_dv, hv_ge2⟩ := List.mem_filter.1 hv'
          have hvH : v ∈ x.graph.vertices := mem_distinctVerts.1 hv_dv
          rw [decide_eq_true_eq, length_activeIncColors_nil hvH] at hv_ge2
          change 2 ≤ H.chromaticDegree v at hv_ge2
          rw [deleteEdges_chromaticDegree_of_not_mem_biUnion H X hnot]
          omega
      _ ≤ ∑ v ∈ (H.deleteEdges X).verts, ((H.deleteEdges X).chromaticDegree v - 1) :=
          Finset.sum_le_sum_of_subset hrem_sub
      _ ≤ x.b := hsat
  have hV'_sub : V' ⊆ touched ∪ rem := fun v hv ↦ by
    by_cases ht : v ∈ touched
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv, ht⟩)
  calc V'.card
      ≤ (touched ∪ rem).card := Finset.card_le_card hV'_sub
    _ ≤ touched.card + rem.card := Finset.card_union_le _ _
    _ ≤ H.maxRank * X.card + x.b := Nat.add_le_add (card_biUnion_inc_le H hXsub) hrem_card
    _ ≤ H.maxRank * x.t + x.b := Nat.add_le_add_right (Nat.mul_le_mul_left _ hXt) _

/-- **Theorem 5.7 (`thm:kernels`, Robust ECC vertex bound)**: on every YES-instance of `RobustECC`,
removing easy nodes leaves at most `r * t + b` vertices. -/
theorem removeEasyNodesGlobalRobust_verts_card_le_of_RobustECC {x : ECCInstance}
    (hx : x ∈ RobustECC) :
    (removeEasyNodesGlobalRobust x).graph.toEdgeColoredHypergraph.verts.card ≤
      x.graph.toEdgeColoredHypergraph.maxRank * x.t + x.b := by
  rw [mem_RobustECC_iff, EdgeColoredHypergraph.hasRobustSolution_iff_exists_deleteEdges] at hx
  obtain ⟨X, hXsub, hXt, hsat⟩ := hx
  have hne : (x.graph.toEdgeColoredHypergraph.deleteEdges X).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]; exact x.graph.colors_nonempty
  rw [EdgeColoredHypergraph.canSatisfyRobust_iff _ _ hne] at hsat
  set H := x.graph.toEdgeColoredHypergraph
  let V' := (removeEasyNodesGlobalRobust x).graph.toEdgeColoredHypergraph.verts
  let touched := X.biUnion H.inc
  let rem := V' \ touched
  have hrem_sub : rem ⊆ @Finset.filter ℕ
      (fun v ↦ 2 ≤ (H.deleteEdges X).chromaticDegree v) (Classical.decPred _)
      (H.deleteEdges X).verts := by
    intro v hv
    obtain ⟨hv', hnot⟩ := Finset.mem_sdiff.1 hv
    dsimp only [V'] at hv'
    rw [EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv'
    change v ∈ (distinctVerts x.graph).filter fun u ↦
      decide (2 ≤ (activeIncColors x.graph [] u).length) at hv'
    obtain ⟨hv_dv, hv_ge2⟩ := List.mem_filter.1 hv'
    have hvH : v ∈ x.graph.vertices := mem_distinctVerts.1 hv_dv
    rw [decide_eq_true_eq, length_activeIncColors_nil hvH] at hv_ge2
    change 2 ≤ H.chromaticDegree v at hv_ge2
    rw [@Finset.mem_filter _ _ (Classical.decPred _), EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset,
      deleteEdges_chromaticDegree_of_not_mem_biUnion H X hnot]
    exact ⟨hvH, hv_ge2⟩
  have hV'_sub : V' ⊆ touched ∪ rem := fun v hv ↦ by
    by_cases ht : v ∈ touched
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv, ht⟩)
  calc V'.card
      ≤ (touched ∪ rem).card := Finset.card_le_card hV'_sub
    _ ≤ touched.card + rem.card := Finset.card_union_le _ _
    _ ≤ H.maxRank * X.card + x.b :=
        Nat.add_le_add (card_biUnion_inc_le H hXsub) ((Finset.card_le_card hrem_sub).trans hsat)
    _ ≤ H.maxRank * x.t + x.b := Nat.add_le_add_right (Nat.mul_le_mul_left _ hXt) _

/-! ### Total vertex-bounded kernels and polynomial-time computability -/

private theorem kernelTrivialNo_chromaticDegree (b : ℕ) :
    2 ≤ ((kernelTrivialNo b).graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree 0 := by
  have h01 : ({0, 1} : Finset ℕ) ⊆
      ((kernelTrivialNo b).graph.toEdgeColoredHypergraph.deleteEdges ∅).incColors 0 := by
    intro c hc
    rw [EdgeColoredHypergraph.mem_incColors_iff]
    rcases Finset.mem_insert.1 hc with rfl | hc'
    · have hmem : (⟨0, by simp [kernelTrivialNo]⟩ :
          Fin (kernelTrivialNo b).graph.edges.length) ∈
          ((kernelTrivialNo b).graph.toEdgeColoredHypergraph.deleteEdges ∅).edges :=
        (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2
          ⟨by rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _,
            by simp⟩
      refine ⟨⟨0, by simp [kernelTrivialNo]⟩, hmem, ?_, ?_⟩
      · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ hmem,
          EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
        simp [kernelTrivialNo]
      · rw [EdgeColoredHypergraph.deleteEdges_color,
          EncodedHypergraph.toEdgeColoredHypergraph_color]
        rfl
    · rw [Finset.mem_singleton.1 hc']
      have hmem : (⟨1, by simp [kernelTrivialNo]⟩ :
          Fin (kernelTrivialNo b).graph.edges.length) ∈
          ((kernelTrivialNo b).graph.toEdgeColoredHypergraph.deleteEdges ∅).edges :=
        (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2
          ⟨by rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _,
            by simp⟩
      refine ⟨⟨1, by simp [kernelTrivialNo]⟩, hmem, ?_, ?_⟩
      · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ hmem,
          EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
        simp [kernelTrivialNo]
      · rw [EdgeColoredHypergraph.deleteEdges_color,
          EncodedHypergraph.toEdgeColoredHypergraph_color]
        rfl
  rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
  exact (show (2 : ℕ) = ({0, 1} : Finset ℕ).card by decide).trans_le (Finset.card_le_card h01)

private theorem kernelTrivialNo_not_mem_LocalECC : kernelTrivialNo 1 ∉ LocalECC := by
  rw [mem_LocalECC_iff, EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges]
  rintro ⟨X, -, hX0, hsat⟩
  have hXe : X = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hX0)
  subst hXe
  rw [EdgeColoredHypergraph.canSatisfyLocal_iff] at hsat
  have h0v : (0 : ℕ) ∈ ((kernelTrivialNo 1).graph.toEdgeColoredHypergraph.deleteEdges ∅).verts := by
    rw [EdgeColoredHypergraph.deleteEdges_verts, EncodedHypergraph.toEdgeColoredHypergraph_verts]
    simp [kernelTrivialNo]
  have hdeg :
      ((kernelTrivialNo 1).graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree 0 ≤ 1 :=
    hsat 0 h0v
  have hcard := kernelTrivialNo_chromaticDegree 1
  omega

private theorem kernelTrivialNo_not_mem_GlobalECC : kernelTrivialNo 0 ∉ GlobalECC := by
  rw [mem_GlobalECC_iff, EdgeColoredHypergraph.hasGlobalSolution_iff_exists_deleteEdges]
  rintro ⟨X, -, hX0, hsat⟩
  have hXe : X = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hX0)
  subst hXe
  rw [EdgeColoredHypergraph.canSatisfyGlobal_iff _ _
    (by
      rw [EdgeColoredHypergraph.deleteEdges_colors]
      exact (kernelTrivialNo 0).graph.colors_nonempty)] at hsat
  have h0v : (0 : ℕ) ∈ ((kernelTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).verts := by
    rw [EdgeColoredHypergraph.deleteEdges_verts, EncodedHypergraph.toEdgeColoredHypergraph_verts]
    simp [kernelTrivialNo]
  have hle := Finset.single_le_sum
    (f := fun v ↦
      ((kernelTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree v - 1)
    (fun _ _ ↦ Nat.zero_le _) h0v
  have hcard := kernelTrivialNo_chromaticDegree 0
  have hb0 : (kernelTrivialNo 0).b = 0 := rfl
  omega

private theorem kernelTrivialNo_not_mem_RobustECC : kernelTrivialNo 0 ∉ RobustECC := by
  rw [mem_RobustECC_iff, EdgeColoredHypergraph.hasRobustSolution_iff_exists_deleteEdges]
  rintro ⟨X, -, hX0, hsat⟩
  have hXe : X = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hX0)
  subst hXe
  rw [EdgeColoredHypergraph.canSatisfyRobust_iff _ _
    (by
      rw [EdgeColoredHypergraph.deleteEdges_colors]
      exact (kernelTrivialNo 0).graph.colors_nonempty)] at hsat
  have h0v : (0 : ℕ) ∈ ((kernelTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).verts := by
    rw [EdgeColoredHypergraph.deleteEdges_verts, EncodedHypergraph.toEdgeColoredHypergraph_verts]
    simp [kernelTrivialNo]
  have hcard := kernelTrivialNo_chromaticDegree 0
  have hmem : (0 : ℕ) ∈ @Finset.filter ℕ
      (fun v ↦
        2 ≤ ((kernelTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree v)
      (Classical.decPred _)
      ((kernelTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).verts :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨h0v, hcard⟩
  have hpos : 0 < (@Finset.filter ℕ
      (fun v ↦
        2 ≤ ((kernelTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree v)
      (Classical.decPred _)
      ((kernelTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).verts).card :=
    Finset.card_pos.2 ⟨0, hmem⟩
  have hb0 : (kernelTrivialNo 0).b = 0 := rfl
  omega

private theorem edgeRank_eq_card_inc (H : EncodedHypergraph) (e : Fin H.edges.length) :
    ((distinctVerts H).filter fun v ↦ decide (v ∈ H.edges[e].1)).length =
      (H.toEdgeColoredHypergraph.inc e).card := by
  have hnodup : ((distinctVerts H).filter fun v ↦ decide (v ∈ H.edges[e].1)).Nodup :=
    (nodup_distinctVerts H).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext v
  rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_distinctVerts,
    EncodedHypergraph.mem_toEdgeColoredHypergraph_inc, and_comm]

private theorem le_maxRank_mul_add_iff (H : EncodedHypergraph) (n' t b : ℕ) :
    n' ≤ H.toEdgeColoredHypergraph.maxRank * t + b ↔
      n' ≤ b ∨ ∃ e ∈ H.edges,
        n' ≤ ((distinctVerts H).filter fun v ↦ decide (v ∈ e.1)).length * t + b := by
  constructor
  · intro hle
    by_cases hemp : H.edges = []
    · left
      have hr0 : H.toEdgeColoredHypergraph.maxRank = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [EdgeColoredHypergraph.maxRank_le_iff]
        intro e _
        have hnil : H.edges.length = 0 := by simp [hemp]
        exact absurd e.isLt (by omega)
      rw [hr0, zero_mul, zero_add] at hle
      exact hle
    · right
      have hpos : 0 < H.edges.length := List.length_pos_iff.2 hemp
      have hne : (H.toEdgeColoredHypergraph.edges).Nonempty := by
        rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]
        exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      obtain ⟨e, he_mem, he_max⟩ := Finset.exists_max_image H.toEdgeColoredHypergraph.edges
        (fun e ↦ (H.toEdgeColoredHypergraph.inc e).card) hne
      refine ⟨H.edges[e], List.getElem_mem e.isLt, ?_⟩
      rw [edgeRank_eq_card_inc H e]
      have hrm : H.toEdgeColoredHypergraph.maxRank = (H.toEdgeColoredHypergraph.inc e).card :=
        le_antisymm (EdgeColoredHypergraph.maxRank_le_iff _ |>.2 he_max)
          (H.toEdgeColoredHypergraph.card_inc_le_maxRank he_mem)
      rwa [← hrm]
  · rintro (hb | ⟨e, he, hle⟩)
    · omega
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
      have hcard := edgeRank_eq_card_inc H ⟨idx, hidx⟩
      have hle_r : (H.toEdgeColoredHypergraph.inc ⟨idx, hidx⟩).card ≤
          H.toEdgeColoredHypergraph.maxRank :=
        H.toEdgeColoredHypergraph.card_inc_le_maxRank
          (by rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _)
      have : ((distinctVerts H).filter fun v ↦ decide (v ∈ H.edges[idx].1)).length * t ≤
          H.toEdgeColoredHypergraph.maxRank * t :=
        Nat.mul_le_mul_right t (by simpa [Fin.getElem_fin] using hcard.le.trans hle_r)
      omega

/-- Exact membership preservation of `localVertexKernel` (Theorem 5.7). -/
theorem localVertexKernel_mem_iff (x : ECCInstance) :
    localVertexKernel x ∈ LocalECC ↔ x ∈ LocalECC := by
  unfold localVertexKernel
  dsimp only
  have hnodup : (removeEasyNodesLocal x).graph.vertices.Nodup := (nodup_distinctVerts _).filter _
  have hcard_eq : (removeEasyNodesLocal x).graph.vertices.length =
      (removeEasyNodesLocal x).graph.toEdgeColoredHypergraph.verts.card := by
    rw [EncodedHypergraph.toEdgeColoredHypergraph_verts, List.toFinset_card_of_nodup hnodup]
  have hok_iff : (decide ((removeEasyNodesLocal x).graph.vertices.length = 0) ||
      x.graph.edges.any fun e ↦
        decide ((removeEasyNodesLocal x).graph.vertices.length ≤
          ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t)) = true ↔
      (removeEasyNodesLocal x).graph.toEdgeColoredHypergraph.verts.card ≤
        x.graph.toEdgeColoredHypergraph.maxRank * x.t := by
    rw [← hcard_eq, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    simp only [decide_eq_true_eq]
    have h0 := le_maxRank_mul_add_iff x.graph (removeEasyNodesLocal x).graph.vertices.length x.t 0
    simpa [Nat.le_zero] using h0.symm
  split_ifs with hok
  · exact removeEasyNodesLocal_mem_iff x
  · refine ⟨fun h ↦ (kernelTrivialNo_not_mem_LocalECC h).elim, fun hx ↦ ?_⟩
    exact (hok (hok_iff.2 (removeEasyNodesLocal_verts_card_le hx))).elim

/-- Vertex bound of `localVertexKernel` (Theorem 5.7): every output has at most `max (r * t) 1`
vertices (and at most `r * t` whenever `1 ≤ r * t` or `x ∈ LocalECC`). -/
theorem localVertexKernel_verts_card_le (x : ECCInstance) :
    (localVertexKernel x).graph.toEdgeColoredHypergraph.verts.card ≤
      max (x.graph.toEdgeColoredHypergraph.maxRank * x.t) 1 := by
  unfold localVertexKernel
  dsimp only
  have hnodup : (removeEasyNodesLocal x).graph.vertices.Nodup := (nodup_distinctVerts _).filter _
  have hcard_eq : (removeEasyNodesLocal x).graph.vertices.length =
      (removeEasyNodesLocal x).graph.toEdgeColoredHypergraph.verts.card := by
    rw [EncodedHypergraph.toEdgeColoredHypergraph_verts, List.toFinset_card_of_nodup hnodup]
  by_cases hok : (decide ((removeEasyNodesLocal x).graph.vertices.length = 0) ||
      x.graph.edges.any fun e ↦
        decide ((removeEasyNodesLocal x).graph.vertices.length ≤
          ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
    rw [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hok
    simp only [decide_eq_true_eq] at hok
    have hok' : (removeEasyNodesLocal x).graph.vertices.length ≤ 0 ∨
        ∃ e ∈ x.graph.edges, (removeEasyNodesLocal x).graph.vertices.length ≤
          ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t + 0 := by
      rcases hok with h | ⟨e, he, hle⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e, he, by omega⟩
    have hle : (removeEasyNodesLocal x).graph.vertices.length ≤
        x.graph.toEdgeColoredHypergraph.maxRank * x.t := by
      have h0 := (le_maxRank_mul_add_iff x.graph (removeEasyNodesLocal x).graph.vertices.length
        x.t 0).2 hok'
      omega
    rw [← hcard_eq]
    exact hle.trans (le_max_left _ _)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hok),
      EncodedHypergraph.toEdgeColoredHypergraph_verts]
    simp [kernelTrivialNo]

private theorem globalVertexKernel_ok_iff (x : ECCInstance) :
    (decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤ x.b) ||
        x.graph.edges.any fun e ↦
          decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤
            ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t + x.b)) = true ↔
      (removeEasyNodesGlobalRobust x).graph.toEdgeColoredHypergraph.verts.card ≤
        x.graph.toEdgeColoredHypergraph.maxRank * x.t + x.b := by
  have hnodup : (removeEasyNodesGlobalRobust x).graph.vertices.Nodup :=
    (nodup_distinctVerts _).filter _
  have hcard_eq : (removeEasyNodesGlobalRobust x).graph.vertices.length =
      (removeEasyNodesGlobalRobust x).graph.toEdgeColoredHypergraph.verts.card := by
    rw [EncodedHypergraph.toEdgeColoredHypergraph_verts, List.toFinset_card_of_nodup hnodup]
  rw [← hcard_eq, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  simp only [decide_eq_true_eq]
  exact (le_maxRank_mul_add_iff x.graph (removeEasyNodesGlobalRobust x).graph.vertices.length
    x.t x.b).symm

/-- Exact membership preservation of `globalVertexKernel` for `GlobalECC` (Theorem 5.7). -/
theorem globalVertexKernel_mem_GlobalECC_iff (x : ECCInstance) :
    globalVertexKernel x ∈ GlobalECC ↔ x ∈ GlobalECC := by
  unfold globalVertexKernel
  dsimp only
  split_ifs with hok
  · exact removeEasyNodesGlobalRobust_mem_GlobalECC_iff x
  · refine ⟨fun h ↦ (kernelTrivialNo_not_mem_GlobalECC h).elim, fun hx ↦ ?_⟩
    exact (hok ((globalVertexKernel_ok_iff x).2
      (removeEasyNodesGlobalRobust_verts_card_le_of_GlobalECC hx))).elim

/-- Exact membership preservation of `globalVertexKernel` for `RobustECC` (Theorem 5.7). -/
theorem globalVertexKernel_mem_RobustECC_iff (x : ECCInstance) :
    globalVertexKernel x ∈ RobustECC ↔ x ∈ RobustECC := by
  unfold globalVertexKernel
  dsimp only
  split_ifs with hok
  · exact removeEasyNodesGlobalRobust_mem_RobustECC_iff x
  · refine ⟨fun h ↦ (kernelTrivialNo_not_mem_RobustECC h).elim, fun hx ↦ ?_⟩
    exact (hok ((globalVertexKernel_ok_iff x).2
      (removeEasyNodesGlobalRobust_verts_card_le_of_RobustECC hx))).elim

/-- Vertex bound of `globalVertexKernel` (Theorem 5.7): every output has at most
`max (r * t + b) 1` vertices (and at most `r * t + b` whenever `1 ≤ r * t + b` or on every
YES-instance). -/
theorem globalVertexKernel_verts_card_le (x : ECCInstance) :
    (globalVertexKernel x).graph.toEdgeColoredHypergraph.verts.card ≤
      max (x.graph.toEdgeColoredHypergraph.maxRank * x.t + x.b) 1 := by
  unfold globalVertexKernel
  dsimp only
  by_cases hok : (decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤ x.b) ||
      x.graph.edges.any fun e ↦
        decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤
          ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t + x.b)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
    exact ((globalVertexKernel_ok_iff x).1 hok).trans (le_max_left _ _)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hok),
      EncodedHypergraph.toEdgeColoredHypergraph_verts]
    simp [kernelTrivialNo]

/-! ### Polynomial-time computability of the easy-node reduction rules -/

private theorem computableInPolyTime_restrictVerts :
    ComputableInPolyTime (fun p : EncodedHypergraph × List ℕ ↦ restrictVerts p.1 p.2)
      (encPair encEncodedHypergraph (encList encNat)) encEncodedHypergraph := by
  unfold restrictVerts
  let encP := encPair encEncodedHypergraph (encList encNat)
  have hH := ComputableInPolyTime.fst encEncodedHypergraph (encList encNat)
  have hV' := ComputableInPolyTime.snd encEncodedHypergraph (encList encNat)
  have hE := computableInPolyTime_encodedHypergraph_edges hH
  let encPE := encPair encP encColoredEdge
  have hvs_e : ComputableInPolyTime
      (fun q : (EncodedHypergraph × List ℕ) × (List ℕ × ℕ) ↦ q.2.1) encPE (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encNat).comp
      (ComputableInPolyTime.snd encP encColoredEdge)
  have hcol_e : ComputableInPolyTime
      (fun q : (EncodedHypergraph × List ℕ) × (List ℕ × ℕ) ↦ q.2.2) encPE encNat :=
    (ComputableInPolyTime.snd (encList encNat) encNat).comp
      (ComputableInPolyTime.snd encP encColoredEdge)
  have hflt_e : ComputableInPolyTime
      (fun q : (EncodedHypergraph × List ℕ) × (List ℕ × ℕ) ↦
        q.2.1.filter fun v ↦ decide (v ∈ q.1.2))
      encPE (encList encNat) :=
    ComputableInPolyTime.filterWithInput
      (test := fun (q : (EncodedHypergraph × List ℕ) × (List ℕ × ℕ)) (v : ℕ) ↦
        decide (v ∈ q.1.2))
      hvs_e
      (ComputableInPolyTime.decide_mem
        ((hV'.comp (ComputableInPolyTime.fst encP encColoredEdge)).comp
          (ComputableInPolyTime.fst encPE encNat))
        (ComputableInPolyTime.snd encPE encNat))
  have hE' := ComputableInPolyTime.mapWithInput
    (f := fun (p : EncodedHypergraph × List ℕ) (e : List ℕ × ℕ) ↦
      (e.1.filter fun v ↦ decide (v ∈ p.2), e.2))
    hE (hflt_e.prod hcol_e)
  exact computableInPolyTime_encodedHypergraph_mk hV' hE'

/-- `removeEasyNodesLocal` is computable in polynomial time. -/
theorem computableInPolyTime_removeEasyNodesLocal :
    ComputableInPolyTime removeEasyNodesLocal encECCInstance encECCInstance := by
  unfold removeEasyNodesLocal
  have hH := computableInPolyTime_eccInstance_graph ComputableInPolyTime.id'
  have ht := computableInPolyTime_eccInstance_t ComputableInPolyTime.id'
  have hb := computableInPolyTime_eccInstance_b ComputableInPolyTime.id'
  have hV := computableInPolyTime_distinctVerts.comp hH
  let encXV := encPair encECCInstance encNat
  have hact : ComputableInPolyTime
      (fun q : ECCInstance × ℕ ↦ activeIncColors q.1.graph [] q.2)
      encXV (encList encNat) :=
    computableInPolyTime_activeIncColors.comp
      (((hH.comp (ComputableInPolyTime.fst encECCInstance encNat)).prod (.const [])).prod
        (ComputableInPolyTime.snd encECCInstance encNat))
  have hlen : ComputableInPolyTime
      (fun q : ECCInstance × ℕ ↦ (activeIncColors q.1.graph [] q.2).length) encXV encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encNat).comp hact)
  have hlt := ComputableInPolyTime.binary_lt'
    (hb.comp (ComputableInPolyTime.fst encECCInstance encNat)) hlen
  have hV' := ComputableInPolyTime.filterWithInput
    (test := fun (x : ECCInstance) (v : ℕ) ↦ decide (x.b < (activeIncColors x.graph [] v).length))
    hV hlt
  exact computableInPolyTime_eccInstance_mk
    (computableInPolyTime_restrictVerts.comp (hH.prod hV')) ht hb

/-- `removeEasyNodesGlobalRobust` is computable in polynomial time. -/
theorem computableInPolyTime_removeEasyNodesGlobalRobust :
    ComputableInPolyTime removeEasyNodesGlobalRobust encECCInstance encECCInstance := by
  unfold removeEasyNodesGlobalRobust
  have hH := computableInPolyTime_eccInstance_graph ComputableInPolyTime.id'
  have ht := computableInPolyTime_eccInstance_t ComputableInPolyTime.id'
  have hb := computableInPolyTime_eccInstance_b ComputableInPolyTime.id'
  have hV := computableInPolyTime_distinctVerts.comp hH
  let encXV := encPair encECCInstance encNat
  have hact : ComputableInPolyTime
      (fun q : ECCInstance × ℕ ↦ activeIncColors q.1.graph [] q.2)
      encXV (encList encNat) :=
    computableInPolyTime_activeIncColors.comp
      (((hH.comp (ComputableInPolyTime.fst encECCInstance encNat)).prod (.const [])).prod
        (ComputableInPolyTime.snd encECCInstance encNat))
  have hlen : ComputableInPolyTime
      (fun q : ECCInstance × ℕ ↦ (activeIncColors q.1.graph [] q.2).length) encXV encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hact
  have h2le := ComputableInPolyTime.unary_le' (.const 2) hlen
  have hV' := ComputableInPolyTime.filterWithInput
    (test := fun (x : ECCInstance) (v : ℕ) ↦ decide (2 ≤ (activeIncColors x.graph [] v).length))
    hV h2le
  exact computableInPolyTime_eccInstance_mk
    (computableInPolyTime_restrictVerts.comp (hH.prod hV')) ht hb

/-- `localVertexKernel` is computable in polynomial time (Theorem 5.7). -/
theorem computableInPolyTime_localVertexKernel :
    ComputableInPolyTime localVertexKernel encECCInstance encECCInstance := by
  have hH := computableInPolyTime_eccInstance_graph ComputableInPolyTime.id'
  have ht := computableInPolyTime_eccInstance_t ComputableInPolyTime.id'
  have hx' := computableInPolyTime_removeEasyNodesLocal
  have hn' : ComputableInPolyTime
      (fun x : ECCInstance ↦ (removeEasyNodesLocal x).graph.vertices.length)
      encECCInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_encodedHypergraph_vertices
          (computableInPolyTime_eccInstance_graph hx')))
  let encXE := encPair encECCInstance encColoredEdge
  have hV_xe := (computableInPolyTime_distinctVerts.comp hH).comp
    (ComputableInPolyTime.fst encECCInstance encColoredEdge)
  have he1_xe := (ComputableInPolyTime.fst (encList encNat) encNat).comp
    (ComputableInPolyTime.snd encECCInstance encColoredEdge)
  have hflt : ComputableInPolyTime
      (fun q : ECCInstance × (List ℕ × ℕ) ↦
        (distinctVerts q.1.graph).filter fun v ↦ decide (v ∈ q.2.1))
      encXE (encList encNat) :=
    ComputableInPolyTime.filterWithInput
      (test := fun (q : ECCInstance × (List ℕ × ℕ)) (v : ℕ) ↦ decide (v ∈ q.2.1))
      hV_xe
      (ComputableInPolyTime.decide_mem
        (he1_xe.comp (ComputableInPolyTime.fst encXE encNat))
        (ComputableInPolyTime.snd encXE encNat))
  have hrank : ComputableInPolyTime
      (fun q : ECCInstance × (List ℕ × ℕ) ↦
        ((distinctVerts q.1.graph).filter fun v ↦ decide (v ∈ q.2.1)).length)
      encXE encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encNat).comp hflt)
  have hmul : ComputableInPolyTime
      (fun q : ECCInstance × (List ℕ × ℕ) ↦
        ((distinctVerts q.1.graph).filter fun v ↦ decide (v ∈ q.2.1)).length * q.1.t)
      encXE encNat :=
    ComputableInPolyTime.binary_mul.comp
      (hrank.prod (ht.comp (ComputableInPolyTime.fst encECCInstance encColoredEdge)))
  have hle_e := ComputableInPolyTime.binary_le'
    (hn'.comp (ComputableInPolyTime.fst encECCInstance encColoredEdge)) hmul
  have hany : ComputableInPolyTime
      (fun x : ECCInstance ↦ x.graph.edges.any fun e ↦
        decide ((removeEasyNodesLocal x).graph.vertices.length ≤
          ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t))
      encECCInstance encBool :=
    ComputableInPolyTime.anyWithInput
      (test := fun (x : ECCInstance) (e : List ℕ × ℕ) ↦
        decide ((removeEasyNodesLocal x).graph.vertices.length ≤
          ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t))
      (computableInPolyTime_encodedHypergraph_edges hH) hle_e
  have hz : ComputableInPolyTime
      (fun x : ECCInstance ↦ decide ((removeEasyNodesLocal x).graph.vertices.length = 0))
      encECCInstance encBool := by
    have h := ComputableInPolyTime.binary_le' hn' (.const 0)
    have heq : (fun x : ECCInstance ↦
        decide ((removeEasyNodesLocal x).graph.vertices.length ≤ 0)) =
        (fun x : ECCInstance ↦
          decide ((removeEasyNodesLocal x).graph.vertices.length = 0)) := by
      funext x; simp
    exact heq ▸ h
  have hok : ComputableInPolyTime
      (fun x : ECCInstance ↦
        decide ((removeEasyNodesLocal x).graph.vertices.length = 0) ||
          x.graph.edges.any fun e ↦
            decide ((removeEasyNodesLocal x).graph.vertices.length ≤
              ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t))
      encECCInstance encBool := by
    have h := ComputableInPolyTime.ite' hz (.const true) hany
    have heq : (fun x : ECCInstance ↦
        if decide ((removeEasyNodesLocal x).graph.vertices.length = 0) = true then true
        else x.graph.edges.any fun e ↦
          decide ((removeEasyNodesLocal x).graph.vertices.length ≤
            ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t)) =
        (fun x : ECCInstance ↦
          decide ((removeEasyNodesLocal x).graph.vertices.length = 0) ||
            x.graph.edges.any fun e ↦
              decide ((removeEasyNodesLocal x).graph.vertices.length ≤
                ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t)) := by
      funext x
      cases decide ((removeEasyNodesLocal x).graph.vertices.length = 0) <;> rfl
    exact heq ▸ h
  exact ComputableInPolyTime.ite' hok hx' (.const (kernelTrivialNo 1))

/-- `globalVertexKernel` is computable in polynomial time (Theorem 5.7). -/
theorem computableInPolyTime_globalVertexKernel :
    ComputableInPolyTime globalVertexKernel encECCInstance encECCInstance := by
  have hH := computableInPolyTime_eccInstance_graph ComputableInPolyTime.id'
  have ht := computableInPolyTime_eccInstance_t ComputableInPolyTime.id'
  have hb := computableInPolyTime_eccInstance_b ComputableInPolyTime.id'
  have hx' := computableInPolyTime_removeEasyNodesGlobalRobust
  have hn' : ComputableInPolyTime
      (fun x : ECCInstance ↦ (removeEasyNodesGlobalRobust x).graph.vertices.length)
      encECCInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_encodedHypergraph_vertices
          (computableInPolyTime_eccInstance_graph hx')))
  let encXE := encPair encECCInstance encColoredEdge
  have hV_xe := (computableInPolyTime_distinctVerts.comp hH).comp
    (ComputableInPolyTime.fst encECCInstance encColoredEdge)
  have he1_xe := (ComputableInPolyTime.fst (encList encNat) encNat).comp
    (ComputableInPolyTime.snd encECCInstance encColoredEdge)
  have hflt : ComputableInPolyTime
      (fun q : ECCInstance × (List ℕ × ℕ) ↦
        (distinctVerts q.1.graph).filter fun v ↦ decide (v ∈ q.2.1))
      encXE (encList encNat) :=
    ComputableInPolyTime.filterWithInput
      (test := fun (q : ECCInstance × (List ℕ × ℕ)) (v : ℕ) ↦ decide (v ∈ q.2.1))
      hV_xe
      (ComputableInPolyTime.decide_mem
        (he1_xe.comp (ComputableInPolyTime.fst encXE encNat))
        (ComputableInPolyTime.snd encXE encNat))
  have hrank : ComputableInPolyTime
      (fun q : ECCInstance × (List ℕ × ℕ) ↦
        ((distinctVerts q.1.graph).filter fun v ↦ decide (v ∈ q.2.1)).length)
      encXE encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encNat).comp hflt)
  have hmul : ComputableInPolyTime
      (fun q : ECCInstance × (List ℕ × ℕ) ↦
        ((distinctVerts q.1.graph).filter fun v ↦ decide (v ∈ q.2.1)).length * q.1.t)
      encXE encNat :=
    ComputableInPolyTime.binary_mul.comp
      (hrank.prod (ht.comp (ComputableInPolyTime.fst encECCInstance encColoredEdge)))
  have hrhs := ComputableInPolyTime.binary_add' hmul
    (hb.comp (ComputableInPolyTime.fst encECCInstance encColoredEdge))
  have hle_e := ComputableInPolyTime.binary_le'
    (hn'.comp (ComputableInPolyTime.fst encECCInstance encColoredEdge)) hrhs
  have hany : ComputableInPolyTime
      (fun x : ECCInstance ↦ x.graph.edges.any fun e ↦
        decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤
          ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t + x.b))
      encECCInstance encBool :=
    ComputableInPolyTime.anyWithInput
      (test := fun (x : ECCInstance) (e : List ℕ × ℕ) ↦
        decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤
          ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t + x.b))
      (computableInPolyTime_encodedHypergraph_edges hH) hle_e
  have hleb := ComputableInPolyTime.binary_le' hn' hb
  have hok : ComputableInPolyTime
      (fun x : ECCInstance ↦
        decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤ x.b) ||
          x.graph.edges.any fun e ↦
            decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤
              ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t + x.b))
      encECCInstance encBool := by
    have h := ComputableInPolyTime.ite' hleb (.const true) hany
    have heq : (fun x : ECCInstance ↦
        if decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤ x.b) = true then true
        else x.graph.edges.any fun e ↦
          decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤
            ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t + x.b)) =
        (fun x : ECCInstance ↦
          decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤ x.b) ||
            x.graph.edges.any fun e ↦
              decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤
                ((distinctVerts x.graph).filter fun v ↦ decide (v ∈ e.1)).length * x.t + x.b)) := by
      funext x
      cases decide ((removeEasyNodesGlobalRobust x).graph.vertices.length ≤ x.b) <;> rfl
    exact heq ▸ h
  exact ComputableInPolyTime.ite' hok hx' (.const (kernelTrivialNo 0))

/-! ### Formal `HasKernel` certificates in `t + b` -/

/-- `LocalECC` admits a formal kernel (`Cslib.Complexity.HasKernel`) parameterized by `t + b`. -/
theorem LocalECC_hasKernel : HasKernel encECCInstance (fun x ↦ x.t + x.b) LocalECC :=
  hasKernel_of_mem_FPT LocalECC_mem_FPT

/-- `GlobalECC` admits a formal kernel (`Cslib.Complexity.HasKernel`) parameterized by `t + b`. -/
theorem GlobalECC_hasKernel : HasKernel encECCInstance (fun x ↦ x.t + x.b) GlobalECC :=
  hasKernel_of_mem_FPT GlobalECC_mem_FPT

/-- `RobustECC` admits a formal kernel (`Cslib.Complexity.HasKernel`) parameterized by `t + b`. -/
theorem RobustECC_hasKernel : HasKernel encECCInstance (fun x ↦ x.t + x.b) RobustECC :=
  hasKernel_of_mem_FPT RobustECC_mem_FPT

/-! ### Non-degenerate triangle-hypergraph witnesses -/

/-- Concrete 3-vertex, 3-edge, 3-color triangle hypergraph `H₃` (`r = 2`, `k = 3`, every vertex
has chromatic degree `2`), witnessing non-vacuity of Local, Global, and Robust ECC. -/
def triangleHypergraph : EncodedHypergraph :=
  ⟨[0, 1, 2], [([0, 1], 0), ([1, 2], 1), ([2, 0], 2)]⟩

/-- Non-degenerate YES witness for `LocalECC` (`H₃`, `t = 2`, `b = 1`). -/
theorem triangle_mem_LocalECC : (⟨triangleHypergraph, 2, 1⟩ : ECCInstance) ∈ LocalECC := by
  rw [mem_LocalECC_iff, EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges]
  let X : Finset (Fin triangleHypergraph.edges.length) := {⟨0, by decide⟩, ⟨1, by decide⟩}
  refine ⟨X, by rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.subset_univ _,
    by decide, ?_⟩
  rw [EdgeColoredHypergraph.canSatisfyLocal_iff]
  intro v _
  rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
  have hsub : (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).incColors v ⊆ {2} := by
    intro c hc
    obtain ⟨e, he_del, -, rfl⟩ := (EdgeColoredHypergraph.mem_incColors_iff _).1 hc
    have he_not := ((EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 he_del).2
    rw [EdgeColoredHypergraph.deleteEdges_color,
      EncodedHypergraph.toEdgeColoredHypergraph_color]
    fin_cases e
    · exact absurd (by simp [X]) he_not
    · exact absurd (by simp [X]) he_not
    · simp [triangleHypergraph]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Non-degenerate YES witness for `GlobalECC` (`H₃`, `t = 1`, `b = 1`). -/
theorem triangle_mem_GlobalECC : (⟨triangleHypergraph, 1, 1⟩ : ECCInstance) ∈ GlobalECC := by
  rw [mem_GlobalECC_iff, EdgeColoredHypergraph.hasGlobalSolution_iff_exists_deleteEdges]
  let X : Finset (Fin triangleHypergraph.edges.length) := {⟨0, by decide⟩}
  refine ⟨X, by rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.subset_univ _,
    by decide, ?_⟩
  rw [EdgeColoredHypergraph.canSatisfyGlobal_iff _ _
    (by rw [EdgeColoredHypergraph.deleteEdges_colors]; exact triangleHypergraph.colors_nonempty)]
  have h0 : (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree 0 ≤ 1 := by
    rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
    have hsub : (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).incColors 0 ⊆ {2} := by
      intro c hc
      obtain ⟨e, he_del, hv_inc, rfl⟩ := (EdgeColoredHypergraph.mem_incColors_iff _).1 hc
      have he_not := ((EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 he_del).2
      rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
        EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hv_inc
      rw [EdgeColoredHypergraph.deleteEdges_color,
        EncodedHypergraph.toEdgeColoredHypergraph_color]
      fin_cases e
      · exact absurd (by simp [X]) he_not
      · simp [triangleHypergraph] at hv_inc
      · simp [triangleHypergraph]
    exact (Finset.card_le_card hsub).trans (by simp)
  have h1 : (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree 1 ≤ 1 := by
    rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
    have hsub : (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).incColors 1 ⊆ {1} := by
      intro c hc
      obtain ⟨e, he_del, hv_inc, rfl⟩ := (EdgeColoredHypergraph.mem_incColors_iff _).1 hc
      have he_not := ((EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 he_del).2
      rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
        EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hv_inc
      rw [EdgeColoredHypergraph.deleteEdges_color,
        EncodedHypergraph.toEdgeColoredHypergraph_color]
      fin_cases e
      · exact absurd (by simp [X]) he_not
      · simp [triangleHypergraph]
      · simp [triangleHypergraph] at hv_inc
    exact (Finset.card_le_card hsub).trans (by simp)
  have h2 : (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree 2 ≤ 2 := by
    rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
    have hsub :
        (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).incColors 2 ⊆ {1, 2} := by
      intro c hc
      obtain ⟨e, he_del, -, rfl⟩ := (EdgeColoredHypergraph.mem_incColors_iff _).1 hc
      have he_not := ((EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 he_del).2
      rw [EdgeColoredHypergraph.deleteEdges_color,
        EncodedHypergraph.toEdgeColoredHypergraph_color]
      fin_cases e
      · exact absurd (by simp [X]) he_not
      · simp [triangleHypergraph]
      · simp [triangleHypergraph]
    exact (Finset.card_le_card hsub).trans (by decide)
  rw [EdgeColoredHypergraph.deleteEdges_verts, EncodedHypergraph.toEdgeColoredHypergraph_verts]
  change ∑ v ∈ ({0, 1, 2} : Finset ℕ),
    ((triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v - 1) ≤ 1
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  omega

/-- Non-degenerate YES witness for `RobustECC` (`H₃`, `t = 1`, `b = 1`). -/
theorem triangle_mem_RobustECC : (⟨triangleHypergraph, 1, 1⟩ : ECCInstance) ∈ RobustECC := by
  rw [mem_RobustECC_iff, EdgeColoredHypergraph.hasRobustSolution_iff_exists_deleteEdges]
  let X : Finset (Fin triangleHypergraph.edges.length) := {⟨0, by decide⟩}
  refine ⟨X, by rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.subset_univ _,
    by decide, ?_⟩
  rw [EdgeColoredHypergraph.canSatisfyRobust_iff _ _
    (by rw [EdgeColoredHypergraph.deleteEdges_colors]; exact triangleHypergraph.colors_nonempty)]
  have hsub : @Finset.filter ℕ
      (fun v ↦ 2 ≤ (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v)
      (Classical.decPred _)
      (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).verts ⊆ {2} := by
    intro v hv
    rw [@Finset.mem_filter _ _ (Classical.decPred _), EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv
    have hdeg_le : ∀ w ∈ ({0, 1} : Finset ℕ),
        (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree w ≤ 1 := by
      intro w hw
      rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
      rcases Finset.mem_insert.1 hw with rfl | hw'
      · have hs :
            (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).incColors 0 ⊆ {2} := by
          intro c hc
          obtain ⟨e, he_del, hv_inc, rfl⟩ := (EdgeColoredHypergraph.mem_incColors_iff _).1 hc
          have he_not := ((EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 he_del).2
          rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
            EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hv_inc
          rw [EdgeColoredHypergraph.deleteEdges_color,
            EncodedHypergraph.toEdgeColoredHypergraph_color]
          fin_cases e
          · exact absurd (by simp [X]) he_not
          · simp [triangleHypergraph] at hv_inc
          · simp [triangleHypergraph]
        exact (Finset.card_le_card hs).trans (by simp)
      · rw [Finset.mem_singleton.1 hw']
        have hs :
            (triangleHypergraph.toEdgeColoredHypergraph.deleteEdges X).incColors 1 ⊆ {1} := by
          intro c hc
          obtain ⟨e, he_del, hv_inc, rfl⟩ := (EdgeColoredHypergraph.mem_incColors_iff _).1 hc
          have he_not := ((EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 he_del).2
          rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
            EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hv_inc
          rw [EdgeColoredHypergraph.deleteEdges_color,
            EncodedHypergraph.toEdgeColoredHypergraph_color]
          fin_cases e
          · exact absurd (by simp [X]) he_not
          · simp [triangleHypergraph]
          · simp [triangleHypergraph] at hv_inc
        exact (Finset.card_le_card hs).trans (by simp)
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by simpa [triangleHypergraph] using hv.1) with
      rfl | rfl | rfl
    · exact absurd hv.2 (by have := hdeg_le 0 (by decide); omega)
    · exact absurd hv.2 (by have := hdeg_le 1 (by decide); omega)
    · simp
  exact (Finset.card_le_card hsub).trans (by simp)

end Papers.arxiv_2305_17598
