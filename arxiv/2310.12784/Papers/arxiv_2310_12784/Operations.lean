module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhuang Xiong, "The nullity of the net Laplacian matrix of a signed graph", arXiv:2310.12784 (v1),
https://arxiv.org/abs/2310.12784v1. Original paper copyright (c) 2023 Zhuang Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Papers.arxiv_2310_12784.Preliminaries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Net Laplacian Nullity Under Trees, Unicyclic Graphs, Cut Edges, and Coalescence

Formalization of the Section 3 preparation lemmas and corollary (lines 147–256) of Zhuang Xiong,
*The nullity of the net Laplacian matrix of a signed graph*
(`Nullity_N_Signed_graph.tex`, `arXiv:2310.12784v1`), placed
inside `Papers.arxiv_2310_12784`.

## Main declarations

- **Signed trees and unicyclic graphs**:
  - `netLapNullity_eq_one_of_isTree`, `netLapNullity_eq_one_of_isUnicyclic`,
    `netLapNullity_eq_two_of_isUnicyclic`, `netLapNullity_of_isUnicyclic`.
- **Cut edges and bridges**:
  - `netLapNullity_cutEdge_ge`, `netLapNullity_isBridge_ge`.
- **Vertex coalescence and pendant-tree pruning**:
  - `netLapNullity_coalesce_eq`, `netLapNullity_coalescenceDecomp`,
    `netLapNullity_coalesce_tree_left`, `netLapNullity_coalesce_tree_right`,
    `netLapNullity_eq_left_of_isTree`, `netLapNullity_eq_right_of_isTree`.

## Source correspondence

Corresponds to Section 3 (`\label{sec:proof}`, lines 147–256) of
`Nullity_N_Signed_graph.tex` (`arXiv:2310.12784v1`):
- `\label{lem:tree}`: `netLapNullity_eq_one_of_isTree`.
- `\label{lem:unicyc}`: `netLapNullity_eq_one_of_isUnicyclic`,
  `netLapNullity_eq_two_of_isUnicyclic`, `netLapNullity_of_isUnicyclic`.
- `\label{lem:cut_edge}`: `netLapNullity_cutEdge_ge`, `netLapNullity_isBridge_ge`.
- `\label{lem:ident}`: `netLapNullity_coalesce_eq`, `netLapNullity_coalescenceDecomp`.
- `\label{col:ident}`: `netLapNullity_coalesce_tree_left`,
  `netLapNullity_coalesce_tree_right`, `netLapNullity_eq_left_of_isTree`,
  `netLapNullity_eq_right_of_isTree`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2310_12784

/-! ### 1. Signed Trees -/

section TreeNullity

/-- Every finite signed graph whose underlying simple graph is a tree has net Laplacian nullity
`1`. -/
theorem netLapNullity_eq_one_of_isTree {V : Type*} [Fintype V] {Γ : SignedSimpleGraph V}
    (hT : Γ.toSimpleGraph.IsTree) : Γ.netLapNullity = 1 := by
  classical
  let _ : Nonempty V := hT.connected.nonempty
  let T₀ : Γ.toSimpleGraph.SpanningTree := ⟨Γ.toSimpleGraph, le_rfl, hT⟩
  have huniq : ∀ T : Γ.toSimpleGraph.SpanningTree, T = T₀ := fun T ↦ by
    apply SimpleGraph.SpanningTree.ext
    have hsub : T.toSimpleGraph.edgeFinset ⊆ Γ.toSimpleGraph.edgeFinset :=
      SimpleGraph.edgeFinset_subset_edgeFinset.mpr T.le
    have hcardT := T.isTree.card_edgeFinset
    have hcardG := hT.card_edgeFinset
    have heq_fin : T.toSimpleGraph.edgeFinset = Γ.toSimpleGraph.edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have heq_set : T.toSimpleGraph.edgeSet = Γ.toSimpleGraph.edgeSet := by
      rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, heq_fin]
    exact SimpleGraph.edgeSet_injective heq_set
  rw [Γ.netLapNullity_eq_one_iff_sum_spanningTree_ne_zero]
  rw [Finset.sum_eq_single T₀
    (fun T _ hne ↦ absurd (huniq T) hne)
    (fun h ↦ absurd (Finset.mem_univ T₀) h)]
  have hsign := Γ.edgeSetSign_eq_one_or_neg_one (E := T₀.toSimpleGraph.edgeFinsetClassical)
    (by rw [SimpleGraph.coe_edgeFinsetClassical])
  rcases hsign with h1 | hm1
  · simp [h1]
  · simp [hm1]

end TreeNullity

/-! ### 2. Signed Unicyclic Graphs -/

section UnicyclicNullity

private lemma exists_unique_deleted_edge_of_spanningTree {V : Type*} [Fintype V]
    {U : SimpleGraph V} [DecidableRel U.Adj] (hU : U.IsUnicyclic)
    (C : U.SimpleCycle) (T : U.SpanningTree) :
    ∃ e ∈ C.edges, T.toSimpleGraph = U.deleteEdges {e} := by
  classical
  have hsub : T.toSimpleGraph.edgeFinset ⊆ U.edgeFinset :=
    SimpleGraph.edgeFinset_subset_edgeFinset.mpr T.le
  have hcardT := T.isTree.card_edgeFinset
  have hcardU := (SimpleGraph.isUnicyclic_iff.mp hU).2
  have hsdiff : (U.edgeFinset \ T.toSimpleGraph.edgeFinset).card = 1 := by
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨e, he_sdiff⟩ := Finset.card_eq_one.mp hsdiff
  have hT_fin : T.toSimpleGraph.edgeFinset = U.edgeFinset \ {e} := by
    rw [← he_sdiff]
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · intro hx
      exact ⟨hsub hx, fun h ↦ h.2 hx⟩
    · rintro ⟨hxU, hxnot⟩
      by_contra hxT
      exact hxnot ⟨hxU, hxT⟩
  have hT_eq : T.toSimpleGraph = U.deleteEdges {e} := by
    apply SimpleGraph.edgeSet_injective
    ext x
    have hx := Finset.ext_iff.mp hT_fin x
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, Finset.mem_singleton] at hx
    simpa [SimpleGraph.edgeSet_deleteEdges] using hx
  have heC : e ∈ C.edges := by
    by_contra he_notC
    obtain ⟨u, c, hc, hC⟩ := C.exists_ofWalk_eq
    have hc_sub : ∀ e' ∈ c.edges, e' ∈ T.toSimpleGraph.edgeSet := by
      intro e' he'
      have he'U : e' ∈ U.edgeSet := c.edges_subset_edgeSet he'
      have he'_ne : e' ≠ e := by
        intro heq
        apply he_notC
        rw [← hC, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
        exact heq ▸ he'
      rw [hT_eq, SimpleGraph.edgeSet_deleteEdges]
      exact ⟨he'U, by simpa using he'_ne⟩
    exact T.isTree.isAcyclic (c.transfer T.toSimpleGraph hc_sub) (hc.transfer hc_sub)
  exact ⟨e, heC, hT_eq⟩

private noncomputable def spanningTreeEquivCycleEdges {V : Type*} [Fintype V]
    {U : SimpleGraph V} [DecidableRel U.Adj] (hU : U.IsUnicyclic)
    (C : U.SimpleCycle) : U.SpanningTree ≃ C.edges where
  toFun T :=
    let h := exists_unique_deleted_edge_of_spanningTree hU C T
    ⟨h.choose, h.choose_spec.1⟩
  invFun e :=
    ⟨U.deleteEdges {e.1}, U.deleteEdges_le {e.1}, hU.deleteEdge_isTree_of_mem e.2⟩
  left_inv T := by
    apply SimpleGraph.SpanningTree.ext
    exact (exists_unique_deleted_edge_of_spanningTree hU C T).choose_spec.2.symm
  right_inv e := by
    apply Subtype.ext
    let T : U.SpanningTree :=
      ⟨U.deleteEdges {e.1}, U.deleteEdges_le {e.1}, hU.deleteEdge_isTree_of_mem e.2⟩
    have hspec := (exists_unique_deleted_edge_of_spanningTree hU C T).choose_spec.2
    let e' := (exists_unique_deleted_edge_of_spanningTree hU C T).choose
    change e' = e.1
    have heset : (U.deleteEdges {e.1}).edgeSet = (U.deleteEdges {e'}).edgeSet :=
      congrArg SimpleGraph.edgeSet hspec
    have he_U : e.1 ∈ U.edgeSet := C.edges_subset_edgeSet e.2
    have hnot : e.1 ∉ (U.deleteEdges {e'}).edgeSet := by
      rw [← heset, SimpleGraph.edgeSet_deleteEdges]
      simp
    rw [SimpleGraph.edgeSet_deleteEdges] at hnot
    by_contra hne
    exact hnot ⟨he_U, by simpa [eq_comm] using hne⟩

private lemma edgeSetSign_deleteEdges_singleton {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) {e : Sym2 V} (he : e ∈ Γ.toSimpleGraph.edgeSet) :
    Γ.edgeSetSign (Γ.toSimpleGraph.deleteEdges {e}).edgeFinsetClassical =
      Γ.edgeSetSign Γ.toSimpleGraph.edgeFinsetClassical * Γ.edgeSign e := by
  classical
  have hnot : e ∉ (Γ.toSimpleGraph.deleteEdges {e}).edgeFinsetClassical := by
    rw [SimpleGraph.mem_edgeFinsetClassical, SimpleGraph.edgeSet_deleteEdges]
    simp
  have hins : insert e (Γ.toSimpleGraph.deleteEdges {e}).edgeFinsetClassical =
      Γ.toSimpleGraph.edgeFinsetClassical := by
    ext x
    simp only [Finset.mem_insert, SimpleGraph.mem_edgeFinsetClassical,
      SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | hx)
      · exact he
      · exact hx.1
    · intro hx
      by_cases hxe : x = e
      · exact Or.inl hxe
      · exact Or.inr ⟨hx, hxe⟩
  have hprod : Γ.edgeSetSign Γ.toSimpleGraph.edgeFinsetClassical =
      Γ.edgeSign e * Γ.edgeSetSign (Γ.toSimpleGraph.deleteEdges {e}).edgeFinsetClassical := by
    rw [SignedSimpleGraph.edgeSetSign_def, SignedSimpleGraph.edgeSetSign_def, ← hins,
      Finset.prod_insert hnot]
  calc Γ.edgeSetSign (Γ.toSimpleGraph.deleteEdges {e}).edgeFinsetClassical
      = (Γ.edgeSign e * Γ.edgeSign e) *
          Γ.edgeSetSign (Γ.toSimpleGraph.deleteEdges {e}).edgeFinsetClassical := by
        have hsq : Γ.edgeSign e * Γ.edgeSign e = 1 := by
          simpa [sq] using Γ.edgeSign_sq_eq_one he
        rw [hsq, one_mul]
    _ = Γ.edgeSign e *
          (Γ.edgeSign e *
            Γ.edgeSetSign (Γ.toSimpleGraph.deleteEdges {e}).edgeFinsetClassical) := by
        rw [mul_assoc]
    _ = Γ.edgeSetSign Γ.toSimpleGraph.edgeFinsetClassical * Γ.edgeSign e := by
        rw [← hprod, mul_comm]

private lemma sum_spanningTree_edgeSetSign_of_isUnicyclic {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.toSimpleGraph.Adj]
    (hU : Γ.toSimpleGraph.IsUnicyclic) (C : Γ.toSimpleGraph.SimpleCycle) :
    ∑ T : Γ.toSimpleGraph.SpanningTree, Γ.edgeSetSign T.toSimpleGraph.edgeFinsetClassical =
      Γ.edgeSetSign Γ.toSimpleGraph.edgeFinsetClassical *
        ((Γ.posEdgeCount C.edges : ℤ) - (Γ.negEdgeCount C.edges : ℤ)) := by
  have heq_sum :
      ∑ T : Γ.toSimpleGraph.SpanningTree, Γ.edgeSetSign T.toSimpleGraph.edgeFinsetClassical =
        ∑ e : C.edges,
          Γ.edgeSetSign (Γ.toSimpleGraph.deleteEdges {e.1}).edgeFinsetClassical :=
    Fintype.sum_equiv (spanningTreeEquivCycleEdges hU C) _ _ fun T ↦ by
      have hT_eq := (exists_unique_deleted_edge_of_spanningTree hU C T).choose_spec.2
      exact congrArg (fun G : SimpleGraph V ↦ Γ.edgeSetSign G.edgeFinsetClassical) hT_eq
  rw [heq_sum]
  have hterm : ∀ e : C.edges,
      Γ.edgeSetSign (Γ.toSimpleGraph.deleteEdges {e.1}).edgeFinsetClassical =
        Γ.edgeSetSign Γ.toSimpleGraph.edgeFinsetClassical * Γ.edgeSign e.1 := fun e ↦
    edgeSetSign_deleteEdges_singleton Γ (C.edges_subset_edgeSet e.2)
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_coe_sort C.edges]
  rw [SignedSimpleGraph.sum_edgeSign_eq_posEdgeCount_sub_negEdgeCount
    (fun _ he ↦ C.edges_subset_edgeSet he)]

/-- A finite signed unicyclic graph whose unique cycle `C` has unequal numbers of positive and
negative edges (`m⁺(C) ≠ m⁻(C)`) has net Laplacian nullity `1`. -/
theorem netLapNullity_eq_one_of_isUnicyclic {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    [DecidableRel Γ.toSimpleGraph.Adj] (hU : Γ.toSimpleGraph.IsUnicyclic)
    (C : Γ.toSimpleGraph.SimpleCycle) (hne : Γ.posEdgeCount C.edges ≠ Γ.negEdgeCount C.edges) :
    Γ.netLapNullity = 1 := by
  let _ : Nonempty V := (SimpleGraph.isUnicyclic_iff.mp hU).1.nonempty
  rw [Γ.netLapNullity_eq_one_iff_sum_spanningTree_ne_zero,
    sum_spanningTree_edgeSetSign_of_isUnicyclic Γ hU C]
  have hU_sign : Γ.edgeSetSign Γ.toSimpleGraph.edgeFinsetClassical ≠ 0 := by
    have h := Γ.edgeSetSign_eq_one_or_neg_one (E := Γ.toSimpleGraph.edgeFinsetClassical)
      (by rw [SimpleGraph.coe_edgeFinsetClassical])
    rcases h with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hdiff : (Γ.posEdgeCount C.edges : ℤ) - (Γ.negEdgeCount C.edges : ℤ) ≠ 0 := by omega
  exact mul_ne_zero hU_sign hdiff

/-- A finite signed unicyclic graph whose unique cycle `C` has equal numbers of positive and
negative edges (`m⁺(C) = m⁻(C)`) has net Laplacian nullity `2`. -/
theorem netLapNullity_eq_two_of_isUnicyclic {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    [DecidableRel Γ.toSimpleGraph.Adj] (hU : Γ.toSimpleGraph.IsUnicyclic)
    (C : Γ.toSimpleGraph.SimpleCycle) (heq : Γ.posEdgeCount C.edges = Γ.negEdgeCount C.edges) :
    Γ.netLapNullity = 2 := by
  let _ : Nonempty V := (SimpleGraph.isUnicyclic_iff.mp hU).1.nonempty
  have hsum0 : ∑ T : Γ.toSimpleGraph.SpanningTree,
      Γ.edgeSetSign T.toSimpleGraph.edgeFinsetClassical = 0 := by
    rw [sum_spanningTree_edgeSetSign_of_isUnicyclic Γ hU C, heq, sub_self, mul_zero]
  have hne1 : Γ.netLapNullity ≠ 1 := by
    rw [ne_eq, Γ.netLapNullity_eq_one_iff_sum_spanningTree_ne_zero, not_not]
    exact hsum0
  have hge1 : 1 ≤ Γ.netLapNullity := one_le_netLapNullity_of_nonempty Γ
  have hcard_pos : 0 < C.edges.card := by
    have h3 := C.three_le_length
    rw [SimpleGraph.SimpleCycle.length_def] at h3
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hcard_pos
  have htree : (Γ.deleteEdges {e}).toSimpleGraph.IsTree := by
    rw [SignedSimpleGraph.toSimpleGraph_deleteEdges]
    exact hU.deleteEdge_isTree_of_mem he
  have hdel1 : (Γ.deleteEdges {e}).netLapNullity = 1 :=
    netLapNullity_eq_one_of_isTree htree
  have hle : Γ.netLapNullity ≤ (Γ.deleteEdges {e}).netLapNullity + 1 :=
    netLapNullity_deleteEdges_singleton_le Γ e
  omega

/-- Net Laplacian nullity of a finite signed unicyclic graph `Γ` with cycle `C`: equals `1` if
`m⁺(C) ≠ m⁻(C)`, and `2` if `m⁺(C) = m⁻(C)`. -/
theorem netLapNullity_of_isUnicyclic {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    [DecidableRel Γ.toSimpleGraph.Adj] (hU : Γ.toSimpleGraph.IsUnicyclic)
    (C : Γ.toSimpleGraph.SimpleCycle) :
    Γ.netLapNullity = if Γ.posEdgeCount C.edges ≠ Γ.negEdgeCount C.edges then 1 else 2 := by
  split_ifs with hne
  · exact netLapNullity_eq_one_of_isUnicyclic Γ hU C hne
  · exact netLapNullity_eq_two_of_isUnicyclic Γ hU C (not_ne_iff.mp hne)

end UnicyclicNullity

/-! ### 3. Cut Edges and Bridges -/

section CutEdgeAndBridge

private lemma card_filter_eq_zero_succ_le_of_interlacing {n : ℕ} {f g : Fin n → ℝ}
    (hf : Antitone f) (h1 : ∀ i : Fin n, g i ≤ f i)
    (h2 : ∀ {i j : Fin n}, (i : ℕ) + 1 = j → f j ≤ g i) :
    (Finset.univ.filter fun i : Fin n ↦ g i = 0).card ≤
      (Finset.univ.filter fun i : Fin n ↦ f i = 0).card + 1 := by
  let Sf : Finset (Fin n) := Finset.univ.filter fun i ↦ f i = 0
  let Sg : Finset (Fin n) := Finset.univ.filter fun i ↦ g i = 0
  change Sg.card ≤ Sf.card + 1
  by_cases hne : Sg.Nonempty
  · obtain ⟨i₁, hi₁_eq⟩ : ∃ i₁ : Fin n, i₁ = Sg.max' hne := ⟨_, rfl⟩
    have hi₁_mem : i₁ ∈ Sg := hi₁_eq ▸ Finset.max'_mem Sg hne
    have hi₁_g : g i₁ = 0 := (Finset.mem_filter.mp hi₁_mem).2
    have hi₁_max : ∀ k ∈ Sg, k ≤ i₁ := fun k hk ↦ hi₁_eq ▸ Finset.le_max' Sg k hk
    have hinj : (Sg.erase i₁).card ≤ Sf.card := by
      refine Finset.card_le_card_of_injOn
        (fun j ↦ if h : (j : ℕ) + 1 < n then ⟨(j : ℕ) + 1, h⟩ else j)
        (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
      · obtain ⟨hne_j, hj_mem⟩ := Finset.mem_erase.mp hj
        have hj_g : g j = 0 := (Finset.mem_filter.mp hj_mem).2
        have hj_lt : j < i₁ := lt_of_le_of_ne (hi₁_max j hj_mem) hne_j
        have hj_lt' : (j : ℕ) < (i₁ : ℕ) := hj_lt
        have hj1_lt : (j : ℕ) + 1 < n := lt_of_le_of_lt hj_lt' i₁.isLt
        let j'' : Fin n := ⟨(j : ℕ) + 1, hj1_lt⟩
        have hj_succ : (j : ℕ) + 1 = j'' := rfl
        have hle : f j'' ≤ 0 := (h2 hj_succ).trans hj_g.le
        have hge : 0 ≤ f j'' := by
          have hj''_le : j'' ≤ i₁ := Fin.le_def.mpr (by dsimp [j'']; omega)
          exact hi₁_g.symm.le.trans (h1 i₁) |>.trans (hf hj''_le)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        simpa [hj1_lt] using le_antisymm hle hge
      · obtain ⟨hne₁, hj₁_mem⟩ := Finset.mem_erase.mp hj₁
        obtain ⟨hne₂, hj₂_mem⟩ := Finset.mem_erase.mp hj₂
        have hlt₁ : (j₁ : ℕ) + 1 < n :=
          lt_of_le_of_lt (Fin.lt_def.mp (lt_of_le_of_ne (hi₁_max j₁ hj₁_mem) hne₁)) i₁.isLt
        have hlt₂ : (j₂ : ℕ) + 1 < n :=
          lt_of_le_of_lt (Fin.lt_def.mp (lt_of_le_of_ne (hi₁_max j₂ hj₂_mem) hne₂)) i₁.isLt
        have hval := congrArg Fin.val heq
        simp only [hlt₁, ↓reduceDIte, hlt₂] at hval
        exact Fin.ext (by omega)
    have hcard_erase := Finset.card_erase_add_one hi₁_mem
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma deleteEdges_netLapNullity_le_of_pos {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) {e : Sym2 V} (he : e ∈ Γ.toSimpleGraph.edgeSet)
    (hpos : Γ.edgeSign e = 1) :
    (Γ.deleteEdges {e}).netLapNullity ≤ Γ.netLapNullity + 1 := by
  classical
  have hΓ_card : Γ.netLapNullity =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ Γ.netLapEigenvalues i = 0).card := by
    rw [Γ.netLapNullity_eq_card_eigenvalues₀_eq_zero, Fintype.card_subtype]
  have hdel_card : (Γ.deleteEdges {e}).netLapNullity =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        (Γ.deleteEdges {e}).netLapEigenvalues i = 0).card := by
    rw [(Γ.deleteEdges {e}).netLapNullity_eq_card_eigenvalues₀_eq_zero, Fintype.card_subtype]
  obtain ⟨h1, h2⟩ := netLapEigenvalues_interlacing_of_edgeSign_eq_one Γ he hpos
  rw [hΓ_card, hdel_card]
  exact card_filter_eq_zero_succ_le_of_interlacing Γ.netLapEigenvalues_antitone h1 h2

private lemma deleteEdges_netLapNullity_le_of_mem {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) {e : Sym2 V} (he : e ∈ Γ.toSimpleGraph.edgeSet) :
    (Γ.deleteEdges {e}).netLapNullity ≤ Γ.netLapNullity + 1 := by
  rcases Γ.edgeSign_mem_edgeSet he with hpos | hneg
  · exact deleteEdges_netLapNullity_le_of_pos Γ he hpos
  · have he' : e ∈ (-Γ).toSimpleGraph.edgeSet := by simpa using he
    have hpos' : (-Γ).edgeSign e = 1 := by rw [SignedSimpleGraph.edgeSign_neg, hneg]; norm_num
    have h := deleteEdges_netLapNullity_le_of_pos (-Γ) he' hpos'
    rwa [netLapNullity_neg_eq, ← SignedSimpleGraph.neg_deleteEdges_eq,
      netLapNullity_neg_eq] at h

private lemma deleteEdges_induce_eq_of_notMem {V : Type*} (Γ : SignedSimpleGraph V) {u v : V}
    {S : Set V} (hv : v ∉ S) : (Γ.deleteEdges {s(u, v)}).induce S = Γ.induce S := by
  apply SignedSimpleGraph.ext <;> ext x y
  · simp only [SignedSimpleGraph.pos_induce, SignedSimpleGraph.pos_deleteEdges,
      SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    intro _ heq
    have hmem : v ∈ s(x.1, y.1) := heq ▸ Sym2.mem_mk_right u v
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact hv x.2
    · exact hv y.2
  · simp only [SignedSimpleGraph.neg_induce, SignedSimpleGraph.neg_deleteEdges,
      SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    intro _ heq
    have hmem : v ∈ s(x.1, y.1) := heq ▸ Sym2.mem_mk_right u v
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact hv x.2
    · exact hv y.2

/-- Deleting an edge `s(u, v)` whose removal separates `V` into disjoint sets `V₁ ∋ u` and
`V₂ ∋ v` with no remaining cross-edges satisfies `η(Γ[V₁]) + η(Γ[V₂]) - 1 ≤ η(Γ)`. -/
theorem netLapNullity_cutEdge_ge {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V) {u v : V}
    (huv : Γ.toSimpleGraph.Adj u v) {V₁ V₂ : Set V} [Fintype V₁] [Fintype V₂]
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ) (hu : u ∈ V₁) (hv : v ∈ V₂)
    (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, ¬(Γ.deleteEdges {s(u, v)}).toSimpleGraph.Adj x y) :
    (Γ.induce V₁).netLapNullity + (Γ.induce V₂).netLapNullity - 1 ≤ Γ.netLapNullity := by
  have hv1 : v ∉ V₁ := Set.disjoint_right.mp hdisj hv
  have hu2 : u ∉ V₂ := Set.disjoint_left.mp hdisj hu
  have hind1 : (Γ.deleteEdges {s(u, v)}).induce V₁ = Γ.induce V₁ :=
    deleteEdges_induce_eq_of_notMem Γ hv1
  have hind2 : (Γ.deleteEdges {s(u, v)}).induce V₂ = Γ.induce V₂ := by
    rw [Sym2.eq_swap]
    exact deleteEdges_induce_eq_of_notMem Γ hu2
  have hpart := (Γ.deleteEdges {s(u, v)}).netLapNullity_eq_sum_of_partition hdisj huniv hno
  rw [hind1, hind2] at hpart
  have hle := deleteEdges_netLapNullity_le_of_mem Γ ((Γ.toSimpleGraph.mem_edgeSet).mpr huv)
  omega

/-- Bridge specialization of `netLapNullity_cutEdge_ge`: if `s(u, v)` is a bridge of a
connected finite signed graph `Γ`, splitting `V` into the two edge sides `edgeSide u v` and
`edgeSide v u` gives `η(Γ[edgeSide u v]) + η(Γ[edgeSide v u]) - 1 ≤ η(Γ)`. -/
theorem netLapNullity_isBridge_ge {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V) {u v : V}
    (hbr : Γ.toSimpleGraph.IsBridge s(u, v)) (huv : Γ.toSimpleGraph.Adj u v)
    (hconn : Γ.toSimpleGraph.Connected) :
    (Γ.induce (Γ.toSimpleGraph.edgeSide u v : Set V)).netLapNullity +
      (Γ.induce (Γ.toSimpleGraph.edgeSide v u : Set V)).netLapNullity - 1 ≤ Γ.netLapNullity := by
  have hdisj : Disjoint (Γ.toSimpleGraph.edgeSide u v : Set V)
      (Γ.toSimpleGraph.edgeSide v u : Set V) :=
    Finset.disjoint_coe.mpr hbr.disjoint_edgeSide
  have huniv : (Γ.toSimpleGraph.edgeSide u v : Set V) ∪
      (Γ.toSimpleGraph.edgeSide v u : Set V) = Set.univ := by
    ext x
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]
    exact (hconn u x).mem_edgeSide_or_mem_edgeSide
  have hu : u ∈ (Γ.toSimpleGraph.edgeSide u v : Set V) := Γ.toSimpleGraph.self_mem_edgeSide u v
  have hv : v ∈ (Γ.toSimpleGraph.edgeSide v u : Set V) := Γ.toSimpleGraph.self_mem_edgeSide v u
  have hno : ∀ x ∈ (Γ.toSimpleGraph.edgeSide u v : Set V),
      ∀ y ∈ (Γ.toSimpleGraph.edgeSide v u : Set V),
        ¬(Γ.deleteEdges {s(u, v)}).toSimpleGraph.Adj x y := by
    intro x hx y hy hadj
    rw [SignedSimpleGraph.toSimpleGraph_deleteEdges, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff] at hadj
    have hy1 : y ∈ Γ.toSimpleGraph.edgeSide u v :=
      (hadj.1.mem_edgeSide_iff hadj.2).mp (Finset.mem_coe.mp hx)
    exact Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr hy1) hy
  exact netLapNullity_cutEdge_ge Γ huv hdisj huniv hu hv hno

end CutEdgeAndBridge

/-! ### 4. Vertex Coalescence and Pendant-Tree Pruning -/

section CoalescenceAndPruning

/-- Net Laplacian nullity of a pointed vertex coalescence `Γ₁ · Γ₂`:
`η(Γ₁ · Γ₂) = η(Γ₁) + η(Γ₂) - 1`. -/
theorem netLapNullity_coalesce_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype (SignedSimpleGraph.CoalesceVertex u v)] :
    (Γ₁.coalesce Γ₂ u v).netLapNullity = Γ₁.netLapNullity + Γ₂.netLapNullity - 1 :=
  SignedSimpleGraph.netLapNullity_coalesce Γ₁ Γ₂ u v

/-- Net Laplacian nullity of a signed graph decomposed at a cut vertex `w` into `V₁` and `V₂`:
`η(Γ) = η(Γ[V₁]) + η(Γ[V₂]) - 1`. -/
theorem netLapNullity_coalescenceDecomp {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    {w : V} {V₁ V₂ : Set V} [Fintype V₁] [Fintype V₂]
    (h : Γ.IsCoalescenceDecomp w V₁ V₂) :
    Γ.netLapNullity = (Γ.induce V₁).netLapNullity + (Γ.induce V₂).netLapNullity - 1 :=
  h.netLapNullity_eq

/-- Attaching a signed tree `Γ₁` at a vertex preserves the net Laplacian nullity of `Γ₂`:
`η(Γ₁ · Γ₂) = η(Γ₂)`. -/
theorem netLapNullity_coalesce_tree_left {V₁ V₂ : Type*} [Fintype V₂]
    (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype (SignedSimpleGraph.CoalesceVertex u v)] (hT : Γ₁.toSimpleGraph.IsTree) :
    (Γ₁.coalesce Γ₂ u v).netLapNullity = Γ₂.netLapNullity := by
  let _ : Finite V₁ := Finite.of_injective (SignedSimpleGraph.coalesceInl u v)
    (SignedSimpleGraph.coalesceInl_injective u v)
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Nonempty V₂ := ⟨v⟩
  have h1 : Γ₁.netLapNullity = 1 := netLapNullity_eq_one_of_isTree hT
  have h2 : 1 ≤ Γ₂.netLapNullity := one_le_netLapNullity_of_nonempty Γ₂
  have hc := netLapNullity_coalesce_eq Γ₁ Γ₂ u v
  omega

/-- Attaching a signed tree `Γ₂` at a vertex preserves the net Laplacian nullity of `Γ₁`:
`η(Γ₁ · Γ₂) = η(Γ₁)`. -/
theorem netLapNullity_coalesce_tree_right {V₁ V₂ : Type*} [Fintype V₁]
    (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype (SignedSimpleGraph.CoalesceVertex u v)] (hT : Γ₂.toSimpleGraph.IsTree) :
    (Γ₁.coalesce Γ₂ u v).netLapNullity = Γ₁.netLapNullity := by
  let _ : Finite V₂ := Finite.of_injective (SignedSimpleGraph.coalesceInr u v)
    (SignedSimpleGraph.coalesceInr_injective u v)
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let _ : Nonempty V₁ := ⟨u⟩
  have h1 : 1 ≤ Γ₁.netLapNullity := one_le_netLapNullity_of_nonempty Γ₁
  have h2 : Γ₂.netLapNullity = 1 := netLapNullity_eq_one_of_isTree hT
  have hc := netLapNullity_coalesce_eq Γ₁ Γ₂ u v
  omega

/-- In a coalescence decomposition `Γ.IsCoalescenceDecomp w V₁ V₂` where `Γ.induce V₂` is a
tree, `η(Γ) = η(Γ[V₁])`. -/
theorem netLapNullity_eq_left_of_isTree {V : Type*} [Fintype V]
    {Γ : SignedSimpleGraph V} {w : V} {V₁ V₂ : Set V} [Fintype V₁]
    (h : Γ.IsCoalescenceDecomp w V₁ V₂) (hT : (Γ.induce V₂).toSimpleGraph.IsTree) :
    Γ.netLapNullity = (Γ.induce V₁).netLapNullity := by
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let _ : Nonempty V₁ := ⟨⟨w, h.mem_left⟩⟩
  have h1 : 1 ≤ (Γ.induce V₁).netLapNullity := one_le_netLapNullity_of_nonempty (Γ.induce V₁)
  have h2 : (Γ.induce V₂).netLapNullity = 1 := netLapNullity_eq_one_of_isTree hT
  have hc := netLapNullity_coalescenceDecomp Γ h
  omega

/-- In a coalescence decomposition `Γ.IsCoalescenceDecomp w V₁ V₂` where `Γ.induce V₁` is a
tree, `η(Γ) = η(Γ[V₂])`. -/
theorem netLapNullity_eq_right_of_isTree {V : Type*} [Fintype V]
    {Γ : SignedSimpleGraph V} {w : V} {V₁ V₂ : Set V} [Fintype V₂]
    (h : Γ.IsCoalescenceDecomp w V₁ V₂) (hT : (Γ.induce V₁).toSimpleGraph.IsTree) :
    Γ.netLapNullity = (Γ.induce V₂).netLapNullity := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Nonempty V₂ := ⟨⟨w, h.mem_right⟩⟩
  have h1 : (Γ.induce V₁).netLapNullity = 1 := netLapNullity_eq_one_of_isTree hT
  have h2 : 1 ≤ (Γ.induce V₂).netLapNullity := one_le_netLapNullity_of_nonempty (Γ.induce V₂)
  have hc := netLapNullity_coalescenceDecomp Γ h
  omega

end CoalescenceAndPruning

end Papers.arxiv_2310_12784
