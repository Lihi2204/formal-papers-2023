module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Trinity Vittadello, "Transformations
   on hypergraph families", arXiv:2309.13641 (v1), https://arxiv.org/abs/2309.13641v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13641.CombinedExamples
public import Papers.arxiv_2309_13641.HypergraphExamples
public import Papers.arxiv_2309_13641.QuotientEdgeTransforms

/-!
# Source Statement Discrepancies and Counterexamples

This module records self-contained counterexamples on canonical `FinHypergraph`,
`Set.SymmDiffSpace`, `HyperedgeSpace`, and `ComponentSpace` carriers documenting four
statement-level hypotheses needed
in Sean Trinity Vittadello, *Transformations on hypergraph families* (`arXiv:2309.13641v1`,
`main.tex`), proved under standard Lean axioms:

1. **Domain membership `W ∈ 𝔛` for hypergraph addition/deletion (`\label{prop:HadT}`,
   `main.tex`, lines 676–690)**: `erratum_propHadT_counterexample` constructs connected
   vertex-disjoint single-edge hypergraphs `W` and `B` on `Fin 4`, `X := W.oplus B`, and the
   finite family `𝔛 := {FinHypergraph.null, B, X}` with `W ≠ FinHypergraph.null` and
   `FinHypergraph.null ∈ 𝔛`, showing `¬ hypergraphXorDist W ⊆ (partialHypergraphXor W 𝔛).dom`
   and more strongly that no subset `S` makes `(partialHypergraphXor W 𝔛, S)` a hypergraph
   transformation. The companion module `HypergraphExamples` supplies the explicit hypothesis
   `W ∈ 𝔛` in `hypergraphXorHT`.
2. **Non-containment / non-disjointness condition for combined hypergraph–hyperedge addition
   (`\label{prop:HGHEtadd}`, `main.tex`, lines 765–779)**: `erratum_propHGHEtadd_counterexample`
   constructs a connected two-edge hypergraph `W` on `{2, 3, 4} ⊆ Fin 5`, a connected single-edge
   hypergraph `X` on `{0, 1}`, a bridging candidate edge `e24` on `{2, 4}` (`H := {e24}`), and
   `𝔛 := {FinHypergraph.null, X}` satisfying all stated hypotheses (`H.Nonempty`,
   `W ≠ FinHypergraph.null`, `∀ Y ∈ 𝔛, W.VertDisjoint Y`, and `IsWHClosedAdd H W 𝔛`) while
   `(partialCombinedAdd H W 𝔛, combinedAddDist H W 𝔛)` fails to be a hypergraph transformation
   because `⋃ H ⊆ V(W)` and `Disjoint H W.edges`. The companion module `CombinedExamples` proves
   the sharp necessary and sufficient condition `isHypergraphTransform_partialCombinedAdd_iff`.
3. **Finiteness requirement for singleton `ZMod 2`-bases of full power-set spaces (`main.tex`,
   lines 552–554 and 656–658)**: `symmDiffSpace_univ_notMem_span_singletons`,
   `symmDiffSpace_no_singleton_basis`, and `erratum_symmDiffSpace_singleton_basis_counterexample`
   show that over an infinite index set, `⟨Set.univ⟩` lies outside the `ZMod 2`-linear span of all
   singletons (since finite subsets form a `ZMod 2`-submodule), so neither
   `HyperedgeSpace ℕ Unit false`, `HyperedgeSpace (Fin 2) ℕ false`, nor
   `ComponentSpace ℕ Unit false` has a singleton Hamel basis (whereas `FinHyperedgeSpace` and
   `FinComponentSpace`, as well as `HyperedgeSpace` and `ComponentSpace` under
   `[Finite V] [Finite M]`, admit singleton bases).
4. **Finite edge-multiplicity requirement for equivalent-hyperedges addition
   (`\pi_{\widetilde{e}}` and `\label{prop:eHEat}`, `main.tex`, lines 955–991)**:
   `erratum_equivEdges_infinite_counterexample` shows that for `V = Fin 2`, `M = ℕ`, `R = ⊥`,
   the edgeless hypergraph `X` on `{0, 1}`, and `e₀ = ⟨{0, 1}, 0, _⟩`, the set
   `equivEdgesInSet R e₀ X` is infinite, so `(X.edges : Set _) ∆ equivEdgesInSet R e₀ X` is
   infinite and cannot be the edge set of any finite hypergraph in
   `FinHypergraph (Fin 2) ℕ false`. The companion module `QuotientEdgeTransforms` adds
   `[Finite M]` for `partialEquivEdgesAdd` and `equivEdgesHT`.
-/

public section

namespace Papers.arxiv_2309_13641

open scoped Finset symmDiff

/-! ### Item 1: Hypergraph Addition/Deletion Requires `W ∈ 𝔛` -/

section PropHadTCounterexample

private def singleEdgeHG {V : Type*} (vs : Finset V) (hvs : 2 ≤ vs.card) :
    FinHypergraph V Unit false :=
  ⟨vs, {⟨vs, (), hvs⟩}, fun _ h ↦ by rw [Finset.mem_singleton.mp h]⟩

private lemma singleEdgeHG_isConnected {V : Type*} (vs : Finset V) (hvs : 2 ≤ vs.card)
    (hne : vs.Nonempty) : (singleEdgeHG vs hvs).IsConnected :=
  ⟨FinHypergraph.ne_null_iff_verts_nonempty.mpr hne, fun _ hu _ hv ↦
    FinHypergraph.VertConnected.of_mem_edges (Finset.mem_singleton_self _) hu hv⟩

/-- Concrete counterexample on `FinHypergraph (Fin 4) Unit false` showing that the hypergraph
addition/deletion partial transformation `partialHypergraphXor W 𝔛` requires `W ∈ 𝔛`: for
connected vertex-disjoint single-edge hypergraphs `W` on `{0, 1}` and `B` on `{2, 3}`,
`X := W.oplus B`, and `𝔛 := {FinHypergraph.null, B, X}`, we have `W ≠ FinHypergraph.null`,
`FinHypergraph.null ∈ 𝔛`, `B ∈ 𝔛`, `X ∈ 𝔛`, and `W ∉ 𝔛`, while neither `hypergraphXorDist W`
nor any subset `S` makes `(partialHypergraphXor W 𝔛, S)` a hypergraph transformation. -/
theorem erratum_propHadT_counterexample :
    ∃ (W B : FinHypergraph (Fin 4) Unit false),
      let X := W.oplus B
      let 𝔛 : Set (FinHypergraph (Fin 4) Unit false) := {FinHypergraph.null, B, X}
      W.verts = {0, 1} ∧ B.verts = {2, 3} ∧
      W.IsConnected ∧ W ≠ FinHypergraph.null ∧ B.IsConnected ∧ W.VertDisjoint B ∧
      FinHypergraph.null ∈ 𝔛 ∧ B ∈ 𝔛 ∧ X ∈ 𝔛 ∧ W ∉ 𝔛 ∧
      ¬ hypergraphXorDist W ⊆ (partialHypergraphXor W 𝔛).dom ∧
      ¬ IsHypergraphTransform (partialHypergraphXor W 𝔛) (hypergraphXorDist W) ∧
      ∀ S : Set (FinHypergraph (Fin 4) Unit false),
        ¬ IsHypergraphTransform (partialHypergraphXor W 𝔛) S := by
  let W := singleEdgeHG ({0, 1} : Finset (Fin 4)) (by decide)
  let B := singleEdgeHG ({2, 3} : Finset (Fin 4)) (by decide)
  let X := W.oplus B
  let 𝔛 : Set (FinHypergraph (Fin 4) Unit false) := {FinHypergraph.null, B, X}
  have hWconn : W.IsConnected := singleEdgeHG_isConnected {0, 1} (by decide) ⟨0, by decide⟩
  have hBconn : B.IsConnected := singleEdgeHG_isConnected {2, 3} (by decide) ⟨2, by decide⟩
  have hWne : W ≠ FinHypergraph.null := hWconn.1
  have hWB : W.VertDisjoint B := by rw [FinHypergraph.vertDisjoint_iff]; decide
  have h0mem : FinHypergraph.null ∈ 𝔛 := Or.inl rfl
  have hBmem : B ∈ 𝔛 := Or.inr (Or.inl rfl)
  have hXmem : X ∈ 𝔛 := Or.inr (Or.inr rfl)
  have hWnotMem : W ∉ 𝔛 := by
    rintro (h0 | hB | hX)
    · exact hWne h0
    · have h0B : (0 : Fin 4) ∈ B.verts := hB ▸ (by decide : (0 : Fin 4) ∈ W.verts)
      revert h0B; decide
    · have h2W : (2 : Fin 4) ∈ W.verts := hX.symm ▸
        (by simp [X, FinHypergraph.oplus_eq_union, B, singleEdgeHG] : (2 : Fin 4) ∈ X.verts)
      revert h2W; decide
  have hnsubDom : ¬ hypergraphXorDist W ⊆ (partialHypergraphXor W 𝔛).dom := fun hsub ↦
    hWnotMem (partialHypergraphXor_dom W 𝔛 ▸ hsub (mem_hypergraphXorDist_iff.mpr (Or.inr rfl)))
  have hnoHT : ∀ S : Set (FinHypergraph (Fin 4) Unit false),
      ¬ IsHypergraphTransform (partialHypergraphXor W 𝔛) S := by
    intro S hHT
    let T' : HypergraphTransform (Fin 4) Unit false := ⟨partialHypergraphXor W 𝔛, S, hHT⟩
    have hTdom : T'.dom = 𝔛 := partialHypergraphXor_dom W 𝔛
    have hS_dist : S ⊆ hypergraphXorDist W := hypergraphXorHT_dist_greatest (T' := T') rfl
    have hS_dom : S ⊆ 𝔛 := hTdom ▸ T'.dist_subset_dom
    have hS_only_null : ∀ U ∈ S, U = FinHypergraph.null := fun U hU ↦
      (mem_hypergraphXorDist_iff.mp (hS_dist hU)).resolve_right fun hUW ↦
        hWnotMem (hUW ▸ hS_dom hU)
    have hW_sub_X : W.components ⊆ X.components := by
      intro C hC
      rw [hWconn.components_eq_singleton, Finset.mem_singleton] at hC
      subst hC
      dsimp only [X]
      rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_components_union_of_vertDisjoint hWB,
        hWconn.components_eq_singleton]
      exact Or.inl (Finset.mem_singleton_self W)
    have hXdom' : X ∈ (partialHypergraphXor W 𝔛).dom :=
      (partialHypergraphXor_dom W 𝔛).symm ▸ hXmem
    have hXdom : X ∈ T'.dom := hXdom'
    have hX_diff : X.directDiff W = B := by
      have hcomm : X = B.oplus W := by
        dsimp only [X]
        rw [FinHypergraph.oplus_eq_union, FinHypergraph.oplus_eq_union, FinHypergraph.union_comm]
      rw [hcomm]
      exact (FinHypergraph.add_directDiff_cancel hWB.symm).symm
    have happlyX : T'.apply X hXdom = B := by
      change (partialHypergraphXor W 𝔛).apply X hXdom' = B
      rw [partialHypergraphXor_apply_eq_directDiff_of_subset hXdom' hW_sub_X, hX_diff]
    have hBX : B ≠ X := fun hEq ↦ by
      have h0B : (0 : Fin 4) ∈ B.verts := hEq ▸
        (by simp [X, FinHypergraph.oplus_eq_union, W, singleEdgeHG] : (0 : Fin 4) ∈ X.verts)
      revert h0B; decide
    have hSX_ne : T'.S_X X hXdom ≠ ∅ := fun hemp ↦
      hBX (happlyX.symm.trans ((T'.apply_eq_self_iff_distSet_eq_empty hXdom).mpr hemp))
    obtain ⟨U, hU⟩ := Finset.nonempty_iff_ne_empty.mpr hSX_ne
    have hUnull : U = FinHypergraph.null := hS_only_null U (T'.S_X_subset_dist hXdom hU)
    subst hUnull
    obtain ⟨_, h0dom, hdisj0⟩ := (T'.mem_S_X_iff hXdom).mp hU
    change ((partialHypergraphXor W 𝔛).apply FinHypergraph.null h0dom).VertDisjoint
      (X.directDiff FinHypergraph.null) at hdisj0
    rw [partialHypergraphXor_apply_null h0dom, FinHypergraph.directDiff_null] at hdisj0
    exact Finset.disjoint_left.mp hdisj0 (by decide : (0 : Fin 4) ∈ W.verts)
      (by simp [X, FinHypergraph.oplus_eq_union, W, singleEdgeHG] : (0 : Fin 4) ∈ X.verts)
  exact ⟨W, B, rfl, rfl, hWconn, hWne, hBconn, hWB, h0mem, hBmem, hXmem, hWnotMem, hnsubDom,
    hnoHT (hypergraphXorDist W), hnoHT⟩

end PropHadTCounterexample

/-! ### Item 2: Combined Addition When `⋃ H ⊆ V(W)` and `Disjoint H W.edges` -/

section PropHGHEtaddCounterexample

/-- Concrete counterexample on `FinHypergraph (Fin 5) Unit false` showing that the combined
hypergraph-hyperedge addition partial transformation `partialCombinedAdd H W 𝔛` with
`combinedAddDist H W 𝔛` is not a hypergraph transformation when `𝔛` is nonempty, every edge of
`H` has its vertices inside `W.verts`, and `H` is disjoint from `W.edges`: here `W` is a
connected two-edge hypergraph on `{2, 3, 4}`, `X` is a connected single-edge hypergraph on
`{0, 1}`, `H` consists of `{2, 4}`, and `𝔛 := {FinHypergraph.null, X}`. -/
theorem erratum_propHGHEtadd_counterexample :
    ∃ (H : Finset (TaggedEdge (Fin 5) Unit false))
      (W X : FinHypergraph (Fin 5) Unit false),
      let 𝔛 : Set (FinHypergraph (Fin 5) Unit false) := {FinHypergraph.null, X}
      H.Nonempty ∧ W.verts = {2, 3, 4} ∧ W.edges.card = 2 ∧
      W.IsConnected ∧ W ≠ FinHypergraph.null ∧
      X.verts = {0, 1} ∧ X.edges.card = 1 ∧ X.IsConnected ∧
      FinHypergraph.null ∈ 𝔛 ∧ X ∈ 𝔛 ∧
      (∀ Y ∈ 𝔛, W.VertDisjoint Y) ∧
      IsWHClosedAdd H W 𝔛 ∧
      ((∀ e ∈ H, e.verts ⊆ W.verts) ∧ Disjoint H W.edges) ∧
      ¬ IsHypergraphTransform (partialCombinedAdd H W 𝔛) (combinedAddDist H W 𝔛) := by
  classical
  let e23 : TaggedEdge (Fin 5) Unit false := ⟨{2, 3}, (), by decide⟩
  let e34 : TaggedEdge (Fin 5) Unit false := ⟨{3, 4}, (), by decide⟩
  let e24 : TaggedEdge (Fin 5) Unit false := ⟨{2, 4}, (), by decide⟩
  let W : FinHypergraph (Fin 5) Unit false :=
    ⟨{2, 3, 4}, {e23, e34}, fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | h
      · decide
      · rw [Finset.mem_singleton.mp h]; decide⟩
  let X := singleEdgeHG ({0, 1} : Finset (Fin 5)) (by decide)
  let H : Finset (TaggedEdge (Fin 5) Unit false) := {e24}
  let 𝔛 : Set (FinHypergraph (Fin 5) Unit false) := {FinHypergraph.null, X}
  have hH : H.Nonempty := Finset.singleton_nonempty e24
  have he23_ne_e34 : e23 ≠ e34 := fun h ↦ by
    have hv := congrArg TaggedEdge.verts h
    revert hv; decide
  have hWcard : W.edges.card = 2 := Finset.card_pair he23_ne_e34
  have hWne : W ≠ FinHypergraph.null :=
    FinHypergraph.ne_null_iff_verts_nonempty.mpr ⟨3, by decide⟩
  have hWconn3 : ∀ u ∈ W.verts, W.VertConnected u 3 := by
    intro u hu
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact FinHypergraph.VertConnected.of_mem_edges (Finset.mem_insert_self e23 {e34})
        (by decide) (by decide)
    · exact FinHypergraph.VertConnected.refl (by decide)
    · exact FinHypergraph.VertConnected.of_mem_edges
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self e34)) (by decide) (by decide)
  have hWconn : W.IsConnected :=
    ⟨hWne, fun u hu v hv ↦ (hWconn3 u hu).trans (hWconn3 v hv).symm⟩
  have hXconn : X.IsConnected := singleEdgeHG_isConnected {0, 1} (by decide) ⟨0, by decide⟩
  have hXcard : X.edges.card = 1 := Finset.card_singleton _
  have hdisj : ∀ Y ∈ 𝔛, W.VertDisjoint Y := by
    rintro Y (rfl | hYX)
    · exact FinHypergraph.vertDisjoint_null W
    · rw [Set.mem_singleton_iff.mp hYX, FinHypergraph.vertDisjoint_iff]; decide
  have hHW_sub : ∀ e ∈ H, e.verts ⊆ W.verts := by
    intro e he
    rw [Finset.mem_singleton.mp he]
    decide
  have hHW_disj : Disjoint H W.edges := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · have hv := congrArg TaggedEdge.verts h1; revert hv; decide
    · have hv := congrArg TaggedEdge.verts (Finset.mem_singleton.mp h2); revert hv; decide
  have hclosed : IsWHClosedAdd H W 𝔛 := by
    rw [isWHClosedAdd_iff]
    intro Y hY _ _ hne
    exfalso
    apply hne
    rw [← FinHypergraph.components_eq_empty_iff, Finset.eq_empty_iff_forall_notMem]
    intro C hC
    obtain ⟨hCY, e, heH, hndisj⟩ := FinHypergraph.mem_meetEdges_components_iff.mp hC
    obtain ⟨v, hve, hvC⟩ := Finset.not_disjoint_iff.mp hndisj
    exact Finset.disjoint_left.mp (hdisj Y hY) (hHW_sub e heH hve)
      ((FinHypergraph.mem_components_isStrongSub hCY).1 hvC)
  have hnotHT : ¬ IsHypergraphTransform (partialCombinedAdd H W 𝔛) (combinedAddDist H W 𝔛) := by
    rw [isHypergraphTransform_partialCombinedAdd_iff hWne hdisj hclosed]
    rintro (hempty | ⟨e, he, hnsub⟩ | hndisj)
    · exact Set.notMem_empty X (hempty ▸ Or.inr rfl)
    · exact hnsub (hHW_sub e he)
    · exact hndisj hHW_disj
  exact ⟨H, W, X, hH, rfl, hWcard, hWconn, hWne, rfl, hXcard, hXconn, Or.inl rfl, Or.inr rfl,
    hdisj, hclosed, ⟨hHW_sub, hHW_disj⟩, hnotHT⟩

end PropHGHEtaddCounterexample

/-! ### Item 3: Full Power-Set `Set.SymmDiffSpace` Has No Singleton Basis Over Infinite Types -/

section SymmDiffSpaceCounterexample

/-- Finite subsets of `α` form a `ZMod 2`-submodule of `Set.SymmDiffSpace α`. -/
private def finiteSymmDiffSubmodule (α : Type*) : Submodule (ZMod 2) (Set.SymmDiffSpace α) where
  carrier := { A : Set.SymmDiffSpace α | A.toSet.Finite }
  zero_mem' := by
    change (0 : Set.SymmDiffSpace α).toSet.Finite
    rw [Set.SymmDiffSpace.toSet_zero]
    exact Set.finite_empty
  add_mem' {A B} hA hB := by
    change (A + B).toSet.Finite
    rw [Set.SymmDiffSpace.toSet_add]
    exact (hA.union hB).subset fun x hx ↦
      (Set.mem_symmDiff.mp hx).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  smul_mem' c {A} hA := by
    change (c • A).toSet.Finite
    rw [Set.SymmDiffSpace.toSet_smul]
    split_ifs
    · exact Set.finite_empty
    · exact hA

/-- Over any infinite index type `α`, the full set `⟨Set.univ⟩ : Set.SymmDiffSpace α` does not lie
in the `ZMod 2`-linear span of the singleton sets `⟨{x}⟩`. -/
theorem symmDiffSpace_univ_notMem_span_singletons {α : Type*} [Infinite α] :
    (⟨Set.univ⟩ : Set.SymmDiffSpace α) ∉
      Submodule.span (ZMod 2) (Set.range fun x : α ↦ (⟨{x}⟩ : Set.SymmDiffSpace α)) := by
  intro hmem
  have hle : Submodule.span (ZMod 2) (Set.range fun x : α ↦ (⟨{x}⟩ : Set.SymmDiffSpace α)) ≤
      finiteSymmDiffSubmodule α := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact Set.finite_singleton x
  exact Set.infinite_univ (hle hmem)

/-- Over any infinite index type `α`, the full power-set `ZMod 2`-vector space
`Set.SymmDiffSpace α` admits no `ZMod 2`-basis mapping each `x : α` to the singleton `⟨{x}⟩`. -/
theorem symmDiffSpace_no_singleton_basis {α : Type*} [Infinite α] :
    ¬ ∃ b : Module.Basis α (ZMod 2) (Set.SymmDiffSpace α), ∀ x : α, b x = ⟨{x}⟩ := by
  rintro ⟨b, hb⟩
  have hmem : (⟨Set.univ⟩ : Set.SymmDiffSpace α) ∈ Submodule.span (ZMod 2) (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  rw [congrArg Set.range (funext hb)] at hmem
  exact symmDiffSpace_univ_notMem_span_singletons hmem

private lemma infinite_taggedEdge_nat_unit : Infinite (TaggedEdge ℕ Unit false) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨{0, n + 1}, (), ?_⟩ : TaggedEdge ℕ Unit false)) fun m n h ↦ ?_
  · rw [minEdgeCard_false, Finset.card_pair (Nat.zero_ne_add_one n)]
  · have hverts : ({0, m + 1} : Finset ℕ) = {0, n + 1} := congrArg TaggedEdge.verts h
    have hm : m + 1 ∈ ({0, n + 1} : Finset ℕ) :=
      hverts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (m + 1))
    rcases Finset.mem_insert.mp hm with h0 | hmn
    · exact absurd h0 (Nat.succ_ne_zero m)
    · exact Nat.succ.inj (Finset.mem_singleton.mp hmn)

private lemma infinite_taggedEdge_fin2_nat : Infinite (TaggedEdge (Fin 2) ℕ false) :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨{0, 1}, n, by decide⟩ : TaggedEdge (Fin 2) ℕ false))
    fun _ _ h ↦ congrArg TaggedEdge.label h

private lemma infinite_connHypergraph_nat_unit : Infinite (ConnHypergraph ℕ Unit false) := by
  have hcard : ∀ n : ℕ, 2 ≤ ({0, n + 1} : Finset ℕ).card := fun n ↦ by
    rw [Finset.card_pair (Nat.zero_ne_add_one n)]
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨singleEdgeHG {0, n + 1} (hcard n),
      singleEdgeHG_isConnected {0, n + 1} (hcard n) ⟨0, Finset.mem_insert_self 0 _⟩⟩ :
        ConnHypergraph ℕ Unit false))
    fun m n h ↦ ?_
  have hverts : ({0, m + 1} : Finset ℕ) = {0, n + 1} :=
    congrArg (fun C : ConnHypergraph ℕ Unit false ↦ C.1.verts) h
  have hm : m + 1 ∈ ({0, n + 1} : Finset ℕ) :=
    hverts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (m + 1))
  rcases Finset.mem_insert.mp hm with h0 | hmn
  · exact absurd h0 (Nat.succ_ne_zero m)
  · exact Nat.succ.inj (Finset.mem_singleton.mp hmn)

/-- When the ambient vertex type or hyperedge-label type is infinite, neither the full power-set
hyperedge space (`HyperedgeSpace ℕ Unit false` and `HyperedgeSpace (Fin 2) ℕ false`) nor the full
power-set component space (`ComponentSpace ℕ Unit false`) admits a `ZMod 2`-basis of singletons,
as `⟨Set.univ⟩` lies outside the `ZMod 2`-span of all singletons. -/
theorem erratum_symmDiffSpace_singleton_basis_counterexample :
    (⟨Set.univ⟩ : HyperedgeSpace ℕ Unit false) ∉
      Submodule.span (ZMod 2)
        (Set.range fun e : TaggedEdge ℕ Unit false ↦ (⟨{e}⟩ : HyperedgeSpace ℕ Unit false)) ∧
    (¬ ∃ b : Module.Basis (TaggedEdge ℕ Unit false) (ZMod 2) (HyperedgeSpace ℕ Unit false),
      ∀ e, b e = ⟨{e}⟩) ∧
    (¬ ∃ b : Module.Basis (TaggedEdge (Fin 2) ℕ false) (ZMod 2)
      (HyperedgeSpace (Fin 2) ℕ false), ∀ e, b e = ⟨{e}⟩) ∧
    (⟨Set.univ⟩ : ComponentSpace ℕ Unit false) ∉
      Submodule.span (ZMod 2)
        (Set.range fun C : ConnHypergraph ℕ Unit false ↦ (⟨{C}⟩ : ComponentSpace ℕ Unit false)) ∧
    (¬ ∃ b : Module.Basis (ConnHypergraph ℕ Unit false) (ZMod 2) (ComponentSpace ℕ Unit false),
      ∀ C, b C = ⟨{C}⟩) := by
  have _ : Infinite (TaggedEdge ℕ Unit false) := infinite_taggedEdge_nat_unit
  have _ : Infinite (TaggedEdge (Fin 2) ℕ false) := infinite_taggedEdge_fin2_nat
  have _ : Infinite (ConnHypergraph ℕ Unit false) := infinite_connHypergraph_nat_unit
  exact ⟨symmDiffSpace_univ_notMem_span_singletons, symmDiffSpace_no_singleton_basis,
    symmDiffSpace_no_singleton_basis, symmDiffSpace_univ_notMem_span_singletons,
    symmDiffSpace_no_singleton_basis⟩

end SymmDiffSpaceCounterexample

/-! ### Item 4: Infinite `equivEdgesInSet` Without Finite Edge Multiplicity
(`\pi_{\widetilde{e}}` and `\label{prop:eHEat}`) -/

section EquivEdgesInfiniteCounterexample

/-- When the hyperedge-label type `M = ℕ` is infinite, even on the two-vertex set `V = Fin 2`
under the discrete equivalence relation `R = ⊥` and the edgeless hypergraph `X` on `{0, 1}`, the
set `equivEdgesInSet R e₀ X` of `R`-equivalent hyperedges supported in `X.verts` is infinite, so
the symmetric difference `(X.edges : Set _) ∆ equivEdgesInSet R e₀ X` is infinite and cannot be
realized as the hyperedge set of any finite hypergraph `Y : FinHypergraph (Fin 2) ℕ false`. -/
theorem erratum_equivEdges_infinite_counterexample :
    let R : Setoid (Fin 2) := ⊥
    let X : FinHypergraph (Fin 2) ℕ false :=
      ⟨{0, 1}, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    let e₀ : TaggedEdge (Fin 2) ℕ false := ⟨{0, 1}, 0, by decide⟩
    minEdgeCard false ≤ (e₀.quotientVerts R).card ∧
      (equivEdgesInSet R e₀ X).Nonempty ∧
      Disjoint (equivEdgesInSet R e₀ X) (X.edges : Set (TaggedEdge (Fin 2) ℕ false)) ∧
      (equivEdgesInSet R e₀ X).Infinite ∧
      (symmDiff (X.edges : Set (TaggedEdge (Fin 2) ℕ false))
        (equivEdgesInSet R e₀ X)).Infinite ∧
      ¬ ∃ Y : FinHypergraph (Fin 2) ℕ false,
        (Y.edges : Set (TaggedEdge (Fin 2) ℕ false)) =
          symmDiff (X.edges : Set (TaggedEdge (Fin 2) ℕ false)) (equivEdgesInSet R e₀ X) := by
  classical
  intro R X e₀
  have hq01 : Quotient.mk R (0 : Fin 2) ≠ Quotient.mk R (1 : Fin 2) := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := Quotient.exact h
    exact absurd h01 (by decide)
  have hcard : minEdgeCard false ≤ (e₀.quotientVerts R).card := by
    have himg : e₀.verts.image (Quotient.mk R) =
        {Quotient.mk R (0 : Fin 2), Quotient.mk R (1 : Fin 2)} := by
      ext q; simp [e₀]
    rw [minEdgeCard_false, e₀.quotientVerts_eq_image R, himg, Finset.card_pair hq01]
  let f : ℕ → TaggedEdge (Fin 2) ℕ false := fun n ↦ ⟨{0, 1}, n, by decide⟩
  have hf_mem : ∀ n : ℕ, f n ∈ equivEdgesInSet R e₀ X := fun n ↦ by
    rw [mem_equivEdgesInSet_iff, mem_equivEdges_iff]
    exact ⟨rfl, Finset.Subset.rfl⟩
  have hne : (equivEdgesInSet R e₀ X).Nonempty := ⟨f 0, hf_mem 0⟩
  have hXedges : (X.edges : Set (TaggedEdge (Fin 2) ℕ false)) = ∅ := by simp [X]
  have hdisj :
      Disjoint (equivEdgesInSet R e₀ X) (X.edges : Set (TaggedEdge (Fin 2) ℕ false)) := by
    rw [hXedges]; exact disjoint_bot_right
  have hf_inj : Function.Injective f := fun m n h ↦ congrArg TaggedEdge.label h
  have hinf : (equivEdgesInSet R e₀ X).Infinite :=
    ((Set.infinite_range_iff hf_inj).mpr inferInstance).mono
      (Set.range_subset_iff.mpr hf_mem)
  have hsymm_eq :
      symmDiff (X.edges : Set (TaggedEdge (Fin 2) ℕ false)) (equivEdgesInSet R e₀ X) =
        equivEdgesInSet R e₀ X := by
    rw [hXedges]; ext g; simp [Set.mem_symmDiff]
  have hsymm_inf :
      (symmDiff (X.edges : Set (TaggedEdge (Fin 2) ℕ false))
        (equivEdgesInSet R e₀ X)).Infinite :=
    hsymm_eq.symm ▸ hinf
  refine ⟨hcard, hne, hdisj, hinf, hsymm_inf, ?_⟩
  rintro ⟨Y, hY⟩
  exact hsymm_inf (hY ▸ Y.edges.finite_toSet)

end EquivEdgesInfiniteCounterexample

end Papers.arxiv_2309_13641
