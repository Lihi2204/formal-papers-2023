module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "On the maximum
   number of connected induced subgraphs of a graph", arXiv:2303.01964 (v1),
   https://arxiv.org/abs/2303.01964v1. Original paper copyright (c) 2023 Audace A. V. Dossou-Olory,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2303_01964.PendantFamilies

import Mathlib.Tactic.Ring

/-!
# Pendant-Vertex Maximization for Clique-Star Extremal Graphs

This module proves the unique maximization of $\eta(G)$ over connected graphs of fixed order $n$
and prescribed number $b$ of pendant vertices when $b < n - 2$ or $b = n - 1$, realized by
`cliqueStarGraph n b`, together with a concrete non-degenerate order-$5$ realization on
`pathGraph 5`.

## Main declarations

- **Pendant-vertex extremal maximization ($b < n - 2$ or $b = n - 1$)**:
  `connectedInducedSubgraphCount_lt_cliqueStarGraph_of_pendantVertexCount`.
- **Concrete non-degenerate realization on `Fin 5`**:
  `pendantVertexCount_pathGraph_five`,
  `not_nonempty_iso_pathGraph_five_cliqueStarGraph`,
  `connectedInducedSubgraphCount_pathGraph_five_lt_cliqueStarGraph`.

## Source correspondence

- `arXiv:2303.01964v1`:
  - Section 2, lines 317–318: unique maximization of $\eta(G)$ over connected graphs of fixed order
    $n$ and $b < n - 2$ (as well as $b = n - 1$) pendant vertices
    (`connectedInducedSubgraphCount_lt_cliqueStarGraph_of_pendantVertexCount`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01964

open SimpleGraph

/-! ### Pendant-vertex extremal maximization theorems -/

section PendantMaximization

/-- Core supergraph obtained from `G` on `V` by retaining each pendant vertex `x ∈ P` attached to
its unique neighbor `(f x).1 ∈ Pᶜ` while completing `Pᶜ` into a clique. -/
private def coreAttachmentGraph {V : Type*} (P : Set V) (f : P → (Pᶜ : Set V)) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧
    ((u ∉ P ∧ v ∉ P) ∨
      (∃ hu : u ∈ P, (f ⟨u, hu⟩).1 = v) ∨
      (∃ hv : v ∈ P, (f ⟨v, hv⟩).1 = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨hu, hv⟩ | h1 | h2
    · exact .inl ⟨hv, hu⟩
    · exact .inr (.inr h1)
    · exact .inr (.inl h2)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] private lemma coreAttachmentGraph_adj {V : Type*} {P : Set V} {f : P → (Pᶜ : Set V)}
    {u v : V} :
    (coreAttachmentGraph P f).Adj u v ↔ u ≠ v ∧
      ((u ∉ P ∧ v ∉ P) ∨
        (∃ hu : u ∈ P, (f ⟨u, hu⟩).1 = v) ∨
        (∃ hv : v ∈ P, (f ⟨v, hv⟩).1 = u)) := .rfl

private lemma mem_connectedInducedSubgraphSet_coreAttachmentGraph_iff
    {V : Type*} {P : Set V} {f : P → (Pᶜ : Set V)} {S : Set V} :
    S ∈ (connectedInducedSubgraphSet (coreAttachmentGraph P f)) ↔
      (∃ x : P, S = {x.1}) ∨
        ((S ∩ Pᶜ).Nonempty ∧ ∀ x : P, x.1 ∈ S → (f x).1 ∈ S) := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · by_cases hcore : (S ∩ Pᶜ).Nonempty
    · right
      refine ⟨hcore, fun x hxS ↦ ?_⟩
      obtain ⟨c, hcS, hcP⟩ := hcore
      have hxc : x.1 ≠ c := fun h ↦ hcP (h ▸ x.2)
      obtain ⟨q⟩ := (mem_connectedInducedSubgraphSet_iff.mp hS) ⟨x.1, hxS⟩ ⟨c, hcS⟩
      cases q with
      | nil => exact (hxc rfl).elim
      | @cons _ w _ hadj _ =>
        rw [induce_adj, coreAttachmentGraph_adj] at hadj
        rcases hadj.2 with ⟨hxP, _⟩ | ⟨_, hfw⟩ | ⟨hwP, hfw⟩
        · exact (hxP x.2).elim
        · exact hfw ▸ w.2
        · exact ((f ⟨w.1, hwP⟩).2 (hfw ▸ x.2)).elim
    · left
      have hSP : S ⊆ P := fun u hu ↦ by_contra fun huP ↦ hcore ⟨u, hu, huP⟩
      have hind : (coreAttachmentGraph P f).IsIndepSet S := by
        intro u hu v hv _ hadj
        rw [coreAttachmentGraph_adj] at hadj
        rcases hadj.2 with ⟨huP, _⟩ | ⟨huP, hfv⟩ | ⟨hvP, hfu⟩
        · exact huP (hSP hu)
        · exact (f ⟨u, huP⟩).2 (hfv ▸ hSP hv)
        · exact (f ⟨v, hvP⟩).2 (hfu ▸ hSP hu)
      obtain ⟨u, rfl⟩ := (mem_connectedInducedSubgraphSet_iff_of_isIndepSet hind).mp hS
      exact ⟨⟨u, hSP (Set.mem_singleton u)⟩, rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨⟨c, hcS, hcP⟩, hall⟩)
    · exact singleton_mem_connectedInducedSubgraphSet x.1
    · rw [mem_connectedInducedSubgraphSet_iff]
      have hreach : ∀ u : S, ((coreAttachmentGraph P f).induce S).Reachable ⟨c, hcS⟩ u := by
        rintro ⟨u, huS⟩
        by_cases huP : u ∈ P
        · let y := (f ⟨u, huP⟩).1
          have hyS : y ∈ S := hall ⟨u, huP⟩ huS
          have hyP : y ∉ P := (f ⟨u, huP⟩).2
          have huy : ((coreAttachmentGraph P f).induce S).Adj ⟨u, huS⟩ ⟨y, hyS⟩ := by
            rw [induce_adj, coreAttachmentGraph_adj]
            exact ⟨fun h : u = y ↦ hyP (h ▸ huP), .inr (.inl ⟨huP, rfl⟩)⟩
          rcases eq_or_ne c y with hcy | hcy
          · have heq : (⟨c, hcS⟩ : S) = ⟨y, hyS⟩ := Subtype.ext hcy
            exact heq ▸ huy.symm.reachable
          · have hcy_adj : ((coreAttachmentGraph P f).induce S).Adj ⟨c, hcS⟩ ⟨y, hyS⟩ := by
              rw [induce_adj, coreAttachmentGraph_adj]
              exact ⟨hcy, .inl ⟨hcP, hyP⟩⟩
            exact hcy_adj.reachable.trans huy.symm.reachable
        · rcases eq_or_ne c u with hcu | hcu
          · exact (Subtype.ext hcu : (⟨c, hcS⟩ : S) = ⟨u, huS⟩) ▸ .rfl
          · have hcu_adj : ((coreAttachmentGraph P f).induce S).Adj ⟨c, hcS⟩ ⟨u, huS⟩ := by
              rw [induce_adj, coreAttachmentGraph_adj]
              exact ⟨hcu, .inl ⟨hcP, huP⟩⟩
            exact hcu_adj.reachable
      exact (connected_iff _).mpr ⟨fun u w ↦ (hreach u).symm.trans (hreach w), ⟨⟨c, hcS⟩⟩⟩

private lemma connectedInducedSubgraphCount_coreAttachmentGraph_eq
    {V : Type*} [Finite V] (P : Set V) [Fintype P] [Fintype (Pᶜ : Set V)]
    (f : P → (Pᶜ : Set V)) [DecidableEq V] :
    connectedInducedSubgraphCount (coreAttachmentGraph P f) =
      Fintype.card P + (2 ^ Fintype.card (Pᶜ : Set V) - 1) +
        ∑ T : {T : Finset P // T.Nonempty},
          2 ^ (Fintype.card (Pᶜ : Set V) - (T.1.image f).card) := by
  classical
  have := Fintype.ofFinite V
  let Sing : Set (Set V) := {S : Set V | ∃ x : P, S = {x.1}}
  let Core : Set (Set V) := {S : Set V | (S ∩ Pᶜ).Nonempty ∧ ∀ x : P, x.1 ∈ S → (f x).1 ∈ S}
  let EmptyCore : Set (Set V) := {S ∈ Core | Subtype.val ⁻¹' S = (∅ : Set P)}
  let NonemptyCore : Set (Set V) := {S ∈ Core | (Subtype.val ⁻¹' S : Set P).Nonempty}
  have hset : (connectedInducedSubgraphSet (coreAttachmentGraph P f)) = Sing ∪ Core := by
    ext S; exact mem_connectedInducedSubgraphSet_coreAttachmentGraph_iff
  have hdisj : Disjoint Sing Core := by
    rw [Set.disjoint_left]
    rintro S ⟨x, rfl⟩ ⟨⟨c, hc_eq, hcP⟩, _⟩
    exact hcP (Set.mem_singleton_iff.mp hc_eq ▸ x.2)
  have hSing_card : Nat.card Sing = Fintype.card P := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun S ↦ S.2.choose
        invFun := fun x : P ↦ ⟨{x.1}, ⟨x, rfl⟩⟩
        left_inv := fun S ↦ Subtype.ext S.2.choose_spec.symm
        right_inv := fun x ↦ Subtype.ext (Set.singleton_injective
          (⟨{x.1}, ⟨x, rfl⟩⟩ : Sing).2.choose_spec.symm) }
  have hCore_eq : Core = EmptyCore ∪ NonemptyCore := by
    ext S
    simp only [EmptyCore, NonemptyCore, Set.mem_union, Set.mem_sep_iff, Set.nonempty_iff_ne_empty]
    tauto
  have hdisj_Core : Disjoint EmptyCore NonemptyCore := by
    rw [Set.disjoint_left]
    rintro S ⟨_, hE⟩ ⟨_, hNE⟩
    exact hNE.ne_empty hE
  have hEmpty_card : Nat.card EmptyCore = 2 ^ Fintype.card (Pᶜ : Set V) - 1 := by
    let eEmpty : EmptyCore ≃ {U : Set (Pᶜ : Set V) | U.Nonempty} :=
      { toFun := fun S ↦ ⟨Subtype.val ⁻¹' S.1,
          let ⟨c, hcS, hcP⟩ := S.2.1.1; ⟨⟨c, hcP⟩, hcS⟩⟩
        invFun := fun U ↦ ⟨Subtype.val '' U.1,
          ⟨⟨let ⟨c, hcU⟩ := U.2; ⟨c.1, ⟨c, hcU, rfl⟩, c.2⟩,
            fun x ⟨c, _, hcx⟩ ↦ (c.2 (hcx ▸ x.2)).elim⟩,
            Set.ext fun x ↦ ⟨fun ⟨c, _, hcx⟩ ↦ (c.2 (hcx ▸ x.2)).elim, False.elim⟩⟩⟩
        left_inv := fun S ↦ Subtype.ext (by
          ext v; dsimp only
          refine ⟨fun ⟨c, hcS, hcv⟩ ↦ hcv ▸ hcS, fun hvS ↦ ?_⟩
          by_cases hvP : v ∈ P
          · have hmem : (⟨v, hvP⟩ : P) ∈ (∅ : Set P) := S.2.2 ▸ hvS
            exact hmem.elim
          · exact ⟨⟨v, hvP⟩, hvS, rfl⟩)
        right_inv := fun U ↦ Subtype.ext (by
          ext c; dsimp only
          exact ⟨fun ⟨c', hc', hcc'⟩ ↦ Subtype.ext hcc' ▸ hc', fun hc ↦ ⟨c, hc, rfl⟩⟩) }
    have hU : Nat.card {U : Set (Pᶜ : Set V) | U.Nonempty} =
        2 ^ Fintype.card (Pᶜ : Set V) - 1 := by
      have heq : {U : Set (Pᶜ : Set V) | U.Nonempty} =
          (connectedInducedSubgraphSet (⊤ : SimpleGraph (Pᶜ : Set V))) :=
        Set.ext fun _ ↦ mem_connectedInducedSubgraphSet_top_iff.symm
      rw [heq, ← connectedInducedSubgraphCount_def, connectedInducedSubgraphCount_top,
        Nat.card_eq_fintype_card]
    rw [Nat.card_congr eEmpty, hU]
  have hNonempty_card : Nat.card NonemptyCore =
      ∑ T : {T : Finset P // T.Nonempty},
        2 ^ (Fintype.card (Pᶜ : Set V) - (T.1.image f).card) := by
    let Fiber := Σ T : {T : Finset P // T.Nonempty},
      {W : Finset (Pᶜ : Set V) // Disjoint W (T.1.image f)}
    let eNonempty : NonemptyCore ≃
        {p : {T : Finset P // T.Nonempty} × Finset (Pᶜ : Set V) // Disjoint p.2 (p.1.1.image f)} :=
      { toFun := fun S ↦
          let T : {T : Finset P // T.Nonempty} := ⟨(Subtype.val ⁻¹' S.1 : Set P).toFinset,
            Set.toFinset_nonempty.mpr S.2.2⟩
          let W : Finset (Pᶜ : Set V) :=
            (Subtype.val ⁻¹' S.1 : Set (Pᶜ : Set V)).toFinset \ (T.1.image f)
          ⟨(T, W), Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_sdiff.mp h).2⟩
        invFun := fun p ↦
          let T := p.1.1
          let W := p.1.2
          let S₀ : Set V := Subtype.val '' (T.1 : Set P) ∪
            Subtype.val '' ((T.1.image f : Finset (Pᶜ : Set V)) : Set (Pᶜ : Set V)) ∪
            Subtype.val '' (W : Set (Pᶜ : Set V))
          ⟨S₀,
            ⟨⟨let ⟨x₀, hx₀⟩ := T.2
              ⟨(f x₀).1, .inl (.inr ⟨f x₀, Finset.mem_image_of_mem f hx₀, rfl⟩), (f x₀).2⟩,
              fun x hx ↦ by
                rcases hx with (⟨x', hx', hxx'⟩ | ⟨c, _, hcx⟩) | ⟨c, _, hcx⟩
                · exact .inl (.inr ⟨f x,
                    Finset.mem_image_of_mem f (Subtype.ext hxx' ▸ hx'), rfl⟩)
                · exact (c.2 (hcx ▸ x.2)).elim
                · exact (c.2 (hcx ▸ x.2)).elim⟩,
            let ⟨x₀, hx₀⟩ := T.2
            ⟨x₀, .inl (.inl ⟨x₀, hx₀, rfl⟩)⟩⟩⟩
        left_inv := fun S ↦ Subtype.ext (by
          ext v
          dsimp only
          simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_toFinset,
            Set.mem_preimage, Finset.mem_sdiff, Finset.mem_image]
          refine ⟨?_, fun hvS ↦ ?_⟩
          · rintro ((⟨x, hxS, rfl⟩ | ⟨c, ⟨x, hxS, rfl⟩, rfl⟩) | ⟨c, ⟨hcS, _⟩, rfl⟩)
            · exact hxS
            · exact S.2.1.2 x hxS
            · exact hcS
          · by_cases hvP : v ∈ P
            · exact .inl (.inl ⟨⟨v, hvP⟩, hvS, rfl⟩)
            · by_cases hvf : ∃ x ∈ S.1, ∃ hx : x ∈ P, f ⟨x, hx⟩ = ⟨v, hvP⟩
              · obtain ⟨x, hxS, hxP, hfx⟩ := hvf
                exact .inl (.inr ⟨⟨v, hvP⟩, ⟨⟨x, hxP⟩, hxS, hfx⟩, rfl⟩)
              · exact .inr ⟨⟨v, hvP⟩, ⟨hvS, fun ⟨x, hxS, hfx⟩ ↦ hvf ⟨x.1, hxS, x.2, hfx⟩⟩, rfl⟩)
        right_inv := fun ⟨⟨T, W⟩, hdisjW⟩ ↦ Subtype.ext (Prod.ext
          (Subtype.ext (by
            ext x
            simp only [Set.mem_toFinset, Set.mem_preimage, Set.mem_union, Set.mem_image,
              Finset.mem_coe]
            refine ⟨?_, fun hx ↦ .inl (.inl ⟨x, hx, rfl⟩)⟩
            rintro ((⟨x', hx', hxx'⟩ | ⟨c, _, hcx⟩) | ⟨c, _, hcx⟩)
            · exact Subtype.ext hxx' ▸ hx'
            · exact (c.2 (hcx ▸ x.2)).elim
            · exact (c.2 (hcx ▸ x.2)).elim))
          (by
            have hT_eq : (Subtype.val ⁻¹' (Subtype.val '' (T.1 : Set P) ∪
                Subtype.val '' ((T.1.image f : Finset (Pᶜ : Set V)) : Set (Pᶜ : Set V)) ∪
                Subtype.val '' (W : Set (Pᶜ : Set V))) : Set P).toFinset = T.1 := by
              ext x
              simp only [Set.mem_toFinset, Set.mem_preimage, Set.mem_union, Set.mem_image,
                Finset.mem_coe]
              refine ⟨?_, fun hx ↦ .inl (.inl ⟨x, hx, rfl⟩)⟩
              rintro ((⟨x', hx', hxx'⟩ | ⟨c, _, hcx⟩) | ⟨c, _, hcx⟩)
              · exact Subtype.ext hxx' ▸ hx'
              · exact (c.2 (hcx ▸ x.2)).elim
              · exact (c.2 (hcx ▸ x.2)).elim
            dsimp only
            rw [hT_eq]
            ext c
            simp only [Finset.mem_sdiff, Set.mem_toFinset, Set.mem_preimage, Set.mem_union,
              Set.mem_image, Finset.mem_coe]
            refine ⟨fun ⟨hc, hnot⟩ ↦ ?_, fun hcW ↦ ⟨.inr ⟨c, hcW, rfl⟩,
              Finset.disjoint_left.mp hdisjW hcW⟩⟩
            rcases hc with (⟨x, _, hxc⟩ | ⟨c', hc', hcc'⟩) | ⟨c', hc', hcc'⟩
            · exact (c.2 (hxc ▸ x.2)).elim
            · exact (hnot (Subtype.ext hcc' ▸ hc')).elim
            · exact Subtype.ext hcc' ▸ hc')) }
    let eFiber : {p : {T : Finset P // T.Nonempty} × Finset (Pᶜ : Set V) //
        Disjoint p.2 (p.1.1.image f)} ≃ Fiber :=
      { toFun := fun ⟨⟨T, W⟩, h⟩ ↦ ⟨T, ⟨W, h⟩⟩
        invFun := fun ⟨T, W⟩ ↦ ⟨(T, W.1), W.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr (eNonempty.trans eFiber), Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have eSub : {W : Finset (Pᶜ : Set V) // Disjoint W (T.1.image f)} ≃
        Finset {y : (Pᶜ : Set V) // y ∉ T.1.image f} :=
      { toFun := fun W ↦ W.1.subtype (· ∉ T.1.image f)
        invFun := fun W ↦ ⟨W.map ⟨Subtype.val, Subtype.val_injective⟩, by
          rw [Finset.disjoint_left]
          rintro y hy
          obtain ⟨⟨y', hy'⟩, _, rfl⟩ := Finset.mem_map.mp hy
          exact hy'⟩
        left_inv := fun W ↦ Subtype.ext (by
          ext y
          simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨z, hzW, hzy⟩ ↦ hzy ▸ hzW,
            fun hyW ↦ ⟨⟨y, Finset.disjoint_left.mp W.2 hyW⟩, hyW, rfl⟩⟩)
        right_inv := fun W ↦ by
          ext ⟨y, hy⟩
          simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨z, hzW, hzy⟩ ↦ (congrArg (· ∈ W) (Subtype.ext hzy)).mp hzW,
            fun hyW ↦ ⟨⟨y, hy⟩, hyW, rfl⟩⟩ }
    rw [Fintype.card_congr eSub, Fintype.card_finset, Fintype.card_subtype_compl,
      Fintype.card_coe]
  rw [connectedInducedSubgraphCount_def, hset, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hSing_card, hCore_eq, Nat.card_coe_set_eq,
    Set.ncard_union_eq hdisj_Core, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    hEmpty_card, hNonempty_card, Nat.add_assoc]


/-- If `f` is constant onto vertex `c₀ ∈ Pᶜ` (or `P` is empty and `c₀ ∈ Pᶜ`), then
`coreAttachmentGraph P f` is isomorphic to `cliqueStarGraph n b`. -/
private noncomputable def coreAttachmentGraphIsoCliqueStarGraph
    {V : Type*} [Fintype V] {P : Set V} [Fintype P] [Fintype (Pᶜ : Set V)]
    {f : P → (Pᶜ : Set V)} {n b : ℕ}
    (hn : Fintype.card V = n) (hb : Fintype.card P = b) (hnb : b + 1 ≤ n)
    (c₀ : (Pᶜ : Set V)) (hconst : ∀ x : P, f x = c₀) :
    coreAttachmentGraph P f ≃g cliqueStarGraph n b := by
  classical
  have hcardPc : Fintype.card (Pᶜ : Set V) = n - b := by
    have hsum := Fintype.card_subtype_compl (· ∈ P)
    change Fintype.card (Pᶜ : Set V) = Fintype.card V - Fintype.card P at hsum
    omega
  have hcard_rest : Fintype.card {y : (Pᶜ : Set V) // y ≠ c₀} = n - b - 1 := by
    have hsum := Fintype.card_subtype_compl (· = c₀)
    have h1 : Fintype.card {y : (Pᶜ : Set V) // y = c₀} = 1 := Fintype.card_unique
    change Fintype.card {y : (Pᶜ : Set V) // y ≠ c₀} =
      Fintype.card (Pᶜ : Set V) - Fintype.card {y : (Pᶜ : Set V) // y = c₀} at hsum
    omega
  let eRest : {y : (Pᶜ : Set V) // y ≠ c₀} ≃ Fin (n - b - 1) :=
    Fintype.equivFinOfCardEq hcard_rest
  let ePend : P ≃ Fin b := Fintype.equivFinOfCardEq hb
  let eUnit : {y : (Pᶜ : Set V) // y = c₀} ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨c₀, rfl⟩,
      left_inv := fun ⟨_, h⟩ ↦ Subtype.ext h.symm, right_inv := fun () ↦ rfl }
  let eSplit : V ≃ Fin b ⊕ (Unit ⊕ Fin (n - b - 1)) :=
    (Equiv.sumCompl (· ∈ P)).symm.trans
      (Equiv.sumCongr ePend
        ((Equiv.sumCompl (· = c₀)).symm.trans (Equiv.sumCongr eUnit eRest)))
  let eFin : (Fin b ⊕ (Unit ⊕ Fin (n - b - 1))) ≃ Fin n :=
    { toFun := fun
        | .inl k => ⟨n - b + k.val, by omega⟩
        | .inr (.inl ()) => ⟨0, by omega⟩
        | .inr (.inr j) => ⟨j.val + 1, by have := j.isLt; omega⟩
      invFun := fun i ↦
        if hi0 : i.val = 0 then .inr (.inl ())
        else if hilt : i.val < n - b then .inr (.inr ⟨i.val - 1, by omega⟩)
        else .inl ⟨i.val - (n - b), by omega⟩
      left_inv := by
        rintro (k | ⟨⟨⟩⟩ | j)
        · have h1 : ¬ n - b + k.val = 0 := by omega
          have h2 : ¬ n - b + k.val < n - b := by omega
          dsimp only; rw [dite_eq_right h1, dite_eq_right h2]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rfl
        · have h1 : ¬ j.val + 1 = 0 := by omega
          have h2 : j.val + 1 < n - b := by have := j.isLt; omega
          dsimp only; rw [dite_eq_right h1, dite_eq_left h2]
          congr 2
      right_inv := fun i ↦ by
        dsimp only
        split_ifs with hi0 hilt
        · exact Fin.ext hi0.symm
        · exact Fin.ext (by dsimp; omega)
        · exact Fin.ext (by dsimp; omega) }
  let eV : V ≃ Fin n := eSplit.trans eFin
  have hsc1_mem : ∀ z : V, ∀ hz : z ∈ P, (Equiv.sumCompl (· ∈ P)).symm z = .inl ⟨z, hz⟩ :=
    fun z hz ↦ (Equiv.sumCompl (· ∈ P)).symm_apply_eq.mpr rfl
  have hsc1_not : ∀ z : V, ∀ hz : z ∉ P, (Equiv.sumCompl (· ∈ P)).symm z = .inr ⟨z, hz⟩ :=
    fun z hz ↦ (Equiv.sumCompl (· ∈ P)).symm_apply_eq.mpr rfl
  have hsc2_eq : (Equiv.sumCompl (· = c₀)).symm c₀ = .inl ⟨c₀, rfl⟩ :=
    (Equiv.sumCompl (· = c₀)).symm_apply_eq.mpr rfl
  have hsc2_ne : ∀ y : (Pᶜ : Set V), ∀ hy : y ≠ c₀,
      (Equiv.sumCompl (· = c₀)).symm y = .inr ⟨y, hy⟩ :=
    fun y hy ↦ (Equiv.sumCompl (· = c₀)).symm_apply_eq.mpr rfl
  have heV_mem : ∀ z : V, ∀ hz : z ∈ P, eV z = ⟨n - b + (ePend ⟨z, hz⟩).val, by omega⟩ := by
    intro z hz
    have hsp : eSplit z = .inl (ePend ⟨z, hz⟩) := by
      dsimp only [eSplit, Equiv.trans_apply]
      rw [hsc1_mem z hz]
      rfl
    change eFin (eSplit z) = _
    rw [hsp]
    rfl
  have heV_c₀ : eV c₀.1 = ⟨0, by omega⟩ := by
    have hsp : eSplit c₀.1 = .inr (.inl ()) := by
      dsimp only [eSplit, Equiv.trans_apply]
      rw [hsc1_not c₀.1 c₀.2]
      change Sum.inr (Sum.map eUnit eRest ((Equiv.sumCompl (· = c₀)).symm c₀)) = _
      rw [hsc2_eq]
      rfl
    change eFin (eSplit c₀.1) = _
    rw [hsp]
    rfl
  have heV_rest : ∀ (z : V) (hzP : z ∉ P) (hzc : (⟨z, hzP⟩ : (Pᶜ : Set V)) ≠ c₀),
      eV z = ⟨(eRest ⟨⟨z, hzP⟩, hzc⟩).val + 1, by
        have := (eRest ⟨⟨z, hzP⟩, hzc⟩).isLt; omega⟩ := by
    intro z hzP hzc
    have hsp : eSplit z = .inr (.inr (eRest ⟨⟨z, hzP⟩, hzc⟩)) := by
      dsimp only [eSplit, Equiv.trans_apply]
      rw [hsc1_not z hzP]
      change Sum.inr (Sum.map eUnit eRest ((Equiv.sumCompl (· = c₀)).symm ⟨z, hzP⟩)) = _
      rw [hsc2_ne ⟨z, hzP⟩ hzc]
      rfl
    change eFin (eSplit z) = _
    rw [hsp]
    rfl
  refine { toEquiv := eV, map_rel_iff' := @fun u v ↦ ?_ }
  rw [cliqueStarGraph_adj, coreAttachmentGraph_adj, eV.injective.ne_iff]
  refine and_congr_right fun huv ↦ ?_
  have hval_lt : ∀ z : V, (eV z).val < n - b ↔ z ∉ P := fun z ↦ by
    by_cases hzP : z ∈ P
    · rw [heV_mem z hzP]
      simp only [hzP, not_true_eq_false, iff_false]; omega
    · by_cases hzc : (⟨z, hzP⟩ : (Pᶜ : Set V)) = c₀
      · have hzc' : z = c₀.1 := congrArg Subtype.val hzc
        rw [hzc', heV_c₀]
        exact ⟨fun _ ↦ c₀.2, fun _ ↦ show 0 < n - b by omega⟩
      · rw [heV_rest z hzP hzc]
        simp only [hzP, not_false_eq_true, iff_true]
        have := (eRest ⟨⟨z, hzP⟩, hzc⟩).isLt
        change (eRest ⟨⟨z, hzP⟩, hzc⟩).val + 1 < n - b
        omega
  have hval_zero : ∀ z : V, (eV z).val = 0 ↔ z = c₀.1 := fun z ↦ by
    by_cases hzP : z ∈ P
    · rw [heV_mem z hzP]
      exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (c₀.2 (h ▸ hzP)).elim⟩
    · by_cases hzc : (⟨z, hzP⟩ : (Pᶜ : Set V)) = c₀
      · have hzc' : z = c₀.1 := congrArg Subtype.val hzc
        rw [hzc', heV_c₀]
        exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · rw [heV_rest z hzP hzc]
        exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hzc (Subtype.ext h)).elim⟩
  rw [hval_zero, hval_zero, hval_lt, hval_lt]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | ⟨huP, hvP⟩)
    · by_cases hvP : v ∈ P
      · exact .inr (.inr ⟨hvP, congrArg Subtype.val (hconst ⟨v, hvP⟩)⟩)
      · exact .inl ⟨c₀.2, hvP⟩
    · by_cases huP : u ∈ P
      · exact .inr (.inl ⟨huP, congrArg Subtype.val (hconst ⟨u, huP⟩)⟩)
      · exact .inl ⟨huP, c₀.2⟩
    · exact .inl ⟨huP, hvP⟩
  · rintro (⟨huP, hvP⟩ | ⟨huP, hfu⟩ | ⟨hvP, hfv⟩)
    · exact .inr (.inr ⟨huP, hvP⟩)
    · exact .inr (.inl (hfu.symm.trans (congrArg Subtype.val (hconst ⟨u, huP⟩))))
    · exact .inl (hfv.symm.trans (congrArg Subtype.val (hconst ⟨v, hvP⟩)))

/-- Unique pendant-vertex maximization of $\eta(G)$ in the regime $b < n - 2$ (and at $b = n - 1$
for $2 \le n$): every connected graph $G$ of order $n$ with $b$ pendant vertices not isomorphic to
`cliqueStarGraph n b` satisfies
$\eta(G) < \eta(\mathrm{cliqueStarGraph}\ n\ b)$. -/
theorem connectedInducedSubgraphCount_lt_cliqueStarGraph_of_pendantVertexCount
    {V : Type*} [Finite V] {G : SimpleGraph V} {n b : ℕ}
    (hconn : G.Connected) (hn : Nat.card V = n) (hb : (pendantVertexCount G) = b)
    (hcase : b + 2 < n ∨ (2 ≤ n ∧ b = n - 1))
    (hne : ¬ Nonempty (G ≃g cliqueStarGraph n b)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (cliqueStarGraph n b) := by
  classical
  have := Fintype.ofFinite V
  have hcardV : Fintype.card V = n := Nat.card_eq_fintype_card.symm.trans hn
  let P : Set V := (pendantVertexSet G)
  have hcardP : Fintype.card P = b := by
    rw [← Nat.card_eq_fintype_card, ← pendantVertexCount_def, hb]
  have hcardPc : Fintype.card (Pᶜ : Set V) = n - b := by
    have hsum := Fintype.card_subtype_compl (· ∈ P)
    change Fintype.card (Pᶜ : Set V) = Fintype.card V - Fintype.card P at hsum
    omega
  rcases hcase with hlt | ⟨hn2, rfl⟩
  · -- Case `b + 2 < n`: so `3 ≤ n` and `3 ≤ n - b`.
    have hn3 : 3 ≤ n := by omega
    have hn_card3 : 3 ≤ Nat.card V := by omega
    -- Each pendant vertex `x ∈ P` has a unique neighbor `(f x).1`, which lies in `Pᶜ`.
    let f : P → (Pᶜ : Set V) := fun x ↦
      let u := (existsUnique_adj_of_mem_pendantVertexSet x.2).choose
      have hxu : G.Adj x.1 u := (existsUnique_adj_of_mem_pendantVertexSet x.2).choose_spec.1
      ⟨u, fun huP ↦ not_adj_of_mem_pendantVertexSet hconn hn_card3 x.2 huP hxu⟩
    have hf_adj : ∀ x : P, G.Adj x.1 (f x).1 := fun x ↦
      (existsUnique_adj_of_mem_pendantVertexSet x.2).choose_spec.1
    have hf_uniq : ∀ (x : P) (w : V), G.Adj x.1 w → w = (f x).1 := fun x w hxw ↦
      (existsUnique_adj_of_mem_pendantVertexSet x.2).choose_spec.2 w hxw
    have hle : G ≤ coreAttachmentGraph P f := by
      intro u v hadj
      rw [coreAttachmentGraph_adj]
      refine ⟨hadj.ne, ?_⟩
      by_cases huP : u ∈ P
      · exact .inr (.inl ⟨huP, (hf_uniq ⟨u, huP⟩ v hadj).symm⟩)
      · by_cases hvP : v ∈ P
        · exact .inr (.inr ⟨hvP, (hf_uniq ⟨v, hvP⟩ u hadj.symm).symm⟩)
        · exact .inl ⟨huP, hvP⟩
    by_cases htwo : ∃ x₁ x₂ : P, f x₁ ≠ f x₂
    · -- `f` takes at least two distinct values on `P`: strict inequality on `coreAttachmentGraph`.
      obtain ⟨x₁, x₂, hfx_ne⟩ := htwo
      have hx_ne : x₁ ≠ x₂ := fun h ↦ hfx_ne (congrArg f h)
      have hmono := connectedInducedSubgraphCount_mono hle
      rw [connectedInducedSubgraphCount_coreAttachmentGraph_eq P f, hcardP, hcardPc] at hmono
      rw [connectedInducedSubgraphCount_cliqueStarGraph (by omega) (by omega)]
      let T₀ : {T : Finset P // T.Nonempty} :=
        ⟨{x₁, x₂}, ⟨x₁, Finset.mem_insert_self x₁ {x₂}⟩⟩
      have hcard_im_pos : ∀ T : {T : Finset P // T.Nonempty}, 1 ≤ (T.1.image f).card :=
        fun T ↦ Finset.card_pos.mpr (T.2.image f)
      have hterm_le : ∀ T : {T : Finset P // T.Nonempty},
          2 ^ (n - b - (T.1.image f).card) ≤ 2 ^ (n - 1 - b) := fun T ↦ by
        have h1 := hcard_im_pos T
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hT₀_im : 2 ≤ (T₀.1.image f).card := by
        change 2 ≤ (Finset.image f {x₁, x₂}).card
        rw [Finset.image_insert, Finset.image_singleton,
          Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr hfx_ne),
          Finset.card_singleton]
      have hT₀_lt : 2 ^ (n - b - (T₀.1.image f).card) < 2 ^ (n - 1 - b) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      have hsum_lt :
          ∑ T : {T : Finset P // T.Nonempty}, 2 ^ (n - b - (T.1.image f).card) <
            ∑ _T : {T : Finset P // T.Nonempty}, 2 ^ (n - 1 - b) :=
        Finset.sum_lt_sum (fun T _ ↦ hterm_le T) ⟨T₀, Finset.mem_univ T₀, hT₀_lt⟩
      have hcard_nonempty_P : Fintype.card {T : Finset P // T.Nonempty} = 2 ^ b - 1 := by
        have eEquiv : {T : Finset P // T.Nonempty} ≃
            (connectedInducedSubgraphSet (⊤ : SimpleGraph P)) :=
          { toFun := fun T ↦ ⟨(T.1 : Set P),
              mem_connectedInducedSubgraphSet_top_iff.mpr (Finset.coe_nonempty.mpr T.2)⟩
            invFun := fun S ↦ ⟨S.1.toFinset,
              Set.toFinset_nonempty.mpr (mem_connectedInducedSubgraphSet_top_iff.mp S.2)⟩
            left_inv := fun T ↦ Subtype.ext (by
              ext x; simp only [Set.mem_toFinset, Finset.mem_coe])
            right_inv := fun S ↦ Subtype.ext (Set.coe_toFinset S.1) }
        rw [Fintype.card_congr eEquiv, ← Nat.card_eq_fintype_card,
          ← connectedInducedSubgraphCount_def, connectedInducedSubgraphCount_top,
          Nat.card_eq_fintype_card, hcardP]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_nonempty_P] at hsum_lt
      have hident : (2 ^ (n - b) - 1) + (2 ^ b - 1) * 2 ^ (n - 1 - b) =
          2 ^ (n - 1) + 2 ^ (n - 1 - b) - 1 := by
        have hsplit1 : n - b = 1 + (n - 1 - b) := by omega
        have hsplit2 : n - 1 = b + (n - 1 - b) := by omega
        have hp1 : 2 ^ (n - b) = 2 * 2 ^ (n - 1 - b) := by rw [hsplit1, pow_add, pow_one]
        have hp2 : 2 ^ (n - 1) = 2 ^ b * 2 ^ (n - 1 - b) := by
          rw [← pow_add, ← hsplit2]
        have hpb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        have hpc : 1 ≤ 2 ^ (n - 1 - b) := Nat.one_le_two_pow
        have hmul : (2 ^ b - 1) * 2 ^ (n - 1 - b) + 2 ^ (n - 1 - b) = 2 ^ (n - 1) := by
          calc (2 ^ b - 1) * 2 ^ (n - 1 - b) + 2 ^ (n - 1 - b)
            _ = (2 ^ b - 1 + 1) * 2 ^ (n - 1 - b) := by rw [Nat.add_mul, one_mul]
            _ = 2 ^ b * 2 ^ (n - 1 - b) := by rw [Nat.sub_add_cancel hpb]
            _ = 2 ^ (n - 1) := hp2.symm
        omega
      omega
    · -- `f` takes at most one value on `P`, so `coreAttachmentGraph P f ≃g cliqueStarGraph n b`.
      push Not at htwo
      have hPc_nonempty : Nonempty (Pᶜ : Set V) := by
        rw [← Fintype.card_pos_iff]; omega
      obtain ⟨c₀, hc₀⟩ : ∃ c₀ : (Pᶜ : Set V), ∀ x : P, f x = c₀ := by
        by_cases hP_ne : Nonempty P
        · exact ⟨f hP_ne.some, fun x ↦ htwo x hP_ne.some⟩
        · exact ⟨hPc_nonempty.some, fun x ↦ (hP_ne ⟨x⟩).elim⟩
      let isoH := coreAttachmentGraphIsoCliqueStarGraph hcardV hcardP (by omega) c₀ hc₀
      have hG_ne_H : G ≠ coreAttachmentGraph P f := fun hGH ↦
        hne ⟨hGH ▸ isoH⟩
      calc (connectedInducedSubgraphCount G)
        _ < connectedInducedSubgraphCount (coreAttachmentGraph P f) :=
          connectedInducedSubgraphCount_lt_of_le_of_ne hle hG_ne_H
        _ = connectedInducedSubgraphCount (cliqueStarGraph n b) :=
          (connectedInducedSubgraphCount_eq_of_iso isoH)
  · -- Case `2 ≤ n ∧ b = n - 1`: `|Pᶜ| = 1`, so `G` is already a star graph `≃g cliqueStarGraph`!
    exfalso
    rcases eq_or_ne n 2 with rfl | hn_ne2
    · -- If `n = 2`, every connected graph on `2` vertices is `⊤ = cliqueStarGraph 2 1`!
      have heq_top : G = ⊤ := by
        ext u v
        refine ⟨fun h ↦ h.ne, fun hne_uv ↦ ?_⟩
        obtain ⟨p⟩ := hconn u v
        cases p with
        | nil => exact (hne_uv rfl).elim
        | @cons _ w _ hadj q =>
          cases q with
          | nil => exact hadj
          | @cons _ y _ hadj2 _ =>
            -- On a 2-element type `V`, `{u, v} = univ`, so `w = v` (`w ≠ u` by `hadj.ne`)
            have hcard_pair : ({u, v} : Set V).ncard = Fintype.card V := by
              rw [Set.ncard_pair hne_uv, hcardV]
            have huniv : ({u, v} : Set V) = Set.univ :=
              Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
                (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard_pair])
            have hw_mem : w ∈ ({u, v} : Set V) := huniv.symm ▸ Set.mem_univ w
            rcases hw_mem with rfl | hwv
            · exact (hadj.ne rfl).elim
            · exact Set.mem_singleton_iff.mp hwv ▸ hadj
      let eV : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcardV
      refine hne ⟨{ toEquiv := eV, map_rel_iff' := @fun u v ↦ ?_ }⟩
      rw [cliqueStarGraph_sub_one (by omega), heq_top, top_adj, starGraph_adj, eV.injective.ne_iff]
      refine and_iff_left_of_imp fun hne_uv ↦ ?_
      have hi := (eV u).isLt
      have hj := (eV v).isLt
      have hne_fin : (eV u).val ≠ (eV v).val := fun h ↦ hne_uv (eV.injective (Fin.ext h))
      simp only [Fin.ext_iff]
      omega
    · -- `3 ≤ n` and `|Pᶜ| = 1`: let `r` be the unique non-pendant vertex; `G = starGraph r`.
      have hn3 : 3 ≤ n := by omega
      have hn_card3 : 3 ≤ Nat.card V := by omega
      have hPc_one : Fintype.card (Pᶜ : Set V) = 1 := by omega
      obtain ⟨r₀, hr₀_uniq⟩ := Fintype.card_eq_one_iff.mp hPc_one
      have hG_star : G = starGraph r₀.1 := by
        ext u v
        rw [starGraph_adj]
        refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨hne_uv, hor⟩ ↦ ?_⟩
        · by_cases huP : u ∈ P
          · by_cases hvP : v ∈ P
            · exact (not_adj_of_mem_pendantVertexSet hconn hn_card3 huP hvP hadj).elim
            · exact .inr (congrArg Subtype.val (hr₀_uniq ⟨v, hvP⟩))
          · exact .inl (congrArg Subtype.val (hr₀_uniq ⟨u, huP⟩))
        · rcases hor with rfl | rfl
          · have hvP : v ∈ P := by
              by_contra hvPc
              exact hne_uv (congrArg Subtype.val (hr₀_uniq ⟨v, hvPc⟩)).symm
            obtain ⟨w, hvw, _⟩ := existsUnique_adj_of_mem_pendantVertexSet hvP
            have hwPc : w ∉ P := fun hwP ↦
              not_adj_of_mem_pendantVertexSet hconn hn_card3 hvP hwP hvw
            have hwr : w = r₀.1 := congrArg Subtype.val (hr₀_uniq ⟨w, hwPc⟩)
            exact (hwr ▸ hvw).symm
          · have huP : u ∈ P := by
              by_contra huPc
              exact hne_uv (congrArg Subtype.val (hr₀_uniq ⟨u, huPc⟩))
            obtain ⟨w, huw, _⟩ := existsUnique_adj_of_mem_pendantVertexSet huP
            have hwPc : w ∉ P := fun hwP ↦
              not_adj_of_mem_pendantVertexSet hconn hn_card3 huP hwP huw
            have hwr : w = r₀.1 := congrArg Subtype.val (hr₀_uniq ⟨w, hwPc⟩)
            exact hwr ▸ huw
      -- Build explicit isomorphism `starGraph r₀.1 ≃g cliqueStarGraph n (n - 1) = starGraph 0`!
      let e0 : V ≃ Fin n := Fintype.equivFinOfCardEq hcardV
      let eV : V ≃ Fin n := e0.trans (Equiv.swap (e0 r₀.1) ⟨0, by omega⟩)
      have heV_r : eV r₀.1 = ⟨0, by omega⟩ := by
        dsimp [eV]; simp
      refine hne ⟨{ toEquiv := eV, map_rel_iff' := @fun u v ↦ ?_ }⟩
      rw [cliqueStarGraph_sub_one (by omega)]
      conv_rhs => rw [hG_star]
      rw [starGraph_adj, starGraph_adj, ← heV_r, eV.injective.ne_iff,
        eV.injective.eq_iff, eV.injective.eq_iff]


end PendantMaximization

/-! ### Concrete non-degenerate realization on `Fin 5` -/

section ConcreteWitnesses

/-- The $5$-vertex path graph `pathGraph 5` has `2` pendant vertices (`0` and `4`). -/
theorem pendantVertexCount_pathGraph_five : (pendantVertexCount (pathGraph 5)) = 2 := by
  rw [pendantVertexCount_def]
  have hset : (pendantVertexSet (pathGraph 5)) = ({0, 4} : Set (Fin 5)) := by
    ext i
    rw [mem_pendantVertexSet_iff_degree_eq_one]
    fin_cases i <;> decide
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]

/-- `pathGraph 5` is not isomorphic to `cliqueStarGraph 5 2` (which has a universal vertex of
degree `4`, whereas every vertex of `pathGraph 5` has degree at most `2`). -/
theorem not_nonempty_iso_pathGraph_five_cliqueStarGraph :
    ¬ Nonempty (pathGraph 5 ≃g cliqueStarGraph 5 2) := by
  rintro ⟨e⟩
  have hdeg_cs : (cliqueStarGraph 5 2).degree 0 = 4 := by decide
  have hdeg_path : ∀ v : Fin 5, (pathGraph 5).degree v ≤ 2 := by decide
  have heq := e.symm.degree_eq 0
  have hle := hdeg_path (e.symm 0)
  omega

/-- Non-degenerate realization of the $b < n - 2$ pendant-vertex extremal bound at $n = 5, b = 2$:
`pathGraph 5` is connected of order $5$ with $2$ pendant vertices and satisfies
$\eta(P_5) < \eta(\mathrm{cliqueStarGraph}\ 5\ 2)$. -/
theorem connectedInducedSubgraphCount_pathGraph_five_lt_cliqueStarGraph :
    (connectedInducedSubgraphCount (pathGraph 5)) <
      (connectedInducedSubgraphCount (cliqueStarGraph 5 2)) :=
  connectedInducedSubgraphCount_lt_cliqueStarGraph_of_pendantVertexCount
    (connected_pathGraph_add_one 4) (Nat.card_fin 5) pendantVertexCount_pathGraph_five
    (.inl (by omega)) not_nonempty_iso_pathGraph_five_cliqueStarGraph


end ConcreteWitnesses

end Papers.arxiv_2303_01964
