module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A contraction-recursive
   algorithm for treewidth", arXiv:2307.01318, https://arxiv.org/abs/2307.01318. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01318.ContractionPMCs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Safe Separators and Safe-Contractor Reductions (Section 8)

This module formalizes Section 8 (`sec:safe_sep`, `main.tex:896-976`) of Tamaki's paper:

1. **Clique completion and safe separators** (`main.tex:896-917`):
   `fillClique` ($G \cup K(S)$), `IsSafeSeparator`, `IsAlmostClique`, `IsRootedContractorOn`,
   and the exact clique-completion decomposition criterion (`treewidth_fillClique_le_iff`,
   `treewidth_le_iff_of_isSafeSeparator`).
2. **Bodlaender–Koster's theorem (`thm:safe`, Parts 1 & 2)** (`main.tex:918-930`):
   unconditional proofs under standard Lean axioms of
   `isSafeSeparator_of_almostClique_isMinimalSeparator` (`thm:safe` (1)) and
   `isSafeSeparator_of_rooted_complete_contractor` (`thm:safe` (2)).
3. **Safe-contractor extension and PMC lifting** (`main.tex:948-976`):
   `safeContractorMap`, `safeContractorMap_spec`, `fillClique_treewidth_eq_max_safeContractor`,
   sharp repairs `safeContractor_treewidth_eq_max`, `safeContractor_treewidth_eq_of_lt`,
   `safeContractor_treewidth_le_iff`, and `safeContractor_liftPMCs` (see `EdgeSelection.lean` for
   the Case-1 counterexample `pawGraph_disproves_safe_contractor_equality` to the literal equality
   `tw(G / γ') = tw(G)` on `main.tex:956-959`).

## Main definitions

- `Papers.arxiv_2307_01318.fillClique`
- `Papers.arxiv_2307_01318.IsSafeSeparator`
- `Papers.arxiv_2307_01318.IsAlmostClique`
- `Papers.arxiv_2307_01318.IsRootedContractorOn`
- `Papers.arxiv_2307_01318.safeContractorMap`

## Main results

- `Papers.arxiv_2307_01318.treewidth_fillClique_le_iff`
- `Papers.arxiv_2307_01318.isSafeSeparator_of_almostClique_isMinimalSeparator` (`thm:safe` (1))
- `Papers.arxiv_2307_01318.isSafeSeparator_of_rooted_complete_contractor` (`thm:safe` (2))
- `Papers.arxiv_2307_01318.safeContractorMap_spec`
- `Papers.arxiv_2307_01318.safeContractor_treewidth_eq_max`,
  `safeContractor_treewidth_eq_of_lt`, `safeContractor_treewidth_le_iff`
- `Papers.arxiv_2307_01318.safeContractor_liftPMCs`
-/

public section

namespace Papers.arxiv_2307_01318

open SimpleGraph

/-! ### 1. Clique Completion, Safe Separators, and Bodlaender–Koster `thm:safe` (Section 8) -/

section SafeSeparators

variable {V W : Type*}

/-- Filling a vertex subset `S ⊆ V` into a clique on top of `G`: `G ∪ K(S)`
(Section 8, `main.tex:903`). -/
def fillClique (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)
  symm := ⟨fun _ _ h ↦ h.imp (fun hadj ↦ hadj.symm) (fun ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun hadj ↦ hadj.ne rfl) (fun ⟨hne, _⟩ ↦ hne rfl)⟩

/-- Adjacency characterization for `fillClique`. -/
theorem fillClique_adj_iff {G : SimpleGraph V} {S : Set V} {u v : V} :
    (fillClique G S).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S) := Iff.rfl

/-- `G` is a spanning subgraph of `fillClique G S`. -/
theorem le_fillClique (G : SimpleGraph V) (S : Set V) : G ≤ fillClique G S :=
  fun _ _ huv ↦ Or.inl huv

/-- `S` is a clique in `fillClique G S`. -/
theorem isClique_fillClique (G : SimpleGraph V) (S : Set V) : (fillClique G S).IsClique S :=
  fun _ hu _ hv hne ↦ Or.inr ⟨hne, hu, hv⟩

/-- Filling `S` into a clique cannot decrease treewidth. -/
theorem treewidth_le_fillClique [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.treewidth ≤ (fillClique G S).treewidth :=
  treewidth_mono (le_fillClique G S)

/-- A vertex subset `S ⊆ V` is **safe for treewidth** (`IsSafeSeparator G S`) if
`tw(G) = tw(G ∪ K(S))` (Bodlaender–Koster 2006; Section 8, `main.tex:901-903`). -/
def IsSafeSeparator [Finite V] (G : SimpleGraph V) (S : Set V) : Prop :=
  G.treewidth = (fillClique G S).treewidth

/-- Characterization of `IsSafeSeparator`. -/
theorem isSafeSeparator_iff [Finite V] {G : SimpleGraph V} {S : Set V} :
    IsSafeSeparator G S ↔ G.treewidth = (fillClique G S).treewidth := Iff.rfl

/-- A vertex subset `S ⊆ V` is an **almost-clique** of `G` if `S \ {v}` is a clique of `G` for
some `v ∈ S` (Section 8, `main.tex:913-914`). -/
def IsAlmostClique (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ v ∈ S, G.IsClique (S \ {v})

/-- Characterization of `IsAlmostClique`. -/
theorem isAlmostClique_iff {G : SimpleGraph V} {S : Set V} :
    IsAlmostClique G S ↔ ∃ v ∈ S, G.IsClique (S \ {v}) := Iff.rfl

/-- A contractor `γ : V → W` of `G` is **rooted on `R ⊆ V`** if every fiber `γ ⁻¹' {w}` meets `R`
in a unique vertex (`|C ∩ R| = 1`, Section 8, `main.tex:915-916`). -/
def IsRootedContractorOn (G : SimpleGraph V) (R : Set V) (γ : V → W) : Prop :=
  IsContractor G γ ∧ ∀ w : W, ∃! r : V, r ∈ γ ⁻¹' {w} ∧ r ∈ R

/-- Characterization of `IsRootedContractorOn`. -/
theorem isRootedContractorOn_iff {G : SimpleGraph V} {R : Set V} {γ : V → W} :
    IsRootedContractorOn G R γ ↔
      IsContractor G γ ∧ ∀ w : W, ∃! r : V, r ∈ γ ⁻¹' {w} ∧ r ∈ R := Iff.rfl

/-- For any `S ⊆ V` and finite `G`, `(fillClique G S).treewidth ≤ k` iff `|S| - 1 ≤ k` and every
component `C` of `G[Sᶜ]` has `tw(G[C ∪ N_G(C)] ∪ K(N_G(C))) ≤ k` (`main.tex:904-907`). -/
theorem treewidth_fillClique_le_iff [Finite V] {G : SimpleGraph V} {S : Set V} {k : ℕ} :
    (fillClique G S).treewidth ≤ k ↔
      S.ncard - 1 ≤ k ∧
        ∀ C : Set V, IsConnectedComponentOf G Sᶜ C →
          ((fillClique G (openNeighborhood G C)).induce
            (C ∪ openNeighborhood G C)).treewidth ≤ k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let F := fillClique G S
  have hScl : F.IsClique S := isClique_fillClique G S
  have hcomp_eq : ∀ C : Set V, IsConnectedComponentOf G Sᶜ C →
      (F.induce (C ∪ S)).treewidth =
        max ((fillClique G (openNeighborhood G C)).induce (C ∪ openNeighborhood G C)).treewidth
          (S.ncard - 1) := by
    intro C hC
    let N := openNeighborhood G C
    have hNS : N ⊆ S := hC.openNeighborhood_subset
    let A : Set ↥(C ∪ S) := Subtype.val ⁻¹' C
    let B : Set ↥(C ∪ S) := Subtype.val ⁻¹' (S \ N)
    let Sep : Set ↥(C ∪ S) := Subtype.val ⁻¹' N
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ hC.subset hxA hxB.1
    have hcov : A ∪ B ∪ Sep = Set.univ := by
      ext ⟨x, hx⟩
      simp only [A, B, Sep, Set.mem_union, Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, iff_true]
      by_cases hxC : x ∈ C
      · exact Or.inl (Or.inl hxC)
      · have hxS : x ∈ S := hx.resolve_left hxC
        by_cases hxN : x ∈ N
        · exact Or.inr hxN
        · exact Or.inl (Or.inr ⟨hxS, hxN⟩)
    have hanti : IsAntiCompleteBetween (F.induce (C ∪ S)) A B :=
      isAntiCompleteBetween_iff.mpr fun a ha b hb hab ↦ by
        rcases fillClique_adj_iff.mp hab with hG | ⟨_, haS, _⟩
        · exact hb.2 (mem_openNeighborhood_iff.mpr
            ⟨fun hbC ↦ hC.subset hbC hb.1, a.1, ha, hG⟩)
        · exact hC.subset ha haS
    have hSep_cl : (F.induce (C ∪ S)).IsClique Sep := fun a ha b hb hne ↦
      hScl (hNS ha) (hNS hb) (Subtype.coe_ne_coe.mpr hne)
    have htw := treewidth_of_clique_sep hAB hcov hanti hSep_cl
    have he1 : (F.induce (C ∪ S)).induce (A ∪ Sep) ≃g
        (fillClique G N).induce (C ∪ N) :=
      { toEquiv :=
          { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hx.imp_right fun h ↦ hNS h⟩, hx⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        map_rel_iff' := fun {x y} ↦ by
          change (fillClique G N).Adj x.1.1 y.1.1 ↔ F.Adj x.1.1 y.1.1
          simp only [F, fillClique_adj_iff]
          refine or_congr_right ⟨fun ⟨hne, hxN, hyN⟩ ↦ ⟨hne, hNS hxN, hNS hyN⟩,
            fun ⟨hne, hxS, hyS⟩ ↦
              ⟨hne, x.2.resolve_left fun hxC ↦ hC.subset hxC hxS,
                y.2.resolve_left fun hyC ↦ hC.subset hyC hyS⟩⟩ }
    have he2 : (F.induce (C ∪ S)).induce (B ∪ Sep) ≃g (⊤ : SimpleGraph S) :=
      { toEquiv :=
          { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx.elim (fun h ↦ h.1) (fun h ↦ hNS h)⟩
            invFun := fun ⟨x, hxS⟩ ↦ ⟨⟨x, Or.inr hxS⟩,
              if h : x ∈ N then Or.inr h else Or.inl ⟨hxS, h⟩⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        map_rel_iff' := fun {x y} ↦ by
          change (⟨x.1.1, _⟩ : S) ≠ ⟨y.1.1, _⟩ ↔ F.Adj x.1.1 y.1.1
          refine ⟨fun hne ↦ hScl (x.2.elim (fun h ↦ h.1) (fun h ↦ hNS h))
            (y.2.elim (fun h ↦ h.1) (fun h ↦ hNS h)) (fun hEq ↦ hne (Subtype.ext hEq)),
            fun hadj hEq ↦ hadj.ne (congrArg (fun z : S ↦ z.1) hEq)⟩ }
    rw [htw, he1.treewidth_eq, he2.treewidth_eq, treewidth_top, Nat.card_coe_set_eq]
  constructor
  · intro hF
    refine ⟨?_, fun C hC ↦ ?_⟩
    · have hSiso : F.induce S ≃g (⊤ : SimpleGraph S) :=
        { toEquiv := Equiv.refl S
          map_rel_iff' := fun {a b} ↦
            ⟨fun hne ↦ hScl a.2 b.2 (Subtype.coe_ne_coe.mpr hne), fun hadj ↦ hadj.ne⟩ }
      have hle : (F.induce S).treewidth ≤ F.treewidth :=
        (isMinor_induce F S).treewidth_le
      rw [hSiso.treewidth_eq, treewidth_top, Nat.card_coe_set_eq] at hle
      exact hle.trans hF
    · have hle : (F.induce (C ∪ S)).treewidth ≤ F.treewidth :=
        (isMinor_induce F (C ∪ S)).treewidth_le
      rw [hcomp_eq C hC] at hle
      exact (le_max_left _ _).trans (hle.trans hF)
  · rintro ⟨hSk, hCk⟩
    have aux : ∀ n : ℕ, ∀ U : Set V, (U \ S).ncard ≤ n → S ⊆ U →
        (∀ x, ∀ hx : x ∈ U \ S, connectedComponentOf G Sᶜ x hx.2 ⊆ U) →
        (F.induce U).treewidth ≤ k := by
      intro n
      induction n with
      | zero =>
        intro U hn hSU _
        have hEq : U = S := Set.Subset.antisymm
          (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hn))) hSU
        subst hEq
        have hSiso : F.induce U ≃g (⊤ : SimpleGraph U) :=
          { toEquiv := Equiv.refl U
            map_rel_iff' := fun {a b} ↦
              ⟨fun hne ↦ hScl a.2 b.2 (Subtype.coe_ne_coe.mpr hne), fun hadj ↦ hadj.ne⟩ }
        rw [hSiso.treewidth_eq, treewidth_top, Nat.card_coe_set_eq]
        exact hSk
      | succ n ih =>
        intro U hn hSU hclosed
        by_cases hE : (U \ S).Nonempty
        · obtain ⟨x, hxU, hxS⟩ := hE
          let C := connectedComponentOf G Sᶜ x hxS
          have hC : IsConnectedComponentOf G Sᶜ C :=
            isConnectedComponentOf_connectedComponentOf G Sᶜ hxS
          have hCU : C ⊆ U := hclosed x ⟨hxU, hxS⟩
          let A : Set U := Subtype.val ⁻¹' C
          let B : Set U := Subtype.val ⁻¹' (U \ (C ∪ S))
          let Sep : Set U := Subtype.val ⁻¹' S
          have hAB : Disjoint A B := Set.disjoint_left.mpr fun z hzA hzB ↦ hzB.2 (Or.inl hzA)
          have hcov : A ∪ B ∪ Sep = Set.univ := by
            ext ⟨z, hz⟩
            simp only [A, B, Sep, Set.mem_union, Set.mem_preimage, Set.mem_sdiff, Set.mem_univ,
              iff_true]
            by_cases hzC : z ∈ C
            · exact Or.inl (Or.inl hzC)
            · by_cases hzS : z ∈ S
              · exact Or.inr hzS
              · exact Or.inl (Or.inr ⟨hz, fun h ↦ h.elim hzC hzS⟩)
          have hanti : IsAntiCompleteBetween (F.induce U) A B :=
            isAntiCompleteBetween_iff.mpr fun a ha b hb hab ↦ by
              rcases fillClique_adj_iff.mp hab with hG | ⟨_, haS, _⟩
              · exact hC.antiComplete.not_adj ha
                  ⟨fun hbS ↦ hb.2 (Or.inr hbS), fun hbC ↦ hb.2 (Or.inl hbC)⟩ hG
              · exact hC.subset ha haS
          have hSep_cl : (F.induce U).IsClique Sep := fun a ha b hb hne ↦
            hScl ha hb (Subtype.coe_ne_coe.mpr hne)
          have htw := treewidth_of_clique_sep hAB hcov hanti hSep_cl
          have heA : (F.induce U).induce (A ∪ Sep) ≃g F.induce (C ∪ S) :=
            { toEquiv :=
                { toFun := fun ⟨⟨z, _⟩, hz⟩ ↦ ⟨z, hz⟩
                  invFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, hz.elim (fun h ↦ hCU h) (fun h ↦ hSU h)⟩, hz⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                  right_inv := fun ⟨_, _⟩ ↦ rfl }
              map_rel_iff' := Iff.rfl }
          let U' := U \ C
          have heB : (F.induce U).induce (B ∪ Sep) ≃g F.induce U' :=
            { toEquiv :=
                { toFun := fun ⟨⟨z, hzU⟩, hz⟩ ↦
                    ⟨z, ⟨hzU, hz.elim (fun h ↦ fun hC' ↦ h.2 (Or.inl hC'))
                      (fun hS' hC' ↦ hC.subset hC' hS')⟩⟩
                  invFun := fun ⟨z, hzU, hzC⟩ ↦
                    ⟨⟨z, hzU⟩, if h : z ∈ S then Or.inr h else Or.inl ⟨hzU, fun h' ↦ h'.elim hzC h⟩⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                  right_inv := fun ⟨_, _⟩ ↦ rfl }
              map_rel_iff' := Iff.rfl }
          have hSU' : S ⊆ U' := fun z hzS ↦ ⟨hSU hzS, fun hzC ↦ hC.subset hzC hzS⟩
          have hU'closed : ∀ z, ∀ hz : z ∈ U' \ S, connectedComponentOf G Sᶜ z hz.2 ⊆ U' := by
            intro z ⟨⟨hzU, hzC⟩, hzS⟩ y hy
            refine ⟨hclosed z ⟨hzU, hzS⟩ hy, fun hyC ↦ ?_⟩
            have hCz := isConnectedComponentOf_connectedComponentOf G Sᶜ hzS
            have hEq := hCz.eq_of_mem hC hy hyC
            exact hzC (hEq ▸ self_mem_connectedComponentOf G Sᶜ hzS)
          have hssub : U' \ S ⊂ U \ S :=
            ⟨fun z hz ↦ ⟨hz.1.1, hz.2⟩, fun hle ↦ (hle ⟨hxU, hxS⟩).1.2
              (self_mem_connectedComponentOf G Sᶜ hxS)⟩
          have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
          rw [htw, heA.treewidth_eq, heB.treewidth_eq, hcomp_eq C hC]
          exact max_le (max_le (hCk C hC) hSk) (ih U' (by omega) hSU' hU'closed)
        · have hEq : U = S := Set.Subset.antisymm
            (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hE)) hSU
          subst hEq
          have hSiso : F.induce U ≃g (⊤ : SimpleGraph U) :=
            { toEquiv := Equiv.refl U
              map_rel_iff' := fun {a b} ↦
                ⟨fun hne ↦ hScl a.2 b.2 (Subtype.coe_ne_coe.mpr hne), fun hadj ↦ hadj.ne⟩ }
          rw [hSiso.treewidth_eq, treewidth_top, Nat.card_coe_set_eq]
          exact hSk
    have huniv : F.induce Set.univ ≃g F :=
      { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
    rw [← huniv.treewidth_eq]
    exact aux (Set.univ \ S).ncard Set.univ le_rfl (Set.subset_univ S) fun _ _ _ _ ↦ trivial

/-- Safe-separator decomposition criterion (`main.tex:904-907`): if `S` is safe for `G`, then
`tw(G) ≤ k` iff `|S| - 1 ≤ k` and every component `C` of `G[Sᶜ]` has
`tw(G[C ∪ N_G(C)] ∪ K(N_G(C))) ≤ k`. -/
theorem treewidth_le_iff_of_isSafeSeparator [Finite V] {G : SimpleGraph V} {S : Set V}
    (hsafe : IsSafeSeparator G S) {k : ℕ} :
    G.treewidth ≤ k ↔
      S.ncard - 1 ≤ k ∧
        ∀ C : Set V, IsConnectedComponentOf G Sᶜ C →
          ((fillClique G (openNeighborhood G C)).induce
            (C ∪ openNeighborhood G C)).treewidth ≤ k := by
  rw [hsafe, treewidth_fillClique_le_iff]

/-- **Theorem `thm:safe` Part 1** (Bodlaender–Koster 2006; `main.tex:918-923`): every
almost-clique minimal separator of a finite graph `G` is safe for treewidth. -/
theorem isSafeSeparator_of_almostClique_isMinimalSeparator [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsMinimalSeparator G S) (halm : IsAlmostClique G S) :
    IsSafeSeparator G S := by
  classical
  obtain ⟨v, hvS, hcl⟩ := isAlmostClique_iff.mp halm
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj12⟩ := isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hS
  have hconn_ins : ∀ D : Set V, IsFullComponentOf G S D → (G.induce (D ∪ {v})).Connected := by
    intro D hD
    obtain ⟨_, d₀, hd₀D, hd₀v⟩ :=
      mem_openNeighborhood_iff.mp (hD.openNeighborhood_eq.symm.subset hvS)
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨v, Or.inr rfl⟩⟩⟩
    have hto_v : ∀ x : ↥(D ∪ {v}), (G.induce (D ∪ {v})).Reachable x ⟨v, Or.inr rfl⟩ := by
      rintro ⟨x, hxD | rfl⟩
      · obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hD.isConnectedComponentOf.connected.preconnected
          ⟨x, hxD⟩ ⟨d₀, hd₀D⟩)
        have hreach : (G.induce (D ∪ {v})).Reachable ⟨x, Or.inl hxD⟩ ⟨d₀, Or.inl hd₀D⟩ :=
          reachable_induce_iff.mpr ⟨p, fun w hw ↦ Or.inl (hp w hw)⟩
        exact hreach.trans (Adj.reachable (G := G.induce (D ∪ {v})) hd₀v)
      · exact .refl _
    exact (hto_v a).trans (hto_v b).symm
  refine le_antisymm (treewidth_le_fillClique G S) ?_
  rw [treewidth_fillClique_le_iff]
  refine ⟨?_, fun C hC ↦ ?_⟩
  · let B : S → Set V := fun x ↦ if x.1 = v then C₁ ∪ {v} else {x.1}
    have hM : IsMinorModel (⊤ : SimpleGraph S) G B := by
      refine (isMinorModel_iff _ _ _).mpr ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y hne ↦ ?_,
        fun x y hne ↦ ?_⟩
      · by_cases hxv : x.1 = v
        · simp only [B, hxv, ↓reduceIte]; exact ⟨v, Or.inr rfl⟩
        · simp only [B, hxv, ↓reduceIte]; exact ⟨x.1, rfl⟩
      · by_cases hxv : x.1 = v
        · have hBx : B x = C₁ ∪ {v} := by simp [B, hxv]
          rw [hBx]; exact hconn_ins C₁ hC₁
        · have hBx : B x = {x.1} := by simp [B, hxv]
          rw [hBx, connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨x.1, rfl⟩⟩⟩
      · refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
        by_cases hxv : x.1 = v
        · have hyv : y.1 ≠ v := fun h ↦ hne (Subtype.ext (hxv.trans h.symm))
          simp only [B, hxv, hyv, ↓reduceIte] at hzx hzy
          subst hzy
          rcases hzx with hyC₁ | hyEq
          · exact hC₁.disjoint_sep.le_bot ⟨hyC₁, y.2⟩
          · exact hyv hyEq
        · by_cases hyv : y.1 = v
          · simp only [B, hxv, hyv, ↓reduceIte] at hzx hzy
            subst hzx
            rcases hzy with hxC₁ | hxEq
            · exact hC₁.disjoint_sep.le_bot ⟨hxC₁, x.2⟩
            · exact hxv hxEq
          · simp only [B, hxv, hyv, ↓reduceIte] at hzx hzy
            exact hne (Subtype.ext (hzx.symm.trans hzy))
      · have hne' : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hne
        by_cases hxv : x.1 = v
        · have hyv : y.1 ≠ v := fun h ↦ hne' (hxv.trans h.symm)
          obtain ⟨_, c, hcC₁, hcy⟩ :=
            mem_openNeighborhood_iff.mp (hC₁.openNeighborhood_eq.symm.subset y.2)
          exact ⟨c, by simp [B, hxv, hcC₁], y.1, by simp [B, hyv], hcy⟩
        · by_cases hyv : y.1 = v
          · obtain ⟨_, c, hcC₁, hcx⟩ :=
              mem_openNeighborhood_iff.mp (hC₁.openNeighborhood_eq.symm.subset x.2)
            exact ⟨x.1, by simp [B, hxv], c, by simp [B, hyv, hcC₁], hcx.symm⟩
          · exact ⟨x.1, by simp [B, hxv], y.1, by simp [B, hyv], hcl ⟨x.2, hxv⟩ ⟨y.2, hyv⟩ hne'⟩
    have hle := ((isMinor_iff _ _).mpr ⟨B, hM⟩).treewidth_le
    rwa [treewidth_top, Nat.card_coe_set_eq] at hle
  · obtain ⟨D, hD, hCD⟩ : ∃ D : Set V, IsFullComponentOf G S D ∧ Disjoint C D := by
      rcases hC.eq_or_disjoint hC₁.isConnectedComponentOf with rfl | hdisj
      · exact ⟨C₂, hC₂, hdisj12⟩
      · exact ⟨C₁, hC₁, hdisj⟩
    let N := openNeighborhood G C
    have hNS : N ⊆ S := hC.openNeighborhood_subset
    let H := (fillClique G N).induce (C ∪ N)
    let B : ↥(C ∪ N) → Set V := fun x ↦ if x.1 = v then D ∪ {v} else {x.1}
    have hM : IsMinorModel H G B := by
      refine (isMinorModel_iff _ _ _).mpr ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y hne ↦ ?_,
        fun x y hadj ↦ ?_⟩
      · by_cases hxv : x.1 = v
        · simp only [B, hxv, ↓reduceIte]; exact ⟨v, Or.inr rfl⟩
        · simp only [B, hxv, ↓reduceIte]; exact ⟨x.1, rfl⟩
      · by_cases hxv : x.1 = v
        · have hBx : B x = D ∪ {v} := by simp [B, hxv]
          rw [hBx]; exact hconn_ins D hD
        · have hBx : B x = {x.1} := by simp [B, hxv]
          rw [hBx, connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨x.1, rfl⟩⟩⟩
      · refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
        have hDdisj_CN : ∀ u : ↥(C ∪ N), u.1 ∉ D := fun u huD ↦
          u.2.elim (fun huC ↦ Set.disjoint_left.mp hCD huC huD)
            (fun huN ↦ hD.disjoint_sep.le_bot ⟨huD, hNS huN⟩)
        by_cases hxv : x.1 = v
        · have hyv : y.1 ≠ v := fun h ↦ hne (Subtype.ext (hxv.trans h.symm))
          simp only [B, hxv, hyv, ↓reduceIte] at hzx hzy
          subst hzy
          rcases hzx with hyD | hyEq
          · exact hDdisj_CN y hyD
          · exact hyv hyEq
        · by_cases hyv : y.1 = v
          · simp only [B, hxv, hyv, ↓reduceIte] at hzx hzy
            subst hzx
            rcases hzy with hxD | hxEq
            · exact hDdisj_CN x hxD
            · exact hxv hxEq
          · simp only [B, hxv, hyv, ↓reduceIte] at hzx hzy
            exact hne (Subtype.ext (hzx.symm.trans hzy))
      · have hne' : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hadj.ne
        have hx_mem : x.1 ∈ B x := by
          by_cases hxv : x.1 = v <;> simp [B, hxv]
        have hy_mem : y.1 ∈ B y := by
          by_cases hyv : y.1 = v <;> simp [B, hyv]
        rcases fillClique_adj_iff.mp hadj with hG | ⟨_, hxN, hyN⟩
        · exact ⟨x.1, hx_mem, y.1, hy_mem, hG⟩
        · by_cases hxv : x.1 = v
          · have hyv : y.1 ≠ v := fun h ↦ hne' (hxv.trans h.symm)
            obtain ⟨_, d, hdD, hdy⟩ :=
              mem_openNeighborhood_iff.mp (hD.openNeighborhood_eq.symm.subset (hNS hyN))
            exact ⟨d, by simp [B, hxv, hdD], y.1, hy_mem, hdy⟩
          · by_cases hyv : y.1 = v
            · obtain ⟨_, d, hdD, hdx⟩ :=
                mem_openNeighborhood_iff.mp (hD.openNeighborhood_eq.symm.subset (hNS hxN))
              exact ⟨x.1, hx_mem, d, by simp [B, hyv, hdD], hdx.symm⟩
            · exact ⟨x.1, hx_mem, y.1, hy_mem, hcl ⟨hNS hxN, hxv⟩ ⟨hNS hyN, hyv⟩ hne'⟩
    exact ((isMinor_iff _ _).mpr ⟨B, hM⟩).treewidth_le

/-- The safe-contractor extension `γ' : V → ↥Cᶜ` (`main.tex:951-959`) built from a contractor
`γ : ↥(C ∪ N_G(C)) → W` rooted on `S = N_G(C)`: vertices outside `C` map to themselves, while each
vertex `v ∈ C` maps to the unique root `r ∈ S` in its `γ`-fiber. -/
noncomputable def safeContractorMap {G : SimpleGraph V} {C : Set V}
    {γ : ↥(C ∪ openNeighborhood G C) → W}
    (hroot : IsRootedContractorOn (G.induce (C ∪ openNeighborhood G C))
      (Subtype.val ⁻¹' openNeighborhood G C) γ) (v : V) : ↥Cᶜ :=
  by
    classical
    exact if hv : v ∈ C then
      let hex := hroot.2 (γ ⟨v, Or.inl hv⟩)
      let r := Classical.choose hex
      let hrS : r.1 ∈ openNeighborhood G C := (Classical.choose_spec hex).1.2
      ⟨r.1, fun hrC ↦ Set.disjoint_left.mp (disjoint_openNeighborhood G C) hrC hrS⟩
    else ⟨v, hv⟩

/-- Properties of `safeContractorMap`: `γ'` is a contractor of `G` and `G / γ'` equals
`(G \ C) ∪ K(S)` (`(fillClique G S).induce Cᶜ`, `main.tex:955-956`). -/
theorem safeContractorMap_spec {G : SimpleGraph V} {C : Set V}
    {γ : ↥(C ∪ openNeighborhood G C) → W}
    (hroot : IsRootedContractorOn (G.induce (C ∪ openNeighborhood G C))
      (Subtype.val ⁻¹' openNeighborhood G C) γ)
    (htop : contractGraph (G.induce (C ∪ openNeighborhood G C)) γ = ⊤) :
    IsContractor G (safeContractorMap hroot) ∧
      contractGraph G (safeContractorMap hroot) =
        (fillClique G (openNeighborhood G C)).induce Cᶜ := by
  classical
  let S := openNeighborhood G C
  let γ' := safeContractorMap hroot
  have hγ'_compl : ∀ (v : V) (hv : v ∉ C), γ' v = ⟨v, hv⟩ := fun v hv ↦ by
    change safeContractorMap hroot v = ⟨v, hv⟩
    unfold safeContractorMap; exact dite_eq_right_of_eq_false (eq_false hv)
  have hγ'_valC : ∀ (v : V) (hv : v ∈ C),
      (γ' v).1 = (Classical.choose (hroot.2 (γ ⟨v, Or.inl hv⟩))).1 := fun v hv ↦ by
    change (safeContractorMap hroot v).1 = _
    unfold safeContractorMap; rw [dite_eq_left_of_eq_true (eq_true hv)]
  have hγ'_memS : ∀ (v : V) (hv : v ∈ C), (γ' v).1 ∈ S := fun v hv ↦ by
    rw [hγ'_valC v hv]
    exact (Classical.choose_spec (hroot.2 (γ ⟨v, Or.inl hv⟩))).1.2
  have hγ'_memC : ∀ (v : V) (hv : v ∈ C),
      γ ⟨(γ' v).1, Or.inr (hγ'_memS v hv)⟩ = γ ⟨v, Or.inl hv⟩ := fun v hv ↦ by
    have hrEq : (⟨(γ' v).1, Or.inr (hγ'_memS v hv)⟩ : ↥(C ∪ S)) =
        Classical.choose (hroot.2 (γ ⟨v, Or.inl hv⟩)) := Subtype.ext (hγ'_valC v hv)
    rw [hrEq]
    exact (Classical.choose_spec (hroot.2 (γ ⟨v, Or.inl hv⟩))).1.1
  have hγ'_eq_iff : ∀ (v : V) (hv : v ∈ C ∪ S) (s : ↥Cᶜ) (hs : s.1 ∈ S),
      γ' v = s ↔ γ ⟨v, hv⟩ = γ ⟨s.1, Or.inr hs⟩ := by
    intro v hv s hs
    by_cases hvC : v ∈ C
    · have hS' := hγ'_memS v hvC
      have hγEq := hγ'_memC v hvC
      constructor
      · intro hEq
        have hv' : (⟨(γ' v).1, Or.inr hS'⟩ : ↥(C ∪ S)) = ⟨s.1, Or.inr hs⟩ :=
          Subtype.ext (congrArg (fun z : ↥Cᶜ ↦ z.1) hEq)
        rw [← hv']; exact hγEq.symm
      · intro hγv
        have h1 : (⟨(γ' v).1, Or.inr hS'⟩ : ↥(C ∪ S)) = ⟨s.1, Or.inr hs⟩ :=
          (hroot.2 (γ ⟨v, Or.inl hvC⟩)).unique ⟨hγEq, hS'⟩ ⟨hγv.symm, hs⟩
        exact Subtype.ext (congrArg (fun z : ↥(C ∪ S) ↦ z.1) h1)
    · have hvS : v ∈ S := hv.resolve_left hvC
      rw [hγ'_compl v hvC]
      constructor
      · intro hEq
        have hv' : (⟨v, hv⟩ : ↥(C ∪ S)) = ⟨s.1, Or.inr hs⟩ :=
          Subtype.ext (congrArg (fun z : ↥Cᶜ ↦ z.1) hEq)
        rw [hv']
      · intro hγv
        have h1 : (⟨v, hv⟩ : ↥(C ∪ S)) = ⟨s.1, Or.inr hs⟩ :=
          (hroot.2 (γ ⟨s.1, Or.inr hs⟩)).unique ⟨hγv, hvS⟩ ⟨rfl, hs⟩
        exact Subtype.ext (congrArg (fun z : ↥(C ∪ S) ↦ z.1) h1)
  have hcon : IsContractor G γ' := by
    refine isContractor_iff.mpr ⟨fun s ↦ ⟨s.1, hγ'_compl s.1 s.2⟩, fun s ↦ ?_⟩
    by_cases hsS : s.1 ∈ S
    · let w := γ ⟨s.1, Or.inr hsS⟩
      have hfib : γ' ⁻¹' {s} = Subtype.val '' (γ ⁻¹' {w}) := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
        constructor
        · intro hEq
          have hvCS : v ∈ C ∪ S := by
            by_cases hvC : v ∈ C
            · exact Or.inl hvC
            · rw [hγ'_compl v hvC] at hEq
              have hvs : v = s.1 := congrArg (fun z : ↥Cᶜ ↦ z.1) hEq
              exact Or.inr (hvs ▸ hsS)
          exact ⟨⟨v, hvCS⟩, (hγ'_eq_iff v hvCS s hsS).mp hEq, rfl⟩
        · rintro ⟨⟨v, hvCS⟩, hγv, rfl⟩
          exact (hγ'_eq_iff v hvCS s hsS).mpr hγv
      rw [hfib]
      let eSub : (G.induce (C ∪ S)).induce (γ ⁻¹' {w}) ≃g G.induce (Subtype.val '' (γ ⁻¹' {w})) :=
        { toEquiv := Equiv.Set.image Subtype.val (γ ⁻¹' {w}) Subtype.val_injective
          map_rel_iff' := Iff.rfl }
      exact eSub.connected_iff.mp (hroot.1.connected_preimage w)
    · have hfib : γ' ⁻¹' {s} = {s.1} := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hEq
          by_cases hvC : v ∈ C
          · exact (hsS ((congrArg (fun z : ↥Cᶜ ↦ z.1) hEq) ▸ hγ'_memS v hvC)).elim
          · rw [hγ'_compl v hvC] at hEq; exact congrArg (fun z : ↥Cᶜ ↦ z.1) hEq
        · rintro rfl; exact hγ'_compl s.1 s.2
      rw [hfib, connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨s.1, rfl⟩⟩⟩
  refine ⟨hcon, ?_⟩
  ext x y
  rw [contractGraph_adj_iff]
  change (x ≠ y ∧ ∃ u v : V, G.Adj u v ∧ γ' u = x ∧ γ' v = y) ↔
    G.Adj x.1 y.1 ∨ (x.1 ≠ y.1 ∧ x.1 ∈ S ∧ y.1 ∈ S)
  constructor
  · rintro ⟨hne, u, v, huv, rfl, rfl⟩
    by_cases huC : u ∈ C
    · have hux : (γ' u).1 ∈ S := hγ'_memS u huC
      have hvy : (γ' v).1 ∈ S := by
        by_cases hvC : v ∈ C
        · exact hγ'_memS v hvC
        · rw [hγ'_compl v hvC]
          exact mem_openNeighborhood_iff.mpr ⟨hvC, u, huC, huv⟩
      exact Or.inr ⟨Subtype.coe_ne_coe.mpr hne, hux, hvy⟩
    · by_cases hvC : v ∈ C
      · have hvy : (γ' v).1 ∈ S := hγ'_memS v hvC
        have hux : (γ' u).1 ∈ S := by
          rw [hγ'_compl u huC]
          exact mem_openNeighborhood_iff.mpr ⟨huC, v, hvC, huv.symm⟩
        exact Or.inr ⟨Subtype.coe_ne_coe.mpr hne, hux, hvy⟩
      · rw [hγ'_compl u huC, hγ'_compl v hvC]
        exact Or.inl huv
  · rintro (hG | ⟨hne, hxS, hyS⟩)
    · exact ⟨Subtype.coe_ne_coe.mp hG.ne, x.1, y.1, hG, hγ'_compl x.1 x.2, hγ'_compl y.1 y.2⟩
    · have hne' : x ≠ y := Subtype.coe_ne_coe.mp hne
      have hγne : γ ⟨x.1, Or.inr hxS⟩ ≠ γ ⟨y.1, Or.inr hyS⟩ := fun hEq ↦
        hne (congrArg (fun z : ↥(C ∪ S) ↦ z.1)
          ((hroot.2 (γ ⟨x.1, Or.inr hxS⟩)).unique ⟨rfl, hxS⟩ ⟨hEq.symm, hyS⟩))
      have hadj_top : (contractGraph (G.induce (C ∪ S)) γ).Adj
          (γ ⟨x.1, Or.inr hxS⟩) (γ ⟨y.1, Or.inr hyS⟩) := by
        rw [htop, top_adj]; exact hγne
      obtain ⟨_, a, b, hab, ha, hb⟩ := contractGraph_adj_iff.mp hadj_top
      exact ⟨hne', a.1, b.1, hab, (hγ'_eq_iff a.1 a.2 x hxS).mpr ha,
        (hγ'_eq_iff b.1 b.2 y hyS).mpr hb⟩

/-- **Exact treewidth identity for the safe-contractor extension** (sharp repair (i) for
`main.tex:956-959`):
`tw(G ∪ K(S)) = max tw(G / γ') tw(G[C ∪ S] ∪ K(S))`. -/
theorem fillClique_treewidth_eq_max_safeContractor [Finite V] {G : SimpleGraph V} {C : Set V}
    {γ : ↥(C ∪ openNeighborhood G C) → W}
    (hroot : IsRootedContractorOn (G.induce (C ∪ openNeighborhood G C))
      (Subtype.val ⁻¹' openNeighborhood G C) γ)
    (htop : contractGraph (G.induce (C ∪ openNeighborhood G C)) γ = ⊤) :
    (fillClique G (openNeighborhood G C)).treewidth =
      max (contractGraph G (safeContractorMap hroot)).treewidth
        ((fillClique G (openNeighborhood G C)).induce (C ∪ openNeighborhood G C)).treewidth := by
  let S := openNeighborhood G C
  let F := fillClique G S
  have hAB : Disjoint C (C ∪ S)ᶜ := Set.disjoint_right.mpr fun _ h1 h2 ↦ h1 (Or.inl h2)
  have hcov : C ∪ (C ∪ S)ᶜ ∪ S = Set.univ := by
    ext x; by_cases hxC : x ∈ C <;> by_cases hxS : x ∈ S <;> simp [hxC, hxS]
  have hanti : IsAntiCompleteBetween F C (C ∪ S)ᶜ :=
    isAntiCompleteBetween_iff.mpr fun a ha b hb hab ↦ by
      rcases fillClique_adj_iff.mp hab with hG | ⟨_, haS, _⟩
      · exact hb (Or.inr (mem_openNeighborhood_iff.mpr ⟨fun hbC ↦ hb (Or.inl hbC), a, ha, hG⟩))
      · exact Set.disjoint_left.mp (disjoint_openNeighborhood G C) ha haS
  have htw := treewidth_of_clique_sep hAB hcov hanti (isClique_fillClique G S)
  have hEqB : (C ∪ S)ᶜ ∪ S = Cᶜ := by
    ext x; by_cases hxC : x ∈ C <;> by_cases hxS : x ∈ S
    · exact absurd hxS (fun h ↦ Set.disjoint_left.mp (disjoint_openNeighborhood G C) hxC h)
    · simp [hxC, hxS]
    · simp [hxC, hxS]
    · simp [hxC, hxS]
  have heB : F.induce ((C ∪ S)ᶜ ∪ S) ≃g F.induce Cᶜ :=
    { toEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hEqB ▸ hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, hEqB.symm ▸ hx⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  rw [htw, heB.treewidth_eq, (safeContractorMap_spec hroot htop).2, max_comm]

/-- **Theorem `thm:safe` Part 2** (Bodlaender–Koster 2006; `main.tex:924-930`):
if `S = N_G(C)`, `tw(G[C ∪ S] ∪ K(S)) ≤ lb ≤ tw(G)`, and `G[C ∪ S]` has a contractor `γ` rooted on
`S` with `G[C ∪ S] / γ = ⊤`, then `S` is safe for treewidth. -/
theorem isSafeSeparator_of_rooted_complete_contractor [Finite V] {G : SimpleGraph V} {C : Set V}
    {lb : ℕ} (hlb : lb ≤ G.treewidth)
    (htwCS : ((fillClique G (openNeighborhood G C)).induce
      (C ∪ openNeighborhood G C)).treewidth ≤ lb)
    {γ : ↥(C ∪ openNeighborhood G C) → W}
    (hroot : IsRootedContractorOn (G.induce (C ∪ openNeighborhood G C))
      (Subtype.val ⁻¹' openNeighborhood G C) γ)
    (htop : contractGraph (G.induce (C ∪ openNeighborhood G C)) γ = ⊤) :
    IsSafeSeparator G (openNeighborhood G C) := by
  refine le_antisymm (treewidth_le_fillClique G _) ?_
  rw [fillClique_treewidth_eq_max_safeContractor hroot htop]
  exact max_le ((safeContractorMap_spec hroot htop).1.treewidth_le) (htwCS.trans hlb)

/-- **Sharp repair (i) for `main.tex:956-959`**: under the hypotheses of `thm:safe` (2),
`G.treewidth = max (contractGraph G γ').treewidth tw(G[C ∪ S] ∪ K(S))`. -/
theorem safeContractor_treewidth_eq_max [Finite V] {G : SimpleGraph V} {C : Set V}
    {lb : ℕ} (hlb : lb ≤ G.treewidth)
    (htwCS : ((fillClique G (openNeighborhood G C)).induce
      (C ∪ openNeighborhood G C)).treewidth ≤ lb)
    {γ : ↥(C ∪ openNeighborhood G C) → W}
    (hroot : IsRootedContractorOn (G.induce (C ∪ openNeighborhood G C))
      (Subtype.val ⁻¹' openNeighborhood G C) γ)
    (htop : contractGraph (G.induce (C ∪ openNeighborhood G C)) γ = ⊤) :
    G.treewidth =
      max (contractGraph G (safeContractorMap hroot)).treewidth
        ((fillClique G (openNeighborhood G C)).induce (C ∪ openNeighborhood G C)).treewidth := by
  rw [isSafeSeparator_of_rooted_complete_contractor hlb htwCS hroot htop,
    fillClique_treewidth_eq_max_safeContractor hroot htop]

/-- **Sharp repair (ii) for `main.tex:956-959`**: when `tw(G[C ∪ S] ∪ K(S)) < tw(G)`, the safe
contractor extension preserves exact treewidth: `tw(G / γ') = tw(G)`. -/
theorem safeContractor_treewidth_eq_of_lt [Finite V] {G : SimpleGraph V} {C : Set V}
    (hlt : ((fillClique G (openNeighborhood G C)).induce (C ∪ openNeighborhood G C)).treewidth <
      G.treewidth)
    {γ : ↥(C ∪ openNeighborhood G C) → W}
    (hroot : IsRootedContractorOn (G.induce (C ∪ openNeighborhood G C))
      (Subtype.val ⁻¹' openNeighborhood G C) γ)
    (htop : contractGraph (G.induce (C ∪ openNeighborhood G C)) γ = ⊤) :
    (contractGraph G (safeContractorMap hroot)).treewidth = G.treewidth := by
  have hmax := safeContractor_treewidth_eq_max (lb := G.treewidth) le_rfl hlt.le hroot htop
  omega

/-- **Sharp repair (iii) for `main.tex:956-959`** (RTW decision equivalence): for any target `k`
with `tw(G[C ∪ S] ∪ K(S)) ≤ k`, `tw(G) ≤ k ↔ tw(G / γ') ≤ k`. -/
theorem safeContractor_treewidth_le_iff [Finite V] {G : SimpleGraph V} {C : Set V} {k : ℕ}
    (htwCS : ((fillClique G (openNeighborhood G C)).induce
      (C ∪ openNeighborhood G C)).treewidth ≤ k)
    {γ : ↥(C ∪ openNeighborhood G C) → W}
    (hroot : IsRootedContractorOn (G.induce (C ∪ openNeighborhood G C))
      (Subtype.val ⁻¹' openNeighborhood G C) γ)
    (htop : contractGraph (G.induce (C ∪ openNeighborhood G C)) γ = ⊤) :
    G.treewidth ≤ k ↔ (contractGraph G (safeContractorMap hroot)).treewidth ≤ k := by
  constructor
  · intro hG
    exact ((safeContractorMap_spec hroot htop).1.treewidth_le).trans hG
  · intro hcon
    refine (treewidth_le_fillClique G (openNeighborhood G C)).trans ?_
    rw [fillClique_treewidth_eq_max_safeContractor hroot htop]
    exact max_le hcon htwCS

/-- **Safe-contractor PMC lifting (`main.tex:960-976`)**: when `G[C]` is connected and
`S = N_G(C)` is a minimal separator of `G`, every PMC of `(G \ C) ∪ K(S)` and every PMC of
`G[C ∪ S] ∪ K(S)` lifts to a PMC of `G`, and combining PMC sets `P₁` and `P₂` with width `≤ k`
yields `P = P₁' ∪ P₂' ⊆ Π(G)` with `tw_P(G) ≤ k` (correcting the `Π'₂` typo on line 975). -/
theorem safeContractor_liftPMCs [Finite V] {G : SimpleGraph V} {C : Set V}
    (hCconn : (G.induce C).Connected) (hSmin : IsMinimalSeparator G (openNeighborhood G C))
    {P₁ : Set (Set ↥Cᶜ)} {P₂ : Set (Set ↥(C ∪ openNeighborhood G C))} {k : ℕ}
    (hP₁sub : P₁ ⊆ pmcs ((fillClique G (openNeighborhood G C)).induce Cᶜ))
    (hP₂sub : P₂ ⊆ pmcs ((fillClique G (openNeighborhood G C)).induce (C ∪ openNeighborhood G C)))
    (hP₁tw : pmcTreewidth ((fillClique G (openNeighborhood G C)).induce Cᶜ) P₁ ≤ (k : ℕ∞))
    (hP₂tw : pmcTreewidth ((fillClique G (openNeighborhood G C)).induce
      (C ∪ openNeighborhood G C)) P₂ ≤ (k : ℕ∞)) :
    let P : Set (Set V) :=
      ((fun X : Set ↥Cᶜ ↦ Subtype.val '' X) '' P₁) ∪
        ((fun X : Set ↥(C ∪ openNeighborhood G C) ↦ Subtype.val '' X) '' P₂)
    P ⊆ pmcs G ∧ pmcTreewidth G P ≤ (k : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S := openNeighborhood G C
  let F := fillClique G S
  let G₁ := F.induce Cᶜ
  let G₂ := F.induce (C ∪ S)
  have hCS_disj : Disjoint C S := disjoint_openNeighborhood G C
  have hCfullG : IsFullComponentOf G S C :=
    isFullComponentOf_iff.mpr ⟨isConnectedComponentOf_compl_openNeighborhood hCconn, rfl⟩
  obtain ⟨D, hDfullG, hCD_disj⟩ : ∃ D : Set V, IsFullComponentOf G S D ∧ Disjoint C D := by
    obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ := isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hSmin
    rcases hCfullG.isConnectedComponentOf.eq_or_disjoint hC₁.isConnectedComponentOf with rfl | hd
    · exact ⟨C₂, hC₂, hdisj⟩
    · exact ⟨C₁, hC₁, hd⟩
  have hDsubCcompl : D ⊆ Cᶜ := Set.subset_compl_iff_disjoint_right.mpr hCD_disj.symm
  have hglue_min : ∀ (H₁ : SimpleGraph ↥Cᶜ) (H₂ : SimpleGraph ↥(C ∪ S)),
      IsMinimalTriangulation G₁ H₁ → IsMinimalTriangulation G₂ H₂ →
      ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧
        (∀ X₁ : Set ↥Cᶜ, Maximal H₁.IsClique X₁ → Maximal H.IsClique (Subtype.val '' X₁)) ∧
        (∀ X₂ : Set ↥(C ∪ S), Maximal H₂.IsClique X₂ → Maximal H.IsClique (Subtype.val '' X₂)) := by
    intro H₁ H₂ hH₁ hH₂
    let H : SimpleGraph V :=
      { Adj := fun u v ↦
          (∃ (hu : u ∈ Cᶜ) (hv : v ∈ Cᶜ), H₁.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
          (∃ (hu : u ∈ C ∪ S) (hv : v ∈ C ∪ S), H₂.Adj ⟨u, hu⟩ ⟨v, hv⟩)
        symm := ⟨fun _ _ h ↦ h.imp (fun ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩)
          (fun ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩)⟩
        loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, hadj⟩ ↦ hadj.ne rfl)
          (fun ⟨_, _, hadj⟩ ↦ hadj.ne rfl)⟩ }
    have hH_ind₁ : ∀ u v : ↥Cᶜ, H.Adj u.1 v.1 ↔ H₁.Adj u v := by
      intro u v
      refine ⟨fun h ↦ h.elim (fun ⟨_, _, h1⟩ ↦ h1) (fun ⟨hu2, hv2, h2⟩ ↦ ?_),
        fun h1 ↦ Or.inl ⟨u.2, v.2, h1⟩⟩
      have huS : u.1 ∈ S := hu2.resolve_left u.2
      have hvS : v.1 ∈ S := hv2.resolve_left v.2
      exact hH₁.le (Or.inr ⟨fun hEq ↦ h2.ne (Subtype.ext hEq), huS, hvS⟩)
    have hH_ind₂ : ∀ u v : ↥(C ∪ S), H.Adj u.1 v.1 ↔ H₂.Adj u v := by
      intro u v
      refine ⟨fun h ↦ h.elim (fun ⟨hu1, hv1, h1⟩ ↦ ?_) (fun ⟨_, _, h2⟩ ↦ h2),
        fun h2 ↦ Or.inr ⟨u.2, v.2, h2⟩⟩
      have huS : u.1 ∈ S := u.2.resolve_left hu1
      have hvS : v.1 ∈ S := v.2.resolve_left hv1
      exact hH₂.le (Or.inr ⟨fun hEq ↦ h1.ne (Subtype.ext hEq), huS, hvS⟩)
    have hH_anti : IsAntiCompleteBetween H C (C ∪ S)ᶜ :=
      isAntiCompleteBetween_iff.mpr fun a ha b hb hab ↦
        hab.elim (fun ⟨ha1, _, _⟩ ↦ ha1 ha) (fun ⟨_, hb2, _⟩ ↦ hb hb2)
    have hH_clS : H.IsClique S := fun a ha b hb hne ↦
      Or.inr ⟨Or.inr ha, Or.inr hb, hH₂.le (Or.inr ⟨hne, ha, hb⟩)⟩
    have hGH : G ≤ H := fun u v huv ↦ by
      by_cases huC : u ∈ C
      · have hvCS : v ∈ C ∪ S := by
          by_cases hvC : v ∈ C
          · exact Or.inl hvC
          · exact Or.inr (mem_openNeighborhood_iff.mpr ⟨hvC, u, huC, huv⟩)
        exact Or.inr ⟨Or.inl huC, hvCS, hH₂.le (Or.inl huv)⟩
      · by_cases hvC : v ∈ C
        · have huS : u ∈ S := mem_openNeighborhood_iff.mpr ⟨huC, v, hvC, huv.symm⟩
          exact Or.inr ⟨Or.inr huS, Or.inl hvC, hH₂.le (Or.inl huv)⟩
        · exact Or.inl ⟨huC, hvC, hH₁.le (Or.inl huv)⟩
    have hH_chordal : H.IsChordal := by
      have hAB : Disjoint C (C ∪ S)ᶜ := Set.disjoint_right.mpr fun _ h1 h2 ↦ h1 (Or.inl h2)
      have hcov : C ∪ (C ∪ S)ᶜ ∪ S = Set.univ := by
        ext x; by_cases hxC : x ∈ C <;> by_cases hxS : x ∈ S <;> simp [hxC, hxS]
      have hEqB : (C ∪ S)ᶜ ∪ S = Cᶜ := by
        ext x; by_cases hxC : x ∈ C <;> by_cases hxS : x ∈ S
        · exact absurd hxS (fun h ↦ Set.disjoint_left.mp hCS_disj hxC h)
        · simp [hxC, hxS]
        · simp [hxC, hxS]
        · simp [hxC, hxS]
      have he1 : H.induce (C ∪ S) ≃g H₂ :=
        { toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ (hH_ind₂ a b).symm }
      have he2 : H.induce ((C ∪ S)ᶜ ∪ S) ≃g H₁ :=
        { toEquiv :=
            { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hEqB ▸ hx⟩
              invFun := fun ⟨x, hx⟩ ↦ ⟨x, hEqB.symm ▸ hx⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
          map_rel_iff' := fun {a b} ↦ (hH_ind₁ ⟨a.1, hEqB ▸ a.2⟩ ⟨b.1, hEqB ▸ b.2⟩).symm }
      exact isChordal_of_clique_sep hAB hcov hH_anti hH_clS
        (he1.isChordal_iff.mpr hH₂.isChordal) (he2.isChordal_iff.mpr hH₁.isChordal)
    have hHmin : IsMinimalTriangulation G H := by
      refine isMinimalTriangulation_iff.mpr ⟨isTriangulation_iff.mpr ⟨hGH, hH_chordal⟩,
        fun H' hH' hle ↦ ?_⟩
      obtain ⟨hGH', hH'ch⟩ := isTriangulation_iff.mp hH'
      have hH'_clS : H'.IsClique S := by
        obtain ⟨c₀, hc₀⟩ := hCfullG.nonempty
        obtain ⟨d₀, hd₀⟩ := hDfullG.nonempty
        have hsep : H'.IsVertexSep c₀ d₀ S := by
          refine isVertexSep_iff.mpr ⟨fun h ↦ hCS_disj.le_bot ⟨hc₀, h⟩,
            fun h ↦ hDfullG.disjoint_sep.le_bot ⟨hd₀, h⟩, fun p ↦ ?_⟩
          have hwalk_exit : ∀ {x y : V} (q : H'.Walk x y), x ∈ C → y ∉ C →
              ∃ z ∈ q.support, z ∈ S := by
            intro x y q
            induction q with
            | nil => intro hx hy; exact (hy hx).elim
            | @cons a b _ hab _ ih =>
              intro ha hy
              by_cases hbC : b ∈ C
              · obtain ⟨z, hz, hzS⟩ := ih hbC hy
                exact ⟨z, List.mem_cons_of_mem _ hz, hzS⟩
              · have hbS : b ∈ S := by
                  by_contra hbnotS
                  exact hH_anti.not_adj ha (fun h ↦ h.elim hbC hbnotS) (hle hab)
                exact ⟨b, by simp, hbS⟩
          exact hwalk_exit p hc₀ fun h ↦ Set.disjoint_left.mp hCD_disj h hd₀
        have hminSep : H'.IsMinVertexSep c₀ d₀ S := by
          refine ⟨hsep, fun S' hS'sub hS'sep ↦ Set.Subset.antisymm hS'sub fun s hsS ↦ ?_⟩
          by_contra hsS'
          obtain ⟨_, c, hcC, hcs⟩ :=
            mem_openNeighborhood_iff.mp (hCfullG.openNeighborhood_eq.symm.subset hsS)
          obtain ⟨_, d, hdD, hds⟩ :=
            mem_openNeighborhood_iff.mp (hDfullG.openNeighborhood_eq.symm.subset hsS)
          obtain ⟨pc, hpc⟩ := reachable_induce_iff.mp (hCconn.preconnected ⟨c₀, hc₀⟩ ⟨c, hcC⟩)
          obtain ⟨pd, hpd⟩ := reachable_induce_iff.mp
            (hDfullG.isConnectedComponentOf.connected.preconnected ⟨d, hdD⟩ ⟨d₀, hd₀⟩)
          let p : H'.Walk c₀ d₀ :=
            ((pc.map (Hom.ofLE hGH')).concat (hGH' hcs)).append
              (.cons (hGH' hds.symm) (pd.map (Hom.ofLE hGH')))
          obtain ⟨z, hz, hzS'⟩ := (isVertexSep_iff.mp hS'sep).2.2 p
          rw [Walk.mem_support_append_iff, Walk.support_concat, Walk.support_cons,
            List.mem_append, List.mem_singleton, List.mem_cons] at hz
          have hmem_map : ∀ {x y : V} (q : G.Walk x y) (U : Set V),
              (∀ w ∈ q.support, w ∈ U) → ∀ w ∈ (q.map (Hom.ofLE hGH')).support, w ∈ U := by
            intro x y q U hq w hw
            have hw' : w ∈ q.support.map (Hom.ofLE hGH') := by rwa [← Walk.support_map]
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw'
            exact hq t ht
          rcases hz with (h1 | hzs) | (hzs | h3)
          · exact hCS_disj.le_bot ⟨hmem_map pc C hpc z h1, hS'sub hzS'⟩
          · exact hsS' (hzs ▸ hzS')
          · exact hsS' (hzs ▸ hzS')
          · exact hDfullG.disjoint_sep.le_bot ⟨hmem_map pd D hpd z h3, hS'sub hzS'⟩
        exact IsChordal.isClique_of_isMinVertexSep hH'ch hminSep
      have hH'1_eq : H'.induce Cᶜ = H₁ := by
        refine (isMinimalTriangulation_iff.mp hH₁).2 (isTriangulation_iff.mpr ⟨?_, hH'ch.induce Cᶜ⟩)
          fun a b hab ↦ (hH_ind₁ a b).mp (hle hab)
        rintro a b (hG | ⟨hne, haS, hbS⟩)
        · exact hGH' hG
        · exact hH'_clS haS hbS hne
      have hH'2_eq : H'.induce (C ∪ S) = H₂ := by
        refine (isMinimalTriangulation_iff.mp hH₂).2 (isTriangulation_iff.mpr ⟨?_, hH'ch.induce _⟩)
          fun a b hab ↦ (hH_ind₂ a b).mp (hle hab)
        rintro a b (hG | ⟨hne, haS, hbS⟩)
        · exact hGH' hG
        · exact hH'_clS haS hbS hne
      ext u v
      refine ⟨fun h ↦ hle h, fun h ↦ ?_⟩
      rcases h with ⟨hu1, hv1, h1⟩ | ⟨hu2, hv2, h2⟩
      · have : (H'.induce Cᶜ).Adj ⟨u, hu1⟩ ⟨v, hv1⟩ := hH'1_eq.symm ▸ h1
        exact this
      · have : (H'.induce (C ∪ S)).Adj ⟨u, hu2⟩ ⟨v, hv2⟩ := hH'2_eq.symm ▸ h2
        exact this
    refine ⟨H, hHmin, fun X₁ hX₁max ↦ ?_, fun X₂ hX₂max ↦ ?_⟩
    · refine ⟨fun a ha b hb hne ↦ ?_, fun Z hZcl hXZ z hz ↦ ?_⟩
      · obtain ⟨u, hu, rfl⟩ := ha
        obtain ⟨v, hv, rfl⟩ := hb
        exact (hH_ind₁ u v).mpr (hX₁max.prop hu hv (Subtype.coe_ne_coe.mp hne))
      · have hX₁_not_sub_S : ¬ Subtype.val '' X₁ ⊆ S := by
          intro hsub
          have hSsub_X₁ : Subtype.val ⁻¹' S ⊆ X₁ := by
            have hclS₁ : H₁.IsClique (Subtype.val ⁻¹' S) :=
              fun a ha b hb hne ↦ hH₁.le (Or.inr ⟨Subtype.coe_ne_coe.mpr hne, ha, hb⟩)
            have hEq : X₁ ⊆ Subtype.val ⁻¹' S := fun x hx ↦ hsub ⟨x, hx, rfl⟩
            have hX₁eq := hX₁max.le_of_ge hclS₁ hEq
            exact hX₁eq
          have hD'conn : (H₁.induce (Subtype.val ⁻¹' D)).Connected := by
            let eD : G.induce D ≃g G₁.induce (Subtype.val ⁻¹' D) :=
              { toEquiv :=
                  { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hDsubCcompl hx⟩, hx⟩
                    invFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
                    left_inv := fun ⟨_, _⟩ ↦ rfl
                    right_inv := fun ⟨_, _⟩ ↦ rfl }
                map_rel_iff' := fun {a b} ↦ by
                  change G₁.Adj ⟨a.1, hDsubCcompl a.2⟩ ⟨b.1, hDsubCcompl b.2⟩ ↔ G.Adj a.1 b.1
                  simp only [G₁, F, induce_adj, fillClique_adj_iff]
                  exact ⟨fun h ↦ h.resolve_right fun ⟨_, haS, _⟩ ↦
                    hDfullG.disjoint_sep.le_bot ⟨a.2, haS⟩, Or.inl⟩ }
            rw [connected_iff]
            refine ⟨fun a b ↦ ?_,
              (eD.connected_iff.mp hDfullG.isConnectedComponentOf.connected).nonempty⟩
            obtain ⟨p, hp⟩ := reachable_induce_iff.mp
              ((eD.connected_iff.mp hDfullG.isConnectedComponentOf.connected).preconnected a b)
            exact reachable_induce_iff.mpr ⟨p.map (Hom.ofLE hH₁.le), fun w hw ↦ by
              have hw' : w ∈ p.support.map (Hom.ofLE hH₁.le) := by rwa [← Walk.support_map]
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw'
              exact hp t ht⟩
          have hD'ne : (Subtype.val ⁻¹' D : Set ↥Cᶜ).Nonempty := by
            obtain ⟨d, hd⟩ := hDfullG.nonempty; exact ⟨⟨d, hDsubCcompl hd⟩, hd⟩
          have hD'disj : Disjoint (Subtype.val ⁻¹' D : Set ↥Cᶜ) X₁ :=
            Set.disjoint_left.mpr fun x hxD hxX₁ ↦
              hDfullG.disjoint_sep.le_bot ⟨hxD, hsub ⟨x, hxX₁, rfl⟩⟩
          have hD'full : X₁ ⊆ openNeighborhood H₁ (Subtype.val ⁻¹' D) := fun x hxX₁ ↦ by
            have hxS : x.1 ∈ S := hsub ⟨x, hxX₁, rfl⟩
            obtain ⟨_, d, hdD, hdx⟩ :=
              mem_openNeighborhood_iff.mp (hDfullG.openNeighborhood_eq.symm.subset hxS)
            exact mem_openNeighborhood_iff.mpr
              ⟨fun hxD ↦ hDfullG.disjoint_sep.le_bot ⟨hxD, hxS⟩,
                ⟨d, hDsubCcompl hdD⟩, hdD, hH₁.le (Or.inl hdx)⟩
          exact not_maximal_isClique_of_exists_fullComponent hH₁.isChordal hX₁max hD'ne hD'disj
            hD'conn hD'full
        obtain ⟨y, ⟨u, huX₁, rfl⟩, hyS⟩ := Set.not_subset.mp hX₁_not_sub_S
        have hzC : z ∉ C := fun hzC' ↦ by
          have huz : u.1 ≠ z := fun h ↦ u.2 (h ▸ hzC')
          exact hH_anti.not_adj hzC' (fun h ↦ h.elim u.2 hyS)
            (hZcl hz (hXZ ⟨u, huX₁, rfl⟩) huz.symm)
        have hZsub : Z ⊆ Cᶜ := fun w hwZ hwC ↦ by
          have huw : u.1 ≠ w := fun h ↦ u.2 (h ▸ hwC)
          exact hH_anti.not_adj hwC (fun h ↦ h.elim u.2 hyS)
            (hZcl hwZ (hXZ ⟨u, huX₁, rfl⟩) huw.symm)
        have hZ₁cl : H₁.IsClique (Subtype.val ⁻¹' Z) := fun a ha b hb hne ↦
          (hH_ind₁ a b).mp (hZcl ha hb (Subtype.coe_ne_coe.mpr hne))
        have hX₁subZ₁ : X₁ ⊆ Subtype.val ⁻¹' Z := fun x hx ↦ hXZ ⟨x, hx, rfl⟩
        exact ⟨⟨z, hzC⟩, hX₁max.le_of_ge hZ₁cl hX₁subZ₁ hz, rfl⟩
    · refine ⟨fun a ha b hb hne ↦ ?_, fun Z hZcl hXZ z hz ↦ ?_⟩
      · obtain ⟨u, hu, rfl⟩ := ha
        obtain ⟨v, hv, rfl⟩ := hb
        exact (hH_ind₂ u v).mpr (hX₂max.prop hu hv (Subtype.coe_ne_coe.mp hne))
      · have hX₂_not_sub_S : ¬ Subtype.val '' X₂ ⊆ S := by
          intro hsub
          have hC'conn : (H₂.induce (Subtype.val ⁻¹' C)).Connected := by
            let eC : G.induce C ≃g G₂.induce (Subtype.val ⁻¹' C) :=
              { toEquiv :=
                  { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, Or.inl hx⟩, hx⟩
                    invFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
                    left_inv := fun ⟨_, _⟩ ↦ rfl
                    right_inv := fun ⟨_, _⟩ ↦ rfl }
                map_rel_iff' := fun {a b} ↦ by
                  change G₂.Adj ⟨a.1, Or.inl a.2⟩ ⟨b.1, Or.inl b.2⟩ ↔ G.Adj a.1 b.1
                  simp only [G₂, F, induce_adj, fillClique_adj_iff]
                  exact ⟨fun h ↦ h.resolve_right fun ⟨_, haS, _⟩ ↦
                    hCS_disj.le_bot ⟨a.2, haS⟩, Or.inl⟩ }
            rw [connected_iff]
            refine ⟨fun a b ↦ ?_, (eC.connected_iff.mp hCconn).nonempty⟩
            obtain ⟨p, hp⟩ := reachable_induce_iff.mp
              ((eC.connected_iff.mp hCconn).preconnected a b)
            exact reachable_induce_iff.mpr ⟨p.map (Hom.ofLE hH₂.le), fun w hw ↦ by
              have hw' : w ∈ p.support.map (Hom.ofLE hH₂.le) := by rwa [← Walk.support_map]
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw'
              exact hp t ht⟩
          have hC'ne : (Subtype.val ⁻¹' C : Set ↥(C ∪ S)).Nonempty := by
            obtain ⟨c, hc⟩ := hCfullG.nonempty; exact ⟨⟨c, Or.inl hc⟩, hc⟩
          have hC'disj : Disjoint (Subtype.val ⁻¹' C : Set ↥(C ∪ S)) X₂ :=
            Set.disjoint_left.mpr fun x hxC hxX₂ ↦ hCS_disj.le_bot ⟨hxC, hsub ⟨x, hxX₂, rfl⟩⟩
          have hC'full : X₂ ⊆ openNeighborhood H₂ (Subtype.val ⁻¹' C) := fun x hxX₂ ↦ by
            have hxS : x.1 ∈ S := hsub ⟨x, hxX₂, rfl⟩
            obtain ⟨_, c, hcC, hcx⟩ :=
              mem_openNeighborhood_iff.mp (hCfullG.openNeighborhood_eq.symm.subset hxS)
            exact mem_openNeighborhood_iff.mpr
              ⟨fun hxC ↦ hCS_disj.le_bot ⟨hxC, hxS⟩,
                ⟨c, Or.inl hcC⟩, hcC, hH₂.le (Or.inl hcx)⟩
          exact not_maximal_isClique_of_exists_fullComponent hH₂.isChordal hX₂max hC'ne hC'disj
            hC'conn hC'full
        obtain ⟨y, ⟨u, huX₂, rfl⟩, hyS⟩ := Set.not_subset.mp hX₂_not_sub_S
        have huC : u.1 ∈ C := u.2.resolve_right hyS
        have hzCS : z ∈ C ∪ S := by
          by_contra hznot
          have huz : u.1 ≠ z := fun h ↦ hznot (Or.inl (h ▸ huC))
          exact hH_anti.not_adj huC hznot (hZcl (hXZ ⟨u, huX₂, rfl⟩) hz huz)
        have hZ₂cl : H₂.IsClique (Subtype.val ⁻¹' Z) := fun a ha b hb hne ↦
          (hH_ind₂ a b).mp (hZcl ha hb (Subtype.coe_ne_coe.mpr hne))
        have hX₂subZ₂ : X₂ ⊆ Subtype.val ⁻¹' Z := fun x hx ↦ hXZ ⟨x, hx, rfl⟩
        exact ⟨⟨z, hzCS⟩, hX₂max.le_of_ge hZ₂cl hX₂subZ₂ hz, rfl⟩
  let P : Set (Set V) :=
    ((fun X : Set ↥Cᶜ ↦ Subtype.val '' X) '' P₁) ∪
      ((fun X : Set ↥(C ∪ S) ↦ Subtype.val '' X) '' P₂)
  refine ⟨?_, ?_⟩
  · rintro _ (⟨X₁, hX₁, rfl⟩ | ⟨X₂, hX₂, rfl⟩)
    · obtain ⟨H₁, hH₁, hX₁max⟩ := isPMC_iff.mp (mem_pmcs_iff.mp (hP₁sub hX₁))
      obtain ⟨H₂, hH₂⟩ := exists_isMinimalTriangulation G₂
      obtain ⟨H, hHmin, hlift₁, -⟩ := hglue_min H₁ H₂ hH₁ hH₂
      exact mem_pmcs_iff.mpr (isPMC_iff.mpr ⟨H, hHmin, hlift₁ X₁ hX₁max⟩)
    · obtain ⟨H₂, hH₂, hX₂max⟩ := isPMC_iff.mp (mem_pmcs_iff.mp (hP₂sub hX₂))
      obtain ⟨H₁, hH₁⟩ := exists_isMinimalTriangulation G₁
      obtain ⟨H, hHmin, -, hlift₂⟩ := hglue_min H₁ H₂ hH₁ hH₂
      exact mem_pmcs_iff.mpr (isPMC_iff.mpr ⟨H, hHmin, hlift₂ X₂ hX₂max⟩)
  · obtain ⟨m₁, T₁, bag₁, hA₁, hW₁⟩ :=
      exists_admitsTD_of_pmcTreewidth_lt_top (lt_of_le_of_lt hP₁tw (ENat.natCast_lt_top k))
    obtain ⟨m₂, T₂, bag₂, hA₂, hW₂⟩ :=
      exists_admitsTD_of_pmcTreewidth_lt_top (lt_of_le_of_lt hP₂tw (ENat.natCast_lt_top k))
    have hScl₁ : G₁.IsClique (Subtype.val ⁻¹' S) :=
      fun a ha b hb hne ↦ Or.inr ⟨Subtype.coe_ne_coe.mpr hne, ha, hb⟩
    have hScl₂ : G₂.IsClique (Subtype.val ⁻¹' S) :=
      fun a ha b hb hne ↦ Or.inr ⟨Subtype.coe_ne_coe.mpr hne, ha, hb⟩
    obtain ⟨r₁, hr₁⟩ := hA₁.isTreeDecomposition.exists_subset_bag_of_isClique (Set.toFinite _) hScl₁
    obtain ⟨r₂, hr₂⟩ := hA₂.isTreeDecomposition.exists_subset_bag_of_isClique (Set.toFinite _) hScl₂
    let I := Fin m₁ ⊕ Fin m₂
    let T : SimpleGraph I :=
      { Adj := fun x y ↦
          match x, y with
          | Sum.inl i, Sum.inl j => T₁.Adj i j
          | Sum.inr i, Sum.inr j => T₂.Adj i j
          | Sum.inl i, Sum.inr j => i = r₁ ∧ j = r₂
          | Sum.inr i, Sum.inl j => i = r₂ ∧ j = r₁
        symm := ⟨by
          rintro (i | i) (j | j) h
          · exact h.symm
          · exact ⟨h.2, h.1⟩
          · exact ⟨h.2, h.1⟩
          · exact h.symm⟩
        loopless := ⟨by
          rintro (i | i) h
          · exact h.ne rfl
          · exact h.ne rfl⟩ }
    let bag : I → Set V := fun x ↦
      match x with
      | Sum.inl i => Subtype.val '' bag₁ i
      | Sum.inr j => Subtype.val '' bag₂ j
    have hT_tree : T.IsTree := by
      let hom₁ : T₁ →g T := { toFun := Sum.inl, map_rel' := id }
      let hom₂ : T₂ →g T := { toFun := Sum.inr, map_rel' := id }
      have hconn : T.Connected := by
        rw [connected_iff]
        refine ⟨fun a b ↦ ?_, ⟨Sum.inl r₁⟩⟩
        have hto : ∀ z : I, T.Reachable z (Sum.inl r₁) := by
          rintro (i | j)
          · obtain ⟨p⟩ := hA₁.isTreeDecomposition.isTree.connected i r₁
            exact (p.map hom₁).reachable
          · obtain ⟨p⟩ := hA₂.isTreeDecomposition.isTree.connected j r₂
            exact (p.map hom₂).reachable.trans
              (Adj.reachable (show T.Adj (Sum.inr r₂) (Sum.inl r₁) from ⟨rfl, rfl⟩))
        exact (hto a).trans (hto b).symm
      refine ⟨hconn, fun u c hc ↦ ?_⟩
      have hside : ∀ {x y : I} (q : T.Walk x y),
          (∀ e ∈ q.edges, e ≠ s(Sum.inl r₁, Sum.inr r₂)) →
          (∃ i, x = Sum.inl i) → ∃ j, y = Sum.inl j := by
        intro x y q
        induction q with
        | nil => intro _ hx; exact hx
        | @cons u₁ v₁ _ huv _ ih =>
          intro hno ⟨i, hi⟩
          subst hi
          cases v₁ with
          | inl j => exact ih (fun e he ↦ hno e (List.mem_cons_of_mem _ he)) ⟨j, rfl⟩
          | inr j =>
            rcases huv with ⟨hi1, hj2⟩
            exact (hno s(Sum.inl i, Sum.inr j) (List.mem_cons_self ..) (by rw [hi1, hj2])).elim
      have hno_cross : ∀ (p : T.Walk (Sum.inl r₁) (Sum.inr r₂)),
          (∀ e ∈ p.edges, e ≠ s(Sum.inl r₁, Sum.inr r₂)) → False := fun p hno ↦ by
        obtain ⟨j, hj⟩ := hside p hno ⟨r₁, rfl⟩
        cases hj
      by_cases hbridge : s(Sum.inl r₁, Sum.inr r₂) ∈ c.edges
      · have hr₁_supp : Sum.inl r₁ ∈ c.support :=
          Walk.fst_mem_support_of_mem_edges c hbridge
        let cr := c.rotate (Sum.inl r₁) hr₁_supp
        have hcr : cr.IsCycle := hc.rotate hr₁_supp
        have hbr_cr : s(Sum.inl r₁, Sum.inr r₂) ∈ cr.edges :=
          (Walk.rotate_edges c (Sum.inl r₁) hr₁_supp).mem_iff.mpr hbridge
        have hcr_absurd : ∀ {b : I} (p : T.Walk (Sum.inl r₁) b) (hb : b = Sum.inl r₁),
            (p.copy rfl hb).IsCycle → s(Sum.inl r₁, Sum.inr r₂) ∈ p.edges → False := by
          intro b p
          cases p with
          | nil => intro hb hcyc _; exact hcyc.ne_nil rfl
          | @cons _ w _ h1w q =>
            rintro rfl hcyc hbr_q0
            simp only [Walk.copy_rfl_rfl] at hcyc
            have htr := hcyc.isTrail.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at htr
            by_cases hw : w = Sum.inr r₂
            · subst hw
              have hq_no : ∀ e ∈ q.edges, e ≠ s(Sum.inl r₁, Sum.inr r₂) := fun e he hEq ↦
                htr.1 (hEq ▸ he)
              exact hno_cross q.reverse fun e he ↦ by
                rw [Walk.edges_reverse, List.mem_reverse] at he; exact hq_no e he
            · have hbr_q : s(Sum.inl r₁, Sum.inr r₂) ∈ q.edges := by
                rw [Walk.edges_cons, List.mem_cons] at hbr_q0
                refine hbr_q0.resolve_left fun hEq ↦ ?_
                rcases Sym2.eq_iff.mp hEq with ⟨_, hEqw⟩ | ⟨hEqw, _⟩
                · exact hw hEqw.symm
                · exact h1w.ne hEqw
              obtain ⟨k, hk, hkeq⟩ := q.mk_mem_edges_iff_exists.mp hbr_q
              have hr₁_not_lt : ∀ j < q.length, q.getVert j ≠ Sum.inl r₁ := fun j hj hEq ↦ by
                have hpt := hcyc.getVert_endpoint_iff (i := j + 1) (by simp; omega)
                rw [Walk.getVert_cons_succ] at hpt
                have hlen : (Walk.cons h1w q).length = q.length + 1 := Walk.length_cons h1w q
                have := hpt.mp hEq
                omega
              rcases Sym2.eq_iff.mp hkeq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hr₁_not_lt k hk h1
              · by_cases hkL : k + 1 = q.length
                · let hq_take := q.take k
                  have hq_take_no : ∀ e ∈ (Walk.cons h1w hq_take).edges,
                      e ≠ s(Sum.inl r₁, Sum.inr r₂) := fun e he hEq ↦ by
                    subst hEq
                    rw [Walk.edges_cons, List.mem_cons] at he
                    rcases he with hhd | he'
                    · rcases Sym2.eq_iff.mp hhd with ⟨_, hw'⟩ | ⟨hw', _⟩
                      · exact hw hw'.symm
                      · exact h1w.ne hw'
                    · obtain ⟨j, hj, hjeq⟩ := hq_take.mk_mem_edges_iff_exists.mp he'
                      have hj_lt : j < k := by simp [hq_take] at hj; omega
                      have h1' : hq_take.getVert j = q.getVert j := by
                        simp [hq_take, Walk.take_getVert, show j ≤ k by omega]
                      have h2' : hq_take.getVert (j + 1) = q.getVert (j + 1) := by
                        simp [hq_take, Walk.take_getVert, show j + 1 ≤ k by omega]
                      rw [h1', h2'] at hjeq
                      rcases Sym2.eq_iff.mp hjeq with ⟨hj1, _⟩ | ⟨_, hj2⟩
                      · exact hr₁_not_lt j (by omega) hj1
                      · exact hr₁_not_lt (j + 1) (by omega) hj2
                  have hq_end : q.getVert k = Sum.inr r₂ := by
                    rcases Sym2.eq_iff.mp hkeq with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact (hr₁_not_lt k hk h1).elim
                    · exact h1
                  exact hno_cross ((Walk.cons h1w hq_take).copy rfl hq_end)
                    fun e he ↦ hq_take_no e (by simpa using he)
                · exact hr₁_not_lt (k + 1) (by omega) h2
        exact hcr_absurd cr rfl (by simpa using hcr) hbr_cr
      · have hno : ∀ e ∈ c.edges, e ≠ s(Sum.inl r₁, Sum.inr r₂) := fun e he hEq ↦ hbridge (hEq ▸ he)
        cases hu : u with
        | inl i₀ =>
          subst hu
          have hproj₁ : ∀ {a b : I} (p : T.Walk a b),
              (∀ e ∈ p.edges, e ≠ s(Sum.inl r₁, Sum.inr r₂)) →
              ∀ (x y : Fin m₁) (ha : a = Sum.inl x) (hb : b = Sum.inl y),
                ∃ q : T₁.Walk x y, p.copy ha hb = q.map hom₁ := by
            intro a b p
            induction p with
            | nil =>
              intro _ x y ha hb
              have hxy : x = y := Sum.inl.inj (ha.symm.trans hb)
              subst hxy ha; exact ⟨.nil, rfl⟩
            | @cons u₁ v₁ _ huv p' ih =>
              intro hno' x y ha hb
              subst ha
              cases v₁ with
              | inl j =>
                obtain ⟨q', hq'⟩ := ih (fun e he ↦ hno' e (List.mem_cons_of_mem _ he)) j y rfl hb
                refine ⟨.cons huv q', ?_⟩
                subst hb; exact congrArg (Walk.cons huv) (by simpa using hq')
              | inr j =>
                rcases huv with ⟨hx1, hj2⟩
                exact (hno' s(Sum.inl x, Sum.inr j) (List.mem_cons_self ..) (by rw [hx1, hj2])).elim
          obtain ⟨q, hq⟩ := hproj₁ c hno i₀ i₀ rfl rfl
          have hq' : c = q.map hom₁ := by simpa using hq
          have hq_cyc : q.IsCycle := by
            rw [Walk.isCycle_def]
            refine ⟨?_, ?_, ?_⟩
            · rw [Walk.isTrail_def]
              have htr := hc.isTrail.edges_nodup
              rw [hq', Walk.edges_map] at htr
              exact List.Nodup.of_map _ htr
            · intro hnil; rw [hnil, Walk.map_nil] at hq'; exact hc.ne_nil hq'
            · have hnd := hc.support_nodup
              cases q with
              | nil => exact (hc.ne_nil (by simpa using hq')).elim
              | cons _ q' =>
                rw [hq', Walk.map_cons, Walk.support_cons, List.tail_cons, Walk.support_map] at hnd
                simpa [Walk.support_cons] using List.Nodup.of_map _ hnd
          exact hA₁.isTreeDecomposition.isTree.isAcyclic q hq_cyc
        | inr i₀ =>
          subst hu
          have hproj₂ : ∀ {a b : I} (p : T.Walk a b),
              (∀ e ∈ p.edges, e ≠ s(Sum.inl r₁, Sum.inr r₂)) →
              ∀ (x y : Fin m₂) (ha : a = Sum.inr x) (hb : b = Sum.inr y),
                ∃ q : T₂.Walk x y, p.copy ha hb = q.map hom₂ := by
            intro a b p
            induction p with
            | nil =>
              intro _ x y ha hb
              have hxy : x = y := Sum.inr.inj (ha.symm.trans hb)
              subst hxy ha; exact ⟨.nil, rfl⟩
            | @cons u₁ v₁ _ huv p' ih =>
              intro hno' x y ha hb
              subst ha
              cases v₁ with
              | inr j =>
                obtain ⟨q', hq'⟩ := ih (fun e he ↦ hno' e (List.mem_cons_of_mem _ he)) j y rfl hb
                refine ⟨.cons huv q', ?_⟩
                subst hb; exact congrArg (Walk.cons huv) (by simpa using hq')
              | inl j =>
                rcases huv with ⟨hx2, hj1⟩
                exact (hno' s(Sum.inr x, Sum.inl j) (List.mem_cons_self ..)
                  (by rw [hx2, hj1]; exact Sym2.eq_swap)).elim
          obtain ⟨q, hq⟩ := hproj₂ c hno i₀ i₀ rfl rfl
          have hq' : c = q.map hom₂ := by simpa using hq
          have hq_cyc : q.IsCycle := by
            rw [Walk.isCycle_def]
            refine ⟨?_, ?_, ?_⟩
            · rw [Walk.isTrail_def]
              have htr := hc.isTrail.edges_nodup
              rw [hq', Walk.edges_map] at htr
              exact List.Nodup.of_map _ htr
            · intro hnil; rw [hnil, Walk.map_nil] at hq'; exact hc.ne_nil hq'
            · have hnd := hc.support_nodup
              cases q with
              | nil => exact (hc.ne_nil (by simpa using hq')).elim
              | cons _ q' =>
                rw [hq', Walk.map_cons, Walk.support_cons, List.tail_cons, Walk.support_map] at hnd
                simpa [Walk.support_cons] using List.Nodup.of_map _ hnd
          exact hA₂.isTreeDecomposition.isTree.isAcyclic q hq_cyc
    have hTD : G.IsTreeDecomposition T bag := by
      refine ⟨hT_tree, ?_, ?_, ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hvC : v ∈ C
        · obtain ⟨j, hj⟩ := hA₂.isTreeDecomposition.exists_mem_of_vertex ⟨v, Or.inl hvC⟩
          exact ⟨Sum.inr j, ⟨⟨v, Or.inl hvC⟩, hj, rfl⟩⟩
        · obtain ⟨i, hi⟩ := hA₁.isTreeDecomposition.exists_mem_of_vertex ⟨v, hvC⟩
          exact ⟨Sum.inl i, ⟨⟨v, hvC⟩, hi, rfl⟩⟩
      · intro u v huv
        by_cases huC : u ∈ C
        · have hvCS : v ∈ C ∪ S := by
            by_cases hvC : v ∈ C
            · exact Or.inl hvC
            · exact Or.inr (mem_openNeighborhood_iff.mpr ⟨hvC, u, huC, huv⟩)
          obtain ⟨j, huj, hvj⟩ := hA₂.isTreeDecomposition.exists_bag_of_adj
            (u := ⟨u, Or.inl huC⟩) (v := ⟨v, hvCS⟩) (Or.inl huv)
          exact ⟨Sum.inr j, ⟨_, huj, rfl⟩, ⟨_, hvj, rfl⟩⟩
        · by_cases hvC : v ∈ C
          · have huS : u ∈ S := mem_openNeighborhood_iff.mpr ⟨huC, v, hvC, huv.symm⟩
            obtain ⟨j, huj, hvj⟩ := hA₂.isTreeDecomposition.exists_bag_of_adj
              (u := ⟨u, Or.inr huS⟩) (v := ⟨v, Or.inl hvC⟩) (Or.inl huv)
            exact ⟨Sum.inr j, ⟨_, huj, rfl⟩, ⟨_, hvj, rfl⟩⟩
          · obtain ⟨i, hui, hvi⟩ := hA₁.isTreeDecomposition.exists_bag_of_adj
              (u := ⟨u, huC⟩) (v := ⟨v, hvC⟩) (Or.inl huv)
            exact ⟨Sum.inl i, ⟨_, hui, rfl⟩, ⟨_, hvi, rfl⟩⟩
      · intro v a b
        have hlift₁ : ∀ {i j : Fin m₁} (hi : v ∈ bag (Sum.inl i)) (hj : v ∈ bag (Sum.inl j)),
            (T.induce {x | v ∈ bag x}).Reachable ⟨Sum.inl i, hi⟩ ⟨Sum.inl j, hj⟩ := by
          intro i j hi hj
          obtain ⟨u₁, hu₁, hu₁v⟩ := hi
          obtain ⟨u₂, hu₂, hu₂v⟩ := hj
          have huEq : u₁ = u₂ := Subtype.ext (hu₁v.trans hu₂v.symm)
          subst huEq
          obtain ⟨p⟩ := hA₁.isTreeDecomposition.preconnected_fiber u₁ ⟨i, hu₁⟩ ⟨j, hu₂⟩
          let f : T₁.induce {t | u₁ ∈ bag₁ t} →g T.induce {x | v ∈ bag x} :=
            { toFun := fun z ↦ ⟨Sum.inl z.1, ⟨u₁, z.2, hu₁v⟩⟩, map_rel' := id }
          exact Walk.reachable (p.map f)
        have hlift₂ : ∀ {i j : Fin m₂} (hi : v ∈ bag (Sum.inr i)) (hj : v ∈ bag (Sum.inr j)),
            (T.induce {x | v ∈ bag x}).Reachable ⟨Sum.inr i, hi⟩ ⟨Sum.inr j, hj⟩ := by
          intro i j hi hj
          obtain ⟨u₁, hu₁, hu₁v⟩ := hi
          obtain ⟨u₂, hu₂, hu₂v⟩ := hj
          have huEq : u₁ = u₂ := Subtype.ext (hu₁v.trans hu₂v.symm)
          subst huEq
          obtain ⟨p⟩ := hA₂.isTreeDecomposition.preconnected_fiber u₁ ⟨i, hu₁⟩ ⟨j, hu₂⟩
          let f : T₂.induce {t | u₁ ∈ bag₂ t} →g T.induce {x | v ∈ bag x} :=
            { toFun := fun z ↦ ⟨Sum.inr z.1, ⟨u₁, z.2, hu₁v⟩⟩, map_rel' := id }
          exact Walk.reachable (p.map f)
        obtain ⟨x, hx⟩ := a
        obtain ⟨y, hy⟩ := b
        cases x with
        | inl i₁ =>
          cases y with
          | inl i₂ => exact hlift₁ hx hy
          | inr j₂ =>
            have ⟨u₁, _, hu₁v⟩ := hx
            have ⟨u₂, _, hu₂v⟩ := hy
            have hvS : v ∈ S := (hu₂v ▸ u₂.2).resolve_left (hu₁v ▸ u₁.2)
            have hr₁v : v ∈ bag (Sum.inl r₁) := ⟨⟨v, hu₁v ▸ u₁.2⟩, hr₁ hvS, rfl⟩
            have hr₂v : v ∈ bag (Sum.inr r₂) := ⟨⟨v, Or.inr hvS⟩, hr₂ hvS, rfl⟩
            have hedge : (T.induce {x | v ∈ bag x}).Adj ⟨Sum.inl r₁, hr₁v⟩ ⟨Sum.inr r₂, hr₂v⟩ :=
              ⟨rfl, rfl⟩
            exact (hlift₁ hx hr₁v).trans (hedge.reachable.trans (hlift₂ hr₂v hy))
        | inr j₁ =>
          cases y with
          | inl i₂ =>
            have ⟨u₁, _, hu₁v⟩ := hx
            have ⟨u₂, _, hu₂v⟩ := hy
            have hvS : v ∈ S := (hu₁v ▸ u₁.2).resolve_left (hu₂v ▸ u₂.2)
            have hr₁v : v ∈ bag (Sum.inl r₁) := ⟨⟨v, hu₂v ▸ u₂.2⟩, hr₁ hvS, rfl⟩
            have hr₂v : v ∈ bag (Sum.inr r₂) := ⟨⟨v, Or.inr hvS⟩, hr₂ hvS, rfl⟩
            have hedge : (T.induce {x | v ∈ bag x}).Adj ⟨Sum.inr r₂, hr₂v⟩ ⟨Sum.inl r₁, hr₁v⟩ :=
              ⟨rfl, rfl⟩
            exact (hlift₂ hx hr₂v).trans (hedge.reachable.trans (hlift₁ hr₁v hy))
          | inr j₂ => exact hlift₂ hx hy
    have hA : AdmitsTD G P T bag := admitsTD_iff.mpr ⟨hTD, by
      rintro (i | j)
      · exact Or.inl ⟨bag₁ i, hA₁.bag_mem i, rfl⟩
      · exact Or.inr ⟨bag₂ j, hA₂.bag_mem j, rfl⟩⟩
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    obtain ⟨hA', hW'⟩ := hA.reindex (ω := fun U ↦ U.ncard - 1) e
    refine (pmcTreewidth_le_of_admitsTD hA').trans ?_
    rw [hW', weightedWidth_le_iff]
    rintro (i | j)
    · have hcard : (bag (Sum.inl i)).ncard = (bag₁ i).ncard :=
        Set.ncard_image_of_injective (bag₁ i) Subtype.val_injective
      change (((bag (Sum.inl i)).ncard - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞)
      rw [hcard]
      exact (le_weightedWidth (ω := fun U ↦ U.ncard - 1) bag₁ i).trans (hW₁.symm ▸ hP₁tw)
    · have hcard : (bag (Sum.inr j)).ncard = (bag₂ j).ncard :=
        Set.ncard_image_of_injective (bag₂ j) Subtype.val_injective
      change (((bag (Sum.inr j)).ncard - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞)
      rw [hcard]
      exact (le_weightedWidth (ω := fun U ↦ U.ncard - 1) bag₂ j).trans (hW₂.symm ▸ hP₂tw)

end SafeSeparators

end Papers.arxiv_2307_01318
