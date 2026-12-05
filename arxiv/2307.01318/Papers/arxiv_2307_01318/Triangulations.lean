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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.Chordal.RunningIntersection
public import Papers.arxiv_2307_01318.Prelims

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Triangulations, Potential Maximal Cliques, Clique Trees, and Minimalization

Formalization of the triangulation, potential maximal clique (PMC), clique-tree, and
minimalization theory from Section 2 (`sec:prelim`, `main.tex:383-432`) and Section 5
(`sec:minimalize`, `main.tex:805-820`) of Hisao Tamaki, *A contraction-recursive algorithm for
treewidth* (`arXiv:2307.01318`).

## Main definitions

* `IsTriangulation`, `IsMinimalTriangulation`: chordal supergraphs and minimal triangulations.
* `IsPMC`, `pmcs`: potential maximal cliques $\Pi(G)$.
* `IsMinimalTreeDecomposition`, `IsMinimalizationOfTD`, `IsAdmissibleMinSep`: minimal
  tree-decompositions, minimalizations of tree-decompositions, and admissible minimal separators.

## Main results

* `exists_isMinimalTriangulation_le`, `IsMinimalTriangulation.isAntiCompleteBetween_of_isClique`,
  `IsMinimalTriangulation.isFullComponentOf_base`,
  `IsMinimalTriangulation.isMinimalSeparator_of_isMinimalSeparator`: minimal triangulation
  separation and separator inheritance.
* `exists_mem_forall_adj_of_full`, `not_maximal_isClique_of_exists_fullComponent`: no maximal
  clique of a finite chordal graph has a full component.
* `IsPMC.openNeighborhood_ssubset`, `IsPMC.isMinimalSeparator_openNeighborhood`,
  `IsPMC.antichain`, `IsPMC.subset_union_openNeighborhood`,
  `IsPMC.exists_component_mem_openNeighborhood_of_not_adj`: Bouchitté–Todinca structural
  properties of PMCs.
* `isVertexSep_inter_of_adj`, `isMinimalSeparator_inter_of_adj_of_isJunctionTree`,
  `cliqueUnionGraph_eq_of_isJunctionTree`, `isTriangulation_cliqueUnionGraph`,
  `exists_isMinimalizationOfTD`, `exists_isMinimalTreeDecomposition_treewidth`,
  `IsMinimalizationOfTD.isAdmissibleMinSep_of_adj`: clique-tree and Section 5 minimalization
  theorems.
-/

public section

namespace Papers.arxiv_2307_01318

open SimpleGraph

/-! ### 1. Triangulations, Minimal Triangulations, and Potential Maximal Cliques -/

section TriangulationsAndPMCs

variable {V W : Type*}

/-- A simple graph `H` on `V` is a **triangulation** of `G` if `G ≤ H` and `H` is chordal
(Section 2, `main.tex:395-397`). -/
def IsTriangulation (G H : SimpleGraph V) : Prop :=
  G ≤ H ∧ H.IsChordal

/-- Characterization of `IsTriangulation`. -/
theorem isTriangulation_iff {G H : SimpleGraph V} :
    IsTriangulation G H ↔ G ≤ H ∧ H.IsChordal := Iff.rfl

/-- A triangulation `H` of `G` is **minimal** if no strictly smaller supergraph of `G` is also a
chordal graph (Section 2, `main.tex:397-399`). -/
def IsMinimalTriangulation (G H : SimpleGraph V) : Prop :=
  IsTriangulation G H ∧ ∀ ⦃H' : SimpleGraph V⦄, IsTriangulation G H' → H' ≤ H → H' = H

/-- Characterization of `IsMinimalTriangulation`. -/
theorem isMinimalTriangulation_iff {G H : SimpleGraph V} :
    IsMinimalTriangulation G H ↔
      IsTriangulation G H ∧ ∀ ⦃H' : SimpleGraph V⦄, IsTriangulation G H' → H' ≤ H → H' = H :=
  Iff.rfl

/-- Every minimal triangulation is a triangulation. -/
theorem IsMinimalTriangulation.isTriangulation {G H : SimpleGraph V}
    (h : IsMinimalTriangulation G H) : IsTriangulation G H := h.1

/-- Every minimal triangulation of `G` contains `G` as a spanning subgraph. -/
theorem IsMinimalTriangulation.le {G H : SimpleGraph V}
    (h : IsMinimalTriangulation G H) : G ≤ H := h.1.1

/-- Every minimal triangulation of `G` is chordal. -/
theorem IsMinimalTriangulation.isChordal {G H : SimpleGraph V}
    (h : IsMinimalTriangulation G H) : H.IsChordal := h.1.2

/-- Every triangulation `H` of a finite graph `G` contains a minimal triangulation `H' ≤ H` of `G`
(Section 2, `main.tex:420-424`; Section 5, `main.tex:807-808`). -/
theorem exists_isMinimalTriangulation_le [Finite V] {G H : SimpleGraph V}
    (hGH : IsTriangulation G H) :
    ∃ H' : SimpleGraph V, H' ≤ H ∧ IsMinimalTriangulation G H' := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have aux : ∀ n : ℕ, ∀ H₀ : SimpleGraph V,
      H₀.edgeSet.ncard ≤ n → IsTriangulation G H₀ →
      ∃ H' : SimpleGraph V, H' ≤ H₀ ∧ IsMinimalTriangulation G H' := by
    intro n
    induction n with
    | zero =>
      intro H₀ hn hH₀
      refine ⟨H₀, le_rfl, hH₀, fun H₁ _ hle ↦ ?_⟩
      have h0 : H₀.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hn)
      have hH₀bot : H₀ = ⊥ := edgeSet_eq_empty.mp h0
      rw [hH₀bot] at hle ⊢
      exact le_bot_iff.mp hle
    | succ n ih =>
      intro H₀ hn hH₀
      by_cases hmin : ∀ ⦃H₁ : SimpleGraph V⦄, IsTriangulation G H₁ → H₁ ≤ H₀ → H₁ = H₀
      · exact ⟨H₀, le_rfl, hH₀, hmin⟩
      · push Not at hmin
        obtain ⟨H₁, hH₁, hle, hne⟩ := hmin
        have hssub : H₁.edgeSet ⊂ H₀.edgeSet := by
          refine ⟨edgeSet_mono hle, fun hsub ↦ hne ?_⟩
          exact edgeSet_inj.mp (Set.Subset.antisymm (edgeSet_mono hle) hsub)
        have hlt : H₁.edgeSet.ncard < H₀.edgeSet.ncard :=
          Set.ncard_lt_ncard hssub (Set.toFinite _)
        obtain ⟨H', hH'le, hH'min⟩ := ih H₁ (by omega) hH₁
        exact ⟨H', hH'le.trans hle, hH'min⟩
  exact aux H.edgeSet.ncard H le_rfl hGH

/-- Every finite graph `G` possesses at least one minimal triangulation. -/
theorem exists_isMinimalTriangulation [Finite V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, IsMinimalTriangulation G H := by
  obtain ⟨H, -, hH⟩ := exists_isMinimalTriangulation_le (G := G) (H := ⊤) ⟨le_top, isChordal_top⟩
  exact ⟨H, hH⟩

/-- If `H` is a minimal triangulation of `G`, `A` and `B` are disjoint subsets anti-complete in `G`
with `A ∪ B ∪ S = univ` and `S` a clique of `H`, then `H` has no edges between `A` and `B`. -/
theorem IsMinimalTriangulation.isAntiCompleteBetween_of_isClique {G H : SimpleGraph V}
    (hH : IsMinimalTriangulation G H) {A B S : Set V}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hcov : A ∪ B ∪ S = Set.univ) (hantiG : IsAntiCompleteBetween G A B) (hcl : H.IsClique S) :
    IsAntiCompleteBetween H A B := by
  let H' : SimpleGraph V :=
    { Adj := fun u v ↦ H.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
      symm := ⟨fun _ _ ⟨hadj, hno⟩ ↦
        ⟨hadj.symm, fun h ↦ hno (h.elim (fun ⟨hb, ha⟩ ↦ Or.inr ⟨ha, hb⟩)
          (fun ⟨ha, hb⟩ ↦ Or.inl ⟨hb, ha⟩))⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ hadj.ne rfl⟩ }
  have hGH' : G ≤ H' := fun u v huv ↦ ⟨hH.le huv, fun h ↦
    h.elim (fun ⟨hu, hv⟩ ↦ hantiG.not_adj hu hv huv)
      (fun ⟨hu, hv⟩ ↦ hantiG.not_adj hv hu huv.symm)⟩
  have hch' : H'.IsChordal := isChordal_deleteBetween_of_isClique hH.isChordal hAB hAS hBS hcov hcl
  have hEq : H' = H := hH.2 ⟨hGH', hch'⟩ fun _ _ h ↦ h.1
  refine isAntiCompleteBetween_iff.mpr fun a ha b hb hadj ↦ ?_
  have hadj' : H'.Adj a b := hEq.symm ▸ hadj
  exact hadj'.2 (Or.inl ⟨ha, hb⟩)

/-- In a minimal triangulation `H` of `G`, if `C` is a connected component of `G[Sᶜ]` and `S` is a
clique of `H`, then `H` has no edges between `C` and `(C ∪ S)ᶜ`, and `N_H(C) ⊆ S`. -/
theorem IsMinimalTriangulation.isAntiCompleteBetween_component {G H : SimpleGraph V}
    (hH : IsMinimalTriangulation G H) {S C : Set V}
    (hC : IsConnectedComponentOf G Sᶜ C) (hcl : H.IsClique S) :
    IsAntiCompleteBetween H C (Sᶜ \ C) ∧ openNeighborhood H C ⊆ S := by
  have hAB : Disjoint C (Sᶜ \ C) := Set.disjoint_left.mpr fun _ hx h ↦ h.2 hx
  have hAS : Disjoint C S := Set.disjoint_left.mpr fun _ hx hS ↦ hC.subset hx hS
  have hBS : Disjoint (Sᶜ \ C) S := Set.disjoint_left.mpr fun _ hx hS ↦ hx.1 hS
  have hcov : C ∪ (Sᶜ \ C) ∪ S = Set.univ := by
    ext x; by_cases hxS : x ∈ S <;> by_cases hxC : x ∈ C <;> simp [hxS, hxC]
  have hanti := hH.isAntiCompleteBetween_of_isClique hAB hAS hBS hcov hC.antiComplete hcl
  refine ⟨hanti, fun v hv ↦ ?_⟩
  obtain ⟨hvC, u, huC, huv⟩ := mem_openNeighborhood_iff.mp hv
  by_contra hvS
  exact hanti.not_adj huC ⟨hvS, hvC⟩ huv

/-- Every `S`-full component `C` of a minimal triangulation `H` of `G` is also an `S`-full component
of `G` (Heggernes 2006; Section 2, `main.tex:400-405`). -/
theorem IsMinimalTriangulation.isFullComponentOf_base {G H : SimpleGraph V}
    (hH : IsMinimalTriangulation G H) {S C : Set V}
    (hScl : H.IsClique S) (hC : IsFullComponentOf H S C) :
    IsFullComponentOf G S C := by
  have hCS : Disjoint C S := hC.disjoint_sep
  have hCcompH := hC.isConnectedComponentOf
  have hantiG : IsAntiCompleteBetween G C (Sᶜ \ C) :=
    isAntiCompleteBetween_iff.mpr fun _ hx _ hy huv ↦
      hCcompH.antiComplete.not_adj hx hy (hH.le huv)
  have hCcompG : IsConnectedComponentOf G Sᶜ C := by
    refine isConnectedComponentOf_iff.mpr ⟨hCcompH.subset, ?_, hantiG⟩
    rw [connected_iff]
    obtain ⟨x₀, hx₀⟩ := hC.nonempty
    refine ⟨?_, ⟨⟨x₀, hx₀⟩⟩⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩
    by_contra hnr
    let A : Set V := connectedComponentOf G C a ha
    have hAcomp : IsConnectedComponentOf G C A := isConnectedComponentOf_connectedComponentOf G C ha
    have haA : a ∈ A := self_mem_connectedComponentOf G C ha
    have hbA : b ∉ A := fun hbA' ↦ hnr (mem_connectedComponentOf_iff ha |>.mp hbA').2
    have hAC : A ⊆ C := hAcomp.subset
    let B : Set V := (A ∪ S)ᶜ
    have hAB : Disjoint A B := Set.disjoint_right.mpr fun _ hxB hxA ↦ hxB (Or.inl hxA)
    have hAS : Disjoint A S := hCS.mono_left hAC
    have hBS : Disjoint B S := Set.disjoint_left.mpr fun _ hxB hxS ↦ hxB (Or.inr hxS)
    have hcov : A ∪ B ∪ S = Set.univ := by
      ext x; by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ S <;> simp [B, hxA, hxS]
    have hantiAB_G : IsAntiCompleteBetween G A B := by
      refine isAntiCompleteBetween_iff.mpr fun x hxA y hyB hxy ↦ ?_
      by_cases hyC : y ∈ C
      · exact hAcomp.antiComplete.not_adj hxA ⟨hyC, fun hyA ↦ hyB (Or.inl hyA)⟩ hxy
      · exact hantiG.not_adj (hAC hxA) ⟨fun hyS ↦ hyB (Or.inr hyS), hyC⟩ hxy
    have hantiAB_H := hH.isAntiCompleteBetween_of_isClique hAB hAS hBS hcov hantiAB_G hScl
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hCcompH.connected.preconnected ⟨a, ha⟩ ⟨b, hb⟩)
    have hmemA : ∀ {x y : V} (q : H.Walk x y), x ∈ A → (∀ w ∈ q.support, w ∈ C) → y ∈ A := by
      intro x y q
      induction q with
      | nil => intro hx _; exact hx
      | @cons u v _ huv _ ih =>
        intro huA hsupp
        have hvA : v ∈ A := by
          by_contra hvnotA
          have hvB : v ∈ B := fun h ↦ h.elim hvnotA (hCcompH.subset (hsupp v (by simp)))
          exact hantiAB_H.not_adj huA hvB huv
        exact ih hvA fun w hw ↦ hsupp w (by simp [hw])
    exact hbA (hmemA p haA hp)
  refine isFullComponentOf_iff.mpr
    ⟨hCcompG, Set.Subset.antisymm hCcompG.openNeighborhood_subset fun s hs ↦ ?_⟩
  refine mem_openNeighborhood_iff.mpr ⟨fun hsC ↦ hCcompH.subset hsC hs, ?_⟩
  by_contra! hno
  let S' : Set V := S \ {s}
  let B : Set V := (C ∪ S')ᶜ
  have hCB : Disjoint C B := Set.disjoint_right.mpr fun _ hxB hxC ↦ hxB (Or.inl hxC)
  have hCS' : Disjoint C S' := hCS.mono_right Set.sdiff_subset
  have hBS' : Disjoint B S' := Set.disjoint_left.mpr fun _ hxB hxS' ↦ hxB (Or.inr hxS')
  have hcov : C ∪ B ∪ S' = Set.univ := by
    ext x; by_cases hxC : x ∈ C <;> by_cases hxS' : x ∈ S' <;> simp [B, hxC, hxS']
  have hantiCB_G : IsAntiCompleteBetween G C B := by
    refine isAntiCompleteBetween_iff.mpr fun x hxC y hyB hxy ↦ ?_
    by_cases hyS : y ∈ S
    · have hys : y = s := by
        by_contra hne
        exact hyB (Or.inr ⟨hyS, hne⟩)
      exact hno x hxC (hys ▸ hxy)
    · exact hantiG.not_adj hxC ⟨hyS, fun hyC ↦ hyB (Or.inl hyC)⟩ hxy
  have hantiCB_H :=
    hH.isAntiCompleteBetween_of_isClique hCB hCS' hBS' hcov hantiCB_G (hScl.subset Set.sdiff_subset)
  obtain ⟨_, c, hcC, hcs⟩ := mem_openNeighborhood_iff.mp (hC.openNeighborhood_eq.symm.subset hs)
  have hsB : s ∈ B := fun h ↦ h.elim (fun hsC ↦ hCcompH.subset hsC hs) (fun h' ↦ h'.2 rfl)
  exact hantiCB_H.not_adj hcC hsB hcs

/-- Every minimal separator of a minimal triangulation `H` of `G` is a minimal separator of `G`
(Heggernes 2006; Section 2, `main.tex:400-405`). -/
theorem IsMinimalTriangulation.isMinimalSeparator_of_isMinimalSeparator {G H : SimpleGraph V}
    (hH : IsMinimalTriangulation G H) {S : Set V} (hS : IsMinimalSeparator H S) :
    IsMinimalSeparator G S := by
  obtain ⟨u, v, huv⟩ := isMinimalSeparator_iff.mp hS
  have hScl : H.IsClique S := hH.isChordal.isClique_of_isMinVertexSep huv
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ :=
    isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hS
  exact isMinimalSeparator_iff_exists_two_isFullComponentOf.mpr
    ⟨C₁, C₂, hH.isFullComponentOf_base hScl hC₁, hH.isFullComponentOf_base hScl hC₂, hdisj⟩

/-- In a finite chordal graph `H`, if `X` is a clique and `C ⊆ Xᶜ` is a nonempty connected set
with `X ⊆ N_H(C)`, then some vertex in `C` is adjacent to all of `X` in `H`. -/
theorem exists_mem_forall_adj_of_full [Finite V] {H : SimpleGraph V}
    (hH : H.IsChordal) {X C : Set V} (hXcl : H.IsClique X) (hCne : C.Nonempty)
    (hCdisj : Disjoint C X) (hCconn : (H.induce C).Connected)
    (hfull : X ⊆ openNeighborhood H C) :
    ∃ c ∈ C, ∀ x ∈ X, H.Adj c x := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have aux : ∀ n : ℕ, ∀ C₀ : Set V, C₀.ncard = n → C₀.Nonempty → Disjoint C₀ X →
      (H.induce C₀).Connected → X ⊆ openNeighborhood H C₀ → ∃ c ∈ C₀, ∀ x ∈ X, H.Adj c x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro C₀ hn hne hdisj hconn hfl
      by_cases h1 : C₀.ncard ≤ 1
      · obtain ⟨c, hc⟩ := hne
        have hsub : C₀ = {c} := Set.Subset.antisymm (fun y hy ↦ by
          by_contra hne'
          have hpair : ({c, y} : Set V) ⊆ C₀ := Set.pair_subset hc hy
          have h2 : ({c, y} : Set V).ncard = 2 := Set.ncard_pair (Ne.symm hne')
          have hle := Set.ncard_le_ncard hpair (Set.toFinite C₀)
          omega) (Set.singleton_subset_iff.mpr hc)
        refine ⟨c, hc, fun x hx ↦ ?_⟩
        obtain ⟨_, u, hu, hux⟩ := mem_openNeighborhood_iff.mp (hfl hx)
        rw [hsub, Set.mem_singleton_iff] at hu
        exact hu ▸ hux
      · let U : Set V := C₀ ∪ X
        have hHU : (H.induce U).IsChordal := hH.induce U
        by_cases htop : H.induce U = ⊤
        · obtain ⟨c, hc⟩ := hne
          refine ⟨c, hc, fun x hx ↦ ?_⟩
          have hcx : (⟨c, Or.inl hc⟩ : U) ≠ ⟨x, Or.inr hx⟩ := fun heq ↦ by
            have hcx_eq : c = x := congrArg Subtype.val heq
            exact Set.disjoint_left.mp hdisj hc (hcx_eq ▸ hx)
          have hadj : (H.induce U).Adj ⟨c, Or.inl hc⟩ ⟨x, Or.inr hx⟩ := by
            rw [htop, top_adj]; exact hcx
          exact hadj
        · obtain ⟨s₁, s₂, hne12, hnadj12, hs₁, hs₂⟩ :=
            hHU.exists_two_not_adj_isSimplicial_of_ne_top htop
          have hex : ∃ v : U, v.1 ∈ C₀ ∧ (H.induce U).IsSimplicial v := by
            by_cases h1C : s₁.1 ∈ C₀
            · exact ⟨s₁, h1C, hs₁⟩
            · by_cases h2C : s₂.1 ∈ C₀
              · exact ⟨s₂, h2C, hs₂⟩
              · exact (hnadj12 (hXcl (s₁.2.resolve_left h1C) (s₂.2.resolve_left h2C)
                  (Subtype.coe_ne_coe.mpr hne12))).elim
          obtain ⟨v, hvC, hvsimp⟩ := hex
          let C' : Set V := C₀ \ {v.1}
          have hC'sub : C' ⊆ C₀ := Set.sdiff_subset
          have hC'ne : C'.Nonempty := by
            by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE
            have : C₀ ⊆ {v.1} := Set.sdiff_eq_empty.mp hE
            have hle := Set.ncard_le_ncard this (Set.toFinite {v.1})
            rw [Set.ncard_singleton] at hle; omega
          have hC'card : C'.ncard < n := by
            rw [← hn]
            exact Set.ncard_lt_ncard ⟨hC'sub, fun h ↦ (h hvC).2 rfl⟩ (Set.toFinite C₀)
          have hC'disj : Disjoint C' X := hdisj.mono_left hC'sub
          have hC'conn : (H.induce C').Connected := by
            rw [connected_iff]
            obtain ⟨c₀, hc₀⟩ := hC'ne
            refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨c₀, hc₀⟩⟩⟩
            obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hconn.preconnected ⟨a, ha.1⟩ ⟨b, hb.1⟩)
            let q := p.bypass
            have hq_path : q.IsPath := p.bypass_isPath
            have hq_supp : ∀ w ∈ q.support, w ∈ C₀ := fun w hw ↦
              hp w (p.support_bypass_subset_support hw)
            by_cases hvq : v.1 ∈ q.support
            · obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hvq
              have hi_pos : 0 < i := by
                by_contra h0; push Not at h0
                have h0' : i = 0 := Nat.le_zero.mp h0
                rw [h0', Walk.getVert_zero] at hi_eq
                exact ha.2 (Set.mem_singleton_iff.mpr hi_eq)
              have hi_lt : i < q.length := by
                by_contra hge; push Not at hge
                have hle' : i = q.length := le_antisymm hi_le hge
                rw [hle', Walk.getVert_length] at hi_eq
                exact hb.2 (Set.mem_singleton_iff.mpr hi_eq)
              let u₁ := q.getVert (i - 1)
              let u₂ := q.getVert (i + 1)
              have hadj₁ : H.Adj u₁ v.1 := hi_eq ▸ (show i - 1 + 1 = i by omega) ▸
                q.adj_getVert_succ (by omega : i - 1 < q.length)
              have hadj₂ : H.Adj v.1 u₂ := hi_eq ▸ q.adj_getVert_succ hi_lt
              have hu₁C : u₁ ∈ C₀ := hq_supp _ (q.getVert_mem_support _)
              have hu₂C : u₂ ∈ C₀ := hq_supp _ (q.getVert_mem_support _)
              have hu₁₂_ne : u₁ ≠ u₂ := fun heq ↦ by
                have := hq_path.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
              have hadj₁₂ : H.Adj u₁ u₂ :=
                hvsimp (x := ⟨u₁, Or.inl hu₁C⟩) hadj₁.symm (y := ⟨u₂, Or.inl hu₂C⟩) hadj₂
                  (Subtype.coe_ne_coe.mp hu₁₂_ne)
              let p₁ := (q.take (i - 1)).copy rfl rfl
              let p₂ := (q.drop (i + 1)).copy rfl rfl
              have hnot_v : ∀ j ≤ q.length, j ≠ i → q.getVert j ≠ v.1 := fun j hj hji heq ↦
                hji (hq_path.getVert_injOn (by simp; omega) (by simp; omega)
                  (heq.trans hi_eq.symm))
              refine reachable_induce_iff.mpr ⟨p₁.append (.cons hadj₁₂ p₂), fun w hw ↦ ?_⟩
              rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hw
              rcases hw with hw1 | rfl | hw2
              · obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hw1
                have hjle : j ≤ i - 1 := (by simpa [p₁] using hj : j ≤ i - 1 ∧ j ≤ q.length).1
                have hgv : p₁.getVert j = q.getVert j := by
                  simp [p₁, Walk.take_getVert, show j ≤ i - 1 from hjle]
                rw [hgv]
                exact ⟨hq_supp _ (q.getVert_mem_support _), hnot_v j (by omega) (by omega)⟩
              · exact ⟨hu₁C, hadj₁.ne⟩
              · obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hw2
                have hjle : j ≤ q.length - (i + 1) := by simpa [p₂] using hj
                have hgv : p₂.getVert j = q.getVert (i + 1 + j) := by
                  simp [p₂, Walk.drop_getVert]
                rw [hgv]
                exact ⟨hq_supp _ (q.getVert_mem_support _),
                  hnot_v (i + 1 + j) (by omega) (by omega)⟩
            · exact reachable_induce_iff.mpr
                ⟨q, fun w hw ↦ ⟨hq_supp w hw, fun heq ↦ hvq (heq ▸ hw)⟩⟩
          have hC'full : X ⊆ openNeighborhood H C' := by
            intro x hx
            refine mem_openNeighborhood_iff.mpr
              ⟨fun hxC' ↦ Set.disjoint_left.mp hC'disj hxC' hx, ?_⟩
            obtain ⟨_, u, huC, hux⟩ := mem_openNeighborhood_iff.mp (hfl hx)
            by_cases huv : u = v.1
            · rw [huv] at huC hux
              obtain ⟨c₀, hc₀⟩ := hC'ne
              obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hconn.preconnected ⟨v.1, huC⟩ ⟨c₀, hc₀.1⟩)
              have hne_uc : v.1 ≠ c₀ := fun heq ↦ hc₀.2 heq.symm
              let w := p.snd
              have huw : H.Adj v.1 w := p.adj_snd (Walk.not_nil_of_ne hne_uc)
              have hwC : w ∈ C₀ := hp w (p.getVert_mem_support 1)
              have hwu : w ≠ v.1 := huw.ne'
              have hwx : w ≠ x := fun heq ↦ Set.disjoint_left.mp hdisj hwC (heq ▸ hx)
              have hadj_wx : H.Adj w x :=
                hvsimp (x := ⟨w, Or.inl hwC⟩) huw (y := ⟨x, Or.inr hx⟩) hux
                  (Subtype.coe_ne_coe.mp hwx)
              exact ⟨w, ⟨hwC, hwu⟩, hadj_wx⟩
            · exact ⟨u, ⟨huC, huv⟩, hux⟩
          obtain ⟨c, hcC', hcadj⟩ := ih C'.ncard hC'card C' rfl hC'ne hC'disj hC'conn hC'full
          exact ⟨c, hC'sub hcC', hcadj⟩
  exact aux C.ncard C rfl hCne hCdisj hCconn hfull

/-- No maximal clique of a finite chordal graph `H` admits a full component in `H[Xᶜ]`. -/
theorem not_maximal_isClique_of_exists_fullComponent [Finite V] {H : SimpleGraph V}
    (hH : H.IsChordal) {X C : Set V} (hXmax : Maximal H.IsClique X)
    (hCne : C.Nonempty) (hCdisj : Disjoint C X) (hCconn : (H.induce C).Connected)
    (hfull : X ⊆ openNeighborhood H C) : False := by
  obtain ⟨c, hcC, hcadj⟩ :=
    exists_mem_forall_adj_of_full hH hXmax.prop hCne hCdisj hCconn hfull
  have hcl_ins : H.IsClique (insert c X) :=
    isClique_insert.mpr ⟨hXmax.prop, fun x hx _ ↦ hcadj x hx⟩
  have hcX : c ∈ X := hXmax.le_of_ge hcl_ins (Set.subset_insert c X) (Set.mem_insert c X)
  exact Set.disjoint_left.mp hCdisj hcC hcX

/-- A vertex subset `X ⊆ V` is a **potential maximal clique (PMC)** of `G` if `X` is an
inclusion-maximal clique in some minimal triangulation `H` of `G` (Section 2,
`main.tex:426-431`). -/
def IsPMC (G : SimpleGraph V) (X : Set V) : Prop :=
  ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧ Maximal H.IsClique X

/-- Characterization of `IsPMC`. -/
theorem isPMC_iff {G : SimpleGraph V} {X : Set V} :
    IsPMC G X ↔ ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧ Maximal H.IsClique X := Iff.rfl

/-- The set `Π(G)` of all potential maximal cliques of `G` (Section 2, `main.tex:429`). -/
def pmcs (G : SimpleGraph V) : Set (Set V) :=
  {X : Set V | IsPMC G X}

/-- Membership in `pmcs G` is equivalent to `IsPMC G X`. -/
theorem mem_pmcs_iff {G : SimpleGraph V} {X : Set V} : X ∈ pmcs G ↔ IsPMC G X := Iff.rfl

/-- For a chordal graph `H`, its unique minimal triangulation is `H` itself, so its PMCs are
precisely its inclusion-maximal cliques (`main.tex:699`). -/
theorem isPMC_iff_maximal_isClique_of_isChordal {H : SimpleGraph V} (hH : H.IsChordal)
    {X : Set V} : IsPMC H X ↔ Maximal H.IsClique X := by
  refine ⟨fun ⟨H', hH', hX⟩ ↦ ?_, fun hX ↦ ⟨H, ⟨⟨le_rfl, hH⟩, fun H' hH' hle ↦
    le_antisymm hle hH'.1⟩, hX⟩⟩
  have hEq : H' = H := (hH'.2 ⟨le_rfl, hH⟩ hH'.le).symm
  exact hEq ▸ hX

private lemma isPMC_image_of_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (φ : G₁ ≃g G₂) {S : Set A} (hS : IsPMC G₁ S) : IsPMC G₂ (φ '' S) := by
  obtain ⟨H, hH, hSmax⟩ := hS
  let H₂ : SimpleGraph B := H.map φ.toEquiv
  let eH : H ≃g H₂ := Iso.map φ.toEquiv H
  refine ⟨H₂, ⟨⟨fun x y hxy ↦ ?_, eH.isChordal_iff.mp hH.isChordal⟩, fun H' hH' hle ↦ ?_⟩,
    eH.maximal_isClique_image_iff.mpr hSmax⟩
  · have h1 : G₁.Adj (φ.symm x) (φ.symm y) := φ.symm.map_adj_iff.mpr hxy
    exact ⟨hxy.ne, φ.symm x, φ.symm y, hH.le h1, φ.apply_symm_apply x, φ.apply_symm_apply y⟩
  · let H₁ : SimpleGraph A := H'.comap φ.toEquiv
    let eH' : H₁ ≃g H' := { toEquiv := φ.toEquiv, map_rel_iff' := Iff.rfl }
    have hG₁H₁ : G₁ ≤ H₁ := fun u v huv ↦ hH'.1 (φ.map_adj_iff.mpr huv)
    have hH₁H : H₁ ≤ H := fun u v huv ↦ eH.map_adj_iff.mp (hle huv)
    have hEq₁ : H₁ = H := hH.2 ⟨hG₁H₁, eH'.isChordal_iff.mpr hH'.2⟩ hH₁H
    ext x y
    have h1 : H₁.Adj (φ.symm x) (φ.symm y) ↔ H'.Adj x y := by
      change H'.Adj (φ (φ.symm x)) (φ (φ.symm y)) ↔ H'.Adj x y
      simp
    have h2 : H.Adj (φ.symm x) (φ.symm y) ↔ H₂.Adj x y := by
      have h := (eH.map_adj_iff (v := φ.symm x) (w := φ.symm y)).symm
      change H.Adj (φ.symm x) (φ.symm y) ↔ H₂.Adj (φ (φ.symm x)) (φ (φ.symm y)) at h
      simpa using h
    rw [← h1, hEq₁, h2]

/-- Transport of `IsPMC` along a graph isomorphism. -/
theorem isPMC_image_iff_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {X : Set V} : IsPMC G' (e '' X) ↔ IsPMC G X := by
  refine ⟨fun h ↦ ?_, isPMC_image_of_iso e⟩
  have hpre := isPMC_image_of_iso e.symm h
  have himg : e.symm '' (e '' X) = X := by ext v; simp
  rwa [himg] at hpre

/-- If `X` is a PMC of a finite graph `G` and `C` is a connected component of `G[Xᶜ]`, then
`N_G(C)` is a strict subset of `X`. -/
theorem IsPMC.openNeighborhood_ssubset [Finite V] {G : SimpleGraph V} {X C : Set V}
    (hX : IsPMC G X) (hC : IsConnectedComponentOf G Xᶜ C) :
    openNeighborhood G C ⊂ X := by
  obtain ⟨H, hH, hXmax⟩ := hX
  refine ⟨hC.openNeighborhood_subset, fun hsub ↦ ?_⟩
  have hCconnH : (H.induce C).Connected := by
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, hC.connected.nonempty⟩
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hC.connected.preconnected a b)
    exact reachable_induce_iff.mpr ⟨p.map (Hom.ofLE hH.le), fun w hw ↦ by
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact hp z hz⟩
  have hfullH : X ⊆ openNeighborhood H C := hsub.trans (openNeighborhood_mono_graph hH.le C)
  have hdisj : Disjoint C X := Set.disjoint_left.mpr fun _ hxC hxX ↦ hC.subset hxC hxX
  exact not_maximal_isClique_of_exists_fullComponent hH.isChordal hXmax hC.nonempty hdisj
    hCconnH hfullH

/-- In a finite graph `G`, if `X` is a PMC and `C` is a connected component of `G[Xᶜ]`,
then `N_G(C)` is a minimal separator of `G` (Bouchitté–Todinca 2001). -/
theorem IsPMC.isMinimalSeparator_openNeighborhood [Finite V] {G : SimpleGraph V}
    {X C : Set V} (hX : IsPMC G X) (hC : IsConnectedComponentOf G Xᶜ C) :
    IsMinimalSeparator G (openNeighborhood G C) := by
  let S := openNeighborhood G C
  have hSSub : S ⊂ X := hX.openNeighborhood_ssubset hC
  obtain ⟨H, hH, hXmax⟩ := hX
  obtain ⟨x₀, hx₀X, hx₀S⟩ := Set.exists_of_ssubset hSSub
  have hSX : S ⊆ X := hSSub.subset
  have hScl : H.IsClique S := hXmax.prop.subset hSX
  have hCS_disj : Disjoint C S := disjoint_openNeighborhood G C
  have hCcomp_S : IsConnectedComponentOf G Sᶜ C :=
    isConnectedComponentOf_compl_openNeighborhood hC.connected
  obtain ⟨hantiH, hNH_sub⟩ := hH.isAntiCompleteBetween_component hCcomp_S hScl
  have hCconnH : (H.induce C).Connected := by
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, hC.connected.nonempty⟩
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hC.connected.preconnected a b)
    exact reachable_induce_iff.mpr ⟨p.map (Hom.ofLE hH.le), fun w hw ↦ by
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact hp z hz⟩
  have hCcompH : IsConnectedComponentOf H Sᶜ C :=
    isConnectedComponentOf_iff.mpr
      ⟨Set.subset_compl_iff_disjoint_right.mpr hCS_disj, hCconnH, hantiH⟩
  have hCfullH : IsFullComponentOf H S C :=
    isFullComponentOf_iff.mpr
      ⟨hCcompH, Set.Subset.antisymm hNH_sub (openNeighborhood_mono_graph hH.le C)⟩
  let D := connectedComponentOf H Sᶜ x₀ hx₀S
  have hDcomp : IsConnectedComponentOf H Sᶜ D :=
    isConnectedComponentOf_connectedComponentOf H Sᶜ hx₀S
  have hx₀D : x₀ ∈ D := self_mem_connectedComponentOf H Sᶜ hx₀S
  have hCD : Disjoint C D := by
    rcases hCcompH.eq_or_disjoint hDcomp with hEq | hd
    · exact (hC.subset (hEq ▸ hx₀D) hx₀X).elim
    · exact hd
  have hDfullH : IsFullComponentOf H S D := by
    refine isFullComponentOf_iff.mpr
      ⟨hDcomp, Set.Subset.antisymm hDcomp.openNeighborhood_subset fun s hs ↦ ?_⟩
    exact mem_openNeighborhood_iff.mpr ⟨fun hsD ↦ hDcomp.subset hsD hs, x₀, hx₀D,
      hXmax.prop hx₀X (hSX hs) fun heq ↦ hx₀S (heq ▸ hs)⟩
  have hSminH : IsMinimalSeparator H S :=
    isMinimalSeparator_iff_exists_two_isFullComponentOf.mpr ⟨C, D, hCfullH, hDfullH, hCD⟩
  exact hH.isMinimalSeparator_of_isMinimalSeparator hSminH

/-- Potential maximal cliques form an antichain under set inclusion: if `X₁, X₂ ∈ Π(G)` and
`X₁ ⊆ X₂`, then `X₁ = X₂`. -/
theorem IsPMC.antichain [Finite V] {G : SimpleGraph V} {X₁ X₂ : Set V}
    (h₁ : IsPMC G X₁) (h₂ : IsPMC G X₂) (hsub : X₁ ⊆ X₂) : X₁ = X₂ := by
  refine Set.Subset.antisymm hsub fun y hy₂ ↦ ?_
  by_contra hy₁
  let D := connectedComponentOf G X₁ᶜ y hy₁
  have hD : IsConnectedComponentOf G X₁ᶜ D := isConnectedComponentOf_connectedComponentOf G X₁ᶜ hy₁
  have hyD : y ∈ D := self_mem_connectedComponentOf G X₁ᶜ hy₁
  obtain ⟨x, hx₁, hxND⟩ := Set.exists_of_ssubset (h₁.openNeighborhood_ssubset hD)
  obtain ⟨H₂, hH₂, hX₂max⟩ := h₂
  let S := openNeighborhood G D
  have hSX₂ : S ⊆ X₂ := hD.openNeighborhood_subset.trans hsub
  have hScl : H₂.IsClique S := hX₂max.prop.subset hSX₂
  have hDcomp_S : IsConnectedComponentOf G Sᶜ D :=
    isConnectedComponentOf_compl_openNeighborhood hD.connected
  have hanti := (hH₂.isAntiCompleteBetween_component hDcomp_S hScl).1
  have hxnotD : x ∉ D := fun hxD ↦ hD.subset hxD hx₁
  have hxy_ne : x ≠ y := fun heq ↦ hy₁ (heq ▸ hx₁)
  exact hanti.not_adj hyD ⟨hxND, hxnotD⟩ (hX₂max.prop hy₂ (hsub hx₁) hxy_ne.symm)

/-- If `X ∈ Π(G)`, `C` is a connected component of `G[Sᶜ]` with `S ⊆ X`, and `X` meets `C`,
then `X ⊆ C ∪ S`. -/
theorem IsPMC.subset_union_openNeighborhood {G : SimpleGraph V} {X S C : Set V}
    (hX : IsPMC G X) (hC : IsConnectedComponentOf G Sᶜ C) (hSX : S ⊆ X)
    (hinter : (X ∩ C).Nonempty) : X ⊆ C ∪ S := by
  obtain ⟨H, hH, hXmax⟩ := hX
  obtain ⟨c, hcX, hcC⟩ := hinter
  have hScl : H.IsClique S := hXmax.prop.subset hSX
  have hanti := (hH.isAntiCompleteBetween_component hC hScl).1
  intro y hyX
  by_contra hyCS
  have hyC : y ∉ C := fun h ↦ hyCS (Or.inl h)
  have hyS : y ∉ S := fun h ↦ hyCS (Or.inr h)
  have hcy : c ≠ y := fun heq ↦ hyC (heq ▸ hcC)
  exact hanti.not_adj hcC ⟨hyS, hyC⟩ (hXmax.prop hcX hyX hcy)

/-- **Bouchitté–Todinca cliquishness**: if `X ∈ Π(G)` and `a, b ∈ X` are distinct non-adjacent
vertices of `G`, then some connected component `C` of `G[Xᶜ]` has both `a` and `b` in `N_G(C)`. -/
theorem IsPMC.exists_component_mem_openNeighborhood_of_not_adj {G : SimpleGraph V} {X : Set V}
    (hX : IsPMC G X) {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) (hnadj : ¬ G.Adj a b) :
    ∃ C : Set V, IsConnectedComponentOf G Xᶜ C ∧
      a ∈ openNeighborhood G C ∧ b ∈ openNeighborhood G C := by
  classical
  obtain ⟨H, hH, hXmax⟩ := hX
  let H₁ : SimpleGraph V := H.deleteEdges {s(a, b)}
  have hH₁_adj : ∀ {u v : V}, H₁.Adj u v ↔ H.Adj u v ∧ s(u, v) ≠ s(a, b) := fun {u v} ↦ by
    simp [H₁, deleteEdges_adj]
  have hGH₁ : G ≤ H₁ := fun u v huv ↦ hH₁_adj.mpr ⟨hH.le huv, fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnadj huv
    · exact hnadj huv.symm⟩
  have hH₁lt : H₁ ≠ H := fun hEq ↦ by
    have hadj : H.Adj a b := hXmax.prop ha hb hne
    have hadj₁ : H₁.Adj a b := hEq.symm ▸ hadj
    exact (hH₁_adj.mp hadj₁).2 rfl
  have hnotCh : ¬ H₁.IsChordal := fun hch ↦ hH₁lt (hH.2 ⟨hGH₁, hch⟩ (deleteEdges_le _))
  rw [isChordal_iff] at hnotCh
  push Not at hnotCh
  obtain ⟨u₀, c, hc, hlen, hcl⟩ := hnotCh
  have hab_H : H.Adj a b := hXmax.prop ha hb hne
  let cH : H.Walk u₀ u₀ := c.map (Hom.ofLE (deleteEdges_le _))
  have hcH : cH.IsCycle := hc.map Function.injective_id
  have hlenH : 4 ≤ cH.length := by simpa [cH] using hlen
  have hnotClH : ¬ cH.IsChordless := hH.isChordal hcH hlenH
  rw [Walk.isChordless_iff_forall_mem_edges] at hnotClH
  push Not at hnotClH
  obtain ⟨x, y, hx, hy, hxyH, hxy_notMem⟩ := hnotClH
  have hsupp_eq : cH.support = c.support := by simp [cH]
  have hedges_eq : cH.edges = c.edges := by simp [cH]
  rw [hsupp_eq] at hx hy
  rw [hedges_eq] at hxy_notMem
  have hxy_ab : s(x, y) = s(a, b) := by
    by_contra hne_e
    exact hxy_notMem (hcl.mem_edges hx hy (hH₁_adj.mpr ⟨hxyH, hne_e⟩))
  have ha_supp : a ∈ c.support := by
    rcases Sym2.eq_iff.mp hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hb_supp : b ∈ c.support := by
    rcases Sym2.eq_iff.mp hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  let cr := c.rotate a ha_supp
  have hcr : cr.IsCycle := hc.rotate ha_supp
  have hcr_len : cr.length = c.length := Walk.length_rotate c a ha_supp
  have hcr_edges : ∀ e, e ∈ cr.edges ↔ e ∈ c.edges := fun e ↦
    (Walk.rotate_edges c a ha_supp).mem_iff
  have hcr_supp : ∀ w, w ∈ cr.support ↔ w ∈ c.support := fun w ↦
    Walk.mem_support_rotate_iff c a ha_supp
  have hcr_cl : cr.IsChordless := Walk.isChordless_iff_forall_mem_edges.mpr fun p q hp hq hpq ↦
    (hcr_edges _).mpr (hcl.mem_edges ((hcr_supp p).mp hp) ((hcr_supp q).mp hq) hpq)
  have hb_cr : b ∈ cr.support := (hcr_supp b).mpr hb_supp
  obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb_cr
  have hk_ne0 : k ≠ 0 := fun h0 ↦ hne (by rw [h0, Walk.getVert_zero] at hk_eq; exact hk_eq)
  have hk_neL : k ≠ cr.length := fun hL ↦
    hne (by rw [hL, Walk.getVert_length] at hk_eq; exact hk_eq)
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt; have hk1 : k = 1 := by omega
    have hadj01 : H₁.Adj a b := by
      have := cr.adj_getVert_succ (i := 0) (by omega)
      rw [Walk.getVert_zero, zero_add, ← hk1, hk_eq] at this
      exact this
    exact (hH₁_adj.mp hadj01).2 rfl
  have hk_leL2 : k + 2 ≤ cr.length := by
    by_contra hlt; have hkL1 : k = cr.length - 1 := by omega
    have hadjL : H₁.Adj b a := by
      have := cr.adj_getVert_succ (i := cr.length - 1) (by omega)
      rw [← hkL1, hk_eq, show k + 1 = cr.length by omega, Walk.getVert_length] at this
      exact this
    exact (hH₁_adj.mp hadjL).2 (Sym2.eq_swap)
  have hnot_ab_H₁ : ∀ {u v : V} (p : H₁.Walk u v), s(a, b) ∉ p.edges := by
    intro u v p hmem
    obtain ⟨j, hj, hj_eq⟩ := p.mk_mem_edges_iff_exists.mp hmem
    exact (hH₁_adj.mp (p.adj_getVert_succ hj)).2 hj_eq
  have hk_eq2 : k = 2 := by
    by_contra hne2
    have hk_ltL : k < cr.length := by omega
    let p₁ := (cr.take k).copy rfl hk_eq
    have hp₁_path : p₁.IsPath := (Walk.isPath_copy _ rfl hk_eq).mpr (hcr.isPath_take hk_ltL)
    have hp₁_len : p₁.length = k := by simp [p₁, Walk.take_length, hk_le]
    let q₁ : H.Walk b a := p₁.reverse.map (Hom.ofLE (deleteEdges_le _))
    have hq₁_edges : q₁.edges = p₁.reverse.edges := by simp [q₁]
    have hcyc : (Walk.cons hab_H q₁).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hp₁_path.reverse.map Function.injective_id, fun hmem ↦ ?_⟩
      rw [hq₁_edges, Walk.edges_reverse, List.mem_reverse] at hmem
      exact hnot_ab_H₁ p₁ hmem
    have hcyc_len : 4 ≤ (Walk.cons hab_H q₁).length := by
      simp [q₁, Walk.length_map, Walk.length_reverse, hp₁_len]; omega
    refine hH.isChordal hcyc hcyc_len
      (Walk.isChordless_iff_forall_mem_edges.mpr fun p q hp hq hpq ↦ ?_)
    have hsupp_cyc : ∀ w ∈ (Walk.cons hab_H q₁).support, w ∈ p₁.support := fun w hw ↦ by
      simp only [q₁, Walk.support_cons, Walk.support_map, Walk.support_reverse, List.mem_cons,
        List.mem_map, List.mem_reverse, Hom.ofLE_apply, exists_eq_right] at hw
      exact hw.elim (fun h ↦ h ▸ p₁.start_mem_support) id
    have hp_cr : p ∈ cr.support :=
      (cr.isSubwalk_take k).support_subset (by simpa [p₁] using hsupp_cyc p hp)
    have hq_cr : q ∈ cr.support :=
      (cr.isSubwalk_take k).support_subset (by simpa [p₁] using hsupp_cyc q hq)
    by_cases hpq_ab : s(p, q) = s(a, b)
    · rw [hpq_ab]; exact List.mem_cons_self ..
    · have he_cr : s(p, q) ∈ cr.edges := hcr_cl.mem_edges hp_cr hq_cr (hH₁_adj.mpr ⟨hpq, hpq_ab⟩)
      obtain ⟨j, hj_lt, hj_eq⟩ := cr.mk_mem_edges_iff_exists.mp he_cr
      obtain ⟨ip, hip_eq, hip_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupp_cyc p hp)
      obtain ⟨iq, hiq_eq, hiq_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupp_cyc q hq)
      have hip_k : ip ≤ k := by simpa [hp₁_len] using hip_le
      have hiq_k : iq ≤ k := by simpa [hp₁_len] using hiq_le
      have hip_val : cr.getVert ip = p := by simpa [p₁, Walk.take_getVert, hip_k] using hip_eq
      have hiq_val : cr.getVert iq = q := by simpa [p₁, Walk.take_getVert, hiq_k] using hiq_eq
      have hj_lt_k : j < k := by
        have hstep {ia ib : ℕ} (hia : ia ≤ k) (hib : ib ≤ k)
            (h1 : cr.getVert j = cr.getVert ia) (h2 : cr.getVert (j + 1) = cr.getVert ib) :
            j < k := by
          have hja : j = ia := hcr.getVert_injOn' (by simp; omega) (by simp; omega) h1
          have hjb : j + 1 = ib := hcr.getVert_injOn' (by simp; omega) (by simp; omega) h2
          omega
        rcases Sym2.eq_iff.mp hj_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hstep hip_k hiq_k (h1.trans hip_val.symm) (h2.trans hiq_val.symm)
        · exact hstep hiq_k hip_k (h1.trans hiq_val.symm) (h2.trans hip_val.symm)
      have he_p₁ : s(p, q) ∈ p₁.edges := by
        rw [Walk.mk_mem_edges_iff_exists]
        refine ⟨j, by omega, ?_⟩
        have hg1 : p₁.getVert j = cr.getVert j := by
          simp [p₁, Walk.take_getVert, show j ≤ k by omega]
        have hg2 : p₁.getVert (j + 1) = cr.getVert (j + 1) := by
          simp [p₁, Walk.take_getVert, show j + 1 ≤ k by omega]
        rw [hg1, hg2]; exact hj_eq
      exact List.mem_cons_of_mem _ (show s(p, q) ∈ q₁.edges by
        rw [hq₁_edges, Walk.edges_reverse, List.mem_reverse]; exact he_p₁)
  have hL_eq4 : cr.length = 4 := by
    by_contra hne4
    let p₂ := (cr.drop k).copy hk_eq rfl
    have hp₂_path : p₂.IsPath := (Walk.isPath_copy _ hk_eq rfl).mpr (hcr.isPath_drop (by omega))
    have hp₂_len : p₂.length = cr.length - k := by simp [p₂, Walk.drop_length]
    let q₂ : H.Walk a b := p₂.reverse.map (Hom.ofLE (deleteEdges_le _))
    have hq₂_edges : q₂.edges = p₂.reverse.edges := by simp [q₂]
    have hcyc : (Walk.cons hab_H.symm q₂).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hp₂_path.reverse.map Function.injective_id, fun hmem ↦ ?_⟩
      rw [hq₂_edges, Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at hmem
      exact hnot_ab_H₁ p₂ hmem
    have hcyc_len : 4 ≤ (Walk.cons hab_H.symm q₂).length := by
      simp [q₂, Walk.length_map, Walk.length_reverse, hp₂_len]; omega
    refine hH.isChordal hcyc hcyc_len
      (Walk.isChordless_iff_forall_mem_edges.mpr fun p q hp hq hpq ↦ ?_)
    have hsupp_cyc : ∀ w ∈ (Walk.cons hab_H.symm q₂).support, w ∈ p₂.support := fun w hw ↦ by
      simp only [q₂, Walk.support_cons, Walk.support_map, Walk.support_reverse, List.mem_cons,
        List.mem_map, List.mem_reverse, Hom.ofLE_apply, exists_eq_right] at hw
      exact hw.elim (fun h ↦ h ▸ p₂.start_mem_support) id
    have hp_cr : p ∈ cr.support :=
      (cr.isSubwalk_drop k).support_subset (by simpa [p₂] using hsupp_cyc p hp)
    have hq_cr : q ∈ cr.support :=
      (cr.isSubwalk_drop k).support_subset (by simpa [p₂] using hsupp_cyc q hq)
    by_cases hpq_ab : s(p, q) = s(a, b)
    · rw [hpq_ab, Sym2.eq_swap]; exact List.mem_cons_self ..
    · have he_cr : s(p, q) ∈ cr.edges := hcr_cl.mem_edges hp_cr hq_cr (hH₁_adj.mpr ⟨hpq, hpq_ab⟩)
      obtain ⟨j, hj_lt, hj_eq⟩ := cr.mk_mem_edges_iff_exists.mp he_cr
      obtain ⟨ip, hip_eq, hip_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupp_cyc p hp)
      obtain ⟨iq, hiq_eq, hiq_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupp_cyc q hq)
      have hip_val : cr.getVert (k + ip) = p := by simpa [p₂, Walk.drop_getVert] using hip_eq
      have hiq_val : cr.getVert (k + iq) = q := by simpa [p₂, Walk.drop_getVert] using hiq_eq
      have hip_r : ip ≤ cr.length - k := by simpa [hp₂_len] using hip_le
      have hiq_r : iq ≤ cr.length - k := by simpa [hp₂_len] using hiq_le
      have hj_ge_k : k ≤ j := by
        have hstep {ia ib : ℕ} (hia : ia ≤ cr.length - k) (hib : ib ≤ cr.length - k)
            (h1 : cr.getVert j = cr.getVert (k + ia))
            (h2 : cr.getVert (j + 1) = cr.getVert (k + ib)) : k ≤ j := by
          by_cases hia_end : k + ia = cr.length
          · rw [hia_end, Walk.getVert_length] at h1
            have hj0 : j = 0 := hcr.getVert_injOn' (by simp; omega) (by simp)
              (h1.trans cr.getVert_zero.symm)
            rw [hj0, zero_add] at h2
            by_cases hib_end : k + ib = cr.length
            · rw [hib_end, Walk.getVert_length] at h2
              have := hcr.getVert_injOn' (by simp; omega) (by simp)
                (h2.trans cr.getVert_zero.symm)
              omega
            · have := hcr.getVert_injOn' (by simp; omega) (by simp; omega) h2; omega
          · have hja : j = k + ia := hcr.getVert_injOn' (by simp; omega) (by simp; omega) h1
            omega
        rcases Sym2.eq_iff.mp hj_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hstep hip_r hiq_r (h1.trans hip_val.symm) (h2.trans hiq_val.symm)
        · exact hstep hiq_r hip_r (h1.trans hiq_val.symm) (h2.trans hip_val.symm)
      have he_p₂ : s(p, q) ∈ p₂.edges := by
        rw [Walk.mk_mem_edges_iff_exists]
        refine ⟨j - k, by omega, ?_⟩
        have hg1 : p₂.getVert (j - k) = cr.getVert j := by
          rw [show p₂.getVert (j - k) = cr.getVert (k + (j - k)) by simp [p₂, Walk.drop_getVert],
            show k + (j - k) = j by omega]
        have hg2 : p₂.getVert (j - k + 1) = cr.getVert (j + 1) := by
          rw [show p₂.getVert (j - k + 1) = cr.getVert (k + (j - k + 1)) by
              simp [p₂, Walk.drop_getVert],
            show k + (j - k + 1) = j + 1 by omega]
        rw [hg1, hg2]; exact hj_eq
      exact List.mem_cons_of_mem _ (show s(p, q) ∈ q₂.edges by
        rw [hq₂_edges, Walk.edges_reverse, List.mem_reverse]; exact he_p₂)
  let u := cr.getVert 1
  let v := cr.getVert 3
  have hau : H.Adj a u := by
    have := (deleteEdges_le _) (cr.adj_getVert_succ (i := 0) (by omega))
    simpa [u, Walk.getVert_zero] using this
  have hub : H.Adj u b := by
    have := (deleteEdges_le _) (cr.adj_getVert_succ (i := 1) (by omega))
    simpa [u, hk_eq2 ▸ hk_eq] using this
  have hbv : H.Adj b v := by
    have := (deleteEdges_le _) (cr.adj_getVert_succ (i := 2) (by omega))
    simpa [v, hk_eq2 ▸ hk_eq] using this
  have hva : H.Adj v a := by
    have := (deleteEdges_le _) (cr.adj_getVert_succ (i := 3) (by omega))
    have h4 : cr.getVert 4 = a := by rw [← hL_eq4, Walk.getVert_length]
    rwa [show (3 + 1 : ℕ) = 4 by rfl, h4] at this
  have huv_ne : u ≠ v := fun heq ↦ by
    have := hcr.getVert_injOn' (by simp; omega) (by simp; omega) heq; omega
  have huv_nadj : ¬ H.Adj u v := by
    intro hadj_uv
    have huv_ne_ab : s(u, v) ≠ s(a, b) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨hua, _⟩ | ⟨hub', _⟩
      · exact hau.ne hua.symm
      · exact hub.ne hub'
    have he_uv : s(u, v) ∈ cr.edges :=
      hcr_cl.mem_edges (cr.getVert_mem_support 1) (cr.getVert_mem_support 3)
        (hH₁_adj.mpr ⟨hadj_uv, huv_ne_ab⟩)
    obtain ⟨j, hj, hj_eq⟩ := cr.mk_mem_edges_iff_exists.mp he_uv
    have hstep {ia ib : ℕ} (hia : ia < 4) (hib : ib < 4)
        (h1 : cr.getVert j = cr.getVert ia) (h2 : cr.getVert (j + 1) = cr.getVert ib) :
        (j = ia ∧ (j + 1 = ib ∨ (j + 1 = 4 ∧ ib = 0))) := by
      have hja : j = ia := hcr.getVert_injOn' (by simp; omega) (by simp; omega) h1
      refine ⟨hja, ?_⟩
      by_cases hj4 : j + 1 = 4
      · right; refine ⟨hj4, ?_⟩
        rw [hj4, ← hL_eq4, Walk.getVert_length] at h2
        exact (hcr.getVert_injOn' (by simp) (by simp; omega) (cr.getVert_zero.trans h2)).symm
      · left; exact hcr.getVert_injOn' (by simp; omega) (by simp; omega) h2
    rcases Sym2.eq_iff.mp hj_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hstep (ia := 1) (ib := 3) (by omega) (by omega) h1 h2; omega
    · have := hstep (ia := 3) (ib := 1) (by omega) (by omega) h1 h2; omega
  have hex_out : ∃ w, w ∉ X ∧ H.Adj w a ∧ H.Adj w b := by
    by_cases huX : u ∈ X
    · by_cases hvX : v ∈ X
      · exact (huv_nadj (hXmax.prop huX hvX huv_ne)).elim
      · exact ⟨v, hvX, hva, hbv.symm⟩
    · exact ⟨u, huX, hau.symm, hub⟩
  obtain ⟨w, hwX, hwa, hwb⟩ := hex_out
  let C := connectedComponentOf G Xᶜ w hwX
  have hC : IsConnectedComponentOf G Xᶜ C := isConnectedComponentOf_connectedComponentOf G Xᶜ hwX
  have hwC : w ∈ C := self_mem_connectedComponentOf G Xᶜ hwX
  let S := openNeighborhood G C
  have hSX : S ⊆ X := hC.openNeighborhood_subset
  have hCcomp_S : IsConnectedComponentOf G Sᶜ C :=
    isConnectedComponentOf_compl_openNeighborhood hC.connected
  have hNH_sub := (hH.isAntiCompleteBetween_component hCcomp_S (hXmax.prop.subset hSX)).2
  have haC : a ∉ C := fun ha' ↦ hC.subset ha' ha
  have hbC : b ∉ C := fun hb' ↦ hC.subset hb' hb
  exact ⟨C, hC, hNH_sub (mem_openNeighborhood_iff.mpr ⟨haC, w, hwC, hwa⟩),
    hNH_sub (mem_openNeighborhood_iff.mpr ⟨hbC, w, hwC, hwb⟩)⟩

end TriangulationsAndPMCs

/-! ### 2. Minimal Tree-Decompositions, Clique Trees, and Minimalization (Section 5) -/

section Minimalization

variable {V I : Type*}

/-- In any tree decomposition `(T, bag)` of `G`, for adjacent nodes `i ~ j` and vertices
`a ∈ bag i \ bag j`, `b ∈ bag j \ bag i`, `bag i ∩ bag j` separates `a` and `b`
(`main.tex:365-374`). -/
theorem isVertexSep_inter_of_adj {G : SimpleGraph V} {T : SimpleGraph I}
    {bag : I → Set V} (hTD : G.IsTreeDecomposition T bag) {i j : I} (hij : T.Adj i j)
    {a b : V} (ha : a ∈ bag i) (hb : b ∈ bag j)
    (ha_not : a ∉ bag i ∩ bag j) (hb_not : b ∉ bag i ∩ bag j) :
    G.IsVertexSep a b (bag i ∩ bag j) := by
  refine isVertexSep_iff.mpr ⟨ha_not, hb_not, fun p ↦ ?_⟩
  have hT := hTD.isTree
  let S_i : Set I := (hT.sector i j)ᶜ
  have hiS : i ∈ S_i := hT.notMem_sector_of_isChild ⟨hij, hT.isAncestor_root i j⟩
  have hjS : j ∉ S_i := not_not.mpr (hT.self_mem_sector i j)
  have hmem_inter {x : V} {t₁ t₂ : I} (ht₁ : t₁ ∈ S_i) (ht₂ : t₂ ∉ S_i)
      (hx₁ : x ∈ bag t₁) (hx₂ : x ∈ bag t₂) : x ∈ bag i ∩ bag j := by
    obtain ⟨q⟩ := hTD.preconnected_fiber x ⟨t₁, hx₁⟩ ⟨t₂, hx₂⟩
    have walk_cross : ∀ {u v : {t : I | x ∈ bag t}},
        (T.induce {t : I | x ∈ bag t}).Walk u v → u.1 ∈ S_i → v.1 ∉ S_i →
        ∃ c d : {t : I | x ∈ bag t}, T.Adj c.1 d.1 ∧ c.1 ∈ S_i ∧ d.1 ∉ S_i := by
      intro u v q'
      induction q' with
      | nil => intro hu hv; exact (hv hu).elim
      | @cons u' v' _ huv _ ih =>
        intro hu hv
        by_cases hv' : v'.1 ∈ S_i
        · exact ih hv' hv
        · exact ⟨u', v', huv, hu, hv'⟩
    obtain ⟨c, d, hcd, hcS, hdS⟩ := walk_cross q ht₁ ht₂
    have hchild_ij : hT.IsChild i i j := ⟨hij, hT.isAncestor_root i j⟩
    have hd_sec : d.1 ∈ hT.sector i j := not_not.mp hdS
    have hc_not : c.1 ∉ hT.sector i j := hcS
    have hcd_eq : d.1 = j ∧ c.1 = i := by
      rcases (hT.adj_iff_isChild_or_isChild (o := i)).mp hcd.symm with hch | hpar
      · exact (hc_not (hT.isAncestor_trans hd_sec hch.isAncestor)).elim
      · have hdi : d.1 ≠ i := fun heq ↦ hT.notMem_sector_of_isChild hchild_ij (heq ▸ hd_sec)
        have hparent : hT.treeParent i d.1 = c.1 := hT.isAncestor_treeParent_of_isChild hpar
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hdi).mp hd_sec with rfl | hanc
        · exact ⟨rfl, hpar.unique_parent hchild_ij⟩
        · exact (hc_not (hparent ▸ hanc)).elim
    exact ⟨hcd_eq.2 ▸ c.2, hcd_eq.1 ▸ d.2⟩
  let A : Set V := ⋃ t ∈ S_i, bag t
  have haA : a ∈ A := Set.mem_biUnion hiS ha
  by_cases hbA : b ∈ A
  · obtain ⟨t, htS, hbt⟩ := Set.mem_iUnion₂.mp hbA
    exact ⟨b, p.end_mem_support, hmem_inter htS hjS hbt hb⟩
  · have walk_exit : ∀ {u v : V} (q : G.Walk u v), u ∈ A → v ∉ A →
        ∃ x y : V, G.Adj x y ∧ x ∈ A ∧ y ∉ A ∧ x ∈ q.support := by
      intro u v q
      induction q with
      | nil => intro hu hv; exact (hv hu).elim
      | @cons u' v' _ huv _ ih =>
        intro hu hv
        by_cases hv' : v' ∈ A
        · obtain ⟨x, y, hxy, hxA, hyA, hx_sup⟩ := ih hv' hv
          exact ⟨x, y, hxy, hxA, hyA, List.mem_cons_of_mem _ hx_sup⟩
        · exact ⟨u', v', huv, hu, hv', List.mem_cons_self ..⟩
    obtain ⟨x, y, hxy, hxA, hyA, hx_sup⟩ := walk_exit p haA hbA
    obtain ⟨t, htx, hty⟩ := hTD.exists_bag_of_adj hxy
    obtain ⟨t₁, ht₁S, hxt₁⟩ := Set.mem_iUnion₂.mp hxA
    have ht_notS : t ∉ S_i := fun htS ↦ hyA (Set.mem_biUnion htS hty)
    exact ⟨x, hx_sup, hmem_inter ht₁S ht_notS hxt₁ htx⟩

/-- In a junction tree (clique tree) `(T, bag)` of a chordal graph `H`, every edge intersection
`bag i ∩ bag j` is a minimal separator of `H` (Section 2, `main.tex:411-415`). -/
theorem isMinimalSeparator_inter_of_adj_of_isJunctionTree {H : SimpleGraph V} {T : SimpleGraph I}
    {bag : I → Set V} (hJT : H.IsJunctionTree T bag) {i j : I} (hij : T.Adj i j) :
    IsMinimalSeparator H (bag i ∩ bag j) := by
  have hne : i ≠ j := hij.ne
  have hbag_ne : bag i ≠ bag j := fun h ↦ hne (hJT.bag_injective h)
  have hnot_sub_ij : ¬ bag i ⊆ bag j := fun hsub ↦
    hbag_ne (Set.Subset.antisymm hsub
      ((hJT.bag_maximal_isClique i).le_of_ge (hJT.bag_isClique j) hsub))
  have hnot_sub_ji : ¬ bag j ⊆ bag i := fun hsub ↦
    hbag_ne (Set.Subset.antisymm
      ((hJT.bag_maximal_isClique j).le_of_ge (hJT.bag_isClique i) hsub) hsub)
  obtain ⟨a, ha_i, ha_not_j⟩ := Set.not_subset.mp hnot_sub_ij
  obtain ⟨b, hb_j, hb_not_i⟩ := Set.not_subset.mp hnot_sub_ji
  have hsep := isVertexSep_inter_of_adj hJT.isTreeDecomposition hij ha_i hb_j
    (fun h ↦ ha_not_j h.2) (fun h ↦ hb_not_i h.1)
  refine isMinimalSeparator_iff.mpr
    ⟨a, b, hsep, fun S hSsub hSsep ↦ Set.Subset.antisymm hSsub fun s ⟨hsi, hsj⟩ ↦ ?_⟩
  by_contra hsS
  have has : H.Adj a s := hJT.bag_isClique i ha_i hsi fun h ↦ ha_not_j (h ▸ hsj)
  have hsb : H.Adj s b := hJT.bag_isClique j hsj hb_j fun h ↦ hb_not_i (h.symm ▸ hsi)
  obtain ⟨w, hw, hwS⟩ := hSsep.2.2 (.cons has (.cons hsb .nil))
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact hSsep.1 hwS
  · exact hsS hwS
  · exact hSsep.2.1 hwS

/-- Filling every bag of a junction tree `(T, bag)` of `H` into a clique recovers `H`
(`fill(G, T) = H`, Section 2, `main.tex:415-417`). -/
theorem cliqueUnionGraph_eq_of_isJunctionTree {H : SimpleGraph V} {T : SimpleGraph I}
    {bag : I → Set V} (hJT : H.IsJunctionTree T bag) :
    cliqueUnionGraph bag = H := by
  ext u v
  rw [cliqueUnionGraph_adj]
  refine ⟨fun ⟨hne, i, hu, hv⟩ ↦ hJT.bag_isClique i hu hv hne, fun huv ↦ ?_⟩
  obtain ⟨i, hu, hv⟩ := hJT.isTreeDecomposition.exists_bag_of_adj huv
  exact ⟨huv.ne, i, hu, hv⟩

/-- For any tree decomposition `(T, bag)` of `G`, `cliqueUnionGraph bag` (`fill(G, T)`) is a
triangulation of `G` (Section 2, `main.tex:408-410`). -/
theorem isTriangulation_cliqueUnionGraph {G : SimpleGraph V}
    {T : SimpleGraph I} {bag : I → Set V} (hTD : G.IsTreeDecomposition T bag) :
    IsTriangulation G (cliqueUnionGraph bag) := by
  have hle : G ≤ cliqueUnionGraph bag := fun u v huv ↦
    ⟨huv.ne, hTD.exists_bag_of_adj huv⟩
  have hTD' : (cliqueUnionGraph bag).IsTreeDecomposition T bag :=
    ⟨hTD.isTree, hTD.iUnion_eq_univ, fun _ _ h ↦ h.2, hTD.preconnected_fiber⟩
  exact ⟨hle, hTD'.isChordal_of_forall_isClique (isClique_of_cliqueUnionGraph bag)⟩

/-- A tree decomposition `(T, bag)` of `G` is **minimal** if it is a junction tree (clique tree)
of some minimal triangulation `H` of `G` (Section 2, `main.tex:419-424`). -/
def IsMinimalTreeDecomposition (G : SimpleGraph V) (T : SimpleGraph I) (bag : I → Set V) : Prop :=
  ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧ H.IsJunctionTree T bag

/-- Characterization of `IsMinimalTreeDecomposition`. -/
theorem isMinimalTreeDecomposition_iff {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V} :
    IsMinimalTreeDecomposition G T bag ↔
      ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧ H.IsJunctionTree T bag := Iff.rfl

/-- Every minimal tree-decomposition of `G` is a tree-decomposition of `G` whose bags all belong
to `pmcs G` (`main.tex:430-431`). -/
theorem IsMinimalTreeDecomposition.isTreeDecomposition_and_mem_pmcs {G : SimpleGraph V}
    {T : SimpleGraph I} {bag : I → Set V} (h : IsMinimalTreeDecomposition G T bag) :
    G.IsTreeDecomposition T bag ∧ ∀ i : I, bag i ∈ pmcs G := by
  obtain ⟨H, hH, hJT⟩ := h
  exact ⟨hJT.isTreeDecomposition.anti hH.le, fun i ↦ ⟨H, hH, hJT.bag_maximal_isClique i⟩⟩

/-- `(T', bag')` is a **minimalization** of a tree decomposition `(T, bag)` of `G` if `(T', bag')`
is a junction tree of a minimal triangulation `H' ≤ cliqueUnionGraph bag` of `G` (Section 5,
`main.tex:807-811`). -/
def IsMinimalizationOfTD {J : Type*} (G : SimpleGraph V) (bag : I → Set V)
    (T' : SimpleGraph J) (bag' : J → Set V) : Prop :=
  ∃ H' : SimpleGraph V, H' ≤ cliqueUnionGraph bag ∧ IsMinimalTriangulation G H' ∧
    H'.IsJunctionTree T' bag'

/-- Characterization of `IsMinimalizationOfTD`. -/
theorem isMinimalizationOfTD_iff {J : Type*} {G : SimpleGraph V} {bag : I → Set V}
    {T' : SimpleGraph J} {bag' : J → Set V} :
    IsMinimalizationOfTD G bag T' bag' ↔
      ∃ H' : SimpleGraph V, H' ≤ cliqueUnionGraph bag ∧ IsMinimalTriangulation G H' ∧
        H'.IsJunctionTree T' bag' := Iff.rfl

/-- Every minimalization of a tree decomposition of `G` is a minimal tree decomposition of `G`. -/
theorem IsMinimalizationOfTD.isMinimalTreeDecomposition {J : Type*} {G : SimpleGraph V}
    {bag : I → Set V} {T' : SimpleGraph J} {bag' : J → Set V}
    (h : IsMinimalizationOfTD G bag T' bag') :
    IsMinimalTreeDecomposition G T' bag' :=
  let ⟨H', _, hH', hJT'⟩ := h; ⟨H', hH', hJT'⟩

/-- Every minimalization of a width-`≤ k` tree decomposition of a finite graph has width `≤ k`
(`main.tex:420-424`, `main.tex:807-814`). -/
theorem IsMinimalizationOfTD.width_le [Finite V] {J : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {bag : I → Set V} {T' : SimpleGraph J} {bag' : J → Set V} {k : ℕ}
    (hTD : G.IsTreeDecompositionOfWidthLe T bag k)
    (hmin : IsMinimalizationOfTD G bag T' bag') :
    G.IsTreeDecompositionOfWidthLe T' bag' k := by
  obtain ⟨H', hH'le, hH'min, hJT'⟩ := hmin
  refine ⟨hJT'.isTreeDecomposition.anti hH'min.le, fun j ↦ ⟨Set.toFinite _, ?_⟩⟩
  have hcl_fill : (cliqueUnionGraph bag).IsClique (bag' j) :=
    (hJT'.bag_isClique j).mono hH'le
  have hTD_fill : (cliqueUnionGraph bag).IsTreeDecomposition T bag :=
    ⟨hTD.1.isTree, hTD.1.iUnion_eq_univ, fun _ _ h ↦ h.2, hTD.1.preconnected_fiber⟩
  obtain ⟨i, hsub⟩ := hTD_fill.exists_subset_bag_of_isClique (Set.toFinite _) hcl_fill
  exact (Set.ncard_le_ncard hsub (hTD.2 i).1).trans (hTD.2 i).2

/-- Every tree decomposition `(T, bag)` of a finite graph `G` admits a minimalization `(T', bag')`
indexed by `Fin m` with all bags in `pmcs G` and width at most `k` (`main.tex:420-424`,
`main.tex:807-814`). -/
theorem exists_isMinimalizationOfTD [Finite V] {G : SimpleGraph V} {T : SimpleGraph I}
    {bag : I → Set V} {k : ℕ} (hTD : G.IsTreeDecompositionOfWidthLe T bag k) :
    ∃ (m : ℕ) (T' : SimpleGraph (Fin m)) (bag' : Fin m → Set V),
      IsMinimalizationOfTD G bag T' bag' ∧ G.IsTreeDecompositionOfWidthLe T' bag' k := by
  obtain ⟨H', hH'le, hH'min⟩ :=
    exists_isMinimalTriangulation_le (isTriangulation_cliqueUnionGraph hTD.1)
  obtain ⟨m, T', bag', hJT'⟩ := hH'min.isChordal.exists_isJunctionTree
  have hmin : IsMinimalizationOfTD G bag T' bag' := ⟨H', hH'le, hH'min, hJT'⟩
  exact ⟨m, T', bag', hmin, hmin.width_le hTD⟩

/-- Every finite graph `G` admits a minimal tree decomposition of width `G.treewidth`
(Section 2, `main.tex:420-424`). -/
theorem exists_isMinimalTreeDecomposition_treewidth [Finite V] (G : SimpleGraph V) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set V),
      IsMinimalTreeDecomposition G T bag ∧ G.IsTreeDecompositionOfWidthLe T bag G.treewidth := by
  obtain ⟨n, T₀, bag₀, hTD₀⟩ := G.hasTreewidthLe_treewidth
  obtain ⟨m, T, bag, hmin, hW⟩ := exists_isMinimalizationOfTD hTD₀
  exact ⟨m, T, bag, hmin.isMinimalTreeDecomposition, hW⟩

/-- A minimal separator `S` of `G` is **admissible for** `(T, bag)` if `S` is a clique of
`fill(G, T)` (`cliqueUnionGraph bag`) (Section 5, `main.tex:818`). -/
def IsAdmissibleMinSep (G : SimpleGraph V) (bag : I → Set V) (S : Set V) : Prop :=
  IsMinimalSeparator G S ∧ (cliqueUnionGraph bag).IsClique S

/-- Characterization of `IsAdmissibleMinSep`. -/
theorem isAdmissibleMinSep_iff {G : SimpleGraph V} {bag : I → Set V} {S : Set V} :
    IsAdmissibleMinSep G bag S ↔ IsMinimalSeparator G S ∧ (cliqueUnionGraph bag).IsClique S :=
  Iff.rfl

/-- For every minimalization `(T', bag')` of `(T, bag)`, every separator `bag' i ∩ bag' j` used by
`T'` is a minimal separator of `G` admissible for `(T, bag)` (Section 5, `main.tex:818`). -/
theorem IsMinimalizationOfTD.isAdmissibleMinSep_of_adj {J : Type*} {G : SimpleGraph V}
    {bag : I → Set V} {T' : SimpleGraph J} {bag' : J → Set V}
    (hmin : IsMinimalizationOfTD G bag T' bag') {i j : J} (hij : T'.Adj i j) :
    IsAdmissibleMinSep G bag (bag' i ∩ bag' j) := by
  obtain ⟨H', hH'le, hH'min, hJT'⟩ := hmin
  have hSminH' : IsMinimalSeparator H' (bag' i ∩ bag' j) :=
    isMinimalSeparator_inter_of_adj_of_isJunctionTree hJT' hij
  refine ⟨hH'min.isMinimalSeparator_of_isMinimalSeparator hSminH', ?_⟩
  exact ((hJT'.bag_isClique i).subset Set.inter_subset_left).mono hH'le

end Minimalization

end Papers.arxiv_2307_01318
