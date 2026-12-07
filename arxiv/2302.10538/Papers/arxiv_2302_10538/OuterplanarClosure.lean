module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.BilabelledMinors

import Mathlib.Data.Finset.Card
import Papers.arxiv_2302_10538.LasserreMinors

/-!
# Outerplanar Graphs and Closure of $\mathcal{OP}$ (`def:op`, `lem:closure`)

This module formalizes outerplanar graphs via forbidden minors ($K_4$ and $K_{2,3}$), the
expansion of a $(1, 1)$-bilabelled graph (Definition 4.23 / `def:op`), closure of $\mathcal{OP}$
under swap, permutation, parallel composition with $\boldsymbol{I}^{1,2}$ and
$\boldsymbol{A}^{1,2}$, and series composition (Lemma 4.24 / `lem:closure`), and the forward
inclusion $\mathcal{L}_1 \subseteq \mathcal{OP}$.

## Main declarations

* `Papers.arxiv_2302_10538.IsOuterplanar`: minor exclusion of $K_4$ and $K_{2,3}$.
* `Papers.arxiv_2302_10538.expansion`, `Papers.arxiv_2302_10538.InOP`: expansion and the
  class $\mathcal{OP}$ (Definition 4.23 / `def:op`).
* `Papers.arxiv_2302_10538.InOP.swap`, `Papers.arxiv_2302_10538.InOP.parallel_atomicI`,
  `Papers.arxiv_2302_10538.InOP.parallel_atomicA`, `Papers.arxiv_2302_10538.InOP.series`:
  closure properties of $\mathcal{OP}$ (Lemma 4.24 / `lem:closure`).
* `Papers.arxiv_2302_10538.inOP_of_inLasserre_one`: $\mathcal{L}_1 \subseteq \mathcal{OP}$.

## Source correspondence

Corresponds to Section 4.4 (`sec:t-equals-one`, Definition 4.23 / `def:op`, Lemma 4.24 /
`lem:closure`) of `final-theoretics.tex` (`arXiv:2302.10538v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph
open BilabelledGraph (parallelSetoid seriesSetoid)

section Outerplanar

/-- A simple graph `G` is *outerplanar* (`IsOuterplanar G`) if neither $K_4$ (`completeGraph
(Fin 4)`) nor $K_{2,3}$ (`completeBipartiteGraph (Fin 2) (Fin 3)`) is a minor of `G`. -/
@[expose] def IsOuterplanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ SimpleGraph.IsMinor (completeGraph (Fin 4)) G ∧
    ¬ SimpleGraph.IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G

/-- Definitional expansion of `IsOuterplanar`. -/
lemma isOuterplanar_def {V : Type*} (G : SimpleGraph V) : IsOuterplanar G =
    (¬ SimpleGraph.IsMinor (completeGraph (Fin 4)) G ∧
      ¬ SimpleGraph.IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) := rfl

@[simp, grind =] lemma isOuterplanar_iff {V : Type*} {G : SimpleGraph V} : IsOuterplanar G ↔
    ¬ SimpleGraph.IsMinor (completeGraph (Fin 4)) G ∧
      ¬ SimpleGraph.IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G := Iff.rfl

/-- Outerplanarity is closed under taking graph minors. -/
lemma IsOuterplanar.of_isMinor {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : IsOuterplanar G) (hHG : SimpleGraph.IsMinor H G) : IsOuterplanar H :=
  ⟨fun h4 ↦ hG.1 (h4.trans hHG), fun h23 ↦ hG.2 (h23.trans hHG)⟩

/-- Outerplanarity is invariant under graph isomorphism. -/
lemma Iso.isOuterplanar_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : IsOuterplanar G₁ ↔ IsOuterplanar G₂ :=
  and_congr (not_congr e.isMinor_congr_right) (not_congr e.isMinor_congr_right)

/-- Every simple graph on at most `3` vertices is outerplanar. -/
lemma isOuterplanar_of_card_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 3) : IsOuterplanar G :=
  ⟨fun h4 ↦ by have h := h4.card_le; simp only [Fintype.card_fin] at h; omega,
   fun h23 ↦ by have h := h23.card_le; simp only [Fintype.card_sum, Fintype.card_fin] at h; omega⟩

/-- Every simple graph on an empty vertex type is outerplanar. -/
lemma isOuterplanar_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) : IsOuterplanar G :=
  let _ : Fintype V := Fintype.ofIsEmpty; isOuterplanar_of_card_le_three G (by simp)

/-- Every simple graph on a subsingleton vertex type is outerplanar. -/
lemma isOuterplanar_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    IsOuterplanar G :=
  have _ : Finite V := Finite.of_subsingleton; let _ : Fintype V := Fintype.ofFinite V
  isOuterplanar_of_card_le_three G
    ((Fintype.card_le_one_iff_subsingleton.mpr ‹_›).trans (by decide))

/-- Connectedness of an induced subgraph from reachability from a basepoint. -/
lemma connected_induce_of_reachable {V : Type*} {G : SimpleGraph V} {S : Set V}
    (x₀ : S) (hr : ∀ x : S, (G.induce S).Reachable x₀ x) : (G.induce S).Connected :=
  have : Nonempty S := ⟨x₀⟩; ⟨fun a b ↦ (hr a).symm.trans (hr b)⟩

/-- A singleton induced subgraph is connected. -/
lemma connected_induce_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce {x}).Connected :=
  have : Subsingleton ({x} : Set V) := ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Subtype.ext (h₁.trans h₂.symm)⟩
  Connected.of_subsingleton

/-- The induced subgraph on the support of a connected component is connected. -/
lemma connected_induce_component_supp {V : Type*} {G : SimpleGraph V} {R : Set V}
    (C : (G.induce R).ConnectedComponent) : (G.induce (Subtype.val '' C.supp)).Connected := by
  obtain ⟨r₀, hr₀⟩ := C.nonempty_supp; let S := Subtype.val '' C.supp
  have memS {a : R} (ha : (G.induce R).Reachable a r₀) : a.1 ∈ S :=
    ⟨a, (ConnectedComponent.mem_supp_iff C a).mpr
      ((ConnectedComponent.eq.mpr ha).trans ((ConnectedComponent.mem_supp_iff C r₀).mp hr₀)), rfl⟩
  let rec go : ∀ {a : R} (q : (G.induce R).Walk a r₀),
      (G.induce S).Reachable ⟨a.1, memS ⟨q⟩⟩ ⟨r₀.1, r₀, hr₀, rfl⟩
    | _, .nil => .refl _
    | _, .cons hab q =>
      (show (G.induce S).Adj ⟨_, memS ⟨.cons hab q⟩⟩ ⟨_, memS ⟨q⟩⟩ from hab).reachable.trans (go q)
  refine connected_induce_of_reachable ⟨r₀.1, r₀, hr₀, rfl⟩ fun ⟨_, r, hr, h⟩ ↦ ?_
  subst h; exact (go (ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff C r).mp hr).trans
    ((ConnectedComponent.mem_supp_iff C r₀).mp hr₀).symm)).some).symm

/-- Precomposing a minor model with a graph isomorphism yields a minor model. -/
lemma isMinorModel_precomp_iso {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G : SimpleGraph V} (e : H₁ ≃g H₂) {B : W₂ → Set V}
    (hB : IsMinorModel H₂ G B) : IsMinorModel H₁ G (fun w ↦ B (e w)) :=
  ⟨fun w ↦ hB.nonempty (e w), fun w ↦ hB.connected (e w),
   fun _ _ h ↦ hB.disjoint (e.injective.ne h), @fun _ _ h ↦ hB.exists_adj (e.map_rel_iff.mpr h)⟩

private lemma isMinorModel_image_iso {W V₁ V₂ : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {B : W → Set V₁}
    (hB : IsMinorModel H G₁ B) : IsMinorModel H G₂ (fun w ↦ e '' B w) :=
  ⟨fun w ↦ (hB.nonempty w).image e, fun w ↦ (Iso.connected_iff ⟨Equiv.Set.image e (B w) e.injective,
      @fun _ _ ↦ e.map_rel_iff⟩).mp (hB.connected w),
   fun _ _ hne ↦ Set.disjoint_image_of_injective e.injective (hB.disjoint hne),
   @fun _ _ h ↦ let ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj h
     ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, e.map_rel_iff.mpr hxy⟩⟩

/-- Construct a $K_{2,3}$-minor from two left branches and three right branches. -/
lemma isMinor_k23_of_parts {α : Type*} {G : SimpleGraph α} (I : Fin 2 → Set α)
    (J : Fin 3 → Set α) (hIc : ∀ i, (G.induce (I i)).Connected)
    (hJc : ∀ j, (G.induce (J j)).Connected) (hII : Disjoint (I 0) (I 1))
    (hIJ : ∀ i j, Disjoint (I i) (J j)) (hJJ : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (J j₁) (J j₂))
    (hadj : ∀ i j, ∃ a ∈ I i, ∃ b ∈ J j, G.Adj a b) :
    SimpleGraph.IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G :=
  ⟨Sum.elim I J, (isMinorModel_iff _ _ _).mpr ⟨
    fun | .inl i => let ⟨a, ha, _⟩ := hadj i 0; ⟨a, ha⟩
        | .inr j => let ⟨_, _, b, hb, _⟩ := hadj 0 j; ⟨b, hb⟩,
    fun | .inl i => hIc i | .inr j => hJc j,
    fun | .inl i₁, .inl i₂, h => by
          fin_cases i₁ <;> fin_cases i₂; exacts [(h rfl).elim, hII, hII.symm, (h rfl).elim]
        | .inl i, .inr j, _ => hIJ i j | .inr j, .inl i, _ => (hIJ i j).symm
        | .inr j₁, .inr j₂, h => hJJ j₁ j₂ fun e ↦ h (congrArg Sum.inr e),
    fun | .inl _, .inl _, h => by simp at h | .inr _, .inr _, h => by simp at h
        | .inl i, .inr j, _ => hadj i j
        | .inr j, .inl i, _ => let ⟨b, hb, a, ha, hba⟩ := hadj i j; ⟨a, ha, b, hb, hba.symm⟩⟩⟩

private lemma k4_three_neighbors (w : Fin 4) : ∃ w₁ w₂ w₃ : Fin 4, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧
    w₂ ≠ w₃ ∧ (completeGraph (Fin 4)).Adj w w₁ ∧ (completeGraph (Fin 4)).Adj w w₂ ∧
    (completeGraph (Fin 4)).Adj w w₃ := by
  fin_cases w <;> first | exact ⟨1, 2, 3, by decide⟩ | exact ⟨0, 2, 3, by decide⟩ |
    exact ⟨0, 1, 3, by decide⟩ | exact ⟨0, 1, 2, by decide⟩

private lemma false_of_branch_singleton_three_nbrs {W α : Type*} {H : SimpleGraph W}
    {E : SimpleGraph α} {B : W → Set α} (hB : IsMinorModel H E B) {w₀ w₁ w₂ w₃ : W}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) (ha1 : H.Adj w₀ w₁) (ha2 : H.Adj w₀ w₂)
    (ha3 : H.Adj w₀ w₃) {x₀ y₁ y₂ : α} (hw₀ : B w₀ = {x₀})
    (hE : ∀ y, E.Adj x₀ y → y = y₁ ∨ y = y₂) : False := by
  obtain ⟨_, ha₁, b₁, hb₁, h1⟩ := hB.exists_adj ha1
  obtain ⟨_, ha₂, b₂, hb₂, h2⟩ := hB.exists_adj ha2
  obtain ⟨_, ha₃, b₃, hb₃, h3⟩ := hB.exists_adj ha3
  rw [hw₀, Set.mem_singleton_iff] at ha₁ ha₂ ha₃; subst ha₁ ha₂ ha₃
  rcases hE b₁ h1 with rfl | rfl <;> rcases hE b₂ h2 with rfl | rfl <;>
    rcases hE b₃ h3 with rfl | rfl
  all_goals first
    | exact (hB.disjoint h12).notMem_of_mem_left hb₁ hb₂
    | exact (hB.disjoint h13).notMem_of_mem_left hb₁ hb₃
    | exact (hB.disjoint h23).notMem_of_mem_left hb₂ hb₃

/-- Neighborhood forcing when a right branch of a $K_{2,3}$-minor is `{none}`. -/
lemma k23_none_inr_branches {V : Type*} {E : SimpleGraph (Option V)} {u v : V}
    (hnone : ∀ y, E.Adj none y → y = some u ∨ y = some v) {B : Fin 2 ⊕ Fin 3 → Set (Option V)}
    (hB : IsMinorModel (completeBipartiteGraph (Fin 2) (Fin 3)) E B)
    {j₀ : Fin 3} (hj₀ : B (.inr j₀) = {none}) :
    (some u ∈ B (.inl 0) ∧ some v ∈ B (.inl 1)) ∨ (some v ∈ B (.inl 0) ∧ some u ∈ B (.inl 1)) := by
  obtain ⟨_, hx₁, y₁, hy₁, h1⟩ := hB.exists_adj (by simp :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr j₀) (.inl 0))
  obtain ⟨_, hx₂, y₂, hy₂, h2⟩ := hB.exists_adj (by simp :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr j₀) (.inl 1))
  rw [hj₀, Set.mem_singleton_iff] at hx₁ hx₂; subst hx₁ hx₂
  have hd := hB.disjoint (by decide : (.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inl 1)
  rcases hnone y₁ h1 with rfl | rfl <;> rcases hnone y₂ h2 with rfl | rfl
  exacts [(hd.notMem_of_mem_left hy₁ hy₂).elim, .inl ⟨hy₁, hy₂⟩,
    .inr ⟨hy₁, hy₂⟩, (hd.notMem_of_mem_left hy₁ hy₂).elim]

/-- Reachability in `S \ {u}` from a neighbor of `u` inside a connected induced subgraph. -/
lemma exists_adj_in_component_sdiff {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) {u z : V} (hu : u ∈ S) (hz : z ∈ S) (hne : z ≠ u) :
    ∃ x : V, ∃ hxS : x ∈ S, ∃ hx : x ≠ u, G.Adj u x ∧
      (G.induce (S \ {u})).Reachable ⟨x, hxS, hx⟩ ⟨z, hz, hne⟩ := by
  classical
  let rec go : ∀ {a b : S} (q : (G.induce S).Walk a b) (ha : a.1 ≠ u), b.1 = u →
      ∃ x hxS hx, G.Adj u x ∧ (G.induce (S \ {u})).Reachable ⟨x, hxS, hx⟩ ⟨a.1, a.2, ha⟩
    | _, _, .nil, ha, hb => absurd hb ha
    | a₁, _, .cons (v := a₂) hadj q, ha, hb =>
      if h2 : a₂.1 = u then ⟨a₁.1, a₁.2, ha, h2 ▸ hadj.symm, .refl _⟩ else
        let ⟨x, hxS, hx, hux, hr⟩ := go q h2 hb
        ⟨x, hxS, hx, hux, hr.trans (Adj.reachable (G := G.induce (S \ {u})) hadj.symm)⟩
  exact go (hS.preconnected ⟨z, hz⟩ ⟨u, hu⟩).some hne rfl

/-- Lifting induced reachability past a degree-bounded `none` vertex. -/
lemma reachable_induce_bypass_none {V : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph (Option V)} (hmap : ∀ a b : V, G'.Adj (some a) (some b) → G.Adj a b)
    {B : Set (Option V)} (hnone : none ∈ B → ∀ a c : V, some a ∈ B → some c ∈ B →
      G'.Adj (some a) none → G'.Adj none (some c) → G.Adj a c ∨ a = c) {a b : V}
    (ha : some a ∈ B) (hb : some b ∈ B) (hr : (G'.induce B).Reachable ⟨some a, ha⟩ ⟨some b, hb⟩) :
    (G.induce {c : V | some c ∈ B}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  let S : Set V := {c : V | some c ∈ B}
  let rec go : ∀ {x y : B} (q : (G'.induce B).Walk x y) {a b : V} (ha : a ∈ S) (hb : b ∈ S),
      x.1 = some a → y.1 = some b → (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩
    | _, _, .nil, _, _, _, _, hxa, hyb => Option.some.inj (hxa.symm.trans hyb) ▸ .refl _
    | _, _, .cons (v := v) huv r, a, b, ha, hb, hxa, hyb => by
      rcases hv : v.1 with _ | c
      · cases r with | nil => exact absurd (hv.symm.trans hyb) (by simp) | @cons _ w _ hvw s =>
          rcases hw : w.1 with _ | c; · exact absurd hvw (by simp [hv, hw])
          · have hcB : c ∈ S := by dsimp [S]; rw [← hw]; exact w.2
            exact ((hnone (hv ▸ v.2) a c ha hcB (hxa ▸ hv ▸ huv) (hv ▸ hw ▸ hvw)).elim
              (fun h ↦ (show (G.induce S).Adj ⟨a, ha⟩ ⟨c, hcB⟩ from h).reachable)
              (fun h ↦ by subst h; exact .refl _)).trans (go s hcB hb hw hyb)
      · have hcB : c ∈ S := by dsimp [S]; rw [← hv]; exact v.2
        exact (show (G.induce S).Adj ⟨a, ha⟩ ⟨c, hcB⟩ from
          hmap a c (hxa ▸ hv ▸ huv)).reachable.trans (go r hcB hb hv hyb)
  exact go hr.some ha hb rfl rfl

private lemma isMinor_of_option_none_nbr_clique {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {G' : SimpleGraph (Option V)}
    (hmap : ∀ a b : V, G'.Adj (some a) (some b) → G.Adj a b)
    (hnone : ∀ a b : V, G'.Adj none (some a) → G'.Adj none (some b) → G.Adj a b ∨ a = b)
    {B : W → Set (Option V)} (hB : IsMinorModel H G' B) (hno_sing : ¬ ∃ w₀ : W, B w₀ = {none}) :
    SimpleGraph.IsMinor H G := by
  classical
  let B' : W → Set V := fun w ↦ {a : V | some a ∈ B w}
  have hB'_ne (w : W) : (B' w).Nonempty := by_contra fun hemp ↦ by
    simp only [Set.Nonempty, B', Set.mem_ofPred_eq, not_exists] at hemp
    obtain ⟨_ | a, hx⟩ := hB.nonempty w
    exacts [hno_sing ⟨w, Set.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun | none, _ => rfl | some b, hb => (hemp b hb).elim⟩⟩, hemp a hx]
  refine ⟨B', (isMinorModel_iff _ _ _).mpr ⟨hB'_ne, fun w ↦ ?_,
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ (hB.disjoint hne).notMem_of_mem_left h1 h2,
    fun {w₁ w₂} hadjH ↦ ?_⟩⟩
  · obtain ⟨a₀, ha₀⟩ := hB'_ne w
    exact connected_induce_of_reachable ⟨a₀, ha₀⟩ fun ⟨b, hb⟩ ↦ reachable_induce_bypass_none hmap
      (fun _ _ _ _ _ h1 h2 ↦ hnone _ _ h1.symm h2) ha₀ hb
      ((hB.connected w).preconnected ⟨some a₀, ha₀⟩ ⟨some b, hb⟩)
  · obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hadjH
    have hside {u₁ u₂ : W} (hne : u₁ ≠ u₂) {b : V} (hn : none ∈ B u₁) (hb : some b ∈ B u₂)
        (hnb : G'.Adj none (some b)) : ∃ a ∈ B' u₁, ∃ b' ∈ B' u₂, G.Adj a b' := by
      obtain ⟨a₀, ha₀⟩ := hB'_ne u₁
      let p := ((hB.connected u₁).preconnected ⟨none, hn⟩ ⟨some a₀, ha₀⟩).some
      have hs := p.adj_snd (Walk.not_nil_of_ne (by simp : (⟨none, hn⟩ : B u₁) ≠ ⟨some a₀, ha₀⟩))
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp
        (fun h ↦ hs.ne (Subtype.ext h.symm) : p.snd.1 ≠ none)
      have haB : a ∈ B' u₁ := by change some a ∈ B u₁; rw [← ha]; exact p.snd.2
      have hhs : G'.Adj none (some a) := by rw [← ha]; exact hs
      exact ⟨a, haB, b, hb, (hnone a b hhs hnb).resolve_right
        fun h ↦ (hB.disjoint hne).notMem_of_mem_left haB (h ▸ hb)⟩
    rcases x with _ | a <;> rcases y with _ | b
    exacts [absurd hadj (G'.loopless.irrefl none), hside hadjH.ne hx hy hadj,
      let ⟨b', hb', a', ha', hba⟩ := hside hadjH.ne.symm hy hx hadj.symm
      ⟨a', ha', b', hb', hba.symm⟩, ⟨a, hx, b, hy, hmap a b hadj⟩]

/-- Excluding $K_4$ after adding a `none` vertex adjacent to two clique-linked vertices. -/
lemma not_isMinor_k4_option_nbr_clique {V : Type*} {G : SimpleGraph V}
    {E' : SimpleGraph (Option V)} (hG : IsOuterplanar G)
    (hmap : ∀ a b : V, E'.Adj (some a) (some b) → G.Adj a b)
    (hnone : ∀ a b : V, E'.Adj none (some a) → E'.Adj none (some b) → G.Adj a b ∨ a = b)
    {u v : V} (hE : ∀ y, E'.Adj none y → y = some u ∨ y = some v) :
    ¬ SimpleGraph.IsMinor (completeGraph (Fin 4)) E' := fun ⟨_, hB⟩ ↦
  hG.1 (isMinor_of_option_none_nbr_clique hmap hnone hB fun ⟨w₀, hw₀⟩ ↦
    let ⟨_, _, _, h12, h13, h23, ha1, ha2, ha3⟩ := k4_three_neighbors w₀
    false_of_branch_singleton_three_nbrs hB h12 h13 h23 ha1 ha2 ha3 hw₀ hE)

/-- A $K_{2,3}$-minor in a one-vertex extension with at most two clique neighbors forces a
singleton `{none}` right branch. -/
lemma not_isMinor_k23_option_unless_inr_sing {V : Type*} {G : SimpleGraph V}
    {E' : SimpleGraph (Option V)} (hG : IsOuterplanar G)
    (hmap : ∀ a b : V, E'.Adj (some a) (some b) → G.Adj a b)
    (hnone : ∀ a b : V, E'.Adj none (some a) → E'.Adj none (some b) → G.Adj a b ∨ a = b)
    {u v : V} (hE : ∀ y, E'.Adj none y → y = some u ∨ y = some v)
    {B : Fin 2 ⊕ Fin 3 → Set (Option V)}
    (hB : IsMinorModel (completeBipartiteGraph (Fin 2) (Fin 3)) E' B)
    (hno : ∀ j₀ : Fin 3, B (.inr j₀) ≠ {none}) : False :=
  hG.2 (isMinor_of_option_none_nbr_clique hmap hnone hB fun
    | ⟨.inl i₀, hw₀⟩ => false_of_branch_singleton_three_nbrs hB (w₀ := .inl i₀) (w₁ := .inr 0)
        (w₂ := .inr 1) (w₃ := .inr 2) (by decide) (by decide) (by decide)
        (by simp) (by simp) (by simp) hw₀ hE
    | ⟨.inr j₀, hw₀⟩ => hno j₀ hw₀)

/-- Adding a vertex `none` of degree at most `1` preserves outerplanarity. -/
lemma isOuterplanar_option_of_subsingleton_neighbors {V : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph (Option V)} (hagree : ∀ a b : V, G'.Adj (some a) (some b) ↔ G.Adj a b)
    (hdeg : {a : V | G'.Adj none (some a)}.Subsingleton) (hG : IsOuterplanar G) :
    IsOuterplanar G' := by
  have noSing {W} {H : SimpleGraph W} (hH : ∀ w, ∃ w₁ w₂, w₁ ≠ w₂ ∧ H.Adj w w₁ ∧ H.Adj w w₂)
      {B : W → Set (Option V)} (hB : IsMinorModel H G' B) : ¬ ∃ w₀, B w₀ = {none} := by
    rintro ⟨w₀, hw₀⟩; obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hH w₀
    obtain ⟨_, hx₁, y₁, hy₁, h1⟩ := hB.exists_adj hw₁
    obtain ⟨_, hx₂, y₂, hy₂, h2⟩ := hB.exists_adj hw₂
    rw [hw₀, Set.mem_singleton_iff] at hx₁ hx₂; subst hx₁ hx₂
    rcases y₁ with _ | a₁; · exact G'.loopless.irrefl none h1
    rcases y₂ with _ | a₂; · exact G'.loopless.irrefl none h2
    exact (hB.disjoint hne).notMem_of_mem_left hy₁ (hdeg h1 h2 ▸ hy₂)
  exact ⟨fun ⟨_, hB⟩ ↦ hG.1 (isMinor_of_option_none_nbr_clique (fun a b h ↦ (hagree a b).mp h)
      (fun _ _ h1 h2 ↦ .inr (hdeg h1 h2)) hB (noSing (fun w ↦
        let ⟨w₁, w₂, _, h12, _, _, ha1, ha2, _⟩ := k4_three_neighbors w; ⟨w₁, w₂, h12, ha1, ha2⟩)
        hB)),
    fun ⟨_, hB⟩ ↦ hG.2 (isMinor_of_option_none_nbr_clique (fun a b h ↦ (hagree a b).mp h)
      (fun _ _ h1 h2 ↦ .inr (hdeg h1 h2)) hB (noSing (fun
        | .inl _ => ⟨.inr 0, .inr 1, by simp⟩ | .inr _ => ⟨.inl 0, .inl 1, by simp⟩) hB))⟩

end Outerplanar

section ExpansionAndOP

/-- The *expansion* of a `(1, 1)`-bilabelled graph `F` is the simple graph on `Option F.Vertex`
obtained from `F.toSimpleGraph` by adding a fresh vertex `none` adjacent to `some (F.inLabel 0)`
and `some (F.outLabel 0)`. -/
@[expose] def expansion (F : BilabelledGraph 1 1) : SimpleGraph (Option F.Vertex) where
  Adj | some a, some b => F.toSimpleGraph.Adj a b
      | none, some a => a = F.inLabel 0 ∨ a = F.outLabel 0
      | some a, none => a = F.inLabel 0 ∨ a = F.outLabel 0 | none, none => False
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | a) h <;> first | exact h | exact F.toSimpleGraph.loopless.irrefl a h⟩

@[simp] lemma expansion_adj_some {F : BilabelledGraph 1 1} {a b : F.Vertex} :
    (expansion F).Adj (some a) (some b) ↔ F.toSimpleGraph.Adj a b := Iff.rfl
@[simp] lemma expansion_adj_none_some {F : BilabelledGraph 1 1} {a : F.Vertex} :
    (expansion F).Adj none (some a) ↔ a = F.inLabel 0 ∨ a = F.outLabel 0 := Iff.rfl
@[simp] lemma expansion_adj_some_none {F : BilabelledGraph 1 1} {a : F.Vertex} :
    (expansion F).Adj (some a) none ↔ a = F.inLabel 0 ∨ a = F.outLabel 0 := Iff.rfl
lemma expansion_adj_none_none {F : BilabelledGraph 1 1} :
    (expansion F).Adj none none ↔ False := Iff.rfl

/-- The class $\mathcal{OP}$ (`InOP F`) of `(1, 1)`-bilabelled graphs whose expansion is
outerplanar (`def:op`). -/
@[expose] def InOP (F : BilabelledGraph 1 1) : Prop := IsOuterplanar (expansion F)
/-- Definitional expansion of `InOP`. -/
lemma inOP_def (F : BilabelledGraph 1 1) : InOP F = IsOuterplanar (expansion F) := rfl
@[simp, grind =]
lemma inOP_iff {F : BilabelledGraph 1 1} : InOP F ↔ IsOuterplanar (expansion F) := Iff.rfl

private def expansionIsoOfSimple {F₁ F₂ : BilabelledGraph 1 1} (e : F₁.Vertex ≃ F₂.Vertex)
    (hadj : ∀ a b : F₁.Vertex, F₂.toSimpleGraph.Adj (e a) (e b) ↔ F₁.toSimpleGraph.Adj a b)
    (hlab : ∀ a : F₁.Vertex,
      (e a = F₂.inLabel 0 ∨ e a = F₂.outLabel 0) ↔ (a = F₁.inLabel 0 ∨ a = F₁.outLabel 0)) :
    expansion F₁ ≃g expansion F₂ where
  toEquiv := Equiv.optionCongr e
  map_rel_iff' := @fun x y ↦ match x, y with
    | none, none => Iff.rfl | none, some b => hlab b
    | some a, none => hlab a | some a, some b => hadj a b

/-- Membership in $\mathcal{OP}$ is invariant under bilabelled graph isomorphism. -/
lemma InOP.iso {F F' : BilabelledGraph 1 1} (e : F.Iso F') (hF : InOP F) : InOP F' :=
  (Iso.isOuterplanar_iff (expansionIsoOfSimple e.toEquiv (fun _ _ ↦ by
      simp [BilabelledGraph.toSimpleGraph_adj, e.toEquiv.injective.eq_iff, e.map_adj_iff'])
    (fun _ ↦ by rw [← e.map_inLabel' 0, ← e.map_outLabel' 0, e.toEquiv.injective.eq_iff,
      e.toEquiv.injective.eq_iff]))).mp hF

/-- Every graph `F ∈ OP` has outerplanar underlying simple graph `F.toSimpleGraph`. -/
lemma InOP.toSimpleGraph_isOuterplanar {F : BilabelledGraph 1 1} (hF : InOP F) :
    IsOuterplanar F.toSimpleGraph :=
  hF.of_isMinor
    (SimpleGraph.IsMinor.of_injective_of_adj (@Option.some_injective F.Vertex) fun _ _ h ↦ h)

/-- Lemma `lem:closure` (1): $\mathcal{OP}$ is closed under swapping labels. -/
lemma InOP.swap {F : BilabelledGraph 1 1} (hF : InOP F) : InOP F.swap :=
  (Iso.isOuterplanar_iff (expansionIsoOfSimple (F₁ := F) (F₂ := F.swap) (Equiv.refl _)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ or_comm))).mp hF

/-- $\mathcal{OP}$ is closed under label permutations in $\mathfrak{S}_2$. -/
lemma InOP.permAct (σ : Equiv.Perm (Fin (2 * 1))) {F : BilabelledGraph 1 1} (hF : InOP F) :
    InOP (F.permAct σ) := by
  have h01 (k : Fin 2) : k = joinFin 1 (.inl 0) ∨ k = joinFin 1 (.inr 0) := by
    fin_cases k <;> [left; right] <;> decide
  have hσne := σ.injective.ne (by decide : joinFin 1 (.inl 0) ≠ joinFin 1 (.inr 0))
  refine (Iso.isOuterplanar_iff (expansionIsoOfSimple (F₁ := F) (F₂ := F.permAct σ)
    (Equiv.refl _) (fun _ _ ↦ Iff.rfl) fun x ↦ ?_)).mp hF
  change (x = concatTuple F.inLabel F.outLabel (σ (joinFin 1 (.inl 0))) ∨
    x = concatTuple F.inLabel F.outLabel (σ (joinFin 1 (.inr 0)))) ↔
      (x = F.inLabel 0 ∨ x = F.outLabel 0)
  rcases h01 (σ (joinFin 1 (.inl 0))) with h1 | h1 <;>
    rcases h01 (σ (joinFin 1 (.inr 0))) with h2 | h2
  · exact absurd (h1.trans h2.symm) hσne
  · rw [h1, h2, concatTuple_inl, concatTuple_inr]
  · rw [h1, h2, concatTuple_inl, concatTuple_inr, or_comm]
  · exact absurd (h1.trans h2.symm) hσne

/-- If both labels of `F` coincide and `F.toSimpleGraph` is outerplanar, then `F ∈ OP`. -/
lemma inOP_of_inLabel_eq_outLabel {F : BilabelledGraph 1 1}
    (heq : F.inLabel 0 = F.outLabel 0) (hG : IsOuterplanar F.toSimpleGraph) : InOP F :=
  isOuterplanar_option_of_subsingleton_neighbors (fun _ _ ↦ Iff.rfl)
    (fun _ ha _ hb ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [heq]) hG

/-- Every `(1, 1)`-bilabelled graph on at most `2` vertices belongs to $\mathcal{OP}$. -/
lemma inOP_of_card_le_two {F : BilabelledGraph 1 1} (hcard : Nat.card F.Vertex ≤ 2) : InOP F := by
  let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex; rw [Nat.card_eq_fintype_card] at hcard
  exact isOuterplanar_of_card_le_three (expansion F) (by simpa [Fintype.card_option] using by omega)

/-- Every vertex of an atomic `(1, 1)`-bilabelled graph equals `inLabel 0` or `outLabel 0`. -/
lemma isAtomic_eq_in_or_out {A : BilabelledGraph 1 1} (hA : IsAtomic A) (x : A.Vertex) :
    x = A.inLabel 0 ∨ x = A.outLabel 0 :=
  (hA x).imp (fun ⟨i, hi⟩ ↦ (Subsingleton.elim i 0 ▸ hi).symm)
    (fun ⟨j, hj⟩ ↦ (Subsingleton.elim j 0 ▸ hj).symm)

/-- Every atomic `(1, 1)`-bilabelled graph belongs to $\mathcal{OP}$. -/
lemma inOP_atomic {F : BilabelledGraph 1 1} (hA : IsAtomic F) : InOP F := by
  classical
  let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex
  refine inOP_of_card_le_two ?_; rw [Nat.card_eq_fintype_card]
  exact (Finset.card_le_card (s := Finset.univ) (t := {F.inLabel 0, F.outLabel 0}) fun x _ ↦ by
    simpa using isAtomic_eq_in_or_out hA x).trans Finset.card_le_two

end ExpansionAndOP

section ClosureUnderLasserre

private lemma joinFin_one_inl : joinFin 1 (.inl 0) = 0 := by decide
private lemma joinFin_one_inr : joinFin 1 (.inr 0) = 1 := by decide

private lemma isOuterplanar_of_glue_labels {F G : BilabelledGraph 1 1} (hG : InOP G)
    (hlab : F.inLabel 0 = F.outLabel 0)
    (eqv : F.Vertex ≃ Quotient (edgeSetoid s(G.inLabel 0, G.outLabel 0)))
    (π : G.Vertex → F.Vertex) (_hπ_uv : π (G.inLabel 0) = π (G.outLabel 0))
    (heqv : ∀ x : G.Vertex, eqv (π x) = contractProj s(G.inLabel 0, G.outLabel 0) x)
    (hadj : ∀ c₁ c₂ : F.Vertex, F.toSimpleGraph.Adj c₁ c₂ →
      ∃ x y : G.Vertex, π x = c₁ ∧ π y = c₂ ∧ G.graph.adj x y) : InOP F := by
  classical
  apply inOP_of_inLabel_eq_outLabel hlab; refine hG.of_isMinor ?_
  let u₀ := G.inLabel 0; let toF : Option G.Vertex → F.Vertex | none => π u₀ | some x => π x
  refine ⟨fun c ↦ {z | toF z = c}, (isMinorModel_iff _ _ _).mpr ⟨fun c ↦
    let ⟨x, hx⟩ := contract_proj_surj eqv heqv c; ⟨some x, hx⟩, fun c ↦ ?_,
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2), fun c₁ c₂ hF ↦ ?_⟩⟩
  · by_cases hc : c = π u₀
    · subst hc; refine connected_induce_of_reachable ⟨none, rfl⟩ fun ⟨z, hx⟩ ↦ ?_
      rcases z with _ | x; · exact .refl _
      rcases contractProj_eq_iff.mp ((heqv x).symm.trans ((congrArg eqv hx).trans (heqv u₀)))
        with rfl | hp
      · exact Adj.reachable (by simp [u₀])
      · rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Adj.reachable (by simp [u₀])
    · obtain ⟨x₀, rfl⟩ := contract_proj_surj eqv heqv c
      refine connected_induce_of_reachable ⟨some x₀, rfl⟩ fun ⟨z, ha⟩ ↦ ?_
      rcases z with _ | a; · exact absurd ha.symm hc
      change π a = π x₀ at ha
      obtain rfl := contract_proj_inj_of_ne eqv heqv
        (fun h ↦ hc (ha.symm.trans (congrArg π h))) (fun h ↦ hc (congrArg π h)) ha
      exact .refl _
  · obtain ⟨x, y, hx, hy, hxy⟩ := hadj c₁ c₂ hF
    exact ⟨some x, hx, some y, hy, ⟨fun h ↦ hF.ne (hx.symm.trans ((congrArg π h).trans hy)), hxy⟩⟩

/-- Lemma `lem:closure` (2a): $\mathcal{OP}$ is closed under parallel composition with
$\boldsymbol{I}^{1,2}$. -/
lemma InOP.parallel_atomicI {F : BilabelledGraph 1 1} (hF : InOP F) :
    InOP ((atomicI 1 0 1).parallel F) := by
  let I₀ := atomicI 1 0 1
  let π : F.Vertex → (I₀.parallel F).Vertex := fun x ↦ Quotient.mk (parallelSetoid I₀ F) (.inr x)
  obtain ⟨eqv, hπ_uv, heqv, hπ_in, hπ_out⟩ := parallel_atomicI_glue_data F 0 1
  have h0 : labelAt F 0 = F.inLabel 0 :=
    (congrArg (labelAt F) joinFin_one_inl.symm).trans (concatTuple_inl F.inLabel F.outLabel 0)
  have h1 : labelAt F 1 = F.outLabel 0 :=
    (congrArg (labelAt F) joinFin_one_inr.symm).trans (concatTuple_inr F.inLabel F.outLabel 0)
  revert eqv hπ_uv heqv; rw [h0, h1]; intro eqv hπ_uv heqv
  exact isOuterplanar_of_glue_labels hF (by rw [hπ_in 0, hπ_out 0]; exact hπ_uv)
    eqv π hπ_uv heqv fun c₁ c₂ h ↦ (parallel_atomicI_adj_rep F 0 1 c₁ c₂).mp h.2

private lemma atomicA_in_ne_out : (atomicA 1 0 1).inLabel 0 ≠ (atomicA 1 0 1).outLabel 0 :=
  (joinFin 1).injective.ne (by simp)

/-- Vertex equivalence collapsing `A.parallel F` onto `F` for atomic `A` with distinct
labels. -/
@[expose] noncomputable def parallel_atomicA_equiv (A F : BilabelledGraph 1 1) (hA : IsAtomic A)
    (hne : A.inLabel 0 ≠ A.outLabel 0) : (A.parallel F).Vertex ≃ F.Vertex := by
  classical
  let φ : A.Vertex ⊕ F.Vertex → F.Vertex
    | .inl x => if x = A.inLabel 0 then F.inLabel 0 else F.outLabel 0 | .inr y => y
  have hφ := parallel_lift_eq φ (fun i ↦ by obtain rfl := Subsingleton.elim i 0; simp [φ])
    (fun j ↦ by obtain rfl := Subsingleton.elim j 0; simp [φ, hne.symm])
  refine ⟨Quotient.lift φ hφ, fun y ↦ Quotient.mk _ (.inr y), fun q ↦ ?_, fun _ ↦ rfl⟩
  refine Quotient.inductionOn q fun | .inl x => ?_ | .inr _ => rfl
  rcases isAtomic_eq_in_or_out hA x with rfl | rfl
  · simp only [Quotient.lift_mk, φ, ↓reduceIte]; exact (pSoundIn A F 0).symm
  · simp only [Quotient.lift_mk, φ, hne.symm, ↓reduceIte]; exact (pSoundOut A F 0).symm

/-- Label preservation under `parallel_atomicA_equiv`. -/
lemma parallel_atomicA_labels (A F : BilabelledGraph 1 1) (hA : IsAtomic A)
    (hne : A.inLabel 0 ≠ A.outLabel 0) : let e := parallel_atomicA_equiv A F hA hne
    e ((A.parallel F).inLabel 0) = F.inLabel 0 ∧ e ((A.parallel F).outLabel 0) = F.outLabel 0 :=
  let e := parallel_atomicA_equiv A F hA hne
  ⟨by change e (Quotient.mk _ (.inl (A.inLabel 0))) = _; rw [pSoundIn]; exact e.apply_symm_apply _,
   by
     change e (Quotient.mk _ (.inl (A.outLabel 0))) = _
     rw [pSoundOut]; exact e.apply_symm_apply _⟩

/-- Adjacency characterization for `A.parallel F` under `parallel_atomicA_equiv`. -/
lemma parallel_atomicA_toSimpleGraph_adj_iff (A F : BilabelledGraph 1 1) (hA : IsAtomic A)
    (hne : A.inLabel 0 ≠ A.outLabel 0) (x y : F.Vertex) :
    let e := (parallel_atomicA_equiv A F hA hne).symm
    (A.parallel F).toSimpleGraph.Adj (e x) (e y) ↔ F.toSimpleGraph.Adj x y ∨
      (x ≠ y ∧ A.graph.adj (A.inLabel 0) (A.outLabel 0) ∧
        ((x = F.inLabel 0 ∧ y = F.outLabel 0) ∨ (x = F.outLabel 0 ∧ y = F.inLabel 0))) := by
  intro e; let a₀ := A.inLabel 0; let a₁ := A.outLabel 0
  have he_in : Quotient.mk (parallelSetoid A F) (.inl a₀) = e (F.inLabel 0) := pSoundIn A F 0
  have he_out : Quotient.mk (parallelSetoid A F) (.inl a₁) = e (F.outLabel 0) := pSoundOut A F 0
  constructor
  · rintro ⟨hxy, _, _, ha, hb, ⟨u, v, rfl, rfl, huv⟩ | ⟨_, _, rfl, rfl, huv⟩⟩
    · rcases isAtomic_eq_in_or_out hA u with rfl | rfl <;>
        rcases isAtomic_eq_in_or_out hA v with rfl | rfl
      exacts [absurd (ha.symm.trans hb) hxy,
        .inr ⟨fun h ↦ hxy (congrArg e h), huv,
          .inl ⟨e.injective (ha.symm.trans he_in), e.injective (hb.symm.trans he_out)⟩⟩,
        .inr ⟨fun h ↦ hxy (congrArg e h), A.graph.symm huv,
          .inr ⟨e.injective (ha.symm.trans he_out), e.injective (hb.symm.trans he_in)⟩⟩,
        absurd (ha.symm.trans hb) hxy]
    · exact .inl ⟨fun h ↦ hxy (congrArg e h), (e.injective ha.symm) ▸ (e.injective hb.symm) ▸ huv⟩
  · rintro (hF | ⟨hne_xy, hAadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    exacts [⟨e.injective.ne hF.ne, .inr x, .inr y, rfl, rfl, .inr ⟨x, y, rfl, rfl, hF.2⟩⟩,
      ⟨e.injective.ne hne_xy, .inl a₀, .inl a₁, he_in, he_out, .inl ⟨a₀, a₁, rfl, rfl, hAadj⟩⟩,
      ⟨e.injective.ne hne_xy, .inl a₁, .inl a₀, he_out, he_in,
        .inl ⟨a₁, a₀, rfl, rfl, A.graph.symm hAadj⟩⟩]

private def addEdgeGraph {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ s(a, b) = s(u, v))
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ .inl h.symm)
    fun ⟨n, s⟩ ↦ .inr ⟨n.symm, Sym2.eq_swap.trans s⟩⟩
  loopless := ⟨fun a h ↦ h.elim (G.loopless.irrefl a) (·.1 rfl)⟩

private noncomputable def parallel_atomicA_expansion_iso {A F : BilabelledGraph 1 1}
    (hA : IsAtomic A) (hne : A.inLabel 0 ≠ A.outLabel 0)
    (hA_adj : A.graph.adj (A.inLabel 0) (A.outLabel 0)) :
    expansion (A.parallel F) ≃g
      addEdgeGraph (expansion F) (some (F.inLabel 0)) (some (F.outLabel 0)) := by
  let eqv := parallel_atomicA_equiv A F hA hne
  obtain ⟨hin, hout⟩ := parallel_atomicA_labels A F hA hne
  have hlab (a : (A.parallel F).Vertex) : (eqv a = F.inLabel 0 ∨ eqv a = F.outLabel 0) ↔
      (a = (A.parallel F).inLabel 0 ∨ a = (A.parallel F).outLabel 0) := by
    dsimp only [eqv]; rw [← hin, ← hout, (parallel_atomicA_equiv A F hA hne).injective.eq_iff,
      (parallel_atomicA_equiv A F hA hne).injective.eq_iff]
  refine ⟨Equiv.optionCongr eqv, ?_⟩; rintro (_ | a) (_ | b)
  · simp [addEdgeGraph]
  · simpa [addEdgeGraph, Sym2.eq_iff] using hlab b
  · simpa [addEdgeGraph, Sym2.eq_iff] using hlab a
  · have hiff := parallel_atomicA_toSimpleGraph_adj_iff A F hA hne (eqv a) (eqv b)
    change (A.parallel F).toSimpleGraph.Adj (eqv.symm (eqv a)) (eqv.symm (eqv b)) ↔ _ at hiff
    rw [eqv.symm_apply_apply, eqv.symm_apply_apply] at hiff
    simpa [addEdgeGraph, Sym2.eq_iff, hA_adj] using hiff.symm

private lemma parallel_atomicA_addEdge_isMinor (F : BilabelledGraph 1 1) :
    SimpleGraph.IsMinor (addEdgeGraph F.toSimpleGraph (F.inLabel 0) (F.outLabel 0))
      (expansion F) := by
  classical
  let toF : Option F.Vertex → F.Vertex | none => F.inLabel 0 | some a => a
  refine ⟨fun a ↦ {z | toF z = a}, (isMinorModel_iff _ _ _).mpr ⟨fun a ↦ ⟨some a, rfl⟩, fun a ↦ ?_,
    fun _ _ hab ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hab (h1.symm.trans h2), fun a b h ↦ ?_⟩⟩
  · refine connected_induce_of_reachable ⟨some a, rfl⟩ fun ⟨z, hb⟩ ↦ ?_
    rcases z with _ | b; · exact Adj.reachable (.inl (by rw [← hb]))
    obtain rfl : b = a := hb; exact .refl _
  · rcases h with hF | ⟨_, hs⟩; · exact ⟨some a, rfl, some b, rfl, hF⟩
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨none, rfl, some (F.outLabel 0), rfl, by simp⟩,
      ⟨some (F.outLabel 0), rfl, none, rfl, by simp⟩]

/-- Lemma `lem:closure` (2b): $\mathcal{OP}$ is closed under parallel composition with
$\boldsymbol{A}^{1,2}$. -/
lemma InOP.parallel_atomicA {F : BilabelledGraph 1 1} (hF : InOP F) :
    InOP ((atomicA 1 0 1).parallel F) := by
  classical
  let u := F.inLabel 0; let v := F.outLabel 0
  rw [inOP_iff, Iso.isOuterplanar_iff (parallel_atomicA_expansion_iso (F := F)
    (isAtomic_atomicA 1 0 1) atomicA_in_ne_out (.inl ⟨rfl, rfl⟩))]
  change IsOuterplanar (addEdgeGraph (expansion F) (some u) (some v))
  by_cases huv : u = v
  · exact hF.of_isMinor (SimpleGraph.IsMinor.of_le fun _ _ h ↦ h.elim id fun ⟨hne, hs⟩ ↦
      absurd (by rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huv]) hne)
  · let G0 := addEdgeGraph F.toSimpleGraph u v
    let E' := addEdgeGraph (expansion F) (some u) (some v)
    have hG0_op : IsOuterplanar G0 := hF.of_isMinor (parallel_atomicA_addEdge_isMinor F)
    have hE'_none : ∀ y : Option F.Vertex, E'.Adj none y → y = some u ∨ y = some v := by
      rintro (_ | a) (h | ⟨_, hs⟩); exacts [h.elim, by simp at hs,
        h.imp (congrArg some) (congrArg some), by simp at hs]
    have hnone_eq (a b : F.Vertex) (ha : E'.Adj none (some a)) (hb : E'.Adj none (some b)) :
        G0.Adj a b ∨ a = b := by
      rcases hE'_none _ ha with h1 | h1 <;> rcases hE'_none _ hb with h2 | h2 <;>
        obtain rfl := Option.some.inj h1 <;> obtain rfl := Option.some.inj h2
      exacts [.inr rfl, .inl (.inr ⟨huv, rfl⟩), .inl (.inr ⟨Ne.symm huv, Sym2.eq_swap⟩), .inr rfl]
    have hE'_map (a b : F.Vertex) (h : E'.Adj (some a) (some b)) : G0.Adj a b := by
      simpa [E', G0, addEdgeGraph] using h
    refine ⟨not_isMinor_k4_option_nbr_clique hG0_op hE'_map hnone_eq hE'_none, fun ⟨B, hB⟩ ↦ ?_⟩
    by_cases hsing : ∃ j₀ : Fin 3, B (.inr j₀) = {none}
    · obtain ⟨j₀, hj₀⟩ := hsing; have huv_inl := k23_none_inr_branches hE'_none hB hj₀
      have hdisj01 := hB.disjoint (by decide : (.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inl 1)
      have hno_uv_inr (j : Fin 3) : some u ∉ B (.inr j) ∧ some v ∉ B (.inr j) :=
        have d (i : Fin 2) : Disjoint (B (.inr j)) (B (.inl i)) := hB.disjoint (by simp)
        huv_inl.elim (fun ⟨h0, h1⟩ ↦ ⟨(d 0).notMem_of_mem_right h0, (d 1).notMem_of_mem_right h1⟩)
          (fun ⟨h0, h1⟩ ↦ ⟨(d 1).notMem_of_mem_right h1, (d 0).notMem_of_mem_right h0⟩)
      have hno_both : ∀ w, ¬ (some u ∈ B w ∧ some v ∈ B w) := by
        rintro (i | j) ⟨huw, hvw⟩
        · fin_cases i <;> rcases huv_inl with ⟨h0, h1⟩ | ⟨h0, h1⟩
          exacts [hdisj01.notMem_of_mem_left hvw h1, hdisj01.notMem_of_mem_left huw h1,
            hdisj01.notMem_of_mem_left h0 huw, hdisj01.notMem_of_mem_left h0 hvw]
        · exact (hno_uv_inr j).1 huw
      let f (w) : E'.induce (B w) →g (expansion F).induce (B w) := ⟨id, fun {a b} h ↦
        h.elim id fun ⟨_, hp⟩ ↦ (Sym2.eq_iff.mp hp).elim
          (fun ⟨hu, hv⟩ ↦ absurd ⟨hu ▸ a.2, hv ▸ b.2⟩ (hno_both w))
          (fun ⟨hv, hu⟩ ↦ absurd ⟨hu ▸ b.2, hv ▸ a.2⟩ (hno_both w))⟩
      apply hF.2; refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨hB.nonempty,
        fun w ↦ (hB.connected w).map (f w) fun y ↦ ⟨y, rfl⟩, fun _ _ ↦ hB.disjoint,
        fun {w₁ w₂} hadjK ↦ ?_⟩⟩
      obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hadjK
      rcases hadj with hExy | ⟨_, hp⟩; · exact ⟨x, hx, y, hy, hExy⟩
      have hinr {j : Fin 3} {a b : Option F.Vertex} (ha : a ∈ B (.inr j))
          (hsp : s(a, b) = s(some u, some v)) : False := (Sym2.eq_iff.mp hsp).elim
        (fun ⟨h, _⟩ ↦ (hno_uv_inr j).1 (h ▸ ha)) (fun ⟨h, _⟩ ↦ (hno_uv_inr j).2 (h ▸ ha))
      rcases w₁ with _ | _ <;> rcases w₂ with _ | _
      exacts [by simp at hadjK, absurd (Sym2.eq_swap.trans hp) (hinr hy),
        absurd hp (hinr hx), by simp at hadjK]
    · exact not_isMinor_k23_option_unless_inr_sing hG0_op hE'_map hnone_eq hE'_none hB
        fun j₀ h ↦ hsing ⟨j₀, h⟩

private noncomputable def seriesLeftOpt (F₁ F₂ : BilabelledGraph 1 1) :
    (F₁.series F₂).Vertex → Option F₁.Vertex := by
  classical
  exact Quotient.lift
    (fun | .inl x => some x | .inr y => if y = F₂.inLabel 0 then some (F₁.outLabel 0) else none)
    (series_lift_eq _ fun i ↦ by obtain rfl := Subsingleton.elim i 0; simp)

private lemma series_mk_inl_inj {F₁ F₂ : BilabelledGraph 1 1} {a b : F₁.Vertex} :
    Quotient.mk (seriesSetoid F₁ F₂) (.inl a) = Quotient.mk (seriesSetoid F₁ F₂) (.inl b) ↔
      a = b := ⟨fun h ↦ Option.some.inj (congrArg (seriesLeftOpt F₁ F₂) h), fun h ↦ by rw [h]⟩

private lemma series_mk_inl_eq_inr_iff {F₁ F₂ : BilabelledGraph 1 1}
    {a : F₁.Vertex} {b : F₂.Vertex} :
    Quotient.mk (seriesSetoid F₁ F₂) (.inl a) = Quotient.mk (seriesSetoid F₁ F₂) (.inr b) ↔
      a = F₁.outLabel 0 ∧ b = F₂.inLabel 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ sSound F₁ F₂ 0⟩
  have hv := congrArg (seriesLeftOpt F₁ F₂) h; dsimp [seriesLeftOpt] at hv
  split_ifs at hv with hb; exact ⟨Option.some.inj hv, hb⟩

private lemma series_inl_adj_iff (F₁ F₂ : BilabelledGraph 1 1) {x y : F₁.Vertex} :
    (expansion (F₁.series F₂)).Adj (some (Quotient.mk (seriesSetoid F₁ F₂) (.inl x)))
      (some (Quotient.mk (seriesSetoid F₁ F₂) (.inl y))) ↔
        (expansion F₁).Adj (some x) (some y) := by
  refine ⟨fun ⟨hne, _, _, hp, hq, hbr⟩ ↦ ?_, fun ⟨hne, huv⟩ ↦
    ⟨fun h ↦ hne (series_mk_inl_inj.mp h), .inl x, .inl y, rfl, rfl, .inl ⟨x, y, rfl, rfl, huv⟩⟩⟩
  rcases hbr with ⟨_, _, rfl, rfl, huv⟩ | ⟨_, _, rfl, rfl, _⟩
  · exact ⟨fun h ↦ hne (congrArg (fun z ↦ Quotient.mk (seriesSetoid F₁ F₂) (.inl z)) h),
      (series_mk_inl_inj.mp hp.symm) ▸ (series_mk_inl_inj.mp hq.symm) ▸ huv⟩
  · exact absurd ((series_mk_inl_eq_inr_iff.mp hp.symm).1.trans
      (series_mk_inl_eq_inr_iff.mp hq.symm).1.symm) fun h ↦
        hne (congrArg (fun z ↦ Quotient.mk (seriesSetoid F₁ F₂) (.inl z)) h)

private def seriesGlue (F₁ F₂ : BilabelledGraph 1 1) : (F₁.series F₂).Vertex :=
  Quotient.mk (seriesSetoid F₁ F₂) (.inl (F₁.outLabel 0))
private def seriesSep (F₁ F₂ : BilabelledGraph 1 1) : Set (Option (F₁.series F₂).Vertex) :=
  {none, some (seriesGlue F₁ F₂)}
private def seriesLeft (F₁ F₂ : BilabelledGraph 1 1) : Set (Option (F₁.series F₂).Vertex) :=
  {z | ∃ a : F₁.Vertex, a ≠ F₁.outLabel 0 ∧ z = some (Quotient.mk (seriesSetoid F₁ F₂) (.inl a))}
private def seriesRight (F₁ F₂ : BilabelledGraph 1 1) : Set (Option (F₁.series F₂).Vertex) :=
  {z | ∃ b : F₂.Vertex, b ≠ F₂.inLabel 0 ∧ z = some (Quotient.mk (seriesSetoid F₁ F₂) (.inr b))}

private lemma mem_series_tripartition {F₁ F₂ : BilabelledGraph 1 1}
    (z : Option (F₁.series F₂).Vertex) :
    z ∈ seriesSep F₁ F₂ ∨ z ∈ seriesLeft F₁ F₂ ∨ z ∈ seriesRight F₁ F₂ := by
  rcases z with _ | q; · exact .inl (.inl rfl)
  obtain ⟨a | b, rfl⟩ := Quotient.exists_rep q
  · by_cases ha : a = F₁.outLabel 0
    exacts [ha ▸ .inl (.inr rfl), .inr (.inl ⟨a, ha, rfl⟩)]
  · by_cases hb : b = F₂.inLabel 0
    exacts [hb ▸ .inl (.inr (congrArg some (sSound F₁ F₂ 0).symm)), .inr (.inr ⟨b, hb, rfl⟩)]

private lemma seriesLeft_disjoint_seriesSep (F₁ F₂ : BilabelledGraph 1 1) :
    Disjoint (seriesLeft F₁ F₂) (seriesSep F₁ F₂) := Set.disjoint_left.mpr fun
  | _, ⟨_, _, rfl⟩, .inl h => by cases h
  | _, ⟨_, ha, rfl⟩, .inr h => ha (series_mk_inl_inj.mp (Option.some.inj h))

private lemma seriesLeft_disjoint_seriesRight (F₁ F₂ : BilabelledGraph 1 1) :
    Disjoint (seriesLeft F₁ F₂) (seriesRight F₁ F₂) := Set.disjoint_left.mpr fun
  | _, ⟨_, ha, rfl⟩, ⟨_, _, h⟩ => ha (series_mk_inl_eq_inr_iff.mp (Option.some.inj h)).1

private lemma not_adj_seriesLeft_seriesRight (F₁ F₂ : BilabelledGraph 1 1)
    {z₁ z₂ : Option (F₁.series F₂).Vertex} (h₁ : z₁ ∈ seriesLeft F₁ F₂)
    (h₂ : z₂ ∈ seriesRight F₁ F₂) : ¬ (expansion (F₁.series F₂)).Adj z₁ z₂ := by
  rcases h₁ with ⟨_, ha, rfl⟩; rcases h₂ with ⟨_, hb, rfl⟩
  rintro ⟨_, _, _, hp, hq, ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩⟩
  exacts [hb (series_mk_inl_eq_inr_iff.mp hq).2, ha (series_mk_inl_eq_inr_iff.mp hp.symm).1]

private lemma series_branch_dichotomy {W : Type*} {H : SimpleGraph W}
    {F₁ F₂ : BilabelledGraph 1 1} {B : W → Set (Option (F₁.series F₂).Vertex)}
    (hB : IsMinorModel H (expansion (F₁.series F₂)) B) {w : W}
    (hdisj : Disjoint (B w) (seriesSep F₁ F₂)) :
    B w ⊆ seriesLeft F₁ F₂ ∨ B w ⊆ seriesRight F₁ F₂ := by
  obtain ⟨z₀, hz₀⟩ := hB.nonempty w
  have hmem z (hz : z ∈ B w) : z ∈ seriesLeft F₁ F₂ ∨ z ∈ seriesRight F₁ F₂ :=
    (mem_series_tripartition z).resolve_left fun hsep ↦ hdisj.notMem_of_mem_left hz hsep
  have hreach {z₁ z₂ : B w} (p : ((expansion (F₁.series F₂)).induce (B w)).Walk z₁ z₂) :
      (z₁.1 ∈ seriesLeft F₁ F₂ → z₂.1 ∈ seriesLeft F₁ F₂) ∧
      (z₁.1 ∈ seriesRight F₁ F₂ → z₂.1 ∈ seriesRight F₁ F₂) := by
    induction p with | nil => exact ⟨id, id⟩ | @cons _ b _ hab _ ih =>
      have hb := hmem b.1 b.2
      exact ⟨fun ha ↦ ih.1 (hb.resolve_right fun hR ↦
          not_adj_seriesLeft_seriesRight F₁ F₂ ha hR hab),
        fun ha ↦ ih.2 (hb.resolve_left fun hL ↦
          not_adj_seriesLeft_seriesRight F₁ F₂ hL ha hab.symm)⟩
  rcases hmem z₀ hz₀ with hz₀L | hz₀R
  · exact .inl fun z hz ↦ (hreach ((hB.connected w).preconnected ⟨z₀, hz₀⟩ ⟨z, hz⟩).some).1 hz₀L
  · exact .inr fun z hz ↦ (hreach ((hB.connected w).preconnected ⟨z₀, hz₀⟩ ⟨z, hz⟩).some).2 hz₀R

private def seriesIn (F₁ F₂ : BilabelledGraph 1 1) :
    Option F₁.Vertex → Option (F₁.series F₂).Vertex
  | none => none | some u => some (Quotient.mk (seriesSetoid F₁ F₂) (.inl u))

private noncomputable def seriesToLeft (F₁ F₂ : BilabelledGraph 1 1) :
    Option (F₁.series F₂).Vertex → Option F₁.Vertex
  | none => none | some q => seriesLeftOpt F₁ F₂ q

private lemma seriesToLeft_seriesIn (F₁ F₂ : BilabelledGraph 1 1) (x : Option F₁.Vertex) :
    seriesToLeft F₁ F₂ (seriesIn F₁ F₂ x) = x := by cases x <;> rfl

private lemma seriesIn_mem_S₁ {F₁ F₂ : BilabelledGraph 1 1} (x : Option F₁.Vertex) :
    seriesIn F₁ F₂ x ∈ seriesLeft F₁ F₂ ∪ seriesSep F₁ F₂ := by
  classical
  rcases x with _ | a; · exact .inr (.inl rfl)
  by_cases ha : a = F₁.outLabel 0
  exacts [.inr (.inr (ha ▸ rfl)), .inl ⟨a, ha, rfl⟩]

private lemma seriesIn_of_mem_S₁ {F₁ F₂ : BilabelledGraph 1 1} {z : Option (F₁.series F₂).Vertex}
    (hz : z ∈ seriesLeft F₁ F₂ ∪ seriesSep F₁ F₂) :
    seriesIn F₁ F₂ (seriesToLeft F₁ F₂ z) = z := by
  rcases hz with ⟨_, _, rfl⟩ | (rfl | rfl); exacts [rfl, rfl, rfl]

private lemma seriesIn_adj {F₁ F₂ : BilabelledGraph 1 1} {x y : Option F₁.Vertex}
    (h : (expansion (F₁.series F₂)).Adj (seriesIn F₁ F₂ x) (seriesIn F₁ F₂ y)) :
    (expansion F₁).Adj x y := by
  rcases x with _ | a <;> rcases y with _ | b
  · exact h
  · exact h.elim (fun h ↦ .inl (series_mk_inl_inj.mp h))
      (fun h ↦ .inr (series_mk_inl_eq_inr_iff.mp h).1)
  · exact h.elim (fun h ↦ .inl (series_mk_inl_inj.mp h))
      (fun h ↦ .inr (series_mk_inl_eq_inr_iff.mp h).1)
  · exact (series_inl_adj_iff F₁ F₂).mp h

private lemma seriesIn_adj_of_mem {F₁ F₂ : BilabelledGraph 1 1}
    {a b : Option (F₁.series F₂).Vertex}
    (ha : a ∈ seriesLeft F₁ F₂ ∪ seriesSep F₁ F₂)
    (hb : b ∈ seriesLeft F₁ F₂ ∪ seriesSep F₁ F₂)
    (hab : (expansion (F₁.series F₂)).Adj a b) :
    (expansion F₁).Adj (seriesToLeft F₁ F₂ a) (seriesToLeft F₁ F₂ b) := by
  apply seriesIn_adj (F₂ := F₂); rw [seriesIn_of_mem_S₁ ha, seriesIn_of_mem_S₁ hb]; exact hab

private lemma series_minor_elim_left {W : Type*} {H : SimpleGraph W}
    {F₁ F₂ : BilabelledGraph 1 1} (hH₁ : ¬ SimpleGraph.IsMinor H (expansion F₁))
    {B : W → Set (Option (F₁.series F₂).Vertex)}
    (hB : IsMinorModel H (expansion (F₁.series F₂)) B)
    (hnoR : ∀ w : W, ¬ (B w ⊆ seriesRight F₁ F₂)) : False := by
  classical
  let S₁ := seriesLeft F₁ F₂ ∪ seriesSep F₁ F₂; let E := expansion (F₁.series F₂)
  let ι := seriesIn F₁ F₂; let toL := seriesToLeft F₁ F₂
  let B' : W → Set (Option F₁.Vertex) := fun w ↦ {z | ι z ∈ B w}
  have not_S₁_right {z} (hz : z ∉ S₁) : z ∈ seriesRight F₁ F₂ :=
    ((mem_series_tripartition z).resolve_left fun h ↦ hz (.inr h)).resolve_left fun h ↦ hz (.inl h)
  have branch_L (w) (h : ¬ (B w ∩ seriesSep F₁ F₂).Nonempty) : B w ⊆ seriesLeft F₁ F₂ :=
    (series_branch_dichotomy hB (Set.disjoint_left.mpr fun z hzB hzS ↦ h ⟨z, hzB, hzS⟩))
      |>.resolve_right (hnoR w)
  have sep_of_right {w : W} {z} (hzB : z ∈ B w) (hzR : z ∈ seriesRight F₁ F₂) :
      (B w ∩ seriesSep F₁ F₂).Nonempty := by_contra fun hemp ↦
    (seriesLeft_disjoint_seriesRight F₁ F₂).notMem_of_mem_left (branch_L w hemp hzB) hzR
  have adj_S₁_sep : ∀ {a b}, a ∈ S₁ → b ∉ S₁ → E.Adj a b → a ∈ seriesSep F₁ F₂
    | _, _, .inl haL, hb, hab =>
      absurd hab (not_adj_seriesLeft_seriesRight F₁ F₂ haL (not_S₁_right hb))
    | _, _, .inr haS, _, _ => haS
  have adj_sep {s₁ s₂} (hs₁ : s₁ ∈ seriesSep F₁ F₂) (hs₂ : s₂ ∈ seriesSep F₁ F₂) (hne : s₁ ≠ s₂) :
      (expansion F₁).Adj (toL s₁) (toL s₂) := by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    exacts [absurd rfl hne, .inr rfl, .inr rfl, absurd rfl hne]
  have mem_toL {w z} (hzB : z ∈ B w) (hzS : z ∈ S₁) : toL z ∈ B' w := by
    change ι (toL z) ∈ B w; dsimp only [ι, toL]; rw [seriesIn_of_mem_S₁ hzS]; exact hzB
  have hB'_ne (w : W) : (B' w).Nonempty := by
    by_cases hsep : (B w ∩ seriesSep F₁ F₂).Nonempty
    · obtain ⟨z, hzB, hzS⟩ := hsep; exact ⟨toL z, mem_toL hzB (.inr hzS)⟩
    · obtain ⟨z, hz⟩ := hB.nonempty w; exact ⟨toL z, mem_toL hz (.inl (branch_L w hsep hz))⟩
  apply hH₁; refine ⟨B', (isMinorModel_iff _ _ _).mpr ⟨hB'_ne, fun w ↦ ?_,
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ (hB.disjoint hne).notMem_of_mem_left h1 h2,
    fun {w₁ w₂} hadjH ↦ ?_⟩⟩
  · by_cases hsep : (B w ∩ seriesSep F₁ F₂).Nonempty
    · obtain ⟨s₀, hs₀B, hs₀S⟩ := hsep; let x₀ : Option F₁.Vertex := toL s₀
      have hx₀ : x₀ ∈ B' w := mem_toL hs₀B (.inr hs₀S)
      have hto_x₀ {z} (hzB : z ∈ B w) (hzS : z ∈ seriesSep F₁ F₂) :
          ((expansion F₁).induce (B' w)).Reachable ⟨toL z, mem_toL hzB (.inr hzS)⟩ ⟨x₀, hx₀⟩ :=
        if heq : z = s₀ then by subst heq; exact .refl _ else Adj.reachable (adj_sep hzS hs₀S heq)
      let mapV : B w → B' w := fun z ↦
        if hz : z.1 ∈ S₁ then ⟨toL z.1, mem_toL z.2 hz⟩ else ⟨x₀, hx₀⟩
      have hmap {a b : B w} (q : (E.induce (B w)).Walk a b) :
          ((expansion F₁).induce (B' w)).Reachable (mapV a) (mapV b) := by
        induction q with | nil => exact .refl _ | @cons a₁ a₂ _ hab _ ih =>
          refine Reachable.trans ?_ ih
          by_cases ha : a₁.1 ∈ S₁ <;> by_cases hb : a₂.1 ∈ S₁ <;>
            simp only [mapV, ha, hb, ↓reduceDIte]
          exacts [Adj.reachable (seriesIn_adj_of_mem ha hb hab), hto_x₀ a₁.2 (adj_S₁_sep ha hb hab),
            (hto_x₀ a₂.2 (adj_S₁_sep hb ha hab.symm)).symm, .refl _]
      refine connected_induce_of_reachable ⟨x₀, hx₀⟩ fun y ↦ ?_
      have h1 : mapV ⟨s₀, hs₀B⟩ = ⟨x₀, hx₀⟩ := Subtype.ext
        (by dsimp only [mapV]; split_ifs with h; exacts [rfl, absurd (.inr hs₀S) h])
      have h2 : mapV ⟨ι y.1, y.2⟩ = y := Subtype.ext (by
        dsimp only [mapV]; split_ifs with h
        exacts [seriesToLeft_seriesIn F₁ F₂ y.1, absurd (seriesIn_mem_S₁ y.1) h])
      exact h1 ▸ h2 ▸ hmap ((hB.connected w).preconnected ⟨s₀, hs₀B⟩ ⟨ι y.1, y.2⟩).some
    · let ιS : E.induce (B w) →g (expansion F₁).induce (B' w) :=
        ⟨fun z ↦ ⟨toL z.1, mem_toL z.2 (.inl (branch_L w hsep z.2))⟩, fun {a b} hab ↦
          seriesIn_adj_of_mem (.inl (branch_L w hsep a.2)) (.inl (branch_L w hsep b.2)) hab⟩
      exact (hB.connected w).map ιS fun y ↦
        ⟨⟨ι y.1, y.2⟩, Subtype.ext (seriesToLeft_seriesIn F₁ F₂ y.1)⟩
  · obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hadjH
    have sep_adj {s₁ s₂} (hs₁ : s₁ ∈ B w₁) (hs₂ : s₂ ∈ B w₂) (hS₁ : s₁ ∈ seriesSep F₁ F₂)
        (hS₂ : s₂ ∈ seriesSep F₁ F₂) : ∃ a ∈ B' w₁, ∃ b ∈ B' w₂, (expansion F₁).Adj a b :=
      ⟨toL s₁, mem_toL hs₁ (.inr hS₁), toL s₂, mem_toL hs₂ (.inr hS₂), adj_sep hS₁ hS₂
        fun h ↦ (hB.disjoint hadjH.ne).notMem_of_mem_left hs₁ (h ▸ hs₂)⟩
    by_cases hxS : x ∈ S₁ <;> by_cases hyS : y ∈ S₁
    · exact ⟨toL x, mem_toL hx hxS, toL y, mem_toL hy hyS, seriesIn_adj_of_mem hxS hyS hadj⟩
    · obtain ⟨s₂, hs₂B, hs₂S⟩ := sep_of_right hy (not_S₁_right hyS)
      exact sep_adj hx hs₂B (adj_S₁_sep hxS hyS hadj) hs₂S
    · obtain ⟨s₁, hs₁B, hs₁S⟩ := sep_of_right hx (not_S₁_right hxS)
      exact sep_adj hs₁B hy hs₁S (adj_S₁_sep hyS hxS hadj.symm)
    · obtain ⟨s₁, hs₁B, hs₁S⟩ := sep_of_right hx (not_S₁_right hxS)
      obtain ⟨s₂, hs₂B, hs₂S⟩ := sep_of_right hy (not_S₁_right hyS)
      exact sep_adj hs₁B hs₂B hs₁S hs₂S

private lemma walk_reaches_gate {α : Type*} {G : SimpleGraph α} {S T : Set α} {g : α}
    (hg : ∀ a ∈ S ∩ T, ∀ y ∈ S, y ∉ T → G.Adj a y → a = g)
    {a b : S} (p : (G.induce S).Walk a b) (ha : a.1 ∈ T) (hb : b.1 ∈ T → b.1 = g) :
    ∃ hgS : g ∈ S ∩ T, (G.induce (S ∩ T)).Reachable ⟨a.1, a.2, ha⟩ ⟨g, hgS⟩ := by
  induction p with
  | nil => obtain rfl := hb ha; exact ⟨⟨Subtype.coe_prop _, ha⟩, .refl _⟩
  | @cons u v _ huv _ ih =>
    by_cases hv : v.1 ∈ T
    · obtain ⟨hgS, hr⟩ := ih hv hb
      exact ⟨hgS, (show (G.induce (S ∩ T)).Adj ⟨u.1, u.2, ha⟩ ⟨v.1, v.2, hv⟩ from
        huv).reachable.trans hr⟩
    · obtain rfl := hg u.1 ⟨u.2, ha⟩ v.1 v.2 hv huv; exact ⟨⟨u.2, ha⟩, .refl _⟩

private lemma series_k23_elim_two_left_std {F₁ F₂ : BilabelledGraph 1 1} (hOP₁ : InOP F₁)
    {B : Fin 2 ⊕ Fin 3 → Set (Option (F₁.series F₂).Vertex)}
    (hB : IsMinorModel (completeBipartiteGraph (Fin 2) (Fin 3)) (expansion (F₁.series F₂)) B)
    (hnone : none ∈ B (.inl 0)) (hglue : some (seriesGlue F₁ F₂) ∈ B (.inl 1))
    (haL : B (.inr 0) ⊆ seriesLeft F₁ F₂) (hbL : B (.inr 1) ⊆ seriesLeft F₁ F₂) : False := by
  classical
  let E := expansion (F₁.series F₂); let ι := seriesIn F₁ F₂; let toL := seriesToLeft F₁ F₂
  let x_in : Option (F₁.series F₂).Vertex := ι (some (F₁.inLabel 0))
  have hnone_left {z} (hz : z ∈ seriesLeft F₁ F₂) (hadj : E.Adj none z) : z = x_in := by
    rcases hz with ⟨_, hu, rfl⟩; rcases hadj with h | h
    exacts [congrArg some h, absurd (series_mk_inl_eq_inr_iff.mp h).1 hu]
  have hglue_not0 : some (seriesGlue F₁ F₂) ∉ B (.inl 0) :=
    fun h ↦ (hB.disjoint (by decide)).notMem_of_mem_left h hglue
  have hnone_not1 : none ∉ B (.inl 1) :=
    fun h ↦ (hB.disjoint (by decide)).notMem_of_mem_left hnone h
  have h0L_ne : (B (.inl 0) ∩ seriesLeft F₁ F₂).Nonempty := by
    by_contra hemp; simp only [Set.Nonempty, Set.mem_inter_iff, not_exists, not_and] at hemp
    have hnone_adj (k : Fin 3) (hk : B (.inr k) ⊆ seriesLeft F₁ F₂) : x_in ∈ B (.inr k) := by
      obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj
        (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) (.inr k))
      rcases mem_series_tripartition x with (rfl | rfl) | hxL | hxR
      exacts [(hnone_left (hk hy) hadj) ▸ hy, absurd hx hglue_not0, absurd hxL (hemp x hx),
        absurd hadj.symm (not_adj_seriesLeft_seriesRight F₁ F₂ (hk hy) hxR)]
    exact (hB.disjoint (by decide : (.inr (0 : Fin 3) : Fin 2 ⊕ Fin 3) ≠ .inr 1)).notMem_of_mem_left
      (hnone_adj 0 haL) (hnone_adj 1 hbL)
  have hgate0 : ∀ a ∈ B (.inl 0) ∩ seriesLeft F₁ F₂, ∀ y ∈ B (.inl 0), y ∉ seriesLeft F₁ F₂ →
      E.Adj a y → a = x_in := by
    rintro a ⟨_, haL⟩ y hyB hyL hay; rcases mem_series_tripartition y with (rfl | rfl) | hyL' | hyR
    exacts [hnone_left haL hay.symm, absurd hyB hglue_not0, absurd hyL' hyL,
      absurd hay (not_adj_seriesLeft_seriesRight F₁ F₂ haL hyR)]
  obtain ⟨z₀, hz₀B, hz₀L⟩ := h0L_ne
  have hg0 z (hz : z ∈ B (.inl 0) ∩ seriesLeft F₁ F₂) :
      ∃ hxin : x_in ∈ B (.inl 0) ∩ seriesLeft F₁ F₂,
      (E.induce (B (.inl 0) ∩ seriesLeft F₁ F₂)).Reachable ⟨z, hz⟩ ⟨x_in, hxin⟩ :=
    walk_reaches_gate hgate0 ((hB.connected (.inl 0)).preconnected ⟨z, hz.1⟩ ⟨none, hnone⟩).some
      hz.2 (fun h ↦ absurd h ((seriesLeft_disjoint_seriesSep F₁ F₂).notMem_of_mem_right (.inl rfl)))
  obtain ⟨hxin, _⟩ := hg0 z₀ ⟨hz₀B, hz₀L⟩
  let S_left := seriesLeft F₁ F₂ ∪ {some (seriesGlue F₁ F₂)}
  have hS_sub : S_left ⊆ seriesLeft F₁ F₂ ∪ seriesSep F₁ F₂ := fun _ h ↦ h.imp id fun h' ↦ .inr h'
  have hgate1 : ∀ a ∈ B (.inl 1) ∩ S_left, ∀ y ∈ B (.inl 1), y ∉ S_left →
      E.Adj a y → a = some (seriesGlue F₁ F₂) := by
    rintro a ⟨_, haL | ha_g⟩ y hyB hyS hay
    · rcases mem_series_tripartition y with (rfl | rfl) | hyL | hyR
      exacts [absurd hyB hnone_not1, absurd (.inr rfl) hyS, absurd (.inl hyL) hyS,
        absurd hay (not_adj_seriesLeft_seriesRight F₁ F₂ haL hyR)]
    · exact ha_g
  have reach_pb {T} (hT : T ⊆ S_left) {x y} (hx : ι x ∈ T) (hy : ι y ∈ T)
      (hr : (E.induce T).Reachable ⟨ι x, hx⟩ ⟨ι y, hy⟩) :
      ((expansion F₁).induce {z | ι z ∈ T}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    let φ : E.induce T →g (expansion F₁).induce {z | ι z ∈ T} :=
      ⟨fun z ↦ ⟨toL z.1, by
        change ι (toL z.1) ∈ T; dsimp only [ι, toL]
        rw [seriesIn_of_mem_S₁ (hS_sub (hT z.2))]; exact z.2⟩,
       fun {a b} hab ↦ seriesIn_adj_of_mem (hS_sub (hT a.2)) (hS_sub (hT b.2)) hab⟩
    have hfx : φ ⟨ι x, hx⟩ = ⟨x, hx⟩ := Subtype.ext (seriesToLeft_seriesIn F₁ F₂ x)
    have hfy : φ ⟨ι y, hy⟩ = ⟨y, hy⟩ := Subtype.ext (seriesToLeft_seriesIn F₁ F₂ y)
    exact hfx ▸ hfy ▸ ⟨hr.some.map φ⟩
  let I : Fin 2 → Set (Option F₁.Vertex)
    | 0 => {z | ι z ∈ B (.inl 0) ∩ seriesLeft F₁ F₂} | 1 => {z | ι z ∈ B (.inl 1) ∩ S_left}
  let J : Fin 3 → Set (Option F₁.Vertex)
    | 0 => {z | ι z ∈ B (.inr 0)} | 1 => {z | ι z ∈ B (.inr 1)} | 2 => {none}
  have hnoN {S} (hS : S ⊆ seriesLeft F₁ F₂) {z} (hz : ι z ∈ S) : z ≠ none := fun e ↦ by
    subst e; exact (seriesLeft_disjoint_seriesSep F₁ F₂).notMem_of_mem_right (.inl rfl) (hS hz)
  have hJ_conn (k : Fin 3) (hkL : B (.inr k) ⊆ seriesLeft F₁ F₂) :
      ((expansion F₁).induce {z | ι z ∈ B (.inr k)}).Connected := by
    obtain ⟨z₀', hz₀'⟩ := hB.nonempty (.inr k)
    have h0 : ι (toL z₀') ∈ B (.inr k) := by
      dsimp only [ι, toL]; rw [seriesIn_of_mem_S₁ (.inl (hkL hz₀'))]; exact hz₀'
    exact connected_induce_of_reachable ⟨toL z₀', h0⟩ fun ⟨_, hy⟩ ↦ reach_pb
      (hkL.trans Set.subset_union_left) h0 hy ((hB.connected (.inr k)).preconnected ⟨_, h0⟩ ⟨_, hy⟩)
  have hd {w₁ w₂} (hn : w₁ ≠ w₂) {S₁ S₂ : Set (Option F₁.Vertex)}
      (h1 : ∀ z ∈ S₁, ι z ∈ B w₁) (h2 : ∀ z ∈ S₂, ι z ∈ B w₂) : Disjoint S₁ S₂ :=
    Set.disjoint_left.mpr fun _ ha hb ↦ (hB.disjoint hn).notMem_of_mem_left (h1 _ ha) (h2 _ hb)
  have hdJ (k : Fin 3) (hk : B (.inr k) ⊆ seriesLeft F₁ F₂) :
      Disjoint {z | ι z ∈ B (.inr k)} {none} :=
    Set.disjoint_singleton_right.mpr (hnoN hk · rfl)
  apply hOP₁.2; refine isMinor_k23_of_parts (G := expansion F₁) I J (fun i ↦ ?_) (fun j ↦ ?_)
    (hd (by decide) (fun _ h ↦ h.1) (fun _ h ↦ h.1))
    (fun i j ↦ by
      fin_cases j <;> dsimp only [J]
      · exact hd (by simp : (.inl i : Fin 2 ⊕ Fin 3) ≠ .inr 0)
          (by fin_cases i <;> exact fun _ h ↦ h.1) (fun _ h ↦ h)
      · exact hd (by simp : (.inl i : Fin 2 ⊕ Fin 3) ≠ .inr 1)
          (by fin_cases i <;> exact fun _ h ↦ h.1) (fun _ h ↦ h)
      · fin_cases i <;> dsimp only [I]
        · exact Set.disjoint_singleton_right.mpr fun h ↦ hnoN Set.Subset.rfl h.2 rfl
        · exact Set.disjoint_singleton_right.mpr fun h ↦ hnone_not1 h.1)
    (fun j₁ j₂ hj ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [J]
      exacts [(hj rfl).elim,
        hd (by decide : (.inr 0 : Fin 2 ⊕ Fin 3) ≠ .inr 1) (fun _ h ↦ h) (fun _ h ↦ h),
        hdJ 0 haL,
        hd (by decide : (.inr 1 : Fin 2 ⊕ Fin 3) ≠ .inr 0) (fun _ h ↦ h) (fun _ h ↦ h),
        (hj rfl).elim, hdJ 1 hbL, (hdJ 0 haL).symm, (hdJ 1 hbL).symm, (hj rfl).elim]) ?_
  · fin_cases i
    · refine connected_induce_of_reachable ⟨some (F₁.inLabel 0), hxin⟩ fun ⟨_, hx⟩ ↦ ?_
      exact reach_pb (Set.inter_subset_right.trans Set.subset_union_left) hxin hx (hg0 _ hx).2.symm
    · have hgm : ι (some (F₁.outLabel 0)) ∈ B (.inl 1) ∩ S_left := ⟨hglue, .inr rfl⟩
      refine connected_induce_of_reachable ⟨some (F₁.outLabel 0), hgm⟩ fun ⟨_, hx⟩ ↦ ?_
      exact reach_pb Set.inter_subset_right hgm hx (walk_reaches_gate hgate1
        ((hB.connected (.inl 1)).preconnected ⟨_, hx.1⟩ ⟨_, hglue⟩).some hx.2 (fun _ ↦ rfl)).2.symm
  · fin_cases j; exacts [hJ_conn 0 haL, hJ_conn 1 hbL, connected_induce_singleton _ _]
  · intro i j
    have h_pair (k : Fin 3) (hkL : B (.inr k) ⊆ seriesLeft F₁ F₂)
        (hk_mem : ∀ z, ι z ∈ B (.inr k) → z ∈ J k) :
        ∃ x ∈ I i, ∃ y ∈ J k, (expansion F₁).Adj x y := by
      obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj
        (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl i) (.inr k))
      have hy_eq : ι (toL y) = y := seriesIn_of_mem_S₁ (.inl (hkL hy))
      rcases mem_series_tripartition x with (rfl | hx_g) | hxL | hxR
      · fin_cases i
        · exact absurd ((hnone_left (hkL hy) hadj) ▸ hy)
            ((hB.disjoint (by simp)).notMem_of_mem_left hxin.1)
        · exact absurd hx hnone_not1
      · fin_cases i
        · exact absurd (hx_g ▸ hx) hglue_not0
        · have hx_eq : ι (toL x) = x := seriesIn_of_mem_S₁ (.inr (.inr hx_g))
          refine ⟨toL x, ⟨by rwa [hx_eq], .inr (by rwa [hx_eq])⟩, toL y,
            hk_mem _ (by rwa [hy_eq]), seriesIn_adj_of_mem (.inr (.inr hx_g)) (.inl (hkL hy)) hadj⟩
      · have hx_eq : ι (toL x) = x := seriesIn_of_mem_S₁ (.inl hxL)
        refine ⟨toL x, ?_, toL y, hk_mem _ (by rwa [hy_eq]),
          seriesIn_adj_of_mem (.inl hxL) (.inl (hkL hy)) hadj⟩
        fin_cases i
        · exact ⟨by rwa [hx_eq], by rwa [hx_eq]⟩
        · exact ⟨by rwa [hx_eq], .inl (by rwa [hx_eq])⟩
      · exact absurd hadj.symm (not_adj_seriesLeft_seriesRight F₁ F₂ (hkL hy) hxR)
    fin_cases j; exacts [h_pair 0 haL fun _ h ↦ h, h_pair 1 hbL fun _ h ↦ h, by
      fin_cases i; exacts [⟨some (F₁.inLabel 0), hxin, none, rfl, by simp⟩,
        ⟨some (F₁.outLabel 0), ⟨hglue, .inr rfl⟩, none, rfl, by simp⟩]]

private lemma series_k23_elim_two_left {F₁ F₂ : BilabelledGraph 1 1} (hOP₁ : InOP F₁)
    {B : Fin 2 ⊕ Fin 3 → Set (Option (F₁.series F₂).Vertex)}
    (hB : IsMinorModel (completeBipartiteGraph (Fin 2) (Fin 3)) (expansion (F₁.series F₂)) B)
    {i₀ i₁ : Fin 2} (_hii : i₀ ≠ i₁) (hnone : none ∈ B (.inl i₀))
    (hglue : some (seriesGlue F₁ F₂) ∈ B (.inl i₁)) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (haL : B (.inr a) ⊆ seriesLeft F₁ F₂) (hbL : B (.inr b) ⊆ seriesLeft F₁ F₂) :
    False := by
  let e₂ : Fin 2 ≃ Fin 2 := if i₀ = 0 then Equiv.refl _ else Equiv.swap 0 1
  let e₃ : Fin 3 ≃ Fin 3 := ⟨fun | 0 => a | 1 => b | 2 => c,
    fun j ↦ if j = a then 0 else if j = b then 1 else 2,
    fun j ↦ by fin_cases j <;> simp [hab.symm, hac.symm, hbc.symm],
    fun j ↦ by fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all⟩
  have he₂0 : e₂ 0 = i₀ := by fin_cases i₀ <;> simp [e₂]
  have he₂1 : e₂ 1 = i₁ := by fin_cases i₀ <;> fin_cases i₁ <;> simp_all [e₂]
  have hB' := isMinorModel_precomp_iso (⟨Equiv.sumCongr e₂ e₃,
    by rintro (i | j) (i' | j') <;> simp⟩ :
    completeBipartiteGraph (Fin 2) (Fin 3) ≃g completeBipartiteGraph (Fin 2) (Fin 3)) hB
  rw [← he₂0] at hnone; rw [← he₂1] at hglue
  exact series_k23_elim_two_left_std hOP₁ hB' hnone hglue haL hbL

private def seriesSwapExpansionIso (F₁ F₂ : BilabelledGraph 1 1) :
    expansion (F₁.series F₂) ≃g expansion (F₂.swap.series F₁.swap) :=
  let sw := series_swap_iso F₁ F₂
  let eqv : (F₁.series F₂).Vertex ≃ (F₂.swap.series F₁.swap).Vertex := sw.toEquiv
  expansionIsoOfSimple eqv
    (fun a b ↦ by simp only [BilabelledGraph.toSimpleGraph_adj]
                  exact and_congr eqv.injective.ne_iff (sw.map_adj_iff' (a := a) (b := b)))
    (fun _ ↦ by have hi : eqv ((F₁.series F₂).outLabel 0) = _ := sw.map_inLabel' 0
                have ho : eqv ((F₁.series F₂).inLabel 0) = _ := sw.map_outLabel' 0
                rw [← hi, ← ho, eqv.injective.eq_iff, eqv.injective.eq_iff]; exact or_comm)

private lemma seriesSwapExpansionIso_glue (F₁ F₂ : BilabelledGraph 1 1) :
    seriesSwapExpansionIso F₁ F₂ (some (seriesGlue F₁ F₂)) = some (seriesGlue F₂.swap F₁.swap) := by
  change some ((series_swap_iso F₁ F₂).toEquiv (Quotient.mk _ (.inl (F₁.outLabel 0)))) = _
  rw [sSound F₁ F₂ 0]; rfl

private lemma seriesSwapExpansionIso_mem_left {F₁ F₂ : BilabelledGraph 1 1}
    {z : Option (F₁.series F₂).Vertex} :
    z ∈ seriesLeft F₁ F₂ ↔ seriesSwapExpansionIso F₁ F₂ z ∈ seriesRight F₂.swap F₁.swap := by
  rcases z with _ | q; · exact ⟨fun ⟨_, _, h⟩ ↦ (by cases h), fun ⟨_, _, h⟩ ↦ (by cases h)⟩
  · exact ⟨fun ⟨a, ha, hq⟩ ↦ Option.some.inj hq ▸ ⟨a, ha, rfl⟩,
      fun ⟨b, hb, hq⟩ ↦ ⟨b, hb, congrArg some ((series_swap_iso F₁ F₂).toEquiv.injective
        (Option.some.inj hq))⟩⟩

private lemma seriesSwapExpansionIso_mem_right {F₁ F₂ : BilabelledGraph 1 1}
    {z : Option (F₁.series F₂).Vertex} :
    z ∈ seriesRight F₁ F₂ ↔ seriesSwapExpansionIso F₁ F₂ z ∈ seriesLeft F₂.swap F₁.swap := by
  rcases z with _ | q; · exact ⟨fun ⟨_, _, h⟩ ↦ (by cases h), fun ⟨_, _, h⟩ ↦ (by cases h)⟩
  · exact ⟨fun ⟨b, hb, hq⟩ ↦ Option.some.inj hq ▸ ⟨b, hb, rfl⟩,
      fun ⟨a, ha, hq⟩ ↦ ⟨a, ha, congrArg some ((series_swap_iso F₁ F₂).toEquiv.injective
        (Option.some.inj hq))⟩⟩

private lemma series_exists_LR {W : Type*} {H : SimpleGraph W} {F₁ F₂ : BilabelledGraph 1 1}
    (hH₁ : ¬ SimpleGraph.IsMinor H (expansion F₁))
    (hH₂ : ¬ SimpleGraph.IsMinor H (expansion F₂.swap))
    {B : W → Set (Option (F₁.series F₂).Vertex)}
    (hB : IsMinorModel H (expansion (F₁.series F₂)) B) :
    ∃ wL wR : W, wL ≠ wR ∧ B wL ⊆ seriesLeft F₁ F₂ ∧ B wR ⊆ seriesRight F₁ F₂ := by
  obtain ⟨wR, hwR⟩ : ∃ wR, B wR ⊆ seriesRight F₁ F₂ := by
    by_contra! hnoR; exact series_minor_elim_left hH₁ hB hnoR
  obtain ⟨wL, hwL⟩ : ∃ wL, B wL ⊆ seriesLeft F₁ F₂ := by
    by_contra! hnoL
    exact series_minor_elim_left hH₂ (isMinorModel_image_iso (seriesSwapExpansionIso F₁ F₂) hB)
      fun w hw ↦ hnoL w fun _ hz ↦ seriesSwapExpansionIso_mem_left.mpr (hw ⟨_, hz, rfl⟩)
  exact ⟨wL, wR, fun h ↦ let ⟨_, hz⟩ := hB.nonempty wL; (seriesLeft_disjoint_seriesRight F₁ F₂)
    |>.notMem_of_mem_left (hwL hz) ((h ▸ hwR) hz), hwL, hwR⟩

/-- Lemma `lem:closure` (3): $\mathcal{OP}$ is closed under series composition. -/
lemma InOP.series {F₁ F₂ : BilabelledGraph 1 1} (h₁ : InOP F₁) (h₂ : InOP F₂) :
    InOP (F₁.series F₂) := by
  classical
  have h₂s := h₂.swap
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨wL, wR, hne, hwL, hwR⟩ := series_exists_LR h₁.1 h₂s.1 hB
    obtain ⟨_, hx, _, hy, hadj⟩ := hB.exists_adj hne
    exact not_adj_seriesLeft_seriesRight F₁ F₂ (hwL hx) (hwR hy) hadj
  · obtain ⟨wL, wR, hne, hwL, hwR⟩ := series_exists_LR h₁.2 h₂s.2 hB
    have hnot_adj : ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).Adj wL wR := fun h ↦
      let ⟨_, hx, _, hy, hadj⟩ := hB.exists_adj h
      not_adj_seriesLeft_seriesRight F₁ F₂ (hwL hx) (hwR hy) hadj
    have hmeet_sep (w : Fin 2 ⊕ Fin 3) (hL : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj w wL)
        (hR : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj w wR) :
        (B w ∩ seriesSep F₁ F₂).Nonempty := by
      by_contra hemp
      rcases series_branch_dichotomy hB
          (Set.disjoint_left.mpr fun z hzB hzS ↦ hemp ⟨z, hzB, hzS⟩) with hw_L | hw_R
      · obtain ⟨_, hx, _, hy, hadj⟩ := hB.exists_adj hR
        exact not_adj_seriesLeft_seriesRight F₁ F₂ (hw_L hx) (hwR hy) hadj
      · obtain ⟨_, hx, _, hy, hadj⟩ := hB.exists_adj hL
        exact not_adj_seriesLeft_seriesRight F₁ F₂ (hwL hy) (hw_R hx) hadj.symm
    rcases wL with _ | a <;> rcases wR with _ | b
    · have dj (j₁ j₂ : Fin 3) (h : j₁ ≠ j₂) {z} (h1 : z ∈ B (.inr j₁)) (h2 : z ∈ B (.inr j₂)) :
          False := (hB.disjoint fun e ↦ h (Sum.inr.inj e)).notMem_of_mem_left h1 h2
      rcases hmeet_sep (.inr 0) (by simp) (by simp) with ⟨_, h0, rfl | rfl⟩ <;>
        rcases hmeet_sep (.inr 1) (by simp) (by simp) with ⟨_, h1, rfl | rfl⟩ <;>
        rcases hmeet_sep (.inr 2) (by simp) (by simp) with ⟨_, h2, rfl | rfl⟩
      exacts [dj 0 1 (by decide) h0 h1, dj 0 1 (by decide) h0 h1, dj 0 2 (by decide) h0 h2,
        dj 1 2 (by decide) h1 h2, dj 1 2 (by decide) h1 h2, dj 0 2 (by decide) h0 h2,
        dj 0 1 (by decide) h0 h1, dj 0 1 (by decide) h0 h1]
    · simp at hnot_adj
    · simp at hnot_adj
    · have hab : a ≠ b := fun h ↦ hne (congrArg Sum.inr h)
      obtain ⟨s₀, hs₀B, hs₀S⟩ := hmeet_sep (.inl 0) (by simp) (by simp)
      obtain ⟨s₁, hs₁B, hs₁S⟩ := hmeet_sep (.inl 1) (by simp) (by simp)
      have hs_ne : s₀ ≠ s₁ := fun h ↦ (hB.disjoint
        (by decide : (.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inl 1)).notMem_of_mem_left hs₀B (h ▸ hs₁B)
      obtain ⟨c, hac, hbc⟩ : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by fin_cases a <;> fin_cases b <;> decide
      have hdisj_c : Disjoint (B (.inr c)) (seriesSep F₁ F₂) :=
        Set.disjoint_left.mpr fun _ hzc hzS ↦
        have hmem : _ = s₀ ∨ _ = s₁ := by
          rcases hzS with rfl | rfl <;> rcases hs₀S with rfl | rfl <;> rcases hs₁S with rfl | rfl
          exacts [absurd rfl hs_ne, .inl rfl, .inr rfl, absurd rfl hs_ne,
            absurd rfl hs_ne, .inr rfl, .inl rfl, absurd rfl hs_ne]
        hmem.elim (fun h ↦ (hB.disjoint (by simp)).notMem_of_mem_left hzc (h ▸ hs₀B))
          (fun h ↦ (hB.disjoint (by simp)).notMem_of_mem_left hzc (h ▸ hs₁B))
      rcases series_branch_dichotomy hB hdisj_c with hcL | hcR
      · rcases hs₀S with rfl | rfl <;> rcases hs₁S with rfl | rfl
        exacts [absurd rfl hs_ne,
          series_k23_elim_two_left h₁ hB (by decide : (0 : Fin 2) ≠ 1) hs₀B hs₁B hac hab hbc.symm
            hwL hcL,
          series_k23_elim_two_left h₁ hB (by decide : (1 : Fin 2) ≠ 0) hs₁B hs₀B hac hab hbc.symm
            hwL hcL, absurd rfl hs_ne]
      · let iso := seriesSwapExpansionIso F₁ F₂; have hB' := isMinorModel_image_iso iso hB
        have hbL' : iso '' B (.inr b) ⊆ seriesLeft F₂.swap F₁.swap :=
          fun _ ⟨_, hz, hz_eq⟩ ↦ hz_eq ▸ seriesSwapExpansionIso_mem_right.mp (hwR hz)
        have hcL' : iso '' B (.inr c) ⊆ seriesLeft F₂.swap F₁.swap :=
          fun _ ⟨_, hz, hz_eq⟩ ↦ hz_eq ▸ seriesSwapExpansionIso_mem_right.mp (hcR hz)
        have hglue0 := seriesSwapExpansionIso_glue F₁ F₂
        rcases hs₀S with rfl | rfl <;> rcases hs₁S with rfl | rfl
        exacts [absurd rfl hs_ne,
          series_k23_elim_two_left h₂s hB' (by decide : (0 : Fin 2) ≠ 1)
            ⟨none, hs₀B, rfl⟩ ⟨_, hs₁B, hglue0⟩ hbc hab.symm hac.symm hbL' hcL',
          series_k23_elim_two_left h₂s hB' (by decide : (1 : Fin 2) ≠ 0)
            ⟨none, hs₁B, rfl⟩ ⟨_, hs₀B, hglue0⟩ hbc hab.symm hac.symm hbL' hcL',
          absurd rfl hs_ne]

/-- Inclusion $\mathcal{L}_1 \subseteq \mathcal{OP}$ (`cor:op`, forward direction). -/
lemma inOP_of_inLasserre_one {F : BilabelledGraph 1 1} (hF : InLasserre 1 F) : InOP F := by
  induction hF with
  | atomic hA => exact inOP_atomic hA
  | series _ _ ih₁ ih₂ => exact ih₁.series ih₂
  | permAct σ _ ih => exact ih.permAct σ
  | iso e _ ih => exact ih.iso e
  | @parallelAtomic A G hA _ ih =>
    classical
    by_cases heq : A.inLabel 0 = A.outLabel 0
    · have hA_eq (x : A.Vertex) : x = A.inLabel 0 :=
        (isAtomic_eq_in_or_out hA x).elim id (·.trans heq.symm)
      have hlab : (A.parallel G).inLabel 0 = (A.parallel G).outLabel 0 :=
        congrArg (fun z ↦ Quotient.mk (parallelSetoid A G) (.inl z)) heq
      let π : G.Vertex → (A.parallel G).Vertex := fun y ↦ Quotient.mk _ (.inr y)
      let u₀ := G.inLabel 0; let v₀ := G.outLabel 0
      have hπ_uv : π u₀ = π v₀ := (pSoundIn A G 0).symm.trans (hlab.trans (pSoundOut A G 0))
      let φ : A.Vertex ⊕ G.Vertex → Quotient (edgeSetoid s(u₀, v₀))
        | .inl _ => contractProj s(u₀, v₀) u₀ | .inr y => contractProj s(u₀, v₀) y
      have hφ := parallel_lift_eq φ (fun i ↦ by obtain rfl := Subsingleton.elim i 0; rfl)
        (fun j ↦ by obtain rfl := Subsingleton.elim j 0; exact Quotient.sound (.inr rfl))
      let eqv : (A.parallel G).Vertex ≃ Quotient (edgeSetoid s(u₀, v₀)) :=
        ⟨Quotient.lift φ hφ, Quotient.lift π (edgeSetoid_lift_eq π hπ_uv), fun q ↦
          Quotient.inductionOn q (fun | .inl x => (pSoundIn A G 0).symm.trans (congrArg
            (fun z ↦ Quotient.mk (parallelSetoid A G) (.inl z)) (hA_eq x).symm) | .inr _ => rfl),
          fun q ↦ Quotient.inductionOn q fun _ ↦ rfl⟩
      refine isOuterplanar_of_glue_labels ih hlab eqv π hπ_uv (fun _ ↦ rfl)
        fun c₁ c₂ ⟨hne, _, _, hp, hq, hbr⟩ ↦ ?_
      rcases hbr with ⟨u, v, rfl, rfl, _⟩ | ⟨u, v, rfl, rfl, huv⟩
      · exact absurd (hp.symm.trans ((congrArg (fun z ↦ Quotient.mk (parallelSetoid A G) (.inl z))
          ((hA_eq u).trans (hA_eq v).symm)).trans hq)) hne
      · exact ⟨u, v, hp, hq, huv⟩
    · by_cases hA_adj : A.graph.adj (A.inLabel 0) (A.outLabel 0)
      · exact (Iso.isOuterplanar_iff ((parallel_atomicA_expansion_iso hA heq hA_adj).trans
          (parallel_atomicA_expansion_iso (isAtomic_atomicA 1 0 1) atomicA_in_ne_out
            (.inl ⟨rfl, rfl⟩)).symm)).mpr ih.parallel_atomicA
      · let eqv := parallel_atomicA_equiv A G hA heq
        obtain ⟨hin, hout⟩ := parallel_atomicA_labels A G hA heq
        refine (Iso.isOuterplanar_iff (expansionIsoOfSimple eqv (fun a b ↦ ?_) fun a ↦ ?_)).mpr ih
        · have h1 := parallel_atomicA_toSimpleGraph_adj_iff A G hA heq (eqv a) (eqv b)
          change (A.parallel G).toSimpleGraph.Adj (eqv.symm (eqv a)) (eqv.symm (eqv b)) ↔ _ at h1
          rw [eqv.symm_apply_apply, eqv.symm_apply_apply] at h1
          simp only [h1, hA_adj, false_and, and_false, or_false]
        · dsimp only [eqv]; rw [← hin, ← hout,
            (parallel_atomicA_equiv A G hA heq).injective.eq_iff,
            (parallel_atomicA_equiv A G hA heq).injective.eq_iff]

end ClosureUnderLasserre

end Papers.arxiv_2302_10538
