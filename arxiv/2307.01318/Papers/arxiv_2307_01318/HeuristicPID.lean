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

public import Papers.arxiv_2307_01318.BTDynamicProgramming

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Heuristic Positive-Instance Driven (HPID) Small-Block Theory (Section 4)

This module formalizes Section 4 (`sec:hpid`, `main.tex:675-804`) of Tamaki's paper:

1. The cardinality-then-lexicographic strict total order `SetSizeLexLT` on subsets of a finite
   linearly ordered vertex set (`main.tex:684-686`) and **small blocks** (`IsSmallBlock`,
   `main.tex:692-693`).
2. Full components `fullComponentOfClique H S X` ($B(S, X)$, `main.tex:700-702`), a concrete
   7-vertex chordal counterexample (`nonUniqueMinSepGraph`) disproving the literal uniqueness claim
   for inclusion-minimal separators inside `X ∩ Y` (`main.tex:703-708`), and the sharp uniqueness
   repair (`eq_inter_of_fullComponentOfClique_ne`) when separating `X \ S` from `Y \ S`.
3. The directed graph `hpidEdge H` ($W_H$, `main.tex:710-712`) and an unconditional proof of
   **Proposition (`main.tex:713-736`)**: `W_H` is acyclic (`hpidEdge_acyclic`).
4. Existence of sinks, smallness of sink components (`isSmallBlock_of_sink_component`,
   `main.tex:750`), inductive smallness of cap-sink components
   (`isSmallBlock_of_cap_sink_component`, `main.tex:751-765`), and soundness + completeness of
   small-block bottom-up BT generation (`smallFeasibleGen_univ_iff`, `main.tex:688-694`,
   `main.tex:767-785`).

## Main definitions

- `Papers.arxiv_2307_01318.SetSizeLexLT`, `IsSmallBlock`
- `Papers.arxiv_2307_01318.fullComponentOfClique`, `hpidEdge`
- `Papers.arxiv_2307_01318.nonUniqueMinSepGraph`
- `Papers.arxiv_2307_01318.SmallFeasibleGen`

## Main results

- `Papers.arxiv_2307_01318.nonUniqueMinSepGraph_disproves_literal_uniqueness`: Case-1
  counterexample to `main.tex:703-708`.
- `Papers.arxiv_2307_01318.eq_inter_of_fullComponentOfClique_ne`: sharp uniqueness repair.
- `Papers.arxiv_2307_01318.hpidEdge_acyclic`: Proposition (`main.tex:713-736`), `W_H` is acyclic.
- `Papers.arxiv_2307_01318.smallFeasibleGen_univ_iff`: `SmallFeasibleGen G k Set.univ ↔
  G.treewidth ≤ k`.
-/

public section

namespace Papers.arxiv_2307_01318

open SimpleGraph

/-! ### 1. Size-Lexicographic Order and Small Blocks (`main.tex:684-694`) -/

section SizeLexOrder

variable {V : Type*}

/-- The cardinality-then-lexicographic strict order on subsets of a finite linearly ordered vertex
set `V` (`main.tex:684-686`): `A < B` iff `|A| < |B|`, or `|A| = |B|` and the sorted element list
of `A` is lexicographically smaller than that of `B`. -/
noncomputable def SetSizeLexLT [LinearOrder V] [Finite V] (A B : Set V) : Prop :=
  A.ncard < B.ncard ∨
    (A.ncard = B.ncard ∧
      List.Lex (· < ·)
        ((Set.toFinite A).toFinset.sort (· ≤ ·))
        ((Set.toFinite B).toFinset.sort (· ≤ ·)))

private lemma listLex_irrefl [LinearOrder V] : ∀ l : List V, ¬ List.Lex (· < ·) l l
  | [], h => by cases h
  | _ :: ls, h => by
    cases h with
    | rel hlt => exact lt_irrefl _ hlt
    | cons h' => exact listLex_irrefl ls h'

private lemma listLex_trans [LinearOrder V] :
    ∀ {l₁ l₂ l₃ : List V}, List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ →
      List.Lex (· < ·) l₁ l₃
  | _, _, _, List.Lex.nil, List.Lex.rel _ => List.Lex.nil
  | _, _, _, List.Lex.nil, List.Lex.cons _ => List.Lex.nil
  | _, _, _, List.Lex.rel h₁, List.Lex.rel h₂ => List.Lex.rel (lt_trans h₁ h₂)
  | _, _, _, List.Lex.rel h₁, List.Lex.cons _ => List.Lex.rel h₁
  | _, _, _, List.Lex.cons _, List.Lex.rel h₂ => List.Lex.rel h₂
  | _, _, _, List.Lex.cons h₁, List.Lex.cons h₂ => List.Lex.cons (listLex_trans h₁ h₂)

/-- Irreflexivity of `SetSizeLexLT`. -/
theorem SetSizeLexLT.irrefl [LinearOrder V] [Finite V] (A : Set V) : ¬ SetSizeLexLT A A := by
  rintro (hlt | ⟨-, hlex⟩)
  · exact lt_irrefl _ hlt
  · exact listLex_irrefl _ hlex

/-- Transitivity of `SetSizeLexLT`. -/
theorem SetSizeLexLT.trans [LinearOrder V] [Finite V] {A B C : Set V}
    (hAB : SetSizeLexLT A B) (hBC : SetSizeLexLT B C) : SetSizeLexLT A C := by
  rcases hAB with h1 | ⟨he1, hl1⟩
  · rcases hBC with h2 | ⟨he2, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
  · rcases hBC with h2 | ⟨he2, hl2⟩
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, listLex_trans hl1 hl2⟩

/-- Asymmetry of `SetSizeLexLT`. -/
theorem SetSizeLexLT.asymm [LinearOrder V] [Finite V] {A B : Set V}
    (hAB : SetSizeLexLT A B) : ¬ SetSizeLexLT B A :=
  fun hBA ↦ SetSizeLexLT.irrefl A (hAB.trans hBA)

/-- Strict subset implies `SetSizeLexLT`. -/
theorem SetSizeLexLT.of_ssubset [LinearOrder V] [Finite V] {A B : Set V} (h : A ⊂ B) :
    SetSizeLexLT A B :=
  Or.inl (Set.ncard_lt_ncard h (Set.toFinite B))

/-- Trichotomy of `SetSizeLexLT`: any two distinct subsets are comparable. -/
theorem SetSizeLexLT.trichotomy [LinearOrder V] [Finite V] {A B : Set V} (hne : A ≠ B) :
    SetSizeLexLT A B ∨ SetSizeLexLT B A := by
  rcases lt_trichotomy A.ncard B.ncard with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · let lA := (Set.toFinite A).toFinset.sort (· ≤ ·)
    let lB := (Set.toFinite B).toFinset.sort (· ≤ ·)
    have hneL : lA ≠ lB := by
      intro hEq
      apply hne
      ext x
      have hxA : x ∈ lA ↔ x ∈ A := by
        simp only [lA, Finset.mem_sort, Set.Finite.mem_toFinset]
      have hxB : x ∈ lB ↔ x ∈ B := by
        simp only [lB, Finset.mem_sort, Set.Finite.mem_toFinset]
      rw [← hxA, hEq, hxB]
    have hlen : lA.length = lB.length := by
      rw [Finset.length_sort, Finset.length_sort, ← Set.ncard_eq_toFinset_card,
        ← Set.ncard_eq_toFinset_card]
      exact heq
    have hlex : ∀ (l₁ l₂ : List V), l₁.length = l₂.length → l₁ ≠ l₂ →
        List.Lex (· < ·) l₁ l₂ ∨ List.Lex (· < ·) l₂ l₁ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ hl hne'
        cases l₂ with
        | nil => exact (hne' rfl).elim
        | cons _ _ => simp at hl
      | cons a as ih =>
        intro l₂ hl hne'
        cases l₂ with
        | nil => simp at hl
        | cons b bs =>
          rcases lt_trichotomy a b with hab | rfl | hba
          · exact Or.inl (List.Lex.rel hab)
          · have hne_t : as ≠ bs := fun h ↦ hne' (h ▸ rfl)
            have hl_t : as.length = bs.length := by simpa using hl
            rcases ih bs hl_t hne_t with h1 | h2
            · exact Or.inl (List.Lex.cons h1)
            · exact Or.inr (List.Lex.cons h2)
          · exact Or.inr (List.Lex.rel hba)
    rcases hlex lA lB hlen hneL with h1 | h2
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
  · exact Or.inr (Or.inl hgt)

/-- A block `B` of `G` is **small** if there exists a block `B'` of `G` with `N_G(B') = N_G(B)`
and `B < B'` in the size-lexicographic order (`main.tex:692-693`). -/
def IsSmallBlock [LinearOrder V] [Finite V] (G : SimpleGraph V) (B : Set V) : Prop :=
  IsBlock G B ∧
    ∃ B' : Set V, IsBlock G B' ∧ openNeighborhood G B' = openNeighborhood G B ∧ SetSizeLexLT B B'

/-- Characterization of `IsSmallBlock`. -/
theorem isSmallBlock_iff [LinearOrder V] [Finite V] {G : SimpleGraph V} {B : Set V} :
    IsSmallBlock G B ↔
      IsBlock G B ∧
        ∃ B' : Set V, IsBlock G B' ∧ openNeighborhood G B' = openNeighborhood G B ∧
          SetSizeLexLT B B' := Iff.rfl

end SizeLexOrder

/-! ### 2. Full Components `B(S, X)`, Minimal Triangulations, and Case-1 Disproof -/

section FullComponentAndCounterexample

variable {V : Type*}

/-- For a chordal graph `H`, separator `S`, and clique `X`, `fullComponentOfClique H S X`
(`B(S, X)`, `main.tex:700-702`) is the union of all vertices reachable in `H[Sᶜ]` from `X \ S`.
When `H.IsClique X` and `S ⊂ X`, this is the unique `S`-full component of `H` meeting `X`. -/
def fullComponentOfClique (H : SimpleGraph V) (S X : Set V) : Set V :=
  {v : V | ∃ (hv : v ∉ S) (x : V) (hx : x ∈ X \ S),
    (H.induce Sᶜ).Reachable ⟨x, hx.2⟩ ⟨v, hv⟩}

/-- Membership characterization for `fullComponentOfClique`. -/
theorem mem_fullComponentOfClique_iff {H : SimpleGraph V} {S X : Set V} {v : V} :
    v ∈ fullComponentOfClique H S X ↔
      ∃ (hv : v ∉ S) (x : V) (hx : x ∈ X \ S),
        (H.induce Sᶜ).Reachable ⟨x, hx.2⟩ ⟨v, hv⟩ := Iff.rfl

/-- Every vertex of `X \ S` lies in `fullComponentOfClique H S X`. -/
theorem sdiff_subset_fullComponentOfClique {H : SimpleGraph V} {S X : Set V} :
    X \ S ⊆ fullComponentOfClique H S X :=
  fun x hx ↦ ⟨hx.2, x, hx, .refl _⟩

/-- Whenever `H.IsClique X` and `x ∈ X \ S`, `fullComponentOfClique H S X` equals
`connectedComponentOf H Sᶜ x hx.2`. -/
theorem fullComponentOfClique_eq_connectedComponentOf {H : SimpleGraph V} {S X : Set V}
    (hX : H.IsClique X) {x : V} (hx : x ∈ X \ S) :
    fullComponentOfClique H S X = connectedComponentOf H Sᶜ x hx.2 := by
  ext v
  rw [mem_fullComponentOfClique_iff, mem_connectedComponentOf_iff hx.2]
  constructor
  · rintro ⟨hv, y, hy, hreach⟩
    refine ⟨hv, ?_⟩
    have hxy : (H.induce Sᶜ).Reachable ⟨x, hx.2⟩ ⟨y, hy.2⟩ := by
      by_cases hEq : x = y
      · subst hEq; exact .refl _
      · exact Adj.reachable (G := H.induce Sᶜ) (hX hx.1 hy.1 hEq)
    exact hxy.trans hreach
  · rintro ⟨hv, hreach⟩
    exact ⟨hv, x, hx, hreach⟩

/-- If `H.IsClique X` and `S ⊂ X`, then `fullComponentOfClique H S X` is an `S`-full component of
`H` (`main.tex:700-702`). -/
theorem isFullComponentOf_fullComponentOfClique {H : SimpleGraph V} {S X : Set V}
    (hX : H.IsClique X) (hSX : S ⊂ X) :
    IsFullComponentOf H S (fullComponentOfClique H S X) := by
  obtain ⟨x, hxX, hxS⟩ := Set.exists_of_ssubset hSX
  have hx : x ∈ X \ S := ⟨hxX, hxS⟩
  have hEq := fullComponentOfClique_eq_connectedComponentOf hX hx
  have hcomp : IsConnectedComponentOf H Sᶜ (fullComponentOfClique H S X) := by
    rw [hEq]; exact isConnectedComponentOf_connectedComponentOf H Sᶜ hx.2
  refine isFullComponentOf_iff.mpr
    ⟨hcomp, Set.Subset.antisymm hcomp.openNeighborhood_subset fun s hs ↦ ?_⟩
  refine mem_openNeighborhood_iff.mpr ⟨fun hsC ↦ hcomp.subset hsC hs, x,
    sdiff_subset_fullComponentOfClique hx, hX hxX (hSX.subset hs) fun h ↦ hxS (h ▸ hs)⟩

/-- **Sharp uniqueness repair for `main.tex:703-708`**: if `X` and `Y` are cliques of `H` and
`S ⊆ X ∩ Y` separates `X \ S` from `Y \ S` (i.e. `B(S, X) ≠ B(S, Y)` with `S ⊂ X` and `S ⊂ Y`),
then necessarily `S = X ∩ Y`. -/
theorem eq_inter_of_fullComponentOfClique_ne {H : SimpleGraph V} {S X Y : Set V}
    (hX : H.IsClique X) (hY : H.IsClique Y) (hSX : S ⊂ X) (hSY : S ⊂ Y)
    (hSsub : S ⊆ X ∩ Y) (hne : fullComponentOfClique H S X ≠ fullComponentOfClique H S Y) :
    S = X ∩ Y := by
  refine Set.Subset.antisymm hSsub fun z ⟨hzX, hzY⟩ ↦ ?_
  by_contra hzS
  have hCX := (isFullComponentOf_fullComponentOfClique hX hSX).isConnectedComponentOf
  have hCY := (isFullComponentOf_fullComponentOfClique hY hSY).isConnectedComponentOf
  exact hne (hCX.eq_of_mem hCY (sdiff_subset_fullComponentOfClique ⟨hzX, hzS⟩)
    (sdiff_subset_fullComponentOfClique ⟨hzY, hzS⟩))

/-- In a minimal triangulation `H` of `G`, for any clique `X` of `H`, the connected components of
`G[Xᶜ]` and `H[Xᶜ]` coincide, and share the same open neighborhoods in `G` and `H`. -/
theorem IsMinimalTriangulation.isConnectedComponentOf_compl_iff {G H : SimpleGraph V}
    (hH : IsMinimalTriangulation G H) {X C : Set V} (hXcl : H.IsClique X) :
    IsConnectedComponentOf G Xᶜ C ↔ IsConnectedComponentOf H Xᶜ C := by
  constructor
  · intro hC
    let S := openNeighborhood G C
    have hSX : S ⊆ X := hC.openNeighborhood_subset
    have hScl : H.IsClique S := hXcl.subset hSX
    have hCS : IsConnectedComponentOf G Sᶜ C :=
      isConnectedComponentOf_compl_openNeighborhood hC.connected
    have hantiH := (hH.isAntiCompleteBetween_component hCS hScl).1
    refine isConnectedComponentOf_iff.mpr ⟨hC.subset, ?_,
      isAntiCompleteBetween_iff.mpr fun a ha b hb hab ↦ ?_⟩
    · rw [connected_iff]
      refine ⟨fun a b ↦ ?_, hC.connected.nonempty⟩
      obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hC.connected.preconnected a b)
      exact reachable_induce_iff.mpr ⟨p.map (Hom.ofLE hH.le), fun w hw ↦ by
        have hw' : w ∈ p.support.map (Hom.ofLE hH.le) := by rwa [← Walk.support_map]
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw'
        exact hp z hz⟩
    · exact hantiH.not_adj ha ⟨fun hbS ↦ hb.1 (hSX hbS), hb.2⟩ hab
  · intro hC
    let S := openNeighborhood H C
    have hSX : S ⊆ X := hC.openNeighborhood_subset
    have hScl : H.IsClique S := hXcl.subset hSX
    have hCfullH : IsFullComponentOf H S C :=
      isFullComponentOf_iff.mpr ⟨isConnectedComponentOf_compl_openNeighborhood hC.connected, rfl⟩
    have hCfullG := hH.isFullComponentOf_base hScl hCfullH
    exact isConnectedComponentOf_iff.mpr ⟨hC.subset, hCfullG.isConnectedComponentOf.connected,
      isAntiCompleteBetween_iff.mpr fun a ha b hb hab ↦ hC.antiComplete.not_adj ha hb (hH.le hab)⟩

/-- In a minimal triangulation `H` of `G`, for any clique `X` of `H` and component `C` of `H[Xᶜ]`,
`openNeighborhood G C = openNeighborhood H C`. -/
theorem IsMinimalTriangulation.openNeighborhood_eq_of_component {G H : SimpleGraph V}
    (hH : IsMinimalTriangulation G H) {X C : Set V} (hXcl : H.IsClique X)
    (hC : IsConnectedComponentOf H Xᶜ C) :
    openNeighborhood G C = openNeighborhood H C := by
  let S := openNeighborhood H C
  have hScl : H.IsClique S := hXcl.subset hC.openNeighborhood_subset
  have hCfullH : IsFullComponentOf H S C :=
    isFullComponentOf_iff.mpr ⟨isConnectedComponentOf_compl_openNeighborhood hC.connected, rfl⟩
  exact (hH.isFullComponentOf_base hScl hCfullH).openNeighborhood_eq

/-- Concrete 7-vertex chordal graph with maximal cliques `X = {0,1,2,3}`, `Y = {0,1,2,4}`,
`W₁ = {0,1,5}`, and `W₂ = {1,2,6}` (Case-1 counterexample to literal uniqueness of inclusion-minimal
separators inside `X ∩ Y` in `main.tex:703-708`). -/
def nonUniqueMinSepGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧
      ((u.val ≤ 3 ∧ v.val ≤ 3) ∨
       ((u.val ≤ 2 ∨ u.val = 4) ∧ (v.val ≤ 2 ∨ v.val = 4)) ∨
       ((u.val ≤ 1 ∨ u.val = 5) ∧ (v.val ≤ 1 ∨ v.val = 5)) ∨
       ((u.val = 1 ∨ u.val = 2 ∨ u.val = 6) ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 6)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm,
    h.imp (fun ⟨a, b⟩ ↦ ⟨b, a⟩)
      (fun h₁ ↦ h₁.imp (fun ⟨a, b⟩ ↦ ⟨b, a⟩)
        (fun h₂ ↦ h₂.imp (fun ⟨a, b⟩ ↦ ⟨b, a⟩) (fun ⟨a, b⟩ ↦ ⟨b, a⟩)))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- **Case-1 Disproof (`main.tex:703-708`)**: on the connected chordal graph
`nonUniqueMinSepGraph : SimpleGraph (Fin 7)`, the maximal cliques `X = {0,1,2,3}` and
`Y = {0,1,2,4}` have minimal separator intersection `X ∩ Y = {0,1,2}`, yet `{0,1}` and `{1,2}` are
two distinct inclusion-minimal minimal separators of `nonUniqueMinSepGraph` contained in `X ∩ Y`.
-/
theorem nonUniqueMinSepGraph_disproves_literal_uniqueness :
    let H := nonUniqueMinSepGraph
    let X : Set (Fin 7) := {0, 1, 2, 3}
    let Y : Set (Fin 7) := {0, 1, 2, 4}
    let S₁ : Set (Fin 7) := {0, 1}
    let S₂ : Set (Fin 7) := {1, 2}
    H.IsChordal ∧
      Maximal H.IsClique X ∧ Maximal H.IsClique Y ∧
      IsMinimalSeparator H (X ∩ Y) ∧
      S₁ ⊆ X ∩ Y ∧ S₂ ⊆ X ∩ Y ∧ S₁ ≠ S₂ ∧
      Minimal (IsMinimalSeparator H) S₁ ∧ Minimal (IsMinimalSeparator H) S₂ := by
  let H := nonUniqueMinSepGraph
  let X : Set (Fin 7) := {0, 1, 2, 3}
  let Y : Set (Fin 7) := {0, 1, 2, 4}
  let S₁ : Set (Fin 7) := {0, 1}
  let S₂ : Set (Fin 7) := {1, 2}
  have hH_chordal : H.IsChordal := by
    let T : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, hne⟩ | ⟨h0, hne⟩ <;> exact hne h0⟩ }
    let bag : Fin 4 → Set (Fin 7) := fun i ↦
      match i with
      | ⟨0, _⟩ => {u : Fin 7 | u.val ≤ 3}
      | ⟨1, _⟩ => {u : Fin 7 | u.val ≤ 2 ∨ u.val = 4}
      | ⟨2, _⟩ => {u : Fin 7 | u.val ≤ 1 ∨ u.val = 5}
      | ⟨3, _⟩ => {u : Fin 7 | u.val = 1 ∨ u.val = 2 ∨ u.val = 6}
    have hT_tree : T.IsTree := by
      have hconn : T.Connected := by
        rw [connected_iff]
        refine ⟨fun a b ↦ ?_, ⟨0⟩⟩
        have hto0 : ∀ x : Fin 4, T.Reachable x 0 := fun x ↦ by
          by_cases hx : x = 0
          · subst hx; exact .refl _
          · exact Adj.reachable (Or.inr ⟨rfl, hx⟩)
        exact (hto0 a).trans (hto0 b).symm
      refine ⟨hconn, fun u c hc ↦ ?_⟩
      have h3 := hc.three_le_length
      have hne0 : ∃ k : ℕ, k < c.length ∧ c.getVert k = 0 := by
        by_contra hno; push Not at hno
        have h0 := hno 0 (by omega)
        have h1 := hno 1 (by omega)
        have hadj := c.adj_getVert_succ (i := 0) (by omega)
        rcases hadj with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact h0 ha
        · exact h1 hb
      obtain ⟨k, hk, hkeq⟩ := hne0
      have h0mem : (0 : Fin 4) ∈ c.support := hkeq ▸ c.getVert_mem_support k
      let cr := c.rotate 0 h0mem
      have hcr : cr.IsCycle := hc.rotate h0mem
      have h3' := hcr.three_le_length
      have hadj12 : T.Adj (cr.getVert 1) (cr.getVert 2) := cr.adj_getVert_succ (i := 1) (by omega)
      have h1ne0 : cr.getVert 1 ≠ 0 := fun h ↦ by
        have := (hcr.getVert_endpoint_iff (i := 1) (by omega)).mp h; omega
      have h2ne0 : cr.getVert 2 ≠ 0 := fun h ↦ by
        have := (hcr.getVert_endpoint_iff (i := 2) (by omega)).mp h; omega
      rcases hadj12 with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact h1ne0 ha
      · exact h2ne0 hb
    have hTD : H.IsTreeDecomposition T bag := by
      refine ⟨hT_tree, ?_, ?_, ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases h3 : v.val ≤ 3
        · exact ⟨0, h3⟩
        · by_cases h4 : v.val = 4
          · exact ⟨1, Or.inr h4⟩
          · by_cases h5 : v.val = 5
            · exact ⟨2, Or.inr h5⟩
            · exact ⟨3, Or.inr (Or.inr (by omega))⟩
      · intro u v huv
        rcases huv with ⟨-, h1 | h2 | h3 | h4⟩
        · exact ⟨0, h1.1, h1.2⟩
        · exact ⟨1, h2.1, h2.2⟩
        · exact ⟨2, h3.1, h3.2⟩
        · exact ⟨3, h4.1, h4.2⟩
      · intro v ⟨a, ha⟩ ⟨b, hb⟩
        have hstep : ∀ (x : Fin 4) (hx : v ∈ bag x) (h0 : v ∈ bag 0),
            (T.induce {i | v ∈ bag i}).Reachable ⟨x, hx⟩ ⟨0, h0⟩ := by
          intro x hx h0
          by_cases hx0 : x = 0
          · subst hx0; exact .refl _
          · exact Adj.reachable (G := T.induce {i | v ∈ bag i}) (Or.inr ⟨rfl, hx0⟩)
        by_cases h3 : v.val ≤ 3
        · exact (hstep a ha h3).trans (hstep b hb h3).symm
        · have hab : a = b := by
            fin_cases a <;> fin_cases b <;>
              (try rfl) <;>
              (dsimp only [bag, Set.mem_ofPred_eq] at ha hb; omega)
          subst hab; exact .refl _
    exact hTD.isChordal_of_forall_isClique fun i u hu v hv hne ↦ by
      fin_cases i
      · exact ⟨hne, Or.inl ⟨hu, hv⟩⟩
      · exact ⟨hne, Or.inr (Or.inl ⟨hu, hv⟩)⟩
      · exact ⟨hne, Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))⟩
      · exact ⟨hne, Or.inr (Or.inr (Or.inr ⟨hu, hv⟩))⟩
  have hXval : ∀ u : Fin 7, u ∈ X ↔ u.val ≤ 3 := fun u ↦ by
    fin_cases u <;> simp [X]
  have hYval : ∀ u : Fin 7, u ∈ Y ↔ u.val ≤ 2 ∨ u.val = 4 := fun u ↦ by
    fin_cases u <;> simp [Y]
  have hXmax : Maximal H.IsClique X := by
    refine ⟨fun u hu v hv hne ↦ ⟨hne, Or.inl ⟨(hXval u).mp hu, (hXval v).mp hv⟩⟩,
      fun Z hZ hXZ z hz ↦ ?_⟩
    by_contra hzX
    have hz3 : ¬ z.val ≤ 3 := fun h ↦ hzX ((hXval z).mpr h)
    have h3Z : (3 : Fin 7) ∈ Z := hXZ (by simp [X])
    have hne : z ≠ 3 := fun h ↦ hz3 (by simp [h])
    have hadj := hZ hz h3Z hne
    rcases hadj with ⟨-, h1 | h2 | h3 | h4⟩ <;> omega
  have hYmax : Maximal H.IsClique Y := by
    refine ⟨fun u hu v hv hne ↦ ⟨hne, Or.inr (Or.inl ⟨(hYval u).mp hu, (hYval v).mp hv⟩)⟩,
      fun Z hZ hYZ z hz ↦ ?_⟩
    by_contra hzY
    have hz4 : ¬ (z.val ≤ 2 ∨ z.val = 4) := fun h ↦ hzY ((hYval z).mpr h)
    have h4Z : (4 : Fin 7) ∈ Z := hYZ (by simp [Y])
    have hne : z ≠ 4 := fun h ↦ hz4 (Or.inr (by simp [h]))
    have hadj := hZ hz h4Z hne
    rcases hadj with ⟨-, h1 | h2 | h3 | h4⟩ <;> omega
  have hXY_eq : X ∩ Y = ({0, 1, 2} : Set (Fin 7)) := by
    ext v; fin_cases v <;> simp [X, Y]
  have hmin_sep_34 : IsMinimalSeparator H (X ∩ Y) := by
    rw [hXY_eq]
    refine isMinimalSeparator_iff.mpr ⟨3, 4, ?_, fun S hSsub hSsep ↦ ?_⟩
    · refine isVertexSep_iff.mpr ⟨by simp, by simp, fun p ↦ ?_⟩
      cases p with
      | @cons _ w _ h3w _ =>
        have hw : w ∈ ({0, 1, 2} : Set (Fin 7)) := by
          fin_cases w <;> simp_all [H, nonUniqueMinSepGraph]
        exact ⟨w, by simp, hw⟩
    · refine Set.Subset.antisymm hSsub fun s hs ↦ ?_
      by_contra hsS
      have h3s : H.Adj 3 s := by fin_cases s <;> simp_all [H, nonUniqueMinSepGraph]
      have hs4 : H.Adj s 4 := by fin_cases s <;> simp_all [H, nonUniqueMinSepGraph]
      obtain ⟨w, hw, hwS⟩ := (isVertexSep_iff.mp hSsep).2.2 (.cons h3s (.cons hs4 .nil))
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (isVertexSep_iff.mp hSsep).1 hwS
      · exact hsS hwS
      · exact (isVertexSep_iff.mp hSsep).2.1 hwS
  have hS₁_minsep : IsMinimalSeparator H S₁ := by
    refine isMinimalSeparator_iff.mpr ⟨5, 3, ?_, fun S hSsub hSsep ↦ ?_⟩
    · refine isVertexSep_iff.mpr ⟨by simp [S₁], by simp [S₁], fun p ↦ ?_⟩
      cases p with
      | @cons _ w _ h5w _ =>
        have hw : w ∈ S₁ := by fin_cases w <;> simp_all [H, nonUniqueMinSepGraph, S₁]
        exact ⟨w, by simp, hw⟩
    · refine Set.Subset.antisymm hSsub fun s hs ↦ ?_
      by_contra hsS
      have h5s : H.Adj 5 s := by fin_cases s <;> simp_all [H, nonUniqueMinSepGraph, S₁]
      have hs3 : H.Adj s 3 := by fin_cases s <;> simp_all [H, nonUniqueMinSepGraph, S₁]
      obtain ⟨w, hw, hwS⟩ := (isVertexSep_iff.mp hSsep).2.2 (.cons h5s (.cons hs3 .nil))
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (isVertexSep_iff.mp hSsep).1 hwS
      · exact hsS hwS
      · exact (isVertexSep_iff.mp hSsep).2.1 hwS
  have hS₂_minsep : IsMinimalSeparator H S₂ := by
    refine isMinimalSeparator_iff.mpr ⟨6, 3, ?_, fun S hSsub hSsep ↦ ?_⟩
    · refine isVertexSep_iff.mpr ⟨by simp [S₂], by simp [S₂], fun p ↦ ?_⟩
      cases p with
      | @cons _ w _ h6w _ =>
        have hw : w ∈ S₂ := by fin_cases w <;> simp_all [H, nonUniqueMinSepGraph, S₂]
        exact ⟨w, by simp, hw⟩
    · refine Set.Subset.antisymm hSsub fun s hs ↦ ?_
      by_contra hsS
      have h6s : H.Adj 6 s := by fin_cases s <;> simp_all [H, nonUniqueMinSepGraph, S₂]
      have hs3 : H.Adj s 3 := by fin_cases s <;> simp_all [H, nonUniqueMinSepGraph, S₂]
      obtain ⟨w, hw, hwS⟩ := (isVertexSep_iff.mp hSsep).2.2 (.cons h6s (.cons hs3 .nil))
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (isVertexSep_iff.mp hSsep).1 hwS
      · exact hsS hwS
      · exact (isVertexSep_iff.mp hSsep).2.1 hwS
  have hadj1 : ∀ x : Fin 7, x ≠ 1 → H.Adj x 1 := fun x hx ↦
    ⟨hx, by have := x.isLt; dsimp only [Fin.val_one]; omega⟩
  have hadj0 : ∀ x : Fin 7, x.val ≤ 5 → x ≠ 0 → H.Adj x 0 := fun x hx5 hx0 ↦
    ⟨hx0, by dsimp only [Fin.val_zero]; omega⟩
  have hno_small_sep : ∀ S : Set (Fin 7), S.ncard ≤ 1 → ¬ IsMinimalSeparator H S := by
    intro S hcard hS
    obtain ⟨u, v, huv⟩ := isMinimalSeparator_iff.mp hS
    have hnot_sep : ∀ s : Fin 7, ¬ H.IsVertexSep u v {s} := by
      intro s hsep
      have hus : u ≠ s := fun h ↦ (isVertexSep_iff.mp hsep).1 (h ▸ rfl)
      have hvs : v ≠ s := fun h ↦ (isVertexSep_iff.mp hsep).2.1 (h ▸ rfl)
      have hreach_to : ∃ t : Fin 7, ∀ x : Fin 7, x ≠ s →
          ∃ p : H.Walk x t, ∀ w ∈ p.support, w ≠ s := by
        by_cases hs1 : s = 1
        · subst hs1
          refine ⟨0, fun x hxs ↦ ?_⟩
          by_cases hx0 : x = 0
          · subst hx0
            exact ⟨.nil, fun w hw ↦ by
              simp only [Walk.support_nil, List.mem_singleton] at hw
              subst hw; decide⟩
          · by_cases hx6 : x = 6
            · subst hx6
              have h62 : H.Adj 6 2 := ⟨by decide, Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))⟩
              have h20 : H.Adj 2 0 := hadj0 2 (by decide) (by decide)
              refine ⟨.cons h62 (.cons h20 .nil), fun w hw ↦ ?_⟩
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hw
              rcases hw with rfl | rfl | rfl <;> decide
            · have hx5 : x.val ≤ 5 := by
                have := x.isLt
                have : x.val ≠ 6 := fun h ↦ hx6 (Fin.ext h)
                omega
              refine ⟨.cons (hadj0 x hx5 hx0) .nil, fun w hw ↦ ?_⟩
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hw
              rcases hw with rfl | rfl
              · exact hxs
              · decide
        · refine ⟨1, fun x hxs ↦ ?_⟩
          by_cases hx1 : x = 1
          · subst hx1
            exact ⟨.nil, fun w hw ↦ by
              simp only [Walk.support_nil, List.mem_singleton] at hw
              exact hw ▸ Ne.symm hs1⟩
          · refine ⟨.cons (hadj1 x hx1) .nil, fun w hw ↦ ?_⟩
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hw
            rcases hw with rfl | rfl
            · exact hxs
            · exact Ne.symm hs1
      obtain ⟨t, ht⟩ := hreach_to
      obtain ⟨pu, hpu⟩ := ht u hus
      obtain ⟨pv, hpv⟩ := ht v hvs
      obtain ⟨w, hw, hws⟩ := (isVertexSep_iff.mp hsep).2.2 (pu.append pv.reverse)
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
      rcases hw with hwu | hwv
      · exact hpu w hwu hws
      · exact hpv w hwv hws
    by_cases hE : S = ∅
    · subst hE
      have hreach : H.Reachable u v := by
        have h1 : ∀ x : Fin 7, H.Reachable x 1 := fun x ↦
          if hx : x = 1 then hx ▸ .refl _ else Adj.reachable (hadj1 x hx)
        exact (h1 u).trans (h1 v).symm
      obtain ⟨p⟩ := hreach
      obtain ⟨_, _, hwE⟩ := (isVertexSep_iff.mp huv.1).2.2 p
      exact hwE
    · obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr hE
      have hEq : S = {s} := Set.Subset.antisymm (fun x hx ↦ by
        by_contra hxs
        have hpair : ({s, x} : Set (Fin 7)) ⊆ S := Set.pair_subset hs hx
        have h2 : ({s, x} : Set (Fin 7)).ncard = 2 := Set.ncard_pair (Ne.symm hxs)
        have hle := Set.ncard_le_ncard hpair (Set.toFinite S)
        omega) (Set.singleton_subset_iff.mpr hs)
      exact hnot_sep s (hEq ▸ huv.1)
  have hS₁_minimal : Minimal (IsMinimalSeparator H) S₁ := by
    refine ⟨hS₁_minsep, fun T hT hTsub ↦ ?_⟩
    by_contra hnot
    have hssub : T ⊂ S₁ := ⟨hTsub, hnot⟩
    have hcard : T.ncard < S₁.ncard := Set.ncard_lt_ncard hssub (Set.toFinite S₁)
    have h2 : S₁.ncard = 2 := Set.ncard_pair (by decide)
    exact hno_small_sep T (by omega) hT
  have hS₂_minimal : Minimal (IsMinimalSeparator H) S₂ := by
    refine ⟨hS₂_minsep, fun T hT hTsub ↦ ?_⟩
    by_contra hnot
    have hssub : T ⊂ S₂ := ⟨hTsub, hnot⟩
    have hcard : T.ncard < S₂.ncard := Set.ncard_lt_ncard hssub (Set.toFinite S₂)
    have h2 : S₂.ncard = 2 := Set.ncard_pair (by decide)
    exact hno_small_sep T (by omega) hT
  refine ⟨hH_chordal, hXmax, hYmax, hmin_sep_34, ?_, ?_, ?_, hS₁_minimal, hS₂_minimal⟩
  · rw [hXY_eq]
    rintro v (rfl | rfl) <;> simp
  · rw [hXY_eq]
    rintro v (rfl | rfl) <;> simp
  · intro hEq
    have h0 : (0 : Fin 7) ∈ ({1, 2} : Set (Fin 7)) :=
      hEq ▸ (show (0 : Fin 7) ∈ ({0, 1} : Set (Fin 7)) by simp)
    simp at h0

end FullComponentAndCounterexample

/-! ### 3. The HPID Digraph `W_H`, Acyclicity, and Small-Block Completeness (`main.tex:710-785`) -/

section HPIDDigraph

variable {V : Type*}

/-- The directed edge relation of the HPID digraph `W_H` on maximal cliques `Π(H)` of a finite
chordal graph `H` (`main.tex:710-712`, under the sharp separating-intersection definition):
`X → Y` iff `X, Y ∈ Π(H)` and `B(X ∩ Y, X) < B(X ∩ Y, Y)` in `SetSizeLexLT`. -/
def hpidEdge [LinearOrder V] [Finite V] (H : SimpleGraph V) (X Y : Set V) : Prop :=
  Maximal H.IsClique X ∧ Maximal H.IsClique Y ∧
    SetSizeLexLT (fullComponentOfClique H (X ∩ Y) X) (fullComponentOfClique H (X ∩ Y) Y)

/-- Characterization of `hpidEdge`. -/
theorem hpidEdge_iff [LinearOrder V] [Finite V] {H : SimpleGraph V} {X Y : Set V} :
    hpidEdge H X Y ↔
      Maximal H.IsClique X ∧ Maximal H.IsClique Y ∧
        SetSizeLexLT (fullComponentOfClique H (X ∩ Y) X) (fullComponentOfClique H (X ∩ Y) Y) :=
  Iff.rfl

/-- Every edge `X → Y` of `W_H` has `X ≠ Y`, `X ∩ Y` a minimal separator of `H`, and disjoint
full components `B(X ∩ Y, X)` and `B(X ∩ Y, Y)`. -/
theorem hpidEdge.props [LinearOrder V] [Finite V] {H : SimpleGraph V} {X Y : Set V}
    (h : hpidEdge H X Y) :
    X ≠ Y ∧ X ∩ Y ⊂ X ∧ X ∩ Y ⊂ Y ∧
      IsFullComponentOf H (X ∩ Y) (fullComponentOfClique H (X ∩ Y) X) ∧
      IsFullComponentOf H (X ∩ Y) (fullComponentOfClique H (X ∩ Y) Y) ∧
      Disjoint (fullComponentOfClique H (X ∩ Y) X) (fullComponentOfClique H (X ∩ Y) Y) ∧
      IsMinimalSeparator H (X ∩ Y) := by
  have hne : X ≠ Y := fun hEq ↦ by subst hEq; exact SetSizeLexLT.irrefl _ h.2.2
  have hSX : X ∩ Y ⊂ X := ⟨Set.inter_subset_left, fun hsub ↦
    hne (Set.Subset.antisymm (hsub.trans Set.inter_subset_right)
      (h.1.le_of_ge h.2.1.prop (hsub.trans Set.inter_subset_right)))⟩
  have hSY : X ∩ Y ⊂ Y := ⟨Set.inter_subset_right, fun hsub ↦
    hne (Set.Subset.antisymm
      (h.2.1.le_of_ge h.1.prop (hsub.trans Set.inter_subset_left))
      (hsub.trans Set.inter_subset_left))⟩
  have hCX := isFullComponentOf_fullComponentOfClique h.1.prop hSX
  have hCY := isFullComponentOf_fullComponentOfClique h.2.1.prop hSY
  have hneC : fullComponentOfClique H (X ∩ Y) X ≠ fullComponentOfClique H (X ∩ Y) Y := fun hEq ↦
    SetSizeLexLT.irrefl _ (hEq ▸ h.2.2)
  have hdisj : Disjoint (fullComponentOfClique H (X ∩ Y) X) (fullComponentOfClique H (X ∩ Y) Y) :=
    (hCX.isConnectedComponentOf.eq_or_disjoint hCY.isConnectedComponentOf).resolve_left hneC
  have hsep : IsMinimalSeparator H (X ∩ Y) :=
    isMinimalSeparator_iff_exists_two_isFullComponentOf.mpr ⟨_, _, hCX, hCY, hdisj⟩
  exact ⟨hne, hSX, hSY, hCX, hCY, hdisj, hsep⟩

/-- **Proposition (`main.tex:713-736`)**: the directed graph `W_H` is acyclic (has no directed
cycle of any length `≥ 1`). -/
theorem hpidEdge_acyclic [LinearOrder V] [Finite V] {H : SimpleGraph V} :
    ∀ (X : Set V), ¬ Relation.TransGen (hpidEdge H) X X := by
  classical
  have hno_cyc : ∀ m : ℕ, 1 ≤ m →
      ∀ f : ℕ → Set V, (∀ j < m, hpidEdge H (f j) (f (j + 1))) → f m ≠ f 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm1 f hstep hclosed
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        have h0 := hstep 0 (by omega)
        rw [hclosed] at h0
        exact SetSizeLexLT.irrefl _ h0.2.2
      by_cases hm_eq2 : m = 2
      · subst hm_eq2
        have h0 := hstep 0 (by omega)
        have h1 := hstep 1 (by omega)
        have h1lt := h1.2.2
        rw [hclosed, Set.inter_comm] at h1lt
        exact h0.2.2.asymm h1lt
      have h01 := hstep 0 (by omega)
      obtain ⟨_, hSX0, hSX1, hCX0, hCX1, hdisj01, _⟩ := h01.props
      let S := f 0 ∩ f 1
      let B0 := fullComponentOfClique H S (f 0)
      let B1 := fullComponentOfClique H S (f 1)
      have hX1_not_sub : ¬ f 1 ⊆ B0 ∪ S := by
        intro hsub
        obtain ⟨x, hx1, hxS⟩ := Set.exists_of_ssubset hSX1
        have hxB1 : x ∈ B1 := sdiff_subset_fullComponentOfClique ⟨hx1, hxS⟩
        have hxB0 : x ∈ B0 := (hsub hx1).resolve_right hxS
        exact Set.disjoint_left.mp hdisj01 hxB0 hxB1
      have hXm_sub : f m ⊆ B0 ∪ S := by
        rw [hclosed]
        intro x hx
        by_cases hxS : x ∈ S
        · exact Or.inr hxS
        · exact Or.inl (sdiff_subset_fullComponentOfClique ⟨hx, hxS⟩)
      have hex_i : ∃ i : ℕ, 1 ≤ i ∧ i < m ∧ ¬ f i ⊆ B0 ∪ S ∧ f (i + 1) ⊆ B0 ∪ S := by
        have haux : ∀ k : ℕ, 1 ≤ k → k ≤ m → ¬ f k ⊆ B0 ∪ S →
            ∃ i : ℕ, k ≤ i ∧ i < m ∧ ¬ f i ⊆ B0 ∪ S ∧ f (i + 1) ⊆ B0 ∪ S := by
          intro k
          induction hrem : m - k generalizing k with
          | zero =>
            intro hk1 hkm hnot
            have : k = m := by omega
            subst this; exact (hnot hXm_sub).elim
          | succ r ihr =>
            intro hk1 hkm hnot
            by_cases hnext : f (k + 1) ⊆ B0 ∪ S
            · exact ⟨k, le_rfl, by omega, hnot, hnext⟩
            · obtain ⟨i, hki, him, hi1, hi2⟩ := ihr (k + 1) (by omega) (by omega) (by omega) hnext
              exact ⟨i, by omega, him, hi1, hi2⟩
        exact haux 1 le_rfl (by omega) hX1_not_sub
      obtain ⟨i, hi1, him, hXi_not, hXi1_sub⟩ := hex_i
      have hstep_i := hstep i him
      obtain ⟨_, hS'Xi, hS'Xi1, hC'Xi, hC'Xi1, hdisj_i, _⟩ := hstep_i.props
      let S' := f i ∩ f (i + 1)
      let B'i := fullComponentOfClique H S' (f i)
      let B'i1 := fullComponentOfClique H S' (f (i + 1))
      have hXi_disj_B0 : Disjoint (f i) B0 := by
        obtain ⟨z, hzXi, hzNot⟩ := Set.not_subset.mp hXi_not
        refine Set.disjoint_left.mpr fun x hxXi hxB0 ↦ ?_
        have hxz : x ≠ z := fun h ↦ hzNot (Or.inl (h ▸ hxB0))
        have hadj : H.Adj x z := hstep_i.1.prop hxXi hzXi hxz
        exact hCX0.isConnectedComponentOf.antiComplete.not_adj hxB0
          ⟨fun hzS ↦ hzNot (Or.inr hzS), fun hzB0 ↦ hzNot (Or.inl hzB0)⟩ hadj
      have hS'_sub_S : S' ⊆ S := fun x ⟨hxXi, hxXi1⟩ ↦
        (hXi1_sub hxXi1).resolve_left fun hxB0 ↦ Set.disjoint_left.mp hXi_disj_B0 hxXi hxB0
      have hXi1_meet_B0 : (f (i + 1) ∩ B0).Nonempty := by
        by_contra hE
        have hXi1_sub_S : f (i + 1) ⊆ S := fun x hx ↦
          (hXi1_sub hx).resolve_left fun hxB0 ↦ hE ⟨x, hx, hxB0⟩
        have hEq0 : f (i + 1) = f 0 :=
          Set.Subset.antisymm (hXi1_sub_S.trans Set.inter_subset_left)
            (hstep_i.2.1.le_of_ge h01.1.prop (hXi1_sub_S.trans Set.inter_subset_left))
        have hsub0 : f 0 ⊆ S := hEq0 ▸ hXi1_sub_S
        exact hSX0.2 hsub0
      obtain ⟨a₀, ha₀_Xi1, ha₀_B0⟩ := hXi1_meet_B0
      have ha₀_notS' : a₀ ∉ S' := fun h ↦ hCX0.disjoint_sep.le_bot ⟨ha₀_B0, hS'_sub_S h⟩
      have hB0_sub_B'i1 : B0 ⊆ B'i1 := by
        have hB0_sub_compl : B0 ⊆ S'ᶜ := fun x hxB0 hxS' ↦
          hCX0.disjoint_sep.le_bot ⟨hxB0, hS'_sub_S hxS'⟩
        exact hC'Xi1.isConnectedComponentOf.subset_of_connected
          hCX0.isConnectedComponentOf.connected hB0_sub_compl
          ⟨a₀, sdiff_subset_fullComponentOfClique ⟨ha₀_Xi1, ha₀_notS'⟩, ha₀_B0⟩
      have hedge_to_1 : i ≥ 2 ∧ hpidEdge H (f i) (f 1) := by
        by_cases hS'eqS : S' = S
        · have hB'i1_eq_B0 : B'i1 = B0 := by
            have hC'Xi1' : IsConnectedComponentOf H Sᶜ B'i1 :=
              hS'eqS ▸ hC'Xi1.isConnectedComponentOf
            exact hC'Xi1'.eq_of_mem hCX0.isConnectedComponentOf
              (sdiff_subset_fullComponentOfClique ⟨ha₀_Xi1, ha₀_notS'⟩) ha₀_B0
          have hB'i_lt_B1 : SetSizeLexLT B'i B1 := by
            have hlt_i : SetSizeLexLT B'i B'i1 := hstep_i.2.2
            exact (hB'i1_eq_B0 ▸ hlt_i).trans h01.2.2
          have hi_ne1 : i ≠ 1 := by
            intro hiEq; subst hiEq
            have hEqB : B'i = B1 := by
              change fullComponentOfClique H S' (f 1) = fullComponentOfClique H S (f 1)
              rw [hS'eqS]
            exact SetSizeLexLT.irrefl B1 (hEqB ▸ hB'i_lt_B1)
          have hS_eq_inter : S = f i ∩ f 1 := by
            refine Set.Subset.antisymm (fun x hx ↦ ⟨(hS'eqS.symm ▸ hx).1, hx.2⟩)
              fun x ⟨hxi, hx1⟩ ↦ ?_
            by_contra hxS
            have hxB1 : x ∈ B1 := sdiff_subset_fullComponentOfClique ⟨hx1, hxS⟩
            have hxB'i : x ∈ B'i := sdiff_subset_fullComponentOfClique ⟨hxi, hS'eqS.symm ▸ hxS⟩
            have hC'Xi' : IsConnectedComponentOf H Sᶜ B'i := hS'eqS ▸ hC'Xi.isConnectedComponentOf
            have hEq : B'i = B1 := hC'Xi'.eq_of_mem hCX1.isConnectedComponentOf hxB'i hxB1
            exact SetSizeLexLT.irrefl B1 (hEq ▸ hB'i_lt_B1)
          refine ⟨by omega, hstep_i.1, h01.2.1, ?_⟩
          rw [← hS_eq_inter]
          have hEq1 : fullComponentOfClique H S (f i) = B'i := by
            change fullComponentOfClique H S (f i) = fullComponentOfClique H S' (f i)
            rw [hS'eqS]
          rw [hEq1]
          exact hB'i_lt_B1
        · obtain ⟨s, hsS, hsS'⟩ := Set.exists_of_ssubset
            ⟨hS'_sub_S, fun h ↦ hS'eqS (Set.Subset.antisymm hS'_sub_S h)⟩
          have hs_in_B'i1 : s ∈ B'i1 := by
            obtain ⟨_, b₀, hb₀, hb₀s⟩ :=
              mem_openNeighborhood_iff.mp (hCX0.openNeighborhood_eq.symm.subset hsS)
            have hb₀_in : b₀ ∈ B'i1 := hB0_sub_B'i1 hb₀
            by_contra hsNot
            exact hC'Xi1.isConnectedComponentOf.antiComplete.not_adj hb₀_in ⟨hsS', hsNot⟩ hb₀s
          have hB1_sub_B'i1 : B1 ⊆ B'i1 := by
            obtain ⟨_, b₁, hb₁, hb₁s⟩ :=
              mem_openNeighborhood_iff.mp (hCX1.openNeighborhood_eq.symm.subset hsS)
            have hb₁_notS' : b₁ ∉ S' := fun h ↦ hCX1.disjoint_sep.le_bot ⟨hb₁, hS'_sub_S h⟩
            have hb₁_in : b₁ ∈ B'i1 := by
              by_contra hb₁Not
              exact hC'Xi1.isConnectedComponentOf.antiComplete.not_adj
                hs_in_B'i1 ⟨hb₁_notS', hb₁Not⟩ hb₁s.symm
            have hB1_sub_compl : B1 ⊆ S'ᶜ := fun x hxB1 hxS' ↦
              hCX1.disjoint_sep.le_bot ⟨hxB1, hS'_sub_S hxS'⟩
            exact hC'Xi1.isConnectedComponentOf.subset_of_connected
              hCX1.isConnectedComponentOf.connected hB1_sub_compl ⟨b₁, hb₁_in, hb₁⟩
          obtain ⟨x₁, hx₁_f1, hx₁_notS⟩ := Set.exists_of_ssubset hSX1
          have hx₁_B1 : x₁ ∈ B1 := sdiff_subset_fullComponentOfClique ⟨hx₁_f1, hx₁_notS⟩
          have hx₁_notS' : x₁ ∉ S' := fun h ↦ hx₁_notS (hS'_sub_S h)
          have hS'_ssub_f1 : S' ⊂ f 1 :=
            ⟨hS'_sub_S.trans Set.inter_subset_right, fun h ↦ hx₁_notS' (h hx₁_f1)⟩
          have hB'f1_eq : fullComponentOfClique H S' (f 1) = B'i1 :=
            (isFullComponentOf_fullComponentOfClique
              h01.2.1.prop hS'_ssub_f1).isConnectedComponentOf.eq_of_mem
              hC'Xi1.isConnectedComponentOf
              (sdiff_subset_fullComponentOfClique ⟨hx₁_f1, hx₁_notS'⟩) (hB1_sub_B'i1 hx₁_B1)
          have hi_ne1 : i ≠ 1 := by
            intro hiEq; subst hiEq
            exact Set.disjoint_left.mp hdisj_i
              (sdiff_subset_fullComponentOfClique ⟨hx₁_f1, hx₁_notS'⟩) (hB1_sub_B'i1 hx₁_B1)
          have hS'_eq_inter : S' = f i ∩ f 1 := by
            refine Set.Subset.antisymm (fun x hx ↦ ⟨hx.1, (hS'_sub_S hx).2⟩)
              fun x ⟨hxi, hx1⟩ ↦ ?_
            by_contra hxS'
            have hx_in_B'i : x ∈ B'i := sdiff_subset_fullComponentOfClique ⟨hxi, hxS'⟩
            have hx_in_B'i1 : x ∈ B'i1 := hB'f1_eq ▸ sdiff_subset_fullComponentOfClique ⟨hx1, hxS'⟩
            exact Set.disjoint_left.mp hdisj_i hx_in_B'i hx_in_B'i1
          refine ⟨by omega, hstep_i.1, h01.2.1, ?_⟩
          rw [← hS'_eq_inter, hB'f1_eq]
          exact hstep_i.2.2
      obtain ⟨hi2, hedge_i1⟩ := hedge_to_1
      let g : ℕ → Set V := fun j ↦ if j < i then f (j + 1) else f 1
      have hg_step : ∀ j < i, hpidEdge H (g j) (g (j + 1)) := by
        intro j hj
        by_cases hj' : j + 1 < i
        · simp only [g, hj, hj', ↓reduceIte]; exact hstep (j + 1) (by omega)
        · have hjeq : j + 1 = i := by omega
          simp only [g, hj, hjeq, lt_irrefl, ↓reduceIte]
          exact hedge_i1
      have hg_closed : g i = g 0 := by
        have h0i : 0 < i := by omega
        simp only [g, lt_irrefl, h0i, ↓reduceIte]
      exact ih i him (by omega) g hg_step hg_closed
  intro X htrans
  have hpath : ∀ {Y : Set V}, Relation.TransGen (hpidEdge H) X Y →
      ∃ (m : ℕ) (f : ℕ → Set V), 1 ≤ m ∧ f 0 = X ∧ f m = Y ∧
        ∀ j < m, hpidEdge H (f j) (f (j + 1)) := by
    intro Y htr
    induction htr with
    | @single b h =>
      refine ⟨1, fun j ↦ if j = 0 then X else b, le_rfl, rfl, by simp, fun j hj ↦ ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; simpa using h
    | @tail b c _ hbc ih =>
      obtain ⟨m, f, hm1, hf0, hfm, hstep⟩ := ih
      refine ⟨m + 1, fun j ↦ if j ≤ m then f j else c, by omega, by simp [hf0], by simp,
        fun j hj ↦ ?_⟩
      by_cases hjm : j < m
      · have h1 : j ≤ m := by omega
        have h2 : j + 1 ≤ m := by omega
        simp only [h1, h2, ↓reduceIte]; exact hstep j hjm
      · have hjeq : j = m := by omega
        rw [hjeq]
        simp only [le_refl, show ¬ m + 1 ≤ m by omega, ↓reduceIte, hfm]
        exact hbc
  obtain ⟨m, f, hm1, hf0, hfm, hstep⟩ := hpath htrans
  exact hno_cyc m hm1 f hstep (hfm.trans hf0.symm)

/-- Every nonempty finite subset `F` of vertices in an acyclic digraph has a sink (a node with no
outgoing edge inside `F`). -/
private lemma exists_sink_of_acyclic {α : Type*} [Finite α] {r : α → α → Prop}
    (hacyc : ∀ x : α, ¬ Relation.TransGen r x x) {F : Set α} (hF : F.Nonempty) :
    ∃ x ∈ F, ∀ y ∈ F, ¬ r x y := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have aux : ∀ n : ℕ, ∀ x ∈ F,
      ({y ∈ F | Relation.TransGen r x y}).ncard ≤ n → ∃ s ∈ F, ∀ y ∈ F, ¬ r s y := by
    intro n
    induction n with
    | zero =>
      intro x hx hn
      refine ⟨x, hx, fun y hy hxy ↦ ?_⟩
      have h0 := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hn)
      have hmem : y ∈ {z ∈ F | Relation.TransGen r x z} := ⟨hy, .single hxy⟩
      rw [h0] at hmem; exact hmem
    | succ n ih =>
      intro x hx hn
      by_cases hsink : ∀ y ∈ F, ¬ r x y
      · exact ⟨x, hx, hsink⟩
      · push Not at hsink
        obtain ⟨y, hyF, hxy⟩ := hsink
        have hsub : {z ∈ F | Relation.TransGen r y z} ⊂ {z ∈ F | Relation.TransGen r x z} := by
          refine ⟨fun z ⟨hzF, hyz⟩ ↦ ⟨hzF, Relation.TransGen.head hxy hyz⟩, fun hge ↦ ?_⟩
          have hy_in : y ∈ {z ∈ F | Relation.TransGen r x z} := ⟨hyF, .single hxy⟩
          exact hacyc y (hge hy_in).2
        have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
        exact ih y hyF (by omega)
  obtain ⟨x₀, hx₀⟩ := hF
  exact aux _ x₀ hx₀ le_rfl

/-- Every clique `K` of a finite graph `H` is contained in a maximal clique of `H`. -/
private lemma exists_maximal_isClique_superset [Finite V] {H : SimpleGraph V} {K : Set V}
    (hK : H.IsClique K) : ∃ X : Set V, K ⊆ X ∧ Maximal H.IsClique X := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have aux : ∀ n : ℕ, ∀ Y : Set V, (Set.univ \ Y).ncard ≤ n → K ⊆ Y → H.IsClique Y →
      ∃ M : Set V, K ⊆ M ∧ Maximal H.IsClique M := by
    intro n
    induction n with
    | zero =>
      intro Y hn hsub hcl
      have hEq : Y = Set.univ := by
        have h0 := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hn)
        exact Set.Subset.antisymm (Set.subset_univ _) (Set.sdiff_eq_empty.mp h0)
      exact ⟨Y, hsub, hcl, fun Z _ _ ↦ hEq.symm ▸ Set.subset_univ Z⟩
    | succ n ih =>
      intro Y hn hsub hcl
      by_cases hm : Maximal H.IsClique Y
      · exact ⟨Y, hsub, hm⟩
      · simp only [Maximal, hcl, true_and, not_forall] at hm
        obtain ⟨Z, hZcl, hYZ, hnotZY⟩ := hm
        have hssub : Set.univ \ Z ⊂ Set.univ \ Y := by
          refine ⟨fun x hx ↦ ⟨trivial, fun hxY ↦ hx.2 (hYZ hxY)⟩, fun hle ↦ hnotZY ?_⟩
          intro x hxZ
          by_contra hxY
          exact (hle ⟨trivial, hxY⟩).2 hxZ
        have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
        exact ih Z (by omega) (hsub.trans hYZ) hZcl
  exact aux (Set.univ \ K).ncard K le_rfl subset_rfl hK

/-- For any chordal graph `H`, clique `S`, and nonempty connected `B ⊆ Sᶜ` with `S = N_H(B)`,
there exists a maximal clique `X ∈ Π(H)` that is a cap of `B` (`S ⊆ X ⊆ B ∪ S`). -/
private lemma exists_cap_in_chordal [Finite V] {H : SimpleGraph V} (hH : H.IsChordal)
    {S B : Set V} (hScl : H.IsClique S) (hB : IsFullComponentOf H S B) :
    ∃ X : Set V, Maximal H.IsClique X ∧ S ⊆ X ∧ X ⊆ B ∪ S ∧ (X ∩ B).Nonempty := by
  obtain ⟨c, hcB, hcadj⟩ := exists_mem_forall_adj_of_full hH hScl hB.nonempty hB.disjoint_sep
    hB.isConnectedComponentOf.connected hB.openNeighborhood_eq.ge
  have hcl : H.IsClique (insert c S) :=
    isClique_insert.mpr ⟨hScl, fun s hs _ ↦ hcadj s hs⟩
  obtain ⟨X, hsub, hXmax⟩ := exists_maximal_isClique_superset hcl
  have hSX : S ⊆ X := (Set.subset_insert c S).trans hsub
  have hcX : c ∈ X := hsub (Set.mem_insert c S)
  have hXsub : X ⊆ B ∪ S := by
    intro y hyX
    by_contra hyBS
    have hyB : y ∉ B := fun h ↦ hyBS (Or.inl h)
    have hyS : y ∉ S := fun h ↦ hyBS (Or.inr h)
    have hcy : c ≠ y := fun h ↦ hyB (h ▸ hcB)
    exact hB.isConnectedComponentOf.antiComplete.not_adj hcB ⟨hyS, hyB⟩ (hXmax.prop hcX hyX hcy)
  exact ⟨X, hXmax, hSX, hXsub, ⟨c, hcX, hcB⟩⟩

/-- **Sink component smallness (`main.tex:750`)**: if `H` is a minimal triangulation of a finite
graph `G`, `X₀` is a sink of `W_H`, and `B` is any connected component of `H[X₀ᶜ]`, then `B` is
a small block of `G`. -/
theorem isSmallBlock_of_sink_component [LinearOrder V] [Finite V] {G H : SimpleGraph V}
    (hH : IsMinimalTriangulation G H) {X₀ B : Set V}
    (hX₀ : Maximal H.IsClique X₀)
    (hsink : ∀ Y : Set V, Maximal H.IsClique Y → ¬ hpidEdge H X₀ Y)
    (hB : IsConnectedComponentOf H X₀ᶜ B) :
    IsSmallBlock G B := by
  let S := openNeighborhood H B
  have hX₀pmc : IsPMC G X₀ := isPMC_iff.mpr ⟨H, hH, hX₀⟩
  have hB_G : IsConnectedComponentOf G X₀ᶜ B :=
    (hH.isConnectedComponentOf_compl_iff hX₀.prop).mpr hB
  have hS_eq : openNeighborhood G B = S := hH.openNeighborhood_eq_of_component hX₀.prop hB
  have hSX₀ : S ⊂ X₀ := hS_eq ▸ hX₀pmc.openNeighborhood_ssubset hB_G
  have hScl : H.IsClique S := hX₀.prop.subset hSX₀.subset
  have hBfullH : IsFullComponentOf H S B :=
    isFullComponentOf_iff.mpr ⟨isConnectedComponentOf_compl_openNeighborhood hB.connected, rfl⟩
  have hBfullG : IsFullComponentOf G S B := hH.isFullComponentOf_base hScl hBfullH
  have hBblock : IsBlock G B :=
    isBlock_iff.mpr ⟨hBfullG.isConnectedComponentOf.connected,
      Or.inl (hS_eq ▸ hX₀pmc.isMinimalSeparator_openNeighborhood hB_G)⟩
  obtain ⟨Y, hYmax, hSY, hYsub, ⟨c, hcY, hcB⟩⟩ := exists_cap_in_chordal hH.isChordal hScl hBfullH
  have hX₀Y_eq : X₀ ∩ Y = S := Set.Subset.antisymm
    (fun v ⟨hvX₀, hvY⟩ ↦ (hYsub hvY).resolve_left fun hvB ↦ hB.subset hvB hvX₀)
    (Set.subset_inter hSX₀.subset hSY)
  have hBY_eq : fullComponentOfClique H (X₀ ∩ Y) Y = B := by
    rw [hX₀Y_eq]
    have hcS : c ∉ S := fun hcS ↦ hBfullH.disjoint_sep.le_bot ⟨hcB, hcS⟩
    have hSY' : S ⊂ Y := ⟨hSY, fun h ↦ hcS (h hcY)⟩
    exact (isFullComponentOf_fullComponentOfClique hYmax.prop hSY').isConnectedComponentOf.eq_of_mem
      hBfullH.isConnectedComponentOf (sdiff_subset_fullComponentOfClique ⟨hcY, hcS⟩) hcB
  let B₀ := fullComponentOfClique H S X₀
  have hB₀fullH : IsFullComponentOf H S B₀ := isFullComponentOf_fullComponentOfClique hX₀.prop hSX₀
  have hB₀fullG : IsFullComponentOf G S B₀ := hH.isFullComponentOf_base hScl hB₀fullH
  have hB₀neB : B₀ ≠ B := by
    intro hEq
    obtain ⟨x₀, hx₀X₀, hx₀S⟩ := Set.exists_of_ssubset hSX₀
    have hx₀B : x₀ ∈ B := hEq ▸ sdiff_subset_fullComponentOfClique ⟨hx₀X₀, hx₀S⟩
    exact hB.subset hx₀B hx₀X₀
  have hnot_lt : ¬ SetSizeLexLT B₀ B := by
    intro hlt
    exact hsink Y hYmax ⟨hX₀, hYmax, by rwa [hBY_eq, hX₀Y_eq]⟩
  have hB_lt_B₀ : SetSizeLexLT B B₀ := (SetSizeLexLT.trichotomy hB₀neB).resolve_left hnot_lt
  have hB₀block : IsBlock G B₀ :=
    isBlock_iff.mpr ⟨hB₀fullG.isConnectedComponentOf.connected,
      Or.inl (by
        rw [hB₀fullG.openNeighborhood_eq]
        exact hS_eq ▸ hX₀pmc.isMinimalSeparator_openNeighborhood hB_G)⟩
  exact ⟨hBblock, B₀, hB₀block, hB₀fullG.openNeighborhood_eq.trans hBfullG.openNeighborhood_eq.symm,
    hB_lt_B₀⟩

/-- **Inductive cap-sink smallness (`main.tex:751-765`)**: if `H` is a minimal triangulation of a
finite graph `G`, `B` is a small block of `G` that is an `S`-full component of `H` (`S = N_H(B)`,
`H.IsClique S`), `X_B` is a sink of `W_H` restricted to the caps `C_B = {X ∈ Π(H) | S ⊆ X ⊆ B ∪ S}`,
and `B'` is any connected component of `H[B \ X_B]`, then `B'` is a small block of `G`. -/
theorem isSmallBlock_of_cap_sink_component [LinearOrder V] [Finite V] {G H : SimpleGraph V}
    (hH : IsMinimalTriangulation G H) {S B X_B B' : Set V}
    (hScl : H.IsClique S) (hBfullH : IsFullComponentOf H S B) (hBsmall : IsSmallBlock G B)
    (hXBmax : Maximal H.IsClique X_B) (hSXB : S ⊆ X_B) (hXBsub : X_B ⊆ B ∪ S)
    (hsink : ∀ Y : Set V, Maximal H.IsClique Y → S ⊆ Y → Y ⊆ B ∪ S → ¬ hpidEdge H X_B Y)
    (hB' : IsConnectedComponentOf H (B \ X_B) B') :
    IsSmallBlock G B' := by
  have hBfullG : IsFullComponentOf G S B := hH.isFullComponentOf_base hScl hBfullH
  have hXBpmc : IsPMC G X_B := isPMC_iff.mpr ⟨H, hH, hXBmax⟩
  have hXBcap : IsCap G (pmcs G) B X_B :=
    isCap_iff.mpr ⟨mem_pmcs_iff.mpr hXBpmc, hXBpmc, hBfullG.openNeighborhood_eq.symm ▸ hSXB,
      hBfullG.openNeighborhood_eq.symm ▸ hXBsub⟩
  have hB'complH : IsConnectedComponentOf H X_Bᶜ B' := by
    refine isConnectedComponentOf_iff.mpr ⟨fun _ hx ↦ (hB'.subset hx).2, hB'.connected,
      isAntiCompleteBetween_iff.mpr fun a ha b hb hab ↦ ?_⟩
    have haB : a ∈ B := (hB'.subset ha).1
    by_cases hbB : b ∈ B
    · exact hB'.antiComplete.not_adj ha ⟨⟨hbB, hb.1⟩, hb.2⟩ hab
    · have hbS : b ∈ S := hBfullH.openNeighborhood_eq ▸
        mem_openNeighborhood_iff.mpr ⟨hbB, a, haB, hab⟩
      exact hb.1 (hSXB hbS)
  have hB'complG : IsConnectedComponentOf G X_Bᶜ B' :=
    (hH.isConnectedComponentOf_compl_iff hXBmax.prop).mpr hB'complH
  let S' := openNeighborhood H B'
  have hS'_eq : openNeighborhood G B' = S' :=
    hH.openNeighborhood_eq_of_component hXBmax.prop hB'complH
  have hS'XB : S' ⊂ X_B := hS'_eq ▸ hXBpmc.openNeighborhood_ssubset hB'complG
  have hS'cl : H.IsClique S' := hXBmax.prop.subset hS'XB.subset
  have hB'fullH : IsFullComponentOf H S' B' :=
    isFullComponentOf_iff.mpr ⟨isConnectedComponentOf_compl_openNeighborhood hB'.connected, rfl⟩
  have hB'fullG : IsFullComponentOf G S' B' := hH.isFullComponentOf_base hS'cl hB'fullH
  have hS'minG : IsMinimalSeparator G S' :=
    hS'_eq ▸ hXBpmc.isMinimalSeparator_openNeighborhood hB'complG
  have hB'block : IsBlock G B' :=
    isBlock_iff.mpr ⟨hB'fullG.isConnectedComponentOf.connected,
      Or.inl (hB'fullG.openNeighborhood_eq ▸ hS'minG)⟩
  let D := fullComponentOfClique H S' X_B
  have hDfullH : IsFullComponentOf H S' D :=
    isFullComponentOf_fullComponentOfClique hXBmax.prop hS'XB
  have hDfullG : IsFullComponentOf G S' D := hH.isFullComponentOf_base hS'cl hDfullH
  have hDblock : IsBlock G D :=
    isBlock_iff.mpr ⟨hDfullG.isConnectedComponentOf.connected,
      Or.inl (hDfullG.openNeighborhood_eq ▸ hS'minG)⟩
  have hB'_lt_D : SetSizeLexLT B' D := by
    by_cases hSS' : S ⊆ S'
    · obtain ⟨Y, hYmax, hS'Y, hYsub, ⟨c, hcY, hcB'⟩⟩ :=
        exists_cap_in_chordal hH.isChordal hS'cl hB'fullH
      have hSY : S ⊆ Y := hSS'.trans hS'Y
      have hYsubBS : Y ⊆ B ∪ S := fun v hv ↦ by
        rcases hYsub hv with hvB' | hvS'
        · exact Or.inl (hB'.subset hvB').1
        · exact hXBsub (hS'XB.subset hvS')
      have hXBY_eq : X_B ∩ Y = S' := Set.Subset.antisymm
        (fun v ⟨hvXB, hvY⟩ ↦ (hYsub hvY).resolve_left fun hvB' ↦ hB'complH.subset hvB' hvXB)
        (Set.subset_inter hS'XB.subset hS'Y)
      have hBY_eq : fullComponentOfClique H (X_B ∩ Y) Y = B' := by
        rw [hXBY_eq]
        have hcS' : c ∉ S' := fun h ↦ hB'fullH.disjoint_sep.le_bot ⟨hcB', h⟩
        have hS'Y' : S' ⊂ Y := ⟨hS'Y, fun h ↦ hcS' (h hcY)⟩
        exact (isFullComponentOf_fullComponentOfClique
          hYmax.prop hS'Y').isConnectedComponentOf.eq_of_mem
          hB'fullH.isConnectedComponentOf (sdiff_subset_fullComponentOfClique ⟨hcY, hcS'⟩) hcB'
      have hDneB' : D ≠ B' := by
        intro hEq
        obtain ⟨x, hxXB, hxS'⟩ := Set.exists_of_ssubset hS'XB
        exact hB'complH.subset (hEq ▸ sdiff_subset_fullComponentOfClique ⟨hxXB, hxS'⟩) hxXB
      have hnot_lt : ¬ SetSizeLexLT D B' := fun hlt ↦
        hsink Y hYmax hSY hYsubBS ⟨hXBmax, hYmax, by rwa [hBY_eq, hXBY_eq]⟩
      exact (SetSizeLexLT.trichotomy hDneB').resolve_left hnot_lt
    · obtain ⟨s, hsS, hsS'⟩ := Set.not_subset.mp hSS'
      have hsD : s ∈ D := sdiff_subset_fullComponentOfClique ⟨hSXB hsS, hsS'⟩
      obtain ⟨-, C, hCblock, hNC_eq, hB_lt_C⟩ := isSmallBlock_iff.mp hBsmall
      have hNC_S : openNeighborhood G C = S := hNC_eq.trans hBfullG.openNeighborhood_eq
      have hCcompG : IsConnectedComponentOf G Sᶜ C :=
        hNC_S ▸ isConnectedComponentOf_compl_openNeighborhood hCblock.connected
      have hCneB : C ≠ B := fun hEq ↦ SetSizeLexLT.irrefl B (hEq ▸ hB_lt_C)
      have hCdisjB : Disjoint C B :=
        (hCcompG.eq_or_disjoint hBfullG.isConnectedComponentOf).resolve_left hCneB
      have hCdisjS' : Disjoint C S' := Set.disjoint_left.mpr fun v hvC hvS' ↦ by
        rcases hXBsub (hS'XB.subset hvS') with hvB | hvS
        · exact Set.disjoint_left.mp hCdisjB hvC hvB
        · exact hCcompG.subset hvC hvS
      have hCconnH : (H.induce C).Connected := by
        rw [connected_iff]
        refine ⟨fun a b ↦ ?_, hCblock.connected.nonempty⟩
        obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hCblock.connected.preconnected a b)
        exact reachable_induce_iff.mpr ⟨p.map (Hom.ofLE hH.le), fun w hw ↦ by
          have hw' : w ∈ p.support.map (Hom.ofLE hH.le) := by rwa [← Walk.support_map]
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw'
          exact hp z hz⟩
      obtain ⟨_, c, hcC, hcs⟩ := mem_openNeighborhood_iff.mp (hNC_S.symm.subset hsS)
      have hcD : c ∈ D := by
        by_contra hcNotD
        have hcNotS' : c ∉ S' := fun h ↦ Set.disjoint_left.mp hCdisjS' hcC h
        exact hDfullH.isConnectedComponentOf.antiComplete.not_adj hsD ⟨hcNotS', hcNotD⟩
          (hH.le hcs.symm)
      have hCsubD : C ⊆ D := hDfullH.isConnectedComponentOf.subset_of_connected hCconnH
        (Set.subset_compl_iff_disjoint_right.mpr hCdisjS') ⟨c, hcD, hcC⟩
      have hB'_ssub_B : B' ⊂ B := by
        refine ⟨fun v hv ↦ (hB'.subset hv).1, fun hsub ↦ ?_⟩
        obtain ⟨x, hxXB, hxB⟩ := hXBcap.inter_nonempty hBsmall.1
        exact (hB'.subset (hsub hxB)).2 hxXB
      have hB'_lt_C : SetSizeLexLT B' C := (SetSizeLexLT.of_ssubset hB'_ssub_B).trans hB_lt_C
      by_cases hCD : C = D
      · exact hCD ▸ hB'_lt_C
      · exact hB'_lt_C.trans
          (SetSizeLexLT.of_ssubset ⟨hCsubD, fun h ↦ hCD (Set.Subset.antisymm hCsubD h)⟩)
  exact ⟨hB'block, D, hDblock, hDfullG.openNeighborhood_eq.trans hB'fullG.openNeighborhood_eq.symm,
    hB'_lt_D⟩

/-- Bottom-up generation of feasible small blocks (plus `Set.univ`) via Bouchitté–Todinca
Recurrence (1) for target treewidth `k` (`main.tex:688-694`, `main.tex:767-785`). -/
inductive SmallFeasibleGen [LinearOrder V] [Finite V] (G : SimpleGraph V) (k : ℕ) : Set V → Prop
  | mk {B X : Set V}
      (hB : IsSmallBlock G B ∨ B = Set.univ)
      (hCap : IsCap G (pmcs G) B X)
      (hcard : X.ncard ≤ k + 1)
      (hsub : ∀ C : Set V, IsConnectedComponentOf G (B \ X) C → SmallFeasibleGen G k C) :
      SmallFeasibleGen G k B

/-- Soundness of `SmallFeasibleGen`: every generated block `B` satisfies
`blockTreewidth G (pmcs G) B ≤ k`. -/
theorem SmallFeasibleGen.blockTreewidth_le [LinearOrder V] [Finite V] {G : SimpleGraph V} {k : ℕ}
    {B : Set V} (h : SmallFeasibleGen G k B) :
    blockTreewidth G (pmcs G) B ≤ (k : ℕ∞) := by
  induction h with
  | @mk B X _ hCap hcard _ ih =>
    rw [blockTreewidth_eq_iInf subset_rfl B]
    refine iInf_le_of_le X (iInf_le_of_le hCap (max_le ?_ ?_))
    · exact_mod_cast (show X.ncard - 1 ≤ k by omega)
    · exact iSup_le fun C ↦ iSup_le fun hC ↦ ih C hC

/-- **HPID Small-Block Completeness and Soundness Theorem** (`main.tex:690-694`,
`main.tex:767-785`): for any finite graph `G` with a linear order on `V`, bottom-up BT generation
restricted to small feasible blocks (plus `V(G)`) generates `Set.univ` iff `G.treewidth ≤ k`. -/
theorem smallFeasibleGen_univ_iff [LinearOrder V] [Finite V] {G : SimpleGraph V} {k : ℕ} :
    SmallFeasibleGen G k Set.univ ↔ G.treewidth ≤ k := by
  classical
  constructor
  · intro h
    have hle := h.blockTreewidth_le
    rw [blockTreewidth_univ, pmcTreewidth_pmcs_eq] at hle
    exact_mod_cast hle
  · intro htw
    obtain ⟨H₀, hGH₀, hH₀ch, hH₀cl⟩ := treewidth_le_iff_exists_isChordal_supergraph.mp htw
    obtain ⟨H, hHle, hHmin⟩ :=
      exists_isMinimalTriangulation_le (isTriangulation_iff.mpr ⟨hGH₀, hH₀ch⟩)
    have hH₀tw : H₀.HasTreewidthLe k := by
      rw [← H₀.treewidth_le_iff, hH₀ch.treewidth_eq_cliqueNum_sub_one]
      omega
    have hcard_cl : ∀ X : Set V, H.IsClique X → X.ncard ≤ k + 1 := fun X hXcl ↦ by
      have hXfin : X.Finite := Set.toFinite X
      have hcl₀ : H₀.IsClique (hXfin.toFinset : Set V) := by
        rw [Set.Finite.coe_toFinset]; exact hXcl.mono hHle
      rw [Set.ncard_eq_toFinset_card X hXfin]
      exact hH₀tw.card_le_of_isClique hcl₀
    have hsmall_gen : ∀ n : ℕ, ∀ (S B : Set V), B.ncard ≤ n →
        H.IsClique S → IsFullComponentOf H S B → IsSmallBlock G B → SmallFeasibleGen G k B := by
      intro n
      induction n with
      | zero =>
        intro S B hn _ hBfullH _
        have h0 := (Set.ncard_eq_zero (Set.toFinite B)).mp (Nat.le_zero.mp hn)
        exact (Set.not_nonempty_empty (h0 ▸ hBfullH.nonempty)).elim
      | succ n ih =>
        intro S B hn hScl hBfullH hBsmall
        let CB : Set (Set V) := {X : Set V | Maximal H.IsClique X ∧ S ⊆ X ∧ X ⊆ B ∪ S}
        have hCB_ne : CB.Nonempty := by
          obtain ⟨X, hXmax, hSX, hXsub, -⟩ := exists_cap_in_chordal hHmin.isChordal hScl hBfullH
          exact ⟨X, hXmax, hSX, hXsub⟩
        obtain ⟨XB, ⟨hXBmax, hSXB, hXBsub⟩, hsink⟩ :=
          exists_sink_of_acyclic (hpidEdge_acyclic (H := H)) hCB_ne
        have hBfullG : IsFullComponentOf G S B := hHmin.isFullComponentOf_base hScl hBfullH
        have hXBpmc : IsPMC G XB := isPMC_iff.mpr ⟨H, hHmin, hXBmax⟩
        have hXBcap : IsCap G (pmcs G) B XB :=
          isCap_iff.mpr ⟨mem_pmcs_iff.mpr hXBpmc, hXBpmc, hBfullG.openNeighborhood_eq.symm ▸ hSXB,
            hBfullG.openNeighborhood_eq.symm ▸ hXBsub⟩
        refine SmallFeasibleGen.mk (Or.inl hBsmall) hXBcap (hcard_cl XB hXBmax.prop) fun C hC ↦ ?_
        have hCcomplG : IsConnectedComponentOf G XBᶜ C := hXBcap.isConnectedComponentOf_compl hC
        have hCcomplH : IsConnectedComponentOf H XBᶜ C :=
          (hHmin.isConnectedComponentOf_compl_iff hXBmax.prop).mp hCcomplG
        have hCH : IsConnectedComponentOf H (B \ XB) C :=
          isConnectedComponentOf_iff.mpr ⟨hC.subset, hCcomplH.connected,
            isAntiCompleteBetween_iff.mpr fun a ha b hb hab ↦
              hCcomplH.antiComplete.not_adj ha ⟨hb.1.2, hb.2⟩ hab⟩
        have hCsmall : IsSmallBlock G C :=
          isSmallBlock_of_cap_sink_component hHmin hScl hBfullH hBsmall hXBmax hSXB hXBsub
            (fun Y hY hSY hYsub ↦ hsink Y ⟨hY, hSY, hYsub⟩) hCH
        have hCssub : C ⊂ B := by
          refine ⟨fun v hv ↦ (hC.subset hv).1, fun hsub ↦ ?_⟩
          obtain ⟨x, hxXB, hxB⟩ := hXBcap.inter_nonempty hBsmall.1
          exact (hC.subset (hsub hxB)).2 hxXB
        have hClt : C.ncard < B.ncard := Set.ncard_lt_ncard hCssub (Set.toFinite B)
        let S' := openNeighborhood H C
        have hS'cl : H.IsClique S' := hXBmax.prop.subset hCcomplH.openNeighborhood_subset
        have hCfullH : IsFullComponentOf H S' C :=
          isFullComponentOf_iff.mpr
            ⟨isConnectedComponentOf_compl_openNeighborhood hCcomplH.connected, rfl⟩
        exact ih S' C (by omega) hS'cl hCfullH hCsmall
    let maxCliques : Set (Set V) := {X : Set V | Maximal H.IsClique X}
    have hMC_ne : maxCliques.Nonempty := by
      obtain ⟨X, -, hXmax⟩ := exists_maximal_isClique_superset (H := H) (K := ∅) (by simp)
      exact ⟨X, hXmax⟩
    obtain ⟨X₀, hX₀max, hsink₀⟩ := exists_sink_of_acyclic (hpidEdge_acyclic (H := H)) hMC_ne
    have hX₀pmc : IsPMC G X₀ := isPMC_iff.mpr ⟨H, hHmin, hX₀max⟩
    have hX₀cap : IsCap G (pmcs G) Set.univ X₀ :=
      isCap_iff.mpr ⟨mem_pmcs_iff.mpr hX₀pmc, hX₀pmc, by simp, by simp⟩
    refine SmallFeasibleGen.mk (Or.inr rfl) hX₀cap (hcard_cl X₀ hX₀max.prop) fun C hC ↦ ?_
    have hCcomplG : IsConnectedComponentOf G X₀ᶜ C := hX₀cap.isConnectedComponentOf_compl hC
    have hCcomplH : IsConnectedComponentOf H X₀ᶜ C :=
      (hHmin.isConnectedComponentOf_compl_iff hX₀max.prop).mp hCcomplG
    have hCsmall : IsSmallBlock G C := isSmallBlock_of_sink_component hHmin hX₀max hsink₀ hCcomplH
    let S' := openNeighborhood H C
    have hS'cl : H.IsClique S' := hX₀max.prop.subset hCcomplH.openNeighborhood_subset
    have hCfullH : IsFullComponentOf H S' C :=
      isFullComponentOf_iff.mpr
        ⟨isConnectedComponentOf_compl_openNeighborhood hCcomplH.connected, rfl⟩
    exact hsmall_gen C.ncard S' C le_rfl hS'cl hCfullH hCsmall

end HPIDDigraph

end Papers.arxiv_2307_01318
