module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad B. Ebrahimi, Alireza Tofighi
   Mohammadi, Fatemeh Kermani, "Differentially Private All-Pairs Shortest Distances for Low
   Tree-Width Graphs", arXiv:2306.05916, https://arxiv.org/abs/2306.05916. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2306_05916.DifferentialPrivacy
public import Papers.arxiv_2306_05916.HopDistance
public import Papers.arxiv_2306_05916.Separator

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shortcut-Graph Recursion Plan (Algorithms 1–2 and Lemmas 1–2)

This module formalizes the purely public divide-and-conquer recursion tree of Algorithm 1
(`ComputeEdges`), the shortcut-graph construction of Algorithm 2 (`ConstructGraph`), and
Lemmas 1–2 from Section 5 and the Appendix of Ebrahimi, Tofighi Mohammadi, and Kermani,
*Differentially Private All-Pairs Shortest Distances for Low Tree-Width Graphs*
(`arXiv:2306.05916`):

* `ShortcutPlan` and `ShortcutPlan.Valid`: the public recursion tree and its structural invariants,
  using the paper's intended starting-set propagation `V_i = (V(C_i) ∪ S) ∩ V_0'` (see `README.md`
  Formalization Notes and `Examples.lean` for the literal line-689 counterexample).
* `buildShortcutPlan` and `buildShortcutPlan_valid`: well-founded construction of a valid
  `ShortcutPlan` using Proposition 1 (`reduced_tree_decomposition`) and Proposition 2
  (`findSeparatorBagTimeM`).
* `recursion_depth_bound` (**Lemma 1**, `lemma:DepthOfAlgorithmisNotBig`): recursion depth is at
  most `log_{1.5} |V|` for `|V| ≥ 2` (and `max 1 ⌊log_{1.5} |V|⌋` in all cases).
* `starting_set_size_bound` (**Lemma 2**, `lemma:SizeOfStartingSetsAreNotBig`): every recursive
  call has starting set of size at most `|V₀| + (p + 1) * (depth - 1)`.
* `ShortcutPlan.computeEdges` (Algorithm 1), `ShortcutPlan.graphTopology`, and
  `ShortcutPlan.constructGraphWeight` (Algorithm 2).
-/

public section

namespace Papers.arxiv_2306_05916

open SimpleGraph
open scoped BigOperators

section ShortcutPlanDefs

/-- Purely public divide-and-conquer recursion tree of Algorithm 1 (`ComputeEdges`).
Every vertex set, subgraph, separator, and starting set is determined strictly from the public
graph topology and tree decomposition, independently of private edge weights. -/
inductive ShortcutPlan (V : Type*) : Type _
  | leaf (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V)
  | branch (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) (S : Finset V)
      (children : List (ShortcutPlan V))

variable {V : Type*}

/-- Active vertex set `V(H)` at the root of a `ShortcutPlan`. -/
def ShortcutPlan.activeVerts : ShortcutPlan V → Finset V
  | .leaf A _ _ => A
  | .branch A _ _ _ _ => A

@[simp] lemma ShortcutPlan.activeVerts_leaf (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).activeVerts = A := by rw [ShortcutPlan.activeVerts]

@[simp] lemma ShortcutPlan.activeVerts_branch (A : Finset V) (H : SimpleGraph V)
    (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).activeVerts = A := by rw [ShortcutPlan.activeVerts]

/-- Active subgraph `H` at the root of a `ShortcutPlan`. -/
def ShortcutPlan.graph : ShortcutPlan V → SimpleGraph V
  | .leaf _ H _ => H
  | .branch _ H _ _ _ => H

@[simp] lemma ShortcutPlan.graph_leaf (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).graph = H := by rw [ShortcutPlan.graph]

@[simp] lemma ShortcutPlan.graph_branch (A : Finset V) (H : SimpleGraph V)
    (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).graph = H := by rw [ShortcutPlan.graph]

/-- Starting vertex set `V₀` at the root of a `ShortcutPlan`. -/
def ShortcutPlan.startSet : ShortcutPlan V → Finset V
  | .leaf _ _ V₀ => V₀
  | .branch _ _ V₀ _ _ => V₀

@[simp] lemma ShortcutPlan.startSet_leaf (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).startSet = V₀ := by rw [ShortcutPlan.startSet]

@[simp] lemma ShortcutPlan.startSet_branch (A : Finset V) (H : SimpleGraph V)
    (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).startSet = V₀ := by rw [ShortcutPlan.startSet]

/-- Separator bag `S` selected at the root of a `ShortcutPlan` (`∅` at a base-case leaf). -/
def ShortcutPlan.topSep : ShortcutPlan V → Finset V
  | .leaf _ _ _ => ∅
  | .branch _ _ _ S _ => S

@[simp] lemma ShortcutPlan.topSep_leaf (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).topSep = ∅ := by rw [ShortcutPlan.topSep]

@[simp] lemma ShortcutPlan.topSep_branch (A : Finset V) (H : SimpleGraph V)
    (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).topSep = S := by rw [ShortcutPlan.topSep]

/-- Recursion depth of a `ShortcutPlan` (`1` at a base-case leaf). -/
def ShortcutPlan.depth : ShortcutPlan V → ℕ
  | .leaf _ _ _ => 1
  | .branch _ _ _ _ children => 1 + (children.map ShortcutPlan.depth).foldr max 0

@[simp] lemma ShortcutPlan.depth_leaf (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).depth = 1 := by rw [ShortcutPlan.depth]

@[simp] lemma ShortcutPlan.depth_branch (A : Finset V) (H : SimpleGraph V)
    (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).depth =
      1 + (children.map ShortcutPlan.depth).foldr max 0 := by rw [ShortcutPlan.depth]

/-- Maximum cardinality of the starting set `V₀` across all recursive calls in a
`ShortcutPlan`. -/
def ShortcutPlan.maxStartSize : ShortcutPlan V → ℕ
  | .leaf _ _ V₀ => V₀.card
  | .branch _ _ V₀ _ children =>
      max V₀.card ((children.map ShortcutPlan.maxStartSize).foldr max 0)

@[simp] lemma ShortcutPlan.maxStartSize_leaf (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).maxStartSize = V₀.card := by rw [ShortcutPlan.maxStartSize]

@[simp] lemma ShortcutPlan.maxStartSize_branch (A : Finset V) (H : SimpleGraph V)
    (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).maxStartSize =
      max V₀.card ((children.map ShortcutPlan.maxStartSize).foldr max 0) := by
  rw [ShortcutPlan.maxStartSize]

private lemma le_foldr_max {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) {x : α}, x ∈ l → f x ≤ (l.map f).foldr max 0
  | [], _, h => (List.not_mem_nil h).elim
  | a :: t, x, h => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hx
    · exact le_max_left _ _
    · exact (le_foldr_max f t hx).trans (le_max_right _ _)

private lemma foldr_max_le {α : Type*} (f : α → ℕ) (B : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ B) → (l.map f).foldr max 0 ≤ B
  | [], _ => Nat.zero_le B
  | a :: t, h => by
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h a List.mem_cons_self)
      (foldr_max_le f B t fun x hx => h x (List.mem_cons_of_mem a hx))

lemma ShortcutPlan.depth_pos : ∀ plan : ShortcutPlan V, 1 ≤ plan.depth
  | .leaf _ _ _ => by simp
  | .branch _ _ _ _ _ => by simp

/-- Structural validity invariant of a width-`≤ p` `ShortcutPlan` produced by Algorithm 1. -/
def ShortcutPlan.Valid [DecidableEq V] (p : ℕ) : ShortcutPlan V → Prop
  | .leaf A H V₀ =>
      A.card ≤ 6 * (p + 1) ∧
      (∀ ⦃u v : V⦄, H.Adj u v → u ∈ A ∧ v ∈ A) ∧
      V₀ ⊆ A
  | .branch A H V₀ S children =>
      6 * (p + 1) < A.card ∧
      (∀ ⦃u v : V⦄, H.Adj u v → u ∈ A ∧ v ∈ A) ∧
      V₀ ⊆ A ∧
      S ⊆ A ∧
      S.card ≤ p + 1 ∧
      (∀ ch ∈ children,
        ch.Valid p ∧
        3 * ch.activeVerts.card ≤ 2 * A.card ∧
        ch.activeVerts ⊆ A ∧
        S ⊆ ch.activeVerts ∧
        ch.graph ≤ H ∧
        ch.startSet = ch.activeVerts ∩ (V₀ ∪ S)) ∧
      children.Pairwise
        (fun ch₁ ch₂ => ∀ u v : V, ¬ (ch₁.graph.Adj u v ∧ ch₂.graph.Adj u v)) ∧
      (∀ u ∈ A \ S, ∃ ch ∈ children,
        u ∈ ch.activeVerts \ S ∧
        (∀ x y : V, H.Adj x y → x ∈ ch.activeVerts \ S → y ∉ S → y ∈ ch.activeVerts \ S) ∧
        (∀ x y : V, H.Adj x y → x ∈ ch.activeVerts \ S → y ∈ ch.activeVerts →
          ch.graph.Adj x y)) ∧
      (children.map (fun ch => (ch.activeVerts \ S).card)).sum ≤ A.card

lemma ShortcutPlan.valid_leaf_iff [DecidableEq V] {p : ℕ} (A : Finset V) (H : SimpleGraph V)
    (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).Valid p ↔
      A.card ≤ 6 * (p + 1) ∧ (∀ ⦃u v : V⦄, H.Adj u v → u ∈ A ∧ v ∈ A) ∧ V₀ ⊆ A := by
  rw [ShortcutPlan.Valid]

lemma ShortcutPlan.valid_branch_iff [DecidableEq V] {p : ℕ} (A : Finset V) (H : SimpleGraph V)
    (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).Valid p ↔
      6 * (p + 1) < A.card ∧
      (∀ ⦃u v : V⦄, H.Adj u v → u ∈ A ∧ v ∈ A) ∧
      V₀ ⊆ A ∧
      S ⊆ A ∧
      S.card ≤ p + 1 ∧
      (∀ ch ∈ children,
        ch.Valid p ∧
        3 * ch.activeVerts.card ≤ 2 * A.card ∧
        ch.activeVerts ⊆ A ∧
        S ⊆ ch.activeVerts ∧
        ch.graph ≤ H ∧
        ch.startSet = ch.activeVerts ∩ (V₀ ∪ S)) ∧
      children.Pairwise
        (fun ch₁ ch₂ => ∀ u v : V, ¬ (ch₁.graph.Adj u v ∧ ch₂.graph.Adj u v)) ∧
      (∀ u ∈ A \ S, ∃ ch ∈ children,
        u ∈ ch.activeVerts \ S ∧
        (∀ x y : V, H.Adj x y → x ∈ ch.activeVerts \ S → y ∉ S → y ∈ ch.activeVerts \ S) ∧
        (∀ x y : V, H.Adj x y → x ∈ ch.activeVerts \ S → y ∈ ch.activeVerts →
          ch.graph.Adj x y)) ∧
      (children.map (fun ch => (ch.activeVerts \ S).card)).sum ≤ A.card := by
  rw [ShortcutPlan.Valid]

/-- Helper defining the component subgraph `H_i = (C_i ∪ S, E(C_i) ∪ E[C_i, S])` from line 688
of `main.tex`. -/
def componentSubgraph (H : SimpleGraph V) (C S : Finset V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ((u ∈ C ∧ v ∈ C) ∨ (u ∈ C ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ C))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

lemma componentSubgraph_adj_iff {H : SimpleGraph V} {C S : Finset V} {u v : V} :
    (componentSubgraph H C S).Adj u v ↔
      H.Adj u v ∧ ((u ∈ C ∧ v ∈ C) ∨ (u ∈ C ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ C)) := by
  rfl

/-- Well-founded construction of the `ShortcutPlan` for Algorithm 1 (`ComputeEdges`) using
Proposition 1 (`reduced_tree_decomposition`) and Proposition 2 (`findSeparatorBagTimeM`). -/
noncomputable def buildShortcutPlan [DecidableEq V] {p : ℕ}
    (A : Finset V) (H : SimpleGraph V) (D : TreeDecompOn H A p) (V₀ : Finset V) :
    ShortcutPlan V := by
  classical
  exact if hbase : A.card ≤ 6 * (p + 1) then
    .leaf A H V₀
  else
    let t := (findSeparatorBagTimeM D).ret
    let S := D.bag t
    let V₀' := V₀ ∪ S
    let G_rem := (H.induce (A : Set V)).induce {x : A | x.1 ∈ S}ᶜ
    let comps : List G_rem.ConnectedComponent :=
      (Finset.univ : Finset G_rem.ConnectedComponent).toList
    let buildChild : (C : G_rem.ConnectedComponent) → ShortcutPlan V := fun C =>
      let C_verts : Finset V :=
        A.filter fun v => ∃ (hv : v ∈ A) (hns : v ∉ S),
          G_rem.connectedComponentMk ⟨⟨v, hv⟩, hns⟩ = C
      let A_i : Finset V := C_verts ∪ S
      let H_i : SimpleGraph V := componentSubgraph H C_verts S
      have hC_card : 2 * C_verts.card ≤ A.card := by
        have hspec := (findSeparatorBagTimeM_spec D).2.1.two_mul_ncard_le C
        have hcard_A : Nat.card (A : Set V) = A.card := by simp
        rw [hcard_A] at hspec
        have hle : C_verts.card ≤ C.supp.ncard := by
          let g : {y : A // y.1 ∉ S} → V := fun x => x.1.1
          have hginj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
          have h1 : C.supp.ncard = (g '' C.supp).ncard :=
            (Set.ncard_image_of_injective C.supp hginj).symm
          rw [h1]
          have hsub : (C_verts : Set V) ⊆ g '' C.supp := by
            intro v hv
            rw [Finset.mem_coe, Finset.mem_filter] at hv
            obtain ⟨_, hvA, hns, hmk⟩ := hv
            exact ⟨⟨⟨v, hvA⟩, hns⟩, by rw [ConnectedComponent.mem_supp_iff]; exact hmk, rfl⟩
          calc C_verts.card = (C_verts : Set V).ncard := (Set.ncard_coe_finset C_verts).symm
            _ ≤ (g '' C.supp).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      have hS_card : S.card ≤ p + 1 := D.bag_card_le t
      have hAi_lt : A_i.card < A.card := by
        have h1 : A_i.card ≤ C_verts.card + S.card := Finset.card_union_le C_verts S
        omega
      have hHi_le : H_i ≤ H := fun _ _ h => (componentSubgraph_adj_iff.mp h).1
      have hAi_sub : A_i ⊆ A :=
        Finset.union_subset (Finset.filter_subset _ A) (D.bag_subset t)
      have hHi_supp : ∀ ⦃u v : V⦄, H_i.Adj u v → u ∈ A_i ∧ v ∈ A_i := by
        intro u v huv
        rcases (componentSubgraph_adj_iff.mp huv).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
        · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ h2⟩
        · exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ h2⟩
      let D_i := (reduced_tree_decomposition D hHi_le hAi_sub hHi_supp).1
      let V_i := A_i ∩ V₀'
      buildShortcutPlan A_i H_i D_i V_i
    .branch A H V₀ S (comps.map buildChild)
termination_by A.card

/-- Root accessors of `buildShortcutPlan`. -/
lemma buildShortcutPlan_roots [DecidableEq V] {p : ℕ}
    (A : Finset V) (H : SimpleGraph V) (D : TreeDecompOn H A p) (V₀ : Finset V) :
    let plan := buildShortcutPlan A H D V₀
    plan.activeVerts = A ∧ plan.graph = H ∧ plan.startSet = V₀ := by
  unfold buildShortcutPlan
  split_ifs <;> simp

/-- `buildShortcutPlan` always produces a structurally valid `ShortcutPlan`. -/
private theorem buildShortcutPlan_valid_aux [DecidableEq V] {p : ℕ} :
    ∀ (n : ℕ) (A : Finset V) (H : SimpleGraph V) (D : TreeDecompOn H A p) (V₀ : Finset V)
      (_hH_supp : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ A ∧ v ∈ A) (_hV₀ : V₀ ⊆ A),
      A.card = n → (buildShortcutPlan A H D V₀).Valid p := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A H D V₀ hH_supp hV₀ hcard
    unfold buildShortcutPlan
    split_ifs with hbase
    · exact (ShortcutPlan.valid_leaf_iff A H V₀).mpr ⟨hbase, hH_supp, hV₀⟩
    · set t := (findSeparatorBagTimeM D).ret
      set S := D.bag t
      set V₀' := V₀ ∪ S
      let G_rem := (H.induce (A : Set V)).induce {x : A | x.1 ∈ S}ᶜ
      let comps : List G_rem.ConnectedComponent :=
        (Finset.univ : Finset G_rem.ConnectedComponent).toList
      let C_verts : G_rem.ConnectedComponent → Finset V := fun C =>
        A.filter fun v => ∃ (hv : v ∈ A) (hns : v ∉ S),
          G_rem.connectedComponentMk ⟨⟨v, hv⟩, hns⟩ = C
      have hC_disj_S : ∀ C, Disjoint (C_verts C) S := by
        intro C
        rw [Finset.disjoint_left]
        intro v hv
        obtain ⟨_, hns, _⟩ := (Finset.mem_filter.mp hv).2
        exact hns
      have hC_sdiff : ∀ C, (C_verts C ∪ S) \ S = C_verts C := fun C => by
        rw [Finset.union_sdiff_cancel_right (hC_disj_S C)]
      have hC_card : ∀ C, 2 * (C_verts C).card ≤ A.card := by
        intro C
        have hspec := (findSeparatorBagTimeM_spec D).2.1.two_mul_ncard_le C
        have hcard_A : Nat.card (A : Set V) = A.card := by simp
        rw [hcard_A] at hspec
        have hle : (C_verts C).card ≤ C.supp.ncard := by
          let g : {y : A // y.1 ∉ S} → V := fun x => x.1.1
          have hginj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
          have h1 : C.supp.ncard = (g '' C.supp).ncard :=
            (Set.ncard_image_of_injective C.supp hginj).symm
          rw [h1]
          have hsub : (C_verts C : Set V) ⊆ g '' C.supp := by
            intro v hv
            rw [Finset.mem_coe, Finset.mem_filter] at hv
            obtain ⟨_, hvA, hns, hmk⟩ := hv
            exact ⟨⟨⟨v, hvA⟩, hns⟩, by rw [ConnectedComponent.mem_supp_iff]; exact hmk, rfl⟩
          calc (C_verts C).card = (C_verts C : Set V).ncard := (Set.ncard_coe_finset _).symm
            _ ≤ (g '' C.supp).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      have hS_card : S.card ≤ p + 1 := D.bag_card_le t
      have hS_sub : S ⊆ A := D.bag_subset t
      have hC_disj : ∀ {C₁ C₂}, C₁ ≠ C₂ → Disjoint (C_verts C₁) (C_verts C₂) := by
        intro C₁ C₂ hne
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨_, _, _, hmk1⟩ := Finset.mem_filter.mp hv1
        obtain ⟨_, _, _, hmk2⟩ := Finset.mem_filter.mp hv2
        exact hne (hmk1.symm.trans hmk2)
      rw [ShortcutPlan.valid_branch_iff]
      refine ⟨by omega, hH_supp, hV₀, hS_sub, hS_card, ?_, ?_, ?_, ?_⟩
      · intro ch hch
        rw [List.mem_map] at hch
        obtain ⟨C, _, rfl⟩ := hch
        have hAi_card : 3 * (C_verts C ∪ S).card ≤ 2 * A.card := by
          have h1 : (C_verts C ∪ S).card ≤ (C_verts C).card + S.card := Finset.card_union_le _ _
          have h2 := hC_card C
          omega
        have hAi_lt : (C_verts C ∪ S).card < n := by omega
        have hHi_supp : ∀ ⦃u v : V⦄, (componentSubgraph H (C_verts C) S).Adj u v →
            u ∈ C_verts C ∪ S ∧ v ∈ C_verts C ∪ S := by
          intro u v huv
          rcases (componentSubgraph_adj_iff.mp huv).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
          · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ h2⟩
          · exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ h2⟩
        refine ⟨ih _ hAi_lt _ _ _ _ hHi_supp Finset.inter_subset_left rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [(buildShortcutPlan_roots ..).1]; exact hAi_card
        · rw [(buildShortcutPlan_roots ..).1]
          exact Finset.union_subset (Finset.filter_subset _ A) hS_sub
        · rw [(buildShortcutPlan_roots ..).1]; exact Finset.subset_union_right
        · rw [(buildShortcutPlan_roots ..).2.1]
          exact fun _ _ h => (componentSubgraph_adj_iff.mp h).1
        · rw [(buildShortcutPlan_roots ..).2.2, (buildShortcutPlan_roots ..).1]
      · rw [List.pairwise_map]
        refine List.Pairwise.imp (fun {C₁ C₂} hne u v ⟨h1, h2⟩ => ?_)
          (Finset.nodup_toList (Finset.univ : Finset G_rem.ConnectedComponent))
        rw [(buildShortcutPlan_roots ..).2.1, componentSubgraph_adj_iff] at h1
        rw [(buildShortcutPlan_roots ..).2.1, componentSubgraph_adj_iff] at h2
        have hdisj12 := hC_disj hne
        have hdisj1S := hC_disj_S C₁
        have hdisj2S := hC_disj_S C₂
        rcases h1.2 with ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨huS, hv1⟩
        · rcases h2.2 with ⟨hu2, _⟩ | ⟨hu2, _⟩ | ⟨huS, _⟩
          · exact Finset.disjoint_left.mp hdisj12 hu1 hu2
          · exact Finset.disjoint_left.mp hdisj12 hu1 hu2
          · exact Finset.disjoint_left.mp hdisj1S hu1 huS
        · rcases h2.2 with ⟨hu2, _⟩ | ⟨hu2, _⟩ | ⟨huS, _⟩
          · exact Finset.disjoint_left.mp hdisj12 hu1 hu2
          · exact Finset.disjoint_left.mp hdisj12 hu1 hu2
          · exact Finset.disjoint_left.mp hdisj1S hu1 huS
        · rcases h2.2 with ⟨_, hv2⟩ | ⟨hu2, _⟩ | ⟨_, hv2⟩
          · exact Finset.disjoint_left.mp hdisj12 hv1 hv2
          · exact Finset.disjoint_left.mp hdisj2S hu2 huS
          · exact Finset.disjoint_left.mp hdisj12 hv1 hv2
      · intro u hu
        rw [Finset.mem_sdiff] at hu
        let C := G_rem.connectedComponentMk ⟨⟨u, hu.1⟩, hu.2⟩
        have hC_mem : C ∈ comps := Finset.mem_toList.mpr (Finset.mem_univ C)
        refine ⟨_, List.mem_map.mpr ⟨C, hC_mem, rfl⟩, ?_⟩
        rw [(buildShortcutPlan_roots ..).1, (buildShortcutPlan_roots ..).2.1, hC_sdiff C]
        refine ⟨Finset.mem_filter.mpr ⟨hu.1, hu.1, hu.2, rfl⟩, ?_, ?_⟩
        · intro x y hxy hx hyn
          obtain ⟨_, hxA, hxns, hmkx⟩ := Finset.mem_filter.mp hx
          have hyA : y ∈ A := (hH_supp hxy).2
          have hadj_rem : G_rem.Adj ⟨⟨x, hxA⟩, hxns⟩ ⟨⟨y, hyA⟩, hyn⟩ := hxy
          have hmk : G_rem.connectedComponentMk ⟨⟨y, hyA⟩, hyn⟩ = C :=
            (ConnectedComponent.eq.mpr hadj_rem.reachable.symm).trans hmkx
          exact Finset.mem_filter.mpr ⟨hyA, hyA, hyn, hmk⟩
        · intro x y hxy hx hy
          rw [componentSubgraph_adj_iff]
          rw [Finset.mem_union] at hy
          rcases hy with hyC | hyS
          · exact ⟨hxy, Or.inl ⟨hx, hyC⟩⟩
          · exact ⟨hxy, Or.inr (Or.inl ⟨hx, hyS⟩)⟩
      · rw [List.map_map]
        calc _ = (comps.map (fun C => (C_verts C).card)).sum := by
              congr 1
              refine List.map_congr_left fun C _ => ?_
              dsimp only [Function.comp]
              rw [(buildShortcutPlan_roots ..).1, hC_sdiff C]
          _ ≤ A.card := by
              have hsum : (comps.map (fun C => (C_verts C).card)).sum =
                  ∑ C ∈ (Finset.univ : Finset G_rem.ConnectedComponent), (C_verts C).card := by
                rw [(List.sum_toFinset (fun C => (C_verts C).card) (Finset.nodup_toList _)).symm]
                simp
              rw [hsum]
              have hdisj :
                  ((Finset.univ : Finset G_rem.ConnectedComponent) : Set G_rem.ConnectedComponent)
                    |>.PairwiseDisjoint C_verts := fun C₁ _ C₂ _ hne => hC_disj hne
              rw [← Finset.card_biUnion hdisj]
              refine Finset.card_le_card ?_
              intro v hv
              rw [Finset.mem_biUnion] at hv
              obtain ⟨C, _, hvC⟩ := hv
              exact (Finset.mem_filter.mp hvC).1

/-- `buildShortcutPlan` always produces a structurally valid `ShortcutPlan` whenever `H` is
supported on `A` and `V₀ ⊆ A`. -/
theorem buildShortcutPlan_valid [DecidableEq V] {p : ℕ}
    (A : Finset V) (H : SimpleGraph V) (D : TreeDecompOn H A p) (V₀ : Finset V)
    (hH_supp : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ A ∧ v ∈ A) (hV₀ : V₀ ⊆ A) :
    (buildShortcutPlan A H D V₀).Valid p :=
  buildShortcutPlan_valid_aux A.card A H D V₀ hH_supp hV₀ rfl

/-- Every recursive child component `ch.activeVerts \ S` in a `ShortcutPlan` is nonempty. -/
def ShortcutPlan.NonemptyComponents [DecidableEq V] : ShortcutPlan V → Prop
  | .leaf _ _ _ => True
  | .branch _ _ _ S children =>
      ∀ ch ∈ children, (ch.activeVerts \ S).Nonempty ∧ ch.NonemptyComponents

lemma ShortcutPlan.nonemptyComponents_leaf [DecidableEq V]
    (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).NonemptyComponents := by
  rw [ShortcutPlan.NonemptyComponents]
  trivial

lemma ShortcutPlan.nonemptyComponents_branch_iff [DecidableEq V]
    (A : Finset V) (H : SimpleGraph V) (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).NonemptyComponents ↔
      ∀ ch ∈ children, (ch.activeVerts \ S).Nonempty ∧ ch.NonemptyComponents := by
  rw [ShortcutPlan.NonemptyComponents]

private theorem buildShortcutPlan_nonemptyComponents_aux [DecidableEq V] {p : ℕ} :
    ∀ (n : ℕ) (A : Finset V) (H : SimpleGraph V) (D : TreeDecompOn H A p) (V₀ : Finset V),
      A.card = n → (buildShortcutPlan A H D V₀).NonemptyComponents := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A H D V₀ hcard
    unfold buildShortcutPlan
    split_ifs with hbase
    · exact ShortcutPlan.nonemptyComponents_leaf A H V₀
    · set t := (findSeparatorBagTimeM D).ret
      set S := D.bag t
      let G_rem := (H.induce (A : Set V)).induce {x : A | x.1 ∈ S}ᶜ
      let C_verts : G_rem.ConnectedComponent → Finset V := fun C =>
        A.filter fun v => ∃ (hv : v ∈ A) (hns : v ∉ S),
          G_rem.connectedComponentMk ⟨⟨v, hv⟩, hns⟩ = C
      have hC_disj_S : ∀ C, Disjoint (C_verts C) S := by
        intro C
        rw [Finset.disjoint_left]
        intro v hv
        obtain ⟨_, hns, _⟩ := (Finset.mem_filter.mp hv).2
        exact hns
      have hC_card : ∀ C, 2 * (C_verts C).card ≤ A.card := by
        intro C
        have hspec := (findSeparatorBagTimeM_spec D).2.1.two_mul_ncard_le C
        have hcard_A : Nat.card (A : Set V) = A.card := by simp
        rw [hcard_A] at hspec
        have hle : (C_verts C).card ≤ C.supp.ncard := by
          let g : {y : A // y.1 ∉ S} → V := fun x => x.1.1
          have hginj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
          have h1 : C.supp.ncard = (g '' C.supp).ncard :=
            (Set.ncard_image_of_injective C.supp hginj).symm
          rw [h1]
          have hsub : (C_verts C : Set V) ⊆ g '' C.supp := by
            intro v hv
            rw [Finset.mem_coe, Finset.mem_filter] at hv
            obtain ⟨_, hvA, hns, hmk⟩ := hv
            exact ⟨⟨⟨v, hvA⟩, hns⟩, by rw [ConnectedComponent.mem_supp_iff]; exact hmk, rfl⟩
          calc (C_verts C).card = (C_verts C : Set V).ncard := (Set.ncard_coe_finset _).symm
            _ ≤ (g '' C.supp).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      rw [ShortcutPlan.nonemptyComponents_branch_iff]
      intro ch hch
      rw [List.mem_map] at hch
      obtain ⟨C, _, rfl⟩ := hch
      have hS_card : S.card ≤ p + 1 := D.bag_card_le t
      have hAi_lt : (C_verts C ∪ S).card < n := by
        have h1 : (C_verts C ∪ S).card ≤ (C_verts C).card + S.card := Finset.card_union_le _ _
        have h2 := hC_card C
        omega
      refine ⟨?_, ih _ hAi_lt _ _ _ _ rfl⟩
      rw [(buildShortcutPlan_roots ..).1, Finset.union_sdiff_cancel_right (hC_disj_S C)]
      obtain ⟨⟨⟨v, hvA⟩, hns⟩, hvC⟩ := C.nonempty_supp
      rw [ConnectedComponent.mem_supp_iff] at hvC
      exact ⟨v, Finset.mem_filter.mpr ⟨hvA, hvA, hns, hvC⟩⟩

/-- Every plan constructed by `buildShortcutPlan` has nonempty component differences `A_i \ S`. -/
theorem buildShortcutPlan_nonemptyComponents [DecidableEq V] {p : ℕ}
    (A : Finset V) (H : SimpleGraph V) (D : TreeDecompOn H A p) (V₀ : Finset V) :
    (buildShortcutPlan A H D V₀).NonemptyComponents :=
  buildShortcutPlan_nonemptyComponents_aux A.card A H D V₀ rfl

end ShortcutPlanDefs

section LemmasOneAndTwo

variable {V : Type*}

private lemma exists_mem_eq_foldr_max {α : Type*} (f : α → ℕ) :
    ∀ (l : List α), 0 < (l.map f).foldr max 0 → ∃ x ∈ l, f x = (l.map f).foldr max 0
  | [], h => by simp at h
  | a :: t, h => by
    simp only [List.map_cons, List.foldr_cons] at h ⊢
    rcases max_cases (f a) ((t.map f).foldr max 0) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact ⟨a, List.mem_cons_self, heq.symm⟩
    · rw [heq] at h ⊢
      obtain ⟨x, hx, hfx⟩ := exists_mem_eq_foldr_max f t h
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private lemma three_halves_pow_le_card [DecidableEq V] {p : ℕ} :
    ∀ {plan : ShortcutPlan V}, plan.Valid p → 2 ≤ plan.depth →
      ((3 : ℝ) / 2) ^ plan.depth ≤ (plan.activeVerts.card : ℝ)
  | .leaf _ _ _, _, h2 => by simp at h2
  | .branch A H V₀ S children, hval, _ => by
    rw [ShortcutPlan.valid_branch_iff] at hval
    obtain ⟨hbig, _, _, _, _, hch, _, _, _⟩ := hval
    have hA7 : (7 : ℝ) ≤ A.card := by
      have : 7 ≤ A.card := by omega
      exact_mod_cast this
    simp only [ShortcutPlan.depth_branch, ShortcutPlan.activeVerts_branch]
    by_cases hmax : (children.map ShortcutPlan.depth).foldr max 0 ≤ 1
    · have hpow : ((3 : ℝ) / 2) ^ (1 + (children.map ShortcutPlan.depth).foldr max 0) ≤
          ((3 : ℝ) / 2) ^ 2 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show ((3 : ℝ) / 2) ^ 2 ≤ (7 : ℝ) by norm_num]
    · obtain ⟨ch, hch_mem, hch_eq⟩ :=
        exists_mem_eq_foldr_max ShortcutPlan.depth children (by omega)
      have hch_ge2 : 2 ≤ ch.depth := by omega
      have hch_ih := three_halves_pow_le_card (hch ch hch_mem).1 hch_ge2
      have hch_card : (3 : ℝ) / 2 * (ch.activeVerts.card : ℝ) ≤ (A.card : ℝ) := by
        have hnat : 3 * ch.activeVerts.card ≤ 2 * A.card := (hch ch hch_mem).2.1
        have hreal : (3 : ℝ) * (ch.activeVerts.card : ℝ) ≤ 2 * (A.card : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [← hch_eq, pow_add, pow_one]
      calc (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ch.depth
          ≤ (3 / 2 : ℝ) * (ch.activeVerts.card : ℝ) :=
            mul_le_mul_of_nonneg_left hch_ih (by norm_num)
        _ ≤ (A.card : ℝ) := hch_card

/-- **Lemma 1** (`lemma:DepthOfAlgorithmisNotBig`): The recursion depth of Algorithm 1 on any
width-`≤ p` valid `ShortcutPlan` with `|A| ≥ 2` is at most `log_{1.5} |A|`. -/
theorem recursion_depth_bound [DecidableEq V] {p : ℕ} {plan : ShortcutPlan V}
    (hval : plan.Valid p) (hcard : 2 ≤ plan.activeVerts.card) :
    (plan.depth : ℝ) ≤ Real.logb (3 / 2) (plan.activeVerts.card : ℝ) := by
  have hbase_gt : (1 : ℝ) < 3 / 2 := by norm_num
  have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos hbase_gt
  have hA_pos : (0 : ℝ) < plan.activeVerts.card := by
    have : 0 < plan.activeVerts.card := by omega
    exact_mod_cast this
  rw [Real.logb, le_div_iff₀ hlog_pos, ← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 2),
    Real.rpow_natCast]
  refine Real.log_le_log (by positivity) ?_
  by_cases h2 : 2 ≤ plan.depth
  · exact three_halves_pow_le_card hval h2
  · have hd1 : plan.depth = 1 := by have := plan.depth_pos; omega
    rw [hd1, pow_one]
    have hA2 : (2 : ℝ) ≤ plan.activeVerts.card := by exact_mod_cast hcard
    linarith

/-- Explicit integer hop-budget form of Lemma 1 valid for every cardinality `|A|`. -/
theorem recursion_depth_le_max_floor_logb [DecidableEq V] {p : ℕ} {plan : ShortcutPlan V}
    (hval : plan.Valid p) :
    plan.depth ≤ max 1 (Nat.floor (Real.logb (3 / 2) (plan.activeVerts.card : ℝ))) := by
  by_cases hcard : 2 ≤ plan.activeVerts.card
  · have h := recursion_depth_bound hval hcard
    have hle : plan.depth ≤ Nat.floor (Real.logb (3 / 2) (plan.activeVerts.card : ℝ)) :=
      Nat.le_floor h
    exact hle.trans (le_max_right _ _)
  · have hd1 : plan.depth = 1 := by
      cases plan with
      | leaf _ _ _ => simp
      | branch A H V₀ S children =>
        rw [ShortcutPlan.valid_branch_iff] at hval
        simp only [ShortcutPlan.activeVerts_branch] at hcard
        have hbig : 6 * (p + 1) < A.card := hval.1
        omega
    rw [hd1]
    exact le_max_left _ _

/-- Elementary explicit linear-in-`log` bound for Lemma 1 (`depth ≤ 3 * log |A|` for `|A| ≥ 2`). -/
theorem recursion_depth_le_three_mul_log [DecidableEq V] {p : ℕ} {plan : ShortcutPlan V}
    (hval : plan.Valid p) (hcard : 2 ≤ plan.activeVerts.card) :
    (plan.depth : ℝ) ≤ 3 * Real.log (plan.activeVerts.card : ℝ) := by
  have h1 := recursion_depth_bound hval hcard
  rw [Real.logb] at h1
  have hlog32 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have hlogn : 0 ≤ Real.log (plan.activeVerts.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ plan.activeVerts.card by omega))
  calc (plan.depth : ℝ)
      ≤ Real.log (plan.activeVerts.card : ℝ) / Real.log (3 / 2) := h1
    _ ≤ Real.log (plan.activeVerts.card : ℝ) / (1 / 3) :=
        div_le_div_of_nonneg_left hlogn (by norm_num) hlog32
    _ = 3 * Real.log (plan.activeVerts.card : ℝ) := by ring

/-- **Lemma 2** (`lemma:SizeOfStartingSetsAreNotBig`): In every recursive call of Algorithm 1,
the starting vertex set size is bounded by `|V₀| + (p + 1) * (depth - 1)`. -/
theorem starting_set_size_bound [DecidableEq V] {p : ℕ} :
    ∀ {plan : ShortcutPlan V}, plan.Valid p →
      plan.maxStartSize ≤ plan.startSet.card + (p + 1) * (plan.depth - 1)
  | .leaf _ _ V₀, _ => by simp
  | .branch A H V₀ S children, hval => by
    rw [ShortcutPlan.valid_branch_iff] at hval
    obtain ⟨_, _, _, _, hScard, hch, _, _, _⟩ := hval
    simp only [ShortcutPlan.maxStartSize_branch, ShortcutPlan.startSet_branch,
      ShortcutPlan.depth_branch, Nat.add_sub_cancel_left]
    refine max_le (Nat.le_add_right _ _) ?_
    refine foldr_max_le ShortcutPlan.maxStartSize _ children fun ch hmem => ?_
    have hch_val := (hch ch hmem).1
    have hch_start : ch.startSet = ch.activeVerts ∩ (V₀ ∪ S) := (hch ch hmem).2.2.2.2.2
    have hch_scard : ch.startSet.card ≤ V₀.card + (p + 1) := by
      rw [hch_start]
      calc (ch.activeVerts ∩ (V₀ ∪ S)).card
          ≤ (V₀ ∪ S).card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ V₀.card + S.card := Finset.card_union_le V₀ S
        _ ≤ V₀.card + (p + 1) := Nat.add_le_add_left hScard _
    have hch_ih := starting_set_size_bound hch_val
    have hch_d : ch.depth ≤ (children.map ShortcutPlan.depth).foldr max 0 :=
      le_foldr_max ShortcutPlan.depth children hmem
    have hch_pos := ch.depth_pos
    have hmul : (p + 1) + (p + 1) * (ch.depth - 1) = (p + 1) * ch.depth := by
      conv_rhs => rw [show ch.depth = (ch.depth - 1) + 1 by omega]
      ring
    have hmul2 : (p + 1) * ch.depth ≤ (p + 1) * (children.map ShortcutPlan.depth).foldr max 0 :=
      Nat.mul_le_mul_left _ hch_d
    omega

/-- Combined asymptotic form of Lemma 2: `maxStartSize ≤ |V₀| + 3 * (p + 1) * log |A|` for
`|A| ≥ 2`. -/
theorem starting_set_size_bound_log [DecidableEq V] {p : ℕ} {plan : ShortcutPlan V}
    (hval : plan.Valid p) (hcard : 2 ≤ plan.activeVerts.card) :
    (plan.maxStartSize : ℝ) ≤ (plan.startSet.card : ℝ) +
      3 * ((p : ℝ) + 1) * Real.log (plan.activeVerts.card : ℝ) := by
  have h1 : (plan.maxStartSize : ℝ) ≤ (plan.startSet.card : ℝ) +
      ((p : ℝ) + 1) * (plan.depth : ℝ) := by
    have hnat := starting_set_size_bound hval
    have hle : plan.maxStartSize ≤ plan.startSet.card + (p + 1) * plan.depth :=
      hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
    exact_mod_cast hle
  have h2 := recursion_depth_le_three_mul_log hval hcard
  have hp : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
  nlinarith

end LemmasOneAndTwo

section ShortcutAlgorithms

variable {V : Type*} [DecidableEq V]

/-- Pairs of distinct reachable vertices emitted by a base-case leaf. -/
noncomputable def leafShortcutPairs (A : Finset V) (H : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact ((A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ H.Reachable p.1 p.2).image fun p => s(p.1, p.2)

/-- Pairs of distinct reachable vertices emitted between `V₀ ∪ S` and `S` at a branch node. -/
noncomputable def branchShortcutPairs (H : SimpleGraph V) (V₀ S : Finset V) : Finset (Sym2 V) := by
  classical
  exact (((V₀ ∪ S) ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ H.Reachable p.1 p.2).image
    fun p => s(p.1, p.2)

lemma card_leafShortcutPairs_le (A : Finset V) (H : SimpleGraph V) :
    (leafShortcutPairs A H).card ≤ A.card * A.card := by
  classical
  unfold leafShortcutPairs
  calc (((A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ H.Reachable p.1 p.2).image
          fun p => s(p.1, p.2)).card
      ≤ ((A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ H.Reachable p.1 p.2).card := Finset.card_image_le
    _ ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
    _ = A.card * A.card := Finset.card_product A A

lemma card_branchShortcutPairs_le (H : SimpleGraph V) (V₀ S : Finset V) :
    (branchShortcutPairs H V₀ S).card ≤ (V₀.card + S.card) * S.card := by
  classical
  unfold branchShortcutPairs
  calc ((((V₀ ∪ S) ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ H.Reachable p.1 p.2).image
          fun p => s(p.1, p.2)).card
      ≤ (((V₀ ∪ S) ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ H.Reachable p.1 p.2).card :=
        Finset.card_image_le
    _ ≤ ((V₀ ∪ S) ×ˢ S).card := Finset.card_filter_le _ _
    _ = (V₀ ∪ S).card * S.card := Finset.card_product _ _
    _ ≤ (V₀.card + S.card) * S.card := Nat.mul_le_mul_right _ (Finset.card_union_le V₀ S)

lemma mem_leafShortcutPairs_of_reachable {A : Finset V} {H : SimpleGraph V} {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) (hr : H.Reachable u v) :
    s(u, v) ∈ leafShortcutPairs A H := by
  classical
  unfold leafShortcutPairs
  exact Finset.mem_image.mpr ⟨(u, v),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hne, hr⟩, rfl⟩

lemma mem_branchShortcutPairs_of_reachable {H : SimpleGraph V} {V₀ S : Finset V} {u v : V}
    (hu : u ∈ V₀ ∪ S) (hv : v ∈ S) (hne : u ≠ v) (hr : H.Reachable u v) :
    s(u, v) ∈ branchShortcutPairs H V₀ S := by
  classical
  unfold branchShortcutPairs
  exact Finset.mem_image.mpr ⟨(u, v),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hne, hr⟩, rfl⟩

lemma mem_leafShortcutPairs_reachable {A : Finset V} {H : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ leafShortcutPairs A H) : H.Reachable e.out.1 e.out.2 := by
  classical
  unfold leafShortcutPairs at he
  rw [Finset.mem_image] at he
  obtain ⟨⟨u, v⟩, hp, hpe⟩ := he
  rw [Finset.mem_filter] at hp
  have hout : s(e.out.1, e.out.2) = s(u, v) := (Quot.out_eq e).trans hpe.symm
  rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hp.2.2
  · rw [h1, h2]; exact hp.2.2.symm

lemma mem_branchShortcutPairs_reachable {H : SimpleGraph V} {V₀ S : Finset V} {e : Sym2 V}
    (he : e ∈ branchShortcutPairs H V₀ S) : H.Reachable e.out.1 e.out.2 := by
  classical
  unfold branchShortcutPairs at he
  rw [Finset.mem_image] at he
  obtain ⟨⟨u, v⟩, hp, hpe⟩ := he
  rw [Finset.mem_filter] at hp
  have hout : s(e.out.1, e.out.2) = s(u, v) := (Quot.out_eq e).trans hpe.symm
  rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hp.2.2
  · rw [h1, h2]; exact hp.2.2.symm

lemma mem_branchShortcutPairs_endpoints {H : SimpleGraph V} {V₀ S : Finset V} {u v : V}
    (he : s(u, v) ∈ branchShortcutPairs H V₀ S) :
    (u ∈ V₀ ∪ S ∧ v ∈ S) ∨ (v ∈ V₀ ∪ S ∧ u ∈ S) := by
  classical
  unfold branchShortcutPairs at he
  rw [Finset.mem_image] at he
  obtain ⟨⟨a, b⟩, hp, hpe⟩ := he
  rw [Finset.mem_filter, Finset.mem_product] at hp
  rcases Sym2.eq_iff.mp hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hp.1
  · exact Or.inr ⟨hp.1.1, hp.1.2⟩

/-- Set of all shortcut edges emitted across a `ShortcutPlan` (purely public). -/
noncomputable def ShortcutPlan.shortcutEdges : ShortcutPlan V → Finset (Sym2 V)
  | .leaf A H _ => leafShortcutPairs A H
  | .branch _ H V₀ S children =>
      branchShortcutPairs H V₀ S ∪
        children.foldr (fun ch acc => ch.shortcutEdges ∪ acc) ∅

@[simp] lemma ShortcutPlan.shortcutEdges_leaf (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).shortcutEdges = leafShortcutPairs A H := by
  rw [ShortcutPlan.shortcutEdges]

@[simp] lemma ShortcutPlan.shortcutEdges_branch (A : Finset V) (H : SimpleGraph V)
    (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).shortcutEdges =
      branchShortcutPairs H V₀ S ∪
        children.foldr (fun ch acc => ch.shortcutEdges ∪ acc) ∅ := by
  rw [ShortcutPlan.shortcutEdges]

/-- Reachable distinct ordered pairs in `A ×ˢ B` with respect to `H`. -/
noncomputable def reachablePairs (A B : Finset V) (H : SimpleGraph V) : Finset (V × V) := by
  classical
  exact (A ×ˢ B).filter fun p => p.1 ≠ p.2 ∧ H.Reachable p.1 p.2

lemma card_reachablePairs_le (A B : Finset V) (H : SimpleGraph V) :
    (reachablePairs A B H).card ≤ A.card * B.card := by
  classical
  rw [reachablePairs]
  calc ((A ×ˢ B).filter fun p => p.1 ≠ p.2 ∧ H.Reachable p.1 p.2).card
      ≤ (A ×ˢ B).card := Finset.card_filter_le _ _
    _ = A.card * B.card := Finset.card_product A B

/-- **Algorithm 1** (`alg:compute-shortcut-edges`, `ComputeEdges`): list of weighted shortcut
triples `(v, u, d_{H, w}(v, u))` generated by `plan` on weight function `w`. -/
noncomputable def ShortcutPlan.computeEdges (w : Sym2 V → ℝ) :
    ShortcutPlan V → List (V × V × ℝ)
  | .leaf A H _ =>
      (reachablePairs A A H).toList.map fun p => (p.1, p.2, H.vertexDist w p.1 p.2)
  | .branch _ H V₀ S children =>
      let localList :=
        (reachablePairs (V₀ ∪ S) S H).toList.map fun p => (p.1, p.2, H.vertexDist w p.1 p.2)
      localList ++ children.flatMap (ShortcutPlan.computeEdges w)

@[simp] lemma ShortcutPlan.computeEdges_leaf (w : Sym2 V → ℝ)
    (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).computeEdges w =
      (reachablePairs A A H).toList.map fun p => (p.1, p.2, H.vertexDist w p.1 p.2) := by
  rw [ShortcutPlan.computeEdges]

@[simp] lemma ShortcutPlan.computeEdges_branch (w : Sym2 V → ℝ)
    (A : Finset V) (H : SimpleGraph V) (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).computeEdges w =
      (reachablePairs (V₀ ∪ S) S H).toList.map (fun p => (p.1, p.2, H.vertexDist w p.1 p.2)) ++
        children.flatMap (ShortcutPlan.computeEdges w) := by
  rw [ShortcutPlan.computeEdges]

/-- **Algorithm 2 topology** (`alg:cunstruct-shortcut-graph`, `ConstructGraph`): the public
shortcut graph `G'` whose edges are those of `G` together with all emitted shortcut pairs. -/
noncomputable def ShortcutPlan.graphTopology (plan : ShortcutPlan V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (plan.graph.Adj u v ∨ s(u, v) ∈ plan.shortcutEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr (by rwa [Sym2.eq_swap])⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma ShortcutPlan.graphTopology_adj_iff (plan : ShortcutPlan V) {u v : V} :
    plan.graphTopology.Adj u v ↔ u ≠ v ∧ (plan.graph.Adj u v ∨ s(u, v) ∈ plan.shortcutEdges) := by
  rfl

/-- `WithTop ℝ`-valued minimum shortcut edge weight over all pairs emitted in `plan`. -/
noncomputable def ShortcutPlan.shortcutWeightTop (w : Sym2 V → ℝ) (e : Sym2 V) :
    ShortcutPlan V → WithTop ℝ
  | .leaf A H _ =>
      if e ∈ leafShortcutPairs A H then (H.vertexDist w e.out.1 e.out.2 : WithTop ℝ) else ⊤
  | .branch _ H V₀ S children =>
      min
        (if e ∈ branchShortcutPairs H V₀ S then
          (H.vertexDist w e.out.1 e.out.2 : WithTop ℝ) else ⊤)
        (children.foldr (fun ch acc => min (ch.shortcutWeightTop w e) acc) ⊤)

@[simp] lemma ShortcutPlan.shortcutWeightTop_leaf (w : Sym2 V → ℝ) (e : Sym2 V)
    (A : Finset V) (H : SimpleGraph V) (V₀ : Finset V) :
    (ShortcutPlan.leaf A H V₀).shortcutWeightTop w e =
      if e ∈ leafShortcutPairs A H then (H.vertexDist w e.out.1 e.out.2 : WithTop ℝ) else ⊤ := by
  rw [ShortcutPlan.shortcutWeightTop]

@[simp] lemma ShortcutPlan.shortcutWeightTop_branch (w : Sym2 V → ℝ) (e : Sym2 V)
    (A : Finset V) (H : SimpleGraph V) (V₀ S : Finset V) (children : List (ShortcutPlan V)) :
    (ShortcutPlan.branch A H V₀ S children).shortcutWeightTop w e =
      min
        (if e ∈ branchShortcutPairs H V₀ S then
          (H.vertexDist w e.out.1 e.out.2 : WithTop ℝ) else ⊤)
        (children.foldr (fun ch acc => min (ch.shortcutWeightTop w e) acc) ⊤) := by
  rw [ShortcutPlan.shortcutWeightTop]

/-- `WithTop ℝ`-valued edge weight of `G'` produced by Algorithm 2 (`ConstructGraph`), taking the
minimum of the original edge weight `w e` (if `e ∈ E(G)`) and all emitted shortcut weights. -/
noncomputable def ShortcutPlan.constructGraphWeightTop (plan : ShortcutPlan V)
    (w : Sym2 V → ℝ) (e : Sym2 V) : WithTop ℝ := by
  classical
  exact min (if e ∈ plan.graph.edgeSet then (w e : WithTop ℝ) else ⊤) (plan.shortcutWeightTop w e)

lemma ShortcutPlan.constructGraphWeightTop_eq_min (plan : ShortcutPlan V)
    (w : Sym2 V → ℝ) (e : Sym2 V) [Decidable (e ∈ plan.graph.edgeSet)] :
    plan.constructGraphWeightTop w e =
      min (if e ∈ plan.graph.edgeSet then (w e : WithTop ℝ) else ⊤)
        (plan.shortcutWeightTop w e) := by
  rw [ShortcutPlan.constructGraphWeightTop]
  congr 1
  by_cases h : e ∈ plan.graph.edgeSet <;> simp [h]

/-- **Algorithm 2 weights** (`alg:cunstruct-shortcut-graph`, `ConstructGraph`): real-valued edge
weights `w'` of the intermediate shortcut graph `G'`. -/
noncomputable def ShortcutPlan.constructGraphWeight (plan : ShortcutPlan V)
    (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  (plan.constructGraphWeightTop w e).untopD 0

lemma ShortcutPlan.graph_le_graphTopology (plan : ShortcutPlan V) :
    plan.graph ≤ plan.graphTopology :=
  fun _ _ h => (plan.graphTopology_adj_iff).mpr ⟨h.ne, Or.inl h⟩

private lemma foldr_union_mem {α : Type*} (f : α → Finset (Sym2 V)) (e : Sym2 V) :
    ∀ l : List α, e ∈ l.foldr (fun ch acc => f ch ∪ acc) ∅ ↔ ∃ ch ∈ l, e ∈ f ch
  | [] => by simp
  | a :: t => by
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons]
    rw [foldr_union_mem f e t]
    constructor
    · rintro (h | ⟨ch, hmem, he⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨ch, Or.inr hmem, he⟩
    · rintro ⟨ch, rfl | hmem, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨ch, hmem, he⟩

omit [DecidableEq V] in
private lemma foldr_min_ne_top (f : ShortcutPlan V → WithTop ℝ) :
    ∀ l : List (ShortcutPlan V),
      l.foldr (fun ch acc => min (f ch) acc) ⊤ ≠ ⊤ ↔ ∃ ch ∈ l, f ch ≠ ⊤
  | [] => by simp
  | a :: t => by
    simp only [List.foldr_cons, ne_eq, min_eq_top, not_and_or, List.mem_cons]
    rw [← ne_eq, ← ne_eq, foldr_min_ne_top f t]
    constructor
    · rintro (h | ⟨ch, hmem, hf⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨ch, Or.inr hmem, hf⟩
    · rintro ⟨ch, rfl | hmem, hf⟩
      · exact Or.inl hf
      · exact Or.inr ⟨ch, hmem, hf⟩

lemma ShortcutPlan.shortcutWeightTop_ne_top_iff (w : Sym2 V → ℝ) (e : Sym2 V) :
    ∀ plan : ShortcutPlan V, plan.shortcutWeightTop w e ≠ ⊤ ↔ e ∈ plan.shortcutEdges
  | .leaf A H _ => by simp
  | .branch _ H V₀ S children => by
    simp only [ShortcutPlan.shortcutWeightTop_branch, ShortcutPlan.shortcutEdges_branch,
      Finset.mem_union, ne_eq, min_eq_top, not_and_or]
    rw [← ne_eq, ← ne_eq, foldr_min_ne_top]
    constructor
    · rintro (h | ⟨ch, hmem, hne⟩)
      · left; by_contra hnot; exact h (by simp [hnot])
      · right; rw [foldr_union_mem]
        exact ⟨ch, hmem, (shortcutWeightTop_ne_top_iff w e ch).mp hne⟩
    · rintro (h | h)
      · left; simp [h]
      · right; rw [foldr_union_mem] at h
        obtain ⟨ch, hmem, he⟩ := h
        exact ⟨ch, hmem, (shortcutWeightTop_ne_top_iff w e ch).mpr he⟩

lemma ShortcutPlan.constructGraphWeightTop_ne_top_iff (plan : ShortcutPlan V) (w : Sym2 V → ℝ)
    {u v : V} (hne : u ≠ v) :
    plan.constructGraphWeightTop w s(u, v) ≠ ⊤ ↔ plan.graphTopology.Adj u v := by
  classical
  rw [plan.constructGraphWeightTop_eq_min, plan.graphTopology_adj_iff]
  simp only [ne_eq, min_eq_top, not_and_or]
  rw [← ne_eq, ← ne_eq, plan.shortcutWeightTop_ne_top_iff w s(u, v)]
  constructor
  · rintro (h | h)
    · refine ⟨hne, Or.inl ?_⟩
      by_contra hnot
      exact h (by simp [show s(u, v) ∉ plan.graph.edgeSet from hnot])
    · exact ⟨hne, Or.inr h⟩
  · rintro ⟨_, h | h⟩
    · left; simp [show s(u, v) ∈ plan.graph.edgeSet from h]
    · exact Or.inr h

lemma ShortcutPlan.constructGraphWeightTop_eq_coe (plan : ShortcutPlan V) (w : Sym2 V → ℝ)
    {u v : V} (hadj : plan.graphTopology.Adj u v) :
    plan.constructGraphWeightTop w s(u, v) = (plan.constructGraphWeight w s(u, v) : WithTop ℝ) := by
  have hne : plan.constructGraphWeightTop w s(u, v) ≠ ⊤ :=
    (plan.constructGraphWeightTop_ne_top_iff w hadj.ne).mpr hadj
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
  simp [ShortcutPlan.constructGraphWeight, ← hr]

/-- Every edge weight in `G'` is at most the corresponding edge weight in `G` (for `e ∈ E(G)`). -/
lemma ShortcutPlan.constructGraphWeight_le_orig (plan : ShortcutPlan V) (w : Sym2 V → ℝ)
    {u v : V} (hadj : plan.graph.Adj u v) :
    plan.constructGraphWeight w s(u, v) ≤ w s(u, v) := by
  classical
  have h1 : plan.constructGraphWeightTop w s(u, v) ≤ (w s(u, v) : WithTop ℝ) := by
    rw [plan.constructGraphWeightTop_eq_min]
    refine (min_le_left _ _).trans ?_
    simp [show s(u, v) ∈ plan.graph.edgeSet from hadj]
  rw [plan.constructGraphWeightTop_eq_coe w (plan.graph_le_graphTopology hadj),
    WithTop.coe_le_coe] at h1
  exact h1

end ShortcutAlgorithms

end Papers.arxiv_2306_05916
