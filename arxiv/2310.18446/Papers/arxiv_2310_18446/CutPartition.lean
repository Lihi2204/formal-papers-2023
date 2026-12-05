module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v1),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18446.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tree Edge Cut Partition and Expected Removed Cross Nodes

Formalization of the tree-edge cut partition and the
expected removed-node bound (`appendix.tex:233-239`) of `arXiv:2310.18446v1` under standard Lean
axioms:

1. **Tree Edge Cut Decomposition & 4-Piece Euler Tour Partition**: induced subtrees `T₁, T₂` on
   `T.edgeSide u v` and `T.edgeSide v u`, arc partition
   `EulerTourArc T ≃ EulerTourArc T₁ ⊕ EulerTourArc T₂ ⊕ Bool` of size `n + m + 2 = 3 * |V| - 2`,
   4-piece decomposition `cutPieceEquiv`, and subtype `CircularOrder` inheritance and order
   preservation on `T₁, T₂`.
2. **Removed Cut Nodes & Geometric Height Expectation**: `removedCutNodes ≤ 4 ∑ (h e + 1)` and
   `𝔼[removedCutNodes] ≤ 4 * (3 * |V| - 2) / (1 - p) ≤ 12 / (1 - p) * |V|`.

## Main declarations

- `Papers.arxiv_2310_18446.isTree_induce_edgeSide`,
  `Papers.arxiv_2310_18446.disjoint_edgeSide_of_isTree`,
  `Papers.arxiv_2310_18446.card_edgeSide_add_card_edgeSide`
- `Papers.arxiv_2310_18446.embedSideArc`,
  `Papers.arxiv_2310_18446.eulerTourArcCutEquiv`,
  `Papers.arxiv_2310_18446.card_eulerTourArc_cut_partition`,
  `Papers.arxiv_2310_18446.cutPieceEquiv`,
  `Papers.arxiv_2310_18446.btw_sideOneArcs_iff`,
  `Papers.arxiv_2310_18446.btw_sideTwoArcs_iff`
- `Papers.arxiv_2310_18446.removedCutNodes`,
  `Papers.arxiv_2310_18446.removedCutNodes_le`,
  `Papers.arxiv_2310_18446.expected_sum_height_add_one`,
  `Papers.arxiv_2310_18446.expected_removedCutNodes_le`

## Source correspondence

- `body.tex`,
  `appendix.tex` (`\label{alg:cut}`, lines 233–239).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Function MeasureTheory Order.Circular ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Tree Edge Cut Decomposition & 4-Piece Euler Tour Partition -/

section TreeCutPartition

variable {V : Type*}

/-- Both sides `T.edgeSide u v` and `T.edgeSide v u` are nonempty. -/
theorem nonempty_edgeSide [Fintype V] (T : SimpleGraph V) (u v : V) :
    Nonempty (T.edgeSide u v : Set V) := ⟨⟨u, T.self_mem_edgeSide u v⟩⟩

/-- In a finite tree `T`, the subgraph induced on `T.edgeSide u v` is a tree. -/
theorem isTree_induce_edgeSide [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (_huv : T.Adj u v) : (T.induce (T.edgeSide u v : Set V)).IsTree := by
  let _ : Nonempty (T.edgeSide u v : Set V) := nonempty_edgeSide T u v
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩, hT.isAcyclic.induce _⟩
  obtain ⟨q⟩ := SimpleGraph.reachable_deleteEdges_of_mem_edgeSide hx hy
  have hwalk : ∀ {a b : V} (ha : a ∈ T.edgeSide u v) (hb : b ∈ T.edgeSide u v),
      (T.deleteEdges {s(u, v)}).Walk a b →
      (T.induce (T.edgeSide u v : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb w; induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a c b hadj _ ih =>
      have hc := SimpleGraph.mem_edgeSide.mpr
        ((SimpleGraph.mem_edgeSide.mp ha).trans hadj.reachable)
      exact (SimpleGraph.induce_adj.mpr (SimpleGraph.deleteEdges_adj.mp hadj).1).reachable.trans
        (ih hc hb)
  exact hwalk hx hy q

/-- In a tree `T`, `T.edgeSide u v` and `T.edgeSide v u` are disjoint. -/
theorem disjoint_edgeSide_of_isTree [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) : Disjoint (T.edgeSide u v : Set V) (T.edgeSide v u : Set V) :=
  Finset.disjoint_coe.mpr
    ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) huv).disjoint_edgeSide

/-- In a finite tree `T`, the two sides of an edge `T.Adj u v` partition `V`. -/
theorem card_edgeSide_add_card_edgeSide [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) :
    Fintype.card (T.edgeSide u v : Set V) + Fintype.card (T.edgeSide v u : Set V) =
      Fintype.card V := by
  classical
  have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) huv
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  rw [← hbr.compl_edgeSide hT.connected.preconnected]; exact Finset.card_add_card_compl _

/-- Directed cut arc `(u, v)` in `EulerTourArc T`. -/
def cutArcLeft {T : SimpleGraph V} {u v : V} (huv : T.Adj u v) : EulerTourArc T :=
  ⟨(u, v), (eulerTourDigraph_adj T u v).mpr (Or.inl huv)⟩

/-- Definitional equation for `cutArcLeft`. -/
lemma cutArcLeft_def {T : SimpleGraph V} {u v : V} (huv : T.Adj u v) :
    cutArcLeft huv = ⟨(u, v), (eulerTourDigraph_adj T u v).mpr (Or.inl huv)⟩ := by rfl

/-- Directed cut arc `(v, u)` in `EulerTourArc T`. -/
def cutArcRight {T : SimpleGraph V} {u v : V} (huv : T.Adj u v) : EulerTourArc T :=
  ⟨(v, u), (eulerTourDigraph_adj T v u).mpr (Or.inl huv.symm)⟩

/-- Definitional equation for `cutArcRight`. -/
lemma cutArcRight_def {T : SimpleGraph V} {u v : V} (huv : T.Adj u v) :
    cutArcRight huv = ⟨(v, u), (eulerTourDigraph_adj T v u).mpr (Or.inl huv.symm)⟩ := by rfl

/-- The two cut arcs `(u, v)` and `(v, u)` are distinct. -/
theorem cutArcLeft_ne_cutArcRight {T : SimpleGraph V} {u v : V} (huv : T.Adj u v) :
    cutArcLeft huv ≠ cutArcRight huv :=
  fun h ↦ huv.ne (congrArg (fun a : EulerTourArc T ↦ a.1.1) h)

/-- Embedding of `EulerTourArc (T.induce S)` into `EulerTourArc T`. -/
def embedSideArc (T : SimpleGraph V) (S : Set V) : EulerTourArc (T.induce S) → EulerTourArc T
  | ⟨(a, b), hab⟩ => ⟨(a.1, b.1), (eulerTourDigraph_adj T a.1 b.1).mpr <|
      ((eulerTourDigraph_adj _ a b).mp hab).elim (fun h ↦ Or.inl (SimpleGraph.induce_adj.mp h))
        (fun h ↦ Or.inr (congrArg Subtype.val h))⟩

@[simp, grind =]
theorem embedSideArc_apply_val (T : SimpleGraph V) (S : Set V) (a : EulerTourArc (T.induce S)) :
    (embedSideArc T S a).1 = (a.1.1.1, a.1.2.1) := by
  rcases a with ⟨⟨_, _⟩, _⟩; rfl

/-- `embedSideArc` is injective. -/
theorem embedSideArc_injective (T : SimpleGraph V) (S : Set V) :
    Function.Injective (embedSideArc T S) := by
  rintro ⟨⟨⟨a₁, _⟩, ⟨b₁, _⟩⟩, _⟩ ⟨⟨⟨a₂, _⟩, ⟨b₂, _⟩⟩, _⟩ heq
  simp only [embedSideArc, Subtype.mk.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl

/-- Subtree arcs on side `u` of the cut edge `s(u, v)`. -/
def sideOneArcs [Fintype V] (T : SimpleGraph V) (u v : V) : Set (EulerTourArc T) :=
  Set.range (embedSideArc T (T.edgeSide u v : Set V))

/-- Embedded arcs from `T₁` lie in `sideOneArcs T u v`. -/
theorem embedSideArc_mem_sideOneArcs [Fintype V] (T : SimpleGraph V) (u v : V)
    (a : EulerTourArc (T.induce (T.edgeSide u v : Set V))) :
    embedSideArc T (T.edgeSide u v : Set V) a ∈ sideOneArcs T u v := ⟨a, rfl⟩

/-- Subtree arcs on side `v` of the cut edge `s(u, v)`. -/
def sideTwoArcs [Fintype V] (T : SimpleGraph V) (u v : V) : Set (EulerTourArc T) :=
  Set.range (embedSideArc T (T.edgeSide v u : Set V))

/-- Embedded arcs from `T₂` lie in `sideTwoArcs T u v`. -/
theorem embedSideArc_mem_sideTwoArcs [Fintype V] (T : SimpleGraph V) (u v : V)
    (a : EulerTourArc (T.induce (T.edgeSide v u : Set V))) :
    embedSideArc T (T.edgeSide v u : Set V) a ∈ sideTwoArcs T u v := ⟨a, rfl⟩

/-- Remaining Euler tour arcs after removing the two cut arcs `(u, v)` and `(v, u)`. -/
def remainingCutArcs {T : SimpleGraph V} {u v : V} (huv : T.Adj u v) : Set (EulerTourArc T) :=
  {e : EulerTourArc T | e ≠ cutArcLeft huv ∧ e ≠ cutArcRight huv}

@[simp, grind =]
theorem mem_remainingCutArcs_iff {T : SimpleGraph V} {u v : V} {huv : T.Adj u v}
    {e : EulerTourArc T} :
    e ∈ remainingCutArcs huv ↔ e ≠ cutArcLeft huv ∧ e ≠ cutArcRight huv := by rfl

private lemma mem_side_of_arc [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) (e : EulerTourArc T) (hneL : e ≠ cutArcLeft huv)
    (hneR : e ≠ cutArcRight huv) :
    (e.1.1 ∈ T.edgeSide u v ∧ e.1.2 ∈ T.edgeSide u v) ∨
      (e.1.1 ∈ T.edgeSide v u ∧ e.1.2 ∈ T.edgeSide v u) := by
  classical
  have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) huv
  have hcompl := hbr.compl_edgeSide hT.connected.preconnected
  rcases (eulerTourDigraph_adj T e.1.1 e.1.2).mp e.2 with hxy | hxy
  · have hiff := hxy.mem_edgeSide_iff fun hs ↦ (Sym2.eq_iff.mp hs).elim
      (fun ⟨h1, h2⟩ ↦ hneL (Subtype.ext (Prod.ext h1 h2)))
      (fun ⟨h1, h2⟩ ↦ hneR (Subtype.ext (Prod.ext h1 h2)))
    by_cases hx : e.1.1 ∈ T.edgeSide u v
    · exact Or.inl ⟨hx, hiff.mp hx⟩
    · refine Or.inr ⟨?_, ?_⟩ <;> rw [← hcompl, Finset.mem_compl]
      exacts [hx, mt hiff.mpr hx]
  · by_cases hx : e.1.1 ∈ T.edgeSide u v
    · exact Or.inl ⟨hx, hxy ▸ hx⟩
    · have hx2 : e.1.1 ∈ T.edgeSide v u := by rw [← hcompl]; exact Finset.mem_compl.mpr hx
      exact Or.inr ⟨hx2, hxy ▸ hx2⟩

private lemma sideArcs_subset_remaining {T : SimpleGraph V} {u v w : V} (huv : T.Adj u v)
    {S : Set V} (hw : w ∉ S) (hwuv : w = u ∨ w = v) :
    Set.range (embedSideArc T S) ⊆ remainingCutArcs huv := by
  rintro _ ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, _⟩, rfl⟩
  refine ⟨fun h ↦ hw ?_, fun h ↦ hw ?_⟩ <;>
    simp only [embedSideArc, cutArcLeft, cutArcRight, Subtype.mk.injEq, Prod.mk.injEq] at h
  · rcases hwuv with rfl | rfl; exacts [h.1 ▸ ha, h.2 ▸ hb]
  · rcases hwuv with rfl | rfl; exacts [h.2 ▸ hb, h.1 ▸ ha]

/-- Every arc on side `u` avoids the cut arcs `(u, v)` and `(v, u)`. -/
theorem sideOneArcs_subset_remaining [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) : sideOneArcs T u v ⊆ remainingCutArcs huv :=
  sideArcs_subset_remaining huv
    (Set.disjoint_right.mp (disjoint_edgeSide_of_isTree hT huv) (T.self_mem_edgeSide v u))
    (Or.inr rfl)

/-- Every arc on side `v` avoids the cut arcs `(u, v)` and `(v, u)`. -/
theorem sideTwoArcs_subset_remaining [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) : sideTwoArcs T u v ⊆ remainingCutArcs huv :=
  sideArcs_subset_remaining huv
    (Set.disjoint_left.mp (disjoint_edgeSide_of_isTree hT huv) (T.self_mem_edgeSide u v))
    (Or.inl rfl)

private def remainingCutArcsEquiv [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) :
    ↥(remainingCutArcs huv) ≃ EulerTourArc (T.induce (T.edgeSide u v : Set V)) ⊕
      EulerTourArc (T.induce (T.edgeSide v u : Set V)) := by
  classical
  let mkSub (S : Set V) (e : EulerTourArc T) (h1 : e.1.1 ∈ S) (h2 : e.1.2 ∈ S) :
      EulerTourArc (T.induce S) := ⟨(⟨e.1.1, h1⟩, ⟨e.1.2, h2⟩), (eulerTourDigraph_adj _ _ _).mpr <|
      ((eulerTourDigraph_adj T _ _).mp e.2).elim (fun h ↦ Or.inl (SimpleGraph.induce_adj.mpr h))
        (fun h ↦ Or.inr (Subtype.ext h))⟩
  refine
    { toFun := fun x ↦ if h1 : x.1.1.1 ∈ T.edgeSide u v ∧ x.1.1.2 ∈ T.edgeSide u v then
        Sum.inl (mkSub _ x.1 h1.1 h1.2)
      else Sum.inr (mkSub _ x.1 ((mem_side_of_arc hT huv x.1 x.2.1 x.2.2).resolve_left h1).1
        ((mem_side_of_arc hT huv x.1 x.2.1 x.2.2).resolve_left h1).2)
      invFun := Sum.elim
        (fun a ↦ ⟨embedSideArc T _ a, sideOneArcs_subset_remaining hT huv ⟨a, rfl⟩⟩)
        (fun b ↦ ⟨embedSideArc T _ b, sideTwoArcs_subset_remaining hT huv ⟨b, rfl⟩⟩)
      left_inv := fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | Sum.inl ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, _⟩ => by
          dsimp only [Sum.elim_inl, embedSideArc]; rw [dite_eq_left ⟨ha, hb⟩]
        | Sum.inr ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, _⟩ => by
          dsimp only [Sum.elim_inr, embedSideArc]
          rw [dite_eq_right fun ⟨h1, _⟩ ↦
            Set.disjoint_left.mp (disjoint_edgeSide_of_isTree hT huv) h1 ha] }

/-- Partition equivalence of `EulerTourArc T` into `EulerTourArc T₁`, `EulerTourArc T₂`, and the
two cut arcs `{(u, v), (v, u)}`. -/
def eulerTourArcCutEquiv [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) :
    EulerTourArc T ≃ EulerTourArc (T.induce (T.edgeSide u v : Set V)) ⊕
      EulerTourArc (T.induce (T.edgeSide v u : Set V)) ⊕ Bool := by
  classical
  let eRem := remainingCutArcsEquiv hT huv
  refine
    { toFun := fun e ↦ if hL : e = cutArcLeft huv then Sum.inr (Sum.inr false)
        else if hR : e = cutArcRight huv then Sum.inr (Sum.inr true)
        else match eRem ⟨e, hL, hR⟩ with
          | Sum.inl a => Sum.inl a | Sum.inr b => Sum.inr (Sum.inl b)
      invFun := fun
        | Sum.inl a => (eRem.symm (Sum.inl a)).1 | Sum.inr (Sum.inl b) => (eRem.symm (Sum.inr b)).1
        | Sum.inr (Sum.inr false) => cutArcLeft huv | Sum.inr (Sum.inr true) => cutArcRight huv
      left_inv := fun e ↦ by
        dsimp only; split_ifs with hL hR
        · exact hL.symm
        · exact hR.symm
        · cases h : eRem ⟨e, hL, hR⟩ <;>
            exact congrArg Subtype.val ((eRem.eq_symm_apply.mpr h).symm)
      right_inv := fun
        | Sum.inl a => by
          have h := (eRem.symm (Sum.inl a)).2
          dsimp only; rw [dite_eq_right h.1, dite_eq_right h.2, Equiv.apply_symm_apply]
        | Sum.inr (Sum.inl b) => by
          have h := (eRem.symm (Sum.inr b)).2
          dsimp only; rw [dite_eq_right h.1, dite_eq_right h.2, Equiv.apply_symm_apply]
        | Sum.inr (Sum.inr false) => by dsimp only; rw [dite_eq_left rfl]
        | Sum.inr (Sum.inr true) => by
          dsimp only; rw [dite_eq_right (cutArcLeft_ne_cutArcRight huv).symm, dite_eq_left rfl] }

/-- Cardinality of `EulerTourArc G` for any finite nonempty tree `G`. -/
theorem card_eulerTourArc_eq_of_isTree {W : Type*} [Fintype W] [Nonempty W]
    {G : SimpleGraph W} (hG : G.IsTree) [inst : Fintype (EulerTourArc G)] :
    @Fintype.card (EulerTourArc G) inst = 3 * Fintype.card W - 2 := by
  classical
  rw [Subsingleton.elim inst (Subtype.fintype _)]
  exact (card_eulerTourArc G).trans (arcCount_eulerTourDigraph_of_isTree hG)

/-- Cardinality decomposition of the Euler tour arcs under cutting edge `T.Adj u v`:
`n + m + 2 = |E(D_T)| = 3 * |V| - 2`. -/
theorem card_eulerTourArc_cut_partition [Fintype V] [Nonempty V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) [Fintype (EulerTourArc T)] :
    Nat.card (EulerTourArc (T.induce (T.edgeSide u v : Set V))) +
      Nat.card (EulerTourArc (T.induce (T.edgeSide v u : Set V))) + 2 =
        Fintype.card (EulerTourArc T) ∧
      Fintype.card (EulerTourArc T) = 3 * Fintype.card V - 2 ∧
      Nat.card (EulerTourArc (T.induce (T.edgeSide u v : Set V))) =
        3 * Fintype.card (T.edgeSide u v : Set V) - 2 ∧
      Nat.card (EulerTourArc (T.induce (T.edgeSide v u : Set V))) =
        3 * Fintype.card (T.edgeSide v u : Set V) - 2 := by
  classical
  have heq := Nat.card_congr (eulerTourArcCutEquiv hT huv)
  rw [Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card (α := EulerTourArc T),
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at heq
  have _ := nonempty_edgeSide T u v; have _ := nonempty_edgeSide T v u
  exact ⟨by omega, card_eulerTourArc_eq_of_isTree hT,
    Nat.card_eq_fintype_card.trans (card_eulerTourArc_eq_of_isTree (isTree_induce_edgeSide hT huv)),
    Nat.card_eq_fintype_card.trans
      (card_eulerTourArc_eq_of_isTree (isTree_induce_edgeSide hT huv.symm))⟩

/-- 4-piece decomposition equivalence of `(EulerTourArc T \ {(u, v), (v, u)})^2` into
`C₁₁`, `C₁₂`, `C₂₁`, and `C₂₂`. -/
def cutPieceEquiv [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    (↥(remainingCutArcs huv) × ↥(remainingCutArcs huv)) ≃
      (EulerTourArc (T.induce (T.edgeSide u v : Set V)) ×
        EulerTourArc (T.induce (T.edgeSide u v : Set V))) ⊕
      (EulerTourArc (T.induce (T.edgeSide u v : Set V)) ×
        EulerTourArc (T.induce (T.edgeSide v u : Set V))) ⊕
      (EulerTourArc (T.induce (T.edgeSide v u : Set V)) ×
        EulerTourArc (T.induce (T.edgeSide u v : Set V))) ⊕
      (EulerTourArc (T.induce (T.edgeSide v u : Set V)) ×
        EulerTourArc (T.induce (T.edgeSide v u : Set V))) :=
  let eRem := remainingCutArcsEquiv hT huv
  (Equiv.prodCongr eRem eRem).trans (Equiv.sumProdDistrib _ _ _ |>.trans
    (Equiv.sumCongr (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _) |>.trans
      (Equiv.sumAssoc _ _ _)))

/-- Level-`ℓ` cut-affected restriction of each piece inherits a valid `CircularOrder` subtype. -/
@[instance_reducible]
def instPieceLevelCircularOrder {T : SimpleGraph V} (p : EulerTourArc T → Prop)
    [CircularOrder (EulerTourArc T)] (h : EulerTourArc T → ℕ) (ℓ : ℕ) :
    CircularOrder {x : ↥{e : EulerTourArc T | p e} // x.1 ∈ skipLevelSet h ℓ} := inferInstance

private lemma btw_sideArcs_iff {T : SimpleGraph V} [CircularOrder (EulerTourArc T)]
    {u v : V} {huv : T.Adj u v} {S : Set V}
    (hsub : Set.range (embedSideArc T S) ⊆ remainingCutArcs huv)
    (a b c : EulerTourArc (T.induce S)) :
    let f1 (x) : ↥(Set.range (embedSideArc T S)) := ⟨embedSideArc T S x, ⟨x, rfl⟩⟩
    let f2 (x) : ↥(remainingCutArcs huv) := ⟨embedSideArc T S x, hsub ⟨x, rfl⟩⟩
    (btw (f1 a) (f1 b) (f1 c) ↔ btw (f2 a) (f2 b) (f2 c)) ∧
      (btw (f2 a) (f2 b) (f2 c) ↔
        btw (embedSideArc T S a) (embedSideArc T S b) (embedSideArc T S c)) := by
  simp only [← Subtype.coe_btw_coe, iff_self, and_self]

/-- Elements of `T₁` preserve circular order across `sideOneArcs`, `remainingCutArcs`, and
`EulerTourArc T`. -/
theorem btw_sideOneArcs_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    [CircularOrder (EulerTourArc T)] {u v : V} (huv : T.Adj u v)
    (a b c : EulerTourArc (T.induce (T.edgeSide u v : Set V))) :
    let f1 (x) : ↥(sideOneArcs T u v) := ⟨embedSideArc T _ x, embedSideArc_mem_sideOneArcs T u v x⟩
    let f2 (x) : ↥(remainingCutArcs huv) := ⟨embedSideArc T _ x,
      sideOneArcs_subset_remaining hT huv (embedSideArc_mem_sideOneArcs T u v x)⟩
    (btw (f1 a) (f1 b) (f1 c) ↔ btw (f2 a) (f2 b) (f2 c)) ∧
      (btw (f2 a) (f2 b) (f2 c) ↔
        btw (embedSideArc T _ a) (embedSideArc T _ b) (embedSideArc T _ c)) :=
  btw_sideArcs_iff (sideOneArcs_subset_remaining hT huv) a b c

/-- Elements of `T₂` preserve circular order across `sideTwoArcs`, `remainingCutArcs`, and
`EulerTourArc T`. -/
theorem btw_sideTwoArcs_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    [CircularOrder (EulerTourArc T)] {u v : V} (huv : T.Adj u v)
    (a b c : EulerTourArc (T.induce (T.edgeSide v u : Set V))) :
    let f1 (x) : ↥(sideTwoArcs T u v) := ⟨embedSideArc T _ x, embedSideArc_mem_sideTwoArcs T u v x⟩
    let f2 (x) : ↥(remainingCutArcs huv) := ⟨embedSideArc T _ x,
      sideTwoArcs_subset_remaining hT huv (embedSideArc_mem_sideTwoArcs T u v x)⟩
    (btw (f1 a) (f1 b) (f1 c) ↔ btw (f2 a) (f2 b) (f2 c)) ∧
      (btw (f2 a) (f2 b) (f2 c) ↔
        btw (embedSideArc T _ a) (embedSideArc T _ b) (embedSideArc T _ c)) :=
  btw_sideArcs_iff (sideTwoArcs_subset_remaining hT huv) a b c

end TreeCutPartition

section RemovedCutNodes

/-- Removed cut cross rows and columns `ρ_{uv}, ρ_{vu}, τ_{uv}, τ_{vu}` across all levels. -/
def removedCutNodeFinset {V : Type*} {T : SimpleGraph V} {u v : V}
    (h : EulerTourArc T → ℕ) (huv : T.Adj u v) [Fintype (EulerTourArc T)] :
    Finset (ℕ × (EulerTourArc T × EulerTourArc T)) := by
  classical
  exact (Finset.range (Finset.univ.sup h + 1) ×ˢ Finset.univ).filter fun p ↦
    p.2 ∈ skipOrthogonalLayer h p.1 ∧ (p.2.1 = cutArcLeft huv ∨ p.2.1 = cutArcRight huv ∨
      p.2.2 = cutArcLeft huv ∨ p.2.2 = cutArcRight huv)

/-- Number of removed nodes along `ρ_{uv}, ρ_{vu}, τ_{uv}, τ_{vu}` across all Skip Orthogonal
List layers. -/
def removedCutNodes {V : Type*} {T : SimpleGraph V} {u v : V}
    (h : EulerTourArc T → ℕ) (huv : T.Adj u v) [Fintype (EulerTourArc T)] : ℕ :=
  #(removedCutNodeFinset h huv)

/-- Deterministic bound `removedCutNodes h huv ≤ 4 * ∑ e, (h e + 1)` (`appendix.tex:237-238`). -/
theorem removedCutNodes_le {V : Type*} {T : SimpleGraph V} {u v : V}
    (h : EulerTourArc T → ℕ) (huv : T.Adj u v) [Fintype (EulerTourArc T)] :
    removedCutNodes h huv ≤ 4 * ∑ e : EulerTourArc T, (h e + 1) := by
  classical
  let slice (φ : EulerTourArc T → ℕ → ℕ × (EulerTourArc T × EulerTourArc T)) :=
    Finset.univ.biUnion fun e : EulerTourArc T ↦ (Finset.range (h e + 1)).image (φ e)
  have hslice : ∀ φ, #(slice φ) ≤ ∑ e : EulerTourArc T, (h e + 1) := fun φ ↦
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
      Finset.card_image_le.trans_eq (Finset.card_range _))
  have hsub : removedCutNodeFinset h huv ⊆
      (slice fun b ℓ ↦ (ℓ, cutArcLeft huv, b)) ∪ (slice fun b ℓ ↦ (ℓ, cutArcRight huv, b)) ∪
      (slice fun a ℓ ↦ (ℓ, a, cutArcLeft huv)) ∪ (slice fun a ℓ ↦ (ℓ, a, cutArcRight huv)) := by
    rintro ⟨ℓ, a, b⟩ hp
    simp only [removedCutNodeFinset, Finset.mem_filter, Finset.mem_product,
      mem_skipOrthogonalLayer_iff] at hp
    have hmem : ∀ φ e, ℓ ≤ h e → φ e ℓ ∈ slice φ := fun φ e hle ↦ Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_univ _, Finset.mem_image.mpr ⟨ℓ, Finset.mem_range.mpr (by omega), rfl⟩⟩
    rcases hp.2.2 with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_union]
    exacts [Or.inl (Or.inl (Or.inl (hmem _ b hp.2.1.2))),
      Or.inl (Or.inl (Or.inr (hmem _ b hp.2.1.2))),
      Or.inl (Or.inr (hmem _ a hp.2.1.1)), Or.inr (hmem _ a hp.2.1.1)]
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have h0 := hslice (fun b ℓ ↦ (ℓ, cutArcLeft huv, b))
  have h1 := hslice (fun b ℓ ↦ (ℓ, cutArcRight huv, b))
  have h2 := hslice (fun a ℓ ↦ (ℓ, a, cutArcLeft huv))
  have h3 := hslice (fun a ℓ ↦ (ℓ, a, cutArcRight huv))
  dsimp only [removedCutNodes]; omega

end RemovedCutNodes

/-! ### 2. Expected Removed Cut Nodes & Geometric Height Sum (`appendix.tex:233-239`) -/

section RemovedCutExpectation

/-- `fun k : ℕ ↦ (k + 1 : ℝ)` is integrable under `skipGeomMeasure p` for `0 < p < 1`. -/
theorem integrable_skipGeom_add_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Integrable (fun k : ℕ ↦ (k + 1 : ℝ)) (skipGeomMeasure p) := by
  let F : ℕ → ℕ → ℝ≥0∞ := fun ℓ k ↦ (Set.Ici ℓ).indicator 1 k
  have htsum : ∀ k : ℕ, ‖(k + 1 : ℝ)‖ₑ = ∑' ℓ : ℕ, F ℓ k := fun k ↦ by
    rw [Real.eNorm_of_nonneg (by positivity),
      tsum_eq_sum fun ℓ hℓ ↦ Set.indicator_of_notMem
        (Set.notMem_Ici.mpr (not_lt.mp (Finset.mem_range.not.mp hℓ))) 1,
      Finset.sum_congr rfl fun ℓ hℓ ↦
        Set.indicator_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) 1,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Pi.one_apply, mul_one,
      ← Nat.cast_add_one, ENNReal.ofReal_natCast]
  refine ⟨Measurable.aestronglyMeasurable Measurable.of_discrete, ?_⟩
  rw [HasFiniteIntegral]; simp_rw [htsum]
  rw [lintegral_tsum fun _ ↦ Measurable.aemeasurable Measurable.of_discrete]
  have hmeas : ∀ ℓ : ℕ, (∫⁻ k : ℕ, F ℓ k ∂skipGeomMeasure p) = ENNReal.ofReal (p ^ ℓ) := fun ℓ ↦ by
    simp only [F, lintegral_indicator MeasurableSet.of_discrete, Pi.one_def, setLIntegral_one]
    rw [← skipGeomMeasure_real_Ici hp₀ hp₁ ℓ, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hmeas, ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ ↦ pow_nonneg hp₀.le ℓ)
    (hasSum_geometric_of_lt_one hp₀.le hp₁).summable]
  exact ENNReal.ofReal_lt_top

/-- Exact expected height plus one `∫ k, (k + 1) ∂skipGeomMeasure p = 1 / (1 - p)`. -/
theorem expected_skipGeom_add_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ k : ℕ, (k + 1 : ℝ) ∂skipGeomMeasure p = 1 / (1 - p) := by
  let F : ℕ → ℕ → ℝ := fun ℓ k ↦ (Set.Ici ℓ).indicator (1 : ℕ → ℝ) k
  have htsum : (fun k : ℕ ↦ (k + 1 : ℝ)) = fun k ↦ ∑' ℓ : ℕ, F ℓ k := funext fun k ↦ by
    have hfin : ∑ ℓ ∈ Finset.range (k + 1), F ℓ k = (k + 1 : ℝ) := by
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦
        Set.indicator_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) 1]; simp
    exact ((tsum_eq_sum fun ℓ hℓ ↦ Set.indicator_of_notMem
      (Set.notMem_Ici.mpr (not_lt.mp (Finset.mem_range.not.mp hℓ))) 1).trans hfin).symm
  have hterm : (fun ℓ : ℕ ↦ ∫ k, F ℓ k ∂skipGeomMeasure p) = fun ℓ ↦ p ^ ℓ := funext fun ℓ ↦
    (MeasureTheory.integral_indicator_one MeasurableSet.of_discrete).trans
      (skipGeomMeasure_real_Ici hp₀ hp₁ ℓ)
  have hF_norm : ∀ ℓ : ℕ, ∫ k, ‖F ℓ k‖ ∂skipGeomMeasure p = p ^ ℓ := fun ℓ ↦ by
    rw [show (fun k ↦ ‖F ℓ k‖) = F ℓ from
      funext fun k ↦ Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) k)]
    exact congrFun hterm ℓ
  rw [htsum, ← MeasureTheory.integral_tsum_of_summable_integral_norm (F := F)
    (fun _ ↦ (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete)
    (by simp_rw [hF_norm]; exact (hasSum_geometric_of_lt_one hp₀.le hp₁).summable),
    hterm, (hasSum_geometric_of_lt_one hp₀.le hp₁).tsum_eq, one_div]

private lemma integrable_coord_add_one (S : Type*) [Fintype S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (s : S) :
    Integrable (fun ω : S → ℕ ↦ ((ω s + 1 : ℕ) : ℝ)) (canonicalSkipMeasure S p) := by
  have hint : Integrable (fun k : ℕ ↦ (k + 1 : ℝ))
      (Measure.map (fun ω : S → ℕ ↦ ω s) (canonicalSkipMeasure S p)) := by
    rw [canonicalSkipMeasure_def, (MeasureTheory.measurePreserving_eval _ s).map_eq]
    exact integrable_skipGeom_add_one hp₀ hp₁
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    hint.comp_measurable (measurable_pi_apply s)

private lemma integrable_finset_sum_coord (S : Type*) [Fintype S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (A : Finset S) :
    Integrable (fun ω : S → ℕ ↦ ∑ s ∈ A, ((ω s + 1 : ℕ) : ℝ)) (canonicalSkipMeasure S p) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (integrable_coord_add_one S hp₀ hp₁ a).add ih

/-- Integrability of `∑ s : S, (ω s + 1 : ℝ)` under `canonicalSkipMeasure S p`. -/
theorem integrable_sum_height_add_one (S : Type*) [Fintype S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    Integrable (fun ω : S → ℕ ↦ ∑ s : S, ((ω s + 1 : ℕ) : ℝ)) (canonicalSkipMeasure S p) :=
  integrable_finset_sum_coord S hp₀ hp₁ Finset.univ

/-- Exact expected height sum `∫ ω, ∑ s : S, (ω s + 1) = |S| / (1 - p)`. -/
theorem expected_sum_height_add_one (S : Type*) [Fintype S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω : S → ℕ, (∑ s : S, ((ω s + 1 : ℕ) : ℝ)) ∂canonicalSkipMeasure S p =
      (Fintype.card S : ℝ) / (1 - p) := by
  classical
  have heach : ∀ s : S, ∫ ω : S → ℕ, ((ω s + 1 : ℕ) : ℝ) ∂canonicalSkipMeasure S p =
      1 / (1 - p) := fun s ↦ by
    have hm := MeasureTheory.integral_map (μ := canonicalSkipMeasure S p)
      (φ := fun ω : S → ℕ ↦ ω s) (measurable_pi_apply s).aemeasurable
      (Measurable.of_discrete (f := fun k : ℕ ↦ (k + 1 : ℝ))).aestronglyMeasurable
    rw [canonicalSkipMeasure_def, (MeasureTheory.measurePreserving_eval _ s).map_eq] at hm
    have heq : ∫ ω : S → ℕ, (ω s : ℝ) + 1 ∂canonicalSkipMeasure S p =
        ∫ y : ℕ, (y : ℝ) + 1 ∂skipGeomMeasure p := by
      simpa only [canonicalSkipMeasure_def] using hm.symm
    simpa only [Nat.cast_add, Nat.cast_one] using heq.trans (expected_skipGeom_add_one hp₀ hp₁)
  rw [MeasureTheory.integral_finsetSum _ fun s _ ↦ integrable_coord_add_one S hp₀ hp₁ s]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- Integrability of `removedCutNodes ω huv` under `canonicalSkipMeasure`. -/
theorem integrable_removedCutNodes {V : Type*} {T : SimpleGraph V} {u v : V} (huv : T.Adj u v)
    [Fintype (EulerTourArc T)] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Integrable (fun ω : EulerTourArc T → ℕ ↦ (removedCutNodes ω huv : ℝ))
      (canonicalSkipMeasure (EulerTourArc T) p) :=
  (integrable_sum_height_add_one (EulerTourArc T) hp₀ hp₁ |>.const_mul 4).mono'
    (Measurable.aestronglyMeasurable Measurable.of_discrete)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_natCast]; exact_mod_cast removedCutNodes_le ω huv)

/-- Expected number of removed cut nodes bound (`appendix.tex:238-239`). -/
theorem expected_removedCutNodes_le {V : Type*} [Fintype V] [Nonempty V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) [Fintype (EulerTourArc T)]
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω : EulerTourArc T → ℕ, (removedCutNodes ω huv : ℝ)
        ∂canonicalSkipMeasure (EulerTourArc T) p ≤
        4 * (Fintype.card (EulerTourArc T) : ℝ) / (1 - p) ∧
      4 * (Fintype.card (EulerTourArc T) : ℝ) / (1 - p) =
        4 * (3 * (Fintype.card V : ℝ) - 2) / (1 - p) ∧
      4 * (3 * (Fintype.card V : ℝ) - 2) / (1 - p) ≤
        12 / (1 - p) * (Fintype.card V : ℝ) := by
  have hmono := (MeasureTheory.integral_mono (integrable_removedCutNodes huv hp₀ hp₁)
    ((integrable_sum_height_add_one (EulerTourArc T) hp₀ hp₁).const_mul 4)
    fun ω ↦ by exact_mod_cast removedCutNodes_le ω huv).trans_eq
      (by rw [MeasureTheory.integral_const_mul, expected_sum_height_add_one _ hp₀ hp₁])
  have hposV : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hcast : (Fintype.card (EulerTourArc T) : ℝ) = 3 * (Fintype.card V : ℝ) - 2 := by
    rw [card_eulerTourArc_eq_of_isTree hT,
      Nat.cast_sub (by have : 1 ≤ Fintype.card V := Fintype.card_pos; omega)]; push_cast; ring
  refine ⟨by rwa [mul_div_assoc], by rw [hcast], ?_⟩
  rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hp₁).le

end RemovedCutExpectation

end Papers.arxiv_2310_18446
