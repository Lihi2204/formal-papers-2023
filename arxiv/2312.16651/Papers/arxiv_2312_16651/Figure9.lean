module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Papers.arxiv_2312_16651.CycleBounds
public import Papers.arxiv_2312_16651.HColored
public import Papers.arxiv_2312_16651.SplitRootProduct
public import Papers.arxiv_2312_16651.ThetaDigraphs

import PaperLib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Card

/-!
# Figure 9 Split-Root Product Instantiation

This module formalizes the 29-vertex split-root product `figure9Digraph` from Figure 9 and its
monochromatic kernel-subdivision bound $\kappa^{\Delta_C}(G) \le 4$ from Section 3 (lines
1305–1377 and 1399–1401) of `arXiv:2312.16651v1` (*The kernel-subdivision number of a digraph*,
by Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), proved under
standard Lean axioms:

1. **Second theta-type component** (`thetaExample7'`, `isThetaDigraph_thetaExample7'`): the
   7-vertex theta-type component `0→5→4→3→2→1→0` with path `4→6→0`.
2. **Base oriented tree** (`figure9TreeArcs`, `figure9Tree`, `isOrientedTree_figure9Tree`): the
   10-vertex oriented base tree of Figure 9.
3. **29-vertex split-root product and bound** (`figure9Arcs`, `figure9Digraph`, `figure9VG`,
   `figure9Comps`, `isSplitRootProduct_figure9Digraph`, `figure9_hKernelSubdivisionNumber_le_four`):
   explicit isomorphism identifying `figure9Digraph` as the split-root product of `figure9Tree`
   with `thetaExample7`, `C₆`, `thetaExample7'`, and `C₃`, yielding
   $\kappa_{\mathrm{mono}}(D) \le 4$ and $\kappa^{\Delta_C}(D) \le 4$ for every arc coloring.

## Source correspondence

- Section 3, Figure 9 & Example (lines 1305–1377, 1399–1401): `thetaExample7'`,
  `isThetaDigraph_thetaExample7'`, `figure9Tree`, `isOrientedTree_figure9Tree`, `figure9Digraph`,
  `isSplitRootProduct_figure9Digraph`, `figure9_hKernelSubdivisionNumber_le_four`.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

/-! ### Figure 9 Components, Base Tree, and Split-Root Product Bound (1305–1377, 1399–1401) -/

section Figure9

/-- The second 7-vertex theta-type component of Figure 9 (`0→5→4→3→2→1→0` with `4→6→0`). -/
def thetaExample7' : Digraph (Fin 7) :=
  ⟨fun u v ↦ (u, v) ∈ cycleArcSet [0, 5, 4, 3, 2, 1] ∨ (u, v) ∈ pathArcSet [4, 6, 0]⟩

/-- Adjacency characterization for `thetaExample7'`. -/
@[simp, grind =]
theorem thetaExample7'_adj (u v : Fin 7) :
    thetaExample7'.Adj u v ↔
      (u, v) ∈ cycleArcSet [0, 5, 4, 3, 2, 1] ∨ (u, v) ∈ pathArcSet [4, 6, 0] := by rfl

/-- Witness that `thetaExample7'` is a theta-type digraph. -/
theorem isThetaDigraph_thetaExample7' : IsThetaDigraph thetaExample7' := by
  rw [isThetaDigraph_def]
  refine ⟨[0, 5, 4, 3, 2, 1], 4, 0, [4, 6, 0], ?_, by decide, by decide, by decide, by decide,
    by decide, ?_, rfl, rfl, ?_, fun _ _ ↦ .rfl⟩
  · refine ⟨List.cons_ne_nil _ _, by decide, ?_,
      Or.inl (by rw [mem_cycleArcSet_iff]; decide)⟩
    simp [List.isChain_cons_cons, mem_cycleArcSet_iff]
  · simp [List.isChain_cons_cons, mem_pathArcSet_iff]
  · intro z hz hC
    fin_cases z <;> simp_all

/-- Arc finset of the 10-vertex oriented base tree of Figure 9 (`main.tex:1305–1377`). -/
def figure9TreeArcs : Finset (Fin 10 × Fin 10) :=
  {(0, 4), (0, 7), (4, 1), (5, 1), (2, 1), (9, 2), (2, 8), (5, 6), (6, 3)}

/-- The 10-vertex oriented base tree of Figure 9 (`main.tex:1305–1377`). -/
def figure9Tree : Digraph (Fin 10) :=
  Digraph.ofArcSet (figure9TreeArcs : Set (Fin 10 × Fin 10))

/-- Adjacency characterization for `figure9Tree`. -/
@[simp, grind =]
theorem figure9Tree_adj (u v : Fin 10) :
    figure9Tree.Adj u v ↔
      (u, v) ∈ ({(0, 4), (0, 7), (4, 1), (5, 1), (2, 1), (9, 2), (2, 8), (5, 6),
        (6, 3)} : Finset (Fin 10 × Fin 10)) := by rfl

/-- Decidable adjacency instance for `figure9Tree`. -/
instance instDecidableRelFigure9TreeAdj : DecidableRel figure9Tree.Adj :=
  fun u v ↦ decidable_of_iff' _ (figure9Tree_adj u v)

/-- `figure9Tree` is an oriented tree. -/
theorem isOrientedTree_figure9Tree : figure9Tree.IsOrientedTree := by
  have hori : figure9Tree.IsOriented := by
    intro u v huv hvu
    rw [figure9Tree_adj] at huv hvu
    revert u v huv hvu
    decide
  have hadj : ∀ {u v : Fin 10}, figure9Tree.Adj u v → figure9Tree.toSimpleGraphInclusive.Adj u v :=
    fun {u v} huv ↦ ⟨by
      intro rfl
      rw [figure9Tree_adj] at huv
      revert u huv
      decide, Or.inl huv⟩
  have h10 : figure9Tree.toSimpleGraphInclusive.Reachable 1 0 :=
    (hadj (by decide : figure9Tree.Adj 4 1)).symm.reachable.trans
      (hadj (by decide : figure9Tree.Adj 0 4)).symm.reachable
  have h15 : figure9Tree.toSimpleGraphInclusive.Reachable 1 5 :=
    (hadj (by decide : figure9Tree.Adj 5 1)).symm.reachable
  have h12 : figure9Tree.toSimpleGraphInclusive.Reachable 1 2 :=
    (hadj (by decide : figure9Tree.Adj 2 1)).symm.reachable
  have h16 : figure9Tree.toSimpleGraphInclusive.Reachable 1 6 :=
    h15.trans (hadj (by decide : figure9Tree.Adj 5 6)).reachable
  have hreach1 : ∀ u : Fin 10, figure9Tree.toSimpleGraphInclusive.Reachable 1 u := by
    intro u
    fin_cases u
    · exact h10
    · exact SimpleGraph.Reachable.refl 1
    · exact h12
    · exact h16.trans (hadj (by decide : figure9Tree.Adj 6 3)).reachable
    · exact (hadj (by decide : figure9Tree.Adj 4 1)).symm.reachable
    · exact h15
    · exact h16
    · exact h10.trans (hadj (by decide : figure9Tree.Adj 0 7)).reachable
    · exact h12.trans (hadj (by decide : figure9Tree.Adj 2 8)).reachable
    · exact h12.trans (hadj (by decide : figure9Tree.Adj 9 2)).symm.reachable
  have hconn : figure9Tree.toSimpleGraphInclusive.Connected :=
    ⟨fun u v ↦ (hreach1 u).symm.trans (hreach1 v)⟩
  have hor : figure9Tree.IsOrientationOf figure9Tree.toSimpleGraphInclusive := ⟨hori, rfl⟩
  have harc : figure9Tree.arcCount = 9 := by
    rw [Digraph.arcCount_eq_card_filter]
    decide
  have hcard : Nat.card figure9Tree.toSimpleGraphInclusive.edgeSet + 1 = Nat.card (Fin 10) := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← hor.arcCount_eq_card_edgeFinset, harc, Fintype.card_fin]
  exact ⟨hori, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩⟩

/-- Arc finset of the 29-vertex digraph shown in Figure 9 (`main.tex:1305–1377`). -/
def figure9Arcs : Finset (Fin 29 × Fin 29) :=
  {(21, 22), (23, 21), (22, 23),
   (0, 5), (1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (2, 6),
   (7, 12), (8, 7), (9, 8), (10, 9), (11, 10), (12, 11),
   (17, 16), (18, 17), (19, 18), (14, 19), (15, 14), (16, 15), (20, 14), (18, 20),
   (13, 7), (4, 13), (24, 12), (24, 25), (25, 22), (16, 10), (28, 18), (15, 27), (0, 26)}

/-- The 29-vertex digraph shown in Figure 9 (`main.tex:1305–1377`, with LaTeX labels `1..29`
shifted to `0..28`). -/
def figure9Digraph : Digraph (Fin 29) :=
  Digraph.ofArcSet (figure9Arcs : Set (Fin 29 × Fin 29))

/-- Definitional unfolding of `figure9Digraph`. -/
theorem figure9Digraph_def :
    figure9Digraph = Digraph.ofArcSet (figure9Arcs : Set (Fin 29 × Fin 29)) := by rfl

/-- Adjacency characterization for `figure9Digraph`. -/
@[simp, grind =]
theorem figure9Digraph_adj (u v : Fin 29) :
    figure9Digraph.Adj u v ↔ (u, v) ∈ figure9Arcs := by rfl

/-- Decidable adjacency instance for `figure9Digraph`. -/
instance instDecidableRelFigure9DigraphAdj : DecidableRel figure9Digraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (figure9Digraph_adj u v)

/-- Vertex types of the four Figure 9 component digraphs (`thetaExample7`, `C₆`, `thetaExample7'`,
`C₃`). -/
abbrev figure9VG : Fin 4 → Type
  | 0 => Fin 7
  | 1 => Fin 6
  | 2 => Fin 7
  | 3 => Fin 3

/-- The four Figure 9 component digraphs (`thetaExample7`, `C₆`, `thetaExample7'`, `C₃`). -/
def figure9Comps : ∀ i : Fin 4, Digraph (figure9VG i)
  | 0 => thetaExample7
  | 1 => Digraph.directedCycle 6
  | 2 => thetaExample7'
  | 3 => Digraph.directedCycle 3

private def figure9V : Fin 4 → Fin 10 := fun i ↦ i.castAdd 6

private def figure9AttOut : Fin 4 → Fin 10 → ℕ
  | 0, 4 => 4
  | 0, 7 => 0
  | 2, 1 => 2
  | 2, 8 => 1
  | _, _ => 0

private def figure9AttIn : Fin 4 → Fin 10 → ℕ
  | 1, 4 => 0
  | 1, 5 => 1
  | 1, 2 => 3
  | 2, 9 => 4
  | 3, 6 => 1
  | _, _ => 0

private def figure9Attach (i : Fin 4) :
    ({w : Fin 10 // figure9Tree.Adj (figure9V i) w} ⊕
      {u : Fin 10 // figure9Tree.Adj u (figure9V i)}) → figure9VG i :=
  fun e ↦
    match i, e with
    | 0, .inl w => Fin.ofNat 7 (figure9AttOut 0 w.1)
    | 0, .inr _ => 0
    | 1, .inl _ => 0
    | 1, .inr u => Fin.ofNat 6 (figure9AttIn 1 u.1)
    | 2, .inl w => Fin.ofNat 7 (figure9AttOut 2 w.1)
    | 2, .inr u => Fin.ofNat 7 (figure9AttIn 2 u.1)
    | 3, .inl _ => 0
    | 3, .inr u => Fin.ofNat 3 (figure9AttIn 3 u.1)

private lemma figure9Tree_out_0 (w : Fin 10) :
    figure9Tree.Adj (figure9V 0) w → w = 4 ∨ w = 7 := by
  rw [figure9Tree_adj]; revert w; decide

private lemma figure9Tree_in_0 (u : Fin 10) : ¬ figure9Tree.Adj u (figure9V 0) := by
  rw [figure9Tree_adj]; revert u; decide

private lemma figure9Tree_out_1 (w : Fin 10) : ¬ figure9Tree.Adj (figure9V 1) w := by
  rw [figure9Tree_adj]; revert w; decide

private lemma figure9Tree_in_1 (u : Fin 10) :
    figure9Tree.Adj u (figure9V 1) → u = 2 ∨ u = 4 ∨ u = 5 := by
  rw [figure9Tree_adj]; revert u; decide

private lemma figure9Tree_out_2 (w : Fin 10) :
    figure9Tree.Adj (figure9V 2) w → w = 1 ∨ w = 8 := by
  rw [figure9Tree_adj]; revert w; decide

private lemma figure9Tree_in_2 (u : Fin 10) :
    figure9Tree.Adj u (figure9V 2) → u = 9 := by
  rw [figure9Tree_adj]; revert u; decide

private lemma figure9Tree_out_3 (w : Fin 10) : ¬ figure9Tree.Adj (figure9V 3) w := by
  rw [figure9Tree_adj]; revert w; decide

private lemma figure9Tree_in_3 (u : Fin 10) :
    figure9Tree.Adj u (figure9V 3) → u = 6 := by
  rw [figure9Tree_adj]; revert u; decide

private lemma figure9Attach_injective (i : Fin 4) : Function.Injective (figure9Attach i) := by
  fin_cases i
  · rintro (⟨w₁, hw₁⟩ | ⟨u₁, hu₁⟩) (⟨w₂, hw₂⟩ | ⟨u₂, hu₂⟩) h
    · rcases figure9Tree_out_0 w₁ hw₁ with rfl | rfl <;>
        rcases figure9Tree_out_0 w₂ hw₂ with rfl | rfl <;>
        first | rfl | (simp only [figure9Attach, figure9AttOut] at h; cases h)
    · exact absurd hu₂ (figure9Tree_in_0 u₂)
    · exact absurd hu₁ (figure9Tree_in_0 u₁)
    · exact absurd hu₁ (figure9Tree_in_0 u₁)
  · rintro (⟨w₁, hw₁⟩ | ⟨u₁, hu₁⟩) (⟨w₂, hw₂⟩ | ⟨u₂, hu₂⟩) h
    · exact absurd hw₁ (figure9Tree_out_1 w₁)
    · exact absurd hw₁ (figure9Tree_out_1 w₁)
    · exact absurd hw₂ (figure9Tree_out_1 w₂)
    · rcases figure9Tree_in_1 u₁ hu₁ with rfl | rfl | rfl <;>
        rcases figure9Tree_in_1 u₂ hu₂ with rfl | rfl | rfl <;>
        first | rfl | (simp only [figure9Attach, figure9AttIn] at h; cases h)
  · rintro (⟨w₁, hw₁⟩ | ⟨u₁, hu₁⟩) (⟨w₂, hw₂⟩ | ⟨u₂, hu₂⟩) h
    · rcases figure9Tree_out_2 w₁ hw₁ with rfl | rfl <;>
        rcases figure9Tree_out_2 w₂ hw₂ with rfl | rfl <;>
        first | rfl | (simp only [figure9Attach, figure9AttOut] at h; cases h)
    · rcases figure9Tree_in_2 u₂ hu₂ with rfl
      rcases figure9Tree_out_2 w₁ hw₁ with rfl | rfl <;>
        (simp only [figure9Attach, figure9AttOut, figure9AttIn] at h; cases h)
    · rcases figure9Tree_in_2 u₁ hu₁ with rfl
      rcases figure9Tree_out_2 w₂ hw₂ with rfl | rfl <;>
        (simp only [figure9Attach, figure9AttOut, figure9AttIn] at h; cases h)
    · rcases figure9Tree_in_2 u₁ hu₁ with rfl
      rcases figure9Tree_in_2 u₂ hu₂ with rfl
      rfl
  · rintro (⟨w₁, hw₁⟩ | ⟨u₁, hu₁⟩) (⟨w₂, hw₂⟩ | ⟨u₂, hu₂⟩) h
    · exact absurd hw₁ (figure9Tree_out_3 w₁)
    · exact absurd hw₁ (figure9Tree_out_3 w₁)
    · exact absurd hw₂ (figure9Tree_out_3 w₂)
    · rcases figure9Tree_in_3 u₁ hu₁ with rfl
      rcases figure9Tree_in_3 u₂ hu₂ with rfl
      rfl

private def figure9TreeVert : Fin 10 → Fin 29
  | 4 => 13 | 5 => 24 | 6 => 25 | 7 => 26 | 8 => 27 | 9 => 28 | _ => 0

private def figure9CompVert (i : Fin 4) (k : figure9VG i) : Fin 29 :=
  match i, k with
  | 0, k => Fin.ofNat 29 k.val
  | 1, k => match k with | 0 => 7 | 1 => 12 | 2 => 11 | 3 => 10 | 4 => 9 | 5 => 8
  | 2, k => Fin.ofNat 29 (14 + k.val)
  | 3, k => Fin.ofNat 29 (21 + k.val)

private def figure9OfSplit :
    SplitRootVertex (Fin 10) figure9VG figure9V → Fin 29
  | .inl u => figure9TreeVert u.1
  | .inr ⟨i, k⟩ => figure9CompVert i k

private def figure9ToSplit (x : Fin 29) : SplitRootVertex (Fin 10) figure9VG figure9V :=
  if h7 : x.val < 7 then .inr ⟨0, ⟨x.val, h7⟩⟩
  else if h13 : x.val < 13 then
    let c : Fin 6 := match x.val with | 7 => 0 | 8 => 5 | 9 => 4 | 10 => 3 | 11 => 2 | _ => 1
    .inr ⟨1, c⟩
  else if x.val = 13 then .inl ⟨4, by decide⟩
  else if h21 : x.val < 21 then .inr ⟨2, ⟨x.val - 14, by omega⟩⟩
  else if h24 : x.val < 24 then .inr ⟨3, ⟨x.val - 21, by omega⟩⟩
  else if x.val = 24 then .inl ⟨5, by decide⟩
  else if x.val = 25 then .inl ⟨6, by decide⟩
  else if x.val = 26 then .inl ⟨7, by decide⟩
  else if x.val = 27 then .inl ⟨8, by decide⟩
  else .inl ⟨9, by decide⟩

private lemma figure9_left_inv (x : SplitRootVertex (Fin 10) figure9VG figure9V) :
    figure9ToSplit (figure9OfSplit x) = x := by
  rcases x with ⟨u, hu⟩ | ⟨i, k⟩
  · fin_cases u
    · exact absurd rfl (hu 0)
    · exact absurd rfl (hu 1)
    · exact absurd rfl (hu 2)
    · exact absurd rfl (hu 3)
    all_goals rfl
  · fin_cases i <;> fin_cases k <;> rfl

private lemma figure9_right_inv : ∀ x : Fin 29, figure9OfSplit (figure9ToSplit x) = x := by
  decide

private lemma figure9_htree_inl_inl :
    ∀ u₁ u₂ : Fin 10, (∀ i, figure9V i ≠ u₁) → (∀ i, figure9V i ≠ u₂) →
      ((u₁, u₂) ∈ figure9TreeArcs ↔
        (figure9TreeVert u₁, figure9TreeVert u₂) ∈ figure9Arcs) := by
  decide

private lemma figure9_htree_inl_inr (u : Fin 10) (j : Fin 4) (b : figure9VG j)
    (hu : ∀ i, figure9V i ≠ u) :
    ((u, figure9V j) ∈ figure9TreeArcs ∧
      (match j with
        | 0 => (0 : Fin 7)
        | 1 => Fin.ofNat 6 (figure9AttIn 1 u)
        | 2 => Fin.ofNat 7 (figure9AttIn 2 u)
        | 3 => Fin.ofNat 3 (figure9AttIn 3 u)) = b) ↔
      (figure9TreeVert u, figure9CompVert j b) ∈ figure9Arcs := by
  fin_cases j <;> revert u hu b <;> decide

private lemma figure9_htree_inr_inl (i : Fin 4) (a : figure9VG i) (w : Fin 10)
    (hw : ∀ k, figure9V k ≠ w) :
    ((figure9V i, w) ∈ figure9TreeArcs ∧
      (match i with
        | 0 => Fin.ofNat 7 (figure9AttOut 0 w)
        | 1 => (0 : Fin 6)
        | 2 => Fin.ofNat 7 (figure9AttOut 2 w)
        | 3 => (0 : Fin 3)) = a) ↔
      (figure9CompVert i a, figure9TreeVert w) ∈ figure9Arcs := by
  fin_cases i <;> revert a w hw <;> decide

private lemma figure9_hcomp_self (i : Fin 4) (a b : figure9VG i) :
    (figure9Comps i).Adj a b ↔
      (figure9CompVert i a, figure9CompVert i b) ∈ figure9Arcs := by
  fin_cases i
  · change thetaExample7.Adj a b ↔ _
    rw [thetaExample7_adj, mem_cycleArcSet_iff, mem_pathArcSet_iff]
    revert a b; decide
  · change (Digraph.directedCycle 6).Adj a b ↔ _
    rw [Digraph.directedCycle_adj]
    revert a b; decide
  · change thetaExample7'.Adj a b ↔ _
    rw [thetaExample7'_adj, mem_cycleArcSet_iff, mem_pathArcSet_iff]
    revert a b; decide
  · change (Digraph.directedCycle 3).Adj a b ↔ _
    rw [Digraph.directedCycle_adj]
    revert a b; decide

private lemma figure9_tree_cross_only :
    ∀ i j : Fin 4, (figure9V i, figure9V j) ∈ figure9TreeArcs → i = 2 ∧ j = 1 := by
  decide

private lemma mem_figure9Arcs_comp_cross {x y : Fin 29} (h : (x, y) ∈ figure9Arcs) :
    (x.val < 7 ∧ y.val < 7) ∨
    (7 ≤ x.val ∧ x.val < 13 ∧ 7 ≤ y.val ∧ y.val < 13) ∨
    (14 ≤ x.val ∧ x.val < 21 ∧ 14 ≤ y.val ∧ y.val < 21) ∨
    (21 ≤ x.val ∧ x.val < 24 ∧ 21 ≤ y.val ∧ y.val < 24) ∨
    (x.val = 16 ∧ y.val = 10) ∨ x.val = 13 ∨ y.val = 13 ∨
      24 ≤ x.val ∨ 24 ≤ y.val := by
  simp only [figure9Arcs, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      decide

private lemma figure9CompVert_bounds (i : Fin 4) (k : figure9VG i) :
    (i = 0 → (figure9CompVert i k).val < 7) ∧
    (i = 1 → 7 ≤ (figure9CompVert i k).val ∧ (figure9CompVert i k).val < 13) ∧
    (i = 2 → 14 ≤ (figure9CompVert i k).val ∧ (figure9CompVert i k).val < 21) ∧
    (i = 3 → 21 ≤ (figure9CompVert i k).val ∧ (figure9CompVert i k).val < 24) := by
  fin_cases i <;> fin_cases k <;> decide

private lemma figure9_hcomp_cross_21 (a : figure9VG 2) (b : figure9VG 1) :
    ((figure9V 2, figure9V 1) ∈ figure9TreeArcs ∧
      Fin.ofNat 7 (figure9AttOut 2 (figure9V 1)) = a ∧
      Fin.ofNat 6 (figure9AttIn 1 (figure9V 2)) = b) ↔
      (figure9CompVert 2 a, figure9CompVert 1 b) ∈ figure9Arcs := by
  revert a b; decide

private lemma figure9_hcomp_cross (i j : Fin 4) (a : figure9VG i) (b : figure9VG j)
    (hij : i ≠ j) :
    ((figure9V i, figure9V j) ∈ figure9TreeArcs ∧
      (match i with
        | 0 => Fin.ofNat 7 (figure9AttOut 0 (figure9V j))
        | 1 => (0 : Fin 6)
        | 2 => Fin.ofNat 7 (figure9AttOut 2 (figure9V j))
        | 3 => (0 : Fin 3)) = a ∧
      (match j with
        | 0 => (0 : Fin 7)
        | 1 => Fin.ofNat 6 (figure9AttIn 1 (figure9V i))
        | 2 => Fin.ofNat 7 (figure9AttIn 2 (figure9V i))
        | 3 => Fin.ofNat 3 (figure9AttIn 3 (figure9V i))) = b) ↔
      (figure9CompVert i a, figure9CompVert j b) ∈ figure9Arcs := by
  by_cases h21 : i = 2 ∧ j = 1
  · rcases h21 with ⟨rfl, rfl⟩
    exact figure9_hcomp_cross_21 a b
  · constructor
    · rintro ⟨hJ, _⟩
      exact absurd (figure9_tree_cross_only i j hJ) h21
    · intro harc
      exfalso
      have hmem := mem_figure9Arcs_comp_cross harc
      have ha := figure9CompVert_bounds i a
      have hb := figure9CompVert_bounds j b
      fin_cases i <;> fin_cases j <;>
        first
        | exact hij rfl
        | exact h21 ⟨rfl, rfl⟩
        | (have ha' := by
             first
             | exact ha.1 rfl
             | exact ha.2.1 rfl
             | exact ha.2.2.1 rfl
             | exact ha.2.2.2 rfl
           have hb' := by
             first
             | exact hb.1 rfl
             | exact hb.2.1 rfl
             | exact hb.2.2.1 rfl
             | exact hb.2.2.2 rfl
           rcases hmem with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ |
             ⟨hx, hy⟩ | hx | hy | hx | hy <;> omega)

/-- `figure9Digraph` is isomorphic to the split-root product of `figure9Tree` with `thetaExample7`,
`C₆`, `thetaExample7'`, and `C₃`. -/
theorem isSplitRootProduct_figure9Digraph :
    IsSplitRootProduct figure9Digraph figure9Tree figure9Comps := by
  rw [isSplitRootProduct_iff]
  refine ⟨figure9V, figure9Attach, fun i j h ↦ by revert i j h; decide,
    figure9Attach_injective, ⟨?_⟩⟩
  let e : SplitRootVertex (Fin 10) figure9VG figure9V ≃ Fin 29 :=
    { toFun := figure9OfSplit
      invFun := figure9ToSplit
      left_inv := figure9_left_inv
      right_inv := figure9_right_inv }
  have hiso : (splitRootDigraph figure9Tree figure9V figure9Comps figure9Attach).Iso
      figure9Digraph := by
    refine { toEquiv := e, map_rel_iff' := fun {x y} ↦ ?_ }
    change figure9Digraph.Adj (figure9OfSplit x) (figure9OfSplit y) ↔
      (splitRootDigraph figure9Tree figure9V figure9Comps figure9Attach).Adj x y
    rw [figure9Digraph_adj]
    rcases x with ⟨u₁, hu₁⟩ | ⟨i, a⟩ <;> rcases y with ⟨u₂, hu₂⟩ | ⟨j, b⟩
    · rw [splitRootDigraph_adj_inl_inl, figure9Tree_adj]
      exact (figure9_htree_inl_inl u₁ u₂ hu₁ hu₂).symm
    · refine (figure9_htree_inl_inr u₁ j b hu₁).symm.trans ?_
      rw [splitRootDigraph_adj_inl_inr]
      constructor
      · rintro ⟨h, hb⟩; refine ⟨h, ?_⟩
        fin_cases j <;> exact hb
      · rintro ⟨h, hb⟩; refine ⟨h, ?_⟩
        fin_cases j <;> exact hb
    · refine (figure9_htree_inr_inl i a u₂ hu₂).symm.trans ?_
      rw [splitRootDigraph_adj_inr_inl]
      constructor
      · rintro ⟨h, ha⟩; refine ⟨h, ?_⟩
        fin_cases i <;> exact ha
      · rintro ⟨h, ha⟩; refine ⟨h, ?_⟩
        fin_cases i <;> exact ha
    · rw [splitRootDigraph_adj_inr_inr]
      by_cases hij : i = j
      · subst hij
        refine (figure9_hcomp_self i a b).symm.trans ⟨fun h ↦ Or.inl ⟨rfl, h⟩, fun h ↦ ?_⟩
        rcases h with ⟨_, h⟩ | ⟨hJ, _⟩
        · exact h
        · exfalso; rw [figure9Tree_adj] at hJ; fin_cases i <;> revert hJ <;> decide
      · refine (figure9_hcomp_cross i j a b hij).symm.trans ?_
        constructor
        · rintro ⟨hJ, ha, hb⟩
          refine Or.inr ⟨hJ, ?_, ?_⟩
          · fin_cases i <;> exact ha
          · fin_cases j <;> exact hb
        · rintro (⟨h, _⟩ | ⟨hJ, ha, hb⟩)
          · exact (hij h).elim
          · refine ⟨hJ, ?_, ?_⟩
            · fin_cases i <;> exact ha
            · fin_cases j <;> exact hb
  exact hiso.symm

/-- **Figure 9 Example (`main.tex:1399–1401`)**: for every arc coloring of `figure9Digraph`, both
$\kappa_{\mathrm{mono}}(D) \le 4$ and $\kappa^{\Delta_C}(D) \le 4$. -/
theorem figure9_hKernelSubdivisionNumber_le_four {C : Type*} (col : Fin 29 → Fin 29 → C) :
    monochromaticSubdivisionNumber ⟨figure9Digraph, col⟩ ≤ 4 ∧
      hKernelSubdivisionNumber (monochromaticColorDigraph C) ⟨figure9Digraph, col⟩ ≤ 4 := by
  refine hKernelSubdivisionNumber_le_of_splitRootProduct_isDirectedCycle_or_isThetaDigraph
    isOrientedTree_figure9Tree isSplitRootProduct_figure9Digraph fun i ↦ ?_
  fin_cases i
  · exact Or.inr isThetaDigraph_thetaExample7
  · exact Or.inl (isDirectedCycleGraph_directedCycle (by omega))
  · exact Or.inr isThetaDigraph_thetaExample7'
  · exact Or.inl (isDirectedCycleGraph_directedCycle (by omega))

end Figure9

end Papers.arxiv_2312_16651
