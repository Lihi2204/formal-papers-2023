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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Papers.arxiv_2312_16651.CycleBounds
public import Papers.arxiv_2312_16651.Defs
public import Papers.arxiv_2312_16651.HColored
public import Papers.arxiv_2312_16651.MonochromaticCycles
public import Papers.arxiv_2312_16651.ThetaDigraphs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Split-Root Products, Color Neighborhoods, Refuted General Bound, and Cycle–Theta Corollary

This module formalizes the split-root product construction, monochromatic color neighborhoods, the
Case-2 refutation of the general split-root product bound, and the unconditional cycle/theta
corollary from Section 3 (lines 1301–1397) of `arXiv:2312.16651v1` (*The kernel-subdivision
number of a digraph*, by Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Rocío
Rojas-Monroy), proved under standard Lean axioms (the Figure 9 example is instantiated in
`Papers.arxiv_2312_16651.Figure9`):

1. **Split-root product** (`SplitRootVertex`, `splitRootAdj`, `splitRootDigraph`,
   `IsSplitRootProduct`, `isAcyclic_splitRootDigraph_sdiff`): replaces `m` distinct vertices
   `v i` of `J` by component digraphs `G i`, identifying the incident arcs of `v i` injectively
   with vertices of `G i`. Deleting feedback arc sets of the components from an acyclic base `J`
   always yields an acyclic digraph.
2. **Color neighborhoods** (`colorOpenInNeighborSet`, `colorOpenOutNeighborSet`,
   `colorClosedInNeighborSet`, `colorClosedOutNeighborSet`, `colorClosedInNeighborSetSet`,
   `colorClosedOutNeighborSetSet`): open and closed monochromatic neighborhoods of vertices
   and vertex sets, repairing the `N_c^-[A] = \bigcup_{a \in A} N_c^-[A]` notation typo at
   line 1379.
3. **Case-2 refutation of Theorem (lines 1381–1384)**
   (`nonempty_splitRootProduct_rootedTree_witness`,
   `not_forall_splitRootProduct_hKernelSubdivisionNumber_le_sum`,
   `not_forall_splitRootProduct_monochromaticSubdivisionNumber_le_sum`): taking the rooted
   oriented path `T = 0 → 1 → 2` at `v₀ = 1` with a strongly connected loopless 5-vertex digraph
   `splitRootCounterComp` ($\kappa_{\mathrm{mono}} = \kappa^{\Delta_C} = 0$ for every coloring)
   produces a 7-vertex split-root product admitting no ordinary kernel, so a heterochromatic
   coloring forces $1 \le \kappa^{\Delta_C}(D), \kappa_{\mathrm{mono}}(D) \not\le 0$.
4. **Unconditional Corollary (lines 1395–1397)**: proved directly via
   `isAcyclic_splitRootDigraph_sdiff` and `hKernelSubdivisionNumber_le_card_of_isAcyclic_sdiff`,
   establishing $\kappa_{\mathrm{mono}}(D) \le m$ and $\kappa^{\Delta_C}(D) \le m$ for split-root
   products of oriented trees with directed cycles and theta-type digraphs.

## Source correspondence

- Section 3, Split-root product definition (lines 1301–1303): `SplitRootVertex`, `splitRootAdj`,
  `splitRootDigraph`, `IsSplitRootProduct`.
- Section 3, Color neighborhoods (line 1379): `colorOpenInNeighborSet`,
  `colorOpenOutNeighborSet`, `colorClosedInNeighborSet`, `colorClosedOutNeighborSet`,
  `colorClosedInNeighborSetSet`, `colorClosedOutNeighborSetSet`.
- Section 3, Theorem (lines 1381–1384): refuted by
  `not_forall_splitRootProduct_hKernelSubdivisionNumber_le_sum` and
  `not_forall_splitRootProduct_monochromaticSubdivisionNumber_le_sum` (non-vacuity witness:
  `nonempty_splitRootProduct_rootedTree_witness`).
- Section 3, Corollary (lines 1395–1397):
  `hKernelSubdivisionNumber_le_of_splitRootProduct_isDirectedCycle_or_isThetaDigraph`.

## Formalization notes

1. Line 1379 writes $N_c^-[A] = \bigcup_{a \in A} N_c^-[A]$ (typo for $N_c^-[a]$, and likewise
   for $N_c^+[A]$); repaired in `colorClosedInNeighborSetSet` and `colorClosedOutNeighborSetSet`.
2. Theorem at lines 1381–1384 ($\kappa^H(G) \le \sum_{i=1}^n \kappa^H(G_i)$) is false even for a
   rooted oriented path (`m = 1`) and strongly connected loopless component; refuted in
   `not_forall_splitRootProduct_hKernelSubdivisionNumber_le_sum` and
   `not_forall_splitRootProduct_monochromaticSubdivisionNumber_le_sum`.
3. Corollary at lines 1395–1397 writes $D$ then $\kappa^H(G) \le n$ and is presented downstream of
   Theorem (1381–1384), yet holds unconditionally via single-arc feedback sets.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

/-! ### Section 1: Split-Root Product of Digraphs and Feedback-Arc Acyclicity -/

section SplitRootProduct

/-- Adjacency relation for `splitRootDigraph J v G attach`. -/
def splitRootAdj {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (J : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i)
    (x y : SplitRootVertex VJ VG v) : Prop :=
  match x, y with
  | .inl u₁, .inl u₂ => J.Adj u₁.1 u₂.1
  | .inl u, .inr ⟨j, b⟩ => ∃ h : J.Adj u.1 (v j), attach j (.inr ⟨u.1, h⟩) = b
  | .inr ⟨i, a⟩, .inl w => ∃ h : J.Adj (v i) w.1, attach i (.inl ⟨w.1, h⟩) = a
  | .inr ⟨i, a⟩, .inr ⟨j, b⟩ =>
      (∃ h : i = j, (G j).Adj (h ▸ a) b) ∨
      ∃ h : J.Adj (v i) (v j),
        attach i (.inl ⟨v j, h⟩) = a ∧ attach j (.inr ⟨v i, h⟩) = b

/-- Definitional unfolding of `splitRootAdj`. -/
theorem splitRootAdj_def {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (J : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i)
    (x y : SplitRootVertex VJ VG v) :
    splitRootAdj J v G attach x y =
      match x, y with
      | .inl u₁, .inl u₂ => J.Adj u₁.1 u₂.1
      | .inl u, .inr ⟨j, b⟩ => ∃ h : J.Adj u.1 (v j), attach j (.inr ⟨u.1, h⟩) = b
      | .inr ⟨i, a⟩, .inl w => ∃ h : J.Adj (v i) w.1, attach i (.inl ⟨w.1, h⟩) = a
      | .inr ⟨i, a⟩, .inr ⟨j, b⟩ =>
          (∃ h : i = j, (G j).Adj (h ▸ a) b) ∨
          ∃ h : J.Adj (v i) (v j),
            attach i (.inl ⟨v j, h⟩) = a ∧ attach j (.inr ⟨v i, h⟩) = b := by rfl

/-- The **split-root product** of a base digraph `J` with components `{G i}_{i : Fin m}` at
distinguished vertices `v : Fin m → VJ` along attachment maps `attach`. -/
def splitRootDigraph {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (J : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i) :
    Digraph (SplitRootVertex VJ VG v) where
  Adj := splitRootAdj J v G attach

/-- Definitional unfolding of `splitRootDigraph`. -/
theorem splitRootDigraph_def {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (J : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i) :
    splitRootDigraph J v G attach = { Adj := splitRootAdj J v G attach } := by rfl

/-- Adjacency between two undistinguished base vertices in `splitRootDigraph`. -/
@[simp, grind =]
theorem splitRootDigraph_adj_inl_inl {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (J : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i)
    (u₁ u₂ : {u : VJ // ∀ i : Fin m, v i ≠ u}) :
    (splitRootDigraph J v G attach).Adj (.inl u₁) (.inl u₂) ↔ J.Adj u₁.1 u₂.1 := by rfl

/-- Adjacency from an undistinguished base vertex into component `j` in `splitRootDigraph`. -/
@[simp, grind =]
theorem splitRootDigraph_adj_inl_inr {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (J : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i)
    (u : {u : VJ // ∀ i : Fin m, v i ≠ u}) (j : Fin m) (b : VG j) :
    (splitRootDigraph J v G attach).Adj (.inl u) (.inr ⟨j, b⟩) ↔
      ∃ h : J.Adj u.1 (v j), attach j (.inr ⟨u.1, h⟩) = b := by rfl

/-- Adjacency from component `i` to an undistinguished base vertex in `splitRootDigraph`. -/
@[simp, grind =]
theorem splitRootDigraph_adj_inr_inl {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (J : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i)
    (i : Fin m) (a : VG i) (w : {w : VJ // ∀ k : Fin m, v k ≠ w}) :
    (splitRootDigraph J v G attach).Adj (.inr ⟨i, a⟩) (.inl w) ↔
      ∃ h : J.Adj (v i) w.1, attach i (.inl ⟨w.1, h⟩) = a := by rfl

/-- Adjacency between component vertices in `splitRootDigraph`. -/
@[simp, grind =]
theorem splitRootDigraph_adj_inr_inr {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (J : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i)
    (i j : Fin m) (a : VG i) (b : VG j) :
    (splitRootDigraph J v G attach).Adj (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) ↔
      (∃ h : i = j, (G j).Adj (h ▸ a) b) ∨
      ∃ h : J.Adj (v i) (v j),
        attach i (.inl ⟨v j, h⟩) = a ∧ attach j (.inr ⟨v i, h⟩) = b := by rfl

/-- A split-root product of loopless digraphs is loopless. -/
theorem isLoopless_splitRootDigraph {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    {J : Digraph VJ} (hJ : J.IsLoopless) (v : Fin m → VJ)
    {G : ∀ i : Fin m, Digraph (VG i)} (hG : ∀ i, (G i).IsLoopless)
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i) :
    (splitRootDigraph J v G attach).IsLoopless := by
  rintro (u | ⟨i, a⟩) hadj
  · exact hJ u.1 hadj
  · rcases hadj with ⟨h, ha⟩ | ⟨h, _⟩
    · rw [show h = rfl from rfl] at ha
      exact hG i a ha
    · exact hJ (v i) h

/-- Predicate asserting that `D : Digraph V` is isomorphic to a split-root product of `J` with
`{G i}_{i : Fin m}` along injective distinguished vertices `v` and injective attachment maps. -/
def IsSplitRootProduct {V : Type*} {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (D : Digraph V) (J : Digraph VJ) (G : ∀ i : Fin m, Digraph (VG i)) : Prop :=
  ∃ (v : Fin m → VJ)
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i),
    Function.Injective v ∧ (∀ i, Function.Injective (attach i)) ∧
      Nonempty (D.Iso (splitRootDigraph J v G attach))

/-- Definitional unfolding of `IsSplitRootProduct`. -/
theorem isSplitRootProduct_def {V : Type*} {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (D : Digraph V) (J : Digraph VJ) (G : ∀ i : Fin m, Digraph (VG i)) :
    IsSplitRootProduct D J G =
      ∃ (v : Fin m → VJ)
        (attach : ∀ i : Fin m,
          ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i),
        Function.Injective v ∧ (∀ i, Function.Injective (attach i)) ∧
          Nonempty (D.Iso (splitRootDigraph J v G attach)) := by rfl

/-- Characterization of `IsSplitRootProduct`. -/
theorem isSplitRootProduct_iff {V : Type*} {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    (D : Digraph V) (J : Digraph VJ) (G : ∀ i : Fin m, Digraph (VG i)) :
    IsSplitRootProduct D J G ↔
      ∃ (v : Fin m → VJ)
        (attach : ∀ i : Fin m,
          ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i),
        Function.Injective v ∧ (∀ i, Function.Injective (attach i)) ∧
          Nonempty (D.Iso (splitRootDigraph J v G attach)) := by rfl

/-- Lifting component arc sets `Λ_G i : Set (VG i × VG i)` into the split-root product. -/
def liftSplitRootArcs {m : ℕ} {VJ : Type*} {VG : Fin m → Type*} {v : Fin m → VJ}
    (Λ_G : ∀ i : Fin m, Set (VG i × VG i)) :
    Set (SplitRootVertex VJ VG v × SplitRootVertex VJ VG v) :=
  {e | ∃ (i : Fin m) (a b : VG i), (a, b) ∈ Λ_G i ∧ e = (.inr ⟨i, a⟩, .inr ⟨i, b⟩)}

/-- Definitional unfolding of `liftSplitRootArcs`. -/
theorem liftSplitRootArcs_def {m : ℕ} {VJ : Type*} {VG : Fin m → Type*} {v : Fin m → VJ}
    (Λ_G : ∀ i : Fin m, Set (VG i × VG i)) :
    (liftSplitRootArcs (v := v) Λ_G) =
      {e | ∃ (i : Fin m) (a b : VG i), (a, b) ∈ Λ_G i ∧ e = (.inr ⟨i, a⟩, .inr ⟨i, b⟩)} := by
  rfl

/-- Membership characterization for `liftSplitRootArcs`. -/
@[simp, grind =]
theorem mem_liftSplitRootArcs_iff {m : ℕ} {VJ : Type*} {VG : Fin m → Type*} {v : Fin m → VJ}
    {Λ_G : ∀ i : Fin m, Set (VG i × VG i)} {x y : SplitRootVertex VJ VG v} :
    (x, y) ∈ liftSplitRootArcs (v := v) Λ_G ↔
      ∃ (i : Fin m) (a b : VG i), (a, b) ∈ Λ_G i ∧ x = .inr ⟨i, a⟩ ∧ y = .inr ⟨i, b⟩ := by
  simp only [liftSplitRootArcs, Set.mem_ofPred_eq, Prod.mk.injEq]

/-- Deleting lifted feedback arc sets from a split-root product of an acyclic base `J` yields an
acyclic digraph. -/
theorem isAcyclic_splitRootDigraph_sdiff {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    {J : Digraph VJ} (hJ : J.IsAcyclic) (v : Fin m → VJ)
    {G : ∀ i : Fin m, Digraph (VG i)}
    (attach : ∀ i : Fin m,
      ({w : VJ // J.Adj (v i) w} ⊕ {u : VJ // J.Adj u (v i)}) → VG i)
    {Λ_G : ∀ i : Fin m, Set (VG i × VG i)}
    (hG : ∀ i : Fin m, (G i \ Digraph.ofArcSet (Λ_G i)).IsAcyclic) :
    (splitRootDigraph J v G attach \ Digraph.ofArcSet (liftSplitRootArcs Λ_G)).IsAcyclic := by
  obtain ⟨lJ, hlJ⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hJ
  let _ : LinearOrder VJ := lJ
  let π : SplitRootVertex VJ VG v → VJ
    | .inl u => u.1
    | .inr ⟨i, _⟩ => v i
  let D' := splitRootDigraph J v G attach \ Digraph.ofArcSet (liftSplitRootArcs (v := v) Λ_G)
  have hstep : ∀ ⦃x y : SplitRootVertex VJ VG v⦄, D'.Adj x y →
      π x < π y ∨
        ∃ (i : Fin m) (a b : VG i), x = .inr ⟨i, a⟩ ∧ y = .inr ⟨i, b⟩ ∧
          (G i \ Digraph.ofArcSet (Λ_G i)).Adj a b := by
    intro x y ⟨hxy, hnot⟩
    rw [Digraph.ofArcSet_adj, mem_liftSplitRootArcs_iff] at hnot
    rcases x with u | ⟨i, a⟩ <;> rcases y with w | ⟨j, b⟩
    · exact Or.inl (hlJ hxy)
    · exact Or.inl (hlJ hxy.1)
    · exact Or.inl (hlJ hxy.1)
    · rcases hxy with ⟨rfl, hab⟩ | ⟨hJv, _⟩
      · refine Or.inr ⟨i, a, b, rfl, rfl, hab, fun hmem ↦ ?_⟩
        rw [Digraph.ofArcSet_adj] at hmem
        exact hnot ⟨i, a, b, hmem, rfl, rfl⟩
      · exact Or.inl (hlJ hJv)
  have htr : ∀ ⦃x y : SplitRootVertex VJ VG v⦄, TransGen D'.Adj x y →
      π x < π y ∨
        ∃ (i : Fin m) (a b : VG i), x = .inr ⟨i, a⟩ ∧ y = .inr ⟨i, b⟩ ∧
          TransGen (G i \ Digraph.ofArcSet (Λ_G i)).Adj a b := by
    intro x y h
    induction h with
    | @single z hxz =>
      rcases hstep hxz with hlt | ⟨i, a, b, hx, hz, hadj⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨i, a, b, hx, hz, .single hadj⟩
    | @tail z w hxz hzw ih =>
      rcases ih with hlt | ⟨i, a, b, hx, hz, htr_ab⟩
      · rcases hstep hzw with hlt' | ⟨i, a, b, hz', hw', _⟩
        · exact Or.inl (lt_trans hlt hlt')
        · have hπ : π z = π w := by simp [π, hz', hw']
          exact Or.inl (hπ ▸ hlt)
      · rcases hstep hzw with hlt' | ⟨j, b', c, hz', hw', hbc⟩
        · have hπ : π x = π z := by simp [π, hx, hz]
          exact Or.inl (hπ ▸ hlt')
        · rw [hz'] at hz
          cases Sum.inr.inj hz
          exact Or.inr ⟨i, a, c, hx, hw', htr_ab.tail hbc⟩
  intro x hxx
  rcases htr hxx with hlt | ⟨i, a, b, hx1, hx2, htr_ab⟩
  · exact lt_irrefl (π x) hlt
  · rw [hx1] at hx2
    cases Sum.inr.inj hx2
    exact hG i a htr_ab

/-- Predicate asserting that `D : Digraph V` is a directed cycle spanning all vertices of `V`. -/
def IsDirectedCycleGraph {V : Type*} (D : Digraph V) : Prop :=
  ∃ C : List V, D.IsDirectedCycle C ∧ (∀ x : V, x ∈ C) ∧
    ∀ u v : V, D.Adj u v ↔ (u, v) ∈ cycleArcSet C

/-- Definitional unfolding of `IsDirectedCycleGraph`. -/
theorem isDirectedCycleGraph_def {V : Type*} (D : Digraph V) :
    IsDirectedCycleGraph D =
      (∃ C : List V, D.IsDirectedCycle C ∧ (∀ x : V, x ∈ C) ∧
        ∀ u v : V, D.Adj u v ↔ (u, v) ∈ cycleArcSet C) := by rfl

/-- Characterization of `IsDirectedCycleGraph`. -/
theorem isDirectedCycleGraph_iff {V : Type*} (D : Digraph V) :
    IsDirectedCycleGraph D ↔
      ∃ C : List V, D.IsDirectedCycle C ∧ (∀ x : V, x ∈ C) ∧
        ∀ u v : V, D.Adj u v ↔ (u, v) ∈ cycleArcSet C := by rfl

/-- `Digraph.directedCycle n` is a directed cycle graph whenever `0 < n`. -/
theorem isDirectedCycleGraph_directedCycle {n : ℕ} (hn : 0 < n) :
    IsDirectedCycleGraph (Digraph.directedCycle n) := by
  let L := List.finRange n
  have harc : ∀ u v : Fin n, (Digraph.directedCycle n).Adj u v ↔ (u, v) ∈ cycleArcSet L := by
    intro u v
    rw [Digraph.directedCycle_adj, mem_cycleArcSet_iff_getElem]
    exact ⟨fun hadj ↦
        ⟨u.val, by simp [L, u.isLt], Fin.ext (by simp [L]), Fin.ext (by simp [L, hadj])⟩,
      fun ⟨i, _, hu, hv⟩ ↦ by subst hu hv; simp [L]⟩
  refine ⟨L, Digraph.isDirectedCycle_iff.mpr ⟨List.ne_nil_of_length_pos (by simp [L, hn]),
    List.nodup_finRange n, ?_, ?_⟩, fun x ↦ List.mem_finRange x, harc⟩
  · refine List.isChain_iff_getElem.mpr fun i hi ↦ ?_
    rw [harc]
    exact mem_cycleArcSet_iff_getElem.mpr ⟨i, by omega, rfl, by simp [Nat.mod_eq_of_lt hi]⟩
  · rw [harc, mem_cycleArcSet_iff_getElem]
    have hk : 0 < L.length := by simp [L, hn]
    refine ⟨L.length - 1, by omega, (List.getLast_eq_getElem _).symm, ?_⟩
    simp only [List.head_eq_getElem, Nat.sub_add_cancel hk, Nat.mod_self]

/-- `IsDirectedCycleGraph` is preserved by digraph isomorphisms. -/
theorem isDirectedCycleGraph_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W}
    (e : D.Iso E) (hD : IsDirectedCycleGraph D) : IsDirectedCycleGraph E := by
  obtain ⟨C, hC, hall, harc⟩ := hD
  refine ⟨C.map e, Digraph.isDirectedCycle_iff.mpr
    ⟨by simp [hC.ne_nil], hC.nodup.map e.injective, ?_, ?_⟩,
    fun y ↦ List.mem_map.mpr ⟨e.symm y, hall (e.symm y), e.apply_symm_apply y⟩, fun u v ↦ ?_⟩
  · refine List.isChain_iff_getElem.mpr fun i hi ↦ ?_
    simp only [List.length_map] at hi
    rw [List.getElem_map, List.getElem_map, e.map_rel_iff]
    exact List.isChain_iff_getElem.mp hC.isChain i hi
  · rw [List.getLast_map, List.head_map, e.map_rel_iff]
    exact hC.adj_getLast_head
  · rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, e.map_rel_iff, harc]
    simp only [mem_cycleArcSet_iff_getElem, List.length_map, List.getElem_map]
    exact ⟨fun ⟨i, hi, hu, hv⟩ ↦ ⟨i, hi, congrArg e hu, congrArg e hv⟩,
      fun ⟨i, hi, hu, hv⟩ ↦ ⟨i, hi, e.injective hu, e.injective hv⟩⟩

/-- Deleting a single arc from any directed cycle graph leaves an acyclic digraph. -/
theorem exists_isAcyclic_sdiff_singleton_of_isDirectedCycleGraph {V : Type*} {D : Digraph V}
    (hD : IsDirectedCycleGraph D) :
    ∃ b a : V, D.Adj b a ∧ (D \ Digraph.ofArcSet {(b, a)}).IsAcyclic := by
  classical
  obtain ⟨C, hC, _, harc⟩ := hD
  let b := C.getLast hC.ne_nil
  let a := C.head hC.ne_nil
  have hba : D.Adj b a := hC.adj_getLast_head
  have hlt : ∀ u v : V, (D \ Digraph.ofArcSet {(b, a)}).Adj u v → C.idxOf u < C.idxOf v := by
    intro u v ⟨huv, hnot⟩
    rw [Digraph.ofArcSet_adj, Set.mem_singleton_iff] at hnot
    obtain ⟨i, hi, rfl, hv⟩ := mem_cycleArcSet_iff_getElem.mp ((harc u v).mp huv)
    rw [hC.nodup.idxOf_getElem i hi]
    by_cases hi1 : i + 1 < C.length
    · have hv' : C[i + 1]'hi1 = v := by simpa [Nat.mod_eq_of_lt hi1] using hv
      rw [← hv', hC.nodup.idxOf_getElem (i + 1) hi1]
      omega
    · have hilast : i = C.length - 1 := by omega
      have hmod : (i + 1) % C.length = 0 := by rw [show i + 1 = C.length by omega, Nat.mod_self]
      have hu_b : C[i] = b := by subst hilast; exact (List.getLast_eq_getElem hC.ne_nil).symm
      have hv_a : v = a := by
        simpa [a, hmod, List.head_eq_getElem] using hv.symm
      exact (hnot (Prod.ext hu_b hv_a)).elim
  refine ⟨b, a, hba, fun v hvv ↦ ?_⟩
  have htr : ∀ {p q : V}, TransGen (D \ Digraph.ofArcSet {(b, a)}).Adj p q →
      C.idxOf p < C.idxOf q := by
    intro p q h
    induction h with
    | single hadj => exact hlt _ _ hadj
    | tail _ hadj ih => exact ih.trans (hlt _ _ hadj)
  exact lt_irrefl _ (htr hvv)

end SplitRootProduct

/-! ### Section 2: Open and Closed Monochromatic Color Neighborhoods -/

section ColorNeighborhoods
variable {V C : Type*}

/-- Color open in-neighborhood $N_c^-(v)$: vertices $w \ne v$ admitting a monochromatic directed
path from $w$ to $v$. -/
def colorOpenInNeighborSet (Dc : HColoredDigraph V C) (v : V) : Set V :=
  {w : V | w ≠ v ∧ HReach (monochromaticColorDigraph C) Dc w v}

/-- Definitional unfolding of `colorOpenInNeighborSet`. -/
theorem colorOpenInNeighborSet_def (Dc : HColoredDigraph V C) (v : V) :
    colorOpenInNeighborSet Dc v = {w : V | w ≠ v ∧ HReach (monochromaticColorDigraph C) Dc w v} :=
  by rfl

/-- Membership characterization for `colorOpenInNeighborSet`. -/
@[simp, grind =]
theorem mem_colorOpenInNeighborSet_iff {Dc : HColoredDigraph V C} {v w : V} :
    w ∈ colorOpenInNeighborSet Dc v ↔ w ≠ v ∧ HReach (monochromaticColorDigraph C) Dc w v := by
  rfl

/-- Color open out-neighborhood $N_c^+(v)$: vertices $w \ne v$ admitting a monochromatic directed
path from $v$ to $w$. -/
def colorOpenOutNeighborSet (Dc : HColoredDigraph V C) (v : V) : Set V :=
  {w : V | w ≠ v ∧ HReach (monochromaticColorDigraph C) Dc v w}

/-- Definitional unfolding of `colorOpenOutNeighborSet`. -/
theorem colorOpenOutNeighborSet_def (Dc : HColoredDigraph V C) (v : V) :
    colorOpenOutNeighborSet Dc v =
      {w : V | w ≠ v ∧ HReach (monochromaticColorDigraph C) Dc v w} := by rfl

/-- Membership characterization for `colorOpenOutNeighborSet`. -/
@[simp, grind =]
theorem mem_colorOpenOutNeighborSet_iff {Dc : HColoredDigraph V C} {v w : V} :
    w ∈ colorOpenOutNeighborSet Dc v ↔ w ≠ v ∧ HReach (monochromaticColorDigraph C) Dc v w := by
  rfl

/-- Color closed in-neighborhood $N_c^-[v] = N_c^-(v) \cup \{v\}$. -/
def colorClosedInNeighborSet (Dc : HColoredDigraph V C) (v : V) : Set V :=
  colorOpenInNeighborSet Dc v ∪ {v}

/-- Definitional unfolding of `colorClosedInNeighborSet`. -/
theorem colorClosedInNeighborSet_def (Dc : HColoredDigraph V C) (v : V) :
    colorClosedInNeighborSet Dc v = colorOpenInNeighborSet Dc v ∪ {v} := by rfl

/-- Membership characterization for `colorClosedInNeighborSet`. -/
@[simp, grind =]
theorem mem_colorClosedInNeighborSet_iff {Dc : HColoredDigraph V C} {v w : V} :
    w ∈ colorClosedInNeighborSet Dc v ↔
      w = v ∨ HReach (monochromaticColorDigraph C) Dc w v := by
  simp only [colorClosedInNeighborSet, Set.mem_union, Set.mem_singleton_iff,
    mem_colorOpenInNeighborSet_iff]
  tauto

/-- Color closed out-neighborhood $N_c^+[v] = N_c^+(v) \cup \{v\}$. -/
def colorClosedOutNeighborSet (Dc : HColoredDigraph V C) (v : V) : Set V :=
  colorOpenOutNeighborSet Dc v ∪ {v}

/-- Definitional unfolding of `colorClosedOutNeighborSet`. -/
theorem colorClosedOutNeighborSet_def (Dc : HColoredDigraph V C) (v : V) :
    colorClosedOutNeighborSet Dc v = colorOpenOutNeighborSet Dc v ∪ {v} := by rfl

/-- Membership characterization for `colorClosedOutNeighborSet`. -/
@[simp, grind =]
theorem mem_colorClosedOutNeighborSet_iff {Dc : HColoredDigraph V C} {v w : V} :
    w ∈ colorClosedOutNeighborSet Dc v ↔
      w = v ∨ HReach (monochromaticColorDigraph C) Dc v w := by
  simp only [colorClosedOutNeighborSet, Set.mem_union, Set.mem_singleton_iff,
    mem_colorOpenOutNeighborSet_iff]
  tauto

/-- Closed color in-neighborhood of a vertex set $N_c^-[A] = \bigcup_{a \in A} N_c^-[a]$ (repaired
from the typographical $N_c^-[A]$ on the right-hand side at `main.tex:1379`). -/
def colorClosedInNeighborSetSet (Dc : HColoredDigraph V C) (A : Set V) : Set V :=
  ⋃ a ∈ A, colorClosedInNeighborSet Dc a

/-- Definitional unfolding of `colorClosedInNeighborSetSet`. -/
theorem colorClosedInNeighborSetSet_def (Dc : HColoredDigraph V C) (A : Set V) :
    colorClosedInNeighborSetSet Dc A = ⋃ a ∈ A, colorClosedInNeighborSet Dc a := by rfl

/-- Membership characterization for `colorClosedInNeighborSetSet`. -/
@[simp, grind =]
theorem mem_colorClosedInNeighborSetSet_iff {Dc : HColoredDigraph V C} {A : Set V} {w : V} :
    w ∈ colorClosedInNeighborSetSet Dc A ↔ ∃ a ∈ A, w ∈ colorClosedInNeighborSet Dc a := by
  simp only [colorClosedInNeighborSetSet, Set.mem_iUnion, exists_prop]

/-- Closed color out-neighborhood of a vertex set $N_c^+[A] = \bigcup_{a \in A} N_c^+[a]$
(repaired from the typographical $N_c^+[A]$ on the right-hand side at `main.tex:1379`). -/
def colorClosedOutNeighborSetSet (Dc : HColoredDigraph V C) (A : Set V) : Set V :=
  ⋃ a ∈ A, colorClosedOutNeighborSet Dc a

/-- Definitional unfolding of `colorClosedOutNeighborSetSet`. -/
theorem colorClosedOutNeighborSetSet_def (Dc : HColoredDigraph V C) (A : Set V) :
    colorClosedOutNeighborSetSet Dc A = ⋃ a ∈ A, colorClosedOutNeighborSet Dc a := by rfl

/-- Membership characterization for `colorClosedOutNeighborSetSet`. -/
@[simp, grind =]
theorem mem_colorClosedOutNeighborSetSet_iff {Dc : HColoredDigraph V C} {A : Set V} {w : V} :
    w ∈ colorClosedOutNeighborSetSet Dc A ↔ ∃ a ∈ A, w ∈ colorClosedOutNeighborSet Dc a := by
  simp only [colorClosedOutNeighborSetSet, Set.mem_iUnion, exists_prop]

private lemma exists_nodup_chain_of_transGen {W : Type*} {r : W → W → Prop} {s t : W}
    (htr : TransGen r s t) (hne : s ≠ t) :
    ∃ P : List W, P.Nodup ∧ 2 ≤ P.length ∧ P.IsChain r ∧
      P.head? = some s ∧ P.getLast? = some t := by
  classical
  revert hne
  induction htr using TransGen.head_induction_on with
  | @single a hat =>
    intro hne
    exact ⟨[a, t], List.nodup_cons.mpr ⟨by simpa using hne, List.nodup_singleton t⟩,
      by simp, List.isChain_cons_cons.mpr ⟨hat, .singleton t⟩, rfl, rfl⟩
  | @head a c hac hct ih =>
    intro hne
    by_cases hct_eq : c = t
    · subst hct_eq
      exact ⟨[a, c], List.nodup_cons.mpr ⟨by simpa using hne, List.nodup_singleton c⟩,
        by simp, List.isChain_cons_cons.mpr ⟨hac, .singleton c⟩, rfl, rfl⟩
    · obtain ⟨P, hnd, hlen, hch, hhd, hlt⟩ := ih hct_eq
      by_cases haP : a ∈ P
      · let Q := P.drop (P.idxOf a)
        have hidx_lt : P.idxOf a < P.length := List.idxOf_lt_length_iff.mpr haP
        have hQa : Q.head? = some a := by
          have hneQ : Q ≠ [] := List.ne_nil_of_length_pos (by simp [Q]; omega)
          rw [List.head?_eq_some_head hneQ, List.head_eq_getElem]
          simp [Q, List.getElem_idxOf hidx_lt]
        have hQt : Q.getLast? = some t := by
          have hneQ : Q ≠ [] := List.ne_nil_of_length_pos (by simp [Q]; omega)
          have hneP : P ≠ [] := List.ne_nil_of_length_pos (by omega)
          rw [List.getLast?_eq_some_getLast hneQ, List.getLast_drop hneQ]
          simpa [List.getLast?_eq_some_getLast hneP] using hlt
        have hQ_len : 2 ≤ Q.length := by
          rcases Q with _ | ⟨q₀, _ | ⟨q₁, qs⟩⟩
          · simp at hQa
          · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hQa hQt
            exact (hne (hQa.symm.trans hQt)).elim
          · simp
        exact ⟨Q, hnd.sublist (List.drop_sublist _ _), hQ_len, hch.drop _, hQa, hQt⟩
      · exact ⟨a :: P, List.nodup_cons.mpr ⟨haP, hnd⟩, by simp; omega,
          List.isChain_cons.mpr ⟨fun b hb ↦ by rw [hhd] at hb; cases hb; exact hac, hch⟩,
          rfl, by rcases P with _ | ⟨_, _⟩ <;> simp_all⟩

private lemma transGen_of_chain_length_ge_two {W : Type*} {r : W → W → Prop} {P : List W} {s t : W}
    (hlen : 2 ≤ P.length) (hch : P.IsChain r) (hhd : P.head? = some s)
    (hlt : P.getLast? = some t) : TransGen r s t := by
  induction P generalizing s with
  | nil => simp at hlen
  | cons x tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases tl with _ | ⟨y, _ | ⟨z, rest⟩⟩
    · simp at hlen
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlt
      subst hlt
      exact .single (List.isChain_cons_cons.mp hch).1
    · have htr := ih (by simp) (List.isChain_cons_cons.mp hch).2 rfl (by simpa using hlt)
      exact .head (List.isChain_cons_cons.mp hch).1 htr

/-- Open color in-neighborhood equivalence with monochromatic simple directed paths. -/
theorem mem_colorOpenInNeighborSet_iff_exists_nodup {Dc : HColoredDigraph V C} {v w : V} :
    w ∈ colorOpenInNeighborSet Dc v ↔
      ∃ (P : List V) (c : C), P.Nodup ∧ 2 ≤ P.length ∧
        P.head? = some w ∧ P.getLast? = some v ∧
        P.IsChain (fun x y ↦ Dc.digraph.Adj x y ∧ Dc.color x y = c) := by
  constructor
  · rintro ⟨hwv, hreach⟩
    obtain ⟨c, htr⟩ := hReach_monochromatic_iff.mp hreach
    obtain ⟨P, hnd, hlen, hch, hhd, hlt⟩ := exists_nodup_chain_of_transGen htr hwv
    exact ⟨P, c, hnd, hlen, hhd, hlt, hch⟩
  · rintro ⟨P, c, hnd, hlen, hhd, hlt, hch⟩
    refine ⟨?_, hReach_monochromatic_iff.mpr ⟨c, transGen_of_chain_length_ge_two hlen hch hhd hlt⟩⟩
    intro rfl
    rcases P with _ | ⟨p₀, _ | ⟨p₁, ps⟩⟩
    · simp at hhd
    · simp at hlen
    · have hp0 : p₀ = w := Option.some.inj (by simpa using hhd)
      have hne1 : (p₁ :: ps) ≠ [] := List.cons_ne_nil p₁ ps
      have hlast : (p₁ :: ps).getLast hne1 = w :=
        Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne1]; simpa using hlt)
      have hmem_tl : w ∈ p₁ :: ps := hlast ▸ List.getLast_mem hne1
      exact (List.nodup_cons.mp hnd).1 (hp0 ▸ hmem_tl)

/-- Open color out-neighborhood equivalence with monochromatic simple directed paths. -/
theorem mem_colorOpenOutNeighborSet_iff_exists_nodup {Dc : HColoredDigraph V C} {v w : V} :
    w ∈ colorOpenOutNeighborSet Dc v ↔
      ∃ (P : List V) (c : C), P.Nodup ∧ 2 ≤ P.length ∧
        P.head? = some v ∧ P.getLast? = some w ∧
        P.IsChain (fun x y ↦ Dc.digraph.Adj x y ∧ Dc.color x y = c) := by
  constructor
  · rintro ⟨hwv, hreach⟩
    obtain ⟨c, htr⟩ := hReach_monochromatic_iff.mp hreach
    obtain ⟨P, hnd, hlen, hch, hhd, hlt⟩ := exists_nodup_chain_of_transGen htr hwv.symm
    exact ⟨P, c, hnd, hlen, hhd, hlt, hch⟩
  · rintro ⟨P, c, hnd, hlen, hhd, hlt, hch⟩
    have hv_ne_w : w ≠ v := by
      intro rfl
      rcases P with _ | ⟨p₀, _ | ⟨p₁, ps⟩⟩
      · simp at hhd
      · simp at hlen
      · have hp0 : p₀ = w := Option.some.inj (by simpa using hhd)
        have hne1 : (p₁ :: ps) ≠ [] := List.cons_ne_nil p₁ ps
        have hlast : (p₁ :: ps).getLast hne1 = w :=
          Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne1]; simpa using hlt)
        have hmem_tl : w ∈ p₁ :: ps := hlast ▸ List.getLast_mem hne1
        exact (List.nodup_cons.mp hnd).1 (hp0 ▸ hmem_tl)
    exact ⟨hv_ne_w, hReach_monochromatic_iff.mpr
      ⟨c, transGen_of_chain_length_ge_two hlen hch hhd hlt⟩⟩

end ColorNeighborhoods

/-! ### Section 3: Case-2 Refutation of the General Split-Root Product Bound (1381–1384) -/

section SplitRootCounterexample

private lemma one_le_subdivisionNumbers_of_not_hasHKernel {V C : Type*} [Finite V]
    {Dc : HColoredDigraph V C} (hno : ¬ HasHKernel (monochromaticColorDigraph C) Dc) :
    1 ≤ monochromaticSubdivisionNumber Dc ∧
      1 ≤ hKernelSubdivisionNumber (monochromaticColorDigraph C) Dc := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Λ_all : Finset (V × V) := Finset.univ.filter fun e : V × V ↦ Dc.digraph.Adj e.1 e.2
  have hacyc_all : (Dc.digraph \ Digraph.ofArcSet (Λ_all : Set (V × V))).IsAcyclic := by
    have hbot : Dc.digraph \ Digraph.ofArcSet (Λ_all : Set (V × V)) = ⊥ := by
      ext u v
      simp only [Λ_all, Digraph.sdiff_adj, Digraph.ofArcSet_adj, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, Digraph.bot_adj, iff_false, not_and, not_not]
      exact id
    rw [hbot]
    exact Digraph.isAcyclic_bot
  have hK_all := hasHKernel_subdivideMonochromatic_of_isAcyclic_sdiff (Dc := Dc) hacyc_all
  have hadm_all := admitsHKernelSubdivision_of_subdivideMonochromatic hK_all
  have hne_mono : ({k : ℕ | ∃ Λ : Finset (V × V), (∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2) ∧
      Λ.card = k ∧ HasHKernel (monochromaticColorDigraph C)
        (subdivideMonochromatic Dc (Λ : Set (V × V)))}).Nonempty :=
    ⟨Λ_all.card, Λ_all, fun _ h ↦ (Finset.mem_filter.mp h).2, rfl, hK_all⟩
  have hne_H : ({k : ℕ | ∃ Λ : Finset (V × V), (∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2) ∧
      Λ.card = k ∧ AdmitsHKernelSubdivision (monochromaticColorDigraph C) Dc
        (Λ : Set (V × V))}).Nonempty :=
    ⟨Λ_all.card, Λ_all, fun _ h ↦ (Finset.mem_filter.mp h).2, rfl, hadm_all⟩
  have h0_mono : ¬ HasHKernel (monochromaticColorDigraph C) (subdivideMonochromatic Dc ∅) := by
    intro hK0
    obtain ⟨K, hK⟩ := hasHKernel_iff.mp hK0
    let hiso : (subdivideMonochromatic Dc (∅ : Set (V × V))).digraph.Iso Dc.digraph :=
      { toEquiv :=
          { toFun := fun | .inl v => v | .inr e => e.2.1.elim
            invFun := Sum.inl
            left_inv := fun | .inl _ => rfl | .inr e => e.2.1.elim
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := fun {x y} ↦ by
          rw [subdivideMonochromatic_digraph]
          rcases x with u | e
          · rcases y with v | f
            · simp
            · exact f.2.1.elim
          · exact e.2.1.elim }
    have hcol : ∀ x y : V ⊕ ↥((∅ : Set (V × V)) ∩ Dc.digraph.arcSet),
        (subdivideMonochromatic Dc ∅).digraph.Adj x y →
        Dc.color (hiso x) (hiso y) = (subdivideMonochromatic Dc ∅).color x y := by
      rintro (u | e) (v | f) _
      · exact (subdivideMonochromatic_color_inl_inl Dc ∅ u v).symm
      · exact f.2.1.elim
      · exact e.2.1.elim
      · exact e.2.1.elim
    exact hno (hasHKernel_iff.mpr ⟨_, (isHKernel_monochromatic_congr hiso hcol).mpr hK⟩)
  have h0_H : ¬ AdmitsHKernelSubdivision (monochromaticColorDigraph C) Dc ∅ := by
    intro hadm0
    rw [admitsHKernelSubdivision_def] at hadm0
    obtain ⟨c₁, c₂, _, hK0⟩ := hadm0
    obtain ⟨K, hK⟩ := hasHKernel_iff.mp hK0
    let hiso : (subdivideArcs Dc.digraph (∅ : Set (V × V))).Iso Dc.digraph :=
      { toEquiv :=
          { toFun := fun
              | .inl v => v
              | .inr e => (Set.notMem_empty _ ((Set.mem_inter_iff _ _ _).mp e.2).1).elim
            invFun := Sum.inl
            left_inv := fun
              | .inl _ => rfl
              | .inr e => (Set.notMem_empty _ ((Set.mem_inter_iff _ _ _).mp e.2).1).elim
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := fun {x y} ↦ by
          rcases x with u | e
          · rcases y with v | f
            · dsimp
              rw [subdivideArcs_adj_inl_inl]
              exact ⟨fun h ↦ ⟨h, Set.notMem_empty _⟩, fun h ↦ h.1⟩
            · exact (Set.notMem_empty _ ((Set.mem_inter_iff _ _ _).mp f.2).1).elim
          · exact (Set.notMem_empty _ ((Set.mem_inter_iff _ _ _).mp e.2).1).elim }
    refine hno (hasHKernel_iff.mpr ⟨_, (isHKernel_monochromatic_congr hiso ?_).mpr hK⟩)
    · rintro (u | e) (v | f) _
      · rfl
      · exact (Set.notMem_empty _ ((Set.mem_inter_iff _ _ _).mp f.2).1).elim
      · exact (Set.notMem_empty _ ((Set.mem_inter_iff _ _ _).mp e.2).1).elim
      · exact (Set.notMem_empty _ ((Set.mem_inter_iff _ _ _).mp e.2).1).elim
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have h0 : monochromaticSubdivisionNumber Dc = 0 := by omega
    obtain ⟨Λ, _, hcard, hK⟩ := Nat.sInf_mem hne_mono
    rw [← monochromaticSubdivisionNumber_def, h0, Finset.card_eq_zero] at hcard
    subst hcard
    rw [Finset.coe_empty] at hK
    exact h0_mono hK
  · by_contra hlt
    have h0 : hKernelSubdivisionNumber (monochromaticColorDigraph C) Dc = 0 := by omega
    obtain ⟨Λ, _, hcard, hadm⟩ := Nat.sInf_mem hne_H
    rw [← hKernelSubdivisionNumber_def, h0, Finset.card_eq_zero] at hcard
    subst hcard
    rw [Finset.coe_empty] at hadm
    exact h0_H hadm

/-- The 5-vertex loopless strongly connected component digraph `G₀` (`0→1→2→0`, `0/1/2/4→3`,
`3→0/4`) used in the split-root product counterexample: `{3}` is a kernel for every coloring, yet
splitting `1` on `0 → 1 → 2` by attaching `2` at `3` and `0` at `4` destroys all kernels. -/
def splitRootCounterComp : Digraph (Fin 5) :=
  Digraph.ofArcSet (({(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3), (4, 3), (3, 0),
    (3, 4)} : Finset (Fin 5 × Fin 5)) : Set (Fin 5 × Fin 5))

/-- Definitional unfolding of `splitRootCounterComp`. -/
theorem splitRootCounterComp_def :
    splitRootCounterComp = Digraph.ofArcSet (({(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3),
      (4, 3), (3, 0), (3, 4)} : Finset (Fin 5 × Fin 5)) : Set (Fin 5 × Fin 5)) := by rfl

/-- Adjacency characterization for `splitRootCounterComp`. -/
@[simp, grind =]
theorem splitRootCounterComp_adj (u v : Fin 5) :
    splitRootCounterComp.Adj u v ↔
      (u, v) ∈ ({(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3), (4, 3), (3, 0),
        (3, 4)} : Finset (Fin 5 × Fin 5)) := by rfl

/-- Decidable adjacency instance for `splitRootCounterComp`. -/
instance instDecidableRelSplitRootCounterCompAdj : DecidableRel splitRootCounterComp.Adj :=
  fun u v ↦ decidable_of_iff' _ (splitRootCounterComp_adj u v)

/-- `splitRootCounterComp` is loopless. -/
theorem isLoopless_splitRootCounterComp : splitRootCounterComp.IsLoopless := by
  intro v hv
  rw [splitRootCounterComp_adj] at hv
  revert v hv
  decide

/-- `splitRootCounterComp` is strongly connected. -/
theorem isStronglyConnected_splitRootCounterComp : splitRootCounterComp.IsStronglyConnected := by
  have hto3 : ∀ u : Fin 5, ReflTransGen splitRootCounterComp.Adj u 3 := by
    intro u
    fin_cases u
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .refl
    · exact .single (by decide)
  have hfrom3 : ∀ v : Fin 5, ReflTransGen splitRootCounterComp.Adj 3 v := by
    have h30 : splitRootCounterComp.Adj 3 0 := by decide
    have h01 : splitRootCounterComp.Adj 0 1 := by decide
    have h12 : splitRootCounterComp.Adj 1 2 := by decide
    intro v
    fin_cases v
    · exact .single h30
    · exact (ReflTransGen.single h30).tail h01
    · exact ((ReflTransGen.single h30).tail h01).tail h12
    · exact .refl
    · exact .single (by decide)
  exact fun u v ↦ (hto3 u).trans (hfrom3 v)

/-- For every edge coloring of `splitRootCounterComp`, `{3}` is a monochromatic kernel, so both
$\kappa_{\mathrm{mono}}$ and $\kappa^{\Delta_C}$ vanish. -/
theorem hKernelSubdivisionNumber_splitRootCounterComp_eq_zero {C : Type*}
    (col : Fin 5 → Fin 5 → C) :
    monochromaticSubdivisionNumber ⟨splitRootCounterComp, col⟩ = 0 ∧
      hKernelSubdivisionNumber (monochromaticColorDigraph C) ⟨splitRootCounterComp, col⟩ = 0 := by
  let Dc : HColoredDigraph (Fin 5) C := ⟨splitRootCounterComp, col⟩
  have hK : HasHKernel (monochromaticColorDigraph C) Dc := by
    refine hasHKernel_iff.mpr ⟨{(3 : Fin 5)}, isHKernel_iff.mpr
      ⟨isHIndependent_iff.mpr fun u v hu hv hne _ ↦ hne (hu.trans hv.symm),
       isHAbsorbent_iff.mpr fun u hu ↦ ?_⟩⟩
    have hadj : Dc.digraph.Adj u 3 := by
      change splitRootCounterComp.Adj u 3
      fin_cases u
      · decide
      · decide
      · decide
      · exact (hu rfl).elim
      · decide
    exact ⟨3, rfl, HReach.of_adj _ hadj⟩
  let Λ₀ : Finset (Fin 5 × Fin 5) := ∅
  have hK_mono : HasHKernel (monochromaticColorDigraph C)
      (subdivideMonochromatic Dc (Λ₀ : Set (Fin 5 × Fin 5))) := by
    obtain ⟨K, hK'⟩ := hasHKernel_iff.mp hK
    let hiso : Dc.digraph.Iso (subdivideMonochromatic Dc (Λ₀ : Set (Fin 5 × Fin 5))).digraph :=
      { toEquiv :=
          { toFun := Sum.inl
            invFun := fun
              | .inl v => v
              | .inr e => (Finset.notMem_empty _ ((Set.mem_inter_iff _ _ _).mp e.2).1).elim
            left_inv := fun _ ↦ rfl
            right_inv := fun
              | .inl _ => rfl
              | .inr e => (Finset.notMem_empty _ ((Set.mem_inter_iff _ _ _).mp e.2).1).elim }
        map_rel_iff' := fun {u v} ↦ by
          change (subdivideMonochromatic Dc (Λ₀ : Set (Fin 5 × Fin 5))).digraph.Adj
              (.inl u) (.inl v) ↔ Dc.digraph.Adj u v
          rw [subdivideMonochromatic_digraph, subdivideArcs_adj_inl_inl]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.notMem_empty _⟩⟩ }
    have hcol : ∀ u v : Fin 5, Dc.digraph.Adj u v →
        (subdivideMonochromatic Dc (Λ₀ : Set (Fin 5 × Fin 5))).color (hiso u) (hiso v) =
          Dc.color u v := fun u v _ ↦
      subdivideMonochromatic_color_inl_inl Dc (Λ₀ : Set (Fin 5 × Fin 5)) u v
    exact hasHKernel_iff.mpr ⟨_, (isHKernel_monochromatic_congr hiso hcol).mpr hK'⟩
  have hle_mono : monochromaticSubdivisionNumber Dc ≤ 0 := by
    rw [monochromaticSubdivisionNumber_def]
    exact Nat.sInf_le ⟨Λ₀, fun _ h ↦ (Finset.notMem_empty _ h).elim, Finset.card_empty, hK_mono⟩
  have hle_H : hKernelSubdivisionNumber (monochromaticColorDigraph C) Dc ≤ 0 := by
    have hadm := admitsHKernelSubdivision_of_subdivideMonochromatic hK_mono
    have hle := hKernelSubdivisionNumber_le_card (H := monochromaticColorDigraph C)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim) hadm
    simpa [Λ₀] using hle
  exact ⟨Nat.eq_zero_of_le_zero hle_mono, Nat.eq_zero_of_le_zero hle_H⟩

private def splitRootCounterV : Fin 1 → Fin 3 := fun _ ↦ 1

private def splitRootCounterAttach (i : Fin 1)
    (e : {w : Fin 3 // (Digraph.orientedPath 3).Adj (splitRootCounterV i) w} ⊕
      {u : Fin 3 // (Digraph.orientedPath 3).Adj u (splitRootCounterV i)}) : Fin 5 :=
  match e with
  | .inl _ => 3
  | .inr _ => 4

private lemma splitRootCounterAttach_injective (i : Fin 1) :
    Function.Injective (splitRootCounterAttach i) := by
  rintro (⟨w₁, hw₁⟩ | ⟨u₁, hu₁⟩) (⟨w₂, hw₂⟩ | ⟨u₂, hu₂⟩) h
  · simp only [Digraph.orientedPath_adj, splitRootCounterV] at hw₁ hw₂
    have : w₁ = w₂ := Fin.ext (by omega)
    subst this; rfl
  · simp [splitRootCounterAttach] at h
  · simp [splitRootCounterAttach] at h
  · simp only [Digraph.orientedPath_adj, splitRootCounterV] at hu₁ hu₂
    have : u₁ = u₂ := Fin.ext (by omega)
    subst this; rfl

private lemma splitRootCounterComp_out_1 {b : Fin 5} (hb : splitRootCounterComp.Adj 1 b) :
    b = 2 ∨ b = 3 := by
  rw [splitRootCounterComp_adj] at hb
  revert b hb
  decide

private lemma splitRootCounterComp_out_0 {b : Fin 5} (hb : splitRootCounterComp.Adj 0 b) :
    b = 1 ∨ b = 3 := by
  rw [splitRootCounterComp_adj] at hb
  revert b hb
  decide

private lemma splitRootCounterComp_out_2 {b : Fin 5} (hb : splitRootCounterComp.Adj 2 b) :
    b = 0 ∨ b = 3 := by
  rw [splitRootCounterComp_adj] at hb
  revert b hb
  decide

private lemma not_hasKernel_splitRootCounterDigraph :
    ¬ HasKernel (splitRootDigraph (Digraph.orientedPath 3) splitRootCounterV
      (fun _ ↦ splitRootCounterComp) splitRootCounterAttach) := by
  set P := splitRootDigraph (Digraph.orientedPath 3) splitRootCounterV
    (fun _ ↦ splitRootCounterComp) splitRootCounterAttach
  rw [hasKernel_iff]
  rintro ⟨K, hK⟩
  obtain ⟨hind, habs'⟩ := P.isKernelSet_iff_sdiff.mp hK
  have hind' := P.isIndepSet_iff.mp hind
  let sinkV : SplitRootVertex (Fin 3) (fun _ : Fin 1 ↦ Fin 5) splitRootCounterV :=
    .inl ⟨2, fun _ h ↦ by simp [splitRootCounterV] at h⟩
  have hsink : sinkV ∈ {v | P.IsSink v} := by
    rw [Set.mem_ofPred_eq, P.isSink_iff]
    rintro (w | ⟨j, b⟩) hadj
    · change (Digraph.orientedPath 3).Adj 2 w.1 at hadj
      rw [Digraph.orientedPath_adj] at hadj
      omega
    · obtain ⟨hadj', _⟩ := hadj
      change (Digraph.orientedPath 3).Adj 2 1 at hadj'
      rw [Digraph.orientedPath_adj] at hadj'
      omega
  have hsinkK : sinkV ∈ K := hK.isSink_mem hsink
  let x3 : SplitRootVertex (Fin 3) (fun _ : Fin 1 ↦ Fin 5) splitRootCounterV := .inr ⟨0, 3⟩
  have hx3_sink : P.Adj x3 sinkV := ⟨(Digraph.orientedPath_adj 3 1 2).mpr rfl, rfl⟩
  have hx3K : x3 ∉ K := fun hx3 ↦ hind' hx3 hsinkK hx3_sink
  have hP_inl : ∀ (a : Fin 5) (w : {w : Fin 3 // ∀ i, splitRootCounterV i ≠ w}),
      P.Adj (.inr ⟨0, a⟩) (.inl w) → a = 3 := by
    intro a w ⟨_, ha⟩
    exact ha.symm
  have hP_inr : ∀ a b : Fin 5,
      P.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) → splitRootCounterComp.Adj a b := by
    intro a b hadj
    rcases hadj with ⟨_, hab⟩ | ⟨hloop, _⟩
    · exact hab
    · rw [Digraph.orientedPath_adj] at hloop
      omega
  have hstep_out : ∀ {a : Fin 5} (y : SplitRootVertex (Fin 3) (fun _ ↦ Fin 5) splitRootCounterV),
      a ≠ 3 → P.Adj (.inr ⟨0, a⟩) y →
      y = x3 ∨ ∃ b : Fin 5, splitRootCounterComp.Adj a b ∧ y = .inr ⟨0, b⟩ := by
    intro a y ha3 hadj
    rcases y with w | ⟨j, b⟩
    · exact (ha3 (hP_inl a w hadj)).elim
    · have hj : j = 0 := Fin.ext (by omega)
      subst hj
      exact Or.inr ⟨b, hP_inr a b hadj, rfl⟩
  let c0 : SplitRootVertex (Fin 3) (fun _ : Fin 1 ↦ Fin 5) splitRootCounterV := .inr ⟨0, 0⟩
  let c1 : SplitRootVertex (Fin 3) (fun _ : Fin 1 ↦ Fin 5) splitRootCounterV := .inr ⟨0, 1⟩
  let c2 : SplitRootVertex (Fin 3) (fun _ : Fin 1 ↦ Fin 5) splitRootCounterV := .inr ⟨0, 2⟩
  have h01 : P.Adj c0 c1 := Or.inl ⟨rfl, by simp⟩
  have h12 : P.Adj c1 c2 := Or.inl ⟨rfl, by simp⟩
  have h20 : P.Adj c2 c0 := Or.inl ⟨rfl, by simp⟩
  by_cases hc0 : c0 ∈ K
  · have hc1 : c1 ∉ K := fun h ↦ hind' hc0 h h01
    obtain ⟨y, hyK, hy⟩ := habs' _ hc1
    rcases hstep_out y (by decide) hy with rfl | ⟨b, hb, rfl⟩
    · exact hx3K hyK
    · rcases splitRootCounterComp_out_1 hb with rfl | rfl
      · exact hind' hyK hc0 h20
      · exact hx3K hyK
  · obtain ⟨y, hyK, hy⟩ := habs' _ hc0
    rcases hstep_out y (by decide) hy with rfl | ⟨b, hb, rfl⟩
    · exact hx3K hyK
    · rcases splitRootCounterComp_out_0 hb with rfl | rfl
      · have hc2 : c2 ∉ K := fun h ↦ hind' hyK h h12
        obtain ⟨z, hzK, hz⟩ := habs' _ hc2
        rcases hstep_out z (by decide) hz with rfl | ⟨d, hd, rfl⟩
        · exact hx3K hzK
        · rcases splitRootCounterComp_out_2 hd with rfl | rfl
          · exact hc0 hzK
          · exact hx3K hzK
      · exact hx3K hyK

private abbrev splitRootCounterVProd :=
  SplitRootVertex (Fin 3) (fun _ : Fin 1 ↦ Fin 5) splitRootCounterV

private def splitRootCounterProd : Digraph splitRootCounterVProd :=
  splitRootDigraph (Digraph.orientedPath 3) splitRootCounterV
    (fun _ ↦ splitRootCounterComp) splitRootCounterAttach

private def splitRootCounterDc :
    HColoredDigraph splitRootCounterVProd (splitRootCounterVProd × splitRootCounterVProd) :=
  ⟨splitRootCounterProd, fun x y ↦ (x, y)⟩

private lemma splitRootCounter_isRootedTree : (Digraph.orientedPath 3).IsRootedTree :=
  Digraph.isRootedTree_orientedPath (by omega)

private lemma splitRootCounterProd_isLoopless : splitRootCounterProd.IsLoopless :=
  isLoopless_splitRootDigraph
    splitRootCounter_isRootedTree.isRootedForest.isOrientedForest.isLoopless
    splitRootCounterV (fun _ ↦ isLoopless_splitRootCounterComp) splitRootCounterAttach

private lemma splitRootCounterDc_one_le :
    1 ≤ monochromaticSubdivisionNumber splitRootCounterDc ∧
      1 ≤ hKernelSubdivisionNumber
        (monochromaticColorDigraph (splitRootCounterVProd × splitRootCounterVProd))
        splitRootCounterDc := by
  have hhet : IsHeterochromatic splitRootCounterDc :=
    isHeterochromatic_iff.mpr fun _ _ _ _ _ _ heq ↦ Prod.mk.inj heq
  have hnoK : ¬ HasHKernel (monochromaticColorDigraph _) splitRootCounterDc := by
    rw [hasHKernel_monochromatic_iff_hasKernel_of_isProperlyColored
      (hhet.isProperlyColored splitRootCounterProd_isLoopless)]
    exact not_hasKernel_splitRootCounterDigraph
  exact one_le_subdivisionNumbers_of_not_hasHKernel hnoK

/-- Standing-hypothesis non-vacuity witness for finite loopless split-root products of a rooted
oriented tree with strongly connected loopless components. -/
theorem nonempty_splitRootProduct_rootedTree_witness :
    ∃ (m : ℕ) (VJ V VC : Type) (VG : Fin m → Type)
      (_ : Finite VJ) (_ : Nonempty VJ) (_ : Finite V) (_ : Nonempty V) (_ : Finite VC)
      (_ : ∀ i, Finite (VG i)) (_ : ∀ i, Nonempty (VG i))
      (T : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
      (attach : ∀ i : Fin m,
        ({w : VJ // T.Adj (v i) w} ⊕ {u : VJ // T.Adj u (v i)}) → VG i)
      (Dc : HColoredDigraph V VC),
      1 ≤ m ∧ Function.Injective v ∧ (∀ i, Function.Injective (attach i)) ∧
      T.IsRootedTree ∧ T.IsOrientedTree ∧ Dc.digraph.IsLoopless ∧
      (∀ i, (G i).IsLoopless ∧ (G i).IsStronglyConnected) ∧
      Nonempty (Dc.digraph.Iso (splitRootDigraph T v G attach)) :=
  ⟨1, Fin 3, _, _, fun _ ↦ Fin 5, inferInstance, inferInstance, inferInstance,
    ⟨.inr ⟨0, 0⟩⟩, inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    Digraph.orientedPath 3, splitRootCounterV, fun _ ↦ splitRootCounterComp,
    splitRootCounterAttach, splitRootCounterDc, le_rfl, fun _ _ _ ↦ Fin.ext (by omega),
    splitRootCounterAttach_injective, splitRootCounter_isRootedTree,
    splitRootCounter_isRootedTree.isOrientedTree, splitRootCounterProd_isLoopless,
    fun _ ↦ ⟨isLoopless_splitRootCounterComp, isStronglyConnected_splitRootCounterComp⟩,
    ⟨Equiv.refl _, fun {_ _} ↦ .rfl⟩⟩

/-- **Case-2 refutation of Theorem (`main.tex:1381–1384`)**: $\kappa^{\Delta_C}(D)$ of a
split-root product of a rooted oriented tree with strongly connected loopless components need not
be bounded by $\sum_{i=1}^m \kappa^{\Delta_C}(G_i)$. -/
theorem not_forall_splitRootProduct_hKernelSubdivisionNumber_le_sum :
    ¬ ∀ (m : ℕ) (VJ V VC : Type) [Finite VJ] [Nonempty VJ] [Finite V] [Nonempty V] [Finite VC]
        (VG : Fin m → Type) [∀ i, Finite (VG i)] [∀ i, Nonempty (VG i)]
        (T : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
        (attach : ∀ i : Fin m,
          ({w : VJ // T.Adj (v i) w} ⊕ {u : VJ // T.Adj u (v i)}) → VG i)
        (Dc : HColoredDigraph V VC) (e : Dc.digraph.Iso (splitRootDigraph T v G attach)),
        1 ≤ m → Function.Injective v → (∀ i, Function.Injective (attach i)) →
        T.IsRootedTree → T.IsOrientedTree → Dc.digraph.IsLoopless →
        (∀ i, (G i).IsLoopless ∧ (G i).IsStronglyConnected) →
        hKernelSubdivisionNumber (monochromaticColorDigraph VC) Dc ≤
          ∑ i : Fin m, hKernelSubdivisionNumber (monochromaticColorDigraph VC)
            ⟨G i, fun a b ↦ Dc.color (e.symm (.inr ⟨i, a⟩)) (e.symm (.inr ⟨i, b⟩))⟩ := by
  intro hall
  let e : splitRootCounterProd.Iso splitRootCounterProd := ⟨Equiv.refl _, fun {_ _} ↦ .rfl⟩
  have hge := splitRootCounterDc_one_le.2
  have hle := hall 1 (Fin 3) _ _ (fun _ ↦ Fin 5) (Digraph.orientedPath 3) splitRootCounterV
    (fun _ ↦ splitRootCounterComp) splitRootCounterAttach splitRootCounterDc e
    le_rfl (fun _ _ _ ↦ Fin.ext (by omega)) splitRootCounterAttach_injective
    splitRootCounter_isRootedTree splitRootCounter_isRootedTree.isOrientedTree
    splitRootCounterProd_isLoopless
    (fun _ ↦ ⟨isLoopless_splitRootCounterComp, isStronglyConnected_splitRootCounterComp⟩)
  have hzero := hle.trans_eq
    (Finset.sum_eq_zero fun i _ ↦ (hKernelSubdivisionNumber_splitRootCounterComp_eq_zero _).2)
  omega

/-- **Case-2 refutation of Theorem (`main.tex:1381–1384`) for $\kappa_{\mathrm{mono}}$**:
$\kappa_{\mathrm{mono}}(D)$ of a split-root product of a rooted oriented tree with strongly
connected loopless components need not be bounded by $\sum_{i=1}^m \kappa_{\mathrm{mono}}(G_i)$. -/
theorem not_forall_splitRootProduct_monochromaticSubdivisionNumber_le_sum :
    ¬ ∀ (m : ℕ) (VJ V VC : Type) [Finite VJ] [Nonempty VJ] [Finite V] [Nonempty V] [Finite VC]
        (VG : Fin m → Type) [∀ i, Finite (VG i)] [∀ i, Nonempty (VG i)]
        (T : Digraph VJ) (v : Fin m → VJ) (G : ∀ i : Fin m, Digraph (VG i))
        (attach : ∀ i : Fin m,
          ({w : VJ // T.Adj (v i) w} ⊕ {u : VJ // T.Adj u (v i)}) → VG i)
        (Dc : HColoredDigraph V VC) (e : Dc.digraph.Iso (splitRootDigraph T v G attach)),
        1 ≤ m → Function.Injective v → (∀ i, Function.Injective (attach i)) →
        T.IsRootedTree → T.IsOrientedTree → Dc.digraph.IsLoopless →
        (∀ i, (G i).IsLoopless ∧ (G i).IsStronglyConnected) →
        monochromaticSubdivisionNumber Dc ≤
          ∑ i : Fin m, monochromaticSubdivisionNumber
            ⟨G i, fun a b ↦ Dc.color (e.symm (.inr ⟨i, a⟩)) (e.symm (.inr ⟨i, b⟩))⟩ := by
  intro hall
  let e : splitRootCounterProd.Iso splitRootCounterProd := ⟨Equiv.refl _, fun {_ _} ↦ .rfl⟩
  have hge := splitRootCounterDc_one_le.1
  have hle := hall 1 (Fin 3) _ _ (fun _ ↦ Fin 5) (Digraph.orientedPath 3) splitRootCounterV
    (fun _ ↦ splitRootCounterComp) splitRootCounterAttach splitRootCounterDc e
    le_rfl (fun _ _ _ ↦ Fin.ext (by omega)) splitRootCounterAttach_injective
    splitRootCounter_isRootedTree splitRootCounter_isRootedTree.isOrientedTree
    splitRootCounterProd_isLoopless
    (fun _ ↦ ⟨isLoopless_splitRootCounterComp, isStronglyConnected_splitRootCounterComp⟩)
  have hzero := hle.trans_eq
    (Finset.sum_eq_zero fun i _ ↦ (hKernelSubdivisionNumber_splitRootCounterComp_eq_zero _).1)
  omega

end SplitRootCounterexample

/-! ### Section 4: Unconditional Cycle–Theta Corollary (1395–1397) -/

section SplitRootCycleTheta

/-- **General acyclic split-root product bound** when every component admits a single feedback arc:
proved directly without relying on the refuted general split-root theorem. -/
theorem hKernelSubdivisionNumber_le_of_splitRootProduct_isAcyclic {V C : Type*} [Finite V]
    {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    {Dc : HColoredDigraph V C} {T : Digraph VJ} {G : ∀ i : Fin m, Digraph (VG i)}
    (hT : T.IsAcyclic) (hprod : IsSplitRootProduct Dc.digraph T G)
    (hcomp : ∀ i : Fin m,
      ∃ b a : VG i, (G i).Adj b a ∧ (G i \ Digraph.ofArcSet {(b, a)}).IsAcyclic) :
    monochromaticSubdivisionNumber Dc ≤ m ∧
      hKernelSubdivisionNumber (monochromaticColorDigraph C) Dc ≤ m := by
  classical
  obtain ⟨v, attach, _, _, ⟨e⟩⟩ := hprod
  choose b a hba hacyc_i using hcomp
  let Λ : Finset (V × V) :=
    Finset.univ.image fun i : Fin m ↦ (e.symm (.inr ⟨i, b i⟩), e.symm (.inr ⟨i, a i⟩))
  have hΛ : ∀ arc ∈ Λ, Dc.digraph.Adj arc.1 arc.2 := by
    intro arc harc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp harc
    exact e.symm.map_rel_iff.mpr (Or.inl ⟨rfl, hba i⟩)
  let Λ_G : ∀ i : Fin m, Set (VG i × VG i) := fun i ↦ {(b i, a i)}
  have hacyc_prod := isAcyclic_splitRootDigraph_sdiff hT v attach (Λ_G := Λ_G) hacyc_i
  let φ : (Dc.digraph \ Digraph.ofArcSet (Λ : Set (V × V))).Hom
      (splitRootDigraph T v G attach \ Digraph.ofArcSet (liftSplitRootArcs Λ_G)) :=
    { toFun := e
      map_rel' := fun {x y} ⟨hxy, hnot⟩ ↦ by
        refine ⟨e.map_rel_iff.mpr hxy, fun hmem ↦ ?_⟩
        rw [Digraph.ofArcSet_adj, mem_liftSplitRootArcs_iff] at hmem
        obtain ⟨i, u, w, huw, hx, hy⟩ := hmem
        rcases Set.mem_singleton_iff.mp huw with hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hx' : x = e.symm (.inr ⟨i, b i⟩) := e.injective (hx.trans (e.apply_symm_apply _).symm)
        have hy' : y = e.symm (.inr ⟨i, a i⟩) := e.injective (hy.trans (e.apply_symm_apply _).symm)
        exact hnot ((Digraph.ofArcSet_adj _ _ _).mpr (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext hx'.symm hy'.symm⟩))) }
  have hacyc_D := Digraph.Hom.isAcyclic_of_codomain φ hacyc_prod
  obtain ⟨hm, hH⟩ := hKernelSubdivisionNumber_le_card_of_isAcyclic_sdiff hΛ hacyc_D
  have hcard : Λ.card ≤ m := (Finset.card_image_le).trans_eq (Fintype.card_fin m)
  exact ⟨hm.trans hcard, hH.trans hcard⟩

/-- **Unconditional Corollary (`main.tex:1395–1397`)**: every finite colored split-root product of
an oriented tree `T` with `m` components that are directed cycles or theta-type digraphs satisfies
$\kappa_{\mathrm{mono}}(D) \le m$ and $\kappa^{\Delta_C}(D) \le m$. -/
theorem hKernelSubdivisionNumber_le_of_splitRootProduct_isDirectedCycle_or_isThetaDigraph
    {V C : Type*} [Finite V] {m : ℕ} {VJ : Type*} {VG : Fin m → Type*}
    {Dc : HColoredDigraph V C} {T : Digraph VJ} {G : ∀ i : Fin m, Digraph (VG i)}
    (hT : T.IsOrientedTree) (hprod : IsSplitRootProduct Dc.digraph T G)
    (hcomp : ∀ i : Fin m, IsDirectedCycleGraph (G i) ∨ IsThetaDigraph (G i)) :
    monochromaticSubdivisionNumber Dc ≤ m ∧
      hKernelSubdivisionNumber (monochromaticColorDigraph C) Dc ≤ m :=
  hKernelSubdivisionNumber_le_of_splitRootProduct_isAcyclic hT.isAcyclic hprod fun i ↦
    (hcomp i).elim exists_isAcyclic_sdiff_singleton_of_isDirectedCycleGraph
      exists_isAcyclic_sdiff_singleton_of_isThetaDigraph

end SplitRootCycleTheta

end Papers.arxiv_2312_16651
