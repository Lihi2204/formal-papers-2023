module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hriday G, Pranav Saikiran Sista, Apurba
   Das, "Efficient Batch Dynamic Graphlet Counting", arXiv:2308.14493,
   https://arxiv.org/abs/2308.14493. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Connected 4-Node Graphlets, Classification, and Diameter Bounds

This module formalizes the connected 4-node graphlet types and foundational graphlet counting
properties from Section 3 (`Problem Definition`, Figure 1, `main.tex:138-161`) and Section 4.2
(`main.tex:217`) of Hriday G, Pranav Saikiran Sista, and Apurba Das,
*"Efficient Batch Dynamic Graphlet Counting"* (`arXiv:2308.14493`).

## Main definitions

- `Papers.arxiv_2308_14493.tailedTriangleGraph`: the tailed triangle (paw) graph on `Fin 4`.
- `Papers.arxiv_2308_14493.Graphlet4`: the six connected 4-node graphlets (`path3`, `star3`,
  `cycle4`, `tailedTriangle`, `diamond`, `clique4`) matching Figure 1 ($g_1^4, \dots, g_6^4$).
- `Papers.arxiv_2308_14493.Graphlet4.toSimpleGraph`: canonical realization of each 4-node
  graphlet as a `SimpleGraph (Fin 4)` reusing Mathlib's `pathGraph 4`, `starGraph 0`,
  `cycleGraph 4`, `⊤`, and PaperLib's `diamondGraph`.
- `Papers.arxiv_2308_14493.inducedCopyCount`: unlabeled induced-subgraph copy count of a
  pattern graph `H` in a host graph `G`.
- `Papers.arxiv_2308_14493.graphlet4Freq`: global 4-node induced graphlet frequency vector
  $\mathcal{F}_4^G$.

## Main results

- `Papers.arxiv_2308_14493.Graphlet4.connected`: all six graphlets are connected.
- `Papers.arxiv_2308_14493.Graphlet4.not_iso_of_ne`: the six graphlets are pairwise
  non-isomorphic.
- `Papers.arxiv_2308_14493.existsUnique_graphlet4_iso`: every connected simple graph on 4
  vertices is isomorphic to a unique `Graphlet4`.
- `Papers.arxiv_2308_14493.edist_le_card_sub_one` and
  `Papers.arxiv_2308_14493.Graphlet4.dist_le_three`: diameter bound $k - 1$ for connected
  $k$-vertex graphs, specialized to $\le 3$ for size-4 graphlets, with
  `Graphlet4.path3_dist_zero_three` showing diameter 3 is attained by the 3-path.
- `Papers.arxiv_2308_14493.inducedCopyCount_subgraph_coe_eq_spanningCoe`: counting connected
  induced graphlets of size $\ge 2$ in a subgraph `H.coe` equals counting them in `H.spanningCoe`.
-/

public section

namespace Papers.arxiv_2308_14493

open SimpleGraph

/-! ### 1. The Six Connected 4-Node Graphlets (Figure 1) -/

/-- The tailed triangle (paw) graph on `Fin 4`: triangle `{0, 1, 2}` plus pendant edge `{2, 3}`
($g_4^4$ in Figure 1, `main.tex:159`). -/
@[expose]
def tailedTriangleGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency for `tailedTriangleGraph`. -/
instance instDecidableRelTailedTriangleGraphAdj : DecidableRel tailedTriangleGraph.Adj := by
  intro u v
  unfold tailedTriangleGraph
  infer_instance

/-- Adjacency characterization for `tailedTriangleGraph`. -/
theorem tailedTriangleGraph_adj {u v : Fin 4} :
    tailedTriangleGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) :=
  Iff.rfl

/-- The six connected 4-node induced graphlet types from Figure 1 (`main.tex:159`):
3-path ($g_1^4$), 3-star ($g_2^4$), 4-cycle ($g_3^4$), tailed triangle ($g_4^4$),
diamond ($g_5^4$), and 4-clique ($g_6^4$). -/
inductive Graphlet4 : Type
  /-- 3-path $P_4$ ($g_1^4$, 3 edges). -/
  | path3
  /-- 3-star $K_{1,3}$ ($g_2^4$, 3 edges). -/
  | star3
  /-- 4-cycle $C_4$ ($g_3^4$, 4 edges). -/
  | cycle4
  /-- Tailed triangle / paw graph ($g_4^4$, 4 edges). -/
  | tailedTriangle
  /-- Diamond $K_4 - e$ ($g_5^4$, 5 edges). -/
  | diamond
  /-- 4-clique $K_4$ ($g_6^4$, 6 edges). -/
  | clique4
  deriving DecidableEq

/-- `Fintype` instance for the six connected 4-node graphlet types. -/
instance Graphlet4.instFintype : Fintype Graphlet4 where
  elems := {.path3, .star3, .cycle4, .tailedTriangle, .diamond, .clique4}
  complete := fun g ↦ by cases g <;> decide

/-- Canonical realization of each `Graphlet4` as a `SimpleGraph (Fin 4)` using canonical Mathlib
and PaperLib graph definitions. -/
@[expose]
def Graphlet4.toSimpleGraph : Graphlet4 → SimpleGraph (Fin 4)
  | .path3 => SimpleGraph.pathGraph 4
  | .star3 => SimpleGraph.starGraph (0 : Fin 4)
  | .cycle4 => SimpleGraph.cycleGraph 4
  | .tailedTriangle => tailedTriangleGraph
  | .diamond => SimpleGraph.diamondGraph
  | .clique4 => (⊤ : SimpleGraph (Fin 4))

/-- Decidable adjacency for the canonical realization of every `Graphlet4`. -/
instance Graphlet4.instDecidableRelToSimpleGraphAdj (g : Graphlet4) :
    DecidableRel g.toSimpleGraph.Adj := by
  cases g with
  | path3 =>
    intro u v
    exact decidable_of_iff (u.val + 1 = v.val ∨ v.val + 1 = u.val) SimpleGraph.pathGraph_adj.symm
  | star3 =>
    intro u v
    exact decidable_of_iff (u ≠ v ∧ (u = 0 ∨ v = 0)) SimpleGraph.starGraph_adj.symm
  | cycle4 =>
    intro u v
    exact decidable_of_iff (u - v = 1 ∨ v - u = 1) (SimpleGraph.cycleGraph_adj (n := 2)).symm
  | tailedTriangle =>
    exact instDecidableRelTailedTriangleGraphAdj
  | diamond =>
    exact SimpleGraph.instDecidableRelDiamondGraph
  | clique4 =>
    intro u v
    exact inferInstanceAs (Decidable (u ≠ v))

@[simp]
theorem Graphlet4.toSimpleGraph_path3 :
    Graphlet4.path3.toSimpleGraph = SimpleGraph.pathGraph 4 := rfl

@[simp]
theorem Graphlet4.toSimpleGraph_star3 :
    Graphlet4.star3.toSimpleGraph = SimpleGraph.starGraph (0 : Fin 4) := rfl

@[simp]
theorem Graphlet4.toSimpleGraph_cycle4 :
    Graphlet4.cycle4.toSimpleGraph = SimpleGraph.cycleGraph 4 := rfl

@[simp]
theorem Graphlet4.toSimpleGraph_tailedTriangle :
    Graphlet4.tailedTriangle.toSimpleGraph = tailedTriangleGraph := rfl

@[simp]
theorem Graphlet4.toSimpleGraph_diamond :
    Graphlet4.diamond.toSimpleGraph = SimpleGraph.diamondGraph := rfl

@[simp]
theorem Graphlet4.toSimpleGraph_clique4 :
    Graphlet4.clique4.toSimpleGraph = (⊤ : SimpleGraph (Fin 4)) := rfl

/-- Exact edge counts of the six 4-node graphlets. -/
theorem Graphlet4.card_edgeFinset : ∀ g : Graphlet4,
    g.toSimpleGraph.edgeFinset.card = match g with
      | .path3 => 3
      | .star3 => 3
      | .cycle4 => 4
      | .tailedTriangle => 4
      | .diamond => 5
      | .clique4 => 6 := by
  intro g
  cases g <;> decide

/-- Exact maximum degrees of the six 4-node graphlets. -/
theorem Graphlet4.maxDegree : ∀ g : Graphlet4,
    g.toSimpleGraph.maxDegree = match g with
      | .path3 => 2
      | .star3 => 3
      | .cycle4 => 2
      | .tailedTriangle => 3
      | .diamond => 3
      | .clique4 => 3 := by
  intro g
  cases g <;> decide

private lemma reachable_zero_of_adj_chain {G : SimpleGraph (Fin 4)}
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) (h23 : G.Adj 2 3) : G.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hr : ∀ x : Fin 4, G.Reachable 0 x := by
    intro x
    fin_cases x
    · exact .rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact (hr u).symm.trans (hr v)

/-- Every one of the six 4-node graphlets is connected. -/
theorem Graphlet4.connected (g : Graphlet4) : g.toSimpleGraph.Connected := by
  cases g with
  | path3 =>
    exact reachable_zero_of_adj_chain (by decide) (by decide) (by decide)
  | star3 =>
    refine ⟨fun u v ↦ ?_⟩
    have hr : ∀ x : Fin 4, (SimpleGraph.starGraph (0 : Fin 4)).Reachable 0 x := by
      intro x
      fin_cases x
      · exact .rfl
      · exact (SimpleGraph.starGraph_center_adj (by decide)).reachable
      · exact (SimpleGraph.starGraph_center_adj (by decide)).reachable
      · exact (SimpleGraph.starGraph_center_adj (by decide)).reachable
    exact (hr u).symm.trans (hr v)
  | cycle4 =>
    exact reachable_zero_of_adj_chain (by decide) (by decide) (by decide)
  | tailedTriangle =>
    exact reachable_zero_of_adj_chain (by decide) (by decide) (by decide)
  | diamond =>
    exact reachable_zero_of_adj_chain (by decide) (by decide) (by decide)
  | clique4 =>
    exact reachable_zero_of_adj_chain (by decide) (by decide) (by decide)

/-- The six 4-node graphlets are pairwise non-isomorphic. -/
theorem Graphlet4.not_iso_of_ne {g₁ g₂ : Graphlet4} (h : g₁ ≠ g₂) :
    IsEmpty (g₁.toSimpleGraph ≃g g₂.toSimpleGraph) := by
  refine ⟨fun e ↦ ?_⟩
  have he := e.card_edgeFinset_eq
  have hd := e.maxDegree_eq
  rw [g₁.card_edgeFinset, g₂.card_edgeFinset] at he
  rw [g₁.maxDegree, g₂.maxDegree] at hd
  cases g₁ <;> cases g₂ <;> simp only at he hd <;> first | exact h rfl | omega

/-! ### 2. Complete Classification of Connected 4-Vertex Simple Graphs -/

private def fin4FromBits (c01 c02 c03 c12 c13 c23 : Bool) : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1 ∧ c01) ∨ (u = 1 ∧ v = 0 ∧ c01) ∨
    (u = 0 ∧ v = 2 ∧ c02) ∨ (u = 2 ∧ v = 0 ∧ c02) ∨
    (u = 0 ∧ v = 3 ∧ c03) ∨ (u = 3 ∧ v = 0 ∧ c03) ∨
    (u = 1 ∧ v = 2 ∧ c12) ∨ (u = 2 ∧ v = 1 ∧ c12) ∨
    (u = 1 ∧ v = 3 ∧ c13) ∨ (u = 3 ∧ v = 1 ∧ c13) ∨
    (u = 2 ∧ v = 3 ∧ c23) ∨ (u = 3 ∧ v = 2 ∧ c23)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private instance instDecidableRelFin4FromBits (c01 c02 c03 c12 c13 c23 : Bool) :
    DecidableRel (fin4FromBits c01 c02 c03 c12 c13 c23).Adj := by
  intro u v
  unfold fin4FromBits
  infer_instance

private def fin4Perms : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

private def applyTuple4 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2

private def isPermTuple4 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  t.1 != t.2.1 && t.1 != t.2.2.1 && t.1 != t.2.2.2 &&
  t.2.1 != t.2.2.1 && t.2.1 != t.2.2.2 && t.2.2.1 != t.2.2.2

private lemma applyTuple4_bijective_of_isPerm {t : Fin 4 × Fin 4 × Fin 4 × Fin 4}
    (ht : isPermTuple4 t = true) : Function.Bijective (applyTuple4 t) := by
  refine Finite.injective_iff_bijective.mp fun u v huv ↦ ?_
  simp only [isPermTuple4, Bool.and_eq_true, bne_iff_ne] at ht
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩ := ht
  fin_cases u <;> fin_cases v <;> simp only [applyTuple4] at huv <;> first
    | rfl | exact absurd huv h01 | exact absurd huv h02 | exact absurd huv h03
    | exact absurd huv h12 | exact absurd huv h13 | exact absurd huv h23
    | exact absurd huv.symm h01 | exact absurd huv.symm h02 | exact absurd huv.symm h03
    | exact absurd huv.symm h12 | exact absurd huv.symm h13 | exact absurd huv.symm h23

private def checkGraphletIso (g : Graphlet4) (t : Fin 4 × Fin 4 × Fin 4 × Fin 4)
    (c01 c02 c03 c12 c13 c23 : Bool) : Bool :=
  let G := fin4FromBits c01 c02 c03 c12 c13 c23
  isPermTuple4 t &&
    (List.finRange 4).all fun u ↦
      (List.finRange 4).all fun v ↦
        decide (g.toSimpleGraph.Adj u v) == decide (G.Adj (applyTuple4 t u) (applyTuple4 t v))

private def fin4AllGraphlets : List Graphlet4 :=
  [.path3, .star3, .cycle4, .tailedTriangle, .diamond, .clique4]

private def findFin4Iso (c01 c02 c03 c12 c13 c23 : Bool) :
    Option (Graphlet4 × (Fin 4 × Fin 4 × Fin 4 × Fin 4)) :=
  fin4AllGraphlets.findSome? fun g ↦
    fin4Perms.findSome? fun t ↦
      if checkGraphletIso g t c01 c02 c03 c12 c13 c23 then some (g, t) else none

private def isConnectedBits (c01 c02 c03 c12 c13 c23 : Bool) : Bool :=
  let G := fin4FromBits c01 c02 c03 c12 c13 c23
  (List.finRange 4).all fun x ↦
    decide (x = 0) || decide (G.Adj 0 x) ||
      (List.finRange 4).any (fun y ↦ decide (G.Adj 0 y) && decide (G.Adj y x)) ||
      (List.finRange 4).any (fun y ↦
        (List.finRange 4).any fun z ↦
          decide (G.Adj 0 y) && decide (G.Adj y z) && decide (G.Adj z x))

private lemma findFin4Iso_sound :
    ∀ c01 c02 c03 c12 c13 c23 : Bool,
      isConnectedBits c01 c02 c03 c12 c13 c23 = true →
      (match findFin4Iso c01 c02 c03 c12 c13 c23 with
      | some (g, t) => checkGraphletIso g t c01 c02 c03 c12 c13 c23
      | none => false) = true := by
  decide

private lemma connected_fin4_exists_iso (H : SimpleGraph (Fin 4))
    (hconn : H.Connected) : ∃ g : Graphlet4, Nonempty (g.toSimpleGraph ≃g H) := by
  classical
  let b01 : Bool := decide (H.Adj 0 1)
  let b02 : Bool := decide (H.Adj 0 2)
  let b03 : Bool := decide (H.Adj 0 3)
  let b12 : Bool := decide (H.Adj 1 2)
  let b13 : Bool := decide (H.Adj 1 3)
  let b23 : Bool := decide (H.Adj 2 3)
  have hEq : H = fin4FromBits b01 b02 b03 b12 b13 b23 := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [fin4FromBits, b01, b02, b03, b12, b13, b23,
        H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 2 1,
        H.adj_comm 3 0, H.adj_comm 3 1, H.adj_comm 3 2]
  rw [hEq] at hconn ⊢
  have hreach : isConnectedBits b01 b02 b03 b12 b13 b23 = true := by
    simp only [isConnectedBits, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro x
    obtain ⟨p⟩ := hconn 0 x
    have hp := p.toPath
    have hlen : (hp : (fin4FromBits b01 b02 b03 b12 b13 b23).Walk 0 x).length ≤ 3 := by
      have := hp.property.length_lt
      simp only [Fintype.card_fin] at this
      omega
    generalize hq : (hp : (fin4FromBits b01 b02 b03 b12 b13 b23).Walk 0 x) = q at hlen
    cases q with
    | nil => left; left; left; rfl
    | cons h1 q1 =>
      cases q1 with
      | nil => left; left; right; exact h1
      | cons h2 q2 =>
        cases q2 with
        | nil => left; right; exact ⟨_, trivial, h1, h2⟩
        | cons h3 q3 =>
          cases q3 with
          | nil => right; exact ⟨_, trivial, _, trivial, ⟨h1, h2⟩, h3⟩
          | cons _ _ =>
            simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
  have hsound := findFin4Iso_sound b01 b02 b03 b12 b13 b23 hreach
  cases hres : findFin4Iso b01 b02 b03 b12 b13 b23 with
  | none =>
    rw [hres] at hsound
    exact (Bool.false_ne_true hsound).elim
  | some gt =>
    rcases gt with ⟨g, t⟩
    rw [hres] at hsound
    simp only [checkGraphletIso, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies, beq_iff_eq, decide_eq_decide] at hsound
    exact ⟨g, ⟨{ toEquiv := Equiv.ofBijective (applyTuple4 t)
                   (applyTuple4_bijective_of_isPerm hsound.1)
                 map_rel_iff' := fun {u v} ↦ (hsound.2 u v).symm }⟩⟩

/-- **Complete 4-node graphlet classification** (Figure 1, `main.tex:159`): every connected simple
graph on 4 vertices is isomorphic to a unique member of `Graphlet4`. -/
theorem existsUnique_graphlet4_iso {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hcard : Fintype.card W = 4) (hconn : H.Connected) :
    ∃! g : Graphlet4, Nonempty (g.toSimpleGraph ≃g H) := by
  classical
  have eW : Fin 4 ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  let H' : SimpleGraph (Fin 4) := H.comap eW
  have isoH : H' ≃g H :=
    { toEquiv := eW
      map_rel_iff' := Iff.rfl }
  have hconn' : H'.Connected := isoH.connected_iff.mpr hconn
  obtain ⟨g, ⟨eg⟩⟩ := connected_fin4_exists_iso H' hconn'
  refine ⟨g, ⟨eg.trans isoH⟩, fun g' ⟨eg'⟩ ↦ ?_⟩
  by_contra hne
  exact (Graphlet4.not_iso_of_ne hne).false (eg'.trans (eg.trans isoH).symm)

/-! ### 3. Diameter Bounds for Connected Graphlets (`main.tex:217`) -/

/-- In any connected simple graph on a finite vertex type `W`, every pair of vertices has extended
distance at most `Fintype.card W - 1`. -/
theorem edist_le_card_sub_one {W : Type*} [Fintype W] {H : SimpleGraph W} (hconn : H.Connected)
    (u v : W) : H.edist u v ≤ (Fintype.card W - 1 : ℕ) := by
  classical
  obtain ⟨w⟩ := hconn u v
  let p := w.toPath
  have hlt : p.1.length < Fintype.card W := p.2.length_lt
  have hle : p.1.length ≤ Fintype.card W - 1 := by omega
  calc
    H.edist u v ≤ p.1.length := SimpleGraph.edist_le p.1
    _ ≤ (Fintype.card W - 1 : ℕ) := Nat.cast_le.mpr hle

/-- In any connected simple graph on a finite vertex type `W`, every pair of vertices has graph
distance at most `Fintype.card W - 1`. -/
theorem dist_le_card_sub_one {W : Type*} [Fintype W] {H : SimpleGraph W} (hconn : H.Connected)
    (u v : W) : H.dist u v ≤ Fintype.card W - 1 := by
  have hr : H.Reachable u v := hconn u v
  have hed := edist_le_card_sub_one hconn u v
  rw [← hr.coe_dist_eq_edist] at hed
  exact Nat.cast_le.mp hed

/-- Every connected 4-node graphlet has diameter at most 3 (`main.tex:217`). -/
theorem Graphlet4.dist_le_three (g : Graphlet4) (u v : Fin 4) :
    g.toSimpleGraph.dist u v ≤ 3 := by
  simpa using dist_le_card_sub_one g.connected u v

/-- Extended distance bound $\le 3$ for every connected 4-node graphlet. -/
theorem Graphlet4.edist_le_three (g : Graphlet4) (u v : Fin 4) :
    g.toSimpleGraph.edist u v ≤ 3 := by
  simpa using edist_le_card_sub_one g.connected u v

/-- The 3-path ($g_1^4$) attains diameter 3 between its endpoints `0` and `3` (`main.tex:217`). -/
theorem Graphlet4.path3_dist_zero_three :
    Graphlet4.path3.toSimpleGraph.dist 0 3 = 3 := by
  change (SimpleGraph.pathGraph 4).dist 0 3 = 3
  have hle : (SimpleGraph.pathGraph 4).dist 0 3 ≤ 3 :=
    Graphlet4.dist_le_three .path3 0 3
  have hge : 3 ≤ (SimpleGraph.pathGraph 4).dist 0 3 := by
    have hr : (SimpleGraph.pathGraph 4).Reachable 0 3 :=
      Graphlet4.connected .path3 0 3
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    rw [← hw]
    have hstep : ∀ {a b : Fin 4} (p : (SimpleGraph.pathGraph 4).Walk a b),
        (b.val : ℤ) - (a.val : ℤ) ≤ (p.length : ℤ) := by
      intro a b p
      induction p with
      | nil => simp
      | @cons x y z hxy q ih =>
        have hadj : x.val + 1 = y.val ∨ y.val + 1 = x.val :=
          SimpleGraph.pathGraph_adj.mp hxy
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
    have h3 := hstep w
    have h0 : ((0 : Fin 4).val : ℤ) = 0 := rfl
    have h3v : ((3 : Fin 4).val : ℤ) = 3 := rfl
    rw [h0, h3v] at h3
    omega
  omega

/-! ### 4. Induced-Subgraph Copy Counts and Subgraph Transfer -/

/-- The unlabeled induced-subgraph copy count of `H` in `G`: the number of vertex subsets
`S : Set V` whose induced subgraph `G.induce S` is isomorphic to `H`. -/
noncomputable def inducedCopyCount {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  Nat.card {S : Set V // Nonempty (H ≃g G.induce S)}

/-- On a finite vertex type `V`, `inducedCopyCount G H` equals the cardinality of the `Finset` of
subsets `S : Finset V` inducing `H`. -/
theorem inducedCopyCount_eq_card_finset {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidablePred fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))] :
    inducedCopyCount G H =
      (Finset.univ.filter fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))).card := by
  classical
  unfold inducedCopyCount
  let e : {S : Set V // Nonempty (H ≃g G.induce S)} ≃
      {S : Finset V // Nonempty (H ≃g G.induce (S : Set V))} :=
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S.toFinset, by rw [Set.coe_toFinset]; exact hS⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨(S : Set V), hS⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (Set.coe_toFinset S)
      right_inv := fun ⟨S, _⟩ ↦ Subtype.ext (by ext x; simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Congruence of `inducedCopyCount` under graph isomorphism of the host graph. -/
theorem inducedCopyCount_congr_left {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (H : SimpleGraph W) :
    inducedCopyCount G₁ H = inducedCopyCount G₂ H := by
  unfold inducedCopyCount
  let imgIso (S : Set V₁) : G₁.induce S ≃g G₂.induce (e '' S) :=
    { toEquiv := Equiv.Set.image e S e.injective
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff' }
  let imgIsoSymm (T : Set V₂) : G₂.induce T ≃g G₁.induce (e.symm '' T) :=
    { toEquiv := Equiv.Set.image e.symm T e.symm.injective
      map_rel_iff' := fun {a b} ↦ e.symm.map_rel_iff' }
  exact Nat.card_congr
    { toFun := fun ⟨S, hS⟩ ↦ ⟨e '' S, hS.map fun f ↦ f.trans (imgIso S)⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨e.symm '' T, hT.map fun f ↦ f.trans (imgIsoSymm T)⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext (by ext y; simp) }

/-- Congruence of `inducedCopyCount` under graph isomorphism of the pattern graph. -/
theorem inducedCopyCount_congr_right {V W₁ W₂ : Type*} (G : SimpleGraph V)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    inducedCopyCount G H₁ = inducedCopyCount G H₂ := by
  unfold inducedCopyCount
  exact Nat.card_congr
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S, hS.map fun f ↦ e.symm.trans f⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨S, hS.map fun f ↦ e.trans f⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The global frequency vector $\mathcal{F}_4^G$ counting induced copies of each of the six
connected 4-node graphlets in `G` (`main.tex:145-161`, `224`, `254`). -/
noncomputable def graphlet4Freq {V : Type*} (G : SimpleGraph V) : Graphlet4 → ℕ :=
  fun g ↦ inducedCopyCount G g.toSimpleGraph

/-- Characterization of `graphlet4Freq` in terms of `inducedCopyCount`. -/
theorem graphlet4Freq_eq_inducedCopyCount {V : Type*} (G : SimpleGraph V) (g : Graphlet4) :
    graphlet4Freq G g = inducedCopyCount G g.toSimpleGraph := by rfl

/-- Integer-valued global frequency vector $\mathcal{F}_4^G$ for signed delta updates. -/
noncomputable def graphlet4FreqInt {V : Type*} (G : SimpleGraph V) : Graphlet4 → ℤ :=
  fun g ↦ (graphlet4Freq G g : ℤ)

/-- Characterization of `graphlet4FreqInt` as the integer cast of `graphlet4Freq`. -/
theorem graphlet4FreqInt_eq {V : Type*} (G : SimpleGraph V) (g : Graphlet4) :
    graphlet4FreqInt G g = (graphlet4Freq G g : ℤ) := by rfl

/-- Every connected graph on at least 2 vertices has no isolated vertices. -/
theorem exists_adj_of_connected_nontrivial {W : Type*} [Nontrivial W] {P : SimpleGraph W}
    (hconn : P.Connected) (x : W) : ∃ y : W, P.Adj x y := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨w⟩ := hconn x y
  cases w with
  | nil => exact absurd rfl hy
  | cons hadj _ => exact ⟨_, hadj⟩

/-- The empty graph `⊥` contains zero copies of any connected pattern on at least 2 vertices. -/
theorem inducedCopyCount_bot_eq_zero {V W : Type*} [Nontrivial W]
    {P : SimpleGraph W} (hconn : P.Connected) :
    inducedCopyCount (⊥ : SimpleGraph V) P = 0 := by
  unfold inducedCopyCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨S, ⟨e⟩⟩ ↦ ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty W)
  obtain ⟨y, hxy⟩ := exists_adj_of_connected_nontrivial hconn x
  exact e.map_rel_iff.mpr hxy

/-- The empty graph has all-zero 4-graphlet frequency vector `[0, 0, 0, 0, 0, 0]`. -/
@[simp]
theorem graphlet4Freq_bot {V : Type*} (g : Graphlet4) :
    graphlet4Freq (⊥ : SimpleGraph V) g = 0 :=
  inducedCopyCount_bot_eq_zero g.connected

/-- The empty graph has all-zero integer 4-graphlet frequency vector. -/
@[simp]
theorem graphlet4FreqInt_bot {V : Type*} (g : Graphlet4) :
    graphlet4FreqInt (⊥ : SimpleGraph V) g = 0 := by
  simp [graphlet4FreqInt]

/-- Congruence of `graphlet4Freq` under graph isomorphism. -/
theorem graphlet4Freq_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (g : Graphlet4) :
    graphlet4Freq G₁ g = graphlet4Freq G₂ g :=
  inducedCopyCount_congr_left e g.toSimpleGraph

/-- For any connected pattern `P` on at least 2 vertices and any subgraph `H` of `G`, the number
of induced copies of `P` inside `H.coe` (on the restricted vertex set `H.verts`) equals the number
of induced copies of `P` inside `H.spanningCoe` (on the ambient vertex type `V`). -/
theorem inducedCopyCount_subgraph_coe_eq_spanningCoe {V W : Type*} [Nontrivial W]
    {G : SimpleGraph V} (H : G.Subgraph) {P : SimpleGraph W} (hconn : P.Connected) :
    inducedCopyCount H.coe P = inducedCopyCount H.spanningCoe P := by
  unfold inducedCopyCount
  have hsub : ∀ S : Set V, Nonempty (P ≃g H.spanningCoe.induce S) → S ⊆ H.verts := by
    intro S ⟨e⟩ v hv
    obtain ⟨y, hy⟩ := exists_adj_of_connected_nontrivial hconn (e.symm ⟨v, hv⟩)
    have hadj := e.map_rel_iff.mpr hy
    rw [e.apply_symm_apply] at hadj
    exact H.edge_vert hadj
  refine Nat.card_congr
    { toFun := fun ⟨T, hT⟩ ↦
        ⟨Subtype.val '' T, hT.map fun e ↦
          e.trans
            { toEquiv :=
                { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, ⟨x, hx, rfl⟩⟩
                  invFun := fun ⟨v, hv⟩ ↦
                    ⟨⟨v, by rcases hv with ⟨x, _, rfl⟩; exact x.2⟩,
                      by rcases hv with ⟨x, hx, rfl⟩; exact hx⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                  right_inv := fun ⟨_, _⟩ ↦ rfl }
              map_rel_iff' := Iff.rfl }⟩
      invFun := fun ⟨S, hS⟩ ↦
        ⟨Subtype.val ⁻¹' S, hS.map fun e ↦
          e.trans
            { toEquiv :=
                { toFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, hsub S hS hv⟩, hv⟩
                  invFun := fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩
                  left_inv := fun ⟨_, _⟩ ↦ rfl
                  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
              map_rel_iff' := Iff.rfl }⟩
      left_inv := fun ⟨T, _⟩ ↦ by
        apply Subtype.ext
        ext x
        simp
      right_inv := fun ⟨S, hS⟩ ↦ by
        apply Subtype.ext
        ext v
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hv; exact ⟨⟨v, hsub S hS hv⟩, hv, rfl⟩ }

/-- Counting connected 4-node graphlets in `H.coe` agrees with counting them in `H.spanningCoe`. -/
theorem graphlet4Freq_subgraph_coe_eq_spanningCoe {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) (g : Graphlet4) :
    graphlet4Freq H.coe g = graphlet4Freq H.spanningCoe g :=
  inducedCopyCount_subgraph_coe_eq_spanningCoe H g.connected

end Papers.arxiv_2308_14493
