module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert E. Kooij, Massimo A. Achterberg,
   "Minimizing the effective graph resistance by adding links is NP-hard", arXiv:2302.12628,
   https://arxiv.org/abs/2302.12628. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2302_12628.ConstructionAndReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Minimum Effective Graph Resistance Augmentation (Problem 1 & Theorem 1)

This module formalizes **Problem 1** and **Theorem 1**
of Kooij and Achterberg (`arXiv:2302.12628`), proving NP-hardness under standard Lean axioms via
polynomial-time many-one reductions (`Cslib.Complexity.PolyTimeReducible`) from
`Cslib.Complexity.ThreeColoring` (`Cslib.Complexity.ThreeColoring_npHard`).

Because Problem 1 (`main.tex:151-154`) specifies a **connected** input graph while Construction
(`main.tex:170-172`) builds three disjoint (hence disconnected) copies of `G`, we formalize and
prove NP-hardness for **both** versions:
1. `MinEffResistanceAugmentation` (literal Problem 1, restricted to connected input graphs),
   reduced from `ThreeColoring` via the connected three-copy construction
   `toAugmentationInstance`.
2. `MinEffResistanceAugmentationGeneral` (unrestricted-input Problem 1, requiring the augmented
   graph `H` to be connected), reduced from `ThreeColoring` via the paper's literal disjoint-copy
   construction `toAugmentationInstanceGeneral`.

## Main definitions

* `Papers.arxiv_2302_12628.AugmentationInstance`: instance `(graph, budget, threshold)` of
  Problem 1.
* `Papers.arxiv_2302_12628.encAugmentationInstance`: canonical binary encoding of
  `AugmentationInstance` via `encPair`, `encGraph`, `encNat`, and `encRat`.
* `Papers.arxiv_2302_12628.MinEffResistanceAugmentation`: Problem 1.
* `Papers.arxiv_2302_12628.MinEffResistanceAugmentationGeneral`: unrestricted-input variant.
* `Papers.arxiv_2302_12628.toAugmentationInstance`: connected polynomial-time reduction from
  `ThreeColoring` to `MinEffResistanceAugmentation`.
* `Papers.arxiv_2302_12628.toAugmentationInstanceGeneral`: disjoint-copies polynomial-time
  reduction from `ThreeColoring` to `MinEffResistanceAugmentationGeneral`.

## Main results

* `Papers.arxiv_2302_12628.polyTimeReducible_threeColoring_minEffResistanceAugmentation`
* `Papers.arxiv_2302_12628.theorem_T1_npHard`: **Theorem 1** —
  `MinEffResistanceAugmentation` is NP-hard.
* `Papers.arxiv_2302_12628.theorem_T1_general_npHard`: `MinEffResistanceAugmentationGeneral`
  is NP-hard.
* Non-vacuity witnesses: `witness_K222`, `witness_yes_instance_P3`, `witness_no_instance_P3`.
-/

public section

namespace Papers.arxiv_2302_12628

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Problem 1 and Canonical Encoding -/

/-- An instance `(graph, budget, threshold)` of the Minimum Effective Graph Resistance
Augmentation Problem. -/
@[ext]
structure AugmentationInstance where
  /-- Input simple graph `G = (V, E)`. -/
  graph : Cslib.Complexity.Graph
  /-- Maximum number `k` of added links. -/
  budget : ℕ
  /-- Rational upper bound `t` on the effective graph resistance `R_G(H)`. -/
  threshold : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `AugmentationInstance` via framed pairs of `encGraph`, `encNat`,
and `encRat`. -/
def encAugmentationInstance : AugmentationInstance ↪ List Bool where
  toFun x := encPair (encPair encGraph encNat) encRat ((x.graph, x.budget), x.threshold)
  inj' a b h := by
    have h1 := (encPair (encPair encGraph encNat) encRat).injective h
    have h2 : (a.graph, a.budget) = (b.graph, b.budget) := congrArg Prod.fst h1
    exact AugmentationInstance.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)
      (congrArg Prod.snd h1)

/-- **Problem 1 (`\label{problem_RG}`, `arXiv:2302.12628`)**: Minimum effective graph resistance
augmentation problem. Given a connected simple graph `G = (V, E)`, an integer `k : ℕ`, and a
nonnegative rational threshold `t`, does there exist `B ⊆ Eᶜ` of size `|B| ≤ k` such that
`H = (V, E ∪ B)` satisfies `R_G(H) ≤ t`? -/
def MinEffResistanceAugmentation : Set AugmentationInstance :=
  {x | x.graph.induced.Connected ∧ (0 : ℚ) ≤ x.threshold ∧
    ∃ B : Finset (Sym2 {v // v ∈ x.graph.vertices}),
      B ⊆ x.graph.inducedᶜ.edgeFinset ∧
      B.card ≤ x.budget ∧
      effectiveGraphResistance (augmentGraph x.graph.induced B) ≤ (x.threshold : ℝ)}

/-- Unrestricted-input variant of Problem 1 allowing disconnected input graphs `G` and requiring
the augmented graph `H = (V, E ∪ B)` to be connected with `R_G(H) ≤ t`. -/
def MinEffResistanceAugmentationGeneral : Set AugmentationInstance :=
  {x | (0 : ℚ) ≤ x.threshold ∧
    ∃ B : Finset (Sym2 {v // v ∈ x.graph.vertices}),
      B ⊆ x.graph.inducedᶜ.edgeFinset ∧
      B.card ≤ x.budget ∧
      (augmentGraph x.graph.induced B).Connected ∧
      effectiveGraphResistance (augmentGraph x.graph.induced B) ≤ (x.threshold : ℝ)}

/-- Every YES-instance of connected-input Problem 1 is also a YES-instance of the
unrestricted-input variant. -/
theorem minEffResistanceAugmentation_subset_general :
    MinEffResistanceAugmentation ⊆ MinEffResistanceAugmentationGeneral := by
  rintro x ⟨hconn, ht, B, hB, hcard, hres⟩
  exact ⟨ht, B, hB, hcard, hconn.mono (le_augmentGraph _ _), hres⟩

/-! ### Isomorphism Invariance of Augmentation Existence -/

private theorem exists_augment_resistance_iso_mp {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) (t : ℝ)
    (h : ∃ B : Finset (Sym2 V), B ⊆ Gᶜ.edgeFinset ∧ B.card ≤ k ∧
      (augmentGraph G B).Connected ∧ effectiveGraphResistance (augmentGraph G B) ≤ t) :
    ∃ B : Finset (Sym2 W), B ⊆ Hᶜ.edgeFinset ∧ B.card ≤ k ∧
      (augmentGraph H B).Connected ∧ effectiveGraphResistance (augmentGraph H B) ≤ t := by
  rcases h with ⟨B, hB, hcard, hconn, hres⟩
  let B' : Finset (Sym2 W) := B.image (Sym2.map e)
  have hsub' : B' ⊆ Hᶜ.edgeFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy' := hB hy
    rw [SimpleGraph.mem_edgeFinset] at hy' ⊢
    induction y using Sym2.ind with
    | _ u v =>
      change s(e u, e v) ∈ Hᶜ.edgeSet
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at hy' ⊢
      exact ⟨fun h ↦ hy'.1 (e.injective h), fun h ↦ hy'.2 (e.map_rel_iff.mp h)⟩
  have hcard' : B'.card ≤ k := (Finset.card_image_le).trans hcard
  let isoAug : augmentGraph G B ≃g augmentGraph H B' :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        simp only [augmentGraph_adj, RelIso.coe_fn_toEquiv, B', Finset.mem_image]
        constructor
        · rintro (h | ⟨⟨y, hy, hyEq⟩, hne⟩)
          · exact Or.inl (e.map_rel_iff.mp h)
          · right
            have hmap : y = s(u, v) := Sym2.map.injective e.injective (by simpa using hyEq)
            exact ⟨hmap ▸ hy, fun h ↦ hne (congrArg e h)⟩
        · rintro (h | ⟨hy, hne⟩)
          · exact Or.inl (e.map_rel_iff.mpr h)
          · exact Or.inr ⟨⟨s(u, v), hy, rfl⟩, fun h ↦ hne (e.injective h)⟩ }
  refine ⟨B', hsub', hcard', isoAug.connected_iff.mp hconn, ?_⟩
  rwa [← effectiveGraphResistance_iso isoAug]

private theorem exists_augment_resistance_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) (t : ℝ) :
    (∃ B : Finset (Sym2 V), B ⊆ Gᶜ.edgeFinset ∧ B.card ≤ k ∧
        (augmentGraph G B).Connected ∧ effectiveGraphResistance (augmentGraph G B) ≤ t) ↔
      (∃ B : Finset (Sym2 W), B ⊆ Hᶜ.edgeFinset ∧ B.card ≤ k ∧
        (augmentGraph H B).Connected ∧ effectiveGraphResistance (augmentGraph H B) ≤ t) :=
  ⟨exists_augment_resistance_iso_mp e k t, exists_augment_resistance_iso_mp e.symm k t⟩

private theorem computableInPolyTime_congr {α β : Type*} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f g : α → β} (hf : ComputableInPolyTime f encIn encOut)
    (hfg : ∀ x, f x = g x) : ComputableInPolyTime g encIn encOut := by
  have : f = g := funext hfg
  rwa [← this]

/-! ### Executable Directed Edge Extraction -/

/-- Canonical list of ordered index pairs `(i, j)` (`i < j < vs.length`) corresponding to the
undirected edges of `G.induced` under `G.vertexEquiv`. -/
def directedAdjPairs (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  (List.range vs.length).flatMap fun i ↦
    ((List.range vs.length).filter fun j ↦
      decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j ↦ (i, j)

private theorem mem_directedAdjPairs_iff {G : Cslib.Complexity.Graph} {i j : ℕ} :
    (i, j) ∈ directedAdjPairs G ↔
      i < G.distinctVertices.length ∧ j < G.distinctVertices.length ∧ i < j ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  simp only [directedAdjPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Cslib.Complexity.Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', ⟨hj', hij, hadj⟩, rfl, rfl⟩
    exact ⟨hi', hj', hij, hadj⟩
  · rintro ⟨hi, hj, hij, hadj⟩
    exact ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

private theorem nodup_directedAdjPairs (G : Cslib.Complexity.Graph) :
    (directedAdjPairs G).Nodup := by
  unfold directedAdjPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · exact ((List.nodup_range.filter _).map fun _ _ h ↦ (Prod.mk.inj h).2)
  · exact List.nodup_range.imp fun {a b} hab ↦ by
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, heq⟩
      exact hab (Prod.mk.inj heq).1.symm

private theorem length_directedAdjPairs (G : Cslib.Complexity.Graph) :
    (directedAdjPairs G).length = G.induced.edgeFinset.card := by
  let S : Finset (ℕ × ℕ) := (directedAdjPairs G).toFinset
  have hlen : (directedAdjPairs G).length = S.card :=
    ((List.toFinset_card_of_nodup (nodup_directedAdjPairs G))).symm
  rw [hlen]
  refine Finset.card_bij
    (fun p (hp : p ∈ S) ↦
      have hp' := mem_directedAdjPairs_iff.mp (List.mem_toFinset.mp hp)
      s(G.vertexEquiv ⟨p.1, hp'.1⟩, G.vertexEquiv ⟨p.2, hp'.2.1⟩))
    ?_ ?_ ?_
  · intro p hp
    have hp' := mem_directedAdjPairs_iff.mp (List.mem_toFinset.mp hp)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Cslib.Complexity.Graph.induced_adj,
      Cslib.Complexity.Graph.vertexEquiv_apply, Cslib.Complexity.Graph.vertexEquiv_apply]
    exact hp'.2.2.2
  · intro a ha b hb hab
    have ha' := mem_directedAdjPairs_iff.mp (List.mem_toFinset.mp ha)
    have hb' := mem_directedAdjPairs_iff.mp (List.mem_toFinset.mp hb)
    rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha1 : a.1 = b.1 := congrArg Fin.val (G.vertexEquiv.injective h1)
      have ha2 : a.2 = b.2 := congrArg Fin.val (G.vertexEquiv.injective h2)
      exact Prod.ext ha1 ha2
    · have ha1 : a.1 = b.2 := congrArg Fin.val (G.vertexEquiv.injective h1)
      have ha2 : a.2 = b.1 := congrArg Fin.val (G.vertexEquiv.injective h2)
      omega
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      let iu := G.vertexEquiv.symm u
      let iv := G.vertexEquiv.symm v
      have hne : iu.1 ≠ iv.1 := fun h ↦
        G.induced.ne_of_adj he (G.vertexEquiv.symm.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (iu.1, iv.1) ∈ S := by
          rw [List.mem_toFinset, mem_directedAdjPairs_iff]
          refine ⟨iu.isLt, iv.isLt, hlt, ?_⟩
          have hu : G.distinctVertices.getD iu.1 0 = (u : ℕ) := by
            rw [← Cslib.Complexity.Graph.vertexEquiv_apply G iu, Equiv.apply_symm_apply]
          have hv : G.distinctVertices.getD iv.1 0 = (v : ℕ) := by
            rw [← Cslib.Complexity.Graph.vertexEquiv_apply G iv, Equiv.apply_symm_apply]
          rw [hu, hv]
          exact he
        refine ⟨(iu.1, iv.1), hmem, ?_⟩
        simp only [iu, iv, Fin.eta, Equiv.apply_symm_apply]
      · have hmem : (iv.1, iu.1) ∈ S := by
          rw [List.mem_toFinset, mem_directedAdjPairs_iff]
          refine ⟨iv.isLt, iu.isLt, hgt, ?_⟩
          have hu : G.distinctVertices.getD iu.1 0 = (u : ℕ) := by
            rw [← Cslib.Complexity.Graph.vertexEquiv_apply G iu, Equiv.apply_symm_apply]
          have hv : G.distinctVertices.getD iv.1 0 = (v : ℕ) := by
            rw [← Cslib.Complexity.Graph.vertexEquiv_apply G iv, Equiv.apply_symm_apply]
          rw [hu, hv]
          exact he.symm
        refine ⟨(iv.1, iu.1), hmem, ?_⟩
        simp only [iu, iv, Fin.eta, Equiv.apply_symm_apply, Sym2.eq_swap]

private theorem computableInPolyTime_numVertices :
    ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encUnary :=
  (length_list encNat).comp Cslib.Complexity.Graph.computableInPolyTime_distinctVertices

private theorem computableInPolyTime_directedAdjPairs :
    ComputableInPolyTime directedAdjPairs encGraph (encList (encPair encUnary encUnary)) := by
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hrange : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ List.range G.distinctVertices.length)
      encGraph (encList encUnary) := range.comp computableInPolyTime_numVertices
  unfold directedAdjPairs
  refine flatMapWithInput hrange ?_
  refine mapWithInput (filterWithInput (hrange.comp (fst encGraph encUnary)) ?_) ?_
  · have hlt : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ decide (p.1.2 < p.2))
        (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
    have hget1 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.1.distinctVertices.getD p.1.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      listGetDWithInput (hvs.comp ((fst encGraph encUnary).comp (fst _ _)))
        ((snd encGraph encUnary).comp (fst _ _)) 0
    have hget2 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.1.distinctVertices.getD p.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      listGetDWithInput (hvs.comp ((fst encGraph encUnary).comp (fst _ _))) (snd _ _) 0
    have hadj : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          p.1.1.adjBool (p.1.1.distinctVertices.getD p.1.2 0)
            (p.1.1.distinctVertices.getD p.2 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
        ((fst encGraph encUnary).comp (fst _ _)) hget1 hget2
    fun_prop
  · fun_prop

/-! ### Polynomial-Time Reduction 1: Connected-Input Problem 1 (`toAugmentationInstance`) -/

/-- Edge list of the connected three-copy graph on vertices `0, ..., 3 * (2n + 2) - 1`. -/
def connectedThreeCopiesEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  let nHat := 2 * n + 2
  let es := directedAdjPairs G
  ([0, 1, 2].flatMap fun c ↦
    (c * nHat, c * nHat + 1) ::
    (((List.range n).flatMap fun i ↦
      [(c * nHat, c * nHat + (2 + n + i)),
       (c * nHat + (2 + n + i), c * nHat + (2 + i))]) ++
    (es.map fun e ↦ (c * nHat + (2 + e.1), c * nHat + (2 + e.2))))) ++
  [(0, nHat), (nHat, 2 * nHat), (0, 2 * nHat)]

/-- Polynomial-time reduction from `ThreeColoring` to literal connected-input Problem 1
(`MinEffResistanceAugmentation`). -/
def toAugmentationInstance (G : Cslib.Complexity.Graph) : AugmentationInstance :=
  let vs := G.distinctVertices
  let n := vs.length
  let nHat := 2 * n + 2
  let m := (directedAdjPairs G).length
  { graph := ⟨List.range (3 * nHat), connectedThreeCopiesEdges G⟩
    budget := 3 * nHat * nHat - (3 * m + 6 * n + 6)
    threshold := ((9 * nHat - 5 : ℕ) : ℚ) / 2 }

private theorem mem_connectedThreeCopiesEdges_iff (G : Cslib.Complexity.Graph) (u v : ℕ) :
    (u, v) ∈ connectedThreeCopiesEdges G ↔
      (∃ c < 3,
        (u = c * (2 * G.distinctVertices.length + 2) ∧
          v = c * (2 * G.distinctVertices.length + 2) + 1) ∨
        (∃ i < G.distinctVertices.length,
          u = c * (2 * G.distinctVertices.length + 2) ∧
          v = c * (2 * G.distinctVertices.length + 2) + (2 + G.distinctVertices.length + i)) ∨
        (∃ i < G.distinctVertices.length,
          u = c * (2 * G.distinctVertices.length + 2) + (2 + G.distinctVertices.length + i) ∧
          v = c * (2 * G.distinctVertices.length + 2) + (2 + i)) ∨
        (∃ i j, (i, j) ∈ directedAdjPairs G ∧
          u = c * (2 * G.distinctVertices.length + 2) + (2 + i) ∧
          v = c * (2 * G.distinctVertices.length + 2) + (2 + j))) ∨
      (u = 0 ∧ v = 2 * G.distinctVertices.length + 2) ∨
      (u = 2 * G.distinctVertices.length + 2 ∧ v = 2 * (2 * G.distinctVertices.length + 2)) ∨
      (u = 0 ∧ v = 2 * (2 * G.distinctVertices.length + 2)) := by
  simp only [connectedThreeCopiesEdges, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨c, hc, h⟩ | htri)
    · have hc3 : c < 3 := by rcases hc with rfl | rfl | rfl <;> decide
      left
      refine ⟨c, hc3, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e, he, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨e.1, e.2, he, rfl, rfl⟩))
    · exact Or.inr htri
  · rintro (⟨c, hc3, h⟩ | htri)
    · left
      have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      refine ⟨c, hc, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨(i, j), hij, rfl, rfl⟩)
    · exact Or.inr htri

private def connectedThreeCopiesIso (G : Cslib.Complexity.Graph) :
    connectedThreeCopies G.induced ≃g (toAugmentationInstance G).graph.induced := by
  let n := G.distinctVertices.length
  let nHat := 2 * n + 2
  let toIdx : ConnectedLiftVert {v // v ∈ G.vertices} → ℕ := fun x ↦
    match x with
    | Sum.inl false => 0
    | Sum.inl true => 1
    | Sum.inr (Sum.inl v) => 2 + (G.vertexEquiv.symm v).1
    | Sum.inr (Sum.inr v) => 2 + n + (G.vertexEquiv.symm v).1
  have htoIdx_lt : ∀ x, toIdx x < nHat := by
    rintro (a | (v | v))
    · cases a <;> simp only [toIdx, nHat] <;> omega
    · simp only [toIdx, nHat]; have := (G.vertexEquiv.symm v).isLt; omega
    · simp only [toIdx, nHat]; have := (G.vertexEquiv.symm v).isLt; omega
  let fromIdx : ∀ r : ℕ, r < nHat → ConnectedLiftVert {v // v ∈ G.vertices} := fun r hr ↦
    if h0 : r = 0 then Sum.inl false
    else if h1 : r = 1 then Sum.inl true
    else if h2 : r < 2 + n then Sum.inr (Sum.inl (G.vertexEquiv ⟨r - 2, by omega⟩))
    else Sum.inr (Sum.inr (G.vertexEquiv ⟨r - (2 + n), by omega⟩))
  have hfrom_to : ∀ x, fromIdx (toIdx x) (htoIdx_lt x) = x := by
    rintro (a | (v | v))
    · cases a <;> simp [fromIdx, toIdx]
    · have hlt := (G.vertexEquiv.symm v).isLt
      simp only [toIdx, fromIdx]
      split_ifs with h1 h2 h3
      · omega
      · omega
      · congr 2
        have heq : (⟨2 + (G.vertexEquiv.symm v).1 - 2, by omega⟩ : Fin n) = G.vertexEquiv.symm v :=
          Fin.ext (by dsimp only; omega)
        rw [heq, Equiv.apply_symm_apply]
      · omega
    · have hlt := (G.vertexEquiv.symm v).isLt
      simp only [toIdx, fromIdx]
      split_ifs with h1 h2 h3
      · omega
      · omega
      · omega
      · congr 2
        have heq : (⟨2 + n + (G.vertexEquiv.symm v).1 - (2 + n), by omega⟩ : Fin n) =
            G.vertexEquiv.symm v := Fin.ext (by dsimp only; omega)
        rw [heq, Equiv.apply_symm_apply]
  have hto_from : ∀ r (hr : r < nHat), toIdx (fromIdx r hr) = r := by
    intro r hr
    simp only [fromIdx]
    split_ifs with h1 h2 h3
    · simp [toIdx, h1]
    · simp [toIdx, h2]
    · simp only [toIdx, Equiv.symm_apply_apply]; omega
    · simp only [toIdx, Equiv.symm_apply_apply]; omega
  let e : Fin 3 × ConnectedLiftVert {v // v ∈ G.vertices} ≃
      {v // v ∈ (toAugmentationInstance G).graph.vertices} :=
    { toFun := fun p ↦
        ⟨p.1.1 * nHat + toIdx p.2, by
          simp only [toAugmentationInstance, List.mem_range]
          have h1 := p.1.isLt
          have h2 := htoIdx_lt p.2
          have : p.1.1 * nHat + toIdx p.2 < (p.1.1 + 1) * nHat := by
            rw [Nat.add_one_mul]; omega
          have : (p.1.1 + 1) * nHat ≤ 3 * nHat := Nat.mul_le_mul_right nHat (by omega)
          omega⟩
      invFun := fun q ↦
        have hq : q.1 < 3 * nHat := List.mem_range.mp q.2
        have hnHat_pos : 0 < nHat := by omega
        (⟨q.1 / nHat, (Nat.div_lt_iff_lt_mul hnHat_pos).mpr hq⟩,
          fromIdx (q.1 % nHat) (Nat.mod_lt q.1 hnHat_pos))
      left_inv := fun ⟨c, x⟩ ↦ by
        have hnHat_pos : 0 < nHat := by omega
        have hx := htoIdx_lt x
        have hdiv : (c.1 * nHat + toIdx x) / nHat = c.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hnHat_pos, Nat.div_eq_of_lt hx, Nat.add_zero]
        have hmod : (c.1 * nHat + toIdx x) % nHat = toIdx x := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
        apply Prod.ext
        · exact Fin.ext hdiv
        · simp only [hmod]
          exact hfrom_to x
      right_inv := fun ⟨k, hk⟩ ↦ by
        have hnHat_pos : 0 < nHat := by omega
        apply Subtype.ext
        dsimp only
        rw [hto_from (k % nHat) (Nat.mod_lt k hnHat_pos), Nat.mul_comm, Nat.div_add_mod] }
  -- Prove edge preservation
  have hmem_e : ∀ (a b : Fin 3 × ConnectedLiftVert {v // v ∈ G.vertices}),
      ((e a : ℕ), (e b : ℕ)) ∈ connectedThreeCopiesEdges G ∨
      ((e b : ℕ), (e a : ℕ)) ∈ connectedThreeCopiesEdges G ↔
        (connectedThreeCopies G.induced).Adj a b := by
    have hdir : ∀ (a b : Fin 3 × ConnectedLiftVert {v // v ∈ G.vertices}),
        ((e a : ℕ), (e b : ℕ)) ∈ connectedThreeCopiesEdges G →
          (connectedThreeCopies G.induced).Adj a b := by
      intro a b hmem
      have ha_lt := htoIdx_lt a.2
      have hb_lt := htoIdx_lt b.2
      have hnHat_pos : 0 < nHat := by omega
      have huniq : ∀ (c₁ c₂ r₁ r₂ : ℕ), r₁ < nHat → r₂ < nHat →
          c₁ * nHat + r₁ = c₂ * nHat + r₂ → c₁ = c₂ ∧ r₁ = r₂ := by
        intro c₁ c₂ r₁ r₂ hr₁ hr₂ heq
        have hd := congrArg (· / nHat) heq
        have hm := congrArg (· % nHat) heq
        rw [Nat.mul_comm c₁, Nat.mul_add_div hnHat_pos, Nat.div_eq_of_lt hr₁, Nat.add_zero,
            Nat.mul_comm c₂, Nat.mul_add_div hnHat_pos, Nat.div_eq_of_lt hr₂, Nat.add_zero] at hd
        rw [Nat.mul_comm c₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁,
            Nat.mul_comm c₂, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hm
        exact ⟨hd, hm⟩
      have hiff := (mem_connectedThreeCopiesEdges_iff G (e a : ℕ) (e b : ℕ)).mp hmem
      dsimp only [e, Equiv.coe_fn_mk] at hiff
      rw [connectedThreeCopies_adj]
      rcases hiff with ⟨c, hc, hcase⟩ | ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩
      · rcases hcase with ⟨hu, hv⟩ | ⟨i, hi, hu, hv⟩ | ⟨i, hi, hu, hv⟩ | ⟨i, j, hij, hu, hv⟩
        · obtain ⟨hca, hra⟩ := huniq a.1.1 c (toIdx a.2) 0 ha_lt (by omega) (by simpa using hu)
          obtain ⟨hcb, hrb⟩ := huniq b.1.1 c (toIdx b.2) 1 hb_lt (by omega) hv
          have ha2 : a.2 = Sum.inl false := by
            rw [← hfrom_to a.2]; simp only [hra, fromIdx, ↓reduceDIte]
          have hb2 : b.2 = Sum.inl true := by
            rw [← hfrom_to b.2]; simp only [hrb, fromIdx, one_ne_zero, ↓reduceDIte]
          exact Or.inl ⟨Fin.ext (hca.trans hcb.symm), by rw [ha2, hb2, connectedLift_adj]; trivial⟩
        · obtain ⟨hca, hra⟩ := huniq a.1.1 c (toIdx a.2) 0 ha_lt (by omega) (by simpa using hu)
          obtain ⟨hcb, hrb⟩ := huniq b.1.1 c (toIdx b.2) (2 + n + i) hb_lt (by omega) hv
          have ha2 : a.2 = Sum.inl false := by
            rw [← hfrom_to a.2]; simp only [hra, fromIdx, ↓reduceDIte]
          have hb2 : b.2 = Sum.inr (Sum.inr (G.vertexEquiv ⟨i, hi⟩)) := by
            rw [← hfrom_to b.2]
            simp only [hrb, fromIdx]
            split_ifs with hs1 hs2 hs3
            · omega
            · omega
            · omega
            · exact congrArg (fun x ↦ Sum.inr (Sum.inr (G.vertexEquiv x)))
                (Fin.ext (by dsimp only; omega))
          exact Or.inl ⟨Fin.ext (hca.trans hcb.symm), by rw [ha2, hb2, connectedLift_adj]; trivial⟩
        · obtain ⟨hca, hra⟩ := huniq a.1.1 c (toIdx a.2) (2 + n + i) ha_lt (by omega) hu
          obtain ⟨hcb, hrb⟩ := huniq b.1.1 c (toIdx b.2) (2 + i) hb_lt (by omega) hv
          have ha2 : a.2 = Sum.inr (Sum.inr (G.vertexEquiv ⟨i, hi⟩)) := by
            rw [← hfrom_to a.2]
            simp only [hra, fromIdx]
            split_ifs with hs1 hs2 hs3
            · omega
            · omega
            · omega
            · exact congrArg (fun x ↦ Sum.inr (Sum.inr (G.vertexEquiv x)))
                (Fin.ext (by dsimp only; omega))
          have hb2 : b.2 = Sum.inr (Sum.inl (G.vertexEquiv ⟨i, hi⟩)) := by
            rw [← hfrom_to b.2]
            simp only [hrb, fromIdx]
            split_ifs with hs1 hs2 hs3
            · omega
            · omega
            · exact congrArg (fun x ↦ Sum.inr (Sum.inl (G.vertexEquiv x)))
                (Fin.ext (by dsimp only; omega))
            · omega
          exact Or.inl ⟨Fin.ext (hca.trans hcb.symm), by rw [ha2, hb2, connectedLift_adj]⟩
        · have hij' := mem_directedAdjPairs_iff.mp hij
          obtain ⟨hca, hra⟩ := huniq a.1.1 c (toIdx a.2) (2 + i) ha_lt (by omega) hu
          obtain ⟨hcb, hrb⟩ := huniq b.1.1 c (toIdx b.2) (2 + j) hb_lt (by omega) hv
          have ha2 : a.2 = Sum.inr (Sum.inl (G.vertexEquiv ⟨i, hij'.1⟩)) := by
            rw [← hfrom_to a.2]
            simp only [hra, fromIdx]
            split_ifs with hs1 hs2 hs3
            · omega
            · omega
            · exact congrArg (fun x ↦ Sum.inr (Sum.inl (G.vertexEquiv x)))
                (Fin.ext (by dsimp only; omega))
            · omega
          have hb2 : b.2 = Sum.inr (Sum.inl (G.vertexEquiv ⟨j, hij'.2.1⟩)) := by
            rw [← hfrom_to b.2]
            simp only [hrb, fromIdx]
            split_ifs with hs1 hs2 hs3
            · omega
            · omega
            · exact congrArg (fun x ↦ Sum.inr (Sum.inl (G.vertexEquiv x)))
                (Fin.ext (by dsimp only; omega))
            · omega
          refine Or.inl ⟨Fin.ext (hca.trans hcb.symm), ?_⟩
          rw [ha2, hb2, connectedLift_adj]
          dsimp only
          rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
            Cslib.Complexity.Graph.vertexEquiv_apply]
          exact hij'.2.2.2
      · obtain ⟨hca, hra⟩ := huniq a.1.1 0 (toIdx a.2) 0 ha_lt (by omega) (by simpa using h0)
        obtain ⟨hcb, hrb⟩ := huniq b.1.1 1 (toIdx b.2) 0 hb_lt (by omega) (by simpa using h1)
        have ha2 : a.2 = Sum.inl false := by
          rw [← hfrom_to a.2]; simp only [hra, fromIdx, ↓reduceDIte]
        have hb2 : b.2 = Sum.inl false := by
          rw [← hfrom_to b.2]; simp only [hrb, fromIdx, ↓reduceDIte]
        exact Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; omega, ha2, hb2⟩
      · obtain ⟨hca, hra⟩ := huniq a.1.1 1 (toIdx a.2) 0 ha_lt (by omega) (by simpa using h1)
        obtain ⟨hcb, hrb⟩ := huniq b.1.1 2 (toIdx b.2) 0 hb_lt (by omega) (by simpa using h2)
        have ha2 : a.2 = Sum.inl false := by
          rw [← hfrom_to a.2]; simp only [hra, fromIdx, ↓reduceDIte]
        have hb2 : b.2 = Sum.inl false := by
          rw [← hfrom_to b.2]; simp only [hrb, fromIdx, ↓reduceDIte]
        exact Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; omega, ha2, hb2⟩
      · obtain ⟨hca, hra⟩ := huniq a.1.1 0 (toIdx a.2) 0 ha_lt (by omega) (by simpa using h0)
        obtain ⟨hcb, hrb⟩ := huniq b.1.1 2 (toIdx b.2) 0 hb_lt (by omega) (by simpa using h2)
        have ha2 : a.2 = Sum.inl false := by
          rw [← hfrom_to a.2]; simp only [hra, fromIdx, ↓reduceDIte]
        have hb2 : b.2 = Sum.inl false := by
          rw [← hfrom_to b.2]; simp only [hrb, fromIdx, ↓reduceDIte]
        exact Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; omega, ha2, hb2⟩
    intro a b
    constructor
    · rintro (h | h)
      · exact hdir a b h
      · exact (hdir b a h).symm
    · intro hadj
      rw [connectedThreeCopies_adj] at hadj
      rcases hadj with ⟨hc, hl⟩ | ⟨hne, ha0, hb0⟩
      · rcases a with ⟨ca, xa⟩
        rcases b with ⟨cb, xb⟩
        dsimp only at hc hl
        subst hc
        rw [connectedLift_adj] at hl
        rcases xa with aa | (va | va) <;> rcases xb with ab | (vb | vb)
        · cases aa <;> cases ab
          · exact hl.elim
          · left
            rw [mem_connectedThreeCopiesEdges_iff]
            exact Or.inl ⟨ca.1, ca.isLt,
              Or.inl ⟨by simp [e, toIdx, nHat, n], by simp [e, toIdx, nHat, n]⟩⟩
          · right
            rw [mem_connectedThreeCopiesEdges_iff]
            exact Or.inl ⟨ca.1, ca.isLt,
              Or.inl ⟨by simp [e, toIdx, nHat, n], by simp [e, toIdx, nHat, n]⟩⟩
          · exact hl.elim
        · cases aa <;> exact hl.elim
        · cases aa
          · left
            rw [mem_connectedThreeCopiesEdges_iff]
            exact Or.inl ⟨ca.1, ca.isLt, Or.inr (Or.inl ⟨(G.vertexEquiv.symm vb).1,
              (G.vertexEquiv.symm vb).isLt, by simp [e, toIdx, nHat, n],
              by simp [e, toIdx, nHat, n]⟩)⟩
          · exact hl.elim
        · cases ab <;> exact hl.elim
        · let ia := G.vertexEquiv.symm va
          let ib := G.vertexEquiv.symm vb
          have hne_i : ia.1 ≠ ib.1 := fun h ↦
            G.induced.ne_of_adj hl (G.vertexEquiv.symm.injective (Fin.ext h))
          have hadj_get : G.toSimpleGraph.Adj (G.distinctVertices.getD ia.1 0)
              (G.distinctVertices.getD ib.1 0) := by
            rw [← Cslib.Complexity.Graph.vertexEquiv_apply G ia,
                ← Cslib.Complexity.Graph.vertexEquiv_apply G ib]
            simp only [ia, ib, Equiv.apply_symm_apply]
            exact hl
          rcases lt_or_gt_of_ne hne_i with hlt | hgt
          · left
            rw [mem_connectedThreeCopiesEdges_iff]
            exact Or.inl ⟨ca.1, ca.isLt, Or.inr (Or.inr (Or.inr ⟨ia.1, ib.1,
              mem_directedAdjPairs_iff.mpr ⟨ia.isLt, ib.isLt, hlt, hadj_get⟩,
              by simp [e, toIdx, ia, nHat, n], by simp [e, toIdx, ib, nHat, n]⟩))⟩
          · right
            rw [mem_connectedThreeCopiesEdges_iff]
            exact Or.inl ⟨ca.1, ca.isLt, Or.inr (Or.inr (Or.inr ⟨ib.1, ia.1,
              mem_directedAdjPairs_iff.mpr ⟨ib.isLt, ia.isLt, hgt, hadj_get.symm⟩,
              by simp [e, toIdx, ib, nHat, n], by simp [e, toIdx, ia, nHat, n]⟩))⟩
        · dsimp only at hl
          subst hl
          right
          rw [mem_connectedThreeCopiesEdges_iff]
          exact Or.inl ⟨ca.1, ca.isLt, Or.inr (Or.inr (Or.inl ⟨(G.vertexEquiv.symm va).1,
            (G.vertexEquiv.symm va).isLt, by simp [e, toIdx, nHat, n],
            by simp [e, toIdx, nHat, n]⟩))⟩
        · cases ab
          · right
            rw [mem_connectedThreeCopiesEdges_iff]
            exact Or.inl ⟨ca.1, ca.isLt, Or.inr (Or.inl ⟨(G.vertexEquiv.symm va).1,
              (G.vertexEquiv.symm va).isLt, by simp [e, toIdx, nHat, n],
              by simp [e, toIdx, nHat, n]⟩)⟩
          · exact hl.elim
        · dsimp only at hl
          subst hl
          left
          rw [mem_connectedThreeCopiesEdges_iff]
          exact Or.inl ⟨ca.1, ca.isLt, Or.inr (Or.inr (Or.inl ⟨(G.vertexEquiv.symm va).1,
            (G.vertexEquiv.symm va).isLt, by simp [e, toIdx, nHat, n],
            by simp [e, toIdx, nHat, n]⟩))⟩
        · exact hl.elim
      · rcases a with ⟨ca, xa⟩
        rcases b with ⟨cb, xb⟩
        dsimp only at hne ha0 hb0
        subst ha0; subst hb0
        fin_cases ca <;> fin_cases cb
        · exact (hne rfl).elim
        · left; rw [mem_connectedThreeCopiesEdges_iff]
          exact Or.inr (Or.inl ⟨by simp [e, toIdx, nHat, n], by simp [e, toIdx, nHat, n]⟩)
        · left; rw [mem_connectedThreeCopiesEdges_iff]
          exact Or.inr (Or.inr (Or.inr ⟨by simp [e, toIdx, nHat, n], by simp [e, toIdx, nHat, n]⟩))
        · right; rw [mem_connectedThreeCopiesEdges_iff]
          exact Or.inr (Or.inl ⟨by simp [e, toIdx, nHat, n], by simp [e, toIdx, nHat, n]⟩)
        · exact (hne rfl).elim
        · left; rw [mem_connectedThreeCopiesEdges_iff]
          exact Or.inr (Or.inr (Or.inl ⟨by simp [e, toIdx, nHat, n], by simp [e, toIdx, nHat, n]⟩))
        · right; rw [mem_connectedThreeCopiesEdges_iff]
          exact Or.inr (Or.inr (Or.inr ⟨by simp [e, toIdx, nHat, n], by simp [e, toIdx, nHat, n]⟩))
        · right; rw [mem_connectedThreeCopiesEdges_iff]
          exact Or.inr (Or.inr (Or.inl ⟨by simp [e, toIdx, nHat, n], by simp [e, toIdx, nHat, n]⟩))
        · exact (hne rfl).elim
  exact {
    toEquiv := e
    map_rel_iff' := fun {a b} ↦ by
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
      change ((e a : ℕ) ≠ (e b : ℕ) ∧
        (((e a : ℕ), (e b : ℕ)) ∈ connectedThreeCopiesEdges G ∨
          ((e b : ℕ), (e a : ℕ)) ∈ connectedThreeCopiesEdges G)) ↔ _
      rw [hmem_e a b]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ (connectedThreeCopies G.induced).ne_of_adj h
        (e.injective (Subtype.ext heq)), h⟩⟩
  }

/-- Correctness of `toAugmentationInstance`:
`G ∈ ThreeColoring ↔ toAugmentationInstance G ∈ MinEffResistanceAugmentation`. -/
theorem toAugmentationInstance_mem_iff (G : Cslib.Complexity.Graph) :
    G ∈ ThreeColoring ↔ toAugmentationInstance G ∈ MinEffResistanceAugmentation := by
  let iso := connectedThreeCopiesIso G
  have hconn : (toAugmentationInstance G).graph.induced.Connected :=
    iso.connected_iff.mp (connected_connectedThreeCopies G.induced)
  have hcardV : Fintype.card {v // v ∈ G.vertices} = G.distinctVertices.length := by
    rw [Cslib.Complexity.Graph.card_vertexSubtype, Cslib.Complexity.Graph.length_distinctVertices]
  have hnHat : Fintype.card (ConnectedLiftVert {v // v ∈ G.vertices}) =
      2 * G.distinctVertices.length + 2 := by
    rw [card_connectedLiftVert, hcardV]
  have hbud : (toAugmentationInstance G).budget =
      3 * (Fintype.card (ConnectedLiftVert {v // v ∈ G.vertices})) ^ 2 -
        (connectedThreeCopies G.induced).edgeFinset.card := by
    simp only [toAugmentationInstance]
    rw [card_edgeFinset_connectedThreeCopies, hcardV, hnHat, length_directedAdjPairs]
    ring_nf
  have hthr_nonneg : (0 : ℚ) ≤ (toAugmentationInstance G).threshold := by
    simp only [toAugmentationInstance]
    have : (0 : ℚ) ≤ ((9 * (2 * G.distinctVertices.length + 2) - 5 : ℕ) : ℚ) := Nat.cast_nonneg _
    linarith
  have hthr_real : ((toAugmentationInstance G).threshold : ℝ) =
      (9 * (Fintype.card (ConnectedLiftVert {v // v ∈ G.vertices}) : ℝ) - 5) / 2 := by
    simp only [toAugmentationInstance]
    rw [hnHat]
    have hge : 5 ≤ 9 * (2 * G.distinctVertices.length + 2) := by omega
    push_cast [hge]
    ring
  rw [MinEffResistanceAugmentation, Set.mem_ofPred_eq]
  have hiff_conn :
      (∃ B : Finset (Sym2 {v // v ∈ (toAugmentationInstance G).graph.vertices}),
          B ⊆ (toAugmentationInstance G).graph.inducedᶜ.edgeFinset ∧
          B.card ≤ (toAugmentationInstance G).budget ∧
          effectiveGraphResistance (augmentGraph (toAugmentationInstance G).graph.induced B) ≤
            ((toAugmentationInstance G).threshold : ℝ)) ↔
        (∃ B : Finset (Sym2 (Fin 3 × ConnectedLiftVert {v // v ∈ G.vertices})),
          B ⊆ (connectedThreeCopies G.induced)ᶜ.edgeFinset ∧
          B.card ≤ (toAugmentationInstance G).budget ∧
          effectiveGraphResistance (augmentGraph (connectedThreeCopies G.induced) B) ≤
            ((toAugmentationInstance G).threshold : ℝ)) := by
    have h := (exists_augment_resistance_iso iso (toAugmentationInstance G).budget
      ((toAugmentationInstance G).threshold : ℝ)).symm
    constructor
    · rintro ⟨B, hB, hcard, hres⟩
      obtain ⟨B', hB', hcard', _, hres'⟩ :=
        h.mp ⟨B, hB, hcard, hconn.mono (le_augmentGraph _ _), hres⟩
      exact ⟨B', hB', hcard', hres'⟩
    · rintro ⟨B, hB, hcard, hres⟩
      obtain ⟨B', hB', hcard', _, hres'⟩ :=
        h.mpr ⟨B, hB, hcard, (connected_connectedThreeCopies G.induced).mono (le_augmentGraph _ _),
          hres⟩
      exact ⟨B', hB', hcard', hres'⟩
  constructor
  · intro h3
    refine ⟨hconn, hthr_nonneg, ?_⟩
    rw [hiff_conn, hbud, hthr_real]
    exact (exists_augment_resistance_connectedThreeCopies_iff G.induced).mpr h3
  · rintro ⟨_, _, haug⟩
    rw [hiff_conn, hbud, hthr_real] at haug
    exact (exists_augment_resistance_connectedThreeCopies_iff G.induced).mp haug

private theorem computableInPolyTime_numDirectedAdjPairs :
    ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ (directedAdjPairs G).length)
      encGraph encUnary :=
  (length_list (encPair encUnary encUnary)).comp computableInPolyTime_directedAdjPairs

private theorem computableInPolyTime_range_binary {f : Cslib.Complexity.Graph → ℕ}
    (hf : ComputableInPolyTime f encGraph encUnary) :
    ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ List.range (f G))
      encGraph (encList encNat) := by
  have hm' : ComputableInPolyTime
      (fun l : List ℕ ↦ l.map id) (encList encUnary) (encList encNat) :=
    map unary_to_binary
  exact computableInPolyTime_congr (hm'.comp (range.comp hf)) fun G ↦ List.map_id _

private theorem computableInPolyTime_connectedThreeCopiesEdges :
    ComputableInPolyTime connectedThreeCopiesEdges encGraph
      (encList (encPair encNat encNat)) := by
  have hn := computableInPolyTime_numVertices
  have hnHat : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ 2 * G.distinctVertices.length + 2) encGraph encUnary := by
    fun_prop
  have hes := computableInPolyTime_directedAdjPairs
  have hcopy : ∀ c : ℕ, ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        let n := G.distinctVertices.length
        let nHat := 2 * n + 2
        (c * nHat, c * nHat + 1) ::
        (((List.range n).flatMap fun i ↦
          [(c * nHat, c * nHat + (2 + n + i)),
           (c * nHat + (2 + n + i), c * nHat + (2 + i))]) ++
        ((directedAdjPairs G).map fun e ↦ (c * nHat + (2 + e.1), c * nHat + (2 + e.2)))))
      encGraph (encList (encPair encNat encNat)) := by
    intro c
    have hhead : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦
          (c * (2 * G.distinctVertices.length + 2),
            c * (2 * G.distinctVertices.length + 2) + 1))
        encGraph (encPair encNat encNat) := by
      have h1 : ComputableInPolyTime
          (fun G : Cslib.Complexity.Graph ↦ c * (2 * G.distinctVertices.length + 2))
          encGraph encUnary := by fun_prop
      have h2 : ComputableInPolyTime
          (fun G : Cslib.Complexity.Graph ↦ c * (2 * G.distinctVertices.length + 2) + 1)
          encGraph encUnary := by fun_prop
      exact (unary_to_binary.comp h1).prod (unary_to_binary.comp h2)
    have hsub : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦
          (List.range G.distinctVertices.length).flatMap fun i ↦
            [(c * (2 * G.distinctVertices.length + 2),
              c * (2 * G.distinctVertices.length + 2) + (2 + G.distinctVertices.length + i)),
             (c * (2 * G.distinctVertices.length + 2) + (2 + G.distinctVertices.length + i),
              c * (2 * G.distinctVertices.length + 2) + (2 + i))])
        encGraph (encList (encPair encNat encNat)) := by
      refine flatMapWithInput (range.comp hn) ?_
      have ha : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × ℕ ↦ c * (2 * p.1.distinctVertices.length + 2))
          (encPair encGraph encUnary) encNat :=
        unary_to_binary.comp (by fun_prop)
      have hb : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × ℕ ↦
            c * (2 * p.1.distinctVertices.length + 2) + (2 + p.1.distinctVertices.length + p.2))
          (encPair encGraph encUnary) encNat :=
        unary_to_binary.comp (by fun_prop)
      have hc' : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × ℕ ↦
            c * (2 * p.1.distinctVertices.length + 2) + (2 + p.2))
          (encPair encGraph encUnary) encNat :=
        unary_to_binary.comp (by fun_prop)
      exact (ha.prod hb).cons' ((hb.prod hc').cons' (const []))
    have hmap : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦
          (directedAdjPairs G).map fun e ↦
            (c * (2 * G.distinctVertices.length + 2) + (2 + e.1),
             c * (2 * G.distinctVertices.length + 2) + (2 + e.2)))
        encGraph (encList (encPair encNat encNat)) := by
      refine mapWithInput hes ?_
      have h1 : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) ↦
            c * (2 * p.1.distinctVertices.length + 2) + (2 + p.2.1))
          (encPair encGraph (encPair encUnary encUnary)) encNat :=
        unary_to_binary.comp (by fun_prop)
      have h2 : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) ↦
            c * (2 * p.1.distinctVertices.length + 2) + (2 + p.2.2))
          (encPair encGraph (encPair encUnary encUnary)) encNat :=
        unary_to_binary.comp (by fun_prop)
      exact h1.prod h2
    exact hhead.cons' (hsub.listAppend' hmap)
  have hcopies : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        [0, 1, 2].flatMap fun c ↦
          let n := G.distinctVertices.length
          let nHat := 2 * n + 2
          (c * nHat, c * nHat + 1) ::
          (((List.range n).flatMap fun i ↦
            [(c * nHat, c * nHat + (2 + n + i)),
             (c * nHat + (2 + n + i), c * nHat + (2 + i))]) ++
          ((directedAdjPairs G).map fun e ↦ (c * nHat + (2 + e.1), c * nHat + (2 + e.2)))))
      encGraph (encList (encPair encNat encNat)) :=
    flatMapConst [0, 1, 2] fun c _ ↦ hcopy c
  have htri : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        [(0, 2 * G.distinctVertices.length + 2),
         (2 * G.distinctVertices.length + 2, 2 * (2 * G.distinctVertices.length + 2)),
         (0, 2 * (2 * G.distinctVertices.length + 2))])
      encGraph (encList (encPair encNat encNat)) := by
    have h0 : ComputableInPolyTime (fun _ : Cslib.Complexity.Graph ↦ (0 : ℕ)) encGraph encNat :=
      const 0
    have h1 : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ 2 * G.distinctVertices.length + 2) encGraph encNat :=
      unary_to_binary.comp hnHat
    have h2 : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ 2 * (2 * G.distinctVertices.length + 2))
        encGraph encNat :=
      unary_to_binary.comp (by fun_prop)
    exact (h0.prod h1).cons' ((h1.prod h2).cons' ((h0.prod h2).cons' (const [])))
  exact hcopies.listAppend' htri

/-- `toAugmentationInstance` is computable in polynomial time. -/
theorem computableInPolyTime_toAugmentationInstance :
    ComputableInPolyTime toAugmentationInstance encGraph encAugmentationInstance := by
  have hn := computableInPolyTime_numVertices
  have hm := computableInPolyTime_numDirectedAdjPairs
  have hverts := computableInPolyTime_range_binary
    (f := fun G : Cslib.Complexity.Graph ↦ 3 * (2 * G.distinctVertices.length + 2)) (by fun_prop)
  have hgraph : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        Cslib.Complexity.Graph.mk (List.range (3 * (2 * G.distinctVertices.length + 2)))
          (connectedThreeCopiesEdges G))
      encGraph encGraph :=
    computableInPolyTime_congr
      ((of_eq (f := fun p : List ℕ × List (ℕ × ℕ) ↦ Cslib.Complexity.Graph.mk p.1 p.2)
        fun _ ↦ rfl).comp (hverts.prod computableInPolyTime_connectedThreeCopiesEdges))
      fun _ ↦ rfl
  have hbudget : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        3 * (2 * G.distinctVertices.length + 2) * (2 * G.distinctVertices.length + 2) -
          (3 * (directedAdjPairs G).length + 6 * G.distinctVertices.length + 6))
      encGraph encNat := unary_to_binary.comp (by fun_prop)
  have hthresh : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        ((9 * (2 * G.distinctVertices.length + 2) - 5 : ℕ) : ℚ) / 2)
      encGraph encRat := by
    have hnum : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ 9 * (2 * G.distinctVertices.length + 2) - 5)
        encGraph encNat := unary_to_binary.comp (by fun_prop)
    exact rat_div' (rat_natCast.comp hnum) (const (2 : ℚ))
  have hpack : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℚ ↦ AugmentationInstance.mk p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encRat) encAugmentationInstance :=
    of_eq fun _ ↦ rfl
  exact computableInPolyTime_congr (hpack.comp ((hgraph.prod hbudget).prod hthresh))
    fun G ↦ by unfold toAugmentationInstance; rfl

/-- `ThreeColoring` reduces in polynomial time to literal connected-input Problem 1
(`MinEffResistanceAugmentation`). -/
theorem polyTimeReducible_threeColoring_minEffResistanceAugmentation :
    PolyTimeReducible encGraph encAugmentationInstance ThreeColoring
      MinEffResistanceAugmentation :=
  ⟨toAugmentationInstance, computableInPolyTime_toAugmentationInstance,
    toAugmentationInstance_mem_iff⟩

/-- **Theorem 1 (`\label{T1}`, `arXiv:2302.12628`)**: The minimum effective graph resistance
augmentation problem (Problem 1, with connected simple input graphs) is NP-hard. -/
theorem theorem_T1_npHard : NPHard encAugmentationInstance MinEffResistanceAugmentation :=
  ThreeColoring_npHard.trans polyTimeReducible_threeColoring_minEffResistanceAugmentation

/-! ### Polynomial-Time Reduction 2: Paper's Literal Disjoint-Copies Construction -/

/-- Edge list of the paper's literal Construction (`threeDisjointCopies`) on vertices
`0, ..., 3n - 1`. -/
def threeDisjointCopiesEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let n := G.distinctVertices.length
  let es := directedAdjPairs G
  [0, 1, 2].flatMap fun c ↦ es.map fun e ↦ (c * n + e.1, c * n + e.2)

/-- Polynomial-time reduction from `ThreeColoring` to `MinEffResistanceAugmentationGeneral` using
the paper's literal disjoint-copies Construction for `n > 1` (mapping trivially 3-colorable graphs
with `n ≤ 1` to the fixed YES-instance `K_2, k = 0, t = 1`). -/
def toAugmentationInstanceGeneral (G : Cslib.Complexity.Graph) : AugmentationInstance :=
  let n := G.distinctVertices.length
  if decide (n ≤ 1) then
    ⟨⟨[0, 1], [(0, 1)]⟩, 0, 1⟩
  else
    let m := (directedAdjPairs G).length
    { graph := ⟨List.range (3 * n), threeDisjointCopiesEdges G⟩
      budget := 3 * n * n - 3 * m
      threshold := ((9 * n - 5 : ℕ) : ℚ) / 2 }

private def threeDisjointCopiesIso (G : Cslib.Complexity.Graph)
    (hn : 1 < G.distinctVertices.length) :
    threeDisjointCopies G.induced ≃g
      (Cslib.Complexity.Graph.mk (List.range (3 * G.distinctVertices.length))
        (threeDisjointCopiesEdges G)).induced := by
  let n := G.distinctVertices.length
  have hn_pos : 0 < n := by omega
  let e : Fin 3 × {v // v ∈ G.vertices} ≃
      {v // v ∈ List.range (3 * n)} :=
    { toFun := fun p ↦
        ⟨p.1.1 * n + (G.vertexEquiv.symm p.2).1, by
          rw [List.mem_range]
          have h1 := p.1.isLt
          have h2 := (G.vertexEquiv.symm p.2).isLt
          have : p.1.1 * n + (G.vertexEquiv.symm p.2).1 < (p.1.1 + 1) * n := by
            rw [Nat.add_one_mul]; omega
          have : (p.1.1 + 1) * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
          omega⟩
      invFun := fun q ↦
        have hq : q.1 < 3 * n := List.mem_range.mp q.2
        (⟨q.1 / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr hq⟩,
          G.vertexEquiv ⟨q.1 % n, Nat.mod_lt q.1 hn_pos⟩)
      left_inv := fun ⟨c, v⟩ ↦ by
        have hv := (G.vertexEquiv.symm v).isLt
        have hdiv : (c.1 * n + (G.vertexEquiv.symm v).1) / n = c.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hv, Nat.add_zero]
        have hmod : (c.1 * n + (G.vertexEquiv.symm v).1) % n = (G.vertexEquiv.symm v).1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
        apply Prod.ext
        · exact Fin.ext hdiv
        · simp only [hmod, Fin.eta, Equiv.apply_symm_apply]
      right_inv := fun ⟨k, hk⟩ ↦ by
        apply Subtype.ext
        dsimp only
        rw [Equiv.symm_apply_apply]
        dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod] }
  have hmem : ∀ u v : ℕ, (u, v) ∈ threeDisjointCopiesEdges G ↔
      ∃ c < 3, ∃ i j, (i, j) ∈ directedAdjPairs G ∧ u = c * n + i ∧ v = c * n + j := by
    intro u v
    simp only [threeDisjointCopiesEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨c, hc, ⟨i, j⟩, hij, rfl, rfl⟩
      have hc3 : c < 3 := by rcases hc with rfl | rfl | rfl <;> decide
      exact ⟨c, hc3, i, j, hij, rfl, rfl⟩
    · rintro ⟨c, hc3, i, j, hij, rfl, rfl⟩
      exact ⟨c, by omega, (i, j), hij, rfl, rfl⟩
  have hdir : ∀ a b : Fin 3 × {v // v ∈ G.vertices},
      ((e a : ℕ), (e b : ℕ)) ∈ threeDisjointCopiesEdges G →
        (threeDisjointCopies G.induced).Adj a b := by
    intro a b h
    obtain ⟨c, _, i, j, hij, hu, hv⟩ := (hmem _ _).mp h
    have hij' := mem_directedAdjPairs_iff.mp hij
    dsimp only [e, Equiv.coe_fn_mk] at hu hv
    have ha_lt := (G.vertexEquiv.symm a.2).isLt
    have hb_lt := (G.vertexEquiv.symm b.2).isLt
    have huniq : ∀ (c₁ c₂ r₁ r₂ : ℕ), r₁ < n → r₂ < n →
        c₁ * n + r₁ = c₂ * n + r₂ → c₁ = c₂ ∧ r₁ = r₂ := by
      intro c₁ c₂ r₁ r₂ hr₁ hr₂ heq
      have hd := congrArg (· / n) heq
      have hm := congrArg (· % n) heq
      rw [Nat.mul_comm c₁, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hr₁, Nat.add_zero,
          Nat.mul_comm c₂, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hr₂, Nat.add_zero] at hd
      rw [Nat.mul_comm c₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁,
          Nat.mul_comm c₂, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hm
      exact ⟨hd, hm⟩
    obtain ⟨hca, hra⟩ := huniq a.1.1 c _ i ha_lt hij'.1 hu
    obtain ⟨hcb, hrb⟩ := huniq b.1.1 c _ j hb_lt hij'.2.1 hv
    rw [threeDisjointCopies_adj]
    refine ⟨Fin.ext (hca.trans hcb.symm), ?_⟩
    have ha2 : a.2 = G.vertexEquiv ⟨i, hij'.1⟩ := by
      rw [← Equiv.apply_symm_apply G.vertexEquiv a.2]
      congr 1; exact Fin.ext hra
    have hb2 : b.2 = G.vertexEquiv ⟨j, hij'.2.1⟩ := by
      rw [← Equiv.apply_symm_apply G.vertexEquiv b.2]
      congr 1; exact Fin.ext hrb
    rw [ha2, hb2, Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
      Cslib.Complexity.Graph.vertexEquiv_apply]
    exact hij'.2.2.2
  exact {
    toEquiv := e
    map_rel_iff' := fun {a b} ↦ by
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
      constructor
      · rintro ⟨_, h | h⟩
        · exact hdir a b h
        · exact (hdir b a h).symm
      · intro hraw
        obtain ⟨hc, hadj⟩ := (threeDisjointCopies_adj G.induced a b).mp hraw
        refine ⟨fun heq ↦ (threeDisjointCopies G.induced).ne_of_adj hraw
          (e.injective (Subtype.ext heq)), ?_⟩
        let ia := G.vertexEquiv.symm a.2
        let ib := G.vertexEquiv.symm b.2
        have hne_i : ia.1 ≠ ib.1 := fun h ↦
          G.induced.ne_of_adj hadj (G.vertexEquiv.symm.injective (Fin.ext h))
        have hadj_get : G.toSimpleGraph.Adj (G.distinctVertices.getD ia.1 0)
            (G.distinctVertices.getD ib.1 0) := by
          rw [← Cslib.Complexity.Graph.vertexEquiv_apply G ia,
              ← Cslib.Complexity.Graph.vertexEquiv_apply G ib]
          simp only [ia, ib, Equiv.apply_symm_apply]
          exact hadj
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · left
          rw [hmem]
          exact ⟨a.1.1, a.1.isLt, ia.1, ib.1,
            mem_directedAdjPairs_iff.mpr ⟨ia.isLt, ib.isLt, hlt, hadj_get⟩,
            rfl, by simp [e, hc, ib]⟩
        · right
          rw [hmem]
          exact ⟨b.1.1, b.1.isLt, ib.1, ia.1,
            mem_directedAdjPairs_iff.mpr ⟨ib.isLt, ia.isLt, hgt, hadj_get.symm⟩,
            rfl, by simp [e, hc, ia]⟩
  }

/-- Correctness of `toAugmentationInstanceGeneral`:
`G ∈ ThreeColoring ↔ toAugmentationInstanceGeneral G ∈ MinEffResistanceAugmentationGeneral`. -/
theorem toAugmentationInstanceGeneral_mem_iff (G : Cslib.Complexity.Graph) :
    G ∈ ThreeColoring ↔
      toAugmentationInstanceGeneral G ∈ MinEffResistanceAugmentationGeneral := by
  by_cases hn1 : G.distinctVertices.length ≤ 1
  · have hcol : G ∈ ThreeColoring := by
      rw [ThreeColoring, mem_KColoring_iff]
      refine ⟨fun _ ↦ 0, fun _ _ ↦ by simp, fun u hu v hv huv ↦ ?_⟩
      have hcard : Fintype.card {x // x ∈ G.vertices} ≤ 1 := by
        rw [Cslib.Complexity.Graph.card_vertexSubtype,
          ← Cslib.Complexity.Graph.length_distinctVertices]
        exact hn1
      have hsub : Subsingleton {x // x ∈ G.vertices} :=
        Fintype.card_le_one_iff_subsingleton.mp hcard
      have heq : (⟨u, hu⟩ : {x // x ∈ G.vertices}) = ⟨v, hv⟩ := Subsingleton.elim _ _
      exact (G.toSimpleGraph.ne_of_adj huv (congrArg Subtype.val heq)).elim
    have hyes : (⟨⟨[0, 1], [(0, 1)]⟩, 0, 1⟩ : AugmentationInstance) ∈
        MinEffResistanceAugmentationGeneral := by
      let K2 : SimpleGraph {v // v ∈ ([0, 1] : List ℕ)} :=
        augmentGraph (Cslib.Complexity.Graph.mk [0, 1] [(0, 1)]).induced ∅
      let e2 : K2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
        { toFun := fun x ↦ if x.1 = 0 then 0 else 1
          invFun := fun i ↦ if i = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
          left_inv := fun ⟨v, hv⟩ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl
          map_rel_iff' := fun {a b} ↦ by
            rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hva hvb
            rcases hva with rfl | rfl <;> rcases hvb with rfl | rfl <;>
              simp [K2, augmentGraph_adj, Cslib.Complexity.Graph.induced_adj,
                Cslib.Complexity.Graph.toSimpleGraph_adj] }
      refine ⟨by norm_num, ∅, Finset.empty_subset _, by simp,
        e2.connected_iff.mpr SimpleGraph.connected_top, ?_⟩
      have hres : effectiveGraphResistance K2 = 1 := by
        rw [effectiveGraphResistance_iso e2, effectiveGraphResistance_top, Fintype.card_fin]
        norm_num
      simpa [K2] using hres.le
    simp only [toAugmentationInstanceGeneral, decide_eq_true hn1, ↓reduceIte]
    exact iff_of_true hcol hyes
  · have hn : 1 < G.distinctVertices.length := by omega
    have hcardV : Fintype.card {v // v ∈ G.vertices} = G.distinctVertices.length := by
      rw [Cslib.Complexity.Graph.card_vertexSubtype, Cslib.Complexity.Graph.length_distinctVertices]
    have hn_card : 1 < Fintype.card {v // v ∈ G.vertices} := by omega
    simp only [toAugmentationInstanceGeneral,
      decide_eq_false (by omega : ¬ G.distinctVertices.length ≤ 1),
      Bool.false_eq_true, ↓reduceIte, MinEffResistanceAugmentationGeneral, Set.mem_ofPred_eq]
    have ht0 : (0 : ℚ) ≤ ((9 * G.distinctVertices.length - 5 : ℕ) : ℚ) / 2 := by
      have : (0 : ℚ) ≤ ((9 * G.distinctVertices.length - 5 : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
    have hthr : ((((9 * G.distinctVertices.length - 5 : ℕ) : ℚ) / 2 : ℚ) : ℝ) =
        (9 * (Fintype.card {v // v ∈ G.vertices} : ℝ) - 5) / 2 := by
      rw [hcardV]
      have hge : 5 ≤ 9 * G.distinctVertices.length := by omega
      push_cast [hge]
      ring
    have hbud : 3 * G.distinctVertices.length * G.distinctVertices.length -
        3 * (directedAdjPairs G).length =
        3 * (Fintype.card {v // v ∈ G.vertices}) ^ 2 - 3 * G.induced.edgeFinset.card := by
      rw [hcardV, length_directedAdjPairs]
      ring_nf
    let iso := threeDisjointCopiesIso G hn
    rw [hthr, hbud, ← exists_augment_resistance_iso iso _ _]
    exact ⟨fun h3 ↦ ⟨ht0,
        (exists_augment_resistance_threeDisjointCopies_iff G.induced hn_card).mpr h3⟩,
      fun ⟨_, haug⟩ ↦
        (exists_augment_resistance_threeDisjointCopies_iff G.induced hn_card).mp haug⟩

/-- `toAugmentationInstanceGeneral` is computable in polynomial time. -/
theorem computableInPolyTime_toAugmentationInstanceGeneral :
    ComputableInPolyTime toAugmentationInstanceGeneral encGraph encAugmentationInstance := by
  have hn := computableInPolyTime_numVertices
  have hes := computableInPolyTime_directedAdjPairs
  have hm := computableInPolyTime_numDirectedAdjPairs
  have hcond : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ decide (G.distinctVertices.length ≤ 1))
      encGraph encBool := by fun_prop
  have hverts := computableInPolyTime_range_binary
    (f := fun G : Cslib.Complexity.Graph ↦ 3 * G.distinctVertices.length) (by fun_prop)
  have hedges : ComputableInPolyTime threeDisjointCopiesEdges encGraph
      (encList (encPair encNat encNat)) := by
    refine flatMapConst [0, 1, 2] fun c _ ↦ ?_
    refine mapWithInput hes ?_
    have h1 : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ c * p.1.distinctVertices.length + p.2.1)
        (encPair encGraph (encPair encUnary encUnary)) encNat :=
      unary_to_binary.comp (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ c * p.1.distinctVertices.length + p.2.2)
        (encPair encGraph (encPair encUnary encUnary)) encNat :=
      unary_to_binary.comp (by fun_prop)
    exact h1.prod h2
  have hgraph : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        Cslib.Complexity.Graph.mk (List.range (3 * G.distinctVertices.length))
          (threeDisjointCopiesEdges G))
      encGraph encGraph :=
    computableInPolyTime_congr
      ((of_eq (f := fun p : List ℕ × List (ℕ × ℕ) ↦ Cslib.Complexity.Graph.mk p.1 p.2)
        fun _ ↦ rfl).comp (hverts.prod hedges))
      fun _ ↦ rfl
  have hbudget : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        3 * G.distinctVertices.length * G.distinctVertices.length -
          3 * (directedAdjPairs G).length)
      encGraph encNat := unary_to_binary.comp (by fun_prop)
  have hthresh : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ ((9 * G.distinctVertices.length - 5 : ℕ) : ℚ) / 2)
      encGraph encRat := by
    have hnum : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ 9 * G.distinctVertices.length - 5)
        encGraph encNat := unary_to_binary.comp (by fun_prop)
    exact rat_div' (rat_natCast.comp hnum) (const (2 : ℚ))
  have hpack : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℚ ↦ AugmentationInstance.mk p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encRat) encAugmentationInstance :=
    of_eq fun _ ↦ rfl
  have hmain := hpack.comp ((hgraph.prod hbudget).prod hthresh)
  let hbase : AugmentationInstance := ⟨⟨[0, 1], [(0, 1)]⟩, 0, 1⟩
  exact computableInPolyTime_congr (hcond.ite (const hbase) hmain)
    fun G ↦ by unfold toAugmentationInstanceGeneral; rfl

/-- `ThreeColoring` reduces in polynomial time to `MinEffResistanceAugmentationGeneral` via the
paper's literal disjoint-copies construction. -/
theorem polyTimeReducible_threeColoring_minEffResistanceAugmentationGeneral :
    PolyTimeReducible encGraph encAugmentationInstance ThreeColoring
      MinEffResistanceAugmentationGeneral :=
  ⟨toAugmentationInstanceGeneral, computableInPolyTime_toAugmentationInstanceGeneral,
    toAugmentationInstanceGeneral_mem_iff⟩

/-- Unrestricted-input variant of **Theorem 1**:
`MinEffResistanceAugmentationGeneral` is NP-hard. -/
theorem theorem_T1_general_npHard :
    NPHard encAugmentationInstance MinEffResistanceAugmentationGeneral :=
  ThreeColoring_npHard.trans polyTimeReducible_threeColoring_minEffResistanceAugmentationGeneral

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness on the octahedron `K_{2,2,2}` (`N = 6`, `L = 12`, `d = 4`): it is
connected, belongs to `Γ_4`, satisfies `R_G(K_{2,2,2}) = 13 / 2`, and attains equality in both
Lemma 3 and Lemma 4. -/
theorem witness_K222 :
    (SimpleGraph.completeEquipartiteGraph 3 2).Connected ∧
      InGammaClass 4 (SimpleGraph.completeEquipartiteGraph 3 2) ∧
      Fintype.card (Fin 3 × Fin 2) = 6 ∧
      (SimpleGraph.completeEquipartiteGraph 3 2).edgeFinset.card = 12 ∧
      effectiveGraphResistance (SimpleGraph.completeEquipartiteGraph 3 2) = 13 / 2 := by
  have hconn : (SimpleGraph.completeEquipartiteGraph 3 2).Connected :=
    connected_completeEquipartiteGraph_three (by decide)
  have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by decide
  have hedges : (SimpleGraph.completeEquipartiteGraph 3 2).edgeFinset.card = 12 :=
    card_edgeFinset_completeEquipartiteGraph_three 2
  have hres : effectiveGraphResistance (SimpleGraph.completeEquipartiteGraph 3 2) = 13 / 2 := by
    rw [effectiveGraphResistance_completeEquipartiteGraph_three (by decide)]
    norm_num
  have hgamma : InGammaClass 4 (SimpleGraph.completeEquipartiteGraph 3 2) := by
    have heq : effectiveGraphResistance (SimpleGraph.completeEquipartiteGraph 3 2) =
        ((Fintype.card (Fin 3 × Fin 2) : ℝ) ^ 2 * ((Fintype.card (Fin 3 × Fin 2) : ℝ) - 1)) /
          (2 * ((SimpleGraph.completeEquipartiteGraph 3 2).edgeFinset.card : ℝ)) - 1 := by
      rw [hres, hcard, hedges]
      norm_num
    rcases (milovanovic_eq_iff hconn (by omega)).mp heq with he | ⟨_, he⟩ | ⟨d, hd⟩
    · exfalso
      obtain ⟨e⟩ := he
      have hdeg := e.degree_eq (0, 0)
      rw [degree_completeEquipartiteGraph_three] at hdeg
      have htop_deg : (⊤ : SimpleGraph (Fin (Fintype.card (Fin 3 × Fin 2)))).degree (e (0, 0)) =
          5 := by
        rw [SimpleGraph.degree]
        have : (⊤ : SimpleGraph (Fin (Fintype.card (Fin 3 × Fin 2)))).neighborFinset (e (0, 0)) =
            Finset.univ.erase (e (0, 0)) := by
          ext y; simp
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      omega
    · exfalso
      obtain ⟨e⟩ := he
      have hdeg := e.degree_eq (0, 0)
      rw [degree_completeEquipartiteGraph_three] at hdeg
      have hbip_deg : (SimpleGraph.completeEquipartiteGraph 2
          (Fintype.card (Fin 3 × Fin 2) / 2)).degree (e (0, 0)) = 3 := by
        rw [SimpleGraph.degree]
        have : (SimpleGraph.completeEquipartiteGraph 2
            (Fintype.card (Fin 3 × Fin 2) / 2)).neighborFinset (e (0, 0)) =
            Finset.univ.filter (fun y ↦ y.1 ≠ (e (0, 0)).1) := by
          ext y; simp [SimpleGraph.mem_neighborFinset, ne_comm]
        rw [this]
        have h3 : (Finset.univ.filter
            (fun y : Fin 2 × Fin (Fintype.card (Fin 3 × Fin 2) / 2) ↦ y.1 ≠ (e (0, 0)).1)).card =
            Fintype.card (Fin (Fintype.card (Fin 3 × Fin 2) / 2)) := by
          refine Finset.card_bij (fun y _ ↦ y.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro a ha b hb hab
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            ext
            · omega
            · exact congrArg Fin.val hab
          · intro b _
            refine ⟨(⟨1 - (e (0, 0)).1.1, by omega⟩, b), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro h
            have := congrArg Fin.val h
            dsimp only at this
            omega
        rw [h3, Fintype.card_fin]
        omega
      omega
    · have hd4 : d = 4 := by
        have h1 := hd.isRegularOfDegree (0, 0)
        rw [degree_completeEquipartiteGraph_three] at h1
        omega
      exact hd4 ▸ hd
  exact ⟨hconn, hgamma, hcard, hedges, hres⟩

/-- Non-degenerate YES-instance of Problem 1: the connected 3-vertex path `P_3` with budget
`k = 1` and threshold `t = 2` can be augmented to `K_3` (`R_G(K_3) = 2`). -/
theorem witness_yes_instance_P3 :
    (⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 1, 2⟩ : AugmentationInstance) ∈
      MinEffResistanceAugmentation := by
  let G0 : Cslib.Complexity.Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  have hconn : G0.induced.Connected := by
    have hne : Nonempty {v // v ∈ G0.vertices} := ⟨⟨1, by simp [G0]⟩⟩
    have hreach : ∀ x : {v // v ∈ G0.vertices}, G0.induced.Reachable x ⟨1, by simp [G0]⟩ := by
      rintro ⟨v, hv⟩
      simp only [G0, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact SimpleGraph.Adj.reachable (by simp [G0, Cslib.Complexity.Graph.induced_adj,
          Cslib.Complexity.Graph.toSimpleGraph_adj])
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [G0, Cslib.Complexity.Graph.induced_adj,
          Cslib.Complexity.Graph.toSimpleGraph_adj])
    exact ⟨fun a b ↦ (hreach a).trans (hreach b).symm⟩
  refine ⟨hconn, by norm_num, {s(⟨0, by simp⟩, ⟨2, by simp⟩)}, ?_, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_singleton] at he
    subst he
    simp [SimpleGraph.mem_edgeFinset, Cslib.Complexity.Graph.induced_adj,
      Cslib.Complexity.Graph.toSimpleGraph_adj]
  · simp
  · let H := augmentGraph G0.induced {s(⟨0, by simp [G0]⟩, ⟨2, by simp [G0]⟩)}
    let e3 : H ≃g (⊤ : SimpleGraph (Fin 3)) :=
      { toFun := fun x ↦ if x.1 = 0 then 0 else if x.1 = 1 then 1 else 2
        invFun := fun i ↦ if i = 0 then ⟨0, by simp [G0]⟩
          else if i = 1 then ⟨1, by simp [G0]⟩ else ⟨2, by simp [G0]⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          simp only [G0, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl
        map_rel_iff' := fun {a b} ↦ by
          rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩
          simp only [G0, List.mem_cons, List.not_mem_nil, or_false] at hva hvb
          rcases hva with rfl | rfl | rfl <;> rcases hvb with rfl | rfl | rfl <;>
            simp [H, G0, augmentGraph_adj, Cslib.Complexity.Graph.induced_adj,
              Cslib.Complexity.Graph.toSimpleGraph_adj] }
    have hres : effectiveGraphResistance H = 2 := by
      rw [effectiveGraphResistance_iso e3, effectiveGraphResistance_top, Fintype.card_fin]
      norm_num
    change effectiveGraphResistance H ≤ ((2 : ℚ) : ℝ)
    rw [hres]
    norm_num

/-- Non-degenerate NO-instance of Problem 1: the same connected 3-vertex path `P_3` with budget
`k = 0` and threshold `t = 2` is rejected since `R_G(P_3) > 2 = R_G(K_3)`. -/
theorem witness_no_instance_P3 :
    (⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 0, 2⟩ : AugmentationInstance) ∉
      MinEffResistanceAugmentation := by
  rintro ⟨hconn, _, B, _, hcard, hres⟩
  have hB : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  subst hB
  let G0 : Cslib.Complexity.Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  have hcardV : Fintype.card {v // v ∈ G0.vertices} = 3 := by
    rw [Cslib.Complexity.Graph.card_vertexSubtype]
    decide
  have hcard2 : 2 ≤ Fintype.card {v // v ∈ G0.vertices} := by omega
  have hge := effectiveGraphResistance_ge_card_sub_one
    (G := augmentGraph G0.induced ∅) (hconn.mono (le_augmentGraph _ _)) hcard2
  have heq : effectiveGraphResistance (augmentGraph G0.induced ∅) =
      (Fintype.card {v // v ∈ G0.vertices} : ℝ) - 1 := by
    have h1 : ((Fintype.card {v // v ∈ G0.vertices} : ℝ) - 1) = 2 := by
      rw [hcardV]; norm_num
    have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
    linarith
  have htop := (effectiveGraphResistance_eq_card_sub_one_iff
    (G := augmentGraph G0.induced ∅) (hconn.mono (le_augmentGraph _ _)) hcard2).mp heq
  have hadj02 : (augmentGraph G0.induced ∅).Adj ⟨0, by simp [G0]⟩ ⟨2, by simp [G0]⟩ := by
    rw [htop]
    simp
  simp [G0, augmentGraph_adj, Cslib.Complexity.Graph.induced_adj,
    Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj02

end Papers.arxiv_2302_12628
