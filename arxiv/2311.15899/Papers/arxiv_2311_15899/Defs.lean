module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad T. Anaqreh, Boglárka G. -Tóth, Tamás
   Vinkó, "Exact Methods for the Longest Induced Cycle Problem", arXiv:2311.15899,
   https://arxiv.org/abs/2311.15899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Longest Induced Cycle Problem (`arXiv:2311.15899`)

This module formalizes the graph-theoretic notations of Section 1 and Section 2.1 of
Ahmad T. Anaqreh, Boglárka G. -Tóth, and Tamás Vinkó,
*"Exact Methods for the Longest Induced Cycle Problem"* (`arXiv:2311.15899`, `main.tex:72–126`),
defining directed and undirected incidence/cut sets, induced cycles, holes, `2`-regular induced
subgraphs, isometric cycles, and the corresponding extremal cycle lengths.

## Main definitions

- `Papers.arxiv_2311_15899.outDarts`, `inDarts`, `incDarts`, `outDartsDart`, `inDartsDart`,
  `incDartsDart`, `outDartsSet`, `inDartsSet`, `cutDartsSet`: directed incidence and cut sets
  `δ⁺(i)`, `δ⁻(i)`, `δ(i)`, `δ⁺(e)`, `δ⁻(e)`, `δ(e)`, `δ⁺(C)`, `δ⁻(C)`, `δ(C)` over `G.Dart`
  (`main.tex:120–126`).
- `Papers.arxiv_2311_15899.cutEdges`, `cliqueEdges`: undirected cut edges `δ(C)` and clique
  edges `E(Q)` over `G.edgeFinset` (`main.tex:207–278`).
- `Papers.arxiv_2311_15899.IsInducedCycleVerts`, `IsHoleVerts`, `IsInducedCycleUnion`:
  vertex-set characterizations of induced cycles, holes (`|S| ≥ 4`), and induced unions of
  vertex-disjoint induced cycles.
- `Papers.arxiv_2311_15899.IsIsometricCycle`, `HasIsometricCycle`,
  `longestInducedCycleLen`, `longestHoleLen`, `longestIsometricCycleLen`: isometric cycles and
  exact extremal lengths.

## Main results

- `Papers.arxiv_2311_15899.sum_dart_eq_two_mul_sum_edge` and
  `Papers.arxiv_2311_15899.sum_incidenceFinset_eq_two_mul_sum_edgeFinset`: weighted dart and
  undirected-edge handshaking identities.
- `Papers.arxiv_2311_15899.card_le_longestInducedCycleLen`,
  `Papers.arxiv_2311_15899.exists_isInducedCycleVerts_of_pos`,
  `Papers.arxiv_2311_15899.card_le_longestHoleLen`,
  `Papers.arxiv_2311_15899.exists_isHoleVerts_of_pos`,
  `Papers.arxiv_2311_15899.le_longestIsometricCycleLen`, and
  `Papers.arxiv_2311_15899.exists_hasIsometricCycle_of_pos`: attainment and maximality API for
  the three extremal cycle lengths.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2311_15899

/-! ### 1. Directed and Undirected Incidence and Cut Finsets (`main.tex:120–126`) -/

section Incidence

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Outgoing darts `δ⁺(i) = {(i, k) ∈ E*}` incident to vertex `i` (`main.tex:122`). -/
def outDarts (i : V) : Finset G.Dart :=
  Finset.univ.filter fun d : G.Dart ↦ d.fst = i

/-- Incoming darts `δ⁻(i) = {(k, i) ∈ E*}` incident to vertex `i` (`main.tex:122`). -/
def inDarts (i : V) : Finset G.Dart :=
  Finset.univ.filter fun d : G.Dart ↦ d.snd = i

/-- All darts `δ(i) = δ⁺(i) ∪ δ⁻(i)` incident to vertex `i` (`main.tex:122`). -/
def incDarts (i : V) : Finset G.Dart :=
  outDarts G i ∪ inDarts G i

/-- Outgoing neighbor darts `δ⁺(e) = (δ⁺(i) ∪ δ⁺(j)) \ {e, ē}` of a dart `e = (i, j)`
(`main.tex:124`). -/
def outDartsDart (e : G.Dart) : Finset G.Dart :=
  (outDarts G e.fst ∪ outDarts G e.snd) \ {e, e.symm}

/-- Incoming neighbor darts `δ⁻(e) = (δ⁻(i) ∪ δ⁻(j)) \ {e, ē}` of a dart `e = (i, j)`
(`main.tex:124`). -/
def inDartsDart (e : G.Dart) : Finset G.Dart :=
  (inDarts G e.fst ∪ inDarts G e.snd) \ {e, e.symm}

/-- Neighbor darts `δ(e) = δ⁺(e) ∪ δ⁻(e)` of a dart `e ∈ E*` (`main.tex:124`). -/
def incDartsDart (e : G.Dart) : Finset G.Dart :=
  outDartsDart G e ∪ inDartsDart G e

/-- Outgoing cut darts `δ⁺(C) = {(k, l) ∈ E* : k ∈ C, l ∉ C}` (`main.tex:125`). -/
def outDartsSet (C : Finset V) : Finset G.Dart :=
  Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ C ∧ d.snd ∉ C

/-- Incoming cut darts `δ⁻(C) = {(k, l) ∈ E* : l ∈ C, k ∉ C}` (`main.tex:125`). -/
def inDartsSet (C : Finset V) : Finset G.Dart :=
  Finset.univ.filter fun d : G.Dart ↦ d.snd ∈ C ∧ d.fst ∉ C

/-- Cut darts `δ(C) = δ⁺(C) ∪ δ⁻(C)` connecting `C` with `V \ C` (`main.tex:125`). -/
def cutDartsSet (C : Finset V) : Finset G.Dart :=
  outDartsSet G C ∪ inDartsSet G C

/-- Undirected cut edges `δ(C) = {e ∈ E : ∃ u ∈ C, ∃ v ∉ C, e = s(u, v)}` (`main.tex:243`). -/
def cutEdges (C : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ C, ∃ v, v ∉ C ∧ e = s(u, v)

/-- Undirected edges `E(Q)` of `G` with both endpoints in `Q` (`main.tex:276`). -/
def cliqueEdges (Q : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ Q

@[simp]
theorem mem_outDarts {i : V} {d : G.Dart} : d ∈ outDarts G i ↔ d.fst = i := by
  simp [outDarts]

@[simp]
theorem mem_inDarts {i : V} {d : G.Dart} : d ∈ inDarts G i ↔ d.snd = i := by
  simp [inDarts]

@[simp]
theorem mem_incDarts {i : V} {d : G.Dart} : d ∈ incDarts G i ↔ d.fst = i ∨ d.snd = i := by
  simp [incDarts]

theorem disjoint_outDarts_inDarts (i : V) : Disjoint (outDarts G i) (inDarts G i) := by
  rw [Finset.disjoint_left]
  intro d h1 h2
  rw [mem_outDarts] at h1
  rw [mem_inDarts] at h2
  exact d.adj.ne (h1.trans h2.symm)

theorem disjoint_outDarts_of_ne {i j : V} (hij : i ≠ j) :
    Disjoint (outDarts G i) (outDarts G j) := by
  rw [Finset.disjoint_left]
  intro d h1 h2
  rw [mem_outDarts] at h1 h2
  exact hij (h1.symm.trans h2)

theorem outDartsDart_eq_union_erase (e : G.Dart) :
    outDartsDart G e = (outDarts G e.fst).erase e ∪ (outDarts G e.snd).erase e.symm := by
  ext d
  simp only [outDartsDart, mem_sdiff, mem_union, mem_outDarts, mem_insert, mem_singleton,
    mem_erase]
  constructor
  · rintro ⟨h1 | h2, hne⟩
    · exact Or.inl ⟨fun h ↦ hne (Or.inl h), h1⟩
    · exact Or.inr ⟨fun h ↦ hne (Or.inr h), h2⟩
  · rintro (⟨hne, h1⟩ | ⟨hne, h2⟩)
    · refine ⟨Or.inl h1, ?_⟩
      rintro (hEq | hEq)
      · exact hne hEq
      · rw [hEq] at h1
        exact G.ne_of_adj e.adj h1.symm
    · refine ⟨Or.inr h2, ?_⟩
      rintro (hEq | hEq)
      · rw [hEq] at h2
        exact G.ne_of_adj e.adj h2
      · exact hne hEq

theorem disjoint_outDarts_erase (e : G.Dart) :
    Disjoint ((outDarts G e.fst).erase e) ((outDarts G e.snd).erase e.symm) :=
  (disjoint_outDarts_of_ne G (G.ne_of_adj e.adj)).mono (erase_subset _ _) (erase_subset _ _)

/-- Algebraic decomposition of the `δ⁺(e)` sum into vertex out-sums minus `{e, ē}`:
`∑ g ∈ δ⁺(e), x g = (∑ g ∈ δ⁺(i), x g) + (∑ g ∈ δ⁺(j), x g) - (x e + x ē)`. -/
theorem sum_outDartsDart_eq (x : G.Dart → ℝ) (e : G.Dart) :
    ∑ g ∈ outDartsDart G e, x g =
      (∑ g ∈ outDarts G e.fst, x g) + (∑ g ∈ outDarts G e.snd, x g) - (x e + x e.symm) := by
  rw [outDartsDart_eq_union_erase, Finset.sum_union (disjoint_outDarts_erase G e)]
  have h1 : x e + ∑ g ∈ (outDarts G e.fst).erase e, x g = ∑ g ∈ outDarts G e.fst, x g :=
    Finset.add_sum_erase _ _ ((mem_outDarts G).mpr rfl)
  have h2 : x e.symm + ∑ g ∈ (outDarts G e.snd).erase e.symm, x g =
      ∑ g ∈ outDarts G e.snd, x g :=
    Finset.add_sum_erase _ _ ((mem_outDarts G).mpr rfl)
  linarith

@[simp]
theorem mem_outDartsSet {C : Finset V} {d : G.Dart} :
    d ∈ outDartsSet G C ↔ d.fst ∈ C ∧ d.snd ∉ C := by
  simp [outDartsSet]

@[simp]
theorem mem_inDartsSet {C : Finset V} {d : G.Dart} :
    d ∈ inDartsSet G C ↔ d.snd ∈ C ∧ d.fst ∉ C := by
  simp [inDartsSet]

@[simp]
theorem mem_cutDartsSet {C : Finset V} {d : G.Dart} :
    d ∈ cutDartsSet G C ↔ (d.fst ∈ C ∧ d.snd ∉ C) ∨ (d.snd ∈ C ∧ d.fst ∉ C) := by
  simp [cutDartsSet]

theorem disjoint_outDartsSet_inDartsSet (C : Finset V) :
    Disjoint (outDartsSet G C) (inDartsSet G C) := by
  rw [Finset.disjoint_left]
  intro d h1 h2
  exact ((mem_outDartsSet G).mp h1).2 ((mem_inDartsSet G).mp h2).1

theorem mem_cutEdges_sym2Mk {C : Finset V} {u v : V} :
    s(u, v) ∈ cutEdges G C ↔ G.Adj u v ∧ ((u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C)) := by
  simp only [cutEdges, mem_filter, mem_edgeFinset, mem_edgeSet]
  constructor
  · rintro ⟨hadj, a, ha, b, hb, hEq⟩
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨hadj, Or.inr ⟨ha, hb⟩⟩
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨hadj, u, hu, v, hv, rfl⟩
    · exact ⟨hadj, v, hv, u, hu, Sym2.eq_swap⟩

theorem mem_cliqueEdges_sym2Mk {Q : Finset V} {u v : V} :
    s(u, v) ∈ cliqueEdges G Q ↔ G.Adj u v ∧ u ∈ Q ∧ v ∈ Q := by
  simp only [cliqueEdges, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
    forall_eq]

/-- Summing over incoming darts `δ⁻(i)` equals summing the reversed dart over `δ⁺(i)`. -/
theorem sum_inDarts_eq_sum_outDarts_symm (f : G.Dart → ℝ) (i : V) :
    ∑ d ∈ inDarts G i, f d = ∑ d ∈ outDarts G i, f d.symm := by
  refine Finset.sum_nbij Dart.symm ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_inDarts, mem_outDarts] at hd ⊢
    exact hd
  · intro d₁ _ d₂ _ h
    have h' := congrArg Dart.symm h
    simpa using h'
  · intro d hd
    simp only [Finset.mem_coe, mem_outDarts] at hd
    exact ⟨d.symm, Finset.mem_coe.mpr ((mem_inDarts G).mpr hd), d.symm_symm⟩
  · intro d _
    simp

/-- For a symmetric dart function `x d = x d.symm`, the incoming and outgoing sums at `i` coincide.
-/
theorem sum_inDarts_eq_sum_outDarts_of_symm {x : G.Dart → ℝ} (hsym : ∀ d, x d = x d.symm) (i : V) :
    ∑ d ∈ inDarts G i, x d = ∑ d ∈ outDarts G i, x d := by
  rw [sum_inDarts_eq_sum_outDarts_symm]
  exact Finset.sum_congr rfl fun d _ ↦ (hsym d).symm

/-- For a symmetric dart function `x d = x d.symm`, the incident dart sum is twice the outgoing
dart sum. -/
theorem sum_incDarts_eq_two_mul_outDarts_of_symm {x : G.Dart → ℝ} (hsym : ∀ d, x d = x d.symm)
    (i : V) :
    ∑ d ∈ incDarts G i, x d = 2 * ∑ d ∈ outDarts G i, x d := by
  rw [incDarts, Finset.sum_union (disjoint_outDarts_inDarts G i),
    sum_inDarts_eq_sum_outDarts_of_symm G hsym i]
  ring

/-- For a symmetric dart function `x d = x d.symm`, summing over `δ(C)` is twice summing over
`δ⁺(C)`. -/
theorem sum_cutDartsSet_eq_two_mul_outDartsSet_of_symm {x : G.Dart → ℝ}
    (hsym : ∀ d, x d = x d.symm) (C : Finset V) :
    ∑ d ∈ cutDartsSet G C, x d = 2 * ∑ d ∈ outDartsSet G C, x d := by
  rw [cutDartsSet, Finset.sum_union (disjoint_outDartsSet_inDartsSet G C)]
  have hin : ∑ d ∈ inDartsSet G C, x d = ∑ d ∈ outDartsSet G C, x d := by
    refine Finset.sum_nbij Dart.symm ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_inDartsSet, mem_outDartsSet] at hd ⊢
      exact ⟨hd.1, hd.2⟩
    · intro d₁ _ d₂ _ h
      have h' := congrArg Dart.symm h
      simpa using h'
    · intro d hd
      simp only [Finset.mem_coe, mem_outDartsSet] at hd
      exact ⟨d.symm, Finset.mem_coe.mpr ((mem_inDartsSet G).mpr ⟨hd.1, hd.2⟩), d.symm_symm⟩
    · intro d _
      exact hsym d
  rw [hin]
  ring

/-- Summing an undirected edge weight `x : Sym2 V → ℝ` over `δ⁺(i)` equals summing over
`G.incidenceFinset i`. -/
theorem sum_outDarts_edge_eq_sum_incidenceFinset (x : Sym2 V → ℝ) (i : V) :
    ∑ d ∈ outDarts G i, x d.edge = ∑ e ∈ G.incidenceFinset i, x e := by
  refine Finset.sum_nbij Dart.edge ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_outDarts, mem_incidenceFinset] at hd ⊢
    exact ⟨d.edge_mem, by rw [Dart.edge, Sym2.mem_iff]; exact Or.inl hd.symm⟩
  · intro d₁ h₁ d₂ h₂ hEq
    simp only [Finset.mem_coe, mem_outDarts] at h₁ h₂
    rcases (G.dart_edge_eq_iff d₁ d₂).mp hEq with rfl | hsym
    · rfl
    · exfalso
      have : d₂.snd = d₂.fst := by
        calc d₂.snd = d₂.symm.fst := rfl
          _ = d₁.fst := by rw [hsym]
          _ = i := h₁
          _ = d₂.fst := h₂.symm
      exact G.ne_of_adj d₂.adj this.symm
  · intro e he
    simp only [Finset.mem_coe, mem_incidenceFinset] at he
    obtain ⟨heG, hie⟩ := he
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mem_iff] at hie
      rcases hie with hu | hv
      · subst hu
        exact ⟨⟨(i, v), heG⟩, Finset.mem_coe.mpr ((mem_outDarts G).mpr rfl), rfl⟩
      · subst hv
        exact ⟨⟨(i, u), heG.symm⟩, Finset.mem_coe.mpr ((mem_outDarts G).mpr rfl), Sym2.eq_swap⟩
  · intro _ _; rfl

/-- Summing an undirected edge weight `x : Sym2 V → ℝ` over `δ⁺(C)` equals summing over
`cutEdges G C`. -/
theorem sum_outDartsSet_edge_eq_sum_cutEdges (x : Sym2 V → ℝ) (C : Finset V) :
    ∑ d ∈ outDartsSet G C, x d.edge = ∑ e ∈ cutEdges G C, x e := by
  refine Finset.sum_nbij Dart.edge ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_outDartsSet] at hd
    exact (mem_cutEdges_sym2Mk G).mpr ⟨d.adj, Or.inl hd⟩
  · intro d₁ h₁ d₂ h₂ hEq
    simp only [Finset.mem_coe, mem_outDartsSet] at h₁ h₂
    rcases (G.dart_edge_eq_iff d₁ d₂).mp hEq with rfl | hsym
    · rfl
    · exfalso
      have : d₂.snd ∈ C := by
        have := h₁.1
        rw [hsym] at this
        exact this
      exact h₂.2 this
  · intro e he
    simp only [Finset.mem_coe] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_cutEdges_sym2Mk] at he
      rcases he with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · exact ⟨⟨(u, v), hadj⟩, Finset.mem_coe.mpr ((mem_outDartsSet G).mpr ⟨hu, hv⟩), rfl⟩
      · exact ⟨⟨(v, u), hadj.symm⟩, Finset.mem_coe.mpr ((mem_outDartsSet G).mpr ⟨hv, hu⟩),
          Sym2.eq_swap⟩
  · intro _ _; rfl

/-- Cardinality of `outDarts G i` equals `G.degree i`. -/
theorem card_outDarts_eq_degree (i : V) : (outDarts G i).card = G.degree i := by
  simpa [outDarts] using G.dart_fst_fiber_card_eq_degree i

/-- Fiberwise decomposition of a sum over `G.Dart` by `outDarts G i`. -/
theorem sum_dart_eq_sum_outDarts (f : G.Dart → ℝ) :
    ∑ d : G.Dart, f d = ∑ i : V, ∑ d ∈ outDarts G i, f d := by
  have h := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset G.Dart)) (t := (Finset.univ : Finset V))
    (g := fun d : G.Dart ↦ d.fst) (f := f) (fun _ _ ↦ Finset.mem_univ _)
  simpa only [outDarts] using h.symm

/-- Every edge in `cutEdges G C` belongs to `G.edgeFinset`. -/
theorem mem_edgeFinset_of_mem_cutEdges {C : Finset V} {e : Sym2 V} (he : e ∈ cutEdges G C) :
    e ∈ G.edgeFinset :=
  (Finset.mem_filter.mp he).1

/-- Every edge in `cliqueEdges G Q` belongs to `G.edgeFinset`. -/
theorem mem_edgeFinset_of_mem_cliqueEdges {Q : Finset V} {e : Sym2 V} (he : e ∈ cliqueEdges G Q) :
    e ∈ G.edgeFinset :=
  (Finset.mem_filter.mp he).1

/-- Every endpoint of an edge in `cliqueEdges G Q` belongs to `Q`. -/
theorem mem_of_mem_cliqueEdges {Q : Finset V} {e : Sym2 V} (he : e ∈ cliqueEdges G Q)
    {v : V} (hv : v ∈ e) : v ∈ Q :=
  (Finset.mem_filter.mp he).2 v hv

end Incidence

section BinSum

/-- A sum of `{0, 1}`-valued reals over a finset equals the cardinality of its `1`-filter. -/
theorem sum_bin_eq_card_filter {α : Type*} (s : Finset α) (f : α → ℝ)
    [DecidablePred fun a ↦ f a = 1]
    (hbin : ∀ a ∈ s, f a = 0 ∨ f a = 1) :
    ∑ a ∈ s, f a = ((s.filter fun a ↦ f a = 1).card : ℝ) := by
  have hpart : ∑ a ∈ s, f a =
      ∑ a ∈ s.filter (fun a ↦ f a = 1), f a + ∑ a ∈ s.filter (fun a ↦ ¬ f a = 1), f a :=
    (Finset.sum_filter_add_sum_filter_not s (fun a ↦ f a = 1) f).symm
  rw [hpart]
  have h1 : ∑ a ∈ s.filter (fun a ↦ f a = 1), f a = ((s.filter fun a ↦ f a = 1).card : ℝ) := by
    rw [Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have h0 : ∑ a ∈ s.filter (fun a ↦ ¬ f a = 1), f a = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨has, hne⟩ := Finset.mem_filter.mp ha
    exact (hbin a has).resolve_right hne
  rw [h1, h0, add_zero]

end BinSum

section Handshaking

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Summing a symmetric function over `G.Dart` equals twice the sum over `G.edgeFinset`. -/
theorem sum_dart_eq_two_mul_sum_edge (f : Sym2 V → ℝ) :
    ∑ d : G.Dart, f d.edge = 2 * ∑ e ∈ G.edgeFinset, f e := by
  classical
  rw [Finset.mul_sum]
  have hmap : ∀ d : G.Dart, d ∈ (Finset.univ : Finset G.Dart) → d.edge ∈ G.edgeFinset :=
    fun d _ ↦ mem_edgeFinset.mpr d.edge_mem
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hconst : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f d.edge =
      ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f e :=
    Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul,
    G.dart_edge_fiber_card e (mem_edgeFinset.mp he)]
  norm_num

/-- Weighted degree-sum (handshaking) identity for arbitrary edge weights `x : Sym2 V → ℝ`. -/
theorem sum_incidenceFinset_eq_two_mul_sum_edgeFinset (x : Sym2 V → ℝ) :
    ∑ i : V, ∑ e ∈ G.incidenceFinset i, x e = 2 * ∑ e ∈ G.edgeFinset, x e := by
  classical
  calc ∑ i : V, ∑ e ∈ G.incidenceFinset i, x e
      = ∑ i : V, ∑ d ∈ outDarts G i, x d.edge :=
        Finset.sum_congr rfl fun i _ ↦ (sum_outDarts_edge_eq_sum_incidenceFinset G x i).symm
    _ = ∑ d : G.Dart, x d.edge := by
        have h := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset G.Dart)) (t := (Finset.univ : Finset V))
          (g := fun d : G.Dart ↦ d.fst) (f := fun d : G.Dart ↦ x d.edge)
          (fun _ _ ↦ Finset.mem_univ _)
        simpa only [outDarts] using h
    _ = 2 * ∑ e ∈ G.edgeFinset, x e := sum_dart_eq_two_mul_sum_edge G x

end Handshaking

/-! ### 2. Induced Cycles, Holes, and Induced Cycle Unions -/

section CycleDefs

variable {V : Type*} (G : SimpleGraph V)

/-- A vertex subset `S : Finset V` induces a cycle in `G` if `|S| ≥ 3` and `G.induce S` is
isomorphic to `cycleGraph |S|` (`main.tex:95`). -/
def IsInducedCycleVerts (S : Finset V) : Prop :=
  3 ≤ S.card ∧ Nonempty (cycleGraph S.card ≃g G.induce (S : Set V))

/-- A **hole** in `G` is an induced cycle with at least four vertices (`main.tex:100`). -/
def IsHoleVerts (S : Finset V) : Prop :=
  IsInducedCycleVerts G S ∧ 4 ≤ S.card

/-- A vertex subset `S : Finset V` induces a vertex-disjoint union of induced cycles (with no
edges between distinct components) iff `G.induce S` is `2`-regular. -/
def IsInducedCycleUnion [DecidableRel G.Adj] (S : Finset V) : Prop :=
  (G.induce (S : Set V)).IsRegularOfDegree 2

/-- The length of the longest induced cycle in `G`, or `0` if `G` is acyclic (`main.tex:95`). -/
noncomputable def longestInducedCycleLen [Fintype V] : ℕ := by
  classical
  exact (Finset.univ.filter (IsInducedCycleVerts G)).sup Finset.card

/-- The length of the longest hole (induced cycle of length `≥ 4`) in `G`, or `0` if `G` is
hole-free (`main.tex:100, 226`). -/
noncomputable def longestHoleLen [Fintype V] : ℕ := by
  classical
  exact (Finset.univ.filter (IsHoleVerts G)).sup Finset.card

/-- A closed walk `c : G.Walk u u` is an **isometric cycle** if it is a simple cycle and for all
`i ≤ j ≤ c.length`, the graph distance between `c.getVert i` and `c.getVert j` equals the cycle
distance `min (j - i) (c.length - (j - i))` (`main.tex:90, 404`). -/
def IsIsometricCycle {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ i j : ℕ, i ≤ j → j ≤ c.length →
    G.dist (c.getVert i) (c.getVert j) = min (j - i) (c.length - (j - i))

/-- `G` contains an isometric cycle of length `k` (`main.tex:90, 404`). -/
def HasIsometricCycle (k : ℕ) : Prop :=
  ∃ (u : V) (c : G.Walk u u), IsIsometricCycle G c ∧ c.length = k

/-- The length of the longest isometric cycle in `G`, or `0` if `G` has no isometric cycle
(`main.tex:404`). -/
noncomputable def longestIsometricCycleLen [Fintype V] : ℕ := by
  classical
  exact ((Finset.range (Fintype.card V + 1)).filter (HasIsometricCycle G)).sup id

end CycleDefs

section CycleDefAPI

variable {V : Type*} {G : SimpleGraph V}

/-- Characterization of `IsInducedCycleVerts`. -/
theorem isInducedCycleVerts_iff {S : Finset V} :
    IsInducedCycleVerts G S ↔ 3 ≤ S.card ∧ Nonempty (cycleGraph S.card ≃g G.induce (S : Set V)) :=
  Iff.rfl

/-- Characterization of `IsHoleVerts`. -/
theorem isHoleVerts_iff {S : Finset V} :
    IsHoleVerts G S ↔ IsInducedCycleVerts G S ∧ 4 ≤ S.card :=
  Iff.rfl

/-- Characterization of `IsInducedCycleUnion`. -/
theorem isInducedCycleUnion_iff [DecidableRel G.Adj] {S : Finset V} :
    IsInducedCycleUnion G S ↔ (G.induce (S : Set V)).IsRegularOfDegree 2 :=
  Iff.rfl

/-- Every vertex in an `IsInducedCycleUnion` has degree `2` in the induced subgraph. -/
theorem IsInducedCycleUnion.degree_eq_two [DecidableRel G.Adj] {S : Finset V}
    (hS : IsInducedCycleUnion G S) (v : ↥(S : Set V)) :
    (G.induce (S : Set V)).degree v = 2 :=
  hS v

/-- Characterization of `IsIsometricCycle`. -/
theorem isIsometricCycle_iff {u : V} {c : G.Walk u u} :
    IsIsometricCycle G c ↔
      c.IsCycle ∧ ∀ i j : ℕ, i ≤ j → j ≤ c.length →
        G.dist (c.getVert i) (c.getVert j) = min (j - i) (c.length - (j - i)) :=
  Iff.rfl

/-- Characterization of `HasIsometricCycle`. -/
theorem hasIsometricCycle_iff {k : ℕ} :
    HasIsometricCycle G k ↔ ∃ (u : V) (c : G.Walk u u), IsIsometricCycle G c ∧ c.length = k :=
  Iff.rfl

/-- Every induced cycle vertex set has cardinality at least `3`. -/
theorem IsInducedCycleVerts.three_le_card {S : Finset V} (h : IsInducedCycleVerts G S) :
    3 ≤ S.card :=
  h.1

/-- Every induced cycle vertex set is nonempty. -/
theorem IsInducedCycleVerts.nonempty {S : Finset V} (h : IsInducedCycleVerts G S) :
    S.Nonempty :=
  Finset.card_pos.mp (by have := h.1; omega)

/-- The empty vertex set is vacuously a `2`-regular induced subgraph. -/
theorem isInducedCycleUnion_empty [DecidableRel G.Adj] : IsInducedCycleUnion G ∅ := by
  intro v
  exact False.elim (Finset.notMem_empty v.1 v.2)

/-- Any induced cycle vertex set has cardinality at most `longestInducedCycleLen G`. -/
theorem card_le_longestInducedCycleLen [Fintype V] {S : Finset V} (hS : IsInducedCycleVerts G S) :
    S.card ≤ longestInducedCycleLen G := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- If `0 < longestInducedCycleLen G`, there exists an induced cycle attaining it. -/
theorem exists_isInducedCycleVerts_of_pos [Fintype V] (hpos : 0 < longestInducedCycleLen G) :
    ∃ S : Finset V, IsInducedCycleVerts G S ∧ S.card = longestInducedCycleLen G := by
  classical
  have hne : (Finset.univ.filter (IsInducedCycleVerts G)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [longestInducedCycleLen, hemp] at hpos
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hSmem).2, hSmax.symm⟩

/-- Upper bound criterion for `longestInducedCycleLen G`. -/
theorem longestInducedCycleLen_le [Fintype V] {n : ℕ}
    (h : ∀ S : Finset V, IsInducedCycleVerts G S → S.card ≤ n) :
    longestInducedCycleLen G ≤ n := by
  classical
  exact Finset.sup_le fun S hS ↦ h S (Finset.mem_filter.mp hS).2

/-- Any hole vertex set has cardinality at most `longestHoleLen G`. -/
theorem card_le_longestHoleLen [Fintype V] {S : Finset V} (hS : IsHoleVerts G S) :
    S.card ≤ longestHoleLen G := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- If `0 < longestHoleLen G`, there exists a hole attaining it. -/
theorem exists_isHoleVerts_of_pos [Fintype V] (hpos : 0 < longestHoleLen G) :
    ∃ S : Finset V, IsHoleVerts G S ∧ S.card = longestHoleLen G := by
  classical
  have hne : (Finset.univ.filter (IsHoleVerts G)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [longestHoleLen, hemp] at hpos
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hSmem).2, hSmax.symm⟩

/-- Upper bound criterion for `longestHoleLen G`. -/
theorem longestHoleLen_le [Fintype V] {n : ℕ}
    (h : ∀ S : Finset V, IsHoleVerts G S → S.card ≤ n) :
    longestHoleLen G ≤ n := by
  classical
  exact Finset.sup_le fun S hS ↦ h S (Finset.mem_filter.mp hS).2

/-- Every isometric cycle has length at least `3` and at most `Fintype.card V`. -/
theorem HasIsometricCycle.le_card [Fintype V] {k : ℕ} (h : HasIsometricCycle G k) :
    3 ≤ k ∧ k ≤ Fintype.card V := by
  obtain ⟨_, c, hc, rfl⟩ := h
  refine ⟨hc.1.three_le_length, ?_⟩
  have hnodup : c.support.tail.Nodup := hc.1.support_nodup
  have hle := hnodup.length_le_card
  rw [List.length_tail, Walk.length_support] at hle
  have := hc.1.three_le_length
  omega

/-- If `G` has an isometric cycle of length `k`, then `k ≤ longestIsometricCycleLen G`. -/
theorem le_longestIsometricCycleLen [Fintype V] {k : ℕ} (h : HasIsometricCycle G k) :
    k ≤ longestIsometricCycleLen G := by
  classical
  have hle : k < Fintype.card V + 1 := Nat.lt_succ_of_le (h.le_card.2)
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle, h⟩)

/-- If `0 < longestIsometricCycleLen G`, there exists an isometric cycle attaining it. -/
theorem exists_hasIsometricCycle_of_pos [Fintype V] (hpos : 0 < longestIsometricCycleLen G) :
    HasIsometricCycle G (longestIsometricCycleLen G) := by
  classical
  have hne : ((Finset.range (Fintype.card V + 1)).filter (HasIsometricCycle G)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [longestIsometricCycleLen, hemp] at hpos
  obtain ⟨k, hkmem, hkmax⟩ := Finset.exists_mem_eq_sup _ hne id
  have hk_eq : longestIsometricCycleLen G = k := hkmax
  rw [hk_eq]
  exact (Finset.mem_filter.mp hkmem).2

/-- Upper bound criterion for `longestIsometricCycleLen G`. -/
theorem longestIsometricCycleLen_le [Fintype V] {n : ℕ}
    (h : ∀ k : ℕ, HasIsometricCycle G k → k ≤ n) :
    longestIsometricCycleLen G ≤ n := by
  classical
  exact Finset.sup_le fun k hk ↦ h k (Finset.mem_filter.mp hk).2

end CycleDefAPI

end Papers.arxiv_2311_15899
