module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Matthew Cassar, Josef Lauri,
   Christina Zarb, "The Feasibility Problem -- the family ${\cal F}$$(G)$ of all induced
   $G$-free graphs", arXiv:2311.01082, https://arxiv.org/abs/2311.01082. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Rat.Init
import Mathlib.Tactic

/-!
# The Feasibility Problem for Induced $G$-Free Graphs: Foundations

Foundational definitions, basic properties, introductory extremal examples, the trivial non-feasible
family `InTNF`, and the core graph families `hGraph` and `splitGraph` from
`inducedGfree3.tex` (`arXiv:2311.01082`), Sections 1 and
2.1–2.2, proved under standard Lean axioms.

## Main declarations

- **Feasibility invariants**: `IsFeasiblePair`, `isFeasiblePair_iff_exists_fin`,
  `IsFeasiblePair.le_choose_two`, `feasiblePairs`, `infeasiblePairs`, `infeasibleEdgeSet`,
  `IsFeasible`, `isFeasible_iff_infeasiblePairs_eq_empty`, `minInfeasibleEdges`,
  `maxInfeasibleEdges`, `feasibleDensity`, `infeasibleDensity`, and order/monotonicity lemmas.
- **Family constructors and basic properties**: `complClass`, `inducedFreeClass`,
  `inducedFreePairClass`, `subgraphFreeClass`, `IsFeasible.mono`, `not_isFeasible_of_subset`,
  `card_edgeFinset_compl`, `isFeasiblePair_complClass_iff`, `isFeasible_complClass_iff`,
  `isFeasible_inducedFreeClass_compl_iff`, `isFeasible_inducedFreePairClass_compl_iff`,
  `minInfeasibleEdges_complClass`, `maxInfeasibleEdges_complClass`,
  `IsFeasible.inducedFreeClass_of_isIndContained`,
  `not_isFeasible_inducedFreeClass_of_isIndContained`.
- **Introduction examples**: `connectedClass` (`minInfeasibleEdges_connectedClass`,
  `maxInfeasibleEdges_connectedClass`) and Turán relation
  `extremalNumber_eq_minInfeasibleEdges_sub_one`.
- **Trivial non-feasible family and core constructions**: `cliqueMinusEdge`, `InTNF`,
  `not_isFeasible_inducedFreeClass_of_inTNF`, `inTNF_compl_iff`, `hGraph`,
  `card_edgeFinset_hGraph`, `splitGraph`, `splitGraphIsoComplHGraph`, `card_edgeFinset_splitGraph`.

## Source correspondence

Corresponds to `inducedGfree3.tex`:
- Section 1 (`IsFeasiblePair`, `feasiblePairs`, `infeasiblePairs`, `infeasibleEdgeSet`,
  `IsFeasible`, `minInfeasibleEdges`, `maxInfeasibleEdges`, `feasibleDensity`,
  `infeasibleDensity`, `connectedClass`, `extremalNumber_eq_minInfeasibleEdges_sub_one`, `InTNF`,
  `not_isFeasible_inducedFreeClass_of_inTNF`).
- Section 2.1: `IsFeasible.mono`,
  `not_isFeasible_of_subset`, `isFeasiblePair_complClass_iff`, `isFeasible_complClass_iff`,
  `isFeasible_inducedFreeClass_compl_iff`, `IsFeasible.inducedFreeClass_of_isIndContained`,
  `not_isFeasible_inducedFreeClass_of_isIndContained`.
- Section 2.2 (`hGraph` for $H(p, q, r)$ and `splitGraph` for $S(p, r)$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_01082

open Finset SimpleGraph

/-! ### 1. Feasibility Invariants -/

section FeasibilityInvariants

/-- A pair `(n, m)` is **feasible** for a graph class `F` if there exists a graph `G` in `F` on
a finite vertex type of cardinality `n` with `m` edges. -/
def IsFeasiblePair (F : GraphClass) (n m : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ F G ∧ Nat.card G.edgeSet = m

/-- Definitional unfolding of `IsFeasiblePair`. -/
lemma isFeasiblePair_def (F : GraphClass) (n m : ℕ) :
    IsFeasiblePair F n m ↔
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ F G ∧ Nat.card G.edgeSet = m := Iff.rfl

private lemma natCard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Nat.card G.edgeSet = #G.edgeFinset := by
  rw [Nat.card_eq_fintype_card, card_edgeSet]

/-- On an isomorphism-closed graph class `F`, feasibility of `(n, m)` is equivalent to existence
of a graph `G : SimpleGraph (Fin n)` in `F` with `m` edges. -/
theorem isFeasiblePair_iff_exists_fin {F : GraphClass} (hF : IsGraphClass F) (n m : ℕ) :
    IsFeasiblePair F n m ↔ ∃ G : SimpleGraph (Fin n), F G ∧ Nat.card G.edgeSet = m := by
  refine ⟨?_, fun ⟨G, hG, hm⟩ ↦ ⟨Fin n, inferInstance, G, Fintype.card_fin n, hG, hm⟩⟩
  rintro ⟨V, hV, G, hcard, hFG, hm⟩
  refine ⟨G.overFin hcard, hF (G.overFinIso hcard) hFG, ?_⟩
  rw [← hm]
  exact Nat.card_congr (G.overFinIso hcard).symm.mapEdgeSet

/-- Any feasible edge count `m` on `n` vertices satisfies `m ≤ n.choose 2`. -/
theorem IsFeasiblePair.le_choose_two {F : GraphClass} {n m : ℕ}
    (h : IsFeasiblePair F n m) : m ≤ n.choose 2 := by
  classical
  obtain ⟨V, _, G, hcard, _, hm⟩ := h
  rw [← hm, ← hcard, natCard_edgeSet_eq_card_edgeFinset]
  exact G.card_edgeFinset_le_card_choose_two

/-- The set $FP(\mathcal{F})$ of feasible pairs `(n, m)` with `1 ≤ n` and `m ≤ n.choose 2`. -/
def feasiblePairs (F : GraphClass) : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ p.2 ≤ p.1.choose 2 ∧ IsFeasiblePair F p.1 p.2}

/-- Definitional unfolding of `feasiblePairs`. -/
lemma feasiblePairs_def (F : GraphClass) :
    feasiblePairs F = {p | 1 ≤ p.1 ∧ p.2 ≤ p.1.choose 2 ∧ IsFeasiblePair F p.1 p.2} := rfl

/-- Membership characterization for `feasiblePairs`. -/
@[simp, grind =] lemma mem_feasiblePairs (F : GraphClass) (n m : ℕ) :
    (n, m) ∈ feasiblePairs F ↔ 1 ≤ n ∧ m ≤ n.choose 2 ∧ IsFeasiblePair F n m := Iff.rfl

/-- The set $\overline{FP}(\mathcal{F})$ of infeasible pairs `(n, m)` with `1 ≤ n` and
`m ≤ n.choose 2`. -/
def infeasiblePairs (F : GraphClass) : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ p.2 ≤ p.1.choose 2 ∧ ¬ IsFeasiblePair F p.1 p.2}

/-- Definitional unfolding of `infeasiblePairs`. -/
lemma infeasiblePairs_def (F : GraphClass) :
    infeasiblePairs F = {p | 1 ≤ p.1 ∧ p.2 ≤ p.1.choose 2 ∧ ¬ IsFeasiblePair F p.1 p.2} := rfl

/-- Membership characterization for `infeasiblePairs`. -/
@[simp, grind =] lemma mem_infeasiblePairs (F : GraphClass) (n m : ℕ) :
    (n, m) ∈ infeasiblePairs F ↔ 1 ≤ n ∧ m ≤ n.choose 2 ∧ ¬ IsFeasiblePair F n m := Iff.rfl

/-- For fixed `n`, the set of infeasible edge counts `m ≤ n.choose 2` for `F`. -/
def infeasibleEdgeSet (F : GraphClass) (n : ℕ) : Set ℕ :=
  {m | m ≤ n.choose 2 ∧ ¬ IsFeasiblePair F n m}

/-- Definitional unfolding of `infeasibleEdgeSet`. -/
lemma infeasibleEdgeSet_def (F : GraphClass) (n : ℕ) :
    infeasibleEdgeSet F n = {m | m ≤ n.choose 2 ∧ ¬ IsFeasiblePair F n m} := rfl

/-- Membership characterization for `infeasibleEdgeSet`. -/
@[simp, grind =] lemma mem_infeasibleEdgeSet (F : GraphClass) (n m : ℕ) :
    m ∈ infeasibleEdgeSet F n ↔ m ≤ n.choose 2 ∧ ¬ IsFeasiblePair F n m := Iff.rfl

/-- Every `infeasibleEdgeSet F n` is bounded above by `n.choose 2`. -/
lemma bddAbove_infeasibleEdgeSet (F : GraphClass) (n : ℕ) : BddAbove (infeasibleEdgeSet F n) :=
  ⟨n.choose 2, fun _ hm ↦ hm.1⟩

/-- A graph class `F` is **feasible** if every `(n, m)` with `1 ≤ n` and `m ≤ n.choose 2` is a
feasible pair for `F`. -/
def IsFeasible (F : GraphClass) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m ≤ n.choose 2 → IsFeasiblePair F n m

/-- Definitional unfolding of `IsFeasible`. -/
lemma isFeasible_def (F : GraphClass) :
    IsFeasible F ↔ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m ≤ n.choose 2 → IsFeasiblePair F n m := Iff.rfl

/-- A graph class `F` is feasible if and only if `infeasiblePairs F = ∅`. -/
theorem isFeasible_iff_infeasiblePairs_eq_empty (F : GraphClass) :
    IsFeasible F ↔ infeasiblePairs F = ∅ := by
  rw [isFeasible_def, Set.eq_empty_iff_forall_notMem, Prod.forall]
  simp only [mem_infeasiblePairs, not_and, not_not]
  exact ⟨fun h n m hn hm ↦ h n hn m hm, fun h n hn m hm ↦ h n m hn hm⟩

/-- A graph class `F` is feasible if and only if `infeasibleEdgeSet F n = ∅` for all `n ≥ 1`. -/
theorem isFeasible_iff_forall_infeasibleEdgeSet_eq_empty (F : GraphClass) :
    IsFeasible F ↔ ∀ n : ℕ, 1 ≤ n → infeasibleEdgeSet F n = ∅ := by
  simp only [isFeasible_def, Set.eq_empty_iff_forall_notMem, mem_infeasibleEdgeSet, not_and,
    not_not]

/-- The minimum infeasible edge count $f(n, \mathcal{F})$ at order `n` (totalized to `0` when
`infeasibleEdgeSet F n` is empty). -/
noncomputable def minInfeasibleEdges (F : GraphClass) (n : ℕ) : ℕ :=
  sInf (infeasibleEdgeSet F n)

/-- Definitional unfolding of `minInfeasibleEdges`. -/
lemma minInfeasibleEdges_def (F : GraphClass) (n : ℕ) :
    minInfeasibleEdges F n = sInf (infeasibleEdgeSet F n) := rfl

/-- The maximum infeasible edge count $F(n, \mathcal{F})$ at order `n` (totalized to `0` when
`infeasibleEdgeSet F n` is empty). -/
noncomputable def maxInfeasibleEdges (F : GraphClass) (n : ℕ) : ℕ :=
  sSup (infeasibleEdgeSet F n)

/-- Definitional unfolding of `maxInfeasibleEdges`. -/
lemma maxInfeasibleEdges_def (F : GraphClass) (n : ℕ) :
    maxInfeasibleEdges F n = sSup (infeasibleEdgeSet F n) := rfl

/-- The feasible edge-count density $h(n, \mathcal{F})$ at order `n`, measured relative to
$\binom{n}{2}$ (totalized to `0` for `n ≤ 1` where $\binom{n}{2} = 0$). -/
noncomputable def feasibleDensity (F : GraphClass) (n : ℕ) : ℚ :=
  (Nat.card {m : Fin (n.choose 2 + 1) // IsFeasiblePair F n m.1} : ℚ) / (n.choose 2 : ℚ)

/-- Definitional unfolding of `feasibleDensity`. -/
lemma feasibleDensity_def (F : GraphClass) (n : ℕ) :
    feasibleDensity F n =
      (Nat.card {m : Fin (n.choose 2 + 1) // IsFeasiblePair F n m.1} : ℚ) / (n.choose 2 : ℚ) :=
  rfl

/-- The infeasible edge-count density $g(n, \mathcal{F})$ at order `n`, measured relative to
$\binom{n}{2}$ (totalized to `0` for `n ≤ 1` where $\binom{n}{2} = 0$). -/
noncomputable def infeasibleDensity (F : GraphClass) (n : ℕ) : ℚ :=
  (Nat.card {m : Fin (n.choose 2 + 1) // ¬ IsFeasiblePair F n m.1} : ℚ) / (n.choose 2 : ℚ)

/-- Definitional unfolding of `infeasibleDensity`. -/
lemma infeasibleDensity_def (F : GraphClass) (n : ℕ) :
    infeasibleDensity F n =
      (Nat.card {m : Fin (n.choose 2 + 1) // ¬ IsFeasiblePair F n m.1} : ℚ) / (n.choose 2 : ℚ) :=
  rfl

/-- Guard lemma: `feasibleDensity F 0 = 0` under totalized rational division by `0`. -/
lemma feasibleDensity_zero (F : GraphClass) : feasibleDensity F 0 = 0 := by
  simp [feasibleDensity_def]

/-- Guard lemma: `feasibleDensity F 1 = 0` under totalized rational division by `0`. -/
lemma feasibleDensity_one (F : GraphClass) : feasibleDensity F 1 = 0 := by
  simp [feasibleDensity_def]

/-- Guard lemma: `infeasibleDensity F 0 = 0` under totalized rational division by `0`. -/
lemma infeasibleDensity_zero (F : GraphClass) : infeasibleDensity F 0 = 0 := by
  simp [infeasibleDensity_def]

/-- Guard lemma: `infeasibleDensity F 1 = 0` under totalized rational division by `0`. -/
lemma infeasibleDensity_one (F : GraphClass) : infeasibleDensity F 1 = 0 := by
  simp [infeasibleDensity_def]

/-- Sum of feasible and infeasible densities at order `n`: since `m` ranges over
`0, ..., n.choose 2`, they sum to `(n.choose 2 + 1) / n.choose 2` when `2 ≤ n`. -/
theorem feasibleDensity_add_infeasibleDensity {F : GraphClass} {n : ℕ} (hn : 2 ≤ n) :
    feasibleDensity F n + infeasibleDensity F n =
      ((n.choose 2 + 1 : ℕ) : ℚ) / (n.choose 2 : ℚ) := by
  classical
  let e : {m : Fin (n.choose 2 + 1) // IsFeasiblePair F n m.1} ⊕
      {m : Fin (n.choose 2 + 1) // ¬ IsFeasiblePair F n m.1} ≃ Fin (n.choose 2 + 1) :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun m ↦ if h : IsFeasiblePair F n m.1 then Sum.inl ⟨m, h⟩ else Sum.inr ⟨m, h⟩
      left_inv := by rintro (⟨m, hm⟩ | ⟨m, hm⟩) <;> simp [hm]
      right_inv := fun m ↦ by by_cases hm : IsFeasiblePair F n m.1 <;> simp [hm] }
  have hsum : Nat.card {m : Fin (n.choose 2 + 1) // IsFeasiblePair F n m.1} +
      Nat.card {m : Fin (n.choose 2 + 1) // ¬ IsFeasiblePair F n m.1} = n.choose 2 + 1 := by
    rw [← Nat.card_sum, Nat.card_congr e, Nat.card_fin]
  have hpos : (n.choose 2 : ℚ) ≠ 0 := by
    have h1 : 0 < n.choose 2 := Nat.choose_pos hn
    exact_mod_cast h1.ne'
  rw [feasibleDensity_def, infeasibleDensity_def, ← add_div]
  congr 1
  exact_mod_cast hsum

/-- If `F` is feasible, then `infeasibleDensity F n = 0` for every `n ≥ 1`. -/
theorem infeasibleDensity_eq_zero_of_isFeasible {F : GraphClass} (hF : IsFeasible F) {n : ℕ}
    (hn : 1 ≤ n) : infeasibleDensity F n = 0 := by
  have : IsEmpty {m : Fin (n.choose 2 + 1) // ¬ IsFeasiblePair F n m.1} :=
    ⟨fun ⟨m, hm⟩ ↦ hm (hF n hn m.1 (Nat.lt_succ_iff.mp m.2))⟩
  simp [infeasibleDensity_def]

/-- When `infeasibleEdgeSet F n` is nonempty, `minInfeasibleEdges F n` belongs to it. -/
theorem minInfeasibleEdges_mem {F : GraphClass} {n : ℕ}
    (hne : (infeasibleEdgeSet F n).Nonempty) :
    minInfeasibleEdges F n ∈ infeasibleEdgeSet F n :=
  Nat.sInf_mem hne

/-- Any member of `infeasibleEdgeSet F n` is at least `minInfeasibleEdges F n`. -/
theorem minInfeasibleEdges_le {F : GraphClass} {n m : ℕ} (hm : m ∈ infeasibleEdgeSet F n) :
    minInfeasibleEdges F n ≤ m :=
  Nat.sInf_le hm

/-- Any edge count strictly below `minInfeasibleEdges F n` is not in `infeasibleEdgeSet F n`. -/
theorem notMem_infeasibleEdgeSet_of_lt_minInfeasibleEdges {F : GraphClass} {n m : ℕ}
    (hm : m < minInfeasibleEdges F n) : m ∉ infeasibleEdgeSet F n :=
  fun hmem ↦ (not_le_of_gt hm) (minInfeasibleEdges_le hmem)

/-- Any edge count strictly below `minInfeasibleEdges F n` is feasible for `(F, n)`. -/
theorem isFeasiblePair_of_lt_minInfeasibleEdges {F : GraphClass} {n m : ℕ}
    (hm : m < minInfeasibleEdges F n) : IsFeasiblePair F n m := by
  rcases (infeasibleEdgeSet F n).eq_empty_or_nonempty with hemp | hne
  · simp [minInfeasibleEdges_def, hemp] at hm
  · have hle : m ≤ n.choose 2 := hm.le.trans (minInfeasibleEdges_mem hne).1
    by_contra hnot
    exact notMem_infeasibleEdgeSet_of_lt_minInfeasibleEdges hm ⟨hle, hnot⟩

/-- Any member of `infeasibleEdgeSet F n` is at most `maxInfeasibleEdges F n`. -/
theorem le_maxInfeasibleEdges {F : GraphClass} {n m : ℕ} (hm : m ∈ infeasibleEdgeSet F n) :
    m ≤ maxInfeasibleEdges F n :=
  le_csSup (bddAbove_infeasibleEdgeSet F n) hm

/-- When `infeasibleEdgeSet F n` is nonempty, `maxInfeasibleEdges F n` belongs to it. -/
theorem maxInfeasibleEdges_mem {F : GraphClass} {n : ℕ}
    (hne : (infeasibleEdgeSet F n).Nonempty) :
    maxInfeasibleEdges F n ∈ infeasibleEdgeSet F n :=
  Nat.sSup_mem hne (bddAbove_infeasibleEdgeSet F n)

/-- Any edge count above `maxInfeasibleEdges F n` and at most `n.choose 2` is feasible. -/
theorem isFeasiblePair_of_maxInfeasibleEdges_lt {F : GraphClass} {n m : ℕ}
    (hlt : maxInfeasibleEdges F n < m) (hm : m ≤ n.choose 2) : IsFeasiblePair F n m := by
  by_contra hnot
  exact (not_le_of_gt hlt) (le_maxInfeasibleEdges ⟨hm, hnot⟩)

/-- Whenever `infeasibleEdgeSet F n` is nonempty, `minInfeasibleEdges F n ≤ maxInfeasibleEdges F n`.
-/
theorem minInfeasibleEdges_le_maxInfeasibleEdges {F : GraphClass} {n : ℕ}
    (hne : (infeasibleEdgeSet F n).Nonempty) :
    minInfeasibleEdges F n ≤ maxInfeasibleEdges F n :=
  le_maxInfeasibleEdges (minInfeasibleEdges_mem hne)

/-- Inclusion `F₁.Subset F₂` yields `minInfeasibleEdges F₁ n ≤ minInfeasibleEdges F₂ n` when
`infeasibleEdgeSet F₂ n` is nonempty. -/
theorem minInfeasibleEdges_mono {F₁ F₂ : GraphClass} (hF : F₁.Subset F₂) {n : ℕ}
    (hne : (infeasibleEdgeSet F₂ n).Nonempty) :
    minInfeasibleEdges F₁ n ≤ minInfeasibleEdges F₂ n := by
  refine minInfeasibleEdges_le ?_
  have hmem := minInfeasibleEdges_mem hne
  refine ⟨hmem.1, fun ⟨V, _, G, hcard, hFG₁, hm⟩ ↦ hmem.2 ⟨V, _, G, hcard, hF G hFG₁, hm⟩⟩

/-- Inclusion `F₁.Subset F₂` reverses `maxInfeasibleEdges`: `maxInfeasibleEdges F₂ n ≤
maxInfeasibleEdges F₁ n`. -/
theorem maxInfeasibleEdges_anti {F₁ F₂ : GraphClass} (hF : F₁.Subset F₂) (n : ℕ) :
    maxInfeasibleEdges F₂ n ≤ maxInfeasibleEdges F₁ n := by
  rcases (infeasibleEdgeSet F₂ n).eq_empty_or_nonempty with hemp | hne
  · simp [maxInfeasibleEdges_def, hemp]
  · refine le_maxInfeasibleEdges ?_
    have hmem := maxInfeasibleEdges_mem hne
    exact ⟨hmem.1, fun ⟨V, _, G, hcard, hFG₁, hm⟩ ↦ hmem.2 ⟨V, _, G, hcard, hF G hFG₁, hm⟩⟩

end FeasibilityInvariants

/-! ### 2. Family Constructors and Basic Properties -/

section BasicProperties

/-- The graph-complement family $\overline{\mathcal{F}} = \{\overline{G} : G \in \mathcal{F}\}$,
characterized by `G ∈ complClass F ↔ Gᶜ ∈ F`. -/
def complClass (F : GraphClass) : GraphClass := fun ⦃_⦄ G ↦ F Gᶜ

/-- Definitional unfolding of `complClass`. -/
lemma complClass_def (F : GraphClass) : complClass F = fun ⦃_⦄ G ↦ F Gᶜ := rfl

/-- Membership equivalence for `complClass`. -/
@[simp, grind =] lemma complClass_apply (F : GraphClass) {V : Type} (G : SimpleGraph V) :
    complClass F G ↔ F Gᶜ := Iff.rfl

/-- Graph-complementing a class twice recovers the original class. -/
@[simp] lemma complClass_complClass (F : GraphClass) : complClass (complClass F) = F := by
  funext V G
  simp only [complClass, compl_compl]

/-- Complementation preserves being an isomorphism-closed graph class. -/
theorem isGraphClass_complClass {F : GraphClass} (hF : IsGraphClass F) :
    IsGraphClass (complClass F) :=
  fun _ _ _ _ e hG ↦ hF e.compl hG

/-- Complementation preserves being a hereditary graph class. -/
theorem isHereditaryGraphClass_complClass {F : GraphClass} (hF : IsHereditaryGraphClass F) :
    IsHereditaryGraphClass (complClass F) :=
  ⟨isGraphClass_complClass hF.isGraphClass,
    fun _ G s hG ↦ by simpa only [complClass_apply, compl_induce] using hF.induce Gᶜ s hG⟩

/-- The family $\mathcal{F}(H)$ of all induced `H`-free graphs. -/
def inducedFreeClass {W : Type*} (H : SimpleGraph W) : GraphClass :=
  fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H

/-- Definitional unfolding of `inducedFreeClass`. -/
lemma inducedFreeClass_def {W : Type*} (H : SimpleGraph W) :
    inducedFreeClass H = fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H := rfl

/-- Membership equivalence for `inducedFreeClass`. -/
@[simp, grind =] lemma inducedFreeClass_apply {W : Type*} (H : SimpleGraph W) {V : Type}
    (G : SimpleGraph V) : inducedFreeClass H G ↔ G.IsInducedSubgraphFree H := Iff.rfl

/-- Every family `inducedFreeClass H` is a hereditary graph class. -/
theorem isHereditaryGraphClass_inducedFreeClass {W : Type*} (H : SimpleGraph W) :
    IsHereditaryGraphClass (inducedFreeClass H) :=
  ⟨fun _ _ _ _ e hG ↦ (e.isInducedSubgraphFree_iff_left H).mp hG,
    fun _ _ s hG ↦ hG.induce s⟩

/-- Every family `inducedFreeClass H` is an isomorphism-closed graph class. -/
theorem isGraphClass_inducedFreeClass {W : Type*} (H : SimpleGraph W) :
    IsGraphClass (inducedFreeClass H) :=
  (isHereditaryGraphClass_inducedFreeClass H).isGraphClass

/-- The complement family of `inducedFreeClass H` is `inducedFreeClass Hᶜ`. -/
lemma complClass_inducedFreeClass {W : Type*} (H : SimpleGraph W) :
    complClass (inducedFreeClass H) = inducedFreeClass Hᶜ := by
  funext V G
  simp only [complClass_apply, inducedFreeClass_apply]
  rw [← isInducedSubgraphFree_compl_iff G Hᶜ, compl_compl]

/-- Isomorphic forbidden patterns yield the same induced-free graph class. -/
lemma inducedFreeClass_congr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : inducedFreeClass H₁ = inducedFreeClass H₂ := by
  funext V G
  exact propext (Iso.isInducedSubgraphFree_iff_right G e)

/-- The family $\mathcal{F}(H_1, H_2)$ of graphs that are simultaneously induced `H₁`-free and
induced `H₂`-free. -/
def inducedFreePairClass {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    GraphClass :=
  fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H₁ ∧ G.IsInducedSubgraphFree H₂

/-- Definitional unfolding of `inducedFreePairClass`. -/
lemma inducedFreePairClass_def {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    inducedFreePairClass H₁ H₂ =
      fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H₁ ∧ G.IsInducedSubgraphFree H₂ := rfl

/-- Membership equivalence for `inducedFreePairClass`. -/
@[simp, grind =] lemma inducedFreePairClass_apply {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) {V : Type} (G : SimpleGraph V) :
    inducedFreePairClass H₁ H₂ G ↔
      G.IsInducedSubgraphFree H₁ ∧ G.IsInducedSubgraphFree H₂ := Iff.rfl

/-- Every family `inducedFreePairClass H₁ H₂` is a hereditary graph class. -/
theorem isHereditaryGraphClass_inducedFreePairClass {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) : IsHereditaryGraphClass (inducedFreePairClass H₁ H₂) :=
  (isHereditaryGraphClass_inducedFreeClass H₁).inter (isHereditaryGraphClass_inducedFreeClass H₂)

/-- Every family `inducedFreePairClass H₁ H₂` is an isomorphism-closed graph class. -/
theorem isGraphClass_inducedFreePairClass {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) : IsGraphClass (inducedFreePairClass H₁ H₂) :=
  (isHereditaryGraphClass_inducedFreePairClass H₁ H₂).isGraphClass

/-- The complement family of `inducedFreePairClass H₁ H₂` is `inducedFreePairClass H₁ᶜ H₂ᶜ`. -/
lemma complClass_inducedFreePairClass {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) :
    complClass (inducedFreePairClass H₁ H₂) = inducedFreePairClass H₁ᶜ H₂ᶜ := by
  funext V G
  simp only [complClass_apply, inducedFreePairClass_apply]
  have h1 : Gᶜ.IsInducedSubgraphFree H₁ ↔ G.IsInducedSubgraphFree H₁ᶜ := by
    rw [← isInducedSubgraphFree_compl_iff G H₁ᶜ, compl_compl]
  have h2 : Gᶜ.IsInducedSubgraphFree H₂ ↔ G.IsInducedSubgraphFree H₂ᶜ := by
    rw [← isInducedSubgraphFree_compl_iff G H₂ᶜ, compl_compl]
  exact propext (and_congr h1 h2)

/-- The family of all (not necessarily induced) `H`-free graphs. -/
def subgraphFreeClass {W : Type*} (H : SimpleGraph W) : GraphClass :=
  fun ⦃_⦄ G ↦ H.Free G

/-- Definitional unfolding of `subgraphFreeClass`. -/
lemma subgraphFreeClass_def {W : Type*} (H : SimpleGraph W) :
    subgraphFreeClass H = fun ⦃_⦄ G ↦ H.Free G := rfl

/-- Membership equivalence for `subgraphFreeClass`. -/
@[simp, grind =] lemma subgraphFreeClass_apply {W : Type*} (H : SimpleGraph W) {V : Type}
    (G : SimpleGraph V) : subgraphFreeClass H G ↔ H.Free G := Iff.rfl

/-- Every family `subgraphFreeClass H` is an isomorphism-closed graph class. -/
theorem isGraphClass_subgraphFreeClass {W : Type*} (H : SimpleGraph W) :
    IsGraphClass (subgraphFreeClass H) :=
  fun _ _ _ _ e hG ↦ (free_congr .refl e).mp hG

/-- Every family `subgraphFreeClass H` is a hereditary graph class. -/
theorem isHereditaryGraphClass_subgraphFreeClass {W : Type*} (H : SimpleGraph W) :
    IsHereditaryGraphClass (subgraphFreeClass H) :=
  ⟨isGraphClass_subgraphFreeClass H,
    fun _ G s hG hcont ↦ hG (hcont.trans ⟨Copy.induce G s⟩)⟩

/-- Monotonicity of feasibility under class inclusion: if `F ⊆ H` and `F` is feasible, then `H`
is feasible. -/
theorem IsFeasible.mono {F H : GraphClass} (hFH : F.Subset H) (hF : IsFeasible F) :
    IsFeasible H :=
  fun n hn m hm ↦
    let ⟨V, _, G, hcard, hFG, he⟩ := hF n hn m hm
    ⟨V, _, G, hcard, hFH G hFG, he⟩

/-- Contrapositive monotonicity of feasibility: if `F ⊆ H` and `H` is not feasible, then `F` is
not feasible. -/
theorem not_isFeasible_of_subset {F H : GraphClass} (hFH : F.Subset H) (hH : ¬ IsFeasible H) :
    ¬ IsFeasible F :=
  fun hF ↦ hH (hF.mono hFH)

/-- Number of edges in the complement of a finite simple graph `G`. -/
lemma card_edgeFinset_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #Gᶜ.edgeFinset = (Fintype.card V).choose 2 - #G.edgeFinset := by
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := edgeFinset_mono le_top
  have heq : Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v
    simp [compl_adj]
  rw [heq, Finset.card_sdiff_of_subset hsub, card_edgeFinset_top_eq_card_choose_two]

/-- Number of edges (as `Nat.card Gᶜ.edgeSet`) in the complement of a finite simple graph `G`. -/
lemma natCard_edgeSet_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Nat.card Gᶜ.edgeSet = (Fintype.card V).choose 2 - Nat.card G.edgeSet := by
  classical
  rw [natCard_edgeSet_eq_card_edgeFinset, natCard_edgeSet_eq_card_edgeFinset,
    card_edgeFinset_compl]

/-- Feasibility of `(n, m)` in `complClass F` is equivalent to feasibility of
`(n, n.choose 2 - m)` in `F` whenever `m ≤ n.choose 2`. -/
theorem isFeasiblePair_complClass_iff {F : GraphClass} {n m : ℕ} (hm : m ≤ n.choose 2) :
    IsFeasiblePair (complClass F) n m ↔ IsFeasiblePair F n (n.choose 2 - m) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨V, _, G, hcard, hFG, hedge⟩
    refine ⟨V, inferInstance, Gᶜ, hcard, hFG, ?_⟩
    rw [natCard_edgeSet_compl, hcard, hedge]
  · rintro ⟨V, _, G, hcard, hFG, hedge⟩
    refine ⟨V, inferInstance, Gᶜ, hcard, ?_, ?_⟩
    · simpa [complClass_apply] using hFG
    · rw [natCard_edgeSet_compl, hcard, hedge]
      omega

/-- A graph class `F` is feasible if and only if its complement class `complClass F` is
feasible. -/
theorem isFeasible_complClass_iff (F : GraphClass) :
    IsFeasible (complClass F) ↔ IsFeasible F := by
  constructor
  · intro hc n hn m hm
    have hm' : n.choose 2 - m ≤ n.choose 2 := Nat.sub_le _ _
    have hpair := (isFeasiblePair_complClass_iff hm').mp (hc n hn (n.choose 2 - m) hm')
    rwa [Nat.sub_sub_self hm] at hpair
  · intro h n hn m hm
    exact (isFeasiblePair_complClass_iff hm).mpr (h n hn (n.choose 2 - m) (Nat.sub_le _ _))

/-- Feasibility of `inducedFreeClass Hᶜ` is equivalent to feasibility of `inducedFreeClass H`. -/
theorem isFeasible_inducedFreeClass_compl_iff {W : Type*} (H : SimpleGraph W) :
    IsFeasible (inducedFreeClass Hᶜ) ↔ IsFeasible (inducedFreeClass H) := by
  rw [← complClass_inducedFreeClass, isFeasible_complClass_iff]

/-- Feasibility of `inducedFreePairClass H₁ᶜ H₂ᶜ` is equivalent to feasibility of
`inducedFreePairClass H₁ H₂`. -/
theorem isFeasible_inducedFreePairClass_compl_iff {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) :
    IsFeasible (inducedFreePairClass H₁ᶜ H₂ᶜ) ↔ IsFeasible (inducedFreePairClass H₁ H₂) := by
  rw [← complClass_inducedFreePairClass, isFeasible_complClass_iff]

/-- Minimum infeasible edge count for `complClass F` equals `n.choose 2 - maxInfeasibleEdges F n`
when `infeasibleEdgeSet F n` is nonempty. -/
theorem minInfeasibleEdges_complClass {F : GraphClass} {n : ℕ}
    (hne : (infeasibleEdgeSet F n).Nonempty) :
    minInfeasibleEdges (complClass F) n = n.choose 2 - maxInfeasibleEdges F n := by
  have hM := maxInfeasibleEdges_mem hne
  have hcM : n.choose 2 - maxInfeasibleEdges F n ∈ infeasibleEdgeSet (complClass F) n := by
    refine ⟨Nat.sub_le _ _, ?_⟩
    rw [isFeasiblePair_complClass_iff (Nat.sub_le _ _), Nat.sub_sub_self hM.1]
    exact hM.2
  refine le_antisymm (minInfeasibleEdges_le hcM) ?_
  have hne' : (infeasibleEdgeSet (complClass F) n).Nonempty := ⟨_, hcM⟩
  have hm := minInfeasibleEdges_mem hne'
  have hcm : n.choose 2 - minInfeasibleEdges (complClass F) n ∈ infeasibleEdgeSet F n := by
    refine ⟨Nat.sub_le _ _, ?_⟩
    have := hm.2
    rwa [isFeasiblePair_complClass_iff hm.1] at this
  have hle : n.choose 2 - minInfeasibleEdges (complClass F) n ≤ maxInfeasibleEdges F n :=
    le_maxInfeasibleEdges hcm
  have := hm.1
  omega

/-- Maximum infeasible edge count for `complClass F` equals `n.choose 2 - minInfeasibleEdges F n`
when `infeasibleEdgeSet F n` is nonempty. -/
theorem maxInfeasibleEdges_complClass {F : GraphClass} {n : ℕ}
    (hne : (infeasibleEdgeSet F n).Nonempty) :
    maxInfeasibleEdges (complClass F) n = n.choose 2 - minInfeasibleEdges F n := by
  have hm := minInfeasibleEdges_mem hne
  have hcm : n.choose 2 - minInfeasibleEdges F n ∈ infeasibleEdgeSet (complClass F) n := by
    refine ⟨Nat.sub_le _ _, ?_⟩
    rw [isFeasiblePair_complClass_iff (Nat.sub_le _ _), Nat.sub_sub_self hm.1]
    exact hm.2
  refine le_antisymm ?_ (le_maxInfeasibleEdges hcm)
  have hne' : (infeasibleEdgeSet (complClass F) n).Nonempty := ⟨_, hcm⟩
  have hM := maxInfeasibleEdges_mem hne'
  have hcM : n.choose 2 - maxInfeasibleEdges (complClass F) n ∈ infeasibleEdgeSet F n := by
    refine ⟨Nat.sub_le _ _, ?_⟩
    have := hM.2
    rwa [isFeasiblePair_complClass_iff hM.1] at this
  have hle : minInfeasibleEdges F n ≤ n.choose 2 - maxInfeasibleEdges (complClass F) n :=
    minInfeasibleEdges_le hcM
  have := hM.1
  omega

/-- If `H` is an induced subgraph of `G` and `inducedFreeClass H` is feasible, then
`inducedFreeClass G` is feasible. -/
theorem IsFeasible.inducedFreeClass_of_isIndContained {W₁ W₂ : Type*}
    {H : SimpleGraph W₁} {G : SimpleGraph W₂} (hHG : H ⊴ G)
    (hH : IsFeasible (inducedFreeClass H)) : IsFeasible (inducedFreeClass G) :=
  hH.mono fun _ _ hP ↦ hP.mono_right hHG

/-- If `H` is an induced subgraph of `G` and `inducedFreeClass G` is not feasible, then
`inducedFreeClass H` is not feasible. -/
theorem not_isFeasible_inducedFreeClass_of_isIndContained {W₁ W₂ : Type*}
    {H : SimpleGraph W₁} {G : SimpleGraph W₂} (hHG : H ⊴ G)
    (hG : ¬ IsFeasible (inducedFreeClass G)) : ¬ IsFeasible (inducedFreeClass H) :=
  fun hH ↦ hG (hH.inducedFreeClass_of_isIndContained hHG)

end BasicProperties

/-! ### 3. Introduction Examples: Connected Graphs and Turán Numbers -/

section IntroExamples

/-- The class of all connected simple graphs. -/
def connectedClass : GraphClass := fun ⦃_⦄ G ↦ G.Connected

/-- Definitional unfolding of `connectedClass`. -/
lemma connectedClass_def : connectedClass = fun ⦃_⦄ G ↦ G.Connected := rfl

/-- Membership equivalence for `connectedClass`. -/
@[simp, grind =] lemma connectedClass_apply {V : Type} (G : SimpleGraph V) :
    connectedClass G ↔ G.Connected := Iff.rfl

/-- `connectedClass` is an isomorphism-closed graph class. -/
theorem isGraphClass_connectedClass : IsGraphClass connectedClass :=
  fun _ _ _ _ e hG ↦ e.connected_iff.mp hG

/-- For `n ≥ 1` and `m ≤ n.choose 2`, `(n, m)` is feasible for `connectedClass` if and only if
`n - 1 ≤ m`. -/
theorem isFeasiblePair_connectedClass_iff {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) :
    IsFeasiblePair connectedClass n m ↔ n - 1 ≤ m := by
  constructor
  · rintro ⟨V, _, G, hcard, hconn, hedge⟩
    have hle := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, hcard, hedge] at hle
    omega
  · intro hle
    classical
    let v₀ : Fin n := ⟨0, hn⟩
    let T₀ : SimpleGraph (Fin n) := starGraph v₀
    let K : SimpleGraph (Fin n) := ⊤
    have hT₀_tree : T₀.IsTree := isTree_starGraph v₀
    have hT₀_card : #T₀.edgeFinset = n - 1 := by
      have h := hT₀_tree.card_edgeFinset
      rw [Fintype.card_fin] at h
      omega
    have hT₀_sub : T₀.edgeFinset ⊆ K.edgeFinset := edgeFinset_mono le_top
    have hdiff_card : #(K.edgeFinset \ T₀.edgeFinset) = n.choose 2 - (n - 1) := by
      rw [Finset.card_sdiff_of_subset hT₀_sub, card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin, hT₀_card]
    have hk : m - (n - 1) ≤ #(K.edgeFinset \ T₀.edgeFinset) := by rw [hdiff_card]; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hk
    let G : SimpleGraph (Fin n) := T₀ ⊔ fromEdgeSet (S : Set (Sym2 (Fin n)))
    have hS_diag : Disjoint (S : Set (Sym2 (Fin n))) Sym2.diagSet := by
      rw [Set.disjoint_left]
      intro e he hdiag
      have heK : e ∈ K.edgeSet := mem_edgeFinset.mp (Finset.sdiff_subset (hSsub he))
      exact K.not_isDiag_of_mem_edgeSet heK hdiag
    have hF_edge : (fromEdgeSet (S : Set (Sym2 (Fin n)))).edgeFinset = S := by
      ext e
      simp [edgeSet_fromEdgeSet, hS_diag.sdiff_eq_left]
    have hdisj : Disjoint T₀.edgeFinset S := by
      rw [Finset.disjoint_right]
      intro e he
      exact (Finset.mem_sdiff.mp (hSsub he)).2
    have hG_card : #G.edgeFinset = m := by
      simp only [G, edgeFinset_sup, hF_edge, Finset.card_union_of_disjoint hdisj, hT₀_card, hScard]
      omega
    refine ⟨Fin n, inferInstance, G, Fintype.card_fin n, ?_, ?_⟩
    · exact (connected_starGraph v₀).mono le_sup_left
    · rw [natCard_edgeSet_eq_card_edgeFinset]
      convert hG_card

private lemma sub_two_le_choose_two {n : ℕ} (hn : 2 ≤ n) : n - 2 ≤ n.choose 2 := by
  have h := (starGraph (⟨0, by omega⟩ : Fin n)).card_edgeFinset_le_card_choose_two
  have ht : (starGraph (⟨0, by omega⟩ : Fin n)).IsTree := isTree_starGraph _
  have hc := ht.card_edgeFinset
  rw [Fintype.card_fin] at h hc
  omega

/-- For `n ≥ 2`, the infeasible edge counts for `connectedClass` are precisely `0, ..., n - 2`. -/
theorem infeasibleEdgeSet_connectedClass {n : ℕ} (hn : 2 ≤ n) :
    infeasibleEdgeSet connectedClass n = Set.Iic (n - 2) := by
  ext m
  simp only [mem_infeasibleEdgeSet, Set.mem_Iic]
  constructor
  · rintro ⟨hm, hnot⟩
    rw [isFeasiblePair_connectedClass_iff (by omega) hm] at hnot
    omega
  · intro hm
    have hle : m ≤ n.choose 2 := hm.trans (sub_two_le_choose_two hn)
    refine ⟨hle, ?_⟩
    rw [isFeasiblePair_connectedClass_iff (by omega) hle]
    omega

/-- For `n ≥ 2`, `minInfeasibleEdges connectedClass n = 0`. -/
theorem minInfeasibleEdges_connectedClass {n : ℕ} (hn : 2 ≤ n) :
    minInfeasibleEdges connectedClass n = 0 := by
  have hmem : (0 : ℕ) ∈ infeasibleEdgeSet connectedClass n := by
    rw [infeasibleEdgeSet_connectedClass hn]
    exact Nat.zero_le _
  exact Nat.eq_zero_of_le_zero (minInfeasibleEdges_le hmem)

/-- For `n ≥ 2`, `maxInfeasibleEdges connectedClass n = n - 2`. -/
theorem maxInfeasibleEdges_connectedClass {n : ℕ} (hn : 2 ≤ n) :
    maxInfeasibleEdges connectedClass n = n - 2 := by
  rw [maxInfeasibleEdges_def, infeasibleEdgeSet_connectedClass hn]
  exact csSup_Iic

/-- The class of connected graphs is not feasible (witnessed at `(n, m) = (2, 0)`). -/
theorem not_isFeasible_connectedClass : ¬ IsFeasible connectedClass := by
  intro h
  have hpair := h 2 (by omega) 0 (by decide)
  rw [isFeasiblePair_connectedClass_iff (by omega) (by decide)] at hpair
  omega

/-- **Turán number via feasibility**: if `H ≠ ⊥` and `infeasibleEdgeSet (subgraphFreeClass H) n`
is nonempty, then `extremalNumber n H = minInfeasibleEdges (subgraphFreeClass H) n - 1`. -/
theorem extremalNumber_eq_minInfeasibleEdges_sub_one {W : Type*} {H : SimpleGraph W}
    (hH : H ≠ ⊥) {n : ℕ} (hne : (infeasibleEdgeSet (subgraphFreeClass H) n).Nonempty) :
    extremalNumber n H = minInfeasibleEdges (subgraphFreeClass H) n - 1 := by
  classical
  have hmem := minInfeasibleEdges_mem hne
  have hzero_feas : IsFeasiblePair (subgraphFreeClass H) n 0 := by
    refine ⟨Fin n, inferInstance, ⊥, Fintype.card_fin n, free_bot hH, ?_⟩
    simp
  have hf_pos : 1 ≤ minInfeasibleEdges (subgraphFreeClass H) n := by
    by_contra hlt
    have h0 : minInfeasibleEdges (subgraphFreeClass H) n = 0 := by omega
    rw [h0] at hmem
    exact hmem.2 hzero_feas
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hGfree
    by_contra hgt
    rw [Fintype.card_fin] at hgt
    have hle : minInfeasibleEdges (subgraphFreeClass H) n ≤ #G.edgeFinset := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
    let G' : SimpleGraph (Fin n) := fromEdgeSet (S : Set (Sym2 (Fin n)))
    have hG'_le : G' ≤ G := by
      rw [fromEdgeSet_le]
      exact (Set.sdiff_subset).trans (by simpa [← coe_edgeFinset] using hSsub)
    have hS_diag : Disjoint (S : Set (Sym2 (Fin n))) Sym2.diagSet := by
      rw [Set.disjoint_left]
      intro e he hdiag
      exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hSsub he)) hdiag
    have hG'_card : #G'.edgeFinset = minInfeasibleEdges (subgraphFreeClass H) n := by
      have heq : G'.edgeFinset = S := by
        ext e
        simp [G', edgeSet_fromEdgeSet, hS_diag.sdiff_eq_left]
      rw [heq, hScard]
    have hG'_free : H.Free G' := fun hc ↦ hGfree (hc.trans (IsContained.of_le hG'_le))
    exact hmem.2 ⟨Fin n, inferInstance, G', Fintype.card_fin n, hG'_free,
      by rw [natCard_edgeSet_eq_card_edgeFinset]; convert hG'_card⟩
  · have hpred : IsFeasiblePair (subgraphFreeClass H) n
        (minInfeasibleEdges (subgraphFreeClass H) n - 1) :=
      isFeasiblePair_of_lt_minInfeasibleEdges (by omega)
    rw [isFeasiblePair_iff_exists_fin (isGraphClass_subgraphFreeClass H)] at hpred
    obtain ⟨G, hGfree, hedge⟩ := hpred
    rw [← hedge, natCard_edgeSet_eq_card_edgeFinset]
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hGfree

end IntroExamples

/-! ### 4. The Trivial Non-Feasible Family (`TNF`) and Core Graph Constructions -/

section TNFAndConstructions

/-- The complete graph on `Fin k` with the single edge `s(0, 1)` deleted (`K_k \ K_2` when
`2 ≤ k`). -/
def cliqueMinusEdge (k : ℕ) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
  symm.symm _ _ h := ⟨h.1.symm, fun h' ↦ h.2 (h'.elim (fun h1 ↦ Or.inr h1.symm)
    (fun h2 ↦ Or.inl h2.symm))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `cliqueMinusEdge` adjacency. -/
lemma cliqueMinusEdge_def (k : ℕ) :
    (cliqueMinusEdge k).Adj =
      fun u v ↦ u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) := rfl

/-- Adjacency equivalence for `cliqueMinusEdge`. -/
@[simp, grind =] lemma cliqueMinusEdge_adj (k : ℕ) (u v : Fin k) :
    (cliqueMinusEdge k).Adj u v ↔
      u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) := Iff.rfl

/-- Decidable adjacency instance for `cliqueMinusEdge`. -/
instance instDecidableRelCliqueMinusEdge (k : ℕ) : DecidableRel (cliqueMinusEdge k).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))))

/-- For `2 ≤ k`, `cliqueMinusEdge k` equals `(⊤ : SimpleGraph (Fin k))` minus the edge
`s(0, 1)`. -/
lemma cliqueMinusEdge_eq_deleteEdges {k : ℕ} (hk : 2 ≤ k) :
    cliqueMinusEdge k =
      (⊤ : SimpleGraph (Fin k)).deleteEdges {s(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
  ext u v
  simp only [cliqueMinusEdge_adj, deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff,
    Fin.ext_iff]

/-- For `2 ≤ k`, `cliqueMinusEdge k` has `k.choose 2 - 1` edges. -/
theorem card_edgeFinset_cliqueMinusEdge {k : ℕ} (hk : 2 ≤ k) :
    #(cliqueMinusEdge k).edgeFinset = k.choose 2 - 1 := by
  let e : Sym2 (Fin k) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  have he_mem : e ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet, top_adj]
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  have hedge : (cliqueMinusEdge k).edgeFinset = (⊤ : SimpleGraph (Fin k)).edgeFinset \ {e} := by
    ext x
    induction x using Sym2.ind with | _ u v
    simp only [mem_edgeFinset, mem_edgeSet, cliqueMinusEdge_adj, Finset.mem_sdiff,
      top_adj, Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff, e]
  rw [hedge, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he_mem),
    Finset.card_singleton, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- For `2 ≤ k`, `Nat.card (cliqueMinusEdge k).edgeSet = k.choose 2 - 1`. -/
theorem natCard_edgeSet_cliqueMinusEdge {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (cliqueMinusEdge k).edgeSet = k.choose 2 - 1 := by
  rw [natCard_edgeSet_eq_card_edgeFinset, card_edgeFinset_cliqueMinusEdge hk]

/-- For `2 ≤ k`, the complement `(cliqueMinusEdge k)ᶜ` has `1` edge. -/
theorem card_edgeFinset_compl_cliqueMinusEdge {k : ℕ} (hk : 2 ≤ k) :
    #(cliqueMinusEdge k)ᶜ.edgeFinset = 1 := by
  rw [card_edgeFinset_compl, Fintype.card_fin, card_edgeFinset_cliqueMinusEdge hk]
  have hpos : 1 ≤ k.choose 2 := by
    have : (1 : ℕ) = (2 : ℕ).choose 2 := by decide
    rw [this]
    exact Nat.choose_le_choose 2 hk
  omega

/-- The trivial non-feasible family
$\mathrm{TNF} = \{K_k, K_k \setminus K_2, \overline{K_k}, \overline{K_k \setminus K_2}\}$ for
$k \ge 2$. -/
def InTNF {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧
    (Nonempty (G ≃g (⊤ : SimpleGraph (Fin k))) ∨
      Nonempty (G ≃g cliqueMinusEdge k) ∨
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin k))) ∨
      Nonempty (G ≃g (cliqueMinusEdge k)ᶜ))

/-- Definitional unfolding of `InTNF`. -/
lemma inTNF_def {W : Type*} (G : SimpleGraph W) :
    InTNF G ↔ ∃ k : ℕ, 2 ≤ k ∧
      (Nonempty (G ≃g (⊤ : SimpleGraph (Fin k))) ∨
        Nonempty (G ≃g cliqueMinusEdge k) ∨
        Nonempty (G ≃g (⊥ : SimpleGraph (Fin k))) ∨
        Nonempty (G ≃g (cliqueMinusEdge k)ᶜ)) := Iff.rfl

/-- Membership in `InTNF` is preserved under graph isomorphism. -/
theorem InTNF.of_iso {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) (h : InTNF G₁) : InTNF G₂ := by
  obtain ⟨k, hk, hiso⟩ := h
  refine ⟨k, hk, ?_⟩
  rcases hiso with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Or.inl ⟨e.symm.trans f⟩
  · exact Or.inr (Or.inl ⟨e.symm.trans f⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e.symm.trans f⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e.symm.trans f⟩))

/-- Graph isomorphisms preserve and reflect `InTNF`. -/
theorem Iso.inTNF_iff {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) : InTNF G₁ ↔ InTNF G₂ :=
  ⟨InTNF.of_iso e, InTNF.of_iso e.symm⟩

/-- `InTNF` is closed under graph complementation. -/
theorem inTNF_compl_iff {W : Type*} (G : SimpleGraph W) : InTNF Gᶜ ↔ InTNF G := by
  have hdir : ∀ (H : SimpleGraph W), InTNF H → InTNF Hᶜ := by
    rintro H ⟨k, hk, hiso⟩
    refine ⟨k, hk, ?_⟩
    rcases hiso with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · refine Or.inr (Or.inr (Or.inl ⟨?_⟩))
      simpa only [compl_top] using f.compl
    · exact Or.inr (Or.inr (Or.inr ⟨f.compl⟩))
    · refine Or.inl ⟨?_⟩
      simpa only [compl_bot] using f.compl
    · refine Or.inr (Or.inl ⟨?_⟩)
      simpa only [compl_compl] using f.compl
  exact ⟨fun h ↦ compl_compl G ▸ hdir Gᶜ h, hdir G⟩

private lemma not_isFeasible_inducedFreeClass_top (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsFeasible (inducedFreeClass (⊤ : SimpleGraph (Fin k))) := by
  intro hfeas
  obtain ⟨P, hPfree, hedge⟩ :=
    (isFeasiblePair_iff_exists_fin (isGraphClass_inducedFreeClass _) k (k.choose 2)).mp
      (hfeas k (by omega) (k.choose 2) le_rfl)
  classical
  have hPcard : #P.edgeFinset = k.choose 2 := by
    rw [← natCard_edgeSet_eq_card_edgeFinset, hedge]
  have hPeq : P.edgeFinset = (⊤ : SimpleGraph (Fin k)).edgeFinset :=
    Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) (by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, hPcard])
  have htop : P = ⊤ := edgeFinset_inj.mp hPeq
  rw [htop] at hPfree
  exact hPfree ⟨Embedding.refl⟩

private lemma not_isFeasible_inducedFreeClass_cliqueMinusEdge (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsFeasible (inducedFreeClass (cliqueMinusEdge k)) := by
  intro hfeas
  obtain ⟨P, hPfree, hedge⟩ :=
    (isFeasiblePair_iff_exists_fin (isGraphClass_inducedFreeClass _) k (k.choose 2 - 1)).mp
      (hfeas k (by omega) (k.choose 2 - 1) (Nat.sub_le _ _))
  classical
  have hPcard : #P.edgeFinset = k.choose 2 - 1 := by
    rw [← natCard_edgeSet_eq_card_edgeFinset, hedge]
  have hsub : P.edgeFinset ⊆ (⊤ : SimpleGraph (Fin k)).edgeFinset := edgeFinset_mono le_top
  have hpos : 1 ≤ k.choose 2 := by
    have : (1 : ℕ) = (2 : ℕ).choose 2 := by decide
    rw [this]
    exact Nat.choose_le_choose 2 hk
  have hdiff_card : #((⊤ : SimpleGraph (Fin k)).edgeFinset \ P.edgeFinset) = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin, hPcard]
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff_card
  induction e using Sym2.ind with | _ u v
  have huv_mem : s(u, v) ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset \ P.edgeFinset := by
    rw [he]; exact Finset.mem_singleton_self _
  have huv_ne : u ≠ v := by
    have htop := (Finset.mem_sdiff.mp huv_mem).1
    rw [mem_edgeFinset, mem_edgeSet, top_adj] at htop
    exact htop
  have hP_eq : ∀ x y : Fin k, P.Adj x y ↔ x ≠ y ∧ s(x, y) ≠ s(u, v) := by
    intro x y
    constructor
    · intro hxy
      refine ⟨P.ne_of_adj hxy, fun heq ↦ ?_⟩
      have hmem : s(u, v) ∈ P.edgeFinset := by rw [← heq, mem_edgeFinset]; exact hxy
      exact (Finset.mem_sdiff.mp huv_mem).2 hmem
    · rintro ⟨hxy, hne⟩
      by_contra hnot
      have hmem : s(x, y) ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset \ P.edgeFinset := by
        rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, top_adj, mem_edgeFinset, mem_edgeSet]
        exact ⟨hxy, hnot⟩
      rw [he, Finset.mem_singleton] at hmem
      exact hne hmem
  let z₀ : Fin k := ⟨0, by omega⟩
  let z₁ : Fin k := ⟨1, by omega⟩
  have hz_ne : z₀ ≠ z₁ := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let σ₁ : Equiv.Perm (Fin k) := Equiv.swap z₀ u
  have hσ₁0 : σ₁ z₀ = u := Equiv.swap_apply_left z₀ u
  have hσ₁1_ne : σ₁ z₁ ≠ u := by
    rw [← hσ₁0]
    exact σ₁.injective.ne hz_ne.symm
  let σ₂ : Equiv.Perm (Fin k) := Equiv.swap (σ₁ z₁) v
  let σ : Fin k ≃ Fin k := σ₁.trans σ₂
  have hσ0 : σ z₀ = u := by
    simp only [σ, Equiv.trans_apply, hσ₁0, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne hσ₁1_ne.symm huv_ne
  have hσ1 : σ z₁ = v := by
    simp only [σ, Equiv.trans_apply, σ₂]
    exact Equiv.swap_apply_left (σ₁ z₁) v
  have hiso : cliqueMinusEdge k ≃g P :=
    { toEquiv := σ
      map_rel_iff' := fun {a b} ↦ by
        rw [hP_eq (σ a) (σ b), cliqueMinusEdge_adj, σ.injective.ne_iff]
        apply and_congr_right
        intro _
        rw [not_iff_not, Sym2.eq_iff, ← hσ0, ← hσ1]
        simp only [σ.injective.eq_iff, Fin.ext_iff, z₀, z₁] }
  exact hPfree ⟨hiso.toEmbedding⟩

/-- Every graph in `InTNF` generates a non-feasible family `inducedFreeClass G`. -/
theorem not_isFeasible_inducedFreeClass_of_inTNF {W : Type*} {G : SimpleGraph W} (hG : InTNF G) :
    ¬ IsFeasible (inducedFreeClass G) := by
  obtain ⟨k, hk, hiso⟩ := hG
  rcases hiso with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · rw [inducedFreeClass_congr f]
    exact not_isFeasible_inducedFreeClass_top k hk
  · rw [inducedFreeClass_congr f]
    exact not_isFeasible_inducedFreeClass_cliqueMinusEdge k hk
  · rw [inducedFreeClass_congr f, ← isFeasible_inducedFreeClass_compl_iff, compl_bot]
    exact not_isFeasible_inducedFreeClass_top k hk
  · rw [inducedFreeClass_congr f, ← isFeasible_inducedFreeClass_compl_iff, compl_compl]
    exact not_isFeasible_inducedFreeClass_cliqueMinusEdge k hk

/-- The graph $H(p, q, r) = (K_p \setminus K_{1, q}) \cup r K_1$ on `Fin p ⊕ Fin r`: on `Fin p`,
the edges between vertex `0` and vertices `j` with `1 ≤ j.val ≤ q` are removed from `⊤`, and
`Fin r` forms an independent set disjoint from `Fin p`. -/
def hGraph (p q r : ℕ) : SimpleGraph (Fin p ⊕ Fin r) where
  Adj
    | .inl i, .inl j =>
        i ≠ j ∧ ¬ ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ q) ∨
          (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ q))
    | _, _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦ ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩
    | .inl _, .inr _ => False.elim
    | .inr _, .inl _ => False.elim
    | .inr _, .inr _ => False.elim
  loopless := ⟨fun | .inl _ => fun h ↦ h.1 rfl | .inr _ => False.elim⟩

/-- Definitional unfolding of `hGraph` adjacency. -/
lemma hGraph_def (p q r : ℕ) (x y : Fin p ⊕ Fin r) :
    (hGraph p q r).Adj x y ↔ match x, y with
      | .inl i, .inl j =>
          i ≠ j ∧ ¬ ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ q) ∨
            (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ q))
      | _, _ => False := by
  cases x <;> cases y <;> rfl

/-- Decidable adjacency instance for `hGraph`. -/
instance instDecidableRelHGraph (p q r : ℕ) : DecidableRel (hGraph p q r).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable
      (i ≠ j ∧ ¬ ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ q) ∨
        (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ q))))
  | .inl _, .inr _ => isFalse id
  | .inr _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- General adjacency characterization for `hGraph`. -/
lemma hGraph_adj (p q r : ℕ) (x y : Fin p ⊕ Fin r) :
    (hGraph p q r).Adj x y ↔
      ∃ (i j : Fin p), x = .inl i ∧ y = .inl j ∧ i ≠ j ∧
        ¬ ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ q) ∨ (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ q)) := by
  cases x <;> cases y <;> simp [hGraph_def]

/-- Adjacency in `hGraph p q r` between two left-component vertices. -/
@[simp, grind =] lemma hGraph_adj_inl (p q r : ℕ) (i j : Fin p) :
    (hGraph p q r).Adj (.inl i) (.inl j) ↔
      i ≠ j ∧ ¬ ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ q) ∨
        (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ q)) := Iff.rfl

/-- Right-component vertices in `hGraph p q r` have no edges between them. -/
@[simp] lemma hGraph_adj_inr (p q r : ℕ) (i j : Fin r) :
    ¬ (hGraph p q r).Adj (.inr i) (.inr j) := id

/-- Left-component and right-component vertices in `hGraph p q r` are never adjacent. -/
@[simp] lemma hGraph_adj_inl_inr (p q r : ℕ) (i : Fin p) (j : Fin r) :
    ¬ (hGraph p q r).Adj (.inl i) (.inr j) := id

/-- Right-component and left-component vertices in `hGraph p q r` are never adjacent. -/
@[simp] lemma hGraph_adj_inr_inl (p q r : ℕ) (i : Fin r) (j : Fin p) :
    ¬ (hGraph p q r).Adj (.inr i) (.inl j) := id

/-- When `q = 0`, `hGraph p 0 r` is the disjoint union `(⊤ : SimpleGraph (Fin p)) ⊕g ⊥`. -/
lemma hGraph_zero_eq_top_sum_bot (p r : ℕ) :
    hGraph p 0 r = (⊤ : SimpleGraph (Fin p)) ⊕g (⊥ : SimpleGraph (Fin r)) := by
  ext (i | i) (j | j) <;> simp; omega

/-- `hGraph p 1 0` is isomorphic to `cliqueMinusEdge p`. -/
def hGraphOneZeroIsoCliqueMinusEdge (p : ℕ) : hGraph p 1 0 ≃g cliqueMinusEdge p where
  toEquiv := Equiv.sumEmpty (Fin p) (Fin 0)
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j
    · change (cliqueMinusEdge p).Adj i j ↔ (hGraph p 1 0).Adj (.inl i) (.inl j)
      rw [cliqueMinusEdge_adj, hGraph_adj_inl]
      apply and_congr_right; intro _
      rw [not_iff_not]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr ⟨h2, by omega, by omega⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨by omega, h1⟩
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

/-- For `1 ≤ p`, deleting all `p - 1` edges incident to vertex `0` leaves `H(p, p - 1, r)`
isomorphic to `H(p - 1, 0, r + 1)`. -/
def hGraphSubOneIso (p r : ℕ) (hp : 1 ≤ p) :
    hGraph p (p - 1) r ≃g hGraph (p - 1) 0 (r + 1) where
  toFun
    | .inl i => if hi : i.val = 0 then .inr (Fin.last r) else .inl ⟨i.val - 1, by omega⟩
    | .inr k => .inr (Fin.castSucc k)
  invFun
    | .inl a => .inl ⟨a.val + 1, by omega⟩
    | .inr b => if hb : b.val < r then .inr ⟨b.val, hb⟩ else .inl ⟨0, hp⟩
  left_inv x := by
    rcases x with i | k
    · by_cases hi : i.val = 0
      · simp [hi, Fin.ext_iff]
      · simp [hi, Fin.ext_iff]; omega
    · simp
  right_inv y := by
    rcases y with a | b
    · simp
    · by_cases hb : b.val < r
      · simp [hb]
      · have hlast : b = Fin.last r := Fin.ext (by simp [Fin.val_last]; omega)
        simp [hlast]
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    rcases x with i | k <;> rcases y with j | l <;> dsimp only
    · split_ifs with hi hj1 hj2
      · have hij : i = j := Fin.ext (by omega)
        simp [hij]
      · have hne : i ≠ j := fun h ↦ hj1 (h ▸ hi)
        have hjle : 1 ≤ j.val ∧ j.val ≤ p - 1 := by omega
        simp [hi, hne, hjle]
      · have hne : i ≠ j := fun h ↦ hi (h ▸ hj2)
        have hile : 1 ≤ i.val ∧ i.val ≤ p - 1 := by omega
        simp [hj2, hne, hile]
      · simp only [hGraph_adj_inl]
        constructor
        · rintro ⟨hne, -⟩
          refine ⟨fun heq ↦ hne (Fin.ext (congrArg (· - 1) (congrArg Fin.val heq))), fun hbad ↦ ?_⟩
          rcases hbad with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rintro ⟨hne, -⟩
          refine ⟨fun heq ↦ hne (Fin.ext (by
            have hv : i.val - 1 = j.val - 1 := congrArg Fin.val heq; omega)), fun hbad ↦ ?_⟩
          rcases hbad with ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ <;> omega
    · split_ifs <;> simp
    · split_ifs <;> simp
    · simp

/-- When `q = 0`, `hGraph p 0 r` has `p.choose 2` edges for all `p, r : ℕ`. -/
theorem card_edgeFinset_hGraph_zero (p r : ℕ) : #(hGraph p 0 r).edgeFinset = p.choose 2 := by
  classical
  rw [← natCard_edgeSet_eq_card_edgeFinset, hGraph_zero_eq_top_sum_bot,
    Nat.card_congr (edgeSetSumEquiv (G := (⊤ : SimpleGraph (Fin p)))
      (H := (⊥ : SimpleGraph (Fin r))))]
  have hempty : IsEmpty (⊥ : SimpleGraph (Fin r)).edgeSet := by
    rw [edgeSet_bot]; exact Set.isEmpty_coe_sort.mpr rfl
  rw [Nat.card_sum, Nat.card_eq_zero.mpr (Or.inl hempty), add_zero,
    natCard_edgeSet_eq_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- For `1 ≤ p` and `q ≤ p - 1`, `hGraph p q r` has `p.choose 2 - q` edges. -/
theorem card_edgeFinset_hGraph {p q r : ℕ} (hp : 1 ≤ p) (hq : q ≤ p - 1) :
    #(hGraph p q r).edgeFinset = p.choose 2 - q := by
  classical
  let K : SimpleGraph (Fin p ⊕ Fin r) := hGraph p 0 r
  let J : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.val ∧ j.val ≤ q
  let D : Finset (Sym2 (Fin p ⊕ Fin r)) :=
    J.image fun j ↦ s(Sum.inl ⟨0, hp⟩, Sum.inl j)
  have hJ_card : #J = q := by
    have he : Fin q ≃ {j : Fin p // j ∈ J} :=
      { toFun := fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by simp [J]⟩
        invFun := fun j ↦ ⟨j.1.val - 1, by
          have hj := j.2
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          omega⟩
        left_inv := fun i ↦ Fin.ext (by simp)
        right_inv := fun j ↦ Subtype.ext (Fin.ext (by
          have hj := j.2
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          dsimp; omega)) }
    rw [← Fintype.card_coe J, ← Fintype.card_congr he, Fintype.card_fin]
  have hD_inj : Set.InjOn (fun j : Fin p ↦ s(Sum.inl (β := Fin r) ⟨0, hp⟩, Sum.inl j)) J := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, J] at ha hb
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h2
    · exfalso; have h0 := congrArg Fin.val (Sum.inl.inj h1); dsimp at h0; omega
  have hD_card : #D = q := by rw [Finset.card_image_of_injOn hD_inj, hJ_card]
  have hD_sub : D ⊆ K.edgeFinset := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, J] at hj
    rw [mem_edgeFinset, mem_edgeSet]
    simp only [K, hGraph_adj_inl, ne_eq, Fin.ext_iff]
    refine ⟨by omega, fun hbad ↦ by rcases hbad with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩
  have hedge : (hGraph p q r).edgeFinset = K.edgeFinset \ D := by
    ext e
    induction e using Sym2.ind with | _ x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [mem_edgeFinset, mem_edgeSet, hGraph_adj_inl, Finset.mem_sdiff,
        K, D, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, J]
      constructor
      · rintro ⟨hne, hnot⟩
        refine ⟨⟨hne, fun hbad ↦ by rcases hbad with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩, ?_⟩
        rintro ⟨k, ⟨hk1, hkq⟩, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi0 : i.val = 0 := congrArg Fin.val (Sum.inl.inj h1).symm
          have hjk : j = k := (Sum.inl.inj h2).symm
          exact hnot (Or.inl ⟨hi0, hjk ▸ hk1, hjk ▸ hkq⟩)
        · have hj0 : j.val = 0 := congrArg Fin.val (Sum.inl.inj h1).symm
          have hik : i = k := (Sum.inl.inj h2).symm
          exact hnot (Or.inr ⟨hj0, hik ▸ hk1, hik ▸ hkq⟩)
      · rintro ⟨⟨hne, _⟩, hnot⟩
        refine ⟨hne, fun hbad ↦ hnot ?_⟩
        rcases hbad with ⟨hi0, hj1, hjq⟩ | ⟨hj0, hi1, hiq⟩
        · refine ⟨j, ⟨hj1, hjq⟩, ?_⟩
          have hi : (⟨0, hp⟩ : Fin p) = i := Fin.ext hi0.symm
          rw [hi]
        · refine ⟨i, ⟨hi1, hiq⟩, ?_⟩
          have hj : (⟨0, hp⟩ : Fin p) = j := Fin.ext hj0.symm
          rw [hj, Sym2.eq_swap]
    · simp [K, D]
    · simp [K, D]
    · simp [K, D]
  rw [hedge, Finset.card_sdiff_of_subset hD_sub, card_edgeFinset_hGraph_zero, hD_card]

/-- For `1 ≤ p` and `q ≤ p - 1`, `Nat.card (hGraph p q r).edgeSet = p.choose 2 - q`. -/
theorem natCard_edgeSet_hGraph {p q r : ℕ} (hp : 1 ≤ p) (hq : q ≤ p - 1) :
    Nat.card (hGraph p q r).edgeSet = p.choose 2 - q := by
  rw [natCard_edgeSet_eq_card_edgeFinset, card_edgeFinset_hGraph hp hq]

/-- The complete split graph $S(p, r) = K_p + \overline{K_r}$ on `Fin p ⊕ Fin r`. -/
def splitGraph (p r : ℕ) : SimpleGraph (Fin p ⊕ Fin r) :=
  (⊤ : SimpleGraph (Fin p)).completeJoin (⊥ : SimpleGraph (Fin r))

/-- Definitional unfolding of `splitGraph`. -/
lemma splitGraph_def (p r : ℕ) :
    splitGraph p r = (⊤ : SimpleGraph (Fin p)).completeJoin (⊥ : SimpleGraph (Fin r)) := rfl

/-- Decidable adjacency instance for `splitGraph`. -/
instance instDecidableRelSplitGraph (p r : ℕ) : DecidableRel (splitGraph p r).Adj :=
  inferInstanceAs (DecidableRel
    ((⊤ : SimpleGraph (Fin p)).completeJoin (⊥ : SimpleGraph (Fin r))).Adj)

/-- General adjacency characterization for `splitGraph`. -/
lemma splitGraph_adj (p r : ℕ) (x y : Fin p ⊕ Fin r) :
    (splitGraph p r).Adj x y ↔ match x, y with
      | .inl i, .inl j => i ≠ j
      | .inr _, .inr _ => False
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True := by
  cases x <;> cases y <;> rfl

/-- Adjacency in `splitGraph p r` within the clique part `Fin p`. -/
@[simp, grind =] lemma splitGraph_adj_inl (p r : ℕ) (i j : Fin p) :
    (splitGraph p r).Adj (.inl i) (.inl j) ↔ i ≠ j := Iff.rfl

/-- The independent part `Fin r` in `splitGraph p r` has no internal edges. -/
@[simp] lemma splitGraph_adj_inr (p r : ℕ) (i j : Fin r) :
    ¬ (splitGraph p r).Adj (.inr i) (.inr j) := id

/-- Every clique vertex is adjacent to every independent-set vertex in `splitGraph p r`. -/
@[simp] lemma splitGraph_adj_inl_inr (p r : ℕ) (i : Fin p) (j : Fin r) :
    (splitGraph p r).Adj (.inl i) (.inr j) := trivial

/-- Every independent-set vertex is adjacent to every clique vertex in `splitGraph p r`. -/
@[simp] lemma splitGraph_adj_inr_inl (p r : ℕ) (i : Fin r) (j : Fin p) :
    (splitGraph p r).Adj (.inr i) (.inl j) := trivial

/-- Graph isomorphism $S(p, r) \cong \overline{H(r, 0, p)}$. -/
def splitGraphIsoComplHGraph (p r : ℕ) : splitGraph p r ≃g (hGraph r 0 p)ᶜ where
  toEquiv := Equiv.sumComm (Fin p) (Fin r)
  map_rel_iff' {x y} := by
    rw [hGraph_zero_eq_top_sum_bot, compl_sum_eq_completeJoin_compl, compl_top, compl_bot]
    rcases x with i | i <;> rcases y with j | j <;> simp

private lemma choose_two_add (p r : ℕ) :
    (p + r).choose 2 = p.choose 2 + p * r + r.choose 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.add_right_comm p 1 r, Nat.choose_succ_succ, ih, Nat.choose_one_right,
      Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- The complete split graph `splitGraph p r` has `(p + r).choose 2 - r.choose 2` edges. -/
theorem card_edgeFinset_splitGraph_eq_sub (p r : ℕ) :
    #(splitGraph p r).edgeFinset = (p + r).choose 2 - r.choose 2 := by
  classical
  rw [(splitGraphIsoComplHGraph p r).card_edgeFinset_eq, card_edgeFinset_compl,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_edgeFinset_hGraph_zero,
    add_comm r p]

/-- The complete split graph `splitGraph p r` has `p.choose 2 + p * r` edges. -/
theorem card_edgeFinset_splitGraph (p r : ℕ) :
    #(splitGraph p r).edgeFinset = p.choose 2 + p * r := by
  rw [card_edgeFinset_splitGraph_eq_sub, choose_two_add, Nat.add_sub_cancel]

/-- `Nat.card (splitGraph p r).edgeSet = p.choose 2 + p * r`. -/
theorem natCard_edgeSet_splitGraph (p r : ℕ) :
    Nat.card (splitGraph p r).edgeSet = p.choose 2 + p * r := by
  rw [natCard_edgeSet_eq_card_edgeFinset, card_edgeFinset_splitGraph]

end TNFAndConstructions

end Papers.arxiv_2311_01082
