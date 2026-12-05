module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeth Mysore Venkatesh, Antonio
   Macaluso, Matthias Klusch, "QuACS: Variational Quantum Algorithm for Coalition Structure
   Generation in Induced Subgraph Games", arXiv:2304.07218, https://arxiv.org/abs/2304.07218.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import CslibFrontier.GameTheory.Cooperative.Basic
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Induced Subgraph Games, Coalition Structures, and Weighted Min-Cut

This module formalizes Section 1 (`main.tex:152–167`, Eq. `(1)`) and the split–min-cut equivalence
in Section 4 (`main.tex:197–214`) of Venkatesh, Macaluso, and Klusch, *QuACS: Variational Quantum
Algorithm for Coalition Structure Generation in Induced Subgraph Games* (`arXiv:2304.07218`).

## Main definitions

* `Papers.arxiv_2304_07218.InducedSubgraphGame`: an undirected weighted graph `G(A, w)` with
  real-valued symmetric edge weights `w : A → A → ℝ` (allowing positive, negative, and self-loop
  weights).
* `Papers.arxiv_2304_07218.InducedSubgraphGame.toCooperativeGame`: the induced characteristic
  function game `(A, v)` in `Cslib.GameTheory.CooperativeGame A`, assigning to each coalition `C`
  the sum of self-loop and unordered pairwise edge weights inside `C`.
* `Papers.arxiv_2304_07218.CoalitionStructure`: a complete set partition of the agent set
  `Finset.univ`, defined directly as `Finpartition (Finset.univ : Finset A)`.
* `Papers.arxiv_2304_07218.socialWelfare` and
  `Papers.arxiv_2304_07218.IsOptimalCoalitionStructure`: total coalition-structure value and
  global optimality (Eq. `(1)`, `eq: CSG on ISG`).
* `Papers.arxiv_2304_07218.InducedSubgraphGame.splitCutWeight`: weighted cut across a
  bipartition `(C, S \ C)` of a subcoalition `S`.
* `Papers.arxiv_2304_07218.approxError`: relative approximation error
  `|v(CS_E) - v(CS_A)| / v(CS_E)` (Section 4.2, `main.tex:337`).

## Main results

* `Papers.arxiv_2304_07218.InducedSubgraphGame.val_union_disjoint`: coalition additivity defect
  `v(C₁ ∪ C₂) = v(C₁) + v(C₂) + ∑ i ∈ C₁, ∑ j ∈ C₂, w i j`.
* `Papers.arxiv_2304_07218.InducedSubgraphGame.val_split_add_splitCutWeight`:
  `v(C) + v(S \ C) = v(S) - splitCutWeight S C`, linking optimal bipartition to weighted min-cut.
* `Papers.arxiv_2304_07218.InducedSubgraphGame.isOptimalSplit_iff_isMinCut`: exact equivalence
  between maximizing bipartition value `v(C) + v(S \ C)` and minimizing cut weight.
* `Papers.arxiv_2304_07218.InducedSubgraphGame.val_univ_sub_socialWelfare`: exact identity
  `v(univ) - socialWelfare cs = (1 / 2) * ∑ C ∈ cs.parts, cutWeight w C`.
* `Papers.arxiv_2304_07218.InducedSubgraphGame.isOptimal_grandCoalition_of_forall_cut_nonneg`:
  if every bipartition cut is nonnegative (e.g. superadditive ISGs), the grand coalition is
  globally optimal.
-/

public section

namespace Papers.arxiv_2304_07218

open Cslib.GameTheory Cslib.WeightedCut

/-! ### Induced Subgraph Games -/

/-- An **Induced Subgraph Game (ISG)** on an agent type `A` is determined by a symmetric real
weight function `weight : A → A → ℝ` on an undirected complete weighted graph (`main.tex:159`,
allowing both positive and negative edge weights, as well as optional self-loop utilities
`weight i i`). -/
@[ext]
structure InducedSubgraphGame (A : Type*) where
  /-- Pairwise synergy weight `w_{ij}` between agents `i` and `j` (and self-loop utility when
  `i = j`). -/
  weight : A → A → ℝ
  /-- The underlying graph is undirected: `w_{ij} = w_{ji}`. -/
  weight_symm : ∀ i j : A, weight i j = weight j i

namespace InducedSubgraphGame

variable {A : Type*}

/-- An ISG has **no self-loops** when every individual agent has standalone utility `0`
(`main.tex:241`, Footnote 1). -/
def NoSelfLoops (G : InducedSubgraphGame A) : Prop :=
  ∀ i : A, G.weight i i = 0

theorem noSelfLoops_iff {G : InducedSubgraphGame A} :
    G.NoSelfLoops ↔ ∀ i : A, G.weight i i = 0 :=
  Iff.rfl

theorem NoSelfLoops.weight_self {G : InducedSubgraphGame A} (h : G.NoSelfLoops) (i : A) :
    G.weight i i = 0 :=
  h i

/-- An ISG is **superadditive** (nonnegative pairwise synergies) when all off-diagonal edge weights
are nonnegative. -/
def HasNonnegEdges (G : InducedSubgraphGame A) : Prop :=
  ∀ i j : A, i ≠ j → 0 ≤ G.weight i j

theorem hasNonnegEdges_iff {G : InducedSubgraphGame A} :
    G.HasNonnegEdges ↔ ∀ i j : A, i ≠ j → 0 ≤ G.weight i j :=
  Iff.rfl

theorem HasNonnegEdges.weight_nonneg {G : InducedSubgraphGame A} (h : G.HasNonnegEdges)
    {i j : A} (hij : i ≠ j) : 0 ≤ G.weight i j :=
  h i j hij

/-- Restriction of an ISG to a subcoalition `S : Finset A`, viewed on the subtype `{a // a ∈ S}`. -/
def restrict (G : InducedSubgraphGame A) (S : Finset A) : InducedSubgraphGame S where
  weight i j := G.weight i.1 j.1
  weight_symm i j := G.weight_symm i.1 j.1

@[simp]
theorem restrict_weight (G : InducedSubgraphGame A) (S : Finset A) (i j : S) :
    (G.restrict S).weight i j = G.weight i.1 j.1 := by
  rfl

/-- Characteristic function game `(A, v)` induced by `G(A, w)` in
`Cslib.GameTheory.CooperativeGame A`:
`v(C) = ∑_{i ∈ C} w_{ii} + (1 / 2) * ∑_{i, j ∈ C, i ≠ j} w_{ij}
      = (1 / 2) * (∑_{i ∈ C} ∑_{j ∈ C} w_{ij} + ∑_{i ∈ C} w_{ii})`,
matching `v(C) = ∑_{i,j ∈ C} w_{ij}` over unordered pairs (`main.tex:159`, verified on Table 1). -/
noncomputable def toCooperativeGame (G : InducedSubgraphGame A) : CooperativeGame A where
  val C := (1 / 2 : ℝ) * ((∑ i ∈ C, ∑ j ∈ C, G.weight i j) + ∑ i ∈ C, G.weight i i)
  val_empty := by simp

/-- Value `v(C)` of a coalition `C` in the induced subgraph game `G`. -/
noncomputable abbrev coalitionValue (G : InducedSubgraphGame A) (C : Finset A) : ℝ :=
  G.toCooperativeGame.val C

theorem coalitionValue_eq (G : InducedSubgraphGame A) (C : Finset A) :
    G.coalitionValue C =
      (1 / 2 : ℝ) * ((∑ i ∈ C, ∑ j ∈ C, G.weight i j) + ∑ i ∈ C, G.weight i i) := by
  rfl

theorem coalitionValue_empty (G : InducedSubgraphGame A) :
    G.coalitionValue ∅ = 0 :=
  G.toCooperativeGame.val_empty

@[simp]
theorem coalitionValue_singleton (G : InducedSubgraphGame A) (a : A) :
    G.coalitionValue {a} = G.weight a a := by
  simp only [coalitionValue_eq, Finset.sum_singleton]
  ring

theorem coalitionValue_singleton_of_noSelfLoops {G : InducedSubgraphGame A}
    (h : G.NoSelfLoops) (a : A) :
    G.coalitionValue {a} = 0 := by
  rw [coalitionValue_singleton, h a]

theorem coalitionValue_pair [DecidableEq A] (G : InducedSubgraphGame A) {a b : A} (hab : a ≠ b) :
    G.coalitionValue {a, b} = G.weight a a + G.weight b b + G.weight a b := by
  simp only [coalitionValue_eq, Finset.sum_pair hab, G.weight_symm b a]
  ring

theorem coalitionValue_pair_of_noSelfLoops [DecidableEq A] {G : InducedSubgraphGame A}
    (h : G.NoSelfLoops) {a b : A} (hab : a ≠ b) :
    G.coalitionValue {a, b} = G.weight a b := by
  rw [coalitionValue_pair G hab, h a, h b]
  ring

theorem coalitionValue_eq_half_sum_of_noSelfLoops {G : InducedSubgraphGame A}
    (h : G.NoSelfLoops) (C : Finset A) :
    G.coalitionValue C = (1 / 2 : ℝ) * ∑ i ∈ C, ∑ j ∈ C, G.weight i j := by
  have hdiag : ∑ i ∈ C, G.weight i i = 0 := Finset.sum_eq_zero fun i _ => h i
  rw [coalitionValue_eq, hdiag, add_zero]

/-- **Disjoint union identity**: the value of a disjoint union of two coalitions equals the sum
of their individual values plus the total weight of edges crossing between them. -/
theorem val_union_disjoint [DecidableEq A] (G : InducedSubgraphGame A)
    {C₁ C₂ : Finset A} (hdisj : Disjoint C₁ C₂) :
    G.coalitionValue (C₁ ∪ C₂) =
      G.coalitionValue C₁ + G.coalitionValue C₂ + ∑ i ∈ C₁, ∑ j ∈ C₂, G.weight i j := by
  have hcross : ∑ i ∈ C₂, ∑ j ∈ C₁, G.weight i j = ∑ i ∈ C₁, ∑ j ∈ C₂, G.weight i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => G.weight_symm j i
  simp only [coalitionValue_eq, Finset.sum_union hdisj, Finset.sum_add_distrib, hcross]
  ring

/-- The **weighted cut** of a subset `C` inside a subcoalition `S`: the sum of edge weights
between `C` and `S \ C`. -/
def splitCutWeight [DecidableEq A] (G : InducedSubgraphGame A) (S C : Finset A) : ℝ :=
  ∑ i ∈ C, ∑ j ∈ S \ C, G.weight i j

theorem splitCutWeight_eq [DecidableEq A] (G : InducedSubgraphGame A) (S C : Finset A) :
    G.splitCutWeight S C = ∑ i ∈ C, ∑ j ∈ S \ C, G.weight i j := by
  rfl

theorem splitCutWeight_symm [DecidableEq A] (G : InducedSubgraphGame A) {S C : Finset A}
    (hCS : C ⊆ S) :
    G.splitCutWeight S (S \ C) = G.splitCutWeight S C := by
  simp only [splitCutWeight, Finset.sdiff_sdiff_eq_self hCS]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => G.weight_symm j i

theorem splitCutWeight_empty [DecidableEq A] (G : InducedSubgraphGame A) (S : Finset A) :
    G.splitCutWeight S ∅ = 0 := by
  simp [splitCutWeight]

theorem splitCutWeight_self [DecidableEq A] (G : InducedSubgraphGame A) (S : Finset A) :
    G.splitCutWeight S S = 0 := by
  simp [splitCutWeight]

/-- On `Finset.univ`, `splitCutWeight` coincides identically with `Cslib.WeightedCut.cutWeight`. -/
theorem splitCutWeight_univ [Fintype A] [DecidableEq A] (G : InducedSubgraphGame A)
    (C : Finset A) :
    G.splitCutWeight Finset.univ C = cutWeight G.weight C := by
  rfl

/-- For any subcoalition `S` and subset `C ⊆ S`, `splitCutWeight G S C` coincides with
`Cslib.WeightedCut.cutWeight` on the restricted induced subgraph game `G.restrict S`. -/
theorem splitCutWeight_eq_cutWeight_restrict [DecidableEq A] (G : InducedSubgraphGame A)
    {S C : Finset A} (hCS : C ⊆ S) :
    G.splitCutWeight S C =
      cutWeight (G.restrict S).weight (C.subtype fun a => a ∈ S) := by
  unfold splitCutWeight cutWeight
  symm
  refine Finset.sum_bij (fun (i : S) _ => i.1) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_subtype.1 hi
  · intro i₁ _ i₂ _ h
    exact Subtype.ext h
  · intro a ha
    exact ⟨⟨a, hCS ha⟩, Finset.mem_subtype.2 ha, rfl⟩
  · intro i _
    refine Finset.sum_bij (fun (j : S) _ => j.1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_subtype, true_and] at hj
      exact Finset.mem_sdiff.2 ⟨j.2, hj⟩
    · intro j₁ _ j₂ _ h
      exact Subtype.ext h
    · intro b hb
      rw [Finset.mem_sdiff] at hb
      refine ⟨⟨b, hb.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_subtype, true_and]
      exact hb.2
    · intro j _
      rfl

/-- **Split–cut conservation identity** (`main.tex:209–210`): splitting a coalition `S` into
`(C, S \ C)` changes the value by `-splitCutWeight G S C`. -/
theorem val_split_add_splitCutWeight [DecidableEq A] (G : InducedSubgraphGame A)
    {S C : Finset A} (hCS : C ⊆ S) :
    G.coalitionValue C + G.coalitionValue (S \ C) + G.splitCutWeight S C =
      G.coalitionValue S := by
  have h := G.val_union_disjoint (C₁ := C) (C₂ := S \ C) disjoint_sdiff_self_right
  rw [Finset.union_sdiff_of_subset hCS] at h
  exact h.symm

theorem val_split_eq_sub_splitCutWeight [DecidableEq A] (G : InducedSubgraphGame A)
    {S C : Finset A} (hCS : C ⊆ S) :
    G.coalitionValue C + G.coalitionValue (S \ C) =
      G.coalitionValue S - G.splitCutWeight S C := by
  linarith [G.val_split_add_splitCutWeight hCS]

/-- Splitting `S` into `(C, S \ C)` weakly improves value iff the cut weight is nonpositive. -/
theorem val_le_val_split_iff_splitCutWeight_nonpos [DecidableEq A] (G : InducedSubgraphGame A)
    {S C : Finset A} (hCS : C ⊆ S) :
    G.coalitionValue S ≤ G.coalitionValue C + G.coalitionValue (S \ C) ↔
      G.splitCutWeight S C ≤ 0 := by
  rw [G.val_split_eq_sub_splitCutWeight hCS]
  constructor <;> intro h <;> linarith

/-- Splitting `S` into `(C, S \ C)` strictly improves value iff the cut weight is strictly
negative. -/
theorem val_lt_val_split_iff_splitCutWeight_neg [DecidableEq A] (G : InducedSubgraphGame A)
    {S C : Finset A} (hCS : C ⊆ S) :
    G.coalitionValue S < G.coalitionValue C + G.coalitionValue (S \ C) ↔
      G.splitCutWeight S C < 0 := by
  rw [G.val_split_eq_sub_splitCutWeight hCS]
  constructor <;> intro h <;> linarith

/-- A **proper bipartition** of a coalition `S` is a nonempty strict subset `C ⊂ S` (so both `C`
and `S \ C` are nonempty). -/
def IsProperSplit (S C : Finset A) : Prop :=
  C.Nonempty ∧ C ⊂ S

theorem isProperSplit_iff {S C : Finset A} :
    IsProperSplit S C ↔ C.Nonempty ∧ C ⊂ S :=
  Iff.rfl

theorem IsProperSplit.nonempty {S C : Finset A} (h : IsProperSplit S C) : C.Nonempty :=
  h.1

theorem IsProperSplit.ssubset {S C : Finset A} (h : IsProperSplit S C) : C ⊂ S :=
  h.2

theorem IsProperSplit.subset {S C : Finset A} (h : IsProperSplit S C) : C ⊆ S :=
  h.2.subset

theorem isProperSplit_iff_sdiff [DecidableEq A] {S C : Finset A} (hCS : C ⊆ S) :
    IsProperSplit S C ↔ C.Nonempty ∧ (S \ C).Nonempty := by
  constructor
  · rintro ⟨hC, hlt⟩
    exact ⟨hC, Finset.sdiff_nonempty.2 (Finset.not_subset.2 (Finset.exists_of_ssubset hlt))⟩
  · rintro ⟨hC, hSC⟩
    refine ⟨hC, Finset.ssubset_iff_subset_ne.2 ⟨hCS, ?_⟩⟩
    rintro rfl
    simp at hSC

theorem isProperSplit_sdiff [DecidableEq A] {S C : Finset A} (h : IsProperSplit S C) :
    IsProperSplit S (S \ C) := by
  have hCS : C ⊆ S := h.2.subset
  have hSC : (S \ C).Nonempty := ((isProperSplit_iff_sdiff hCS).1 h).2
  rw [isProperSplit_iff_sdiff Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hCS]
  exact ⟨hSC, h.1⟩

theorem isProperSplit_univ_iff_isNonTrivialCut [Fintype A] (C : Finset A) :
    IsProperSplit (Finset.univ : Finset A) C ↔ IsNonTrivialCut C := by
  simp only [IsProperSplit, IsNonTrivialCut, Finset.ssubset_univ_iff]

theorem exists_isProperSplit_iff {S : Finset A} :
    (∃ C, IsProperSplit S C) ↔ 2 ≤ S.card := by
  classical
  constructor
  · rintro ⟨C, ⟨a, ha⟩, hlt⟩
    obtain ⟨b, hbS, hbC⟩ := Finset.exists_of_ssubset hlt
    have hab : a ≠ b := fun h => hbC (h ▸ ha)
    exact Finset.one_lt_card.2 ⟨a, hlt.subset ha, b, hbS, hab⟩
  · intro hcard
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    refine ⟨{a}, Finset.singleton_nonempty a, ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.2 ha, ?_⟩
    intro heq
    have : b ∈ ({a} : Finset A) := heq ▸ hb
    exact hab (Finset.mem_singleton.1 this).symm

/-- `C` is an **optimal bipartition** of `S` if `C` is a proper split of `S` maximizing
`v(C) + v(S \ C)` among all proper splits of `S`. -/
def IsOptimalSplit [DecidableEq A] (G : InducedSubgraphGame A) (S C : Finset A) : Prop :=
  IsProperSplit S C ∧
    ∀ C', IsProperSplit S C' →
      G.coalitionValue C' + G.coalitionValue (S \ C') ≤
        G.coalitionValue C + G.coalitionValue (S \ C)

theorem IsOptimalSplit.isProperSplit [DecidableEq A] {G : InducedSubgraphGame A}
    {S C : Finset A} (h : G.IsOptimalSplit S C) : IsProperSplit S C :=
  h.1

theorem IsOptimalSplit.le [DecidableEq A] {G : InducedSubgraphGame A}
    {S C C' : Finset A} (h : G.IsOptimalSplit S C) (hC' : IsProperSplit S C') :
    G.coalitionValue C' + G.coalitionValue (S \ C') ≤
      G.coalitionValue C + G.coalitionValue (S \ C) :=
  h.2 C' hC'

/-- `C` is a **minimum cut** of `S` if `C` is a proper split of `S` minimizing
`splitCutWeight G S C` among all proper splits of `S`. -/
def IsMinCut [DecidableEq A] (G : InducedSubgraphGame A) (S C : Finset A) : Prop :=
  IsProperSplit S C ∧
    ∀ C', IsProperSplit S C' →
      G.splitCutWeight S C ≤ G.splitCutWeight S C'

theorem isMinCut_iff [DecidableEq A] {G : InducedSubgraphGame A} {S C : Finset A} :
    G.IsMinCut S C ↔
      IsProperSplit S C ∧ ∀ C', IsProperSplit S C' → G.splitCutWeight S C ≤ G.splitCutWeight S C' :=
  Iff.rfl

theorem IsMinCut.isProperSplit [DecidableEq A] {G : InducedSubgraphGame A}
    {S C : Finset A} (h : G.IsMinCut S C) : IsProperSplit S C :=
  h.1

theorem IsMinCut.le [DecidableEq A] {G : InducedSubgraphGame A}
    {S C C' : Finset A} (h : G.IsMinCut S C) (hC' : IsProperSplit S C') :
    G.splitCutWeight S C ≤ G.splitCutWeight S C' :=
  h.2 C' hC'

/-- **Optimal split–min-cut equivalence** (`main.tex:209–210`): finding an optimal bipartition of
a coalition `S` is equivalent to finding a weighted minimum cut of the subgraph induced by `S`. -/
theorem isOptimalSplit_iff_isMinCut [DecidableEq A] (G : InducedSubgraphGame A)
    (S C : Finset A) :
    G.IsOptimalSplit S C ↔ G.IsMinCut S C := by
  constructor <;> rintro ⟨hC, hopt⟩ <;> refine ⟨hC, fun C' hC' => ?_⟩
  · have h := hopt C' hC'
    rw [G.val_split_eq_sub_splitCutWeight hC.2.subset,
      G.val_split_eq_sub_splitCutWeight hC'.2.subset] at h
    linarith
  · have h := hopt C' hC'
    rw [G.val_split_eq_sub_splitCutWeight hC.2.subset,
      G.val_split_eq_sub_splitCutWeight hC'.2.subset]
    linarith

/-- Every coalition of size at least `2` admits an optimal bipartition (and hence a min-cut). -/
theorem exists_isOptimalSplit [DecidableEq A] (G : InducedSubgraphGame A)
    {S : Finset A} (hS : 2 ≤ S.card) :
    ∃ C, G.IsOptimalSplit S C := by
  let splits := S.powerset.filter (fun C => C.Nonempty ∧ C ⊂ S)
  have hne : splits.Nonempty := by
    obtain ⟨C, hC⟩ := exists_isProperSplit_iff.2 hS
    exact ⟨C, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hC.2.subset, hC⟩⟩
  obtain ⟨C, hCmem, hmax⟩ := splits.exists_max_image
    (fun C => G.coalitionValue C + G.coalitionValue (S \ C)) hne
  refine ⟨C, (Finset.mem_filter.1 hCmem).2, fun C' hC' => hmax C' ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hC'.2.subset, hC'⟩

theorem exists_isMinCut [DecidableEq A] (G : InducedSubgraphGame A)
    {S : Finset A} (hS : 2 ≤ S.card) :
    ∃ C, G.IsMinCut S C := by
  obtain ⟨C, hC⟩ := G.exists_isOptimalSplit hS
  exact ⟨C, (G.isOptimalSplit_iff_isMinCut S C).1 hC⟩

end InducedSubgraphGame

/-! ### Coalition Structures and Social Welfare (Eq. (1)) -/

/-- A **Coalition Structure (CS)** on a finite agent set `A` is a complete set partition of
`Finset.univ` into pairwise disjoint nonempty coalitions (`main.tex:160`), represented canonically
via Mathlib's `Finpartition`. -/
abbrev CoalitionStructure (A : Type*) [Fintype A] [DecidableEq A] :=
  Finpartition (Finset.univ : Finset A)

/-- The **grand coalition** structure `g_c = {A}` (`main.tex:198, 223`), valid whenever `A` is
nonempty. -/
def grandCoalition (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] :
    CoalitionStructure A :=
  Finpartition.indiscrete Finset.univ_nonempty.ne_empty

@[simp]
theorem grandCoalition_parts (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] :
    (grandCoalition A).parts = {Finset.univ} := by
  rfl

/-- The **singleton coalition structure** `{{a} | a ∈ A}` (`main.tex:306`), corresponding to
`⊥ : Finpartition Finset.univ`. -/
def singletonCoalitionStructure (A : Type*) [Fintype A] [DecidableEq A] :
    CoalitionStructure A :=
  ⊥

@[simp]
theorem singletonCoalitionStructure_parts (A : Type*) [Fintype A] [DecidableEq A] :
    (singletonCoalitionStructure A).parts =
      (Finset.univ : Finset A).map ⟨singleton, Finset.singleton_injective⟩ :=
  Finpartition.parts_bot _

/-- Total **social welfare** `v(CS) = ∑_{C ∈ CS} v(C)` of a coalition structure `CS` in a
characteristic function game `v` (`main.tex:163, 249`). -/
def socialWelfare {A : Type*} [Fintype A] [DecidableEq A]
    (v : CooperativeGame A) (cs : CoalitionStructure A) : ℝ :=
  ∑ C ∈ cs.parts, v.val C

theorem socialWelfare_eq {A : Type*} [Fintype A] [DecidableEq A]
    (v : CooperativeGame A) (cs : CoalitionStructure A) :
    socialWelfare v cs = ∑ C ∈ cs.parts, v.val C := by
  rfl

theorem socialWelfare_grandCoalition {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (v : CooperativeGame A) :
    socialWelfare v (grandCoalition A) = v.val Finset.univ := by
  simp [socialWelfare]

theorem socialWelfare_singletonCoalitionStructure {A : Type*} [Fintype A] [DecidableEq A]
    (v : CooperativeGame A) :
    socialWelfare v (singletonCoalitionStructure A) = ∑ a : A, v.val {a} := by
  simp [socialWelfare]

/-- A coalition structure `cs` is **globally optimal** (`CS^* = arg max_{CS} ∑_{C ∈ CS} v(C)`,
Eq. `(1)`, `main.tex:163`) when no coalition structure achieves strictly larger social welfare. -/
def IsOptimalCoalitionStructure {A : Type*} [Fintype A] [DecidableEq A]
    (v : CooperativeGame A) (cs : CoalitionStructure A) : Prop :=
  ∀ cs' : CoalitionStructure A, socialWelfare v cs' ≤ socialWelfare v cs

theorem isOptimalCoalitionStructure_iff {A : Type*} [Fintype A] [DecidableEq A]
    {v : CooperativeGame A} {cs : CoalitionStructure A} :
    IsOptimalCoalitionStructure v cs ↔
      ∀ cs' : CoalitionStructure A, socialWelfare v cs' ≤ socialWelfare v cs :=
  Iff.rfl

theorem IsOptimalCoalitionStructure.le {A : Type*} [Fintype A] [DecidableEq A]
    {v : CooperativeGame A} {cs : CoalitionStructure A}
    (h : IsOptimalCoalitionStructure v cs) (cs' : CoalitionStructure A) :
    socialWelfare v cs' ≤ socialWelfare v cs :=
  h cs'

/-- Every finite cooperative game admits a globally optimal coalition structure. -/
theorem exists_optimal_coalitionStructure {A : Type*} [Fintype A] [DecidableEq A]
    (v : CooperativeGame A) :
    ∃ cs : CoalitionStructure A, IsOptimalCoalitionStructure v cs := by
  have : Nonempty (CoalitionStructure A) := ⟨⊥⟩
  obtain ⟨cs, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (CoalitionStructure A))
    (socialWelfare v) Finset.univ_nonempty
  exact ⟨cs, fun cs' => hmax cs' (Finset.mem_univ cs')⟩

namespace InducedSubgraphGame

/-- **Partition–cut conservation identity**: for any coalition structure `cs` of an ISG `G`,
the gap between the grand coalition value and `socialWelfare cs` equals half the sum of the cut
weights of all parts `C ∈ cs.parts`. -/
theorem val_univ_sub_socialWelfare {A : Type*} [Fintype A] [DecidableEq A]
    (G : InducedSubgraphGame A) (cs : CoalitionStructure A) :
    G.coalitionValue Finset.univ - socialWelfare G.toCooperativeGame cs =
      (1 / 2 : ℝ) * ∑ C ∈ cs.parts, cutWeight G.weight C := by
  have hsum_part : ∀ (f : A → ℝ), ∑ i : A, f i = ∑ C ∈ cs.parts, ∑ i ∈ C, f i := fun f => by
    have hbi := Finset.sum_biUnion (s := cs.parts) (t := id) (f := f)
      cs.supIndep.pairwiseDisjoint
    rw [cs.biUnion_parts] at hbi
    exact hbi
  have hdiag : ∑ i : A, G.weight i i = ∑ C ∈ cs.parts, ∑ i ∈ C, G.weight i i :=
    hsum_part (fun i => G.weight i i)
  have hpair :
      ∑ i : A, ∑ j : A, G.weight i j =
        (∑ C ∈ cs.parts, ∑ i ∈ C, ∑ j ∈ C, G.weight i j) +
          ∑ C ∈ cs.parts, cutWeight G.weight C := by
    calc
      ∑ i : A, ∑ j : A, G.weight i j
          = ∑ C ∈ cs.parts, ∑ i ∈ C, ∑ j : A, G.weight i j :=
            hsum_part (fun i => ∑ j : A, G.weight i j)
      _ = ∑ C ∈ cs.parts,
            ((∑ i ∈ C, ∑ j ∈ C, G.weight i j) +
              ∑ i ∈ C, ∑ j ∈ Finset.univ \ C, G.weight i j) := by
            refine Finset.sum_congr rfl fun C _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_union disjoint_sdiff_self_right,
              Finset.union_sdiff_of_subset (Finset.subset_univ C)]
      _ = (∑ C ∈ cs.parts, ∑ i ∈ C, ∑ j ∈ C, G.weight i j) +
            ∑ C ∈ cs.parts, cutWeight G.weight C := Finset.sum_add_distrib
  have hsw :
      socialWelfare G.toCooperativeGame cs =
        (1 / 2 : ℝ) * ((∑ C ∈ cs.parts, ∑ i ∈ C, ∑ j ∈ C, G.weight i j) +
          ∑ C ∈ cs.parts, ∑ i ∈ C, G.weight i i) := by
    simp only [socialWelfare, toCooperativeGame, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [coalitionValue_eq, hdiag, hpair, hsw]
  ring

/-- If every bipartition of `Finset.univ` has nonnegative cut weight (equivalently, no single
bipartition strictly beats the grand coalition), then the grand coalition is globally optimal
among **all** coalition structures (`main.tex:200, 304`). -/
theorem isOptimal_grandCoalition_of_forall_cut_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] (G : InducedSubgraphGame A)
    (hcut : ∀ C : Finset A, 0 ≤ cutWeight G.weight C) :
    IsOptimalCoalitionStructure G.toCooperativeGame (grandCoalition A) := by
  intro cs
  rw [socialWelfare_grandCoalition]
  have hgap := G.val_univ_sub_socialWelfare cs
  have hsum : 0 ≤ ∑ C ∈ cs.parts, cutWeight G.weight C :=
    Finset.sum_nonneg fun C _ => hcut C
  linarith

/-- In a superadditive ISG (`HasNonnegEdges`, i.e., `w_{ij} ≥ 0` for all `i ≠ j`), the grand
coalition is globally optimal (`main.tex:200`). -/
theorem isOptimal_grandCoalition_of_hasNonnegEdges {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] {G : InducedSubgraphGame A} (hG : G.HasNonnegEdges) :
    IsOptimalCoalitionStructure G.toCooperativeGame (grandCoalition A) := by
  refine G.isOptimal_grandCoalition_of_forall_cut_nonneg fun C => ?_
  refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
  have hij : i ≠ j := fun h => (Finset.mem_sdiff.1 hj).2 (h ▸ hi)
  exact hG i j hij

/-- In an ISG with all off-diagonal edge weights nonpositive (`w_{ij} ≤ 0` for `i ≠ j`), the
all-singletons coalition structure is globally optimal (`main.tex:306`). -/
theorem isOptimal_singletons_of_nonpos_edges {A : Type*} [Fintype A] [DecidableEq A]
    {G : InducedSubgraphGame A} (hG : ∀ i j : A, i ≠ j → G.weight i j ≤ 0) :
    IsOptimalCoalitionStructure G.toCooperativeGame (singletonCoalitionStructure A) := by
  intro cs
  rw [socialWelfare_singletonCoalitionStructure]
  have hsw :
      socialWelfare G.toCooperativeGame cs =
        ∑ C ∈ cs.parts,
          ((∑ i ∈ C, G.weight i i) +
            (1 / 2 : ℝ) * ∑ i ∈ C, ∑ j ∈ C.erase i, G.weight i j) := by
    refine Finset.sum_congr rfl fun C _ => ?_
    have hsplit :
        ∑ i ∈ C, ∑ j ∈ C, G.weight i j =
          (∑ i ∈ C, G.weight i i) + ∑ i ∈ C, ∑ j ∈ C.erase i, G.weight i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => (Finset.add_sum_erase C (G.weight i) hi).symm
    change G.coalitionValue C = _
    rw [coalitionValue_eq, hsplit]
    ring
  rw [hsw, Finset.sum_add_distrib]
  have hdiag :
      ∑ C ∈ cs.parts, ∑ i ∈ C, G.weight i i = ∑ a : A, G.toCooperativeGame.val {a} := by
    have hbi := Finset.sum_biUnion (s := cs.parts) (t := id) (f := fun i => G.weight i i)
      cs.supIndep.pairwiseDisjoint
    rw [cs.biUnion_parts] at hbi
    exact hbi.symm.trans (Finset.sum_congr rfl fun a _ => (G.coalitionValue_singleton a).symm)
  have hoff :
      ∑ C ∈ cs.parts, (1 / 2 : ℝ) * ∑ i ∈ C, ∑ j ∈ C.erase i, G.weight i j ≤ 0 := by
    refine Finset.sum_nonpos fun C _ => mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j hj => ?_
    exact hG i j (Finset.ne_of_mem_erase hj).symm
  linarith

end InducedSubgraphGame

/-! ### Relative Approximation Error (Section 4.2) -/

/-- Relative approximation error `Er = |v(CS_E) - v(CS_A)| / v(CS_E)` used to evaluate an
approximate solver against an exact baseline (`main.tex:337`). -/
noncomputable def approxError (vExact vApprox : ℝ) : ℝ :=
  |vExact - vApprox| / vExact

theorem approxError_eq (vExact vApprox : ℝ) :
    approxError vExact vApprox = |vExact - vApprox| / vExact := by
  rfl

theorem approxError_nonneg {vExact vApprox : ℝ} (hpos : 0 < vExact) :
    0 ≤ approxError vExact vApprox :=
  div_nonneg (abs_nonneg _) hpos.le

theorem approxError_le_one {vExact vApprox : ℝ} (hpos : 0 < vExact)
    (hnonneg : 0 ≤ vApprox) (hle : vApprox ≤ vExact) :
    approxError vExact vApprox ≤ 1 := by
  unfold approxError
  rw [abs_of_nonneg (sub_nonneg.2 hle), div_le_one hpos]
  linarith

/-- Whenever `0 ≤ v(CS_A) ≤ v(CS_E)` and `v(CS_E) > 0`, the relative approximation error lies
in `[0, 1]` (`main.tex:337`). -/
theorem approxError_mem_Icc {vExact vApprox : ℝ} (hpos : 0 < vExact)
    (hnonneg : 0 ≤ vApprox) (hle : vApprox ≤ vExact) :
    approxError vExact vApprox ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨approxError_nonneg hpos, approxError_le_one hpos hnonneg hle⟩

theorem approxError_self {vExact : ℝ} : approxError vExact vExact = 0 := by
  simp [approxError]

end Papers.arxiv_2304_07218
