module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Comăneci, "Tropical convexity in
   location problems", arXiv:2307.04465, https://arxiv.org/abs/2307.04465, DOI:
   https://doi.org/10.1007/s00186-024-00869-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.TropicalConvexity.ConvexHull
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.NatCard

/-!
# Tropically Convex Consensus Methods and Phylogenetic Tree Space

This module formalizes under standard Lean axioms the tropical phylogenetic consensus theory
from Section 7 (`\label{sec:tropConsensus}`, lines 1183--1288) of Andrei Comăneci,
*Tropical convexity in location problems* (`arXiv:2307.04465v1`):

1. **Taxon pairs, ultrametric matrices, and tree space**:
   `Papers.arxiv_2307_04465.TaxonPair`, `Papers.arxiv_2307_04465.taxonPairMk`,
   `Papers.arxiv_2307_04465.IsUltrametricMatrix`,
   `Papers.arxiv_2307_04465.ultrametricToVec`, and `Papers.arxiv_2307_04465.treeSpace`,
   establishing the lifted cone characterization
   `Papers.arxiv_2307_04465.mem_preimage_treeSpace_iff`, nonemptiness, closedness, and
   max-tropical convexity `Papers.arxiv_2307_04465.isMaxTropConvex_treeSpace`.
2. **Tropically convex consensus methods, nestings, and Pareto/co-Pareto properties**:
   `Papers.arxiv_2307_04465.IsTropConvexConsensus`, `Papers.arxiv_2307_04465.pairSetOf`,
   `Papers.arxiv_2307_04465.DisplaysNesting`, `Papers.arxiv_2307_04465.nestingTreeSpace`,
   `Papers.arxiv_2307_04465.nonNestingTreeSpace`,
   `Papers.arxiv_2307_04465.IsParetoOnNestings`, and
   `Papers.arxiv_2307_04465.IsCoParetoOnNestings`, proving the projective lift and ultrametric
   matrix equivalences for `\eqref{eq:nesting}`, geometric characterizations of Pareto and
   co-Pareto methods, max-tropical convexity of both nesting strata, and both Pareto properties
   for every tropically convex consensus method.
3. **Tropical median objective and supermajority rule**: `Papers.arxiv_2307_04465.asymMedianObj`,
   existence of global minimizers `Papers.arxiv_2307_04465.exists_isMinOn_asymMedianObj`, hull
   containment `Papers.arxiv_2307_04465.mem_maxTropHull_of_isMinOn_asymMedianObj`, the
   supermajority containment theorem
   `Papers.arxiv_2307_04465.mem_of_isMaxTropConvex_of_isMinOn_asymMedianObj` (`1 - 1 / |ι|`), and
   both branches of the tropical median supermajority/minority rule for phylogenetic nestings.
4. **Concrete 4-taxa intended-domain witness**:
   `Papers.arxiv_2307_04465.exists_four_taxa_consensus_witness`, constructing two distinct
   non-degenerate ultrametric trees on `Fin 4` (`6` taxon pairs) and verifying both branches of the
   supermajority rule on a non-unanimous `7`-tree profile.

## Main declarations

* `Papers.arxiv_2307_04465.TaxonPair`, `Papers.arxiv_2307_04465.instFintypeTaxonPair`,
  `Papers.arxiv_2307_04465.taxonPairMk`, `Papers.arxiv_2307_04465.taxonPairMk_def`,
  `Papers.arxiv_2307_04465.coe_taxonPairMk`, `Papers.arxiv_2307_04465.taxonPairMk_comm`,
  `Papers.arxiv_2307_04465.taxonPair_exists`, `Papers.arxiv_2307_04465.nonempty_taxonPair`,
  `Papers.arxiv_2307_04465.instNonemptyTaxonPair`,
  `Papers.arxiv_2307_04465.instIsEmptyTaxonPair`, `Papers.arxiv_2307_04465.card_taxonPair`.
* `Papers.arxiv_2307_04465.IsUltrametricMatrix`,
  `Papers.arxiv_2307_04465.isUltrametricMatrix_def`,
  `Papers.arxiv_2307_04465.isUltrametricMatrix_iff`,
  `Papers.arxiv_2307_04465.IsUltrametricMatrix.diag`,
  `Papers.arxiv_2307_04465.IsUltrametricMatrix.symm`,
  `Papers.arxiv_2307_04465.IsUltrametricMatrix.le_max`,
  `Papers.arxiv_2307_04465.IsUltrametricMatrix.nonneg`,
  `Papers.arxiv_2307_04465.isUltrametricMatrix_zero`,
  `Papers.arxiv_2307_04465.ultrametricToVec`, `Papers.arxiv_2307_04465.ultrametricToVec_def`,
  `Papers.arxiv_2307_04465.ultrametricToVec_taxonPairMk`,
  `Papers.arxiv_2307_04465.ultrametricToVec_taxonPairMk_of_symm`,
  `Papers.arxiv_2307_04465.IsUltrametricMatrix.ultrametricToVec_taxonPairMk`,
  `Papers.arxiv_2307_04465.ultrametricToVec_zero`.
* `Papers.arxiv_2307_04465.treeSpace`, `Papers.arxiv_2307_04465.treeSpace_def`,
  `Papers.arxiv_2307_04465.mem_treeSpace_iff`,
  `Papers.arxiv_2307_04465.mem_preimage_treeSpace_iff`,
  `Papers.arxiv_2307_04465.zero_mem_treeSpace`, `Papers.arxiv_2307_04465.treeSpace_nonempty`,
  `Papers.arxiv_2307_04465.isClosed_treeSpace`,
  `Papers.arxiv_2307_04465.isMaxTropConvex_treeSpace`,
  `Papers.arxiv_2307_04465.maxTropHull_subset_treeSpace`.
* `Papers.arxiv_2307_04465.IsTropConvexConsensus`,
  `Papers.arxiv_2307_04465.isTropConvexConsensus_def`,
  `Papers.arxiv_2307_04465.isTropConvexConsensus_iff`,
  `Papers.arxiv_2307_04465.IsTropConvexConsensus.mem_treeSpace`,
  `Papers.arxiv_2307_04465.pairSetOf`, `Papers.arxiv_2307_04465.pairSetOf_def`,
  `Papers.arxiv_2307_04465.mem_pairSetOf_iff`,
  `Papers.arxiv_2307_04465.taxonPairMk_mem_pairSetOf_iff`,
  `Papers.arxiv_2307_04465.pairSetOf_mono`, `Papers.arxiv_2307_04465.pairSetOf_nonempty_iff`,
  `Papers.arxiv_2307_04465.DisplaysNesting`, `Papers.arxiv_2307_04465.displaysNesting_def`,
  `Papers.arxiv_2307_04465.displaysNesting_iff_of_projTorusMk`,
  `Papers.arxiv_2307_04465.displaysNesting_iff_matrix`,
  `Papers.arxiv_2307_04465.nestingTreeSpace`, `Papers.arxiv_2307_04465.nestingTreeSpace_def`,
  `Papers.arxiv_2307_04465.mem_nestingTreeSpace_iff`,
  `Papers.arxiv_2307_04465.nonNestingTreeSpace`,
  `Papers.arxiv_2307_04465.nonNestingTreeSpace_def`,
  `Papers.arxiv_2307_04465.mem_nonNestingTreeSpace_iff`,
  `Papers.arxiv_2307_04465.IsParetoOnNestings`,
  `Papers.arxiv_2307_04465.isParetoOnNestings_def`,
  `Papers.arxiv_2307_04465.IsCoParetoOnNestings`,
  `Papers.arxiv_2307_04465.isCoParetoOnNestings_def`,
  `Papers.arxiv_2307_04465.isParetoOnNestings_iff_mem_nestingTreeSpace`,
  `Papers.arxiv_2307_04465.isCoParetoOnNestings_iff_mem_nonNestingTreeSpace`,
  `Papers.arxiv_2307_04465.isMaxTropConvex_nestingTreeSpace`,
  `Papers.arxiv_2307_04465.isMaxTropConvex_nonNestingTreeSpace`,
  `Papers.arxiv_2307_04465.IsTropConvexConsensus.isParetoOnNestings`,
  `Papers.arxiv_2307_04465.IsTropConvexConsensus.isCoParetoOnNestings`.
* `Papers.arxiv_2307_04465.asymMedianObj`, `Papers.arxiv_2307_04465.asymMedianObj_def`,
  `Papers.arxiv_2307_04465.asymMedianObj_nonneg`,
  `Papers.arxiv_2307_04465.continuous_asymMedianObj`,
  `Papers.arxiv_2307_04465.exists_isMinOn_asymMedianObj`,
  `Papers.arxiv_2307_04465.mem_of_isMaxTropConvex_of_isMinOn_asymMedianObj`,
  `Papers.arxiv_2307_04465.mem_maxTropHull_of_isMinOn_asymMedianObj`,
  `Papers.arxiv_2307_04465.displaysNesting_of_isMinOn_asymMedianObj_of_proportion_gt`,
  `Papers.arxiv_2307_04465.not_displaysNesting_of_isMinOn_asymMedianObj_of_proportion_lt`,
  `Papers.arxiv_2307_04465.exists_four_taxa_consensus_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 7 (`\label{sec:tropConsensus}`,
lines 1183--1288 of `arXiv:2307.04465v1`):
* `\eqref{eq:ultrametric}` and tree space (lines 1190--1206):
  `Papers.arxiv_2307_04465.TaxonPair`, `Papers.arxiv_2307_04465.IsUltrametricMatrix`,
  `Papers.arxiv_2307_04465.ultrametricToVec`, `Papers.arxiv_2307_04465.treeSpace`,
  `Papers.arxiv_2307_04465.mem_preimage_treeSpace_iff`,
  `Papers.arxiv_2307_04465.isClosed_treeSpace`,
  `Papers.arxiv_2307_04465.isMaxTropConvex_treeSpace`.
* Definition 30 (line 1217): `Papers.arxiv_2307_04465.IsTropConvexConsensus`,
  `Papers.arxiv_2307_04465.IsTropConvexConsensus.mem_treeSpace`.
* `\eqref{eq:nesting}` and Remark `\label{rmk:geomPareto}` (lines 1228--1245):
  `Papers.arxiv_2307_04465.DisplaysNesting`,
  `Papers.arxiv_2307_04465.displaysNesting_iff_matrix`,
  `Papers.arxiv_2307_04465.nestingTreeSpace`, `Papers.arxiv_2307_04465.nonNestingTreeSpace`,
  `Papers.arxiv_2307_04465.IsParetoOnNestings`,
  `Papers.arxiv_2307_04465.IsCoParetoOnNestings`,
  `Papers.arxiv_2307_04465.isParetoOnNestings_iff_mem_nestingTreeSpace`,
  `Papers.arxiv_2307_04465.isCoParetoOnNestings_iff_mem_nonNestingTreeSpace`.
* Proposition `\label{prop:consensusPareto}` (lines 1251--1261):
  `Papers.arxiv_2307_04465.isMaxTropConvex_nestingTreeSpace`,
  `Papers.arxiv_2307_04465.isMaxTropConvex_nonNestingTreeSpace`,
  `Papers.arxiv_2307_04465.IsTropConvexConsensus.isParetoOnNestings`,
  `Papers.arxiv_2307_04465.IsTropConvexConsensus.isCoParetoOnNestings`.
* Proposition `\label{prop:majRuleTropMedian}` (lines 1267--1277):
  `Papers.arxiv_2307_04465.asymMedianObj`,
  `Papers.arxiv_2307_04465.exists_isMinOn_asymMedianObj`,
  `Papers.arxiv_2307_04465.mem_maxTropHull_of_isMinOn_asymMedianObj`,
  `Papers.arxiv_2307_04465.mem_of_isMaxTropConvex_of_isMinOn_asymMedianObj`,
  `Papers.arxiv_2307_04465.displaysNesting_of_isMinOn_asymMedianObj_of_proportion_gt`,
  `Papers.arxiv_2307_04465.not_displaysNesting_of_isMinOn_asymMedianObj_of_proportion_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04465

open PaperLib.Tropical

/-! ### 1. Taxon Pairs, Ultrametric Matrices, and Tree Space -/

section TaxonPairsAndUltrametric

/-- The type of unordered pairs of distinct taxa from `X`, modeling $\binom{X}{2}$. -/
abbrev TaxonPair (X : Type*) : Type _ := {p : Sym2 X // ¬p.IsDiag}

/-- Canonical finiteness instance on `TaxonPair X` induced by `[Fintype X]`, independent of
decidable equality on `X`. -/
noncomputable instance (priority := high) instFintypeTaxonPair (X : Type*) [Fintype X] :
    Fintype (TaxonPair X) := by classical exact inferInstance

/-- Construct an unordered taxon pair from two distinct elements `i ≠ j` of `X`. -/
def taxonPairMk {X : Type*} {i j : X} (hij : i ≠ j) : TaxonPair X :=
  ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩

/-- Definitional expansion of `Papers.arxiv_2307_04465.taxonPairMk`. -/
theorem taxonPairMk_def {X : Type*} {i j : X} (hij : i ≠ j) :
    taxonPairMk hij = ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ := by rfl

@[simp] theorem coe_taxonPairMk {X : Type*} {i j : X} (hij : i ≠ j) :
    (taxonPairMk hij : Sym2 X) = s(i, j) := by rfl

/-- Symmetry of `taxonPairMk` in its two arguments. -/
theorem taxonPairMk_comm {X : Type*} {i j : X} (hij : i ≠ j) :
    taxonPairMk hij = taxonPairMk hij.symm := Subtype.ext Sym2.eq_swap

/-- Every element of `TaxonPair X` arises from two distinct elements of `X`. -/
theorem taxonPair_exists {X : Type*} (p : TaxonPair X) :
    ∃ (i j : X) (hij : i ≠ j), p = taxonPairMk hij := by
  rcases p with ⟨⟨i, j⟩, hp⟩; exact ⟨i, j, Sym2.mk_isDiag_iff.not.mp hp, rfl⟩

/-- When `X` has at least two elements, `TaxonPair X` is nonempty. -/
theorem nonempty_taxonPair (X : Type*) [Nontrivial X] : Nonempty (TaxonPair X) :=
  let ⟨_, _, hij⟩ := exists_pair_ne X; ⟨taxonPairMk hij⟩

/-- `Nonempty` instance on `TaxonPair X` for nontrivial `X`. -/
instance instNonemptyTaxonPair (X : Type*) [Nontrivial X] : Nonempty (TaxonPair X) :=
  nonempty_taxonPair X

/-- When `X` has at most one element, `TaxonPair X` is empty. -/
instance instIsEmptyTaxonPair (X : Type*) [Subsingleton X] : IsEmpty (TaxonPair X) :=
  ⟨fun p ↦ p.2 (Sym2.isDiag_of_subsingleton p.1)⟩

/-- Cardinality of `TaxonPair X`: for a finite taxon set `X`, there are `(|X|).choose 2` pairs. -/
theorem card_taxonPair (X : Type*) [Fintype X] :
    Fintype.card (TaxonPair X) = (Fintype.card X).choose 2 := by
  rw [Fintype.card_eq_nat_card, Sym2.natCard_subtype_not_diag, Nat.card_eq_fintype_card]

/-- An ultrametric distance matrix `D : X → X → ℝ`: zero on the diagonal, symmetric, and
satisfying the three-point ultrametric inequality `D i j ≤ max (D i k) (D k j)`. -/
def IsUltrametricMatrix {X : Type*} (D : X → X → ℝ) : Prop :=
  (∀ i, D i i = 0) ∧ (∀ i j, D i j = D j i) ∧ ∀ i j k, D i j ≤ max (D i k) (D k j)

/-- Definitional expansion of `Papers.arxiv_2307_04465.IsUltrametricMatrix`. -/
theorem isUltrametricMatrix_def {X : Type*} (D : X → X → ℝ) : IsUltrametricMatrix D =
    ((∀ i, D i i = 0) ∧ (∀ i j, D i j = D j i) ∧ ∀ i j k, D i j ≤ max (D i k) (D k j)) := by
  rfl

@[simp, grind =] theorem isUltrametricMatrix_iff {X : Type*} {D : X → X → ℝ} :
    IsUltrametricMatrix D ↔
      (∀ i, D i i = 0) ∧ (∀ i j, D i j = D j i) ∧ ∀ i j k, D i j ≤ max (D i k) (D k j) :=
  Iff.rfl

/-- Diagonal entries of an ultrametric matrix vanish. -/
theorem IsUltrametricMatrix.diag {X : Type*} {D : X → X → ℝ}
    (hD : IsUltrametricMatrix D) (i : X) : D i i = 0 := hD.1 i

/-- An ultrametric matrix is symmetric. -/
theorem IsUltrametricMatrix.symm {X : Type*} {D : X → X → ℝ}
    (hD : IsUltrametricMatrix D) (i j : X) : D i j = D j i := hD.2.1 i j

/-- The three-point ultrametric inequality for an ultrametric matrix. -/
theorem IsUltrametricMatrix.le_max {X : Type*} {D : X → X → ℝ}
    (hD : IsUltrametricMatrix D) (i j k : X) : D i j ≤ max (D i k) (D k j) := hD.2.2 i j k

/-- Every entry of an ultrametric matrix is nonnegative. -/
theorem IsUltrametricMatrix.nonneg {X : Type*} {D : X → X → ℝ}
    (hD : IsUltrametricMatrix D) (i j : X) : 0 ≤ D i j := by
  have h := hD.le_max i i j; rwa [hD.diag i, hD.symm j i, max_self] at h

/-- The zero matrix on `X` is ultrametric. -/
theorem isUltrametricMatrix_zero (X : Type*) : IsUltrametricMatrix (0 : X → X → ℝ) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Restriction of a matrix `D : X → X → ℝ` to unordered distinct taxon pairs `TaxonPair X`,
symmetrized via `(D i j + D j i) / 2` so that it equals `D i j` whenever `D` is symmetric. -/
noncomputable def ultrametricToVec {X : Type*} (D : X → X → ℝ) (p : TaxonPair X) : ℝ :=
  Sym2.lift ⟨fun i j ↦ (D i j + D j i) / 2, fun _ _ ↦ by dsimp; rw [add_comm]⟩ p.1

/-- Definitional expansion of `Papers.arxiv_2307_04465.ultrametricToVec`. -/
theorem ultrametricToVec_def {X : Type*} (D : X → X → ℝ) (p : TaxonPair X) : ultrametricToVec D p =
    Sym2.lift ⟨fun i j ↦ (D i j + D j i) / 2, fun _ _ ↦ by dsimp; rw [add_comm]⟩ p.1 := by
  rfl

@[simp, grind =] theorem ultrametricToVec_taxonPairMk {X : Type*} (D : X → X → ℝ) {i j : X}
    (hij : i ≠ j) : ultrametricToVec D (taxonPairMk hij) = (D i j + D j i) / 2 := by rfl

/-- On symmetric matrices, `ultrametricToVec D (taxonPairMk hij)` equals `D i j`. -/
theorem ultrametricToVec_taxonPairMk_of_symm {X : Type*} {D : X → X → ℝ}
    (hSymm : ∀ i j, D i j = D j i) {i j : X} (hij : i ≠ j) :
    ultrametricToVec D (taxonPairMk hij) = D i j := by simp [hSymm i j]

/-- On ultrametric matrices, `ultrametricToVec D (taxonPairMk hij)` equals `D i j`. -/
theorem IsUltrametricMatrix.ultrametricToVec_taxonPairMk {X : Type*} {D : X → X → ℝ}
    (hD : IsUltrametricMatrix D) {i j : X} (hij : i ≠ j) :
    ultrametricToVec D (taxonPairMk hij) = D i j :=
  ultrametricToVec_taxonPairMk_of_symm hD.symm hij

@[simp] theorem ultrametricToVec_zero (X : Type*) : ultrametricToVec (0 : X → X → ℝ) = 0 := by
  ext p; obtain ⟨i, j, hij, rfl⟩ := taxonPair_exists p; simp

end TaxonPairsAndUltrametric

section TreeSpace

private lemma isUltrametricMatrix_of_nonneg {X : Type*} {w : TaxonPair X → ℝ}
    (hw0 : ∀ p, 0 ≤ w p)
    (hwu : ∀ ⦃i j k : X⦄, (hij : i ≠ j) → (hik : i ≠ k) → (hkj : k ≠ j) →
      w (taxonPairMk hij) ≤ max (w (taxonPairMk hik)) (w (taxonPairMk hkj))) :
    ∃ D : X → X → ℝ, IsUltrametricMatrix D ∧ ultrametricToVec D = w := by
  classical
  let D : X → X → ℝ := fun i j ↦ if h : i = j then 0 else w (taxonPairMk h)
  have hdiag : ∀ i, D i i = 0 := fun i ↦ by simp [D]
  have hsymm : ∀ i j, D i j = D j i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [D, hij, ↓reduceDIte, Ne.symm hij]; exact congrArg w (taxonPairMk_comm hij)
  have hnn : ∀ i j, 0 ≤ D i j := fun i j ↦ by
    by_cases hij : i = j
    · simp [D, hij]
    · simp only [D, hij, ↓reduceDIte]; exact hw0 _
  refine ⟨D, ⟨hdiag, hsymm, fun i j k ↦ ?_⟩, ?_⟩
  · by_cases hij : i = j
    · rw [hij, hdiag]; exact le_max_of_le_left (hnn j k)
    · by_cases hik : i = k
      · rw [← hik, hdiag, max_eq_right (hnn i j)]
      · by_cases hkj : k = j
        · rw [hkj, hdiag, max_eq_left (hnn i j)]
        · simpa [D, hij, hik, hkj] using hwu hij hik hkj
  · ext p; obtain ⟨i, j, hij, rfl⟩ := taxonPair_exists p
    rw [ultrametricToVec_taxonPairMk_of_symm hsymm hij]; simp [D, hij]

private lemma ultrametric_three_point_of_shift {X : Type*} {D : X → X → ℝ}
    (hD : IsUltrametricMatrix D) {u : TaxonPair X → ℝ} {c : ℝ}
    (hu : u = ultrametricToVec D + c • (1 : TaxonPair X → ℝ))
    {i j k : X} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    u (taxonPairMk hij) ≤ max (u (taxonPairMk hik)) (u (taxonPairMk hkj)) := by
  have hpt : ∀ {a b : X} (hab : a ≠ b), u (taxonPairMk hab) = D a b + c := fun hab ↦ by
    simp [hu, hD.ultrametricToVec_taxonPairMk hab]
  rw [hpt hij, hpt hik, hpt hkj, max_add_add_right]
  exact add_le_add (hD.le_max i j k) le_rfl

/-- The phylogenetic tree space `treeSpace X ⊆ ProjTorus (TaxonPair X)`, defined as the quotient
image of all ultrametric matrices on `X`. -/
noncomputable def treeSpace (X : Type*) : Set (ProjTorus (TaxonPair X)) :=
  projTorusMk '' (ultrametricToVec '' {D : X → X → ℝ | IsUltrametricMatrix D})

/-- Definitional expansion of `Papers.arxiv_2307_04465.treeSpace`. -/
theorem treeSpace_def (X : Type*) : treeSpace X =
    projTorusMk '' (ultrametricToVec '' {D : X → X → ℝ | IsUltrametricMatrix D}) := by rfl

/-- Membership characterization of `treeSpace X` via ultrametric matrix representatives. -/
theorem mem_treeSpace_iff {X : Type*} {T : ProjTorus (TaxonPair X)} :
    T ∈ treeSpace X ↔
      ∃ D : X → X → ℝ, IsUltrametricMatrix D ∧ projTorusMk (ultrametricToVec D) = T :=
  ⟨by rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩; exact ⟨D, hD, rfl⟩,
   by rintro ⟨D, hD, rfl⟩; exact ⟨ultrametricToVec D, ⟨D, hD, rfl⟩, rfl⟩⟩

/-- Lifted cone characterization of `treeSpace X` on `TaxonPair X → ℝ` for finite `X`:
`projTorusMk u ∈ treeSpace X` if and only if `u` satisfies the three-point ultrametric
inequality on distinct triples. -/
theorem mem_preimage_treeSpace_iff {X : Type*} [Finite X] {u : TaxonPair X → ℝ} :
    projTorusMk u ∈ treeSpace X ↔
      ∀ ⦃i j k : X⦄, (hij : i ≠ j) → (hik : i ≠ k) → (hkj : k ≠ j) →
        u (taxonPairMk hij) ≤ max (u (taxonPairMk hik)) (u (taxonPairMk hkj)) := by
  cases nonempty_fintype X
  refine ⟨fun hu i j k hij hik hkj ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨D, hD, hDu⟩ := mem_treeSpace_iff.mp hu
    obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp hDu.symm
    exact ultrametric_three_point_of_shift hD hc hij hik hkj
  · rcases isEmpty_or_nonempty (TaxonPair X) with _ | _
    · exact mem_treeSpace_iff.mpr ⟨0, isUltrametricMatrix_zero X,
        congrArg projTorusMk (Subsingleton.elim _ _)⟩
    · let m : ℝ := Finset.univ.inf' Finset.univ_nonempty u
      let w : TaxonPair X → ℝ := u - m • (1 : TaxonPair X → ℝ)
      have hw0 : ∀ p, 0 ≤ w p := fun p ↦ show 0 ≤ u p - m * 1 from
        sub_nonneg.mpr (by simpa using Finset.inf'_le u (Finset.mem_univ p))
      have hwu : ∀ ⦃i j k : X⦄, (hij : i ≠ j) → (hik : i ≠ k) → (hkj : k ≠ j) →
          w (taxonPairMk hij) ≤ max (w (taxonPairMk hik)) (w (taxonPairMk hkj)) :=
        fun _ _ _ hij hik hkj ↦ by
          simpa [w, sub_eq_add_neg, max_add_add_right] using sub_le_sub_right (hu hij hik hkj) m
      obtain ⟨D, hD, hDw⟩ := isUltrametricMatrix_of_nonneg hw0 hwu
      exact mem_treeSpace_iff.mpr ⟨D, hD, by rw [hDw, projTorusMk_sub_smul_one]⟩

/-- The origin `0` of `ProjTorus (TaxonPair X)` belongs to `treeSpace X`. -/
theorem zero_mem_treeSpace (X : Type*) : (0 : ProjTorus (TaxonPair X)) ∈ treeSpace X :=
  mem_treeSpace_iff.mpr ⟨0, isUltrametricMatrix_zero X, by simp⟩

/-- The tree space `treeSpace X` is nonempty for every taxon type `X`. -/
theorem treeSpace_nonempty (X : Type*) : (treeSpace X).Nonempty := ⟨0, zero_mem_treeSpace X⟩

/-- For finite `X`, `treeSpace X` is closed in `ProjTorus (TaxonPair X)`. -/
theorem isClosed_treeSpace (X : Type*) [Finite X] : IsClosed (treeSpace X) := by
  rw [← (constLine (TaxonPair X)).isQuotientMap_mkQ.isClosed_preimage]
  have hEq : (constLine (TaxonPair X)).mkQ ⁻¹' treeSpace X =
      ⋂ (i : X) (j : X) (k : X) (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j),
        {u : TaxonPair X → ℝ |
          u (taxonPairMk hij) ≤ max (u (taxonPairMk hik)) (u (taxonPairMk hkj))} := by
    ext u
    simp only [Set.mem_preimage, ← projTorusMk_def, mem_preimage_treeSpace_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
    isClosed_iInter fun hij ↦ isClosed_iInter fun hik ↦ isClosed_iInter fun hkj ↦
      isClosed_le (continuous_apply (taxonPairMk hij))
        ((continuous_apply (taxonPairMk hik)).max (continuous_apply (taxonPairMk hkj)))

/-- The tree space `treeSpace X` is max-tropically convex. -/
theorem isMaxTropConvex_treeSpace (X : Type*) : IsMaxTropConvex (treeSpace X) := by
  rw [isMaxTropConvex_iff_preimage, isMaxTropCone_iff]
  intro x hx y hy a b
  obtain ⟨D₁, hD₁, hD₁x⟩ := mem_treeSpace_iff.mp hx
  obtain ⟨D₂, hD₂, hD₂y⟩ := mem_treeSpace_iff.mp hy
  obtain ⟨c₁, hc₁⟩ := projTorusMk_eq_iff.mp hD₁x.symm
  obtain ⟨c₂, hc₂⟩ := projTorusMk_eq_iff.mp hD₂y.symm
  let z : TaxonPair X → ℝ := (x + a • (1 : TaxonPair X → ℝ)) ⊔ (y + b • (1 : TaxonPair X → ℝ))
  let m : ℝ := max (c₁ + a) (c₂ + b)
  have hw0 : ∀ p, 0 ≤ (z - m • (1 : TaxonPair X → ℝ)) p := fun p ↦ by
    have hp : ∀ {D : X → X → ℝ} (hD : IsUltrametricMatrix D) {u : TaxonPair X → ℝ} {c : ℝ},
        u = ultrametricToVec D + c • (1 : TaxonPair X → ℝ) → c ≤ u p := by
      intro D hD u c hu; obtain ⟨i, j, hij, rfl⟩ := taxonPair_exists p
      have hnn := hD.nonneg i j
      simp only [hu, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        hD.ultrametricToVec_taxonPairMk hij]; linarith
    change 0 ≤ z p - m * 1; rw [mul_one]
    exact sub_nonneg.mpr (max_le_max
      (show c₁ + a ≤ x p + a * 1 by rw [mul_one]; exact add_le_add (hp hD₁ hc₁) le_rfl)
      (show c₂ + b ≤ y p + b * 1 by rw [mul_one]; exact add_le_add (hp hD₂ hc₂) le_rfl))
  have hwu : ∀ ⦃i j k : X⦄, (hij : i ≠ j) → (hik : i ≠ k) → (hkj : k ≠ j) →
      (z - m • (1 : TaxonPair X → ℝ)) (taxonPairMk hij) ≤
        max ((z - m • (1 : TaxonPair X → ℝ)) (taxonPairMk hik))
          ((z - m • (1 : TaxonPair X → ℝ)) (taxonPairMk hkj)) := by
    intro i j k hij hik hkj
    have hz_le : z (taxonPairMk hij) ≤ max (z (taxonPairMk hik)) (z (taxonPairMk hkj)) := by
      simp only [z, Pi.sup_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      rw [max_max_max_comm]
      exact max_le_max
        (by rw [max_add_add_right]
            exact add_le_add (ultrametric_three_point_of_shift hD₁ hc₁ hij hik hkj) le_rfl)
        (by rw [max_add_add_right]
            exact add_le_add (ultrametric_three_point_of_shift hD₂ hc₂ hij hik hkj) le_rfl)
    simpa [sub_eq_add_neg, max_add_add_right] using sub_le_sub_right hz_le m
  obtain ⟨D, hD, hDw⟩ := isUltrametricMatrix_of_nonneg hw0 hwu
  exact Set.mem_preimage.mpr (mem_treeSpace_iff.mpr ⟨D, hD, by rw [hDw, projTorusMk_sub_smul_one]⟩)

/-- If all generators of `S` lie in `treeSpace X`, then `maxTropHull S ⊆ treeSpace X`. -/
theorem maxTropHull_subset_treeSpace {X : Type*} {S : Set (ProjTorus (TaxonPair X))}
    (hS : S ⊆ treeSpace X) : maxTropHull S ⊆ treeSpace X :=
  maxTropHull_min hS (isMaxTropConvex_treeSpace X)

end TreeSpace

/-! ### 2. Tropically Convex Consensus Methods, Nestings, and Pareto Properties -/

section ConsensusAndNestings

/-- A consensus method `c` on `κ`-profiles of phylogenetic trees over `X` is tropically convex if
for every profile `T` in `treeSpace X`, `c T ∈ maxTropHull (Set.range T)`. -/
def IsTropConvexConsensus {X κ : Type*}
    (c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)) : Prop :=
  ∀ T : κ → ProjTorus (TaxonPair X), (∀ r, T r ∈ treeSpace X) → c T ∈ maxTropHull (Set.range T)

/-- Definitional expansion of `Papers.arxiv_2307_04465.IsTropConvexConsensus`. -/
theorem isTropConvexConsensus_def {X κ : Type*}
    (c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)) : IsTropConvexConsensus c =
    (∀ T : κ → ProjTorus (TaxonPair X),
      (∀ r, T r ∈ treeSpace X) → c T ∈ maxTropHull (Set.range T)) := by rfl

@[simp, grind =] theorem isTropConvexConsensus_iff {X κ : Type*}
    {c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)} : IsTropConvexConsensus c ↔
    ∀ T : κ → ProjTorus (TaxonPair X),
      (∀ r, T r ∈ treeSpace X) → c T ∈ maxTropHull (Set.range T) := Iff.rfl

/-- Every tropically convex consensus method maps profiles in `treeSpace X` into `treeSpace X`. -/
theorem IsTropConvexConsensus.mem_treeSpace {X κ : Type*}
    {c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)}
    (hc : IsTropConvexConsensus c) {T : κ → ProjTorus (TaxonPair X)}
    (hT : ∀ r, T r ∈ treeSpace X) : c T ∈ treeSpace X :=
  maxTropHull_subset_treeSpace (Set.range_subset_iff.mpr hT) (hc T hT)

/-- The set of unordered distinct pairs of taxa contained in a subset `S ⊆ X`. -/
def pairSetOf {X : Type*} (S : Set X) : Set (TaxonPair X) := {p | ∀ x ∈ p.1, x ∈ S}

/-- Definitional expansion of `Papers.arxiv_2307_04465.pairSetOf`. -/
theorem pairSetOf_def {X : Type*} (S : Set X) : pairSetOf S = {p | ∀ x ∈ p.1, x ∈ S} := by rfl

@[simp, grind =] theorem mem_pairSetOf_iff {X : Type*} {S : Set X} {p : TaxonPair X} :
    p ∈ pairSetOf S ↔ ∀ x ∈ p.1, x ∈ S := Iff.rfl

@[grind =] theorem taxonPairMk_mem_pairSetOf_iff {X : Type*} {S : Set X} {i j : X}
    (hij : i ≠ j) : taxonPairMk hij ∈ pairSetOf S ↔ i ∈ S ∧ j ∈ S := by
  simp [mem_pairSetOf_iff, coe_taxonPairMk, Sym2.mem_iff]

/-- Monotonicity of `pairSetOf` with respect to set inclusion. -/
theorem pairSetOf_mono {X : Type*} {S T : Set X} (hST : S ⊆ T) : pairSetOf S ⊆ pairSetOf T :=
  fun _ hp x hx ↦ hST (hp x hx)

/-- `pairSetOf S` is nonempty if and only if `S` has at least two distinct elements. -/
theorem pairSetOf_nonempty_iff {X : Type*} {S : Set X} :
    (pairSetOf S).Nonempty ↔ S.Nontrivial := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨i, hi, j, hj, hij⟩ ↦
    ⟨taxonPairMk hij, (taxonPairMk_mem_pairSetOf_iff hij).mpr ⟨hi, hj⟩⟩⟩
  obtain ⟨i, j, hij, rfl⟩ := taxonPair_exists p
  exact ⟨i, hp i (Sym2.mem_mk_left i j), j, hp j (Sym2.mem_mk_right i j), hij⟩

private lemma sSup_image_finite_nonempty_add {ι : Type*} [Finite ι] {P : Set ι}
    (hP : P.Nonempty) (u : ι → ℝ) (c : ℝ) :
    sSup ((u + c • (1 : ι → ℝ)) '' P) = sSup (u '' P) + c := by
  have hPfin : P.Finite := Set.toFinite P
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := (hP.image u).csSup_mem (hPfin.image u)
  refine le_antisymm (csSup_le (hP.image _) ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    have hle : u i ≤ sSup (u '' P) := le_csSup (hPfin.image u).bddAbove ⟨i, hi, rfl⟩
    change u i + c * 1 ≤ sSup (u '' P) + c; rw [mul_one]; exact add_le_add hle le_rfl
  · rw [← hi₀_eq]
    exact le_csSup (hPfin.image _).bddAbove ⟨i₀, hi₀, by simp [Pi.add_apply, Pi.smul_apply]⟩

private lemma sSup_image_finite_nonempty_sup_shift {ι : Type*} [Finite ι] {P : Set ι}
    (hP : P.Nonempty) (x y : ι → ℝ) (a b : ℝ) :
    sSup (((x + a • (1 : ι → ℝ)) ⊔ (y + b • (1 : ι → ℝ))) '' P) =
      max (sSup (x '' P) + a) (sSup (y '' P) + b) := by
  have hPfin : P.Finite := Set.toFinite P
  obtain ⟨i₁, hi₁, hi₁_eq⟩ := (hP.image x).csSup_mem (hPfin.image x)
  obtain ⟨i₂, hi₂, hi₂_eq⟩ := (hP.image y).csSup_mem (hPfin.image y)
  refine le_antisymm (csSup_le (hP.image _) ?_) (max_le ?_ ?_)
  · rintro _ ⟨i, hi, rfl⟩
    have hx : x i ≤ sSup (x '' P) := le_csSup (hPfin.image x).bddAbove ⟨i, hi, rfl⟩
    have hy : y i ≤ sSup (y '' P) := le_csSup (hPfin.image y).bddAbove ⟨i, hi, rfl⟩
    change max (x i + a * 1) (y i + b * 1) ≤ max (sSup (x '' P) + a) (sSup (y '' P) + b)
    rw [mul_one, mul_one]; exact max_le_max (add_le_add hx le_rfl) (add_le_add hy le_rfl)
  · rw [← hi₁_eq]; exact (le_max_left (x i₁ + a) (y i₁ + b)).trans (le_csSup
      (hPfin.image _).bddAbove ⟨i₁, hi₁, by simp [Pi.sup_apply, Pi.add_apply, Pi.smul_apply]⟩)
  · rw [← hi₂_eq]; exact (le_max_right (x i₂ + a) (y i₂ + b)).trans (le_csSup
      (hPfin.image _).bddAbove ⟨i₂, hi₂, by simp [Pi.sup_apply, Pi.add_apply, Pi.smul_apply]⟩)

/-- A tree `T ∈ treeSpace X` displays the nesting `A < B` if `A` has at least two distinct taxa
and the maximum distance inside `A` is strictly less than the maximum distance inside `A ∪ B`. -/
def DisplaysNesting {X : Type*} (A B : Set X) (T : ProjTorus (TaxonPair X)) : Prop :=
  T ∈ treeSpace X ∧ A.Nontrivial ∧
    ∃ u : TaxonPair X → ℝ, projTorusMk u = T ∧
      sSup (u '' pairSetOf A) < sSup (u '' pairSetOf (A ∪ B))

/-- Definitional expansion of `Papers.arxiv_2307_04465.DisplaysNesting`. -/
theorem displaysNesting_def {X : Type*} (A B : Set X) (T : ProjTorus (TaxonPair X)) :
    DisplaysNesting A B T = (T ∈ treeSpace X ∧ A.Nontrivial ∧
      ∃ u : TaxonPair X → ℝ, projTorusMk u = T ∧
        sSup (u '' pairSetOf A) < sSup (u '' pairSetOf (A ∪ B))) := by rfl

/-- Lift-independent characterization of `DisplaysNesting` on any representative `projTorusMk u`. -/
theorem displaysNesting_iff_of_projTorusMk {X : Type*} [Finite X] {A B : Set X}
    {u : TaxonPair X → ℝ} :
    DisplaysNesting A B (projTorusMk u) ↔
      projTorusMk u ∈ treeSpace X ∧ A.Nontrivial ∧
        sSup (u '' pairSetOf A) < sSup (u '' pairSetOf (A ∪ B)) := by
  refine ⟨?_, fun ⟨hT, hA, hlt⟩ ↦ ⟨hT, hA, u, rfl, hlt⟩⟩
  rintro ⟨hT, hA, v, hvu, hlt⟩; obtain ⟨c, rfl⟩ := projTorusMk_eq_iff.mp hvu
  rw [sSup_image_finite_nonempty_add (pairSetOf_nonempty_iff.mpr hA),
    sSup_image_finite_nonempty_add (pairSetOf_nonempty_iff.mpr (hA.mono Set.subset_union_left))]
    at hlt
  exact ⟨hT, hA, add_lt_add_iff_right c |>.mp hlt⟩

private lemma sSup_uncurry_eq_sSup_pairSetOf {X : Type*} [Finite X] {S : Set X}
    (hS : S.Nontrivial) {D : X → X → ℝ} (hD : IsUltrametricMatrix D) :
    sSup (Function.uncurry D '' (S ×ˢ S)) = sSup (ultrametricToVec D '' pairSetOf S) := by
  obtain ⟨i₀, hi₀, j₀, hj₀, hij₀⟩ := hS
  have hSS_fin : (S ×ˢ S).Finite := Set.toFinite _
  have hP_fin : (pairSetOf S).Finite := Set.toFinite _
  refine le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨(i₀, j₀), hi₀, hj₀⟩) ?_)
    (csSup_le ((pairSetOf_nonempty_iff.mpr ⟨i₀, hi₀, j₀, hj₀, hij₀⟩).image _) ?_)
  · rintro _ ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
    by_cases hij : i = j
    · subst hij; rw [Function.uncurry_apply_pair, hD.diag]
      exact (hD.nonneg i₀ j₀).trans_eq (hD.ultrametricToVec_taxonPairMk hij₀).symm |>.trans
        (le_csSup (hP_fin.image _).bddAbove
          ⟨taxonPairMk hij₀, (taxonPairMk_mem_pairSetOf_iff hij₀).mpr ⟨hi₀, hj₀⟩, rfl⟩)
    · rw [Function.uncurry_apply_pair, ← hD.ultrametricToVec_taxonPairMk hij]
      exact le_csSup (hP_fin.image _).bddAbove
        ⟨taxonPairMk hij, (taxonPairMk_mem_pairSetOf_iff hij).mpr ⟨hi, hj⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩; obtain ⟨i, j, hij, rfl⟩ := taxonPair_exists p
    obtain ⟨hi, hj⟩ := (taxonPairMk_mem_pairSetOf_iff hij).mp hp
    rw [hD.ultrametricToVec_taxonPairMk hij]
    exact le_csSup (hSS_fin.image _).bddAbove
      ⟨(i, j), ⟨hi, hj⟩, Function.uncurry_apply_pair D i j⟩

/-- Ultrametric matrix characterization of `DisplaysNesting A B T`: `T` displays `A < B` if and
only if $\sup_{i, j \in A} D_{ij} < \sup_{k, \ell \in A \cup B} D_{k\ell}$ for any ultrametric
representative `D` of `T`. -/
theorem displaysNesting_iff_matrix {X : Type*} [Finite X] {A B : Set X} (hA : A.Nontrivial)
    {D : X → X → ℝ} (hD : IsUltrametricMatrix D) {T : ProjTorus (TaxonPair X)}
    (hDT : projTorusMk (ultrametricToVec D) = T) :
    DisplaysNesting A B T ↔
      sSup (Function.uncurry D '' (A ×ˢ A)) <
        sSup (Function.uncurry D '' ((A ∪ B) ×ˢ (A ∪ B))) := by
  subst hDT
  have hT : projTorusMk (ultrametricToVec D) ∈ treeSpace X := mem_treeSpace_iff.mpr ⟨D, hD, rfl⟩
  rw [displaysNesting_iff_of_projTorusMk, sSup_uncurry_eq_sSup_pairSetOf hA hD,
    sSup_uncurry_eq_sSup_pairSetOf (hA.mono Set.subset_union_left) hD]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hT, hA, h⟩⟩

/-- The subset `nestingTreeSpace A B ⊆ treeSpace X` of trees displaying the nesting `A < B`. -/
noncomputable def nestingTreeSpace {X : Type*} (A B : Set X) :
    Set (ProjTorus (TaxonPair X)) := {T ∈ treeSpace X | DisplaysNesting A B T}

/-- Definitional expansion of `Papers.arxiv_2307_04465.nestingTreeSpace`. -/
theorem nestingTreeSpace_def {X : Type*} (A B : Set X) :
    nestingTreeSpace A B = {T ∈ treeSpace X | DisplaysNesting A B T} := by rfl

@[simp, grind =] theorem mem_nestingTreeSpace_iff {X : Type*} {A B : Set X}
    {T : ProjTorus (TaxonPair X)} : T ∈ nestingTreeSpace A B ↔ DisplaysNesting A B T :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The subset `nonNestingTreeSpace A B = treeSpace X \ nestingTreeSpace A B` of trees not
displaying the nesting `A < B`. -/
noncomputable def nonNestingTreeSpace {X : Type*} (A B : Set X) :
    Set (ProjTorus (TaxonPair X)) := treeSpace X \ nestingTreeSpace A B

/-- Definitional expansion of `Papers.arxiv_2307_04465.nonNestingTreeSpace`. -/
theorem nonNestingTreeSpace_def {X : Type*} (A B : Set X) :
    nonNestingTreeSpace A B = treeSpace X \ nestingTreeSpace A B := by rfl

@[simp, grind =] theorem mem_nonNestingTreeSpace_iff {X : Type*} {A B : Set X}
    {T : ProjTorus (TaxonPair X)} :
    T ∈ nonNestingTreeSpace A B ↔ T ∈ treeSpace X ∧ ¬DisplaysNesting A B T := by
  simp [nonNestingTreeSpace_def]

/-- A consensus method `c` is Pareto on nestings if `c T` displays `A < B` whenever every input
tree `T r ∈ treeSpace X` displays `A < B`. -/
def IsParetoOnNestings {X κ : Type*}
    (c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)) : Prop :=
  ∀ (A B : Set X), A.Nontrivial → ∀ T : κ → ProjTorus (TaxonPair X),
    (∀ r, T r ∈ treeSpace X) → (∀ r, DisplaysNesting A B (T r)) → DisplaysNesting A B (c T)

/-- Definitional expansion of `Papers.arxiv_2307_04465.IsParetoOnNestings`. -/
theorem isParetoOnNestings_def {X κ : Type*}
    (c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)) : IsParetoOnNestings c =
    (∀ (A B : Set X), A.Nontrivial → ∀ T : κ → ProjTorus (TaxonPair X),
      (∀ r, T r ∈ treeSpace X) → (∀ r, DisplaysNesting A B (T r)) → DisplaysNesting A B (c T)) := by
  rfl

/-- A consensus method `c` is co-Pareto on nestings if whenever `c T` displays `A < B` on a profile
in `treeSpace X`, some input tree `T r` displays `A < B`. -/
def IsCoParetoOnNestings {X κ : Type*}
    (c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)) : Prop :=
  ∀ (A B : Set X), A.Nontrivial → ∀ T : κ → ProjTorus (TaxonPair X),
    (∀ r, T r ∈ treeSpace X) → DisplaysNesting A B (c T) → ∃ r, DisplaysNesting A B (T r)

/-- Definitional expansion of `Papers.arxiv_2307_04465.IsCoParetoOnNestings`. -/
theorem isCoParetoOnNestings_def {X κ : Type*}
    (c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)) : IsCoParetoOnNestings c =
    (∀ (A B : Set X), A.Nontrivial → ∀ T : κ → ProjTorus (TaxonPair X),
      (∀ r, T r ∈ treeSpace X) → DisplaysNesting A B (c T) → ∃ r, DisplaysNesting A B (T r)) := by
  rfl

/-- Geometric characterization of `IsParetoOnNestings` in terms of `nestingTreeSpace A B`. -/
theorem isParetoOnNestings_iff_mem_nestingTreeSpace {X κ : Type*}
    {c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)} :
    IsParetoOnNestings c ↔ ∀ (A B : Set X), A.Nontrivial → ∀ T : κ → ProjTorus (TaxonPair X),
      (∀ r, T r ∈ nestingTreeSpace A B) → c T ∈ nestingTreeSpace A B :=
  ⟨fun hc A B hA T hT ↦ mem_nestingTreeSpace_iff.mpr
      (hc A B hA T (fun r ↦ (hT r).1) (fun r ↦ (hT r).2)),
   fun hc A B hA T _ hdisp ↦ mem_nestingTreeSpace_iff.mp
      (hc A B hA T fun r ↦ mem_nestingTreeSpace_iff.mpr (hdisp r))⟩

/-- Geometric characterization of `IsCoParetoOnNestings` in terms of `nonNestingTreeSpace A B`
for consensus methods taking values in `treeSpace X`. -/
theorem isCoParetoOnNestings_iff_mem_nonNestingTreeSpace {X κ : Type*}
    {c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)}
    (hc : ∀ T : κ → ProjTorus (TaxonPair X), (∀ r, T r ∈ treeSpace X) → c T ∈ treeSpace X) :
    IsCoParetoOnNestings c ↔ ∀ (A B : Set X), A.Nontrivial → ∀ T : κ → ProjTorus (TaxonPair X),
      (∀ r, T r ∈ nonNestingTreeSpace A B) → c T ∈ nonNestingTreeSpace A B := by
  refine ⟨fun hcp A B hA T hT ↦ mem_nonNestingTreeSpace_iff.mpr
      ⟨hc T fun r ↦ (hT r).1, fun hdisp ↦ ?_⟩,
    fun hgeom A B hA T hT hc_disp ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hcp A B hA T (fun r ↦ (hT r).1) hdisp
    exact (mem_nonNestingTreeSpace_iff.mp (hT r)).2 hr
  · by_contra hnone; push Not at hnone
    exact (mem_nonNestingTreeSpace_iff.mp
      (hgeom A B hA T fun r ↦ mem_nonNestingTreeSpace_iff.mpr ⟨hT r, hnone r⟩)).2 hc_disp

private def pairSupHalfspace {X : Type*} (rel : ℝ → ℝ → Prop) (A B : Set X) :
    Set (ProjTorus (TaxonPair X)) :=
  {T | ∀ u, projTorusMk u = T → rel (sSup (u '' pairSetOf A)) (sSup (u '' pairSetOf (A ∪ B)))}

private lemma mem_pairSupHalfspace_iff {X : Type*} [Finite X] (rel : ℝ → ℝ → Prop)
    (hshift : ∀ {a b : ℝ} (c : ℝ), rel a b → rel (a + c) (b + c))
    {A B : Set X} (hA : A.Nontrivial) {u : TaxonPair X → ℝ} :
    projTorusMk u ∈ pairSupHalfspace rel A B ↔
      rel (sSup (u '' pairSetOf A)) (sSup (u '' pairSetOf (A ∪ B))) := by
  refine ⟨fun h ↦ h u rfl, fun hrel v hvu ↦ ?_⟩
  obtain ⟨c, rfl⟩ := projTorusMk_eq_iff.mp hvu
  rw [sSup_image_finite_nonempty_add (pairSetOf_nonempty_iff.mpr hA),
    sSup_image_finite_nonempty_add (pairSetOf_nonempty_iff.mpr (hA.mono Set.subset_union_left))]
  exact hshift c hrel

private lemma isMaxTropConvex_pairSupHalfspace {X : Type*} [Finite X] (rel : ℝ → ℝ → Prop)
    (hshift : ∀ {a b : ℝ} (c : ℝ), rel a b → rel (a + c) (b + c))
    (hmax : ∀ {a₁ b₁ a₂ b₂ : ℝ}, rel a₁ b₁ → rel a₂ b₂ → rel (max a₁ a₂) (max b₁ b₂))
    {A B : Set X} (hA : A.Nontrivial) : IsMaxTropConvex (pairSupHalfspace rel A B) := by
  rw [isMaxTropConvex_iff_preimage, isMaxTropCone_iff]; intro x hx y hy a b
  rw [Set.mem_preimage, mem_pairSupHalfspace_iff rel hshift hA] at hx hy ⊢
  rw [sSup_image_finite_nonempty_sup_shift (pairSetOf_nonempty_iff.mpr hA),
    sSup_image_finite_nonempty_sup_shift
      (pairSetOf_nonempty_iff.mpr (hA.mono Set.subset_union_left))]
  exact hmax (hshift a hx) (hshift b hy)

private lemma isMaxTropConvex_inter {ι : Type*} {S₁ S₂ : Set (ProjTorus ι)}
    (h₁ : IsMaxTropConvex S₁) (h₂ : IsMaxTropConvex S₂) : IsMaxTropConvex (S₁ ∩ S₂) := by
  rw [isMaxTropConvex_iff_preimage, isMaxTropCone_iff]; intro x hx y hy a b
  exact ⟨isMaxTropCone_iff.mp (isMaxTropConvex_iff_preimage.mp h₁) hx.1 hy.1 a b,
    isMaxTropCone_iff.mp (isMaxTropConvex_iff_preimage.mp h₂) hx.2 hy.2 a b⟩

/-- The nesting stratum `nestingTreeSpace A B` is max-tropically convex. -/
theorem isMaxTropConvex_nestingTreeSpace {X : Type*} [Finite X] (A B : Set X) :
    IsMaxTropConvex (nestingTreeSpace A B) := by
  by_cases hA : A.Nontrivial
  · have hsh : ∀ {a b : ℝ} (c : ℝ), a < b → a + c < b + c :=
      fun c h ↦ add_lt_add_of_lt_of_le h le_rfl
    have hEq : nestingTreeSpace A B = treeSpace X ∩ pairSupHalfspace (· < ·) A B := by
      ext T; obtain ⟨u, rfl⟩ := projTorusMk_surjective T
      simp only [Set.mem_inter_iff, mem_nestingTreeSpace_iff, displaysNesting_iff_of_projTorusMk,
        mem_pairSupHalfspace_iff (· < ·) hsh hA, hA, true_and]
    rw [hEq]; exact isMaxTropConvex_inter (isMaxTropConvex_treeSpace X)
      (isMaxTropConvex_pairSupHalfspace (· < ·) hsh (fun h₁ h₂ ↦ max_lt_max h₁ h₂) hA)
  · have hEmpty : nestingTreeSpace A B = ∅ := by
      ext T; simp [mem_nestingTreeSpace_iff, displaysNesting_def, hA]
    rw [hEmpty]; exact isMaxTropConvex_empty

/-- The non-nesting stratum `nonNestingTreeSpace A B` is max-tropically convex. -/
theorem isMaxTropConvex_nonNestingTreeSpace {X : Type*} [Finite X] (A B : Set X) :
    IsMaxTropConvex (nonNestingTreeSpace A B) := by
  by_cases hA : A.Nontrivial
  · have hsh : ∀ {a b : ℝ} (c : ℝ), b ≤ a → b + c ≤ a + c := fun c h ↦ add_le_add h le_rfl
    have hEq : nonNestingTreeSpace A B =
        treeSpace X ∩ pairSupHalfspace (fun a b ↦ b ≤ a) A B := by
      ext T; obtain ⟨u, rfl⟩ := projTorusMk_surjective T
      simp only [Set.mem_inter_iff, mem_nonNestingTreeSpace_iff, displaysNesting_iff_of_projTorusMk,
        mem_pairSupHalfspace_iff (fun a b ↦ b ≤ a) hsh hA, hA, not_and, not_lt]
      exact ⟨fun ⟨hT, h⟩ ↦ ⟨hT, h hT trivial⟩, fun ⟨hT, hle⟩ ↦ ⟨hT, fun _ _ ↦ hle⟩⟩
    rw [hEq]; exact isMaxTropConvex_inter (isMaxTropConvex_treeSpace X)
      (isMaxTropConvex_pairSupHalfspace (fun a b ↦ b ≤ a) hsh (fun h₁ h₂ ↦ max_le_max h₁ h₂) hA)
  · have hEq : nonNestingTreeSpace A B = treeSpace X := by
      ext T; simp [mem_nonNestingTreeSpace_iff, displaysNesting_def, hA]
    rw [hEq]; exact isMaxTropConvex_treeSpace X

/-- Every tropically convex consensus method is Pareto on nestings. -/
theorem IsTropConvexConsensus.isParetoOnNestings {X κ : Type*} [Finite X]
    {c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)}
    (hc : IsTropConvexConsensus c) : IsParetoOnNestings c := by
  rw [isParetoOnNestings_iff_mem_nestingTreeSpace]; intro A B _ T hT
  exact maxTropHull_min (Set.range_subset_iff.mpr hT)
    (isMaxTropConvex_nestingTreeSpace A B) (hc T fun r ↦ (hT r).1)

/-- Every tropically convex consensus method is co-Pareto on nestings. -/
theorem IsTropConvexConsensus.isCoParetoOnNestings {X κ : Type*} [Finite X]
    {c : (κ → ProjTorus (TaxonPair X)) → ProjTorus (TaxonPair X)}
    (hc : IsTropConvexConsensus c) : IsCoParetoOnNestings c := by
  rw [isCoParetoOnNestings_iff_mem_nonNestingTreeSpace fun _ hT ↦ hc.mem_treeSpace hT]
  intro A B _ T hT
  exact maxTropHull_min (Set.range_subset_iff.mpr hT)
    (isMaxTropConvex_nonNestingTreeSpace A B) (hc T fun r ↦ (hT r).1)

end ConsensusAndNestings

/-! ### 3. Tropical Median Objective and Supermajority Rule -/

section TropicalMedian

/-- The unweighted asymmetric tropical median objective $\sum_r d_\triangle(v_r, x)$ on
`ProjTorus ι`. -/
noncomputable def asymMedianObj {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (v : κ → ProjTorus ι) (x : ProjTorus ι) : ℝ := ∑ r, asymDist (v r) x

/-- Definitional expansion of `Papers.arxiv_2307_04465.asymMedianObj`. -/
theorem asymMedianObj_def {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (v : κ → ProjTorus ι) (x : ProjTorus ι) :
    asymMedianObj v x = ∑ r, asymDist (v r) x := by rfl

/-- Nonnegativity of `asymMedianObj`. -/
theorem asymMedianObj_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (v : κ → ProjTorus ι) (x : ProjTorus ι) : 0 ≤ asymMedianObj v x :=
  Finset.sum_nonneg fun r _ ↦ asymDist_nonneg (v r) x

/-- Continuity of `asymMedianObj v`. -/
@[continuity, fun_prop] theorem continuous_asymMedianObj {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] (v : κ → ProjTorus ι) : Continuous (asymMedianObj v) :=
  continuous_finsetSum Finset.univ fun r _ ↦
    continuous_asymDist.comp (Continuous.prodMk (continuous_const (y := v r)) continuous_id)

/-- The asymmetric tropical median objective `asymMedianObj v` attains a global minimum on
`ProjTorus ι`. -/
theorem exists_isMinOn_asymMedianObj {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (v : κ → ProjTorus ι) : ∃ x : ProjTorus ι, IsMinOn (asymMedianObj v) Set.univ x := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨r₀⟩⟩
  · exact ⟨0, fun y _ ↦ by simp [asymMedianObj_def]⟩
  · let M : ℝ := asymMedianObj v (v r₀)
    let K : Set (ProjTorus ι) := {x | asymMedianObj v x ≤ M}
    have hK_sub : K ⊆ (v r₀ + ·) '' boxPolytrope 0 (fun _ ↦ M) := by
      intro x hx
      have hdist : asymDist (v r₀) x ≤ M :=
        (Finset.single_le_sum (fun r _ ↦ asymDist_nonneg (v r) x) (Finset.mem_univ r₀)).trans hx
      have hbox : x - v r₀ ∈ boxPolytrope 0 (fun _ ↦ M) := by
        rw [boxPolytrope_def]
        refine ⟨canonCoord (x - v r₀), ⟨canonCoord_nonneg _, fun i ↦ ?_⟩, projTorusMk_canonCoord _⟩
        have hi : canonCoord (x - v r₀) i ≤ asymDist (v r₀) x := by
          rw [asymDist_def, simplexGauge_def]
          simpa using Finset.single_le_sum
            (fun j _ ↦ by simpa using canonCoord_nonneg (x - v r₀) j) (Finset.mem_univ i)
        exact hi.trans hdist
      exact ⟨x - v r₀, hbox, add_sub_cancel (v r₀) x⟩
    have hB_comp : IsCompact ((v r₀ + ·) '' boxPolytrope 0 (fun _ ↦ M)) :=
      (isCompact_boxPolytrope 0 (fun _ ↦ M)).image (continuous_const.add continuous_id)
    have hK_comp : IsCompact K :=
      hB_comp.of_isClosed_subset (isClosed_le (continuous_asymMedianObj v) continuous_const) hK_sub
    obtain ⟨xOpt, _, hxOpt⟩ := hK_comp.exists_isMinOn
      ⟨v r₀, show asymMedianObj v (v r₀) ≤ M from le_rfl⟩
      (continuous_asymMedianObj v).continuousOn
    refine ⟨xOpt, fun y _ ↦ ?_⟩
    by_cases hy : y ∈ K
    · exact hxOpt hy
    · exact (hxOpt (show asymMedianObj v (v r₀) ≤ M from le_rfl)).trans (lt_of_not_ge hy).le

private lemma asymDist_sub_single_eq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {a x : ProjTorus ι} {p₀ : ι} {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ canonCoord (x - a) p₀) :
    asymDist a (x - projTorusMk (Pi.single p₀ ε)) = asymDist a x - ε := by
  let y : ι → ℝ := canonCoord (x - a)
  let y' : ι → ℝ := y - Pi.single p₀ ε
  obtain ⟨q, hq⟩ := exists_canonCoord_eq_zero (x - a)
  have hqp : q ≠ p₀ := fun h ↦ lt_irrefl (0 : ℝ) ((hε.trans_le hle).trans_eq (h ▸ hq))
  have hy'_bound : y' ∈ orthantBoundary ι := by
    refine mem_orthantBoundary_iff.mpr ⟨fun i ↦ ?_, q, by simp [y', y, hqp, hq]⟩
    by_cases hi : i = p₀
    · subst hi; simp [y', y, hle]
    · simp [y', y, hi, canonCoord_nonneg (x - a) i]
  have hy'_proj : projTorusMk y' = (x - projTorusMk (Pi.single p₀ ε)) - a := by
    rw [map_sub, projTorusMk_canonCoord]; abel
  have hcoord : canonCoord ((x - projTorusMk (Pi.single p₀ ε)) - a) = y' := by
    rw [← hy'_proj]; exact canonCoord_projTorusMk_eq_self hy'_bound
  rw [asymDist_def, asymDist_def, simplexGauge_def, simplexGauge_def, hcoord]
  simp only [Pi.one_apply, one_mul, y', y, Pi.sub_apply, Finset.sum_sub_distrib,
    Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]

private lemma asymDist_sub_single_self {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (x : ProjTorus ι) (p₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    asymDist x (x - projTorusMk (Pi.single p₀ ε)) = ((Fintype.card ι : ℝ) - 1) * ε := by
  have hsub : x - projTorusMk (Pi.single p₀ ε) - x = projTorusMk (-Pi.single p₀ ε) := by
    rw [map_neg]; abel
  have hinf : Finset.univ.inf' Finset.univ_nonempty (-Pi.single p₀ ε) = -ε := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    · have hp0 : (-Pi.single (M := fun _ ↦ ℝ) p₀ ε) p₀ = -ε := by simp
      exact (Finset.inf'_le (-Pi.single p₀ ε) (Finset.mem_univ p₀)).trans_eq hp0
    · by_cases hi : i = p₀
      · subst hi; simp
      · simp [hi, hε.le]
  have hsum : ∑ i : ι, (-Pi.single p₀ ε) i = -ε := by simp [Finset.sum_neg_distrib]
  rw [asymDist_def, hsub, simplexGauge_projTorusMk]
  simp only [Pi.one_apply, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum, hinf]
  ring

/-- General supermajority containment theorem for the asymmetric tropical median: if `C` is
`max`-tropically convex and strictly more than `1 - 1 / |ι|` of the sites lie in `C`, then
every global minimizer of `asymMedianObj v` lies in `C`. -/
theorem mem_of_isMaxTropConvex_of_isMinOn_asymMedianObj {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {C : Set (ProjTorus ι)} (hC : IsMaxTropConvex C)
    {v : κ → ProjTorus ι}
    (hmaj : 1 - 1 / (Fintype.card ι : ℝ) < (Nat.card {r : κ // v r ∈ C} : ℝ) / (Fintype.card κ : ℝ))
    {x : ProjTorus ι} (hmin : IsMinOn (asymMedianObj v) Set.univ x) : x ∈ C := by
  classical
  let G : Finset κ := Finset.univ.filter fun r ↦ v r ∈ C
  let B : Finset κ := Finset.univ \ G
  have hG_card : Nat.card {r : κ // v r ∈ C} = G.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hG_ne : G.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero fun hG0 ↦ by
    rw [hG_card, hG0, Nat.cast_zero, zero_div] at hmaj
    have h1 : (1 : ℝ) / (Fintype.card ι : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.one_le_cast.mpr Fintype.card_pos)
    linarith)
  have hGB_sum : G.card + B.card = Fintype.card κ := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint.symm,
      Finset.union_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ]
  by_contra hxC
  have h_not_hull : x ∉ maxTropHull (v '' (G : Set κ)) := fun hx ↦
    hxC (maxTropHull_min (by rintro _ ⟨r, hr, rfl⟩; exact (Finset.mem_filter.mp hr).2) hC hx)
  rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero] at h_not_hull
  push Not at h_not_hull; obtain ⟨p₀, hp₀⟩ := h_not_hull
  let ε : ℝ := G.inf' hG_ne fun r ↦ canonCoord (x - v r) p₀
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hG_ne).mpr fun r hr ↦
    (canonCoord_nonneg (x - v r) p₀).lt_of_ne' (hp₀ (v r) ⟨r, hr, rfl⟩)
  let x' : ProjTorus ι := x - projTorusMk (Pi.single p₀ ε)
  have hG_sum : ∑ r ∈ G, asymDist (v r) x' = (∑ r ∈ G, asymDist (v r) x) - (G.card : ℝ) * ε := by
    rw [Finset.sum_congr rfl fun r hr ↦
        asymDist_sub_single_eq hε_pos (Finset.inf'_le (fun r ↦ canonCoord (x - v r) p₀) hr),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hB_sum : ∑ r ∈ B, asymDist (v r) x' ≤
      (∑ r ∈ B, asymDist (v r) x) + (B.card : ℝ) * (((Fintype.card ι : ℝ) - 1) * ε) :=
    (Finset.sum_le_sum fun r _ ↦ (asymDist_triangle (v r) x x').trans_eq
      (by rw [asymDist_sub_single_self x p₀ hε_pos])).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul])
  have hobj : asymMedianObj v x' ≤
      asymMedianObj v x + ((B.card : ℝ) * ((Fintype.card ι : ℝ) - 1) - (G.card : ℝ)) * ε := by
    rw [asymMedianObj_def, asymMedianObj_def,
      ← Finset.sum_sdiff (s₁ := G) (s₂ := Finset.univ) (Finset.subset_univ G),
      ← Finset.sum_sdiff (s₁ := G) (s₂ := Finset.univ) (Finset.subset_univ G)]
    change ∑ r ∈ B, asymDist (v r) x' + ∑ r ∈ G, asymDist (v r) x' ≤ _; linarith
  have hcoeff : (B.card : ℝ) * ((Fintype.card ι : ℝ) - 1) - (G.card : ℝ) < 0 := by
    have hGB_real : (G.card : ℝ) + (B.card : ℝ) = (Fintype.card κ : ℝ) := by exact_mod_cast hGB_sum
    rw [hG_card] at hmaj
    have hmul : (1 - 1 / (Fintype.card ι : ℝ)) * (Fintype.card κ : ℝ) < (G.card : ℝ) :=
      (lt_div_iff₀ hk_pos).mp hmaj
    have hmul' : ((Fintype.card ι : ℝ) - 1) * (Fintype.card κ : ℝ) <
        (G.card : ℝ) * (Fintype.card ι : ℝ) := by
      have heq : ((Fintype.card ι : ℝ) - 1) * (Fintype.card κ : ℝ) =
          (Fintype.card ι : ℝ) * ((1 - 1 / (Fintype.card ι : ℝ)) * (Fintype.card κ : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [heq, mul_comm (G.card : ℝ)]; exact mul_lt_mul_of_pos_left hmul hn_pos
    nlinarith
  exact (show asymMedianObj v x' < asymMedianObj v x from
    by linarith [mul_neg_of_neg_of_pos hcoeff hε_pos]).not_ge (hmin (Set.mem_univ x'))

/-- Every global minimizer of `asymMedianObj v` belongs to `maxTropHull (Set.range v)`. -/
theorem mem_maxTropHull_of_isMinOn_asymMedianObj {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {v : κ → ProjTorus ι} {x : ProjTorus ι}
    (hmin : IsMinOn (asymMedianObj v) Set.univ x) : x ∈ maxTropHull (Set.range v) := by
  refine mem_of_isMaxTropConvex_of_isMinOn_asymMedianObj (isMaxTropConvex_maxTropHull (Set.range v))
    ?_ hmin
  have hcard : Nat.card {r : κ // v r ∈ maxTropHull (Set.range v)} = Fintype.card κ := by
    rw [Nat.card_congr ⟨Subtype.val, fun r ↦ ⟨r, subset_maxTropHull (Set.range v) ⟨r, rfl⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Nat.card_eq_fintype_card]
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [hcard, div_self hk_pos.ne']; linarith [one_div_pos.mpr hn_pos]

/-- Supermajority rule for tropical median consensus trees: if strictly more than
`1 - 1 / (|X|.choose 2)` of the input trees display the nesting `A < B`, then every tropical
median consensus tree displays `A < B`. -/
theorem displaysNesting_of_isMinOn_asymMedianObj_of_proportion_gt {X κ : Type*}
    [Fintype X] [Nontrivial X] [Fintype κ] [Nonempty κ]
    {T : κ → ProjTorus (TaxonPair X)} (hT : ∀ r, T r ∈ treeSpace X)
    {A B : Set X} (hA : A.Nontrivial)
    (hmaj : 1 - 1 / ((Fintype.card X).choose 2 : ℝ) <
      (Nat.card {r : κ // DisplaysNesting A B (T r)} : ℝ) / (Fintype.card κ : ℝ))
    {TOpt : ProjTorus (TaxonPair X)} (hmin : IsMinOn (asymMedianObj T) Set.univ TOpt) :
    DisplaysNesting A B TOpt := by
  have hsh : ∀ {a b : ℝ} (c : ℝ), a < b → a + c < b + c := fun c h ↦ add_lt_add_of_lt_of_le h le_rfl
  have hTOpt_tree : TOpt ∈ treeSpace X := maxTropHull_subset_treeSpace
    (Set.range_subset_iff.mpr hT) (mem_maxTropHull_of_isMinOn_asymMedianObj hmin)
  have hcard : Nat.card {r : κ // T r ∈ pairSupHalfspace (· < ·) A B} =
      Nat.card {r : κ // DisplaysNesting A B (T r)} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun r ↦ ?_)
    obtain ⟨u, hu⟩ := projTorusMk_surjective (T r)
    rw [← hu, displaysNesting_iff_of_projTorusMk, mem_pairSupHalfspace_iff (· < ·) hsh hA]
    exact ⟨fun h ↦ ⟨hu ▸ hT r, hA, h⟩, fun h ↦ h.2.2⟩
  have hTOpt_half := mem_of_isMaxTropConvex_of_isMinOn_asymMedianObj
    (isMaxTropConvex_pairSupHalfspace (· < ·) hsh (fun h₁ h₂ ↦ max_lt_max h₁ h₂) hA)
    (by rwa [card_taxonPair, hcard]) hmin
  obtain ⟨u, hu⟩ := projTorusMk_surjective TOpt
  rw [← hu, displaysNesting_iff_of_projTorusMk]
  exact ⟨hu ▸ hTOpt_tree, hA, (mem_pairSupHalfspace_iff (· < ·) hsh hA).mp (hu ▸ hTOpt_half)⟩

/-- Minority rule for tropical median consensus trees: if strictly fewer than `1 / (|X|.choose 2)`
of the input trees display the nesting `A < B`, then no tropical median consensus tree displays
`A < B`. -/
theorem not_displaysNesting_of_isMinOn_asymMedianObj_of_proportion_lt {X κ : Type*}
    [Fintype X] [Nontrivial X] [Fintype κ] [Nonempty κ]
    {T : κ → ProjTorus (TaxonPair X)} (hT : ∀ r, T r ∈ treeSpace X)
    {A B : Set X} (hA : A.Nontrivial)
    (hmin_prop : (Nat.card {r : κ // DisplaysNesting A B (T r)} : ℝ) / (Fintype.card κ : ℝ) <
      1 / ((Fintype.card X).choose 2 : ℝ))
    {TOpt : ProjTorus (TaxonPair X)} (hmin : IsMinOn (asymMedianObj T) Set.univ TOpt) :
    ¬DisplaysNesting A B TOpt := by
  classical
  have hsh : ∀ {a b : ℝ} (c : ℝ), b ≤ a → b + c ≤ a + c := fun c h ↦ add_le_add h le_rfl
  have hTOpt_tree : TOpt ∈ treeSpace X := maxTropHull_subset_treeSpace
    (Set.range_subset_iff.mpr hT) (mem_maxTropHull_of_isMinOn_asymMedianObj hmin)
  have heqv : {r : κ // T r ∈ pairSupHalfspace (fun a b ↦ b ≤ a) A B} ≃
      {r : κ // ¬DisplaysNesting A B (T r)} := Equiv.subtypeEquivRight fun r ↦ by
    obtain ⟨u, hu⟩ := projTorusMk_surjective (T r)
    rw [← hu, displaysNesting_iff_of_projTorusMk,
      mem_pairSupHalfspace_iff (fun a b ↦ b ≤ a) hsh hA]
    simp [hu ▸ hT r, hA]
  let b : ℝ := Nat.card {r : κ // T r ∈ pairSupHalfspace (fun a b ↦ b ≤ a) A B}
  let g : ℝ := Nat.card {r : κ // DisplaysNesting A B (T r)}
  let k : ℝ := Fintype.card κ
  let n : ℝ := (Fintype.card X).choose 2
  have hsum : b + g = k := by
    change (Nat.card _ : ℝ) + (Nat.card _ : ℝ) = (Fintype.card κ : ℝ)
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hnat : Fintype.card {r : κ // DisplaysNesting A B (T r)} +
        Fintype.card {r : κ // ¬DisplaysNesting A B (T r)} = Fintype.card κ := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl _)
    rw [add_comm] at hnat; exact_mod_cast hnat
  have hk_ne : k ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmaj' : 1 - 1 / (Fintype.card (TaxonPair X) : ℝ) < b / k := by
    rw [card_taxonPair]
    change 1 - 1 / n < b / k
    have hbg : b / k = 1 - g / k := by
      have : b = k - g := eq_sub_of_add_eq hsum
      rw [this, sub_div, div_self hk_ne]
    have hlt : g / k < 1 / n := hmin_prop
    linarith
  have hTOpt_half := mem_of_isMaxTropConvex_of_isMinOn_asymMedianObj
    (isMaxTropConvex_pairSupHalfspace (fun a b ↦ b ≤ a) hsh (fun h₁ h₂ ↦ max_le_max h₁ h₂) hA)
    hmaj' hmin
  obtain ⟨u, hu⟩ := projTorusMk_surjective TOpt
  rw [← hu, displaysNesting_iff_of_projTorusMk]
  rintro ⟨_, _, hlt⟩
  exact hlt.not_ge ((mem_pairSupHalfspace_iff (fun a b ↦ b ≤ a) hsh hA).mp (hu ▸ hTOpt_half))

end TropicalMedian

/-! ### 4. Concrete 4-Taxa Phylogenetic Intended-Domain Witness -/

section Witnesses

private noncomputable def starUltrametric {X : Type*} [DecidableEq X] (f : X → ℝ) (i j : X) : ℝ :=
  if i = j then 0 else max (f i) (f j)

private lemma isUltrametricMatrix_starUltrametric {X : Type*} [DecidableEq X] {f : X → ℝ}
    (hf : ∀ i, 0 ≤ f i) : IsUltrametricMatrix (starUltrametric f) := by
  refine ⟨fun i ↦ by simp [starUltrametric], fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · simp [starUltrametric, hij, Ne.symm hij, max_comm]
  · have hnn : ∀ a b, 0 ≤ starUltrametric f a b := fun a b ↦ by
      by_cases hab : a = b
      · simp [starUltrametric, hab]
      · simp only [starUltrametric, hab, ↓reduceIte]; exact le_max_of_le_left (hf a)
    by_cases hij : i = j
    · simp only [starUltrametric, hij, ↓reduceIte]; exact le_max_of_le_left (hnn j k)
    · by_cases hik : i = k
      · subst hik; exact le_max_right _ _
      · by_cases hkj : k = j
        · subst hkj; exact le_max_left _ _
        · simp only [starUltrametric, hij, hik, hkj, ↓reduceIte]
          exact max_le (le_max_of_le_left (le_max_left _ _))
            (le_max_of_le_right (le_max_right _ _))

private lemma sSup_starUltrametric_pair_eq {S : Set (Fin 4)} {f : Fin 4 → ℝ}
    {a b : Fin 4} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (v : ℝ)
    (hmax : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → max (f i) (f j) ≤ v)
    (hatt : max (f a) (f b) = v) (hv0 : 0 ≤ v) :
    sSup (Function.uncurry (starUltrametric f) '' (S ×ˢ S)) = v := by
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨(a, b), ha, hb⟩) ?_) ?_
  · rintro _ ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
    by_cases hij : i = j
    · simp [starUltrametric, hij, hv0]
    · simpa [starUltrametric, hij] using hmax i hi j hj hij
  · exact le_csSup ((Set.toFinite (S ×ˢ S)).image _).bddAbove
      ⟨(a, b), ⟨ha, hb⟩, by simp [starUltrametric, hab, hatt]⟩

private lemma sSup_starUltrametric_two {f : Fin 4 → ℝ} (hf : ∀ i, 0 ≤ f i)
    {a b : Fin 4} (hab : a ≠ b) :
    sSup (Function.uncurry (starUltrametric f) '' (({a, b} : Set (Fin 4)) ×ˢ {a, b})) =
      max (f a) (f b) :=
  sSup_starUltrametric_pair_eq (by simp) (by simp) hab (max (f a) (f b))
    (fun i hi j hj _ ↦ by
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [max_comm])
    rfl (le_max_of_le_left (hf a))

/-- Concrete 4-taxa phylogenetic witness on `Fin 4` (`6` taxon pairs): constructs two distinct
non-degenerate ultrametric trees `T₁, T₂ ∈ treeSpace (Fin 4)` with opposite nestings `{0, 1} < {2}`
and `{0, 2} < {1}`, and verifies on a `7`-tree profile (`6` copies of `T₁` and `1` copy of `T₂`)
that a global tropical median `TOpt` exists, lies in `maxTropHull (Set.range T) ⊆ treeSpace _`,
displays `{0, 1} < {2}` (proportion `6 / 7 > 1 - 1 / 6`), and does not display `{0, 2} < {1}`
(proportion `1 / 7 < 1 / 6`). -/
theorem exists_four_taxa_consensus_witness :
    Fintype.card (TaxonPair (Fin 4)) = 6 ∧
    ∃ (T₁ T₂ : ProjTorus (TaxonPair (Fin 4))) (T : Fin 7 → ProjTorus (TaxonPair (Fin 4)))
      (TOpt : ProjTorus (TaxonPair (Fin 4))),
      T₁ ∈ treeSpace (Fin 4) ∧ T₂ ∈ treeSpace (Fin 4) ∧ T₁ ≠ T₂ ∧
      DisplaysNesting ({0, 1} : Set (Fin 4)) ({2} : Set (Fin 4)) T₁ ∧
      ¬DisplaysNesting ({0, 1} : Set (Fin 4)) ({2} : Set (Fin 4)) T₂ ∧
      ¬DisplaysNesting ({0, 2} : Set (Fin 4)) ({1} : Set (Fin 4)) T₁ ∧
      DisplaysNesting ({0, 2} : Set (Fin 4)) ({1} : Set (Fin 4)) T₂ ∧
      IsMinOn (asymMedianObj T) Set.univ TOpt ∧
      TOpt ∈ treeSpace (Fin 4) ∧ TOpt ∈ maxTropHull (Set.range T) ∧
      DisplaysNesting ({0, 1} : Set (Fin 4)) ({2} : Set (Fin 4)) TOpt ∧
      ¬DisplaysNesting ({0, 2} : Set (Fin 4)) ({1} : Set (Fin 4)) TOpt := by
  let f₁ : Fin 4 → ℝ := ![1, 1, 2, 3]
  let f₂ : Fin 4 → ℝ := ![1, 2, 1, 3]
  let D₁ : Fin 4 → Fin 4 → ℝ := starUltrametric f₁
  let D₂ : Fin 4 → Fin 4 → ℝ := starUltrametric f₂
  have hf₁ : ∀ i, 0 ≤ f₁ i := fun i ↦ by fin_cases i <;> norm_num [f₁]
  have hf₂ : ∀ i, 0 ≤ f₂ i := fun i ↦ by fin_cases i <;> norm_num [f₂]
  have hD₁ : IsUltrametricMatrix D₁ := isUltrametricMatrix_starUltrametric hf₁
  have hD₂ : IsUltrametricMatrix D₂ := isUltrametricMatrix_starUltrametric hf₂
  let T₁ : ProjTorus (TaxonPair (Fin 4)) := projTorusMk (ultrametricToVec D₁)
  let T₂ : ProjTorus (TaxonPair (Fin 4)) := projTorusMk (ultrametricToVec D₂)
  have hT₁_tree : T₁ ∈ treeSpace (Fin 4) := mem_treeSpace_iff.mpr ⟨D₁, hD₁, rfl⟩
  have hT₂_tree : T₂ ∈ treeSpace (Fin 4) := mem_treeSpace_iff.mpr ⟨D₂, hD₂, rfl⟩
  have hT₁₂_ne : T₁ ≠ T₂ := fun hEq ↦ by
    obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp hEq
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have hc01 := congrFun hc (taxonPairMk h01)
    have hc02 := congrFun hc (taxonPairMk h02)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      hD₁.ultrametricToVec_taxonPairMk, hD₂.ultrametricToVec_taxonPairMk, D₁, D₂, starUltrametric,
      h01, h02, ↓reduceIte, f₁, f₂] at hc01 hc02
    norm_num at hc01 hc02; linarith
  have hA01 : ({0, 1} : Set (Fin 4)).Nontrivial := ⟨0, by simp, 1, by simp, by decide⟩
  have hA02 : ({0, 2} : Set (Fin 4)).Nontrivial := ⟨0, by simp, 2, by simp, by decide⟩
  have hD₁_012 :
      sSup (Function.uncurry D₁ '' ((({0, 1} : Set (Fin 4)) ∪ {2}) ×ˢ ({0, 1} ∪ {2}))) = 2 :=
    sSup_starUltrametric_pair_eq (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 2) 2
      (fun i hi j hj _ ↦ by
        rcases hi with (rfl | rfl) | rfl <;> rcases hj with (rfl | rfl) | rfl <;> norm_num [f₁])
      (by norm_num [f₁]) (by norm_num)
  have hD₂_012 :
      sSup (Function.uncurry D₂ '' ((({0, 1} : Set (Fin 4)) ∪ {2}) ×ˢ ({0, 1} ∪ {2}))) = 2 :=
    sSup_starUltrametric_pair_eq (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1) 2
      (fun i hi j hj _ ↦ by
        rcases hi with (rfl | rfl) | rfl <;> rcases hj with (rfl | rfl) | rfl <;> norm_num [f₂])
      (by norm_num [f₂]) (by norm_num)
  have hUnionEq : ({0, 2} : Set (Fin 4)) ∪ {1} = ({0, 1} : Set (Fin 4)) ∪ {2} := by
    ext x; simp [or_comm, or_left_comm, or_assoc]
  have hT₁_n012 : DisplaysNesting ({0, 1} : Set (Fin 4)) {2} T₁ := by
    rw [displaysNesting_iff_matrix hA01 hD₁ rfl, sSup_starUltrametric_two hf₁ (by decide),
      hD₁_012]; norm_num [f₁]
  have hT₂_n012 : ¬DisplaysNesting ({0, 1} : Set (Fin 4)) {2} T₂ := by
    rw [displaysNesting_iff_matrix hA01 hD₂ rfl, sSup_starUltrametric_two hf₂ (by decide),
      hD₂_012]; norm_num [f₂]
  have hT₁_n021 : ¬DisplaysNesting ({0, 2} : Set (Fin 4)) {1} T₁ := by
    rw [displaysNesting_iff_matrix hA02 hD₁ rfl, hUnionEq, sSup_starUltrametric_two hf₁ (by decide),
      hD₁_012]; norm_num [f₁]
  have hT₂_n021 : DisplaysNesting ({0, 2} : Set (Fin 4)) {1} T₂ := by
    rw [displaysNesting_iff_matrix hA02 hD₂ rfl, hUnionEq, sSup_starUltrametric_two hf₂ (by decide),
      hD₂_012]; norm_num [f₂]
  let T : Fin 7 → ProjTorus (TaxonPair (Fin 4)) := fun r ↦ if r.val < 6 then T₁ else T₂
  have hT_tree : ∀ r, T r ∈ treeSpace (Fin 4) := fun r ↦ by
    by_cases hr : r.val < 6 <;> simp [T, hr, hT₁_tree, hT₂_tree]
  obtain ⟨TOpt, hmin⟩ := exists_isMinOn_asymMedianObj T
  have hTOpt_hull : TOpt ∈ maxTropHull (Set.range T) :=
    mem_maxTropHull_of_isMinOn_asymMedianObj hmin
  have hTOpt_tree : TOpt ∈ treeSpace (Fin 4) :=
    maxTropHull_subset_treeSpace (Set.range_subset_iff.mpr hT_tree) hTOpt_hull
  have hcard6 : Nat.card {r : Fin 7 // DisplaysNesting ({0, 1} : Set (Fin 4)) {2} (T r)} = 6 := by
    rw [Nat.card_congr (α := {r : Fin 7 // DisplaysNesting ({0, 1} : Set (Fin 4)) {2} (T r)})
      (β := Fin 6) ⟨fun ⟨r, hr⟩ ↦ ⟨r.val, by
          by_contra hge; simp only [T, hge, ↓reduceIte] at hr; exact hT₂_n012 hr⟩,
        fun i ↦ ⟨⟨i.val, by omega⟩, by simp [T, i.isLt, hT₁_n012]⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Nat.card_fin]
  have hcard1 : Nat.card {r : Fin 7 // DisplaysNesting ({0, 2} : Set (Fin 4)) {1} (T r)} = 1 := by
    rw [Nat.card_congr (α := {r : Fin 7 // DisplaysNesting ({0, 2} : Set (Fin 4)) {1} (T r)})
      (β := Fin 1) ⟨fun _ ↦ 0, fun _ ↦ ⟨⟨6, by decide⟩, by simp [T, hT₂_n021]⟩,
        fun ⟨r, hr⟩ ↦ by
          have hr6 : ¬r.val < 6 := fun hlt ↦ by
            simp only [T, hlt, ↓reduceIte] at hr; exact hT₁_n021 hr
          have hr7 : r.val < 7 := r.isLt
          refine Subtype.ext (Fin.ext ?_); change (6 : ℕ) = r.val; omega,
        fun i ↦ Fin.ext (by have := i.isLt; omega)⟩, Nat.card_fin]
  have h42 : (4 : ℕ).choose 2 = 6 := rfl
  have hmaj012 : 1 - 1 / ((Fintype.card (Fin 4)).choose 2 : ℝ) <
      (Nat.card {r : Fin 7 // DisplaysNesting ({0, 1} : Set (Fin 4)) {2} (T r)} : ℝ) /
        (Fintype.card (Fin 7) : ℝ) := by
    rw [hcard6, Fintype.card_fin, Fintype.card_fin, h42]; norm_num
  have hmin021 :
      (Nat.card {r : Fin 7 // DisplaysNesting ({0, 2} : Set (Fin 4)) {1} (T r)} : ℝ) /
        (Fintype.card (Fin 7) : ℝ) < 1 / ((Fintype.card (Fin 4)).choose 2 : ℝ) := by
    rw [hcard1, Fintype.card_fin, Fintype.card_fin, h42]; norm_num
  exact ⟨by rw [card_taxonPair, Fintype.card_fin]; decide, T₁, T₂, T, TOpt,
    hT₁_tree, hT₂_tree, hT₁₂_ne, hT₁_n012, hT₂_n012, hT₁_n021, hT₂_n021,
    hmin, hTOpt_tree, hTOpt_hull,
    displaysNesting_of_isMinOn_asymMedianObj_of_proportion_gt hT_tree hA01 hmaj012 hmin,
    not_displaysNesting_of_isMinOn_asymMedianObj_of_proportion_lt hT_tree hA02 hmin021 hmin⟩

end Witnesses

end Papers.arxiv_2307_04465
