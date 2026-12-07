module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Independence of Essential
   Sets in Finite Implication Bases", arXiv:2304.06837, https://arxiv.org/abs/2304.06837v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06837.QuasiClosedBases

import Mathlib.Tactic.FinCases

/-!
# Optimal Implication Bases and Right-Side Invariance

This module formalizes the optimal-basis corollary `\label{OptRight}` of Todd Bichoupan,
*Independence of Essential Sets in Finite Implication Bases* (`arXiv:2304.06837v2`), resolving
Conjecture 67 of Adaricheva–Nation (2014) under standard Lean axioms.

Given a finite closure system `⟨X, ϕ⟩`, an essential set `E ∈ essentialSets ϕ`, and any two
total-size optimal bases `Γ₁` and `Γ₂` for `⟨X, ϕ⟩`, the sum of conclusion cardinalities over all
implications `(A → B)` with `ϕ A = E` depends only on `ϕ` and `E`, not on the choice of optimal
basis. The proof combines left–right optimality decomposition (following Wild 1994, Theorem 5(c)
and Maier 1980) with essential-set slice replacement (`mixBasis`). We also establish the finite
enumeration sum version `optRight_sum_fin` and verify non-vacuity via concrete witnesses on
`Fin 3` (`Set.chainConvexityFin3`) and `Fin 2` (`nonEmptyClosureFin2`, where two optimal bases
have distinct rule counts `1 ≠ 2` in the `Set.univ` slice while sharing right-size `2`).

## Main declarations

- `Papers.arxiv_2304_06837.basisSize`, `Papers.arxiv_2304_06837.basisRightSize`,
  `Papers.arxiv_2304_06837.IsOptimalBasis`, `Papers.arxiv_2304_06837.implicationSlice`:
  total size, right-side size, total-size optimal bases, and premise-closure slices bridged to
  `PaperLib.Order.ImplicationalBase`.
- `Papers.arxiv_2304_06837.isOptimalBasis_iff_isLeftOptimumBase_and_isRightOptimumBase`,
  `Papers.arxiv_2304_06837.IsOptimalBasis.exists_min_premise_of_isCritical`,
  `Papers.arxiv_2304_06837.leftSize_implicationSlice_eq_of_isOptimalBasis`: left–right
  decomposition, Wild's minimal-premise property at critical sets, and slicewise left-size
  invariance across optimal bases.
- `Papers.arxiv_2304_06837.optRight`, `Papers.arxiv_2304_06837.optRight_sum_fin`:
  invariance of the right-side cardinality sum in any essential-set slice of an optimal basis.
- `Papers.arxiv_2304_06837.chainClosureOpFin3`,
  `Papers.arxiv_2304_06837.isOptimalBasis_chainOptimumBaseFin3`,
  `Papers.arxiv_2304_06837.optRight_chainOptimumBaseFin3`,
  `Papers.arxiv_2304_06837.essentialSets_chainClosureOpFin3`,
  `Papers.arxiv_2304_06837.quasInc_witness_fin3`,
  `Papers.arxiv_2304_06837.quasBasis_witness_fin3`,
  `Papers.arxiv_2304_06837.mixBasis_fin_witness_fin3`,
  `Papers.arxiv_2304_06837.nonEmptyClosureFin2`,
  `Papers.arxiv_2304_06837.isOptimalBasis_nonEmptyOptBase1Fin2`,
  `Papers.arxiv_2304_06837.isOptimalBasis_nonEmptyOptBase2Fin2`: concrete `Fin 3` and `Fin 2`
  non-vacuity and distinct-cardinality witnesses.

## Source correspondence

Corresponds to `main.tex` (lines 88–97, Corollary `\label{OptRight}`
and its proof).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_06837

open Set
open PaperLib
open ImplicationalBase

section Definitions

variable {X : Type*}

/-- The total size of an implication set `Γ`, defined as the sum of premise and conclusion
cardinalities over all implications in `Γ`. -/
@[expose] noncomputable def basisSize (Γ : Set (Set.Implication X)) : ℕ :=
  Set.totalSize Γ

/-- Definitional equality for `basisSize`. -/
theorem basisSize_def (Γ : Set (Set.Implication X)) : basisSize Γ = Set.totalSize Γ :=
  rfl

/-- `basisSize` coincides with `Set.totalSize`. -/
@[simp]
theorem basisSize_eq_totalSize (Γ : Set (Set.Implication X)) : basisSize Γ = Set.totalSize Γ :=
  rfl

/-- On a finite ground type `X`, `basisSize Γ` splits as `Set.leftSize Γ + Set.rightSize Γ`. -/
theorem basisSize_eq_leftSize_add_rightSize [Finite X] (Γ : Set (Set.Implication X)) :
    basisSize Γ = Set.leftSize Γ + Set.rightSize Γ :=
  Set.totalSize_eq_leftSize_add_rightSize Γ

/-- The sum of conclusion cardinalities over all implications in `Γ`. -/
@[expose] noncomputable def basisRightSize (Γ : Set (Set.Implication X)) : ℕ :=
  Set.rightSize Γ

/-- Definitional equality for `basisRightSize`. -/
theorem basisRightSize_def (Γ : Set (Set.Implication X)) :
    basisRightSize Γ = Set.rightSize Γ :=
  rfl

/-- `basisRightSize` coincides with `Set.rightSize`. -/
@[simp]
theorem basisRightSize_eq_rightSize (Γ : Set (Set.Implication X)) :
    basisRightSize Γ = Set.rightSize Γ :=
  rfl

/-- An implication set `Γ` is an *optimal basis* for `⟨X, ϕ⟩` if it is a basis for `ϕ` minimizing
`basisSize` among all implication bases for `ϕ`. -/
@[expose] def IsOptimalBasis (ϕ : ClosureOperator (Set X)) (Γ : Set (Set.Implication X)) : Prop :=
  Set.IsOptimumBase (closedSets ϕ) Γ

/-- Definitional equality for `IsOptimalBasis`. -/
theorem isOptimalBasis_def (ϕ : ClosureOperator (Set X)) (Γ : Set (Set.Implication X)) :
    IsOptimalBasis ϕ Γ = Set.IsOptimumBase (closedSets ϕ) Γ :=
  rfl

/-- `IsOptimalBasis ϕ Γ` coincides with `Set.IsOptimumBase (closedSets ϕ) Γ`. -/
theorem isOptimalBasis_iff_isOptimumBase {ϕ : ClosureOperator (Set X)}
    {Γ : Set (Set.Implication X)} :
    IsOptimalBasis ϕ Γ ↔ Set.IsOptimumBase (closedSets ϕ) Γ :=
  Iff.rfl

/-- Characterization of `IsOptimalBasis ϕ Γ` in terms of `IsBasisFor` and `basisSize`. -/
@[simp]
theorem isOptimalBasis_iff {ϕ : ClosureOperator (Set X)} {Γ : Set (Set.Implication X)} :
    IsOptimalBasis ϕ Γ ↔
      IsBasisFor ϕ Γ ∧ ∀ Γ', IsBasisFor ϕ Γ' → basisSize Γ ≤ basisSize Γ' := by
  rw [isOptimalBasis_def, Set.isOptimumBase_iff, isBasisFor_def]
  simp only [basisSize_eq_totalSize]
  rfl

/-- Every optimal basis for `ϕ` is an implication basis for `ϕ`. -/
theorem IsOptimalBasis.isBasisFor {ϕ : ClosureOperator (Set X)} {Γ : Set (Set.Implication X)}
    (hΓ : IsOptimalBasis ϕ Γ) : IsBasisFor ϕ Γ :=
  hΓ.1

/-- An optimal basis for `ϕ` has `basisSize` at most that of any basis `Γ'` for `ϕ`. -/
theorem IsOptimalBasis.basisSize_le {ϕ : ClosureOperator (Set X)}
    {Γ Γ' : Set (Set.Implication X)} (hΓ : IsOptimalBasis ϕ Γ) (hΓ' : IsBasisFor ϕ Γ') :
    basisSize Γ ≤ basisSize Γ' :=
  hΓ.2 hΓ'

/-- The slice of implications in `Γ` whose premise has `ϕ`-closure `E`. -/
@[expose] def implicationSlice (ϕ : ClosureOperator (Set X)) (Γ : Set (Set.Implication X))
    (E : Set X) : Set (Set.Implication X) :=
  {r ∈ Γ | ϕ r.premise = E}

/-- Definitional equality for `implicationSlice`. -/
theorem implicationSlice_def (ϕ : ClosureOperator (Set X)) (Γ : Set (Set.Implication X))
    (E : Set X) :
    implicationSlice ϕ Γ E = {r ∈ Γ | ϕ r.premise = E} :=
  rfl

/-- Membership characterization for `implicationSlice`. -/
@[simp, grind =]
theorem mem_implicationSlice_iff {ϕ : ClosureOperator (Set X)} {Γ : Set (Set.Implication X)}
    {E : Set X} {r : Set.Implication X} :
    r ∈ implicationSlice ϕ Γ E ↔ r ∈ Γ ∧ ϕ r.premise = E :=
  Iff.rfl

/-- Every slice `implicationSlice ϕ Γ E` is a subset of `Γ`. -/
theorem implicationSlice_subset (ϕ : ClosureOperator (Set X)) (Γ : Set (Set.Implication X))
    (E : Set X) : implicationSlice ϕ Γ E ⊆ Γ :=
  fun _ hr ↦ hr.1

/-- `implicationSlice ϕ Γ E` coincides with `Set.implicationClass (closedSets ϕ) Γ E`. -/
theorem implicationSlice_eq_implicationClass (ϕ : ClosureOperator (Set X))
    (Γ : Set (Set.Implication X)) (E : Set X) :
    implicationSlice ϕ Γ E = Set.implicationClass (closedSets ϕ) Γ E := by
  ext r
  simp [implicationSlice_def, Set.mem_implicationClass_iff]

/-- If `E` is not closed under `ϕ`, then `implicationSlice ϕ Γ E` is empty. -/
theorem implicationSlice_eq_empty_of_notMem {ϕ : ClosureOperator (Set X)}
    (Γ : Set (Set.Implication X)) {E : Set X} (hE : E ∉ closedSets ϕ) :
    implicationSlice ϕ Γ E = ∅ := by
  ext r
  simp only [mem_implicationSlice_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hEq
  exact hE (mem_closedSets_iff.mpr (hEq ▸ ϕ.idempotent r.premise))

/-- Partition of `basisSize Γ` across premise-closure slices on `[Finite X]`. -/
theorem basisSize_eq_finsum_implicationSlice [Finite X] (ϕ : ClosureOperator (Set X))
    (Γ : Set (Set.Implication X)) :
    basisSize Γ = ∑ᶠ K : Set X, basisSize (implicationSlice ϕ Γ K) := by
  simp_rw [basisSize_eq_totalSize, implicationSlice_eq_implicationClass]
  exact Set.totalSize_eq_finsum_implicationClass (closedSets ϕ) Γ

/-- Partition of `Set.leftSize Γ` across premise-closure slices on `[Finite X]`. -/
theorem leftSize_eq_finsum_implicationSlice [Finite X] (ϕ : ClosureOperator (Set X))
    (Γ : Set (Set.Implication X)) :
    Set.leftSize Γ = ∑ᶠ K : Set X, Set.leftSize (implicationSlice ϕ Γ K) := by
  simp_rw [implicationSlice_eq_implicationClass]
  exact Set.leftSize_eq_finsum_implicationClass (closedSets ϕ) Γ

/-- Partition of `Set.rightSize Γ` across premise-closure slices on `[Finite X]`. -/
theorem rightSize_eq_finsum_implicationSlice [Finite X] (ϕ : ClosureOperator (Set X))
    (Γ : Set (Set.Implication X)) :
    Set.rightSize Γ = ∑ᶠ K : Set X, Set.rightSize (implicationSlice ϕ Γ K) := by
  simp_rw [implicationSlice_eq_implicationClass]
  exact Set.rightSize_eq_finsum_implicationClass (closedSets ϕ) Γ

end Definitions

section LeftOptimality

variable {X : Type*}

/-- On a finite ground type `X`, an implication basis `Γ` for `ϕ` is optimal if and only if it is
simultaneously left-optimum and right-optimum. -/
theorem isOptimalBasis_iff_isLeftOptimumBase_and_isRightOptimumBase [Finite X]
    (ϕ : ClosureOperator (Set X)) (Γ : Set (Set.Implication X)) :
    IsOptimalBasis ϕ Γ ↔
      Set.IsLeftOptimumBase (closedSets ϕ) Γ ∧ Set.IsRightOptimumBase (closedSets ϕ) Γ :=
  Set.isOptimumBase_iff_isLeftOptimumBase_and_isRightOptimumBase (isClosureSystem_closedSets ϕ)

/-- Every optimal basis for `ϕ` is left-optimum. -/
theorem IsOptimalBasis.isLeftOptimumBase [Finite X] {ϕ : ClosureOperator (Set X)}
    {Γ : Set (Set.Implication X)} (hΓ : IsOptimalBasis ϕ Γ) :
    Set.IsLeftOptimumBase (closedSets ϕ) Γ :=
  ((isOptimalBasis_iff_isLeftOptimumBase_and_isRightOptimumBase ϕ Γ).mp hΓ).1

/-- Every optimal basis for `ϕ` is right-optimum. -/
theorem IsOptimalBasis.isRightOptimumBase [Finite X] {ϕ : ClosureOperator (Set X)}
    {Γ : Set (Set.Implication X)} (hΓ : IsOptimalBasis ϕ Γ) :
    Set.IsRightOptimumBase (closedSets ϕ) Γ :=
  ((isOptimalBasis_iff_isLeftOptimumBase_and_isRightOptimumBase ϕ Γ).mp hΓ).2

/-- Wild's minimal-premise property at critical sets: in an optimal basis `Γ` for `⟨X, ϕ⟩`, every
critical set `C` is represented by an implication `r ∈ Γ` with `r.premise ⊆ C`, `ϕ r.premise = ϕ C`,
`saturationOp ϕ r.premise = C`, and minimal premise cardinality among all subsets of `C` with the
same `ϕ`-closure. -/
theorem IsOptimalBasis.exists_min_premise_of_isCritical [Finite X]
    {ϕ : ClosureOperator (Set X)} {Γ : Set (Set.Implication X)} (hΓ : IsOptimalBasis ϕ Γ)
    {C : Set X} (hC : IsCritical ϕ C) :
    ∃ r ∈ Γ, r.premise ⊆ C ∧ ϕ r.premise = ϕ C ∧ saturationOp ϕ r.premise = C ∧
      ∀ ⦃Y : Set X⦄, Y ⊆ C → ϕ Y = ϕ C → r.premise.ncard ≤ Y.ncard := by
  have hSys := isClosureSystem_closedSets ϕ
  have hP : Set.IsPseudoClosed (closedSets ϕ) C := isCritical_iff_isPseudoClosed.mp hC
  obtain ⟨r, hr, hsub, hHull, hmin⟩ :=
    hΓ.isLeftOptimumBase.exists_min_premise_of_isPseudoClosed hSys hP
  have hPhi : ϕ r.premise = ϕ C := by
    simpa only [convexityHull_closedSets_eq] using hHull
  have hSat : saturationOp ϕ r.premise = C := by
    rw [coe_saturationOp]
    exact hP.saturation_eq_of_subset_of_convexityHull_eq hSys hsub hHull
  refine ⟨r, hr, hsub, hPhi, hSat, fun Y hYC hYPhi ↦ ?_⟩
  apply hmin hYC
  simpa only [convexityHull_closedSets_eq] using hYPhi

private lemma leftSize_union_le [Finite X] (Γ₁ Γ₂ : Set (Set.Implication X)) :
    Set.leftSize (Γ₁ ∪ Γ₂) ≤ Set.leftSize Γ₁ + Set.leftSize Γ₂ := by
  have h := finsum_mem_union_inter (f := fun r : Set.Implication X ↦ r.premise.ncard)
    Γ₁.toFinite Γ₂.toFinite
  exact Nat.le.intro h

private lemma leftSize_implicationSlice_le_of_isLeftOptimumBase [Finite X]
    {ϕ : ClosureOperator (Set X)} {Γ₁ Γ₂ : Set (Set.Implication X)}
    (hL₁ : Set.IsLeftOptimumBase (closedSets ϕ) Γ₁) (hB₂ : IsBasisFor ϕ Γ₂)
    {K : Set X} (hK : K ∈ closedSets ϕ) :
    Set.leftSize (implicationSlice ϕ Γ₁ K) ≤ Set.leftSize (implicationSlice ϕ Γ₂ K) := by
  let C₁ : Set (Set.Implication X) := implicationSlice ϕ Γ₁ K
  let C₂ : Set (Set.Implication X) := implicationSlice ϕ Γ₂ K
  have hBaseSplice : IsBasisFor ϕ ((Γ₁ \ C₁) ∪ C₂) := by
    change Set.IsImplicationalBase (closedSets ϕ) ((Γ₁ \ C₁) ∪ C₂)
    rw [show C₁ = Set.implicationClass (closedSets ϕ) Γ₁ K from
        implicationSlice_eq_implicationClass ϕ Γ₁ K,
      show C₂ = Set.implicationClass (closedSets ϕ) Γ₂ K from
        implicationSlice_eq_implicationClass ϕ Γ₂ K]
    exact hL₁.1.sdiff_implicationClass_union (isClosureSystem_closedSets ϕ) hB₂ hK
  have hLeftLe : Set.leftSize Γ₁ ≤ Set.leftSize ((Γ₁ \ C₁) ∪ C₂) := hL₁.2 hBaseSplice
  have hSplit : Set.leftSize Γ₁ = Set.leftSize (Γ₁ \ C₁) + Set.leftSize C₁ := by
    conv_lhs => rw [← sdiff_union_of_subset (implicationSlice_subset ϕ Γ₁ K)]
    exact Set.leftSize_union disjoint_sdiff_left
  have hUnion : Set.leftSize ((Γ₁ \ C₁) ∪ C₂) ≤ Set.leftSize (Γ₁ \ C₁) + Set.leftSize C₂ :=
    leftSize_union_le (Γ₁ \ C₁) C₂
  have hC : Set.leftSize C₁ ≤ Set.leftSize C₂ := by omega
  exact hC

/-- **Left-size slice invariance across optimal bases**: for any two optimal bases `Γ₁` and `Γ₂` of
`⟨X, ϕ⟩` and any `K : Set X`, the premise-cardinality sums of their `K`-slices coincide. -/
theorem leftSize_implicationSlice_eq_of_isOptimalBasis [Finite X]
    {ϕ : ClosureOperator (Set X)} {Γ₁ Γ₂ : Set (Set.Implication X)}
    (hΓ₁ : IsOptimalBasis ϕ Γ₁) (hΓ₂ : IsOptimalBasis ϕ Γ₂) (K : Set X) :
    Set.leftSize (implicationSlice ϕ Γ₁ K) = Set.leftSize (implicationSlice ϕ Γ₂ K) := by
  by_cases hK : K ∈ closedSets ϕ
  · exact le_antisymm
      (leftSize_implicationSlice_le_of_isLeftOptimumBase hΓ₁.isLeftOptimumBase hΓ₂.isBasisFor hK)
      (leftSize_implicationSlice_le_of_isLeftOptimumBase hΓ₂.isLeftOptimumBase hΓ₁.isBasisFor hK)
  · rw [implicationSlice_eq_empty_of_notMem Γ₁ hK, implicationSlice_eq_empty_of_notMem Γ₂ hK]

end LeftOptimality

section OptRight

variable {X : Type*}

private lemma finsum_mem_nat_le_of_le {β : Type*} {f g : β → ℕ} {s : Set β} (hs : s.Finite)
    (hle : ∀ x ∈ s, f x ≤ g x) : (∑ᶠ x ∈ s, f x) ≤ ∑ᶠ x ∈ s, g x := by
  refine Set.Finite.induction_on_subset (motive := fun t _ ↦ (∑ᶠ x ∈ t, f x) ≤ ∑ᶠ x ∈ t, g x)
    s hs (by simp) fun {a t} has hts hat ih ↦ ?_
  rw [finsum_mem_insert f hat (hs.subset hts), finsum_mem_insert g hat (hs.subset hts)]
  exact Nat.add_le_add (hle a has) ih

private lemma finsum_univ_split [Finite X] (f : Set X → ℕ) (E : Set X) :
    (∑ᶠ K : Set X, f K) = f E + ∑ᶠ K ∈ (Set.univ : Set (Set X)) \ {E}, f K := by
  let U' : Set (Set X) := Set.univ \ {E}
  have hUniv : (Set.univ : Set (Set X)) = insert E U' := by
    ext K
    simp only [U', mem_univ, mem_insert_iff, mem_sdiff, mem_singleton_iff, true_and, true_iff]
    exact eq_or_ne K E
  have hNot : E ∉ U' := fun h ↦ h.2 rfl
  calc
    (∑ᶠ K : Set X, f K) = ∑ᶠ K ∈ (Set.univ : Set (Set X)), f K := (finsum_mem_univ f).symm
    _ = ∑ᶠ K ∈ insert E U', f K := by rw [hUniv]
    _ = f E + ∑ᶠ K ∈ U', f K := finsum_mem_insert f hNot U'.toFinite

private lemma optRight_le [Finite X] (ϕ : ClosureOperator (Set X)) {E : Set X}
    (hE : E ∈ essentialSets ϕ) {Γ₁ Γ₂ : Set (Set.Implication X)}
    (hΓ₁ : IsOptimalBasis ϕ Γ₁) (hΓ₂ : IsOptimalBasis ϕ Γ₂) :
    Set.rightSize (implicationSlice ϕ Γ₁ E) ≤ Set.rightSize (implicationSlice ϕ Γ₂ E) := by
  classical
  let Γ_mix : Set X → Set (Set.Implication X) := fun K ↦ if K = E then Γ₂ else Γ₁
  let Γ'' : Set (Set.Implication X) := ⋃ K ∈ essentialSets ϕ, {r ∈ Γ_mix K | ϕ r.premise = K}
  have hMix : IsBasisFor ϕ Γ'' := by
    refine mixBasis ϕ Γ_mix fun K _ ↦ ?_
    by_cases hKE : K = E
    · simpa [Γ_mix, hKE] using hΓ₂.isBasisFor
    · simpa [Γ_mix, hKE] using hΓ₁.isBasisFor
  have hSliceEq : implicationSlice ϕ Γ'' E = implicationSlice ϕ Γ₂ E := by
    ext r
    simp only [mem_implicationSlice_iff, Γ'', mem_iUnion, mem_sep_iff, exists_prop]
    refine ⟨fun ⟨⟨K, _, hrK, hKm⟩, hrE⟩ ↦ ?_, fun ⟨hr2, hrE⟩ ↦ ?_⟩
    · have hKE : K = E := hKm.symm.trans hrE
      subst hKE
      simp only [Γ_mix, ↓reduceIte] at hrK
      exact ⟨hrK, hrE⟩
    · refine ⟨⟨E, hE, ?_, hrE⟩, hrE⟩
      simp only [Γ_mix, ↓reduceIte]
      exact hr2
  have hSliceSub : ∀ {K : Set X}, K ≠ E → implicationSlice ϕ Γ'' K ⊆ implicationSlice ϕ Γ₁ K := by
    intro K hKE r hr
    simp only [mem_implicationSlice_iff, Γ'', mem_iUnion, mem_sep_iff, exists_prop] at hr ⊢
    rcases hr with ⟨⟨K', _, hrK', hK'm⟩, hrK⟩
    have hKK' : K' = K := hK'm.symm.trans hrK
    subst hKK'
    simp only [Γ_mix, hKE, ↓reduceIte] at hrK'
    exact ⟨hrK', hrK⟩
  let U' : Set (Set X) := Set.univ \ {E}
  have hRestLe :
      (∑ᶠ K ∈ U', basisSize (implicationSlice ϕ Γ'' K)) ≤
        ∑ᶠ K ∈ U', basisSize (implicationSlice ϕ Γ₁ K) := by
    refine finsum_mem_nat_le_of_le U'.toFinite fun K hKU' ↦ ?_
    have hKE : K ≠ E := hKU'.2
    rw [basisSize_eq_totalSize, basisSize_eq_totalSize]
    exact Set.totalSize_mono (hSliceSub hKE)
  have hSplit1 : basisSize Γ₁ =
      basisSize (implicationSlice ϕ Γ₁ E) +
        ∑ᶠ K ∈ U', basisSize (implicationSlice ϕ Γ₁ K) := by
    rw [basisSize_eq_finsum_implicationSlice ϕ Γ₁]
    exact finsum_univ_split (fun K ↦ basisSize (implicationSlice ϕ Γ₁ K)) E
  have hSplit2 : basisSize Γ'' =
      basisSize (implicationSlice ϕ Γ₂ E) +
        ∑ᶠ K ∈ U', basisSize (implicationSlice ϕ Γ'' K) := by
    rw [basisSize_eq_finsum_implicationSlice ϕ Γ'',
      finsum_univ_split (fun K ↦ basisSize (implicationSlice ϕ Γ'' K)) E, hSliceEq]
  have hSizeLe : basisSize Γ₁ ≤ basisSize Γ'' := hΓ₁.basisSize_le hMix
  have hSliceTot : basisSize (implicationSlice ϕ Γ₁ E) ≤ basisSize (implicationSlice ϕ Γ₂ E) := by
    omega
  rw [basisSize_eq_leftSize_add_rightSize, basisSize_eq_leftSize_add_rightSize] at hSliceTot
  have hLeftEq :
      Set.leftSize (implicationSlice ϕ Γ₁ E) = Set.leftSize (implicationSlice ϕ Γ₂ E) :=
    leftSize_implicationSlice_eq_of_isOptimalBasis hΓ₁ hΓ₂ E
  omega

/-- **Optimal basis right-side invariance**: on a finite closure system `⟨X, ϕ⟩`, for any
essential set `E ∈ essentialSets ϕ`, the sum of conclusion cardinalities of all implications
`(A → B)` with `ϕ A = E` is identical across all optimal bases for `ϕ`. -/
theorem optRight [Finite X] (ϕ : ClosureOperator (Set X)) {E : Set X}
    (hE : E ∈ essentialSets ϕ) {Γ₁ Γ₂ : Set (Set.Implication X)}
    (hΓ₁ : IsOptimalBasis ϕ Γ₁) (hΓ₂ : IsOptimalBasis ϕ Γ₂) :
    Set.rightSize (implicationSlice ϕ Γ₁ E) = Set.rightSize (implicationSlice ϕ Γ₂ E) :=
  le_antisymm (optRight_le ϕ hE hΓ₁ hΓ₂) (optRight_le ϕ hE hΓ₂ hΓ₁)

/-- `basisRightSize` formulation of `optRight`. -/
theorem optRight_basisRightSize [Finite X] (ϕ : ClosureOperator (Set X)) {E : Set X}
    (hE : E ∈ essentialSets ϕ) {Γ₁ Γ₂ : Set (Set.Implication X)}
    (hΓ₁ : IsOptimalBasis ϕ Γ₁) (hΓ₂ : IsOptimalBasis ϕ Γ₂) :
    basisRightSize (implicationSlice ϕ Γ₁ E) = basisRightSize (implicationSlice ϕ Γ₂ E) :=
  optRight ϕ hE hΓ₁ hΓ₂

private lemma rightSize_eq_sum_fin [Finite X] {S : Set (Set.Implication X)} {n : ℕ}
    (e : Fin n ≃ S) :
    Set.rightSize S = ∑ i : Fin n, (e i).1.conclusion.ncard := by
  classical
  rw [Set.rightSize_def, finsum_mem_eq_finite_toFinset_sum _ S.toFinite]
  refine (Finset.sum_bij (fun (i : Fin n) _ ↦ (e i).1)
    (fun i _ ↦ S.toFinite.mem_toFinset.mpr (e i).2)
    (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
    (fun r hr ↦ ⟨e.symm ⟨r, S.toFinite.mem_toFinset.mp hr⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)).symm

/-- **Finite-enumeration sum formulation of `optRight`**: for any enumerations of the `E`-slices of
two optimal bases `Γ₁` and `Γ₂` of `⟨X, ϕ⟩`, the sums `|B₁| + ... + |Bₙ|` of conclusion
cardinalities coincide, even when the slice cardinalities `n₁` and `n₂` differ. -/
theorem optRight_sum_fin [Finite X] (ϕ : ClosureOperator (Set X)) {E : Set X}
    (hE : E ∈ essentialSets ϕ) {Γ₁ Γ₂ : Set (Set.Implication X)}
    (hΓ₁ : IsOptimalBasis ϕ Γ₁) (hΓ₂ : IsOptimalBasis ϕ Γ₂)
    {n₁ n₂ : ℕ} (e₁ : Fin n₁ ≃ implicationSlice ϕ Γ₁ E)
    (e₂ : Fin n₂ ≃ implicationSlice ϕ Γ₂ E) :
    ∑ i : Fin n₁, (e₁ i).1.conclusion.ncard = ∑ j : Fin n₂, (e₂ j).1.conclusion.ncard := by
  rw [← rightSize_eq_sum_fin e₁, ← rightSize_eq_sum_fin e₂]
  exact optRight ϕ hE hΓ₁ hΓ₂

end OptRight

section Witnesses

/-- Closure operator on `Set (Fin 3)` associated with `Set.chainConvexityFin3`. -/
@[expose] def chainClosureOpFin3 : ClosureOperator (Set (Fin 3)) :=
  Set.isConvexGeometryFamily_chainConvexityFin3.isClosureSystem.closureOperator

/-- The closed sets of `chainClosureOpFin3` are precisely `Set.chainConvexityFin3`. -/
@[simp]
theorem closedSets_chainClosureOpFin3 :
    closedSets chainClosureOpFin3 = Set.chainConvexityFin3 := by
  ext S
  simp [closedSets_def, chainClosureOpFin3]

/-- `{0, 1}` is an essential set of `chainClosureOpFin3`. -/
theorem mem_essentialSets_chainClosureOpFin3_zero_one :
    ({0, 1} : Set (Fin 3)) ∈ essentialSets chainClosureOpFin3 := by
  rw [mem_essentialSets_iff_isEssentialClosed, closedSets_chainClosureOpFin3]
  exact Set.isEssentialClosed_chainConvexityFin3_zero_one

/-- `Set.univ` is an essential set of `chainClosureOpFin3`. -/
theorem mem_essentialSets_chainClosureOpFin3_univ :
    (Set.univ : Set (Fin 3)) ∈ essentialSets chainClosureOpFin3 := by
  rw [mem_essentialSets_iff_isEssentialClosed, closedSets_chainClosureOpFin3]
  exact Set.isEssentialClosed_chainConvexityFin3_univ

/-- `Set.chainOptimumBaseFin3` is an optimal basis for `chainClosureOpFin3`. -/
theorem isOptimalBasis_chainOptimumBaseFin3 :
    IsOptimalBasis chainClosureOpFin3 Set.chainOptimumBaseFin3 := by
  rw [isOptimalBasis_iff_isOptimumBase, closedSets_chainClosureOpFin3]
  exact Set.isOptimumBase_chainOptimumBaseFin3

/-- The `{0, 1}`-slice of `Set.chainOptimumBaseFin3` has right-size `1`. -/
@[simp]
theorem rightSize_implicationSlice_chainOptimumBaseFin3_zero_one :
    Set.rightSize (implicationSlice chainClosureOpFin3 Set.chainOptimumBaseFin3 {0, 1}) = 1 := by
  have hSlice :
      implicationSlice chainClosureOpFin3 Set.chainOptimumBaseFin3 {0, 1} = {⟨{1}, {0}⟩} := by
    ext r
    simp only [mem_implicationSlice_iff, Set.chainOptimumBaseFin3_def, mem_insert_iff,
      mem_singleton_iff, chainClosureOpFin3, Set.IsClosureSystem.coe_closureOperator]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, hHull⟩
      · rfl
      · rw [Set.convexityHull_chainConvexityFin3_two] at hHull
        have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hHull ▸ mem_univ 2
        simp at h2
    · rintro rfl
      exact ⟨Or.inl rfl, Set.convexityHull_chainConvexityFin3_one⟩
  rw [hSlice, Set.rightSize_singleton, ncard_singleton]

/-- The `Set.univ`-slice of `Set.chainOptimumBaseFin3` has right-size `1`. -/
@[simp]
theorem rightSize_implicationSlice_chainOptimumBaseFin3_univ :
    Set.rightSize (implicationSlice chainClosureOpFin3 Set.chainOptimumBaseFin3 Set.univ) = 1 := by
  have hSlice :
      implicationSlice chainClosureOpFin3 Set.chainOptimumBaseFin3 Set.univ = {⟨{2}, {1}⟩} := by
    ext r
    simp only [mem_implicationSlice_iff, Set.chainOptimumBaseFin3_def, mem_insert_iff,
      mem_singleton_iff, chainClosureOpFin3, Set.IsClosureSystem.coe_closureOperator]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, hHull⟩
      · rw [Set.convexityHull_chainConvexityFin3_one] at hHull
        have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hHull ▸ mem_univ 2
        simp at h2
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Set.convexityHull_chainConvexityFin3_two⟩
  rw [hSlice, Set.rightSize_singleton, ncard_singleton]

/-- Instantiation of `optRight` on `chainClosureOpFin3`: every optimal basis `Γ'` for
`chainClosureOpFin3` has right-size `1` in both essential slices `{0, 1}` and `Set.univ`,
agreeing with `Set.chainOptimumBaseFin3`. -/
theorem optRight_chainOptimumBaseFin3 {Γ' : Set (Set.Implication (Fin 3))}
    (hΓ' : IsOptimalBasis chainClosureOpFin3 Γ') :
    Set.rightSize (implicationSlice chainClosureOpFin3 Γ' {0, 1}) = 1 ∧
      Set.rightSize (implicationSlice chainClosureOpFin3 Γ' Set.univ) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← rightSize_implicationSlice_chainOptimumBaseFin3_zero_one]
    exact optRight chainClosureOpFin3 mem_essentialSets_chainClosureOpFin3_zero_one hΓ'
      isOptimalBasis_chainOptimumBaseFin3
  · rw [← rightSize_implicationSlice_chainOptimumBaseFin3_univ]
    exact optRight chainClosureOpFin3 mem_essentialSets_chainClosureOpFin3_univ hΓ'
      isOptimalBasis_chainOptimumBaseFin3

/-- The essential sets of `chainClosureOpFin3` are `{0, 1}` and `Set.univ`. -/
theorem essentialSets_chainClosureOpFin3 :
    essentialSets chainClosureOpFin3 = {({0, 1} : Set (Fin 3)), Set.univ} := by
  ext E
  rw [mem_essentialSets_iff_isEssentialClosed, closedSets_chainClosureOpFin3,
    mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hE ↦ ?_, ?_⟩
  · have hMem : E ∈ Set.chainConvexityFin3 := hE.mem
    rcases Set.mem_chainConvexityFin3_iff.mp hMem with rfl | rfl | rfl | rfl
    · exact absurd hE Set.not_isEssentialClosed_chainConvexityFin3_empty
    · exact absurd hE Set.not_isEssentialClosed_chainConvexityFin3_zero
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Set.isEssentialClosed_chainConvexityFin3_zero_one
    · exact Set.isEssentialClosed_chainConvexityFin3_univ

/-- Non-vacuity witness for `quasInc` on `Fin 3`: `closedSets chainClosureOpFin3` is strictly
contained in `closedSets (ClosureOperator.id (Set (Fin 3)))`, and `quasInc` yields a
quasi-closed set of `chainClosureOpFin3` belonging to `closedSets (ClosureOperator.id _)`. -/
theorem quasInc_witness_fin3 :
    closedSets chainClosureOpFin3 ⊂ closedSets (ClosureOperator.id (Set (Fin 3))) ∧
      ∃ Q : Set (Fin 3), IsQuasiClosedByInter chainClosureOpFin3 Q ∧
        Q ∈ closedSets (ClosureOperator.id (Set (Fin 3))) := by
  have hId : closedSets (ClosureOperator.id (Set (Fin 3))) = Set.univ := by
    ext S
    simp [closedSets_def]
  have hss :
      closedSets chainClosureOpFin3 ⊂ closedSets (ClosureOperator.id (Set (Fin 3))) := by
    rw [hId]
    refine ⟨subset_univ _, fun hUniv ↦ ?_⟩
    have h1 : ({1} : Set (Fin 3)) ∈ closedSets chainClosureOpFin3 := hUniv (mem_univ _)
    rw [closedSets_chainClosureOpFin3] at h1
    exact Set.isQuasiClosed_chainConvexityFin3_one.notMem h1
  exact ⟨hss, quasInc hss⟩

/-- Non-vacuity witness for `quasBasis` on `Fin 3`: `Set.chainOptimumBaseFin3` is an implication
basis for `chainClosureOpFin3`, and every quasi-closed set of `chainClosureOpFin3` is separated by
some implication in `Set.chainOptimumBaseFin3`. -/
theorem quasBasis_witness_fin3 :
    IsBasisFor chainClosureOpFin3 Set.chainOptimumBaseFin3 ∧
      (∀ r ∈ Set.chainOptimumBaseFin3,
        r.conclusion ⊆ chainClosureOpFin3 r.premise) ∧
      ∀ Q : Set (Fin 3), IsQuasiClosedByInter chainClosureOpFin3 Q →
        ∃ r ∈ Set.chainOptimumBaseFin3, r.premise ⊆ Q ∧ ¬ r.conclusion ⊆ Q := by
  have hB : IsBasisFor chainClosureOpFin3 Set.chainOptimumBaseFin3 :=
    isOptimalBasis_chainOptimumBaseFin3.isBasisFor
  obtain ⟨h1, h2⟩ := (quasBasis chainClosureOpFin3 Set.chainOptimumBaseFin3).mp hB
  exact ⟨hB, h1, h2⟩

/-- Non-vacuity witness for `mixBasis_fin` on `Fin 3`: mixing the `{0, 1}`-slice of
`Set.chainOptimumBaseFin3` with the `Set.univ`-slice of `Set.chainFullBaseFin3` yields a valid
implication basis for `chainClosureOpFin3`. -/
theorem mixBasis_fin_witness_fin3 :
    let E : Fin 2 → Set (Fin 3) := fun i ↦ if i = 0 then ({0, 1} : Set (Fin 3)) else Set.univ
    let Γ_ : Fin 2 → Set (Set.Implication (Fin 3)) :=
      fun i ↦ if i = 0 then Set.chainOptimumBaseFin3 else Set.chainFullBaseFin3
    Set.range E = essentialSets chainClosureOpFin3 ∧
      (∀ i : Fin 2, IsBasisFor chainClosureOpFin3 (Γ_ i)) ∧
      IsBasisFor chainClosureOpFin3
        (⋃ i : Fin 2, {r ∈ Γ_ i | chainClosureOpFin3 r.premise = E i}) := by
  dsimp only
  have hRange :
      Set.range (fun i : Fin 2 ↦ if i = 0 then ({0, 1} : Set (Fin 3)) else Set.univ) =
        essentialSets chainClosureOpFin3 := by
    rw [essentialSets_chainClosureOpFin3]
    ext S
    simp only [mem_range, Fin.exists_fin_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  have hBases :
      ∀ i : Fin 2,
        IsBasisFor chainClosureOpFin3
          (if i = 0 then Set.chainOptimumBaseFin3 else Set.chainFullBaseFin3) := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte]
      exact isOptimalBasis_chainOptimumBaseFin3.isBasisFor
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [isBasisFor_iff, closedSets_chainClosureOpFin3]
      exact Set.isImplicationalBase_chainFullBaseFin3
  exact ⟨hRange, hBases, mixBasis_fin chainClosureOpFin3 2 _ hRange _ hBases⟩

/-- The two-element closure system `{Set.univ}` on `Fin 2`, where `∅` is not closed. -/
@[expose] def nonEmptyClosureFin2 : Set (Set (Fin 2)) :=
  {Set.univ}

/-- Definitional equality for `nonEmptyClosureFin2`. -/
theorem nonEmptyClosureFin2_def : nonEmptyClosureFin2 = {Set.univ} :=
  rfl

/-- Membership characterization for `nonEmptyClosureFin2`. -/
@[simp, grind =]
theorem mem_nonEmptyClosureFin2_iff {S : Set (Fin 2)} :
    S ∈ nonEmptyClosureFin2 ↔ S = Set.univ :=
  Iff.rfl

/-- `nonEmptyClosureFin2` is a closure system on `Fin 2`. -/
theorem isClosureSystem_nonEmptyClosureFin2 : Set.IsClosureSystem nonEmptyClosureFin2 := by
  refine Set.isClosureSystem_of_finite (mem_singleton _) fun S T hS hT ↦ ?_
  rw [mem_nonEmptyClosureFin2_iff.mp hS, mem_nonEmptyClosureFin2_iff.mp hT, univ_inter]
  exact mem_singleton _

/-- Closure operator on `Set (Fin 2)` associated with `nonEmptyClosureFin2`. -/
@[expose] def nonEmptyClosureOpFin2 : ClosureOperator (Set (Fin 2)) :=
  isClosureSystem_nonEmptyClosureFin2.closureOperator

/-- The closed sets of `nonEmptyClosureOpFin2` are precisely `nonEmptyClosureFin2`. -/
@[simp]
theorem closedSets_nonEmptyClosureOpFin2 :
    closedSets nonEmptyClosureOpFin2 = nonEmptyClosureFin2 := by
  ext S
  simp [closedSets_def, nonEmptyClosureOpFin2]

/-- The empty set is not closed under `nonEmptyClosureOpFin2`. -/
theorem empty_notMem_closedSets_nonEmptyClosureOpFin2 :
    (∅ : Set (Fin 2)) ∉ closedSets nonEmptyClosureOpFin2 := by
  rw [closedSets_nonEmptyClosureOpFin2, mem_nonEmptyClosureFin2_iff]
  intro h
  exact absurd (Set.ext_iff.mp h 0) (by simp)

/-- `Set.univ` is an essential set of `nonEmptyClosureOpFin2` (witnessed by `Q = ∅`). -/
theorem univ_mem_essentialSets_nonEmptyClosureOpFin2 :
    (Set.univ : Set (Fin 2)) ∈ essentialSets nonEmptyClosureOpFin2 := by
  have hQ : IsQuasiClosedByInter nonEmptyClosureOpFin2 (∅ : Set (Fin 2)) := by
    refine ⟨empty_notMem_closedSets_nonEmptyClosureOpFin2, fun S _ ↦ Or.inl (empty_subset S)⟩
  refine ⟨∅, isQuasiClosedByInter_iff_isQuasiClosed.mp hQ, ?_⟩
  apply subset_antisymm (subset_univ _)
  have hMem : nonEmptyClosureOpFin2 ∅ ∈ closedSets nonEmptyClosureOpFin2 :=
    mem_closedSets_iff.mpr (nonEmptyClosureOpFin2.idempotent ∅)
  rw [closedSets_nonEmptyClosureOpFin2, mem_nonEmptyClosureFin2_iff] at hMem
  exact hMem.symm.subset

/-- First optimal basis `Γ₁ = {∅ → Set.univ}` for `nonEmptyClosureOpFin2` (1 implication). -/
@[expose] def nonEmptyOptBase1Fin2 : Set (Set.Implication (Fin 2)) :=
  {⟨∅, Set.univ⟩}

/-- Second optimal basis `Γ₂ = {∅ → {0}, ∅ → {1}}` for `nonEmptyClosureOpFin2` (2 implications).
-/
@[expose] def nonEmptyOptBase2Fin2 : Set (Set.Implication (Fin 2)) :=
  {⟨∅, {0}⟩, ⟨∅, {1}⟩}

private lemma emptyImp_zero_ne_one :
    (⟨∅, {0}⟩ : Set.Implication (Fin 2)) ≠ ⟨∅, {1}⟩ := fun h ↦ by
  have hc : ({0} : Set (Fin 2)) = {1} := congrArg Set.Implication.conclusion h
  have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hc ▸ mem_singleton 0
  simp at h0

private lemma isImplicationalBase_nonEmptyOptBase1Fin2 :
    Set.IsImplicationalBase nonEmptyClosureFin2 nonEmptyOptBase1Fin2 := by
  rw [Set.isImplicationalBase_iff]
  ext S
  simp [nonEmptyOptBase1Fin2, nonEmptyClosureFin2, univ_subset_iff]

private lemma isImplicationalBase_nonEmptyOptBase2Fin2 :
    Set.IsImplicationalBase nonEmptyClosureFin2 nonEmptyOptBase2Fin2 := by
  rw [Set.isImplicationalBase_iff]
  ext S
  simp only [Set.mem_baseClosedSets_iff, nonEmptyOptBase2Fin2, nonEmptyClosureFin2,
    Set.satisfiesBase_insert_iff, Set.satisfiesBase_singleton_iff,
    Set.Implication.satisfiedBy_iff, empty_subset, forall_const, singleton_subset_iff,
    mem_singleton_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ext fun x ↦ by fin_cases x <;> simp [h0, h1], fun hEq ↦ ?_⟩
  rw [hEq]
  exact ⟨mem_univ 0, mem_univ 1⟩

private lemma two_le_totalSize_of_isBasis_nonEmptyClosureFin2
    {Γ : Set (Set.Implication (Fin 2))} (hΓ : Set.IsImplicationalBase nonEmptyClosureFin2 Γ) :
    2 ≤ Set.totalSize Γ := by
  have hex (x : Fin 2) : ∃ r ∈ Γ, x ∈ r.conclusion := by
    have hNot : ¬ Set.SatisfiesBase Γ ({x}ᶜ) := fun hSat ↦
      absurd (Set.ext_iff.mp (mem_singleton_iff.mp (hΓ.mem_iff_satisfiesBase.mpr hSat)) x)
        (by simp)
    rw [Set.satisfiesBase_iff] at hNot
    push Not at hNot
    obtain ⟨r, hr, hNotR⟩ := hNot
    rw [Set.Implication.satisfiedBy_iff] at hNotR
    push Not at hNotR
    obtain ⟨y, hyc, hyCompl⟩ := not_subset.mp hNotR.2
    rw [mem_compl_iff, mem_singleton_iff, not_not] at hyCompl
    exact ⟨r, hr, hyCompl ▸ hyc⟩
  obtain ⟨r₀, hr₀, h0in⟩ := hex 0
  obtain ⟨r₁, hr₁, h1in⟩ := hex 1
  have hRight2 : 2 ≤ Set.rightSize Γ := by
    by_cases hEq : r₀ = r₁
    · subst hEq
      have hSub : ({0, 1} : Set (Fin 2)) ⊆ r₀.conclusion := pair_subset h0in h1in
      have hCard : 2 ≤ r₀.conclusion.ncard := by
        calc
          2 = ({0, 1} : Set (Fin 2)).ncard := (ncard_pair (by decide)).symm
          _ ≤ r₀.conclusion.ncard := ncard_le_ncard hSub
      exact hCard.trans (Set.rightSize_singleton r₀ ▸
        Set.rightSize_mono (singleton_subset_iff.mpr hr₀))
    · have hpair : Set.rightSize {r₀, r₁} ≤ Set.rightSize Γ :=
        Set.rightSize_mono (pair_subset hr₀ hr₁)
      rw [Set.rightSize_insert (by simp [hEq]), Set.rightSize_singleton] at hpair
      have hc₀Ne : r₀.conclusion.Nonempty := ⟨0, h0in⟩
      have hc₁Ne : r₁.conclusion.Nonempty := ⟨1, h1in⟩
      have hc₀Pos : 1 ≤ r₀.conclusion.ncard := Nat.succ_le_of_lt hc₀Ne.ncard_pos
      have hc₁Pos : 1 ≤ r₁.conclusion.ncard := Nat.succ_le_of_lt hc₁Ne.ncard_pos
      omega
  rw [Set.totalSize_eq_leftSize_add_rightSize]
  omega

/-- `nonEmptyOptBase1Fin2` is an optimal basis for `nonEmptyClosureOpFin2`. -/
theorem isOptimalBasis_nonEmptyOptBase1Fin2 :
    IsOptimalBasis nonEmptyClosureOpFin2 nonEmptyOptBase1Fin2 := by
  rw [isOptimalBasis_iff_isOptimumBase, closedSets_nonEmptyClosureOpFin2, Set.isOptimumBase_iff]
  refine ⟨isImplicationalBase_nonEmptyOptBase1Fin2, fun Γ' hΓ' ↦ ?_⟩
  have hTot1 : Set.totalSize nonEmptyOptBase1Fin2 = 2 := by
    rw [nonEmptyOptBase1Fin2, Set.totalSize_singleton, ncard_empty, zero_add]
    have hUniv : (Set.univ : Set (Fin 2)) = {0, 1} := by
      ext x
      fin_cases x <;> simp
    rw [hUniv, ncard_pair (by decide)]
  rw [hTot1]
  exact two_le_totalSize_of_isBasis_nonEmptyClosureFin2 hΓ'

/-- `nonEmptyOptBase2Fin2` is also an optimal basis for `nonEmptyClosureOpFin2`. -/
theorem isOptimalBasis_nonEmptyOptBase2Fin2 :
    IsOptimalBasis nonEmptyClosureOpFin2 nonEmptyOptBase2Fin2 := by
  rw [isOptimalBasis_iff_isOptimumBase, closedSets_nonEmptyClosureOpFin2, Set.isOptimumBase_iff]
  refine ⟨isImplicationalBase_nonEmptyOptBase2Fin2, fun Γ' hΓ' ↦ ?_⟩
  have hTot2 : Set.totalSize nonEmptyOptBase2Fin2 = 2 := by
    rw [nonEmptyOptBase2Fin2, Set.totalSize_insert (by simp),
      Set.totalSize_singleton, ncard_empty, ncard_singleton, ncard_singleton]
  rw [hTot2]
  exact two_le_totalSize_of_isBasis_nonEmptyClosureFin2 hΓ'

private lemma nonEmptyClosureOpFin2_empty : nonEmptyClosureOpFin2 (∅ : Set (Fin 2)) = Set.univ := by
  have hMem : nonEmptyClosureOpFin2 ∅ ∈ closedSets nonEmptyClosureOpFin2 :=
    mem_closedSets_iff.mpr (nonEmptyClosureOpFin2.idempotent ∅)
  rwa [closedSets_nonEmptyClosureOpFin2, mem_nonEmptyClosureFin2_iff] at hMem

/-- The `Set.univ`-slice of `nonEmptyOptBase1Fin2` equals `nonEmptyOptBase1Fin2` and has `1` rule.
-/
theorem implicationSlice_nonEmptyOptBase1Fin2_univ :
    implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase1Fin2 Set.univ = nonEmptyOptBase1Fin2 ∧
      (implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase1Fin2 Set.univ).ncard = 1 := by
  have hSlice :
      implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase1Fin2 Set.univ =
        nonEmptyOptBase1Fin2 := by
    ext r
    simp only [mem_implicationSlice_iff, nonEmptyOptBase1Fin2, mem_singleton_iff]
    exact ⟨fun ⟨hr, _⟩ ↦ hr, fun hr ↦ ⟨hr, hr ▸ nonEmptyClosureOpFin2_empty⟩⟩
  refine ⟨hSlice, ?_⟩
  rw [hSlice, nonEmptyOptBase1Fin2, ncard_singleton]

/-- The `Set.univ`-slice of `nonEmptyOptBase2Fin2` equals `nonEmptyOptBase2Fin2` and has `2` rules.
-/
theorem implicationSlice_nonEmptyOptBase2Fin2_univ :
    implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase2Fin2 Set.univ = nonEmptyOptBase2Fin2 ∧
      (implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase2Fin2 Set.univ).ncard = 2 := by
  have hSlice :
      implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase2Fin2 Set.univ =
        nonEmptyOptBase2Fin2 := by
    ext r
    simp only [mem_implicationSlice_iff, nonEmptyOptBase2Fin2, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hr, _⟩ ↦ hr, fun hr ↦ ⟨hr, ?_⟩⟩
    rcases hr with rfl | rfl <;> exact nonEmptyClosureOpFin2_empty
  refine ⟨hSlice, ?_⟩
  rw [hSlice, nonEmptyOptBase2Fin2, ncard_pair emptyImp_zero_ne_one]

/-- Separation and non-vacuity on `Fin 2`: `nonEmptyOptBase1Fin2` and `nonEmptyOptBase2Fin2` are
both optimal bases for `nonEmptyClosureOpFin2` with distinct rule counts `1 ≠ 2` in their
`Set.univ`-slices, while their right-sizes both equal `2` in accordance with `optRight`. -/
theorem nonEmptyOptBase_fin2_slice_diff_ncard_same_rightSize :
    (implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase1Fin2 Set.univ).ncard ≠
        (implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase2Fin2 Set.univ).ncard ∧
      Set.rightSize (implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase1Fin2 Set.univ) = 2 ∧
      Set.rightSize (implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase2Fin2 Set.univ) = 2 := by
  have h1 := implicationSlice_nonEmptyOptBase1Fin2_univ
  have h2 := implicationSlice_nonEmptyOptBase2Fin2_univ
  have hR1 :
      Set.rightSize (implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase1Fin2 Set.univ) = 2 := by
    rw [h1.1, nonEmptyOptBase1Fin2, Set.rightSize_singleton]
    have hUniv : (Set.univ : Set (Fin 2)) = {0, 1} := by
      ext x
      fin_cases x <;> simp
    rw [hUniv, ncard_pair (by decide)]
  have hR2 :
      Set.rightSize (implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase2Fin2 Set.univ) = 2 :=
    calc
      Set.rightSize (implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase2Fin2 Set.univ)
        = Set.rightSize (implicationSlice nonEmptyClosureOpFin2 nonEmptyOptBase1Fin2 Set.univ) :=
          (optRight nonEmptyClosureOpFin2 univ_mem_essentialSets_nonEmptyClosureOpFin2
            isOptimalBasis_nonEmptyOptBase1Fin2 isOptimalBasis_nonEmptyOptBase2Fin2).symm
      _ = 2 := hR1
  exact ⟨by rw [h1.2, h2.2]; decide, hR1, hR2⟩

end Witnesses

end Papers.arxiv_2304_06837
