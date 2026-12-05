module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2306_10895.UltimateCompleteness

/-!
# Sum-Free Sets

This module formalizes Section 3 (Sum-Free Sets) of Shoichi Kamada, *On the construction of a
family of sets of positive integers closed under taking subsets* (`arXiv:2306.10895v2`), together
with the Cantor-space corollary from Section 4, realizing the family of sum-free sets
(`Set.IsSumFree` from `PaperLib.Combinatorics.Additive.SumFree` with pointwise sumset `A + A`)
as an instance of the general forbidden-structure framework of
`Papers.arxiv_2306_10895.GeneralFramework`, `Papers.arxiv_2306_10895.GeneralInverse`, and
`Papers.arxiv_2306_10895.UltimateCompleteness`.

## Main declarations

- `Papers.arxiv_2306_10895.coInfiniteOnFinset_add`: co-infiniteness of the pointwise sumset
  operator `fun A : Set ℕ+ ↦ A + A` on finite sets.
- `Papers.arxiv_2306_10895.isSumFree_iff_inter_eq_empty`: equivalence between `Set.IsSumFree A`
  and `A ∩ (A + A) = ∅`.
- `Papers.arxiv_2306_10895.forbFamily_add_eq`, `Papers.arxiv_2306_10895.isLowerSet_sumFree`,
  `Papers.arxiv_2306_10895.isClosed_sumFree`, `Papers.arxiv_2306_10895.perfect_sumFree`:
  identification of sum-free sets with `forbFamily (fun A : Set ℕ+ ↦ A + A)`, Condition (I)
  (`IsLowerSet`), closedness, and perfection in `(Set ℕ+, ρ)`.
- `Papers.arxiv_2306_10895.iUnion_prefixOp_add_eq_sdiff`,
  `Papers.arxiv_2306_10895.iUnion_prefixOp_add_eq_of_isSumFree`: the identity
  `(⋃ i : ℕ+, prefixOp (fun S ↦ S + S) A i) = (A + A) \ A` (and `= A + A` when
  `Set.IsSumFree A`), plus specializations of `ternarySeq` and `nonStarSet`.
- `Papers.arxiv_2306_10895.sumFreeHomeomorph`,
  `Papers.arxiv_2306_10895.sumFreeHomeomorph_def`,
  `Papers.arxiv_2306_10895.sumFreeHomeomorph_apply`,
  `Papers.arxiv_2306_10895.sumFreeHomeomorph_symm_apply`,
  `Papers.arxiv_2306_10895.isSumFree_greedyF`,
  `Papers.arxiv_2306_10895.isCantorSpace_sumFree`: homeomorphism
  `(ℕ+ → Fin 2) ≃ₜ {A : Set ℕ+ | Set.IsSumFree A}` via the greedy map `ℱ` and its inverse `𝒢`,
  sum-freeness of `greedyF (fun S ↦ S + S) σ`, and proof that the family of sum-free subsets of
  `ℕ+` is a Cantor space.
- `Papers.arxiv_2306_10895.IsUltimatelyCompleteSumFree`,
  `Papers.arxiv_2306_10895.isUltimatelyCompleteSumFree_def`,
  `Papers.arxiv_2306_10895.isUltimatelyCompleteSumFree_iff_isUltimatelyComplete`,
  `Papers.arxiv_2306_10895.calkinFinch_ultimatelyComplete_iff`: ultimate completeness for sum-free
  sets and the Calkin–Finch characterization via finitely many zeros of `𝒢(A)`.
- `Papers.arxiv_2306_10895.isSumFree_singleton`,
  `Papers.arxiv_2306_10895.isUltimatelyCompleteSumFree_odd`,
  `Papers.arxiv_2306_10895.not_isUltimatelyCompleteSumFree_empty`: intended-domain sum-free
  examples.

## Source correspondence

- `Construction2025.tex`:
  - Section 3 (`\label{sec:previous}`, lines 411–493), Eq. `(3.1)` (`\label{eq:sumfree}`,
    lines 416–418), and the sum-free family $\mathcal{A}$ (line 422):
    `Set.IsSumFree` (with pointwise `A + A`),
    `Papers.arxiv_2306_10895.isSumFree_iff_inter_eq_empty`,
    `Papers.arxiv_2306_10895.forbFamily_add_eq`,
    `Papers.arxiv_2306_10895.isLowerSet_sumFree`,
    `Papers.arxiv_2306_10895.isClosed_sumFree`,
    `Papers.arxiv_2306_10895.perfect_sumFree`.
  - Section 3, `From {0,1}^ℕ to 𝒜` and `From 𝒜 to {0,1}^ℕ` (lines 425–474), and Section 4
    Cantor-space corollary (`\label{sec:GenFramework}`, line 665):
    `Papers.arxiv_2306_10895.sumFreeHomeomorph`,
    `Papers.arxiv_2306_10895.ternarySeq_add_eq`,
    `Papers.arxiv_2306_10895.isSumFree_greedyF`,
    `Papers.arxiv_2306_10895.isCantorSpace_sumFree`.
  - Section 3, Calkin–Finch Proposition (`\cite{calkin1996conditions}`, lines 481–488):
    `Papers.arxiv_2306_10895.IsUltimatelyCompleteSumFree`,
    `Papers.arxiv_2306_10895.calkinFinch_ultimatelyComplete_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter PaperLib Set Topology
open scoped Pointwise

/-! ### 1. Co-infiniteness of Pointwise Sumsets and Connection to `forbFamily` -/

/-- For every finite set `S : Finset ℕ+`, its pointwise sumset `S + S` has infinite complement
in `ℕ+`. -/
theorem coInfiniteOnFinset_add : CoInfiniteOnFinset (fun A : Set ℕ+ ↦ A + A) :=
  fun S ↦ (S.finite_toSet.add S.finite_toSet).infinite_compl

/-- A subset `A : Set ℕ+` is sum-free if and only if `A ∩ (A + A) = ∅`. -/
theorem isSumFree_iff_inter_eq_empty {A : Set ℕ+} :
    Set.IsSumFree A ↔ A ∩ (A + A) = ∅ := by
  rw [Set.isSumFree_iff_disjoint_add, Set.disjoint_iff_inter_eq_empty, Set.inter_comm]

/-- The forbidden-structure family for `A ↦ A + A` coincides with the family of sum-free
sets. -/
theorem forbFamily_add_eq :
    forbFamily (fun A : Set ℕ+ ↦ A + A) = {A : Set ℕ+ | Set.IsSumFree A} := by
  ext A
  rw [mem_forbFamily_iff, Set.mem_ofPred_eq, Set.isSumFree_iff]
  constructor
  · intro h a ha b hb hab
    have ha_lt : a < a + b := PNat.lt_add_right a b
    have hb_lt : b < a + b := by
      rw [add_comm]
      exact PNat.lt_add_right b a
    exact h (a + b) hab (Set.add_mem_add ⟨ha, ha_lt⟩ ⟨hb, hb_lt⟩)
  · intro h x hx hxJ
    obtain ⟨a, ⟨ha, _⟩, b, ⟨hb, _⟩, rfl⟩ := Set.mem_add.mp hxJ
    exact h ha hb hx

/-- The family of sum-free subsets of `ℕ+` satisfies Condition (I) (`IsLowerSet`, closed under
taking subsets). -/
theorem isLowerSet_sumFree : IsLowerSet {A : Set ℕ+ | Set.IsSumFree A} := by
  rw [← forbFamily_add_eq]
  exact isLowerSet_forbFamily fun _ _ h ↦ Set.add_subset_add h h

/-- The family of sum-free subsets of `ℕ+` is closed in `(Set ℕ+, ρ)`. -/
theorem isClosed_sumFree : IsClosed {A : Set ℕ+ | Set.IsSumFree A} := by
  rw [← forbFamily_add_eq]
  exact isClosed_forbFamily (fun A : Set ℕ+ ↦ A + A)

/-- The family of sum-free subsets of `ℕ+` is a perfect set in `(Set ℕ+, ρ)`. -/
theorem perfect_sumFree : Perfect {A : Set ℕ+ | Set.IsSumFree A} := by
  rw [← forbFamily_add_eq]
  exact perfect_forbFamily (fun _ _ h ↦ Set.add_subset_add h h) coInfiniteOnFinset_add

/-! ### 2. Prefix Operators, Ternary Sequence, and Homeomorphism -/

/-- For any `A : Set ℕ+`, the union of the prefix operators `prefixOp (fun S ↦ S + S) A i`
equals `(A + A) \ A`. -/
theorem iUnion_prefixOp_add_eq_sdiff (A : Set ℕ+) :
    (⋃ i : ℕ+, prefixOp (fun S ↦ S + S) A i) = (A + A) \ A := by
  ext c
  rw [mem_iUnion_prefixOp_iff_of_empty (J := fun S : Set ℕ+ ↦ S + S) Set.add_empty,
    Set.mem_sdiff, Set.mem_add, Set.mem_add]
  constructor
  · rintro ⟨hcA, a, ⟨ha, _⟩, b, ⟨hb, _⟩, rfl⟩
    exact ⟨⟨a, ha, b, hb, rfl⟩, hcA⟩
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hcA⟩
    have ha_lt : a < a + b := PNat.lt_add_right a b
    have hb_lt : b < a + b := by
      rw [add_comm]
      exact PNat.lt_add_right b a
    exact ⟨hcA, a, ⟨ha, ha_lt⟩, b, ⟨hb, hb_lt⟩, rfl⟩

/-- When `A` is sum-free, the union of the prefix operators `prefixOp (fun S ↦ S + S) A i`
equals `A + A`. -/
theorem iUnion_prefixOp_add_eq_of_isSumFree {A : Set ℕ+} (hA : Set.IsSumFree A) :
    (⋃ i : ℕ+, prefixOp (fun S ↦ S + S) A i) = A + A := by
  rw [iUnion_prefixOp_add_eq_sdiff]
  exact (Set.isSumFree_iff_disjoint_add.mp hA).sdiff_eq_left

/-- Specialization of `ternarySeq` to `fun S ↦ S + S`: `some 1` on `A`, `none` (`*`) on
`(A + A) \ A`, and `some 0` otherwise. -/
theorem ternarySeq_add_eq (A : Set ℕ+) (a : ℕ+) :
    ternarySeq (fun S ↦ S + S) A a =
      by classical exact if a ∈ A then some 1 else if a ∈ A + A then none else some 0 := by
  classical
  rw [ternarySeq_def, iUnion_prefixOp_add_eq_sdiff]
  by_cases ha : a ∈ A <;> simp [ha]

/-- When `A` is sum-free, the non-`*` indices of `ternarySeq (fun S ↦ S + S) A` form
`(A + A)ᶜ`. -/
theorem nonStarSet_add_eq_of_isSumFree {A : Set ℕ+} (hA : Set.IsSumFree A) :
    nonStarSet (fun S ↦ S + S) A = (A + A)ᶜ := by
  ext a
  rw [mem_nonStarSet_iff, iUnion_prefixOp_add_eq_of_isSumFree hA, Set.mem_compl_iff]
  constructor
  · rintro (haA | haS)
    · exact Set.disjoint_right.mp (Set.isSumFree_iff_disjoint_add.mp hA) haA
    · exact haS
  · exact Or.inr

/-- Homeomorphism `(ℕ+ → Fin 2) ≃ₜ {A : Set ℕ+ | Set.IsSumFree A}` induced by the greedy
construction `greedyF (fun S ↦ S + S)` and its inverse `greedyG (fun S ↦ S + S)`. -/
noncomputable def sumFreeHomeomorph : (ℕ+ → Fin 2) ≃ₜ {A : Set ℕ+ | Set.IsSumFree A} :=
  (forbFamilyHomeomorph (J := fun S : Set ℕ+ ↦ S + S) Set.add_empty
    (fun _ _ h ↦ Set.add_subset_add h h) coInfiniteOnFinset_add).trans
    (Homeomorph.setCongr forbFamily_add_eq)

/-- Definitional equality for `Papers.arxiv_2306_10895.sumFreeHomeomorph`. -/
theorem sumFreeHomeomorph_def :
    sumFreeHomeomorph =
      (forbFamilyHomeomorph (J := fun S : Set ℕ+ ↦ S + S) Set.add_empty
        (fun _ _ h ↦ Set.add_subset_add h h) coInfiniteOnFinset_add).trans
        (Homeomorph.setCongr forbFamily_add_eq) :=
  rfl

@[simp]
theorem sumFreeHomeomorph_apply (σ : ℕ+ → Fin 2) :
    (sumFreeHomeomorph σ : Set ℕ+) = greedyF (fun S ↦ S + S) σ :=
  rfl

@[simp]
theorem sumFreeHomeomorph_symm_apply (A : {A : Set ℕ+ | Set.IsSumFree A}) :
    sumFreeHomeomorph.symm A = greedyG (fun S ↦ S + S) A.1 :=
  rfl

/-- Every image of `greedyF (fun S ↦ S + S)` is sum-free. -/
theorem isSumFree_greedyF (σ : ℕ+ → Fin 2) : Set.IsSumFree (greedyF (fun S ↦ S + S) σ) :=
  (sumFreeHomeomorph σ).2

/-- The family of sum-free subsets of `ℕ+` is a Cantor space. -/
theorem isCantorSpace_sumFree : IsCantorSpace {A : Set ℕ+ | Set.IsSumFree A} :=
  IsCantorSpace.of_homeomorph (toNatHomeomorph.symm.trans sumFreeHomeomorph)

/-! ### 3. Ultimate Completeness and the Calkin–Finch Characterization -/

/-- A sum-free set `A : Set ℕ+` is ultimately complete if `A` is sum-free and every
sufficiently large positive integer outside `A` is a sum of two elements of `A`. -/
def IsUltimatelyCompleteSumFree (A : Set ℕ+) : Prop :=
  Set.IsSumFree A ∧ ∀ᶠ c : ℕ+ in Filter.atTop, c ∉ A → c ∈ A + A

/-- Definitional equality for `Papers.arxiv_2306_10895.IsUltimatelyCompleteSumFree`. -/
theorem isUltimatelyCompleteSumFree_def (A : Set ℕ+) :
    IsUltimatelyCompleteSumFree A ↔
      Set.IsSumFree A ∧ ∀ᶠ c : ℕ+ in Filter.atTop, c ∉ A → c ∈ A + A :=
  Iff.rfl

/-- `IsUltimatelyCompleteSumFree A` holds iff `Set.IsSumFree A` and `IsUltimatelyComplete`
with respect to `A ↦ A + A`. -/
theorem isUltimatelyCompleteSumFree_iff_isUltimatelyComplete {A : Set ℕ+} :
    IsUltimatelyCompleteSumFree A ↔
      Set.IsSumFree A ∧ IsUltimatelyComplete (fun S ↦ S + S) A := by
  rw [isUltimatelyCompleteSumFree_def, isUltimatelyComplete_def]
  refine and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall fun c ↦ ?_)
  rw [iUnion_prefixOp_add_eq_sdiff, Set.mem_sdiff]
  exact ⟨fun h hc ↦ ⟨h hc, hc⟩, fun h hc ↦ (h hc).1⟩

/-- Calkin–Finch characterization: a sum-free set `A` is ultimately complete if and only if
`greedyG (fun S ↦ S + S) A` contains only finitely many zeros. -/
theorem calkinFinch_ultimatelyComplete_iff {A : Set ℕ+} (hA : Set.IsSumFree A) :
    IsUltimatelyCompleteSumFree A ↔ {n : ℕ+ | greedyG (fun S ↦ S + S) A n = 0}.Finite := by
  rw [isUltimatelyCompleteSumFree_iff_isUltimatelyComplete,
    isUltimatelyComplete_iff_zeros_finite coInfiniteOnFinset_add A]
  exact and_iff_right hA

/-! ### 4. Intended-Domain Examples -/

/-- Any singleton `{a}` in `ℕ+` is sum-free. -/
theorem isSumFree_singleton (a : ℕ+) : Set.IsSumFree ({a} : Set ℕ+) := by
  rw [Set.isSumFree_singleton_iff]
  exact ne_of_gt (PNat.lt_add_right a a)

/-- The set of odd positive integers is an ultimately complete sum-free set. -/
theorem isUltimatelyCompleteSumFree_odd :
    IsUltimatelyCompleteSumFree {a : ℕ+ | (a : ℕ) % 2 = 1} := by
  refine ⟨?_, ?_⟩
  · rw [Set.isSumFree_iff]
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq, PNat.add_coe] at ha hb hab
    omega
  · rw [eventually_atTop]
    refine ⟨2, fun c hc hc_not ↦ ?_⟩
    have hc_ne : (c : ℕ) % 2 ≠ 1 := hc_not
    have hce : 2 ≤ (c : ℕ) := hc
    let b : ℕ+ := ⟨(c : ℕ) - 1, by omega⟩
    have h1 : (1 : ℕ+) ∈ {a : ℕ+ | (a : ℕ) % 2 = 1} := by
      change (1 : ℕ) % 2 = 1
      omega
    have hb : b ∈ {a : ℕ+ | (a : ℕ) % 2 = 1} := by
      change ((c : ℕ) - 1) % 2 = 1
      omega
    refine Set.mem_add.mpr ⟨1, h1, b, hb, ?_⟩
    apply PNat.coe_injective
    change 1 + ((c : ℕ) - 1) = (c : ℕ)
    omega

/-- The empty set is not ultimately complete as a sum-free set. -/
theorem not_isUltimatelyCompleteSumFree_empty : ¬ IsUltimatelyCompleteSumFree ∅ := by
  rw [isUltimatelyCompleteSumFree_def, eventually_atTop]
  rintro ⟨_, N, hN⟩
  have hmem : N ∈ (∅ : Set ℕ+) + ∅ := hN N le_rfl (by simp)
  rw [Set.add_empty] at hmem
  exact hmem

end Papers.arxiv_2306_10895
