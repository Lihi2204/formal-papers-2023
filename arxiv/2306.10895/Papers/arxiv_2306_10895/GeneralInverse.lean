module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.MichonTree.CantorSpace
public import Papers.arxiv_2306_10895.GeneralFramework

import Mathlib.Data.Finset.Max

/-!
# General Inverse: Prefix Operators, Ternary Encoding, and Homeomorphism

This module formalizes the inverse construction `𝒢` and the repaired homeomorphism theorem of
Section 4 of Shoichi Kamada, *On the construction of a family of sets of positive integers closed
under taking subsets* (`arXiv:2306.10895v2`).

## Main declarations

- `Papers.arxiv_2306_10895.prefixOp`, `Papers.arxiv_2306_10895.prefixOp_def`,
  `Papers.arxiv_2306_10895.mem_iUnion_prefixOp_iff`,
  `Papers.arxiv_2306_10895.mem_iUnion_prefixOp_iff_of_empty`,
  `Papers.arxiv_2306_10895.mem_prefixOp_iff_nthPos`,
  `Papers.arxiv_2306_10895.prefixOp_subset_prefixPlusOp`,
  `Papers.arxiv_2306_10895.iUnion_prefixOp_subset_plusOp`: prefix operators `𝒥_i`, their union
  characterizations, and inclusions into `𝒥_i^+` and `𝒥^+`.
- `Papers.arxiv_2306_10895.ternarySeq`, `Papers.arxiv_2306_10895.ternarySeq_def`,
  `Papers.arxiv_2306_10895.nonStarSet`, `Papers.arxiv_2306_10895.nonStarSet_def`,
  `Papers.arxiv_2306_10895.mem_nonStarSet_iff`,
  `Papers.arxiv_2306_10895.ternarySeq_ne_none_iff`,
  `Papers.arxiv_2306_10895.nonStarSet_infinite`: ternary sequence `σ' ∈ {0, 1, *}^ℕ+` and
  infinitude of its non-`*` indices.
- `Papers.arxiv_2306_10895.greedyG`, `Papers.arxiv_2306_10895.greedyG_def`,
  `Papers.arxiv_2306_10895.greedyG_eq_one_iff`,
  `Papers.arxiv_2306_10895.greedyG_eq_zero_iff`,
  `Papers.arxiv_2306_10895.continuous_greedyG`, `Papers.arxiv_2306_10895.greedyG_greedyF`,
  `Papers.arxiv_2306_10895.greedyF_greedyG`, `Papers.arxiv_2306_10895.surjective_greedyG`:
  star deletion and the inverse map `𝒢 : Set ℕ+ → (ℕ+ → Fin 2)`.
- `Papers.arxiv_2306_10895.forbFamilyHomeomorph`,
  `Papers.arxiv_2306_10895.forbFamilyHomeomorph_apply`,
  `Papers.arxiv_2306_10895.forbFamilyHomeomorph_symm_apply`,
  `Papers.arxiv_2306_10895.cantorHomeomorphForbFamily`,
  `Papers.arxiv_2306_10895.isCantorSpace_forbFamily`: repaired Section 4 homeomorphism
  `(ℕ+ → Fin 2) ≃ₜ forbFamily J`, `(ℕ → Bool) ≃ₜ forbFamily J`, and Cantor-space predicate
  `IsCantorSpace (forbFamily J)`.

## Source correspondence

- `Construction2025.tex`:
  - Section 4, Eq. `(4.1)`–`(4.4)`: `Papers.arxiv_2306_10895.prefixOp`,
    `Papers.arxiv_2306_10895.prefixOp_subset_prefixPlusOp`,
    `Papers.arxiv_2306_10895.iUnion_prefixOp_subset_plusOp`.
  - Section 4, `From 𝒜 to {0,1}^ℕ`:
    `Papers.arxiv_2306_10895.ternarySeq`, `Papers.arxiv_2306_10895.nonStarSet`,
    `Papers.arxiv_2306_10895.greedyG`.
  - Section 4, Theorem and Cantor-space corollary:
    `Papers.arxiv_2306_10895.forbFamilyHomeomorph`,
    `Papers.arxiv_2306_10895.continuous_greedyG`,
    `Papers.arxiv_2306_10895.surjective_greedyG`,
    `Papers.arxiv_2306_10895.greedyG_greedyF`,
    `Papers.arxiv_2306_10895.greedyF_greedyG`,
    `Papers.arxiv_2306_10895.cantorHomeomorphForbFamily`,
    `Papers.arxiv_2306_10895.isCantorSpace_forbFamily`.

## Formalization notes

- The Section 4 Theorem (`\label{sec:GenFramework}`, lines 652–663) requires `𝒥` to satisfy
  `J ∅ = ∅`, monotonicity, and co-infiniteness on finite sets (and `𝒜` to be `forbFamily J`),
  without which `ℱ` and `𝒢` need not map into `𝒜` or `{0, 1}^ℕ+` or be inverses (witnessed in
  `Papers.arxiv_2306_10895.FrameworkCounterexamples`).
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter PaperLib Set Topology

open scoped Papers.arxiv_2306_10895

private theorem finite_Iic_pnat (n : ℕ+) : (Set.Iic n).Finite :=
  (Set.finite_Iic (n : ℕ)).preimage PNat.coe_injective.injOn

private theorem finite_Iio_pnat (n : ℕ+) : (Set.Iio n).Finite :=
  (Set.finite_Iio (n : ℕ)).preimage PNat.coe_injective.injOn

/-! ### 1. Prefix Operators `𝒥_i`, Ternary Sequence, and Inverse `𝒢` -/

/-- The `i`-th restricted operator `𝒥_i(A)` capturing elements forced by the first `i`
elements of `A` strictly between `a_i` and `a_{i+1}` (or beyond `a_{|A|}` when `A` is finite). -/
noncomputable def prefixOp (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) (i : ℕ+) : Set ℕ+ := by
  classical
  exact {a : ℕ+ | a ∉ A ∧ 0 < (A ∩ Set.Iio a).ncard ∧
    (if A.Infinite then (A ∩ Set.Iio a).ncard = (i : ℕ)
     else (A ∩ Set.Iio a).ncard = (i : ℕ) ∨
       ((A ∩ Set.Iio a).ncard = A.ncard ∧ A.ncard ≤ (i : ℕ))) ∧
    a ∈ J (A ∩ Set.Iio a)}

/-- Definitional formula for `Papers.arxiv_2306_10895.prefixOp`. -/
theorem prefixOp_def (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) (i : ℕ+) :
    prefixOp J A i = by
      classical
      exact {a : ℕ+ | a ∉ A ∧ 0 < (A ∩ Set.Iio a).ncard ∧
        (if A.Infinite then (A ∩ Set.Iio a).ncard = (i : ℕ)
         else (A ∩ Set.Iio a).ncard = (i : ℕ) ∨
           ((A ∩ Set.Iio a).ncard = A.ncard ∧ A.ncard ≤ (i : ℕ))) ∧
        a ∈ J (A ∩ Set.Iio a)} :=
  rfl

/-- Characterization of `a ∈ ⋃ i : ℕ+, prefixOp J A i`. -/
theorem mem_iUnion_prefixOp_iff {J : Set ℕ+ → Set ℕ+} {A : Set ℕ+} {a : ℕ+} :
    a ∈ ⋃ i : ℕ+, prefixOp J A i ↔
      (A ∩ Set.Iio a).Nonempty ∧ a ∉ A ∧ a ∈ J (A ∩ Set.Iio a) := by
  classical
  simp only [Set.mem_iUnion, prefixOp_def, Set.mem_ofPred_eq]
  have hfin : (A ∩ Set.Iio a).Finite := (finite_Iio_pnat a).subset Set.inter_subset_right
  constructor
  · rintro ⟨i, haA, hpos, _, haJ⟩
    exact ⟨(Set.ncard_pos hfin).mp hpos, haA, haJ⟩
  · rintro ⟨hne, haA, haJ⟩
    have hpos : 0 < (A ∩ Set.Iio a).ncard := (Set.ncard_pos hfin).mpr hne
    refine ⟨⟨(A ∩ Set.Iio a).ncard, hpos⟩, haA, hpos, ?_, haJ⟩
    by_cases hA : A.Infinite
    · simp [hA]
    · simp [hA]

/-- Under `J ∅ = ∅`, membership in `⋃ i, prefixOp J A i` simplifies to
`a ∉ A ∧ a ∈ J (A ∩ Iio a)`. -/
theorem mem_iUnion_prefixOp_iff_of_empty {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    {A : Set ℕ+} {a : ℕ+} :
    a ∈ ⋃ i : ℕ+, prefixOp J A i ↔ a ∉ A ∧ a ∈ J (A ∩ Set.Iio a) := by
  rw [mem_iUnion_prefixOp_iff]
  constructor
  · rintro ⟨_, haA, haJ⟩; exact ⟨haA, haJ⟩
  · rintro ⟨haA, haJ⟩
    refine ⟨?_, haA, haJ⟩
    by_contra hmt
    rw [Set.not_nonempty_iff_eq_empty] at hmt
    rw [hmt, h0] at haJ
    exact haJ

private theorem ncard_Iic_pnat (k : ℕ+) : (Set.Iic k : Set ℕ+).ncard = (k : ℕ) := by
  have himg : (Set.Iic k : Set ℕ+) = Nat.succPNat '' Set.Iio (k : ℕ) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_image, Set.mem_Iio]
    constructor
    · intro hx
      refine ⟨x.natPred, ?_, PNat.succPNat_natPred x⟩
      have hx' : (x : ℕ) ≤ (k : ℕ) := hx
      have hpos : 1 ≤ (x : ℕ) := x.2
      rw [PNat.natPred]
      omega
    · rintro ⟨m, hm, rfl⟩
      change m + 1 ≤ (k : ℕ)
      omega
  have hrange : Set.Iio (k : ℕ) = (Finset.range (k : ℕ) : Set ℕ) := by
    ext m; simp
  rw [himg, Set.ncard_image_of_injective _ Nat.succPNat_injective, hrange, Set.ncard_coe_finset,
    Finset.card_range]

/-- For an infinite set `A`, `prefixOp J A i` matches `a_i < a < a_{i+1} ∧ a ∈ J {a_1, ..., a_i}`
via `nthPos`. -/
theorem mem_prefixOp_iff_nthPos {J : Set ℕ+ → Set ℕ+} {A : Set ℕ+} (hA : A.Infinite)
    (i a : ℕ+) :
    a ∈ prefixOp J A i ↔
      nthPos A i < a ∧ a < nthPos A (i + 1) ∧ a ∈ J (nthPos A '' Set.Iic i) := by
  have himg_eq : ∀ k : ℕ+, nthPos A '' Set.Iic k = A ∩ Set.Iic (nthPos A k) := by
    intro k
    ext x
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_inter_iff]
    constructor
    · rintro ⟨j, hjk, rfl⟩
      exact ⟨nthPos_mem hA j, (nthPos_le_nthPos_iff hA).mpr hjk⟩
    · rintro ⟨hxA, hxk⟩
      obtain ⟨j, rfl⟩ := (mem_iff_exists_nthPos hA).mp hxA
      exact ⟨j, (nthPos_le_nthPos_iff hA).mp hxk, rfl⟩
  have hncard_eq : ∀ k : ℕ+, (A ∩ Set.Iic (nthPos A k)).ncard = (k : ℕ) := by
    intro k
    rw [← himg_eq k, Set.ncard_image_of_injective _ (nthPos_injective hA), ncard_Iic_pnat]
  have hfin : (A ∩ Set.Iio a).Finite := (finite_Iio_pnat a).subset Set.inter_subset_right
  classical
  simp only [prefixOp_def, Set.mem_ofPred_eq]
  rw [ite_eq_left hA]
  constructor
  · rintro ⟨haA, _, hnc, haJ⟩
    have hi_le : nthPos A i < a := by
      by_contra! hle
      have hsub : A ∩ Set.Iio a ⊆ A ∩ Set.Iio (nthPos A i) :=
        Set.inter_subset_inter_right _ (Set.Iio_subset_Iio hle)
      have hle_c : (A ∩ Set.Iio a).ncard ≤ (A ∩ Set.Iio (nthPos A i)).ncard :=
        Set.ncard_le_ncard hsub ((finite_Iio_pnat _).subset Set.inter_subset_right)
      have hlt_c : (A ∩ Set.Iio (nthPos A i)).ncard < (A ∩ Set.Iic (nthPos A i)).ncard := by
        refine Set.ncard_lt_ncard ?_ ((finite_Iic_pnat _).subset Set.inter_subset_right)
        rw [Set.ssubset_iff_of_subset (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)]
        exact ⟨nthPos A i, ⟨nthPos_mem hA i, Set.mem_Iic.mpr le_rfl⟩,
          fun h ↦ (lt_irrefl (nthPos A i)) h.2⟩
      rw [hnc] at hle_c
      rw [hncard_eq i] at hlt_c
      omega
    have ha_lt : a < nthPos A (i + 1) := by
      by_contra! hle
      have hsub : A ∩ Set.Iic (nthPos A (i + 1)) ⊆ A ∩ Set.Iio a := by
        intro x ⟨hxA, hxi⟩
        refine ⟨hxA, ?_⟩
        rcases lt_or_eq_of_le (hxi.trans hle) with hlt | rfl
        · exact hlt
        · exact absurd hxA haA
      have hle_c := Set.ncard_le_ncard hsub hfin
      rw [hnc, hncard_eq (i + 1)] at hle_c
      change (i : ℕ) + 1 ≤ (i : ℕ) at hle_c
      omega
    have hset : A ∩ Set.Iio a = nthPos A '' Set.Iic i := by
      rw [himg_eq i]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Iic]
      refine and_congr_right fun hxA ↦ ⟨fun hxa ↦ ?_, fun hxi ↦ lt_of_le_of_lt hxi hi_le⟩
      obtain ⟨j, rfl⟩ := (mem_iff_exists_nthPos hA).mp hxA
      rw [nthPos_le_nthPos_iff hA]
      by_contra! hij
      have hji1 : i + 1 ≤ j := PNat.add_one_le_iff.mpr hij
      exact absurd (lt_of_lt_of_le ha_lt ((nthPos_le_nthPos_iff hA).mpr hji1)) (not_lt_of_gt hxa)
    rw [hset] at haJ
    exact ⟨hi_le, ha_lt, haJ⟩
  · rintro ⟨hi_le, ha_lt, haJ⟩
    have haA : a ∉ A := by
      intro ha
      obtain ⟨j, rfl⟩ := (mem_iff_exists_nthPos hA).mp ha
      have hij : i < j := (nthPos_lt_nthPos_iff hA).mp hi_le
      have hji : j < i + 1 := (nthPos_lt_nthPos_iff hA).mp ha_lt
      change (i : ℕ) < (j : ℕ) at hij
      change (j : ℕ) < (i : ℕ) + 1 at hji
      omega
    have hset : A ∩ Set.Iio a = nthPos A '' Set.Iic i := by
      rw [himg_eq i]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Iic]
      refine and_congr_right fun hxA ↦ ⟨fun hxa ↦ ?_, fun hxi ↦ lt_of_le_of_lt hxi hi_le⟩
      obtain ⟨j, rfl⟩ := (mem_iff_exists_nthPos hA).mp hxA
      rw [nthPos_le_nthPos_iff hA]
      by_contra! hij
      have hji1 : i + 1 ≤ j := PNat.add_one_le_iff.mpr hij
      exact absurd (lt_of_lt_of_le ha_lt ((nthPos_le_nthPos_iff hA).mpr hji1)) (not_lt_of_gt hxa)
    rw [hset]
    have hnc : (nthPos A '' Set.Iic i).ncard = (i : ℕ) := by
      rw [himg_eq i, hncard_eq i]
    refine ⟨haA, ?_, hnc, haJ⟩
    rw [hnc]
    exact i.2

/-- For each `i : ℕ+`, the restricted operator `𝒥_i(A)` is contained in `𝒥_i^+(A)`. -/
theorem prefixOp_subset_prefixPlusOp (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) (i : ℕ+) :
    prefixOp J A i ⊆ prefixPlusOp J A i := by
  classical
  intro a ha
  rw [prefixOp_def, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨_, hpos, hcard, haJ⟩
  have hfin : (A ∩ Set.Iio a).Finite := (finite_Iio_pnat a).subset Set.inter_subset_right
  have hne : (A ∩ Set.Iio a).Nonempty := (Set.ncard_pos hfin).mp hpos
  let S : Finset ℕ+ := hfin.toFinset
  have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
  let m : ℕ+ := S.max' hSne
  have hm_mem : m ∈ A ∩ Set.Iio a := hfin.mem_toFinset.mp (Finset.max'_mem S hSne)
  have hIic_eq : A ∩ Set.Iic m = A ∩ Set.Iio a := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio]
    refine and_congr_right fun hyA ↦ ⟨fun hym ↦ lt_of_le_of_lt hym hm_mem.2, fun hya ↦ ?_⟩
    exact Finset.le_max' S y (hfin.mem_toFinset.mpr ⟨hyA, hya⟩)
  rw [prefixPlusOp_def, Set.mem_ofPred_eq]
  refine ⟨m, hm_mem.1, ?_, hm_mem.2, ?_⟩
  · simpa [hIic_eq] using hcard
  · rwa [hIic_eq]

/-- The union `⋃ i : ℕ+, 𝒥_i(A)` is contained in `𝒥^+(A)`. -/
theorem iUnion_prefixOp_subset_plusOp (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) :
    (⋃ i : ℕ+, prefixOp J A i) ⊆ plusOp J A := by
  rw [plusOp_def]
  exact Set.iUnion_mono (prefixOp_subset_prefixPlusOp J A)

/-- The ternary sequence `σ' ∈ {0, 1, *}^ℕ+` (`none` represents `*`, `some 1` represents `1`,
`some 0` represents `0`). -/
noncomputable def ternarySeq (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) (a : ℕ+) : Option (Fin 2) := by
  classical
  exact if a ∈ A then some 1 else if a ∈ ⋃ i : ℕ+, prefixOp J A i then none else some 0

/-- Definitional formula for `Papers.arxiv_2306_10895.ternarySeq`. -/
theorem ternarySeq_def (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) (a : ℕ+) :
    ternarySeq J A a = by
      classical
      exact if a ∈ A then some 1 else if a ∈ ⋃ i : ℕ+, prefixOp J A i then none else some 0 :=
  rfl

/-- Set of non-`*` indices in the ternary sequence `ternarySeq J A`. -/
def nonStarSet (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) : Set ℕ+ :=
  {a : ℕ+ | a ∈ A ∨ a ∉ ⋃ i : ℕ+, prefixOp J A i}

/-- Definitional equality for `Papers.arxiv_2306_10895.nonStarSet`. -/
theorem nonStarSet_def (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) :
    nonStarSet J A = {a : ℕ+ | a ∈ A ∨ a ∉ ⋃ i : ℕ+, prefixOp J A i} :=
  rfl

@[simp]
theorem mem_nonStarSet_iff {J : Set ℕ+ → Set ℕ+} {A : Set ℕ+} {a : ℕ+} :
    a ∈ nonStarSet J A ↔ a ∈ A ∨ a ∉ ⋃ i : ℕ+, prefixOp J A i :=
  Iff.rfl

/-- Characterization of non-`*` positions in `ternarySeq J A`. -/
theorem ternarySeq_ne_none_iff {J : Set ℕ+ → Set ℕ+} {A : Set ℕ+} {a : ℕ+} :
    ternarySeq J A a ≠ none ↔ a ∈ nonStarSet J A := by
  classical
  rw [ternarySeq_def, mem_nonStarSet_iff]
  by_cases h1 : a ∈ A <;> by_cases h2 : a ∈ ⋃ i : ℕ+, prefixOp J A i <;> simp [h1, h2]

/-- Under `CoInfiniteOnFinset J`, the set `nonStarSet J A` of non-`*` indices is infinite for
every `A : Set ℕ+`. -/
theorem nonStarSet_infinite {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    (A : Set ℕ+) : (nonStarSet J A).Infinite := by
  by_cases hA : A.Infinite
  · exact hA.mono fun a ha ↦ Or.inl ha
  · have hAfin : A.Finite := Set.not_infinite.mp hA
    let S : Finset ℕ+ := hAfin.toFinset
    have hS : (S : Set ℕ+) = A := hAfin.coe_toFinset
    let M : ℕ+ := S.sup id
    have hsub : (J (S : Set ℕ+))ᶜ \ (Set.Iic M ∪ (S : Set ℕ+)) ⊆ nonStarSet J A := by
      intro x ⟨hxJ, hxM⟩
      right
      intro hmem
      rw [mem_iUnion_prefixOp_iff] at hmem
      have hIio : A ∩ Set.Iio x = S := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe, ← hS]
        refine and_iff_left_of_imp fun hy ↦ ?_
        have hyS : y ∈ S := Finset.mem_coe.mp hy
        have hyM : y ≤ M := Finset.le_sup (f := id) hyS
        have hxgt : M < x := lt_of_not_ge fun hle ↦ hxM (Or.inl hle)
        exact lt_of_le_of_lt hyM hxgt
      rw [hIio] at hmem
      exact hxJ hmem.2.2
    exact ((hcoinf S).sdiff ((finite_Iic_pnat M).union S.finite_toSet)).mono hsub

/-- Inverse mapping `𝒢 : Set ℕ+ → (ℕ+ → Fin 2)` obtained by deleting `*`'s from
`ternarySeq J A`. -/
noncomputable def greedyG (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) (n : ℕ+) : Fin 2 := by
  classical
  exact if nthPos (nonStarSet J A) n ∈ A then 1 else 0

/-- Definitional formula for `Papers.arxiv_2306_10895.greedyG`. -/
theorem greedyG_def (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) (n : ℕ+) :
    greedyG J A n = by classical exact if nthPos (nonStarSet J A) n ∈ A then 1 else 0 :=
  rfl

@[simp]
theorem greedyG_eq_one_iff {J : Set ℕ+ → Set ℕ+} {A : Set ℕ+} {n : ℕ+} :
    greedyG J A n = 1 ↔ nthPos (nonStarSet J A) n ∈ A := by
  classical
  simp [greedyG_def]

@[simp]
theorem greedyG_eq_zero_iff {J : Set ℕ+ → Set ℕ+} {A : Set ℕ+} {n : ℕ+} :
    greedyG J A n = 0 ↔ nthPos (nonStarSet J A) n ∉ A := by
  classical
  simp [greedyG_def]

/-- Continuity of `𝒢 : Set ℕ+ → (ℕ+ → Fin 2)` under `CoInfiniteOnFinset J`. -/
theorem continuous_greedyG {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J) :
    Continuous (greedyG J) := by
  rw [continuous_pi_iff]
  intro n
  rw [continuous_def]
  intro s _
  rw [isOpen_iff_mem_nhds]
  intro A hA
  let N : ℕ+ := nthPos (nonStarSet J A) n
  have hmem : {B : Set ℕ+ | B ∩ Set.Iic N = A ∩ Set.Iic N} ∈ 𝓝 A := by
    rw [Metric.mem_nhds_iff]
    refine ⟨(1 / 2 : ℝ) ^ (N : ℕ), by positivity, fun B hB ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_rho] at hB
    exact (rho_le_inv_pow_iff_all N).mp hB.le
  refine Filter.mem_of_superset hmem fun B (hBN : B ∩ Set.Iic N = A ∩ Set.Iic N) ↦ ?_
  have hsub : ∀ x ≤ N, (x ∈ B ↔ x ∈ A) := by
    intro x hx
    have hx' := Set.ext_iff.mp hBN x
    simpa [hx] using hx'
  have hns : nonStarSet J A ∩ Set.Iic N = nonStarSet J B ∩ Set.Iic N := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, mem_nonStarSet_iff, mem_iUnion_prefixOp_iff]
    refine and_congr_left fun hxN ↦ ?_
    have hIio : A ∩ Set.Iio x = B ∩ Set.Iio x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iio]
      exact and_congr_left fun hy ↦ (hsub y (le_trans hy.le hxN)).symm
    rw [hIio, hsub x hxN]
  have hpos_eq : nthPos (nonStarSet J B) n = N :=
    (nthPos_prefix_eq (nonStarSet_infinite hcoinf A) (nonStarSet_infinite hcoinf B)
      n hns n le_rfl).symm
  have hG : greedyG J B n = greedyG J A n := by
    classical
    simp only [greedyG_def, hpos_eq]
    rw [if_congr (hsub N le_rfl) rfl rfl]
  change greedyG J B n ∈ s
  rw [hG]
  exact hA

private theorem nthPos_range_strictMono {f : ℕ+ → ℕ+} (hf : StrictMono f) (n : ℕ+) :
    nthPos (Set.range f) n = f n := by
  have hrange : Set.ofPred (fun k : ℕ ↦ k.succPNat ∈ Set.range f) =
      Set.range (fun k : ℕ ↦ (f k.succPNat).natPred) := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a.natPred, ?_⟩
      rw [PNat.succPNat_natPred, ha, Nat.natPred_succPNat]
    · rintro ⟨k, hk⟩
      refine ⟨k.succPNat, ?_⟩
      rw [← PNat.natPred_inj, hk, Nat.natPred_succPNat]
  have hnth : ∀ m : ℕ,
      Nat.nth (fun k : ℕ ↦ k.succPNat ∈ Set.range f) m = (f m.succPNat).natPred := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hpi : (Set.ofPred (fun k : ℕ ↦ k.succPNat ∈ Set.range f)).Infinite := by
        rw [hrange]
        refine Set.infinite_range_of_injective ?_
        intro a b hab
        exact Nat.succPNat_injective (hf.injective (PNat.natPred_injective hab))
      apply le_antisymm
      · refine Nat.le_of_not_lt fun hgt ↦ ?_
        have hmem_m : (f m.succPNat).natPred ∈
            {i | i.succPNat ∈ Set.range f ∧
              ∀ k < m, Nat.nth (fun k : ℕ ↦ k.succPNat ∈ Set.range f) k < i} := by
          refine ⟨⟨m.succPNat, (PNat.succPNat_natPred _).symm⟩, fun k hkm ↦ ?_⟩
          rw [ih k hkm, PNat.natPred_lt_natPred]
          exact hf (Nat.succPNat_lt_succPNat.mpr hkm)
        exact absurd hgt (not_lt_of_ge ((Nat.isLeast_nth_of_infinite hpi m).2 hmem_m))
      · have hmem := Nat.nth_mem_of_infinite hpi m
        have hmem' : (Nat.nth (fun k : ℕ ↦ k.succPNat ∈ Set.range f) m).succPNat ∈
            Set.range f := hmem
        obtain ⟨k, hk⟩ := hmem'
        have hk_ge : m.succPNat ≤ k := by
          by_contra! hlt
          have hkpred : k.natPred < m := by
            rw [← Nat.succPNat_lt_succPNat, PNat.succPNat_natPred]
            exact hlt
          have hlt_nth := (Nat.nth_lt_nth hpi).mpr hkpred
          rw [ih k.natPred hkpred] at hlt_nth
          have hlt_pnat : (f k).natPred <
              Nat.nth (fun k : ℕ ↦ k.succPNat ∈ Set.range f) m := by
            simpa [PNat.succPNat_natPred] using hlt_nth
          rw [hk, Nat.natPred_succPNat] at hlt_pnat
          exact lt_irrefl _ hlt_pnat
        have hfle : f m.succPNat ≤ (Nat.nth (fun k : ℕ ↦ k.succPNat ∈ Set.range f) m).succPNat :=
          hk ▸ hf.monotone hk_ge
        exact (PNat.natPred_le_natPred.mpr hfle).trans_eq (Nat.natPred_succPNat _)
  rw [nthPos_def, hnth n.natPred, PNat.succPNat_natPred, PNat.succPNat_natPred]

/-- Left inverse identity `𝒢(ℱ(σ)) = σ`. -/
theorem greedyG_greedyF {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅) (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) (σ : ℕ+ → Fin 2) :
    greedyG J (greedyF J σ) = σ := by
  have hstrict := strictMono_greedyElem hmono hcoinf σ
  have hns : nonStarSet J (greedyF J σ) = Set.range (greedyElem J σ) := by
    ext x
    rw [mem_nonStarSet_iff, mem_iUnion_prefixOp_iff_of_empty h0]
    constructor
    · rintro (hxF | hxnot)
      · rw [mem_greedyF_iff] at hxF
        obtain ⟨n, rfl, _⟩ := hxF
        exact ⟨n, rfl⟩
      · by_contra hnot_range
        have hex : ∃ n : ℕ+, x < greedyElem J σ n :=
          ⟨x + 1, lt_of_lt_of_le (PNat.lt_add_right x 1) (le_greedyElem hmono hcoinf σ (x + 1))⟩
        classical
        let n : ℕ+ := PNat.find hex
        have hxn : x < greedyElem J σ n := PNat.find_spec hex
        have hlt_n : ∀ k < n, greedyElem J σ k < x := by
          intro k hkn
          have hnotle := PNat.find_min hex hkn
          have hne : greedyElem J σ k ≠ x := fun heq ↦ hnot_range ⟨k, heq⟩
          exact lt_of_le_of_ne (not_lt.mp hnotle) hne
        have hx_notA : x ∉ (greedyA J σ n.natPred : Set ℕ+) := by
          simp only [Finset.mem_coe, mem_greedyA_iff]
          rintro ⟨k, _, rfl, _⟩
          exact hnot_range ⟨k, rfl⟩
        have hx_notB : x ∉ (greedyB J σ n.natPred : Set ℕ+) := by
          simp only [Finset.mem_coe, mem_greedyB_iff]
          rintro ⟨k, _, rfl, _⟩
          exact hnot_range ⟨k, rfl⟩
        have hcov := lt_greedyNext_mem hcoinf (show x < greedyElem J σ n from hxn)
        have hxJ : x ∈ J (greedyA J σ n.natPred : Set ℕ+) := by
          rcases hcov with (hA | hJ) | hB
          · exact absurd hA hx_notA
          · exact hJ
          · exact absurd hB hx_notB
        have hIio : greedyF J σ ∩ Set.Iio x = (greedyA J σ n.natPred : Set ℕ+) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Iio, mem_greedyF_iff, Finset.mem_coe,
            mem_greedyA_iff]
          constructor
          · rintro ⟨⟨k, rfl, hk1⟩, hyx⟩
            have hkn : k < n := by
              by_contra! hnk
              exact not_lt_of_ge (hxn.le.trans (hstrict.monotone hnk)) hyx
            have hkpred : (k : ℕ) ≤ n.natPred := by
              have : (k : ℕ) < (n : ℕ) := hkn
              rw [PNat.natPred]
              omega
            exact ⟨k, hkpred, rfl, hk1⟩
          · rintro ⟨k, hkpred, rfl, hk1⟩
            have hkn : k < n := by
              change (k : ℕ) < (n : ℕ)
              have hpos : 1 ≤ (n : ℕ) := n.2
              rw [PNat.natPred] at hkpred
              omega
            exact ⟨⟨k, rfl, hk1⟩, hlt_n k hkn⟩
        apply hxnot
        refine ⟨fun hxF ↦ hnot_range ((mem_greedyF_iff σ).mp hxF |>.imp fun k hk ↦ hk.1), ?_⟩
        rwa [hIio]
    · rintro ⟨n, rfl⟩
      by_cases h1 : σ n = 1
      · left
        exact (mem_greedyF_iff σ).mpr ⟨n, rfl, h1⟩
      · right
        rintro ⟨_, hJ⟩
        rw [greedyF_inter_Iio_greedyElem hmono hcoinf] at hJ
        exact greedyElem_notMem_J hcoinf σ n hJ
  ext n
  have hnth : nthPos (nonStarSet J (greedyF J σ)) n = greedyElem J σ n := by
    rw [hns]
    exact nthPos_range_strictMono hstrict n
  have h1iff : greedyElem J σ n ∈ greedyF J σ ↔ σ n = 1 := by
    rw [mem_greedyF_iff]
    exact ⟨fun ⟨k, hk, hk1⟩ ↦ hstrict.injective hk ▸ hk1, fun h1 ↦ ⟨n, rfl, h1⟩⟩
  classical
  simp only [greedyG_def, hnth]
  have hv : (σ n).val = 0 ∨ (σ n).val = 1 := by omega
  rcases hv with hv | hv
  · have h0' : σ n = 0 := Fin.ext hv
    have hnot : greedyElem J σ n ∉ greedyF J σ := fun hm ↦ by
      have : σ n = 1 := h1iff.mp hm
      rw [h0'] at this; simp at this
    simp [hnot, h0']
  · have h1' : σ n = 1 := Fin.ext hv
    have hmem : greedyElem J σ n ∈ greedyF J σ := h1iff.mpr h1'
    simp [hmem, h1']

/-- Right inverse identity `ℱ(𝒢(A)) = A` for `A ∈ forbFamily J`. -/
theorem greedyF_greedyG {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅) (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) {A : Set ℕ+} (hA : A ∈ forbFamily J) :
    greedyF J (greedyG J A) = A := by
  let S := nonStarSet J A
  let σ := greedyG J A
  have hSinf : S.Infinite := nonStarSet_infinite hcoinf A
  have hA_sub_S : A ⊆ S := fun a ha ↦ Or.inl ha
  have hinv : ∀ n : ℕ,
      (greedyA J σ n : Set ℕ+) = A ∩ Set.Iio (nthPos S n.succPNat) ∧
        (greedyB J σ n : Set ℕ+) = (S \ A) ∩ Set.Iio (nthPos S n.succPNat) := by
    intro n
    induction n with
    | zero =>
      have h1 : (0 : ℕ).succPNat = 1 := rfl
      simp only [greedyA_zero, Finset.coe_empty, greedyB_zero, h1]
      constructor
      · symm
        rw [Set.eq_empty_iff_forall_notMem]
        intro x ⟨hxA, hxlt⟩
        obtain ⟨k, rfl⟩ := (mem_iff_exists_nthPos hSinf).mp (hA_sub_S hxA)
        exact not_lt_of_ge ((nthPos_le_nthPos_iff hSinf).mpr k.2) hxlt
      · symm
        rw [Set.eq_empty_iff_forall_notMem]
        intro x ⟨⟨hxS, _⟩, hxlt⟩
        obtain ⟨k, rfl⟩ := (mem_iff_exists_nthPos hSinf).mp hxS
        exact not_lt_of_ge ((nthPos_le_nthPos_iff hSinf).mpr k.2) hxlt
    | succ n ih =>
      rcases ih with ⟨ihA, ihB⟩
      let c := nthPos S n.succPNat
      have hcS : c ∈ S := nthPos_mem hSinf n.succPNat
      have hge_elem : greedyElem J σ n.succPNat = c := by
        rw [greedyElem_def, Nat.natPred_succPNat]
        apply le_antisymm
        · refine (isLeast_greedyNext hcoinf _ _).2 ?_
          intro hmem
          rcases hmem with (h1 | h2) | h3
          · rw [ihA] at h1
            exact (lt_irrefl c) h1.2
          · rw [ihA] at h2
            by_cases hcA : c ∈ A
            · exact hA c hcA h2
            · rcases hcS with hcA' | hc_not_star
              · exact hcA hcA'
              · exact hc_not_star ((mem_iUnion_prefixOp_iff_of_empty h0).mpr ⟨hcA, h2⟩)
          · rw [ihB] at h3
            exact (lt_irrefl c) h3.2
        · by_contra! hlt
          let x := greedyNext J (greedyA J σ n) (greedyB J σ n)
          have hx_not : x ∉
              (greedyA J σ n : Set ℕ+) ∪ J (greedyA J σ n : Set ℕ+) ∪
                (greedyB J σ n : Set ℕ+) :=
            greedyNext_notMem hcoinf _ _
          by_cases hxS : x ∈ S
          · by_cases hxA : x ∈ A
            · exact hx_not (Or.inl (Or.inl (ihA ▸ ⟨hxA, hlt⟩)))
            · exact hx_not (Or.inr (ihB ▸ ⟨⟨hxS, hxA⟩, hlt⟩))
          · have hx_star : x ∉ A ∧ x ∈ ⋃ i : ℕ+, prefixOp J A i := by
              by_contra hnot
              push Not at hnot
              apply hxS
              by_cases hxA : x ∈ A
              · exact Or.inl hxA
              · exact Or.inr (hnot hxA)
            rw [mem_iUnion_prefixOp_iff_of_empty h0] at hx_star
            have hsub : A ∩ Set.Iio x ⊆ (greedyA J σ n : Set ℕ+) := by
              rw [ihA]
              exact Set.inter_subset_inter_right _ (Set.Iio_subset_Iio hlt.le)
            exact hx_not (Or.inl (Or.inr (hmono hsub hx_star.2.2)))
      have hsucc_eq : ∀ x : ℕ+, x ∈ S → (x < nthPos S (n + 1).succPNat ↔ x ≤ c) := by
        intro x hxS
        obtain ⟨k, rfl⟩ := (mem_iff_exists_nthPos hSinf).mp hxS
        rw [nthPos_lt_nthPos_iff hSinf, nthPos_le_nthPos_iff hSinf]
        change (k : ℕ) < n + 1 + 1 ↔ (k : ℕ) ≤ n + 1
        omega
      rw [greedyA_succ, greedyB_succ, hge_elem]
      by_cases h1 : σ n.succPNat = 1
      · have hcA : c ∈ A := greedyG_eq_one_iff.mp h1
        rw [ite_eq_left h1, ite_eq_left h1, Finset.coe_insert, ihA, ihB]
        constructor
        · ext x
          simp only [Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_Iio]
          constructor
          · rintro (rfl | ⟨hxA, hxc⟩)
            · exact ⟨hcA, (hsucc_eq c hcS).mpr le_rfl⟩
            · exact ⟨hxA, lt_trans hxc (strictMono_nthPos hSinf (Nat.succPNat_lt_succPNat.mpr
                (Nat.lt_succ_self n)))⟩
          · rintro ⟨hxA, hxlt⟩
            have hle := (hsucc_eq x (hA_sub_S hxA)).mp hxlt
            rcases hle.eq_or_lt with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hxA, hlt⟩
        · ext x
          simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Iio]
          refine and_congr_right fun ⟨hxS, hxnotA⟩ ↦ ?_
          rw [hsucc_eq x hxS]
          constructor
          · intro hxc; exact hxc.le
          · intro hle
            rcases hle.eq_or_lt with rfl | hlt
            · exact absurd hcA hxnotA
            · exact hlt
      · have hcnotA : c ∉ A := fun hm ↦ h1 (greedyG_eq_one_iff.mpr hm)
        rw [ite_eq_right h1, ite_eq_right h1, Finset.coe_insert, ihA, ihB]
        constructor
        · ext x
          simp only [Set.mem_inter_iff, Set.mem_Iio]
          refine and_congr_right fun hxA ↦ ?_
          rw [hsucc_eq x (hA_sub_S hxA)]
          constructor
          · intro hxc; exact hxc.le
          · intro hle
            rcases hle.eq_or_lt with rfl | hlt
            · exact absurd hxA hcnotA
            · exact hlt
        · ext x
          simp only [Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Iio]
          constructor
          · rintro (rfl | ⟨⟨hxS, hxnotA⟩, hxc⟩)
            · exact ⟨⟨hcS, hcnotA⟩, (hsucc_eq c hcS).mpr le_rfl⟩
            · exact ⟨⟨hxS, hxnotA⟩, lt_trans hxc (strictMono_nthPos hSinf
                (Nat.succPNat_lt_succPNat.mpr (Nat.lt_succ_self n)))⟩
          · rintro ⟨⟨hxS, hxnotA⟩, hxlt⟩
            have hle := (hsucc_eq x hxS).mp hxlt
            rcases hle.eq_or_lt with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hxS, hxnotA⟩, hlt⟩
  ext x
  rw [greedyF_def, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    exact ((hinv n).1 ▸ hn).1
  · intro hxA
    obtain ⟨k, rfl⟩ := (mem_iff_exists_nthPos hSinf).mp (hA_sub_S hxA)
    refine ⟨(k : ℕ), ?_⟩
    change nthPos S k ∈ (greedyA J σ (k : ℕ) : Set ℕ+)
    rw [(hinv (k : ℕ)).1]
    refine ⟨hxA, strictMono_nthPos hSinf ?_⟩
    change (k : ℕ) < (k : ℕ) + 1
    omega

/-- Under `J ∅ = ∅`, monotonicity, and `CoInfiniteOnFinset J`, the inverse mapping `greedyG J`
is surjective. -/
theorem surjective_greedyG {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅) (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) : Function.Surjective (greedyG J) :=
  fun σ ↦ ⟨greedyF J σ, greedyG_greedyF h0 hmono hcoinf σ⟩

/-- Under `J ∅ = ∅`, monotonicity, and `CoInfiniteOnFinset J`, `greedyF J` and the restriction
of `greedyG J` to `forbFamily J` form mutually inverse homeomorphisms
`(ℕ+ → Fin 2) ≃ₜ forbFamily J`. -/
noncomputable def forbFamilyHomeomorph {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hmono : Monotone J) (hcoinf : CoInfiniteOnFinset J) :
    (ℕ+ → Fin 2) ≃ₜ forbFamily J where
  toFun σ := ⟨greedyF J σ, greedyF_mem_forbFamily hmono hcoinf σ⟩
  invFun A := greedyG J A.1
  left_inv σ := greedyG_greedyF h0 hmono hcoinf σ
  right_inv A := Subtype.ext (greedyF_greedyG h0 hmono hcoinf A.2)
  continuous_toFun := (continuous_greedyF hmono hcoinf).subtype_mk _
  continuous_invFun := (continuous_greedyG hcoinf).comp continuous_subtype_val

@[simp]
theorem forbFamilyHomeomorph_apply {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅) (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) (σ : ℕ+ → Fin 2) :
    (forbFamilyHomeomorph h0 hmono hcoinf σ : Set ℕ+) = greedyF J σ :=
  rfl

@[simp]
theorem forbFamilyHomeomorph_symm_apply {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hmono : Monotone J) (hcoinf : CoInfiniteOnFinset J) (A : forbFamily J) :
    (forbFamilyHomeomorph h0 hmono hcoinf).symm A = greedyG J A.1 :=
  rfl

/-- Homeomorphism identifying `Bool` and `Fin 2` with discrete topologies. -/
def boolHomeomorphFinTwo : Bool ≃ₜ Fin 2 where
  toEquiv := finTwoEquiv.symm
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Canonical Cantor-space homeomorphism `(ℕ → Bool) ≃ₜ forbFamily J`. -/
noncomputable def cantorHomeomorphForbFamily {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hmono : Monotone J) (hcoinf : CoInfiniteOnFinset J) : (ℕ → Bool) ≃ₜ forbFamily J :=
  ((Homeomorph.piCongrRight fun _ ↦ boolHomeomorphFinTwo).trans toNatHomeomorph.symm).trans
    (forbFamilyHomeomorph h0 hmono hcoinf)

/-- Definitional equality for `Papers.arxiv_2306_10895.cantorHomeomorphForbFamily`. -/
theorem cantorHomeomorphForbFamily_def {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hmono : Monotone J) (hcoinf : CoInfiniteOnFinset J) :
    cantorHomeomorphForbFamily h0 hmono hcoinf =
      ((Homeomorph.piCongrRight fun _ ↦ boolHomeomorphFinTwo).trans toNatHomeomorph.symm).trans
        (forbFamilyHomeomorph h0 hmono hcoinf) :=
  rfl

/-- Under `J ∅ = ∅`, monotonicity, and `CoInfiniteOnFinset J`, `forbFamily J` is a Cantor
space. -/
theorem isCantorSpace_forbFamily {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅) (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) : IsCantorSpace (forbFamily J) :=
  IsCantorSpace.of_homeomorph (cantorHomeomorphForbFamily h0 hmono hcoinf)

end Papers.arxiv_2306_10895
