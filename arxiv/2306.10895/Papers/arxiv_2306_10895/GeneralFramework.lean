module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2306_10895.Preliminaries

import Mathlib.Data.Finset.Max

/-!
# General Framework: Forbidden-Structure Family and Greedy Construction $\mathcal{F}$

This module formalizes the co-infiniteness condition, the cumulative prefix operators `𝒥_i^+` and
`𝒥^+`, the forbidden-structure family `𝒜_𝒥`, and the greedy forward construction `ℱ` of Section 4
of Shoichi Kamada, *On the construction of a family of sets of positive integers closed under taking
subsets* (`arXiv:2306.10895v2`).

## Main declarations

- `Papers.arxiv_2306_10895.CoInfiniteOnFinset`,
  `Papers.arxiv_2306_10895.coInfiniteOnFinset_def`,
  `Papers.arxiv_2306_10895.CoInfiniteOnFinset.exists_gt`: co-infiniteness of `J S` for every
  finite subset `S : Finset ℕ+`.
- `Papers.arxiv_2306_10895.forbFamily`, `Papers.arxiv_2306_10895.forbFamily_def`,
  `Papers.arxiv_2306_10895.mem_forbFamily_iff`,
  `Papers.arxiv_2306_10895.isLowerSet_forbFamily`,
  `Papers.arxiv_2306_10895.isClosed_forbFamily`,
  `Papers.arxiv_2306_10895.perfect_forbFamily`: the prefix-avoiding hereditary family
  `𝒜_J = {A ⊆ ℕ+ | ∀ x ∈ A, x ∉ J (A ∩ Set.Iio x)}`, proved a lower set, closed, and perfect under
  monotonicity and `CoInfiniteOnFinset J`.
- `Papers.arxiv_2306_10895.prefixPlusOp`, `Papers.arxiv_2306_10895.prefixPlusOp_def`,
  `Papers.arxiv_2306_10895.mem_prefixPlusOp_iff_nthPos`,
  `Papers.arxiv_2306_10895.plusOp`, `Papers.arxiv_2306_10895.plusOp_def`,
  `Papers.arxiv_2306_10895.mem_plusOp_iff`, `Papers.arxiv_2306_10895.plusOp_empty`,
  `Papers.arxiv_2306_10895.plusOp_mono`,
  `Papers.arxiv_2306_10895.disjoint_plusOp_iff_mem_forbFamily`: cumulative prefix operators
  `𝒥_i^+(A)` and `𝒥^+(A) = ⋃ i, 𝒥_i^+(A)`, together with equivalence of `A ∩ 𝒥^+(A) = ∅` and
  `A ∈ forbFamily J` under `J ∅ = ∅` and `Monotone J`.
- `Papers.arxiv_2306_10895.greedyNext`, `Papers.arxiv_2306_10895.greedyPairs`,
  `Papers.arxiv_2306_10895.greedyA`, `Papers.arxiv_2306_10895.greedyB`,
  `Papers.arxiv_2306_10895.greedyElem`, `Papers.arxiv_2306_10895.greedyF`,
  `Papers.arxiv_2306_10895.greedyBSet`: recursive construction of `ℱ : (ℕ+ → Fin 2) → Set ℕ+`
  with `strictMono_greedyElem`, `le_greedyElem`, `mem_greedyF_iff`, `greedyF_mem_forbFamily`,
  `lipschitz_greedyF`, and `continuous_greedyF`.

## Source correspondence

- `Construction2025.tex`:
  - Section 4, Eq. `(4.2)`–`(4.4)`:
    `Papers.arxiv_2306_10895.plusOp`, `Papers.arxiv_2306_10895.prefixPlusOp`,
    `Papers.arxiv_2306_10895.disjoint_plusOp_iff_mem_forbFamily`,
    `Papers.arxiv_2306_10895.forbFamily`, `Papers.arxiv_2306_10895.isLowerSet_forbFamily`,
    `Papers.arxiv_2306_10895.isClosed_forbFamily`,
    `Papers.arxiv_2306_10895.perfect_forbFamily`.
  - Section 4, Theorem: `Papers.arxiv_2306_10895.greedyF`,
    `Papers.arxiv_2306_10895.greedyF_mem_forbFamily`,
    `Papers.arxiv_2306_10895.continuous_greedyF`.

## Formalization notes

- In Section 4, Eq. `(4.2)`–`(4.4)` define `𝒥^+(A) = ⋃ i, 𝒥_i^+(A)` and the forbidden-structure
  condition `A ∩ 𝒥^+(A) = ∅` (`disjoint_plusOp_iff_mem_forbFamily` proves equivalence with
  `A ∈ forbFamily J` under `J ∅ = ∅` and `Monotone J`), whereas `A ∩ ⋃ i, 𝒥_i(A) = ∅` holds
  identically for all `A` (`Construction2025.tex`, lines 556–560).
- For finite sets `A` and `i ≥ |A|`, `prefixPlusOp` inherits the finite-set convention of
  `Construction2025.tex`, lines 523–526 (`a_{|A|} < a < ∞` and `a ∈ 𝒥(A)`).
- The Section 4 Theorem (`\label{sec:GenFramework}`, lines 652–663) requires `𝒥` to satisfy
  `J ∅ = ∅`, monotonicity, and co-infiniteness on finite sets (and `𝒜` to be `forbFamily J`),
  without which `ℱ` and `𝒢` need not map into `𝒜` or `{0, 1}^ℕ+` or be inverses (witnessed in
  `Papers.arxiv_2306_10895.FrameworkCounterexamples`).
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter Set Topology

open scoped Papers.arxiv_2306_10895

private theorem finite_Iic_pnat (n : ℕ+) : (Set.Iic n).Finite :=
  (Set.finite_Iic (n : ℕ)).preimage PNat.coe_injective.injOn

/-! ### 1. Co-infiniteness and the Repaired Forbidden-Structure Family `𝒜_𝒥` -/

/-- Operator `J` avoids a co-infinite subset of `ℕ+` on every finite set `S : Finset ℕ+`. -/
def CoInfiniteOnFinset (J : Set ℕ+ → Set ℕ+) : Prop :=
  ∀ S : Finset ℕ+, ((J (S : Set ℕ+))ᶜ).Infinite

/-- Definitional equality for `Papers.arxiv_2306_10895.CoInfiniteOnFinset`. -/
theorem coInfiniteOnFinset_def (J : Set ℕ+ → Set ℕ+) :
    CoInfiniteOnFinset J ↔ ∀ S : Finset ℕ+, ((J (S : Set ℕ+))ᶜ).Infinite :=
  Iff.rfl

/-- Given finite sets `S` and `B`, a co-infinite operator `J` admits an element of `ℕ+` outside
`S ∪ J S ∪ B`. -/
theorem CoInfiniteOnFinset.exists_gt {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    (S B : Finset ℕ+) : ∃ a : ℕ+, a ∉ (S : Set ℕ+) ∪ J (S : Set ℕ+) ∪ (B : Set ℕ+) := by
  have hun : ((J (S : Set ℕ+))ᶜ \ ((S : Set ℕ+) ∪ (B : Set ℕ+))).Infinite :=
    (hcoinf S).sdiff (S.finite_toSet.union B.finite_toSet)
  obtain ⟨a, ha1, ha2⟩ := hun.nonempty
  refine ⟨a, fun hmem ↦ ?_⟩
  rcases hmem with (h1 | h2) | h3
  · exact ha2 (Or.inl h1)
  · exact ha1 h2
  · exact ha2 (Or.inr h3)

/-- Prefix-avoiding family `𝒜_𝒥 = {A ⊆ ℕ+ | ∀ x ∈ A, x ∉ J (A ∩ Set.Iio x)}`. -/
def forbFamily (J : Set ℕ+ → Set ℕ+) : Set (Set ℕ+) :=
  {A : Set ℕ+ | ∀ x ∈ A, x ∉ J (A ∩ Set.Iio x)}

/-- Definitional equality for `Papers.arxiv_2306_10895.forbFamily`. -/
theorem forbFamily_def (J : Set ℕ+ → Set ℕ+) :
    forbFamily J = {A : Set ℕ+ | ∀ x ∈ A, x ∉ J (A ∩ Set.Iio x)} :=
  rfl

@[simp]
theorem mem_forbFamily_iff {J : Set ℕ+ → Set ℕ+} {A : Set ℕ+} :
    A ∈ forbFamily J ↔ ∀ x ∈ A, x ∉ J (A ∩ Set.Iio x) :=
  Iff.rfl

/-- For any monotone operator `J`, `forbFamily J` satisfies Condition (I) (is a lower set, closed
under taking subsets). -/
theorem isLowerSet_forbFamily {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J) :
    IsLowerSet (forbFamily J) := by
  rw [isLowerSet_setPNat_iff]
  intro A hA B hBA x hxB hxJ
  have hxA : x ∈ A := hBA hxB
  have hsub : B ∩ Set.Iio x ⊆ A ∩ Set.Iio x := Set.inter_subset_inter_left _ hBA
  exact hA x hxA (hmono hsub hxJ)

/-- For any operator `J`, `forbFamily J` is closed in `(Set ℕ+, ρ)`. -/
theorem isClosed_forbFamily (J : Set ℕ+ → Set ℕ+) : IsClosed (forbFamily J) := by
  rw [isClosed_setPNat_iff]
  intro A hA x hxA hxJ
  obtain ⟨B, hB, hBI⟩ := hA x
  have hsub : ∀ y ≤ x, (y ∈ B ↔ y ∈ A) := by
    intro y hy
    have hy' := Set.ext_iff.mp hBI y
    simpa [hy] using hy'
  have hxB : x ∈ B := (hsub x le_rfl).mpr hxA
  have hIio : B ∩ Set.Iio x = A ∩ Set.Iio x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio]
    exact and_congr_left fun hy ↦ hsub y hy.le
  rw [← hIio] at hxJ
  exact hB x hxB hxJ

/-- Under monotonicity and co-infiniteness on finite sets, `forbFamily J` is a perfect set. -/
theorem perfect_forbFamily {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) : Perfect (forbFamily J) := by
  classical
  rw [perfect_iff_no_isolated]
  refine ⟨isClosed_forbFamily J, fun A hA N ↦ ?_⟩
  by_cases hgt : ∃ x ∈ A, N < x
  · obtain ⟨x, hxA, hxN⟩ := hgt
    refine ⟨A \ {x}, isLowerSet_forbFamily hmono Set.sdiff_subset hA, ?_, ?_⟩
    · intro heq
      have hx : x ∈ A \ {x} := by rw [heq]; exact hxA
      simp at hx
    · ext y
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Iic]
      refine and_congr_left fun hy ↦ ?_
      have hne : y ≠ x := ne_of_lt (lt_of_le_of_lt hy hxN)
      simp [hne]
  · push Not at hgt
    have hAfin : A.Finite := (finite_Iic_pnat N).subset hgt
    let S : Finset ℕ+ := hAfin.toFinset
    have hS : (S : Set ℕ+) = A := hAfin.coe_toFinset
    have hun : ((J A)ᶜ \ Set.Iic N).Infinite := by
      rw [← hS]
      exact (hcoinf S).sdiff (finite_Iic_pnat N)
    obtain ⟨x, hx⟩ := hun.nonempty
    rcases hx with ⟨hxJ, hxN⟩
    have hxN' : N < x := lt_of_not_ge (by simpa using hxN)
    have hxA : x ∉ A := fun hmem ↦ (not_lt_of_ge (hgt x hmem)) hxN'
    refine ⟨insert x A, ?_, ?_, ?_⟩
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with hyx | hyA
      · rw [hyx]
        have hIio : insert x A ∩ Set.Iio x = A := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_Iio]
          constructor
          · rintro ⟨rfl | hzA, hzx⟩
            · exact absurd hzx (lt_irrefl _)
            · exact hzA
          · intro hzA
            exact ⟨Or.inr hzA, lt_of_le_of_lt (hgt z hzA) hxN'⟩
        rw [hIio]
        exact hxJ
      · have hyN : y ≤ N := hgt y hyA
        have hIio : insert x A ∩ Set.Iio y = A ∩ Set.Iio y := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_Iio]
          refine and_congr_left fun hzy ↦ ?_
          have hzx : z ≠ x := ne_of_lt (lt_trans (lt_of_lt_of_le hzy hyN) hxN')
          simp [hzx]
        rw [hIio]
        exact hA y hyA
    · intro heq
      exact hxA (heq ▸ Set.mem_insert x A)
    · ext y
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_Iic]
      refine and_congr_left fun hy ↦ ?_
      have hne : y ≠ x := ne_of_lt (lt_of_le_of_lt hy hxN')
      simp [hne]

/-! ### 2. Cumulative Prefix Operators `𝒥_i^+` and `𝒥^+` -/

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

/-- The `i`-th cumulative prefix operator `𝒥_i^+(A)` capturing elements strictly above `a_i`
(or above `a_{|A|}` when `A` is finite and `i ≥ |A|`) forced by `{a_1, ..., a_i}` (or `A`). -/
noncomputable def prefixPlusOp (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) (i : ℕ+) : Set ℕ+ := by
  classical
  exact {a : ℕ+ | ∃ m ∈ A,
    (if A.Infinite then (A ∩ Set.Iic m).ncard = (i : ℕ)
     else (A ∩ Set.Iic m).ncard = (i : ℕ) ∨
       ((A ∩ Set.Iic m).ncard = A.ncard ∧ A.ncard ≤ (i : ℕ))) ∧
    m < a ∧ a ∈ J (A ∩ Set.Iic m)}

/-- Definitional formula for `Papers.arxiv_2306_10895.prefixPlusOp`. -/
theorem prefixPlusOp_def (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) (i : ℕ+) :
    prefixPlusOp J A i = by
      classical
      exact {a : ℕ+ | ∃ m ∈ A,
        (if A.Infinite then (A ∩ Set.Iic m).ncard = (i : ℕ)
         else (A ∩ Set.Iic m).ncard = (i : ℕ) ∨
           ((A ∩ Set.Iic m).ncard = A.ncard ∧ A.ncard ≤ (i : ℕ))) ∧
        m < a ∧ a ∈ J (A ∩ Set.Iic m)} :=
  rfl

/-- For an infinite set `A`, `prefixPlusOp J A i` consists of all `a > nthPos A i` belonging to
`J {a_1, ..., a_i}`. -/
theorem mem_prefixPlusOp_iff_nthPos {J : Set ℕ+ → Set ℕ+} {A : Set ℕ+} (hA : A.Infinite)
    (i a : ℕ+) :
    a ∈ prefixPlusOp J A i ↔ nthPos A i < a ∧ a ∈ J (nthPos A '' Set.Iic i) := by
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
  classical
  simp only [prefixPlusOp_def, Set.mem_ofPred_eq, hA, ↓reduceIte]
  constructor
  · rintro ⟨m, hmA, hnc, hma, haJ⟩
    obtain ⟨k, rfl⟩ := (mem_iff_exists_nthPos hA).mp hmA
    rw [hncard_eq k] at hnc
    have hki : k = i := PNat.coe_injective hnc
    subst hki
    rw [← himg_eq k] at haJ
    exact ⟨hma, haJ⟩
  · rintro ⟨hia, haJ⟩
    refine ⟨nthPos A i, nthPos_mem hA i, hncard_eq i, hia, ?_⟩
    rwa [← himg_eq i]

/-- The cumulative prefix-avoidance operator `𝒥^+(A) = ⋃ i : ℕ+, 𝒥_i^+(A)`. -/
noncomputable def plusOp (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) : Set ℕ+ :=
  ⋃ i : ℕ+, prefixPlusOp J A i

/-- Definitional equality for `Papers.arxiv_2306_10895.plusOp`. -/
theorem plusOp_def (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) :
    plusOp J A = ⋃ i : ℕ+, prefixPlusOp J A i :=
  rfl

/-- Characterization of membership in `plusOp J A` as `∃ m ∈ A, m < a ∧ a ∈ J (A ∩ Set.Iic m)`. -/
theorem mem_plusOp_iff {J : Set ℕ+ → Set ℕ+} {A : Set ℕ+} {a : ℕ+} :
    a ∈ plusOp J A ↔ ∃ m ∈ A, m < a ∧ a ∈ J (A ∩ Set.Iic m) := by
  classical
  simp only [plusOp_def, Set.mem_iUnion, prefixPlusOp_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, m, hmA, _, hma, haJ⟩
    exact ⟨m, hmA, hma, haJ⟩
  · rintro ⟨m, hmA, hma, haJ⟩
    have hfin : (A ∩ Set.Iic m).Finite := (finite_Iic_pnat m).subset Set.inter_subset_right
    have hne : (A ∩ Set.Iic m).Nonempty := ⟨m, hmA, Set.mem_Iic.mpr le_rfl⟩
    have hpos : 0 < (A ∩ Set.Iic m).ncard := (Set.ncard_pos hfin).mpr hne
    refine ⟨⟨(A ∩ Set.Iic m).ncard, hpos⟩, m, hmA, ?_, hma, haJ⟩
    by_cases hA : A.Infinite
    · simp [hA]
    · simp [hA]

/-- Applying `plusOp J` to `∅` yields `∅`. -/
@[simp]
theorem plusOp_empty (J : Set ℕ+ → Set ℕ+) : plusOp J ∅ = ∅ := by
  ext a
  simp [mem_plusOp_iff]

/-- Monotonicity of `Papers.arxiv_2306_10895.plusOp` for any monotone operator `J`. -/
theorem plusOp_mono {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J) : Monotone (plusOp J) := by
  intro A B hAB a ha
  rw [mem_plusOp_iff] at ha ⊢
  obtain ⟨m, hmA, hma, haJ⟩ := ha
  exact ⟨m, hAB hmA, hma, hmono (Set.inter_subset_inter_left _ hAB) haJ⟩

/-- Under `J ∅ = ∅` and `Monotone J`, the condition `A ∩ plusOp J A = ∅` is equivalent to
`A ∈ forbFamily J`. -/
theorem disjoint_plusOp_iff_mem_forbFamily {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hmono : Monotone J) {A : Set ℕ+} : A ∩ plusOp J A = ∅ ↔ A ∈ forbFamily J := by
  classical
  constructor
  · intro hdisj x hxA hxJ
    have hne : (A ∩ Set.Iio x).Nonempty := by
      by_contra hmt
      rw [Set.not_nonempty_iff_eq_empty] at hmt
      rw [hmt, h0] at hxJ
      exact hxJ
    have hfin : (A ∩ Set.Iio x).Finite :=
      (finite_Iic_pnat x).subset (Set.inter_subset_right.trans Set.Iio_subset_Iic_self)
    let S : Finset ℕ+ := hfin.toFinset
    have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
    let m : ℕ+ := S.max' hSne
    have hm_mem : m ∈ A ∩ Set.Iio x := hfin.mem_toFinset.mp (Finset.max'_mem S hSne)
    have hIic_eq : A ∩ Set.Iic m = A ∩ Set.Iio x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio]
      refine and_congr_right fun hyA ↦ ⟨fun hym ↦ lt_of_le_of_lt hym hm_mem.2, fun hyx ↦ ?_⟩
      exact Finset.le_max' S y (hfin.mem_toFinset.mpr ⟨hyA, hyx⟩)
    have hxplus : x ∈ plusOp J A :=
      mem_plusOp_iff.mpr ⟨m, hm_mem.1, hm_mem.2, hIic_eq ▸ hxJ⟩
    have hxinter : x ∈ A ∩ plusOp J A := ⟨hxA, hxplus⟩
    rw [hdisj] at hxinter
    exact hxinter
  · intro hforb
    ext x
    simp only [Set.mem_inter_iff, mem_plusOp_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hxA ⟨m, _, hmx, hxJ⟩
    have hsub : A ∩ Set.Iic m ⊆ A ∩ Set.Iio x :=
      Set.inter_subset_inter_right _ (fun y hy ↦ lt_of_le_of_lt hy hmx)
    exact hforb x hxA (hmono hsub hxJ)

/-! ### 3. Greedy Construction `ℱ` -/

/-- Smallest positive integer not in `A ∪ J(A) ∪ B` (defaulting to `1` if the complement is
empty). -/
noncomputable def greedyNext (J : Set ℕ+ → Set ℕ+) (A B : Finset ℕ+) : ℕ+ := by
  classical
  exact if h : ∃ a : ℕ+, a ∉ (A : Set ℕ+) ∪ J (A : Set ℕ+) ∪ (B : Set ℕ+) then PNat.find h else 1

/-- Definitional formula for `Papers.arxiv_2306_10895.greedyNext`. -/
theorem greedyNext_def (J : Set ℕ+ → Set ℕ+) (A B : Finset ℕ+) :
    greedyNext J A B = by
      classical
      exact if h : ∃ a : ℕ+, a ∉ (A : Set ℕ+) ∪ J (A : Set ℕ+) ∪ (B : Set ℕ+) then
        PNat.find h else 1 :=
  rfl

/-- Under `CoInfiniteOnFinset J`, `greedyNext J A B` is the least element of
`(A ∪ J A ∪ B)ᶜ`. -/
theorem isLeast_greedyNext {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    (A B : Finset ℕ+) :
    IsLeast {a : ℕ+ | a ∉ (A : Set ℕ+) ∪ J (A : Set ℕ+) ∪ (B : Set ℕ+)} (greedyNext J A B) := by
  classical
  have hex := hcoinf.exists_gt A B
  have hdef : greedyNext J A B = PNat.find hex := by
    rw [greedyNext_def]
    split_ifs
    rfl
  rw [hdef]
  refine ⟨PNat.find_spec hex, fun a ha ↦ PNat.find_min' hex ha⟩

/-- Under `CoInfiniteOnFinset J`, `greedyNext J A B` avoids `A ∪ J A ∪ B`. -/
theorem greedyNext_notMem {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    (A B : Finset ℕ+) :
    greedyNext J A B ∉ (A : Set ℕ+) ∪ J (A : Set ℕ+) ∪ (B : Set ℕ+) :=
  (isLeast_greedyNext hcoinf A B).1

/-- Under `CoInfiniteOnFinset J`, every `c < greedyNext J A B` belongs to `A ∪ J A ∪ B`. -/
theorem lt_greedyNext_mem {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    {A B : Finset ℕ+} {c : ℕ+} (hc : c < greedyNext J A B) :
    c ∈ (A : Set ℕ+) ∪ J (A : Set ℕ+) ∪ (B : Set ℕ+) := by
  by_contra hnot
  exact not_le_of_gt hc ((isLeast_greedyNext hcoinf A B).2 hnot)

/-- Iterative finite state `(A_n, B_n)` of the greedy construction `ℱ`. -/
noncomputable def greedyPairs (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) :
    ℕ → Finset ℕ+ × Finset ℕ+
  | 0 => (∅, ∅)
  | n + 1 =>
    let p := greedyPairs J σ n
    let a := greedyNext J p.1 p.2
    if σ n.succPNat = 1 then (insert a p.1, p.2) else (p.1, insert a p.2)

@[simp]
theorem greedyPairs_zero (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) :
    greedyPairs J σ 0 = (∅, ∅) :=
  rfl

/-- One-step recurrence for `Papers.arxiv_2306_10895.greedyPairs`. -/
theorem greedyPairs_succ (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) (n : ℕ) :
    greedyPairs J σ (n + 1) =
      let p := greedyPairs J σ n
      let a := greedyNext J p.1 p.2
      if σ n.succPNat = 1 then (insert a p.1, p.2) else (p.1, insert a p.2) :=
  rfl

/-- Finite stage `A_n` in the greedy construction `ℱ`. -/
noncomputable def greedyA (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) (n : ℕ) : Finset ℕ+ :=
  (greedyPairs J σ n).1

/-- Finite stage `B_n` in the greedy construction `ℱ`. -/
noncomputable def greedyB (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) (n : ℕ) : Finset ℕ+ :=
  (greedyPairs J σ n).2

/-- Definitional formula for `Papers.arxiv_2306_10895.greedyA`. -/
theorem greedyA_def (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) (n : ℕ) :
    greedyA J σ n = (greedyPairs J σ n).1 :=
  rfl

/-- Definitional formula for `Papers.arxiv_2306_10895.greedyB`. -/
theorem greedyB_def (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) (n : ℕ) :
    greedyB J σ n = (greedyPairs J σ n).2 :=
  rfl

@[simp]
theorem greedyA_zero (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) : greedyA J σ 0 = ∅ :=
  rfl

@[simp]
theorem greedyB_zero (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) : greedyB J σ 0 = ∅ :=
  rfl

/-- The `n`-th greedy element `a_n` (`1`-indexed via `ℕ+`) chosen at step `n` for `σ`. -/
noncomputable def greedyElem (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) (n : ℕ+) : ℕ+ :=
  greedyNext J (greedyA J σ n.natPred) (greedyB J σ n.natPred)

/-- Definitional formula for `Papers.arxiv_2306_10895.greedyElem`. -/
theorem greedyElem_def (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) (n : ℕ+) :
    greedyElem J σ n = greedyNext J (greedyA J σ n.natPred) (greedyB J σ n.natPred) :=
  rfl

/-- The greedy map `ℱ : (ℕ+ → Fin 2) → Set ℕ+` taking `σ` to `⋃ n, A_n`. -/
noncomputable def greedyF (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) : Set ℕ+ :=
  ⋃ n : ℕ, (greedyA J σ n : Set ℕ+)

/-- Auxiliary discarded set `B = ⋃ n, B_n` in the greedy construction `ℱ`. -/
noncomputable def greedyBSet (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) : Set ℕ+ :=
  ⋃ n : ℕ, (greedyB J σ n : Set ℕ+)

/-- Definitional formula for `Papers.arxiv_2306_10895.greedyF`. -/
theorem greedyF_def (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) :
    greedyF J σ = ⋃ n : ℕ, (greedyA J σ n : Set ℕ+) :=
  rfl

/-- Definitional formula for `Papers.arxiv_2306_10895.greedyBSet`. -/
theorem greedyBSet_def (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) :
    greedyBSet J σ = ⋃ n : ℕ, (greedyB J σ n : Set ℕ+) :=
  rfl

/-- One-step recurrence for `Papers.arxiv_2306_10895.greedyA`. -/
theorem greedyA_succ (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) (n : ℕ) :
    greedyA J σ (n + 1) =
      if σ n.succPNat = 1 then insert (greedyElem J σ n.succPNat) (greedyA J σ n)
      else greedyA J σ n := by
  simp only [greedyA_def, greedyPairs_succ, greedyElem_def, greedyB_def, Nat.natPred_succPNat]
  split_ifs <;> rfl

/-- One-step recurrence for `Papers.arxiv_2306_10895.greedyB`. -/
theorem greedyB_succ (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) (n : ℕ) :
    greedyB J σ (n + 1) =
      if σ n.succPNat = 1 then greedyB J σ n
      else insert (greedyElem J σ n.succPNat) (greedyB J σ n) := by
  simp only [greedyB_def, greedyPairs_succ, greedyElem_def, greedyA_def, Nat.natPred_succPNat]
  split_ifs <;> rfl

/-- The partial finite sets `greedyA J σ n` are monotone in `n`. -/
theorem greedyA_mono (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) : Monotone (greedyA J σ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [greedyA_succ]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Subset.rfl

/-- The discarded finite sets `greedyB J σ n` are monotone in `n`. -/
theorem greedyB_mono (J : Set ℕ+ → Set ℕ+) (σ : ℕ+ → Fin 2) : Monotone (greedyB J σ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [greedyB_succ]
  split_ifs
  · exact Subset.rfl
  · exact Finset.subset_insert _ _

/-- Under `CoInfiniteOnFinset J`, `greedyElem J σ n` is not already in `greedyA J σ n.natPred`. -/
theorem greedyElem_notMem_greedyA {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    (σ : ℕ+ → Fin 2) (n : ℕ+) : greedyElem J σ n ∉ greedyA J σ n.natPred := by
  intro hmem
  exact greedyNext_notMem hcoinf _ _ (Or.inl (Or.inl hmem))

/-- Under `CoInfiniteOnFinset J`, `greedyElem J σ n` is not already in `greedyB J σ n.natPred`. -/
theorem greedyElem_notMem_greedyB {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    (σ : ℕ+ → Fin 2) (n : ℕ+) : greedyElem J σ n ∉ greedyB J σ n.natPred := by
  intro hmem
  exact greedyNext_notMem hcoinf _ _ (Or.inr hmem)

/-- Under `CoInfiniteOnFinset J`, `greedyElem J σ n` avoids `J (greedyA J σ n.natPred)`. -/
theorem greedyElem_notMem_J {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    (σ : ℕ+ → Fin 2) (n : ℕ+) :
    greedyElem J σ n ∉ J (greedyA J σ n.natPred : Set ℕ+) := by
  intro hmem
  exact greedyNext_notMem hcoinf _ _ (Or.inl (Or.inr hmem))

/-- If `σ n = 1`, then `greedyElem J σ n` enters `greedyA J σ n`. -/
theorem greedyElem_mem_greedyA_succ {J : Set ℕ+ → Set ℕ+} (σ : ℕ+ → Fin 2) {n : ℕ+}
    (h1 : σ n = 1) : greedyElem J σ n ∈ greedyA J σ (n : ℕ) := by
  have hn : n.natPred + 1 = (n : ℕ) := PNat.natPred_add_one n
  rw [← hn, greedyA_succ, PNat.succPNat_natPred, ite_eq_left h1]
  exact Finset.mem_insert_self _ _

/-- If `σ n ≠ 1`, then `greedyElem J σ n` enters `greedyB J σ n`. -/
theorem greedyElem_mem_greedyB_succ {J : Set ℕ+ → Set ℕ+} (σ : ℕ+ → Fin 2) {n : ℕ+}
    (h0 : σ n ≠ 1) : greedyElem J σ n ∈ greedyB J σ (n : ℕ) := by
  have hn : n.natPred + 1 = (n : ℕ) := PNat.natPred_add_one n
  rw [← hn, greedyB_succ, PNat.succPNat_natPred, ite_eq_right h0]
  exact Finset.mem_insert_self _ _

/-- At every stage `n`, `greedyA J σ n` and `greedyB J σ n` are disjoint. -/
theorem greedyA_disjoint_greedyB {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    (σ : ℕ+ → Fin 2) (n : ℕ) : Disjoint (greedyA J σ n) (greedyB J σ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [greedyA_succ, greedyB_succ]
    split_ifs
    · rw [Finset.disjoint_insert_left]
      exact ⟨fun h ↦ greedyElem_notMem_greedyB hcoinf σ n.succPNat
        (by simpa [Nat.natPred_succPNat] using h), ih⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨fun h ↦ greedyElem_notMem_greedyA hcoinf σ n.succPNat
        (by simpa [Nat.natPred_succPNat] using h), ih⟩

/-- Under monotonicity and co-infiniteness, the greedy choices `a_1 < a_2 < ⋯` are strictly
increasing. -/
theorem strictMono_greedyElem {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) (σ : ℕ+ → Fin 2) : StrictMono (greedyElem J σ) := by
  have hstep : ∀ n : ℕ, greedyElem J σ n.succPNat < greedyElem J σ (n + 1).succPNat := by
    intro n
    have hmem : greedyElem J σ n.succPNat ∈
        (greedyA J σ (n + 1) : Set ℕ+) ∪ (greedyB J σ (n + 1) : Set ℕ+) := by
      by_cases h1 : σ n.succPNat = 1
      · left; exact greedyElem_mem_greedyA_succ σ h1
      · right; exact greedyElem_mem_greedyB_succ σ h1
    have hnot : greedyElem J σ (n + 1).succPNat ∉
        (greedyA J σ (n + 1) : Set ℕ+) ∪ (greedyB J σ (n + 1) : Set ℕ+) := by
      intro hm
      rcases hm with hm | hm
      · exact greedyElem_notMem_greedyA hcoinf σ (n + 1).succPNat
          (by simpa [Nat.natPred_succPNat] using hm)
      · exact greedyElem_notMem_greedyB hcoinf σ (n + 1).succPNat
          (by simpa [Nat.natPred_succPNat] using hm)
    have hne : greedyElem J σ n.succPNat ≠ greedyElem J σ (n + 1).succPNat :=
      fun heq ↦ hnot (heq ▸ hmem)
    refine lt_of_le_of_ne ?_ hne
    by_contra! hlt
    have hlt' : greedyElem J σ (n + 1).succPNat <
        greedyNext J (greedyA J σ n) (greedyB J σ n) := by
      simpa [greedyElem_def, Nat.natPred_succPNat] using hlt
    have hcov := lt_greedyNext_mem hcoinf hlt'
    have hnot_next := greedyNext_notMem hcoinf (greedyA J σ (n + 1)) (greedyB J σ (n + 1))
    have hAsub : (greedyA J σ n : Set ℕ+) ⊆ greedyA J σ (n + 1) :=
      greedyA_mono J σ (Nat.le_succ n)
    have hBsub : (greedyB J σ n : Set ℕ+) ⊆ greedyB J σ (n + 1) :=
      greedyB_mono J σ (Nat.le_succ n)
    apply hnot_next
    rcases hcov with (hA | hJ) | hB
    · exact Or.inl (Or.inl (hAsub hA))
    · exact Or.inl (Or.inr (hmono hAsub hJ))
    · exact Or.inr (hBsub hB)
  intro m n hmn
  have hk : m.natPred < n.natPred := PNat.natPred_lt_natPred.mpr hmn
  have hnat : ∀ a b : ℕ, a < b → greedyElem J σ a.succPNat < greedyElem J σ b.succPNat := by
    intro a b hab
    induction b with
    | zero => exact (Nat.not_lt_zero _ hab).elim
    | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
      · exact (ih hlt).trans (hstep b)
      · exact hstep a
  simpa [PNat.succPNat_natPred] using hnat m.natPred n.natPred hk

/-- Under monotonicity and co-infiniteness, the `n`-th greedy element satisfies
`n ≤ greedyElem J σ n`. -/
theorem le_greedyElem {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) (σ : ℕ+ → Fin 2) (n : ℕ+) : n ≤ greedyElem J σ n := by
  have hstrict : StrictMono (fun k : ℕ ↦ (greedyElem J σ k.succPNat : ℕ)) := fun a b hab ↦
    Subtype.coe_lt_coe.mpr (strictMono_greedyElem hmono hcoinf σ
      (Nat.succPNat_lt_succPNat.mpr hab))
  have hpos : ∀ k : ℕ, k + 1 ≤ (greedyElem J σ k.succPNat : ℕ) := by
    intro k
    induction k with
    | zero => exact (greedyElem J σ 1).2
    | succ k ih =>
      have hlt : (greedyElem J σ k.succPNat : ℕ) < (greedyElem J σ (k + 1).succPNat : ℕ) :=
        hstrict (Nat.lt_succ_self k)
      omega
  have := hpos n.natPred
  rw [PNat.succPNat_natPred] at this
  have hn : n.natPred + 1 = (n : ℕ) := PNat.natPred_add_one n
  rwa [hn] at this

/-- Membership characterization for `Papers.arxiv_2306_10895.greedyA`. -/
theorem mem_greedyA_iff {J : Set ℕ+ → Set ℕ+} (σ : ℕ+ → Fin 2) {n : ℕ} {x : ℕ+} :
    x ∈ greedyA J σ n ↔ ∃ k : ℕ+, (k : ℕ) ≤ n ∧ greedyElem J σ k = x ∧ σ k = 1 := by
  induction n with
  | zero =>
    simp only [greedyA_zero, Finset.notMem_empty, false_iff, not_exists, not_and]
    intro k hk
    have hpos : 1 ≤ (k : ℕ) := k.2
    omega
  | succ n ih =>
    rw [greedyA_succ]
    split_ifs with h1
    · rw [Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨k, hkn, hkx, hk1⟩)
        · exact ⟨n.succPNat, by simp, rfl, h1⟩
        · exact ⟨k, Nat.le_succ_of_le hkn, hkx, hk1⟩
      · rintro ⟨k, hkn, hkx, hk1⟩
        rcases Nat.lt_or_eq_of_le hkn with hlt | heq
        · exact Or.inr ⟨k, Nat.lt_succ_iff.mp hlt, hkx, hk1⟩
        · left
          have hkeq : k = n.succPNat := PNat.coe_injective (by simpa using heq)
          rw [← hkx, hkeq]
    · rw [ih]
      constructor
      · rintro ⟨k, hkn, hkx, hk1⟩
        exact ⟨k, Nat.le_succ_of_le hkn, hkx, hk1⟩
      · rintro ⟨k, hkn, hkx, hk1⟩
        rcases Nat.lt_or_eq_of_le hkn with hlt | heq
        · exact ⟨k, Nat.lt_succ_iff.mp hlt, hkx, hk1⟩
        · have hkeq : k = n.succPNat := PNat.coe_injective (by simpa using heq)
          exact absurd (hkeq ▸ hk1) h1

/-- Membership characterization for `Papers.arxiv_2306_10895.greedyB`. -/
theorem mem_greedyB_iff {J : Set ℕ+ → Set ℕ+} (σ : ℕ+ → Fin 2) {n : ℕ} {x : ℕ+} :
    x ∈ greedyB J σ n ↔ ∃ k : ℕ+, (k : ℕ) ≤ n ∧ greedyElem J σ k = x ∧ σ k ≠ 1 := by
  induction n with
  | zero =>
    simp only [greedyB_zero, Finset.notMem_empty, false_iff, not_exists, not_and]
    intro k hk
    have hpos : 1 ≤ (k : ℕ) := k.2
    omega
  | succ n ih =>
    rw [greedyB_succ]
    split_ifs with h1
    · rw [ih]
      constructor
      · rintro ⟨k, hkn, hkx, hk0⟩
        exact ⟨k, Nat.le_succ_of_le hkn, hkx, hk0⟩
      · rintro ⟨k, hkn, hkx, hk0⟩
        rcases Nat.lt_or_eq_of_le hkn with hlt | heq
        · exact ⟨k, Nat.lt_succ_iff.mp hlt, hkx, hk0⟩
        · have hkeq : k = n.succPNat := PNat.coe_injective (by simpa using heq)
          exact absurd (hkeq ▸ h1) hk0
    · rw [Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨k, hkn, hkx, hk0⟩)
        · exact ⟨n.succPNat, by simp, rfl, h1⟩
        · exact ⟨k, Nat.le_succ_of_le hkn, hkx, hk0⟩
      · rintro ⟨k, hkn, hkx, hk0⟩
        rcases Nat.lt_or_eq_of_le hkn with hlt | heq
        · exact Or.inr ⟨k, Nat.lt_succ_iff.mp hlt, hkx, hk0⟩
        · left
          have hkeq : k = n.succPNat := PNat.coe_injective (by simpa using heq)
          rw [← hkx, hkeq]

/-- Membership characterization for `Papers.arxiv_2306_10895.greedyF`. -/
theorem mem_greedyF_iff {J : Set ℕ+ → Set ℕ+} (σ : ℕ+ → Fin 2) {x : ℕ+} :
    x ∈ greedyF J σ ↔ ∃ n : ℕ+, greedyElem J σ n = x ∧ σ n = 1 := by
  simp only [greedyF_def, Set.mem_iUnion, Finset.mem_coe, mem_greedyA_iff]
  constructor
  · rintro ⟨m, k, _, hkx, hk1⟩
    exact ⟨k, hkx, hk1⟩
  · rintro ⟨k, hkx, hk1⟩
    exact ⟨(k : ℕ), k, le_rfl, hkx, hk1⟩

/-- Membership characterization for `Papers.arxiv_2306_10895.greedyBSet`. -/
theorem mem_greedyBSet_iff {J : Set ℕ+ → Set ℕ+} (σ : ℕ+ → Fin 2) {x : ℕ+} :
    x ∈ greedyBSet J σ ↔ ∃ n : ℕ+, greedyElem J σ n = x ∧ σ n ≠ 1 := by
  simp only [greedyBSet_def, Set.mem_iUnion, Finset.mem_coe, mem_greedyB_iff]
  constructor
  · rintro ⟨m, k, _, hkx, hk0⟩
    exact ⟨k, hkx, hk0⟩
  · rintro ⟨k, hkx, hk0⟩
    exact ⟨(k : ℕ), k, le_rfl, hkx, hk0⟩

/-- The elements of `greedyF J σ` strictly below `greedyElem J σ n` coincide with
`greedyA J σ n.natPred`. -/
theorem greedyF_inter_Iio_greedyElem {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) (σ : ℕ+ → Fin 2) (n : ℕ+) :
    greedyF J σ ∩ Set.Iio (greedyElem J σ n) = (greedyA J σ n.natPred : Set ℕ+) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Iio, mem_greedyF_iff, Finset.mem_coe, mem_greedyA_iff]
  constructor
  · rintro ⟨⟨k, rfl, hk1⟩, hlt⟩
    have hkn : k < n := (strictMono_greedyElem hmono hcoinf σ).lt_iff_lt.mp hlt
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
    exact ⟨⟨k, rfl, hk1⟩, strictMono_greedyElem hmono hcoinf σ hkn⟩

/-- Under monotonicity and co-infiniteness on finite sets, `greedyF J σ` belongs to
`forbFamily J`. -/
theorem greedyF_mem_forbFamily {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) (σ : ℕ+ → Fin 2) : greedyF J σ ∈ forbFamily J := by
  rw [mem_forbFamily_iff]
  intro x hx
  rw [mem_greedyF_iff] at hx
  obtain ⟨n, rfl, _⟩ := hx
  rw [greedyF_inter_Iio_greedyElem hmono hcoinf]
  exact greedyElem_notMem_J hcoinf σ n

/-- Agreement of `σ` and `τ` up to `N` implies equality of `greedyPairs` through stage `N`. -/
theorem greedyPairs_prefix_eq {J : Set ℕ+ → Set ℕ+} {σ τ : ℕ+ → Fin 2} {N : ℕ}
    (hagree : ∀ k : ℕ+, (k : ℕ) ≤ N → σ k = τ k) :
    ∀ n ≤ N, greedyPairs J σ n = greedyPairs J τ n := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [greedyPairs_succ, greedyPairs_succ, ih (Nat.le_of_succ_le hn)]
    have hsn : σ n.succPNat = τ n.succPNat := hagree n.succPNat (by simpa using hn)
    rw [hsn]

/-- Under monotonicity and co-infiniteness, initial-segment agreement of `σ` and `τ` on
`Set.Iic N` implies agreement of `greedyF J σ` and `greedyF J τ` on `Set.Iic N`. -/
theorem greedyF_inter_Iic_eq_of_prefix {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) {σ τ : ℕ+ → Fin 2} {N : ℕ+}
    (hagree : ∀ k ≤ N, σ k = τ k) :
    greedyF J σ ∩ Set.Iic N = greedyF J τ ∩ Set.Iic N := by
  have hp : greedyPairs J σ (N : ℕ) = greedyPairs J τ (N : ℕ) :=
    greedyPairs_prefix_eq (fun k hk ↦ hagree k hk) (N : ℕ) le_rfl
  have hA : greedyA J σ (N : ℕ) = greedyA J τ (N : ℕ) := by
    simp only [greedyA_def, hp]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Iic, mem_greedyF_iff]
  refine and_congr_left fun hxN ↦ ?_
  constructor
  · rintro ⟨k, hkx, hk1⟩
    have hkN : k ≤ N := (le_greedyElem hmono hcoinf σ k).trans (hkx ▸ hxN)
    have hxm : x ∈ greedyA J σ (N : ℕ) := (mem_greedyA_iff σ).mpr ⟨k, hkN, hkx, hk1⟩
    rw [hA] at hxm
    obtain ⟨k', _, hk'x, hk'1⟩ := (mem_greedyA_iff τ).mp hxm
    exact ⟨k', hk'x, hk'1⟩
  · rintro ⟨k, hkx, hk1⟩
    have hkN : k ≤ N := (le_greedyElem hmono hcoinf τ k).trans (hkx ▸ hxN)
    have hxm : x ∈ greedyA J τ (N : ℕ) := (mem_greedyA_iff τ).mpr ⟨k, hkN, hkx, hk1⟩
    rw [← hA] at hxm
    obtain ⟨k', _, hk'x, hk'1⟩ := (mem_greedyA_iff σ).mp hxm
    exact ⟨k', hk'x, hk'1⟩

/-- `ℱ` is `1`-Lipschitz in `(ℕ+ → Fin 2, binRho) → (Set ℕ+, ρ)`. -/
theorem lipschitz_greedyF {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) (σ τ : ℕ+ → Fin 2) :
    rho (greedyF J σ) (greedyF J τ) ≤ binRho σ τ := by
  rcases eq_or_ne σ τ with rfl | hne
  · rw [rho_self, binRho_def, rho_self]
  have hne_set : charEquiv.symm σ ≠ charEquiv.symm τ := charEquiv.symm.injective.ne hne
  let N₀ := firstDiffPos (charEquiv.symm σ) (charEquiv.symm τ)
  rcases eq_or_ne N₀ 1 with h1 | hgt1
  · rw [binRho_def, rho_eq_half_pow hne_set]
    have hN1 : N₀.natPred = 0 := by simp [N₀, h1, PNat.natPred]
    rw [hN1, pow_zero, rho_eq_piNat_dist]
    exact PiNat.dist_le_one _ _
  · let N : ℕ+ := ⟨(N₀ : ℕ) - 1, by
      have hpos : 1 ≤ (N₀ : ℕ) := N₀.2
      have hne1 : (N₀ : ℕ) ≠ 1 := fun h ↦ hgt1 (PNat.coe_injective h)
      omega⟩
    have hNlt : N < N₀ := by
      change (N : ℕ) < (N₀ : ℕ)
      have hpos : 1 ≤ (N₀ : ℕ) := N₀.2
      have hne1 : (N₀ : ℕ) ≠ 1 := fun h ↦ hgt1 (PNat.coe_injective h)
      dsimp [N]
      omega
    have hagree : ∀ k ≤ N, σ k = τ k := by
      intro k hk
      have hmem := mem_iff_mem_of_lt_firstDiffPos (lt_of_le_of_lt hk hNlt)
      simp only [mem_charEquiv_symm_iff] at hmem
      have hvσ : (σ k).val = 0 ∨ (σ k).val = 1 := by omega
      have hvτ : (τ k).val = 0 ∨ (τ k).val = 1 := by omega
      rcases hvσ with h0 | h1 <;> rcases hvτ with h0' | h1'
      · exact Fin.ext (h0.trans h0'.symm)
      · have : σ k = 1 := hmem.mpr (Fin.ext h1')
        rw [this] at h0; simp at h0
      · have : τ k = 1 := hmem.mp (Fin.ext h1)
        rw [this] at h0'; simp at h0'
      · exact Fin.ext (h1.trans h1'.symm)
    have hF : greedyF J σ ∩ Set.Iic N = greedyF J τ ∩ Set.Iic N :=
      greedyF_inter_Iic_eq_of_prefix hmono hcoinf hagree
    have hle := (rho_le_inv_pow_iff_all N).mpr hF
    refine hle.trans_eq ?_
    rw [binRho_def, rho_eq_half_pow hne_set]
    have hpred : (N : ℕ) = (firstDiffPos (charEquiv.symm σ) (charEquiv.symm τ)).natPred := rfl
    rw [hpred]

/-- Continuity of `ℱ : (ℕ+ → Fin 2) → Set ℕ+`. -/
theorem continuous_greedyF {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) : Continuous (greedyF J) := by
  refine Metric.continuous_iff.mpr fun σ ε hε ↦ ⟨ε, hε, fun τ hτ ↦ ?_⟩
  rw [dist_eq_rho]
  rw [dist_binSeq_eq_binRho] at hτ
  exact lt_of_le_of_lt (lipschitz_greedyF hmono hcoinf τ σ) hτ

end Papers.arxiv_2306_10895
