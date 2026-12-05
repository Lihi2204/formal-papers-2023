module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Tsaban, "Selection principles and
   proofs from the Book", arXiv:2301.13158, https://arxiv.org/abs/2301.13158v1, DOI:
   https://doi.org/10.4153/S0008439523000905. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13158.MengerGame
public import Papers.arxiv_2301_13158.TransfiniteMengerGame
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Separation.Regular

/-!
# Non-Regular Counterexample for the Menger Game Characterization

Second-countable non-regular topological space `SplitCantorSpace` demonstrating why separation
hypotheses cannot be eliminated in Section 4 of Boaz Tsaban, *"Selection
principles and proofs from the Book"* (`arXiv:2301.13158`), where regularity (`RegularSpace X`) is
used to pass from relative compactness to compactness of closures
(`isRelativelyCompact_iff_isCompact_closure`).

## Main declarations

- `eventuallyFalseCantorSet`, `denseCantorWitness`: countable dense subset of eventually-false
  sequences in Cantor space $\{0, 1\}^{\mathbb{N}}$ and an enumeration of a dense sequence outside
  it.
- `SplitCantorSpace`: the second-countable non-regular topology on $\mathbb{N} \oplus
  \{0, 1\}^{\mathbb{N}}$.
- `secondCountableTopology_splitCantorSpace`, `bobWinningStrategyNat_splitCantorSpace`,
  `isRelativelyCompact_range_inl_splitCantorSpace`, `not_regularSpace_splitCantorSpace`:
  `SplitCantorSpace` is second countable, Bob has a winning strategy in
  $\mathsf{G}_{\mathrm{fin}}(\mathcal{O}, \mathcal{O})$, $\mathbb{N}$ is relatively compact, and
  yet `SplitCantorSpace` is not regular.
- `closure_range_inl_splitCantorSpace`, `not_isCompact_univ_splitCantorSpace`,
  `not_isCompact_closure_range_inl_splitCantorSpace`,
  `not_forall_isRelativelyCompact_iff_isCompact_closure`,
  `not_sigmaCompactSpace_splitCantorSpace`,
  `not_forall_secondCountable_bobWinningStrategy_sigmaCompactSpace`,
  `not_forall_relativelyCompact_union_compact_union`,
  `not_forall_topologicalWeight_bobWinningStrategyNat_compact_union`,
  `not_forall_topologicalWeight_bobWinningStrategyOrd_compact_union`:
  Case-1 counterexample disproofs showing that `RegularSpace X` cannot be omitted in Lemma 4.1,
  Theorem 4.3, Theorem 4.4, or Corollary 4.5, nor in the equivalence between relative compactness
  and compactness of closures.
-/

@[expose] public section

namespace Papers.arxiv_2301_13158

open Set Topology TopologicalSpace
open scoped Cardinal

/-! ### Counterexample for non-regularity (`SplitCantorSpace`) -/

section NonRegularCounterexample

/-- The countable dense subset of eventually-false sequences in Cantor space
$\{0, 1\}^{\mathbb{N}}$. -/
def eventuallyFalseCantorSet : Set (ℕ → Bool) :=
  {y : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, y n = false}

/-- The $k$-th dense witness sequence in Cantor space outside `eventuallyFalseCantorSet`,
matching the binary digits of $k$ up to index $k$ and equal to `true` thereafter. -/
def denseCantorWitness (k : ℕ) : ℕ → Bool :=
  fun m ↦ if m ≤ k then k.testBit m else true

private lemma denseCantorWitness_notMem (k : ℕ) :
    denseCantorWitness k ∉ eventuallyFalseCantorSet := by
  rintro ⟨N, hN⟩
  have h1 := hN (max N (k + 1)) (le_max_left _ _)
  have hgt : ¬ max N (k + 1) ≤ k := by omega
  simp [denseCantorWitness, hgt] at h1

private lemma eventuallyFalseCantorSet_countable : eventuallyFalseCantorSet.Countable := by
  refine (Set.countable_iUnion fun N : ℕ ↦ ?_).mono
    (fun _ ⟨N, hN⟩ ↦ mem_iUnion.mpr ⟨N, hN⟩ :
      eventuallyFalseCantorSet ⊆ ⋃ N : ℕ, {y : ℕ → Bool | ∀ n ≥ N, y n = false})
  have hinj : Function.Injective
      (fun (y : {y : ℕ → Bool | ∀ n ≥ N, y n = false}) (i : Fin N) ↦ y.1 i.1) :=
    fun y₁ y₂ heq ↦ Subtype.ext (funext fun n ↦ if hn : n < N then congrFun heq ⟨n, hn⟩
      else by rw [y₁.2 n (Nat.le_of_not_lt hn), y₂.2 n (Nat.le_of_not_lt hn)])
  exact hinj.countable

private lemma dense_range_denseCantorWitness : Dense (Set.range denseCantorWitness) := by
  rw [dense_iff_inter_open]; intro V hV ⟨y, hyV⟩
  rw [isOpen_pi_iff] at hV; obtain ⟨I, u, hu, hIsub⟩ := hV y hyV
  let N : ℕ := I.sup id + 1
  let k : ℕ := 2 ^ N + ∑ m ∈ Finset.range N, if y m then 2 ^ m else 0
  have hk_ge : N ≤ k := by have h := @Nat.lt_two_pow_self N; omega
  have hbit : ∀ (M : ℕ) (f : ℕ → Bool),
      (∑ i ∈ Finset.range M, if f i then 2 ^ i else 0) < 2 ^ M ∧
      ∀ j < M, (∑ i ∈ Finset.range M, if f i then 2 ^ i else 0).testBit j = f j := by
    intro M f; induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]; refine ⟨?_, fun j hj ↦ ?_⟩
      · have h1 := ih.1; have h2 : (if f M then 2 ^ M else 0) ≤ 2 ^ M := by split_ifs <;> simp
        rw [pow_succ']; omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjM | hj_eq
        · by_cases hfM : f M = true
          · simp only [hfM, ↓reduceIte]
            rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hjM, ih.2 j hjM]
          · simp only [hfM, Bool.false_eq_true, ↓reduceIte, add_zero, ih.2 j hjM]
        · rw [hj_eq]; by_cases hfM : f M = true
          · simp only [hfM, ↓reduceIte]; rw [Nat.add_comm, Nat.testBit_two_pow_add_eq]
            simp [Nat.testBit_lt_two_pow ih.1]
          · simp only [hfM, Bool.false_eq_true, ↓reduceIte, add_zero]
            exact Nat.testBit_lt_two_pow ih.1
  refine ⟨denseCantorWitness k, hIsub fun i hi ↦ ?_, ⟨k, rfl⟩⟩
  have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have htest : k.testBit i = y i := by
    dsimp only [k]; rw [Nat.testBit_two_pow_add_gt hiN, (hbit N y).2 i hiN]
  have heq_yi : denseCantorWitness k i = y i := by
    simp only [denseCantorWitness, le_trans (le_of_lt hiN) hk_ge, ↓reduceIte, htest]
  rw [heq_yi]; exact (hu i hi).2

/-- The **split Cantor space** $\mathbb{N} \oplus \{0, 1\}^{\mathbb{N}}$, equipped with the
non-regular second-countable topology in which the Cantor component carries the modification of
the product topology generated by the complement of `eventuallyFalseCantorSet`, and open
neighborhoods of `Sum.inr (denseCantorWitness n)` contain `Sum.inl n`. -/
def SplitCantorSpace : Type := ℕ ⊕ (ℕ → Bool)

private lemma mem_inr_splitCantor_iff {U : Set SplitCantorSpace} {y : ℕ → Bool} :
    (Sum.inr y : SplitCantorSpace) ∈ U ↔
      y ∈ {z : ℕ → Bool | (Sum.inr z : SplitCantorSpace) ∈ U} := Iff.rfl

instance instTopologicalSpaceSplitCantorSpace : TopologicalSpace SplitCantorSpace where
  IsOpen U :=
    (∀ n : ℕ, (Sum.inr (denseCantorWitness n) : SplitCantorSpace) ∈ U →
      (Sum.inl n : SplitCantorSpace) ∈ U) ∧
    ∃ V₁ V₂ : Set (ℕ → Bool), IsOpen V₁ ∧ IsOpen V₂ ∧
      {y : ℕ → Bool | (Sum.inr y : SplitCantorSpace) ∈ U} =
        V₁ ∪ (V₂ ∩ eventuallyFalseCantorSetᶜ)
  isOpen_univ := ⟨fun _ _ ↦ mem_univ _, ⟨Set.univ, ∅, isOpen_univ, isOpen_empty,
    Set.ext fun y ↦ by change (Sum.inr y : SplitCantorSpace) ∈ Set.univ ↔ _; simp⟩⟩
  isOpen_inter s t hs ht := by
    refine ⟨fun n hst ↦ ⟨hs.1 n hst.1, ht.1 n hst.2⟩, ?_⟩
    obtain ⟨V₁, V₂, hV₁, hV₂, hs_eq⟩ := hs.2; obtain ⟨W₁, W₂, hW₁, hW₂, ht_eq⟩ := ht.2
    refine ⟨V₁ ∩ W₁, (V₁ ∩ W₂) ∪ (V₂ ∩ W₁) ∪ (V₂ ∩ W₂),
      hV₁.inter hW₁, ((hV₁.inter hW₂).union (hV₂.inter hW₁)).union (hV₂.inter hW₂), ?_⟩
    have hpre : {y : ℕ → Bool | (Sum.inr y : SplitCantorSpace) ∈ s ∩ t} =
        {y | (Sum.inr y : SplitCantorSpace) ∈ s} ∩ {y | (Sum.inr y : SplitCantorSpace) ∈ t} := rfl
    rw [hpre, hs_eq, ht_eq]; ext y; simp only [mem_inter_iff, mem_union]; tauto
  isOpen_sUnion S hS := by
    refine ⟨fun n hU ↦ ?_, ?_⟩
    · obtain ⟨U, hUS, hnU⟩ := mem_sUnion.mp hU
      exact mem_sUnion.mpr ⟨U, hUS, (hS U hUS).1 n hnU⟩
    · choose V₁ V₂ hV₁ hV₂ hU_eq using fun U : S ↦ (hS U.1 U.2).2
      refine ⟨⋃ U : S, V₁ U, ⋃ U : S, V₂ U, isOpen_iUnion hV₁, isOpen_iUnion hV₂, ?_⟩
      ext y; change (Sum.inr y : SplitCantorSpace) ∈ ⋃₀ S ↔ _
      simp only [mem_union, mem_inter_iff, mem_iUnion]
      refine ⟨?_, ?_⟩
      · rintro ⟨U, hUS, hyU⟩
        rcases (hU_eq ⟨U, hUS⟩ ▸ hyU : y ∈ V₁ ⟨U, hUS⟩ ∪ (V₂ ⟨U, hUS⟩ ∩ eventuallyFalseCantorSetᶜ))
          with h1 | ⟨h2, hq⟩
        · exact Or.inl ⟨⟨U, hUS⟩, h1⟩
        · exact Or.inr ⟨⟨⟨U, hUS⟩, h2⟩, hq⟩
      · rintro (⟨U, h1⟩ | ⟨⟨U, h2⟩, hq⟩)
        · exact ⟨U.1, U.2, mem_inr_splitCantor_iff.mpr (hU_eq U ▸ Or.inl h1)⟩
        · exact ⟨U.1, U.2, mem_inr_splitCantor_iff.mpr (hU_eq U ▸ Or.inr ⟨h2, hq⟩)⟩

private def liftCantorOpen (V : Set (ℕ → Bool)) : Set SplitCantorSpace :=
  {x : SplitCantorSpace | ∃ n, x = Sum.inl n ∧ denseCantorWitness n ∈ V} ∪ Sum.inr '' V

private lemma isOpen_liftCantorOpen {V : Set (ℕ → Bool)} (hV : IsOpen V) :
    IsOpen (X := SplitCantorSpace) (liftCantorOpen V) := by
  refine ⟨fun n hn ↦ ?_, ⟨V, ∅, hV, isOpen_empty, Set.ext fun y ↦ ?_⟩⟩
  · rcases hn with ⟨_, hm, _⟩ | ⟨_, hz, heq⟩
    exacts [(by cases hm), by cases heq; exact Or.inl ⟨n, rfl, hz⟩]
  · change (Sum.inr y : SplitCantorSpace) ∈ liftCantorOpen V ↔ _
    refine ⟨?_, fun hy ↦ Or.inr ⟨y, hy.elim id (fun h ↦ h.1.elim), rfl⟩⟩
    rintro (⟨_, hm, _⟩ | ⟨_, hz, heq⟩)
    exacts [(by cases hm), by cases heq; exact Or.inl hz]

private def liftComplCantorOpen (V : Set (ℕ → Bool)) : Set SplitCantorSpace :=
  {x : SplitCantorSpace | ∃ n, x = Sum.inl n ∧ denseCantorWitness n ∈ V} ∪
    Sum.inr '' (V ∩ eventuallyFalseCantorSetᶜ)

private lemma isOpen_liftComplCantorOpen {V : Set (ℕ → Bool)} (hV : IsOpen V) :
    IsOpen (X := SplitCantorSpace) (liftComplCantorOpen V) := by
  refine ⟨fun n hn ↦ ?_, ⟨∅, V, isOpen_empty, hV, Set.ext fun y ↦ ?_⟩⟩
  · rcases hn with ⟨_, hm, _⟩ | ⟨_, ⟨hz, _⟩, heq⟩
    exacts [(by cases hm), by cases heq; exact Or.inl ⟨n, rfl, hz⟩]
  · change (Sum.inr y : SplitCantorSpace) ∈ liftComplCantorOpen V ↔ _
    refine ⟨?_, fun hy ↦ Or.inr ⟨y, hy.elim False.elim id, rfl⟩⟩
    rintro (⟨_, hm, _⟩ | ⟨_, hz, heq⟩)
    exacts [(by cases hm), by cases heq; exact Or.inr hz]

private lemma isOpen_range_inl_splitCantor :
    IsOpen (X := SplitCantorSpace) (Set.range (Sum.inl : ℕ → SplitCantorSpace)) :=
  And.intro (fun _ ⟨_, hm⟩ ↦ by cases hm)
    ⟨∅, ∅, isOpen_empty, isOpen_empty, Set.ext fun y ↦ by
      change (Sum.inr y : SplitCantorSpace) ∈ Set.range (Sum.inl : ℕ → SplitCantorSpace) ↔ _
      simp⟩

/-- `SplitCantorSpace` is second countable. -/
theorem secondCountableTopology_splitCantorSpace : SecondCountableTopology SplitCantorSpace := by
  obtain ⟨ℬ_C, hℬ_C_cnt, _, hℬ_C⟩ := exists_countable_basis (ℕ → Bool)
  let bSingle : ℕ → Set SplitCantorSpace := fun n ↦ {(Sum.inl n : SplitCantorSpace)}
  let ℬ : Set (Set SplitCantorSpace) :=
    Set.range bSingle ∪ (liftCantorOpen '' ℬ_C) ∪ (liftComplCantorOpen '' ℬ_C)
  have hℬ_cnt : ℬ.Countable :=
    ((countable_range bSingle).union (hℬ_C_cnt.image liftCantorOpen)).union
      (hℬ_C_cnt.image liftComplCantorOpen)
  have hℬ_basis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro B ((⟨n, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
      · exact And.intro (fun _ h ↦ by cases h)
          ⟨∅, ∅, isOpen_empty, isOpen_empty, Set.ext fun y ↦ by
            change (Sum.inr y : SplitCantorSpace) ∈ bSingle n ↔ _
            exact Iff.intro (fun h ↦ by cases h)
              (fun h ↦ h.elim (fun h1 ↦ h1.elim) (fun h2 ↦ h2.1.elim))⟩
      · exact isOpen_liftCantorOpen (hℬ_C.isOpen hV)
      · exact isOpen_liftComplCantorOpen (hℬ_C.isOpen hV)
    · intro x U hxU hU
      cases x with
      | inl n =>
        exact ⟨bSingle n, Or.inl (Or.inl ⟨n, rfl⟩), mem_singleton _, singleton_subset_iff.mpr hxU⟩
      | inr y =>
        obtain ⟨V₁, V₂, hV₁, hV₂, hU_eq⟩ := hU.2
        have hy_pre : y ∈ V₁ ∪ (V₂ ∩ eventuallyFalseCantorSetᶜ) := by rw [← hU_eq]; exact hxU
        rcases hy_pre with hy₁ | ⟨hy₂, hyq⟩
        · obtain ⟨V, hVℬ, hyV, hVV₁⟩ := hℬ_C.exists_subset_of_mem_open hy₁ hV₁
          refine ⟨liftCantorOpen V, Or.inl (Or.inr ⟨V, hVℬ, rfl⟩),
            Or.inr (mem_image_of_mem _ hyV), ?_⟩
          rintro z (⟨n, rfl, hnV⟩ | ⟨w, hwV, rfl⟩)
          · exact hU.1 n (mem_inr_splitCantor_iff.mpr (hU_eq ▸ Or.inl (hVV₁ hnV)))
          · exact mem_inr_splitCantor_iff.mpr (hU_eq ▸ Or.inl (hVV₁ hwV))
        · obtain ⟨V, hVℬ, hyV, hVV₂⟩ := hℬ_C.exists_subset_of_mem_open hy₂ hV₂
          refine ⟨liftComplCantorOpen V, Or.inr ⟨V, hVℬ, rfl⟩,
            Or.inr (mem_image_of_mem _ ⟨hyV, hyq⟩), ?_⟩
          rintro z (⟨n, rfl, hnV⟩ | ⟨w, ⟨hwV, hwq⟩, rfl⟩)
          · exact hU.1 n (mem_inr_splitCantor_iff.mpr
              (hU_eq ▸ Or.inr ⟨hVV₂ hnV, denseCantorWitness_notMem n⟩))
          · exact mem_inr_splitCantor_iff.mpr (hU_eq ▸ Or.inr ⟨hVV₂ hwV, hwq⟩)
  exact ⟨⟨ℬ, hℬ_cnt, hℬ_basis.eq_generateFrom⟩⟩

private lemma exists_finset_cover_cantorSplit {𝒰 : Set (Set SplitCantorSpace)}
    (hopen : ∀ U ∈ 𝒰, IsOpen (X := SplitCantorSpace) U) (hcov : ⋃₀ 𝒰 = Set.univ) :
    ∃ ℱ : Finset (Set SplitCantorSpace), (ℱ : Set (Set SplitCantorSpace)) ⊆ 𝒰 ∧
      ∀ y ∈ eventuallyFalseCantorSetᶜ,
        (Sum.inr y : SplitCantorSpace) ∈ ⋃₀ (ℱ : Set (Set SplitCantorSpace)) := by
  classical
  choose V₁ V₂ hV₁ hV₂ hU_eq using fun U : 𝒰 ↦ (hopen U.1 U.2).2
  have hcantor_cov : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ U : 𝒰, (V₁ U ∪ V₂ U) := fun y _ ↦ by
    obtain ⟨U, hU, hyU⟩ := mem_sUnion.mp (hcov ▸ mem_univ (Sum.inr y : SplitCantorSpace))
    have hy' : y ∈ V₁ ⟨U, hU⟩ ∪ (V₂ ⟨U, hU⟩ ∩ eventuallyFalseCantorSetᶜ) := by
      rw [← hU_eq ⟨U, hU⟩]; exact hyU
    exact mem_iUnion.mpr ⟨⟨U, hU⟩, hy'.imp_right fun h ↦ h.1⟩
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set (ℕ → Bool))).elim_finite_subcover
    (fun U : 𝒰 ↦ V₁ U ∪ V₂ U) (fun U ↦ (hV₁ U).union (hV₂ U)) hcantor_cov
  refine ⟨t.image Subtype.val, fun U hU ↦ ?_, fun y hyQ ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_image] at hU; obtain ⟨V, _, rfl⟩ := hU; exact V.2
  · obtain ⟨U, hUt, hyU⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    have hyU_in : (Sum.inr y : SplitCantorSpace) ∈ U.1 := mem_inr_splitCantor_iff.mpr
      (hU_eq U ▸ hyU.imp_right fun h ↦ ⟨h, hyQ⟩)
    exact mem_sUnion.mpr ⟨U.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hUt), hyU_in⟩

/-- In `SplitCantorSpace`, the discrete subset `Set.range Sum.inl` is relatively compact. -/
theorem isRelativelyCompact_range_inl_splitCantorSpace :
    IsRelativelyCompact (X := SplitCantorSpace) (Set.range (Sum.inl : ℕ → SplitCantorSpace)) := by
  rw [isRelativelyCompact_iff]
  intro 𝒰 hopen hcov
  obtain ⟨ℱ, hℱsub, hℱcov⟩ := exists_finset_cover_cantorSplit hopen hcov
  refine ⟨(ℱ : Set (Set SplitCantorSpace)), hℱsub, Finset.finite_toSet ℱ, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨U, hUℱ, hynU⟩ := mem_sUnion.mp (hℱcov _ (denseCantorWitness_notMem n))
  exact mem_sUnion.mpr ⟨U, hUℱ, (hopen U (hℱsub hUℱ)).1 n hynU⟩

private lemma exists_finset_roundZeroSplitCantor {𝒰 : Set (Set SplitCantorSpace)}
    (h𝒰 : 𝒰 ∈ properOpenCovers SplitCantorSpace) :
    ∃ ℱ : Finset (Set SplitCantorSpace), (ℱ : Set (Set SplitCantorSpace)) ⊆ 𝒰 ∧
      ∀ x : SplitCantorSpace, (∃ y ∈ eventuallyFalseCantorSet, x = Sum.inr y) ∨
        x ∈ ⋃₀ (ℱ : Set (Set SplitCantorSpace)) := by
  have h0 := mem_properOpenCovers_iff.mp h𝒰
  obtain ⟨ℱ, hℱsub, hℱcov⟩ := exists_finset_cover_cantorSplit h0.1 (isProperCover_iff.mp h0.2).1
  refine ⟨ℱ, hℱsub, fun x ↦ ?_⟩
  cases x with
  | inl n =>
    obtain ⟨U, hUℱ, hynU⟩ := mem_sUnion.mp (hℱcov _ (denseCantorWitness_notMem n))
    exact Or.inr (mem_sUnion.mpr ⟨U, hUℱ, (h0.1 U (hℱsub hUℱ)).1 n hynU⟩)
  | inr y =>
    by_cases hyQ : y ∈ eventuallyFalseCantorSet
    · exact Or.inl ⟨y, hyQ, rfl⟩
    · exact Or.inr (hℱcov y hyQ)

/-- Bob has a winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{O}, \mathcal{O})$ played on
`SplitCantorSpace`. -/
theorem bobWinningStrategyNat_splitCantorSpace :
    HasBobWinningStrategyNat (properOpenCovers SplitCantorSpace)
      (properOpenCovers SplitCantorSpace) := by
  classical
  have hQne : eventuallyFalseCantorSet.Nonempty := ⟨fun _ ↦ false, ⟨0, fun _ _ ↦ rfl⟩⟩
  have hQcnt : Countable eventuallyFalseCantorSet := eventuallyFalseCantorSet_countable.to_subtype
  have hQnonempty : Nonempty eventuallyFalseCantorSet := hQne.to_subtype
  obtain ⟨enumQ, henumQ⟩ := exists_surjective_nat eventuallyFalseCantorSet
  let σ : FinSelectionStrategyNat SplitCantorSpace := fun n u ↦ match n with
    | 0 => if h0 : u 0 ∈ properOpenCovers SplitCantorSpace then
        (exists_finset_roundZeroSplitCantor h0).choose else ∅
    | k + 1 => if hk : u (Fin.last (k + 1)) ∈ properOpenCovers SplitCantorSpace then
        let qk : SplitCantorSpace := Sum.inr (enumQ k).1
        {(mem_sUnion.mp
          ((isProperCover_iff.mp (mem_properOpenCovers_iff.mp hk).2).1 ▸ mem_univ qk)).choose}
      else ∅
  have hleg : IsLegalFinSelectionStrategyNat (properOpenCovers SplitCantorSpace) σ :=
    isLegalFinSelectionStrategyNat_iff.mpr fun n u hu ↦ by
      cases n with
      | zero =>
        dsimp only [σ]; simp only [hu 0, ↓reduceDIte]
        exact (exists_finset_roundZeroSplitCantor (hu 0)).choose_spec.1
      | succ k =>
        have hk := hu (Fin.last (k + 1))
        dsimp only [σ]; simp only [hk, ↓reduceDIte, Finset.coe_singleton, singleton_subset_iff]
        let qk : SplitCantorSpace := Sum.inr (enumQ k).1
        have hcovk : ⋃₀ u (Fin.last (k + 1)) = Set.univ :=
          (isProperCover_iff.mp (mem_properOpenCovers_iff.mp hk).2).1
        exact (mem_sUnion.mp (hcovk ▸ mem_univ qk)).choose_spec.1
  have hleg' := isLegalFinSelectionStrategyNat_iff.mp hleg
  refine hasBobWinningStrategyNat_iff.mpr ⟨σ, hleg, fun U hU ↦ mem_properOpenCovers_iff.mpr
    ⟨?_, isProperCover_iff.mpr ⟨?_, ?_⟩⟩⟩
  · intro W hW; obtain ⟨n, hWn⟩ := mem_iUnion.mp hW
    exact (mem_properOpenCovers_iff.mp (hU n)).1 W (hleg' n (fun i ↦ U i.1) (fun i ↦ hU i.1) hWn)
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    rcases (exists_finset_roundZeroSplitCantor (hU 0)).choose_spec.2 x with ⟨y, hyQ, rfl⟩ | hx0
    · obtain ⟨k, hk⟩ := henumQ ⟨y, hyQ⟩
      let qk : SplitCantorSpace := Sum.inr (enumQ k).1
      have hcov_k : ⋃₀ U (k + 1) = Set.univ :=
        (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hU (k + 1))).2).1
      let Uqk := (mem_sUnion.mp (hcov_k ▸ mem_univ qk)).choose
      have hUqk_mem : qk ∈ Uqk := (mem_sUnion.mp (hcov_k ▸ mem_univ qk)).choose_spec.2
      have hyUqk : (Sum.inr y : SplitCantorSpace) ∈ Uqk := by
        have heq_y : (enumQ k).1 = y := congrArg Subtype.val hk
        dsimp only [qk] at hUqk_mem; rwa [← heq_y]
      refine mem_sUnion.mpr ⟨Uqk, mem_iUnion.mpr ⟨k + 1, ?_⟩, hyUqk⟩
      dsimp only [σ]; split_ifs with hcond
      · exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
      · exact (hcond (hU (k + 1))).elim
    · obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp hx0
      refine mem_sUnion.mpr ⟨W, mem_iUnion.mpr ⟨0, ?_⟩, hxW⟩
      dsimp only [σ]; split_ifs with hcond
      · exact hW
      · exact (hcond (hU 0)).elim
  · intro huniv; obtain ⟨n, hWn⟩ := mem_iUnion.mp huniv
    exact (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hU n)).2).2
      (hleg' n (fun i ↦ U i.1) (fun i ↦ hU i.1) hWn)

/-- `SplitCantorSpace` is not a regular topological space: the closed singleton
`{Sum.inr (denseCantorWitness 0)}` does not contain `Sum.inl 0`, yet every open superset of it
contains `Sum.inr (denseCantorWitness 0)` and hence `Sum.inl 0`. -/
theorem not_regularSpace_splitCantorSpace : ¬ RegularSpace SplitCantorSpace := by
  intro hreg
  let C : Set SplitCantorSpace := {(Sum.inr (denseCantorWitness 0) : SplitCantorSpace)}
  have hC_closed : IsClosed (X := SplitCantorSpace) C := by
    rw [← isOpen_compl_iff]
    refine ⟨fun n hn ↦ ?_, ⟨({denseCantorWitness 0} : Set (ℕ → Bool))ᶜ, ∅,
      isOpen_compl_singleton, isOpen_empty, Set.ext fun y ↦ ?_⟩⟩
    · by_cases hn0 : n = 0
      · subst hn0; exact (hn (mem_singleton _)).elim
      · exact fun h ↦ by cases h
    · change (Sum.inr y : SplitCantorSpace) ∈ Cᶜ ↔
        y ∈ ({denseCantorWitness 0} : Set (ℕ → Bool))ᶜ ∪ (∅ ∩ eventuallyFalseCantorSetᶜ)
      exact ⟨fun hy ↦ Or.inl fun h ↦ hy (congrArg Sum.inr h),
        fun h heq ↦ h.elim (fun hy ↦ hy (by cases heq; rfl)) (fun h2 ↦ h2.1)⟩
  have hx0_notC : (Sum.inl 0 : SplitCantorSpace) ∉ C := fun h ↦ by cases h
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.disjoint_iff.mp (hreg.regular hC_closed hx0_notC)
  obtain ⟨V, hVopen, hCV, hVS⟩ := mem_nhdsSet_iff_exists.mp hS
  obtain ⟨U, hUT, hUopen, hx0U⟩ := mem_nhds_iff.mp hT
  have hx0S : (Sum.inl 0 : SplitCantorSpace) ∈ S :=
    hVS (hVopen.1 0 (hCV (mem_singleton _)))
  exact Set.disjoint_left.mp hST hx0S (hUT hx0U)

/-- In `SplitCantorSpace`, `Set.range Sum.inl` is dense, so its closure is `Set.univ`. -/
theorem closure_range_inl_splitCantorSpace :
    closure (Set.range (Sum.inl : ℕ → SplitCantorSpace) : Set SplitCantorSpace) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun U hU hxU ↦ ?_
  cases x with
  | inl n => exact ⟨Sum.inl n, hxU, n, rfl⟩
  | inr y =>
    obtain ⟨V₁, V₂, hV₁, hV₂, hU_eq⟩ := hU.2
    have hyV : y ∈ V₁ ∪ V₂ := by
      have hy_pre : y ∈ V₁ ∪ (V₂ ∩ eventuallyFalseCantorSetᶜ) := by
        rw [← hU_eq]; exact hxU
      exact hy_pre.imp_right fun h ↦ h.1
    obtain ⟨_, hwV, n, rfl⟩ :=
      dense_range_denseCantorWitness.inter_open_nonempty (V₁ ∪ V₂) (hV₁.union hV₂) ⟨y, hyV⟩
    have hwnotQ : denseCantorWitness n ∉ eventuallyFalseCantorSet := denseCantorWitness_notMem n
    have hmem_inr : (Sum.inr (denseCantorWitness n) : SplitCantorSpace) ∈ U :=
      mem_inr_splitCantor_iff.mpr (hU_eq ▸ hwV.imp_right fun hw₂ ↦ ⟨hw₂, hwnotQ⟩)
    exact ⟨Sum.inl n, hU.1 n hmem_inr, n, rfl⟩

private lemma exists_splitCantor_openCover_of_notMem {z : ℕ → Bool}
    (hz : z ∉ eventuallyFalseCantorSet) :
    ∃ U : ℕ → Set SplitCantorSpace, (∀ m, IsOpen (U m)) ∧ ⋃ m, U m = Set.univ ∧
      (∀ y ∈ eventuallyFalseCantorSet, (Sum.inr y : SplitCantorSpace) ∉ U 0) ∧
      ∀ (m : ℕ) (y : ℕ → Bool),
        (Sum.inr y : SplitCantorSpace) ∈ U (m + 1) → ∃ k ≤ m, y k ≠ z k := by
  let U : ℕ → Set SplitCantorSpace := fun m ↦ match m with
    | 0 => liftComplCantorOpen Set.univ
    | m + 1 => liftCantorOpen {y : ℕ → Bool | ∃ k ≤ m, y k ≠ z k}
  refine ⟨U, fun m ↦ ?_, eq_univ_iff_forall.mpr fun x ↦ ?_, fun y hyQ hmem ↦ ?_,
    fun m y hmem ↦ ?_⟩
  · cases m with
    | zero => exact isOpen_liftComplCantorOpen isOpen_univ
    | succ m =>
      refine isOpen_liftCantorOpen ?_
      have heq : {y : ℕ → Bool | ∃ k ≤ m, y k ≠ z k} =
          ⋃ k : ℕ, ⋃ (_ : k ≤ m), (fun y : ℕ → Bool ↦ y k) ⁻¹' {z k}ᶜ := by
        ext y
        simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_compl_iff, mem_singleton_iff,
          exists_prop, ne_eq]
      rw [heq]
      exact isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
        (isOpen_discrete _).preimage (continuous_apply k)
  · cases x with
    | inl n =>
      exact mem_iUnion.mpr ⟨0, Or.inl ⟨n, rfl, mem_univ _⟩⟩
    | inr y =>
      by_cases hyQ : y ∈ eventuallyFalseCantorSet
      · have hne : y ≠ z := fun heq ↦ hz (heq ▸ hyQ)
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
        exact mem_iUnion.mpr ⟨k + 1, Or.inr ⟨y, ⟨k, le_rfl, hk⟩, rfl⟩⟩
      · exact mem_iUnion.mpr ⟨0, Or.inr ⟨y, ⟨mem_univ y, hyQ⟩, rfl⟩⟩
  · rcases hmem with ⟨_, hm, _⟩ | ⟨_, ⟨_, hnotQ⟩, heq⟩
    · cases hm
    · cases heq; exact hnotQ hyQ
  · rcases hmem with ⟨_, hm, _⟩ | ⟨_, hy, heq⟩
    · cases hm
    · cases heq; exact hy

/-- `SplitCantorSpace` is not compact. -/
theorem not_isCompact_univ_splitCantorSpace :
    ¬ IsCompact (Set.univ : Set SplitCantorSpace) := by
  intro hcomp
  have hz : (fun _ : ℕ ↦ true) ∉ eventuallyFalseCantorSet := by
    rintro ⟨N, hN⟩; exact Bool.noConfusion (hN N le_rfl)
  obtain ⟨U, hUopen, hUcov, hU0, hUsucc⟩ := exists_splitCantor_openCover_of_notMem hz
  obtain ⟨t, ht⟩ := (isCompact_iff_finite_subcover.mp hcomp) U hUopen hUcov.ge
  let N : ℕ := t.sup id
  let y₀ : ℕ → Bool := fun k ↦ decide (k ≤ N)
  have hy₀Q : y₀ ∈ eventuallyFalseCantorSet :=
    ⟨N + 1, fun k hk ↦ decide_eq_false (by omega)⟩
  obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp (ht (mem_univ (Sum.inr y₀)))
  cases m with
  | zero => exact hU0 y₀ hy₀Q hym
  | succ r =>
    obtain ⟨k, hkr, hne⟩ := hUsucc r y₀ hym
    have hle : r + 1 ≤ N := Finset.le_sup (f := id) hm
    have htrue : y₀ k = true := decide_eq_true (by omega)
    exact hne htrue

/-- In `SplitCantorSpace`, the closure of `Set.range Sum.inl` is not compact. -/
theorem not_isCompact_closure_range_inl_splitCantorSpace :
    ¬ IsCompact (closure (Set.range (Sum.inl : ℕ → SplitCantorSpace) : Set SplitCantorSpace)) := by
  rw [closure_range_inl_splitCantorSpace]
  exact not_isCompact_univ_splitCantorSpace

/-- Without `RegularSpace X`, relative compactness of `K` does not imply compactness of
`closure K`. -/
theorem not_forall_isRelativelyCompact_iff_isCompact_closure :
    ¬ ∀ (X : Type) [TopologicalSpace X] (K : Set X),
      IsRelativelyCompact K ↔ IsCompact (closure K) := by
  intro h
  exact not_isCompact_closure_range_inl_splitCantorSpace
    ((h SplitCantorSpace (Set.range (Sum.inl : ℕ → SplitCantorSpace))).mp
      isRelativelyCompact_range_inl_splitCantorSpace)

/-- `SplitCantorSpace` is not $\sigma$-compact. -/
theorem not_sigmaCompactSpace_splitCantorSpace : ¬ SigmaCompactSpace SplitCantorSpace := by
  intro hsigma
  obtain ⟨K, hKcomp, hKcov⟩ := SigmaCompactSpace_iff_exists_compact_covering.mp hsigma
  let C : ℕ → Set (ℕ → Bool) := fun n ↦ {y : ℕ → Bool | (Sum.inr y : SplitCantorSpace) ∈ K n}
  have hclosed_inr :
      IsClosed (X := SplitCantorSpace) (Set.range (Sum.inr : (ℕ → Bool) → SplitCantorSpace)) := by
    rw [← isOpen_compl_iff]
    have heq : (Set.range (Sum.inr : (ℕ → Bool) → SplitCantorSpace) : Set SplitCantorSpace)ᶜ =
        Set.range (Sum.inl : ℕ → SplitCantorSpace) := by
      ext x; cases x with
      | inl n => exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ⟨_, h⟩ ↦ by cases h⟩
      | inr y => exact ⟨fun h ↦ (h ⟨y, rfl⟩).elim, fun ⟨_, h⟩ ↦ by cases h⟩
    rw [heq]; exact isOpen_range_inl_splitCantor
  have hCclosed : ∀ n, IsClosed (C n) := fun n ↦ by
    refine IsCompact.isClosed (isCompact_iff_finite_subcover.mpr fun {ι} V hVopen hVcov ↦ ?_)
    have hK_inr : IsCompact (K n ∩ Set.range (Sum.inr : (ℕ → Bool) → SplitCantorSpace)) :=
      (hKcomp n).inter_right hclosed_inr
    have hcov_inr : K n ∩ Set.range (Sum.inr : (ℕ → Bool) → SplitCantorSpace) ⊆
        ⋃ i : ι, liftCantorOpen (V i) := by
      rintro x ⟨hxK, y, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov hxK)
      exact mem_iUnion.mpr ⟨i, Or.inr ⟨y, hi, rfl⟩⟩
    obtain ⟨t, ht⟩ := hK_inr.elim_finite_subcover (fun i ↦ liftCantorOpen (V i))
      (fun i ↦ isOpen_liftCantorOpen (hVopen i)) hcov_inr
    refine ⟨t, fun y hyC ↦ ?_⟩
    obtain ⟨i, hit, hyi⟩ := mem_iUnion₂.mp (ht ⟨hyC, y, rfl⟩)
    rcases hyi with ⟨_, hm, _⟩ | ⟨_, hw, heq⟩
    · cases hm
    · cases heq; exact mem_iUnion₂.mpr ⟨i, hit, hw⟩
  have hCcov : ⋃ n, C n = Set.univ := eq_univ_iff_forall.mpr fun y ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hKcov ▸ mem_univ (Sum.inr y : SplitCantorSpace))
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, w₀, hw₀⟩ := nonempty_interior_of_iUnion_of_closed hCclosed hCcov
  obtain ⟨I, u, hu, hIsub⟩ := (isOpen_pi_iff.mp isOpen_interior) w₀ hw₀
  let M₀ : ℕ := I.sup id
  let z : ℕ → Bool := fun k ↦ if k ≤ M₀ then w₀ k else true
  have hz : z ∉ eventuallyFalseCantorSet := by
    rintro ⟨N, hN⟩
    have hgt : ¬ max N (M₀ + 1) ≤ M₀ := by omega
    have h1 := hN (max N (M₀ + 1)) (le_max_left _ _)
    simp only [z, hgt, ↓reduceIte] at h1
    exact Bool.noConfusion h1
  obtain ⟨U, hUopen, hUcov, hU0, hUsucc⟩ := exists_splitCantor_openCover_of_notMem hz
  obtain ⟨t, ht⟩ := (hKcomp n).elim_finite_subcover U hUopen ((subset_univ (K n)).trans hUcov.ge)
  let N : ℕ := max M₀ (t.sup id)
  let y₀ : ℕ → Bool := fun k ↦ if k ≤ N then z k else false
  have hy₀C : y₀ ∈ C n := by
    refine interior_subset (hIsub fun i hi ↦ ?_)
    have hiM₀ : i ≤ M₀ := Finset.le_sup (f := id) hi
    have hiN : i ≤ N := le_trans hiM₀ (le_max_left _ _)
    simp only [y₀, z, hiN, hiM₀, ↓reduceIte]
    exact (hu i hi).2
  have hy₀Q : y₀ ∈ eventuallyFalseCantorSet := ⟨N + 1, fun k hk ↦ by
    have hgt : ¬ k ≤ N := by omega
    simp only [y₀, hgt, ↓reduceIte]⟩
  obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp (ht hy₀C)
  cases m with
  | zero => exact hU0 y₀ hy₀Q hym
  | succ r =>
    obtain ⟨k, hkr, hne⟩ := hUsucc r y₀ hym
    have hrN : r + 1 ≤ N := le_trans (Finset.le_sup (f := id) hm) (le_max_right _ _)
    have hkN : k ≤ N := by omega
    simp only [y₀, hkN, ↓reduceIte] at hne
    exact hne rfl

/-- Theorem 4.3 fails without `RegularSpace X`: `SplitCantorSpace` is
second countable and Bob has a winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{O},
\mathcal{O})$, yet `SplitCantorSpace` is not $\sigma$-compact. -/
theorem not_forall_secondCountable_bobWinningStrategy_sigmaCompactSpace :
    ¬ ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X],
      HasBobWinningStrategyNat (properOpenCovers X) (properOpenCovers X) →
        SigmaCompactSpace X := by
  intro h
  exact not_sigmaCompactSpace_splitCantorSpace
    (@h SplitCantorSpace _ secondCountableTopology_splitCantorSpace
      bobWinningStrategyNat_splitCantorSpace)

/-- Lemma 4.1 at $\kappa = \aleph_0$ fails without `RegularSpace X`:
`SplitCantorSpace` is a countable union of relatively compact sets, yet is not $\sigma$-compact. -/
theorem not_forall_relativelyCompact_union_compact_union :
    ¬ ∀ (X : Type) [TopologicalSpace X] (K : ℕ → Set X),
      (∀ n, IsRelativelyCompact (K n)) → ⋃ n, K n = Set.univ → SigmaCompactSpace X := by
  intro h
  obtain ⟨K, hK, hcov⟩ :=
    @exists_countable_isRelativelyCompact_iUnion_of_bobWinningStrategy
      SplitCantorSpace _ secondCountableTopology_splitCantorSpace
      bobWinningStrategyNat_splitCantorSpace
  exact not_sigmaCompactSpace_splitCantorSpace (h SplitCantorSpace K hK hcov)

/-- Corollary 4.5 fails without `RegularSpace X`: `SplitCantorSpace` has
topological weight at most $\aleph_0$ and Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}, \mathcal{O})$, yet it is not a union of at most
`topologicalWeight SplitCantorSpace` compact sets. -/
theorem not_forall_topologicalWeight_bobWinningStrategyNat_compact_union :
    ¬ ∀ (X : Type) [TopologicalSpace X],
      HasBobWinningStrategyNat (properOpenCovers X) (properOpenCovers X) →
        ∃ (ι : Type) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
          (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  intro h
  obtain ⟨ℬ, hℬcnt, _, hℬ⟩ :=
    @exists_countable_basis SplitCantorSpace _ secondCountableTopology_splitCantorSpace
  have hw_le : topologicalWeight SplitCantorSpace ≤ Cardinal.aleph0 :=
    (topologicalWeight_le_card_of_isTopologicalBasis hℬ).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hℬcnt)
  obtain ⟨ι, hcard, K, hKcomp, hKcov⟩ :=
    h SplitCantorSpace bobWinningStrategyNat_splitCantorSpace
  have hcnt : Countable ι := Cardinal.mk_le_aleph0_iff.mp (hcard.trans hw_le)
  rcases isEmpty_or_nonempty ι with _ | _
  · have hmem : (Sum.inl 0 : SplitCantorSpace) ∈ ⋃ i : ι, K i := hKcov ▸ mem_univ _
    obtain ⟨i, _⟩ := mem_iUnion.mp hmem
    exact isEmptyElim i
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have hcov' : ⋃ n, K (f n) = Set.univ := by
      rw [← hKcov]; ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨f n, hn⟩, fun ⟨i, hi⟩ ↦ let ⟨n, hn⟩ := hf i; ⟨n, hn ▸ hi⟩⟩
    exact not_sigmaCompactSpace_splitCantorSpace
      (SigmaCompactSpace_iff_exists_compact_covering.mpr
        ⟨fun n ↦ K (f n), fun n ↦ hKcomp (f n), hcov'⟩)

/-- Theorem 4.4 fails without `RegularSpace X`: `SplitCantorSpace` has
topological weight $\aleph_0$ and Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^{w(X)}(\mathcal{O}, \mathcal{O})$, yet it is not a union of at most
`topologicalWeight SplitCantorSpace` compact sets. -/
theorem not_forall_topologicalWeight_bobWinningStrategyOrd_compact_union :
    ¬ ∀ (X : Type) [TopologicalSpace X],
      HasBobWinningStrategyOrd (properOpenCovers X) (properOpenCovers X)
        (topologicalWeight X).ord →
        ∃ (ι : Type) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
          (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  classical
  intro h
  obtain ⟨ℬ, hℬcnt, _, hℬ⟩ :=
    @exists_countable_basis SplitCantorSpace _ secondCountableTopology_splitCantorSpace
  have hw_le : topologicalWeight SplitCantorSpace ≤ Cardinal.aleph0 :=
    (topologicalWeight_le_card_of_isTopologicalBasis hℬ).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hℬcnt)
  have hw_ge : Cardinal.aleph0 ≤ topologicalWeight SplitCantorSpace := by
    by_contra! hw_lt
    obtain ⟨ℬ₀, hℬ₀, hℬ₀card⟩ :=
      exists_isTopologicalBasis_card_eq_topologicalWeight SplitCantorSpace
    have hℬ₀fin : ℬ₀.Finite :=
      Cardinal.lt_aleph0_iff_set_finite.mp (hℬ₀card.trans_lt hw_lt)
    refine not_isCompact_univ_splitCantorSpace
      (isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUc ↦ ?_)
    let S : Set (Set SplitCantorSpace) := {B ∈ ℬ₀ | ∃ i : ι, B ⊆ U i}
    have hSfin : S.Finite := hℬ₀fin.subset fun _ hB ↦ hB.1
    let f : S → ι := fun B ↦ B.2.2.choose
    have hfin : (Set.range f).Finite := @Set.finite_range _ _ f hSfin.to_subtype
    refine ⟨hfin.toFinset, fun x _ ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUc (mem_univ x))
    obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬ₀.exists_subset_of_mem_open hi (hUo i)
    let B' : S := ⟨B, hBℬ, i, hBU⟩
    refine mem_iUnion₂.mpr ⟨f B', hfin.mem_toFinset.mpr ⟨B', rfl⟩, B'.2.2.choose_spec hxB⟩
  have hw_eq : topologicalWeight SplitCantorSpace = Cardinal.aleph0.{0} :=
    le_antisymm hw_le hw_ge
  have hord : HasBobWinningStrategyOrd (properOpenCovers SplitCantorSpace)
      (properOpenCovers SplitCantorSpace) (topologicalWeight SplitCantorSpace).ord := by
    rw [hw_eq, Cardinal.ord_aleph0]
    exact hasBobWinningStrategyOrd_omega0_iff_nat.mpr bobWinningStrategyNat_splitCantorSpace
  obtain ⟨ι, hcard, K, hKcomp, hKcov⟩ := h SplitCantorSpace hord
  have hcnt : Countable ι := Cardinal.mk_le_aleph0_iff.mp (hcard.trans hw_le)
  rcases isEmpty_or_nonempty ι with _ | _
  · have hmem : (Sum.inl 0 : SplitCantorSpace) ∈ ⋃ i : ι, K i := hKcov ▸ mem_univ _
    obtain ⟨i, _⟩ := mem_iUnion.mp hmem
    exact isEmptyElim i
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have hcov' : ⋃ n, K (f n) = Set.univ := by
      rw [← hKcov]; ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨f n, hn⟩, fun ⟨i, hi⟩ ↦ let ⟨n, hn⟩ := hf i; ⟨n, hn ▸ hi⟩⟩
    exact not_sigmaCompactSpace_splitCantorSpace
      (SigmaCompactSpace_iff_exists_compact_covering.mpr
        ⟨fun n ↦ K (f n), fun n ↦ hKcomp (f n), hcov'⟩)

end NonRegularCounterexample

end Papers.arxiv_2301_13158
