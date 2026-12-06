module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Minimal Posets with
   Prescribed Maximal Chain Cardinalities", arXiv:2305.17541, https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17541.ChainEdgeLabels

import TauCeti.Order.Chain

/-!
# Chain `(i, j)` Labels and Injective Endpoint Encoding

This module formalizes the canonical `(i, j)` chain labeling and injective endpoint encoding
from Section 6 (The Upper Bound) of Todd Bichoupan, *"Minimal Posets with Prescribed Maximal
Chain Cardinalities"* (`arXiv:2305.17541v1`):

1. **Canonical chain labels and uniqueness (`chainLabel`)**:
   for a spine `M ∈ maximalChains P` enumerated by `t : Fin m ↪o P` with `m = S.sup`, when `S` has
   no duplicate entries (`S.Nodup`) and satisfies the sparsity inequality, and
   `Fintype.card P ≤ S.sup + S.card - 2`,
   `chainLabel M t C := (chainOutIndex M t C, chainInIndex M t C)` is injective on
   `(maximalChains P).erase M` (`chainLabel_injOn_erase`).
2. **Minimal/maximal label sets (`outMinLabels`, `inMaxLabels`) and endpoint injection**:
   mapping minimal-in-edge labels `L_O` via least `C \ M` elements and maximal-out-edge labels
   `L_I` via greatest `C \ M` elements defines an injection `L_O ∪ L_I → Finset.univ \ M`
   handling all four sentinel boundary cases, yielding `combined_label_card_le`.

## Main declarations

- `Papers.«arxiv-2305.17541».chainLabel`,
  `Papers.«arxiv-2305.17541».chainLabel_def`,
  `Papers.«arxiv-2305.17541».chainLabel_fst`,
  `Papers.«arxiv-2305.17541».chainLabel_snd`,
  `Papers.«arxiv-2305.17541».chainLabel_injOn_erase`
- `Papers.«arxiv-2305.17541».nonSpineLabels`,
  `Papers.«arxiv-2305.17541».outMinLabels`,
  `Papers.«arxiv-2305.17541».inMaxLabels`,
  `Papers.«arxiv-2305.17541».combined_label_card_le`

## Source correspondence

- `arXiv:2305.17541v1`, Section 6 (The Upper Bound), proof of Theorem 3:
  injectivity of chain labels `(i, j)` and injective endpoint map `L_O ∪ L_I → X`.
-/

public section

open Finset Function

namespace Papers.arxiv_2305_17541

/-! ### Chain `(i, j)` Labels and Uniqueness -/

section ChainLabels

/-- The canonical `(outIdx, inIdx)` label of a maximal chain `C` relative to a spine `M`
enumerated by `t : Fin m ↪o P`. -/
@[nolint defsWithUnderscore]
noncomputable def chainLabel {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) : ℕ × ℕ :=
  (chainOutIndex M t C, chainInIndex M t C)

/-- Definitional unfolding of `chainLabel`. -/
lemma chainLabel_def {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) :
    chainLabel M t C = (chainOutIndex M t C, chainInIndex M t C) := by
  rfl

/-- First coordinate of `chainLabel M t C`. -/
@[simp]
theorem chainLabel_fst {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) :
    (chainLabel M t C).1 = chainOutIndex M t C := by
  rw [chainLabel_def]

/-- Second coordinate of `chainLabel M t C`. -/
@[simp]
theorem chainLabel_snd {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) :
    (chainLabel M t C).2 = chainInIndex M t C := by
  rw [chainLabel_def]

/-- When `maxChainCardMultiset P` has no duplicates, distinct maximal chains of `P` have distinct
cardinalities. -/
theorem card_ne_of_nodup_maximalChains {P : Type*} [PartialOrder P] [Fintype P]
    (hNodup : (maxChainCardMultiset P).Nodup) {C₁ C₂ : Finset P}
    (hC₁ : C₁ ∈ maximalChains P) (hC₂ : C₂ ∈ maximalChains P) (hne : C₁ ≠ C₂) :
    C₁.card ≠ C₂.card := by
  classical
  intro hcard
  have hle1 : Multiset.count C₁.card (maxChainCardMultiset P) ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp hNodup C₁.card
  rw [count_maxChainCardMultiset] at hle1
  have hsub : ({C₁, C₂} : Finset (Finset P)) ⊆ {C ∈ maximalChains P | C.card = C₁.card} := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hC ⊢
    rcases hC with rfl | rfl <;> [exact ⟨hC₁, rfl⟩; exact ⟨hC₂, hcard.symm⟩]
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h2
  omega

private theorem chainLabel_injOn_aux {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M C₁ C₂ : Finset P} (hM : M ∈ maximalChains P) (hMcard : M.card = m)
    (hm : m = (maxChainCardMultiset P).sup)
    (hNodup : (maxChainCardMultiset P).Nodup)
    (hSparse : ∀ a ∈ maxChainCardMultiset P, ∀ b ∈ maxChainCardMultiset P,
      ∀ c ∈ maxChainCardMultiset P, a < b → b < c →
        (maxChainCardMultiset P).sup - a ≥
          ((maxChainCardMultiset P).sup - b) + ((maxChainCardMultiset P).sup - c) +
            (maxChainCardMultiset P).card - 3)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hXcard : (Finset.univ \ M).card ≤ (maxChainCardMultiset P).card - 2)
    (hC₁ : C₁ ∈ maximalChains P) (hC₁M : C₁ ≠ M)
    (hC₂ : C₂ ∈ maximalChains P) (hC₂M : C₂ ≠ M)
    (hcard_lt : C₁.card < C₂.card)
    (hlab : chainLabel M t C₁ = chainLabel M t C₂) : False := by
  have hout : chainOutIndex M t C₁ = chainOutIndex M t C₂ := by
    simpa only [chainLabel_fst] using congrArg Prod.fst hlab
  have hin : chainInIndex M t C₁ = chainInIndex M t C₂ := by
    simpa only [chainLabel_snd] using congrArg Prod.snd hlab
  have hC₂_lt_m : C₂.card < m := lt_of_le_of_ne
    (hm ▸ Multiset.le_sup (mem_maxChainCardMultiset_iff.mpr ⟨C₂, hC₂, rfl⟩))
    (hMcard ▸ card_ne_of_nodup_maximalChains hNodup hC₂ hM hC₂M)
  have hsp := hSparse C₁.card (mem_maxChainCardMultiset_iff.mpr ⟨C₁, hC₁, rfl⟩)
    C₂.card (mem_maxChainCardMultiset_iff.mpr ⟨C₂, hC₂, rfl⟩)
    m (hm ▸ sup_mem_of_ne_zero maxChainCardMultiset_ne_zero) hcard_lt hC₂_lt_m
  rw [← hm] at hsp
  have hinter_eq : C₁ ∩ M = C₂ ∩ M := by
    rw [inter_maximalChain_eq_filter hM hNoSplit ht hC₁ hC₁M,
      inter_maximalChain_eq_filter hM hNoSplit ht hC₂ hC₂M, hout, hin]
  have hinter_card : (C₁ ∩ M).card = (C₂ ∩ M).card := congrArg Finset.card hinter_eq
  have hc1 := Finset.card_inter_add_card_sdiff C₁ M
  have hc2 := Finset.card_inter_add_card_sdiff C₂ M
  have hne1 : 1 ≤ (C₁ \ M).card :=
    Finset.card_pos.mpr (sdiff_nonempty_of_ne_maximalChains hM hC₁ hC₁M)
  have hle1 : (C₁ \ M).card ≤ (Finset.univ \ M).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  have hsub2 : C₂ \ M ⊆ Finset.univ \ M :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
  have hle2 : (C₂ \ M).card ≤ (Finset.univ \ M).card := Finset.card_le_card hsub2
  have hsdiff2_eq : C₂ \ M = Finset.univ \ M :=
    Finset.eq_of_subset_of_card_le hsub2 (by omega)
  have hC₁_sub_C₂ : C₁ ⊆ C₂ := by
    intro u hu
    by_cases huM : u ∈ M
    · exact (Finset.mem_inter.mp (hinter_eq ▸ Finset.mem_inter.mpr ⟨hu, huM⟩)).1
    · have huX : u ∈ Finset.univ \ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huM⟩
      exact (Finset.mem_sdiff.mp (hsdiff2_eq ▸ huX)).1
  have hC₁_eq_C₂ : C₁ = C₂ := Finset.coe_injective
    ((isMaxChain_of_mem_maximalChains hC₁).2 (isChain_of_mem_maximalChains hC₂)
      (Finset.coe_subset.mpr hC₁_sub_C₂))
  exact absurd (congrArg Finset.card hC₁_eq_C₂) hcard_lt.ne

/-- **Uniqueness of chain labels**: when `S` has no duplicates and satisfies the sparsity
condition, and `Fintype.card P ≤ S.sup + S.card - 2`, `chainLabel M t` is injective on
`(maximalChains P).erase M`. -/
theorem chainLabel_injOn_erase {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P) (hMcard : M.card = m)
    (hm : m = (maxChainCardMultiset P).sup)
    (hNodup : (maxChainCardMultiset P).Nodup)
    (hSparse : ∀ a ∈ maxChainCardMultiset P, ∀ b ∈ maxChainCardMultiset P,
      ∀ c ∈ maxChainCardMultiset P, a < b → b < c →
        (maxChainCardMultiset P).sup - a ≥
          ((maxChainCardMultiset P).sup - b) + ((maxChainCardMultiset P).sup - c) +
            (maxChainCardMultiset P).card - 3)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hXcard : (Finset.univ \ M).card ≤ (maxChainCardMultiset P).card - 2) :
    Set.InjOn (chainLabel M t) ((maximalChains P).erase M) := by
  intro C₁ hC₁ C₂ hC₂ hlab
  obtain ⟨hC₁M, hC₁mem⟩ := Finset.mem_erase.mp hC₁
  obtain ⟨hC₂M, hC₂mem⟩ := Finset.mem_erase.mp hC₂
  by_contra hne
  rcases lt_or_gt_of_ne (card_ne_of_nodup_maximalChains hNodup hC₁mem hC₂mem hne) with hlt | hgt
  · exact chainLabel_injOn_aux hM hMcard hm hNodup hSparse hNoSplit ht hXcard
      hC₁mem hC₁M hC₂mem hC₂M hlt hlab
  · exact chainLabel_injOn_aux hM hMcard hm hNodup hSparse hNoSplit ht hXcard
      hC₂mem hC₂M hC₁mem hC₁M hgt hlab.symm

end ChainLabels

/-! ### Minimal/Maximal Label Sets `L_O`, `L_I`, and Injective Endpoint Map -/

section EndpointInjection

/-- Set of canonical `(outIdx, inIdx)` labels of all non-spine maximal chains `C ≠ M`. -/
@[nolint defsWithUnderscore]
noncomputable def nonSpineLabels {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} (M : Finset P) (t : Fin m ↪o P) : Finset (ℕ × ℕ) :=
  ((maximalChains P).erase M).image (chainLabel M t)

/-- Definitional unfolding of `nonSpineLabels`. -/
lemma nonSpineLabels_def {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} (M : Finset P) (t : Fin m ↪o P) :
    nonSpineLabels M t = ((maximalChains P).erase M).image (chainLabel M t) := by
  unfold nonSpineLabels
  rfl

/-- Subset `L_O` of `nonSpineLabels M t` consisting of labels `(i, j)` with minimal second
coordinate `j` for each fixed first coordinate `i`. -/
@[nolint defsWithUnderscore]
noncomputable def outMinLabels {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} (M : Finset P) (t : Fin m ↪o P) : Finset (ℕ × ℕ) :=
  (nonSpineLabels M t).filter fun p ↦ ∀ q ∈ nonSpineLabels M t, q.1 = p.1 → ¬ q.2 < p.2

/-- Definitional unfolding of `outMinLabels`. -/
lemma outMinLabels_def {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} (M : Finset P) (t : Fin m ↪o P) :
    outMinLabels M t =
      (nonSpineLabels M t).filter fun p ↦ ∀ q ∈ nonSpineLabels M t, q.1 = p.1 → ¬ q.2 < p.2 := by
  unfold outMinLabels
  rfl

/-- Subset `L_I` of `nonSpineLabels M t` consisting of labels `(i, j)` with maximal first
coordinate `i` for each fixed second coordinate `j`. -/
@[nolint defsWithUnderscore]
noncomputable def inMaxLabels {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} (M : Finset P) (t : Fin m ↪o P) : Finset (ℕ × ℕ) :=
  (nonSpineLabels M t).filter fun p ↦ ∀ q ∈ nonSpineLabels M t, q.2 = p.2 → ¬ p.1 < q.1

/-- Definitional unfolding of `inMaxLabels`. -/
lemma inMaxLabels_def {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} (M : Finset P) (t : Fin m ↪o P) :
    inMaxLabels M t =
      (nonSpineLabels M t).filter fun p ↦ ∀ q ∈ nonSpineLabels M t, q.2 = p.2 → ¬ p.1 < q.1 := by
  unfold inMaxLabels
  rfl

/-- Membership characterization for `nonSpineLabels M t`. -/
lemma mem_nonSpineLabels_iff {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M : Finset P} {t : Fin m ↪o P} {p : ℕ × ℕ} :
    p ∈ nonSpineLabels M t ↔ ∃ C ∈ (maximalChains P).erase M, chainLabel M t C = p :=
  Finset.mem_image

/-- Membership characterization for `outMinLabels M t`. -/
lemma mem_outMinLabels_iff {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M : Finset P} {t : Fin m ↪o P} {p : ℕ × ℕ} :
    p ∈ outMinLabels M t ↔
      p ∈ nonSpineLabels M t ∧ ∀ q ∈ nonSpineLabels M t, q.1 = p.1 → ¬ q.2 < p.2 :=
  Finset.mem_filter

/-- Membership characterization for `inMaxLabels M t`. -/
lemma mem_inMaxLabels_iff {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M : Finset P} {t : Fin m ↪o P} {p : ℕ × ℕ} :
    p ∈ inMaxLabels M t ↔
      p ∈ nonSpineLabels M t ∧ ∀ q ∈ nonSpineLabels M t, q.2 = p.2 → ¬ p.1 < q.1 :=
  Finset.mem_filter

private theorem exists_isLeast_sdiff {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {M C : Finset P} (hM : M ∈ maximalChains P) (hC : C ∈ maximalChains P) (hCM : C ≠ M) :
    ∃ x₀ : P, IsLeast ((C \ M : Finset P) : Set P) x₀ :=
  IsChain.exists_isLeast
    ((isChain_of_mem_maximalChains hC).mono (Finset.coe_subset.mpr Finset.sdiff_subset))
    (C \ M).finite_toSet
    (Finset.coe_nonempty.mpr (sdiff_nonempty_of_ne_maximalChains hM hC hCM))

private theorem exists_isGreatest_sdiff {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {M C : Finset P} (hM : M ∈ maximalChains P) (hC : C ∈ maximalChains P) (hCM : C ≠ M) :
    ∃ x₁ : P, IsGreatest ((C \ M : Finset P) : Set P) x₁ :=
  IsChain.exists_isGreatest
    ((isChain_of_mem_maximalChains hC).mono (Finset.coe_subset.mpr Finset.sdiff_subset))
    (C \ M).finite_toSet
    (Finset.coe_nonempty.mpr (sdiff_nonempty_of_ne_maximalChains hM hC hCM))

private noncomputable def outEndpoint {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [Nonempty P] {m : ℕ} (M : Finset P) (hM : M ∈ maximalChains P) (t : Fin m ↪o P)
    (p : ℕ × ℕ) : P := by
  classical
  exact if hp : ∃ C ∈ (maximalChains P).erase M, chainLabel M t C = p then
    let hC := Classical.choose_spec hp
    Classical.choose (exists_isLeast_sdiff hM
      (Finset.mem_erase.mp hC.1).2 (Finset.mem_erase.mp hC.1).1)
  else
    Classical.arbitrary P

private noncomputable def inEndpoint {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [Nonempty P] {m : ℕ} (M : Finset P) (hM : M ∈ maximalChains P) (t : Fin m ↪o P)
    (p : ℕ × ℕ) : P := by
  classical
  exact if hp : ∃ C ∈ (maximalChains P).erase M, chainLabel M t C = p then
    let hC := Classical.choose_spec hp
    Classical.choose (exists_isGreatest_sdiff hM
      (Finset.mem_erase.mp hC.1).2 (Finset.mem_erase.mp hC.1).1)
  else
    Classical.arbitrary P

private theorem outEndpoint_spec {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [Nonempty P] {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P) {t : Fin m ↪o P}
    (hInj : Set.InjOn (chainLabel M t) ((maximalChains P).erase M))
    {C : Finset P} (hC : C ∈ (maximalChains P).erase M) :
    IsLeast ((C \ M : Finset P) : Set P) (outEndpoint M hM t (chainLabel M t C)) := by
  classical
  rw [outEndpoint]
  split_ifs with hp
  · have hspec := Classical.choose_spec hp
    have hCeq : Classical.choose hp = C := hInj hspec.1 hC hspec.2
    have hleast := Classical.choose_spec (exists_isLeast_sdiff hM
      (Finset.mem_erase.mp hspec.1).2 (Finset.mem_erase.mp hspec.1).1)
    simpa only [hCeq] using hleast
  · exact absurd ⟨C, hC, rfl⟩ hp

private theorem inEndpoint_spec {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [Nonempty P] {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P) {t : Fin m ↪o P}
    (hInj : Set.InjOn (chainLabel M t) ((maximalChains P).erase M))
    {C : Finset P} (hC : C ∈ (maximalChains P).erase M) :
    IsGreatest ((C \ M : Finset P) : Set P) (inEndpoint M hM t (chainLabel M t C)) := by
  classical
  rw [inEndpoint]
  split_ifs with hp
  · have hspec := Classical.choose_spec hp
    have hCeq : Classical.choose hp = C := hInj hspec.1 hC hspec.2
    have hgreatest := Classical.choose_spec (exists_isGreatest_sdiff hM
      (Finset.mem_erase.mp hspec.1).2 (Finset.mem_erase.mp hspec.1).1)
    simpa only [hCeq] using hgreatest
  · exact absurd ⟨C, hC, rfl⟩ hp

/-- Covering or minimality witness for the least element `x₀` of `C \ M` in terms of
`chainOutIndex M t C`. -/
theorem least_sdiff_witness {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) {x₀ : P}
    (hx₀ : IsLeast ((C \ M : Finset P) : Set P) x₀) :
    (chainOutIndex M t C = 0 ∧ Minimal ⊤ x₀) ∨
      ∃ i : Fin m, chainOutIndex M t C = i.1 + 1 ∧ t i ⋖ x₀ := by
  rcases least_sdiff_covBy_or_minimal hM hNoSplit ht hC hx₀ with h0 | ⟨hpos, hcov⟩
  · exact .inl h0
  · exact .inr ⟨⟨chainOutIndex M t C - 1, Nat.sub_one_lt_of_le hpos (chainOutIndex_le M t C)⟩,
      by dsimp only; omega, hcov⟩

/-- Covering or maximality witness for the greatest element `x₁` of `C \ M` in terms of
`chainInIndex M t C`. -/
theorem greatest_sdiff_witness {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) {x₁ : P}
    (hx₁ : IsGreatest ((C \ M : Finset P) : Set P) x₁) :
    (chainInIndex M t C = m + 1 ∧ Maximal ⊤ x₁) ∨
      ∃ j : Fin m, chainInIndex M t C = j.1 + 1 ∧ x₁ ⋖ t j := by
  rcases greatest_sdiff_covBy_or_maximal hM hNoSplit ht hC hx₁ with hm | ⟨hle, hcov⟩
  · exact .inl hm
  · refine .inr ⟨⟨chainInIndex M t C - 1,
      Nat.sub_one_lt_of_le (one_le_chainInIndex M t C) hle⟩, ?_, hcov⟩
    have := one_le_chainInIndex M t C
    dsimp only
    omega

private theorem outIndex_eq_of_same_least {P : Type*} [PartialOrder P] {m : ℕ}
    {t : Fin m ↪o P} {a₁ a₂ : ℕ} {x : P}
    (h₁ : (a₁ = 0 ∧ Minimal ⊤ x) ∨ ∃ i : Fin m, a₁ = i.1 + 1 ∧ t i ⋖ x)
    (h₂ : (a₂ = 0 ∧ Minimal ⊤ x) ∨ ∃ i : Fin m, a₂ = i.1 + 1 ∧ t i ⋖ x) :
    a₁ = a₂ := by
  rcases h₁ with ⟨rfl, hx₁⟩ | ⟨i₁, rfl, hcov₁⟩ <;>
      rcases h₂ with ⟨rfl, hx₂⟩ | ⟨i₂, rfl, hcov₂⟩
  · rfl
  · exact absurd (hx₁.le_of_le trivial hcov₂.lt.le) (not_le_of_gt hcov₂.lt)
  · exact absurd (hx₂.le_of_le trivial hcov₁.lt.le) (not_le_of_gt hcov₁.lt)
  · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd (hcov₁.2 (t.lt_iff_lt.mpr hlt) hcov₂.lt) id
    · rfl
    · exact absurd (hcov₂.2 (t.lt_iff_lt.mpr hgt) hcov₁.lt) id

private theorem inIndex_eq_of_same_greatest {P : Type*} [PartialOrder P] {m : ℕ}
    {t : Fin m ↪o P} {d₁ d₂ : ℕ} {x : P}
    (h₁ : (d₁ = m + 1 ∧ Maximal ⊤ x) ∨ ∃ j : Fin m, d₁ = j.1 + 1 ∧ x ⋖ t j)
    (h₂ : (d₂ = m + 1 ∧ Maximal ⊤ x) ∨ ∃ j : Fin m, d₂ = j.1 + 1 ∧ x ⋖ t j) :
    d₁ = d₂ := by
  rcases h₁ with ⟨rfl, hx₁⟩ | ⟨j₁, rfl, hcov₁⟩ <;>
      rcases h₂ with ⟨rfl, hx₂⟩ | ⟨j₂, rfl, hcov₂⟩
  · rfl
  · exact absurd (hx₁.le_of_ge trivial hcov₂.lt.le) (not_le_of_gt hcov₂.lt)
  · exact absurd (hx₂.le_of_ge trivial hcov₁.lt.le) (not_le_of_gt hcov₁.lt)
  · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd (hcov₂.2 hcov₁.lt (t.lt_iff_lt.mpr hlt)) id
    · rfl
    · exact absurd (hcov₁.2 hcov₂.lt (t.lt_iff_lt.mpr hgt)) id

private theorem absurd_outEndpoint_eq_inEndpoint {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [Nonempty P] {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hInj : Set.InjOn (chainLabel M t) ((maximalChains P).erase M))
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ outMinLabels M t) (hp₂O : p₂ ∉ outMinLabels M t)
    (hp₂I : p₂ ∈ inMaxLabels M t) (heq : outEndpoint M hM t p₁ = inEndpoint M hM t p₂) :
    False := by
  classical
  obtain ⟨C₁, hC₁, rfl⟩ := mem_nonSpineLabels_iff.mp (mem_outMinLabels_iff.mp hp₁).1
  obtain ⟨C₂, hC₂, rfl⟩ := mem_nonSpineLabels_iff.mp (mem_inMaxLabels_iff.mp hp₂I).1
  have hC₁m := (Finset.mem_erase.mp hC₁).2
  have hC₂m := (Finset.mem_erase.mp hC₂).2
  let x := outEndpoint M hM t (chainLabel M t C₁)
  have hx₁ : IsLeast ((C₁ \ M : Finset P) : Set P) x := outEndpoint_spec hM hInj hC₁
  have hx₂ : IsGreatest ((C₂ \ M : Finset P) : Set P) x := by
    simpa only [x, heq] using inEndpoint_spec hM hInj hC₂
  obtain ⟨hxC₁, hxM⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx₁.1)
  obtain ⟨hxC₂, _⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx₂.1)
  let C₃lo : Finset (Set.Iic x) := C₁.subtype (· ≤ x)
  let C₃hi : Finset (Set.Ici x) := C₂.subtype (x ≤ ·)
  let C₃ := glueChainsAt x C₃lo C₃hi
  have hC₃m : C₃ ∈ maximalChains P := glueChainsAt_mem_maximalChains
    (mem_maximalChains_Iic_of_mem hC₁m hxC₁) (mem_maximalChains_Ici_of_mem hC₂m hxC₂)
  have hxC₃ : x ∈ C₃ := mem_glueChainsAt_self (mem_maximalChains_Iic_of_mem hC₁m hxC₁)
  have hC₃er : C₃ ∈ (maximalChains P).erase M :=
    Finset.mem_erase.mpr ⟨fun heqM ↦ hxM (heqM ▸ hxC₃), hC₃m⟩
  have hC₃_sdiff : C₃ \ M = {x} := by
    ext z
    dsimp only [C₃]
    rw [Finset.mem_sdiff, mem_glueChainsAt_iff, Finset.mem_singleton]
    have hlo (hz : z ≤ x) : (⟨z, hz⟩ : Set.Iic x) ∈ C₃lo ↔ z ∈ C₁ := Finset.mem_subtype
    have hhi (hz : x ≤ z) : (⟨z, hz⟩ : Set.Ici x) ∈ C₃hi ↔ z ∈ C₂ := Finset.mem_subtype
    refine ⟨?_, ?_⟩
    · rintro ⟨hmem, hzM⟩
      rcases hmem with ⟨hzx, hzC₁⟩ | ⟨hxz, hzC₂⟩
      · exact le_antisymm hzx
          (hx₁.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨(hlo hzx).mp hzC₁, hzM⟩)))
      · exact le_antisymm
          (hx₂.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨(hhi hxz).mp hzC₂, hzM⟩))) hxz
    · rintro rfl
      exact ⟨.inl ⟨le_rfl, (hlo le_rfl).mpr hxC₁⟩, hxM⟩
  have hx₃_least : IsLeast ((C₃ \ M : Finset P) : Set P) x := by
    rw [hC₃_sdiff]; simp [IsLeast]
  have hx₃_greatest : IsGreatest ((C₃ \ M : Finset P) : Set P) x := by
    rw [hC₃_sdiff]; simp [IsGreatest]
  have hout₃ : chainOutIndex M t C₃ = chainOutIndex M t C₁ :=
    outIndex_eq_of_same_least (least_sdiff_witness hM hNoSplit ht hC₃m hx₃_least)
      (least_sdiff_witness hM hNoSplit ht hC₁m hx₁)
  have hin₃ : chainInIndex M t C₃ = chainInIndex M t C₂ :=
    inIndex_eq_of_same_greatest (greatest_sdiff_witness hM hNoSplit ht hC₃m hx₃_greatest)
      (greatest_sdiff_witness hM hNoSplit ht hC₂m hx₂)
  have hmem₃ : (chainOutIndex M t C₁, chainInIndex M t C₂) ∈ nonSpineLabels M t :=
    mem_nonSpineLabels_iff.mpr ⟨C₃, hC₃er, by simp [chainLabel_def, hout₃, hin₃]⟩
  have hdb : chainInIndex M t C₂ ≤ chainInIndex M t C₁ := by
    by_cases hbm : chainInIndex M t C₁ ≤ m
    · have h1le := one_le_chainInIndex M t C₁
      have hx_lt : x < t ⟨chainInIndex M t C₁ - 1, Nat.sub_one_lt_of_le h1le hbm⟩ :=
        mem_sdiff_chain_lt_inEdge hM hNoSplit ht hC₁m hxC₁ hxM hbm
      rcases greatest_sdiff_witness hM hNoSplit ht hC₂m hx₂ with ⟨_, hmax⟩ | ⟨j, hj_eq, hcov⟩
      · exact absurd (hmax.le_of_ge trivial hx_lt.le) (not_le_of_gt hx_lt)
      · by_contra hlt
        have hj_lt : chainInIndex M t C₁ - 1 < j.1 := by omega
        have htj_lt : t ⟨chainInIndex M t C₁ - 1, Nat.sub_one_lt_of_le h1le hbm⟩ < t j :=
          t.lt_iff_lt.mpr (Fin.lt_def.mpr hj_lt)
        exact hcov.2 hx_lt htj_lt
    · have := chainInIndex_le M t C₁
      have := chainInIndex_le M t C₂
      omega
  have hca : chainOutIndex M t C₂ ≤ chainOutIndex M t C₁ := by
    by_cases hc0 : 0 < chainOutIndex M t C₂
    · have hlt_x : t ⟨chainOutIndex M t C₂ - 1,
          Nat.sub_one_lt_of_le hc0 (chainOutIndex_le M t C₂)⟩ < x :=
        mem_sdiff_chain_gt_outEdge hM hNoSplit ht hC₂m hxC₂ hxM hc0
      rcases least_sdiff_witness hM hNoSplit ht hC₁m hx₁ with ⟨_, hmin⟩ | ⟨i, hi_eq, hcov⟩
      · exact absurd (hmin.le_of_le trivial hlt_x.le) (not_le_of_gt hlt_x)
      · by_contra hlt
        have hi_lt : i.1 < chainOutIndex M t C₂ - 1 := by omega
        have hlt_ti : t i < t ⟨chainOutIndex M t C₂ - 1,
            Nat.sub_one_lt_of_le hc0 (chainOutIndex_le M t C₂)⟩ :=
          t.lt_iff_lt.mpr (Fin.lt_def.mpr hi_lt)
        exact hcov.2 hlt_ti hlt_x
    · omega
  have hnot_lt₁ := (mem_outMinLabels_iff.mp hp₁).2 _ hmem₃ (by simp)
  have hnot_lt₂ := (mem_inMaxLabels_iff.mp hp₂I).2 _ hmem₃ (by simp)
  simp only [chainLabel_fst, chainLabel_snd] at hnot_lt₁ hnot_lt₂
  have heq_lab : chainLabel M t C₁ = chainLabel M t C₂ := by
    rw [chainLabel_def, chainLabel_def]
    exact Prod.ext (by omega) (by omega)
  exact hp₂O (heq_lab ▸ hp₁)

/-- Injective endpoint bound: when `chainLabel M t` is injective on `(maximalChains P).erase M`
and `P` has no splitting elements, `(outMinLabels M t ∪ inMaxLabels M t).card` is at most the
number `(Finset.univ \ M).card` of off-spine elements. -/
theorem combined_label_card_le {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [Nonempty P] {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hInj : Set.InjOn (chainLabel M t) ((maximalChains P).erase M)) :
    (outMinLabels M t ∪ inMaxLabels M t).card ≤ (Finset.univ \ M).card := by
  classical
  let h : ℕ × ℕ → P := fun p ↦
    if p ∈ outMinLabels M t then outEndpoint M hM t p else inEndpoint M hM t p
  refine Finset.card_le_card_of_injOn h ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_union] at hp
    by_cases hpO : p ∈ outMinLabels M t
    · have hpval : h p = outEndpoint M hM t p := by dsimp only [h]; split_ifs; rfl
      rw [hpval]
      obtain ⟨C, hC, rfl⟩ := mem_nonSpineLabels_iff.mp (mem_outMinLabels_iff.mp hpO).1
      obtain ⟨_, hxM⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp (outEndpoint_spec hM hInj hC).1)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxM⟩
    · have hpI : p ∈ inMaxLabels M t := hp.resolve_left hpO
      have hpval : h p = inEndpoint M hM t p := by dsimp only [h]; split_ifs; rfl
      rw [hpval]
      obtain ⟨C, hC, rfl⟩ := mem_nonSpineLabels_iff.mp (mem_inMaxLabels_iff.mp hpI).1
      obtain ⟨_, hxM⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp (inEndpoint_spec hM hInj hC).1)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxM⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_union] at hp₁ hp₂
    by_cases h₁ : p₁ ∈ outMinLabels M t <;> by_cases h₂ : p₂ ∈ outMinLabels M t
    · have hv₁ : h p₁ = outEndpoint M hM t p₁ := by dsimp only [h]; split_ifs; rfl
      have hv₂ : h p₂ = outEndpoint M hM t p₂ := by dsimp only [h]; split_ifs; rfl
      rw [hv₁, hv₂] at heq
      obtain ⟨C₁, hC₁, rfl⟩ := mem_nonSpineLabels_iff.mp (mem_outMinLabels_iff.mp h₁).1
      obtain ⟨C₂, hC₂, rfl⟩ := mem_nonSpineLabels_iff.mp (mem_outMinLabels_iff.mp h₂).1
      have hC₁m := (Finset.mem_erase.mp hC₁).2
      have hC₂m := (Finset.mem_erase.mp hC₂).2
      have hf1 : chainOutIndex M t C₁ = chainOutIndex M t C₂ :=
        outIndex_eq_of_same_least
          (least_sdiff_witness hM hNoSplit ht hC₁m (outEndpoint_spec hM hInj hC₁))
          (heq ▸ least_sdiff_witness hM hNoSplit ht hC₂m (outEndpoint_spec hM hInj hC₂))
      have hq12 : (chainLabel M t C₂).1 = (chainLabel M t C₁).1 := by simp [hf1]
      have h12 := (mem_outMinLabels_iff.mp h₁).2 (chainLabel M t C₂)
        (mem_nonSpineLabels_iff.mpr ⟨C₂, hC₂, rfl⟩) hq12
      have h21 := (mem_outMinLabels_iff.mp h₂).2 (chainLabel M t C₁)
        (mem_nonSpineLabels_iff.mpr ⟨C₁, hC₁, rfl⟩) hq12.symm
      simp only [chainLabel_snd] at h12 h21
      exact Prod.ext (by simp [hf1]) (by simp only [chainLabel_snd]; omega)
    · have hv₁ : h p₁ = outEndpoint M hM t p₁ := by dsimp only [h]; split_ifs; rfl
      have hv₂ : h p₂ = inEndpoint M hM t p₂ := by dsimp only [h]; split_ifs; rfl
      rw [hv₁, hv₂] at heq
      exact absurd (absurd_outEndpoint_eq_inEndpoint hM hNoSplit ht hInj
        h₁ h₂ (hp₂.resolve_left h₂) heq) id
    · have hv₁ : h p₁ = inEndpoint M hM t p₁ := by dsimp only [h]; split_ifs; rfl
      have hv₂ : h p₂ = outEndpoint M hM t p₂ := by dsimp only [h]; split_ifs; rfl
      rw [hv₁, hv₂] at heq
      exact absurd (absurd_outEndpoint_eq_inEndpoint hM hNoSplit ht hInj
        h₂ h₁ (hp₁.resolve_left h₁) heq.symm) id
    · have hv₁ : h p₁ = inEndpoint M hM t p₁ := by dsimp only [h]; split_ifs; rfl
      have hv₂ : h p₂ = inEndpoint M hM t p₂ := by dsimp only [h]; split_ifs; rfl
      rw [hv₁, hv₂] at heq
      have hp₁I : p₁ ∈ inMaxLabels M t := hp₁.resolve_left h₁
      have hp₂I : p₂ ∈ inMaxLabels M t := hp₂.resolve_left h₂
      obtain ⟨C₁, hC₁, rfl⟩ := mem_nonSpineLabels_iff.mp (mem_inMaxLabels_iff.mp hp₁I).1
      obtain ⟨C₂, hC₂, rfl⟩ := mem_nonSpineLabels_iff.mp (mem_inMaxLabels_iff.mp hp₂I).1
      have hC₁m := (Finset.mem_erase.mp hC₁).2
      have hC₂m := (Finset.mem_erase.mp hC₂).2
      have hs1 : chainInIndex M t C₁ = chainInIndex M t C₂ :=
        inIndex_eq_of_same_greatest
          (greatest_sdiff_witness hM hNoSplit ht hC₁m (inEndpoint_spec hM hInj hC₁))
          (heq ▸ greatest_sdiff_witness hM hNoSplit ht hC₂m (inEndpoint_spec hM hInj hC₂))
      have hq12 : (chainLabel M t C₂).2 = (chainLabel M t C₁).2 := by simp [hs1]
      have h12 := (mem_inMaxLabels_iff.mp hp₁I).2 (chainLabel M t C₂)
        (mem_nonSpineLabels_iff.mpr ⟨C₂, hC₂, rfl⟩) hq12
      have h21 := (mem_inMaxLabels_iff.mp hp₂I).2 (chainLabel M t C₁)
        (mem_nonSpineLabels_iff.mpr ⟨C₁, hC₁, rfl⟩) hq12.symm
      simp only [chainLabel_fst] at h12 h21
      exact Prod.ext (by simp only [chainLabel_fst]; omega) (by simp [hs1])

end EndpointInjection

end Papers.arxiv_2305_17541
