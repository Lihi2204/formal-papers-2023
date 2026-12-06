module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minquan Cheng, Kai Wan, Petros Elia,
   Giuseppe Caire, "Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design",
   arXiv:2310.20239, https://arxiv.org/abs/2310.20239, DOI:
   https://doi.org/10.1109/tit.2025.3567008. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DesignExistence
public import PaperLib.Combinatorics.BlockDesign.OrthogonalArray
public import PaperLib.Combinatorics.BlockDesign.TDesign

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Combinatorial Designs, Group Divisible Designs, and Orthogonal Arrays (`arXiv:2310.20239`)

Block-design counting and subdesign identities, indexed and simple asymptotic `t`-design existence,
group divisible design (`t`-GDD) block bounds and product-set representation, explicit
four-block `2-(3, 2, 3, 1)` GDD and `OA(4, 3, 2, 2)` constructions, cross-resolvable design
duality, and cross-resolvable to orthogonal-array equivalence for Cheng--Wan--Elia--Caire,
*Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design*
(`GMACC-10-10.tex`).

## Main declarations

- `Papers.arxiv_2310_20239.tDesign_card_blocks_eq`, `tDesign_replication_eq`,
  `tDesign_subset_occurrence_eq`, `tDesign_subdesign_occurrence`.
- `Papers.arxiv_2310_20239.IsIndexedTDesign`, `IsIndexedTDesign.choose_dvd_mul_choose`,
  `lemma_keevash_indexed_design_existence`, `lemma_keevash_simple_same_disproof`,
  `lemma_keevash_design_existence`.
- `Papers.arxiv_2310_20239.tGDD_card_blocks_eq`, `tGDD_blocks_le_tDesign_blocks`,
  `tGDD_groupSize_one_iff_isTDesign`, `tGDD_exists_prod_repr`, `exists_isTGDD_iff_fin_prod`,
  `example3GDD`, `isTGDD_example3GDD`, `card_example3GDD`, `lemma_mohacsy_gdd_existence`.
- `Papers.arxiv_2310_20239.dualBlocks_involution`, `example4CrossResolvable`,
  `example4CrossResolvable_dual`, `lemma_crossResolvable_dual_isTGDD`, `example5OA`,
  `example6_blocksToOA_oaToBlocks`, `crossResolvable_params_eq`, `crossResolvableEquivOA`,
  `combinatorialDesigns_nonvacuity`.

## Source correspondence

- Section III.A, Definition 3 and Eqs. (4)--(5) (`GMACC-10-10.tex`, lines 505--527):
  `tDesign_card_blocks_eq`, `tDesign_replication_eq`, `tDesign_subset_occurrence_eq`,
  `tDesign_subdesign_occurrence`, `IsIndexedTDesign`.
- Lemma 3 (lines 549--555): `lemma_keevash_design_existence`,
  `lemma_keevash_simple_same_disproof`, `lemma_keevash_indexed_design_existence`.
- Section III.B, Definition 5, Eq. (6), and Remark 1 (lines 586--605): `tGDD_card_blocks_eq`,
  `tGDD_blocks_le_tDesign_blocks`, `tGDD_groupSize_one_iff_isTDesign`, `tGDD_exists_prod_repr`,
  `exists_isTGDD_iff_fin_prod`.
- Example 3 (lines 606--622): `example3GDD`, `isTGDD_example3GDD`, `card_example3GDD`.
- Lemma 4 (lines 636--641): `lemma_mohacsy_gdd_existence`.
- Section III.C, Definition 6, Example 4, Lemma 5, and Appendix A (lines 644--695, 1946--1961):
  `dualBlocks_involution`, `example4CrossResolvable`, `example4CrossResolvable_dual`,
  `lemma_crossResolvable_dual_isTGDD`.
- Definition 7, Example 5, Example 6, Lemma 6, and Appendix B (lines 726--841, 1963--1979):
  `example5OA`, `example6_blocksToOA_oaToBlocks`, `crossResolvable_params_eq`,
  `crossResolvableEquivOA`.

Formalization note on Lemmas 3--4 (lines 549--555, 636--641; cf. Remark 2, line 1935, permitting
repeated blocks when `lam > 1`): for indexed block families (`IsIndexedTDesign`), asymptotic
existence holds for all `1 ≤ t ≤ L` and `0 < lam` (`lemma_keevash_indexed_design_existence`),
whereas restricting to simple block sets (`Finset (Finset X)`) requires the simplicity condition
`t < L ∨ lam = 1` (`lemma_keevash_design_existence`, `lemma_keevash_simple_same_disproof`). Both
Lemmas 3 and 4 (`lemma_keevash_indexed_design_existence`, `lemma_keevash_design_existence`, and
`lemma_mohacsy_gdd_existence`) invoke the published `PaperLib` megatheorem
`PaperLib.BlockDesign.exists_threshold_isTGDD_fin` via
`PaperLib.Combinatorics.BlockDesign.DesignExistence`.
-/

public section

namespace Papers.arxiv_2310_20239

open Finset

/-! ### 1. Block-design identities and asymptotic existence -/

/-- Exact block-count formula `K = lam * Γ.choose t / L.choose t` for any `t-(Γ, L, lam)` design
with `t ≤ L`. -/
theorem tDesign_card_blocks_eq {X : Type*} [Fintype X] {t Γ L lam : ℕ} {B : Finset (Finset X)}
    (hB : B.IsTDesign t Γ L lam) (htL : t ≤ L) :
    #B = lam * Γ.choose t / L.choose t :=
  hB.card_blocks_eq htL

/-- Uniform point-replication formula `r = K * L / Γ = lam * (Γ - 1).choose (t - 1) /
(L - 1).choose (t - 1)` in any `t-(Γ, L, lam)` design with `1 ≤ t ≤ L ≤ Γ`. -/
theorem tDesign_replication_eq {X : Type*} [Fintype X] [DecidableEq X] {t Γ L lam : ℕ}
    {B : Finset (Finset X)} (hB : B.IsTDesign t Γ L lam) (ht : 1 ≤ t) (htL : t ≤ L)
    (hLΓ : L ≤ Γ) (x : X) :
    #(B.filter (x ∈ ·)) = #B * L / Γ ∧
      #B * L / Γ = lam * (Γ - 1).choose (t - 1) / (L - 1).choose (t - 1) := by
  have hΓ_pos : 0 < Γ := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (ht.trans (htL.trans hLΓ))
  have hL_pos : 0 < L := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (ht.trans htL)
  have hchL_pos : 0 < (L - 1).choose (t - 1) := Nat.choose_pos (Nat.sub_le_sub_right htL 1)
  have hdeg_mul : #(B.filter (x ∈ ·)) * (L - 1).choose (t - 1) = lam * (Γ - 1).choose (t - 1) :=
    hB.card_filter_mem_mul_eq ht x
  have hdeg_eq : #(B.filter (x ∈ ·)) = lam * (Γ - 1).choose (t - 1) / (L - 1).choose (t - 1) :=
    Nat.eq_div_of_mul_eq_left hchL_pos.ne' hdeg_mul
  have hL_id : L * (L - 1).choose (t - 1) = L.choose t * t := by
    have h := Nat.add_one_mul_choose_eq (L - 1) (t - 1)
    rwa [Nat.sub_add_cancel hL_pos, Nat.sub_add_cancel ht] at h
  have hΓ_id : Γ * (Γ - 1).choose (t - 1) = Γ.choose t * t := by
    have h := Nat.add_one_mul_choose_eq (Γ - 1) (t - 1)
    rwa [Nat.sub_add_cancel hΓ_pos, Nat.sub_add_cancel ht] at h
  have hBL_mul : (#B * L) * (L - 1).choose (t - 1) =
      (Γ * #(B.filter (x ∈ ·))) * (L - 1).choose (t - 1) := by
    calc
      (#B * L) * (L - 1).choose (t - 1)
          = #B * (L * (L - 1).choose (t - 1)) := by ring
      _ = (#B * L.choose t) * t := by rw [hL_id]; ring
      _ = (lam * Γ.choose t) * t := by rw [hB.card_mul_choose_eq]
      _ = lam * (Γ.choose t * t) := by ring
      _ = lam * (Γ * (Γ - 1).choose (t - 1)) := by rw [← hΓ_id]
      _ = Γ * (lam * (Γ - 1).choose (t - 1)) := by ring
      _ = Γ * (#(B.filter (x ∈ ·)) * (L - 1).choose (t - 1)) := by rw [← hdeg_mul]
      _ = (Γ * #(B.filter (x ∈ ·))) * (L - 1).choose (t - 1) := by ring
  have hBL_eq : #B * L = Γ * #(B.filter (x ∈ ·)) :=
    Nat.eq_of_mul_eq_mul_right hchL_pos hBL_mul
  have hdiv : #B * L / Γ = #(B.filter (x ∈ ·)) := by
    rw [hBL_eq, mul_comm Γ, Nat.mul_div_cancel _ hΓ_pos]
  exact ⟨hdiv.symm, hdiv.trans hdeg_eq⟩

/-- Exact subset-occurrence formula in a `t-(Γ, L, lam)` design: when `i ≤ t ≤ L`, every `i`-subset
`S` of `X` is contained in exactly `lam * (Γ - i).choose (t - i) / (L - i).choose (t - i)`
blocks. -/
theorem tDesign_subset_occurrence_eq {X : Type*} [Fintype X] [DecidableEq X] {t i Γ L lam : ℕ}
    {B : Finset (Finset X)} (hB : B.IsTDesign t Γ L lam) {S : Finset X} (hS : #S = i)
    (hit : i ≤ t) (htL : t ≤ L) :
    #(B.filter (S ⊆ ·)) = lam * (Γ - i).choose (t - i) / (L - i).choose (t - i) := by
  have hch_pos : 0 < (L - i).choose (t - i) := Nat.choose_pos (Nat.sub_le_sub_right htL i)
  exact Nat.eq_div_of_mul_eq_left hch_pos.ne' (hB.card_filter_subset_mul_choose_eq hS hit)

/-- Downward strength reduction for `t`-designs: every `t-(Γ, L, lam)` design with
`t' ≤ t ≤ L ≤ Γ` is a `t'-(Γ, L, lam')` design with
`lam' = lam * (Γ - t').choose (t - t') / (L - t').choose (t - t')`. -/
theorem tDesign_subdesign_occurrence {X : Type*} [Fintype X] {t t' Γ L lam : ℕ}
    {B : Finset (Finset X)} (hB : B.IsTDesign t Γ L lam) (ht' : t' ≤ t) (htL : t ≤ L)
    (hLΓ : L ≤ Γ) :
    B.IsTDesign t' Γ L (lam * (Γ - t').choose (t - t') / (L - t').choose (t - t')) :=
  hB.of_le ht' htL hLΓ

/-- Indexed `t-(Γ, L, lam)` design on ground type `X` indexed by `β`, permitting repeated blocks:
`|X| = Γ`, `0 < lam`, every indexed block `B j` has cardinality `L`, and every `t`-subset of `X`
is contained in exactly `lam` indexed blocks. -/
@[nolint defsWithUnderscore]
def IsIndexedTDesign {X β : Type*} [Fintype X] [Fintype β] (t Γ L lam : ℕ)
    (B : β → Finset X) : Prop :=
  Fintype.card X = Γ ∧ 0 < lam ∧ (∀ j : β, #(B j) = L) ∧
    ∀ T : Finset X, #T = t →
      (by classical exact #(Finset.univ.filter fun j : β ↦ T ⊆ B j)) = lam

/-- Definitional unfolding of `IsIndexedTDesign`. -/
theorem isIndexedTDesign_def {X β : Type*} [Fintype X] [Fintype β] (t Γ L lam : ℕ)
    (B : β → Finset X) :
    IsIndexedTDesign t Γ L lam B ↔
      Fintype.card X = Γ ∧ 0 < lam ∧ (∀ j : β, #(B j) = L) ∧
        ∀ T : Finset X, #T = t →
          (by classical exact #(Finset.univ.filter fun j : β ↦ T ⊆ B j)) = lam := by
  rfl

@[simp]
theorem isIndexedTDesign_iff {X β : Type*} [Fintype X] [Fintype β] [DecidableEq X]
    {t Γ L lam : ℕ} {B : β → Finset X} :
    IsIndexedTDesign t Γ L lam B ↔
      Fintype.card X = Γ ∧ 0 < lam ∧ (∀ j : β, #(B j) = L) ∧
        ∀ T : Finset X, #T = t → #(Finset.univ.filter fun j : β ↦ T ⊆ B j) = lam := by
  rw [isIndexedTDesign_def]; convert Iff.rfl

private lemma card_powersetCard_filter_subset {X : Type*} [DecidableEq X] {A S : Finset X}
    {t i : ℕ} (hSA : S ⊆ A) (hS : #S = i) (hit : i ≤ t) :
    #((A.powersetCard t).filter (S ⊆ ·)) = (#A - i).choose (t - i) := by
  have hbij : #((A.powersetCard t).filter (S ⊆ ·)) = #((A \ S).powersetCard (t - i)) := by
    refine Finset.card_bij (fun T _ ↦ T \ S)
      (fun T hT ↦ ?_)
      (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
      (fun U hU ↦ ?_)
    · obtain ⟨hTm, hST⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTA, hTc⟩ := Finset.mem_powersetCard.mp hTm
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hTA Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hST, hTc, hS]⟩
    · have hST₁ := (Finset.mem_filter.mp hT₁).2
      have hST₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.sdiff_union_of_subset hST₁, heq, Finset.sdiff_union_of_subset hST₂]
    · obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hU
      have hdisj : Disjoint U S :=
        Finset.disjoint_left.mpr fun _ hxU hxS ↦ (Finset.mem_sdiff.mp (hUsub hxU)).2 hxS
      refine ⟨U ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset (hUsub.trans sdiff_subset) hSA, ?_⟩, Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.card_union_of_disjoint hdisj, hUc, hS, Nat.sub_add_cancel hit]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hSA, hS]

private lemma isIndexedTDesign_card_filter_subset_mul_choose_eq {X β : Type*} [Fintype X]
    [Fintype β] [DecidableEq X] {t Γ L lam i : ℕ} {B : β → Finset X}
    (hB : IsIndexedTDesign t Γ L lam B) {S : Finset X} (hS : #S = i) (hit : i ≤ t) :
    #(Finset.univ.filter fun j : β ↦ S ⊆ B j) * (L - i).choose (t - i) =
      lam * (Γ - i).choose (t - i) := by
  obtain ⟨hX, _, hL, hcov⟩ := isIndexedTDesign_iff.mp hB
  let U := ((Finset.univ : Finset X).powersetCard t).filter (S ⊆ ·)
  have hsum_T : ∑ T ∈ U, #(Finset.univ.filter fun j : β ↦ T ⊆ B j) =
      lam * (Γ - i).choose (t - i) := by
    have hterm : ∀ T ∈ U, #(Finset.univ.filter fun j : β ↦ T ⊆ B j) = lam := fun T hT ↦
      hcov T (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm,
      card_powersetCard_filter_subset (Finset.subset_univ S) hS hit, Finset.card_univ, hX]
  have hsum_swap : ∑ T ∈ U, #(Finset.univ.filter fun j : β ↦ T ⊆ B j) =
      ∑ j : β, #(U.filter fun T ↦ T ⊆ B j) := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_j : ∑ j : β, #(U.filter fun T ↦ T ⊆ B j) =
      #(Finset.univ.filter fun j : β ↦ S ⊆ B j) * (L - i).choose (t - i) := by
    have hj : ∀ j : β, #(U.filter fun T ↦ T ⊆ B j) =
        if S ⊆ B j then (L - i).choose (t - i) else 0 := fun j ↦ by
      split_ifs with hSj
      · have hfilt : U.filter (fun T ↦ T ⊆ B j) = ((B j).powersetCard t).filter (S ⊆ ·) := by
          ext T
          simp only [U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          exact ⟨fun ⟨⟨hTc, hST⟩, hTB⟩ ↦ ⟨⟨hTB, hTc⟩, hST⟩,
            fun ⟨⟨hTB, hTc⟩, hST⟩ ↦ ⟨⟨hTc, hST⟩, hTB⟩⟩
        rw [hfilt, card_powersetCard_filter_subset hSj hS hit, hL j]
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun T hTU hTB ↦ ?_)
        exact hSj ((Finset.mem_filter.mp hTU).2.trans hTB)
    simp_rw [hj]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact hsum_j.symm.trans (hsum_swap.symm.trans hsum_T)

/-- Necessary divisibility conditions for any indexed `t-(Γ, L, lam)` design: when `i ≤ t` and
`i ≤ Γ`, `(L - i).choose (t - i)` divides `lam * (Γ - i).choose (t - i)`. -/
theorem IsIndexedTDesign.choose_dvd_mul_choose {X β : Type*} [Fintype X] [Fintype β]
    {t Γ L lam i : ℕ} {B : β → Finset X} (hB : IsIndexedTDesign t Γ L lam B)
    (hit : i ≤ t) (hiΓ : i ≤ Γ) :
    (L - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i) := by
  classical
  have hX : Fintype.card X = Γ := (isIndexedTDesign_def t Γ L lam B |>.mp hB).1
  obtain ⟨S, -, hSc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset X)) (n := i)
    (by rw [Finset.card_univ, hX]; exact hiΓ)
  refine ⟨#(Finset.univ.filter fun j : β ↦ S ⊆ B j), ?_⟩
  rw [mul_comm ((L - i).choose (t - i))]
  exact (isIndexedTDesign_card_filter_subset_mul_choose_eq hB hSc hit).symm

private lemma isIndexedTDesign_of_isTDesign {X : Type*} [Fintype X] {t Γ L lam : ℕ}
    {B : Finset (Finset X)} (hB : B.IsTDesign t Γ L lam) :
    IsIndexedTDesign t Γ L lam (Subtype.val : ↥B → Finset X) := by
  classical
  refine isIndexedTDesign_iff.mpr ⟨hB.card_ground, hB.pos, fun j ↦ hB.card_block j.2,
    fun T hT ↦ ?_⟩
  have hbij : #(Finset.univ.filter fun j : ↥B ↦ T ⊆ j.1) = #(B.filter (T ⊆ ·)) :=
    Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun β hβ ↦ ⟨⟨β, (Finset.mem_filter.mp hβ).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hβ).2⟩, rfl⟩)
  exact hbij.trans (hB.card_filter_subset_eq hT)

private lemma exists_indexedTDesign_same {t Γ lam : ℕ} (hlam : 0 < lam) :
    ∃ (β : Type) (_ : Fintype β) (B : β → Finset (Fin Γ)),
      IsIndexedTDesign t Γ t lam B := by
  let P := ↥((Finset.univ : Finset (Fin Γ)).powersetCard t)
  refine ⟨Fin lam × P, inferInstance, fun p ↦ p.2.1, ?_⟩
  refine isIndexedTDesign_iff.mpr ⟨Fintype.card_fin Γ, hlam,
    fun p ↦ (Finset.mem_powersetCard.mp p.2.2).2, fun T hT ↦ ?_⟩
  let T₀ : P := ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩⟩
  have hfilt : (Finset.univ.filter fun p : Fin lam × P ↦ T ⊆ p.2.1) =
      (Finset.univ : Finset (Fin lam)) ×ˢ ({T₀} : Finset P) := by
    ext ⟨r, U⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    have hUc : #U.1 = t := (Finset.mem_powersetCard.mp U.2).2
    exact ⟨fun hsub ↦ Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm,
      fun heq ↦ by subst heq; exact Subset.rfl⟩
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_singleton,
    mul_one]

/-- Asymptotic existence of indexed `t`-designs for all `1 ≤ t ≤ L` and `0 < lam`: there exists
`Γ₀` such that for every `Γ > Γ₀`, an indexed `t-(Γ, L, lam)` design on `Fin Γ` exists iff
`(L - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i)` for all `i < t`. -/
theorem lemma_keevash_indexed_design_existence {t L lam : ℕ} (ht : 1 ≤ t) (htL : t ≤ L)
    (hlam : 0 < lam) :
    ∃ Γ₀ : ℕ, ∀ Γ > Γ₀,
      (∃ (β : Type) (_ : Fintype β) (B : β → Finset (Fin Γ)),
        IsIndexedTDesign t Γ L lam B) ↔
        ∀ i < t, (L - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i) := by
  rcases eq_or_lt_of_le htL with rfl | htL_lt
  · refine ⟨t, fun Γ _ ↦ ⟨fun _ i _ ↦ ?_, fun _ ↦ exists_indexedTDesign_same hlam⟩⟩
    rw [Nat.choose_self]
    exact one_dvd _
  · obtain ⟨Γ₀, hΓ₀⟩ := Finset.keevash_exists_isTDesign ht htL hlam (Or.inl htL_lt)
    refine ⟨max Γ₀ t, fun Γ hΓ ↦ ?_⟩
    have hΓ_gt : Γ > Γ₀ := lt_of_le_of_lt (le_max_left Γ₀ t) hΓ
    have htΓ : t ≤ Γ := (le_max_right Γ₀ t).trans hΓ.le
    refine ⟨fun ⟨β, hβ, B, hB⟩ i hi ↦ ?_, fun hdvd ↦ ?_⟩
    · exact @IsIndexedTDesign.choose_dvd_mul_choose _ β _ hβ _ _ _ _ _ _ hB hi.le (hi.le.trans htΓ)
    · obtain ⟨B_set, hB_set⟩ := (hΓ₀ Γ hΓ_gt).mpr hdvd
      exact ⟨↥B_set, inferInstance, Subtype.val, isIndexedTDesign_of_isTDesign hB_set⟩

/-- Nonexistence of simple `t-(Γ, t, lam)` designs when `2 ≤ lam`: every divisibility condition
`(t - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i)` holds for `i < t`, yet no simple
`t-(Γ, t, lam)` design exists for any `Γ ≥ t`. -/
theorem lemma_keevash_simple_same_disproof {t Γ lam : ℕ} (htΓ : t ≤ Γ) (hlam : 2 ≤ lam) :
    (∀ i < t, (t - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i)) ∧
      ¬ ∃ B : Finset (Finset (Fin Γ)), B.IsTDesign t Γ t lam :=
  ⟨fun _ _ ↦ by simp, Finset.not_exists_isTDesign_same_two_le_lam htΓ hlam⟩

/-- Keevash--GKLO asymptotic existence of simple `t`-designs: for `1 ≤ t ≤ L`, `0 < lam`, and
`t < L ∨ lam = 1`, there exists `Γ₀` such that for every `Γ > Γ₀`, a simple `t-(Γ, L, lam)` design
on `Fin Γ` exists iff `(L - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i)` for all `i < t`. -/
theorem lemma_keevash_design_existence {t L lam : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) (hlam : 0 < lam)
    (hsimple : t < L ∨ lam = 1) :
    ∃ Γ₀ : ℕ, ∀ Γ > Γ₀,
      (∃ B : Finset (Finset (Fin Γ)), B.IsTDesign t Γ L lam) ↔
        ∀ i < t, (L - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i) :=
  Finset.keevash_exists_isTDesign ht htL hlam hsimple

/-! ### 2. Group divisible designs, product-set representation, and Mohácsy existence -/

/-- Exact block-count formula `K = lam * m.choose t * q ^ t / L.choose t` for a `t-(m, q, L, lam)`
group divisible design. -/
theorem tGDD_card_blocks_eq {X ι : Type*} [Fintype X] [Fintype ι] {t m q L lam : ℕ} {g : X → ι}
    {B : Finset (Finset X)} (hB : B.IsTGDD t m q L lam g) :
    #B = lam * m.choose t * q ^ t / L.choose t :=
  hB.card_blocks_eq

/-- Block-count bound comparing a `t-(m, q, L, lam)` group divisible design with a
`t-(m * q, L, lam)` design:
`lam * m.choose t * q ^ t / L.choose t ≤ lam * (m * q).choose t / L.choose t`. -/
theorem tGDD_blocks_le_tDesign_blocks (t m q L lam : ℕ) :
    lam * m.choose t * q ^ t / L.choose t ≤ lam * (m * q).choose t / L.choose t := by
  refine Nat.div_le_div_right ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left lam (BlockDesign.choose_mul_pow_le_choose_mul m q t)

/-- Equivalence between `t-(m, 1, L, lam)` group divisible designs (`q = 1`, singleton groups
`g = id`) and `t-(m, L, lam)` designs when `t ≤ m`. -/
theorem tGDD_groupSize_one_iff_isTDesign {X : Type*} [Fintype X] {t m L lam : ℕ} (htm : t ≤ m)
    {B : Finset (Finset X)} :
    B.IsTGDD t m 1 L lam (id : X → X) ↔ B.IsTDesign t m L lam :=
  Finset.isTGDD_one_id_iff htm

/-- Canonical `Fin m × Fin q` coordinate representation of any `t-(m, q, L, lam)` group divisible
design: `X` and `ι` admit bijections with `Fin m × Fin q` and `Fin m` intertwining `g` with
`Prod.fst` and transporting `B` to a `t-(m, q, L, lam)` group divisible design on
`Fin m × Fin q`. -/
theorem tGDD_exists_prod_repr {X ι : Type*} [Fintype X] [Fintype ι]
    {t m q L lam : ℕ} {g : X → ι} {B : Finset (Finset X)} (hB : B.IsTGDD t m q L lam g) :
    ∃ (eX : Fin m × Fin q ≃ X) (eι : Fin m ≃ ι),
      (∀ p : Fin m × Fin q, g (eX p) = eι p.1) ∧
        (B.map (Finset.mapEmbedding eX.symm.toEmbedding).toEmbedding).IsTGDD
          t m q L lam Prod.fst := by
  classical
  have hB' : BlockDesign.IsTGDD t m q L lam g (fun β : ↥B ↦ β.1) := Finset.isTGDD_def.mp hB
  obtain ⟨eX, eι, hcompat⟩ :=
    BlockDesign.exists_equiv_prod_of_card_fiber hB'.card_groups hB'.card_fiber
  refine ⟨eX, eι, hcompat, ?_⟩
  have hsymm : ∀ x : X, (eX.symm x).1 = eι.symm (g x) := fun x ↦ by
    apply eι.injective
    rw [eι.apply_symm_apply, ← hcompat (eX.symm x), eX.apply_symm_apply]
  exact (Finset.isTGDD_map_iff eX.symm eι.symm hsymm).mpr hB

/-- Existence of a simple `t-(m, q, L, lam)` group divisible design on `(X, g)` with `m` groups of
size `q` is equivalent to existence on `(Fin m × Fin q, Prod.fst)`. -/
theorem exists_isTGDD_iff_fin_prod {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    {g : X → ι} {t m q L lam : ℕ} (hm : Fintype.card ι = m)
    (hfib : ∀ i : ι, #(Finset.univ.filter fun x : X ↦ g x = i) = q) :
    (∃ B : Finset (Finset X), B.IsTGDD t m q L lam g) ↔
      ∃ B' : Finset (Finset (Fin m × Fin q)), B'.IsTGDD t m q L lam Prod.fst :=
  Finset.isTGDD_iff_exists_fin_prod hm hfib

/-- Explicit four-block `2-(3, 2, 3, 1)` group divisible design on `Fin 3 × Fin 2` obtained as the
image of the dual blocks of the `OA(4, 3, 2, 2)` cross-resolvable design. -/
@[nolint defsWithUnderscore]
noncomputable def example3GDD : Finset (Finset (Fin 3 × Fin 2)) :=
  Finset.univ.image (BlockDesign.dualBlocks (BlockDesign.oaToBlocks Matrix.oaFourThreeTwo))

/-- Definitional unfolding of `example3GDD`. -/
theorem example3GDD_def :
    example3GDD = Finset.univ.image
      (BlockDesign.dualBlocks (BlockDesign.oaToBlocks Matrix.oaFourThreeTwo)) := by
  rfl

/-- `example3GDD` is a `2-(3, 2, 3, 1)` group divisible design on `Fin 3 × Fin 2`. -/
theorem isTGDD_example3GDD : example3GDD.IsTGDD 2 3 2 3 1 Prod.fst :=
  BlockDesign.isTGDD_dualBlocks_oaFourThreeTwo.isTGDD_image_of_lam_eq_one

/-- `example3GDD` has exactly `4` blocks. -/
theorem card_example3GDD : #example3GDD = 4 := by
  rw [isTGDD_example3GDD.card_blocks_eq]
  decide

/-- Mohácsy asymptotic existence of `t`-GDDs: for `1 ≤ t ≤ L ≤ m`, there exists `q₀ > 0` such that
for all `q ≥ q₀`, a simple `t-(m, q, L, 1)` group divisible design on `Fin m × Fin q` exists iff
`(L - i).choose (t - i) ∣ q ^ (t - i) * (m - i).choose (t - i)` for all `i < t`. -/
theorem lemma_mohacsy_gdd_existence {t L m : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) (hLm : L ≤ m) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀,
      (∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD t m q L 1 Prod.fst) ↔
        ∀ i < t, (L - i).choose (t - i) ∣ q ^ (t - i) * (m - i).choose (t - i) :=
  BlockDesign.mohacsy_exists_isTGDD ht htL hLm

/-! ### 3. Cross-resolvable designs, dual GDD correspondence, and orthogonal arrays -/

/-- Involution of dual designs: taking `BlockDesign.dualBlocks` twice recovers the original block
family. -/
theorem dualBlocks_involution {γ V : Type*} [Fintype γ] [Fintype V] (A : γ → Finset V) :
    BlockDesign.dualBlocks (BlockDesign.dualBlocks A) = A :=
  BlockDesign.dualBlocks_dualBlocks A

/-- Explicit `2-(4, 2, 6, 3, 1)` cross-resolvable design on `Fin 4` with `6` blocks in `3`
parallel classes generated by `Matrix.oaFourThreeTwo`. -/
theorem example4CrossResolvable :
    BlockDesign.IsTCrossResolvable 2 4 2 6 3 1 Prod.fst
      (BlockDesign.oaToBlocks Matrix.oaFourThreeTwo) :=
  BlockDesign.isTCrossResolvable_oaToBlocks_oaFourThreeTwo

/-- Dual `2-(3, 2, 3, 1)` group divisible design of the `2-(4, 2, 6, 3, 1)` cross-resolvable
design `BlockDesign.oaToBlocks Matrix.oaFourThreeTwo`. -/
theorem example4CrossResolvable_dual :
    BlockDesign.IsTGDD 2 3 2 3 1 Prod.fst
      (BlockDesign.dualBlocks (BlockDesign.oaToBlocks Matrix.oaFourThreeTwo)) :=
  BlockDesign.isTGDD_dualBlocks_oaFourThreeTwo

/-- Cross-resolvable duality: the dual design `BlockDesign.dualBlocks A` of any
`t-(v, k, Γ, m, lam)` cross-resolvable design `(p, A)` is a `t-(m, v / k, m, lam)` group divisible
design. -/
theorem lemma_crossResolvable_dual_isTGDD {V γ ι : Type*} [Fintype V] [Fintype γ] [Fintype ι]
    {t v k Γ m lam : ℕ} {p : γ → ι} {A : γ → Finset V}
    (h : BlockDesign.IsTCrossResolvable t v k Γ m lam p A) :
    BlockDesign.IsTGDD t m (v / k) m lam p (BlockDesign.dualBlocks A) :=
  h.isTGDD_dualBlocks

/-- Explicit `OA_1(3, 2, 2)` orthogonal array on `4` rows, `3` columns, and binary alphabet
`Fin 2`. -/
theorem example5OA : Matrix.oaFourThreeTwo.IsOrthogonalArray 1 3 2 2 :=
  Matrix.isOrthogonalArray_oaFourThreeTwo

/-- Explicit round-trip identity recovering `Matrix.oaFourThreeTwo` via `BlockDesign.blocksToOA`
from its `2-(4, 2, 6, 3, 1)` cross-resolvable block family. -/
theorem example6_blocksToOA_oaToBlocks :
    BlockDesign.blocksToOA (BlockDesign.oaToBlocks Matrix.oaFourThreeTwo) =
      Matrix.oaFourThreeTwo :=
  Matrix.ext fun r i ↦
    (BlockDesign.blocksToOA_apply_eq_iff example4CrossResolvable.isResolvable r i _).mpr
      (BlockDesign.mem_oaToBlocks_iff.mpr rfl)

/-- Parameter identities for cross-resolvable designs: in any `t-(v, k, Γ, m, lam)`
cross-resolvable design with `1 ≤ t`, setting `q = v / k` yields `v = lam * q ^ t`,
`k = lam * q ^ (t - 1)`, and `Γ = m * q`. -/
theorem crossResolvable_params_eq {V γ ι : Type*} [Fintype V] [Fintype γ] [Fintype ι]
    {t v k Γ m lam : ℕ} {p : γ → ι} {A : γ → Finset V}
    (h : BlockDesign.IsTCrossResolvable t v k Γ m lam p A) (ht : 1 ≤ t) :
    v = lam * (v / k) ^ t ∧ k = lam * (v / k) ^ (t - 1) ∧ Γ = m * (v / k) := by
  have hdual := h.isTGDD_dualBlocks
  have hmul := hdual.card_blocks_mul_choose_eq
  rw [h.isResolvable.card_ground] at hmul
  have hch_pos : 0 < m.choose t := Nat.choose_pos h.t_le_classes
  have hv_eq : v = lam * (v / k) ^ t :=
    Nat.eq_of_mul_eq_mul_right hch_pos (hmul.trans (by ring))
  have hvk : (v / k) * k = v := Nat.div_mul_cancel h.isResolvable.blockSize_dvd
  have hpow : (v / k) ^ t = (v / k) * (v / k) ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ, mul_comm]
  have hk_mul : (v / k) * k = (v / k) * (lam * (v / k) ^ (t - 1)) := by
    calc
      (v / k) * k = v := hvk
      _ = lam * (v / k) ^ t := hv_eq
      _ = lam * ((v / k) * (v / k) ^ (t - 1)) := by rw [hpow]
      _ = (v / k) * (lam * (v / k) ^ (t - 1)) := by ring
  have hk_eq : k = lam * (v / k) ^ (t - 1) :=
    Nat.eq_of_mul_eq_mul_left h.isResolvable.pos_div hk_mul
  exact ⟨hv_eq, hk_eq, h.isResolvable.card_blocks_eq⟩

/-- Canonical equivalence between `t-(lam * q ^ t, lam * q ^ (t - 1), m * q, m, lam)`
cross-resolvable designs `(Prod.fst, A)` and strength-`t` orthogonal arrays `OA_lam(m, q, t)`. -/
@[nolint defsWithUnderscore]
noncomputable def crossResolvableEquivOA {V ι α : Type*} [Fintype V] [Fintype ι]
    [Fintype α] {lam m q t : ℕ} (hV : Fintype.card V = lam * q ^ t) (hι : Fintype.card ι = m)
    (hα : Fintype.card α = q) (hq : 2 ≤ q) (ht : 1 ≤ t) :
    {A : ι × α → Finset V //
      BlockDesign.IsTCrossResolvable t (lam * q ^ t) (lam * q ^ (t - 1)) (m * q) m lam Prod.fst A} ≃
      {M : Matrix V ι α // M.IsOrthogonalArray lam m q t} :=
  BlockDesign.crossResolvableEquivOA hV hι hα hq ht

@[simp]
theorem crossResolvableEquivOA_apply {V ι α : Type*} [Fintype V] [Fintype ι] [Fintype α]
    [Nonempty α] {lam m q t : ℕ} (hV : Fintype.card V = lam * q ^ t) (hι : Fintype.card ι = m)
    (hα : Fintype.card α = q) (hq : 2 ≤ q) (ht : 1 ≤ t)
    (A : {A : ι × α → Finset V // BlockDesign.IsTCrossResolvable t (lam * q ^ t)
      (lam * q ^ (t - 1)) (m * q) m lam Prod.fst A}) :
    (crossResolvableEquivOA hV hι hα hq ht A).1 = BlockDesign.blocksToOA A.1 :=
  BlockDesign.crossResolvableEquivOA_apply hV hι hα hq ht A

@[simp]
theorem crossResolvableEquivOA_symm_apply {V ι α : Type*} [Fintype V] [Fintype ι] [Fintype α]
    {lam m q t : ℕ} (hV : Fintype.card V = lam * q ^ t) (hι : Fintype.card ι = m)
    (hα : Fintype.card α = q) (hq : 2 ≤ q) (ht : 1 ≤ t)
    (M : {M : Matrix V ι α // M.IsOrthogonalArray lam m q t}) :
    ((crossResolvableEquivOA hV hι hα hq ht).symm M).1 = BlockDesign.oaToBlocks M.1 :=
  BlockDesign.crossResolvableEquivOA_symm_apply hV hι hα hq ht M

/-- Joint concrete non-vacuity witness instantiating a simple `2-(4, 3, 2)` design, an indexed
repeated-block `2-(4, 2, 2)` design (where no simple `2-(4, 2, 2)` design exists), the four-block
`2-(3, 2, 3, 1)` group divisible design, the `2-(4, 2, 6, 3, 1)` cross-resolvable design, and the
`OA_1(3, 2, 2)` orthogonal array. -/
theorem combinatorialDesigns_nonvacuity :
    ((Finset.univ : Finset (Fin 4)).powersetCard 3).IsTDesign 2 4 3 2 ∧
      (∃ (β : Type) (_ : Fintype β) (B : β → Finset (Fin 4)), IsIndexedTDesign 2 4 2 2 B) ∧
      (¬ ∃ B : Finset (Finset (Fin 4)), B.IsTDesign 2 4 2 2) ∧
      example3GDD.IsTGDD 2 3 2 3 1 Prod.fst ∧
      #example3GDD = 4 ∧
      BlockDesign.IsTCrossResolvable 2 4 2 6 3 1 Prod.fst
        (BlockDesign.oaToBlocks Matrix.oaFourThreeTwo) ∧
      Matrix.oaFourThreeTwo.IsOrthogonalArray 1 3 2 2 :=
  ⟨Finset.isTDesign_powersetCard_three_fin_four,
    exists_indexedTDesign_same (by decide),
    (lemma_keevash_simple_same_disproof (by decide) (by decide)).2,
    isTGDD_example3GDD,
    card_example3GDD,
    example4CrossResolvable,
    example5OA⟩

end Papers.arxiv_2310_20239
