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

public import Papers.arxiv_2305_17541.LowerBound
public import Papers.arxiv_2305_17541.TrivialBounds
public import Papers.arxiv_2305_17541.UpperBoundLabels

import TauCeti.Order.Chain

/-!
# The Upper Bound and Sharpness Under Sparsity

This module formalizes Theorem 3 (`\label{UB}`) from Section 6 (The Upper Bound) and the
two-sided Abstract cardinality bounds of Todd Bichoupan, *"Minimal Posets with Prescribed Maximal
Chain Cardinalities"* (`arXiv:2305.17541v1`):

1. **Small-cardinality bound (`S.card ≤ 3`) and two-sided Abstract bounds**:
   combining Theorem 1 (`\label{LB}`) with `n - 1 = Nat.clog 2 n` for `1 ≤ n ≤ 3` yields
   `sup_add_clog_card_maxChainCardMultiset_le` and `sup_add_card_sub_one_le_of_card_le_three`,
   while combining Theorem 1 with `TrivialUpperPoset S` yields the general two-sided bounds
   `S.sup + Nat.clog 2 S.card ≤ Fintype.card P ≤ S.sup + S.card - 1` for every minimal-cardinality
   poset `P` realizing a nonempty multiset `S` of positive integers
   (`IsMinCardPosetFor.card_le_sup_add_card_sub_one`, `IsMinCardPosetFor.bounds`).
2. **Exhaustion of `nonSpineLabels`**:
   under the sparsity hypothesis and `Fintype.card P ≤ S.sup + S.card - 2` (`4 ≤ S.card`), every
   non-spine label lies in `outMinLabels M t ∪ inMaxLabels M t` (`nonSpineLabels_subset_union`),
   which combined with `chainLabel_injOn_erase` and `combined_label_card_le` from
   `UpperBoundLabels` yields the contradiction `n - 1 ≤ |L_O ∪ L_I| ≤ |X| ≤ n - 2`.
3. **Main upper bound and sharpness (`\label{UB}`)**:
   `sup_add_card_sub_one_le_of_sparse`, `isMinCardPosetFor_trivialUpperPoset_of_sparse`, and the
   concrete `n = 4` joint non-vacuity witness `figSparseUBMultiset := {1, 6, 9, 10}` realized by
   `TrivialUpperPoset figSparseUBMultiset` of cardinality `13 = 10 + 4 - 1`.

## Main declarations

- `Papers.«arxiv-2305.17541».sup_add_clog_card_maxChainCardMultiset_le`,
  `Papers.«arxiv-2305.17541».sup_add_card_sub_one_le_of_card_le_three`,
  `Papers.«arxiv-2305.17541».IsMinCardPosetFor.card_le_sup_add_card_sub_one`,
  `Papers.«arxiv-2305.17541».IsMinCardPosetFor.bounds`
- `Papers.«arxiv-2305.17541».sup_add_card_sub_one_le_of_sparse`,
  `Papers.«arxiv-2305.17541».isMinCardPosetFor_trivialUpperPoset_of_sparse`
- `Papers.«arxiv-2305.17541».figSparseUBMultiset`,
  `Papers.«arxiv-2305.17541».figSparseUBMultiset_def`,
  `Papers.«arxiv-2305.17541».card_trivialUpperPoset_figSparseUB`,
  `Papers.«arxiv-2305.17541».isMinCardPosetFor_trivialUpperPoset_figSparseUB`

## Source correspondence

- `arXiv:2305.17541v1`, Abstract (`main.tex:26`):
  `IsMinCardPosetFor.card_le_sup_add_card_sub_one`, `IsMinCardPosetFor.bounds`.
- `arXiv:2305.17541v1`, Section 6 (The Upper Bound), Theorem 3 (`\label{UB}`):
  `sup_add_card_sub_one_le_of_sparse`, `isMinCardPosetFor_trivialUpperPoset_of_sparse`.
-/

public section

open Finset Function

namespace Papers.arxiv_2305_17541

/-! ### Small-Cardinality Case (`S.card ≤ 3`) and Two-Sided Abstract Bounds -/

section SmallCase

/-- Combined ceiling-logarithm lower bound: for every finite partial order `P`,
`(maxChainCardMultiset P).sup + Nat.clog 2 (maxChainCardMultiset P).card ≤ Fintype.card P`. -/
theorem sup_add_clog_card_maxChainCardMultiset_le (P : Type*) [PartialOrder P] [Fintype P] :
    (maxChainCardMultiset P).sup + Nat.clog 2 (maxChainCardMultiset P).card ≤
      Fintype.card P := by
  have hsup := sup_maxChainCardMultiset_le_card P
  have hclog := clog_card_maxChainCardMultiset_le P
  omega

/-- For any finite partial order `P` whose maximal-chain cardinality multiset `S` has
`S.card ≤ 3`, `S.sup + S.card - 1 ≤ Fintype.card P`. -/
theorem sup_add_card_sub_one_le_of_card_le_three {P : Type*} [PartialOrder P] [Fintype P]
    {S : Multiset ℕ} (hP : maxChainCardMultiset P = S) (hcard : S.card ≤ 3) :
    S.sup + S.card - 1 ≤ Fintype.card P := by
  have hne : S ≠ 0 := hP ▸ maxChainCardMultiset_ne_zero
  have hpos : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne)
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  have hclog : S.card - 1 = Nat.clog 2 S.card := by
    rcases hcases with h | h | h <;> rw [h] <;> decide
  have hlb := hP ▸ sup_add_clog_card_maxChainCardMultiset_le P
  omega

/-- Upper bound on the cardinality of any minimal-cardinality poset `P` realizing a nonempty
multiset `S` of positive integers (`arXiv:2305.17541v1`, Abstract):
`Fintype.card P ≤ S.sup + S.card - 1`. -/
theorem IsMinCardPosetFor.card_le_sup_add_card_sub_one {P : Type*} [PartialOrder P] [Fintype P]
    {S : Multiset ℕ} (hP : IsMinCardPosetFor P S) (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x) :
    Fintype.card P ≤ S.sup + S.card - 1 := by
  have hle := hP.card_le (TrivialUpperPoset S) (maxChainCardMultiset_trivialUpperPoset hS hpos)
  rwa [card_trivialUpperPoset hS] at hle

/-- Two-sided cardinality bounds for any minimal-cardinality poset `P` realizing a nonempty
multiset `S` of positive integers (`arXiv:2305.17541v1`, Abstract):
`S.sup + Nat.clog 2 S.card ≤ Fintype.card P ∧ Fintype.card P ≤ S.sup + S.card - 1`. -/
theorem IsMinCardPosetFor.bounds {P : Type*} [PartialOrder P] [Fintype P]
    {S : Multiset ℕ} (hP : IsMinCardPosetFor P S) (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x) :
    S.sup + Nat.clog 2 S.card ≤ Fintype.card P ∧ Fintype.card P ≤ S.sup + S.card - 1 := by
  refine ⟨?_, hP.card_le_sup_add_card_sub_one hS hpos⟩
  have hlb := sup_add_clog_card_maxChainCardMultiset_le P
  rwa [hP.maxChainCardMultiset_eq] at hlb

end SmallCase

/-! ### Exhaustion of `nonSpineLabels` Under Sparsity -/

section UpperBoundProof

private theorem card_filter_le_eq (m b : ℕ) (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    (Finset.univ.filter fun k : Fin m ↦ k.1 ≤ b - 1).card = b := by
  conv_rhs => rw [← Finset.card_range b]
  refine Finset.card_bij (fun k _ ↦ k.1)
    (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ by
      have hrb : r < b := Finset.mem_range.mp hr
      exact ⟨⟨r, lt_of_lt_of_le hrb hbm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩)

private theorem card_filter_ge_eq (m c : ℕ) (hc1 : 1 ≤ c) (hcm : c ≤ m) :
    (Finset.univ.filter fun k : Fin m ↦ c - 1 ≤ k.1).card = m + 1 - c := by
  conv_rhs => rw [← Finset.card_range (m + 1 - c)]
  refine Finset.card_bij (fun k _ ↦ k.1 - (c - 1))
    (fun k hk ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_filter.mp hk).2
      have := k.isLt
      omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := (Finset.mem_filter.mp hk₁).2
      have := (Finset.mem_filter.mp hk₂).2
      exact Fin.ext (by omega))
    (fun r hr ↦ by
      have hrr : r < m + 1 - c := Finset.mem_range.mp hr
      refine ⟨⟨c - 1 + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only
        omega
      · dsimp only
        omega)

private theorem sparsity_sdiff_eq_zero_one {m n Xcard a b c d q r s x y z w v : ℕ}
    (hn4 : 4 ≤ n) (hbc : b < c) (hcd : c < d) (hd : d ≤ m + 1)
    (hq : q = a + (m + 1 - c) + (x + y)) (hr : r = b + (m + 1 - d) + (y + z))
    (hs : s = a + (m + 1 - d) + (w + v)) (hqm : q ≤ m) (hrm : r ≤ m) (hsm : s ≤ m)
    (hy : y ≤ c - b - 1) (hX : w + (x + y + z) ≤ Xcard) (hXn : Xcard ≤ n - 2)
    (hsp : m - s ≥ (m - q) + (m - r) + n - 3) (hpos : 1 ≤ w + v) :
    w = 0 ∧ v = 1 := by
  omega

private theorem nonSpineLabels_subset_union {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {m : ℕ} {M : Finset P} (hM : M ∈ maximalChains P) (hMcard : M.card = m)
    (hm : m = (maxChainCardMultiset P).sup)
    (hNodup : (maxChainCardMultiset P).Nodup)
    (hn4 : 4 ≤ (maxChainCardMultiset P).card)
    (hSparse : ∀ a ∈ maxChainCardMultiset P, ∀ b ∈ maxChainCardMultiset P,
      ∀ c ∈ maxChainCardMultiset P, a < b → b < c →
        (maxChainCardMultiset P).sup - a ≥
          ((maxChainCardMultiset P).sup - b) + ((maxChainCardMultiset P).sup - c) +
            (maxChainCardMultiset P).card - 3)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hXcard : (Finset.univ \ M).card ≤ (maxChainCardMultiset P).card - 2) :
    nonSpineLabels M t ⊆ outMinLabels M t ∪ inMaxLabels M t := by
  classical
  intro p hp
  by_contra hpL
  rw [Finset.mem_union] at hpL
  push Not at hpL
  obtain ⟨hpO, hpI⟩ := hpL
  let a := p.1
  let d := p.2
  have had : (a, d) ∈ nonSpineLabels M t := by simpa [a, d] using hp
  let F₁ := (nonSpineLabels M t).filter (fun q ↦ q.1 = a)
  have hadF₁ : (a, d) ∈ F₁ := Finset.mem_filter.mpr ⟨had, rfl⟩
  let S₁ := F₁.image Prod.snd
  have hS₁ne : S₁.Nonempty := ⟨d, Finset.mem_image.mpr ⟨(a, d), hadF₁, rfl⟩⟩
  let c := S₁.min' hS₁ne
  obtain ⟨q₁, hq₁F₁, hq₁c⟩ := Finset.mem_image.mp (S₁.min'_mem hS₁ne)
  have hq₁_mem := Finset.mem_filter.mp hq₁F₁
  have hac_mem : (a, c) ∈ nonSpineLabels M t := by
    have : q₁ = (a, c) := Prod.ext hq₁_mem.2 hq₁c
    exact this ▸ hq₁_mem.1
  have hac_outMin : (a, c) ∈ outMinLabels M t := by
    refine mem_outMinLabels_iff.mpr ⟨hac_mem, fun q hq hqa ↦ ?_⟩
    exact not_lt_of_ge
      (S₁.min'_le q.2 (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqa⟩, rfl⟩))
  have hcd_le : c ≤ d := S₁.min'_le d (Finset.mem_image.mpr ⟨(a, d), hadF₁, rfl⟩)
  have hcd : c < d := lt_of_le_of_ne hcd_le fun h ↦
    hpO ((Prod.ext rfl h : (a, c) = p) ▸ hac_outMin)
  let F₂ := (nonSpineLabels M t).filter (fun q ↦ q.2 = d)
  have hadF₂ : (a, d) ∈ F₂ := Finset.mem_filter.mpr ⟨had, rfl⟩
  let S₂ := F₂.image Prod.fst
  have hS₂ne : S₂.Nonempty := ⟨a, Finset.mem_image.mpr ⟨(a, d), hadF₂, rfl⟩⟩
  let b := S₂.max' hS₂ne
  obtain ⟨q₂, hq₂F₂, hq₂b⟩ := Finset.mem_image.mp (S₂.max'_mem hS₂ne)
  have hq₂_mem := Finset.mem_filter.mp hq₂F₂
  have hbd_mem : (b, d) ∈ nonSpineLabels M t := by
    have : q₂ = (b, d) := Prod.ext hq₂b hq₂_mem.2
    exact this ▸ hq₂_mem.1
  have hbd_inMax : (b, d) ∈ inMaxLabels M t := by
    refine mem_inMaxLabels_iff.mpr ⟨hbd_mem, fun q hq hqd ↦ ?_⟩
    exact not_lt_of_ge
      (S₂.le_max' q.1 (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqd⟩, rfl⟩))
  have hab_le : a ≤ b := S₂.le_max' a (Finset.mem_image.mpr ⟨(a, d), hadF₂, rfl⟩)
  have hab : a < b := lt_of_le_of_ne hab_le fun h ↦
    hpI ((Prod.ext h.symm rfl : (b, d) = p) ▸ hbd_inMax)
  obtain ⟨C₁, hC₁er, hC₁lab⟩ := mem_nonSpineLabels_iff.mp hac_mem
  obtain ⟨C₂, hC₂er, hC₂lab⟩ := mem_nonSpineLabels_iff.mp hbd_mem
  obtain ⟨C₃, hC₃er, hC₃lab⟩ := mem_nonSpineLabels_iff.mp had
  obtain ⟨hC₁M, hC₁m⟩ := Finset.mem_erase.mp hC₁er
  obtain ⟨hC₂M, hC₂m⟩ := Finset.mem_erase.mp hC₂er
  obtain ⟨hC₃M, hC₃m⟩ := Finset.mem_erase.mp hC₃er
  have ha₁ : chainOutIndex M t C₁ = a := by simpa [chainLabel_fst] using congrArg Prod.fst hC₁lab
  have hc₁ : chainInIndex M t C₁ = c := by simpa [chainLabel_snd] using congrArg Prod.snd hC₁lab
  have hb₂ : chainOutIndex M t C₂ = b := by simpa [chainLabel_fst] using congrArg Prod.fst hC₂lab
  have hd₂ : chainInIndex M t C₂ = d := by simpa [chainLabel_snd] using congrArg Prod.snd hC₂lab
  have ha₃ : chainOutIndex M t C₃ = a := by simpa [chainLabel_fst] using congrArg Prod.fst hC₃lab
  have hd₃ : chainInIndex M t C₃ = d := by simpa [chainLabel_snd] using congrArg Prod.snd hC₃lab
  have hd_le_m1 : d ≤ m + 1 := hd₃ ▸ chainInIndex_le M t C₃
  have hc_le_m : c ≤ m := by omega
  have hb_pos : 0 < b := by omega
  have hbc : b < c := by
    have hexOut : ∃ j : Fin m, ∃ y ∈ C₂, t j ∈ C₂ ∧ IsOutEdge P (M : Set P) (t j) y := by
      by_contra hnot
      have := chainOutIndex_eq_zero_of_not_exists hnot
      omega
    obtain ⟨j, y, hyC₂, htjC₂, hout⟩ := hexOut
    have hjb := chainOutIndex_eq_add_one_of_isOutEdge hM hNoSplit hC₂m htjC₂ hyC₂ hout
    have hexIn : ∃ i : Fin m, ∃ z ∈ C₁, t i ∈ C₁ ∧ IsInEdge P (M : Set P) z (t i) := by
      by_contra hnot
      have := chainInIndex_eq_succ_of_not_exists hnot
      omega
    obtain ⟨i, z, hzC₁, htiC₁, hin⟩ := hexIn
    have hic := chainInIndex_eq_add_one_of_isInEdge hM hNoSplit hC₁m htiC₁ hzC₁ hin
    have hjlti := out_index_lt_in_index_of_no_splitting hM hNoSplit ht hin hout
    omega
  have hC₁_lt_m : C₁.card < m := lt_of_le_of_ne
    (hm ▸ Multiset.le_sup (mem_maxChainCardMultiset_iff.mpr ⟨C₁, hC₁m, rfl⟩))
    (hMcard ▸ card_ne_of_nodup_maximalChains hNodup hC₁m hM hC₁M)
  have hC₂_lt_m : C₂.card < m := lt_of_le_of_ne
    (hm ▸ Multiset.le_sup (mem_maxChainCardMultiset_iff.mpr ⟨C₂, hC₂m, rfl⟩))
    (hMcard ▸ card_ne_of_nodup_maximalChains hNodup hC₂m hM hC₂M)
  have hC₃_lt_m : C₃.card < m := lt_of_le_of_ne
    (hm ▸ Multiset.le_sup (mem_maxChainCardMultiset_iff.mpr ⟨C₃, hC₃m, rfl⟩))
    (hMcard ▸ card_ne_of_nodup_maximalChains hNodup hC₃m hM hC₃M)
  have hf1 := card_maximalChain_eq_index_formula hM hNoSplit ht hC₁m hC₁M
  have hf2 := card_maximalChain_eq_index_formula hM hNoSplit ht hC₂m hC₂M
  have hf3 := card_maximalChain_eq_index_formula hM hNoSplit ht hC₃m hC₃M
  rw [ha₁, hc₁] at hf1; rw [hb₂, hd₂] at hf2; rw [ha₃, hd₃] at hf3
  have hsdiff₁_pos : 1 ≤ (C₁ \ M).card :=
    Finset.card_pos.mpr (sdiff_nonempty_of_ne_maximalChains hM hC₁m hC₁M)
  have hsdiff₂_pos : 1 ≤ (C₂ \ M).card :=
    Finset.card_pos.mpr (sdiff_nonempty_of_ne_maximalChains hM hC₂m hC₂M)
  have hsdiff₃_pos : 1 ≤ (C₃ \ M).card :=
    Finset.card_pos.mpr (sdiff_nonempty_of_ne_maximalChains hM hC₃m hC₃M)
  have hsubX₁ : (C₁ \ M).card ≤ (Finset.univ \ M).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  have hsubX₂ : (C₂ \ M).card ≤ (Finset.univ \ M).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  have hsubX₃ : (C₃ \ M).card ≤ (Finset.univ \ M).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  have hmS : m ∈ maxChainCardMultiset P := hm ▸ sup_mem_of_ne_zero maxChainCardMultiset_ne_zero
  have hC₁S : C₁.card ∈ maxChainCardMultiset P := mem_maxChainCardMultiset_iff.mpr ⟨C₁, hC₁m, rfl⟩
  have hC₂S : C₂.card ∈ maxChainCardMultiset P := mem_maxChainCardMultiset_iff.mpr ⟨C₂, hC₂m, rfl⟩
  have hC₃S : C₃.card ∈ maxChainCardMultiset P := mem_maxChainCardMultiset_iff.mpr ⟨C₃, hC₃m, rfl⟩
  have hC₁₃_ne : C₁ ≠ C₃ := fun h ↦ by subst h; omega
  have hC₂₃_ne : C₂ ≠ C₃ := fun h ↦ by subst h; omega
  have hC₁₂_ne : C₁ ≠ C₂ := fun h ↦ by subst h; omega
  have hsq : C₃.card < C₁.card := by
    rcases lt_or_gt_of_ne (card_ne_of_nodup_maximalChains hNodup hC₃m hC₁m hC₁₃_ne.symm) with
        hlt | hgt
    · exact hlt
    · have hsp := hSparse C₁.card hC₁S C₃.card hC₃S m hmS hgt hC₃_lt_m
      rw [← hm] at hsp
      omega
  have hsr : C₃.card < C₂.card := by
    rcases lt_or_gt_of_ne (card_ne_of_nodup_maximalChains hNodup hC₃m hC₂m hC₂₃_ne.symm) with
        hlt | hgt
    · exact hlt
    · have hsp := hSparse C₂.card hC₂S C₃.card hC₃S m hmS hgt hC₃_lt_m
      rw [← hm] at hsp
      omega
  have hsp_sqr :
      m - C₃.card ≥ (m - C₁.card) + (m - C₂.card) + (maxChainCardMultiset P).card - 3 := by
    rcases lt_or_gt_of_ne (card_ne_of_nodup_maximalChains hNodup hC₁m hC₂m hC₁₂_ne) with
        hqr | hrq
    · have := hSparse C₃.card hC₃S C₁.card hC₁S C₂.card hC₂S hsq hqr
      rwa [← hm] at this
    · have := hSparse C₃.card hC₃S C₂.card hC₂S C₁.card hC₁S hsr hrq
      rw [← hm] at this
      omega
  let X₁ := C₁ \ M
  let X₂ := C₂ \ M
  let X₃ := C₃ \ M
  let x := (X₁ \ X₂).card
  let y := (X₁ ∩ X₂).card
  let z := (X₂ \ X₁).card
  let w := (X₃ \ (X₁ ∪ X₂)).card
  let v := (X₃ ∩ (X₁ ∪ X₂)).card
  have hX₁_eq : X₁.card = x + y := (Finset.card_sdiff_add_card_inter X₁ X₂).symm
  have hX₂_eq : X₂.card = y + z := by
    have := Finset.card_sdiff_add_card_inter X₂ X₁
    rw [Finset.inter_comm] at this
    omega
  have hX₁₂_eq : (X₁ ∪ X₂).card = x + y + z := by
    have := Finset.card_union_add_card_inter X₁ X₂
    omega
  have hX₃_eq : X₃.card = w + v := (Finset.card_sdiff_add_card_inter X₃ (X₁ ∪ X₂)).symm
  have hU_sub : (X₁ ∪ X₂) ∪ X₃ ⊆ Finset.univ \ M := by
    intro u hu
    rw [Finset.mem_union, Finset.mem_union] at hu
    rcases hu with (hu | hu) | hu <;>
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩
  have htotal_le : w + (x + y + z) ≤ (Finset.univ \ M).card := by
    have hdisj : Disjoint (X₁ ∪ X₂) (X₃ \ (X₁ ∪ X₂)) := disjoint_sdiff_self_right
    have hunion : (X₁ ∪ X₂) ∪ X₃ = (X₁ ∪ X₂) ∪ (X₃ \ (X₁ ∪ X₂)) :=
      (Finset.union_sdiff_self_eq_union).symm
    have hc := Finset.card_union_of_disjoint hdisj
    rw [← hunion, hX₁₂_eq] at hc
    have hle := Finset.card_le_card hU_sub
    omega
  have hy_bound : y ≤ c - b - 1 := by
    by_cases hy0 : y = 0
    · omega
    · have hUne : (X₁ ∩ X₂).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hy0)
      let I_lo := (Finset.univ.filter fun k : Fin m ↦ k.1 ≤ b - 1).map t.toEmbedding
      let I_hi := (Finset.univ.filter fun k : Fin m ↦ c - 1 ≤ k.1).map t.toEmbedding
      let K := I_lo ∪ (X₁ ∩ X₂) ∪ I_hi
      have hU_gt : ∀ u ∈ X₁ ∩ X₂, t ⟨b - 1, by omega⟩ < u := fun u hu ↦ by
        obtain ⟨huC₂, huM⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2
        have := mem_sdiff_chain_gt_outEdge hM hNoSplit ht hC₂m huC₂ huM (hb₂ ▸ hb_pos)
        simpa only [hb₂] using this
      have hU_lt : ∀ u ∈ X₁ ∩ X₂, u < t ⟨c - 1, by omega⟩ := fun u hu ↦ by
        obtain ⟨huC₁, huM⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1
        have := mem_sdiff_chain_lt_inEdge hM hNoSplit ht hC₁m huC₁ huM (hc₁ ▸ hc_le_m)
        simpa only [hc₁] using this
      have hK_chain : IsChain (· ≤ ·) (K : Set P) := by
        have hlo_lt_U : ∀ a ∈ I_lo, ∀ u ∈ X₁ ∩ X₂, a < u := by
          intro a ha u hu
          rw [Finset.mem_map] at ha
          obtain ⟨k, hk, rfl⟩ := ha
          exact lt_of_le_of_lt (t.monotone (Fin.le_def.mpr (Finset.mem_filter.mp hk).2))
            (hU_gt u hu)
        have hU_lt_hi : ∀ u ∈ X₁ ∩ X₂, ∀ a ∈ I_hi, u < a := by
          intro u hu a ha
          rw [Finset.mem_map] at ha
          obtain ⟨k, hk, rfl⟩ := ha
          exact lt_of_lt_of_le (hU_lt u hu)
            (t.monotone (Fin.le_def.mpr (Finset.mem_filter.mp hk).2))
        have hlo_lt_hi : ∀ a ∈ I_lo, ∀ a' ∈ I_hi, a < a' := by
          intro a ha a' ha'
          rw [Finset.mem_map] at ha ha'
          obtain ⟨k₁, hk₁, rfl⟩ := ha
          obtain ⟨k₂, hk₂, rfl⟩ := ha'
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          exact t.lt_iff_lt.mpr (Fin.lt_def.mpr (by omega))
        have hC₁ch := isChain_of_mem_maximalChains hC₁m
        intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at hu hv
        rcases hu with (hu | hu) | hu <;> rcases hv with (hv | hv) | hv
        · rw [Finset.mem_map] at hu hv
          obtain ⟨k₁, _, rfl⟩ := hu
          obtain ⟨k₂, _, rfl⟩ := hv
          exact (le_total k₁ k₂).imp (t.monotone ·) (t.monotone ·)
        · exact .inl (hlo_lt_U u hu v hv).le
        · exact .inl (hlo_lt_hi u hu v hv).le
        · exact .inr (hlo_lt_U v hv u hu).le
        · exact hC₁ch (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).1
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1 huv
        · exact .inl (hU_lt_hi u hu v hv).le
        · exact .inr (hlo_lt_hi v hv u hu).le
        · exact .inr (hU_lt_hi v hv u hu).le
        · rw [Finset.mem_map] at hu hv
          obtain ⟨k₁, _, rfl⟩ := hu
          obtain ⟨k₂, _, rfl⟩ := hv
          exact (le_total k₁ k₂).imp (t.monotone ·) (t.monotone ·)
      obtain ⟨Cstar, hCstar_m, hKCstar⟩ := exists_mem_maximalChains_subset hK_chain
      have hCstar_ne_M : Cstar ≠ M := by
        intro hEq
        obtain ⟨u, hu⟩ := hUne
        have huM : u ∈ M := hEq ▸ hKCstar (Finset.mem_union_left _ (Finset.mem_union_right _ hu))
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).2 huM
      have hCstar_lt : Cstar.card < m := lt_of_le_of_ne
        (hm ▸ Multiset.le_sup (mem_maxChainCardMultiset_iff.mpr ⟨Cstar, hCstar_m, rfl⟩))
        (hMcard ▸ card_ne_of_nodup_maximalChains hNodup hCstar_m hM hCstar_ne_M)
      have htk_mem : ∀ k : Fin m, t.toEmbedding k ∈ M := fun k ↦ by
        change t k ∈ M
        rw [← Finset.mem_coe, ← ht]
        exact ⟨k, rfl⟩
      have hdisj_lo_U : Disjoint I_lo (X₁ ∩ X₂) := by
        rw [Finset.disjoint_left]
        intro u huI huU
        rw [Finset.mem_map] at huI
        obtain ⟨k, _, rfl⟩ := huI
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp huU).1).2 (htk_mem k)
      have hdisj_loU_hi : Disjoint (I_lo ∪ (X₁ ∩ X₂)) I_hi := by
        rw [Finset.disjoint_left]
        intro u hu huI
        rw [Finset.mem_map] at huI
        obtain ⟨k, hk, rfl⟩ := huI
        rw [Finset.mem_union] at hu
        rcases hu with huI' | huU
        · rw [Finset.mem_map] at huI'
          obtain ⟨k', hk', hk'_eq⟩ := huI'
          have hk'k : k' = k := t.injective hk'_eq
          have h1 := (Finset.mem_filter.mp hk').2
          have h2 := (Finset.mem_filter.mp hk).2
          omega
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp huU).1).2 (htk_mem k)
      have hK_card : K.card = I_lo.card + y + I_hi.card := by
        rw [Finset.card_union_of_disjoint hdisj_loU_hi, Finset.card_union_of_disjoint hdisj_lo_U]
      have hlo_card : I_lo.card = b := by
        rw [Finset.card_map]
        exact card_filter_le_eq m b hb_pos (by omega)
      have hhi_card : I_hi.card = m + 1 - c := by
        rw [Finset.card_map]
        exact card_filter_ge_eq m c (by omega) hc_le_m
      have hKC : K.card ≤ Cstar.card := Finset.card_le_card hKCstar
      omega
  have hf1' : C₁.card = a + (m + 1 - c) + (x + y) := hX₁_eq ▸ hf1
  have hf2' : C₂.card = b + (m + 1 - d) + (y + z) := hX₂_eq ▸ hf2
  have hf3' : C₃.card = a + (m + 1 - d) + (w + v) := hX₃_eq ▸ hf3
  have hsdiff₃_pos' : 1 ≤ w + v := hX₃_eq ▸ hsdiff₃_pos
  have hwv : w = 0 ∧ v = 1 :=
    sparsity_sdiff_eq_zero_one hn4 hbc hcd hd_le_m1 hf1' hf2' hf3'
      hC₁_lt_m.le hC₂_lt_m.le hC₃_lt_m.le hy_bound htotal_le hXcard hsp_sqr hsdiff₃_pos'
  have hX₃_card1 : X₃.card = 1 := by rw [hX₃_eq, hwv.1, hwv.2]
  obtain ⟨xstar, hxstar⟩ := Finset.card_eq_one.mp hX₃_card1
  have hxstar_least : IsLeast ((C₃ \ M : Finset P) : Set P) xstar := by
    change IsLeast (X₃ : Set P) xstar
    rw [hxstar]; simp [IsLeast]
  have hxstar_greatest : IsGreatest ((C₃ \ M : Finset P) : Set P) xstar := by
    change IsGreatest (X₃ : Set P) xstar
    rw [hxstar]; simp [IsGreatest]
  have hX₃_sub : X₃ ⊆ X₁ ∪ X₂ := by
    have h1 : (X₃ \ (X₁ ∪ X₂)).card = 0 := hwv.1
    rwa [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h1
  have hxstar_mem : xstar ∈ X₁ ∪ X₂ := hX₃_sub (hxstar ▸ Finset.mem_singleton_self xstar)
  rw [Finset.mem_union] at hxstar_mem
  rcases hxstar_mem with hx₁ | hx₂
  · obtain ⟨hxC₁, hxM⟩ := Finset.mem_sdiff.mp hx₁
    have hlt_c : xstar < t ⟨c - 1, by omega⟩ := by
      have := mem_sdiff_chain_lt_inEdge hM hNoSplit ht hC₁m hxC₁ hxM (hc₁ ▸ hc_le_m)
      simpa only [hc₁] using this
    rcases greatest_sdiff_witness hM hNoSplit ht hC₃m hxstar_greatest with
        ⟨hm3, hmax⟩ | ⟨j, hj3, hcov⟩
    · exact not_le_of_gt hlt_c (hmax.le_of_ge trivial hlt_c.le)
    · have hc_lt_j : c - 1 < j.1 := by omega
      have htc_lt_tj : t ⟨c - 1, by omega⟩ < t j := t.lt_iff_lt.mpr (Fin.lt_def.mpr hc_lt_j)
      exact hcov.2 hlt_c htc_lt_tj
  · obtain ⟨hxC₂, hxM⟩ := Finset.mem_sdiff.mp hx₂
    have hgt_b : t ⟨b - 1, by omega⟩ < xstar := by
      have := mem_sdiff_chain_gt_outEdge hM hNoSplit ht hC₂m hxC₂ hxM (hb₂ ▸ hb_pos)
      simpa only [hb₂] using this
    rcases least_sdiff_witness hM hNoSplit ht hC₃m hxstar_least with
        ⟨h03, hmin⟩ | ⟨i, hi3, hcov⟩
    · exact not_le_of_gt hgt_b (hmin.le_of_le trivial hgt_b.le)
    · have hi_lt_b : i.1 < b - 1 := by omega
      have hti_lt_tb : t i < t ⟨b - 1, by omega⟩ := t.lt_iff_lt.mpr (Fin.lt_def.mpr hi_lt_b)
      exact hcov.2 hti_lt_tb hgt_b

end UpperBoundProof

/-! ### Section 6 Theorem 3 (`\label{UB}`) and Non-Vacuity Witness -/

section MainTheorems

/-- **Theorem 3 (`\label{UB}`)** of Bichoupan (`arXiv:2305.17541v1`):
for any nonempty finite multiset `S` of positive integers having no repeated elements (`S.Nodup`)
and satisfying the sparsity condition `(S.sup - a) ≥ (S.sup - b) + (S.sup - c) + S.card - 3`
for all `a, b, c ∈ S` with `a < b < c`, every finite partial order `P` with
`maxChainCardMultiset P = S` satisfies `S.sup + S.card - 1 ≤ Fintype.card P`. -/
theorem sup_add_card_sub_one_le_of_sparse {S : Multiset ℕ} (hS : S ≠ 0)
    (hpos : ∀ x ∈ S, 0 < x) (hNodup : S.Nodup)
    (hSparse : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      S.sup - a ≥ (S.sup - b) + (S.sup - c) + S.card - 3)
    (P : Type*) [PartialOrder P] [Fintype P] (hP : maxChainCardMultiset P = S) :
    S.sup + S.card - 1 ≤ Fintype.card P := by
  classical
  by_cases hcard : S.card ≤ 3
  · exact sup_add_card_sub_one_le_of_card_le_three hP hcard
  · have h4 : 4 ≤ S.card := by omega
    by_contra hlt
    have hle : Fintype.card P ≤ S.sup + S.card - 2 := by omega
    have hNoSplit : ∀ x : P, ¬ IsSplittingElement P x :=
      not_isSplittingElement_of_sparse (hP ▸ hNodup) (hP ▸ h4) (by simpa only [hP] using hSparse)
    obtain ⟨M, hM, hMcard⟩ := exists_mem_maximalChains_card_eq_sup (P := P)
    rw [hP] at hMcard
    have hm_pos : 0 < M.card := hMcard ▸ hpos S.sup (sup_mem_of_ne_zero hS)
    have hMne : M.Nonempty := Finset.card_pos.mp hm_pos
    have _ : Nonempty P := ⟨hMne.choose⟩
    let t := chainOrderEmb M (isChain_of_mem_maximalChains hM)
    have ht : Set.range t = (M : Set P) := range_chainOrderEmb M (isChain_of_mem_maximalChains hM)
    have hXcard : (Finset.univ \ M).card ≤ (maxChainCardMultiset P).card - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, hMcard, hP]
      have hMc := M.card_le_univ
      omega
    have hm : M.card = (maxChainCardMultiset P).sup := hMcard.trans (congrArg Multiset.sup hP.symm)
    have hInj : Set.InjOn (chainLabel M t) ((maximalChains P).erase M) :=
      chainLabel_injOn_erase hM rfl hm (hP ▸ hNodup)
        (by simpa only [hP] using hSparse) hNoSplit ht hXcard
    have hL_le := combined_label_card_le hM hNoSplit ht hInj
    have hsub := nonSpineLabels_subset_union hM rfl hm (hP ▸ hNodup) (hP ▸ h4)
      (by simpa only [hP] using hSparse) hNoSplit ht hXcard
    have hns_card : (nonSpineLabels M t).card = ((maximalChains P).erase M).card := by
      rw [nonSpineLabels_def]
      exact Finset.card_image_of_injOn hInj
    have her_card : ((maximalChains P).erase M).card = (maxChainCardMultiset P).card - 1 := by
      rw [Finset.card_erase_of_mem hM, ← card_maxChainCardMultiset]
    have hns_le_L : (nonSpineLabels M t).card ≤ (outMinLabels M t ∪ inMaxLabels M t).card :=
      Finset.card_le_card hsub
    rw [hP] at hXcard her_card
    omega

/-- Under the hypotheses of Theorem 3 (`\label{UB}`), `TrivialUpperPoset S` is a
minimal-cardinality poset realizing `S`. -/
theorem isMinCardPosetFor_trivialUpperPoset_of_sparse {S : Multiset ℕ} (hS : S ≠ 0)
    (hpos : ∀ x ∈ S, 0 < x) (hNodup : S.Nodup)
    (hSparse : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      S.sup - a ≥ (S.sup - b) + (S.sup - c) + S.card - 3) :
    IsMinCardPosetFor (TrivialUpperPoset S) S := by
  refine ⟨maxChainCardMultiset_trivialUpperPoset hS hpos, fun Q _ _ hQ ↦ ?_⟩
  rw [card_trivialUpperPoset hS]
  exact sup_add_card_sub_one_le_of_sparse hS hpos hNodup hSparse Q hQ

/-- Concrete `n = 4` joint non-vacuity multiset `{1, 6, 9, 10}` satisfying all hypotheses of
Theorem 3 (`\label{UB}`). -/
def figSparseUBMultiset : Multiset ℕ := {1, 6, 9, 10}

/-- Definitional unfolding of `figSparseUBMultiset`. -/
lemma figSparseUBMultiset_def : figSparseUBMultiset = {1, 6, 9, 10} := by
  rfl

/-- `TrivialUpperPoset {1, 6, 9, 10}` has cardinality `13 = 10 + 4 - 1`. -/
theorem card_trivialUpperPoset_figSparseUB :
    Fintype.card (TrivialUpperPoset figSparseUBMultiset) = 13 := by
  rw [card_trivialUpperPoset (by decide)]
  decide

/-- Concrete `n = 4` joint non-vacuity witness for Theorem 3 (`\label{UB}`):
`TrivialUpperPoset {1, 6, 9, 10}` is a minimal-cardinality poset realizing `{1, 6, 9, 10}`
with cardinality `13 = 10 + 4 - 1`. -/
theorem isMinCardPosetFor_trivialUpperPoset_figSparseUB :
    IsMinCardPosetFor (TrivialUpperPoset figSparseUBMultiset) figSparseUBMultiset :=
  isMinCardPosetFor_trivialUpperPoset_of_sparse (by decide) (by decide) (by decide) (by decide)

end MainTheorems

end Papers.arxiv_2305_17541
