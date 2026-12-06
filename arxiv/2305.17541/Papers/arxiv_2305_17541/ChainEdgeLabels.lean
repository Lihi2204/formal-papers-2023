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

public import Papers.arxiv_2305_17541.InOutEdges

import TauCeti.Order.Chain

/-!
# Canonical Chain Edge Labels, Intersection Formulas, and `C \ M` Endpoints

This module formalizes the canonical `(i, j)` chain-labeling machinery from Section 6 (The Upper
Bound) of Todd Bichoupan, *"Minimal Posets with Prescribed Maximal Chain Cardinalities"*
(`arXiv:2305.17541v1`):

1. **Out-edge and in-edge indices (`chainOutIndex`, `chainInIndex`)**:
   the 1-based out-edge index (with sentinel `0`) and in-edge index (with sentinel `m + 1`) of
   a maximal chain `C` relative to a fixed spine `M` enumerated by `t : Fin m ↪o P`, together with
   `chainOutIndex_lt_chainInIndex` when `P` has no splitting elements.
2. **Intersection and cardinality formulas**:
   the exact membership and intersection characterizations `mem_chain_iff_index_bounds` and
   `inter_maximalChain_eq_filter`, the intersection count `card_inter_maximalChain_eq`, and the
   cardinality deficit identities `card_maximalChain_eq_index_formula`,
   `int_sub_card_maximalChain_eq`, and `nat_sub_card_maximalChain_eq`.
3. **Endpoints and order bounds on `C \ M`**:
   nonemptiness `sdiff_nonempty_of_ne_maximalChains` for `C ≠ M`, strict sandwich bounds
   `mem_sdiff_chain_gt_outEdge` and `mem_sdiff_chain_lt_inEdge`, and covering/extremality
   characterizations `least_sdiff_covBy_or_minimal` and `greatest_sdiff_covBy_or_maximal` for the
   least and greatest elements of `C \ M`.

## Main declarations

- `Papers.«arxiv-2305.17541».chainOutIndex`,
  `Papers.«arxiv-2305.17541».chainOutIndex_def`,
  `Papers.«arxiv-2305.17541».chainOutIndex_eq_add_one_of_isOutEdge`,
  `Papers.«arxiv-2305.17541».chainOutIndex_eq_zero_of_not_exists`,
  `Papers.«arxiv-2305.17541».chainOutIndex_le`
- `Papers.«arxiv-2305.17541».chainInIndex`,
  `Papers.«arxiv-2305.17541».chainInIndex_def`,
  `Papers.«arxiv-2305.17541».chainInIndex_eq_add_one_of_isInEdge`,
  `Papers.«arxiv-2305.17541».chainInIndex_eq_succ_of_not_exists`,
  `Papers.«arxiv-2305.17541».one_le_chainInIndex`,
  `Papers.«arxiv-2305.17541».chainInIndex_le`,
  `Papers.«arxiv-2305.17541».chainOutIndex_lt_chainInIndex`
- `Papers.«arxiv-2305.17541».mem_chain_iff_index_bounds`,
  `Papers.«arxiv-2305.17541».inter_maximalChain_eq_filter`,
  `Papers.«arxiv-2305.17541».card_inter_maximalChain_eq`,
  `Papers.«arxiv-2305.17541».card_maximalChain_eq_index_formula`,
  `Papers.«arxiv-2305.17541».int_sub_card_maximalChain_eq`,
  `Papers.«arxiv-2305.17541».nat_sub_card_maximalChain_eq`
- `Papers.«arxiv-2305.17541».sdiff_nonempty_of_ne_maximalChains`,
  `Papers.«arxiv-2305.17541».mem_sdiff_chain_gt_outEdge`,
  `Papers.«arxiv-2305.17541».mem_sdiff_chain_lt_inEdge`,
  `Papers.«arxiv-2305.17541».least_sdiff_covBy_or_minimal`,
  `Papers.«arxiv-2305.17541».greatest_sdiff_covBy_or_maximal`

## Source correspondence

- `arXiv:2305.17541v1`, Section 6 (The Upper Bound, proof of Theorem 3, paragraphs 4–8):
  `chainOutIndex`, `chainInIndex`, `chainOutIndex_lt_chainInIndex`,
  `inter_maximalChain_eq_filter`, `card_maximalChain_eq_index_formula`,
  `nat_sub_card_maximalChain_eq`, `least_sdiff_covBy_or_minimal`,
  `greatest_sdiff_covBy_or_maximal`.
-/

public section

open Finset Function

namespace Papers.arxiv_2305_17541

/-! ### Canonical `(i, j)` Labeling of Maximal Chains -/

section ChainLabeling

private theorem mem_range_iff_mem_finset {P : Type*} [PartialOrder P] {m : ℕ}
    {M : Finset P} {t : Fin m ↪o P} (ht : Set.range t = (M : Set P)) {x : P} :
    x ∈ M ↔ ∃ r : Fin m, t r = x := by
  rw [← Finset.mem_coe, ← ht, Set.mem_range]

/-- The 1-based out-edge index `i ∈ {1, ..., m}` of `M` in `C`, or `0` if `C` contains no
out-edge of `M`. -/
@[nolint defsWithUnderscore]
noncomputable def chainOutIndex {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) : ℕ := by
  classical
  exact if h : ∃ idx : Fin m, ∃ y ∈ C, t idx ∈ C ∧ IsOutEdge P (M : Set P) (t idx) y then
    (Classical.choose h).1 + 1
  else
    0

/-- Definitional unfolding of `chainOutIndex`. -/
lemma chainOutIndex_def {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) :
    chainOutIndex M t C =
      (by classical
       exact if h : ∃ idx : Fin m, ∃ y ∈ C, t idx ∈ C ∧ IsOutEdge P (M : Set P) (t idx) y then
         (Classical.choose h).1 + 1
       else
         0) := by
  rfl

/-- If `C` is a maximal chain containing an out-edge `(t idx, y)` of `M`, then
`chainOutIndex M t C = idx.1 + 1`. -/
theorem chainOutIndex_eq_add_one_of_isOutEdge {P : Type*} [PartialOrder P] [Fintype P] {m : ℕ}
    {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    (hC : C ∈ maximalChains P)
    {t : Fin m ↪o P} {idx : Fin m} {y : P}
    (htidx : t idx ∈ C) (hy : y ∈ C) (hout : IsOutEdge P (M : Set P) (t idx) y) :
    chainOutIndex M t C = idx.1 + 1 := by
  classical
  rw [chainOutIndex_def]
  split_ifs with hex
  · obtain ⟨y', hy', htidx', hout'⟩ := Classical.choose_spec hex
    have heq :=
      atMostOne_outEdge_of_mem_maximalChains hM hNoSplit hC htidx' hy' hout' htidx hy hout
    rw [t.injective heq.1]
  · exact absurd ⟨idx, y, hy, htidx, hout⟩ hex

/-- If `C` contains no out-edge of `M`, then `chainOutIndex M t C = 0`. -/
theorem chainOutIndex_eq_zero_of_not_exists {P : Type*} [PartialOrder P] {m : ℕ}
    {M C : Finset P} {t : Fin m ↪o P}
    (h : ¬ ∃ idx : Fin m, ∃ y ∈ C, t idx ∈ C ∧ IsOutEdge P (M : Set P) (t idx) y) :
    chainOutIndex M t C = 0 := by
  classical
  rw [chainOutIndex_def]
  split_ifs
  rfl

/-- `chainOutIndex M t C` is always at most `m`. -/
theorem chainOutIndex_le {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) :
    chainOutIndex M t C ≤ m := by
  classical
  rw [chainOutIndex_def]
  split_ifs with hex
  · exact (Classical.choose hex).2
  · exact Nat.zero_le m

/-- The 1-based in-edge index `j ∈ {1, ..., m}` of `M` in `C`, or `m + 1` if `C` contains no
in-edge of `M`. -/
@[nolint defsWithUnderscore]
noncomputable def chainInIndex {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) : ℕ := by
  classical
  exact if h : ∃ idx : Fin m, ∃ y ∈ C, t idx ∈ C ∧ IsInEdge P (M : Set P) y (t idx) then
    (Classical.choose h).1 + 1
  else
    m + 1

/-- Definitional unfolding of `chainInIndex`. -/
lemma chainInIndex_def {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) :
    chainInIndex M t C =
      (by classical
       exact if h : ∃ idx : Fin m, ∃ y ∈ C, t idx ∈ C ∧ IsInEdge P (M : Set P) y (t idx) then
         (Classical.choose h).1 + 1
       else
         m + 1) := by
  rfl

/-- If `C` is a maximal chain containing an in-edge `(y, t idx)` of `M`, then
`chainInIndex M t C = idx.1 + 1`. -/
theorem chainInIndex_eq_add_one_of_isInEdge {P : Type*} [PartialOrder P] [Fintype P] {m : ℕ}
    {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    (hC : C ∈ maximalChains P)
    {t : Fin m ↪o P} {idx : Fin m} {y : P}
    (htidx : t idx ∈ C) (hy : y ∈ C) (hin : IsInEdge P (M : Set P) y (t idx)) :
    chainInIndex M t C = idx.1 + 1 := by
  classical
  rw [chainInIndex_def]
  split_ifs with hex
  · obtain ⟨y', hy', htidx', hin'⟩ := Classical.choose_spec hex
    have heq :=
      atMostOne_inEdge_of_mem_maximalChains hM hNoSplit hC hy' htidx' hin' hy htidx hin
    rw [t.injective heq.2]
  · exact absurd ⟨idx, y, hy, htidx, hin⟩ hex

/-- If `C` contains no in-edge of `M`, then `chainInIndex M t C = m + 1`. -/
theorem chainInIndex_eq_succ_of_not_exists {P : Type*} [PartialOrder P] {m : ℕ}
    {M C : Finset P} {t : Fin m ↪o P}
    (h : ¬ ∃ idx : Fin m, ∃ y ∈ C, t idx ∈ C ∧ IsInEdge P (M : Set P) y (t idx)) :
    chainInIndex M t C = m + 1 := by
  classical
  rw [chainInIndex_def]
  split_ifs
  rfl

/-- `chainInIndex M t C` is always at least `1`. -/
theorem one_le_chainInIndex {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) :
    1 ≤ chainInIndex M t C := by
  classical
  rw [chainInIndex_def]
  split_ifs <;> omega

/-- `chainInIndex M t C` is always at most `m + 1`. -/
theorem chainInIndex_le {P : Type*} [PartialOrder P] {m : ℕ}
    (M : Finset P) (t : Fin m ↪o P) (C : Finset P) :
    chainInIndex M t C ≤ m + 1 := by
  classical
  rw [chainInIndex_def]
  split_ifs with hex
  · exact Nat.succ_le_succ (Classical.choose hex).2.le
  · exact le_rfl

/-- When `P` has no splitting elements, every maximal chain `C` satisfies
`chainOutIndex M t C < chainInIndex M t C`. -/
theorem chainOutIndex_lt_chainInIndex {P : Type*} [PartialOrder P] [Fintype P] {m : ℕ}
    {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) :
    chainOutIndex M t C < chainInIndex M t C := by
  classical
  by_cases hexOut : ∃ j : Fin m, ∃ z ∈ C, t j ∈ C ∧ IsOutEdge P (M : Set P) (t j) z
  · obtain ⟨j, z, hzC, htjC, hout⟩ := hexOut
    rw [chainOutIndex_eq_add_one_of_isOutEdge hM hNoSplit hC htjC hzC hout]
    by_cases hexIn : ∃ i : Fin m, ∃ y ∈ C, t i ∈ C ∧ IsInEdge P (M : Set P) y (t i)
    · obtain ⟨i, y, hyC, htiC, hin⟩ := hexIn
      rw [chainInIndex_eq_add_one_of_isInEdge hM hNoSplit hC htiC hyC hin]
      exact Nat.succ_lt_succ (out_index_lt_in_index_of_no_splitting hM hNoSplit ht hin hout)
    · rw [chainInIndex_eq_succ_of_not_exists hexIn]
      exact Nat.succ_lt_succ j.2
  · rw [chainOutIndex_eq_zero_of_not_exists hexOut]
    exact lt_of_lt_of_le Nat.zero_lt_one (one_le_chainInIndex M t C)

/-- For any two distinct maximal chains `M` and `C` of `P`, `C \ M` is nonempty. -/
theorem sdiff_nonempty_of_ne_maximalChains {P : Type*} [LE P] [Fintype P] [DecidableEq P]
    {M C : Finset P} (hM : M ∈ maximalChains P) (hC : C ∈ maximalChains P) (hCM : C ≠ M) :
    (C \ M).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
  intro hsub
  exact hCM (Finset.coe_injective
    ((isMaxChain_of_mem_maximalChains hC).2 (isChain_of_mem_maximalChains hM) hsub))

private theorem incomparable_witness_of_not_mem_maximalChain {P : Type*} [PartialOrder P]
    [Fintype P] {C : Finset P} (hC : C ∈ maximalChains P) {x : P} (hx : x ∉ C) :
    ∃ w ∈ C, ¬ (w ≤ x) ∧ ¬ (x ≤ w) := by
  by_contra hall
  have hins : IsChain (· ≤ ·) (insert x (C : Set P)) := by
    refine (isChain_of_mem_maximalChains hC).insert fun w hw _ ↦ ?_
    by_cases hxw : x ≤ w
    · exact .inl hxw
    · by_cases hwx : w ≤ x
      · exact .inr hwx
      · exact absurd ⟨w, hw, hwx, hxw⟩ hall
  have heq := (mem_maximalChains_iff.mp hC).2 hins (Set.subset_insert _ _)
  have hx' : x ∈ (C : Set P) := by
    rw [heq]
    exact Set.mem_insert x _
  exact hx hx'

private theorem exists_covBy_left_of_mem_maximalChain {P : Type*} [PartialOrder P] [Fintype P]
    {C : Finset P} (hC : C ∈ maximalChains P) {u z : P} (huC : u ∈ C) (hzC : z ∈ C)
    (huz : u < z) : ∃ v ∈ C, u ≤ v ∧ v ⋖ z := by
  classical
  have hCchain := isChain_of_mem_maximalChains hC
  let Sdn : Finset P := C.filter (fun w ↦ u ≤ w ∧ w < z)
  have hSdn_chain : IsChain (· ≤ ·) (Sdn : Set P) := hCchain.mono (Finset.filter_subset _ _)
  obtain ⟨v, hvSdn, hv_greatest⟩ := IsChain.exists_isGreatest
    hSdn_chain Sdn.finite_toSet ⟨u, Finset.mem_filter.mpr ⟨huC, le_rfl, huz⟩⟩
  obtain ⟨hvC, huv, hvz⟩ := Finset.mem_filter.mp hvSdn
  have hv_max : ∀ w ∈ C, ¬ (v < w ∧ w < z) := fun w hwC ⟨hvw, hwz⟩ ↦
    not_lt_of_ge (hv_greatest (Finset.mem_filter.mpr ⟨hwC, huv.trans hvw.le, hwz⟩)) hvw
  refine ⟨v, hvC, huv, hvz, fun w hvw hwz ↦ ?_⟩
  have hwC : w ∉ C := fun hwC ↦ hv_max w hwC ⟨hvw, hwz⟩
  have hins : IsChain (· ≤ ·) (insert w (C : Set P)) := by
    refine hCchain.insert fun c hc _ ↦ ?_
    by_cases hcv : c ≤ v
    · exact .inr (hcv.trans hvw.le)
    · have hvc : v < c := by
        have hne : v ≠ c := fun h ↦ hcv (h ▸ le_rfl)
        exact (hCchain hvC hc hne).elim (fun h ↦ lt_of_le_of_ne h hne) (fun h ↦ absurd h hcv)
      by_cases hcz : c = z
      · exact .inl (hcz ▸ hwz.le)
      · have hzc : z ≤ c := (hCchain hzC hc (Ne.symm hcz)).elim id
          fun h ↦ absurd ⟨hvc, lt_of_le_of_ne h hcz⟩ (hv_max c hc)
        exact .inl (hwz.le.trans hzc)
  have hu' : w ∈ (C : Set P) := by
    rw [(mem_maximalChains_iff.mp hC).2 hins (Set.subset_insert _ _)]
    exact Set.mem_insert w _
  exact hwC hu'

private theorem exists_covBy_right_of_mem_maximalChain {P : Type*} [PartialOrder P] [Fintype P]
    {C : Finset P} (hC : C ∈ maximalChains P) {z u : P} (hzC : z ∈ C) (huC : u ∈ C)
    (hzu : z < u) : ∃ v ∈ C, v ≤ u ∧ z ⋖ v := by
  classical
  have hCchain := isChain_of_mem_maximalChains hC
  let Sup : Finset P := C.filter (fun w ↦ z < w ∧ w ≤ u)
  have hSup_chain : IsChain (· ≤ ·) (Sup : Set P) := hCchain.mono (Finset.filter_subset _ _)
  obtain ⟨v, hvSup, hv_least⟩ := IsChain.exists_isLeast
    hSup_chain Sup.finite_toSet ⟨u, Finset.mem_filter.mpr ⟨huC, hzu, le_rfl⟩⟩
  obtain ⟨hvC, hzv, hvu⟩ := Finset.mem_filter.mp hvSup
  have hv_min : ∀ w ∈ C, ¬ (z < w ∧ w < v) := fun w hwC ⟨hzw, hwv⟩ ↦
    not_lt_of_ge (hv_least (Finset.mem_filter.mpr ⟨hwC, hzw, hwv.le.trans hvu⟩)) hwv
  refine ⟨v, hvC, hvu, hzv, fun w hzw hwv ↦ ?_⟩
  have hwC : w ∉ C := fun hwC ↦ hv_min w hwC ⟨hzw, hwv⟩
  have hins : IsChain (· ≤ ·) (insert w (C : Set P)) := by
    refine hCchain.insert fun c hc _ ↦ ?_
    by_cases hvc : v ≤ c
    · exact .inl (hwv.le.trans hvc)
    · have hcv : c < v := by
        have hne : v ≠ c := fun h ↦ hvc (h ▸ le_rfl)
        exact (hCchain hvC hc hne).elim (fun h ↦ absurd h hvc)
          (fun h ↦ lt_of_le_of_ne h hne.symm)
      by_cases hcz : c = z
      · exact .inr (hcz ▸ hzw.le)
      · have hcz_le : c ≤ z := (hCchain hzC hc (Ne.symm hcz)).elim
          (fun h ↦ absurd ⟨lt_of_le_of_ne h (Ne.symm hcz), hcv⟩ (hv_min c hc)) id
        exact .inr (hcz_le.trans hzw.le)
  have hu' : w ∈ (C : Set P) := by
    rw [(mem_maximalChains_iff.mp hC).2 hins (Set.subset_insert _ _)]
    exact Set.mem_insert w _
  exact hwC hu'

/-- **Elementwise intersection characterization**: for any maximal chain `C ≠ M` in a poset `P`
without splitting elements, `t k ∈ C` holds if and only if `k.1 + 1 ≤ chainOutIndex M t C` or
`chainInIndex M t C ≤ k.1 + 1`. -/
theorem mem_chain_iff_index_bounds {P : Type*} [PartialOrder P] [Fintype P] {m : ℕ}
    {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) (hCM : C ≠ M) (k : Fin m) :
    t k ∈ C ↔ k.1 + 1 ≤ chainOutIndex M t C ∨ chainInIndex M t C ≤ k.1 + 1 := by
  classical
  have hMchain := isChain_of_mem_maximalChains hM
  have hCchain := isChain_of_mem_maximalChains hC
  refine ⟨fun htkC ↦ ?_, fun hbounds ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨hout_lt, hin_gt⟩ := hnot
    obtain ⟨w, hw_sdiff⟩ := sdiff_nonempty_of_ne_maximalChains hM hC hCM
    obtain ⟨hwC, hwM⟩ := Finset.mem_sdiff.mp hw_sdiff
    have htkM : t k ∈ (M : Set P) := ht ▸ ⟨k, rfl⟩
    have hw_ne_tk : w ≠ t k := fun h ↦ hwM (by simpa [h] using htkM)
    rcases hCchain htkC hwC hw_ne_tk.symm with htk_le_w | hw_le_tk
    · have htk_lt_w : t k < w := lt_of_le_of_ne htk_le_w hw_ne_tk.symm
      let Sup : Finset P := C.filter (fun x ↦ t k < x ∧ x ∉ (M : Set P))
      have hSup_chain : IsChain (· ≤ ·) (Sup : Set P) :=
        hCchain.mono (Finset.filter_subset _ _)
      obtain ⟨z, hzSup, hz_least⟩ := IsChain.exists_isLeast
        hSup_chain Sup.finite_toSet ⟨w, Finset.mem_filter.mpr ⟨hwC, htk_lt_w, hwM⟩⟩
      obtain ⟨hzC, htk_lt_z, hzM⟩ := Finset.mem_filter.mp hzSup
      obtain ⟨v, hvC, htk_le_v, hvz⟩ :=
        exists_covBy_left_of_mem_maximalChain hC htkC hzC htk_lt_z
      have hvM : v ∈ (M : Set P) := by
        rcases eq_or_lt_of_le htk_le_v with rfl | htk_lt_v
        · exact htkM
        · by_contra hvM'
          exact not_lt_of_ge (hz_least (Finset.mem_filter.mpr ⟨hvC, htk_lt_v, hvM'⟩)) hvz.lt
      obtain ⟨j, hjv⟩ := ht ▸ hvM
      have hout : IsOutEdge P (M : Set P) (t j) z :=
        isOutEdge_iff.mpr ⟨hjv ▸ hvM, hzM, hjv ▸ hvz⟩
      have hout_eq :=
        chainOutIndex_eq_add_one_of_isOutEdge hM hNoSplit hC (hjv ▸ hvC) hzC hout
      have hkj : k ≤ j := t.le_iff_le.mp (hjv ▸ htk_le_v)
      omega
    · have hw_lt_tk : w < t k := lt_of_le_of_ne hw_le_tk hw_ne_tk
      let Sdn : Finset P := C.filter (fun x ↦ x < t k ∧ x ∉ (M : Set P))
      have hSdn_chain : IsChain (· ≤ ·) (Sdn : Set P) :=
        hCchain.mono (Finset.filter_subset _ _)
      obtain ⟨z, hzSdn, hz_greatest⟩ := IsChain.exists_isGreatest
        hSdn_chain Sdn.finite_toSet ⟨w, Finset.mem_filter.mpr ⟨hwC, hw_lt_tk, hwM⟩⟩
      obtain ⟨hzC, hz_lt_tk, hzM⟩ := Finset.mem_filter.mp hzSdn
      obtain ⟨v, hvC, hv_le_tk, hzv⟩ :=
        exists_covBy_right_of_mem_maximalChain hC hzC htkC hz_lt_tk
      have hvM : v ∈ (M : Set P) := by
        rcases eq_or_lt_of_le hv_le_tk with rfl | hv_lt_tk
        · exact htkM
        · by_contra hvM'
          exact not_lt_of_ge (hz_greatest (Finset.mem_filter.mpr ⟨hvC, hv_lt_tk, hvM'⟩)) hzv.lt
      obtain ⟨i, hiv⟩ := ht ▸ hvM
      have hin : IsInEdge P (M : Set P) z (t i) :=
        isInEdge_iff.mpr ⟨hiv ▸ hvM, hzM, hiv ▸ hzv⟩
      have hin_eq :=
        chainInIndex_eq_add_one_of_isInEdge hM hNoSplit hC (hiv ▸ hvC) hzC hin
      have hik : i ≤ k := t.le_iff_le.mp (hiv ▸ hv_le_tk)
      omega
  · rcases hbounds with hk_out | hk_in
    · have hexOut : ∃ j : Fin m, ∃ z ∈ C, t j ∈ C ∧ IsOutEdge P (M : Set P) (t j) z := by
        by_contra hnot
        rw [chainOutIndex_eq_zero_of_not_exists hnot] at hk_out
        omega
      obtain ⟨j, z, hzC, htjC, hout⟩ := hexOut
      rw [chainOutIndex_eq_add_one_of_isOutEdge hM hNoSplit hC htjC hzC hout] at hk_out
      have hkj : k ≤ j := Fin.le_def.mpr (by omega)
      by_contra htkC
      obtain ⟨w, hwC, hnot_wtk, hnot_tkw⟩ := incomparable_witness_of_not_mem_maximalChain hC htkC
      have hwM : w ∉ (M : Set P) := by
        intro hwM
        have htkM : t k ∈ (M : Set P) := ht ▸ ⟨k, rfl⟩
        rcases eq_or_ne w (t k) with rfl | hne
        · exact hnot_wtk le_rfl
        · exact (hMchain hwM htkM hne).elim hnot_wtk hnot_tkw
      have hw_ne_tj : w ≠ t j := fun h ↦ hwM (h ▸ (isOutEdge_iff.mp hout).1)
      have hw_lt_tj : w < t j := (hCchain hwC htjC hw_ne_tj).elim
        (fun hwtj ↦ lt_of_le_of_ne hwtj hw_ne_tj)
        (fun htjw ↦ absurd ((t.monotone hkj).trans htjw) hnot_tkw)
      obtain ⟨u, v, hin_uv, _, hv_le_tj⟩ :=
        exists_isInEdge_between (M : Set P) hw_lt_tj hwM (isOutEdge_iff.mp hout).1
      obtain ⟨s, hsv⟩ := ht ▸ (isInEdge_iff.mp hin_uv).1
      have hsj : s ≤ j := t.le_iff_le.mp (hsv ▸ hv_le_tj)
      exact not_lt_of_ge hsj
        (out_index_lt_in_index_of_no_splitting hM hNoSplit ht (hsv ▸ hin_uv) hout)
    · have hexIn : ∃ i : Fin m, ∃ y ∈ C, t i ∈ C ∧ IsInEdge P (M : Set P) y (t i) := by
        by_contra hnot
        rw [chainInIndex_eq_succ_of_not_exists hnot] at hk_in
        omega
      obtain ⟨i, y, hyC, htiC, hin⟩ := hexIn
      rw [chainInIndex_eq_add_one_of_isInEdge hM hNoSplit hC htiC hyC hin] at hk_in
      have hik : i ≤ k := Fin.le_def.mpr (by omega)
      by_contra htkC
      obtain ⟨w, hwC, hnot_wtk, hnot_tkw⟩ := incomparable_witness_of_not_mem_maximalChain hC htkC
      have hwM : w ∉ (M : Set P) := by
        intro hwM
        have htkM : t k ∈ (M : Set P) := ht ▸ ⟨k, rfl⟩
        rcases eq_or_ne w (t k) with rfl | hne
        · exact hnot_wtk le_rfl
        · exact (hMchain hwM htkM hne).elim hnot_wtk hnot_tkw
      have hw_ne_ti : w ≠ t i := fun h ↦ hwM (h ▸ (isInEdge_iff.mp hin).1)
      have hti_lt_w : t i < w := (hCchain htiC hwC hw_ne_ti.symm).elim
        (fun htiw ↦ lt_of_le_of_ne htiw hw_ne_ti.symm)
        (fun hwti ↦ absurd (hwti.trans (t.monotone hik)) hnot_wtk)
      obtain ⟨u, v, hout_uv, hti_le_u, _⟩ :=
        exists_isOutEdge_between (M : Set P) hti_lt_w (isInEdge_iff.mp hin).1 hwM
      obtain ⟨s, hsu⟩ := ht ▸ (isOutEdge_iff.mp hout_uv).1
      have his : i ≤ s := t.le_iff_le.mp (hsu ▸ hti_le_u)
      exact not_lt_of_ge his
        (out_index_lt_in_index_of_no_splitting hM hNoSplit ht hin (hsu ▸ hout_uv))

/-- **Intersection formula**: for any maximal chain `C ≠ M` in a poset `P` without splitting
elements, `C ∩ M` consists precisely of those `t k ∈ M` with `k.1 + 1 ≤ chainOutIndex M t C`
or `chainInIndex M t C ≤ k.1 + 1`. -/
theorem inter_maximalChain_eq_filter {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) (hCM : C ≠ M) :
    C ∩ M =
      @Finset.filter P
        (fun u ↦ ∃ k : Fin m, t k = u ∧
          (k.1 + 1 ≤ chainOutIndex M t C ∨ chainInIndex M t C ≤ k.1 + 1))
        (Classical.decPred _) M := by
  classical
  ext u
  simp only [Finset.mem_inter, Finset.mem_filter]
  refine ⟨fun ⟨huC, huM⟩ ↦ ⟨huM, ?_⟩, fun ⟨huM, k, hku, hb⟩ ↦ ⟨?_, huM⟩⟩
  · obtain ⟨k, hku⟩ := (mem_range_iff_mem_finset ht).mp huM
    exact ⟨k, hku, (mem_chain_iff_index_bounds hM hNoSplit ht hC hCM k).mp (hku ▸ huC)⟩
  · exact hku ▸ (mem_chain_iff_index_bounds hM hNoSplit ht hC hCM k).mpr hb

/-- Cardinality of `C ∩ M` in terms of `chainOutIndex M t C` and `chainInIndex M t C`. -/
theorem card_inter_maximalChain_eq {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) (hCM : C ≠ M) :
    (C ∩ M).card = chainOutIndex M t C + (m + 1 - chainInIndex M t C) := by
  classical
  let outIdx := chainOutIndex M t C
  let inIdx := chainInIndex M t C
  have hout_le : outIdx ≤ m := chainOutIndex_le M t C
  have hin_ge : 1 ≤ inIdx := one_le_chainInIndex M t C
  have hin_le : inIdx ≤ m + 1 := chainInIndex_le M t C
  let F := Finset.univ.filter (fun k : Fin m ↦ k.1 + 1 ≤ outIdx ∨ inIdx ≤ k.1 + 1)
  have hmap : F.map t.toEmbedding = C ∩ M := by
    rw [inter_maximalChain_eq_filter hM hNoSplit ht hC hCM]
    ext u
    simp only [F, Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hb, rfl⟩
      exact ⟨(mem_range_iff_mem_finset ht).mpr ⟨k, rfl⟩, k, rfl, hb⟩
    · rintro ⟨_, k, rfl, hb⟩
      exact ⟨k, hb, rfl⟩
  rw [← hmap, Finset.card_map]
  let F₁ := Finset.univ.filter (fun k : Fin m ↦ k.1 + 1 ≤ outIdx)
  let F₂ := Finset.univ.filter (fun k : Fin m ↦ inIdx ≤ k.1 + 1)
  have hFunion : F = F₁ ∪ F₂ := by
    ext k
    simp [F, F₁, F₂]
  have hFdisj : Disjoint F₁ F₂ := by
    have hlt : outIdx < inIdx := chainOutIndex_lt_chainInIndex hM hNoSplit ht hC
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    omega
  rw [hFunion, Finset.card_union_of_disjoint hFdisj]
  have hF₁_card : F₁.card = outIdx := by
    rw [← Finset.card_range outIdx]
    refine Finset.card_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ by
        have hro : r < outIdx := Finset.mem_range.mp hr
        exact ⟨⟨r, lt_of_lt_of_le hro hout_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hro⟩, rfl⟩)
  have hF₂_card : F₂.card = m + 1 - inIdx := by
    rw [← Finset.card_range (m + 1 - inIdx)]
    refine Finset.card_bij (fun k _ ↦ k.1 - (inIdx - 1))
      (fun k hk ↦ Finset.mem_range.mpr (by
        have h := (Finset.mem_filter.mp hk).2
        have hklt := k.isLt
        omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega))
      (fun r hr ↦ by
        have hrr : r < m + 1 - inIdx := Finset.mem_range.mp hr
        refine ⟨⟨inIdx - 1 + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only
          omega
        · dsimp only
          omega)
  rw [hF₁_card, hF₂_card]

/-- Cardinality decomposition `C.card = outIdx + (m + 1 - inIdx) + (C \ M).card` for any
maximal chain `C ≠ M`. -/
theorem card_maximalChain_eq_index_formula {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) (hCM : C ≠ M) :
    C.card = chainOutIndex M t C + (m + 1 - chainInIndex M t C) + (C \ M).card := by
  rw [← Finset.card_inter_add_card_sdiff C M,
    card_inter_maximalChain_eq hM hNoSplit ht hC hCM]

/-- Signed cardinality deficit formula
`(m : ℤ) - C.card = (inIdx - outIdx - 1 : ℤ) - (C \ M).card` for any maximal chain `C ≠ M`. -/
theorem int_sub_card_maximalChain_eq {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) (hCM : C ≠ M) :
    (m : ℤ) - (C.card : ℤ) =
      ((chainInIndex M t C : ℤ) - (chainOutIndex M t C : ℤ) - 1) - ((C \ M).card : ℤ) := by
  have hcard := card_maximalChain_eq_index_formula hM hNoSplit ht hC hCM
  have hlt := chainOutIndex_lt_chainInIndex hM hNoSplit ht hC
  have hin_le := chainInIndex_le M t C
  omega

/-- Natural-number cardinality deficit formula
`m - C.card = (inIdx - outIdx - 1) - (C \ M).card` when `C.card ≤ m` (in particular when `M`
has maximum cardinality `m = (maxChainCardMultiset P).sup`). -/
theorem nat_sub_card_maximalChain_eq {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) (hCM : C ≠ M) (hCm : C.card ≤ m) :
    m - C.card = (chainInIndex M t C - chainOutIndex M t C - 1) - (C \ M).card := by
  have hcard := card_maximalChain_eq_index_formula hM hNoSplit ht hC hCM
  have hlt := chainOutIndex_lt_chainInIndex hM hNoSplit ht hC
  have hin_le := chainInIndex_le M t C
  omega

/-! ### Order Bounds and Covering Endpoints on `C \ M` -/

private theorem exists_outEdge_of_pos_chainOutIndex {P : Type*} [PartialOrder P] [Fintype P]
    {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x) {t : Fin m ↪o P}
    (hC : C ∈ maximalChains P) (hout : 0 < chainOutIndex M t C) :
    ∃ j : Fin m, ∃ y ∈ C,
      t j ∈ C ∧ IsOutEdge P (M : Set P) (t j) y ∧ chainOutIndex M t C = j.1 + 1 := by
  have hex : ∃ j : Fin m, ∃ y ∈ C, t j ∈ C ∧ IsOutEdge P (M : Set P) (t j) y := by
    by_contra hnot
    rw [chainOutIndex_eq_zero_of_not_exists hnot] at hout
    omega
  obtain ⟨j, y, hyC, htjC, houtj⟩ := hex
  exact ⟨j, y, hyC, htjC, houtj,
    chainOutIndex_eq_add_one_of_isOutEdge hM hNoSplit hC htjC hyC houtj⟩

private theorem exists_inEdge_of_chainInIndex_le {P : Type*} [PartialOrder P] [Fintype P]
    {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x) {t : Fin m ↪o P}
    (hC : C ∈ maximalChains P) (hin : chainInIndex M t C ≤ m) :
    ∃ i : Fin m, ∃ y ∈ C,
      t i ∈ C ∧ IsInEdge P (M : Set P) y (t i) ∧ chainInIndex M t C = i.1 + 1 := by
  have hex : ∃ i : Fin m, ∃ y ∈ C, t i ∈ C ∧ IsInEdge P (M : Set P) y (t i) := by
    by_contra hnot
    rw [chainInIndex_eq_succ_of_not_exists hnot] at hin
    omega
  obtain ⟨i, y, hyC, htiC, hini⟩ := hex
  exact ⟨i, y, hyC, htiC, hini,
    chainInIndex_eq_add_one_of_isInEdge hM hNoSplit hC htiC hyC hini⟩

/-- Every element `x ∈ C \ M` of a maximal chain `C` lies strictly above `t (outIdx - 1)` when
`0 < chainOutIndex M t C`. -/
theorem mem_sdiff_chain_gt_outEdge {P : Type*} [PartialOrder P] [Fintype P] {m : ℕ}
    {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) {x : P} (hxC : x ∈ C) (hxM : x ∉ M)
    (hout : 0 < chainOutIndex M t C) :
    t ⟨chainOutIndex M t C - 1, Nat.sub_one_lt_of_le hout (chainOutIndex_le M t C)⟩ < x := by
  obtain ⟨j, y, _, htjC, houtj, hco⟩ := exists_outEdge_of_pos_chainOutIndex hM hNoSplit hC hout
  have hidx : (⟨chainOutIndex M t C - 1,
      Nat.sub_one_lt_of_le hout (chainOutIndex_le M t C)⟩ : Fin m) = j :=
    Fin.ext (by dsimp only; omega)
  rw [hidx]
  have htjM : t j ∈ M := (mem_range_iff_mem_finset ht).mpr ⟨j, rfl⟩
  have hne : x ≠ t j := fun h ↦ hxM (h ▸ htjM)
  rcases (isChain_of_mem_maximalChains hC) htjC hxC hne.symm with htjx | hxtj
  · exact lt_of_le_of_ne htjx hne.symm
  · obtain ⟨u, v, hin_uv, _, hv_le_tj⟩ :=
      exists_isInEdge_between (M : Set P) (lt_of_le_of_ne hxtj hne) hxM htjM
    obtain ⟨i, hiv⟩ := ht ▸ (isInEdge_iff.mp hin_uv).1
    have hij : i ≤ j := t.le_iff_le.mp (hiv ▸ hv_le_tj)
    exact absurd hij
      (not_le_of_gt (out_index_lt_in_index_of_no_splitting hM hNoSplit ht (hiv ▸ hin_uv) houtj))

/-- Every element `x ∈ C \ M` of a maximal chain `C` lies strictly below `t (inIdx - 1)` when
`chainInIndex M t C ≤ m`. -/
theorem mem_sdiff_chain_lt_inEdge {P : Type*} [PartialOrder P] [Fintype P] {m : ℕ}
    {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) {x : P} (hxC : x ∈ C) (hxM : x ∉ M)
    (hin : chainInIndex M t C ≤ m) :
    x < t ⟨chainInIndex M t C - 1, Nat.sub_one_lt_of_le (one_le_chainInIndex M t C) hin⟩ := by
  obtain ⟨i, y, _, htiC, hini, hci⟩ := exists_inEdge_of_chainInIndex_le hM hNoSplit hC hin
  have hidx : (⟨chainInIndex M t C - 1,
      Nat.sub_one_lt_of_le (one_le_chainInIndex M t C) hin⟩ : Fin m) = i :=
    Fin.ext (by dsimp only; omega)
  rw [hidx]
  have htiM : t i ∈ M := (mem_range_iff_mem_finset ht).mpr ⟨i, rfl⟩
  have hne : x ≠ t i := fun h ↦ hxM (h ▸ htiM)
  rcases (isChain_of_mem_maximalChains hC) hxC htiC hne with hxti | htix
  · exact lt_of_le_of_ne hxti hne
  · obtain ⟨u, v, hout_uv, hti_le_u, _⟩ :=
      exists_isOutEdge_between (M : Set P) (lt_of_le_of_ne htix hne.symm) htiM hxM
    obtain ⟨j, hju⟩ := ht ▸ (isOutEdge_iff.mp hout_uv).1
    have hij : i ≤ j := t.le_iff_le.mp (hju ▸ hti_le_u)
    exact absurd hij
      (not_le_of_gt (out_index_lt_in_index_of_no_splitting hM hNoSplit ht hini (hju ▸ hout_uv)))

/-- The least element `x₀` of `C \ M` is either minimal in `P` (when `chainOutIndex M t C = 0`)
or covers the out-edge vertex `t (outIdx - 1)` (when `0 < chainOutIndex M t C`). -/
theorem least_sdiff_covBy_or_minimal {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) {x₀ : P}
    (hx₀ : IsLeast ((C \ M : Finset P) : Set P) x₀) :
    (chainOutIndex M t C = 0 ∧ Minimal ⊤ x₀) ∨
      ∃ hpos : 0 < chainOutIndex M t C,
        t ⟨chainOutIndex M t C - 1, Nat.sub_one_lt_of_le hpos (chainOutIndex_le M t C)⟩ ⋖ x₀ := by
  classical
  obtain ⟨hx₀C, hx₀M⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx₀.1)
  have hCchain := isChain_of_mem_maximalChains hC
  by_cases hpos : 0 < chainOutIndex M t C
  · right
    refine ⟨hpos, ?_⟩
    obtain ⟨j, y, hyC, _, hout, hco⟩ := exists_outEdge_of_pos_chainOutIndex hM hNoSplit hC hpos
    have hidx : (⟨chainOutIndex M t C - 1,
        Nat.sub_one_lt_of_le hpos (chainOutIndex_le M t C)⟩ : Fin m) = j :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
    have hx₀y : x₀ ≤ y :=
      hx₀.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hyC, (isOutEdge_iff.mp hout).2.1⟩))
    have htj_lt_x₀ : t j < x₀ :=
      hidx ▸ mem_sdiff_chain_gt_outEdge hM hNoSplit ht hC hx₀C hx₀M hpos
    have hcov := (isOutEdge_iff.mp hout).2.2
    have hx₀_eq_y : x₀ = y :=
      (eq_or_lt_of_le hx₀y).resolve_right fun hlt ↦ hcov.2 htj_lt_x₀ hlt
    exact hx₀_eq_y ▸ hcov
  · left
    refine ⟨Nat.eq_zero_of_not_pos hpos, trivial, fun z _ hzx₀ ↦ ?_⟩
    have hC_ge_x₀ : ∀ u ∈ C, x₀ ≤ u := by
      intro u huC
      by_contra hnot_le
      have hux₀ : u < x₀ :=
        lt_of_le_of_ne ((hCchain huC hx₀C fun h ↦ hnot_le (h ▸ le_rfl)).resolve_right hnot_le)
          fun h ↦ hnot_le (h ▸ le_rfl)
      obtain ⟨v, hvC, _, hvx₀⟩ := exists_covBy_left_of_mem_maximalChain hC huC hx₀C hux₀
      have hvM : v ∈ (M : Set P) := by
        by_contra hvM
        exact not_lt_of_ge (hx₀.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hvC, hvM⟩))) hvx₀.lt
      obtain ⟨j, hjv⟩ := ht ▸ hvM
      have hout : IsOutEdge P (M : Set P) (t j) x₀ :=
        isOutEdge_iff.mpr ⟨hjv ▸ hvM, hx₀M, hjv ▸ hvx₀⟩
      have heq := chainOutIndex_eq_add_one_of_isOutEdge hM hNoSplit hC (hjv ▸ hvC) hx₀C hout
      omega
    have hins : IsChain (· ≤ ·) (insert z (C : Set P)) :=
      hCchain.insert fun u huC _ ↦ .inl (hzx₀.trans (hC_ge_x₀ u huC))
    have hzC : z ∈ C := by
      rw [← Finset.mem_coe, (mem_maximalChains_iff.mp hC).2 hins (Set.subset_insert _ _)]
      exact Set.mem_insert z _
    exact hC_ge_x₀ z hzC

/-- The greatest element `x₁` of `C \ M` is either maximal in `P` (when
`chainInIndex M t C = m + 1`) or is covered by the in-edge vertex `t (inIdx - 1)` (when
`chainInIndex M t C ≤ m`). -/
theorem greatest_sdiff_covBy_or_maximal {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {m : ℕ} {M C : Finset P} (hM : M ∈ maximalChains P)
    (hNoSplit : ∀ x : P, ¬ IsSplittingElement P x)
    {t : Fin m ↪o P} (ht : Set.range t = (M : Set P))
    (hC : C ∈ maximalChains P) {x₁ : P}
    (hx₁ : IsGreatest ((C \ M : Finset P) : Set P) x₁) :
    (chainInIndex M t C = m + 1 ∧ Maximal ⊤ x₁) ∨
      ∃ hle : chainInIndex M t C ≤ m,
        x₁ ⋖ t ⟨chainInIndex M t C - 1, Nat.sub_one_lt_of_le (one_le_chainInIndex M t C) hle⟩ := by
  classical
  obtain ⟨hx₁C, hx₁M⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx₁.1)
  have hCchain := isChain_of_mem_maximalChains hC
  by_cases hle : chainInIndex M t C ≤ m
  · right
    refine ⟨hle, ?_⟩
    obtain ⟨i, y, hyC, _, hin, hci⟩ := exists_inEdge_of_chainInIndex_le hM hNoSplit hC hle
    have hidx : (⟨chainInIndex M t C - 1,
        Nat.sub_one_lt_of_le (one_le_chainInIndex M t C) hle⟩ : Fin m) = i :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
    have hyx₁ : y ≤ x₁ :=
      hx₁.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hyC, (isInEdge_iff.mp hin).2.1⟩))
    have hx₁_lt_ti : x₁ < t i :=
      hidx ▸ mem_sdiff_chain_lt_inEdge hM hNoSplit ht hC hx₁C hx₁M hle
    have hcov := (isInEdge_iff.mp hin).2.2
    have hx₁_eq_y : x₁ = y :=
      (eq_or_lt_of_le hyx₁).resolve_right (fun hlt ↦ hcov.2 hlt hx₁_lt_ti) |>.symm
    exact hx₁_eq_y ▸ hcov
  · left
    have hsucc : chainInIndex M t C = m + 1 := by
      have := chainInIndex_le M t C
      omega
    refine ⟨hsucc, trivial, fun z _ hx₁z ↦ ?_⟩
    have hC_le_x₁ : ∀ u ∈ C, u ≤ x₁ := by
      intro u huC
      by_contra hnot_le
      have hx₁u : x₁ < u :=
        lt_of_le_of_ne ((hCchain hx₁C huC fun h ↦ hnot_le (h ▸ le_rfl)).resolve_right hnot_le)
          fun h ↦ hnot_le (h ▸ le_rfl)
      obtain ⟨v, hvC, _, hx₁v⟩ := exists_covBy_right_of_mem_maximalChain hC hx₁C huC hx₁u
      have hvM : v ∈ (M : Set P) := by
        by_contra hvM
        exact not_lt_of_ge (hx₁.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hvC, hvM⟩))) hx₁v.lt
      obtain ⟨i, hiv⟩ := ht ▸ hvM
      have hin : IsInEdge P (M : Set P) x₁ (t i) :=
        isInEdge_iff.mpr ⟨hiv ▸ hvM, hx₁M, hiv ▸ hx₁v⟩
      have heq := chainInIndex_eq_add_one_of_isInEdge hM hNoSplit hC (hiv ▸ hvC) hx₁C hin
      omega
    have hins : IsChain (· ≤ ·) (insert z (C : Set P)) :=
      hCchain.insert fun u huC _ ↦ .inr ((hC_le_x₁ u huC).trans hx₁z)
    have hzC : z ∈ C := by
      rw [← Finset.mem_coe, (mem_maximalChains_iff.mp hC).2 hins (Set.subset_insert _ _)]
      exact Set.mem_insert z _
    exact hC_le_x₁ z hzC

end ChainLabeling

end Papers.arxiv_2305_17541

