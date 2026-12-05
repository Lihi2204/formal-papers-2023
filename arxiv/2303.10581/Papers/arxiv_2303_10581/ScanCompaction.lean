module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Carrasco, Héctor Ferrada, Cristóbal
   A. Navarro, Nancy Hitschfeld, "An Evaluation of GPU Filters for Accelerating the 2D Convex
   Hull", arXiv:2303.10581, https://arxiv.org/abs/2303.10581. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_10581/README.md.
-/

public import Papers.arxiv_2303_10581.Defs
public import Papers.arxiv_2303_10581.OctagonGeometry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Parallel Scan Compaction and Equivalence of the Four GPU Filter Variants (`arXiv:2303.10581`)

Correctness of exclusive prefix-sum compaction, the two-level tensor-core segmented + global scan
identity (`segment[pos] + global[pos / segSize]`), exact equivalence of all four GPU filtering
variants (`proposed-filter`, `thrust-scan`, `thrust-copy`, `cub-flagged`), and end-to-end
convex-hull preservation for Algorithm 1 of Carrasco, Ferrada, Navarro, and Hitschfeld
(*"An Evaluation of GPU Filters for Accelerating the 2D Convex Hull"*, `arXiv:2303.10581`,
Sections 3.2–3.3 and Section 4, `main.tex:261–358`).

## Main results

* `Papers.arxiv_2303_10581.exclusiveScan_lt_selectedCount`, `exclusiveScan_strictMono_of_true`,
  `exclusiveScan_injOn_true`, `exclusiveScan_bijOn`: exclusive scan maps selected indices
  bijectively and conflict-free onto `{0, ..., n' - 1}` with `n' ≤ n`.
* `Papers.arxiv_2303_10581.segmentedScan_add_globalScan_eq_exclusiveScan`: exact identity
  `segment[pos] + global[pos / segSize] = exclusiveScan[pos]` for Variant #1 (`main.tex:325`).
* `Papers.arxiv_2303_10581.proposedFilterCompact_eq_thrustScanCompact`,
  `ofFn_thrustScanCompact_eq_thrustCopyCompact`, `ofFn_proposedFilterCompact_eq_thrustCopyCompact`,
  `cubFlaggedCompact_length_eq_numSelected`: exact equivalence of all four Section 4 compaction
  variants (`proposed-filter`, `thrust-scan`, `thrust-copy`, `cub-flagged`).
* `Papers.arxiv_2303_10581.convexHull_filterPipeline_eq` and
  `extremePoints_convexHull_filterPipeline_eq`: end-to-end Algorithm 1 correctness.

## References

* R. Carrasco, H. Ferrada, C. A. Navarro, N. Hitschfeld, *"An Evaluation of GPU Filters for
  Accelerating the 2D Convex Hull"*, `arXiv:2303.10581`, 2023.
-/

public section

namespace Papers.arxiv_2303_10581

/-! ### Exclusive Scan Properties and Conflict-Free Parallel Scatter -/

/-- The number of retained candidates `n' = selectedCount flag` never exceeds the input size `n`. -/
theorem selectedCount_le {n : ℕ} (flag : Fin n → Bool) : selectedCount flag ≤ n := by
  rw [selectedCount_eq_prefixSum, TauCeti.prefixSum_of_le le_rfl]
  calc ∑ i : Fin n, flagBit flag i ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ ↦ flagBit_le_one flag i
    _ = n := by simp

/-- `exclusiveScan` is monotone in the array index. -/
theorem exclusiveScan_mono {n : ℕ} (flag : Fin n → Bool) {i j : Fin n} (hij : i ≤ j) :
    exclusiveScan flag i ≤ exclusiveScan flag j := by
  rw [exclusiveScan_eq_prefixSum, exclusiveScan_eq_prefixSum]
  exact TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hij

/-- `exclusiveScan` strictly increases after every selected (`true`) index. -/
theorem exclusiveScan_strictMono_of_true {n : ℕ} (flag : Fin n → Bool) {i j : Fin n}
    (hij : i < j) (hi : flag i = true) :
    exclusiveScan flag i < exclusiveScan flag j := by
  rw [exclusiveScan_eq_prefixSum, exclusiveScan_eq_prefixSum]
  have hsucc : TauCeti.prefixSum i.val (flagBit flag) + 1 =
      TauCeti.prefixSum (i.val + 1) (flagBit flag) := by
    rw [TauCeti.prefixSum_succ i.isLt, flagBit_eq_one_of_true hi]
  have hle : TauCeti.prefixSum (i.val + 1) (flagBit flag) ≤
      TauCeti.prefixSum j.val (flagBit flag) :=
    TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.succ_le_of_lt hij)
  omega

/-- Every selected index has a scatter target strictly below `selectedCount flag`. -/
theorem exclusiveScan_lt_selectedCount {n : ℕ} (flag : Fin n → Bool) {i : Fin n}
    (hi : flag i = true) : exclusiveScan flag i < selectedCount flag := by
  rw [exclusiveScan_eq_prefixSum, selectedCount_eq_prefixSum]
  have hsucc : TauCeti.prefixSum i.val (flagBit flag) + 1 =
      TauCeti.prefixSum (i.val + 1) (flagBit flag) := by
    rw [TauCeti.prefixSum_succ i.isLt, flagBit_eq_one_of_true hi]
  have hle : TauCeti.prefixSum (i.val + 1) (flagBit flag) ≤
      TauCeti.prefixSum n (flagBit flag) :=
    TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.succ_le_of_lt i.isLt)
  omega

/-- **Zero Write Conflicts in Parallel Scatter**: distinct selected indices receive distinct
exclusive-scan destination addresses. -/
theorem exclusiveScan_injOn_true {n : ℕ} (flag : Fin n → Bool) :
    Set.InjOn (exclusiveScan flag) {i : Fin n | flag i = true} := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (exclusiveScan_strictMono_of_true flag hlt hi))
  · rfl
  · exact absurd heq (ne_of_gt (exclusiveScan_strictMono_of_true flag hgt hj))

/-- `selectedCount flag` equals the cardinality of the filtered index finset. -/
theorem selectedCount_eq_card_filter {n : ℕ} (flag : Fin n → Bool) :
    selectedCount flag = (Finset.univ.filter fun i : Fin n ↦ flag i = true).card := by
  rw [selectedCount_eq_prefixSum, TauCeti.prefixSum_of_le le_rfl]
  calc ∑ i : Fin n, flagBit flag i
      = ∑ i : Fin n, if flag i = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          cases hi : flag i <;> simp [hi]
    _ = (Finset.univ.filter fun i : Fin n ↦ flag i = true).card := by
          simp [Finset.sum_boole]

/-- `exclusiveScan flag i` counts the selected indices strictly preceding `i`. -/
theorem exclusiveScan_eq_card_filter {n : ℕ} (flag : Fin n → Bool) (i : Fin n) :
    exclusiveScan flag i =
      (Finset.univ.filter fun j : Fin n ↦ j.val < i.val ∧ flag j = true).card := by
  rw [exclusiveScan_eq_prefixSum, TauCeti.prefixSum_def]
  calc ∑ j : Fin n with j.val < i.val, flagBit flag j
      = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val),
          if flag j = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          cases hj : flag j <;> simp [hj]
    _ = ((Finset.univ.filter fun j : Fin n ↦ j.val < i.val).filter fun j ↦ flag j = true).card := by
          simp [Finset.sum_boole]
    _ = (Finset.univ.filter fun j : Fin n ↦ j.val < i.val ∧ flag j = true).card := by
          rw [Finset.filter_filter]

/-- `selectedCount flag` equals the length of `(List.finRange n).filter flag`. -/
theorem selectedCount_eq_filter_length {n : ℕ} (flag : Fin n → Bool) :
    selectedCount flag = ((List.finRange n).filter flag).length := by
  rw [selectedCount_eq_card_filter]
  have hnodup : ((List.finRange n).filter flag).Nodup := (List.nodup_finRange n).filter flag
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

private theorem exclusiveScan_getElem_filter {n : ℕ} (flag : Fin n → Bool)
    (k : ℕ) (hk : k < ((List.finRange n).filter flag).length) :
    exclusiveScan flag (((List.finRange n).filter flag)[k]'hk) = k := by
  set L := (List.finRange n).filter flag
  have hpair : L.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter flag
  have hmono : StrictMono (fun r : Fin L.length ↦ L[r.val]'r.isLt) := by
    intro a b hab
    exact List.pairwise_iff_getElem.mp hpair a.val b.val a.isLt b.isLt hab
  rw [exclusiveScan_eq_card_filter]
  have hbij : (Finset.univ.filter fun j : Fin n ↦ j.val < (L[k]'hk).val ∧ flag j = true) =
      (Finset.univ.filter fun r : Fin L.length ↦ r.val < k).image
        (fun r : Fin L.length ↦ L[r.val]'r.isLt) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hjlt, hfj⟩
      have hjmem : j ∈ L := List.mem_filter.mpr ⟨List.mem_finRange j, hfj⟩
      obtain ⟨r, hrlt, rfl⟩ := List.getElem_of_mem hjmem
      refine ⟨⟨r, hrlt⟩, ?_, rfl⟩
      by_contra hge
      have hle : k ≤ r := Nat.le_of_not_lt hge
      have hfin_le : (⟨k, hk⟩ : Fin L.length) ≤ ⟨r, hrlt⟩ := hle
      have hval_le : (L[k]'hk).val ≤ (L[r]'hrlt).val := hmono.monotone hfin_le
      omega
    · rintro ⟨r, hrlt, rfl⟩
      have hmemL : L[r.val]'r.isLt ∈ L := List.getElem_mem r.isLt
      have hfr : flag (L[r.val]'r.isLt) = true := (List.mem_filter.mp hmemL).2
      have hlt : L[r.val]'r.isLt < L[k]'hk := hmono (show r < ⟨k, hk⟩ from hrlt)
      exact ⟨hlt, hfr⟩
  rw [hbij, Finset.card_image_of_injective _ hmono.injective]
  have hcard : (Finset.univ.filter fun r : Fin L.length ↦ r.val < k).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr hr
    · intro a _ b _ h
      exact Fin.ext h
    · intro m hm
      have hmlt : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, lt_trans hmlt hk⟩, by simp [hmlt], rfl⟩
  rw [hcard, Finset.card_range]

/-- **Bijectivity of Exclusive Scan**: `exclusiveScan flag` maps the selected indices
`{i : Fin n | flag i = true}` bijectively onto `{k : ℕ | k < selectedCount flag}`. -/
theorem exclusiveScan_bijOn {n : ℕ} (flag : Fin n → Bool) :
    Set.BijOn (exclusiveScan flag) {i : Fin n | flag i = true}
      {k : ℕ | k < selectedCount flag} := by
  refine ⟨fun i hi ↦ exclusiveScan_lt_selectedCount flag hi, exclusiveScan_injOn_true flag, ?_⟩
  intro k hk
  have hk' : k < ((List.finRange n).filter flag).length := by
    rwa [← selectedCount_eq_filter_length]
  refine ⟨((List.finRange n).filter flag)[k]'hk', ?_, exclusiveScan_getElem_filter flag k hk'⟩
  have hmem := List.getElem_mem hk'
  exact (List.mem_filter.mp hmem).2

/-! ### Two-Level Segmented + Global Scan Exact Identity (Variant #1, `main.tex:321–326`) -/

/-- `globalScan flag segSize q` agrees with `TauCeti.prefixSum q` on the array of segment totals. -/
theorem globalScan_eq_prefixSum {n : ℕ} (flag : Fin n → Bool) {segSize q : ℕ}
    (hq : q ≤ numSegments n segSize) :
    globalScan flag segSize q =
      TauCeti.prefixSum q
        (fun k : Fin (numSegments n segSize) ↦ segmentTotal flag segSize k.val) := by
  rw [globalScan_eq_sum, TauCeti.prefixSum_eq_sum_range, Nat.min_eq_left hq]

/-- **Segmented + Global Scan Identity (Section 4.1.1, `main.tex:325`)**: for every positive segment
size `segSize` and every array index `pos : Fin n`,
`segmentedScan[pos] + globalScan[pos / segSize] = exclusiveScan[pos]`. -/
theorem segmentedScan_add_globalScan_eq_exclusiveScan {n : ℕ} (flag : Fin n → Bool)
    {segSize : ℕ} (hseg : 0 < segSize) (pos : Fin n) :
    segmentedGlobalAddr flag segSize pos = exclusiveScan flag pos := by
  rw [segmentedGlobalAddr_eq_add, segmentedScan_eq_sum, globalScan_eq_sum,
    exclusiveScan_eq_prefixSum, TauCeti.prefixSum_def]
  set q := pos.val / segSize
  have hqmul : q * segSize ≤ pos.val := Nat.div_mul_le_self pos.val segSize
  -- Step 1: Express `globalScan` as the sum over all `j : Fin n` with `j.val < q * segSize`.
  have hglob : ∑ k ∈ Finset.range q, segmentTotal flag segSize k =
      ∑ j : Fin n with j.val < q * segSize, flagBit flag j := by
    have hdisj : (Finset.range q : Set ℕ).PairwiseDisjoint
        (fun k ↦ Finset.univ.filter fun j : Fin n ↦
          k * segSize ≤ j.val ∧ j.val < (k + 1) * segSize) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hja hjb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hja hjb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : (a + 1) * segSize ≤ b * segSize := Nat.mul_le_mul_right segSize hlt
        omega
      · have hle : (b + 1) * segSize ≤ a * segSize := Nat.mul_le_mul_right segSize hgt
        omega
    have hunion : (Finset.range q).biUnion
        (fun k ↦ Finset.univ.filter fun j : Fin n ↦
          k * segSize ≤ j.val ∧ j.val < (k + 1) * segSize) =
        Finset.univ.filter fun j : Fin n ↦ j.val < q * segSize := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨k, hk, _, hjlt⟩
        have hle : (k + 1) * segSize ≤ q * segSize := Nat.mul_le_mul_right segSize hk
        omega
      · intro hjlt
        refine ⟨j.val / segSize, (Nat.div_lt_iff_lt_mul hseg).mpr hjlt,
          Nat.div_mul_le_self j.val segSize, ?_⟩
        rw [Nat.add_mul, one_mul]
        exact Nat.lt_div_mul_add hseg
    calc ∑ k ∈ Finset.range q, segmentTotal flag segSize k
        = ∑ k ∈ Finset.range q,
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦
              k * segSize ≤ j.val ∧ j.val < (k + 1) * segSize), flagBit flag j := by
            refine Finset.sum_congr rfl fun k _ ↦ segmentTotal_eq_sum flag segSize k
      _ = ∑ j ∈ (Finset.range q).biUnion (fun k ↦ Finset.univ.filter fun j : Fin n ↦
              k * segSize ≤ j.val ∧ j.val < (k + 1) * segSize), flagBit flag j :=
            (Finset.sum_biUnion hdisj).symm
      _ = ∑ j : Fin n with j.val < q * segSize, flagBit flag j := by
            rw [hunion]
  -- Step 2: Combine `[0, q * segSize)` and `[q * segSize, pos.val)` into `[0, pos.val)`.
  rw [hglob, add_comm]
  have hdisj2 : Disjoint
      (Finset.univ.filter fun j : Fin n ↦ j.val < q * segSize)
      (Finset.univ.filter fun j : Fin n ↦ q * segSize ≤ j.val ∧ j.val < pos.val) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega
  rw [← Finset.sum_union hdisj2]
  congr 1
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-! ### Exact Equivalence of All Four GPU Filter Variants (Section 4) -/

/-- **Variant #1 = Variant #2**: for every positive segment size, `proposed-filter`
(segmented + global scan compaction) produces the exact same compacted array as `thrust-scan`. -/
theorem proposedFilterCompact_eq_thrustScanCompact {α : Type*} {n : ℕ} (pts : Fin n → α)
    (flag : Fin n → Bool) {segSize : ℕ} (hseg : 0 < segSize) (default : α) :
    proposedFilterCompact pts flag segSize default = thrustScanCompact pts flag default := by
  rw [proposedFilterCompact_eq_scatter, thrustScanCompact_eq_scatter]
  exact scatterCompact_congr_addr pts flag
    (fun i _ ↦ segmentedScan_add_globalScan_eq_exclusiveScan flag hseg i) default

/-- Entrywise characterization of `thrustScanCompact` against the filtered index list. -/
theorem thrustScanCompact_apply_eq_filter {α : Type*} {n : ℕ} (pts : Fin n → α)
    (flag : Fin n → Bool) (default : α) (k : Fin (selectedCount flag)) :
    thrustScanCompact pts flag default k =
      pts (((List.finRange n).filter flag)[k.val]'(by
        rw [← selectedCount_eq_filter_length]; exact k.isLt)) := by
  have hk : k.val < ((List.finRange n).filter flag).length := by
    rw [← selectedCount_eq_filter_length]; exact k.isLt
  set idx := ((List.finRange n).filter flag)[k.val]'hk
  have hfi : flag idx = true := (List.mem_filter.mp (List.getElem_mem hk)).2
  have hai : exclusiveScan flag idx = k.val := exclusiveScan_getElem_filter flag k.val hk
  rw [thrustScanCompact_eq_scatter]
  refine scatterCompact_apply_eq pts flag (exclusiveScan flag) default hfi hai ?_
  intro j hfj haj
  exact exclusiveScan_injOn_true flag hfj hfi (haj.trans hai.symm)

/-- **Variant #2 = Variant #3**: converting the `thrust-scan` compacted array to a list yields the
exact same sequence as `thrust-copy` (`copy_if`), independently of `default`. -/
theorem ofFn_thrustScanCompact_eq_thrustCopyCompact {α : Type*} {n : ℕ} (pts : Fin n → α)
    (flag : Fin n → Bool) (default : α) :
    List.ofFn (thrustScanCompact pts flag default) = thrustCopyCompact pts flag := by
  rw [thrustCopyCompact_eq_map_filter]
  refine List.ext_getElem ?_ ?_
  · simp [selectedCount_eq_filter_length]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_map]
    exact thrustScanCompact_apply_eq_filter pts flag default ⟨i, by simpa using hi₁⟩

/-- **Variant #1 = Variant #3**: converting the `proposed-filter` compacted array to a list yields
the exact same sequence as `thrust-copy` (`copy_if`), for every positive segment size. -/
theorem ofFn_proposedFilterCompact_eq_thrustCopyCompact {α : Type*} {n : ℕ} (pts : Fin n → α)
    (flag : Fin n → Bool) {segSize : ℕ} (hseg : 0 < segSize) (default : α) :
    List.ofFn (proposedFilterCompact pts flag segSize default) = thrustCopyCompact pts flag := by
  rw [proposedFilterCompact_eq_thrustScanCompact pts flag hseg default]
  exact ofFn_thrustScanCompact_eq_thrustCopyCompact pts flag default

/-- **Variant #4 (`cub-flagged`) consistency**: the returned `d_out` length equals
`d_num_selected_out = selectedCount flag` and matches `thrust-copy` (`d_out`). -/
theorem cubFlaggedCompact_length_eq_numSelected {α : Type*} {n : ℕ} (pts : Fin n → α)
    (flag : Fin n → Bool) :
    (cubFlaggedCompact pts flag).out.length = (cubFlaggedCompact pts flag).numSelected := by
  rw [cubFlaggedCompact_out, cubFlaggedCompact_numSelected, thrustCopyCompact_eq_map_filter,
    List.length_map, selectedCount_eq_filter_length]

/-- Exact membership characterization for the compacted output of all four variants. -/
theorem mem_thrustCopyCompact_iff {α : Type*} {n : ℕ} (pts : Fin n → α) (flag : Fin n → Bool)
    (x : α) : x ∈ thrustCopyCompact pts flag ↔ ∃ i : Fin n, flag i = true ∧ pts i = x := by
  rw [thrustCopyCompact_eq_map_filter, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (List.mem_filter.mp hi).2, rfl⟩
  · rintro ⟨i, hfi, rfl⟩
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hfi⟩, rfl⟩

/-! ### End-to-End Correctness of Algorithm 1 (`main.tex:281–293`) -/

/-- The candidate set produced by `filterPipeline` has length at most `n`. -/
theorem filterPipeline_length_le {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (hn : 0 < n) :
    (filterPipeline pts hn).length ≤ n := by
  rw [filterPipeline_eq, thrustCopyCompact_eq_map_filter, List.length_map,
    ← selectedCount_eq_filter_length]
  exact selectedCount_le _

/-- Exact set equality between the `filterPipeline` output and the geometric candidate subset. -/
theorem setOf_mem_filterPipeline_eq {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (hn : 0 < n) :
    {p | p ∈ filterPipeline pts hn} =
      {p ∈ Set.range pts | isCandidate (findingPolygon pts hn) p} := by
  ext p
  rw [Set.mem_ofPred_eq, filterPipeline_eq, mem_thrustCopyCompact_iff]
  constructor
  · rintro ⟨i, hfi, rfl⟩
    exact ⟨⟨i, rfl⟩, (buildingFilter_eq_true_iff pts (findingPolygon pts hn) i).mp hfi⟩
  · rintro ⟨⟨i, rfl⟩, hc⟩
    exact ⟨i, (buildingFilter_eq_true_iff pts (findingPolygon pts hn) i).mpr hc, rfl⟩

/-- **End-to-End Algorithm 1 Convex Hull Preservation (`main.tex:281–293`)**: running
`findingPolygon`, `buildingFilter`, and any of the four equivalent compaction variants preserves
`convexHull ℝ (Set.range pts)` exactly. -/
theorem convexHull_filterPipeline_eq {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (hn : 0 < n) :
    convexHull ℝ {p | p ∈ filterPipeline pts hn} = convexHull ℝ (Set.range pts) := by
  rw [setOf_mem_filterPipeline_eq pts hn]
  exact (findingPolygon_isManhattanOctagon pts hn).convexHull_candidates_eq

/-- End-to-end extreme-point preservation for Algorithm 1. -/
theorem extremePoints_convexHull_filterPipeline_eq {n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (hn : 0 < n) :
    (convexHull ℝ {p | p ∈ filterPipeline pts hn}).extremePoints ℝ =
      (convexHull ℝ (Set.range pts)).extremePoints ℝ := by
  rw [convexHull_filterPipeline_eq pts hn]

/-- End-to-end convex-hull preservation specifically for Variant #1 (`proposed-filter`) with any
positive segment size `segSize`. -/
theorem convexHull_proposedFilter_eq {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (hn : 0 < n) {segSize : ℕ} (hseg : 0 < segSize) (default : EuclideanSpace ℝ (Fin 2)) :
    convexHull ℝ (Set.range (proposedFilterCompact pts
      (buildingFilter pts (findingPolygon pts hn)) segSize default)) =
      convexHull ℝ (Set.range pts) := by
  have hset : Set.range (proposedFilterCompact pts
      (buildingFilter pts (findingPolygon pts hn)) segSize default) =
      {p | p ∈ filterPipeline pts hn} := by
    ext p
    rw [Set.mem_range, Set.mem_ofPred_eq, filterPipeline_eq,
      ← ofFn_proposedFilterCompact_eq_thrustCopyCompact pts _ hseg default, List.mem_ofFn]
  rw [hset]
  exact convexHull_filterPipeline_eq pts hn

/-- End-to-end convex-hull preservation specifically for Variant #2 (`thrust-scan`). -/
theorem convexHull_thrustScan_eq {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (hn : 0 < n) (default : EuclideanSpace ℝ (Fin 2)) :
    convexHull ℝ (Set.range (thrustScanCompact pts
      (buildingFilter pts (findingPolygon pts hn)) default)) =
      convexHull ℝ (Set.range pts) := by
  have hset : Set.range (thrustScanCompact pts
      (buildingFilter pts (findingPolygon pts hn)) default) =
      {p | p ∈ filterPipeline pts hn} := by
    ext p
    rw [Set.mem_range, Set.mem_ofPred_eq, filterPipeline_eq,
      ← ofFn_thrustScanCompact_eq_thrustCopyCompact pts _ default, List.mem_ofFn]
  rw [hset]
  exact convexHull_filterPipeline_eq pts hn

/-- End-to-end convex-hull preservation specifically for Variant #4 (`cub-flagged`). -/
theorem convexHull_cubFlagged_eq {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (hn : 0 < n) :
    convexHull ℝ {p | p ∈ (cubFlaggedCompact pts
      (buildingFilter pts (findingPolygon pts hn))).out} =
      convexHull ℝ (Set.range pts) := by
  rw [cubFlaggedCompact_out, ← filterPipeline_eq]
  exact convexHull_filterPipeline_eq pts hn

end Papers.arxiv_2303_10581
