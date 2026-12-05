module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2312_09363.CellPartition
public import Papers.arxiv_2312_09363.PartitionOfUnity

import Mathlib.Topology.Algebra.Order.Floor

/-!
# Counterexample to Uniform Vanishing of Small-Ball Measures and `m^n → ∞`

This module formalizes an explicit counterexample to the uniform small-ball vanishing step (line
518) and the divergence claim `\lim_{n → ∞} m^n = ∞` in Section 6 (`\label{dim}`, lines 510–523)
of V. Manuilov, *A continuous field of Roe algebras*, `arXiv:2312.09363` (2025-03-05 revision).

We construct `ShrinkSegmentsX = ↥ShrinkSegmentsSet` inside `ℝ` as the union of the disjoint closed
intervals `I_k = [2k, 2k + (1 / 2) ^ (k + 2)]` (`k : ℕ`), equipped with the atomless Borel measure
`shrinkSegmentsMeasure` assigning rescaled Lebesgue mass `1` to each `I_k`. All standing and local
hypotheses hold (`ProperSpace`, `Nonempty`, `PerfectSpace`, `NullSingletonClass`,
`HasBoundedGeometryMeasure`, a controlled Delone sequence converging to
`ShrinkSegmentsX`, and a clopen cell partition on `D_0` satisfying both
`IsNullBoundaryPartition` and `IsManuilovPartition`). Because `I_k` has
mass `1` and length `(1 / 2) ^ (k + 2)`, small balls do not vanish uniformly in measure, and for
each `n : ℕ` any segment with `(1 / 2) ^ (k + 2) < 1 / (n + 2)` contains only one point of `D_n`,
forcing `\dim H_{u_k}^n ≤ 1` and `m^n = \inf_{u ∈ D_0} \dim H_u^n ≤ 1`.

## Main declarations

* `ShrinkSegmentsSet`, `isClosed_shrinkSegmentsSet`,
  `ShrinkSegmentsX`, `shrinkBasepoint`,
  `instProperSpaceShrinkSegmentsX`, `instNonemptyShrinkSegmentsX`,
  `instPerfectSpaceShrinkSegmentsX`: carrier, basepoint, and topological instances.
* `shrinkSegmentsMeasure`,
  `instNullSingletonClassShrinkSegmentsMeasure`,
  `hasBoundedGeometryMeasure_shrinkSegmentsMeasure`,
  `exists_pos_forall_pos_exists_le_shrinkSegmentsMeasure_ball`: unit-mass-per-segment
  Borel measure, atomlessness, bounded geometry, and non-vanishing small-ball measure witness.
* `shrinkDeloneSet`, `isDeloneWith_shrinkDeloneSet`,
  `isControlledDelone_shrinkDeloneSet`, `shrinkDeloneSeq`,
  `mem_controlledDeloneSpace_shrinkDeloneSeq`,
  `tendsto_shrinkDeloneSeq_univ`,
  `tendsto_deloneCovRad_shrinkDeloneSeq_zero`,
  `exists_mem_shrinkDeloneSeq_measure_ball_ge_one`: controlled Delone sequence
  converging to `ShrinkSegmentsX` with `\sup_{v ∈ D_n} μ(B_δ(v)) ≥ 1` for all `δ > 0`.
* `shrinkCellPartition`,
  `isNullBoundaryPartition_shrinkCellPartition`,
  `isManuilovPartition_shrinkCellPartition`: clopen single-segment cell partition on
  `D_0` satisfying `(V1)–(V4)` with null complement and null shared boundaries.
* `exists_cellDim_le_one_shrinkDeloneSeq`,
  `exists_controlledDelone_seq_cellDim_le_one`: counterexample theorems showing that
  for every `n : ℕ` and every Delone partition of unity on `D_n`, some cell `V u` contains at most
  one supported bump and spans an `L²(V u)` subspace of dimension at most `1`.

## Source correspondence

* `\label{dim}` (lines 510–523, erratum counterexample) —
  `exists_pos_forall_pos_exists_le_shrinkSegmentsMeasure_ball`,
  `exists_mem_shrinkDeloneSeq_measure_ball_ge_one`,
  `exists_cellDim_le_one_shrinkDeloneSeq`,
  `exists_controlledDelone_seq_cellDim_le_one`.

## Formalization Notes

* Non-uniform small-ball decay and non-divergence of `m^n = \min_{u ∈ D_1} \dim H_u^n` in
  `\label{dim}` (lines 510–523): line 518 deduces `\lim_{n → ∞} \sup_{v ∈ D_n} μ(B_{2 R(D_n)}(v))
  = 0` from `\lim_{n → ∞} R(D_n) = 0` and bounded geometry, and concludes `\lim_{n → ∞} m^n = ∞`.
  Bounded geometry bounds `μ(B_R(x))` for each fixed `R > 0` without forcing uniform decay as
  `R → 0`. On `(ShrinkSegmentsX, shrinkSegmentsMeasure)`, all assumptions of Sections 1, 3, 5, and
  6 hold, yet `\sup_{v ∈ D_n} μ(B_{2 R(D_n)}(v)) ≥ 1` and `m^n ≤ 1` for all `n : ℕ`.
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal Topology

open Metric MeasureTheory
namespace Papers.arxiv_2312_09363

/-! ### Shrinking-segments metric carrier `ShrinkSegmentsX` -/

/-- Union of shrinking closed segments `⋃ k : ℕ, [2k, 2k + (1 / 2) ^ (k + 2)]` in `ℝ`. -/
noncomputable def ShrinkSegmentsSet : Set ℝ :=
  ⋃ k : ℕ, Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + (1 / 2 : ℝ) ^ (k + 2))

lemma shrinkSegmentsSet_def :
    ShrinkSegmentsSet = ⋃ k : ℕ, Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + (1 / 2 : ℝ) ^ (k + 2)) := rfl

private noncomputable def shrinkSegReal (k : ℕ) : Set ℝ :=
  Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + (1 / 2 : ℝ) ^ (k + 2))

private lemma shrinkSegLen_pos (k : ℕ) : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity

private lemma shrinkSegLen_le_quarter (k : ℕ) : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 2 k)).trans_eq (by norm_num)

private lemma mem_shrinkSegmentsSet_iff {x : ℝ} :
    x ∈ ShrinkSegmentsSet ↔ ∃ k : ℕ, x ∈ shrinkSegReal k := by
  rw [shrinkSegmentsSet_def]; exact Set.mem_iUnion

private lemma dist_ge_seven_fourths_of_ne {j k : ℕ} (hjk : j ≠ k) {x y : ℝ}
    (hx : x ∈ shrinkSegReal j) (hy : y ∈ shrinkSegReal k) : (7 / 4 : ℝ) ≤ dist x y := by
  wlog hlt : j < k generalizing j k x y
  · rw [dist_comm]; exact this hjk.symm hy hx ((Nat.lt_or_gt_of_ne hjk).resolve_left hlt)
  have hjk_real : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hx_hi : x ≤ 2 * (j : ℝ) + 1 / 4 := by linarith [hx.2, shrinkSegLen_le_quarter j]
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1])]; linarith [hy.1]

private lemma eq_of_mem_shrinkSegReal {j k : ℕ} {x : ℝ}
    (hxj : x ∈ shrinkSegReal j) (hxk : x ∈ shrinkSegReal k) : j = k := by
  by_contra hne
  have hge := dist_ge_seven_fourths_of_ne hne hxj hxk
  rw [dist_self] at hge; norm_num at hge

private lemma floor_half_eq_of_mem_shrinkSegReal {k : ℕ} {x : ℝ} (hx : x ∈ shrinkSegReal k) :
    ⌊x / 2⌋₊ = k := by
  have hx_nonneg : 0 ≤ x / 2 := by linarith [hx.1, (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
  rw [Nat.floor_eq_iff hx_nonneg]
  exact ⟨by linarith [hx.1], by linarith [hx.2, shrinkSegLen_le_quarter k]⟩

private lemma locallyFinite_shrinkSegReal : LocallyFinite shrinkSegReal := fun x ↦ by
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  refine ((Finset.range (⌊(max x 0 + 1) / 2⌋₊ + 1)).finite_toSet).subset
    fun k ⟨y, hy_seg, hy_b⟩ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  have hy_lt : y < max x 0 + 1 := by
    have h1 : dist y x < 1 := Metric.mem_ball.mp hy_b
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2, le_max_left x 0]
  have hk_lt : (k : ℝ) < (⌊(max x 0 + 1) / 2⌋₊ : ℝ) + 1 :=
    (by linarith [hy_seg.1] : (k : ℝ) < (max x 0 + 1) / 2).trans (Nat.lt_floor_add_one _)
  exact_mod_cast hk_lt

/-- `ShrinkSegmentsSet` is a closed subset of `ℝ`. -/
theorem isClosed_shrinkSegmentsSet : IsClosed ShrinkSegmentsSet := by
  rw [shrinkSegmentsSet_def]; exact locallyFinite_shrinkSegReal.isClosed_iUnion fun _ ↦ isClosed_Icc

/-- Subspace metric carrier `↥ShrinkSegmentsSet` of shrinking closed segments in `ℝ`. -/
abbrev ShrinkSegmentsX : Type := ↥ShrinkSegmentsSet

/-- Canonical basepoint `0 ∈ [0, 1 / 4] ⊆ ShrinkSegmentsSet` of `ShrinkSegmentsX`. -/
noncomputable def shrinkBasepoint : ShrinkSegmentsX := ⟨0, Set.mem_iUnion.mpr ⟨0, by norm_num⟩⟩

@[simp] lemma coe_shrinkBasepoint : (shrinkBasepoint : ℝ) = 0 := rfl

private noncomputable def shrinkSegLeftPt (k : ℕ) : ShrinkSegmentsX :=
  ⟨2 * (k : ℝ), mem_shrinkSegmentsSet_iff.mpr ⟨k, le_rfl, by linarith [shrinkSegLen_pos k]⟩⟩

@[simp] private lemma coe_shrinkSegLeftPt (k : ℕ) : (shrinkSegLeftPt k : ℝ) = 2 * (k : ℝ) := rfl

private noncomputable def shrinkSegIdx (x : ShrinkSegmentsX) : ℕ := ⌊(x : ℝ) / 2⌋₊

private lemma coe_mem_shrinkSegReal_idx (x : ShrinkSegmentsX) :
    (x : ℝ) ∈ shrinkSegReal (shrinkSegIdx x) := by
  obtain ⟨k, hk⟩ := mem_shrinkSegmentsSet_iff.mp x.2
  rwa [show shrinkSegIdx x = k from floor_half_eq_of_mem_shrinkSegReal hk]

/-- `ShrinkSegmentsX` is a proper metric space as a closed subspace of `ℝ`. -/
instance instProperSpaceShrinkSegmentsX : ProperSpace ShrinkSegmentsX where
  isCompact_closedBall x r := by
    have himg : Subtype.val '' Metric.closedBall x r =
        ShrinkSegmentsSet ∩ Metric.closedBall (x : ℝ) r := by
      ext z
      simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, mem_inter_iff,
        Metric.mem_closedBall, Subtype.dist_eq]
      exact ⟨fun ⟨hz, hdist⟩ ↦ ⟨hz, hdist⟩, fun ⟨hz, hdist⟩ ↦ ⟨hz, hdist⟩⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, himg]
    exact (isCompact_closedBall (x : ℝ) r).inter_left isClosed_shrinkSegmentsSet

/-- `ShrinkSegmentsX` is nonempty, witnessed by `shrinkBasepoint`. -/
instance instNonemptyShrinkSegmentsX : Nonempty ShrinkSegmentsX := ⟨shrinkBasepoint⟩

/-- `ShrinkSegmentsX` has no isolated points (`PerfectSpace`), since every component segment
`[2k, 2k + (1 / 2) ^ (k + 2)]` has strictly positive length. -/
instance instPerfectSpaceShrinkSegmentsX : PerfectSpace ShrinkSegmentsX := by
  refine ⟨preperfect_iff_nhds.mpr fun x _ U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let k : ℕ := shrinkSegIdx x
  have hx : (x : ℝ) ∈ shrinkSegReal k := coe_mem_shrinkSegReal_idx x
  set L : ℝ := (1 / 2 : ℝ) ^ (k + 2)
  set δ : ℝ := min (ε / 2) (L / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (shrinkSegLen_pos k))
  have hδ_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_L : δ ≤ L / 2 := min_le_right _ _
  rcases le_or_gt (x : ℝ) (2 * (k : ℝ) + L / 2) with hleft | hright
  · let y : ShrinkSegmentsX :=
      ⟨(x : ℝ) + δ, mem_shrinkSegmentsSet_iff.mpr ⟨k, by linarith [hx.1], by linarith⟩⟩
    have hyx_dist : dist y x < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδ_ε
    exact ⟨y, ⟨hball (Metric.mem_ball.mpr hyx_dist), trivial⟩,
      fun h ↦ hδ.ne' (by simpa [y] using congrArg Subtype.val h)⟩
  · let y : ShrinkSegmentsX :=
      ⟨(x : ℝ) - δ, mem_shrinkSegmentsSet_iff.mpr ⟨k, by linarith, by linarith [hx.2]⟩⟩
    have hyx_dist : dist y x < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact hδ_ε
    exact ⟨y, ⟨hball (Metric.mem_ball.mpr hyx_dist), trivial⟩,
      fun h ↦ hδ.ne' (by linarith [congrArg Subtype.val h])⟩

/-! ### Unit-mass-per-segment Borel measure `shrinkSegmentsMeasure` -/

/-- Atomless Borel measure on `ShrinkSegmentsX` assigning rescaled Lebesgue mass `1` (density
`2 ^ (k + 2)`) to each segment `[2k, 2k + (1 / 2) ^ (k + 2)]`. -/
noncomputable def shrinkSegmentsMeasure : Measure ShrinkSegmentsX :=
  Measure.comap (Subtype.val : ShrinkSegmentsX → ℝ)
    (Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) •
      volume.restrict (Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + (1 / 2 : ℝ) ^ (k + 2))))

lemma shrinkSegmentsMeasure_def :
    shrinkSegmentsMeasure = Measure.comap (Subtype.val : ShrinkSegmentsX → ℝ)
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) •
        volume.restrict (Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + (1 / 2 : ℝ) ^ (k + 2)))) := rfl

private lemma shrinkSegmentsMeasure_apply_eq_tsum (S : Set ShrinkSegmentsX) :
    shrinkSegmentsMeasure S =
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) *
        volume (Subtype.val '' S ∩ shrinkSegReal k) := by
  have hemb : MeasurableEmbedding (Subtype.val : ShrinkSegmentsX → ℝ) :=
    MeasurableEmbedding.subtype_coe isClosed_shrinkSegmentsSet.measurableSet
  rw [shrinkSegmentsMeasure_def, hemb.comap_apply, Measure.sum_apply_of_countable]
  refine tsum_congr fun k ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' isClosed_Icc.measurableSet]; rfl

/-- `shrinkSegmentsMeasure` has no atoms (`NullSingletonClass`), since each component is a weighted
restriction of Lebesgue measure on `ℝ`. -/
instance instNullSingletonClassShrinkSegmentsMeasure :
    NullSingletonClass shrinkSegmentsMeasure where
  measure_singleton x := by
    rw [shrinkSegmentsMeasure_apply_eq_tsum, tsum_eq_zero_iff]; intro k
    have hnull : volume (Subtype.val '' ({x} : Set ShrinkSegmentsX) ∩ shrinkSegReal k) = 0 :=
      measure_mono_null (inter_subset_left.trans (by simp)) (measure_singleton (x : ℝ))
    rw [hnull, mul_zero]

private def shrinkSegSub (k : ℕ) : Set ShrinkSegmentsX :=
  {x : ShrinkSegmentsX | (x : ℝ) ∈ shrinkSegReal k}

private lemma image_coe_shrinkSegSub (k : ℕ) :
    Subtype.val '' shrinkSegSub k = shrinkSegReal k := by
  ext y; simp only [shrinkSegSub, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨mem_shrinkSegmentsSet_iff.mpr ⟨k, hy⟩, hy⟩⟩

private lemma shrinkSegmentsMeasure_shrinkSegSub (k : ℕ) :
    shrinkSegmentsMeasure (shrinkSegSub k) = 1 := by
  rw [shrinkSegmentsMeasure_apply_eq_tsum, image_coe_shrinkSegSub, tsum_eq_single k]
  · rw [inter_self, shrinkSegReal, Real.volume_Icc, add_sub_cancel_left,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]; norm_num
  · intro j hjk
    have hdisj : shrinkSegReal k ∩ shrinkSegReal j = ∅ := by
      ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun hyk hyj ↦ hjk (eq_of_mem_shrinkSegReal hyj hyk)
    rw [hdisj, measure_empty, mul_zero]

private lemma shrinkSegmentsMeasure_ball_bounds {R : ℝ} (hR : 0 < R) (x : ShrinkSegmentsX) :
    ENNReal.ofReal (min 1 R) ≤ shrinkSegmentsMeasure (Metric.ball x R) ∧
      shrinkSegmentsMeasure (Metric.ball x R) ≤ ENNReal.ofReal (R + 2) := by
  rw [shrinkSegmentsMeasure_apply_eq_tsum]
  let k : ℕ := shrinkSegIdx x
  have hxk : (x : ℝ) ∈ shrinkSegReal k := coe_mem_shrinkSegReal_idx x
  set a_k : ℝ := 2 * (k : ℝ)
  set L_k : ℝ := (1 / 2 : ℝ) ^ (k + 2)
  set b_k : ℝ := a_k + L_k
  refine ⟨?_, ?_⟩
  · set lo : ℝ := max a_k ((x : ℝ) - R)
    set hi : ℝ := min b_k ((x : ℝ) + R)
    have hIoo_sub : Set.Ioo lo hi ⊆ Subtype.val '' Metric.ball x R ∩ shrinkSegReal k := by
      intro y hy
      have hy_seg : y ∈ shrinkSegReal k :=
        ⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
      refine ⟨⟨⟨y, mem_shrinkSegmentsSet_iff.mpr ⟨k, hy_seg⟩⟩, Metric.mem_ball.mpr ?_, rfl⟩, hy_seg⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a_k ((x : ℝ) - R)).trans_lt hy.1],
        by linarith [hy.2.trans_le (min_le_right b_k ((x : ℝ) + R))]⟩
    have hlen : min L_k R ≤ hi - lo := by
      rcases max_cases a_k ((x : ℝ) - R) with ⟨hlo_eq, _⟩ | ⟨hlo_eq, _⟩ <;>
        rcases min_cases b_k ((x : ℝ) + R) with ⟨hhi_eq, _⟩ | ⟨hhi_eq, _⟩
      · linarith [min_le_left L_k R]
      · linarith [min_le_right L_k R, hxk.1]
      · linarith [min_le_right L_k R, hxk.2]
      · linarith [min_le_right L_k R]
    have hscale : min 1 R ≤ (2 : ℝ) ^ (k + 2) * (hi - lo) := by
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hmul_inv : (2 : ℝ) ^ (k + 2) * L_k = 1 := by dsimp only [L_k]; rw [← mul_pow]; norm_num
      have hmin_le : min 1 R ≤ (2 : ℝ) ^ (k + 2) * min L_k R := by
        rcases le_total L_k R with hLR | hRL
        · rw [min_eq_left hLR, hmul_inv]; exact min_le_left 1 R
        · rw [min_eq_right hRL]
          exact (min_le_right 1 R).trans
            ((one_mul R).symm.le.trans (mul_le_mul_of_nonneg_right hpow_ge hR.le))
      exact hmin_le.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    calc ENNReal.ofReal (min 1 R)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 2) * (hi - lo)) := ENNReal.ofReal_le_ofReal hscale
      _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) * volume (Set.Ioo lo hi) := by
          rw [ENNReal.ofReal_mul (by positivity), Real.volume_Ioo]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) *
            volume (Subtype.val '' Metric.ball x R ∩ shrinkSegReal k) := by gcongr
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) *
            volume (Subtype.val '' Metric.ball x R ∩ shrinkSegReal j) :=
          le_tsum (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) *
            volume (Subtype.val '' Metric.ball x R ∩ shrinkSegReal j)) k
  · set M : ℕ := ⌊R / 2 + 1 / 4⌋₊
    have hM_le : (M : ℝ) ≤ R / 2 + 1 / 4 := Nat.floor_le (by positivity)
    have hM_gt : R / 2 + 1 / 4 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    let s : Finset ℕ := Finset.Icc (k - M) (k + M)
    have hzero_outside : ∀ j ∉ s, ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) *
        volume (Subtype.val '' Metric.ball x R ∩ shrinkSegReal j) = 0 := fun j hj ↦ by
      have hemp : Subtype.val '' Metric.ball x R ∩ shrinkSegReal j = ∅ := by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨z, hz_ball, rfl⟩ hzj; apply hj; rw [Finset.mem_Icc]
        have hzx : |(z : ℝ) - (x : ℝ)| < R := by
          simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hz_ball
        have hjk_hi : 2 * (j : ℝ) - 2 * (k : ℝ) < R + 1 / 4 := by
          linarith [hzj.1, hxk.2, shrinkSegLen_le_quarter k, (abs_lt.mp hzx).2]
        have hkj_hi : 2 * (k : ℝ) - 2 * (j : ℝ) < R + 1 / 4 := by
          linarith [hxk.1, hzj.2, shrinkSegLen_le_quarter j, (abs_lt.mp hzx).1]
        have hj_nat : j < k + M + 1 := by exact_mod_cast (by linarith : (j : ℝ) < k + M + 1)
        have hk_nat : k < j + M + 1 := by exact_mod_cast (by linarith : (k : ℝ) < j + M + 1)
        omega
      rw [hemp, measure_empty, mul_zero]
    have hterm_le_one : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) *
        volume (Subtype.val '' Metric.ball x R ∩ shrinkSegReal j) ≤ 1 := fun j ↦ calc
      ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) *
          volume (Subtype.val '' Metric.ball x R ∩ shrinkSegReal j)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) * volume (shrinkSegReal j) := by
          gcongr; exact inter_subset_right
      _ = 1 := by
          rw [shrinkSegReal, Real.volume_Icc, add_sub_cancel_left,
            ← ENNReal.ofReal_mul (by positivity), ← mul_pow]; norm_num
    have hcard_le : s.card ≤ 2 * M + 1 := by dsimp only [s]; rw [Nat.card_Icc]; omega
    have hcard_real : (s.card : ℝ) ≤ R + 2 := by
      have h1 : (s.card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      push_cast at h1; linarith
    calc ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) *
            volume (Subtype.val '' Metric.ball x R ∩ shrinkSegReal j)
      _ = ∑ j ∈ s, ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) *
            volume (Subtype.val '' Metric.ball x R ∩ shrinkSegReal j) := tsum_eq_sum hzero_outside
      _ ≤ ∑ _j ∈ s, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ ↦ hterm_le_one j
      _ = ENNReal.ofReal (s.card : ℝ) := by simp
      _ ≤ ENNReal.ofReal (R + 2) := ENNReal.ofReal_le_ofReal hcard_real

/-- `(ShrinkSegmentsX, shrinkSegmentsMeasure)` is a metric measure space of bounded geometry: for
every `R > 0` and `x : ShrinkSegmentsX`, `min 1 R ≤ μ(B_R(x)) ≤ R + 2`. -/
theorem hasBoundedGeometryMeasure_shrinkSegmentsMeasure :
    HasBoundedGeometryMeasure shrinkSegmentsMeasure := by
  rw [hasBoundedGeometryMeasure_iff]
  exact fun R hR ↦ ⟨min 1 R, lt_min zero_lt_one hR, R + 2, by positivity,
    shrinkSegmentsMeasure_ball_bounds hR⟩

private lemma shrinkSegSub_subset_ball_leftPt {k : ℕ} {δ : ℝ}
    (hδ : (1 / 2 : ℝ) ^ (k + 2) < δ) :
    shrinkSegSub k ⊆ Metric.ball (shrinkSegLeftPt k) δ := fun y hy ↦ by
  rw [Metric.mem_ball, Subtype.dist_eq, coe_shrinkSegLeftPt, Real.dist_eq,
    abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]

private lemma exists_pow_half_add_two_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 2) < δ := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨k, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k 2)).trans_lt hk⟩

/-- Small-ball measures on `(ShrinkSegmentsX, shrinkSegmentsMeasure)` do **not** vanish uniformly as
`δ → 0⁺`: there exists `c > 0` (namely `c = 1`) such that every radius `δ > 0` admits a point
`x : ShrinkSegmentsX` with `ENNReal.ofReal c ≤ shrinkSegmentsMeasure (Metric.ball x δ)`. -/
theorem exists_pos_forall_pos_exists_le_shrinkSegmentsMeasure_ball :
    ∃ c > 0, ∀ δ > 0, ∃ x : ShrinkSegmentsX,
      ENNReal.ofReal c ≤ shrinkSegmentsMeasure (Metric.ball x δ) := by
  refine ⟨1, one_pos, fun δ hδ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_half_add_two_lt hδ
  refine ⟨shrinkSegLeftPt k, ?_⟩
  rw [ENNReal.ofReal_one, ← shrinkSegmentsMeasure_shrinkSegSub k]
  exact measure_mono (shrinkSegSub_subset_ball_leftPt hk)

/-! ### Controlled Delone sequence `shrinkDeloneSeq` and clopen cell partition -/

/-- Level-`n` mesh subset of `ShrinkSegmentsX`, placing grid points `2k + m / (n + 2)` inside each
segment `[2k, 2k + (1 / 2) ^ (k + 2)]`. -/
noncomputable def shrinkDeloneSet (n : ℕ) : Set ShrinkSegmentsX :=
  {x : ShrinkSegmentsX | ∃ k m : ℕ, (m : ℝ) * (1 / ((n : ℝ) + 2)) ≤ (1 / 2 : ℝ) ^ (k + 2) ∧
    (x : ℝ) = 2 * (k : ℝ) + (m : ℝ) * (1 / ((n : ℝ) + 2))}

lemma shrinkDeloneSet_def (n : ℕ) :
    shrinkDeloneSet n = {x : ShrinkSegmentsX | ∃ k m : ℕ,
      (m : ℝ) * (1 / ((n : ℝ) + 2)) ≤ (1 / 2 : ℝ) ^ (k + 2) ∧
      (x : ℝ) = 2 * (k : ℝ) + (m : ℝ) * (1 / ((n : ℝ) + 2))} := rfl

private lemma shrinkSegLeftPt_mem_shrinkDeloneSet (n k : ℕ) :
    shrinkSegLeftPt k ∈ shrinkDeloneSet n := ⟨k, 0, by simp, by simp⟩

/-- Each `shrinkDeloneSet n` is an `((n + 2)⁻¹, (n + 2)⁻¹)`-Delone subset of `ShrinkSegmentsX`. -/
theorem isDeloneWith_shrinkDeloneSet (n : ℕ) :
    IsDeloneWith (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2)) (shrinkDeloneSet n) := by
  rw [isDeloneWith_iff]
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set h : ℝ := 1 / ((n : ℝ) + 2)
  have hh_pos : 0 < h := one_div_pos.mpr hden
  have hh_half : h ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  refine ⟨hh_pos, hh_pos, isRDiscrete_iff.mpr ?_, isRDense_iff.mpr ?_⟩
  · rintro x ⟨k₁, m₁, hm₁, hx_eq⟩ y ⟨k₂, m₂, hm₂, hy_eq⟩ hxy
    by_cases hk : k₁ = k₂
    · subst hk
      have hm_ne : m₁ ≠ m₂ := fun hm ↦ hxy (Subtype.ext (by rw [hx_eq, hy_eq, hm]))
      have habs : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · have h1 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have h1 : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      rw [Subtype.dist_eq, Real.dist_eq, hx_eq, hy_eq,
        show 2 * (k₁ : ℝ) + (m₁ : ℝ) * h - (2 * (k₁ : ℝ) + (m₂ : ℝ) * h) =
          ((m₁ : ℝ) - (m₂ : ℝ)) * h by ring, abs_mul, abs_of_pos hh_pos]
      exact (one_mul h).symm.le.trans (mul_le_mul_of_nonneg_right habs hh_pos.le)
    · have hx_seg : (x : ℝ) ∈ shrinkSegReal k₁ :=
        ⟨by linarith [mul_nonneg (Nat.cast_nonneg m₁) hh_pos.le], by linarith⟩
      have hy_seg : (y : ℝ) ∈ shrinkSegReal k₂ :=
        ⟨by linarith [mul_nonneg (Nat.cast_nonneg m₂) hh_pos.le], by linarith⟩
      rw [Subtype.dist_eq]; linarith [dist_ge_seven_fourths_of_ne hk hx_seg hy_seg]
  · intro x
    let k : ℕ := shrinkSegIdx x
    have hxk : (x : ℝ) ∈ shrinkSegReal k := coe_mem_shrinkSegReal_idx x
    set t : ℝ := (x : ℝ) - 2 * (k : ℝ)
    let m : ℕ := ⌊t * ((n : ℝ) + 2)⌋₊
    have hm_le : (m : ℝ) ≤ t * ((n : ℝ) + 2) :=
      Nat.floor_le (mul_nonneg (sub_nonneg.mpr hxk.1) hden.le)
    have hmh_le_t : (m : ℝ) * h ≤ t := by
      dsimp only [h]; rw [mul_one_div, div_le_iff₀ hden]; exact hm_le
    have ht_lt_mh : t < (m : ℝ) * h + h := by
      have h1 : t < ((m : ℝ) + 1) / ((n : ℝ) + 2) := (lt_div_iff₀ hden).mpr (Nat.lt_floor_add_one _)
      have h2 : ((m : ℝ) + 1) / ((n : ℝ) + 2) = (m : ℝ) * h + h := by dsimp only [h]; ring
      linarith
    have ht_le : t ≤ (1 / 2 : ℝ) ^ (k + 2) := by linarith [hxk.2]
    have hy_mem : 2 * (k : ℝ) + (m : ℝ) * h ∈ ShrinkSegmentsSet :=
      mem_shrinkSegmentsSet_iff.mpr ⟨k, le_add_of_nonneg_right (by positivity), by linarith⟩
    refine ⟨⟨2 * (k : ℝ) + (m : ℝ) * h, hy_mem⟩, ⟨k, m, hmh_le_t.trans ht_le, rfl⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq,
      show (x : ℝ) - (2 * (k : ℝ) + (m : ℝ) * h) = t - (m : ℝ) * h by dsimp only [t]; ring,
      abs_of_nonneg (by linarith)]
    linarith

/-- Each `shrinkDeloneSet n` is controlled by `halfControlFun` (`t ↦ t / 2`). -/
theorem isControlledDelone_shrinkDeloneSet (n : ℕ) :
    IsControlledDelone halfControlFun (shrinkDeloneSet n) := by
  rw [isControlledDelone_iff]
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdel := isDeloneWith_shrinkDeloneSet n
  have hcov_le : deloneCovRad (shrinkDeloneSet n) ≤ 1 / ((n : ℝ) + 2) :=
    deloneCovRad_le (one_div_nonneg.mpr hden.le) (isDeloneWith_iff.mp hdel).2.2.2
  refine ⟨hdel.isDeloneSet, hcov_le.trans (div_le_one_of_le₀ (by linarith) hden.le),
    fun R _ hRcov ↦ ?_⟩
  have hFR_le : halfControlFun R ≤ 1 / ((n : ℝ) + 2) := by
    rw [halfControlFun_apply]; linarith [hRcov.trans hcov_le, one_div_pos.mpr hden]
  exact (ENNReal.ofReal_le_ofReal hFR_le).trans hdel.ofReal_le_deloneSep

/-- Sequence of controlled Delone sets in
`ChabautyMetricCloseds ShrinkSegmentsX shrinkBasepoint`. -/
noncomputable def shrinkDeloneSeq (n : ℕ) :
    ChabautyMetricCloseds ShrinkSegmentsX shrinkBasepoint :=
  ChabautyMetricCloseds.ofIsClosed (shrinkDeloneSet n)
    (isDeloneWith_shrinkDeloneSet n).isClosed

lemma shrinkDeloneSeq_def (n : ℕ) :
    shrinkDeloneSeq n = ChabautyMetricCloseds.ofIsClosed (shrinkDeloneSet n)
      (isDeloneWith_shrinkDeloneSet n).isClosed := rfl

@[simp, norm_cast]
lemma coe_shrinkDeloneSeq (n : ℕ) :
    ((shrinkDeloneSeq n : ChabautyMetricCloseds ShrinkSegmentsX shrinkBasepoint) :
      Set ShrinkSegmentsX) = shrinkDeloneSet n := rfl

/-- Every term `shrinkDeloneSeq n` belongs to
`controlledDeloneSpace ShrinkSegmentsX shrinkBasepoint halfControlFun`. -/
theorem mem_controlledDeloneSpace_shrinkDeloneSeq (n : ℕ) :
    shrinkDeloneSeq n ∈
      controlledDeloneSpace ShrinkSegmentsX shrinkBasepoint halfControlFun :=
  mem_controlledDeloneSpace_iff.mpr (isControlledDelone_shrinkDeloneSet n)

/-- `shrinkDeloneSeq` converges to `ShrinkSegmentsX` (`ChabautyMetricCloseds.univ`) in the
Smilansky–Solomon Chabauty metric. -/
theorem tendsto_shrinkDeloneSeq_univ :
    Tendsto shrinkDeloneSeq atTop (𝓝 ChabautyMetricCloseds.univ) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  set η : ℝ := 1 / ((n : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  have hdist_le : dist (shrinkDeloneSeq n) ChabautyMetricCloseds.univ ≤ η := by
    refine dist_le_of_inter_ball_subset_thickening hη_pos
      (fun x _ ↦ Metric.self_subset_thickening hη_pos Set.univ (mem_univ x)) ?_
    rintro x ⟨-, -⟩
    obtain ⟨y, hy, hxy⟩ := isRDense_iff.mp
      (isDeloneWith_iff.mp (isDeloneWith_shrinkDeloneSet n)).2.2.2 x
    exact Metric.mem_thickening_iff.mpr ⟨y, hy,
      hxy.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))⟩
  have h1 : 1 / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  exact hdist_le.trans_lt ((one_div_lt (by positivity) hε).mpr h1)

/-- The covering radii `deloneCovRad (shrinkDeloneSeq n)` tend to `0` as `n → ∞`. -/
theorem tendsto_deloneCovRad_shrinkDeloneSeq_zero :
    Tendsto (fun n ↦ deloneCovRad (shrinkDeloneSeq n : Set ShrinkSegmentsX))
      atTop (𝓝 0) :=
  tendsto_deloneCovRad_zero_of_tendsto_univ shrinkBasepoint
    isControlFun_halfControlFun mem_controlledDeloneSpace_shrinkDeloneSeq
    tendsto_shrinkDeloneSeq_univ

/-- For every `n : ℕ` and every `δ > 0` (in particular `δ = 2 * R(D_n) > 0`), some point
`v ∈ shrinkDeloneSeq n` satisfies `ENNReal.ofReal 1 ≤ shrinkSegmentsMeasure (Metric.ball v δ)`,
refuting `\lim_{n → ∞} \sup_{v ∈ D_n} μ(B_{2 R(D_n)}(v)) = 0` on line 518. -/
theorem exists_mem_shrinkDeloneSeq_measure_ball_ge_one (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v ∈ (shrinkDeloneSeq n : Set ShrinkSegmentsX),
      ENNReal.ofReal 1 ≤ shrinkSegmentsMeasure (Metric.ball v δ) := by
  obtain ⟨k, hk⟩ := exists_pow_half_add_two_lt hδ
  refine ⟨shrinkSegLeftPt k, shrinkSegLeftPt_mem_shrinkDeloneSet n k, ?_⟩
  rw [ENNReal.ofReal_one, ← shrinkSegmentsMeasure_shrinkSegSub k]
  exact measure_mono (shrinkSegSub_subset_ball_leftPt hk)

/-! ### Exact description of `D_0` and the clopen cell partition `shrinkCellPartition` -/

private lemma mem_shrinkDeloneSet_zero_iff {x : ShrinkSegmentsX} :
    x ∈ shrinkDeloneSet 0 ↔ ∃ k : ℕ, x = shrinkSegLeftPt k := by
  refine ⟨?_, fun ⟨k, hk⟩ ↦ hk ▸ shrinkSegLeftPt_mem_shrinkDeloneSet 0 k⟩
  rintro ⟨k, m, hm, hx_eq⟩
  have hm0 : m = 0 := by
    by_contra hm_ne
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm_ne
    have hlen : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := shrinkSegLen_le_quarter k
    norm_num at hm; linarith
  subst hm0; exact ⟨k, Subtype.ext (by simpa using hx_eq)⟩

private lemma shrinkDeloneSet_zero_nontrivial : (shrinkDeloneSet 0).Nontrivial :=
  ⟨shrinkSegLeftPt 0, shrinkSegLeftPt_mem_shrinkDeloneSet 0 0,
    shrinkSegLeftPt 1, shrinkSegLeftPt_mem_shrinkDeloneSet 0 1,
    fun h ↦ by simpa using congrArg Subtype.val h⟩

private lemma deloneSep_shrinkDeloneSet_zero : deloneSep (shrinkDeloneSet 0) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [deloneSep_def]
    let u₀ : shrinkDeloneSet 0 := ⟨shrinkSegLeftPt 0, shrinkSegLeftPt_mem_shrinkDeloneSet 0 0⟩
    let u₁ : shrinkDeloneSet 0 := ⟨shrinkSegLeftPt 1, shrinkSegLeftPt_mem_shrinkDeloneSet 0 1⟩
    have hne : (u₀ : ShrinkSegmentsX) ≠ u₁ :=
      fun h ↦ by simpa [u₀, u₁] using congrArg Subtype.val h
    have h1 := iInf_le (fun a : shrinkDeloneSet 0 ↦
      ⨅ (b : shrinkDeloneSet 0) (_ : (a : ShrinkSegmentsX) ≠ b), ENNReal.ofReal (dist a.1 b.1)) u₀
    have h2 := iInf_le (fun b : shrinkDeloneSet 0 ↦
      ⨅ (_ : (u₀ : ShrinkSegmentsX) ≠ b.1), ENNReal.ofReal (dist u₀.1 b.1)) u₁
    refine h1.trans (h2.trans ((iInf_le _ hne).trans_eq ?_))
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num [u₀, u₁]
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
      ofReal_le_deloneSep_iff, isRDiscrete_iff]
    intro x hx y hy hxy
    obtain ⟨j, rfl⟩ := mem_shrinkDeloneSet_zero_iff.mp hx
    obtain ⟨k, rfl⟩ := mem_shrinkDeloneSet_zero_iff.mp hy
    have hjk : j ≠ k := fun h ↦ hxy (congrArg shrinkSegLeftPt h)
    rw [Subtype.dist_eq, coe_shrinkSegLeftPt, coe_shrinkSegLeftPt, Real.dist_eq]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]; linarith

private lemma deloneCovRad_shrinkDeloneSet_zero :
    deloneCovRad (shrinkDeloneSet 0) = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · refine deloneCovRad_le (by norm_num) (isRDense_iff.mpr fun x ↦ ?_)
    let k : ℕ := shrinkSegIdx x
    have hxk : (x : ℝ) ∈ shrinkSegReal k := coe_mem_shrinkSegReal_idx x
    refine ⟨shrinkSegLeftPt k, shrinkSegLeftPt_mem_shrinkDeloneSet 0 k, ?_⟩
    rw [Subtype.dist_eq, coe_shrinkSegLeftPt, Real.dist_eq, abs_of_nonneg (by linarith [hxk.1])]
    linarith [hxk.2, shrinkSegLen_le_quarter k]
  · let x_end : ShrinkSegmentsX :=
      ⟨1 / 4, mem_shrinkSegmentsSet_iff.mpr ⟨0, by norm_num, by norm_num⟩⟩
    refine (isDeloneWith_shrinkDeloneSet 0).isDeloneSet.le_deloneCovRad_of_forall_dist x_end ?_
    intro y hy
    obtain ⟨k, rfl⟩ := mem_shrinkDeloneSet_zero_iff.mp hy
    rw [Subtype.dist_eq, coe_shrinkSegLeftPt, Real.dist_eq]
    rcases eq_or_ne k 0 with rfl | hk_pos
    · norm_num [x_end]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk_pos
      rw [abs_of_nonpos (show (1 / 4 : ℝ) - 2 * (k : ℝ) ≤ 0 by linarith)]
      change (1 / 4 : ℝ) ≤ -((1 / 4 : ℝ) - 2 * (k : ℝ)); linarith

/-- Clopen single-segment cell partition indexed by `D_0 = shrinkDeloneSeq 0`, sending each
`u ∈ D_0` to `{x : ShrinkSegmentsX | dist x u.1 < 1}`. -/
noncomputable def shrinkCellPartition (u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX)) :
    Set ShrinkSegmentsX := {x : ShrinkSegmentsX | dist x u.1 < 1}

lemma shrinkCellPartition_def (u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX)) :
    shrinkCellPartition u = {x : ShrinkSegmentsX | dist x u.1 < 1} := rfl

@[simp, grind =]
lemma mem_shrinkCellPartition_iff {u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX)}
    {x : ShrinkSegmentsX} : x ∈ shrinkCellPartition u ↔ dist x u.1 < 1 := Iff.rfl

private lemma ball_shrinkSegLeftPt_eq_shrinkSegSub (k : ℕ) {r : ℝ}
    (hr_lo : (1 / 4 : ℝ) < r) (hr_hi : r ≤ 7 / 4) :
    Metric.ball (shrinkSegLeftPt k) r = shrinkSegSub k := by
  ext x; simp only [Metric.mem_ball, shrinkSegSub, mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hnot
    have hne : shrinkSegIdx x ≠ k := fun heq ↦ hnot (heq ▸ coe_mem_shrinkSegReal_idx x)
    have hge := dist_ge_seven_fourths_of_ne hne (coe_mem_shrinkSegReal_idx x)
      ⟨le_rfl, by linarith [shrinkSegLen_pos k]⟩
    rw [Subtype.dist_eq, coe_shrinkSegLeftPt] at hx; linarith
  · rw [Subtype.dist_eq, coe_shrinkSegLeftPt, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.2, shrinkSegLen_le_quarter k]

private lemma shrinkCellPartition_leftPt_eq (k : ℕ) :
    shrinkCellPartition ⟨shrinkSegLeftPt k, shrinkSegLeftPt_mem_shrinkDeloneSet 0 k⟩ =
      shrinkSegSub k :=
  ball_shrinkSegLeftPt_eq_shrinkSegSub k (by norm_num) (by norm_num)

private lemma isClosed_shrinkCellPartition (u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX)) :
    IsClosed (shrinkCellPartition u) := by
  obtain ⟨k, hk⟩ := mem_shrinkDeloneSet_zero_iff.mp u.2
  rw [show u = ⟨shrinkSegLeftPt k, shrinkSegLeftPt_mem_shrinkDeloneSet 0 k⟩ from Subtype.ext hk,
    shrinkCellPartition_leftPt_eq]
  exact isClosed_Icc.preimage continuous_subtype_val

/-- `shrinkCellPartition` is a null-boundary Delone cell partition on
`D_0 = shrinkDeloneSeq 0` with respect to `shrinkSegmentsMeasure`. -/
theorem isNullBoundaryPartition_shrinkCellPartition :
    IsNullBoundaryPartition shrinkSegmentsMeasure
      (shrinkDeloneSeq 0 : Set ShrinkSegmentsX) shrinkCellPartition := by
  rw [isNullBoundaryPartition_iff]
  have hnt : (shrinkDeloneSeq 0 : Set ShrinkSegmentsX).Nontrivial := shrinkDeloneSet_zero_nontrivial
  have hsep : deloneSep (shrinkDeloneSeq 0 : Set ShrinkSegmentsX) = 2 :=
    deloneSep_shrinkDeloneSet_zero
  have hcov : deloneCovRad (shrinkDeloneSeq 0 : Set ShrinkSegmentsX) = 1 / 4 :=
    deloneCovRad_shrinkDeloneSet_zero
  have hopen : ∀ u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX), IsOpen (shrinkCellPartition u) :=
    fun _ ↦ Metric.isOpen_ball
  have hdisj : Pairwise (fun u v : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX) ↦
      Disjoint (shrinkCellPartition u) (shrinkCellPartition v)) := by
    intro u v huv
    obtain ⟨j, hj⟩ := mem_shrinkDeloneSet_zero_iff.mp u.2
    obtain ⟨k, hk⟩ := mem_shrinkDeloneSet_zero_iff.mp v.2
    have hjk : j ≠ k := fun h ↦ huv (Subtype.ext (hj.trans (h ▸ hk.symm)))
    refine Set.disjoint_left.mpr fun x hxu hxv ↦ ?_
    rw [show u = ⟨shrinkSegLeftPt j, shrinkSegLeftPt_mem_shrinkDeloneSet 0 j⟩ from Subtype.ext hj,
      shrinkCellPartition_leftPt_eq] at hxu
    rw [show v = ⟨shrinkSegLeftPt k, shrinkSegLeftPt_mem_shrinkDeloneSet 0 k⟩ from Subtype.ext hk,
      shrinkCellPartition_leftPt_eq] at hxv
    exact hjk (eq_of_mem_shrinkSegReal hxu hxv)
  have hiUnion : (⋃ u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX), shrinkCellPartition u) =
      Set.univ := eq_univ_of_forall fun x ↦ by
    let k : ℕ := shrinkSegIdx x
    refine mem_iUnion.mpr ⟨⟨shrinkSegLeftPt k, shrinkSegLeftPt_mem_shrinkDeloneSet 0 k⟩, ?_⟩
    rw [shrinkCellPartition_leftPt_eq]; exact coe_mem_shrinkSegReal_idx x
  have hfin : ∀ u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX),
      shrinkSegmentsMeasure (shrinkCellPartition u) ≠ ⊤ := fun u ↦ by
    obtain ⟨k, hk⟩ := mem_shrinkDeloneSet_zero_iff.mp u.2
    rw [show u = ⟨shrinkSegLeftPt k, shrinkSegLeftPt_mem_shrinkDeloneSet 0 k⟩ from Subtype.ext hk,
      shrinkCellPartition_leftPt_eq, shrinkSegmentsMeasure_shrinkSegSub]
    exact ENNReal.one_ne_top
  have : shrinkSegmentsMeasure.IsOpenPosMeasure :=
    hasBoundedGeometryMeasure_shrinkSegmentsMeasure.isOpenPosMeasure
  refine ⟨hopen, fun u ↦ ?_, hdisj, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := mem_shrinkDeloneSet_zero_iff.mp u.2
    rw [setOf_edist_lt_deloneSep_div_four_eq_ball hnt u.1, hsep, hcov]; norm_num
    rw [show u = ⟨shrinkSegLeftPt k, shrinkSegLeftPt_mem_shrinkDeloneSet 0 k⟩ from Subtype.ext hk,
      shrinkCellPartition_leftPt_eq,
      ball_shrinkSegLeftPt_eq_shrinkSegSub k (by norm_num) (by norm_num)]
    exact ⟨Subset.rfl, Subset.rfl⟩
  · rw [iUnion_congr fun u ↦ (isClosed_shrinkCellPartition u).closure_eq, hiUnion]
  · rw [hiUnion, compl_univ, measure_empty]
  · intro u v huv
    rw [(isClosed_shrinkCellPartition u).closure_eq, (isClosed_shrinkCellPartition v).closure_eq,
      (hdisj huv).eq_bot, bot_eq_empty, measure_empty]
  · exact fun u ε hε ↦ exists_measure_sdiff_innerErosion_lt (hopen u) (hfin u) hε
  · exact fun u ↦ CellL2.not_finiteDimensional_restrict_of_isOpen_of_perfectSpace
      shrinkSegmentsMeasure (hopen u) ⟨u.1, by simp [shrinkCellPartition]⟩ (hfin u)

/-- `shrinkCellPartition` also satisfies the un-strengthened `IsManuilovPartition` conditions
`(V0)–(V4)` on `D_0 = shrinkDeloneSeq 0`. -/
theorem isManuilovPartition_shrinkCellPartition :
    IsManuilovPartition shrinkSegmentsMeasure
      (shrinkDeloneSeq 0 : Set ShrinkSegmentsX) shrinkCellPartition := by
  have hnb_iff := isNullBoundaryPartition_iff.mp isNullBoundaryPartition_shrinkCellPartition
  rw [isManuilovPartition_iff]
  have hnt : (shrinkDeloneSeq 0 : Set ShrinkSegmentsX).Nontrivial := shrinkDeloneSet_zero_nontrivial
  have hsep : deloneSep (shrinkDeloneSeq 0 : Set ShrinkSegmentsX) = 2 :=
    deloneSep_shrinkDeloneSet_zero
  refine ⟨hnb_iff.1, fun u ↦ ?_, hnb_iff.2.2.1, hnb_iff.2.2.2.1,
    hnb_iff.2.2.2.2.2.2.1, hnb_iff.2.2.2.2.2.2.2⟩
  rw [setOf_edist_lt_deloneSep_div_two_eq_ball hnt u.1, hsep]; norm_num
  exact ⟨Subset.rfl, (hnb_iff.2.1 u).2⟩

/-! ### Cell-dimension upper bound `≤ 1` and refutation of `\lim_{n → ∞} m^n = ∞` -/

private lemma finite_supportedInCell {n : ℕ} {r R : ℝ}
    {φ : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX) → ShrinkSegmentsX → ℝ}
    (hr : 0 < r) (hφ : IsDelonePartitionOfUnity r R (shrinkDeloneSeq n : Set ShrinkSegmentsX) φ)
    (u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX)) :
    {v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX) |
      tsupport (φ v) ⊆ shrinkCellPartition u}.Finite := by
  have hfin_cb : ((shrinkDeloneSeq n : Set ShrinkSegmentsX) ∩ Metric.closedBall u.1 1).Finite :=
    (isDeloneWith_shrinkDeloneSet n).isDeloneSet.finite_inter_closedBall u.1 1
  refine (hfin_cb.preimage Subtype.val_injective.injOn).subset fun v hv ↦ ⟨v.2, ?_⟩
  have hv_one : φ v v.1 = 1 := hφ.eq_one_on_ball v (Metric.mem_ball_self (by positivity))
  exact Metric.ball_subset_closedBall
    (hv (subset_tsupport (φ v) (Function.mem_support.mpr (by simp [hv_one]))))

private lemma subsingleton_shrinkDeloneSet_inter_seg {n k : ℕ}
    (hk : (1 / 2 : ℝ) ^ (k + 2) < 1 / ((n : ℝ) + 2)) :
    {v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX) | v.1 ∈ shrinkSegSub k}.Subsingleton := by
  rintro ⟨x₁, k₁, m₁, hm₁, hx₁_eq⟩ hx₁_seg ⟨x₂, k₂, m₂, hm₂, hx₂_eq⟩ hx₂_seg
  have hh_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hx₁_k₁ : (x₁ : ℝ) ∈ shrinkSegReal k₁ :=
    ⟨by linarith [mul_nonneg (Nat.cast_nonneg m₁) hh_pos.le], by linarith⟩
  have hx₂_k₂ : (x₂ : ℝ) ∈ shrinkSegReal k₂ :=
    ⟨by linarith [mul_nonneg (Nat.cast_nonneg m₂) hh_pos.le], by linarith⟩
  cases eq_of_mem_shrinkSegReal hx₁_k₁ hx₁_seg
  cases eq_of_mem_shrinkSegReal hx₂_k₂ hx₂_seg
  have hm_zero : ∀ m : ℕ, (m : ℝ) * (1 / ((n : ℝ) + 2)) ≤ (1 / 2 : ℝ) ^ (k + 2) → m = 0 := by
    intro m hm; by_contra hm_ne
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm_ne
    have hprod : 1 / ((n : ℝ) + 2) ≤ (m : ℝ) * (1 / ((n : ℝ) + 2)) := by
      simpa using mul_le_mul_of_nonneg_right hm_ge hh_pos.le
    linarith
  rw [hm_zero m₁ hm₁] at hx₁_eq; rw [hm_zero m₂ hm₂] at hx₂_eq
  exact Subtype.ext (Subtype.ext (by rw [hx₁_eq, hx₂_eq]))

/-- For **every** `n : ℕ` and **every** Delone partition of unity `φ` on `shrinkDeloneSeq n` with
scale parameters `(r, R)` (`0 < r`), every cell `shrinkCellPartition u` (`u ∈ shrinkDeloneSeq 0`)
contains finitely many `v` with `tsupport (φ v) ⊆ shrinkCellPartition u`, and there exists
`u ∈ shrinkDeloneSeq 0` with at most one such `v` and `\dim_ℂ H_u^n ≤ 1`. -/
theorem exists_cellDim_le_one_shrinkDeloneSeq (n : ℕ) {r R : ℝ}
    {φ : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX) → ShrinkSegmentsX → ℝ}
    (hr : 0 < r) (hφ : IsDelonePartitionOfUnity r R (shrinkDeloneSeq n : Set ShrinkSegmentsX) φ) :
    (∀ u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX),
      {v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX) |
        tsupport (φ v) ⊆ shrinkCellPartition u}.Finite ∧
      FiniteDimensional ℂ (Submodule.span ℂ {g : Lp ℂ 2
        (shrinkSegmentsMeasure.restrict (shrinkCellPartition u)) |
        ∃ v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX), tsupport (φ v) ⊆ shrinkCellPartition u ∧
          g = CellL2.restrictCLM ℂ shrinkSegmentsMeasure (shrinkCellPartition u)
            (delonePouL2 hasBoundedGeometryMeasure_shrinkSegmentsMeasure hφ v)})) ∧
    ∃ u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX),
      {v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX) |
        tsupport (φ v) ⊆ shrinkCellPartition u}.ncard ≤ 1 ∧
      Module.finrank ℂ (Submodule.span ℂ {g : Lp ℂ 2
        (shrinkSegmentsMeasure.restrict (shrinkCellPartition u)) |
        ∃ v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX), tsupport (φ v) ⊆ shrinkCellPartition u ∧
          g = CellL2.restrictCLM ℂ shrinkSegmentsMeasure (shrinkCellPartition u)
            (delonePouL2 hasBoundedGeometryMeasure_shrinkSegmentsMeasure hφ v)}) ≤ 1 := by
  let A (u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX)) :=
    {v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX) | tsupport (φ v) ⊆ shrinkCellPartition u}
  let G (u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX)) :=
    {g : Lp ℂ 2 (shrinkSegmentsMeasure.restrict (shrinkCellPartition u)) |
      ∃ v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX), tsupport (φ v) ⊆ shrinkCellPartition u ∧
        g = CellL2.restrictCLM ℂ shrinkSegmentsMeasure (shrinkCellPartition u)
          (delonePouL2 hasBoundedGeometryMeasure_shrinkSegmentsMeasure hφ v)}
  have himg_eq : ∀ u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX),
      G u = (fun v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX) ↦
        CellL2.restrictCLM ℂ shrinkSegmentsMeasure (shrinkCellPartition u)
          (delonePouL2 hasBoundedGeometryMeasure_shrinkSegmentsMeasure hφ v)) '' A u := by
    intro u; ext g; simp [A, G, eq_comm]
  have hall : ∀ u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX),
      (A u).Finite ∧ FiniteDimensional ℂ (Submodule.span ℂ (G u)) := fun u ↦ by
    have hfin_v : (A u).Finite := finite_supportedInCell hr hφ u
    exact ⟨hfin_v, FiniteDimensional.span_of_finite ℂ (himg_eq u ▸ hfin_v.image _)⟩
  refine ⟨hall, ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_half_add_two_lt (by positivity : 0 < 1 / ((n : ℝ) + 2))
  let u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX) :=
    ⟨shrinkSegLeftPt k, shrinkSegLeftPt_mem_shrinkDeloneSet 0 k⟩
  have hsub_v : (A u).Subsingleton :=
    (subsingleton_shrinkDeloneSet_inter_seg hk).anti fun v hv ↦ by
      have hv_one : φ v v.1 = 1 := hφ.eq_one_on_ball v (Metric.mem_ball_self (by positivity))
      have hv_mem : v.1 ∈ shrinkCellPartition u :=
        hv (subset_tsupport (φ v) (Function.mem_support.mpr (by simp [hv_one])))
      rwa [shrinkCellPartition_leftPt_eq k] at hv_mem
  have hfin_v : (A u).Finite := (hall u).1
  have hncard_v : (A u).ncard ≤ 1 := (Set.ncard_le_one hfin_v).mpr hsub_v
  have hfin_g : ((fun v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX) ↦
      CellL2.restrictCLM ℂ shrinkSegmentsMeasure (shrinkCellPartition u)
        (delonePouL2 hasBoundedGeometryMeasure_shrinkSegmentsMeasure hφ v)) '' A u).Finite :=
    hfin_v.image _
  refine ⟨u, hncard_v, ?_⟩
  change Module.finrank ℂ (Submodule.span ℂ (G u)) ≤ 1
  rw [himg_eq u]
  exact (finrank_span_le_ncard _ hfin_g).trans ((Set.ncard_image_le hfin_v).trans hncard_v)

/-- Counterexample to cell-subspace minimal-dimension divergence without uniform small-ball decay:
on the proper atomless bounded-geometry metric measure space
`(ShrinkSegmentsX, shrinkSegmentsMeasure)` without isolated points, there exist a controlled Delone
sequence `D` converging to `ShrinkSegmentsX` and a cell partition `V` on `D 0` satisfying both
`IsNullBoundaryPartition` and `IsManuilovPartition` such that:
1. for **every** `n : ℕ` and **every** `(r, R)`-Delone partition of unity `φ` on `D n` (`0 < r`),
   every cell subspace `H_u^n` is finite-dimensional and there exists `u : D 0` with
   `{v : D n | tsupport (φ v) ⊆ V u}.ncard ≤ 1` and `\dim_ℂ H_u^n ≤ 1`;
2. choosing Lipschitz Delone partitions of unity `φ n` from `exists_isDelonePartitionOfUnity`,
   `m^n = sInf (Set.range fun u : D 0 ↦ Module.finrank ℂ H_u^n) ≤ 1` for every `n : ℕ` and hence
   `m^n` does **not** tend to `∞`. -/
theorem exists_controlledDelone_seq_cellDim_le_one :
    ∃ (D : ℕ → ChabautyMetricCloseds ShrinkSegmentsX shrinkBasepoint)
      (V : ↥(D 0 : Set ShrinkSegmentsX) → Set ShrinkSegmentsX),
      (∀ n : ℕ, D n ∈
        controlledDeloneSpace ShrinkSegmentsX shrinkBasepoint halfControlFun) ∧
      Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ) ∧
      (D 0 : Set ShrinkSegmentsX).Nonempty ∧
      IsNullBoundaryPartition shrinkSegmentsMeasure (D 0 : Set ShrinkSegmentsX) V ∧
      IsManuilovPartition shrinkSegmentsMeasure (D 0 : Set ShrinkSegmentsX) V ∧
      (∀ (n : ℕ) {r R : ℝ} {φ : ↥(D n : Set ShrinkSegmentsX) → ShrinkSegmentsX → ℝ},
        0 < r → ∀ hφ : IsDelonePartitionOfUnity r R (D n : Set ShrinkSegmentsX) φ,
        (∀ u : ↥(D 0 : Set ShrinkSegmentsX),
          {v : ↥(D n : Set ShrinkSegmentsX) | tsupport (φ v) ⊆ V u}.Finite ∧
          FiniteDimensional ℂ (Submodule.span ℂ {g : Lp ℂ 2 (shrinkSegmentsMeasure.restrict (V u)) |
            ∃ v : ↥(D n : Set ShrinkSegmentsX), tsupport (φ v) ⊆ V u ∧
              g = CellL2.restrictCLM ℂ shrinkSegmentsMeasure (V u)
                (delonePouL2 hasBoundedGeometryMeasure_shrinkSegmentsMeasure hφ v)})) ∧
        ∃ u : ↥(D 0 : Set ShrinkSegmentsX),
          {v : ↥(D n : Set ShrinkSegmentsX) | tsupport (φ v) ⊆ V u}.ncard ≤ 1 ∧
          Module.finrank ℂ (Submodule.span ℂ {g : Lp ℂ 2 (shrinkSegmentsMeasure.restrict (V u)) |
            ∃ v : ↥(D n : Set ShrinkSegmentsX), tsupport (φ v) ⊆ V u ∧
              g = CellL2.restrictCLM ℂ shrinkSegmentsMeasure (V u)
                (delonePouL2 hasBoundedGeometryMeasure_shrinkSegmentsMeasure hφ v)}) ≤ 1) ∧
      (∃ (r R : ℕ → ℝ) (φ : ∀ n : ℕ, ↥(D n : Set ShrinkSegmentsX) → ShrinkSegmentsX → ℝ)
        (hφ : ∀ n : ℕ, IsDelonePartitionOfUnity (r n) (R n) (D n : Set ShrinkSegmentsX) (φ n)),
        (∀ n : ℕ, IsDeloneWith (r n) (R n) (D n : Set ShrinkSegmentsX)) ∧
        (∀ n : ℕ, sInf (Set.range fun u : ↥(D 0 : Set ShrinkSegmentsX) ↦
          Module.finrank ℂ (Submodule.topologicalClosure (Submodule.span ℂ
            {g : Lp ℂ 2 (shrinkSegmentsMeasure.restrict (V u)) |
              ∃ v : ↥(D n : Set ShrinkSegmentsX), tsupport (φ n v) ⊆ V u ∧
                g = CellL2.restrictCLM ℂ shrinkSegmentsMeasure (V u)
                  (delonePouL2 hasBoundedGeometryMeasure_shrinkSegmentsMeasure (hφ n) v)}))) ≤ 1) ∧
        ¬ Tendsto (fun n : ℕ ↦ sInf (Set.range fun u : ↥(D 0 : Set ShrinkSegmentsX) ↦
          Module.finrank ℂ (Submodule.topologicalClosure (Submodule.span ℂ
            {g : Lp ℂ 2 (shrinkSegmentsMeasure.restrict (V u)) |
              ∃ v : ↥(D n : Set ShrinkSegmentsX), tsupport (φ n v) ⊆ V u ∧
                g = CellL2.restrictCLM ℂ shrinkSegmentsMeasure (V u)
                  (delonePouL2 hasBoundedGeometryMeasure_shrinkSegmentsMeasure (hφ n) v)}))))
          atTop atTop) := by
  refine ⟨shrinkDeloneSeq, shrinkCellPartition, mem_controlledDeloneSpace_shrinkDeloneSeq,
    tendsto_shrinkDeloneSeq_univ, ⟨shrinkSegLeftPt 0, shrinkSegLeftPt_mem_shrinkDeloneSet 0 0⟩,
    isNullBoundaryPartition_shrinkCellPartition, isManuilovPartition_shrinkCellPartition,
    fun n {r R φ} hr hφ ↦ exists_cellDim_le_one_shrinkDeloneSeq n hr hφ, ?_⟩
  let stepRad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hdel : ∀ n : ℕ,
      IsDeloneWith (stepRad n) (stepRad n) (shrinkDeloneSeq n : Set ShrinkSegmentsX) :=
    fun n ↦ isDeloneWith_shrinkDeloneSet n
  have hex_pou : ∀ n : ℕ, ∃ ψ : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX) → ShrinkSegmentsX → ℝ,
      IsDelonePartitionOfUnity (stepRad n) (stepRad n)
        (shrinkDeloneSeq n : Set ShrinkSegmentsX) ψ :=
    fun n ↦ exists_isDelonePartitionOfUnity hasBoundedGeometryMeasure_shrinkSegmentsMeasure (hdel n)
  choose φ hφ using hex_pou
  let spanCell (n : ℕ) (u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX)) :=
    Submodule.span ℂ {g : Lp ℂ 2 (shrinkSegmentsMeasure.restrict (shrinkCellPartition u)) |
      ∃ v : ↥(shrinkDeloneSeq n : Set ShrinkSegmentsX), tsupport (φ n v) ⊆ shrinkCellPartition u ∧
        g = CellL2.restrictCLM ℂ shrinkSegmentsMeasure (shrinkCellPartition u)
          (delonePouL2 hasBoundedGeometryMeasure_shrinkSegmentsMeasure (hφ n) v)}
  let mFn (n : ℕ) : ℕ :=
    sInf (Set.range fun u : ↥(shrinkDeloneSeq 0 : Set ShrinkSegmentsX) ↦
      Module.finrank ℂ (Submodule.topologicalClosure (spanCell n u)))
  have hm_le_one : ∀ n : ℕ, mFn n ≤ 1 := fun n ↦ by
    have hr_pos : 0 < stepRad n := by dsimp only [stepRad]; positivity
    obtain ⟨hall, u, -, hdim_le⟩ := exists_cellDim_le_one_shrinkDeloneSeq n hr_pos (hφ n)
    have hfd : FiniteDimensional ℂ (spanCell n u) := (hall u).2
    have hcl_eq : Submodule.topologicalClosure (spanCell n u) = spanCell n u :=
      (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
    have h_le_u : mFn n ≤ Module.finrank ℂ (Submodule.topologicalClosure (spanCell n u)) :=
      csInf_le (OrderBot.bddBelow _) (Set.mem_range_self u)
    rw [hcl_eq] at h_le_u; exact h_le_u.trans hdim_le
  refine ⟨stepRad, stepRad, φ, hφ, hdel, hm_le_one, fun h_lim ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp h_lim 2)
  have h_bad : 2 ≤ 1 := (hN N le_rfl).trans (hm_le_one N)
  omega

end Papers.arxiv_2312_09363
