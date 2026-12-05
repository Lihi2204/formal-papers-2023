module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06776.StageII
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Witnesses and Formalization-Note Counterexamples

This module constructs concrete non-degenerate instances of `OrientationSet` (`|C| = 4` axis-aligned
and `|C| = 8` rational Pythagorean octagonal orientations) and `ProblemInstance` (`n = 1` and
`n = 2` positive-length disjoint segments), witnessing joint non-vacuity of all main definitions
and theorems as well as the two concrete discrepancies documented in `## Formalization Notes` of
`Papers/arxiv_2302_06776/README.md`.

## Main definitions

* `axisOrientationSet`: The 4-orientation axis-aligned set `{(±1, 0), (0, ±1)}`.
* `octagonalOrientationSet`: The 8-orientation rational Pythagorean set extending
  `axisOrientationSet` with `(±3/5, ±4/5)` and `(±4/5, ∓3/5)`.
* `axisInitInstance`: Concrete 1-segment axis-aligned instance witnessing `main.tex:179`.
* `witnessInstanceOct2`: Concrete 2-segment 8-orientation instance witnessing joint non-vacuity
  of the Main Theorem and `main.tex:712-715`.

## Main results

* `axisOrientationSet_card`, `octagonalOrientationSet_card`: Exact cardinalities `4` and `8`.
* `witnessInstanceOct2_main_theorem`: Joint non-vacuity of `main_theorem_minLink_tour_algorithm`
  on `witnessInstanceOct2` with exact optimal link count `2`.
* `witness_stageI_zero_init_off_by_one`: Compiling counterexample to initializing Stage I with
  `dist = 0` at `e_0` (`main.tex:179`).
* `witness_alg1_ray_hits_outside_IPlus`: Compiling counterexample showing `Ray(p, -c_a) ∩ e_{i-1}`
  can hit uniquely outside `I^+(e_{i-1}, c_a)` in Algorithm 1 (`main.tex:712-715`).
-/

public section

namespace Papers.arxiv_2302_06776

open Cslib.Algorithms.Lean

/-! ### Concrete unit orientation vectors -/

/-- East unit vector `(1, 0)`. -/
public noncomputable def dirE : Plane := mkPlane 1 0
/-- West unit vector `(-1, 0)`. -/
public noncomputable def dirW : Plane := mkPlane (-1) 0
/-- North unit vector `(0, 1)`. -/
public noncomputable def dirN : Plane := mkPlane 0 1
/-- South unit vector `(0, -1)`. -/
public noncomputable def dirS : Plane := mkPlane 0 (-1)
/-- Rational Pythagorean direction `(3/5, 4/5)`. -/
public noncomputable def dirD1 : Plane := mkPlane (3 / 5) (4 / 5)
/-- Opposite of `dirD1`: `(-3/5, -4/5)`. -/
public noncomputable def dirD2 : Plane := mkPlane (-3 / 5) (-4 / 5)
/-- Rational Pythagorean direction `(-4/5, 3/5)`. -/
public noncomputable def dirD3 : Plane := mkPlane (-4 / 5) (3 / 5)
/-- Opposite of `dirD3`: `(4/5, -3/5)`. -/
public noncomputable def dirD4 : Plane := mkPlane (4 / 5) (-3 / 5)

private theorem neg_dirE : -dirE = dirW := by
  apply plane_ext <;> simp [dirE, dirW]

private theorem neg_dirW : -dirW = dirE := by
  apply plane_ext <;> simp [dirE, dirW]

private theorem neg_dirN : -dirN = dirS := by
  apply plane_ext <;> simp [dirN, dirS]

private theorem neg_dirS : -dirS = dirN := by
  apply plane_ext <;> simp [dirN, dirS]

private theorem neg_dirD1 : -dirD1 = dirD2 := by
  apply plane_ext <;> simp [dirD1, dirD2] <;> norm_num

private theorem neg_dirD2 : -dirD2 = dirD1 := by
  apply plane_ext <;> simp [dirD1, dirD2] <;> norm_num

private theorem neg_dirD3 : -dirD3 = dirD4 := by
  apply plane_ext <;> simp [dirD3, dirD4] <;> norm_num

private theorem neg_dirD4 : -dirD4 = dirD3 := by
  apply plane_ext <;> simp [dirD3, dirD4] <;> norm_num

private theorem plane_ne_of_coord0 {u v : Plane} (h : u 0 ≠ v 0) : u ≠ v :=
  fun heq ↦ h (congrArg (· 0) heq)

private theorem plane_ne_of_coord1 {u v : Plane} (h : u 1 ≠ v 1) : u ≠ v :=
  fun heq ↦ h (congrArg (· 1) heq)

private theorem axis_spans_aux (p q : Plane) :
    ∃ (c₁ c₂ : Plane) (t₁ t₂ : ℝ),
      (c₁ = dirE ∨ c₁ = dirW) ∧ (c₂ = dirN ∨ c₂ = dirS) ∧
      0 ≤ t₁ ∧ 0 ≤ t₂ ∧ q = p + t₁ • c₁ + t₂ • c₂ := by
  let dx := q 0 - p 0
  let dy := q 1 - p 1
  refine ⟨if 0 ≤ dx then dirE else dirW, if 0 ≤ dy then dirN else dirS,
    if 0 ≤ dx then dx else -dx, if 0 ≤ dy then dy else -dy, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> linarith
  · split_ifs <;> linarith
  · apply plane_ext <;> split_ifs <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dirE, dirW, dirN, dirS,
        mkPlane_apply_zero, mkPlane_apply_one, dx, dy] <;> ring

/-! ### 4-orientation axis-aligned set and 8-orientation Pythagorean set -/

/-- The standard 4-orientation axis-aligned set `{(±1, 0), (0, ±1)}`. -/
public noncomputable def axisOrientationSet : OrientationSet where
  dirs := {dirE, dirW, dirN, dirS}
  unit_mem := by
    intro c hc
    rw [norm_eq_one_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp [dirE, dirW, dirN, dirS]
  neg_mem := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    rcases hc with rfl | rfl | rfl | rfl
    · right; left; exact neg_dirE
    · left; exact neg_dirW
    · right; right; right; exact neg_dirN
    · right; right; left; exact neg_dirS
  spans := by
    intro p q
    obtain ⟨c₁, c₂, t₁, t₂, hc1, hc2, ht1, ht2, hq⟩ := axis_spans_aux p q
    refine ⟨c₁, c₂, t₁, t₂, ?_, ?_, ht1, ht2, hq⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hc1 with rfl | rfl <;> tauto
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hc2 with rfl | rfl <;> tauto

/-- Exact cardinality `|axisOrientationSet| = 4`. -/
public theorem axisOrientationSet_card : axisOrientationSet.card = 4 := by
  change axisOrientationSet.dirs.card = 4
  unfold axisOrientationSet
  dsimp only
  have hEW : dirE ≠ dirW := plane_ne_of_coord0 (by simp [dirE, dirW]; norm_num)
  have hEN : dirE ≠ dirN := plane_ne_of_coord0 (by simp [dirE, dirN])
  have hES : dirE ≠ dirS := plane_ne_of_coord0 (by simp [dirE, dirS])
  have hWN : dirW ≠ dirN := plane_ne_of_coord0 (by simp [dirW, dirN])
  have hWS : dirW ≠ dirS := plane_ne_of_coord0 (by simp [dirW, dirS])
  have hNS : dirN ≠ dirS := plane_ne_of_coord1 (by simp [dirN, dirS]; norm_num)
  simp [Finset.card_insert_of_notMem, hEW, hEN, hES, hWN, hWS, hNS]

/-- An 8-orientation symmetric spanning set using rational Pythagorean unit vectors
`(±1, 0), (0, ±1), (±3/5, ±4/5), (±4/5, ∓3/5)`. -/
public noncomputable def octagonalOrientationSet : OrientationSet where
  dirs := {dirE, dirW, dirN, dirS, dirD1, dirD2, dirD3, dirD4}
  unit_mem := by
    intro c hc
    rw [norm_eq_one_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [dirE, dirW, dirN, dirS, dirD1, dirD2, dirD3, dirD4] <;> norm_num
  neg_mem := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right; left; exact neg_dirE
    · left; exact neg_dirW
    · right; right; right; left; exact neg_dirN
    · right; right; left; exact neg_dirS
    · right; right; right; right; right; left; exact neg_dirD1
    · right; right; right; right; left; exact neg_dirD2
    · right; right; right; right; right; right; right; exact neg_dirD3
    · right; right; right; right; right; right; left; exact neg_dirD4
  spans := by
    intro p q
    obtain ⟨c₁, c₂, t₁, t₂, hc1, hc2, ht1, ht2, hq⟩ := axis_spans_aux p q
    refine ⟨c₁, c₂, t₁, t₂, ?_, ?_, ht1, ht2, hq⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hc1 with rfl | rfl <;> tauto
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hc2 with rfl | rfl <;> tauto

/-- Exact cardinality `|octagonalOrientationSet| = 8`. -/
public theorem octagonalOrientationSet_card : octagonalOrientationSet.card = 8 := by
  change octagonalOrientationSet.dirs.card = 8
  unfold octagonalOrientationSet
  dsimp only
  have hne : ∀ u v : Plane, u 0 ≠ v 0 ∨ u 1 ≠ v 1 → u ≠ v := fun _ _ h ↦
    h.elim plane_ne_of_coord0 plane_ne_of_coord1
  have h1 : dirE ∉ ({dirW, dirN, dirS, dirD1, dirD2, dirD3, dirD4} : Finset Plane) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_),
      hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_)⟩ <;>
      simp [dirE, dirW, dirN, dirS, dirD1, dirD2, dirD3, dirD4] <;> norm_num
  have h2 : dirW ∉ ({dirN, dirS, dirD1, dirD2, dirD3, dirD4} : Finset Plane) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_),
      hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_)⟩ <;>
      simp [dirW, dirN, dirS, dirD1, dirD2, dirD3, dirD4] <;> norm_num
  have h3 : dirN ∉ ({dirS, dirD1, dirD2, dirD3, dirD4} : Finset Plane) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne _ _ (Or.inr ?_), hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_),
      hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_)⟩ <;>
      simp [dirN, dirS, dirD1, dirD2, dirD3, dirD4] <;> norm_num
  have h4 : dirS ∉ ({dirD1, dirD2, dirD3, dirD4} : Finset Plane) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_),
      hne _ _ (Or.inl ?_)⟩ <;>
      simp [dirS, dirD1, dirD2, dirD3, dirD4] <;> norm_num
  have h5 : dirD1 ∉ ({dirD2, dirD3, dirD4} : Finset Plane) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_), hne _ _ (Or.inl ?_)⟩ <;>
      simp [dirD1, dirD2, dirD3, dirD4] <;> norm_num
  have h6 : dirD2 ∉ ({dirD3, dirD4} : Finset Plane) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne _ _ (Or.inl (by simp [dirD2, dirD3])),
      hne _ _ (Or.inl (by simp [dirD2, dirD4]; norm_num))⟩
  have h7 : dirD3 ∉ ({dirD4} : Finset Plane) := by
    simp only [Finset.mem_singleton]
    refine hne _ _ (Or.inl ?_)
    simp [dirD3, dirD4]; norm_num
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
    Finset.card_insert_of_notMem h5, Finset.card_insert_of_notMem h6,
    Finset.card_insert_of_notMem h7, Finset.card_singleton]

/-! ### Formalization Note 1 (`main.tex:179`): Stage I `l(e_0) = 0` off-by-one witness -/

/-- Vertical segment `{1} × [1, 2]` in `axisOrientationSet`. -/
private noncomputable def segAxis1 : OrientedSegment axisOrientationSet where
  base := mkPlane 1 1
  dir := dirN
  len := 1
  dir_mem := by simp [axisOrientationSet]
  len_nonneg := zero_le_one

/-- Concrete 1-segment axis-aligned instance: `s = (0, 0)`, `e_1 = {1} × [1, 2]`, `t = (2, 0)`. -/
public noncomputable def axisInitInstance : ProblemInstance axisOrientationSet 1 where
  s := mkPlane 0 0
  t := mkPlane 2 0
  segs := fun _ ↦ segAxis1
  pairwise_disjoint := fun i j hij ↦ by
    have : i = j := Subsingleton.elim i j
    exact absurd this hij
  s_not_mem := fun _ h ↦ by
    obtain ⟨u, _, heq⟩ := (segAxis1.mem_toSet_iff).1 h
    have hx := congrArg (· 0) heq
    simp [segAxis1, OrientedSegment.point_eq_add_smul, dirN] at hx
  t_not_mem := fun _ h ↦ by
    obtain ⟨u, _, heq⟩ := (segAxis1.mem_toSet_iff).1 h
    have hx := congrArg (· 0) heq
    simp [segAxis1, OrientedSegment.point_eq_add_smul, dirN] at hx

/-- **Formalization Note 1 witness (`main.tex:179`)**:
For `axisInitInstance` (`s = (0,0)`, `e_1 = {1} × [1, 2]`, `t = (2,0)`):
1. `l(e_1) = 2` (exact minimum-link distance).
2. Initializing Stage I at `e_0` with literal `dist = 0` (`main.tex:179`) and running `stepStageIM`
   produces `dist = 1 ≠ 2 = l(e_1)`.
3. With directional base `dist = 1` (`initLayer0`), `runStageIM` recovers exact
   `dist = 2 = l(e_1)`. -/
public theorem witness_stageI_zero_init_off_by_one :
    axisInitInstance.minLinkDist 1 (by omega) = 2 ∧
    let zeroLayer : LayerState axisOrientationSet (axisInitInstance.extSeg ⟨0, by omega⟩).len :=
      { dist := 0
        I := (initLayer0 axisInitInstance).I
        IPlus := (initLayer0 axisInitInstance).IPlus }
    (stepStageIM (axisInitInstance.extSeg ⟨0, by omega⟩) (axisInitInstance.extSeg ⟨1, by omega⟩)
      zeroLayer).ret.dist = 1 ∧
    ((runStageIM axisInitInstance).ret ⟨1, by omega⟩).dist = 2 := by
  have hE : dirE ∈ axisOrientationSet.dirs := by simp [axisOrientationSet]
  have hN : dirN ∈ axisOrientationSet.dirs := by simp [axisOrientationSet]
  have hEN : dirE ≠ dirN := plane_ne_of_coord0 (by simp [dirE, dirN])
  have hseg1 : axisInitInstance.extSeg ⟨1, by omega⟩ = segAxis1 :=
    axisInitInstance.extSeg_succ_cast ⟨0, by omega⟩
  have h11_mem : mkPlane 1 1 ∈ (axisInitInstance.extSeg ⟨1, by omega⟩).toSet := by
    rw [hseg1]
    exact (segAxis1.mem_toSet_iff).2 ⟨0, ⟨le_rfl, zero_le_one⟩, by
      apply plane_ext <;> simp [segAxis1, OrientedSegment.point_eq_add_smul, dirN]⟩
  have hle2 : axisInitInstance.minLinkDist 1 (by omega) ≤ 2 := by
    let π := mkPath2 (mkPlane 0 0) dirE dirN 1 1 hE hN zero_le_one zero_le_one hEN
    obtain ⟨hs, he, hl, _, _, _⟩ := mkPath2_spec (mkPlane 0 0) dirE dirN 1 1 hE hN
      zero_le_one zero_le_one hEN
    have hend_eq : π.endpoint = mkPlane 1 1 := by
      rw [he]; apply plane_ext <;> simp [dirE, dirN]
    have hend_mem : π.endpoint ∈ (axisInitInstance.extSeg ⟨1, by omega⟩).toSet :=
      hend_eq.symm ▸ h11_mem
    have hvis : π.VisitsInOrder (axisInitInstance.prefixSegs 1 (by omega)) := by
      rw [COrientedPath.visitsInOrder_iff]
      refine ⟨fun _ ↦ π.endPos, fun _ _ _ ↦ COrientedPath.PathPos.le_refl _, fun j ↦ ?_⟩
      have hj0 : j = ⟨0, by omega⟩ := Subsingleton.elim _ _
      subst hj0
      rw [COrientedPath.evalPos_endPos, axisInitInstance.prefixSegs_apply]
      exact hend_mem
    exact hl ▸ axisInitInstance.minLinkDist_le_of_path (by omega) π hs hend_mem hvis
  have hge2 : 2 ≤ axisInitInstance.minLinkDist 1 (by omega) := by
    obtain ⟨p, hp, π, hs, he, hl, _⟩ := axisInitInstance.exists_minLinkDist_path (i := 1) (by omega)
    rw [hseg1] at hp
    obtain ⟨u, ⟨hu0, _⟩, hpu⟩ := (segAxis1.mem_toSet_iff).1 hp
    have hpx : p 0 = 1 := by rw [hpu]; simp [segAxis1, OrientedSegment.point_eq_add_smul, dirN]
    have hpy : 1 ≤ p 1 := by
      rw [hpu]; simp [segAxis1, OrientedSegment.point_eq_add_smul, dirN]; linarith
    by_contra hlt
    have hlen_le1 : π.links.length ≤ 1 := by
      have : π.links.length = axisInitInstance.minLinkDist 1 (by omega) := hl
      omega
    cases hls : π.links with
    | nil =>
      have : π.endpoint = mkPlane 0 0 := by
        rw [COrientedPath.endpoint_eq_add_displacement, hls, hs]; simp [axisInitInstance]
      rw [he] at this
      have hx := congrArg (· 0) this
      simp at hx; linarith
    | cons l rest =>
      have hrest : rest = [] := by
        have : (l :: rest).length ≤ 1 := hls ▸ hlen_le1
        cases rest with
        | nil => rfl
        | cons _ _ => simp at this
      subst hrest
      have hp_eq : p = mkPlane 0 0 + l.len • l.dir := by
        rw [← he, COrientedPath.endpoint_eq_add_displacement, hls, hs]
        simp [axisInitInstance]
      have hl_mem := l.dir_mem
      simp only [axisOrientationSet, Finset.mem_insert, Finset.mem_singleton] at hl_mem
      have h0 := congrArg (· 0) hp_eq
      have h1 := congrArg (· 1) hp_eq
      rcases hl_mem with hd | hd | hd | hd <;>
        simp [hd, dirE, dirW, dirN, dirS] at h0 h1 <;> linarith [l.len_nonneg]
  have hdist1 : axisInitInstance.minLinkDist 1 (by omega) = 2 := by omega
  have hrun1 : ((runStageIM axisInitInstance).ret ⟨1, by omega⟩).dist = 2 := by
    rw [runStageIM_dist_eq axisInitInstance (fun h ↦ by omega) le_rfl (by omega), hdist1]
  refine ⟨hdist1, ?_, hrun1⟩
  -- Directly verify `stepStageIM` from `zeroLayer` takes the `+1` branch (`0 + 1 = 1`):
  let e0 := axisInitInstance.extSeg ⟨0, by omega⟩
  let e1 := axisInitInstance.extSeg ⟨1, by omega⟩
  let zeroLayer : LayerState axisOrientationSet e0.len :=
    { dist := 0, I := (initLayer0 axisInitInstance).I,
      IPlus := (initLayer0 axisInitInstance).IPlus }
  let p0 := (computeAllDirsM IntervalList.empty (computePlus0M e0 e1 zeroLayer)
    axisOrientationSet.dirList).ret
  let p1 := (computeAllDirsM IntervalList.empty (computePlus1M e0 e1 zeroLayer)
    axisOrientationSet.dirList).ret
  have hp0_nil : ∀ c ∈ axisOrientationSet.dirList, (p0 c).list = [] := by
    intro c hc_l
    have hc : c ∈ axisOrientationSet.dirs := axisOrientationSet.mem_dirList_iff.1 hc_l
    have hu : (p0 c).unionSet e1 = PT ((zeroLayer.I c).unionSet e0) c ∩ e1.toSet := by
      dsimp only [p0]
      rw [(computeAllDirsM_spec IntervalList.empty (computePlus0M e0 e1 zeroLayer)
        axisOrientationSet.dirList).1 c hc_l, computePlus0M_eq]
      exact (mapPtListM_spec e0 e1 (zeroLayer.I c) hc).1
    have hempty : (p0 c).unionSet e1 = ∅ := by
      rw [hu, Set.eq_empty_iff_forall_notMem]
      rintro q ⟨hq_pt, hq_e1⟩
      obtain ⟨p', hp', t, ht, rfl⟩ := mem_PT_iff.1 hq_pt
      have hp'_s : p' = mkPlane 0 0 := by
        have h0 := (zeroLayer.I c).unionSet_subset e0 hp'
        rw [axisInitInstance.extSeg_zero_toSet, Set.mem_singleton_iff] at h0
        exact h0
      dsimp only [e1] at hq_e1
      rw [hseg1] at hq_e1
      obtain ⟨u, ⟨hu0, _⟩, hqu⟩ := (segAxis1.mem_toSet_iff).1 hq_e1
      have h0 := congrArg (· 0) hqu
      have h1 := congrArg (· 1) hqu
      simp only [axisOrientationSet, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp [hp'_s, dirE, dirW, dirN, dirS, segAxis1,
          OrientedSegment.point_eq_add_smul] at h0 h1 <;>
        linarith
    by_contra hne
    obtain ⟨q, hq⟩ := (IntervalList.list_ne_nil_iff_nonempty (p0 c)).1 hne
    rw [hempty] at hq; exact hq
  have hp1_ne : (p1 dirN).list ≠ [] := by
    have hinv0 := initLayer0_inv axisInitInstance
    have hdisj : Disjoint e0.toSet e1.toSet :=
      axisInitInstance.consecutive_disjoint (fun h ↦ by omega) 0 (by omega)
    have hu1 : (p1 dirN).unionSet e1 =
        (PT ((zeroLayer.IPlus dirN).unionSet e0) dirN ∪
         ⋃ c_a ∈ axisOrientationSet.dirs, if c_a = dirN then ∅ else
           psi ((zeroLayer.I c_a).unionSet e0) c_a dirN) ∩ e1.toSet := by
      dsimp only [p1]
      rw [(computeAllDirsM_spec IntervalList.empty (computePlus1M e0 e1 zeroLayer)
        axisOrientationSet.dirList).1 dirN (axisOrientationSet.mem_dirList_iff.2 hN)]
      exact (computePlus1M_spec hdisj zeroLayer hN hinv0.lemma31 1 hinv0.card_bound).1
    refine (IntervalList.list_ne_nil_iff_nonempty (p1 dirN)).2 ⟨mkPlane 1 1, ?_⟩
    rw [hu1]
    refine ⟨Or.inr (Set.mem_iUnion₂.2 ⟨dirE, hE, ?_⟩), h11_mem⟩
    simp only [hEN, ↓reduceIte]
    have hs_in : mkPlane 0 0 ∈ (zeroLayer.I dirE).unionSet e0 := by
      simp only [zeroLayer, initLayer0_I, IntervalList.singleton_unionSet, SubInterval.full_toSet,
        e0, axisInitInstance.extSeg_zero_toSet]
      exact Set.mem_singleton _
    refine mem_psi_iff.2 ⟨mkPlane 0 0, hs_in, 1, 1, zero_le_one, zero_le_one, ?_⟩
    apply plane_ext <;> simp [dirE, dirN]
  have hany0 : axisOrientationSet.dirList.any (fun c ↦ !(p0 c).list.isEmpty) = false := by
    rw [List.any_eq_false]
    intro c hc; simp [hp0_nil c hc]
  have hany1 : axisOrientationSet.dirList.any (fun c ↦ !(p1 c).list.isEmpty) = true :=
    List.any_eq_true.2 ⟨dirN, axisOrientationSet.mem_dirList_iff.2 hN,
      by simp [List.isEmpty_eq_false_iff.2 hp1_ne]⟩
  change (stepStageIM e0 e1 zeroLayer).ret.dist = 1
  rw [stepStageIM_eq]
  simp only [TimeM.ret_bind]
  dsimp only [p0, p1] at hany0 hany1
  rw [hany0, hany1]
  simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, zeroLayer]

/-! ### Non-degenerate 8-orientation 2-segment instance and Formalization Note 2 witness -/

/-- Segment `e_1 = {0} × [1, 2]` in `octagonalOrientationSet`. -/
private noncomputable def segOct1 : OrientedSegment octagonalOrientationSet where
  base := mkPlane 0 1
  dir := dirN
  len := 1
  dir_mem := by simp [octagonalOrientationSet]
  len_nonneg := zero_le_one

/-- Diagonal segment `e_2 = {(3u/5, 3 + 4u/5) | u ∈ [0, 1]}` in `octagonalOrientationSet`. -/
private noncomputable def segOct2 : OrientedSegment octagonalOrientationSet where
  base := mkPlane 0 3
  dir := dirD1
  len := 1
  dir_mem := by simp [octagonalOrientationSet]
  len_nonneg := zero_le_one

/-- Concrete non-degenerate 8-orientation 2-segment `ProblemInstance`:
`s = (0, 0)`, `e_1 = {0} × [1, 2]`, `e_2 = {(3u/5, 3 + 4u/5) | u ∈ [0, 1]}`, `t = (-1, 17/5)`. -/
public noncomputable def witnessInstanceOct2 : ProblemInstance octagonalOrientationSet 2 where
  s := mkPlane 0 0
  t := mkPlane (-1) (17 / 5)
  segs := fun i ↦ if i.1 = 0 then segOct1 else segOct2
  pairwise_disjoint := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [↓reduceIte] at hpi
      simp only [one_ne_zero, ↓reduceIte] at hpj
      obtain ⟨u1, ⟨_, hu1⟩, hp1⟩ := (segOct1.mem_toSet_iff).1 hpi
      obtain ⟨u2, ⟨hu2, _⟩, hp2⟩ := (segOct2.mem_toSet_iff).1 hpj
      dsimp only [segOct1] at hu1
      have hy : (segOct1.point u1) 1 = (segOct2.point u2) 1 := by rw [← hp1, ← hp2]
      simp [segOct1, segOct2, OrientedSegment.point_eq_add_smul, dirN, dirD1] at hy
      linarith
    · simp only [one_ne_zero, ↓reduceIte] at hpi
      simp only [↓reduceIte] at hpj
      obtain ⟨u1, ⟨_, hu1⟩, hp1⟩ := (segOct1.mem_toSet_iff).1 hpj
      obtain ⟨u2, ⟨hu2, _⟩, hp2⟩ := (segOct2.mem_toSet_iff).1 hpi
      dsimp only [segOct1] at hu1
      have hy : (segOct1.point u1) 1 = (segOct2.point u2) 1 := by rw [← hp1, ← hp2]
      simp [segOct1, segOct2, OrientedSegment.point_eq_add_smul, dirN, dirD1] at hy
      linarith
    · exact hij rfl
  s_not_mem := by
    intro i h
    fin_cases i
    · simp only [↓reduceIte] at h
      obtain ⟨u, ⟨hu0, _⟩, heq⟩ := (segOct1.mem_toSet_iff).1 h
      have hy := congrArg (· 1) heq
      simp [segOct1, OrientedSegment.point_eq_add_smul, dirN] at hy; linarith
    · simp only [one_ne_zero, ↓reduceIte] at h
      obtain ⟨u, ⟨hu0, _⟩, heq⟩ := (segOct2.mem_toSet_iff).1 h
      have hy := congrArg (· 1) heq
      simp [segOct2, OrientedSegment.point_eq_add_smul, dirD1] at hy; linarith
  t_not_mem := by
    intro i h
    fin_cases i
    · simp only [↓reduceIte] at h
      obtain ⟨u, _, heq⟩ := (segOct1.mem_toSet_iff).1 h
      have hx := congrArg (· 0) heq
      simp [segOct1, OrientedSegment.point_eq_add_smul, dirN] at hx
    · simp only [one_ne_zero, ↓reduceIte] at h
      obtain ⟨u, ⟨hu0, _⟩, heq⟩ := (segOct2.mem_toSet_iff).1 h
      have hx := congrArg (· 0) heq
      simp [segOct2, OrientedSegment.point_eq_add_smul, dirD1] at hx; linarith

/-- Helper: exact optimal link distances `l(e_2) = 1` and `l(t) = 2` on `witnessInstanceOct2`. -/
private theorem witnessInstanceOct2_dists :
    witnessInstanceOct2.minLinkDist 2 (by omega) = 1 ∧
    witnessInstanceOct2.minLinkDist 3 le_rfl = 2 ∧
    witnessInstanceOct2.t ∈ witnessInstanceOct2.reachableSet 3 le_rfl 2 dirW := by
  have hN : dirN ∈ octagonalOrientationSet.dirs := by simp [octagonalOrientationSet]
  have hW : dirW ∈ octagonalOrientationSet.dirs := by simp [octagonalOrientationSet]
  have hNW : dirN ≠ dirW := plane_ne_of_coord0 (by simp [dirN, dirW])
  have hseg1_eq : witnessInstanceOct2.extSeg ⟨1, by omega⟩ = segOct1 := by
    simpa [witnessInstanceOct2] using witnessInstanceOct2.extSeg_succ_cast ⟨0, by omega⟩
  have hseg2_eq : witnessInstanceOct2.extSeg ⟨2, by omega⟩ = segOct2 := by
    simpa [witnessInstanceOct2] using witnessInstanceOct2.extSeg_succ_cast ⟨1, by omega⟩
  -- 1-link path north from `(0,0)` to `(0,3)` visits `e_1` at `(0,1)` and `e_2` at `(0,3)`.
  have hl2_le : witnessInstanceOct2.minLinkDist 2 (by omega) ≤ 1 := by
    let π1 : COrientedPath octagonalOrientationSet :=
      { start := mkPlane 0 0
        links := [⟨dirN, 3, hN, by norm_num⟩]
        adj_ne := fun _ h ↦ by simp at h }
    have hend1 : π1.endpoint = mkPlane 0 3 := by
      rw [COrientedPath.endpoint_eq_add_displacement]
      apply plane_ext <;> simp [π1, dirN]
    have he2_mem : π1.endpoint ∈ (witnessInstanceOct2.extSeg ⟨2, by omega⟩).toSet := by
      rw [hseg2_eq, hend1]
      exact (segOct2.mem_toSet_iff).2 ⟨0, ⟨le_rfl, zero_le_one⟩, by
        apply plane_ext <;> simp [segOct2, OrientedSegment.point_eq_add_smul, dirD1]⟩
    have hvis1 : π1.VisitsInOrder (witnessInstanceOct2.prefixSegs 2 (by omega)) := by
      rw [COrientedPath.visitsInOrder_iff]
      let p1 : COrientedPath.PathPos π1 :=
        { idx := 0, param := 1, idx_bound := Or.inl (by change 0 < π1.links.length; simp [π1]),
          param_nonneg := zero_le_one, param_le := fun _ ↦ by simp [π1],
          param_zero_of_empty := fun h ↦ by change π1.links.length = 0 at h; simp [π1] at h }
      refine ⟨fun j ↦ if j.1 = 0 then p1 else π1.endPos, ?_, ?_⟩
      · intro a b hab
        dsimp only; split_ifs with h1 h2 h2
        · exact COrientedPath.PathPos.le_refl _
        · exact COrientedPath.PathPos.le_endPos _
        · exfalso; have : a.1 ≤ b.1 := hab; omega
        · exact COrientedPath.PathPos.le_refl _
      · intro j
        fin_cases j
        · simp only [↓reduceIte]
          have hseg : witnessInstanceOct2.prefixSegs 2 (by omega) ⟨0, by omega⟩ = segOct1 := by
            rw [witnessInstanceOct2.prefixSegs_apply]; exact hseg1_eq
          change π1.evalPos p1 ∈ (witnessInstanceOct2.prefixSegs 2 (by omega) ⟨0, by omega⟩).toSet
          rw [hseg, COrientedPath.evalPos_of_lt _ (by change 0 < π1.links.length; simp [π1]),
            COrientedPath.vertex_eq_add_take]
          exact (segOct1.mem_toSet_iff).2 ⟨0, ⟨le_rfl, zero_le_one⟩, by
            apply plane_ext <;> simp [π1, p1, segOct1, OrientedSegment.point_eq_add_smul, dirN]⟩
        · simp only [one_ne_zero, ↓reduceIte, COrientedPath.evalPos_endPos]
          change π1.endpoint ∈ (witnessInstanceOct2.prefixSegs 2 (by omega) ⟨1, by omega⟩).toSet
          rw [witnessInstanceOct2.prefixSegs_apply]
          exact he2_mem
    have hl1 : π1.length = 1 := rfl
    exact le_trans (witnessInstanceOct2.minLinkDist_le_of_path (by omega) π1 rfl he2_mem hvis1)
      (le_of_eq hl1)
  have hl2_ge : 1 ≤ witnessInstanceOct2.minLinkDist 2 (by omega) :=
    witnessInstanceOct2.one_le_minLinkDist (fun h ↦ by omega) (by omega) (by omega)
  -- 2-link path `(0,0) →_N (0, 17/5) →_W (-1, 17/5)` reaches `t` in 2 links ending `dirW`.
  have ht_reach : witnessInstanceOct2.t ∈ witnessInstanceOct2.reachableSet 3 le_rfl 2 dirW := by
    let π2 : COrientedPath octagonalOrientationSet :=
      { start := mkPlane 0 0
        links := [⟨dirN, 17 / 5, hN, by norm_num⟩, ⟨dirW, 1, hW, zero_le_one⟩]
        adj_ne := fun i hi ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; simpa using hNW }
    have hend2 : π2.endpoint = witnessInstanceOct2.t := by
      rw [COrientedPath.endpoint_eq_add_displacement]
      apply plane_ext <;> simp [π2, witnessInstanceOct2, dirN, dirW]
    have hvis2 : π2.VisitsInOrder (witnessInstanceOct2.prefixSegs 3 le_rfl) := by
      rw [COrientedPath.visitsInOrder_iff]
      let p1 : COrientedPath.PathPos π2 :=
        { idx := 0, param := 1, idx_bound := Or.inl (by change 0 < π2.links.length; simp [π2]),
          param_nonneg := zero_le_one, param_le := fun _ ↦ by simp [π2]; norm_num,
          param_zero_of_empty := fun h ↦ by change π2.links.length = 0 at h; simp [π2] at h }
      let p2 : COrientedPath.PathPos π2 :=
        { idx := 0, param := 3, idx_bound := Or.inl (by change 0 < π2.links.length; simp [π2]),
          param_nonneg := by norm_num, param_le := fun _ ↦ by simp [π2]; norm_num,
          param_zero_of_empty := fun h ↦ by change π2.links.length = 0 at h; simp [π2] at h }
      refine ⟨fun j ↦ if j.1 = 0 then p1 else if j.1 = 1 then p2 else π2.endPos, ?_, ?_⟩
      · intro a b hab
        dsimp only; split_ifs with ha0 hb0 ha1 hb1 hb1
        · exact COrientedPath.PathPos.le_refl _
        · rw [COrientedPath.PathPos.le_iff]; right; exact ⟨rfl, by simp [p1, p2]⟩
        · exact COrientedPath.PathPos.le_endPos _
        · exfalso; have : a.1 ≤ b.1 := hab; omega
        · exact COrientedPath.PathPos.le_refl _
        · exact COrientedPath.PathPos.le_endPos _
        · exfalso; have : a.1 ≤ b.1 := hab; omega
        · exfalso; have : a.1 ≤ b.1 := hab; omega
        · exact COrientedPath.PathPos.le_refl _
      · intro j
        fin_cases j
        · simp only [↓reduceIte]
          have hseg : witnessInstanceOct2.prefixSegs 3 le_rfl ⟨0, by omega⟩ = segOct1 := by
            rw [witnessInstanceOct2.prefixSegs_apply]; exact hseg1_eq
          change π2.evalPos p1 ∈ (witnessInstanceOct2.prefixSegs 3 le_rfl ⟨0, by omega⟩).toSet
          rw [hseg, COrientedPath.evalPos_of_lt _ (by change 0 < π2.links.length; simp [π2]),
            COrientedPath.vertex_eq_add_take]
          exact (segOct1.mem_toSet_iff).2 ⟨0, ⟨le_rfl, zero_le_one⟩, by
            apply plane_ext <;> simp [π2, p1, segOct1, OrientedSegment.point_eq_add_smul, dirN]⟩
        · simp only [one_ne_zero, ↓reduceIte]
          have hseg : witnessInstanceOct2.prefixSegs 3 le_rfl ⟨1, by omega⟩ = segOct2 := by
            rw [witnessInstanceOct2.prefixSegs_apply]; exact hseg2_eq
          change π2.evalPos p2 ∈ (witnessInstanceOct2.prefixSegs 3 le_rfl ⟨1, by omega⟩).toSet
          rw [hseg, COrientedPath.evalPos_of_lt _ (by change 0 < π2.links.length; simp [π2]),
            COrientedPath.vertex_eq_add_take]
          exact (segOct2.mem_toSet_iff).2 ⟨0, ⟨le_rfl, zero_le_one⟩, by
            apply plane_ext <;> simp [π2, p2, segOct2, OrientedSegment.point_eq_add_smul, dirN,
              dirD1]⟩
        · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
            ↓reduceIte, COrientedPath.evalPos_endPos, hend2]
          change witnessInstanceOct2.t ∈
            (witnessInstanceOct2.prefixSegs 3 le_rfl ⟨2, by omega⟩).toSet
          rw [witnessInstanceOct2.prefixSegs_apply, witnessInstanceOct2.extSeg_last_toSet]
          exact Set.mem_singleton _
    rw [witnessInstanceOct2.mem_reachableSet_iff, witnessInstanceOct2.reachableIn_iff]
    refine ⟨by rw [witnessInstanceOct2.extSeg_last_toSet]; exact Set.mem_singleton _,
      π2, rfl, hend2, rfl, hvis2, by simp [π2],
      by rw [COrientedPath.lastDir_eq_getLast]; rfl⟩
  have hl3_le : witnessInstanceOct2.minLinkDist 3 le_rfl ≤ 2 := by
    obtain ⟨ht_mem, hreach⟩ := (witnessInstanceOct2.mem_reachableSet_iff _ _ _ _ _).1 ht_reach
    obtain ⟨π, hs, he, hl, hvis, _, _⟩ := (witnessInstanceOct2.reachableIn_iff _ _ _ _ _).1 hreach
    exact le_trans (witnessInstanceOct2.minLinkDist_le_of_path le_rfl π hs (he.symm ▸ ht_mem) hvis)
      (le_of_eq hl)
  have hl3_ge : 2 ≤ witnessInstanceOct2.minLinkDist 3 le_rfl := by
    obtain ⟨p, hp, π, hs, he, hl, hvis⟩ :=
      witnessInstanceOct2.exists_minLinkDist_path (i := 3) le_rfl
    rw [witnessInstanceOct2.extSeg_last_toSet, Set.mem_singleton_iff] at hp
    subst hp
    obtain ⟨pos, _, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis
    by_contra hlt
    have hlen_le1 : π.links.length ≤ 1 := by
      have : π.links.length = witnessInstanceOct2.minLinkDist 3 le_rfl := hl
      omega
    cases hls : π.links with
    | nil =>
      have : π.endpoint = mkPlane 0 0 := by
        rw [COrientedPath.endpoint_eq_add_displacement, hls, hs]; simp [witnessInstanceOct2]
      rw [he] at this
      have hx := congrArg (· 0) this
      simp [witnessInstanceOct2] at hx
    | cons l rest =>
      have hrest : rest = [] := by
        have : (l :: rest).length ≤ 1 := hls ▸ hlen_le1
        cases rest with
        | nil => rfl
        | cons _ _ => simp at this
      subst hrest
      have hpos0 : (pos 0).idx < π.links.length := by
        rcases (pos 0).idx_bound with h1 | ⟨h0, _⟩
        · exact h1
        · simp [hls] at h0
      have hidx0 : (pos 0).idx = 0 := by
        rw [hls] at hpos0
        simpa only [List.length_singleton, Nat.lt_one_iff] using hpos0
      have hseg1 : witnessInstanceOct2.prefixSegs 3 le_rfl 0 = segOct1 := by
        rw [witnessInstanceOct2.prefixSegs_apply]; exact hseg1_eq
      have hm0 := hmem 0
      rw [hseg1, COrientedPath.evalPos_of_lt _ hpos0, COrientedPath.vertex_eq_add_take] at hm0
      obtain ⟨u, ⟨hu0, _⟩, hpu⟩ := (segOct1.mem_toSet_iff).1 hm0
      have h0x : (pos 0).param = 0 ∨ l.dir 0 = 0 := by
        have := congrArg (· 0) hpu
        simpa [hls, hidx0, hs, witnessInstanceOct2, segOct1, OrientedSegment.point_eq_add_smul,
          dirN] using this
      have h0y : 1 ≤ (pos 0).param * l.dir 1 := by
        have := congrArg (· 1) hpu
        simp [hls, hidx0, hs, witnessInstanceOct2, segOct1, OrientedSegment.point_eq_add_smul,
          dirN] at this
        linarith
      have hpar_ne : (pos 0).param ≠ 0 := fun hz ↦ by rw [hz, zero_mul] at h0y; linarith
      have hdir0 : l.dir 0 = 0 := h0x.resolve_left hpar_ne
      have ht_eq : witnessInstanceOct2.t = mkPlane 0 0 + l.len • l.dir := by
        rw [← he, COrientedPath.endpoint_eq_add_displacement, hls, hs]
        simp [witnessInstanceOct2]
      have htx := congrArg (· 0) ht_eq
      simp [witnessInstanceOct2, hdir0] at htx
  exact ⟨by omega, by omega, ht_reach⟩

/-- **Joint non-vacuity witness for the Main Theorem**:
On the concrete non-degenerate 8-orientation 2-segment instance `witnessInstanceOct2`,
`computeMinLinkTourM` returns a minimum-link tour with strictly positive link lengths and exact
optimal length `2`. -/
public theorem witnessInstanceOct2_main_theorem :
    let π := (computeMinLinkTourM witnessInstanceOct2).ret
    π.IsMinLinkTour witnessInstanceOct2.s witnessInstanceOct2.t witnessInstanceOct2.segs ∧
    π.AllLinksPos ∧
    π.length = 2 := by
  obtain ⟨K, hK⟩ := main_theorem_minLink_tour_algorithm
  obtain ⟨hmin, hpos, _⟩ := hK octagonalOrientationSet 2 witnessInstanceOct2
  have ⟨_, hl3, ht_reach⟩ := witnessInstanceOct2_dists
  refine ⟨hmin, hpos, ?_⟩
  have hge := minLinkDist_last_le_of_isTour witnessInstanceOct2
    ((COrientedPath.isMinLinkTour_iff _ _ _ _).1 hmin).1
  obtain ⟨_, hreach⟩ := (witnessInstanceOct2.mem_reachableSet_iff _ _ _ _ _).1 ht_reach
  obtain ⟨π2, hs2, he2, hl2, hvis2, _, _⟩ :=
    (witnessInstanceOct2.reachableIn_iff _ _ _ _ _).1 hreach
  have hvis2_n : π2.VisitsInOrder witnessInstanceOct2.segs := by
    obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis2
    rw [COrientedPath.visitsInOrder_iff]
    refine ⟨fun j ↦ pos ⟨j.1, by omega⟩, fun a b hab ↦ hm ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab,
      fun j ↦ ?_⟩
    have hm' := hmem ⟨j.1, by omega⟩
    have hseg : witnessInstanceOct2.prefixSegs 3 le_rfl ⟨j.1, by omega⟩ =
        witnessInstanceOct2.segs j := by
      rw [witnessInstanceOct2.prefixSegs_apply]; exact witnessInstanceOct2.extSeg_succ_cast j
    rwa [hseg] at hm'
  have hle := ((COrientedPath.isMinLinkTour_iff _ _ _ _).1 hmin).2 π2
    ((COrientedPath.isTour_iff _ _ _ _).2 ⟨hs2, he2, hvis2_n⟩)
  have hl3' : witnessInstanceOct2.minLinkDist (2 + 1) le_rfl = 2 := hl3
  omega

/-- **Formalization Note 2 witness (`main.tex:712-715`, Algorithm 1)**:
On `witnessInstanceOct2` (`|C| = 8`, `n = 2`) at `i = 3`, `p = t = (-1, 17/5)`, `c_a = dirW`:
1. `l(e_2) = 1` and `t ∈ reachableSet 3 (l(e_2) + 1) dirW` (so `l_a = l(e_2) + 1 = 2`).
2. `Ray(t, -dirW) ∩ e_2 = {(3/10, 17/5)}` is nonempty (so line `main.tex:712` triggers).
3. Yet `Ray(t, -dirW)` is completely disjoint from `I^+(e_2, dirW)`
   (`reachableSet 2 (l(e_2) + 1) dirW`), so line `main.tex:714` ("the interval of
   `I^+(e_{i-1}, c_a)` containing `p'`") has no solution. -/
public theorem witness_alg1_ray_hits_outside_IPlus :
    let r := mkPlane (3 / 10) (17 / 5)
    witnessInstanceOct2.minLinkDist 2 (by omega) = 1 ∧
    witnessInstanceOct2.t ∈
      witnessInstanceOct2.reachableSet 3 le_rfl
        (witnessInstanceOct2.minLinkDist 2 (by omega) + 1) dirW ∧
    Ray witnessInstanceOct2.t (-dirW) ∩ (witnessInstanceOct2.extSeg ⟨2, by omega⟩).toSet = {r} ∧
    Disjoint (Ray witnessInstanceOct2.t (-dirW))
      (witnessInstanceOct2.reachableSet 2 (by omega)
        (witnessInstanceOct2.minLinkDist 2 (by omega) + 1) dirW) := by
  obtain ⟨hl2, _, ht_reach⟩ := witnessInstanceOct2_dists
  have hseg1_eq : witnessInstanceOct2.extSeg ⟨1, by omega⟩ = segOct1 := by
    simpa [witnessInstanceOct2] using witnessInstanceOct2.extSeg_succ_cast ⟨0, by omega⟩
  have hseg2 : witnessInstanceOct2.extSeg ⟨2, by omega⟩ = segOct2 := by
    simpa [witnessInstanceOct2] using witnessInstanceOct2.extSeg_succ_cast ⟨1, by omega⟩
  have hinter : Ray witnessInstanceOct2.t (-dirW) ∩
      (witnessInstanceOct2.extSeg ⟨2, by omega⟩).toSet = {mkPlane (3 / 10) (17 / 5)} := by
    rw [hseg2]
    ext q
    simp only [Set.mem_inter_iff, mem_Ray_iff, segOct2.mem_toSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, _, hqs⟩, ⟨u, ⟨_, _⟩, hqu⟩⟩
      have hy : (witnessInstanceOct2.t + s • -dirW) 1 = (segOct2.point u) 1 := by
        rw [← hqs, ← hqu]
      simp [witnessInstanceOct2, dirW, segOct2, OrientedSegment.point_eq_add_smul, dirD1] at hy
      have hu : u = 1 / 2 := by linarith
      rw [hqu, hu]
      apply plane_ext <;> simp [segOct2, OrientedSegment.point_eq_add_smul, dirD1] <;> norm_num
    · rintro rfl
      refine ⟨⟨13 / 10, by norm_num, ?_⟩,
        ⟨1 / 2, ⟨by norm_num, by dsimp [segOct2]; norm_num⟩, ?_⟩⟩
      · apply plane_ext <;> simp [witnessInstanceOct2, dirW]; norm_num
      · apply plane_ext <;> simp [segOct2, OrientedSegment.point_eq_add_smul, dirD1] <;> norm_num
  refine ⟨hl2, by simpa [hl2] using ht_reach, hinter, ?_⟩
  rw [hl2, Set.disjoint_left]
  intro q hq_ray hq_reach
  obtain ⟨hq_e2, hreach⟩ := (witnessInstanceOct2.mem_reachableSet_iff _ _ _ _ _).1 hq_reach
  have hq_eq : q = mkPlane (3 / 10) (17 / 5) := by
    have hmem : q ∈ ({mkPlane (3 / 10) (17 / 5)} : Set Plane) := by
      rw [← hinter]; exact ⟨hq_ray, hq_e2⟩
    exact Set.mem_singleton_iff.1 hmem
  subst hq_eq
  obtain ⟨π, hs, he, hlen, hvis, hne, hlast⟩ :=
    (witnessInstanceOct2.reachableIn_iff _ _ _ _ _).1 hreach
  obtain ⟨pos, _, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis
  have hlen2 : π.links.length = 2 := hlen
  rcases List.exists_cons_of_ne_nil hne with ⟨l0, tl, hls⟩
  have htl_len : tl.length = 1 := by simp [hls] at hlen2; omega
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_eq_add_one htl_len) with
    ⟨l1, tl2, htl⟩
  have htl2 : tl2 = [] := by
    have : (l1 :: tl2).length = 1 := htl ▸ htl_len
    cases tl2 with
    | nil => rfl
    | cons _ _ => simp at this
  subst htl2; subst htl
  have hl1_dir : l1.dir = dirW := by
    rw [COrientedPath.lastDir_eq_getLast] at hlast
    simpa [hls] using hlast
  have hend_sum : mkPlane (3 / 10) (17 / 5) = mkPlane 0 0 + l0.len • l0.dir + l1.len • dirW := by
    rw [← he, COrientedPath.endpoint_eq_add_displacement, hls, hs]
    simp [hl1_dir, witnessInstanceOct2, add_assoc]
  have hpos0_lt : (pos 0).idx < π.links.length := by
    rcases (pos 0).idx_bound with h1 | ⟨h0, _⟩
    · exact h1
    · omega
  have hseg1 : witnessInstanceOct2.prefixSegs 2 (by omega) 0 = segOct1 := by
    rw [witnessInstanceOct2.prefixSegs_apply]; exact hseg1_eq
  have hm0 := hmem 0
  rw [hseg1, COrientedPath.evalPos_of_lt _ hpos0_lt, COrientedPath.vertex_eq_add_take] at hm0
  obtain ⟨u1, ⟨hu10, hu11⟩, hpu1⟩ := (segOct1.mem_toSet_iff).1 hm0
  dsimp only [segOct1] at hu11
  have hidx_cases : (pos 0).idx = 0 ∨ (pos 0).idx = 1 := by omega
  rcases hidx_cases with hidx0 | hidx1
  · -- Visit to `e_1 = {0} × [1, 2]` occurs on link `l0`: forces `l0.dir 0 = 0`!
    have h0x : (pos 0).param = 0 ∨ l0.dir 0 = 0 := by
      have := congrArg (· 0) hpu1
      simpa [hls, hidx0, hs, witnessInstanceOct2, segOct1, OrientedSegment.point_eq_add_smul,
        dirN] using this
    have h0y : 1 ≤ (pos 0).param * l0.dir 1 := by
      have := congrArg (· 1) hpu1
      simp [hls, hidx0, hs, witnessInstanceOct2, segOct1, OrientedSegment.point_eq_add_smul,
        dirN] at this
      linarith
    have hpar_ne : (pos 0).param ≠ 0 := fun hz ↦ by rw [hz, zero_mul] at h0y; linarith
    have hl0x : l0.dir 0 = 0 := h0x.resolve_left hpar_ne
    have hqx := congrArg (· 0) hend_sum
    simp [dirW, hl0x] at hqx
    linarith [l1.len_nonneg]
  · -- Visit to `e_1 = {0} × [1, 2]` occurs on link `l1` (horizontal at `y = 17/5`): impossible!
    have hqy := congrArg (· 1) hend_sum
    simp [dirW] at hqy
    have h1y := congrArg (· 1) hpu1
    simp [hls, hidx1, hs, hl1_dir, witnessInstanceOct2, segOct1, OrientedSegment.point_eq_add_smul,
      dirN, dirW] at h1y
    linarith

end Papers.arxiv_2302_06776
