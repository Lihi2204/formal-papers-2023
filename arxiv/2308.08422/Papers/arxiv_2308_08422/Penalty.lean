module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Norkin, Alois Pichler, Anton
   Kozyriev, "Constrained Global Optimization by Smoothing", arXiv:2308.08422,
   https://arxiv.org/abs/2308.08422. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Exact Penalty Reductions for Constrained Optimization

Formalization of exact penalty reductions of constrained optimization problems on Hilbert and
normed spaces (Section 2 of Vladimir Norkin, Alois Pichler, and Anton Kozyriev, *Constrained
Global Optimization by Smoothing*, `arXiv:2308.08422`), verified under standard Lean axioms.

1. **Metric-projection penalty functions (`penaltyF1`, `penaltyF2`)**: built directly on
   `Optimization.metricProj` (`PaperLib.Optimization.TrustRegion.ProjectedGradient`) and
   `Metric.infDist` (`Mathlib.Topology.MetricSpace.HausdorffDistance`), together with global and
   local minimum equivalence, coinciding optimal values, `continuous_infDist`,
   `continuous_metricProj`, continuity and lower semicontinuity preservation
   (`continuous_penaltyF2`, `lowerSemicontinuous_penaltyF2`), and global Lipschitz bounds
   (`lipschitzWith_penaltyF2_add` and `lipschitzWith_penaltyF2`).
2. **Ray-projection penalty (`segmentParam`, `segmentProj`, `segmentDist`, `penaltyF3`)**:
   defined on arbitrary real normed spaces relative to an anchor `x₀ ∈ D`, establishing nearest
   segment-point optimality, global equivalence, local-to-constrained minimum reduction, interior
   continuity of `segmentProj`, and the converse constrained-to-unconstrained local minimum
   equivalence when `D` is closed convex and `x₀ ∈ interior D`.
3. **Non-vacuity witness**: concrete verification on the unit disk in `EuclideanSpace ℝ (Fin 2)`
   with a linear objective achieving its constrained minimum on the boundary.
-/

public section

namespace Papers.arxiv_2308_08422

open Set Filter
open scoped NNReal Topology

section PenaltyDefinitions

variable {E : Type*} {ι₁ ι₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact penalty function combining objective evaluation at `Optimization.metricProj D x` with
weighted `ℓ₁` constraint violations over inequalities `g` and equalities `h`. -/
noncomputable def penaltyF1 [Fintype ι₁] [Fintype ι₂]
    (f : E → ℝ) (D : Set E) (M : ℝ) (g : ι₁ → E → ℝ) (h : ι₂ → E → ℝ) (x : E) : ℝ :=
  f (Optimization.metricProj D x) + M * (∑ j, max 0 (g j x) + ∑ k, |h k x|)

/-- Definitional unfolding of `penaltyF1`. -/
theorem penaltyF1_def [Fintype ι₁] [Fintype ι₂]
    (f : E → ℝ) (D : Set E) (M : ℝ) (g : ι₁ → E → ℝ) (h : ι₂ → E → ℝ) :
    penaltyF1 f D M g h = fun x ↦
      f (Optimization.metricProj D x) + M * (∑ j, max 0 (g j x) + ∑ k, |h k x|) := by
  rfl

/-- Pointwise evaluation formula for `penaltyF1`. -/
@[simp]
theorem penaltyF1_apply [Fintype ι₁] [Fintype ι₂]
    (f : E → ℝ) (D : Set E) (M : ℝ) (g : ι₁ → E → ℝ) (h : ι₂ → E → ℝ) (x : E) :
    penaltyF1 f D M g h x =
      f (Optimization.metricProj D x) + M * (∑ j, max 0 (g j x) + ∑ k, |h k x|) := by
  rfl

/-- Exact distance-based penalty function combining `f (Optimization.metricProj D x)` with
`M * Metric.infDist x D`. -/
noncomputable def penaltyF2 (f : E → ℝ) (D : Set E) (M : ℝ) (x : E) : ℝ :=
  f (Optimization.metricProj D x) + M * Metric.infDist x D

/-- Definitional unfolding of `penaltyF2`. -/
theorem penaltyF2_def (f : E → ℝ) (D : Set E) (M : ℝ) :
    penaltyF2 f D M = fun x ↦ f (Optimization.metricProj D x) + M * Metric.infDist x D := by
  rfl

/-- Pointwise evaluation formula for `penaltyF2`. -/
@[simp]
theorem penaltyF2_apply (f : E → ℝ) (D : Set E) (M : ℝ) (x : E) :
    penaltyF2 f D M x = f (Optimization.metricProj D x) + M * Metric.infDist x D := by
  rfl

/-- On any feasible point satisfying the constraints, `penaltyF1` agrees with `f`. -/
theorem penaltyF1_eq_of_mem [Fintype ι₁] [Fintype ι₂]
    {f : E → ℝ} {D : Set E} {M : ℝ} {g : ι₁ → E → ℝ} {h : ι₂ → E → ℝ}
    {x : E} (hx : x ∈ D) (hg : ∀ j, g j x ≤ 0) (hh : ∀ k, h k x = 0) :
    penaltyF1 f D M g h x = f x := by
  have hsum1 : ∑ j, max 0 (g j x) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ max_eq_left (hg j)
  have hsum2 : ∑ k, |h k x| = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [hh k]
  simp [Optimization.metricProj_eq_self hx, hsum1, hsum2]

/-- On any point `x ∈ D`, `penaltyF2` agrees with `f`. -/
theorem penaltyF2_eq_of_mem {f : E → ℝ} {D : Set E} {M : ℝ} {x : E} (hx : x ∈ D) :
    penaltyF2 f D M x = f x := by
  simp [Optimization.metricProj_eq_self hx, Metric.infDist_zero_of_mem hx]

/-- Moving along the segment between `x` and `Optimization.metricProj D x` preserves the metric
projection `Optimization.metricProj D`. -/
theorem metricProj_combo_eq_self (D : Set E) (x : E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Optimization.metricProj D ((1 - t) • x + t • Optimization.metricProj D x) =
      Optimization.metricProj D x := by
  by_cases h : D.Nonempty ∧ IsClosed D ∧ Convex ℝ D
  · set p := Optimization.metricProj D x
    refine ((Optimization.eq_metricProj_iff h.1 h.2.1 h.2.2).mpr
      ⟨Optimization.metricProj_mem h.1 h.2.1 h.2.2 x, fun y hy ↦ ?_⟩).symm
    have hdiff : (1 - t) • x + t • p - p = (1 - t) • (x - p) := by module
    rw [hdiff, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2)
      (Optimization.inner_sub_metricProj_le_zero h.1 h.2.1 h.2.2 x hy)
  · rw [Optimization.metricProj_of_not h, Optimization.metricProj_of_not h, ← add_smul]
    simp only [sub_add_cancel, one_smul]

/-- For a nonempty closed convex set `D` in a Hilbert space, `Metric.infDist x D` equals the norm
`‖x - Optimization.metricProj D x‖`. -/
theorem infDist_eq_norm_sub_metricProj {D : Set E} (hne : D.Nonempty) (hclosed : IsClosed D)
    (hconv : Convex ℝ D) (x : E) :
    Metric.infDist x D = ‖x - Optimization.metricProj D x‖ := by
  rw [Metric.infDist_eq_iInf,
    Optimization.metricProj_eq_hilbertProjection hne hclosed hconv x,
    GameTheory.norm_sub_hilbertProjection_eq_iInf D hne hclosed.isComplete hconv x]
  simp_rw [dist_eq_norm]

/-- Along the segment from `x` to `Optimization.metricProj D x`, `Metric.infDist · D` scales
linearly by `1 - t`. -/
theorem infDist_combo_eq {D : Set E} (hne : D.Nonempty) (hclosed : IsClosed D)
    (hconv : Convex ℝ D) (x : E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Metric.infDist ((1 - t) • x + t • Optimization.metricProj D x) D =
      (1 - t) * Metric.infDist x D := by
  rw [infDist_eq_norm_sub_metricProj hne hclosed hconv,
    infDist_eq_norm_sub_metricProj hne hclosed hconv,
    metricProj_combo_eq_self D x ht]
  have hdiff : (1 - t) • x + t • Optimization.metricProj D x - Optimization.metricProj D x =
      (1 - t) • (x - Optimization.metricProj D x) := by module
  rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

end PenaltyDefinitions

section SegmentProjection

/-- Maximal parameter `t ∈ [0, 1]` such that `(1 - t) • x₀ + t • x ∈ D`. -/
noncomputable def segmentParam {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Set E) (x₀ x : E) : ℝ :=
  sSup {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • x ∈ D}

/-- Definitional unfolding of `segmentParam`. -/
theorem segmentParam_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Set E) (x₀ : E) :
    segmentParam D x₀ = fun x ↦ sSup {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • x ∈ D} := by
  rfl

/-- Pointwise evaluation formula for `segmentParam`. -/
@[simp]
theorem segmentParam_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Set E) (x₀ x : E) :
    segmentParam D x₀ x = sSup {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • x ∈ D} := by
  rfl

/-- Projection of `x` onto `D` along the segment from `x₀` to `x`. -/
noncomputable def segmentProj {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Set E) (x₀ x : E) : E :=
  (1 - segmentParam D x₀ x) • x₀ + segmentParam D x₀ x • x

/-- Definitional unfolding of `segmentProj`. -/
theorem segmentProj_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Set E) (x₀ : E) :
    segmentProj D x₀ = fun x ↦ (1 - segmentParam D x₀ x) • x₀ + segmentParam D x₀ x • x := by
  rfl

/-- Pointwise evaluation formula for `segmentProj`. -/
@[simp]
theorem segmentProj_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Set E) (x₀ x : E) :
    segmentProj D x₀ x = (1 - segmentParam D x₀ x) • x₀ + segmentParam D x₀ x • x := by
  rfl

/-- Segment distance penalty term `‖x - segmentProj D x₀ x‖`. -/
noncomputable def segmentDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (x₀ x : E) : ℝ :=
  ‖x - segmentProj D x₀ x‖

/-- Definitional unfolding of `segmentDist`. -/
theorem segmentDist_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (x₀ : E) :
    segmentDist D x₀ = fun x ↦ ‖x - segmentProj D x₀ x‖ := by
  rfl

/-- Pointwise evaluation formula for `segmentDist`. -/
@[simp]
theorem segmentDist_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (x₀ x : E) :
    segmentDist D x₀ x = ‖x - segmentProj D x₀ x‖ := by
  rfl

/-- Exact ray-projection penalty function `f (segmentProj D x₀ x) + M * segmentDist D x₀ x`. -/
noncomputable def penaltyF3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : Set E) (x₀ : E) (M : ℝ) (x : E) : ℝ :=
  f (segmentProj D x₀ x) + M * segmentDist D x₀ x

/-- Definitional unfolding of `penaltyF3`. -/
theorem penaltyF3_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : Set E) (x₀ : E) (M : ℝ) :
    penaltyF3 f D x₀ M = fun x ↦ f (segmentProj D x₀ x) + M * segmentDist D x₀ x := by
  rfl

/-- Pointwise evaluation formula for `penaltyF3`. -/
@[simp]
theorem penaltyF3_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : Set E) (x₀ : E) (M : ℝ) (x : E) :
    penaltyF3 f D x₀ M x = f (segmentProj D x₀ x) + M * segmentDist D x₀ x := by
  rfl

private lemma zero_mem_segmentSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {x₀ : E} (hx₀ : x₀ ∈ D) (x : E) :
    (0 : ℝ) ∈ {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • x ∈ D} :=
  ⟨⟨le_rfl, zero_le_one⟩, by simpa using hx₀⟩

private lemma bddAbove_segmentSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Set E) (x₀ x : E) :
    BddAbove {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • x ∈ D} :=
  ⟨1, fun _ ht ↦ ht.1.2⟩

/-- When `x₀ ∈ D`, the segment parameter `segmentParam D x₀ x` lies in `[0, 1]`. -/
theorem segmentParam_mem_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {x₀ : E} (hx₀ : x₀ ∈ D) (x : E) :
    segmentParam D x₀ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [segmentParam_apply]
  exact ⟨le_csSup (bddAbove_segmentSet D x₀ x) (zero_mem_segmentSet hx₀ x),
    csSup_le ⟨0, zero_mem_segmentSet hx₀ x⟩ fun _ ht ↦ ht.1.2⟩

/-- On points `x ∈ D`, `segmentParam D x₀ x` equals `1`. -/
theorem segmentParam_eq_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (x₀ : E) {x : E} (hx : x ∈ D) :
    segmentParam D x₀ x = 1 := by
  rw [segmentParam_apply]
  have h1 : (1 : ℝ) ∈ {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • x ∈ D} :=
    ⟨⟨zero_le_one, le_rfl⟩, by simpa using hx⟩
  exact le_antisymm (csSup_le ⟨1, h1⟩ fun _ ht ↦ ht.1.2)
    (le_csSup (bddAbove_segmentSet D x₀ x) h1)

/-- On points `x ∈ D`, `segmentProj D x₀ x` fixes `x`. -/
theorem segmentProj_eq_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (x₀ : E) {x : E} (hx : x ∈ D) :
    segmentProj D x₀ x = x := by
  rw [segmentProj_apply, segmentParam_eq_one x₀ hx]
  simp only [sub_self, zero_smul, one_smul, zero_add]

/-- On points `x ∈ D`, `segmentDist D x₀ x` vanishes. -/
theorem segmentDist_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (x₀ : E) {x : E} (hx : x ∈ D) :
    segmentDist D x₀ x = 0 := by
  rw [segmentDist_apply, segmentProj_eq_self x₀ hx, sub_self, norm_zero]

/-- On points `x ∈ D`, `penaltyF3 f D x₀ M x` equals `f x`. -/
theorem penaltyF3_eq_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D : Set E} {x₀ : E} {M : ℝ} {x : E} (hx : x ∈ D) :
    penaltyF3 f D x₀ M x = f x := by
  rw [penaltyF3_apply, segmentProj_eq_self x₀ hx, segmentDist_eq_zero x₀ hx, mul_zero, add_zero]

/-- When `D` is closed and `x₀ ∈ D`, the supremum `segmentParam D x₀ x` belongs to the defining
parameter set. -/
theorem segmentParam_mem_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hclosed : IsClosed D) {x₀ : E} (hx₀ : x₀ ∈ D) (x : E) :
    segmentParam D x₀ x ∈ {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • x ∈ D} := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x₀ + t • x
  have hγ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcl : IsClosed {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • x ∈ D} :=
    isClosed_Icc.inter (hclosed.preimage hγ)
  rw [segmentParam_apply]
  exact hcl.csSup_mem ⟨0, zero_mem_segmentSet hx₀ x⟩ (bddAbove_segmentSet D x₀ x)

/-- When `D` is closed and `x₀ ∈ D`, `segmentProj D x₀ x` lies in `D`. -/
theorem segmentProj_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hclosed : IsClosed D) {x₀ : E} (hx₀ : x₀ ∈ D) (x : E) :
    segmentProj D x₀ x ∈ D :=
  (segmentParam_mem_set hclosed hx₀ x).2

/-- When `x₀ ∈ D`, `segmentProj D x₀ x` lies on `segment ℝ x₀ x`. -/
theorem segmentProj_mem_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {x₀ : E} (hx₀ : x₀ ∈ D) (x : E) :
    segmentProj D x₀ x ∈ segment ℝ x₀ x := by
  have ht := segmentParam_mem_Icc hx₀ x
  exact ⟨1 - segmentParam D x₀ x, segmentParam D x₀ x,
    sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 _, rfl⟩

/-- When `x₀ ∈ D`, `segmentProj D x₀ x` minimizes the distance to `x` among all points of
`D ∩ segment ℝ x₀ x`. -/
theorem segmentProj_isMin_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {x₀ : E} (hx₀ : x₀ ∈ D) (x : E)
    {y : E} (hy : y ∈ D ∩ segment ℝ x₀ x) :
    ‖x - segmentProj D x₀ x‖ ≤ ‖x - y‖ := by
  rcases hy with ⟨hyD, a, b, ha, hb, hab, rfl⟩
  have ha' : a = 1 - b := by linarith
  have hb_mem : b ∈ {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • x ∈ D} := by
    refine ⟨⟨hb, by linarith⟩, ?_⟩
    simpa [ha'] using hyD
  have hble : b ≤ segmentParam D x₀ x :=
    le_csSup (bddAbove_segmentSet D x₀ x) hb_mem
  have ht_le : segmentParam D x₀ x ≤ 1 := (segmentParam_mem_Icc hx₀ x).2
  have h1 : x - segmentProj D x₀ x = (1 - segmentParam D x₀ x) • (x - x₀) := by
    rw [segmentProj_apply]
    module
  have h2 : x - (a • x₀ + b • x) = (1 - b) • (x - x₀) := by
    rw [ha']
    module
  rw [h1, h2, norm_smul, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht_le),
    Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- For `x ∉ D`, `segmentDist D x₀ x` is strictly positive whenever `D` is closed and `x₀ ∈ D`. -/
theorem segmentDist_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hclosed : IsClosed D) {x₀ : E} (hx₀ : x₀ ∈ D) {x : E} (hx : x ∉ D) :
    0 < segmentDist D x₀ x := by
  rw [segmentDist_apply, norm_pos_iff]
  exact sub_ne_zero.mpr fun h ↦ hx (h ▸ segmentProj_mem hclosed hx₀ x)

/-- Moving along the segment from `x` to `segmentProj D x₀ x` preserves `segmentProj D x₀`. -/
theorem segmentProj_combo_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hclosed : IsClosed D) {x₀ : E} (hx₀ : x₀ ∈ D) (x : E)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    segmentProj D x₀ ((1 - s) • x + s • segmentProj D x₀ x) = segmentProj D x₀ x := by
  by_cases hs1 : s = 1
  · subst hs1
    have hmem : (1 - (1 : ℝ)) • x + (1 : ℝ) • segmentProj D x₀ x ∈ D := by
      simpa using segmentProj_mem hclosed hx₀ x
    calc
      segmentProj D x₀ ((1 - (1 : ℝ)) • x + (1 : ℝ) • segmentProj D x₀ x)
          = (1 - (1 : ℝ)) • x + (1 : ℝ) • segmentProj D x₀ x := segmentProj_eq_self x₀ hmem
      _ = segmentProj D x₀ x := by simp
  · set t := segmentParam D x₀ x
    set p := segmentProj D x₀ x
    set z := (1 - s) • x + s • p
    set α := (1 - s) + s * t
    have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := segmentParam_mem_Icc hx₀ x
    have hp_mem : p ∈ D := segmentProj_mem hclosed hx₀ x
    have hα_pos : 0 < α := by nlinarith [hs.1, ht_mem.1]
    have hα_le : α ≤ 1 := by nlinarith [hs.1, ht_mem.2]
    have ht_le_α : t ≤ α := by nlinarith [hs.2, ht_mem.2]
    have haff : ∀ u : ℝ, (1 - u) • x₀ + u • z = (1 - u * α) • x₀ + (u * α) • x := by
      intro u
      have hz : z = (1 - α) • x₀ + α • x := by
        dsimp [z, p, α]
        rw [segmentProj_apply]
        module
      rw [hz]
      module
    have hu_mem : t / α ∈ {u ∈ Set.Icc (0 : ℝ) 1 | (1 - u) • x₀ + u • z ∈ D} := by
      refine ⟨⟨div_nonneg ht_mem.1 hα_pos.le, (div_le_one hα_pos).mpr ht_le_α⟩, ?_⟩
      rw [haff (t / α), div_mul_cancel₀ t hα_pos.ne']
      exact hp_mem
    have hparam : segmentParam D x₀ z = t / α := by
      rw [segmentParam_apply]
      refine le_antisymm ?_ (le_csSup (bddAbove_segmentSet D x₀ z) hu_mem)
      refine csSup_le ⟨0, zero_mem_segmentSet hx₀ z⟩ fun u hu ↦ ?_
      rw [le_div_iff₀ hα_pos]
      refine le_csSup (bddAbove_segmentSet D x₀ x) ⟨⟨mul_nonneg hu.1.1 hα_pos.le, ?_⟩, ?_⟩
      · calc
          u * α ≤ 1 * α := mul_le_mul_of_nonneg_right hu.1.2 hα_pos.le
          _ = α := one_mul α
          _ ≤ 1 := hα_le
      · rw [← haff u]
        exact hu.2
    rw [segmentProj_apply, hparam, haff (t / α), div_mul_cancel₀ t hα_pos.ne']
    rfl

/-- Along the segment from `x` to `segmentProj D x₀ x`, `segmentDist D x₀` scales by `1 - s`. -/
theorem segmentDist_combo_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hclosed : IsClosed D) {x₀ : E} (hx₀ : x₀ ∈ D) (x : E)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    segmentDist D x₀ ((1 - s) • x + s • segmentProj D x₀ x) =
      (1 - s) * segmentDist D x₀ x := by
  rw [segmentDist_apply, segmentDist_apply, segmentProj_combo_eq hclosed hx₀ x hs]
  have hdiff : (1 - s) • x + s • segmentProj D x₀ x - segmentProj D x₀ x =
      (1 - s) • (x - segmentProj D x₀ x) := by module
  rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]

end SegmentProjection

section PrivateEquivalenceHelpers

private lemma isMinOn_univ_penalty_iff {E : Type*} {f F : E → ℝ} {D : Set E} {proj : E → E}
    (hmem : ∀ y, proj y ∈ D) (hle : ∀ y, f (proj y) ≤ F y)
    (hlt : ∀ y, y ∉ D → f (proj y) < F y) (heq : ∀ y ∈ D, F y = f y) (x : E) :
    IsMinOn F Set.univ x ↔ x ∈ D ∧ IsMinOn f D x := by
  constructor
  · intro hx
    have hxD : x ∈ D := by
      by_contra hnx
      have h1 : F (proj x) = f (proj x) := heq (proj x) (hmem x)
      have h2 : f (proj x) < F x := hlt x hnx
      have h3 : F x ≤ F (proj x) := hx (Set.mem_univ (proj x))
      linarith
    refine ⟨hxD, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    rw [← heq x hxD, ← heq y hy]
    exact hx (Set.mem_univ y)
  · rintro ⟨hxD, hx⟩ y _
    rw [heq x hxD]
    exact (hx (hmem y)).trans (hle y)

private lemma bddBelow_range_penalty_iff {E : Type*} {f F : E → ℝ} {D : Set E} {proj : E → E}
    (hmem : ∀ y, proj y ∈ D) (hle : ∀ y, f (proj y) ≤ F y) (heq : ∀ y ∈ D, F y = f y) :
    BddBelow (Set.range F) ↔ BddBelow (f '' D) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro y ⟨x, hxD, rfl⟩
    rw [← heq x hxD]
    exact hc ⟨x, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro y ⟨x, rfl⟩
    exact (hc ⟨proj x, hmem x, rfl⟩).trans (hle x)

private lemma sInf_range_penalty_eq {E : Type*} [Nonempty E] {f F : E → ℝ} {D : Set E}
    {proj : E → E} (hmem : ∀ y, proj y ∈ D) (hle : ∀ y, f (proj y) ≤ F y)
    (heq : ∀ y ∈ D, F y = f y) :
    sInf (Set.range F) = sInf (f '' D) := by
  by_cases hbdd : BddBelow (f '' D)
  · have hbddF : BddBelow (Set.range F) :=
      (bddBelow_range_penalty_iff hmem hle heq).mpr hbdd
    have hDne : D.Nonempty := ⟨proj (Classical.arbitrary E), hmem _⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf (hDne.image f) ?_
      rintro _ ⟨x, hxD, rfl⟩
      rw [← heq x hxD]
      exact csInf_le hbddF ⟨x, rfl⟩
    · refine le_csInf (Set.range_nonempty F) ?_
      rintro _ ⟨x, rfl⟩
      exact (csInf_le hbdd ⟨proj x, hmem x, rfl⟩).trans (hle x)
  · have hnbddF : ¬ BddBelow (Set.range F) := by
      rwa [bddBelow_range_penalty_iff hmem hle heq]
    rw [Real.sInf_of_not_bddBelow hnbddF, Real.sInf_of_not_bddBelow hbdd]

end PrivateEquivalenceHelpers

section FeasibleSetProperties

/-- A set defined by continuous inequality constraints and continuous linear equality constraints
is closed. -/
theorem isClosed_feasibleSet {E ι₁ ι₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ι₁ → E → ℝ} (hg_cont : ∀ j, Continuous (g j)) (h : ι₂ → E →L[ℝ] ℝ) :
    IsClosed {x : E | (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)} := by
  have heq : {x : E | (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)} =
      (⋂ j, g j ⁻¹' Set.Iic 0) ∩ (⋂ k, h k ⁻¹' {0}) := by
    ext x
    simp
  rw [heq]
  exact (isClosed_iInter fun j ↦ isClosed_Iic.preimage (hg_cont j)).inter
    (isClosed_iInter fun k ↦ isClosed_singleton.preimage (h k).continuous)

/-- A set defined by convex inequality constraints and continuous linear equality constraints is
convex. -/
theorem convex_feasibleSet {E ι₁ ι₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ι₁ → E → ℝ} (hg_conv : ∀ j, ConvexOn ℝ Set.univ (g j)) (h : ι₂ → E →L[ℝ] ℝ) :
    Convex ℝ {x : E | (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)} := by
  have heq : {x : E | (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)} =
      (⋂ j, {x ∈ Set.univ | g j x ≤ 0}) ∩ (⋂ k, (h k ⁻¹' {0})) := by
    ext x
    simp
  rw [heq]
  refine (convex_iInter fun j ↦ (hg_conv j).convex_le 0).inter (convex_iInter fun k ↦ ?_)
  intro x hx y hy a b _ _ _
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy ⊢
  simp [hx, hy]

private lemma penaltyF1_sum_nonneg {E ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (g : ι₁ → E → ℝ) (h : ι₂ → E → ℝ) (x : E) :
    0 ≤ ∑ j, max 0 (g j x) + ∑ k, |h k x| :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma penaltyF1_sum_pos {E ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {D : Set E} {g : ι₁ → E → ℝ} {h : ι₂ → E → ℝ}
    (hD : D = {x | (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)}) {x : E} (hx : x ∉ D) :
    0 < ∑ j, max 0 (g j x) + ∑ k, |h k x| := by
  rw [hD] at hx
  change ¬ ((∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)) at hx
  push Not at hx
  by_cases hg : ∃ j, 0 < g j x
  · rcases hg with ⟨j₀, hj₀⟩
    have hle : max 0 (g j₀ x) ≤ ∑ j, max 0 (g j x) :=
      Finset.single_le_sum (fun j _ ↦ le_max_left (0 : ℝ) (g j x)) (Finset.mem_univ j₀)
    have hpos : 0 < ∑ j, max 0 (g j x) := lt_of_lt_of_le (lt_max_of_lt_right hj₀) hle
    exact add_pos_of_pos_of_nonneg hpos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · push Not at hg
    rcases hx hg with ⟨k₀, hk₀⟩
    have hle : |h k₀ x| ≤ ∑ k, |h k x| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (h k x)) (Finset.mem_univ k₀)
    have hpos : 0 < ∑ k, |h k x| := lt_of_lt_of_le (abs_pos.mpr hk₀) hle
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) hpos

end FeasibleSetProperties

section Lemma1

variable {E : Type*} {ι₁ ι₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global minimum equivalence between constrained minimization of `f` on `D` and unconstrained
minimization of `penaltyF1`. -/
theorem isMinOn_univ_penaltyF1_iff [Fintype ι₁] [Fintype ι₂]
    {f : E → ℝ} {D : Set E} {M : ℝ} {g : ι₁ → E → ℝ} {h : ι₂ → E → ℝ}
    (hD : D = {x | (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)})
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) (hM : 0 < M) (x : E) :
    IsMinOn (penaltyF1 f D M g h) Set.univ x ↔ x ∈ D ∧ IsMinOn f D x := by
  refine isMinOn_univ_penalty_iff
    (fun y ↦ Optimization.metricProj_mem hne hclosed hconv y)
    (fun y ↦ le_add_of_nonneg_right
      (mul_nonneg hM.le (penaltyF1_sum_nonneg g h y)))
    (fun y hy ↦ lt_add_of_pos_right _
      (mul_pos hM (penaltyF1_sum_pos hD hy)))
    (fun y hy ↦ ?_) x
  have hy' : (∀ j, g j y ≤ 0) ∧ (∀ k, h k y = 0) := by
    rw [hD] at hy
    exact hy
  exact penaltyF1_eq_of_mem hy hy'.1 hy'.2

/-- The global infimum of `penaltyF1` equals the constrained infimum of `f` on `D`. -/
theorem sInf_range_penaltyF1_eq [Fintype ι₁] [Fintype ι₂]
    {f : E → ℝ} {D : Set E} {M : ℝ} {g : ι₁ → E → ℝ} {h : ι₂ → E → ℝ}
    (hD : D = {x | (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)})
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) (hM : 0 ≤ M) :
    sInf (Set.range (penaltyF1 f D M g h)) = sInf (f '' D) := by
  refine sInf_range_penalty_eq
    (fun y ↦ Optimization.metricProj_mem hne hclosed hconv y)
    (fun y ↦ le_add_of_nonneg_right (mul_nonneg hM (penaltyF1_sum_nonneg g h y)))
    (fun y hy ↦ ?_)
  have hy' : (∀ j, g j y ≤ 0) ∧ (∀ k, h k y = 0) := by
    rw [hD] at hy
    exact hy
  exact penaltyF1_eq_of_mem hy hy'.1 hy'.2

/-- Local minimum equivalence between constrained minimization of `f` on a convex feasible set `D`
and unconstrained minimization of `penaltyF1`. -/
theorem isLocalMin_penaltyF1_iff [Fintype ι₁] [Fintype ι₂]
    {f : E → ℝ} {D : Set E} {M : ℝ} {g : ι₁ → E → ℝ} {h : ι₂ → E →L[ℝ] ℝ}
    (hD : D = {x | (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)})
    (hg_conv : ∀ j, ConvexOn ℝ Set.univ (g j)) (hg_cont : ∀ j, Continuous (g j))
    (hne : D.Nonempty) (hM : 0 < M) (x : E) :
    IsLocalMin (penaltyF1 f D M g (fun k y ↦ h k y)) x ↔ x ∈ D ∧ IsLocalMinOn f D x := by
  have hclosed : IsClosed D := hD ▸ isClosed_feasibleSet hg_cont h
  have hconv : Convex ℝ D := hD ▸ convex_feasibleSet hg_conv h
  constructor
  · intro hmin
    have hxD : x ∈ D := by
      by_contra hnx
      set p := Optimization.metricProj D x
      have hp_mem : p ∈ D := Optimization.metricProj_mem hne hclosed hconv x
      have hp_ineq : ∀ j, g j p ≤ 0 := fun j ↦ (hD ▸ hp_mem).1 j
      have hp_eq : ∀ k, h k p = 0 := fun k ↦ (hD ▸ hp_mem).2 k
      have hP_pos : 0 < ∑ j, max 0 (g j x) + ∑ k, |h k x| :=
        penaltyF1_sum_pos hD hnx
      have htend : Tendsto (fun t : ℝ ↦ (1 - t) • x + t • p) (𝓝 (0 : ℝ)) (𝓝 x) := by
        have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • p) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        simpa using hcont.tendsto 0
      have hev1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
          penaltyF1 f D M g (fun k y ↦ h k y) x ≤
            penaltyF1 f D M g (fun k y ↦ h k y) ((1 - t) • x + t • p) :=
        htend.eventually hmin
      have hev2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          t ∈ Set.Ioo (0 : ℝ) 1 ∧
            penaltyF1 f D M g (fun k y ↦ h k y) x ≤
              penaltyF1 f D M g (fun k y ↦ h k y) ((1 - t) • x + t • p) :=
        Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
          (hev1.filter_mono nhdsWithin_le_nhds)
      obtain ⟨t, ⟨ht0, ht1⟩, hle⟩ := hev2.exists
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
      have hproj : Optimization.metricProj D ((1 - t) • x + t • p) = p :=
        metricProj_combo_eq_self D x ht_icc
      have hg_le : ∀ j, max 0 (g j ((1 - t) • x + t • p)) ≤ (1 - t) * max 0 (g j x) := by
        intro j
        have hcv := (hg_conv j).2 (Set.mem_univ x) (Set.mem_univ p)
          (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
        have h1 : (1 - t) • g j x + t • g j p ≤ (1 - t) * max 0 (g j x) := by
          rw [smul_eq_mul, smul_eq_mul]
          have htp : t * g j p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le (hp_ineq j)
          have hgx : (1 - t) * g j x ≤ (1 - t) * max 0 (g j x) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht1.le)
          linarith
        exact max_le (mul_nonneg (sub_nonneg.mpr ht1.le) (le_max_left _ _)) (hcv.trans h1)
      have hh_eq : ∀ k, |h k ((1 - t) • x + t • p)| = (1 - t) * |h k x| := by
        intro k
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hp_eq k, mul_zero, add_zero,
          abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1.le)]
      have hsum_le :
          ∑ j, max 0 (g j ((1 - t) • x + t • p)) + ∑ k, |h k ((1 - t) • x + t • p)| ≤
            (1 - t) * (∑ j, max 0 (g j x) + ∑ k, |h k x|) := by
        calc
          ∑ j, max 0 (g j ((1 - t) • x + t • p)) + ∑ k, |h k ((1 - t) • x + t • p)|
              ≤ ∑ j, (1 - t) * max 0 (g j x) + ∑ k, (1 - t) * |h k x| :=
            add_le_add (Finset.sum_le_sum fun j _ ↦ hg_le j)
              (Finset.sum_le_sum fun k _ ↦ (hh_eq k).le)
          _ = (1 - t) * (∑ j, max 0 (g j x) + ∑ k, |h k x|) := by
            simp_rw [← Finset.mul_sum, ← mul_add]
      have hstrict : (1 - t) * (∑ j, max 0 (g j x) + ∑ k, |h k x|) <
          ∑ j, max 0 (g j x) + ∑ k, |h k x| := by
        nlinarith
      simp only [penaltyF1_apply, hproj] at hle
      nlinarith
    refine ⟨hxD, ?_⟩
    have hlocal : IsLocalMinOn (penaltyF1 f D M g (fun k y ↦ h k y)) D x :=
      hmin.isLocalMinOn D
    refine Filter.EventuallyLE.isLocalMinOn ?_ ?_ hlocal
    · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
      have hy' : (∀ j, g j y ≤ 0) ∧ (∀ k, h k y = 0) := by
        rw [hD] at hy
        exact hy
      rw [penaltyF1_eq_of_mem hy hy'.1 hy'.2]
    · have hx' : (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0) := by
        rw [hD] at hxD
        exact hxD
      exact penaltyF1_eq_of_mem hxD hx'.1 hx'.2
  · rintro ⟨hxD, hmin⟩
    have hx' : (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0) := by
      rw [hD] at hxD
      exact hxD
    have htend : Tendsto (Optimization.metricProj D) (𝓝 x) (𝓝[D] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [Optimization.metricProj_eq_self hxD] using
          (Optimization.continuous_metricProj D).tendsto x)
        (Eventually.of_forall fun y ↦ Optimization.metricProj_mem hne hclosed hconv y)
    have hev : ∀ᶠ y in 𝓝 x, f x ≤ f (Optimization.metricProj D y) := by
      simpa using htend.eventually hmin
    refine hev.mono fun y hy ↦ ?_
    rw [penaltyF1_eq_of_mem hxD hx'.1 hx'.2, penaltyF1_apply]
    exact le_add_of_le_of_nonneg hy
      (mul_nonneg hM.le (penaltyF1_sum_nonneg g (fun k z ↦ h k z) y))

/-- Global minimum equivalence between constrained minimization of `f` on `D` and unconstrained
minimization of `penaltyF2`. -/
theorem isMinOn_univ_penaltyF2_iff {f : E → ℝ} {D : Set E} {M : ℝ}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) (hM : 0 < M) (x : E) :
    IsMinOn (penaltyF2 f D M) Set.univ x ↔ x ∈ D ∧ IsMinOn f D x := by
  refine isMinOn_univ_penalty_iff
    (fun y ↦ Optimization.metricProj_mem hne hclosed hconv y)
    (fun _ ↦ le_add_of_nonneg_right (mul_nonneg hM.le Metric.infDist_nonneg))
    (fun y hy ↦ lt_add_of_pos_right _
      (mul_pos hM ((hclosed.notMem_iff_infDist_pos hne).mp hy)))
    (fun _ hy ↦ penaltyF2_eq_of_mem hy) x

/-- The global infimum of `penaltyF2` equals the constrained infimum of `f` on `D`. -/
theorem sInf_range_penaltyF2_eq {f : E → ℝ} {D : Set E} {M : ℝ}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) (hM : 0 ≤ M) :
    sInf (Set.range (penaltyF2 f D M)) = sInf (f '' D) :=
  sInf_range_penalty_eq
    (fun y ↦ Optimization.metricProj_mem hne hclosed hconv y)
    (fun _ ↦ le_add_of_nonneg_right (mul_nonneg hM Metric.infDist_nonneg))
    (fun _ hy ↦ penaltyF2_eq_of_mem hy)

/-- Local minimum equivalence between constrained minimization of `f` on a nonempty closed convex
set `D` and unconstrained minimization of `penaltyF2`. -/
theorem isLocalMin_penaltyF2_iff {f : E → ℝ} {D : Set E} {M : ℝ}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D) (hM : 0 < M) (x : E) :
    IsLocalMin (penaltyF2 f D M) x ↔ x ∈ D ∧ IsLocalMinOn f D x := by
  constructor
  · intro hmin
    have hxD : x ∈ D := by
      by_contra hnx
      have hdist_pos : 0 < Metric.infDist x D :=
        (hclosed.notMem_iff_infDist_pos hne).mp hnx
      have htend : Tendsto (fun t : ℝ ↦ (1 - t) • x + t • Optimization.metricProj D x)
          (𝓝 (0 : ℝ)) (𝓝 x) := by
        have hcont : Continuous (fun t : ℝ ↦
            (1 - t) • x + t • Optimization.metricProj D x) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        simpa using hcont.tendsto 0
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          t ∈ Set.Ioo (0 : ℝ) 1 ∧
            penaltyF2 f D M x ≤
              penaltyF2 f D M ((1 - t) • x + t • Optimization.metricProj D x) :=
        Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
          ((htend.eventually hmin).filter_mono nhdsWithin_le_nhds)
      obtain ⟨t, ⟨ht0, ht1⟩, hle⟩ := hev.exists
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
      rw [penaltyF2_apply, penaltyF2_apply, metricProj_combo_eq_self D x ht_icc,
        infDist_combo_eq hne hclosed hconv x ht_icc] at hle
      have hlt : M * ((1 - t) * Metric.infDist x D) < M * Metric.infDist x D :=
        mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hdist_pos (by linarith)) hM
      linarith
    refine ⟨hxD, ?_⟩
    refine Filter.EventuallyLE.isLocalMinOn ?_ (penaltyF2_eq_of_mem hxD) (hmin.isLocalMinOn D)
    exact eventually_nhdsWithin_of_forall fun y hy ↦ (penaltyF2_eq_of_mem hy).le
  · rintro ⟨hxD, hmin⟩
    have htend : Tendsto (Optimization.metricProj D) (𝓝 x) (𝓝[D] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [Optimization.metricProj_eq_self hxD] using
          (Optimization.continuous_metricProj D).tendsto x)
        (Eventually.of_forall fun y ↦ Optimization.metricProj_mem hne hclosed hconv y)
    have hev : ∀ᶠ y in 𝓝 x, f x ≤ f (Optimization.metricProj D y) := by
      simpa using htend.eventually hmin
    refine hev.mono fun y hy ↦ ?_
    rw [penaltyF2_eq_of_mem hxD, penaltyF2_apply]
    exact le_add_of_le_of_nonneg hy (mul_nonneg hM.le Metric.infDist_nonneg)

end Lemma1

section RemarkAndLemma2

/-- Continuity of the distance function `x ↦ Metric.infDist x D`. -/
theorem continuous_infDist {E : Type*} [PseudoMetricSpace E] (D : Set E) :
    Continuous (fun x : E ↦ Metric.infDist x D) :=
  Metric.continuous_infDist_pt D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Continuity of the metric projection `Optimization.metricProj D`. -/
theorem continuous_metricProj (D : Set E) : Continuous (Optimization.metricProj D) :=
  Optimization.continuous_metricProj D

/-- If `f` is continuous on a nonempty closed convex set `D`, then `penaltyF2 f D M` is continuous
on the whole space. -/
theorem continuous_penaltyF2 {f : E → ℝ} {D : Set E} (M : ℝ)
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D)
    (hf : ContinuousOn f D) :
    Continuous (penaltyF2 f D M) := by
  rw [penaltyF2_def]
  exact (hf.comp_continuous (Optimization.continuous_metricProj D)
    (Optimization.metricProj_mem hne hclosed hconv)).add
      (continuous_const.mul (Metric.continuous_infDist_pt D))

/-- If `f` is lower semicontinuous on a nonempty closed convex set `D`, then `penaltyF2 f D M` is
lower semicontinuous on the whole space. -/
theorem lowerSemicontinuous_penaltyF2 {f : E → ℝ} {D : Set E} (M : ℝ)
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D)
    (hf : LowerSemicontinuousOn f D) :
    LowerSemicontinuous (penaltyF2 f D M) := by
  rw [penaltyF2_def]
  have hf_proj : LowerSemicontinuous (fun x ↦ f (Optimization.metricProj D x)) :=
    lowerSemicontinuousOn_univ_iff.mp <|
      hf.comp (Optimization.continuous_metricProj D).continuousOn
        fun x _ ↦ Optimization.metricProj_mem hne hclosed hconv x
  exact hf_proj.add (continuous_const.mul (Metric.continuous_infDist_pt D)).lowerSemicontinuous

/-- Sharp global Lipschitz bound `L + M` for `penaltyF2 f D M` when `f` is `L`-Lipschitz on a
nonempty closed convex set `D`. -/
theorem lipschitzWith_penaltyF2_add {f : E → ℝ} {D : Set E} {L : ℝ≥0} (M : ℝ≥0)
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D)
    (hf : LipschitzOnWith L f D) :
    LipschitzWith (L + M) (penaltyF2 f D (M : ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 : dist (f (Optimization.metricProj D x)) (f (Optimization.metricProj D y)) ≤
      (L : ℝ) * dist x y := by
    have hfx : f (Optimization.metricProj D x) ≤
        f (Optimization.metricProj D y) +
          (L : ℝ) * dist (Optimization.metricProj D x) (Optimization.metricProj D y) :=
      hf.le_add_mul (Optimization.metricProj_mem hne hclosed hconv x)
        (Optimization.metricProj_mem hne hclosed hconv y)
    have hfy : f (Optimization.metricProj D y) ≤
        f (Optimization.metricProj D x) +
          (L : ℝ) * dist (Optimization.metricProj D y) (Optimization.metricProj D x) :=
      hf.le_add_mul (Optimization.metricProj_mem hne hclosed hconv y)
        (Optimization.metricProj_mem hne hclosed hconv x)
    have hproj : dist (Optimization.metricProj D x) (Optimization.metricProj D y) ≤ dist x y := by
      simpa using (Optimization.lipschitzWith_one_metricProj D).dist_le_mul x y
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hproj L.coe_nonneg]
    · rw [dist_comm] at hproj
      linarith [mul_le_mul_of_nonneg_left hproj L.coe_nonneg]
  have h2 : dist ((M : ℝ) * Metric.infDist x D) ((M : ℝ) * Metric.infDist y D) ≤
      (M : ℝ) * dist x y := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg M.coe_nonneg, ← Real.dist_eq]
    have hinf : dist (Metric.infDist x D) (Metric.infDist y D) ≤ dist x y := by
      simpa using (Metric.lipschitz_infDist_pt D).dist_le_mul x y
    exact mul_le_mul_of_nonneg_left hinf M.coe_nonneg
  calc
    dist (penaltyF2 f D (M : ℝ) x) (penaltyF2 f D (M : ℝ) y)
        ≤ dist (f (Optimization.metricProj D x)) (f (Optimization.metricProj D y)) +
            dist ((M : ℝ) * Metric.infDist x D) ((M : ℝ) * Metric.infDist y D) :=
      dist_add_add_le _ _ _ _
    _ ≤ (L : ℝ) * dist x y + (M : ℝ) * dist x y := add_le_add h1 h2
    _ = ((L + M : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- Global Lipschitz bound `L + 2 * M` for `penaltyF2 f D M` when `f` is `L`-Lipschitz on a
nonempty closed convex set `D`. -/
theorem lipschitzWith_penaltyF2 {f : E → ℝ} {D : Set E} {L : ℝ≥0} (M : ℝ≥0)
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D)
    (hf : LipschitzOnWith L f D) :
    LipschitzWith (L + 2 * M) (penaltyF2 f D (M : ℝ)) :=
  (lipschitzWith_penaltyF2_add M hne hclosed hconv hf).weaken
    (add_le_add le_rfl (le_mul_of_one_le_left bot_le one_le_two))

end RemarkAndLemma2

section Lemma3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global minimum equivalence between constrained minimization of `f` on a closed set `D` and
unconstrained minimization of `penaltyF3`. -/
theorem lemma3_globalMin {f : E → ℝ} {D : Set E} {x₀ : E} {M : ℝ}
    (hclosed : IsClosed D) (hx₀ : x₀ ∈ D) (hM : 0 < M) (x : E) :
    IsMinOn (penaltyF3 f D x₀ M) Set.univ x ↔ x ∈ D ∧ IsMinOn f D x :=
  isMinOn_univ_penalty_iff
    (fun y ↦ segmentProj_mem hclosed hx₀ y)
    (fun _ ↦ le_add_of_nonneg_right (mul_nonneg hM.le (norm_nonneg _)))
    (fun _ hy ↦ lt_add_of_pos_right _ (mul_pos hM (segmentDist_pos hclosed hx₀ hy)))
    (fun _ hy ↦ penaltyF3_eq_of_mem hy) x

/-- The global infimum of `penaltyF3` equals the constrained infimum of `f` on `D`. -/
theorem sInf_range_penaltyF3_eq {f : E → ℝ} {D : Set E} {x₀ : E} {M : ℝ}
    (hclosed : IsClosed D) (hx₀ : x₀ ∈ D) (hM : 0 ≤ M) :
    sInf (Set.range (penaltyF3 f D x₀ M)) = sInf (f '' D) :=
  sInf_range_penalty_eq
    (fun y ↦ segmentProj_mem hclosed hx₀ y)
    (fun _ ↦ le_add_of_nonneg_right (mul_nonneg hM (norm_nonneg _)))
    (fun _ hy ↦ penaltyF3_eq_of_mem hy)

/-- Every local minimum of `penaltyF3` is feasible and is a local minimum of `f` on `D`. -/
theorem lemma3_localMin_to_constrained {f : E → ℝ} {D : Set E} {x₀ : E} {M : ℝ}
    (hclosed : IsClosed D) (hx₀ : x₀ ∈ D) (hM : 0 < M) {x : E}
    (hmin : IsLocalMin (penaltyF3 f D x₀ M) x) :
    x ∈ D ∧ IsLocalMinOn f D x := by
  have hxD : x ∈ D := by
    by_contra hnx
    have hdist_pos : 0 < segmentDist D x₀ x := segmentDist_pos hclosed hx₀ hnx
    have htend : Tendsto (fun s : ℝ ↦ (1 - s) • x + s • segmentProj D x₀ x)
        (𝓝 (0 : ℝ)) (𝓝 x) := by
      have hcont : Continuous (fun s : ℝ ↦ (1 - s) • x + s • segmentProj D x₀ x) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      simpa using hcont.tendsto 0
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        s ∈ Set.Ioo (0 : ℝ) 1 ∧
          penaltyF3 f D x₀ M x ≤ penaltyF3 f D x₀ M ((1 - s) • x + s • segmentProj D x₀ x) :=
      Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
        ((htend.eventually hmin).filter_mono nhdsWithin_le_nhds)
    obtain ⟨s, ⟨hs0, hs1⟩, hle⟩ := hev.exists
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
    rw [penaltyF3_apply, penaltyF3_apply, segmentProj_combo_eq hclosed hx₀ x hs_icc,
      segmentDist_combo_eq hclosed hx₀ x hs_icc] at hle
    have hlt : M * ((1 - s) * segmentDist D x₀ x) < M * segmentDist D x₀ x :=
      mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hdist_pos (by linarith)) hM
    linarith
  refine ⟨hxD, ?_⟩
  refine Filter.EventuallyLE.isLocalMinOn ?_ (penaltyF3_eq_of_mem hxD) (hmin.isLocalMinOn D)
  exact eventually_nhdsWithin_of_forall fun y hy ↦ (penaltyF3_eq_of_mem hy).le

/-- When `D` is convex and `x₀ ∈ interior D`, `segmentProj D x₀` is continuous at `x ∈ D`. -/
theorem continuousAt_segmentProj_of_interior {D : Set E} {x₀ : E}
    (hconv : Convex ℝ D) (hx₀ : x₀ ∈ interior D) {x : E} (hx : x ∈ D) :
    ContinuousAt (segmentProj D x₀) x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let η : ℝ := min (1 / 2 : ℝ) (ε / (4 * (‖x₀ - x‖ + 1)))
  have hden_pos : 0 < 4 * (‖x₀ - x‖ + 1) := by positivity
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε hden_pos)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_eps : η ≤ ε / (4 * (‖x₀ - x‖ + 1)) := min_le_right _ _
  let t : ℝ := 1 - η
  have ht_pos : 0 < t := by linarith
  have ht_lt : t < 1 := by linarith
  let δ : ℝ := min (ε / 2) (η * r)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (mul_pos hη_pos hr_pos)
  refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
  have hy_norm : ‖y - x‖ < δ := by simpa [dist_eq_norm] using hy
  have hy_eps : ‖y - x‖ < ε / 2 := lt_of_lt_of_le hy_norm (min_le_left _ _)
  have hy_r : ‖y - x‖ < η * r := lt_of_lt_of_le hy_norm (min_le_right _ _)
  let w : E := x₀ + (t / η) • (y - x)
  have hw_dist : dist w x₀ < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg ht_pos.le hη_pos.le), div_mul_eq_mul_div,
      div_lt_iff₀ hη_pos, mul_comm r η]
    calc
      t * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht_lt.le (norm_nonneg _)
      _ < η * r := by simpa using hy_r
  have hw_mem : w ∈ D := hr_sub hw_dist
  have hcombo : (1 - t) • x₀ + t • y = t • x + η • w := by
    have htη : η = 1 - t := by ring
    dsimp [w]
    rw [smul_add, smul_smul, mul_div_cancel₀ t hη_pos.ne', htη]
    module
  have hmem_D : (1 - t) • x₀ + t • y ∈ D := by
    rw [hcombo]
    exact hconv hx hw_mem ht_pos.le hη_pos.le (by ring)
  have ht_set : t ∈ {u ∈ Set.Icc (0 : ℝ) 1 | (1 - u) • x₀ + u • y ∈ D} :=
    ⟨⟨ht_pos.le, ht_lt.le⟩, hmem_D⟩
  set s := segmentParam D x₀ y
  have hs_ge : t ≤ s := le_csSup (bddAbove_segmentSet D x₀ y) ht_set
  have hs_le : s ≤ 1 := (segmentParam_mem_Icc (interior_subset hx₀) y).2
  have hs_pos : 0 ≤ s := le_trans ht_pos.le hs_ge
  have hdiff : segmentProj D x₀ y - x = (1 - s) • (x₀ - x) + s • (y - x) := by
    rw [segmentProj_apply]
    module
  have hη_bound : η * ‖x₀ - x‖ < ε / 2 := by
    have h1 : η * ‖x₀ - x‖ ≤ (ε / (4 * (‖x₀ - x‖ + 1))) * ‖x₀ - x‖ :=
      mul_le_mul_of_nonneg_right hη_le_eps (norm_nonneg _)
    have h2 : (ε / (4 * (‖x₀ - x‖ + 1))) * ‖x₀ - x‖ =
        (ε / 4) * (‖x₀ - x‖ / (‖x₀ - x‖ + 1)) := by
      have hne0 : ‖x₀ - x‖ + 1 ≠ 0 := by positivity
      field_simp
    have h3 : ‖x₀ - x‖ / (‖x₀ - x‖ + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (lt_add_one _)
    have h4 : (ε / 4) * (‖x₀ - x‖ / (‖x₀ - x‖ + 1)) < ε / 4 :=
      mul_lt_of_lt_one_right (by positivity) h3
    linarith
  rw [segmentProj_eq_self x₀ hx, dist_eq_norm, hdiff]
  calc
    ‖(1 - s) • (x₀ - x) + s • (y - x)‖
        ≤ ‖(1 - s) • (x₀ - x)‖ + ‖s • (y - x)‖ := norm_add_le _ _
    _ = (1 - s) * ‖x₀ - x‖ + s * ‖y - x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs_le),
        Real.norm_of_nonneg hs_pos]
    _ ≤ η * ‖x₀ - x‖ + 1 * ‖y - x‖ := by
      refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hs_le (norm_nonneg _))
    _ < ε / 2 + ε / 2 := add_lt_add hη_bound (by simpa using hy_eps)
    _ = ε := add_halves ε

/-- When `D` is closed convex and `x₀ ∈ interior D`, every constrained local minimum of `f` on `D`
is an unconstrained local minimum of `penaltyF3`. -/
theorem lemma3_constrained_localMin_to_F3 {f : E → ℝ} {D : Set E} {x₀ : E} {M : ℝ}
    (hclosed : IsClosed D) (hconv : Convex ℝ D) (hx₀ : x₀ ∈ interior D) (hM : 0 ≤ M)
    {x : E} (hx : x ∈ D) (hmin : IsLocalMinOn f D x) :
    IsLocalMin (penaltyF3 f D x₀ M) x := by
  have htend0 : Tendsto (segmentProj D x₀) (𝓝 x) (𝓝 (segmentProj D x₀ x)) :=
    (continuousAt_segmentProj_of_interior hconv hx₀ hx).tendsto
  rw [segmentProj_eq_self x₀ hx] at htend0
  have htend : Tendsto (segmentProj D x₀) (𝓝 x) (𝓝[D] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0
      (Eventually.of_forall fun y ↦ segmentProj_mem hclosed (interior_subset hx₀) y)
  have hev : ∀ᶠ y in 𝓝 x, f x ≤ f (segmentProj D x₀ y) := by
    simpa using htend.eventually hmin
  refine hev.mono fun y hy ↦ ?_
  rw [penaltyF3_eq_of_mem hx, penaltyF3_apply]
  exact le_add_of_le_of_nonneg hy (mul_nonneg hM (norm_nonneg _))

/-- Full local minimum equivalence for `penaltyF3` when `D` is closed convex and
`x₀ ∈ interior D`. -/
theorem lemma3_localMin_iff {f : E → ℝ} {D : Set E} {x₀ : E} {M : ℝ}
    (hclosed : IsClosed D) (hconv : Convex ℝ D) (hx₀ : x₀ ∈ interior D) (hM : 0 < M) (x : E) :
    IsLocalMin (penaltyF3 f D x₀ M) x ↔ x ∈ D ∧ IsLocalMinOn f D x :=
  ⟨lemma3_localMin_to_constrained hclosed (interior_subset hx₀) hM,
    fun ⟨hx, hmin⟩ ↦ lemma3_constrained_localMin_to_F3 hclosed hconv hx₀ hM.le hx hmin⟩

end Lemma3

section NonVacuityWitness

/-- Concrete intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with the unit
disk `D = closedBall 0 1`, interior anchor `x₀ = 0`, linear objective `x ↦ x 0`, and active
boundary minimizer `xStar = (-1, 0)`. -/
theorem nonvacuity_unitDisk_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let D : Set E := Metric.closedBall 0 1
    let x₀ : E := 0
    let f : E → ℝ := fun x ↦ x 0
    let xStar : E := WithLp.toLp 2 ![(-1 : ℝ), 0]
    let g : Fin 1 → E → ℝ := fun _ x ↦ ‖x‖ - 1
    let h : Empty → E →L[ℝ] ℝ := Empty.elim
    x₀ ∈ interior D ∧ D = {x | (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)} ∧
      IsMinOn f D xStar ∧
      IsMinOn (penaltyF1 f D 1 g (fun k y ↦ h k y)) Set.univ xStar ∧
      IsLocalMin (penaltyF1 f D 1 g (fun k y ↦ h k y)) xStar ∧
      IsMinOn (penaltyF2 f D 1) Set.univ xStar ∧
      IsLocalMin (penaltyF2 f D 1) xStar ∧
      Continuous (penaltyF2 f D 1) ∧
      LipschitzWith (1 + 1 : ℝ≥0) (penaltyF2 f D 1) ∧
      LipschitzWith (1 + 2 * 1 : ℝ≥0) (penaltyF2 f D 1) ∧
      IsMinOn (penaltyF3 f D x₀ 1) Set.univ xStar ∧
      IsLocalMin (penaltyF3 f D x₀ 1) xStar ∧
      ContinuousAt (segmentProj D x₀) xStar := by
  intro E D x₀ f xStar g h
  have hne : D.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hclosed : IsClosed D := Metric.isClosed_closedBall
  have hconv : Convex ℝ D := convex_closedBall (0 : E) 1
  have hx₀ : x₀ ∈ interior D :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hD : D = {x | (∀ j, g j x ≤ 0) ∧ (∀ k, h k x = 0)} := by
    ext x
    simp [D, g, Metric.mem_closedBall, dist_zero_right]
  have hxStar_mem : xStar ∈ D := by
    have hsq : ‖xStar‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      norm_num [xStar, Fin.sum_univ_two]
    have hnorm : ‖xStar‖ ≤ 1 := by nlinarith [norm_nonneg xStar]
    simpa [D, Metric.mem_closedBall, dist_zero_right] using hnorm
  have hf_min : IsMinOn f D xStar := by
    intro y hy
    have hy_norm : ‖y‖ ≤ 1 := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hy
    have hcoord : |y 0| ≤ ‖y‖ := PiLp.norm_apply_le y 0
    have hneg : -1 ≤ y 0 := by linarith [(abs_le.mp (hcoord.trans hy_norm)).1]
    simpa [f, xStar] using hneg
  have hf_lip : LipschitzOnWith 1 f D := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    have hle : |x 0 - y 0| ≤ ‖x - y‖ := by
      have hsub : x 0 - y 0 = (x - y) 0 := rfl
      rw [hsub, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (x - y) 0
    simpa [f, Real.dist_eq, dist_eq_norm] using hle
  have hg_conv : ∀ j, ConvexOn ℝ Set.univ (g j) := fun _ ↦
    (convexOn_norm convex_univ).sub (concaveOn_const 1 convex_univ)
  have hg_cont : ∀ j, Continuous (g j) := fun _ ↦ continuous_norm.sub continuous_const
  have hf_cont : ContinuousOn f D := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn
  refine ⟨hx₀, hD, hf_min, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isMinOn_univ_penaltyF1_iff hD hne hclosed hconv zero_lt_one xStar).mpr
      ⟨hxStar_mem, hf_min⟩
  · exact (isLocalMin_penaltyF1_iff hD hg_conv hg_cont hne zero_lt_one xStar).mpr
      ⟨hxStar_mem, hf_min.isLocalMinOn⟩
  · exact (isMinOn_univ_penaltyF2_iff hne hclosed hconv zero_lt_one xStar).mpr
      ⟨hxStar_mem, hf_min⟩
  · exact (isLocalMin_penaltyF2_iff hne hclosed hconv zero_lt_one xStar).mpr
      ⟨hxStar_mem, hf_min.isLocalMinOn⟩
  · exact continuous_penaltyF2 1 hne hclosed hconv hf_cont
  · simpa using lipschitzWith_penaltyF2_add (L := 1) (1 : ℝ≥0) hne hclosed hconv hf_lip
  · simpa using lipschitzWith_penaltyF2 (L := 1) (1 : ℝ≥0) hne hclosed hconv hf_lip
  · exact (lemma3_globalMin hclosed (interior_subset hx₀) zero_lt_one xStar).mpr
      ⟨hxStar_mem, hf_min⟩
  · exact (lemma3_localMin_iff hclosed hconv hx₀ zero_lt_one xStar).mpr
      ⟨hxStar_mem, hf_min.isLocalMinOn⟩
  · exact continuousAt_segmentProj_of_interior hconv hx₀ hxStar_mem

end NonVacuityWitness

end Papers.arxiv_2308_08422
