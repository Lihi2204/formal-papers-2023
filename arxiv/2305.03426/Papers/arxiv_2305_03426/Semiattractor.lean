module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Viet Hung, Mai The Duy, and
   Vu Thi Hong Thanh, "The R-IFSs and their attractors", arXiv:2305.03426 (2023-05-05),
   https://arxiv.org/abs/2305.03426v1. Original paper copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_03426.Defs

/-!
# Semiattractors, Minimal Invariant Sets, and Finite-Group Reductions for R-IFSs

Formalization of Theorems 1–4 and Remarks 1–2 from Nguyen Viet Hung, Mai The Duy, and
Vu Thi Hong Thanh, *The R-IFSs and their attractors* (`arXiv:2305.03426`, 2023-05-05).

## Main declarations

- **Theorem 1**: `Papers.arxiv_2305_03426.weakHutchinsonOp_eq_of_isHutchinsonAttractor`,
  `Papers.arxiv_2305_03426.isInvariantSet_of_isHutchinsonAttractor_of_isClosed`,
  `Papers.arxiv_2305_03426.isInvariantSet_of_isHutchinsonAttractor`,
  `Papers.arxiv_2305_03426.eq_of_isHutchinsonAttractor_of_isInvariantSet`,
  `Papers.arxiv_2305_03426.isHutchinsonAttractor_of_isInvariantSet_of_isBounded`,
  `Papers.arxiv_2305_03426.isHutchinsonAttractor_iff_isInvariantSet_and_isBounded`,
  `Papers.arxiv_2305_03426.existsUnique_isHutchinsonAttractor_of_isContractionIFS`,
  `Papers.arxiv_2305_03426.isSemiattractor_subset_of_mapsTo`,
  `Papers.arxiv_2305_03426.isSemiattractor_subset_of_isInvariantSet`,
  `Papers.arxiv_2305_03426.isSemiattractor_of_isHutchinsonAttractor`,
  `Papers.arxiv_2305_03426.isCompact_and_isSemiattractor_of_isHutchinsonAttractor`,
  `Papers.arxiv_2305_03426.setHutchinsonOp_subset_of_isSemiattractor`,
  `Papers.arxiv_2305_03426.hasKuratowskiLimit_iterate_of_isSemiattractor`.
- **Theorem 2**: `Papers.arxiv_2305_03426.closedBall_isInvariantSet_of_isRIFS`,
  `Papers.arxiv_2305_03426.infinite_compact_isInvariantSet_of_isRIFS`.
- **Theorem 3**: `Papers.arxiv_2305_03426.rifsPrefix`,
  `Papers.arxiv_2305_03426.tendsto_rifsPrefix_zero`,
  `Papers.arxiv_2305_03426.minimalInvariantPre`, `Papers.arxiv_2305_03426.minimalInvariantSet`,
  `Papers.arxiv_2305_03426.isCompact_minimalInvariantSet`,
  `Papers.arxiv_2305_03426.minimalInvariantSet_subset_of_closed_mapsTo`,
  `Papers.arxiv_2305_03426.isInvariantSet_minimalInvariantSet`,
  `Papers.arxiv_2305_03426.isMinimalInvariantSet_minimalInvariantSet`,
  `Papers.arxiv_2305_03426.existsUnique_isMinimalInvariantSet_of_isRIFS`.
- **Remark 1**: `Papers.arxiv_2305_03426.isSemiattractor_minimalInvariantSet`,
  `Papers.arxiv_2305_03426.hasKuratowskiLimit_minimalInvariantSet`.
- **Theorem 4**: `Papers.arxiv_2305_03426.exists_subgroup_of_finite_isometryWordRange`,
  `Papers.arxiv_2305_03426.isContractionIFS_isometryWordRange_comp`,
  `Papers.arxiv_2305_03426.isHutchinsonAttractor_minimalInvariantSet_of_range_eq`,
  `Papers.arxiv_2305_03426.isHutchinsonAttractor_minimalInvariantSet_of_finite_isometryWordRange`.
- **Remark 2**: `Papers.arxiv_2305_03426.isRIFS_adjoin_id`,
  `Papers.arxiv_2305_03426.minimalInvariantSet_adjoin_id_eq_attractor`.

## Source correspondence

- Theorem 1 (`\label{dl1}`, `The_RIFS_paper.tex`, lines 139–151): `(i)`
  `isInvariantSet_of_isHutchinsonAttractor`, `eq_of_isHutchinsonAttractor_of_isInvariantSet`,
  `isHutchinsonAttractor_iff_isInvariantSet_and_isBounded`,
  `existsUnique_isHutchinsonAttractor_of_isContractionIFS`; `(ii)`
  `isSemiattractor_subset_of_mapsTo`, `isSemiattractor_subset_of_isInvariantSet`; `(iii)`
  `isCompact_and_isSemiattractor_of_isHutchinsonAttractor`; `(iv)`
  `setHutchinsonOp_subset_of_isSemiattractor`, `hasKuratowskiLimit_iterate_of_isSemiattractor`.
- Theorem 2 (`\label{dl2}`, lines 164–172): `closedBall_isInvariantSet_of_isRIFS`,
  `infinite_compact_isInvariantSet_of_isRIFS`.
- Theorem 3 (`\label{dl3}`, lines 174–198): `rifsPrefix`, `tendsto_rifsPrefix_zero`,
  `minimalInvariantPre`, `minimalInvariantSet`, `isCompact_minimalInvariantSet`,
  `minimalInvariantSet_subset_of_closed_mapsTo`, `isInvariantSet_minimalInvariantSet`,
  `isMinimalInvariantSet_minimalInvariantSet`, `existsUnique_isMinimalInvariantSet_of_isRIFS`.
- Remark 1 (lines 200–201): `isSemiattractor_minimalInvariantSet`,
  `hasKuratowskiLimit_minimalInvariantSet`.
- Theorem 4 (lines 205–216): `exists_subgroup_of_finite_isometryWordRange`,
  `isContractionIFS_isometryWordRange_comp`,
  `isHutchinsonAttractor_minimalInvariantSet_of_range_eq`,
  `isHutchinsonAttractor_minimalInvariantSet_of_finite_isometryWordRange`.
- Remark 2 (lines 218–220): `isRIFS_adjoin_id`, `minimalInvariantSet_adjoin_id_eq_attractor`.

  Note that `Papers.arxiv_2305_03426.weakHutchinsonOp_eq_of_isHutchinsonAttractor` and
  `Papers.arxiv_2305_03426.isInvariantSet_of_isHutchinsonAttractor_of_isClosed` do not require
  completeness
  of $X$; `Papers.arxiv_2305_03426.setHutchinsonOp_subset_of_isSemiattractor` and
  `Papers.arxiv_2305_03426.hasKuratowskiLimit_iterate_of_isSemiattractor` do not require
  finiteness or
  nonemptiness of the index type; and
  `Papers.arxiv_2305_03426.minimalInvariantSet_subset_of_closed_mapsTo`
  holds for every nonempty closed forward-invariant set, bounded or unbounded.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03426

open Filter Set Topology
open scoped ENNReal NNReal Topology

section Theorem1

variable {ι X : Type*}

private lemma nonempty_iterate_setHutchinsonOp (hne : Nonempty ι) {w : ι → X → X}
    {S : Set X} (hS : S.Nonempty) (n : ℕ) : ((Dynamics.setHutchinsonOp w)^[n] S).Nonempty := by
  obtain ⟨i₀⟩ := hne
  induction n with | zero => exact hS | succ n ih =>
    rw [Function.iterate_succ_apply', Dynamics.setHutchinsonOp_apply]
    exact (ih.image (w i₀)).mono (subset_iUnion (fun i ↦ w i '' _) i₀)

private lemma iterate_setHutchinsonOp_eq_self [TopologicalSpace X] {w : ι → X → X}
    {B : Set X} (hB : IsInvariantSet w B) (n : ℕ) : (Dynamics.setHutchinsonOp w)^[n] B = B := by
  induction n with | zero => rfl | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hB.setHutchinsonOp_eq]

private lemma iterate_setHutchinsonOp_subset {w : ι → X → X} {S T : Set X}
    (hST : S ⊆ T) (hT : Dynamics.setHutchinsonOp w T ⊆ T) (n : ℕ) :
    (Dynamics.setHutchinsonOp w)^[n] S ⊆ T := by
  induction n with | zero => exact hST | succ n ih =>
    rw [Function.iterate_succ_apply']; exact (Dynamics.setHutchinsonOp_mono ih).trans hT

private lemma hausdorffEDist_setHutchinsonOp_le [PseudoMetricSpace X] {r : ℝ≥0} {w : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFSWith r w) {S T : Set X} (hS : S.Nonempty) (hT : T.Nonempty) :
    Metric.hausdorffEDist (Dynamics.setHutchinsonOp w S) (Dynamics.setHutchinsonOp w T) ≤
      r * Metric.hausdorffEDist S T := by
  simp only [Dynamics.setHutchinsonOp_apply]
  exact Metric.hausdorffEDist_iUnion_le.trans
    (iSup_le fun i ↦ (hw.lipschitzWith i).hausdorffEDist_image_le hS hT)

private lemma hausdorffEDist_iterate_setHutchinsonOp_le [PseudoMetricSpace X] {r : ℝ≥0}
    {w : ι → X → X} (hw : Dynamics.IsHyperbolicIFSWith r w) (hne : Nonempty ι)
    {S T : Set X} (hS : S.Nonempty) (hT : T.Nonempty) (n : ℕ) :
    Metric.hausdorffEDist
        ((Dynamics.setHutchinsonOp w)^[n] S) ((Dynamics.setHutchinsonOp w)^[n] T) ≤
      (r : ℝ≥0∞) ^ n * Metric.hausdorffEDist S T := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hausdorffEDist_setHutchinsonOp_le hw (nonempty_iterate_setHutchinsonOp hne hS n)
      (nonempty_iterate_setHutchinsonOp hne hT n)).trans (mul_le_mul_right ih _)

private lemma exists_hyperbolic_of_isContractionIFS [PseudoMetricSpace X] {w : ι → X → X}
    (hw : IsContractionIFS w) : ∃ r : ℝ≥0, Dynamics.IsHyperbolicIFSWith r w := by
  have hfin : Finite ι := hw.finite; have hne : Nonempty ι := hw.nonempty
  exact isContractionIFS_iff_isHyperbolicIFS.mp hw

/-- On any pseudometric space, a Hutchinson attractor $A$ of a contraction IFS is a fixed point of
the weak Hutchinson operator $\widetilde{F}_w(A) = \overline{F_w(A)} = A$. -/
theorem weakHutchinsonOp_eq_of_isHutchinsonAttractor [PseudoMetricSpace X] {w : ι → X → X}
    (hw : IsContractionIFS w) {A : Set X} (hA : IsHutchinsonAttractor w A) :
    weakHutchinsonOp w A = A := by
  obtain ⟨r, hr⟩ := exists_hyperbolic_of_isContractionIFS hw
  have htA := hA.tendsto_hausdorffEDist hA.nonempty hA.isClosed hA.isBounded
  have hmul : Tendsto (fun n ↦ (r : ℝ≥0∞) * Metric.hausdorffEDist
      ((Dynamics.setHutchinsonOp w)^[n] A) A) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul htA (Or.inr ENNReal.coe_ne_top)
  have hFA_bound : ∀ n : ℕ, Metric.hausdorffEDist (Dynamics.setHutchinsonOp w A) A ≤
      (r : ℝ≥0∞) * Metric.hausdorffEDist ((Dynamics.setHutchinsonOp w)^[n] A) A +
        Metric.hausdorffEDist ((Dynamics.setHutchinsonOp w)^[n + 1] A) A := fun n ↦ by
    have hFn := nonempty_iterate_setHutchinsonOp (w := w) hw.nonempty hA.nonempty n
    refine Metric.hausdorffEDist_triangle.trans (add_le_add_left ?_ _)
    rw [Metric.hausdorffEDist_comm, Function.iterate_succ_apply']
    simpa only [Metric.hausdorffEDist_comm] using
      hausdorffEDist_setHutchinsonOp_le hr hFn hA.nonempty
  have hzero : Metric.hausdorffEDist (Dynamics.setHutchinsonOp w A) A = 0 := by
    refine le_antisymm
      (le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := atTop)) ?_ hFA_bound) zero_le
    simpa only [Function.comp_apply, add_zero] using hmul.add (htA.comp (tendsto_add_atTop_nat 1))
  rw [weakHutchinsonOp_apply, Metric.hausdorffEDist_zero_iff_closure_eq_closure.mp hzero,
    hA.isClosed.closure_eq]

/-- If a Hutchinson attractor $A$ of a contraction IFS has closed image under
`Dynamics.setHutchinsonOp w`, then $A$ is an invariant set of $w$. -/
theorem isInvariantSet_of_isHutchinsonAttractor_of_isClosed [PseudoMetricSpace X] {w : ι → X → X}
    (hw : IsContractionIFS w) {A : Set X} (hA : IsHutchinsonAttractor w A)
    (hclosed : IsClosed (Dynamics.setHutchinsonOp w A)) : IsInvariantSet w A := by
  refine ⟨hA.nonempty, hA.isClosed, ?_⟩
  rw [← hclosed.closure_eq, ← weakHutchinsonOp_apply]
  exact weakHutchinsonOp_eq_of_isHutchinsonAttractor hw hA

/-- Every invariant bounded set of a contraction IFS is a Hutchinson attractor. -/
theorem isHutchinsonAttractor_of_isInvariantSet_of_isBounded [PseudoMetricSpace X] {w : ι → X → X}
    (hw : IsContractionIFS w) {A : Set X} (hA : IsInvariantSet w A)
    (hAbdd : Bornology.IsBounded A) : IsHutchinsonAttractor w A := by
  obtain ⟨r, hr⟩ := exists_hyperbolic_of_isContractionIFS hw
  refine ⟨hA.nonempty, hA.isClosed, hAbdd, fun S hSne _ hSbdd ↦ ?_⟩
  have hne_top := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hSne hA.nonempty hSbdd hAbdd
  have hpow : Tendsto (fun n : ℕ ↦ (r : ℝ≥0∞) ^ n * Metric.hausdorffEDist S A) atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.coe_lt_one_iff.mpr hr.lt_one)
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ ↦ zero_le)
    fun n ↦ ?_
  nth_rw 1 [← iterate_setHutchinsonOp_eq_self hA n]
  exact hausdorffEDist_iterate_setHutchinsonOp_le hr hw.nonempty hSne hA.nonempty n

private lemma exists_compact_attractor_of_isContractionIFS [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {w : ι → X → X} (hw : IsContractionIFS w) :
    ∃ K : Set X, IsCompact K ∧ IsInvariantSet w K ∧ IsHutchinsonAttractor w K := by
  have hfin : Finite ι := hw.finite; have hne : Nonempty ι := hw.nonempty
  have hw_hyp : Dynamics.IsHyperbolicIFS w := isContractionIFS_iff_isHyperbolicIFS.mp hw
  have hinv : IsInvariantSet w (hw_hyp.attractor : Set X) :=
    ⟨hw_hyp.attractor.nonempty, hw_hyp.attractor.isCompact.isClosed, by
      rw [Dynamics.setHutchinsonOp_apply]; exact Dynamics.iUnion_image_attractor hw_hyp⟩
  exact ⟨_, hw_hyp.attractor.isCompact, hinv,
    isHutchinsonAttractor_of_isInvariantSet_of_isBounded hw hinv
      hw_hyp.attractor.isCompact.isBounded⟩

/-- On a complete metric space, any Hutchinson attractor of a contraction IFS is an invariant set.
-/
theorem isInvariantSet_of_isHutchinsonAttractor [MetricSpace X] [CompleteSpace X] {w : ι → X → X}
    (hw : IsContractionIFS w) {A : Set X} (hA : IsHutchinsonAttractor w A) :
    IsInvariantSet w A := by
  obtain ⟨x₀, _⟩ := hA.nonempty; have hneX : Nonempty X := ⟨x₀⟩
  obtain ⟨_, _, hK_inv, hK_att⟩ := exists_compact_attractor_of_isContractionIFS hw
  rwa [isHutchinsonAttractor_unique hA hK_att]

/-- Any bounded invariant set of a map family coincides with a Hutchinson attractor of that
family. -/
theorem eq_of_isHutchinsonAttractor_of_isInvariantSet [MetricSpace X] {w : ι → X → X}
    {A B : Set X} (hA : IsHutchinsonAttractor w A) (hB : IsInvariantSet w B)
    (hBbdd : Bornology.IsBounded B) : B = A := by
  have hconst : Tendsto (fun _ : ℕ ↦ Metric.hausdorffEDist B A) atTop (𝓝 0) :=
    (hA.tendsto_hausdorffEDist hB.nonempty hB.isClosed hBbdd).congr
      fun n ↦ by rw [iterate_setHutchinsonOp_eq_self hB n]
  exact (hB.isClosed.hausdorffEDist_zero_iff hA.isClosed).mp
    (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- On a complete metric space, a subset is a Hutchinson attractor of a contraction IFS if and only
if it is a bounded invariant set. -/
theorem isHutchinsonAttractor_iff_isInvariantSet_and_isBounded [MetricSpace X] [CompleteSpace X]
    {w : ι → X → X} (hw : IsContractionIFS w) {A : Set X} :
    IsHutchinsonAttractor w A ↔ IsInvariantSet w A ∧ Bornology.IsBounded A :=
  ⟨fun hA ↦ ⟨isInvariantSet_of_isHutchinsonAttractor hw hA, hA.isBounded⟩,
    fun ⟨hA, hAbdd⟩ ↦ isHutchinsonAttractor_of_isInvariantSet_of_isBounded hw hA hAbdd⟩

/-- Existence and uniqueness of the Hutchinson attractor for a contraction IFS on a nonempty
complete metric space, given explicitly by `Dynamics.IsHyperbolicIFS.attractor`. -/
theorem existsUnique_isHutchinsonAttractor_of_isContractionIFS [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {w : ι → X → X} (hw : IsContractionIFS w) :
    ∃! A : Set X, IsHutchinsonAttractor w A := by
  obtain ⟨K, _, _, hK_att⟩ := exists_compact_attractor_of_isContractionIFS hw
  exact ⟨K, hK_att, fun _ hB ↦ isHutchinsonAttractor_unique hB hK_att⟩

/-- A semiattractor is contained in every nonempty closed forward-invariant set. -/
theorem isSemiattractor_subset_of_mapsTo [TopologicalSpace X] {w : ι → X → X}
    {A C : Set X} (hA : IsSemiattractor w A) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCmaps : ∀ i : ι, MapsTo (w i) C C) : A ⊆ C := by
  obtain ⟨x₀, hx₀⟩ := hCne
  have hsub := TopologicalSpace.seqSetLiminf_mono (Eventually.of_forall
    (iterate_setHutchinsonOp_subset (singleton_subset_iff.mpr hx₀)
      (Dynamics.setHutchinsonOp_subset_of_mapsTo hCmaps)))
  rw [TopologicalSpace.seqSetLiminf_const, hCcl.closure_eq] at hsub
  rw [← hA.iInter_seqSetLiminf_eq]; exact (iInter_subset _ x₀).trans hsub

/-- A semiattractor is contained in every invariant set. -/
theorem isSemiattractor_subset_of_isInvariantSet [TopologicalSpace X] {w : ι → X → X}
    {A C : Set X} (hA : IsSemiattractor w A) (hC : IsInvariantSet w C) : A ⊆ C :=
  isSemiattractor_subset_of_mapsTo hA hC.nonempty hC.isClosed fun i _ hx ↦ by
    rw [← hC.setHutchinsonOp_eq]
    exact Dynamics.image_subset_setHutchinsonOp w C i (mem_image_of_mem (w i) hx)

/-- On any metric space, every Hutchinson attractor is a semiattractor. -/
theorem isSemiattractor_of_isHutchinsonAttractor [MetricSpace X] {w : ι → X → X}
    {A : Set X} (hA : IsHutchinsonAttractor w A) : IsSemiattractor w A := by
  refine ⟨hA.nonempty, hA.isClosed, ?_⟩
  have hlim_eq : ∀ x : X,
      TopologicalSpace.seqSetLiminf (fun n ↦ (Dynamics.setHutchinsonOp w)^[n] {x}) = A := by
    intro x
    have htend := hA.tendsto_hausdorffEDist (singleton_nonempty x)
      isClosed_singleton Bornology.isBounded_singleton
    refine subset_antisymm ?_ ?_
    · intro y hy; rw [Metric.mem_iff_infEDist_zero_of_closed hA.isClosed]
      refine le_antisymm ?_ zero_le
      by_contra hpos; push Not at hpos
      obtain ⟨δ, hδpos, hδlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
      have hδ2 : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 := ENNReal.half_pos hδpos.ne'
      have hev₁ := TopologicalSpace.mem_seqSetLiminf_iff.mp hy
        (Metric.eball y ((δ : ℝ≥0∞) / 2)) (Metric.eball_mem_nhds y hδ2)
      obtain ⟨_, ⟨z, hzB, hzF⟩, hdist⟩ := (hev₁.and (htend.eventually (Iio_mem_nhds hδ2))).exists
      obtain ⟨a, haA, hza⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hzF hdist
      have hle : Metric.infEDist y A ≤ (δ : ℝ≥0∞) := calc
        Metric.infEDist y A ≤ edist y a := Metric.infEDist_le_edist_of_mem haA
        _ ≤ edist y z + edist z a := edist_triangle y z a
        _ ≤ (δ : ℝ≥0∞) / 2 + (δ : ℝ≥0∞) / 2 := by
          rw [edist_comm y z]; exact add_le_add (Metric.mem_eball.mp hzB).le hza.le
        _ = δ := ENNReal.add_halves (δ : ℝ≥0∞)
      exact hδlt.not_ge hle
    · intro a ha U hU; obtain ⟨ε, hεpos, hball⟩ := EMetric.mem_nhds_iff.mp hU
      refine (htend.eventually (Iio_mem_nhds hεpos)).mono fun n hn ↦ ?_
      rw [Metric.hausdorffEDist_comm] at hn
      obtain ⟨y, hyF, hay⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt ha hn
      exact ⟨y, hball (by simpa [Metric.mem_eball, edist_comm] using hay), hyF⟩
  obtain ⟨a₀, _⟩ := hA.nonempty; have hneX : Nonempty X := ⟨a₀⟩
  simp_rw [hlim_eq, iInter_const]

/-- On a complete metric space, any Hutchinson attractor of a contraction IFS is a compact
semiattractor. -/
theorem isCompact_and_isSemiattractor_of_isHutchinsonAttractor [MetricSpace X] [CompleteSpace X]
    {w : ι → X → X} (hw : IsContractionIFS w) {A : Set X} (hA : IsHutchinsonAttractor w A) :
    IsCompact A ∧ IsSemiattractor w A := by
  obtain ⟨x₀, _⟩ := hA.nonempty; have hneX : Nonempty X := ⟨x₀⟩
  obtain ⟨_, hKcpt, _, hK_att⟩ := exists_compact_attractor_of_isContractionIFS hw
  exact ⟨isHutchinsonAttractor_unique hA hK_att ▸ hKcpt,
    isSemiattractor_of_isHutchinsonAttractor hA⟩

/-- Every semiattractor of a family of continuous maps is forward-invariant under
`Dynamics.setHutchinsonOp`. -/
theorem setHutchinsonOp_subset_of_isSemiattractor [TopologicalSpace X] {w : ι → X → X}
    {A : Set X} (hw : ∀ i : ι, Continuous (w i)) (hA : IsSemiattractor w A) :
    Dynamics.setHutchinsonOp w A ⊆ A := by
  intro _ hy; rw [Dynamics.mem_setHutchinsonOp_iff] at hy
  obtain ⟨i, a, haA, rfl⟩ := hy
  rw [← hA.iInter_seqSetLiminf_eq, mem_iInter]; intro x
  have ha_lim := mem_iInter.mp (hA.iInter_seqSetLiminf_eq ▸ haA) x
  rw [TopologicalSpace.mem_seqSetLiminf_iff] at ha_lim ⊢; intro U hU
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (ha_lim (w i ⁻¹' U) ((hw i).continuousAt.preimage_mem_nhds hU))
  refine eventually_atTop.mpr ⟨N + 1, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨z, hzU, hzF⟩ := hN k (by omega)
  refine ⟨w i z, hzU, ?_⟩; rw [Function.iterate_succ_apply']
  exact Dynamics.image_subset_setHutchinsonOp w _ i (mem_image_of_mem (w i) hzF)

/-- For a family of continuous maps with semiattractor $A$, the Hutchinson iterates starting from
any nonempty subset $S \subseteq A$ converge to $A$ in the sense of Kuratowski limits. -/
theorem hasKuratowskiLimit_iterate_of_isSemiattractor [TopologicalSpace X] {w : ι → X → X}
    {A S : Set X} (hw : ∀ i : ι, Continuous (w i)) (hA : IsSemiattractor w A)
    (hSne : S.Nonempty) (hSA : S ⊆ A) :
    HasKuratowskiLimit (fun n ↦ (Dynamics.setHutchinsonOp w)^[n] S) A := by
  have hsub_A :=
    iterate_setHutchinsonOp_subset hSA (setHutchinsonOp_subset_of_isSemiattractor hw hA)
  have hlimsup_sub :
      TopologicalSpace.seqSetLimsup (fun n ↦ (Dynamics.setHutchinsonOp w)^[n] S) ⊆ A := by
    have h1 := TopologicalSpace.seqSetLimsup_mono (Eventually.of_forall hsub_A)
    rwa [TopologicalSpace.seqSetLimsup_const, hA.isClosed.closure_eq] at h1
  obtain ⟨x₀, hx₀S⟩ := hSne
  have hx_sub : ∀ n : ℕ,
      (Dynamics.setHutchinsonOp w)^[n] {x₀} ⊆ (Dynamics.setHutchinsonOp w)^[n] S := fun n ↦ by
    induction n with
    | zero => exact singleton_subset_iff.mpr hx₀S
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Dynamics.setHutchinsonOp_mono ih
  have hA_sub_liminf :
      A ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ (Dynamics.setHutchinsonOp w)^[n] S) := by
    have h1 :
        A ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ (Dynamics.setHutchinsonOp w)^[n] {x₀}) := by
      rw [← hA.iInter_seqSetLiminf_eq]; exact iInter_subset _ x₀
    exact h1.trans (TopologicalSpace.seqSetLiminf_mono (Eventually.of_forall hx_sub))
  have hinf_eq_sup := Subset.antisymm (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _)
    (hlimsup_sub.trans hA_sub_liminf)
  rw [hasKuratowskiLimit_iff]
  refine ⟨Subset.antisymm (hinf_eq_sup ▸ hlimsup_sub) hA_sub_liminf,
    Subset.antisymm hlimsup_sub (hA_sub_liminf.trans hinf_eq_sup.le)⟩

end Theorem1

section RIFSTheory

private lemma exists_rifs_bounds {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f) :
    ∃ α M : ℝ, 0 ≤ α ∧ α < 1 ∧ 0 ≤ M ∧
      (∀ j : ιF, ∀ x y, dist (f j x) (f j y) ≤ α * dist x y) ∧
      (∀ j : ιF, dist (f j 0) 0 ≤ M) := by
  obtain ⟨α, hα⟩ := exists_uniform_isBanachContractionWith_of_isContractionIFS h.isContractionIFS
  have hneF : Nonempty ιF := h.nonempty_contraction; obtain ⟨j₀⟩ := h.nonempty_contraction
  have hfinF : Finite ιF := h.finite_contraction; cases nonempty_fintype ιF
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ dist (f j 0) 0)
  refine ⟨α, M, (hα j₀).nonneg, (hα j₀).lt_one, ?_, fun j x y ↦ (hα j).dist_le x y, fun j ↦ ?_⟩
  · exact dist_nonneg.trans (Finset.le_sup' (fun j ↦ dist (f j 0) 0) (Finset.mem_univ j₀))
  · exact Finset.le_sup' (fun k ↦ dist (f k 0) 0) (Finset.mem_univ j)

private lemma dist_contraction_le_of_le {E : Type*} [PseudoMetricSpace E] [Zero E]
    {g : E → E} {α M r : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hdist : ∀ x y, dist (g x) (g y) ≤ α * dist x y) (hg0 : dist (g 0) 0 ≤ M)
    (hMr : M / (1 - α) ≤ r) {x : E} (hx : dist x 0 ≤ r) : dist (g x) 0 ≤ r := by
  have hM_le : M ≤ (1 - α) * r := (div_le_iff₀' (sub_pos.mpr hα₁)).mp hMr
  calc dist (g x) 0 ≤ dist (g x) (g 0) + dist (g 0) 0 := dist_triangle _ _ _
    _ ≤ α * dist x 0 + M := add_le_add (hdist x 0) hg0
    _ ≤ α * r + (1 - α) * r := add_le_add (mul_le_mul_of_nonneg_left hx hα₀) hM_le
    _ = r := by ring

private lemma isClosed_setHutchinsonOp_of_isCompact {ι X : Type*} [MetricSpace X] [Finite ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i)) {K : Set X} (hK : IsCompact K) :
    IsClosed (Dynamics.setHutchinsonOp w K) := by
  rw [Dynamics.setHutchinsonOp_apply]; exact (isCompact_iUnion fun i ↦ hK.image (hw i)).isClosed

private lemma mapsTo_isometryWordEval {d : ℕ} {ιR : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hR : ∀ i : ιR, MapsTo (R i) S S) (v : List ιR) :
    MapsTo (isometryWordEval R v) S S := by
  induction v with | nil => exact mapsTo_id S | cons i _ ih =>
    intro x hx; rw [isometryWordEval_cons, Function.comp_apply]; exact hR i (ih hx)

private lemma mapsTo_of_isInvariantSet {ι X : Type*} [TopologicalSpace X] {w : ι → X → X}
    {S : Set X} (hS : IsInvariantSet w S) (k : ι) : MapsTo (w k) S S := fun _ hx ↦ by
  rw [← hS.setHutchinsonOp_eq]
  exact Dynamics.image_subset_setHutchinsonOp w S k (mem_image_of_mem (w k) hx)

end RIFSTheory

section Theorem2

variable {d : ℕ} {ιR ιF : Type*}
  {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- For every R-IFS $(R, f)$ on $\mathbb{R}^d$, there exists $r_0 \ge 0$ such that every
closed ball $\overline{B}(0, r)$ of radius $r > r_0$ is a compact invariant set of $(R, f)$.
-/
theorem closedBall_isInvariantSet_of_isRIFS (h : IsRIFS R f) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ ∀ r : ℝ, r₀ < r →
      IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ∧
        IsInvariantSet (Sum.elim R f) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
  obtain ⟨α, M, hα₀, hα₁, hM₀, hdist, hf0⟩ := exists_rifs_bounds h
  refine ⟨M / (1 - α), div_nonneg hM₀ (sub_pos.mpr hα₁).le, fun r hr ↦ ?_⟩
  have hr₀ : 0 ≤ r := (div_nonneg hM₀ (sub_pos.mpr hα₁).le).trans hr.le
  refine ⟨isCompact_closedBall 0 r,
    ⟨0, Metric.mem_closedBall_self hr₀⟩, Metric.isClosed_closedBall, Subset.antisymm ?_ ?_⟩
  · refine Dynamics.setHutchinsonOp_subset_of_mapsTo fun k x hx ↦ ?_
    rw [Metric.mem_closedBall] at hx ⊢
    cases k with
    | inl i => rw [Sum.elim_inl, ← h.map_zero i, (h.isometry i).dist_eq]; exact hx
    | inr j => exact dist_contraction_le_of_le hα₀ hα₁ (hdist j) (hf0 j) hr.le hx
  · obtain ⟨i₀⟩ := h.nonempty_isometry
    have himg : R i₀ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [image_closedBall_eq_of_isometry (h.isometry i₀) 0 r, h.map_zero i₀]
    simpa only [himg, Sum.elim_inl] using
      Dynamics.image_subset_setHutchinsonOp (Sum.elim R f) (Metric.closedBall 0 r) (Sum.inl i₀)

/-- Every R-IFS on $\mathbb{R}^d$ ($d > 0$) admits infinitely many compact invariant sets. -/
theorem infinite_compact_isInvariantSet_of_isRIFS (h : IsRIFS R f) :
    {S : Set (EuclideanSpace ℝ (Fin d)) |
      IsCompact S ∧ IsInvariantSet (Sum.elim R f) S}.Infinite := by
  obtain ⟨r₀, hr₀, hball⟩ := closedBall_isInvariantSet_of_isRIFS h
  let idx : Fin d := ⟨0, h.dim_pos⟩
  have hinj : InjOn (fun r : ℝ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) (Ioi r₀) := by
    intro r₁ hr₁ r₂ hr₂ heq; dsimp only at heq
    have hmem : ∀ {a b : ℝ}, 0 ≤ a →
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a = Metric.closedBall 0 b → a ≤ b := by
      intro a b ha hcb
      have h1 :
          EuclideanSpace.single idx a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) b := by
        rw [← hcb, Metric.mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg ha]
      simpa only [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single,
        Real.norm_of_nonneg ha] using h1
    exact le_antisymm (hmem (hr₀.trans hr₁.le) heq) (hmem (hr₀.trans hr₂.le) heq.symm)
  refine ((Set.Ioi_infinite r₀).image hinj).mono ?_
  rintro _ ⟨r, hr, rfl⟩; exact hball r hr

end Theorem2

section Theorem3

section RIFSDef

variable {d : ℕ} {ιR ιF : Type*}
  (R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Finite prefix evaluation $R_{u_0} f_{j_0} R_{u_1} f_{j_1} \dots R_{u_k} f_{j_k}$ along an
isometry-word sequence `u : ℕ → List ιR` and contraction-index sequence `j : ℕ → ιF`. -/
def rifsPrefix (u : ℕ → List ιR) (j : ℕ → ιF) :
    ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0 => isometryWordEval R (u 0) ∘ f (j 0)
  | k + 1 => rifsPrefix u j k ∘ (isometryWordEval R (u (k + 1)) ∘ f (j (k + 1)))

/-- Base evaluation of `Papers.arxiv_2305_03426.rifsPrefix` at `0`. -/
@[simp, grind =] lemma rifsPrefix_zero (u : ℕ → List ιR) (j : ℕ → ιF) :
    rifsPrefix R f u j 0 = isometryWordEval R (u 0) ∘ f (j 0) := rfl

/-- Recursive evaluation of `Papers.arxiv_2305_03426.rifsPrefix` at `k + 1`. -/
@[simp, grind =] lemma rifsPrefix_succ (u : ℕ → List ιR) (j : ℕ → ιF) (k : ℕ) :
    rifsPrefix R f u j (k + 1) =
      rifsPrefix R f u j k ∘ (isometryWordEval R (u (k + 1)) ∘ f (j (k + 1))) := rfl

/-- The pre-closure set $X^*$ of limits $\lim_{k \to \infty} R_{u_0} f_{j_0} \dots R_{u_k}
f_{j_k}(0)$ generated by an R-IFS $(R, f)$. -/
def minimalInvariantPre : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∃ (u : ℕ → List ιR) (j : ℕ → ιF), Tendsto (fun k ↦ rifsPrefix R f u j k 0) atTop (𝓝 y)}

/-- Definitional equality for `Papers.arxiv_2305_03426.minimalInvariantPre`. -/
lemma minimalInvariantPre_def :
    minimalInvariantPre R f = {y | ∃ (u : ℕ → List ιR) (j : ℕ → ιF),
      Tendsto (fun k ↦ rifsPrefix R f u j k 0) atTop (𝓝 y)} := rfl

/-- The canonical minimal invariant set $X_0 = \overline{X^*}$ of an R-IFS $(R, f)$. -/
def minimalInvariantSet : Set (EuclideanSpace ℝ (Fin d)) := closure (minimalInvariantPre R f)

/-- Definitional equality for `Papers.arxiv_2305_03426.minimalInvariantSet`. -/
lemma minimalInvariantSet_def : minimalInvariantSet R f = closure (minimalInvariantPre R f) := rfl

end RIFSDef

variable {d : ℕ} {ιR ιF : Type*}
  {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Membership characterization for `Papers.arxiv_2305_03426.minimalInvariantPre`. -/
lemma mem_minimalInvariantPre_iff {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ minimalInvariantPre R f ↔
      ∃ (u : ℕ → List ιR) (j : ℕ → ιF), Tendsto (fun k ↦ rifsPrefix R f u j k 0) atTop (𝓝 y) :=
  Iff.rfl

/-- Membership characterization for `Papers.arxiv_2305_03426.minimalInvariantSet`. -/
lemma mem_minimalInvariantSet_iff {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ minimalInvariantSet R f ↔ y ∈ closure (minimalInvariantPre R f) := Iff.rfl

private lemma rifsPrefix_dist_le (h : IsRIFS R f) {α : ℝ} (hα₀ : 0 ≤ α)
    (hdist : ∀ j : ιF, ∀ x y, dist (f j x) (f j y) ≤ α * dist x y)
    (u : ℕ → List ιR) (j : ℕ → ιF) (k : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (rifsPrefix R f u j k x) (rifsPrefix R f u j k y) ≤ α ^ (k + 1) * dist x y := by
  induction k generalizing x y with
  | zero =>
    simp only [rifsPrefix_zero, Function.comp_apply, zero_add, pow_one,
      (isometry_isometryWordEval h.isometry (u 0)).dist_eq]; exact hdist (j 0) x y
  | succ k ih =>
    simp only [rifsPrefix_succ, Function.comp_apply]
    calc dist (rifsPrefix R f u j k (isometryWordEval R (u (k + 1)) (f (j (k + 1)) x)))
          (rifsPrefix R f u j k (isometryWordEval R (u (k + 1)) (f (j (k + 1)) y)))
        ≤ α ^ (k + 1) * dist (isometryWordEval R (u (k + 1)) (f (j (k + 1)) x))
            (isometryWordEval R (u (k + 1)) (f (j (k + 1)) y)) := ih _ _
      _ = α ^ (k + 1) * dist (f (j (k + 1)) x) (f (j (k + 1)) y) := by
        rw [(isometry_isometryWordEval h.isometry (u (k + 1))).dist_eq]
      _ ≤ α ^ (k + 1) * (α * dist x y) :=
        mul_le_mul_of_nonneg_left (hdist (j (k + 1)) x y) (pow_nonneg hα₀ (k + 1))
      _ = α ^ (k + 1 + 1) * dist x y := by rw [pow_succ]; ring

/-- For any R-IFS $(R, f)$, every sequence of finite prefix evaluations at the origin converges. -/
theorem tendsto_rifsPrefix_zero (h : IsRIFS R f) (u : ℕ → List ιR) (j : ℕ → ιF) :
    ∃ y : EuclideanSpace ℝ (Fin d), Tendsto (fun k ↦ rifsPrefix R f u j k 0) atTop (𝓝 y) := by
  obtain ⟨α, M, hα₀, hα₁, _, hdist, hf0⟩ := exists_rifs_bounds h
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric α (α * M) hα₁ fun k ↦ ?_)
  rw [dist_comm, rifsPrefix_succ, Function.comp_apply]
  have h0 : isometryWordEval R (u (k + 1)) 0 = 0 := isometryWordEval_zero h.map_zero (u (k + 1))
  calc dist (rifsPrefix R f u j k (isometryWordEval R (u (k + 1)) (f (j (k + 1)) 0)))
        (rifsPrefix R f u j k 0)
      ≤ α ^ (k + 1) * dist (isometryWordEval R (u (k + 1)) (f (j (k + 1)) 0)) 0 :=
      rifsPrefix_dist_le h hα₀ hdist u j k _ 0
    _ = α ^ (k + 1) * dist (f (j (k + 1)) 0) 0 := by
      nth_rw 2 [← h0]; rw [(isometry_isometryWordEval h.isometry (u (k + 1))).dist_eq]
    _ ≤ α ^ (k + 1) * M := mul_le_mul_of_nonneg_left (hf0 (j (k + 1))) (pow_nonneg hα₀ (k + 1))
    _ = α * M * α ^ k := by rw [pow_succ]; ring

private lemma tendsto_rifsPrefix_of_tendsto_zero (h : IsRIFS R f) {u : ℕ → List ιR}
    {j : ℕ → ιF} {y : EuclideanSpace ℝ (Fin d)}
    (hy : Tendsto (fun k ↦ rifsPrefix R f u j k 0) atTop (𝓝 y))
    (x : EuclideanSpace ℝ (Fin d)) : Tendsto (fun k ↦ rifsPrefix R f u j k x) atTop (𝓝 y) := by
  obtain ⟨α, _, hα₀, hα₁, _, hdist, _⟩ := exists_rifs_bounds h
  have hpow : Tendsto (fun k : ℕ ↦ α ^ (k + 1) * dist x 0) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, zero_mul] using h0.mul_const (dist x 0)
  have hdiff : Tendsto (fun k ↦ dist (rifsPrefix R f u j k x) (rifsPrefix R f u j k 0))
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ dist_nonneg) fun k ↦ rifsPrefix_dist_le h hα₀ hdist u j k x 0
  rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hdiff.add hy) (fun _ ↦ dist_nonneg)
    fun _ ↦ dist_triangle _ _ _

private lemma rifsPrefix_cons_zero (i : ιR) (u : ℕ → List ιR) (j : ℕ → ιF) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rifsPrefix R f (fun n ↦ match n with | 0 => i :: u 0 | n + 1 => u (n + 1)) j k x =
      R i (rifsPrefix R f u j k x) := by
  induction k generalizing x with | zero => simp [isometryWordEval_cons] | succ k ih =>
    rw [rifsPrefix_succ, Function.comp_apply, rifsPrefix_succ, Function.comp_apply]; exact ih _

private lemma rifsPrefix_shift_cons (v : List ιR) (j₀ : ιF) (u : ℕ → List ιR) (j : ℕ → ιF)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rifsPrefix R f (fun n ↦ match n with | 0 => v | n + 1 => u n)
        (fun n ↦ match n with | 0 => j₀ | n + 1 => j n) (k + 1) x =
      (isometryWordEval R v ∘ f j₀) (rifsPrefix R f u j k x) := by
  induction k generalizing x with | zero => simp | succ k ih =>
    rw [rifsPrefix_succ, Function.comp_apply]; exact ih _

private lemma mapsTo_rifsPrefix {S : Set (EuclideanSpace ℝ (Fin d))}
    (hR : ∀ i : ιR, MapsTo (R i) S S) (hf : ∀ j : ιF, MapsTo (f j) S S)
    (u : ℕ → List ιR) (j : ℕ → ιF) (k : ℕ) : MapsTo (rifsPrefix R f u j k) S S := by
  induction k with
  | zero => intro x hx; rw [rifsPrefix_zero, Function.comp_apply]
            exact mapsTo_isometryWordEval hR (u 0) (hf (j 0) hx)
  | succ k ih => intro x hx; rw [rifsPrefix_succ, Function.comp_apply]
                 exact ih (mapsTo_isometryWordEval hR (u (k + 1)) (hf (j (k + 1)) hx))

/-- The minimal invariant set `Papers.arxiv_2305_03426.minimalInvariantSet R f` is contained in
every nonempty
closed forward-invariant set of $(R, f)$, whether bounded or unbounded. -/
theorem minimalInvariantSet_subset_of_closed_mapsTo (h : IsRIFS R f)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hR : ∀ i : ιR, MapsTo (R i) S S) (hf : ∀ j : ιF, MapsTo (f j) S S) :
    minimalInvariantSet R f ⊆ S := by
  rw [minimalInvariantSet_def]; refine hScl.closure_subset_iff.mpr fun y hy ↦ ?_
  obtain ⟨u, j, hy_lim⟩ := mem_minimalInvariantPre_iff.mp hy; obtain ⟨x₀, hx₀⟩ := hSne
  exact hScl.mem_of_tendsto (tendsto_rifsPrefix_of_tendsto_zero h hy_lim x₀)
    (Eventually.of_forall fun k ↦ mapsTo_rifsPrefix hR hf u j k hx₀)

/-- The canonical minimal invariant set `Papers.arxiv_2305_03426.minimalInvariantSet R f` is
compact. -/
theorem isCompact_minimalInvariantSet (h : IsRIFS R f) : IsCompact (minimalInvariantSet R f) := by
  obtain ⟨r₀, _, hball⟩ := closedBall_isInvariantSet_of_isRIFS h
  obtain ⟨hc, hinv⟩ := hball (r₀ + 1) (lt_add_one r₀)
  exact hc.of_isClosed_subset isClosed_closure (minimalInvariantSet_subset_of_closed_mapsTo h
    hinv.nonempty hinv.isClosed (fun i ↦ mapsTo_of_isInvariantSet hinv (Sum.inl i))
    (fun j ↦ mapsTo_of_isInvariantSet hinv (Sum.inr j)))

private lemma mem_minimalInvariantPre_exists_shift (h : IsRIFS R f)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ minimalInvariantPre R f) :
    ∃ (u₀ : List ιR) (j₀ : ιF) (z : EuclideanSpace ℝ (Fin d)),
      z ∈ minimalInvariantPre R f ∧ y = isometryWordEval R u₀ (f j₀ z) := by
  obtain ⟨u, j, hy_lim⟩ := mem_minimalInvariantPre_iff.mp hy
  let u_s : ℕ → List ιR := fun k ↦ u (k + 1); let j_s : ℕ → ιF := fun k ↦ j (k + 1)
  obtain ⟨z, hz_lim⟩ := tendsto_rifsPrefix_zero h u_s j_s
  refine ⟨u 0, j 0, z, mem_minimalInvariantPre_iff.mpr ⟨u_s, j_s, hz_lim⟩, ?_⟩
  have hshift_eq : (fun k ↦ rifsPrefix R f u j (k + 1) 0) =
      (fun k ↦ (isometryWordEval R (u 0) ∘ f (j 0)) (rifsPrefix R f u_s j_s k 0)) := by
    funext k; have h' := rifsPrefix_shift_cons (R := R) (f := f) (u 0) (j 0) u_s j_s k 0
    have hu : (fun n ↦ match n with | 0 => u 0 | n + 1 => u_s n) = u :=
      funext fun n ↦ by cases n <;> rfl
    have hj : (fun n ↦ match n with | 0 => j 0 | n + 1 => j_s n) = j :=
      funext fun n ↦ by cases n <;> rfl
    rwa [hu, hj] at h'
  have hy_shift := (tendsto_add_atTop_iff_nat 1).mpr hy_lim
  have hcont : Continuous (isometryWordEval R (u 0) ∘ f (j 0)) :=
    (isometry_isometryWordEval h.isometry (u 0)).continuous.comp (h.continuous_contraction (j 0))
  rw [hshift_eq] at hy_shift; exact tendsto_nhds_unique hy_shift ((hcont.tendsto z).comp hz_lim)

/-- The set `Papers.arxiv_2305_03426.minimalInvariantSet R f` is an invariant set of the R-IFS
`(R, f)`. -/
theorem isInvariantSet_minimalInvariantSet (h : IsRIFS R f) :
    IsInvariantSet (Sum.elim R f) (minimalInvariantSet R f) := by
  have hpre_ne : (minimalInvariantPre R f).Nonempty := by
    obtain ⟨j₀⟩ := h.nonempty_contraction
    obtain ⟨y, hy⟩ := tendsto_rifsPrefix_zero (R := R) (f := f) h (fun _ ↦ []) (fun _ ↦ j₀)
    exact ⟨y, mem_minimalInvariantPre_iff.mpr ⟨fun _ ↦ [], fun _ ↦ j₀, hy⟩⟩
  have hR_pre : ∀ i : ιR, MapsTo (R i) (minimalInvariantPre R f) (minimalInvariantPre R f) := by
    intro i y hy; obtain ⟨u, j, hy_lim⟩ := mem_minimalInvariantPre_iff.mp hy
    refine mem_minimalInvariantPre_iff.mpr
      ⟨fun n ↦ match n with | 0 => i :: u 0 | n + 1 => u (n + 1), j, ?_⟩
    exact (((h.continuous_isometry i).tendsto y).comp hy_lim).congr
      (fun k ↦ (rifsPrefix_cons_zero i u j k 0).symm)
  have hf_pre : ∀ j₀ : ιF, MapsTo (f j₀) (minimalInvariantPre R f) (minimalInvariantPre R f) := by
    intro j₀ y hy; obtain ⟨u, j, hy_lim⟩ := mem_minimalInvariantPre_iff.mp hy
    let u' : ℕ → List ιR := fun n ↦ match n with | 0 => [] | n + 1 => u n
    let j' : ℕ → ιF := fun n ↦ match n with | 0 => j₀ | n + 1 => j n
    refine mem_minimalInvariantPre_iff.mpr ⟨u', j', ?_⟩; rw [← tendsto_add_atTop_iff_nat 1]
    have heq : (fun k ↦ rifsPrefix R f u' j' (k + 1) 0) =
        (fun k ↦ f j₀ (rifsPrefix R f u j k 0)) := by
      funext k
      simp only [u', j', rifsPrefix_shift_cons, Function.comp_apply, isometryWordEval_nil, id_eq]
    rw [heq]; exact ((h.continuous_contraction j₀).tendsto y).comp hy_lim
  have hpre_sub : minimalInvariantPre R f ⊆
      Dynamics.setHutchinsonOp (Sum.elim R f) (minimalInvariantPre R f) := by
    intro y hy; obtain ⟨u₀, j₀, z, hz_pre, hyz⟩ := mem_minimalInvariantPre_exists_shift h hy
    cases u₀ with
    | nil =>
      rw [hyz, isometryWordEval_nil, id_eq]
      exact Dynamics.image_subset_setHutchinsonOp (Sum.elim R f) _ (Sum.inr j₀)
        (mem_image_of_mem (f j₀) hz_pre)
    | cons i v =>
      rw [hyz, isometryWordEval_cons, Function.comp_apply]
      exact Dynamics.image_subset_setHutchinsonOp (Sum.elim R f) _ (Sum.inl i)
        (mem_image_of_mem (R i) (mapsTo_isometryWordEval hR_pre v (hf_pre j₀ hz_pre)))
  refine ⟨hpre_ne.mono subset_closure, isClosed_closure, Subset.antisymm ?_ ?_⟩
  · rw [Dynamics.setHutchinsonOp_apply]; refine iUnion_subset fun k ↦ ?_
    rw [minimalInvariantSet_def]
    refine (image_closure_subset_closure_image (h.continuous_elim k)).trans (closure_mono ?_)
    cases k with | inl i => exact (hR_pre i).image_subset | inr j => exact (hf_pre j).image_subset
  · have hfinR : Finite ιR := h.finite_isometry; have hfinF : Finite ιF := h.finite_contraction
    have hcl :=
      isClosed_setHutchinsonOp_of_isCompact h.continuous_elim (isCompact_minimalInvariantSet h)
    rw [minimalInvariantSet_def]
    exact hcl.closure_subset_iff.mpr (hpre_sub.trans (Dynamics.setHutchinsonOp_mono subset_closure))

/-- The set `Papers.arxiv_2305_03426.minimalInvariantSet R f` is a minimal invariant set of `(R,
f)`. -/
theorem isMinimalInvariantSet_minimalInvariantSet (h : IsRIFS R f) :
    IsMinimalInvariantSet (Sum.elim R f) (minimalInvariantSet R f) :=
  ⟨isInvariantSet_minimalInvariantSet h, fun _ hS ↦
    minimalInvariantSet_subset_of_closed_mapsTo h hS.nonempty hS.isClosed
      (fun i ↦ mapsTo_of_isInvariantSet hS (Sum.inl i))
      (fun j ↦ mapsTo_of_isInvariantSet hS (Sum.inr j))⟩

/-- Existence and uniqueness of the minimal invariant set for any R-IFS `(R, f)`. -/
theorem existsUnique_isMinimalInvariantSet_of_isRIFS (h : IsRIFS R f) :
    ∃! X₀ : Set (EuclideanSpace ℝ (Fin d)), IsMinimalInvariantSet (Sum.elim R f) X₀ :=
  ⟨minimalInvariantSet R f, isMinimalInvariantSet_minimalInvariantSet h,
    fun _ hY ↦ isMinimalInvariantSet_unique hY (isMinimalInvariantSet_minimalInvariantSet h)⟩

end Theorem3

section Remark1

private def rifsStepCount {ιR : Type*} (u : ℕ → List ιR) : ℕ → ℕ
  | 0 => (u 0).length + 1
  | t + 1 => rifsStepCount u t + ((u (t + 1)).length + 1)

variable {d : ℕ} {ιR ιF : Type*}
  {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private lemma isometryWordEval_comp_mem_iterate (v : List ιR) (j₀ : ιF)
    (S : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ (Dynamics.setHutchinsonOp (Sum.elim R f))^[m] S) :
    (isometryWordEval R v ∘ f j₀) z ∈
      (Dynamics.setHutchinsonOp (Sum.elim R f))^[m + (v.length + 1)] S := by
  have hstep : ∀ (w : List ιR) {a : EuclideanSpace ℝ (Fin d)},
      a ∈ (Dynamics.setHutchinsonOp (Sum.elim R f))^[m + 1] S →
      isometryWordEval R w a ∈ (Dynamics.setHutchinsonOp (Sum.elim R f))^[m + 1 + w.length] S := by
    intro w; induction w with | nil => exact fun ha ↦ ha | cons i w ih =>
      intro a ha; rw [isometryWordEval_cons, Function.comp_apply, List.length_cons, ← add_assoc,
        Function.iterate_succ_apply']
      exact Dynamics.image_subset_setHutchinsonOp (Sum.elim R f) _ (Sum.inl i)
        (mem_image_of_mem (R i) (ih ha))
  have hf_mem : f j₀ z ∈ (Dynamics.setHutchinsonOp (Sum.elim R f))^[m + 1] S := by
    rw [Function.iterate_succ_apply']
    exact Dynamics.image_subset_setHutchinsonOp (Sum.elim R f) _ (Sum.inr j₀)
      (mem_image_of_mem (f j₀) hz)
  have h1 := hstep v hf_mem; rwa [show m + 1 + v.length = m + (v.length + 1) by omega] at h1

private lemma rifsPrefix_mem_iterate (u : ℕ → List ιR) (j : ℕ → ιF) (t : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : ∀ (m : ℕ) {z : EuclideanSpace ℝ (Fin d)},
      z ∈ (Dynamics.setHutchinsonOp (Sum.elim R f))^[m] S →
      rifsPrefix R f u j t z ∈
        (Dynamics.setHutchinsonOp (Sum.elim R f))^[m + rifsStepCount u t] S := by
  induction t with
  | zero => intro m z hz; exact isometryWordEval_comp_mem_iterate (u 0) (j 0) S m hz
  | succ t ih =>
    intro m z hz; rw [rifsPrefix_succ, Function.comp_apply, rifsStepCount]
    have h1 := ih (m + ((u (t + 1)).length + 1))
      (isometryWordEval_comp_mem_iterate (u (t + 1)) (j (t + 1)) S m hz)
    rwa [show m + ((u (t + 1)).length + 1) + rifsStepCount u t =
      m + (rifsStepCount u t + ((u (t + 1)).length + 1)) by omega] at h1

/-- The canonical minimal invariant set `Papers.arxiv_2305_03426.minimalInvariantSet R f` is a
compact
semiattractor of `(R, f)`. -/
theorem isSemiattractor_minimalInvariantSet (h : IsRIFS R f) :
    IsSemiattractor (Sum.elim R f) (minimalInvariantSet R f) := by
  have hinv := isInvariantSet_minimalInvariantSet h
  refine ⟨hinv.nonempty, hinv.isClosed, Subset.antisymm ?_ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hinv.nonempty
    have hsub := TopologicalSpace.seqSetLiminf_mono (Eventually.of_forall
      (iterate_setHutchinsonOp_subset (w := Sum.elim R f) (singleton_subset_iff.mpr hx₀)
        hinv.setHutchinsonOp_eq.le))
    rw [TopologicalSpace.seqSetLiminf_const, hinv.isClosed.closure_eq] at hsub
    exact (iInter_subset _ x₀).trans hsub
  · refine subset_iInter fun x ↦ ?_; rw [minimalInvariantSet_def]
    refine (TopologicalSpace.isClosed_seqSetLiminf _).closure_subset_iff.mpr fun y hy ↦ ?_
    obtain ⟨u, j, hy_lim⟩ := mem_minimalInvariantPre_iff.mp hy
    obtain ⟨α, M, hα₀, hα₁, _, hdist, hf0⟩ := exists_rifs_bounds h
    let Rrad : ℝ := max (M / (1 - α)) (dist x 0)
    have horbit_bdd : ∀ m : ℕ, dist ((f (j 0))^[m] x) 0 ≤ Rrad := fun m ↦ by
      induction m with | zero => exact le_max_right _ _ | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact dist_contraction_le_of_le hα₀ hα₁ (hdist (j 0)) (hf0 (j 0)) (le_max_left _ _) ih
    have hpow : Tendsto (fun t : ℕ ↦ α ^ (t + 1) * Rrad) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_apply, zero_mul] using h0.mul_const Rrad
    rw [TopologicalSpace.mem_seqSetLiminf_iff]; intro U hU
    obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨t₀, ht₀₁, ht₀₂⟩ := ((hy_lim.eventually (Metric.ball_mem_nhds y (half_pos hεpos))).and
      (hpow.eventually (Iio_mem_nhds (half_pos hεpos)))).exists
    refine eventually_atTop.mpr ⟨rifsStepCount u t₀, fun N hN ↦ ?_⟩
    let k : ℕ := N - rifsStepCount u t₀
    have hk_mem : (f (j 0))^[k] x ∈ (Dynamics.setHutchinsonOp (Sum.elim R f))^[k] {x} := by
      induction k with | zero => simp | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact Dynamics.image_subset_setHutchinsonOp (Sum.elim R f) _ (Sum.inr (j 0))
          (mem_image_of_mem (f (j 0)) ih)
    have hwN_mem : rifsPrefix R f u j t₀ ((f (j 0))^[k] x) ∈
        (Dynamics.setHutchinsonOp (Sum.elim R f))^[N] {x} :=
      (Nat.sub_add_cancel hN) ▸ rifsPrefix_mem_iterate u j t₀ {x} k hk_mem
    have hwN_dist : dist (rifsPrefix R f u j t₀ ((f (j 0))^[k] x)) y < ε := calc
      dist (rifsPrefix R f u j t₀ ((f (j 0))^[k] x)) y
          ≤ dist (rifsPrefix R f u j t₀ ((f (j 0))^[k] x)) (rifsPrefix R f u j t₀ 0) +
            dist (rifsPrefix R f u j t₀ 0) y := dist_triangle _ _ _
      _ ≤ α ^ (t₀ + 1) * dist ((f (j 0))^[k] x) 0 + dist (rifsPrefix R f u j t₀ 0) y := by
        gcongr; exact rifsPrefix_dist_le h hα₀ hdist u j t₀ ((f (j 0))^[k] x) 0
      _ ≤ α ^ (t₀ + 1) * Rrad + dist (rifsPrefix R f u j t₀ 0) y := by gcongr; exact horbit_bdd k
      _ < ε / 2 + ε / 2 := add_lt_add ht₀₂ ht₀₁
      _ = ε := add_halves ε
    exact ⟨_, hball (Metric.mem_ball.mpr hwN_dist), hwN_mem⟩

/-- For any R-IFS $(R, f)$ and any nonempty subset $S \subseteq \mathrm{minimalInvariantSet}(R, f)$,
the Hutchinson iterates of $S$ converge in the sense of Kuratowski limits to the minimal invariant
set. -/
theorem hasKuratowskiLimit_minimalInvariantSet (h : IsRIFS R f)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSne : S.Nonempty) (hS : S ⊆ minimalInvariantSet R f) :
    HasKuratowskiLimit
      (fun n ↦ (Dynamics.setHutchinsonOp (Sum.elim R f))^[n] S) (minimalInvariantSet R f) :=
  hasKuratowskiLimit_iterate_of_isSemiattractor h.continuous_elim
    (isSemiattractor_minimalInvariantSet h) hSne hS

end Remark1

section Theorem4

/-- If the monoid `Papers.arxiv_2305_03426.isometryWordRange R` generated by zero-fixing
isometries
$R : \iota_R \to \mathbb{R}^d \to \mathbb{R}^d$ is finite, then it is the image of a finite
subgroup $G \le \mathrm{zeroFixingIsometryGroup}(d)$. -/
theorem exists_subgroup_of_finite_isometryWordRange {d : ℕ} {ιR : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hR : ∀ i : ιR, Isometry (R i) ∧ R i 0 = 0) (hfin : (isometryWordRange R).Finite) :
    ∃ G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)),
      Finite G ∧ G ≤ zeroFixingIsometryGroup d ∧
        ((fun T : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) ↦
            (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) '' (G : Set _)) =
          isometryWordRange R := by
  let M_set : Set (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) :=
    {T | (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∈ isometryWordRange R}
  have hM_fin : M_set.Finite := hfin.preimage DFunLike.coe_injective.injOn
  have hM_one : (1 : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) ∈ M_set :=
    id_mem_isometryWordRange R
  have hM_mul : ∀ {T₁ T₂}, T₁ ∈ M_set → T₂ ∈ M_set → T₁ * T₂ ∈ M_set := fun {T₁ T₂} h₁ h₂ ↦ by
    change ((T₁ * T₂ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∈ isometryWordRange R
    rw [IsometryEquiv.coe_mul]; exact comp_mem_isometryWordRange h₁ h₂
  have hM_pow : ∀ {T} (_ : T ∈ M_set) (n : ℕ), T ^ n ∈ M_set := fun hT n ↦ by
    induction n with | zero => simpa only [pow_zero] using hM_one | succ n ih =>
      rw [pow_succ]; exact hM_mul ih hT
  have hM_inv : ∀ {T}, T ∈ M_set → T⁻¹ ∈ M_set := fun {T} hT ↦ by
    obtain ⟨a, b, hab, heq⟩ := hM_fin.exists_lt_map_eq_of_forall_mem (fun n ↦ hM_pow hT n)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    have hpow_one : T ^ (k + 1) = 1 :=
      mul_left_cancel (a := T ^ a) (by rw [← pow_add, ← hk, mul_one]; exact heq.symm)
    rw [inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hpow_one)]; exact hM_pow hT k
  refine ⟨⟨⟨⟨M_set, hM_mul⟩, hM_one⟩, hM_inv⟩, hM_fin.to_subtype, fun T hT ↦ ?_,
    Subset.antisymm (by rintro _ ⟨_, hT, rfl⟩; exact hT) fun g hg ↦ ?_⟩
  · obtain ⟨u, hu⟩ := mem_isometryWordRange_iff.mp hT
    rw [mem_zeroFixingIsometryGroup_iff, ← hu]; exact isometryWordEval_zero (fun i ↦ (hR i).2) u
  · obtain ⟨u, rfl⟩ := mem_isometryWordRange_iff.mp hg
    have hisom := isometry_isometryWordEval (fun i ↦ (hR i).1) u
    have hbij := bijective_of_isometry_zero_eq_zero hisom
      (isometryWordEval_zero (fun i ↦ (hR i).2) u)
    refine ⟨{ toEquiv := Equiv.ofBijective _ hbij, isometry_toFun := hisom }, ?_, rfl⟩
    change isometryWordEval R u ∈ isometryWordRange R; exact ⟨u, rfl⟩

variable {d : ℕ} {ιR ιF : Type*}
  {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private lemma isContractionIFS_comp_of_range_subset {ιG : Type*} (h : IsRIFS R f)
    [Finite ιG] [Nonempty ιG] (g : ιG → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg : Set.range g ⊆ isometryWordRange R) :
    IsContractionIFS (fun p : ιG × ιF ↦ g p.1 ∘ f p.2) := by
  have hfinF : Finite ιF := h.finite_contraction; have hneF : Nonempty ιF := h.nonempty_contraction
  refine ⟨inferInstance, inferInstance, fun p ↦ ?_⟩
  obtain ⟨u, hu⟩ := mem_isometryWordRange_iff.mp (hg (mem_range_self p.1))
  exact isBanachContraction_of_isometry_comp (hu ▸ isometry_isometryWordEval h.isometry u)
    (h.isBanachContraction p.2)

/-- If `Papers.arxiv_2305_03426.isometryWordRange R` is finite for an R-IFS $(R, f)$, the composed
family
`fun p : isometryWordRange R × ιF ↦ p.1.1 ∘ f p.2` forms a contraction IFS. -/
theorem isContractionIFS_isometryWordRange_comp (h : IsRIFS R f)
    (hfin : (isometryWordRange R).Finite) :
    IsContractionIFS (fun p : isometryWordRange R × ιF ↦ p.1.1 ∘ f p.2) := by
  have hfinG : Finite (isometryWordRange R) := hfin.to_subtype
  have hneG : Nonempty (isometryWordRange R) := ⟨⟨id, id_mem_isometryWordRange R⟩⟩
  exact isContractionIFS_comp_of_range_subset h Subtype.val Subtype.range_coe.subset

/-- For any finite nonempty parametrization `g : ιG → ℝ^d → ℝ^d` of the isometry-word range of
an R-IFS `(R, f)`, the composed family `fun p : ιG × ιF ↦ g p.1 ∘ f p.2` is a contraction IFS
whose Hutchinson attractor equals `Papers.arxiv_2305_03426.minimalInvariantSet R f`. -/
theorem isHutchinsonAttractor_minimalInvariantSet_of_range_eq {ιG : Type*}
    (h : IsRIFS R f) [Finite ιG] [Nonempty ιG]
    (g : ιG → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg : Set.range g = isometryWordRange R) :
    IsContractionIFS (fun p : ιG × ιF ↦ g p.1 ∘ f p.2) ∧
      IsHutchinsonAttractor (fun p : ιG × ιF ↦ g p.1 ∘ f p.2) (minimalInvariantSet R f) := by
  let w : ιG × ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun p ↦ g p.1 ∘ f p.2
  have hw_ifs : IsContractionIFS w := isContractionIFS_comp_of_range_subset h g hg.subset
  refine ⟨hw_ifs, ?_⟩
  have hX₀_inv := isInvariantSet_minimalInvariantSet h
  have hX₀_cpt := isCompact_minimalInvariantSet h
  have hw_inv : IsInvariantSet w (minimalInvariantSet R f) := by
    refine ⟨hX₀_inv.nonempty, hX₀_inv.isClosed, Subset.antisymm ?_ ?_⟩
    · refine Dynamics.setHutchinsonOp_subset_of_mapsTo fun ⟨a, j⟩ x hx ↦ ?_
      obtain ⟨u, hu⟩ := mem_isometryWordRange_iff.mp (hg ▸ mem_range_self a)
      change (g a ∘ f j) x ∈ minimalInvariantSet R f; rw [Function.comp_apply, ← hu]
      exact mapsTo_isometryWordEval (fun i ↦ mapsTo_of_isInvariantSet hX₀_inv (Sum.inl i)) u
        (mapsTo_of_isInvariantSet hX₀_inv (Sum.inr j) hx)
    · have hfinF : Finite ιF := h.finite_contraction
      have hcl := isClosed_setHutchinsonOp_of_isCompact hw_ifs.continuous hX₀_cpt
      rw [minimalInvariantSet_def]
      refine hcl.closure_subset_iff.mpr fun y hy ↦ ?_
      obtain ⟨u₀, j₀, z, hz_pre, hyz⟩ := mem_minimalInvariantPre_exists_shift h hy
      have hmem_range : isometryWordEval R u₀ ∈ Set.range g := hg.symm ▸ ⟨u₀, rfl⟩
      obtain ⟨a, ha⟩ := mem_range.mp hmem_range
      have hzw : y = w (a, j₀) z := by rw [hyz, ← ha]; rfl
      rw [hzw]; exact Dynamics.image_subset_setHutchinsonOp w _ (a, j₀)
        (mem_image_of_mem (w (a, j₀)) (subset_closure hz_pre))
  exact isHutchinsonAttractor_of_isInvariantSet_of_isBounded hw_ifs hw_inv hX₀_cpt.isBounded

/-- If `Papers.arxiv_2305_03426.isometryWordRange R` is finite for an R-IFS $(R, f)$, then
`Papers.arxiv_2305_03426.minimalInvariantSet R f` is the Hutchinson attractor of the contraction
IFS
`fun p : isometryWordRange R × ιF ↦ p.1.1 ∘ f p.2`. -/
theorem isHutchinsonAttractor_minimalInvariantSet_of_finite_isometryWordRange (h : IsRIFS R f)
    (hfin : (isometryWordRange R).Finite) :
    IsHutchinsonAttractor (fun p : isometryWordRange R × ιF ↦ p.1.1 ∘ f p.2)
      (minimalInvariantSet R f) := by
  have hfinG : Finite (isometryWordRange R) := hfin.to_subtype
  have hneG : Nonempty (isometryWordRange R) := ⟨⟨id, id_mem_isometryWordRange R⟩⟩
  exact (isHutchinsonAttractor_minimalInvariantSet_of_range_eq h Subtype.val Subtype.range_coe).2

end Theorem4

section Remark2

/-- Adjoining the identity map on $\mathbb{R}^d$ ($d > 0$) to a contraction IFS $f$ yields an
R-IFS. -/
theorem isRIFS_adjoin_id {d : ℕ} {ιF : Type*}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hf : IsContractionIFS f) :
    IsRIFS (fun _ : Unit ↦ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) f :=
  ⟨hd, inferInstance, inferInstance, hf.finite, hf.nonempty,
    fun _ ↦ ⟨isometry_id, rfl⟩, hf.isBanachContraction⟩

/-- The minimal invariant set of the R-IFS obtained by adjoining the identity map to a contraction
IFS $f$ coincides with the Hutchinson attractor of $f$. -/
theorem minimalInvariantSet_adjoin_id_eq_attractor {d : ℕ} {ιF : Type*}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hf : IsContractionIFS f) (hA : IsHutchinsonAttractor f A) :
    minimalInvariantSet
      (fun _ : Unit ↦ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) f = A := by
  let R_id : Unit → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ ↦ id
  have hR : IsRIFS R_id f := isRIFS_adjoin_id hd hf
  have hA_inv : IsInvariantSet f A := isInvariantSet_of_isHutchinsonAttractor hf hA
  have hA_Rinv : IsInvariantSet (Sum.elim R_id f) A := ⟨hA_inv.nonempty, hA_inv.isClosed, by
    rw [Dynamics.setHutchinsonOp_apply, iUnion_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, R_id, iUnion_const]
    rw [Set.image_id, ← Dynamics.setHutchinsonOp_apply, hA_inv.setHutchinsonOp_eq, union_self]⟩
  have hX₀_inv := isInvariantSet_minimalInvariantSet hR
  obtain ⟨x₀, hx₀⟩ := hX₀_inv.nonempty
  have hiter := iterate_setHutchinsonOp_subset (w := f) (singleton_subset_iff.mpr hx₀)
    (Dynamics.setHutchinsonOp_subset_of_mapsTo fun j ↦ mapsTo_of_isInvariantSet hX₀_inv (Sum.inr j))
  have htend := hA.tendsto_hausdorffEDist (singleton_nonempty x₀) isClosed_singleton
    Bornology.isBounded_singleton
  refine Subset.antisymm
    ((isMinimalInvariantSet_minimalInvariantSet hR).subset_of_isInvariantSet hA_Rinv)
    fun a ha ↦ ?_
  rw [Metric.mem_iff_infEDist_zero_of_closed hX₀_inv.isClosed]
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := atTop)) htend
    fun n ↦ ?_) zero_le
  rw [Metric.hausdorffEDist_comm]
  exact (Metric.infEDist_anti (hiter n)).trans (Metric.infEDist_le_hausdorffEDist_of_mem ha)

end Remark2

end Papers.arxiv_2305_03426
