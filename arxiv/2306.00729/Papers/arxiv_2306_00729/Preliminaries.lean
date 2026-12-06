module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir and Sergei Silvestrov,
   "Generalized Iterated Function System and Common Attractors of Generalized Hutchinson Operators
   in Dislocated Metric Spaces", arXiv:2306.00729 (v1), https://arxiv.org/abs/2306.00729.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Hutchinson
public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Hyperspace
public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Topology

import Mathlib.Tactic

/-!
# Preliminaries on Dislocated Metric Spaces and Dislocated Hausdorff Hyperspaces

Formalization of Section 1 ("Introduction and preliminaries") of Talat Nazir and Sergei Silvestrov,
*Generalized Iterated Function System and Common Attractors of Generalized Hutchinson Operators in
Dislocated Metric Spaces* (`main.tex`, lines 107–521,
`arXiv:2306.00729v1`), built on `PaperLib.Topology.DislocatedMetricSpace` alongside the literal
open-ball topology (`paperTopology`) and closure operator (`paperClosure`).

## Main declarations

- **Paper balls, topology, closure, sequential compactness, and continuity**:
  `Papers.arxiv_2306_00729.paperOpenBall`, `Papers.arxiv_2306_00729.paperTopology`,
  `Papers.arxiv_2306_00729.paperClosure`, `Papers.arxiv_2306_00729.IsPaperClosed`,
  `Papers.arxiv_2306_00729.IsPaperCompact`, `Papers.arxiv_2306_00729.IsPaperSeqCompact`,
  `Papers.arxiv_2306_00729.IsPaperSeqContinuous`,
  `Papers.arxiv_2306_00729.isPaperClosed_iff_isClosed_paperTopology`,
  `Papers.arxiv_2306_00729.paperTopology_dist_eq`,
  `Papers.arxiv_2306_00729.isPaperClosed_dist_iff`,
  `Papers.arxiv_2306_00729.isPaperCompact_dist_iff`,
  `Papers.arxiv_2306_00729.isPaperSeqCompact_dist_iff`,
  `Papers.arxiv_2306_00729.isPaperSeqContinuous_dist_iff`,
  `Papers.arxiv_2306_00729.IsDislocatedMetric.tendsto_paperTopology_of_convergesToSelf`,
  `Papers.arxiv_2306_00729.isSelfComplete_exists_tendsto_paperTopology`,
  `Papers.arxiv_2306_00729.IsDislocatedMetric.isBoundedSet_iff_bddAbove`.
- **Examples 1.2 and 1.3**: `Papers.arxiv_2306_00729.example12Dist`,
  `Papers.arxiv_2306_00729.example12SetDist`,
  `Papers.arxiv_2306_00729.isDislocatedMetric_example12Dist`,
  `Papers.arxiv_2306_00729.not_isMetric_example12Dist`,
  `Papers.arxiv_2306_00729.not_isPartialMetric_example12Dist`,
  `Papers.arxiv_2306_00729.isDislocatedMetric_example12SetDist`,
  `Papers.arxiv_2306_00729.not_isMetric_example12SetDist`,
  `Papers.arxiv_2306_00729.not_isPartialMetric_example12SetDist`,
  `Papers.arxiv_2306_00729.example13_one_zero_isMetric`,
  `Papers.arxiv_2306_00729.example13_zero_one_isPartialMetric`,
  `Papers.arxiv_2306_00729.example13_two_four_isDislocatedMetric`,
  `Papers.arxiv_2306_00729.example13_two_four_not_metric`,
  `Papers.arxiv_2306_00729.erratum1_example13_two_four_isPartialMetric`,
  `Papers.arxiv_2306_00729.erratum1_example13_zero_zero_not_dislocated`.
- **Limits, compactness, and continuity**: `Papers.arxiv_2306_00729.twoPtSkewDist`,
  `Papers.arxiv_2306_00729.isDislocatedMetric_twoPtSkewDist`,
  `Papers.arxiv_2306_00729.isSelfComplete_twoPtSkewDist`,
  `Papers.arxiv_2306_00729.erratum2_paperSeqConv_not_unique`,
  `Papers.arxiv_2306_00729.erratum3_thm19_compact_not_closed`,
  `Papers.arxiv_2306_00729.expSkewDist`,
  `Papers.arxiv_2306_00729.isDislocatedMetric_expSkewDist`,
  `Papers.arxiv_2306_00729.isSelfComplete_expSkewDist`,
  `Papers.arxiv_2306_00729.erratum3_thm19_paperCompact_not_bounded`,
  `Papers.arxiv_2306_00729.not_isBoundedSet_of_isPaperCompact`,
  `Papers.arxiv_2306_00729.thm19_isBoundedSet_of_isPaperCompact_of_isOpen_balls`,
  `Papers.arxiv_2306_00729.thm19_isClosedSet_of_isCompactSet`,
  `Papers.arxiv_2306_00729.thm19_isBoundedSet_of_isCompactSet`,
  `Papers.arxiv_2306_00729.chainIndiscreteDist`,
  `Papers.arxiv_2306_00729.isDislocatedMetric_chainIndiscreteDist`,
  `Papers.arxiv_2306_00729.isSelfComplete_chainIndiscreteDist`,
  `Papers.arxiv_2306_00729.erratum4_thm111_compact_not_seqCompact`,
  `Papers.arxiv_2306_00729.thm111_isCompactSet_iff_isSeqCompactSet`,
  `Papers.arxiv_2306_00729.thm112_isCompactSet_image`,
  `Papers.arxiv_2306_00729.thm112_isCompactSet_image_of_isSeqContinuous`,
  `Papers.arxiv_2306_00729.thm112_isPaperCompact_image`,
  `Papers.arxiv_2306_00729.thm112_isPaperSeqCompact_image_of_isPaperSeqContinuous`.
- **Hausdorff hyperspace, Lemma 1.15, and Theorem 1.17**:
  `Papers.arxiv_2306_00729.erratum5_thm114_H1_counterexample`,
  `Papers.arxiv_2306_00729.thm114_H1_self_eq`, `Papers.arxiv_2306_00729.thm114_H2_symm`,
  `Papers.arxiv_2306_00729.thm114_H3_eq_of_zero`, `Papers.arxiv_2306_00729.thm114_H4_triangle`,
  `Papers.arxiv_2306_00729.thm114_isDislocatedMetric`,
  `Papers.arxiv_2306_00729.thm114_isDislocatedMetric_compactSubsets`,
  `Papers.arxiv_2306_00729.thm114_isZeroComplete_compactSubsets`,
  `Papers.arxiv_2306_00729.thm114_isZeroComplete_compactSubsets_of_isSelfComplete`,
  `Papers.arxiv_2306_00729.thm114_isSelfComplete_compactSubsets_of_self_eq_zero`,
  `Papers.arxiv_2306_00729.dyadicOptionDist`,
  `Papers.arxiv_2306_00729.isDislocatedMetric_dyadicOptionDist`,
  `Papers.arxiv_2306_00729.isSelfComplete_dyadicOptionDist`,
  `Papers.arxiv_2306_00729.thm114_isSelfComplete_compactSubsets_counterexample`,
  `Papers.arxiv_2306_00729.erratum5_thm114_paperCompact_unbounded`,
  `Papers.arxiv_2306_00729.lem115_i_sigmaDist_mono_right`,
  `Papers.arxiv_2306_00729.lem115_ii_sigmaDist_union_left`,
  `Papers.arxiv_2306_00729.lem115_iii_hausdorffDist_union_le`,
  `Papers.arxiv_2306_00729.thm117_1_maps_compactSubsets`,
  `Papers.arxiv_2306_00729.thm117_1_maps_compactSubsets_of_isGenContractionPair`,
  `Papers.arxiv_2306_00729.thm117_2_hausdorffDist_image_le`,
  `Papers.arxiv_2306_00729.thm117_2_isGenContractionPair_compactSubsets`,
  `Papers.arxiv_2306_00729.thm117_2_isGenContractionPair_compactSubsets_auto`.

## Source correspondence

Section 1 of `main.tex` (`arXiv:2306.00729v1`, lines 107–521):
Definitions 1.1 (`IsDislocatedMetric`), 1.4 (`paperOpenBall`, `paperTopology`, `ConvergesToSelf`),
1.5 (`IsLimitCauchySeq`, `IsSelfComplete`, `IsZeroComplete`,
`isSelfComplete_exists_tendsto_paperTopology`), 1.6 (`IsPaperSeqContinuous`, `IsSeqContinuous`,
`IsBoundedSet`), 1.7–1.8 (`paperClosure`, `IsPaperClosed`, `IsPaperCompact`), 1.10
(`IsPaperSeqCompact`, `IsSeqCompactSet`), 1.13 (`ClosedBoundedSubsets`, `CompactSubsets`,
`ptSetDist`, `sigmaDist`, `hausdorffDist`), and 1.16 (`IsGenContractionPair`); Examples 1.2–1.3;
Theorems 1.9 (`thm19_isClosedSet_of_isCompactSet`, `thm19_isBoundedSet_of_isCompactSet`,
`erratum3_thm19_compact_not_closed`, `erratum3_thm19_paperCompact_not_bounded`,
`not_isBoundedSet_of_isPaperCompact`, `thm19_isBoundedSet_of_isPaperCompact_of_isOpen_balls`),
1.11 (`thm111_isCompactSet_iff_isSeqCompactSet`, `erratum4_thm111_compact_not_seqCompact`), 1.12
(`thm112_isCompactSet_image`, `thm112_isCompactSet_image_of_isSeqContinuous`,
`thm112_isPaperCompact_image`, `thm112_isPaperSeqCompact_image_of_isPaperSeqContinuous`), 1.14,
1.17; and Lemma 1.15.

## Formalization notes

Five Section 1 statement discrepancies (`erratum1_example13_two_four_isPartialMetric`,
`erratum1_example13_zero_zero_not_dislocated`, `erratum2_paperSeqConv_not_unique`,
`erratum3_thm19_compact_not_closed`, `erratum3_thm19_paperCompact_not_bounded`,
`not_isBoundedSet_of_isPaperCompact`, `erratum4_thm111_compact_not_seqCompact`,
`erratum5_thm114_H1_counterexample`, `erratum5_thm114_paperCompact_unbounded`, and
`thm114_isSelfComplete_compactSubsets_counterexample`, paired with the sharp positive transfers
`thm114_isZeroComplete_compactSubsets`, `thm114_isZeroComplete_compactSubsets_of_isSelfComplete`,
and `thm114_isSelfComplete_compactSubsets_of_self_eq_zero`).
-/

public section

namespace Papers.arxiv_2306_00729

open Filter Set PaperLib.DislocatedMetric
open scoped Topology NNReal

/-! ### Paper Balls, Topology, Closure, Compactness, and Boundedness -/

section PaperTopologyDefs

variable {X : Type*}

/-- The paper's open ball $B_\varepsilon(x) = \{y \in X \mid |\delta(x, y) - \delta(x, x)| <
\varepsilon\}$. -/
def paperOpenBall (δ : X → X → ℝ) (x : X) (ε : ℝ) : Set X := {y | |δ x y - δ x x| < ε}

lemma paperOpenBall_def (δ : X → X → ℝ) (x : X) (ε : ℝ) :
    paperOpenBall δ x ε = {y | |δ x y - δ x x| < ε} := by
  unfold paperOpenBall; rfl

@[simp, grind =] lemma mem_paperOpenBall_iff {δ : X → X → ℝ} {x y : X} {ε : ℝ} :
    y ∈ paperOpenBall δ x ε ↔ |δ x y - δ x x| < ε := Iff.rfl

/-- Every center lies in its positive-radius `paperOpenBall`. -/
theorem paperOpenBall_mem_self (δ : X → X → ℝ) (x : X) {ε : ℝ} (hε : 0 < ε) :
    x ∈ paperOpenBall δ x ε := by simpa [mem_paperOpenBall_iff] using hε

lemma paperOpenBall_subset_paperOpenBall {δ : X → X → ℝ} {x : X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    paperOpenBall δ x ε₁ ⊆ paperOpenBall δ x ε₂ := fun _ hy ↦ lt_of_lt_of_le hy hε

/-- On a metric space, `paperOpenBall dist x ε` coincides with `Metric.ball x ε`. -/
theorem paperOpenBall_dist_eq [MetricSpace X] (x : X) (ε : ℝ) :
    paperOpenBall (dist : X → X → ℝ) x ε = Metric.ball x ε := by
  ext y; rw [mem_paperOpenBall_iff, Metric.mem_ball, dist_self, sub_zero,
    abs_of_nonneg dist_nonneg, dist_comm]

/-- The paper's topology $\tau_\delta$: $U \subseteq X$ is open if every $u \in U$ admits
$\varepsilon > 0$ with $B_\varepsilon(u) \subseteq U$. -/
@[instance_reducible]
def paperTopology (δ : X → X → ℝ) : TopologicalSpace X where
  IsOpen U := ∀ u ∈ U, ∃ ε > 0, paperOpenBall δ u ε ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨1, zero_lt_one, subset_univ _⟩
  isOpen_inter _ _ hU hV u hu :=
    let ⟨ε₁, hε₁, hs₁⟩ := hU u hu.1; let ⟨ε₂, hε₂, hs₂⟩ := hV u hu.2
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, subset_inter
      ((paperOpenBall_subset_paperOpenBall (min_le_left _ _)).trans hs₁)
      ((paperOpenBall_subset_paperOpenBall (min_le_right _ _)).trans hs₂)⟩
  isOpen_sUnion _ hS u h :=
    let ⟨U, hUS, huU⟩ := h; let ⟨ε, hε, hsub⟩ := hS U hUS u huU
    ⟨ε, hε, hsub.trans (subset_sUnion_of_mem hUS)⟩

lemma isOpen_paperTopology_iff {δ : X → X → ℝ} {U : Set X} :
    @IsOpen X (paperTopology δ) U ↔ ∀ u ∈ U, ∃ ε > 0, paperOpenBall δ u ε ⊆ U := Iff.rfl

/-- On a metric space, `paperTopology dist` coincides with the metric topology. -/
theorem paperTopology_dist_eq [MetricSpace X] :
    paperTopology (dist : X → X → ℝ) = (inferInstance : TopologicalSpace X) := by
  ext U; rw [isOpen_paperTopology_iff, Metric.isOpen_iff]
  exact forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ by
    rw [paperOpenBall_dist_eq]

/-- Self-convergence `ConvergesToSelf δ x l` implies convergence in `paperTopology δ` whenever
$\delta$ is a dislocated metric. -/
theorem IsDislocatedMetric.tendsto_paperTopology_of_convergesToSelf {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {x : ℕ → X} {l : X} (hx : ConvergesToSelf δ x l) :
    @Tendsto ℕ X x atTop (@nhds X (paperTopology δ) l) := by
  let _ : TopologicalSpace X := paperTopology δ
  rw [tendsto_nhds]; intro U hU hlU
  rcases isOpen_paperTopology_iff.mp hU l hlU with ⟨ε, hε, hsub⟩
  rw [convergesToSelf_iff, Metric.tendsto_atTop] at hx; rcases hx ε hε with ⟨N, hN⟩
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ hsub ?_⟩
  rw [mem_paperOpenBall_iff, hd.symm l (x n)]; simpa [Real.dist_eq] using hN n hn

/-- In a self-complete dislocated metric space, every limit-Cauchy sequence self-converges to some
point $l \in X$ and converges to $l$ in `paperTopology δ`. -/
theorem isSelfComplete_exists_tendsto_paperTopology {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (hcomp : IsSelfComplete δ) {x : ℕ → X} (hx : IsLimitCauchySeq δ x) :
    ∃ l : X, @Tendsto ℕ X x atTop (@nhds X (paperTopology δ) l) ∧ ConvergesToSelf δ x l := by
  rcases hcomp.exists_convergesToSelf hx with ⟨l, hl⟩
  exact ⟨l, Papers.arxiv_2306_00729.IsDislocatedMetric.tendsto_paperTopology_of_convergesToSelf
    hd hl, hl⟩

/-- The paper's closure operator $\overline{C} = \{c \in X \mid \forall \varepsilon > 0,\;
B_\varepsilon(c) \cap C \neq \emptyset\}$. -/
def paperClosure (δ : X → X → ℝ) (C : Set X) : Set X :=
  {c | ∀ ε > 0, (paperOpenBall δ c ε ∩ C).Nonempty}

lemma paperClosure_def (δ : X → X → ℝ) (C : Set X) :
    paperClosure δ C = {c | ∀ ε > 0, (paperOpenBall δ c ε ∩ C).Nonempty} := by
  unfold paperClosure; rfl

@[simp, grind =] lemma mem_paperClosure_iff {δ : X → X → ℝ} {C : Set X} {c : X} :
    c ∈ paperClosure δ C ↔ ∀ ε > 0, (paperOpenBall δ c ε ∩ C).Nonempty := Iff.rfl

/-- Every set is contained in its `paperClosure`. -/
theorem subset_paperClosure (δ : X → X → ℝ) (C : Set X) : C ⊆ paperClosure δ C :=
  fun c hc _ hε ↦ ⟨c, paperOpenBall_mem_self δ c hε, hc⟩

/-- On a metric space, `paperClosure dist C` coincides with `closure C`. -/
theorem paperClosure_dist_eq [MetricSpace X] (C : Set X) :
    paperClosure (dist : X → X → ℝ) C = closure C := by
  ext c; rw [mem_paperClosure_iff, Metric.mem_closure_iff]; refine forall₂_congr fun ε _ ↦ ?_
  rw [paperOpenBall_dist_eq, inter_nonempty_iff_exists_right]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦ by rw [Metric.mem_ball, dist_comm]

/-- A subset $C \subseteq X$ is closed under the paper's closure operator if
`paperClosure δ C = C`. -/
def IsPaperClosed (δ : X → X → ℝ) (C : Set X) : Prop := paperClosure δ C = C

lemma isPaperClosed_def (δ : X → X → ℝ) (C : Set X) :
    IsPaperClosed δ C = (paperClosure δ C = C) := by
  unfold IsPaperClosed; rfl

@[grind =] lemma isPaperClosed_iff {δ : X → X → ℝ} {C : Set X} :
    IsPaperClosed δ C ↔ paperClosure δ C = C := Iff.rfl

/-- Inclusion characterization of `IsPaperClosed`. -/
theorem isPaperClosed_iff_subset {δ : X → X → ℝ} {C : Set X} :
    IsPaperClosed δ C ↔ paperClosure δ C ⊆ C :=
  ⟨fun h ↦ h.le, fun h ↦ Subset.antisymm h (subset_paperClosure δ C)⟩

/-- A subset is closed under `paperClosure` if and only if it is closed in `paperTopology`. -/
theorem isPaperClosed_iff_isClosed_paperTopology {δ : X → X → ℝ} {C : Set X} :
    IsPaperClosed δ C ↔ @IsClosed X (paperTopology δ) C := by
  let _ : TopologicalSpace X := paperTopology δ
  rw [isPaperClosed_iff_subset, ← isOpen_compl_iff, isOpen_paperTopology_iff]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · have hnot : c ∉ paperClosure δ C := fun hmem ↦ hc (h hmem)
    rw [mem_paperClosure_iff] at hnot; push Not at hnot; rcases hnot with ⟨ε, hε, hemp⟩
    exact ⟨ε, hε, fun y hy hyC ↦ by have hm : y ∈ paperOpenBall δ c ε ∩ C := ⟨hy, hyC⟩; simp_all⟩
  · by_contra hcC; rcases h c hcC with ⟨ε, hε, hsub⟩
    rcases mem_paperClosure_iff.mp hc ε hε with ⟨y, hyb, hyC⟩; exact hsub hyb hyC

/-- On a metric space, `IsPaperClosed dist C` agrees with `IsClosed C`. -/
theorem isPaperClosed_dist_iff [MetricSpace X] {C : Set X} :
    IsPaperClosed (dist : X → X → ℝ) C ↔ IsClosed C := by
  rw [isPaperClosed_iff, paperClosure_dist_eq, closure_eq_iff_isClosed]

/-- Compactness of a subset $K \subseteq X$ in `paperTopology δ`. -/
def IsPaperCompact (δ : X → X → ℝ) (K : Set X) : Prop := @IsCompact X (paperTopology δ) K

lemma isPaperCompact_def (δ : X → X → ℝ) (K : Set X) :
    IsPaperCompact δ K = @IsCompact X (paperTopology δ) K := by
  unfold IsPaperCompact; rfl

@[grind =] lemma isPaperCompact_iff {δ : X → X → ℝ} {K : Set X} :
    IsPaperCompact δ K ↔ @IsCompact X (paperTopology δ) K := Iff.rfl

/-- Every singleton is compact in `paperTopology δ`. -/
theorem isPaperCompact_singleton (δ : X → X → ℝ) (x : X) : IsPaperCompact δ ({x} : Set X) :=
  @isCompact_singleton X (paperTopology δ) x

/-- On a metric space, `IsPaperCompact dist K` agrees with `IsCompact K`. -/
theorem isPaperCompact_dist_iff [MetricSpace X] {K : Set X} :
    IsPaperCompact (dist : X → X → ℝ) K ↔ IsCompact K := by
  rw [isPaperCompact_iff, paperTopology_dist_eq]

private lemma convergesToSelf_dist_iff [MetricSpace X] (u : ℕ → X) (a : X) :
    ConvergesToSelf (dist : X → X → ℝ) u a ↔ Tendsto u atTop (nhds a) := by
  rw [convergesToSelf_iff, dist_self, ← tendsto_iff_dist_tendsto_zero]

/-- Sequential compactness of $K \subseteq X$ with respect to self-convergence `ConvergesToSelf`. -/
def IsPaperSeqCompact (δ : X → X → ℝ) (K : Set X) : Prop :=
  ∀ ⦃x : ℕ → X⦄, (∀ n, x n ∈ K) →
    ∃ l ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesToSelf δ (x ∘ φ) l

lemma isPaperSeqCompact_def (δ : X → X → ℝ) (K : Set X) :
    IsPaperSeqCompact δ K = (∀ ⦃x : ℕ → X⦄, (∀ n, x n ∈ K) →
      ∃ l ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesToSelf δ (x ∘ φ) l) := by
  unfold IsPaperSeqCompact; rfl

@[grind =] lemma isPaperSeqCompact_iff {δ : X → X → ℝ} {K : Set X} :
    IsPaperSeqCompact δ K ↔ ∀ ⦃x : ℕ → X⦄, (∀ n, x n ∈ K) →
      ∃ l ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesToSelf δ (x ∘ φ) l := Iff.rfl

/-- On a metric space, `IsPaperSeqCompact dist K` agrees with `IsSeqCompact K`. -/
theorem isPaperSeqCompact_dist_iff [MetricSpace X] {K : Set X} :
    IsPaperSeqCompact (dist : X → X → ℝ) K ↔ IsSeqCompact K := by
  rw [isPaperSeqCompact_iff]
  exact ⟨fun h x hx ↦ let ⟨l, hlK, φ, hφ, hc⟩ := h hx
      ⟨l, hlK, φ, hφ, (convergesToSelf_dist_iff (x ∘ φ) l).mp hc⟩,
    fun h x hx ↦ let ⟨l, hlK, φ, hφ, hc⟩ := h hx
      ⟨l, hlK, φ, hφ, (convergesToSelf_dist_iff (x ∘ φ) l).mpr hc⟩⟩

/-- Sequential continuity of a mapping $f : X \to Y$ with respect to `ConvergesToSelf`. -/
def IsPaperSeqContinuous {Y : Type*} (δ₁ : X → X → ℝ) (δ₂ : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ (x : ℕ → X) (l : X), ConvergesToSelf δ₁ x l → ConvergesToSelf δ₂ (f ∘ x) (f l)

lemma isPaperSeqContinuous_def {Y : Type*} (δ₁ : X → X → ℝ) (δ₂ : Y → Y → ℝ) (f : X → Y) :
    IsPaperSeqContinuous δ₁ δ₂ f =
      (∀ (x : ℕ → X) (l : X), ConvergesToSelf δ₁ x l → ConvergesToSelf δ₂ (f ∘ x) (f l)) := by
  unfold IsPaperSeqContinuous; rfl

@[grind =] lemma isPaperSeqContinuous_iff {Y : Type*} {δ₁ : X → X → ℝ} {δ₂ : Y → Y → ℝ}
    {f : X → Y} :
    IsPaperSeqContinuous δ₁ δ₂ f ↔
      ∀ (x : ℕ → X) (l : X), ConvergesToSelf δ₁ x l → ConvergesToSelf δ₂ (f ∘ x) (f l) := Iff.rfl

/-- On metric spaces, `IsPaperSeqContinuous dist dist` coincides with `SeqContinuous`. -/
theorem isPaperSeqContinuous_dist_iff {Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} :
    IsPaperSeqContinuous (dist : X → X → ℝ) (dist : Y → Y → ℝ) f ↔ SeqContinuous f := by
  rw [isPaperSeqContinuous_iff]
  exact ⟨fun h x l hx ↦ (convergesToSelf_dist_iff (f ∘ x) (f l)).mp
      (h x l ((convergesToSelf_dist_iff x l).mpr hx)),
    fun h x l hx ↦ (convergesToSelf_dist_iff (f ∘ x) (f l)).mpr
      (h ((convergesToSelf_dist_iff x l).mp hx))⟩

/-- In a dislocated metric space, a subset $Y \subseteq X$ is $\delta$-bounded if and only if
the set $\{\delta(x, y) \mid x, y \in Y\}$ is bounded above in $\mathbb{R}$. -/
theorem IsDislocatedMetric.isBoundedSet_iff_bddAbove {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {Y : Set X} :
    IsBoundedSet δ Y ↔ BddAbove {r : ℝ | ∃ x ∈ Y, ∃ y ∈ Y, δ x y = r} := by
  rw [isBoundedSet_iff]
  refine ⟨fun ⟨M, _, hM⟩ ↦ ⟨M, by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hM x hx y hy⟩,
    fun ⟨M, hM⟩ ↦ ?_⟩
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, le_rfl, fun _ hx ↦ False.elim hx⟩
  · exact ⟨M, (hd.nonneg y₀ y₀).trans (hM ⟨y₀, hy₀, y₀, hy₀, rfl⟩),
      fun x hx y hy ↦ hM ⟨x, hx, y, hy, rfl⟩⟩

end PaperTopologyDefs

private lemma not_exists_metricSpace_of_self_ne_zero {X : Type*} {δ : X → X → ℝ}
    (x : X) (hx : δ x x ≠ 0) : ¬ ∃ m : MetricSpace X, ∀ u v, m.dist u v = δ u v := by
  rintro ⟨m, hm⟩; exact hx ((hm x x).symm.trans (@dist_self X m.toPseudoMetricSpace x))

private lemma isDislocatedMetric_comp_injective {X Y : Type*} {δ : Y → Y → ℝ}
    (hd : IsDislocatedMetric δ) {f : X → Y} (hf : Function.Injective f) :
    IsDislocatedMetric (fun x₁ x₂ ↦ δ (f x₁) (f x₂)) :=
  ⟨fun x₁ x₂ ↦ hd.nonneg (f x₁) (f x₂), fun _ _ h ↦ hf (hd.eq_of_zero h),
    fun x₁ x₂ ↦ hd.symm (f x₁) (f x₂), fun x₁ x₂ x₃ ↦ hd.triangle (f x₁) (f x₂) (f x₃)⟩

/-! ### Example 1.2: Three-Point Non-Metric Non-Partial Dislocated Metric Space -/

section Example12

/-- Finite three-point dislocated distance table on `Fin 3`: $(0,0) \mapsto 0$, $(1,1) \mapsto 1$,
$(2,2) \mapsto 2/3$, $(0,1) \mapsto 9/10$, $(1,2) \mapsto 4/5$, $(0,2) \mapsto 7/10$. -/
noncomputable def example12Dist (i j : Fin 3) : ℝ :=
  if i = j then if i = 0 then 0 else if i = 1 then 1 else 2 / 3
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 9 / 10
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 4 / 5 else 7 / 10

lemma example12Dist_def (i j : Fin 3) :
    example12Dist i j =
      if i = j then if i = 0 then 0 else if i = 1 then 1 else 2 / 3
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 9 / 10
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 4 / 5 else 7 / 10 := by
  unfold example12Dist; rfl

/-- `example12Dist` is a dislocated metric on `Fin 3`. -/
theorem isDislocatedMetric_example12Dist : IsDislocatedMetric example12Dist := by
  rw [isDislocatedMetric_iff]
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [example12Dist_def]
  · fin_cases i <;> fin_cases j <;> first | rfl | norm_num [example12Dist_def] at hij
  · fin_cases i <;> fin_cases j <;> norm_num [example12Dist_def]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [example12Dist_def]

/-- `example12Dist` is not a metric on `Fin 3`, as $\delta(1, 1) = 1 \ne 0$. -/
theorem not_isMetric_example12Dist :
    example12Dist 1 1 ≠ 0 ∧
      ¬ ∃ m : MetricSpace (Fin 3), ∀ x y, m.dist x y = example12Dist x y := by
  have h11 : example12Dist 1 1 ≠ 0 := by norm_num [example12Dist_def]
  exact ⟨h11, not_exists_metricSpace_of_self_ne_zero 1 h11⟩

/-- `example12Dist` is not a partial metric on `Fin 3`, as $\delta(1, 1) = 1 > 9/10 =
\delta(0, 1)$. -/
theorem not_isPartialMetric_example12Dist : ¬ IsPartialMetric example12Dist := fun hp ↦ by
  have hle := hp.self_le 1 0; norm_num [example12Dist_def] at hle

/-- Index map sending three distinct real numbers $a, b, c \in \mathbb{R}$ to `0, 1, 2 : Fin 3`. -/
noncomputable def example12SetIndex (a b : ℝ) (r : ℝ) : Fin 3 := by
  classical exact if r = a then 0 else if r = b then 1 else 2

/-- Definitional unfolding of `Papers.arxiv_2306_00729.example12SetIndex`. -/
lemma example12SetIndex_def (a b : ℝ) (r : ℝ) :
    example12SetIndex a b r = by classical exact if r = a then 0 else if r = b then 1 else 2 := by
  unfold example12SetIndex; rfl

/-- Dislocated distance table lifted to $\{a, b, c\} \subseteq \mathbb{R}$. -/
noncomputable def example12SetDist (a b c : ℝ) (x y : {r : ℝ // r = a ∨ r = b ∨ r = c}) : ℝ :=
  example12Dist (example12SetIndex a b x.1) (example12SetIndex a b y.1)

lemma example12SetDist_def (a b c : ℝ) (x y : {r : ℝ // r = a ∨ r = b ∨ r = c}) :
    example12SetDist a b c x y =
      example12Dist (example12SetIndex a b x.1) (example12SetIndex a b y.1) := by
  unfold example12SetDist; rfl

private lemma example12SetIndex_injective {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (fun x : {r : ℝ // r = a ∨ r = b ∨ r = c} ↦ example12SetIndex a b x.1) := by
  classical
  rintro ⟨x, rfl | rfl | rfl⟩ ⟨y, rfl | rfl | rfl⟩ hxy <;>
    simp only [example12SetIndex] at hxy <;>
    first | rfl | simp [hab.symm, hac.symm, hbc.symm] at hxy

/-- For pairwise distinct $a, b, c \in \mathbb{R}$, `example12SetDist a b c` is a dislocated metric
on $\{a, b, c\} \subseteq \mathbb{R}$. -/
theorem isDislocatedMetric_example12SetDist {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : IsDislocatedMetric (example12SetDist a b c) :=
  isDislocatedMetric_comp_injective isDislocatedMetric_example12Dist
    (example12SetIndex_injective hab hac hbc)

/-- For pairwise distinct $a, b, c \in \mathbb{R}$, `example12SetDist a b c` is not a metric on
$\{a, b, c\}$. -/
theorem not_isMetric_example12SetDist {a b c : ℝ} (hab : a ≠ b) :
    example12SetDist a b c ⟨b, Or.inr (Or.inl rfl)⟩ ⟨b, Or.inr (Or.inl rfl)⟩ ≠ 0 ∧
      ¬ ∃ m : MetricSpace {r : ℝ // r = a ∨ r = b ∨ r = c},
        ∀ x y, m.dist x y = example12SetDist a b c x y := by
  classical
  have hb : example12SetDist a b c ⟨b, Or.inr (Or.inl rfl)⟩ ⟨b, Or.inr (Or.inl rfl)⟩ ≠ 0 := by
    simp [example12SetDist_def, example12SetIndex, hab.symm, example12Dist_def]
  exact ⟨hb, not_exists_metricSpace_of_self_ne_zero ⟨b, Or.inr (Or.inl rfl)⟩ hb⟩

/-- For pairwise distinct $a, b, c \in \mathbb{R}$, `example12SetDist a b c` is not a partial
metric on $\{a, b, c\}$. -/
theorem not_isPartialMetric_example12SetDist {a b c : ℝ} (hab : a ≠ b) :
    ¬ IsPartialMetric (example12SetDist a b c) := by
  classical intro hp
  have hle := hp.self_le ⟨b, Or.inr (Or.inl rfl)⟩ ⟨a, Or.inl rfl⟩
  simp only [example12SetDist_def, example12SetIndex, hab.symm, ↓reduceIte,
    example12Dist_def] at hle
  norm_num at hle

end Example12

/-! ### Example 1.3 and First Statement Discrepancy -/

section Example13

/-- With $a = 1, b = 0$, `scaledAbsMaxDist 1 0` equals the standard metric `dist` on
$\mathbb{R}_{\ge 0}$ and is a dislocated metric. -/
theorem example13_one_zero_isMetric :
    scaledAbsMaxDist 1 0 = (dist : ℝ≥0 → ℝ≥0 → ℝ) ∧
      IsDislocatedMetric (scaledAbsMaxDist 1 0) :=
  ⟨funext fun x ↦ funext fun y ↦ by simp [scaledAbsMaxDist_apply, NNReal.dist_eq],
    isDislocatedMetric_scaledAbsMaxDist (by norm_num) (by norm_num) (by norm_num)⟩

/-- With $a = 0, b = 1$, `scaledAbsMaxDist 0 1` is both a partial metric and a dislocated metric
on $\mathbb{R}_{\ge 0}$. -/
theorem example13_zero_one_isPartialMetric :
    IsPartialMetric (scaledAbsMaxDist 0 1) ∧ IsDislocatedMetric (scaledAbsMaxDist 0 1) :=
  ⟨isPartialMetric_scaledAbsMaxDist (by norm_num) (by norm_num) (by norm_num),
    isDislocatedMetric_scaledAbsMaxDist (by norm_num) (by norm_num) (by norm_num)⟩

/-- With $a = 2, b = 4$, `scaledAbsMaxDist 2 4` is a dislocated metric on $\mathbb{R}_{\ge 0}$. -/
theorem example13_two_four_isDislocatedMetric : IsDislocatedMetric (scaledAbsMaxDist 2 4) :=
  isDislocatedMetric_scaledAbsMaxDist (by norm_num) (by norm_num) (by norm_num)

/-- With $a = 2, b = 4$, `scaledAbsMaxDist 2 4` is not a metric on $\mathbb{R}_{\ge 0}$. -/
theorem example13_two_four_not_metric :
    scaledAbsMaxDist 2 4 1 1 ≠ 0 ∧
      ¬ ∃ m : MetricSpace ℝ≥0, ∀ x y, m.dist x y = scaledAbsMaxDist 2 4 x y := by
  have h11 : scaledAbsMaxDist 2 4 1 1 ≠ 0 := by simp [scaledAbsMaxDist_apply]
  exact ⟨h11, not_exists_metricSpace_of_self_ne_zero 1 h11⟩

/-- Statement discrepancy in the $a = 2, b = 4$ case: `scaledAbsMaxDist 2 4` is in fact a
partial metric on $\mathbb{R}_{\ge 0}$. -/
theorem erratum1_example13_two_four_isPartialMetric : IsPartialMetric (scaledAbsMaxDist 2 4) :=
  isPartialMetric_scaledAbsMaxDist (by norm_num) (by norm_num) (by norm_num)

/-- Statement discrepancy for $(a, b) = (0, 0)$: `scaledAbsMaxDist 0 0` vanishes identically and
is not a dislocated metric on $\mathbb{R}_{\ge 0}$. -/
theorem erratum1_example13_zero_zero_not_dislocated : ¬ IsDislocatedMetric (scaledAbsMaxDist 0 0) :=
  not_isDislocatedMetric_scaledAbsMaxDist_zero_zero

end Example13

/-! ### Non-Unique Self-Limits, Compact-Not-Closed Sets, and Repaired Theorem 1.9 -/

section Errata2And3

/-- Two-point self-complete dislocated metric space on `Fin 2`: $(0,0) \mapsto 0$ and all other
pairs map to $2$. -/
def twoPtSkewDist (i j : Fin 2) : ℝ := if i = 0 ∧ j = 0 then 0 else 2

lemma twoPtSkewDist_def (i j : Fin 2) :
    twoPtSkewDist i j = if i = 0 ∧ j = 0 then 0 else 2 := by
  unfold twoPtSkewDist; rfl

/-- `twoPtSkewDist` is a dislocated metric on `Fin 2`. -/
theorem isDislocatedMetric_twoPtSkewDist : IsDislocatedMetric twoPtSkewDist := by
  rw [isDislocatedMetric_iff]
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [twoPtSkewDist_def]
  · fin_cases i <;> fin_cases j <;> first | rfl | norm_num [twoPtSkewDist_def] at hij
  · fin_cases i <;> fin_cases j <;> norm_num [twoPtSkewDist_def]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [twoPtSkewDist_def]

/-- `(Fin 2, twoPtSkewDist)` is self-complete. -/
theorem isSelfComplete_twoPtSkewDist : IsSelfComplete twoPtSkewDist := by
  rw [isSelfComplete_iff]; intro x L hlim
  by_cases h1 : ∀ N : ℕ, ∃ n ≥ N, x n = 1
  · have hL : L = 2 := eq_of_forall_dist_le fun ε hε ↦ by
      rcases hlim ε hε with ⟨N, hN⟩; rcases h1 N with ⟨m, hm, hm1⟩
      have hmm := hN m hm m hm; rw [hm1] at hmm
      have h2 : twoPtSkewDist 1 1 = 2 := by norm_num [twoPtSkewDist_def]
      rw [h2] at hmm; simpa [Real.dist_eq, abs_sub_comm] using hmm.le
    refine ⟨1, ?_, by norm_num [twoPtSkewDist_def, hL]⟩
    have heq : (fun n ↦ twoPtSkewDist (x n) 1) = fun _ ↦ twoPtSkewDist 1 1 := by
      funext n; generalize x n = v; fin_cases v <;> norm_num [twoPtSkewDist_def]
    rw [convergesToSelf_iff, heq]; exact tendsto_const_nhds
  · push Not at h1; rcases h1 with ⟨N₀, hN₀⟩
    have hx0 : ∀ n ≥ N₀, x n = 0 := fun n hn ↦ Fin.ext (by
      have hne := hN₀ n hn; have hlt := (x n).2; contrapose! hne; exact Fin.ext (by omega))
    have hL : L = 0 := eq_of_forall_dist_le fun ε hε ↦ by
      rcases hlim ε hε with ⟨N₁, hN₁⟩; let K := max N₀ N₁
      have hKK := hN₁ K (le_max_right _ _) K (le_max_right _ _)
      rw [hx0 K (le_max_left _ _)] at hKK
      have h0 : twoPtSkewDist 0 0 = 0 := by norm_num [twoPtSkewDist_def]
      rw [h0, zero_sub, abs_neg] at hKK; simpa [Real.dist_eq] using hKK.le
    refine ⟨0, ?_, by norm_num [twoPtSkewDist_def, hL]⟩
    rw [convergesToSelf_iff, Metric.tendsto_atTop]
    exact fun ε hε ↦ ⟨N₀, fun n hn ↦ by simpa [hx0 n hn, twoPtSkewDist_def] using hε⟩

/-- Statement discrepancy: `(Fin 2, twoPtSkewDist)` is a self-complete dislocated metric space in
which the constant sequence $0$ self-converges to both $0$ and $1$. -/
theorem erratum2_paperSeqConv_not_unique :
    IsDislocatedMetric twoPtSkewDist ∧ IsSelfComplete twoPtSkewDist ∧
      ∃ (x : ℕ → Fin 2) (l₁ l₂ : Fin 2),
        ConvergesToSelf twoPtSkewDist x l₁ ∧ ConvergesToSelf twoPtSkewDist x l₂ ∧ l₁ ≠ l₂ := by
  refine ⟨isDislocatedMetric_twoPtSkewDist, isSelfComplete_twoPtSkewDist, fun _ ↦ 0, 0, 1,
    ?_, ?_, by decide⟩
  · rw [convergesToSelf_iff]; exact tendsto_const_nhds
  · have heq : (fun _ : ℕ ↦ twoPtSkewDist 0 1) = fun _ ↦ twoPtSkewDist 1 1 := by
      funext _; norm_num [twoPtSkewDist_def]
    rw [convergesToSelf_iff, heq]; exact tendsto_const_nhds

/-- Statement discrepancy: `(Fin 2, twoPtSkewDist)` is a self-complete dislocated metric space in
which $\{0\}$ is compact in `paperTopology` yet $1 \in \overline{\{0\}}$ under `paperClosure`, so
$\{0\}$ is not closed in `paperTopology`. -/
theorem erratum3_thm19_compact_not_closed :
    IsDislocatedMetric twoPtSkewDist ∧ IsSelfComplete twoPtSkewDist ∧
      IsPaperCompact twoPtSkewDist ({0} : Set (Fin 2)) ∧
      (1 : Fin 2) ∈ paperClosure twoPtSkewDist ({0} : Set (Fin 2)) ∧
      ¬ IsPaperClosed twoPtSkewDist ({0} : Set (Fin 2)) := by
  have hmem : (1 : Fin 2) ∈ paperClosure twoPtSkewDist ({0} : Set (Fin 2)) := by
    rw [mem_paperClosure_iff]
    exact fun ε hε ↦ ⟨0, by rw [mem_paperOpenBall_iff]; norm_num [twoPtSkewDist_def, hε], rfl⟩
  refine ⟨isDislocatedMetric_twoPtSkewDist, isSelfComplete_twoPtSkewDist,
    isPaperCompact_singleton twoPtSkewDist 0, hmem, fun hcl ↦ ?_⟩
  rw [isPaperClosed_iff] at hcl; exact absurd (mem_singleton_iff.mp (hcl ▸ hmem)) (by decide)

/-- Every compact subset of a dislocated metric space is closed in `hsTopology`. -/
theorem thm19_isClosedSet_of_isCompactSet {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {K : Set X} (hK : IsCompactSet δ K) : IsClosedSet δ K :=
  hd.isClosedSet_of_isCompactSet hK

/-- Every compact subset of a dislocated metric space is $\delta$-bounded. -/
theorem thm19_isBoundedSet_of_isCompactSet {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {K : Set X} (hK : IsCompactSet δ K) : IsBoundedSet δ K :=
  hd.isBoundedSet_of_isCompactSet hK

/-- Exponentially weighted skew distance on $\mathbb{N}$: $\delta(m, m) = 2^m$ and
$\delta(m, n) = |2^m - 2^n|$ for $m \ne n$. -/
noncomputable def expSkewDist (m n : ℕ) : ℝ :=
  if m = n then (2 : ℝ) ^ m else |(2 : ℝ) ^ m - (2 : ℝ) ^ n|

/-- Definitional unfolding of `Papers.arxiv_2306_00729.expSkewDist`. -/
lemma expSkewDist_def (m n : ℕ) :
    expSkewDist m n = if m = n then (2 : ℝ) ^ m else |(2 : ℝ) ^ m - (2 : ℝ) ^ n| := by
  unfold expSkewDist; rfl

@[simp]
lemma expSkewDist_self (m : ℕ) : expSkewDist m m = (2 : ℝ) ^ m := by
  simp [expSkewDist_def]

lemma expSkewDist_of_ne {m n : ℕ} (hmn : m ≠ n) :
    expSkewDist m n = |(2 : ℝ) ^ m - (2 : ℝ) ^ n| := by
  simp [expSkewDist_def, hmn]

private lemma one_le_abs_two_pow_sub {a b : ℕ} (hab : a ≠ b) :
    (1 : ℝ) ≤ |(2 : ℝ) ^ a - (2 : ℝ) ^ b| := by
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have hpow : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) hlt
    rw [pow_succ'] at hpow
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    rw [abs_of_neg (by linarith)]
    linarith
  · have hpow : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ a :=
      pow_le_pow_right₀ (by norm_num) hgt
    rw [pow_succ'] at hpow
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma expSkewDist_ge_one (m n : ℕ) : (1 : ℝ) ≤ expSkewDist m n := by
  by_cases h : m = n
  · subst h; rw [expSkewDist_self]; exact one_le_pow₀ (by norm_num)
  · rw [expSkewDist_of_ne h]; exact one_le_abs_two_pow_sub h

/-- `expSkewDist` is a dislocated metric on $\mathbb{N}$. -/
theorem isDislocatedMetric_expSkewDist : IsDislocatedMetric expSkewDist := by
  rw [isDislocatedMetric_iff]
  refine ⟨fun m n ↦ by linarith [expSkewDist_ge_one m n],
    fun m n h ↦ by linarith [expSkewDist_ge_one m n], fun m n ↦ ?_, fun i j k ↦ ?_⟩
  · by_cases h : m = n
    · subst h; rfl
    · rw [expSkewDist_of_ne h, expSkewDist_of_ne (Ne.symm h), abs_sub_comm]
  · by_cases hij : i = j
    · subst hij
      have hnonneg : (0 : ℝ) ≤ expSkewDist i i := by positivity [expSkewDist_ge_one i i]
      linarith
    · by_cases hjk : j = k
      · subst hjk
        have hnonneg : (0 : ℝ) ≤ expSkewDist j j := by positivity [expSkewDist_ge_one j j]
        linarith
      · by_cases hik : i = k
        · subst hik
          rw [expSkewDist_self, expSkewDist_of_ne hij, expSkewDist_of_ne (Ne.symm hij),
            abs_sub_comm ((2 : ℝ) ^ j) ((2 : ℝ) ^ i)]
          rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
          · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
              pow_le_pow_right₀ (by norm_num) hlt
            rw [pow_succ'] at hpow
            have hle : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j - (2 : ℝ) ^ i := by linarith
            have habs : (2 : ℝ) ^ j - (2 : ℝ) ^ i ≤ |(2 : ℝ) ^ i - (2 : ℝ) ^ j| := by
              rw [abs_sub_comm]; exact le_abs_self _
            have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ i := by positivity
            linarith
          · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
              pow_le_pow_right₀ (by norm_num) hgt
            rw [pow_succ'] at hpow
            have hle : (2 : ℝ) ^ i ≤ 2 * ((2 : ℝ) ^ i - (2 : ℝ) ^ j) := by linarith
            have habs : (2 : ℝ) ^ i - (2 : ℝ) ^ j ≤ |(2 : ℝ) ^ i - (2 : ℝ) ^ j| :=
              le_abs_self _
            linarith
        · rw [expSkewDist_of_ne hik, expSkewDist_of_ne hij, expSkewDist_of_ne hjk]
          exact abs_sub_le ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) ((2 : ℝ) ^ k)

/-- $(\mathbb{N}, \mathrm{expSkewDist})$ is self-complete. -/
theorem isSelfComplete_expSkewDist : IsSelfComplete expSkewDist := by
  rw [isSelfComplete_iff]; intro x L hlim
  rcases hlim (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hconst : ∀ n ≥ N, x n = x N := fun n hn ↦ by
    by_contra hne
    have h1 := hN n hn n hn
    have h2 := hN N le_rfl N le_rfl
    rw [expSkewDist_self] at h1
    rw [expSkewDist_self] at h2
    have hge : (1 : ℝ) ≤ |(2 : ℝ) ^ x n - (2 : ℝ) ^ x N| := one_le_abs_two_pow_sub hne
    have htri : |(2 : ℝ) ^ x n - (2 : ℝ) ^ x N| ≤
        |(2 : ℝ) ^ x n - L| + |(2 : ℝ) ^ x N - L| := by
      have heq : (2 : ℝ) ^ x n - (2 : ℝ) ^ x N =
          ((2 : ℝ) ^ x n - L) - ((2 : ℝ) ^ x N - L) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith
  refine ⟨x N, ?_, ?_⟩
  · rw [convergesToSelf_iff, Metric.tendsto_atTop]
    exact fun ε hε ↦ ⟨N, fun n hn ↦ by simpa [hconst n hn] using hε⟩
  · refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rcases hlim ε hε with ⟨M, hM⟩
    let K := max N M
    have hKK := hM K (le_max_right N M) K (le_max_right N M)
    rw [hconst K (le_max_left N M)] at hKK
    simpa [Real.dist_eq, abs_sub_comm] using hKK.le

/-- Statement discrepancy on boundedness in `paperTopology`: $(\mathbb{N}, \mathrm{expSkewDist})$
is a self-complete dislocated metric space in which $\mathbb{N}$ is compact in `paperTopology` yet
not $\delta$-bounded. -/
theorem erratum3_thm19_paperCompact_not_bounded :
    IsDislocatedMetric expSkewDist ∧ IsSelfComplete expSkewDist ∧
      IsPaperCompact expSkewDist (Set.univ : Set ℕ) ∧
      ¬ IsBoundedSet expSkewDist (Set.univ : Set ℕ) := by
  have hcomp : IsPaperCompact expSkewDist (Set.univ : Set ℕ) := by
    let _ : TopologicalSpace ℕ := paperTopology expSkewDist
    rw [isPaperCompact_iff, isCompact_iff_finite_subcover]
    intro ι U hUo hUcov
    rcases mem_iUnion.mp (hUcov (mem_univ 0)) with ⟨i₀, hi₀⟩
    have huniv : U i₀ = Set.univ := by
      refine eq_univ_iff_forall.mpr fun n ↦ ?_
      induction n with
      | zero => exact hi₀
      | succ n ih =>
        rcases isOpen_paperTopology_iff.mp (hUo i₀) n ih with ⟨ε, hε, hsub⟩
        refine hsub ?_
        rw [mem_paperOpenBall_iff]
        have hstep : expSkewDist n (n + 1) = expSkewDist n n := by
          rw [expSkewDist_of_ne (Nat.ne_of_lt (Nat.lt_succ_self n)), expSkewDist_self]
          have hlt : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
            rw [pow_succ']
            linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
          rw [abs_of_neg (sub_neg.mpr hlt), pow_succ']
          ring
        simpa [hstep] using hε
    exact ⟨{i₀}, fun x _ ↦ by simp [huniv]⟩
  have hunbdd : ¬ IsBoundedSet expSkewDist (Set.univ : Set ℕ) := by
    have hpow1 : ∀ m : ℕ, (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := fun m ↦ by
      induction m with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ, pow_succ']
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
    rw [isBoundedSet_iff]
    rintro ⟨M, _, hM⟩
    rcases exists_nat_gt M with ⟨n, hn⟩
    have hle := hM 0 (mem_univ 0) (n + 1) (mem_univ (n + 1))
    rw [expSkewDist_of_ne (Nat.zero_ne_add_one n)] at hle
    have hlt2 : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ']
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
    rw [pow_zero, abs_of_neg (sub_neg.mpr hlt2), pow_succ'] at hle
    linarith [hpow1 n]
  exact ⟨isDislocatedMetric_expSkewDist, isSelfComplete_expSkewDist, hcomp, hunbdd⟩

/-- Compactness in `paperTopology` does not in general imply $\delta$-boundedness in a dislocated
metric space. -/
theorem not_isBoundedSet_of_isPaperCompact :
    ¬ (∀ {X : Type} {δ : X → X → ℝ},
      IsDislocatedMetric δ → ∀ {K : Set X}, IsPaperCompact δ K → IsBoundedSet δ K) := by
  intro h
  obtain ⟨hd, _, hcomp, hunbdd⟩ := erratum3_thm19_paperCompact_not_bounded
  exact hunbdd (h hd hcomp)

/-- When positive-radius `paperOpenBall`s centered at a point are open in `paperTopology δ`,
every compact subset in `paperTopology δ` is $\delta$-bounded. -/
theorem thm19_isBoundedSet_of_isPaperCompact_of_isOpen_balls {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {K : Set X} (hK : IsPaperCompact δ K)
    (hopen : ∀ x : X, ∀ n : ℕ,
      @IsOpen X (paperTopology δ) (paperOpenBall δ x ((n : ℝ) + 1))) :
    IsBoundedSet δ K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · exact isBoundedSet_empty δ
  · let _ : TopologicalSpace X := paperTopology δ
    have hcov : K ⊆ ⋃ n : ℕ, paperOpenBall δ x ((n : ℝ) + 1) := by
      intro y _
      rcases exists_nat_gt |δ x y - δ x x| with ⟨n, hn⟩
      exact mem_iUnion.mpr ⟨n, by rw [mem_paperOpenBall_iff]; linarith⟩
    rcases hK.elim_finite_subcover (fun n : ℕ ↦ paperOpenBall δ x ((n : ℝ) + 1))
      (hopen x) hcov with ⟨t, ht⟩
    let M : ℝ := (t.sup id : ℕ) + 1 + δ x x
    have hM0 : 0 ≤ 2 * M := by
      have h0 : 0 ≤ M := by positivity [hd.nonneg x x]
      linarith
    refine ⟨2 * M, hM0, fun y hy z hz ↦ ?_⟩
    rcases mem_iUnion₂.mp (ht hy) with ⟨ny, hny, hyb⟩
    rcases mem_iUnion₂.mp (ht hz) with ⟨nz, hnz, hzb⟩
    have hny_le : (ny : ℝ) ≤ (t.sup id : ℕ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hny)
    have hnz_le : (nz : ℝ) ≤ (t.sup id : ℕ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hnz)
    rw [mem_paperOpenBall_iff] at hyb hzb
    have hyx : δ y x ≤ M := by
      rw [hd.symm y x]
      linarith [(abs_lt.mp hyb).2]
    have hxz : δ x z ≤ M := by
      linarith [(abs_lt.mp hzb).2]
    linarith [hd.triangle y x z]

end Errata2And3

/-! ### Compact vs. Sequentially Compact Spaces and Continuous Images (Theorems 1.11 & 1.12) -/

section Erratum4AndThm112

/-- Chain dislocated distance on $\mathbb{N}$: $2$ if $|n - m| \le 1$, and $3$ otherwise. -/
def chainIndiscreteDist (n m : ℕ) : ℝ := if n = m ∨ n + 1 = m ∨ m + 1 = n then 2 else 3

lemma chainIndiscreteDist_def (n m : ℕ) :
    chainIndiscreteDist n m = if n = m ∨ n + 1 = m ∨ m + 1 = n then 2 else 3 := by
  unfold chainIndiscreteDist; rfl

private lemma chainIndiscreteDist_self (n : ℕ) : chainIndiscreteDist n n = 2 := by
  simp [chainIndiscreteDist_def]

private lemma chainIndiscreteDist_ge_two (n m : ℕ) : 2 ≤ chainIndiscreteDist n m := by
  rw [chainIndiscreteDist_def]; split_ifs <;> norm_num

private lemma chainIndiscreteDist_le_three (n m : ℕ) : chainIndiscreteDist n m ≤ 3 := by
  rw [chainIndiscreteDist_def]; split_ifs <;> norm_num

/-- `chainIndiscreteDist` is a dislocated metric on $\mathbb{N}$. -/
theorem isDislocatedMetric_chainIndiscreteDist : IsDislocatedMetric chainIndiscreteDist := by
  rw [isDislocatedMetric_iff]
  refine ⟨fun n m ↦ by linarith [chainIndiscreteDist_ge_two n m],
    fun n m h ↦ by linarith [chainIndiscreteDist_ge_two n m], fun n m ↦ ?_, fun n m k ↦ by
      linarith [chainIndiscreteDist_le_three n k, chainIndiscreteDist_ge_two n m,
        chainIndiscreteDist_ge_two m k]⟩
  simp only [chainIndiscreteDist_def]
  by_cases h : n = m ∨ n + 1 = m ∨ m + 1 = n
  · have h' : m = n ∨ m + 1 = n ∨ n + 1 = m := by tauto
    simp [h, h']
  · have h' : ¬ (m = n ∨ m + 1 = n ∨ n + 1 = m) := by tauto
    simp [h, h']

/-- $(\mathbb{N}, \mathrm{chainIndiscreteDist})$ is self-complete. -/
theorem isSelfComplete_chainIndiscreteDist : IsSelfComplete chainIndiscreteDist := by
  rw [isSelfComplete_iff]; intro x L hlim
  have hL : L = 2 := eq_of_forall_dist_le fun ε hε ↦ by
    rcases hlim ε hε with ⟨N, hN⟩; have hNN := hN N le_rfl N le_rfl
    rw [chainIndiscreteDist_self] at hNN; simpa [Real.dist_eq, abs_sub_comm] using hNN.le
  rcases hlim (1 / 2) (by norm_num) with ⟨N, hN⟩
  refine ⟨x N, ?_, by rw [chainIndiscreteDist_self, hL]⟩
  rw [convergesToSelf_iff, Metric.tendsto_atTop]; intro ε hε; refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn N le_rfl; rw [hL] at hlt
  have hEq : chainIndiscreteDist (x n) (x N) = 2 := by
    rw [chainIndiscreteDist_def] at hlt ⊢
    by_cases hc : x n = x N ∨ x n + 1 = x N ∨ x N + 1 = x n
    · simp [hc]
    · simp [hc] at hlt; norm_num at hlt
  simpa [hEq, chainIndiscreteDist_self] using hε

/-- Every nonempty open set in `paperTopology chainIndiscreteDist` is `Set.univ`. -/
theorem isOpen_paperTopology_chainIndiscreteDist_iff {U : Set ℕ} :
    @IsOpen ℕ (paperTopology chainIndiscreteDist) U ↔ U = ∅ ∨ U = Set.univ := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · rcases U.eq_empty_or_nonempty with rfl | ⟨n₀, hn₀⟩
    · exact Or.inl rfl
    · refine Or.inr (eq_univ_iff_forall.mpr ?_)
      have hup : ∀ k ∈ U, k + 1 ∈ U := fun k hk ↦ by
        rcases isOpen_paperTopology_iff.mp hU k hk with ⟨ε, hε, hsub⟩
        have hk1 : chainIndiscreteDist k (k + 1) = 2 := by simp [chainIndiscreteDist_def]
        exact hsub (by rw [mem_paperOpenBall_iff, hk1, chainIndiscreteDist_self]; simpa using hε)
      have hdn : ∀ k, k + 1 ∈ U → k ∈ U := fun k hk ↦ by
        rcases isOpen_paperTopology_iff.mp hU (k + 1) hk with ⟨ε, hε, hsub⟩
        have hk1 : chainIndiscreteDist (k + 1) k = 2 := by simp [chainIndiscreteDist_def]
        exact hsub (by rw [mem_paperOpenBall_iff, hk1, chainIndiscreteDist_self]; simpa using hε)
      have hsub_mem : ∀ m : ℕ, n₀ - m ∈ U := fun m ↦ by
        induction m with
        | zero => simpa using hn₀
        | succ m ih =>
          by_cases hnm : m < n₀
          · exact hdn _ ((by omega : n₀ - (m + 1) + 1 = n₀ - m) ▸ ih)
          · simpa [show n₀ - (m + 1) = 0 by omega, show n₀ - m = 0 by omega] using ih
      have hzero : 0 ∈ U := by simpa using hsub_mem n₀
      intro n; induction n with | zero => exact hzero | succ n ih => exact hup n ih
  · rintro (rfl | rfl)
    · exact @isOpen_empty ℕ (paperTopology chainIndiscreteDist)
    · exact @isOpen_univ ℕ (paperTopology chainIndiscreteDist)

/-- Statement discrepancy: $(\mathbb{N}, \mathrm{chainIndiscreteDist})$ is a self-complete
dislocated metric space that is compact in `paperTopology`, yet the identity sequence $n \mapsto n$
admits no subsequence converging under `ConvergesToSelf`, so the space is not sequentially compact
under `ConvergesToSelf`. -/
theorem erratum4_thm111_compact_not_seqCompact :
    IsDislocatedMetric chainIndiscreteDist ∧ IsSelfComplete chainIndiscreteDist ∧
      IsPaperCompact chainIndiscreteDist (Set.univ : Set ℕ) ∧
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ l : ℕ,
        ¬ ConvergesToSelf chainIndiscreteDist (fun n ↦ φ n) l) ∧
      ¬ IsPaperSeqCompact chainIndiscreteDist (Set.univ : Set ℕ) := by
  have hcomp : IsPaperCompact chainIndiscreteDist (Set.univ : Set ℕ) := by
    let _ : TopologicalSpace ℕ := paperTopology chainIndiscreteDist
    rw [isPaperCompact_iff, isCompact_iff_finite_subcover]; intro ι U hUo hUcov
    rcases mem_iUnion.mp (hUcov (mem_univ 0)) with ⟨i₀, hi₀⟩
    have huniv : U i₀ = Set.univ := by
      rcases isOpen_paperTopology_chainIndiscreteDist_iff.mp (hUo i₀) with he | hu
      · simp [he] at hi₀
      · exact hu
    exact ⟨{i₀}, fun x _ ↦ by simp [huniv]⟩
  have hnosub : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ l : ℕ,
      ¬ ConvergesToSelf chainIndiscreteDist (fun n ↦ φ n) l := fun φ hφ l hconv ↦ by
    rw [convergesToSelf_iff, Metric.tendsto_atTop] at hconv
    rcases hconv (1 / 2) (by norm_num) with ⟨N, hN⟩; let n : ℕ := max N (l + 2)
    have hlt := hN n (le_max_left _ _)
    have hge : l + 2 ≤ φ n := (le_max_right N (l + 2)).trans (hφ.id_le n)
    have hc : ¬ (φ n = l ∨ φ n + 1 = l ∨ l + 1 = φ n) := by omega
    have hval : chainIndiscreteDist (φ n) l = 3 := by simp [chainIndiscreteDist_def, hc]
    rw [hval, chainIndiscreteDist_self, Real.dist_eq] at hlt; norm_num at hlt
  refine ⟨isDislocatedMetric_chainIndiscreteDist, isSelfComplete_chainIndiscreteDist,
    hcomp, hnosub, fun hseq ↦ ?_⟩
  rcases hseq (x := fun n : ℕ ↦ n) (fun _ ↦ mem_univ _) with ⟨l, _, φ, hφ, hconv⟩
  exact hnosub φ hφ l hconv

/-- Bolzano–Weierstrass equivalence in `hsTopology`: in a dislocated metric space, a subset is
compact if and only if it is sequentially compact. -/
theorem thm111_isCompactSet_iff_isSeqCompactSet {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {K : Set X} : IsCompactSet δ K ↔ IsSeqCompactSet δ K :=
  hd.isCompactSet_iff_isSeqCompactSet

/-- Continuous image of a compact subset in `hsTopology` is compact. -/
theorem thm112_isCompactSet_image {X Y : Type*} {δ : X → X → ℝ} {δ' : Y → Y → ℝ} {f : X → Y}
    (hf : @Continuous X Y (hsTopology δ) (hsTopology δ') f) {K : Set X}
    (hK : IsCompactSet δ K) : IsCompactSet δ' (f '' K) := hK.image hf

/-- Sequentially continuous image of a compact subset in `hsTopology` is compact when $\delta$ is a
dislocated metric. -/
theorem thm112_isCompactSet_image_of_isSeqContinuous {X Y : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {δ' : Y → Y → ℝ} {f : X → Y} (hf : IsSeqContinuous δ δ' f)
    {K : Set X} (hK : IsCompactSet δ K) : IsCompactSet δ' (f '' K) :=
  hd.isCompactSet_image_of_isSeqContinuous hf hK

/-- Continuous image of a compact subset in `paperTopology` is compact in `paperTopology`. -/
theorem thm112_isPaperCompact_image {X Y : Type*} {δ : X → X → ℝ} {δ' : Y → Y → ℝ} {f : X → Y}
    (hf : @Continuous X Y (paperTopology δ) (paperTopology δ') f) {K : Set X}
    (hK : IsPaperCompact δ K) : IsPaperCompact δ' (f '' K) := by
  let _ : TopologicalSpace X := paperTopology δ; let _ : TopologicalSpace Y := paperTopology δ'
  exact _root_.IsCompact.image hK hf

/-- Sequentially continuous image of a sequentially compact subset under `ConvergesToSelf` is
sequentially compact under `ConvergesToSelf`. -/
theorem thm112_isPaperSeqCompact_image_of_isPaperSeqContinuous {X Y : Type*}
    {δ : X → X → ℝ} {δ' : Y → Y → ℝ} {f : X → Y} (hf : IsPaperSeqContinuous δ δ' f)
    {K : Set X} (hK : IsPaperSeqCompact δ K) : IsPaperSeqCompact δ' (f '' K) := by
  intro y hy
  choose x hxK hfx using hy
  rcases hK hxK with ⟨l, hlK, φ, hφ, hconv⟩
  refine ⟨f l, ⟨l, hlK, rfl⟩, φ, hφ, ?_⟩
  have hcomp : f ∘ (x ∘ φ) = y ∘ φ := funext fun n ↦ hfx (φ n)
  simpa [hcomp] using hf (x ∘ φ) l hconv

end Erratum4AndThm112

/-! ### Hausdorff Hyperspace, Lemma 1.15, Theorem 1.17, and Completeness Transfer -/

section HyperspaceTheorems

/-- Statement discrepancy on the self-distance identity for $H_\delta$: on
$(\mathbb{R}, \mathrm{dist})$, $\{0\}$ and $\{1\}$ lie in $\mathcal{B}(\mathbb{R})$ and satisfy
$H_{\mathrm{dist}}(\{0\}, \{1\}) = 1 \ne 0 = \sigma_{\mathrm{dist}}(\{0\}, \{0\})$. -/
theorem erratum5_thm114_H1_counterexample :
    IsDislocatedMetric (dist : ℝ → ℝ → ℝ) ∧
      IsClosedBoundedSet (dist : ℝ → ℝ → ℝ) ({0} : Set ℝ) ∧
      IsClosedBoundedSet (dist : ℝ → ℝ → ℝ) ({1} : Set ℝ) ∧
      hausdorffDist (dist : ℝ → ℝ → ℝ) ({0} : Set ℝ) ({1} : Set ℝ) = 1 ∧
      sigmaDist (dist : ℝ → ℝ → ℝ) ({0} : Set ℝ) ({0} : Set ℝ) = 0 ∧
      hausdorffDist (dist : ℝ → ℝ → ℝ) ({0} : Set ℝ) ({1} : Set ℝ) ≠
        sigmaDist (dist : ℝ → ℝ → ℝ) ({0} : Set ℝ) ({0} : Set ℝ) := by
  have hd : IsDislocatedMetric (dist : ℝ → ℝ → ℝ) := isDislocatedMetric_dist
  have h01 : hausdorffDist (dist : ℝ → ℝ → ℝ) ({0} : Set ℝ) ({1} : Set ℝ) = 1 := by
    rw [hd.hausdorffDist_singleton 0 1, Real.dist_eq]; norm_num
  have h00 : sigmaDist (dist : ℝ → ℝ → ℝ) ({0} : Set ℝ) ({0} : Set ℝ) = 0 := by
    rw [sigmaDist_singleton, dist_self]
  refine ⟨hd, hd.isClosedBoundedSet_singleton 0, hd.isClosedBoundedSet_singleton 1, h01, h00, ?_⟩
  rw [h01, h00]; norm_num

/-- Corrected self-distance identity on $\mathcal{B}(X)$: $H_\delta(R, R) = \sigma_\delta(R, R)$. -/
theorem thm114_H1_self_eq {X : Type*} (δ : X → X → ℝ) (R : ClosedBoundedSubsets δ) :
    hausdorffDist δ R R = sigmaDist δ R R := hausdorffDist_self_eq_sigmaDist δ R

/-- Symmetry of $H_\delta$ on $\mathcal{B}(X)$. -/
theorem thm114_H2_symm {X : Type*} (δ : X → X → ℝ) (R S : ClosedBoundedSubsets δ) :
    hausdorffDist δ R S = hausdorffDist δ S R := hausdorffDist_symm δ R S

/-- Zero-distance separation of $H_\delta$ on $\mathcal{B}(X)$: $H_\delta(R, S) = 0 \implies
R = S$. -/
theorem thm114_H3_eq_of_zero {X : Type*} {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {R S : ClosedBoundedSubsets δ} (h0 : hausdorffDist δ R S = 0) : R = S :=
  SetLike.coe_injective
    (hd.eq_of_hausdorffDist_eq_zero R.isClosedBoundedSet S.isClosedBoundedSet h0)

/-- Triangle inequality for $H_\delta$ on $\mathcal{B}(X)$. -/
theorem thm114_H4_triangle {X : Type*} {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (R S T : ClosedBoundedSubsets δ) :
    hausdorffDist δ R T ≤ hausdorffDist δ R S + hausdorffDist δ S T :=
  hd.hausdorffDist_triangle R.nonempty R.isBoundedSet T.nonempty T.isBoundedSet
    S.nonempty S.isBoundedSet

/-- $(\mathcal{B}(X), H_\delta)$ is a dislocated metric space. -/
theorem thm114_isDislocatedMetric {X : Type*} {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) :
    IsDislocatedMetric (fun A B : ClosedBoundedSubsets δ ↦ hausdorffDist δ A B) :=
  hd.isDislocatedMetric_hausdorffDist_closedBoundedSubsets

/-- $(\mathcal{C}(X), H_\delta)$ is a dislocated metric space. -/
theorem thm114_isDislocatedMetric_compactSubsets {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) :
    IsDislocatedMetric (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) :=
  hd.isDislocatedMetric_hausdorffDist_compactSubsets

/-- If $(X, \delta)$ is $0$-complete, then $(\mathcal{C}(X), H_\delta)$ is $0$-complete. -/
theorem thm114_isZeroComplete_compactSubsets {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) :
    IsZeroComplete (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) :=
  hd.isZeroComplete_hausdorffDist_compactSubsets hcomp

/-- If $(X, \delta)$ is self-complete, then $(\mathcal{C}(X), H_\delta)$ is $0$-complete. -/
theorem thm114_isZeroComplete_compactSubsets_of_isSelfComplete {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsSelfComplete δ) :
    IsZeroComplete (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) :=
  hd.isZeroComplete_hausdorffDist_compactSubsets (hcomp.isZeroComplete hd)

/-- When all self-distances vanish ($\forall x,\; \delta(x, x) = 0$), self-completeness of
$(X, \delta)$ transfers to self-completeness of $(\mathcal{C}(X), H_\delta)$. -/
theorem thm114_isSelfComplete_compactSubsets_of_self_eq_zero {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsSelfComplete δ) (hzero : ∀ x : X, δ x x = 0) :
    IsSelfComplete (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) := by
  rw [isSelfComplete_iff]
  intro B L hlim
  have hself0 : ∀ A : CompactSubsets δ, hausdorffDist δ A A = 0 := fun A ↦
    (hd.hausdorffDist_self_eq_zero_iff (A.isClosedBoundedSet hd)).mpr fun a _ ↦ hzero a
  have hL : L = 0 := eq_of_forall_dist_le fun ε hε ↦ by
    rcases hlim ε hε with ⟨N, hN⟩
    have hNN := hN N le_rfl N le_rfl
    rw [hself0 (B N), zero_sub, abs_neg] at hNN
    simpa [Real.dist_eq] using hNN.le
  subst hL
  have hzc : IsZeroCauchySeq (fun A C : CompactSubsets δ ↦ hausdorffDist δ A C) B := by
    intro ε hε
    rcases hlim ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [sub_zero, abs_of_nonneg (hd.isDislocatedMetric_hausdorffDist_compactSubsets.nonneg
      (B m) (B n))] at hlt
    exact hlt
  rcases thm114_isZeroComplete_compactSubsets_of_isSelfComplete hd hcomp B hzc with ⟨K, hK⟩
  refine ⟨K, ?_, hself0 K⟩
  rw [convergesToSelf_iff, hself0 K]
  exact convergesToZero_iff.mp hK

/-- Dyadic dislocated metric on `Option ℕ` separating `IsSelfComplete` from completeness transfer
to $\mathcal{C}(X)$: $1$ on the diagonal, $1 + (1/2)^n$ between `none` and `some n`, and
$1 + (1/2)^{\min(m, n)}$ between distinct `some m` and `some n`. -/
noncomputable def dyadicOptionDist (x y : Option ℕ) : ℝ :=
  if x = y then 1 else match x, y with
    | none, some n => 1 + (1 / 2 : ℝ) ^ n | some m, none => 1 + (1 / 2 : ℝ) ^ m
    | some m, some n => 1 + (1 / 2 : ℝ) ^ min m n | none, none => 1

lemma dyadicOptionDist_def (x y : Option ℕ) :
    dyadicOptionDist x y = if x = y then 1 else match x, y with
      | none, some n => 1 + (1 / 2 : ℝ) ^ n | some m, none => 1 + (1 / 2 : ℝ) ^ m
      | some m, some n => 1 + (1 / 2 : ℝ) ^ min m n | none, none => 1 := by
  unfold dyadicOptionDist; rfl

private lemma dyadicOptionDist_self (x : Option ℕ) : dyadicOptionDist x x = 1 := by
  simp [dyadicOptionDist_def]

private lemma half_pow_pos (k : ℕ) : 0 < (1 / 2 : ℝ) ^ k := by positivity
private lemma half_pow_le_one (k : ℕ) : (1 / 2 : ℝ) ^ k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
private lemma half_pow_anti {a b : ℕ} (hab : a ≤ b) : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

private lemma dyadicOptionDist_one_le (x y : Option ℕ) : 1 ≤ dyadicOptionDist x y := by
  rw [dyadicOptionDist_def]; split_ifs with h; · exact le_rfl
  rcases x with _ | m <;> rcases y with _ | n <;> dsimp only
  · exact le_rfl
  · linarith [half_pow_pos n]
  · linarith [half_pow_pos m]
  · linarith [half_pow_pos (min m n)]

private lemma dyadicOptionDist_le_two (x y : Option ℕ) : dyadicOptionDist x y ≤ 2 := by
  rw [dyadicOptionDist_def]; split_ifs with h; · norm_num
  rcases x with _ | m <;> rcases y with _ | n <;> dsimp only
  · norm_num
  · linarith [half_pow_le_one n]
  · linarith [half_pow_le_one m]
  · linarith [half_pow_le_one (min m n)]

/-- `dyadicOptionDist` is a dislocated metric on `Option ℕ`. -/
theorem isDislocatedMetric_dyadicOptionDist : IsDislocatedMetric dyadicOptionDist := by
  rw [isDislocatedMetric_iff]
  refine ⟨fun x y ↦ by linarith [dyadicOptionDist_one_le x y],
    fun x y h ↦ by linarith [dyadicOptionDist_one_le x y], fun x y ↦ ?_,
    fun x y z ↦ by linarith [dyadicOptionDist_le_two x z, dyadicOptionDist_one_le x y,
      dyadicOptionDist_one_le y z]⟩
  rw [dyadicOptionDist_def, dyadicOptionDist_def]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    rcases x with _ | m <;> rcases y with _ | n <;> simp [h, h', min_comm]

/-- `(Option ℕ, dyadicOptionDist)` is self-complete. -/
theorem isSelfComplete_dyadicOptionDist : IsSelfComplete dyadicOptionDist := by
  rw [isSelfComplete_iff]; intro x L hlim
  have hL : L = 1 := eq_of_forall_dist_le fun ε hε ↦ by
    rcases hlim ε hε with ⟨N, hN⟩; have hNN := hN N le_rfl N le_rfl
    rw [dyadicOptionDist_self] at hNN; simpa [Real.dist_eq, abs_sub_comm] using hNN.le
  by_cases hfreq : ∃ k : ℕ, ∀ N : ℕ, ∃ n ≥ N, x n = some k
  · rcases hfreq with ⟨k, hk⟩
    rcases hlim ((1 / 2 : ℝ) ^ k) (half_pow_pos k) with ⟨N, hN⟩; rcases hk N with ⟨m, hm, hm_eq⟩
    have hx_ev : ∀ n ≥ N, x n = some k := fun n hn ↦ by
      have hlt := hN m hm n hn; rw [hL, hm_eq] at hlt
      have hlt' : dyadicOptionDist (some k) (x n) < 1 + (1 / 2 : ℝ) ^ k := by
        linarith [(abs_lt.mp hlt).2]
      cases hxn : x n with
      | none =>
        rw [hxn] at hlt'
        have hd_val : dyadicOptionDist (some k) none = 1 + (1 / 2 : ℝ) ^ k := by
          simp [dyadicOptionDist_def]
        linarith
      | some j =>
        by_cases hjk : j = k
        · simp [hjk]
        · have hge := half_pow_anti (min_le_left k j)
          rw [hxn] at hlt'; have hne : some k ≠ some j := fun h ↦ hjk (Option.some.inj h).symm
          have hd_val : dyadicOptionDist (some k) (some j) = 1 + (1 / 2 : ℝ) ^ min k j := by
            simp [dyadicOptionDist_def, hne]
          linarith
    refine ⟨some k, ?_, by rw [dyadicOptionDist_self, hL]⟩
    rw [convergesToSelf_iff, Metric.tendsto_atTop]
    exact fun ε hε' ↦ ⟨N, fun n hn ↦ by simpa [hx_ev n hn, dyadicOptionDist_self] using hε'⟩
  · push Not at hfreq
    have havoid : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ j ≤ k, x n ≠ some j := fun k ↦ by
      induction k with
      | zero =>
        rcases hfreq 0 with ⟨N, hN⟩
        exact ⟨N, fun n hn j hj ↦ by rw [Nat.le_zero.mp hj]; exact hN n hn⟩
      | succ k ih =>
        rcases ih with ⟨N₁, hN₁⟩; rcases hfreq (k + 1) with ⟨N₂, hN₂⟩
        refine ⟨max N₁ N₂, fun n hn j hj ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact hN₁ n ((le_max_left _ _).trans hn) j (Nat.lt_succ_iff.mp hlt)
        · exact hN₂ n ((le_max_right _ _).trans hn)
    refine ⟨none, ?_, by rw [dyadicOptionDist_self, hL]⟩
    rw [convergesToSelf_iff, Metric.tendsto_atTop]; intro ε hε
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rcases (htend.eventually (gt_mem_nhds hε)).exists with ⟨k, hk⟩
    rcases havoid k with ⟨N, hN⟩; refine ⟨N, fun n hn ↦ ?_⟩
    cases hxn : x n with
    | none => simpa [dyadicOptionDist_self] using hε
    | some m =>
      have hmk : k ≤ m := by by_contra hlt; exact hN n hn m (Nat.lt_of_not_ge hlt).le hxn
      have hd_val : dyadicOptionDist (some m) none = 1 + (1 / 2 : ℝ) ^ m := by
        simp [dyadicOptionDist_def]
      rw [Real.dist_eq, dyadicOptionDist_self, hd_val, add_sub_cancel_left,
        abs_of_pos (half_pow_pos m)]
      exact (half_pow_anti hmk).trans_lt hk

private lemma discreteTopology_hsTopology_dyadicOptionDist :
    @DiscreteTopology (Option ℕ) (hsTopology dyadicOptionDist) := by
  let _ : TopologicalSpace (Option ℕ) := hsTopology dyadicOptionDist
  rw [discreteTopology_iff_isOpen_singleton]
  exact fun _ ↦ isDislocatedMetric_dyadicOptionDist.isOpen_singleton_of_self_pos
    (by rw [dyadicOptionDist_self]; exact zero_lt_one)

private noncomputable def dyadicCompactPrefix (n : ℕ) : CompactSubsets dyadicOptionDist :=
  ⟨(fun k : ℕ ↦ some k) '' Set.Iic n, ⟨some 0, 0, Nat.zero_le n, rfl⟩, by
    let _ : TopologicalSpace (Option ℕ) := hsTopology dyadicOptionDist
    rw [isCompactSet_iff]; exact ((Set.finite_Iic n).image _).isCompact⟩

private lemma hausdorffDist_dyadic_ge_one (A B : CompactSubsets dyadicOptionDist) :
    1 ≤ hausdorffDist dyadicOptionDist A B := by
  have hd := isDislocatedMetric_dyadicOptionDist; rcases A.nonempty with ⟨a, ha⟩
  exact ((hd.le_ptSetDist_iff B.nonempty).mpr fun b _ ↦ dyadicOptionDist_one_le a b).trans
    (hd.ptSetDist_le_hausdorffDist (A.isClosedBoundedSet hd).isBoundedSet B.nonempty ha)

private lemma hausdorffDist_dyadic_self_eq_one (K : CompactSubsets dyadicOptionDist) :
    hausdorffDist dyadicOptionDist K K = 1 := by
  have hd := isDislocatedMetric_dyadicOptionDist
  refine le_antisymm ?_ (hausdorffDist_dyadic_ge_one K K)
  have hcb := K.isClosedBoundedSet hd
  rw [hausdorffDist_self_eq_sigmaDist, hd.sigmaDist_le_iff K.nonempty hcb.isBoundedSet K.nonempty]
  exact fun a ha ↦ (hd.ptSetDist_le_of_mem a ha).trans_eq (dyadicOptionDist_self a)

/-- Statement discrepancy on completeness transfer in the self-complete sense: `(Option ℕ,
dyadicOptionDist)` is self-complete, yet `CompactSubsets dyadicOptionDist` equipped with
`hausdorffDist dyadicOptionDist` is not self-complete. -/
theorem thm114_isSelfComplete_compactSubsets_counterexample :
    IsDislocatedMetric dyadicOptionDist ∧ IsSelfComplete dyadicOptionDist ∧
      ¬ IsSelfComplete (fun A B : CompactSubsets dyadicOptionDist ↦
        hausdorffDist dyadicOptionDist A B) := by
  refine ⟨isDislocatedMetric_dyadicOptionDist, isSelfComplete_dyadicOptionDist, fun hcomp ↦ ?_⟩
  have hd := isDislocatedMetric_dyadicOptionDist
  have hlim : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |hausdorffDist dyadicOptionDist (dyadicCompactPrefix m) (dyadicCompactPrefix n) - 1| < ε := by
    intro ε hε
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rcases (htend.eventually (gt_mem_nhds hε)).exists with ⟨N, hN⟩; refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hge := hausdorffDist_dyadic_ge_one (dyadicCompactPrefix m) (dyadicCompactPrefix n)
    have hle_side : ∀ p q : ℕ, N ≤ p → ∀ a ∈ (dyadicCompactPrefix q : Set (Option ℕ)),
        ptSetDist dyadicOptionDist a (dyadicCompactPrefix p) ≤ 1 + (1 / 2 : ℝ) ^ N := by
      intro p q hp a ha; rcases (Set.mem_image _ _ _).mp ha with ⟨i, _, rfl⟩
      by_cases hip : i ≤ p
      · have hmem : some i ∈ (dyadicCompactPrefix p : Set (Option ℕ)) :=
          ⟨i, Set.mem_Iic.mpr hip, rfl⟩
        exact ((hd.ptSetDist_le_of_mem (some i) hmem).trans_eq
          (dyadicOptionDist_self (some i))).trans (by linarith [half_pow_pos N])
      · have hmem : some p ∈ (dyadicCompactPrefix p : Set (Option ℕ)) :=
          ⟨p, Set.mem_Iic.mpr le_rfl, rfl⟩
        have hlt_p : p < i := Nat.lt_of_not_ge hip
        have hne : some i ≠ some p := fun h ↦ hlt_p.ne' (Option.some.inj h)
        have hdist : dyadicOptionDist (some i) (some p) = 1 + (1 / 2 : ℝ) ^ p := by
          simp [dyadicOptionDist_def, hne, min_eq_right hlt_p.le]
        exact (hd.ptSetDist_le_of_mem (some i) hmem).trans
          (hdist.le.trans (add_le_add le_rfl (half_pow_anti hp)))
    have hm_cb := (dyadicCompactPrefix m).isClosedBoundedSet hd
    have hn_cb := (dyadicCompactPrefix n).isClosedBoundedSet hd
    have hle : hausdorffDist dyadicOptionDist
        (dyadicCompactPrefix m) (dyadicCompactPrefix n) ≤ 1 + (1 / 2 : ℝ) ^ N :=
      (hd.hausdorffDist_le_iff hm_cb.nonempty hm_cb.isBoundedSet
        hn_cb.nonempty hn_cb.isBoundedSet).mpr ⟨hle_side n m hn, hle_side m n hm⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith
  rcases hcomp dyadicCompactPrefix 1 hlim with ⟨K, hconv, _⟩
  let _ : TopologicalSpace (Option ℕ) := hsTopology dyadicOptionDist
  have _ : DiscreteTopology (Option ℕ) := discreteTopology_hsTopology_dyadicOptionDist
  have hKfin : (K : Set (Option ℕ)).Finite :=
    isCompact_iff_finite.mp (isCompactSet_iff.mp K.isCompactSet)
  have hSfin : ({k : ℕ | some k ∈ (K : Set (Option ℕ))}).Finite :=
    hKfin.preimage fun _ _ _ _ h ↦ Option.some.inj h
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ k : ℕ, some k ∈ (K : Set (Option ℕ)) → k < n₀ :=
    let ⟨B, hB⟩ := hSfin.bddAbove; ⟨B + 1, fun k hk ↦ Nat.lt_succ_of_le (hB hk)⟩
  have hpt : 1 + (1 / 2 : ℝ) ^ n₀ ≤ ptSetDist dyadicOptionDist (some n₀) K := by
    rw [hd.le_ptSetDist_iff K.nonempty]; intro y hy
    cases y with
    | none => simp [dyadicOptionDist_def]
    | some k =>
      have hk := hn₀ k hy; have hne : some n₀ ≠ some k := fun h ↦ hk.ne' (Option.some.inj h)
      have hd_val : dyadicOptionDist (some n₀) (some k) = 1 + (1 / 2 : ℝ) ^ k := by
        simp [dyadicOptionDist_def, hne, min_eq_right hk.le]
      rw [hd_val]; exact add_le_add le_rfl (half_pow_anti hk.le)
  rw [convergesToSelf_iff, Metric.tendsto_atTop] at hconv
  rcases hconv ((1 / 2 : ℝ) ^ n₀) (half_pow_pos n₀) with ⟨N, hN⟩; let n : ℕ := max N n₀
  have hn_mem : some n₀ ∈ (dyadicCompactPrefix n : Set (Option ℕ)) :=
    ⟨n₀, Set.mem_Iic.mpr (le_max_right N n₀), rfl⟩
  have hn_bdd := ((dyadicCompactPrefix n).isClosedBoundedSet hd).isBoundedSet
  have hbig : 1 + (1 / 2 : ℝ) ^ n₀ ≤
      hausdorffDist dyadicOptionDist (dyadicCompactPrefix n) K :=
    hpt.trans (hd.ptSetDist_le_hausdorffDist hn_bdd K.nonempty hn_mem)
  have hlt := hN n (le_max_left N n₀)
  rw [hausdorffDist_dyadic_self_eq_one K, Real.dist_eq,
    abs_of_nonneg (by linarith [half_pow_pos n₀])] at hlt
  linarith

/-- Under the literal Definition 1.4 topology `paperTopology`, Theorem 1.14's hyperspace
construction fails even when $(X, \delta)$ is self-complete: on $(\mathbb{N},
\mathrm{expSkewDist})$, `Set.univ` is `IsPaperCompact`, yet point-to-set distances
$\delta(n + 1, \mathbb{N}) \ge 2^n$ are unbounded above, so $\sigma_\delta(\mathbb{N}, \mathbb{N})$
is not finite-valued and the totalized real `hausdorffDist` returns `0` despite $\delta(0, 0) = 1
> 0$. -/
theorem erratum5_thm114_paperCompact_unbounded :
    IsDislocatedMetric expSkewDist ∧ IsSelfComplete expSkewDist ∧
      IsPaperCompact expSkewDist (Set.univ : Set ℕ) ∧
      ¬ BddAbove ((fun x : ℕ ↦ ptSetDist expSkewDist x (Set.univ : Set ℕ)) '' Set.univ) ∧
      hausdorffDist expSkewDist (Set.univ : Set ℕ) (Set.univ : Set ℕ) = 0 := by
  have hd := isDislocatedMetric_expSkewDist
  have hpt : ∀ n : ℕ, (2 : ℝ) ^ n ≤ ptSetDist expSkewDist (n + 1) (Set.univ : Set ℕ) := by
    intro n
    rw [hd.le_ptSetDist_iff Set.univ_nonempty]
    intro y _
    by_cases hy : n + 1 = y
    · subst hy; rw [expSkewDist_self, pow_succ']
      linarith [one_le_pow₀ (a := (2 : ℝ)) (n := n) (by norm_num)]
    · rw [expSkewDist_of_ne hy]
      have hnp1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := pow_succ' 2 n
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rcases Nat.lt_or_gt_of_ne hy with hlt | hgt
      · have hpow : (2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ y := pow_le_pow_right₀ (by norm_num) hlt
        rw [pow_succ', pow_succ'] at hpow
        rw [hnp1, abs_of_neg (by linarith)]
        linarith
      · have hle : y ≤ n := Nat.lt_succ_iff.mp hgt
        have hpow : (2 : ℝ) ^ y ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hle
        rw [hnp1, abs_of_nonneg (by linarith)]
        linarith
  have hunbdd :
      ¬ BddAbove ((fun x : ℕ ↦ ptSetDist expSkewDist x (Set.univ : Set ℕ)) '' Set.univ) := by
    rintro ⟨B, hB⟩
    have hnat : ∀ n : ℕ, (n : ℝ) ≤ B := fun n ↦ by
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      exact h1.trans ((hpt n).trans (hB ⟨n + 1, Set.mem_univ _, rfl⟩))
    rcases exists_nat_gt B with ⟨N, hN⟩
    linarith [hnat N]
  refine ⟨hd, isSelfComplete_expSkewDist, erratum3_thm19_paperCompact_not_bounded.2.2.1, hunbdd, ?_⟩
  rw [hausdorffDist_self_eq_sigmaDist, sigmaDist_def, Real.sSup_of_not_bddAbove hunbdd]

/-- Monotonicity of $\sigma_\delta$ in its second argument on $\mathcal{B}(X)$. -/
theorem lem115_i_sigmaDist_mono_right {X : Type*} {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {R S U : ClosedBoundedSubsets δ} (hSU : (S : Set X) ⊆ U) :
    sigmaDist δ R U ≤ sigmaDist δ R S :=
  hd.sigmaDist_mono_right R.nonempty R.isBoundedSet S.nonempty hSU

/-- Left union law for $\sigma_\delta$ on $\mathcal{B}(X)$. -/
theorem lem115_ii_sigmaDist_union_left {X : Type*} {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (R S U : ClosedBoundedSubsets δ) :
    sigmaDist δ ((R : Set X) ∪ S) U = max (sigmaDist δ R U) (sigmaDist δ S U) :=
  hd.sigmaDist_union_left R.nonempty R.isBoundedSet S.nonempty S.isBoundedSet U.nonempty

/-- Union inequality for $H_\delta$ on $\mathcal{B}(X)$. -/
theorem lem115_iii_hausdorffDist_union_le {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (R S U V : ClosedBoundedSubsets δ) :
    hausdorffDist δ ((R : Set X) ∪ S) ((U : Set X) ∪ V) ≤
      max (hausdorffDist δ R U) (hausdorffDist δ S V) :=
  hd.hausdorffDist_union_le R.nonempty R.isBoundedSet S.nonempty S.isBoundedSet
    U.nonempty U.isBoundedSet V.nonempty V.isBoundedSet

/-- A $\tau_\delta^{\mathrm{HS}}$-continuous mapping maps $\mathcal{C}(X)$ into $\mathcal{C}(X)$. -/
theorem thm117_1_maps_compactSubsets {X : Type*} {δ : X → X → ℝ} {f : X → X}
    (hf : @Continuous X X (hsTopology δ) (hsTopology δ) f) (U : CompactSubsets δ) :
    IsCompactNonemptySet δ (f '' (U : Set X)) :=
  (CompactSubsets.image f hf U).isCompactNonemptySet

/-- Without assuming continuity separately, every generalized contraction pair on a dislocated
metric space maps $\mathcal{C}(X)$ into $\mathcal{C}(X)$. -/
theorem thm117_1_maps_compactSubsets_of_isGenContractionPair {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f g : X → X} (hfg : IsGenContractionPair δ α f g)
    (U : CompactSubsets δ) :
    IsCompactNonemptySet δ (f '' (U : Set X)) ∧ IsCompactNonemptySet δ (g '' (U : Set X)) :=
  ⟨thm117_1_maps_compactSubsets (hd.continuous_hsTopology_left_of_isGenContractionPair hfg) U,
    thm117_1_maps_compactSubsets (hd.continuous_hsTopology_right_of_isGenContractionPair hfg) U⟩

/-- A generalized contraction pair $(f, g)$ on $(X, \delta)$ satisfies
$H_\delta(f(U), g(V)) \le \alpha\,H_\delta(U, V)$ on $\mathcal{C}(X)$. -/
theorem thm117_2_hausdorffDist_image_le {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f g : X → X} (hfg : IsGenContractionPair δ α f g)
    (U V : CompactSubsets δ) :
    hausdorffDist δ (f '' (U : Set X)) (g '' (V : Set X)) ≤ α * hausdorffDist δ U V :=
  hd.hausdorffDist_image_le_of_isGenContractionPair hfg U V

/-- Continuous maps forming a generalized contraction pair on $(X, \delta)$ induce a generalized
contraction pair on $(\mathcal{C}(X), H_\delta)$. -/
theorem thm117_2_isGenContractionPair_compactSubsets {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f g : X → X}
    (hf : @Continuous X X (hsTopology δ) (hsTopology δ) f)
    (hg : @Continuous X X (hsTopology δ) (hsTopology δ) g)
    (hfg : IsGenContractionPair δ α f g) :
    IsGenContractionPair (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) α
      (CompactSubsets.image f hf) (CompactSubsets.image g hg) :=
  ⟨hfg.nonneg, hfg.lt_one, fun U V ↦ hd.hausdorffDist_image_le_of_isGenContractionPair hfg U V⟩

/-- In the Hitzler–Seda topology `hsTopology δ`, continuity follows automatically from
`IsGenContractionPair`, inducing the hyperspace contraction pair on $(\mathcal{C}(X), H_\delta)$. -/
theorem thm117_2_isGenContractionPair_compactSubsets_auto {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f g : X → X} (hfg : IsGenContractionPair δ α f g) :
    IsGenContractionPair (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) α
      (CompactSubsets.image f (hd.continuous_hsTopology_left_of_isGenContractionPair hfg))
      (CompactSubsets.image g (hd.continuous_hsTopology_right_of_isGenContractionPair hfg)) :=
  hd.isGenContractionPair_compactSubsets_image hfg

end HyperspaceTheorems

end Papers.arxiv_2306_00729
