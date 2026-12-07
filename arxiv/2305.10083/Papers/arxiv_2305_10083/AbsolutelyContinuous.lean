module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2305_10083.Balance

import Papers.arxiv_2305_10083.KDS
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const

/-!
# Countable Partition Characterization of Exchangeable MVPSs under Absolute Continuity

This module formalizes countable measurable partitions and the characterization in Sariev and Savov
(`arXiv:2305.10083v4`) of exchangeable measure-valued Pólya urn sequences (MVPS) whose replacement
kernel fibers are $\nu$-almost everywhere absolutely continuous with respect to the base probability
measure $\nu$, together with the specialization to discrete base measures:

1. **Countable measurable partitions**: `IsCountableMeasurablePartition`, the conditional kernel
   `partitionCondMeasure`, the generated $\sigma$-algebra `partitionSigma`, the proper regular
   conditional distribution `partitionRCDKernel`, and the cell-index label map `partitionLabel`.
2. **Countable partition theorem**: every exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard
   Borel space with $R_x \ll \nu$ for $\nu$-a.e. $x$ admits a countable measurable partition
   $(D_k)_{k \in \mathbb{N}}$ of $\mathbb{X}$ such that
   $\mathrm{normalizeKernel}\,R\,x = \sum_k \mathbb{1}_{D_k}(x)\,\nu(\cdot \mid D_k)$ for
   $\nu$-a.e. $x$, together with the regular-conditional-distribution converse and full
   exchangeability equivalence.
3. **Discrete base measures**: every exchangeable MVPS whose base measure $\nu$ is concentrated on
   a countable subset satisfies $R_x \ll \nu$ for $\nu$-a.e. $x$ (and at every positive-mass atom
   of $\nu$), and therefore admits a countable measurable partition representation.

## Main declarations

- `Papers.arxiv_2305_10083.IsCountableMeasurablePartition`,
  `Papers.arxiv_2305_10083.partitionCondMeasure`,
  `Papers.arxiv_2305_10083.partitionSigma`,
  `Papers.arxiv_2305_10083.partitionRCDKernel`,
  `Papers.arxiv_2305_10083.partitionLabel`:
  countable measurable partitions, partition conditional kernel, generated $\sigma$-algebra, proper
  regular conditional distribution, and measurable cell-index label map.
- `Papers.arxiv_2305_10083.IsMVPS.exists_partition_of_exchangeable_of_ae_absolutelyContinuous`,
  `Papers.arxiv_2305_10083.IsMVPS.ae_absolutelyContinuous_of_partition`,
  `Papers.arxiv_2305_10083.IsMVPS.ae_absolutelyContinuous_iff_exists_partition_of_exchangeable`,
  `Papers.arxiv_2305_10083.IsMVPS.exchangeable_of_isBalanced_of_partition`,
  `Papers.arxiv_2305_10083.IsMVPS.exchangeable_iff_exists_partition_of_ae_absolutelyContinuous`:
  countable partition characterization under $\nu$-almost-everywhere absolute continuity.
- `Papers.arxiv_2305_10083.IsMVPS.ae_absolutelyContinuous_of_exchangeable_of_countable_support`,
  `Papers.arxiv_2305_10083.IsMVPS.exists_partition_of_exchangeable_of_countable_support`:
  automatic absolute continuity and partition representation for discrete base measures.

## Source correspondence

- Section 3.2, Theorem 3.10, Equation (3.3), and the Section 4 proof of Theorem 3.10 in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`).
- Example 3.12 (discrete base measure) in `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`).
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_10083

/-! ### 1. Countable Measurable Partitions, Conditional Kernel, and Proper RCD -/

section PartitionInfrastructure

variable {𝕏 : Type*} [m𝕏 : MeasurableSpace 𝕏]

/-- A countable family $D : \mathbb{N} \to \mathrm{Set}\,\mathbb{X}$ is a **countable measurable
partition** of $\mathbb{X}$ if every cell $D_k$ is measurable, the cells are pairwise disjoint, and
their union covers $\mathbb{X}$. -/
def IsCountableMeasurablePartition (D : ℕ → Set 𝕏) : Prop :=
  (∀ k, MeasurableSet (D k)) ∧ Pairwise (Disjoint on D) ∧ (⋃ k, D k) = Set.univ

/-- Unfolding formula for `IsCountableMeasurablePartition`. -/
lemma isCountableMeasurablePartition_def (D : ℕ → Set 𝕏) :
    IsCountableMeasurablePartition D =
      ((∀ k, MeasurableSet (D k)) ∧ Pairwise (Disjoint on D) ∧ (⋃ k, D k) = Set.univ) := by
  rfl

/-- Logical characterization of `IsCountableMeasurablePartition`. -/
@[grind =]
lemma isCountableMeasurablePartition_iff {D : ℕ → Set 𝕏} :
    IsCountableMeasurablePartition D ↔
      (∀ k, MeasurableSet (D k)) ∧ Pairwise (Disjoint on D) ∧ (⋃ k, D k) = Set.univ := by
  rfl

namespace IsCountableMeasurablePartition

variable {D : ℕ → Set 𝕏}

/-- Measurability of the $k$-th cell of a countable measurable partition. -/
lemma measurableSet (hD : IsCountableMeasurablePartition D) (k : ℕ) : MeasurableSet (D k) :=
  hD.1 k

/-- Pairwise disjointness of the cells of a countable measurable partition. -/
lemma pairwise_disjoint (hD : IsCountableMeasurablePartition D) : Pairwise (Disjoint on D) :=
  hD.2.1

/-- Exhaustiveness of the cells of a countable measurable partition. -/
lemma iUnion_eq_univ (hD : IsCountableMeasurablePartition D) : (⋃ k, D k) = Set.univ :=
  hD.2.2

/-- Every point $x \in \mathbb{X}$ belongs to at least one cell $D_k$. -/
lemma exists_mem (hD : IsCountableMeasurablePartition D) (x : 𝕏) : ∃ k, x ∈ D k :=
  mem_iUnion.mp (hD.iUnion_eq_univ.symm ▸ mem_univ x)

/-- Uniqueness of the cell index containing $x \in \mathbb{X}$. -/
lemma eq_of_mem (hD : IsCountableMeasurablePartition D) {x : 𝕏} {j k : ℕ}
    (hj : x ∈ D j) (hk : x ∈ D k) : j = k :=
  by_contra fun hne ↦ Set.disjoint_left.mp (hD.pairwise_disjoint hne) hj hk

end IsCountableMeasurablePartition

/-- The **partition conditional measure** $\sum_{k=0}^\infty \mathbb{1}_{D_k}(x)\,\nu(\cdot \mid
D_k)$ associated with a base measure $\nu$ and a sequence of sets $D : \mathbb{N} \to
\mathrm{Set}\,\mathbb{X}$. -/
def partitionCondMeasure (ν : Measure 𝕏) (D : ℕ → Set 𝕏) (x : 𝕏) : Measure 𝕏 :=
  Measure.sum fun k ↦ (D k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x • ProbabilityTheory.cond ν (D k)

/-- Unfolding formula for `partitionCondMeasure`. -/
lemma partitionCondMeasure_def (ν : Measure 𝕏) (D : ℕ → Set 𝕏) (x : 𝕏) :
    partitionCondMeasure ν D x =
      Measure.sum fun k ↦
        (D k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x • ProbabilityTheory.cond ν (D k) := by
  rfl

/-- Evaluation of `partitionCondMeasure` on a point $x \in D_k$ of a countable measurable
partition. -/
theorem partitionCondMeasure_of_mem (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) {k : ℕ} {x : 𝕏} (hx : x ∈ D k) :
    partitionCondMeasure ν D x = ProbabilityTheory.cond ν (D k) := by
  ext B hB
  rw [partitionCondMeasure_def, Measure.sum_apply _ hB]
  have hterm (j : ℕ) :
      ((D j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x • ProbabilityTheory.cond ν (D j)) B =
        if j = k then ProbabilityTheory.cond ν (D k) B else 0 := by
    by_cases hjk : j = k
    · subst hjk; simp [hx]
    · have hnot : x ∉ D j := fun hxj ↦ hjk (hD.eq_of_mem hxj hx)
      simp [hjk, hnot]
  simp_rw [hterm, tsum_ite_eq]

/-- Total-probability decomposition of any finite measure $\mu$ along a countable measurable
partition: $\mu = \sum_{k=0}^\infty \mu(D_k)\,\mu(\cdot \mid D_k)$. -/
theorem measure_eq_sum_cond_of_partition (μ : Measure 𝕏) [IsFiniteMeasure μ] {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) :
    μ = Measure.sum fun k ↦ μ (D k) • ProbabilityTheory.cond μ (D k) := by
  ext B hB
  conv_lhs =>
    rw [show B = ⋃ k, D k ∩ B by rw [← Set.iUnion_inter, hD.iUnion_eq_univ, Set.univ_inter],
      measure_iUnion (fun i j hij ↦ (hD.pairwise_disjoint hij).mono inter_subset_left
        inter_subset_left) (fun k ↦ (hD.measurableSet k).inter hB)]
  rw [Measure.sum_apply _ hB]
  refine tsum_congr fun k ↦ ?_
  rw [smul_apply, smul_eq_mul, ProbabilityTheory.cond_apply (hD.measurableSet k)]
  by_cases h0 : μ (D k) = 0
  · simp [h0, measure_mono_null inter_subset_left h0]
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top μ (D k)), one_mul]

/-- Almost-everywhere positive-cell membership: for a finite measure $\nu$ and a countable
measurable partition $D$, $\nu$-almost every $x$ lies in a cell $D_k$ with $0 < \nu(D_k)$. -/
theorem IsCountableMeasurablePartition.ae_exists_mem_and_measure_pos {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) (ν : Measure 𝕏) :
    ∀ᵐ x ∂ν, ∃ k, x ∈ D k ∧ 0 < ν (D k) := by
  let N : Set 𝕏 := ⋃ k, if ν (D k) = 0 then D k else ∅
  have hN0 : ν N = 0 := by
    refine measure_iUnion_null_iff.mpr fun k ↦ ?_
    split_ifs with hk <;> simp [hk]
  filter_upwards [ae_iff.mpr (show ν {x | ¬ x ∉ N} = 0 by simpa using hN0)] with x hxN
  obtain ⟨k, hxk⟩ := hD.exists_mem x
  refine ⟨k, hxk, pos_iff_ne_zero.mpr fun hk0 ↦ hxN (mem_iUnion.mpr ⟨k, ?_⟩)⟩
  simpa [hk0] using hxk

omit m𝕏 in
/-- The sub-$\sigma$-algebra $\sigma(\{D_k : k \in \mathbb{N}\})$ generated by the cells of $D$. -/
@[instance_reducible]
def partitionSigma (D : ℕ → Set 𝕏) : MeasurableSpace 𝕏 :=
  MeasurableSpace.generateFrom (Set.range D)

/-- Every `partitionSigma D`-measurable set is ambiently measurable when $D$ is a countable
measurable partition. -/
lemma partitionSigma_le {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D) :
    partitionSigma D ≤ m𝕏 := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨k, rfl⟩
  exact hD.measurableSet k

omit m𝕏 in
private lemma measurableSet_partitionSigma_iff {D : ℕ → Set 𝕏}
    (hdisj : Pairwise (Disjoint on D)) (huniv : (⋃ k, D k) = Set.univ) (A : Set 𝕏) :
    MeasurableSet[partitionSigma D] A ↔ ∀ k, D k ⊆ A ∨ Disjoint (D k) A := by
  classical
  let mAtom : MeasurableSpace 𝕏 :=
    { MeasurableSet' := fun S ↦ ∀ k, D k ⊆ S ∨ Disjoint (D k) S
      measurableSet_empty := fun _ ↦ Or.inr (disjoint_empty _)
      measurableSet_compl := fun S hS k ↦ (hS k).elim
        (fun hsub ↦ Or.inr (disjoint_compl_right.mono_left hsub))
        (fun hd ↦ Or.inl (subset_compl_iff_disjoint_right.mpr hd))
      measurableSet_iUnion := fun f hf k ↦ by
        by_cases hex : ∃ n, D k ⊆ f n
        · obtain ⟨n, hn⟩ := hex
          exact Or.inl (hn.trans (subset_iUnion f n))
        · push Not at hex
          exact Or.inr (Set.disjoint_iUnion_right.mpr fun n ↦
            (hf n k).resolve_left (hex n)) }
  have hle : partitionSigma D ≤ mAtom := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨j, rfl⟩ k
    by_cases hkj : k = j
    · subst hkj; exact Or.inl Subset.rfl
    · exact Or.inr (hdisj hkj)
  constructor
  · exact fun hA ↦ hle A hA
  · intro hA
    have hA_eq : A = ⋃ k, if D k ⊆ A then D k else ∅ := by
      ext x
      simp only [mem_iUnion]
      constructor
      · intro hxA
        obtain ⟨k, hxk⟩ := mem_iUnion.mp (huniv.symm ▸ mem_univ x)
        rcases hA k with hsub | hd
        · exact ⟨k, by simp [hsub, hxk]⟩
        · exact (Set.disjoint_left.mp hd hxk hxA).elim
      · rintro ⟨k, hxk⟩
        split_ifs at hxk with hsub
        · exact hsub hxk
        · cases hxk
    rw [hA_eq]
    refine @MeasurableSet.iUnion 𝕏 ℕ (partitionSigma D) _ _ fun k ↦ ?_
    split_ifs
    · exact MeasurableSpace.measurableSet_generateFrom ⟨k, rfl⟩
    · exact @MeasurableSet.empty 𝕏 (partitionSigma D)

/-- The **proper regular conditional distribution kernel** associated with a probability measure
$\nu$ and a countable measurable partition $D$, agreeing with `partitionCondMeasure ν D` on every
cell of positive $\nu$-measure and defaulting to $\nu$ on $\nu$-null cells. -/
def partitionRCDKernel (ν : Measure 𝕏) (D : ℕ → Set 𝕏)
    (hD : IsCountableMeasurablePartition D) : Kernel[partitionSigma D, m𝕏] 𝕏 𝕏 :=
  @Kernel.mk 𝕏 𝕏 (partitionSigma D) m𝕏
    (fun x ↦ by
      classical exact if ∃ k, x ∈ D k ∧ ν (D k) ≠ 0 then partitionCondMeasure ν D x else ν)
    (fun S _ ↦ by
      classical
      rw [measurableSet_partitionSigma_iff hD.pairwise_disjoint hD.iUnion_eq_univ]
      intro k
      let c : Measure 𝕏 := if ν (D k) ≠ 0 then ProbabilityTheory.cond ν (D k) else ν
      have hck (x : 𝕏) (hxk : x ∈ D k) :
          (if ∃ j, x ∈ D j ∧ ν (D j) ≠ 0 then partitionCondMeasure ν D x else ν) = c := by
        have hex_iff : (∃ j, x ∈ D j ∧ ν (D j) ≠ 0) ↔ ν (D k) ≠ 0 :=
          ⟨fun ⟨j, hxj, hνj⟩ ↦ hD.eq_of_mem hxj hxk ▸ hνj, fun hνk ↦ ⟨k, hxk, hνk⟩⟩
        dsimp only [c]
        by_cases hνk : ν (D k) ≠ 0
        · rw [ite_eq_left (hex_iff.mpr hνk), ite_eq_left hνk,
            partitionCondMeasure_of_mem ν (D := D) (k := k) hD hxk]
        · rw [ite_eq_right (mt hex_iff.mp hνk), ite_eq_right hνk]
      by_cases hcS : c ∈ S
      · exact Or.inl fun x hxk ↦ by simpa [mem_preimage, hck x hxk] using hcS
      · exact Or.inr (Set.disjoint_left.mpr fun x hxk hxS ↦
          hcS (by simpa [hck x hxk] using hxS)))

/-- Evaluation of `partitionRCDKernel` on $x \in D_k$ with $\nu(D_k) \ne 0$. -/
lemma partitionRCDKernel_of_mem_of_ne_zero (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) {k : ℕ} {x : 𝕏} (hx : x ∈ D k)
    (hνk : ν (D k) ≠ 0) :
    partitionRCDKernel ν D hD x = ProbabilityTheory.cond ν (D k) := by
  classical
  change (if ∃ j, x ∈ D j ∧ ν (D j) ≠ 0 then partitionCondMeasure ν D x else ν) = _
  rw [ite_eq_left ⟨k, hx, hνk⟩, partitionCondMeasure_of_mem ν (D := D) (k := k) hD hx]

/-- Evaluation of `partitionRCDKernel` on $x \in D_k$ with $\nu(D_k) = 0$. -/
lemma partitionRCDKernel_of_mem_of_eq_zero (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) {k : ℕ} {x : 𝕏} (hx : x ∈ D k)
    (hνk : ν (D k) = 0) :
    partitionRCDKernel ν D hD x = ν := by
  classical
  change (if ∃ j, x ∈ D j ∧ ν (D j) ≠ 0 then partitionCondMeasure ν D x else ν) = _
  exact ite_eq_right fun ⟨j, hxj, hνj⟩ ↦ hνj (hD.eq_of_mem hxj hx ▸ hνk)

/-- `partitionRCDKernel ν D hD` is a Markov kernel whenever $\nu$ is a probability measure. -/
instance isMarkovKernel_partitionRCDKernel (ν : Measure 𝕏) [IsProbabilityMeasure ν]
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D) :
    IsMarkovKernel (partitionRCDKernel ν D hD) :=
  ⟨fun x ↦ by
    obtain ⟨k, hxk⟩ := hD.exists_mem x
    by_cases hνk : ν (D k) = 0
    · rw [partitionRCDKernel_of_mem_of_eq_zero ν hD hxk hνk]; infer_instance
    · rw [partitionRCDKernel_of_mem_of_ne_zero ν hD hxk hνk]
      exact ProbabilityTheory.cond_isProbabilityMeasure hνk⟩

/-- Almost-everywhere agreement of `partitionRCDKernel` with `partitionCondMeasure`. -/
theorem ae_partitionRCDKernel_eq_partitionCondMeasure (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) :
    ∀ᵐ x ∂ν, partitionRCDKernel ν D hD x = partitionCondMeasure ν D x := by
  filter_upwards [hD.ae_exists_mem_and_measure_pos ν] with x ⟨k, hxk, hpos⟩
  rw [partitionRCDKernel_of_mem_of_ne_zero ν hD hxk hpos.ne',
    partitionCondMeasure_of_mem ν (D := D) (k := k) hD hxk]

/-- `partitionRCDKernel ν D hD` is a regular conditional distribution of $\nu$ given
`partitionSigma D`. -/
theorem isRegularCondDist_partitionRCDKernel (ν : Measure 𝕏) [IsProbabilityMeasure ν]
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D) :
    ProbabilityTheory.IsRegularCondDist (partitionSigma D) id (partitionRCDKernel ν D hD) ν := by
  let κ := partitionRCDKernel ν D hD
  have h𝒢 : partitionSigma D ≤ m𝕏 := partitionSigma_le hD
  have : SigmaFinite (ν.trim h𝒢) := by
    have : @IsProbabilityMeasure 𝕏 (partitionSigma D) (ν.trim h𝒢) :=
      ⟨by rw [trim_measurableSet_eq h𝒢 (@MeasurableSet.univ 𝕏 (partitionSigma D)), measure_univ]⟩
    infer_instance
  rw [ProbabilityTheory.isRegularCondDist_iff]
  refine ⟨inferInstance, fun B hB ↦ ?_⟩
  let g : 𝕏 → ℝ := fun x ↦ (κ x).real B
  have hg_sm : StronglyMeasurable[partitionSigma D] g :=
    ((@Kernel.measurable_coe 𝕏 𝕏 (partitionSigma D) m𝕏 κ B hB).ennreal_toReal).stronglyMeasurable
  have hg_int : Integrable g ν :=
    Integrable.of_mem_Icc 0 1 (hg_sm.mono h𝒢).aemeasurable
      (Eventually.of_forall fun x ↦ by
        have : IsProbabilityMeasure (κ x) :=
          @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 (partitionSigma D) m𝕏 κ inferInstance x
        exact ⟨measureReal_nonneg, measureReal_le_one⟩)
  change g =ᵐ[ν] ν[B.indicator (fun _ ↦ (1 : ℝ)) | partitionSigma D]
  refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢
    ((integrable_const (1 : ℝ)).indicator hB) (fun _ _ _ ↦ hg_int.integrableOn) ?_
    hg_sm.aestronglyMeasurable
  intro A hA _
  have hAm : MeasurableSet A := h𝒢 A hA
  have hrhs : ∫ x in A, B.indicator (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real (A ∩ B) := by
    rw [← integral_indicator hAm, Set.indicator_indicator, integral_indicator (hAm.inter hB),
      setIntegral_const, smul_eq_mul, mul_one]
  have hlint : ∫⁻ x in A, κ x B ∂ν = ν (A ∩ B) := by
    have hA_split : A = ⋃ k, A ∩ D k := by
      rw [← Set.inter_iUnion, hD.iUnion_eq_univ, Set.inter_univ]
    have hAB_split : A ∩ B = ⋃ k, (A ∩ D k) ∩ B := by
      rw [← Set.iUnion_inter, ← hA_split]
    have hdisjA : Pairwise (Disjoint on fun k ↦ A ∩ D k) :=
      fun i j hij ↦ (hD.pairwise_disjoint hij).mono inter_subset_right inter_subset_right
    have hmA (k : ℕ) : MeasurableSet (A ∩ D k) := hAm.inter (hD.measurableSet k)
    conv_lhs => rw [hA_split, lintegral_iUnion hmA hdisjA]
    rw [hAB_split, measure_iUnion
      (fun i j hij ↦ (hdisjA hij).mono inter_subset_left inter_subset_left)
      (fun k ↦ (hmA k).inter hB)]
    refine tsum_congr fun k ↦ ?_
    rcases (measurableSet_partitionSigma_iff hD.pairwise_disjoint hD.iUnion_eq_univ A).mp hA k
      with hsub | hdisj_k
    · rw [Set.inter_eq_self_of_subset_right hsub]
      by_cases hνk : ν (D k) = 0
      · simp [Measure.restrict_eq_zero.mpr hνk, measure_mono_null inter_subset_left hνk]
      · have hconst : ∀ x ∈ D k, κ x B = (ν (D k))⁻¹ * ν (D k ∩ B) := fun x hxk ↦ by
          dsimp only [κ]
          rw [partitionRCDKernel_of_mem_of_ne_zero ν hD hxk hνk,
            ProbabilityTheory.cond_apply (hD.measurableSet k)]
        rw [setLIntegral_congr_fun (hD.measurableSet k) hconst, setLIntegral_const,
          mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hνk (measure_ne_top ν (D k)), one_mul]
    · have hempty : A ∩ D k = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj_k.symm
      simp [hempty]
  have hlhs : ∫ x in A, g x ∂ν = ν.real (A ∩ B) := by
    have hm_coe : Measurable fun x ↦ κ x B :=
      (@Kernel.measurable_coe 𝕏 𝕏 (partitionSigma D) m𝕏 κ B hB).mono h𝒢 le_rfl
    have hto : ∫ x in A, g x ∂ν = (∫⁻ x in A, κ x B ∂ν).toReal := by
      dsimp only [g]
      simp_rw [measureReal_def]
      exact integral_toReal hm_coe.aemeasurable.restrict (Eventually.of_forall fun x ↦ by
        have : IsProbabilityMeasure (κ x) :=
          @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 (partitionSigma D) m𝕏 κ inferInstance x
        exact measure_lt_top (κ x) B)
    rw [hto, hlint, measureReal_def]
  exact hlhs.trans hrhs.symm

/-- Almost-everywhere properness of `partitionRCDKernel`: for $\nu$-almost every $x \in \mathbb{X}$
and every $A \in \mathrm{partitionSigma}\,D$, $\kappa_D(x)(A) = \delta_x(A)$. -/
theorem ae_proper_partitionRCDKernel (ν : Measure 𝕏) [IsFiniteMeasure ν] {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) :
    ∀ᵐ x ∂ν, ∀ A : Set 𝕏, MeasurableSet[partitionSigma D] A →
      partitionRCDKernel ν D hD x A = Measure.dirac x A := by
  have h𝒢 : partitionSigma D ≤ m𝕏 := partitionSigma_le hD
  filter_upwards [hD.ae_exists_mem_and_measure_pos ν] with x ⟨k, hxk, hpos⟩ A hA
  have hAm : MeasurableSet A := h𝒢 A hA
  rw [partitionRCDKernel_of_mem_of_ne_zero ν hD hxk hpos.ne',
    ProbabilityTheory.cond_apply (hD.measurableSet k), Measure.dirac_apply' x hAm]
  rcases (measurableSet_partitionSigma_iff hD.pairwise_disjoint hD.iUnion_eq_univ A).mp hA k
    with hsub | hdisj_k
  · rw [Set.inter_eq_self_of_subset_left hsub,
      ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top ν (D k)),
      indicator_of_mem (hsub hxk), Pi.one_apply]
  · have hnot : x ∉ A := Set.disjoint_left.mp hdisj_k hxk
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj_k, measure_empty, mul_zero,
      indicator_of_notMem hnot]

/-- The **cell-index label map** $\mathbb{X} \to \mathbb{N}$ of a countable measurable partition
$D$, sending each $x \in \mathbb{X}$ to the unique index $k \in \mathbb{N}$ with $x \in D_k$. -/
def partitionLabel (D : ℕ → Set 𝕏) (hD : IsCountableMeasurablePartition D) (x : 𝕏) : ℕ :=
  Classical.choose (hD.exists_mem x)

/-- Every $x \in \mathbb{X}$ lies in $D_{\mathrm{partitionLabel}\,D\,hD\,x}$. -/
lemma mem_of_partitionLabel (D : ℕ → Set 𝕏) (hD : IsCountableMeasurablePartition D) (x : 𝕏) :
    x ∈ D (partitionLabel D hD x) :=
  Classical.choose_spec (hD.exists_mem x)

/-- Characterization of `partitionLabel`: `partitionLabel D hD x = k` if and only if $x \in D_k$. -/
@[simp]
theorem partitionLabel_eq_iff_mem {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (x : 𝕏) (k : ℕ) :
    partitionLabel D hD x = k ↔ x ∈ D k :=
  ⟨fun heq ↦ heq ▸ mem_of_partitionLabel D hD x,
    fun hxk ↦ hD.eq_of_mem (mem_of_partitionLabel D hD x) hxk⟩

/-- The preimage of $\{k\}$ under `partitionLabel D hD` is $D_k$. -/
@[simp]
lemma preimage_partitionLabel_singleton {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (k : ℕ) :
    partitionLabel D hD ⁻¹' {k} = D k := by
  ext x; simp

/-- Measurability of `partitionLabel D hD`. -/
@[fun_prop]
theorem measurable_partitionLabel {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D) :
    Measurable (partitionLabel D hD) := fun S _ ↦ by
  classical
  rw [show partitionLabel D hD ⁻¹' S = ⋃ k : ℕ, if k ∈ S then D k else ∅ by
    ext x; simp only [mem_preimage, mem_iUnion]
    exact ⟨fun hx ↦ ⟨partitionLabel D hD x, by simp [hx, mem_of_partitionLabel]⟩,
      fun ⟨k, hk⟩ ↦ by
        split_ifs at hk with hkS
        · exact (partitionLabel_eq_iff_mem hD x k).mpr hk ▸ hkS
        · cases hk⟩]
  exact MeasurableSet.iUnion fun k ↦ by
    split_ifs
    · exact hD.measurableSet k
    · exact MeasurableSet.empty

/-- Pushing any measure $\mu$ on $\mathbb{X}$ forward along `partitionLabel D hD` yields the atomic
measure $\sum_{k=0}^\infty \mu(D_k)\,\delta_k$ on $\mathbb{N}$. -/
theorem map_partitionLabel_eq_sum_dirac (μ : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) :
    μ.map (partitionLabel D hD) = Measure.sum fun k ↦ μ (D k) • Measure.dirac k := by
  refine Measure.ext_of_singleton fun r ↦ ?_
  rw [Measure.map_apply (measurable_partitionLabel hD) (measurableSet_singleton r),
    preimage_partitionLabel_singleton, Measure.sum_apply _ (measurableSet_singleton r)]
  have hterm (k : ℕ) :
      (μ (D k) • Measure.dirac k) {r} = if k = r then μ (D r) else 0 := by
    by_cases hkr : k = r
    · subst hkr; simp
    · simp [hkr]
  simp_rw [hterm, tsum_ite_eq]

end PartitionInfrastructure

/-! ### 2. Countable Partition Characterization under Absolute Continuity -/

section AbsolutelyContinuousMain

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

private lemma compProd_absolutelyContinuous_prod_of_ae {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    {K : Kernel 𝕏 𝕏} [IsMarkovKernel K] (hac : ∀ᵐ x ∂ν, K x ≪ ν) :
    ν ⊗ₘ K ≪ ν.prod ν := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_
  rw [Measure.prod_apply hN, lintegral_eq_zero_iff (measurable_measure_prodMk_left hN)] at hN0
  rw [Measure.compProd_apply hN, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN)]
  filter_upwards [hac, hN0] with x hx_ac hx0
  exact hx_ac hx0

private lemma exists_joint_density_of_ae_absolutelyContinuous [CountablyGenerated 𝕏]
    {ν : Measure 𝕏} [IsProbabilityMeasure ν] {K : Kernel 𝕏 𝕏} [IsMarkovKernel K]
    (hac : ∀ᵐ x ∂ν, K x ≪ ν) :
    ∃ r : 𝕏 × 𝕏 → ℝ≥0∞, Measurable r ∧ (∀ p, r p < ∞) ∧
      ν ⊗ₘ K = (ν.prod ν).withDensity r ∧
      ∀ᵐ x ∂ν, K x = ν.withDensity (fun y ↦ r (x, y)) := by
  have hcomp_ac := compProd_absolutelyContinuous_prod_of_ae hac
  let r₀ : 𝕏 × 𝕏 → ℝ≥0∞ := (ν ⊗ₘ K).rnDeriv (ν.prod ν)
  have hr₀_meas : Measurable r₀ := Measure.measurable_rnDeriv _ _
  let r : 𝕏 × 𝕏 → ℝ≥0∞ := fun p ↦ if r₀ p = ∞ then 0 else r₀ p
  have hr_meas : Measurable r :=
    Measurable.ite (hr₀_meas (measurableSet_singleton ∞)) measurable_const hr₀_meas
  have hr_lt (p : 𝕏 × 𝕏) : r p < ∞ := by
    dsimp only [r]; split_ifs with hp; · exact ENNReal.zero_lt_top
    exact lt_top_iff_ne_top.mpr hp
  have hr_ae : r =ᵐ[ν.prod ν] r₀ :=
    (Measure.rnDeriv_lt_top (ν ⊗ₘ K) (ν.prod ν)).mono fun p hp ↦ by
      dsimp only [r]; rw [ite_eq_right hp.ne]
  have hcomp_eq : ν ⊗ₘ K = (ν.prod ν).withDensity r := by
    rw [withDensity_congr_ae hr_ae, Measure.withDensity_rnDeriv_eq _ _ hcomp_ac]
  have hset_ae (B : Set 𝕏) (hB : MeasurableSet B) :
      ∀ᵐ x ∂ν, K x B = (ν.withDensity (fun y ↦ r (x, y))) B := by
    have hm_rhs : Measurable fun x : 𝕏 ↦ (ν.withDensity (fun y ↦ r (x, y))) B := by
      have h_eq : (fun x : 𝕏 ↦ (ν.withDensity (fun y ↦ r (x, y))) B) =
          fun x ↦ ∫⁻ y, (Set.univ ×ˢ B).indicator r (x, y) ∂ν := by
        ext x; rw [withDensity_apply _ hB, ← lintegral_indicator hB]
        congr 1; ext y; by_cases hy : y ∈ B <;> simp [hy]
      rw [h_eq]; exact (hr_meas.indicator (MeasurableSet.univ.prod hB)).lintegral_prod_right'
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (K.measurable_coe hB) hm_rhs
      fun A hA _ ↦ ?_
    calc ∫⁻ x in A, K x B ∂ν
        = (ν ⊗ₘ K) (A ×ˢ B) := (Measure.compProd_apply_prod hA hB).symm
      _ = ∫⁻ p in A ×ˢ B, r p ∂(ν.prod ν) := by rw [hcomp_eq, withDensity_apply _ (hA.prod hB)]
      _ = ∫⁻ x in A, (∫⁻ y in B, r (x, y) ∂ν) ∂ν := by
          rw [← Measure.prod_restrict, lintegral_prod _ hr_meas.aemeasurable]
      _ = ∫⁻ x in A, (ν.withDensity (fun y ↦ r (x, y))) B ∂ν :=
          setLIntegral_congr_fun hA fun x _ ↦ (withDensity_apply _ hB).symm
  let C₁ : Set (Set 𝕏) := insert Set.univ (countableGeneratingSet 𝕏)
  have hC₁_gen : MeasurableSpace.generateFrom C₁ = m𝕏 := by
    refine le_antisymm (MeasurableSpace.generateFrom_le fun B hB ↦ ?_) ?_
    · exact hB.elim (fun h ↦ h ▸ MeasurableSet.univ) measurableSet_countableGeneratingSet
    · rw [← generateFrom_countableGeneratingSet (α := 𝕏)]
      exact MeasurableSpace.generateFrom_mono (Set.subset_insert Set.univ _)
  let 𝒜 := generateSetAlgebra C₁
  have : Countable 𝒜 :=
    (countable_generateSetAlgebra (countable_countableGeneratingSet.insert Set.univ)).to_subtype
  have h𝒜_meas (B : 𝒜) : MeasurableSet B.1 := by
    rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
    exact MeasurableSpace.measurableSet_generateFrom B.2
  refine ⟨r, hr_meas, hr_lt, hcomp_eq, ?_⟩
  filter_upwards [ae_all_iff.mpr fun B : 𝒜 ↦ hset_ae B.1 (h𝒜_meas B)] with x hx
  have huniv : (ν.withDensity (fun y ↦ r (x, y))) Set.univ = 1 := by
    rw [← hx ⟨Set.univ, self_subset_generateSetAlgebra (Set.mem_insert _ _)⟩, measure_univ]
  have : IsProbabilityMeasure (ν.withDensity (fun y ↦ r (x, y))) := ⟨huniv⟩
  exact ext_of_generate_finite 𝒜
    (by rw [generateFrom_generateSetAlgebra_eq (𝒜 := C₁), hC₁_gen])
    (fun _ h1 _ h2 _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem h1 h2)
    (fun B hB ↦ hx ⟨B, hB⟩) (by rw [measure_univ, huniv])

private lemma measure_eq_of_null_sdiff (μ : Measure 𝕏) {A B : Set 𝕏}
    (hAB : μ (A \ B) = 0) (hBA : μ (B \ A) = 0) :
    μ A = μ B := by
  have hd1 : μ ((A ∪ B) \ A) = 0 := measure_mono_null
    (fun y hy ↦ by rw [Set.mem_sdiff] at hy ⊢; exact ⟨hy.1.resolve_left hy.2, hy.2⟩) hBA
  have hd2 : μ ((A ∪ B) \ B) = 0 := measure_mono_null
    (fun y hy ↦ by rw [Set.mem_sdiff] at hy ⊢; exact ⟨hy.1.resolve_right hy.2, hy.2⟩) hAB
  exact (measure_eq_measure_of_null_sdiff (s := A) (t := A ∪ B) subset_union_left hd1).trans
    (measure_eq_measure_of_null_sdiff (s := B) (t := A ∪ B) subset_union_right hd2).symm

private lemma countable_of_pairwise_disjoint_measure_pos {ν : Measure 𝕏} [IsFiniteMeasure ν]
    {𝒮 : Set (Set 𝕏)} (hm : ∀ S ∈ 𝒮, MeasurableSet S)
    (hdisj : 𝒮.PairwiseDisjoint id) (hpos : ∀ S ∈ 𝒮, 0 < ν S) :
    𝒮.Countable := by
  classical
  have hcov : 𝒮 = ⋃ n : ℕ, {S ∈ 𝒮 | (1 : ℝ) / (n + 1) ≤ ν.real S} := by
    ext S; simp only [mem_iUnion, mem_sep_iff]
    refine ⟨fun hS ↦ ?_, fun ⟨_, hS, _⟩ ↦ hS⟩
    have hr_pos : 0 < ν.real S := ENNReal.toReal_pos (hpos S hS).ne' (measure_ne_top ν S)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ν.real S)
    exact ⟨n, hS, (div_le_iff₀ (by positivity)).mpr
      (by have := (div_lt_iff₀ hr_pos).mp hn; nlinarith)⟩
  rw [hcov]
  refine countable_iUnion fun n ↦ Set.Finite.countable ?_
  by_contra hinf
  let B : ℕ := ⌊ν.real Set.univ * (n + 1)⌋₊ + 1
  obtain ⟨t, ht, ht_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq B
  have hsum_le : (t.card : ℝ) * ((1 : ℝ) / (n + 1)) ≤ ν.real Set.univ := by
    calc (t.card : ℝ) * ((1 : ℝ) / (n + 1)) = ∑ _ ∈ t, (1 : ℝ) / (n + 1) := by simp
      _ ≤ ∑ S ∈ t, ν.real S := Finset.sum_le_sum fun S hS ↦ (ht hS).2
      _ = ν.real (⋃ S ∈ t, S) :=
          (measureReal_biUnion_finset (hdisj.subset fun S hS ↦ (ht hS).1)
            (fun S hS ↦ hm S (ht hS).1)).symm
      _ ≤ ν.real Set.univ := measureReal_mono (subset_univ _)
  have hcard_real : (t.card : ℝ) ≤ ν.real Set.univ * (n + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hsum_le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    rw [mul_assoc, one_div_mul_cancel (by positivity : ((n : ℝ) + 1) ≠ 0), mul_one] at hmul
    exact hmul
  exact not_lt_of_ge (Nat.le_floor hcard_real)
    (ht_card ▸ Nat.lt_succ_self ⌊ν.real Set.univ * (n + 1)⌋₊)

/-- **Countable partition representation under absolute continuity**:
for any exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ such
that $R_x \ll \nu$ for $\nu$-almost every $x \in \mathbb{X}$, there exists a countable measurable
partition $D : \mathbb{N} \to \mathrm{Set}\,\mathbb{X}$ such that
$\mathrm{normalizeKernel}\,R\,x = \mathrm{partitionCondMeasure}\,\nu\,D\,x$ for $\nu$-almost every
$x \in \mathbb{X}$ (and $\nu$-almost every $x$ belongs to a cell $D_k$ with $0 < \nu(D_k)$). -/
theorem IsMVPS.exists_partition_of_exchangeable_of_ae_absolutelyContinuous [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hac : ∀ᵐ x ∂ν, R x ≪ ν) :
    ∃ D : ℕ → Set 𝕏, IsCountableMeasurablePartition D ∧
      (∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) ∧
      (∀ᵐ x ∂ν, ∃ k, x ∈ D k ∧ 0 < ν (D k)) := by
  classical
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  by_cases hbal : IsBalancedKernel ν R
  · rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm_ae⟩
    let R' : Kernel 𝕏 𝕏 := normalizeKernel R
    have : IsMarkovKernel R' := h.isReplacementKernel.isMarkovKernel_normalizeKernel
    have h' : IsMVPS P X (θ / m) ν R' :=
      h.normalize_of_exchangeable_of_ae_measureReal_univ_eq hexch hm_pos hm_ae
    have hac' : ∀ᵐ x ∂ν, R' x ≪ ν := hac.mono fun x hx ↦
      Measure.AbsolutelyContinuous.mk fun B _ hνB ↦ by simp [R', normalizeKernel_apply, hx hνB]
    obtain ⟨r, hr_meas, _, hcomp_r, hr_ae⟩ := exists_joint_density_of_ae_absolutelyContinuous hac'
    have hcomp_symm := h'.compProd_symm_of_exchangeable hexch
    have hr_symm : r =ᵐ[ν.prod ν] (r ∘ Prod.swap) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hr_meas
        (hr_meas.comp measurable_swap) fun S hS _ ↦ ?_
      calc ∫⁻ p in S, r p ∂(ν.prod ν) = (ν ⊗ₘ R') S := by rw [hcomp_r, withDensity_apply _ hS]
        _ = (ν ⊗ₘ R') (Prod.swap ⁻¹' S) := by
            rw [← Measure.map_apply measurable_swap hS, ← hcomp_symm]
        _ = ∫⁻ q in Prod.swap ⁻¹' S, r q ∂(ν.prod ν) := by
            rw [hcomp_r, withDensity_apply _ (measurable_swap hS)]
        _ = ∫⁻ p in S, (r ∘ Prod.swap) p ∂(ν.prod ν) := by
            rw [← lintegral_indicator (measurable_swap hS), ← lintegral_indicator hS,
              show (Prod.swap ⁻¹' S).indicator r =
                fun q ↦ (S.indicator (r ∘ Prod.swap)) q.swap from
                  funext fun q ↦ by by_cases hq : q.swap ∈ S <;> simp [hq]]
            exact Measure.measurePreserving_swap.lintegral_comp
              ((hr_meas.comp measurable_swap).indicator hS)
    obtain ⟨C, _, hνCc, hC_fib⟩ := h'.exists_ae_univ_kernel_eq_on_fiber_of_exchangeable hexch
    let C₁ : Set 𝕏 := {x ∈ C | R' x = ν.withDensity (fun y ↦ r (x, y))}
    have hνC₁c : ν C₁ᶜ = 0 := by
      rw [show C₁ᶜ = Cᶜ ∪ {x | R' x ≠ ν.withDensity (fun y ↦ r (x, y))} by
        ext x; simp only [C₁, mem_compl_iff, mem_union, mem_ofPred_eq]; tauto]
      exact measure_union_null hνCc (ae_iff.mp hr_ae)
    let C₂ : Set 𝕏 := (toMeasurable ν C₁ᶜ)ᶜ
    have hC₂m : MeasurableSet C₂ := (measurableSet_toMeasurable ν C₁ᶜ).compl
    have hC₂_sub : C₂ ⊆ C₁ := compl_subset_comm.mp (subset_toMeasurable ν C₁ᶜ)
    have hνC₂c : ν C₂ᶜ = 0 := by rw [compl_compl, measure_toMeasurable]; exact hνC₁c
    let 𝕏₀ : Set 𝕏 := C₂ ∩ {x | R' x C₂ᶜ = 0}
    have hν𝕏₀c : ν 𝕏₀ᶜ = 0 := Set.compl_inter C₂ _ ▸ measure_union_null hνC₂c
      (ae_iff.mp (h'.ae_apply_eq_zero_of_measure_eq_zero hexch hC₂m.compl hνC₂c))
    let 𝒜 := generateSetAlgebra (countableGeneratingSet 𝕏)
    have : Countable 𝒜 :=
      (countable_generateSetAlgebra countable_countableGeneratingSet).to_subtype
    have h𝒜_meas (A : 𝒜) : MeasurableSet A.1 := by
      rw [← generateFrom_countableGeneratingSet (α := 𝕏), ← generateFrom_generateSetAlgebra_eq]
      exact MeasurableSpace.measurableSet_generateFrom A.2
    let F (x : 𝕏) : Set 𝕏 := {y : 𝕏 | R' y = R' x}
    have hFm (x : 𝕏) : MeasurableSet (F x) := by
      rw [show F x = ⋂ A : 𝒜, {y : 𝕏 | R' y A.1 = R' x A.1} by
        ext y; simp only [F, mem_ofPred_eq, mem_iInter]
        exact ⟨fun hy _ ↦ hy ▸ rfl, fun hA ↦ ext_of_generate_finite 𝒜
          (by rw [generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet])
          (fun _ h1 _ h2 _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem h1 h2)
          (fun B hB ↦ hA ⟨B, hB⟩) (by simp)⟩]
      exact MeasurableSet.iInter fun A ↦
        measurableSet_eq_fun (R'.measurable_coe (h𝒜_meas A)) measurable_const
    have hF_self (x : 𝕏) : x ∈ F x := rfl
    have hF_eq_or_disj (x y : 𝕏) : F x = F y ∨ Disjoint (F x) (F y) := by
      by_cases hd : Disjoint (F x) (F y); · exact Or.inr hd
      obtain ⟨z, hzx, hzy⟩ := Set.not_disjoint_iff.mp hd
      exact Or.inl (by ext w; simp [F, hzx.symm.trans hzy])
    have hRF_compl (u : 𝕏) (hu : u ∈ 𝕏₀) : R' u (F u)ᶜ = 0 :=
      ae_iff.mp (hC_fib u (hC₂_sub hu.1).1).2
    have hstat (B : Set 𝕏) (hB : MeasurableSet B) : ∫⁻ u, R' u B ∂ν = ν B := by
      calc ∫⁻ u, R' u B ∂ν = (ν ⊗ₘ R') (Set.univ ×ˢ B) := by
            rw [Measure.compProd_apply_prod MeasurableSet.univ hB, setLIntegral_univ]
        _ = (ν ⊗ₘ R') (B ×ˢ Set.univ) := by
            rw [hcomp_symm, Measure.map_apply measurable_swap (MeasurableSet.univ.prod hB)]
            congr 1; ext ⟨a, b⟩; simp [and_comm]
        _ = ν B := by rw [Measure.compProd_apply_prod hB MeasurableSet.univ]; simp [measure_univ]
    have hcond_F (x : 𝕏) (hx : x ∈ 𝕏₀) :
        0 < ν (F x) ∧ R' x = ProbabilityTheory.cond ν (F x) := by
      have hxC₁ : x ∈ C₁ := hC₂_sub hx.1
      have hx_dens : R' x = ν.withDensity (fun y ↦ r (x, y)) := hxC₁.2
      let Dx : Set 𝕏 := {y : 𝕏 | 0 < r (x, y)}
      have hrx_meas : Measurable fun y ↦ r (x, y) :=
        hr_meas.comp (measurable_const.prodMk measurable_id)
      have hDxm : MeasurableSet Dx := hrx_meas measurableSet_Ioi
      have hRDx : R' x Dx = 1 := (prob_compl_eq_zero_iff hDxm).mp <| by
        rw [hx_dens, withDensity_apply _ hDxm.compl]
        exact (setLIntegral_eq_zero_iff hDxm.compl hrx_meas).mpr
          (Eventually.of_forall fun y hy ↦ nonpos_iff_eq_zero.mp (not_lt.mp hy))
      have hνDx_pos : 0 < ν Dx := pos_iff_ne_zero.mpr fun h0 ↦ by
        simp [hx_dens, withDensity_apply _ hDxm, Measure.restrict_eq_zero.mpr h0] at hRDx
      have hae_y : ∀ᵐ y ∂ν, y ∈ Dx → R' y = R' x ∧ y ∈ C₂ := by
        have hae_Rx : ∀ᵐ y ∂(ν.withDensity (fun z ↦ r (x, z))), R' y = R' x ∧ y ∈ C₂ :=
          hx_dens ▸ (hC_fib x hxC₁.1).2.and (mem_ae_iff.mpr hx.2)
        exact ((ae_withDensity_iff hrx_meas).mp hae_Rx).mono
          fun y hy hyDx ↦ hy (pos_iff_ne_zero.mp hyDx)
      let S₁ : Set (𝕏 × 𝕏) := {q | q.1 ∈ Dx ∧ r q ≠ r (x, q.2)}
      have hS₁m : MeasurableSet S₁ := (hDxm.preimage measurable_fst).inter
        (measurableSet_eq_fun hr_meas (hrx_meas.comp measurable_snd)).compl
      have hS₁_null : (ν.prod ν) S₁ = 0 := by
        rw [Measure.prod_apply hS₁m, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS₁m)]
        refine hae_y.mono fun y hy ↦ ?_
        dsimp only [Pi.zero_apply]
        by_cases hyDx : y ∈ Dx
        · obtain ⟨hyR, hyC₂⟩ := hy hyDx
          have hae_z : (fun z ↦ r (y, z)) =ᵐ[ν] fun z ↦ r (x, z) :=
            ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
              (hr_meas.comp (measurable_const.prodMk measurable_id)) hrx_meas fun A hA _ ↦ by
                rw [← withDensity_apply _ hA, ← withDensity_apply _ hA,
                  ← (hC₂_sub hyC₂).2, ← hx_dens, hyR]
          exact measure_mono_null (fun z hz ↦ hz.2) (ae_iff.mp hae_z)
        · simp [show Prod.mk y ⁻¹' S₁ = ∅ by ext z; simp [S₁, hyDx]]
      have hS₂_null : (ν.prod ν) (Prod.swap ⁻¹' S₁) = 0 := by
        rwa [(Measure.measurePreserving_swap (μ := ν) (ν := ν)).measure_preimage
          hS₁m.nullMeasurableSet]
      let S₃ : Set (𝕏 × 𝕏) := {q | q.1 ∈ Dx ∧ q.2 ∈ Dx ∧ r (x, q.1) ≠ r (x, q.2)}
      have hS₃m : MeasurableSet S₃ :=
        (hDxm.preimage measurable_fst).inter <| (hDxm.preimage measurable_snd).inter
          (measurableSet_eq_fun (hrx_meas.comp measurable_fst) (hrx_meas.comp measurable_snd)).compl
      have hS₃_null : (ν.prod ν) S₃ = 0 := by
        refine measure_mono_null (fun q ⟨hq1, hq2, hne⟩ ↦ ?_)
          (measure_union_null (measure_union_null hS₁_null hS₂_null) (ae_iff.mp hr_symm))
        by_contra hnot
        simp only [mem_union, S₁, mem_preimage, Prod.swap, mem_ofPred_eq, Function.comp_apply,
          not_or, not_and, Classical.not_not] at hnot
        exact hne ((hnot.1.2 hq2).symm.trans (hnot.2.symm.trans (hnot.1.1 hq1)))
      have hex_z₀ : ∃ z₀ ∈ Dx, ν {y ∈ Dx | r (x, y) ≠ r (x, z₀)} = 0 := by
        rw [Measure.prod_apply_symm hS₃m,
          lintegral_eq_zero_iff (measurable_measure_prodMk_right hS₃m)] at hS₃_null
        by_contra hall; push Not at hall
        refine hνDx_pos.ne' (measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hS₃_null))
        change ν ((fun y ↦ (y, z)) ⁻¹' S₃) ≠ 0
        rw [show (fun y ↦ (y, z)) ⁻¹' S₃ = {y ∈ Dx | r (x, y) ≠ r (x, z)} by
          ext y; simp [S₃, hz]]
        exact hall z hz
      obtain ⟨z₀, _, hz₀_null⟩ := hex_z₀
      let c : ℝ≥0∞ := r (x, z₀)
      have hRx_eval (B : Set 𝕏) (hB : MeasurableSet B) : R' x B = c * ν (Dx ∩ B) := by
        conv_lhs => rw [hx_dens, withDensity_apply _ hB,
          show B = (Dx ∩ B) ∪ (B \ Dx) by ext y; simp [and_comm]; tauto,
          lintegral_union (hB.diff hDxm) (disjoint_sdiff_self_right.mono_left inter_subset_left)]
        have h0_diff : ∫⁻ y in B \ Dx, r (x, y) ∂ν = 0 :=
          (setLIntegral_eq_zero_iff (hB.diff hDxm) hrx_meas).mpr
            (Eventually.of_forall fun y hy ↦ nonpos_iff_eq_zero.mp (not_lt.mp hy.2))
        have hae_eq : ∀ᵐ y ∂ν.restrict (Dx ∩ B), r (x, y) = c := by
          rw [ae_restrict_iff' (hDxm.inter hB)]
          refine (ae_iff.mpr (show ν {y | ¬ (y ∈ Dx → r (x, y) = c)} = 0 from ?_)).mono
            fun y hy hyB ↦ hy hyB.1
          exact measure_mono_null (fun y hy ↦ by
            simp only [mem_ofPred_eq, not_imp] at hy; exact ⟨hy.1, hy.2⟩) hz₀_null
        rw [h0_diff, add_zero, lintegral_congr_ae hae_eq, setLIntegral_const]
      have hc_mul : c * ν Dx = 1 := by
        simpa [Set.inter_univ] using
          (hRx_eval Set.univ MeasurableSet.univ).symm.trans (measure_univ (μ := R' x))
      have hc_eq : c = (ν Dx)⁻¹ := by
        rw [← mul_one c, ← ENNReal.mul_inv_cancel hνDx_pos.ne' (measure_ne_top ν Dx),
          ← mul_assoc, hc_mul, one_mul]
      have hRx_cond_Dx : R' x = ProbabilityTheory.cond ν Dx := by
        ext B hB; rw [hRx_eval B hB, hc_eq, ProbabilityTheory.cond_apply hDxm]
      have hDx_sub_Fx : ν (Dx \ F x) = 0 := by
        have h0 : ProbabilityTheory.cond ν Dx (F x)ᶜ = 0 := hRx_cond_Dx ▸ hRF_compl x hx
        rw [ProbabilityTheory.cond_apply hDxm, mul_eq_zero] at h0
        exact h0.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top ν Dx))
      have hFx_sub_Dx : ν (F x \ Dx) = 0 := by
        rw [← hstat (F x \ Dx) ((hFm x).diff hDxm),
          lintegral_eq_zero_iff (R'.measurable_coe ((hFm x).diff hDxm))]
        filter_upwards [mem_ae_iff.mpr hν𝕏₀c] with u hu
        dsimp only [Pi.zero_apply]
        by_cases hux : u ∈ F x
        · rw [show R' u = R' x from hux, hRx_cond_Dx, ProbabilityTheory.cond_apply hDxm,
            show Dx ∩ (F x \ Dx) = ∅ by ext y; simp, measure_empty, mul_zero]
        · exact measure_mono_null (Set.sdiff_subset.trans (subset_compl_iff_disjoint_left.mpr
            ((hF_eq_or_disj u x).resolve_left fun heq ↦ hux (heq ▸ hF_self u)))) (hRF_compl u hu)
      have hν_eq : ν (F x) = ν Dx := measure_eq_of_null_sdiff ν hFx_sub_Dx hDx_sub_Fx
      refine ⟨hν_eq.symm ▸ hνDx_pos, ?_⟩
      rw [hRx_cond_Dx]; ext B hB
      rw [ProbabilityTheory.cond_apply hDxm, ProbabilityTheory.cond_apply (hFm x), hν_eq]
      congr 1; refine measure_eq_of_null_sdiff ν ?_ ?_
      · refine measure_mono_null (fun y hy ↦ ?_) hDx_sub_Fx
        rw [Set.mem_sdiff] at hy ⊢; exact ⟨hy.1.1, fun hyF ↦ hy.2 ⟨hyF, hy.1.2⟩⟩
      · refine measure_mono_null (fun y hy ↦ ?_) hFx_sub_Dx
        rw [Set.mem_sdiff] at hy ⊢; exact ⟨hy.1.1, fun hyD ↦ hy.2 ⟨hyD, hy.1.2⟩⟩
    let 𝒮 : Set (Set 𝕏) := {S | ∃ x ∈ 𝕏₀, S = F x}
    have h𝒮_meas : ∀ S ∈ 𝒮, MeasurableSet S := by rintro _ ⟨x, _, rfl⟩; exact hFm x
    have h𝒮_disj : 𝒮.PairwiseDisjoint id := by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne; exact (hF_eq_or_disj x y).resolve_left hne
    have h𝒮_cnt : 𝒮.Countable := countable_of_pairwise_disjoint_measure_pos h𝒮_meas h𝒮_disj
      (by rintro _ ⟨x, hx, rfl⟩; exact (hcond_F x hx).1)
    have : Countable 𝒮 := h𝒮_cnt.to_subtype
    obtain ⟨enc, henc_inj⟩ := exists_injective_nat 𝒮
    let U : Set 𝕏 := ⋃₀ 𝒮
    have hUm : MeasurableSet U := MeasurableSet.sUnion h𝒮_cnt h𝒮_meas
    let D : ℕ → Set 𝕏 := fun n ↦
      Nat.casesOn n Uᶜ fun k ↦ if hex : ∃ s : 𝒮, enc s = k then (Classical.choose hex).1 else ∅
    have hD_part : IsCountableMeasurablePartition D := by
      refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_, ?_⟩
      · cases k with
        | zero => exact hUm.compl
        | succ k =>
          change MeasurableSet (if hex : ∃ s : 𝒮, enc s = k then (Classical.choose hex).1 else ∅)
          split_ifs with hex
          · exact h𝒮_meas _ (Classical.choose hex).2
          · exact MeasurableSet.empty
      · have hsub_U (k : ℕ) : D (k + 1) ⊆ U := by
          change (if hex : ∃ s : 𝒮, enc s = k then (Classical.choose hex).1 else ∅) ⊆ U
          split_ifs with hex
          · exact subset_sUnion_of_mem (Classical.choose hex).2
          · exact empty_subset _
        cases i with
        | zero =>
          cases j with
          | zero => exact (hij rfl).elim
          | succ k => exact disjoint_compl_left.mono_right (hsub_U k)
        | succ k₁ =>
          cases j with
          | zero => exact disjoint_compl_right.mono_left (hsub_U k₁)
          | succ k₂ =>
            change Disjoint
              (if hex : ∃ s : 𝒮, enc s = k₁ then (Classical.choose hex).1 else ∅)
              (if hex : ∃ s : 𝒮, enc s = k₂ then (Classical.choose hex).1 else ∅)
            split_ifs with h1 h2 h2
            · refine h𝒮_disj (Classical.choose h1).2 (Classical.choose h2).2 fun heq ↦ hij ?_
              exact congrArg Nat.succ ((Classical.choose_spec h1).symm.trans
                (congrArg enc (Subtype.ext heq) |>.trans (Classical.choose_spec h2)))
            · exact disjoint_empty _
            · exact empty_disjoint _
            · exact empty_disjoint _
      · ext x; simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hxU : x ∈ U
        · obtain ⟨S, hS, hxS⟩ := mem_sUnion.mp hxU
          let s : 𝒮 := ⟨S, hS⟩
          have hex : ∃ s' : 𝒮, enc s' = enc s := ⟨s, rfl⟩
          have hD_eq : D (enc s + 1) = S := by
            change (if h' : ∃ s' : 𝒮, enc s' = enc s then (Classical.choose h').1 else ∅) = S
            rw [dite_eq_left hex, henc_inj (Classical.choose_spec hex)]
          exact ⟨enc s + 1, hD_eq.symm ▸ hxS⟩
        · exact ⟨0, hxU⟩
    refine ⟨D, hD_part, ?_, hD_part.ae_exists_mem_and_measure_pos ν⟩
    filter_upwards [mem_ae_iff.mpr hν𝕏₀c] with x hx
    let s : 𝒮 := ⟨F x, ⟨x, hx, rfl⟩⟩
    have hex : ∃ s' : 𝒮, enc s' = enc s := ⟨s, rfl⟩
    have hD_eq : D (enc s + 1) = F x := by
      change (if h' : ∃ s' : 𝒮, enc s' = enc s then (Classical.choose h').1 else ∅) = F x
      rw [dite_eq_left hex, henc_inj (Classical.choose_spec hex)]
    rw [partitionCondMeasure_of_mem ν (D := D) (k := enc s + 1) hD_part (hD_eq.symm ▸ hF_self x),
      hD_eq, ← (hcond_F x hx).2]
  · have hae_nu : ∀ᵐ x ∂ν, normalizeKernel R x = ν :=
      h.iIndepFun_and_identDistrib_iff.mp
        (h.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel hexch hbal)
    let D : ℕ → Set 𝕏 := fun n ↦ Nat.casesOn n Set.univ fun _ ↦ ∅
    have hD_part : IsCountableMeasurablePartition D :=
      ⟨fun k ↦ by cases k <;> simp [D], fun i j hij ↦ by cases i <;> cases j <;> simp [D] at hij ⊢,
        by ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨0, mem_univ x⟩⟩
    refine ⟨D, hD_part, ?_, hD_part.ae_exists_mem_and_measure_pos ν⟩
    filter_upwards [hae_nu] with x hx
    rw [hx, partitionCondMeasure_of_mem ν (D := D) (k := 0) hD_part (show x ∈ D 0 from mem_univ x)]
    simp [D]

/-- **Converse partition criterion for exchangeability**:
any balanced $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ whose
normalized replacement kernel agrees $\nu$-almost everywhere with `partitionCondMeasure ν D` for a
countable measurable partition $D$ is exchangeable. -/
theorem IsMVPS.exchangeable_of_isBalanced_of_partition [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hbal : IsBalancedKernel ν R) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) :
    TauCeti.Probability.Exchangeable P X := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  refine h.exchangeable_of_isBalanced_of_isRegularCondDist hbal (partitionSigma_le hD)
    (isRegularCondDist_partitionRCDKernel ν hD) ?_
  filter_upwards [hRD, ae_partitionRCDKernel_eq_partitionCondMeasure ν hD] with x hx1 hx2
  exact hx1.trans hx2.symm

/-- **Full equivalence under absolute continuity**:
for an $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ satisfying
$R_x \ll \nu$ for $\nu$-almost every $x \in \mathbb{X}$, $(X_n)_{n \ge 0}$ is exchangeable if and
only if either $\mathrm{normalizeKernel}\,R\,x = \nu$ for $\nu$-almost every $x$ (the i.i.d. case)
or $R$ is balanced and admits a countable measurable partition $D$ with
$\mathrm{normalizeKernel}\,R\,x = \mathrm{partitionCondMeasure}\,\nu\,D\,x$ for $\nu$-a.e. $x$. -/
theorem IsMVPS.exchangeable_iff_exists_partition_of_ae_absolutelyContinuous [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hac : ∀ᵐ x ∂ν, R x ≪ ν) :
    TauCeti.Probability.Exchangeable P X ↔
      (∀ᵐ x ∂ν, normalizeKernel R x = ν) ∨
        (IsBalancedKernel ν R ∧ ∃ D : ℕ → Set 𝕏, IsCountableMeasurablePartition D ∧
          ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  constructor
  · intro hexch
    by_cases hbal : IsBalancedKernel ν R
    · obtain ⟨D, hD, hRD, _⟩ := h.exists_partition_of_exchangeable_of_ae_absolutelyContinuous
        hexch hac
      exact Or.inr ⟨hbal, D, hD, hRD⟩
    · exact Or.inl (h.iIndepFun_and_identDistrib_iff.mp
        (h.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel hexch hbal))
  · rintro (hae_nu | ⟨hbal, D, hD, hRD⟩)
    · have hiid := h.iIndepFun_and_map_eq_of_normalizeKernel_ae_eq hae_nu
      exact (TauCeti.Probability.ConditionallyIID.of_iIndepFun_identDistrib hiid.1 fun i ↦
        ⟨(h.measurable_coord i).aemeasurable, (h.measurable_coord 0).aemeasurable,
          (hiid.2 i).trans (hiid.2 0).symm⟩).exchangeable
    · exact h.exchangeable_of_isBalanced_of_partition hbal hD hRD

/-- Every fiber `partitionCondMeasure ν D x` of a countable measurable partition is absolutely
continuous with respect to `ν`. -/
theorem partitionCondMeasure_absolutelyContinuous (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) (x : 𝕏) :
    partitionCondMeasure ν D x ≪ ν := by
  obtain ⟨k, hxk⟩ := hD.exists_mem x
  rw [partitionCondMeasure_of_mem ν (D := D) (k := k) hD hxk]
  refine Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ ?_
  rw [ProbabilityTheory.cond_apply (hD.measurableSet k),
    measure_mono_null Set.inter_subset_right hνs, mul_zero]

/-- **Converse direction of Theorem 3.10**: if an $\mathrm{MVPS}(\theta, \nu, R)$ admits a
countable measurable partition $D$ such that
$\mathrm{normalizeKernel}\,R\,x = \mathrm{partitionCondMeasure}\,\nu\,D\,x$ for $\nu$-almost every
$x$, then $R_x \ll \nu$ for $\nu$-almost every $x$. -/
theorem IsMVPS.ae_absolutelyContinuous_of_partition
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) :
    ∀ᵐ x ∂ν, R x ≪ ν := by
  filter_upwards [hRD] with x hx
  rw [← h.isReplacementKernel.smul_normalizeKernel x, hx]
  exact (partitionCondMeasure_absolutelyContinuous ν hD x).smul_left (R x Set.univ)

/-- **Theorem 3.10 (full equivalence)**: for any exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a
standard Borel space $\mathbb{X}$, $R_x \ll \nu$ for $\nu$-almost every $x$ if and only if there
exists a countable measurable partition $D : \mathbb{N} \to \mathrm{Set}\,\mathbb{X}$ such that
$\mathrm{normalizeKernel}\,R\,x = \mathrm{partitionCondMeasure}\,\nu\,D\,x$ for $\nu$-almost every
$x$. -/
theorem IsMVPS.ae_absolutelyContinuous_iff_exists_partition_of_exchangeable [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    (∀ᵐ x ∂ν, R x ≪ ν) ↔
      ∃ D : ℕ → Set 𝕏, IsCountableMeasurablePartition D ∧
        ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x := by
  constructor
  · intro hac
    obtain ⟨D, hD, hRD, _⟩ :=
      h.exists_partition_of_exchangeable_of_ae_absolutelyContinuous hexch hac
    exact ⟨D, hD, hRD⟩
  · rintro ⟨D, hD, hRD⟩
    exact h.ae_absolutelyContinuous_of_partition hD hRD

end AbsolutelyContinuousMain

/-! ### 3. Discrete Base Measures -/

section DiscreteBaseMeasure

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

/-- **Automatic absolute continuity for discrete base measures**:
if the base measure $\nu$ of an exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel
space $\mathbb{X}$ is concentrated on a countable subset $S \subseteq \mathbb{X}$ ($\nu(S^c) = 0$),
then $R_x \ll \nu$ for $\nu$-almost every $x \in \mathbb{X}$. -/
theorem IsMVPS.ae_absolutelyContinuous_of_exchangeable_of_countable_support [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hsupp : ∃ S : Set 𝕏, S.Countable ∧ ν Sᶜ = 0) :
    ∀ᵐ x ∂ν, R x ≪ ν := by
  obtain ⟨S, hS_cnt, hνSc⟩ := hsupp
  let S₀ : Set 𝕏 := {x ∈ S | ν {x} ≠ 0}
  have hS₀_cnt : S₀.Countable := hS_cnt.mono fun _ hx ↦ hx.1
  have hS₀m : MeasurableSet S₀ := hS₀_cnt.measurableSet
  have hdiff_null : ν (S \ S₀) = 0 := by
    rw [show S \ S₀ = ⋃ x ∈ S \ S₀, ({x} : Set 𝕏) by ext y; simp]
    exact (measure_biUnion_null_iff (hS_cnt.mono Set.sdiff_subset)).mpr fun x hx ↦
      by_contra fun hne ↦ hx.2 ⟨hx.1, hne⟩
  have hνS₀c : ν S₀ᶜ = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null hνSc hdiff_null)
    by_cases hyS : y ∈ S
    · exact Or.inr ⟨hyS, hy⟩
    · exact Or.inl hyS
  filter_upwards [h.ae_apply_eq_zero_of_measure_eq_zero hexch hS₀m.compl hνS₀c] with x hx
  refine Measure.AbsolutelyContinuous.mk fun B _ hνB ↦ ?_
  have hB_sub : B ⊆ S₀ᶜ := fun z hzB hzS₀ ↦
    hzS₀.2 (measure_mono_null (Set.singleton_subset_iff.mpr hzB) hνB)
  exact measure_mono_null hB_sub hx

/-- **Pointwise atom support concentration and absolute continuity for discrete base measures**:
if an exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space has base measure $\nu$
concentrated on a countable subset $S \subseteq \mathbb{X}$ ($\nu(S^c) = 0$), then for every atom
$x \in \mathbb{X}$ with $\nu(\{x\}) \ne 0$, $R_x(S^c) = 0$ and $R_x \ll \nu$. -/
theorem IsMVPS.apply_compl_eq_zero_and_absolutelyContinuous_of_measure_singleton_ne_zero
    [StandardBorelSpace 𝕏] {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    {R : Kernel 𝕏 𝕏} (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    {S : Set 𝕏} (hS_cnt : S.Countable) (hνSc : ν Sᶜ = 0) {x : 𝕏} (hx_pos : ν {x} ≠ 0) :
    R x Sᶜ = 0 ∧ R x ≪ ν := by
  have hae := (h.ae_apply_eq_zero_of_measure_eq_zero hexch hS_cnt.measurableSet.compl hνSc).and
    (h.ae_absolutelyContinuous_of_exchangeable_of_countable_support hexch ⟨S, hS_cnt, hνSc⟩)
  by_contra hnot
  exact hx_pos (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp hae))

/-- Specialization of `IsMVPS.ae_absolutelyContinuous_of_exchangeable_of_countable_support` to
countable state spaces `[Countable 𝕏]`. -/
theorem IsMVPS.ae_absolutelyContinuous_of_exchangeable_of_countable
    [StandardBorelSpace 𝕏] [Countable 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∀ᵐ x ∂ν, R x ≪ ν :=
  h.ae_absolutelyContinuous_of_exchangeable_of_countable_support hexch
    ⟨Set.univ, Set.countable_univ, by simp⟩

/-- **Partition representation for discrete base measures**:
every exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space whose base measure
$\nu$ is concentrated on a countable subset admits a countable measurable partition $D$ such that
$\mathrm{normalizeKernel}\,R\,x = \mathrm{partitionCondMeasure}\,\nu\,D\,x$ for $\nu$-a.e. $x$. -/
theorem IsMVPS.exists_partition_of_exchangeable_of_countable_support [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hsupp : ∃ S : Set 𝕏, S.Countable ∧ ν Sᶜ = 0) :
    ∃ D : ℕ → Set 𝕏, IsCountableMeasurablePartition D ∧
      (∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) ∧
      (∀ᵐ x ∂ν, ∃ k, x ∈ D k ∧ 0 < ν (D k)) :=
  h.exists_partition_of_exchangeable_of_ae_absolutelyContinuous hexch
    (h.ae_absolutelyContinuous_of_exchangeable_of_countable_support hexch hsupp)

/-- Specialization of `IsMVPS.exists_partition_of_exchangeable_of_countable_support` to countable
state spaces `[Countable 𝕏]`. -/
theorem IsMVPS.exists_partition_of_exchangeable_of_countable [StandardBorelSpace 𝕏] [Countable 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∃ D : ℕ → Set 𝕏, IsCountableMeasurablePartition D ∧
      (∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) ∧
      (∀ᵐ x ∂ν, ∃ k, x ∈ D k ∧ 0 < ν (D k)) :=
  h.exists_partition_of_exchangeable_of_countable_support hexch
    ⟨Set.univ, Set.countable_univ, by simp⟩

end DiscreteBaseMeasure

end Papers.arxiv_2305_10083
