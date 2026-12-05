module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaohe Luo, Warren B. Powell, "Entropy Minimization for Optimization of Expensive, Unimodal
Functions", arXiv:2302.11386, https://arxiv.org/abs/2302.11386. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2302_11386.UnimodalGaussianBelief

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Quantizer Partitions, Observation Kernels, and Base-2 Information Measures

Information-theoretic definitions and identities for Section 4 of Xiaohe Luo and Warren B. Powell
(`arXiv:2302.11386v1`): quantizer partitions bijecting belief parameters with optimizer cells, the
continuous-to-discrete expectation bridge, joint parameter-observation probability laws, the binary
Gaussian pairwise comparison kernel, base-2 discrete entropies and Kullback-Leibler divergence, and
both predictive and perfect mutual information functionals.

## Main declarations

* **Quantizer partition and optimizer bijection (Section A)**:
  `IsQuantizerPartition`, `isQuantizerPartition_def`, `isQuantizerPartition_iff`,
  `IsQuantizerPartition.mem_part_iff`, `IsQuantizerPartition.apply_xStar`,
  `IsQuantizerPartition.injective_xStar`, `IsQuantizerPartition.preimage_part`,
  `IsQuantizerPartition.sum_fiber_eq`, `exists_quantizerPartition_of_injective`.
* **Joint observation law, Gaussian comparison kernel, and base-2 divergences (Section B)**:
  `sbesJointPMF`, `sbesJointPMF_def`, `sbesJointPMF_apply`, `sbesJointPMF_map_fst`,
  `sbesJointPMF_map_snd`, `sbesJointMeasure`, `sbesJointMeasure_def`,
  `instIsProbabilityMeasureSbesJointMeasure`, `sbesJointMeasure_real_singleton`,
  `sbesJointMeasure_fst`, `sbesJointMeasure_snd`, `gaussianComparisonKernel`,
  `gaussianComparisonKernel_def`, `gaussianComparisonKernel_apply_true`,
  `toReal_gaussianComparisonKernel_true`, `toReal_gaussianComparisonKernel_false`,
  `gaussianComparisonKernel_symm`, `measureReal_le_eq_toReal_gaussianComparisonKernel`,
  `shannonEntropyBase2RV`, `shannonEntropyBase2RV_def`, `condEntropyBase2RV`,
  `condEntropyBase2RV_def`, `klDivBase2`, `klDivBase2_def`, `klDivBase2_nonneg`,
  `klDivBase2_ne_top_of_pmf_ne_zero`, `klDivBase2_pure_eq`.
* **Predictive and perfect mutual information (Section C)**:
  `predictiveMI`, `predictiveMI_def`, `predictiveMI_nonneg`,
  `predictiveMI_eq_zero_iff_indepFun`, `predictiveMI_eq_condEntropy_sub`,
  `predictiveMI_eq_thetaEntropy_sub`, `shannonEntropyBase2RV_fst_sbesJointMeasure`,
  `predictiveMI_eq_binEntropy_sub`, `sbesBayesPosteriorPMF`, `sbesBayesPosteriorPMF_def`,
  `sbesBayesPosteriorPMF_apply_of_ne_zero`, `predictiveMI_eq_posteriorEntropy_sub`,
  `perfectMICond`, `perfectMICond_def`, `perfectMICond_pure_self`,
  `perfectMICond_eq_binEntropy_sub`, `perfectMIPost`, `perfectMIPost_def`,
  `perfectMIPost_pure_self`.

## Source correspondence

Formalizes the definitions, assumptions, and identities in Section 4 of
`main.tex` (`arXiv:2302.11386v1`):
* Assumptions 1–4 and the Remark on event
  bijection (`\{\theta = \theta_k\} \leftrightarrow \{X^* \in \mathcal{X}_k\}`), plus the
  continuous-to-discrete expectation bridge (`\eqref{measure_x}`–`\eqref{replace_x}`):
  `IsQuantizerPartition`, `IsQuantizerPartition.preimage_part`,
  `IsQuantizerPartition.sum_fiber_eq`, `exists_quantizerPartition_of_injective`.
* Definition 4.1 (Predictive Mutual Information) and ES/PES identity (`\eqref{ES}`–`\eqref{PES}`):
  `predictiveMI`, `predictiveMI_eq_condEntropy_sub`, `predictiveMI_eq_thetaEntropy_sub`,
  `predictiveMI_eq_binEntropy_sub`, `predictiveMI_eq_posteriorEntropy_sub`.
* Definition 4.2 (Perfect Mutual Information): `perfectMICond`, `perfectMICond_eq_binEntropy_sub`,
  `perfectMIPost`.

## Formalization Notes

* Section 4, Definition 4.2 (`arXiv:2302.11386v1`, lines 460–464): the two displayed equations for
  `I^*(X^*; \hat{y}^{n+1} | S^n)` — namely `perfectMIPost` (line 462) and `perfectMICond`
  (line 463) — both vanish when `p^n_\theta = p^*_\theta` (`perfectMIPost_pure_self`,
  `perfectMICond_pure_self`), but differ in general when the outer expectation is taken under
  `p(\cdot | \theta^*)` while keeping `S^n` in the leading entropy term (refuted in
  `Counterexamples.lean`). Because the proof of Theorem 4.1 (`\eqref{measure_x}`–`\eqref{holder}`,
  lines 509–518) expands the second expression explicitly, `perfectMICond` is used for the
  information-gain error bounds.
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2302_11386

/-! ### Section A: Quantizer Partition and Optimizer Bijection -/

/-- A quantizer `q : ℝ → ι` and cell family `part : ι → Set ℝ` form a quantizer partition for
optimizer locations `xStar : ι → ℝ` on `X` when every `xStar k` lies in `X`, `part` is a pairwise
disjoint cover of `X` by subsets of `X`, each `xStar k` lies in `part k`, and `x ∈ part (q x)` for
all `x ∈ X`. -/
def IsQuantizerPartition {ι : Type*} (xStar : ι → ℝ) (X : Set ℝ)
    (q : ℝ → ι) (part : ι → Set ℝ) : Prop :=
  (∀ k, xStar k ∈ X) ∧ (∀ k, part k ⊆ X) ∧ Pairwise (Disjoint on part) ∧
    (⋃ k, part k = X) ∧ (∀ k, xStar k ∈ part k) ∧ (∀ x ∈ X, x ∈ part (q x))

/-- Definitional equality for `IsQuantizerPartition`. -/
theorem isQuantizerPartition_def {ι : Type*} (xStar : ι → ℝ) (X : Set ℝ)
    (q : ℝ → ι) (part : ι → Set ℝ) :
    IsQuantizerPartition xStar X q part =
      ((∀ k, xStar k ∈ X) ∧ (∀ k, part k ⊆ X) ∧ Pairwise (Disjoint on part) ∧
        (⋃ k, part k = X) ∧ (∀ k, xStar k ∈ part k) ∧ (∀ x ∈ X, x ∈ part (q x))) :=
  rfl

/-- Unfolding equivalence for `IsQuantizerPartition`. -/
@[simp, grind =]
theorem isQuantizerPartition_iff {ι : Type*} (xStar : ι → ℝ) (X : Set ℝ)
    (q : ℝ → ι) (part : ι → Set ℝ) :
    IsQuantizerPartition xStar X q part ↔
      (∀ k, xStar k ∈ X) ∧ (∀ k, part k ⊆ X) ∧ Pairwise (Disjoint on part) ∧
        (⋃ k, part k = X) ∧ (∀ k, xStar k ∈ part k) ∧ (∀ x ∈ X, x ∈ part (q x)) :=
  Iff.rfl

/-- Under a quantizer partition, an optimizer `xStar j` belongs to cell `part k` if and only if
`j = k`. -/
theorem IsQuantizerPartition.mem_part_iff {ι : Type*} {xStar : ι → ℝ} {X : Set ℝ}
    {q : ℝ → ι} {part : ι → Set ℝ} (h : IsQuantizerPartition xStar X q part) (j k : ι) :
    xStar j ∈ part k ↔ j = k := by
  refine ⟨fun hjk ↦ ?_, fun hjk ↦ hjk ▸ h.2.2.2.2.1 k⟩
  by_contra hne
  exact Set.disjoint_left.mp (h.2.2.1 hne) (h.2.2.2.2.1 j) hjk

/-- Under a quantizer partition, `q` maps every optimizer `xStar k` back to its index `k`. -/
theorem IsQuantizerPartition.apply_xStar {ι : Type*} {xStar : ι → ℝ} {X : Set ℝ}
    {q : ℝ → ι} {part : ι → Set ℝ} (h : IsQuantizerPartition xStar X q part) (k : ι) :
    q (xStar k) = k :=
  ((h.mem_part_iff k (q (xStar k))).mp (h.2.2.2.2.2 (xStar k) (h.1 k))).symm

/-- Existence of a quantizer partition implies that the optimizer locations `xStar` are pairwise
distinct. -/
theorem IsQuantizerPartition.injective_xStar {ι : Type*} {xStar : ι → ℝ} {X : Set ℝ}
    {q : ℝ → ι} {part : ι → Set ℝ} (h : IsQuantizerPartition xStar X q part) :
    Function.Injective xStar := fun i j hij ↦ by
  rw [← h.apply_xStar i, hij, h.apply_xStar j]

/-- Event bijection between parameter singleton `{k}` and optimizer cell membership
`{j | xStar j ∈ part k}`. -/
theorem IsQuantizerPartition.preimage_part {ι : Type*} {xStar : ι → ℝ} {X : Set ℝ}
    {q : ℝ → ι} {part : ι → Set ℝ} (h : IsQuantizerPartition xStar X q part) (k : ι) :
    xStar ⁻¹' part k = {k} := by
  ext j
  simp [h.mem_part_iff]

/-- Continuous-to-discrete expectation bridge under a quantizer partition: if a functional
`Φ : ℝ → ℝ` takes constant value `ψ k` on cell `part k` for every `k`, then summing
`p k * Φ (xStar k)` equals `∑ k, p k * ψ k`. -/
theorem IsQuantizerPartition.sum_fiber_eq {ι : Type*} [Fintype ι] {xStar : ι → ℝ} {X : Set ℝ}
    {q : ℝ → ι} {part : ι → Set ℝ} (h : IsQuantizerPartition xStar X q part)
    (p : ι → ℝ) {Φ : ℝ → ℝ} {ψ : ι → ℝ}
    (hcell : ∀ k, ∀ x ∈ part k, Φ x = ψ k) :
    ∑ k : ι, p k * Φ (xStar k) = ∑ k : ι, p k * ψ k := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcell k (xStar k) (h.2.2.2.2.1 k)]

/-- Any injective family of optimizer locations `xStar : ι → ℝ` on a nonempty index type `ι` with
values in `X` admits a quantizer partition `(q, part)` on `X`. -/
theorem exists_quantizerPartition_of_injective {ι : Type*} [Nonempty ι] {xStar : ι → ℝ}
    {X : Set ℝ} (hx : ∀ k, xStar k ∈ X) (hinj : Function.Injective xStar) :
    ∃ (q : ℝ → ι) (part : ι → Set ℝ), IsQuantizerPartition xStar X q part := by
  classical
  let k₀ : ι := Classical.arbitrary ι
  let q : ℝ → ι := fun x ↦ if h : ∃ k, xStar k = x then h.choose else k₀
  let part : ι → Set ℝ := fun k ↦ {x ∈ X | q x = k}
  have hq_xStar : ∀ k, q (xStar k) = k := fun k ↦ by
    have hex : ∃ j, xStar j = xStar k := ⟨k, rfl⟩
    dsimp only [q]
    rw [dite_eq_left hex]
    exact hinj hex.choose_spec
  refine ⟨q, part, hx, fun k x hxk ↦ hxk.1, fun i j hij ↦ ?_, ?_, fun k ↦ ⟨hx k, hq_xStar k⟩,
    fun x hxX ↦ ⟨hxX, rfl⟩⟩
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    exact hxi.2.symm.trans hxj.2
  · ext x
    simp only [Set.mem_iUnion, part, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hxX, _⟩ ↦ hxX, fun hxX ↦ ⟨q x, hxX, rfl⟩⟩

/-! ### Section B: Joint Observation Measure, Kernel, and Base-2 Information Measures -/

/-- Joint probability mass function on `ι × Bool` induced by belief `pTheta : PMF ι` and binary
observation kernel `obsKernel : ι → PMF Bool`. -/
noncomputable def sbesJointPMF {ι : Type*} (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    PMF (ι × Bool) :=
  pTheta.bind fun k ↦ (obsKernel k).map fun y ↦ (k, y)

/-- Definitional equality for `sbesJointPMF`. -/
theorem sbesJointPMF_def {ι : Type*} (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    sbesJointPMF pTheta obsKernel = pTheta.bind fun k ↦ (obsKernel k).map fun y ↦ (k, y) :=
  rfl

/-- Coordinate evaluation of `sbesJointPMF`. -/
@[simp, grind =]
theorem sbesJointPMF_apply {ι : Type*} (pTheta : PMF ι) (obsKernel : ι → PMF Bool)
    (k : ι) (y : Bool) :
    sbesJointPMF pTheta obsKernel (k, y) = pTheta k * obsKernel k y := by
  classical
  rw [sbesJointPMF_def, PMF.bind_apply]
  have hterm : ∀ j : ι, pTheta j * ((obsKernel j).map (fun b ↦ (j, b)) (k, y)) =
      if j = k then pTheta k * obsKernel k y else 0 := fun j ↦ by
    rw [PMF.map_apply, tsum_fintype]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, Fintype.sum_bool]
      cases y <;> simp
    · rw [ite_eq_right hjk]
      simp [Ne.symm hjk]
  simp_rw [hterm]
  rw [tsum_eq_single k (fun j hj ↦ ite_eq_right hj), ite_eq_left rfl]

/-- First marginal of `sbesJointPMF pTheta obsKernel` equals `pTheta`. -/
@[simp, grind =]
theorem sbesJointPMF_map_fst {ι : Type*} (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    (sbesJointPMF pTheta obsKernel).map Prod.fst = pTheta := by
  ext k
  rw [sbesJointPMF_def, PMF.map_bind]
  have hcomp : ∀ j : ι, ((obsKernel j).map fun y ↦ (j, y)).map Prod.fst = PMF.pure j := fun j ↦ by
    rw [PMF.map_comp]
    exact PMF.map_const (obsKernel j) j
  simp_rw [hcomp]
  rw [PMF.bind_pure]

/-- Second marginal of `sbesJointPMF pTheta obsKernel` equals `pTheta.bind obsKernel`. -/
@[simp, grind =]
theorem sbesJointPMF_map_snd {ι : Type*} (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    (sbesJointPMF pTheta obsKernel).map Prod.snd = pTheta.bind obsKernel := by
  ext y
  rw [sbesJointPMF_def, PMF.map_bind]
  have hcomp : ∀ j : ι, ((obsKernel j).map fun b ↦ (j, b)).map Prod.snd = obsKernel j := fun j ↦ by
    rw [PMF.map_comp]
    exact PMF.map_id (obsKernel j)
  simp_rw [hcomp]

/-- Joint probability measure on `ι × Bool` induced by `sbesJointPMF pTheta obsKernel`. -/
noncomputable def sbesJointMeasure {ι : Type*} [MeasurableSpace ι] (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) : Measure (ι × Bool) :=
  (sbesJointPMF pTheta obsKernel).toMeasure

/-- Definitional equality for `sbesJointMeasure`. -/
theorem sbesJointMeasure_def {ι : Type*} [MeasurableSpace ι] (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) :
    sbesJointMeasure pTheta obsKernel = (sbesJointPMF pTheta obsKernel).toMeasure :=
  rfl

/-- The joint observation measure `sbesJointMeasure pTheta obsKernel` is a probability measure. -/
instance instIsProbabilityMeasureSbesJointMeasure {ι : Type*} [MeasurableSpace ι]
    (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    IsProbabilityMeasure (sbesJointMeasure pTheta obsKernel) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Real probability of singleton `{(k, y)}` under `sbesJointMeasure pTheta obsKernel`. -/
@[simp, grind =]
theorem sbesJointMeasure_real_singleton {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (pTheta : PMF ι) (obsKernel : ι → PMF Bool)
    (k : ι) (y : Bool) :
    (sbesJointMeasure pTheta obsKernel).real {(k, y)} =
      (pTheta k).toReal * (obsKernel k y).toReal := by
  rw [sbesJointMeasure_def, Measure.real,
    (sbesJointPMF pTheta obsKernel).toMeasure_apply_singleton (k, y)
      (measurableSet_singleton (k, y)),
    sbesJointPMF_apply, ENNReal.toReal_mul]

/-- First marginal of `sbesJointMeasure pTheta obsKernel` equals `pTheta.toMeasure`. -/
@[simp, grind =]
theorem sbesJointMeasure_fst {ι : Type*} [MeasurableSpace ι] (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) :
    (sbesJointMeasure pTheta obsKernel).fst = pTheta.toMeasure := by
  rw [Measure.fst, sbesJointMeasure_def, PMF.toMeasure_map _ _ measurable_fst, sbesJointPMF_map_fst]

/-- Second marginal of `sbesJointMeasure pTheta obsKernel` equals
`(pTheta.bind obsKernel).toMeasure`. -/
@[simp, grind =]
theorem sbesJointMeasure_snd {ι : Type*} [MeasurableSpace ι] (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) :
    (sbesJointMeasure pTheta obsKernel).snd = (pTheta.bind obsKernel).toMeasure := by
  rw [Measure.snd, sbesJointMeasure_def, PMF.toMeasure_map _ _ measurable_snd, sbesJointPMF_map_snd]

/-- Binary Gaussian pairwise comparison kernel assigning `true` to the observation event
`fHat(min h z) ≤ fHat(max h z)` with probability
`Φ((fFam k (max h z) - fFam k (min h z)) / (√2 * σ))`. -/
noncomputable def gaussianComparisonKernel {ι : Type*} (fFam : ι → ℝ → ℝ) (σ h z : ℝ)
    (k : ι) : PMF Bool :=
  PMF.ofFintype
    (fun b ↦ if b then
      ENNReal.ofReal (cdf (gaussianReal 0 1) ((fFam k (max h z) - fFam k (min h z)) / (√2 * σ)))
    else
      ENNReal.ofReal
        (1 - cdf (gaussianReal 0 1) ((fFam k (max h z) - fFam k (min h z)) / (√2 * σ))))
    (by
      set t := (fFam k (max h z) - fFam k (min h z)) / (√2 * σ)
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
        ← ENNReal.ofReal_add (cdf_nonneg (gaussianReal 0 1) t)
          (sub_nonneg.mpr (cdf_le_one (gaussianReal 0 1) t)),
        add_sub_cancel, ENNReal.ofReal_one])

/-- Definitional equality for `gaussianComparisonKernel`. -/
theorem gaussianComparisonKernel_def {ι : Type*} (fFam : ι → ℝ → ℝ) (σ h z : ℝ) (k : ι) :
    gaussianComparisonKernel fFam σ h z k =
      PMF.ofFintype
        (fun b ↦ if b then
          ENNReal.ofReal
            (cdf (gaussianReal 0 1) ((fFam k (max h z) - fFam k (min h z)) / (√2 * σ)))
        else
          ENNReal.ofReal
            (1 - cdf (gaussianReal 0 1) ((fFam k (max h z) - fFam k (min h z)) / (√2 * σ))))
        (by
          set t := (fFam k (max h z) - fFam k (min h z)) / (√2 * σ)
          rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
            ← ENNReal.ofReal_add (cdf_nonneg (gaussianReal 0 1) t)
              (sub_nonneg.mpr (cdf_le_one (gaussianReal 0 1) t)),
            add_sub_cancel, ENNReal.ofReal_one]) :=
  rfl

/-- Evaluation of `gaussianComparisonKernel` at `true`. -/
@[simp, grind =]
theorem gaussianComparisonKernel_apply_true {ι : Type*} (fFam : ι → ℝ → ℝ) (σ h z : ℝ)
    (k : ι) :
    gaussianComparisonKernel fFam σ h z k true =
      ENNReal.ofReal
        (cdf (gaussianReal 0 1) ((fFam k (max h z) - fFam k (min h z)) / (√2 * σ))) := by
  rw [gaussianComparisonKernel_def, PMF.ofFintype_apply, ite_eq_left rfl]

/-- Real probability of observing `true` under `gaussianComparisonKernel`. -/
theorem toReal_gaussianComparisonKernel_true {ι : Type*} (fFam : ι → ℝ → ℝ) (σ h z : ℝ)
    (k : ι) :
    (gaussianComparisonKernel fFam σ h z k true).toReal =
      cdf (gaussianReal 0 1) ((fFam k (max h z) - fFam k (min h z)) / (√2 * σ)) := by
  rw [gaussianComparisonKernel_apply_true, ENNReal.toReal_ofReal (cdf_nonneg (gaussianReal 0 1) _)]

/-- Real probability of observing `false` under `gaussianComparisonKernel`. -/
theorem toReal_gaussianComparisonKernel_false {ι : Type*} (fFam : ι → ℝ → ℝ) (σ h z : ℝ)
    (k : ι) :
    (gaussianComparisonKernel fFam σ h z k false).toReal =
      1 - cdf (gaussianReal 0 1) ((fFam k (max h z) - fFam k (min h z)) / (√2 * σ)) := by
  have hsum := PMF.sum_toReal_eq_one (gaussianComparisonKernel fFam σ h z k)
  rw [Fintype.sum_bool, toReal_gaussianComparisonKernel_true] at hsum
  linarith

/-- Symmetry of `gaussianComparisonKernel` in the two query points `h` and `z`. -/
theorem gaussianComparisonKernel_symm {ι : Type*} (fFam : ι → ℝ → ℝ) (σ h z : ℝ) :
    gaussianComparisonKernel fFam σ h z = gaussianComparisonKernel fFam σ z h := by
  ext k b
  simp only [gaussianComparisonKernel_def, PMF.ofFintype_apply, max_comm, min_comm]

/-- For independent Gaussian observations `fHat (min h z)` and `fHat (max h z)` of curve `fFam k`
with variance `σ²` (`0 < σ`), the event `fHat (min h z) ≤ fHat (max h z)` has probability equal to
`(gaussianComparisonKernel fFam σ h z k true).toReal`. -/
theorem measureReal_le_eq_toReal_gaussianComparisonKernel {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {fFam : ι → ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {σ h z : ℝ} {k : ι} (hσ : 0 < σ)
    (hXY : IndepFun (fHat (min h z)) (fHat (max h z)) P)
    (hX : HasLaw (fHat (min h z)) (gaussianReal (fFam k (min h z)) ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw (fHat (max h z)) (gaussianReal (fFam k (max h z)) ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    P.real {ω | fHat (min h z) ω ≤ fHat (max h z) ω} =
      (gaussianComparisonKernel fFam σ h z k true).toReal := by
  rw [measureReal_le_of_indepFun_gaussianReal hσ hXY hX hY, toReal_gaussianComparisonKernel_true,
    neg_sub]

/-- Base-2 discrete Shannon entropy (in bits) of a finite-valued random variable `X` under `P`. -/
noncomputable def shannonEntropyBase2RV {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] (X : Ω → Y) (P : Measure Ω) : ℝ :=
  InformationTheory.shannonEntropyRVReal X P / Real.log 2

/-- Definitional equality for `shannonEntropyBase2RV`. -/
theorem shannonEntropyBase2RV_def {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] (X : Ω → Y) (P : Measure Ω) :
    shannonEntropyBase2RV X P = InformationTheory.shannonEntropyRVReal X P / Real.log 2 :=
  rfl

/-- Base-2 conditional discrete Shannon entropy (in bits) of `U` given `V` under `P`. -/
noncomputable def condEntropyBase2RV {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  InformationTheory.condEntropyRVReal U V P / Real.log 2

/-- Definitional equality for `condEntropyBase2RV`. -/
theorem condEntropyBase2RV_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyBase2RV U V P = InformationTheory.condEntropyRVReal U V P / Real.log 2 :=
  rfl

/-- Base-2 Kullback–Leibler divergence (in bits) between measures `μ` and `ν`. -/
noncomputable def klDivBase2 {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  (InformationTheory.klDiv μ ν).toReal / Real.log 2

/-- Definitional equality for `klDivBase2`. -/
theorem klDivBase2_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    klDivBase2 μ ν = (InformationTheory.klDiv μ ν).toReal / Real.log 2 :=
  rfl

/-- Nonnegativity of `klDivBase2`. -/
theorem klDivBase2_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ klDivBase2 μ ν :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

private lemma klDiv_pure_eq_ofReal_neg_log {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {pTheta : PMF ι} {kStar : ι} (hk : pTheta kStar ≠ 0) :
    InformationTheory.klDiv (PMF.pure kStar).toMeasure pTheta.toMeasure =
      ENNReal.ofReal (-Real.log (pTheta kStar).toReal) := by
  have hce := InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv
    (PMF.pure kStar) pTheta
  have hsh : InformationTheory.pmfShannonEntropy (PMF.pure kStar) = 0 := by
    rw [← InformationTheory.shannonEntropy_toMeasure, PMF.toMeasure_pure,
      InformationTheory.shannonEntropy_dirac]
  rw [hsh, zero_add, InformationTheory.pmfCrossEntropy_pure_left,
    ENNReal.log_pos_real hk (pTheta.apply_ne_top kStar), ← EReal.coe_neg,
    EReal.real_coe_toENNReal] at hce
  exact hce.symm

/-- When `pTheta kStar ≠ 0`, the relative entropy from the point mass at `kStar` to `pTheta` is
finite. -/
theorem klDivBase2_ne_top_of_pmf_ne_zero {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {pTheta : PMF ι} {kStar : ι} (hk : pTheta kStar ≠ 0) :
    InformationTheory.klDiv (PMF.pure kStar).toMeasure pTheta.toMeasure ≠ ⊤ := by
  rw [klDiv_pure_eq_ofReal_neg_log hk]
  exact ENNReal.ofReal_ne_top

/-- Closed-form evaluation of `klDivBase2` from the point mass `PMF.pure kStar` to `pTheta` when
`pTheta kStar ≠ 0`. -/
theorem klDivBase2_pure_eq {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {pTheta : PMF ι} {kStar : ι} (hk : pTheta kStar ≠ 0) :
    klDivBase2 (PMF.pure kStar).toMeasure pTheta.toMeasure =
      -Real.log (pTheta kStar).toReal / Real.log 2 := by
  have hpos : 0 < (pTheta kStar).toReal := ENNReal.toReal_pos hk (pTheta.apply_ne_top kStar)
  have hle : (pTheta kStar).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top (pTheta.coe_le_one kStar)
  have hnn : 0 ≤ -Real.log (pTheta kStar).toReal :=
    neg_nonneg.mpr (Real.log_nonpos hpos.le hle)
  rw [klDivBase2_def, klDiv_pure_eq_ofReal_neg_log hk, ENNReal.toReal_ofReal hnn]

/-! ### Section C: Predictive and Perfect Mutual Information -/

private lemma pmfShannonEntropyReal_bool (p : PMF Bool) :
    InformationTheory.pmfShannonEntropyReal p = Real.binEntropy (p true).toReal := by
  have hsum := PMF.sum_toReal_eq_one p
  rw [Fintype.sum_bool] at hsum
  have hfalse : (p false).toReal = 1 - (p true).toReal := by linarith
  rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_bool, hfalse,
    ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma toReal_bind_apply_fintype {ι β : Type*} [Fintype ι] (pTheta : PMF ι)
    (obsKernel : ι → PMF β) (y : β) :
    (pTheta.bind obsKernel y).toReal =
      ∑ k : ι, (pTheta k).toReal * (obsKernel k y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top (pTheta.apply_ne_top k)
      ((obsKernel k).apply_ne_top y)]
  exact Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_mul

private lemma shannonEntropyRVReal_snd_sbesJointMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    InformationTheory.shannonEntropyRVReal Prod.snd (sbesJointMeasure pTheta obsKernel) =
      Real.binEntropy (∑ k : ι, (pTheta k).toReal * (obsKernel k true).toReal) := by
  rw [InformationTheory.shannonEntropyRVReal_def, ← Measure.snd, sbesJointMeasure_snd,
    InformationTheory.shannonEntropyReal_toMeasure, pmfShannonEntropyReal_bool,
    toReal_bind_apply_fintype]

private lemma condEntropyRVReal_snd_fst_sbesJointMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) :
    InformationTheory.condEntropyRVReal Prod.snd Prod.fst (sbesJointMeasure pTheta obsKernel) =
      ∑ k : ι, (pTheta k).toReal * Real.binEntropy ((obsKernel k true).toReal) := by
  set ρ := sbesJointMeasure pTheta obsKernel
  have hmap : (ρ.map fun z : ι × Bool ↦ (z.2, z.1)) = ρ.map Prod.swap := rfl
  have hsnd : (ρ.map Prod.swap).snd = pTheta.toMeasure := by
    rw [Measure.snd_map_swap, sbesJointMeasure_fst]
  have hsing : ∀ (y : Bool) (k : ι),
      (ρ.map Prod.swap).real {(y, k)} = (pTheta k).toReal * (obsKernel k y).toReal := fun y k ↦ by
    rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton (y, k)),
      show Prod.swap ⁻¹' ({(y, k)} : Set (Bool × ι)) = {(k, y)} by ext ⟨a, b⟩; simp [and_comm],
      ← Measure.real, sbesJointMeasure_real_singleton]
  rw [InformationTheory.condEntropyRVReal_def, hmap, InformationTheory.condEntropyReal_def, hsnd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp_real : pTheta.toMeasure.real {k} = (pTheta k).toReal := by
    rw [Measure.real, pTheta.toMeasure_apply_singleton k (measurableSet_singleton k)]
  rw [hp_real]
  simp_rw [hsing]
  by_cases hpk : (pTheta k).toReal = 0
  · simp [hpk]
  · have hterm : ∀ y : Bool,
        (pTheta k).toReal * (obsKernel k y).toReal *
          Real.log ((pTheta k).toReal / ((pTheta k).toReal * (obsKernel k y).toReal)) =
        (pTheta k).toReal * Real.negMulLog ((obsKernel k y).toReal) := fun y ↦ by
      by_cases hqy : (obsKernel k y).toReal = 0
      · simp [hqy]
      · rw [← div_div, div_self hpk, one_div, Real.log_inv, Real.negMulLog]
        ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← InformationTheory.pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_bool]

/-- Predictive mutual information `Î(X*; ŷ | S^n)` (in bits) between the belief parameter and the
binary observation under `sbesJointMeasure pTheta obsKernel`. -/
noncomputable def predictiveMI {ι : Type*} [MeasurableSpace ι] (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) : ℝ :=
  (InformationTheory.mutualInfoRV Prod.fst Prod.snd (sbesJointMeasure pTheta obsKernel)).toReal /
    Real.log 2

/-- Definitional equality for `predictiveMI`. -/
theorem predictiveMI_def {ι : Type*} [MeasurableSpace ι] (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) :
    predictiveMI pTheta obsKernel =
      (InformationTheory.mutualInfoRV Prod.fst Prod.snd
        (sbesJointMeasure pTheta obsKernel)).toReal / Real.log 2 :=
  rfl

/-- Predictive mutual information is nonnegative. -/
theorem predictiveMI_nonneg {ι : Type*} [MeasurableSpace ι] (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) :
    0 ≤ predictiveMI pTheta obsKernel :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- Predictive mutual information vanishes if and only if the parameter coordinate and binary
observation coordinate are independent under `sbesJointMeasure pTheta obsKernel`. -/
theorem predictiveMI_eq_zero_iff_indepFun {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    predictiveMI pTheta obsKernel = 0 ↔
      (Prod.fst : ι × Bool → ι) ⟂ᵢ[sbesJointMeasure pTheta obsKernel] Prod.snd := by
  rw [predictiveMI_def, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    ENNReal.toReal_eq_zero_iff,
    or_iff_left (InformationTheory.mutualInfoRV_ne_top_of_fintype Prod.fst Prod.snd
      (sbesJointMeasure pTheta obsKernel)),
    InformationTheory.mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
      measurable_snd.aemeasurable]

/-- Observation-space entropy decomposition of `predictiveMI`: marginal observation entropy minus
conditional observation entropy given the parameter. -/
theorem predictiveMI_eq_condEntropy_sub {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    predictiveMI pTheta obsKernel =
      shannonEntropyBase2RV Prod.snd (sbesJointMeasure pTheta obsKernel) -
        condEntropyBase2RV Prod.snd Prod.fst (sbesJointMeasure pTheta obsKernel) := by
  rw [predictiveMI_def,
    InformationTheory.mutualInfoRV_comm measurable_fst.aemeasurable measurable_snd.aemeasurable,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      measurable_snd.aemeasurable measurable_fst.aemeasurable,
    sub_div, ← shannonEntropyBase2RV_def, ← condEntropyBase2RV_def]

/-- Parameter-space entropy decomposition of `predictiveMI`: prior parameter entropy minus
conditional parameter entropy given the observation. -/
theorem predictiveMI_eq_thetaEntropy_sub {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    predictiveMI pTheta obsKernel =
      shannonEntropyBase2RV Prod.fst (sbesJointMeasure pTheta obsKernel) -
        condEntropyBase2RV Prod.fst Prod.snd (sbesJointMeasure pTheta obsKernel) := by
  rw [predictiveMI_def,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      measurable_fst.aemeasurable measurable_snd.aemeasurable,
    sub_div, ← shannonEntropyBase2RV_def, ← condEntropyBase2RV_def]

/-- Base-2 marginal entropy of `Prod.fst` under `sbesJointMeasure pTheta obsKernel`. -/
@[simp, grind =]
theorem shannonEntropyBase2RV_fst_sbesJointMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    shannonEntropyBase2RV Prod.fst (sbesJointMeasure pTheta obsKernel) =
      InformationTheory.pmfShannonEntropyReal pTheta / Real.log 2 := by
  rw [shannonEntropyBase2RV_def, InformationTheory.shannonEntropyRVReal_def, ← Measure.fst,
    sbesJointMeasure_fst, InformationTheory.shannonEntropyReal_toMeasure]

/-- Binary-entropy evaluation of `predictiveMI` as the Jensen gap of `Real.binEntropy` divided by
`Real.log 2`. -/
theorem predictiveMI_eq_binEntropy_sub {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    predictiveMI pTheta obsKernel =
      (Real.binEntropy (∑ k : ι, (pTheta k).toReal * (obsKernel k true).toReal) -
        ∑ k : ι, (pTheta k).toReal * Real.binEntropy ((obsKernel k true).toReal)) /
        Real.log 2 := by
  rw [predictiveMI_eq_condEntropy_sub, shannonEntropyBase2RV_def, condEntropyBase2RV_def,
    shannonEntropyRVReal_snd_sbesJointMeasure, condEntropyRVReal_snd_fst_sbesJointMeasure, sub_div]

/-- Bayesian posterior belief `PMF ι` given binary observation `y`, falling back to the prior
`pTheta` if `y` has zero marginal probability `(pTheta.bind obsKernel) y = 0`. -/
noncomputable def sbesBayesPosteriorPMF {ι : Type*} (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) (y : Bool) : PMF ι :=
  if hy : (sbesJointPMF pTheta obsKernel).map Prod.snd y ≠ 0 then
    ((sbesJointPMF pTheta obsKernel).fiberCond Prod.snd y hy).map Prod.fst
  else pTheta

/-- Definitional equality for `sbesBayesPosteriorPMF`. -/
theorem sbesBayesPosteriorPMF_def {ι : Type*} (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) (y : Bool) :
    sbesBayesPosteriorPMF pTheta obsKernel y =
      if hy : (sbesJointPMF pTheta obsKernel).map Prod.snd y ≠ 0 then
        ((sbesJointPMF pTheta obsKernel).fiberCond Prod.snd y hy).map Prod.fst
      else pTheta :=
  rfl

/-- Bayes' rule evaluation of `sbesBayesPosteriorPMF pTheta obsKernel y k` when observation `y` has
nonzero marginal probability. -/
theorem sbesBayesPosteriorPMF_apply_of_ne_zero {ι : Type*} (pTheta : PMF ι)
    (obsKernel : ι → PMF Bool) {y : Bool} (hy : pTheta.bind obsKernel y ≠ 0) (k : ι) :
    sbesBayesPosteriorPMF pTheta obsKernel y k =
      pTheta k * obsKernel k y * (pTheta.bind obsKernel y)⁻¹ := by
  classical
  have hy' : (sbesJointPMF pTheta obsKernel).map Prod.snd y ≠ 0 := by
    rwa [sbesJointPMF_map_snd]
  rw [sbesBayesPosteriorPMF_def, dite_eq_left hy', PMF.map_fst_apply_fintype]
  have hsum : (∑ b : Bool, (sbesJointPMF pTheta obsKernel).fiberCond Prod.snd y hy' (k, b)) =
      (sbesJointPMF pTheta obsKernel).fiberCond Prod.snd y hy' (k, y) := by
    rw [Fintype.sum_bool]
    cases y <;> simp [PMF.fiberCond_apply]
  rw [hsum, PMF.fiberCond_apply, sbesJointPMF_map_snd]
  simp [sbesJointPMF_apply]

/-- Iterated-expectation Bayesian posterior entropy representation of `predictiveMI`, matching
both Entropy Search (`H(p(X*|S^n)) - E[H(p(X*|S^n, y))]`) and Predictive Entropy Search. -/
theorem predictiveMI_eq_posteriorEntropy_sub {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (pTheta : PMF ι) (obsKernel : ι → PMF Bool) :
    predictiveMI pTheta obsKernel =
      (InformationTheory.pmfShannonEntropyReal pTheta -
        ∑ k : ι, (pTheta k).toReal * ∑ y : Bool, (obsKernel k y).toReal *
          InformationTheory.pmfShannonEntropyReal (sbesBayesPosteriorPMF pTheta obsKernel y)) /
        Real.log 2 := by
  have hgroup := InformationTheory.pmfShannonEntropyReal_grouping
    (sbesJointPMF pTheta obsKernel) Prod.snd
  have hjoint : InformationTheory.pmfShannonEntropyReal (sbesJointPMF pTheta obsKernel) =
      InformationTheory.shannonEntropyRVReal Prod.snd (sbesJointMeasure pTheta obsKernel) +
        InformationTheory.condEntropyRVReal Prod.fst Prod.snd
          (sbesJointMeasure pTheta obsKernel) := by
    rw [← InformationTheory.shannonEntropyReal_toMeasure, ← sbesJointMeasure_def,
      InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal,
      InformationTheory.shannonEntropyRVReal_def, ← Measure.snd,
      InformationTheory.condEntropyRVReal_def]
    have hid : ((sbesJointMeasure pTheta obsKernel).map fun z : ι × Bool ↦ (z.1, z.2)) =
        sbesJointMeasure pTheta obsKernel := Measure.map_id
    rw [hid]
  have hsnd_sh : InformationTheory.pmfShannonEntropyReal
        ((sbesJointPMF pTheta obsKernel).map Prod.snd) =
      InformationTheory.shannonEntropyRVReal Prod.snd (sbesJointMeasure pTheta obsKernel) := by
    rw [sbesJointPMF_map_snd, ← InformationTheory.shannonEntropyReal_toMeasure,
      ← sbesJointMeasure_snd, Measure.snd, InformationTheory.shannonEntropyRVReal_def]
  have hcond_eq : InformationTheory.condEntropyRVReal Prod.fst Prod.snd
        (sbesJointMeasure pTheta obsKernel) =
      ∑ y : Bool, ((pTheta.bind obsKernel) y).toReal *
        InformationTheory.pmfShannonEntropyReal (sbesBayesPosteriorPMF pTheta obsKernel y) := by
    have h1 : InformationTheory.condEntropyRVReal Prod.fst Prod.snd
          (sbesJointMeasure pTheta obsKernel) =
        ∑ y : Bool, if hy : (sbesJointPMF pTheta obsKernel).map Prod.snd y ≠ 0 then
          ((sbesJointPMF pTheta obsKernel).map Prod.snd y).toReal *
            InformationTheory.pmfShannonEntropyReal
              ((sbesJointPMF pTheta obsKernel).fiberCond Prod.snd y hy)
        else 0 := by linarith
    rw [h1]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : (sbesJointPMF pTheta obsKernel).map Prod.snd y = 0
    · have hy0 : pTheta.bind obsKernel y = 0 := by rwa [← sbesJointPMF_map_snd]
      rw [dite_eq_right (not_not.mpr hy), hy0, ENNReal.toReal_zero, zero_mul]
    · rw [dite_eq_left hy, sbesBayesPosteriorPMF_def, dite_eq_left hy, ← sbesJointPMF_map_snd]
      congr 1
      symm
      refine (InformationTheory.pmfShannonEntropyReal_map_eq_iff _ Prod.fst).mpr
        fun a ha b hb hfst ↦ ?_
      rw [PMF.support_fiberCond] at ha hb
      exact Prod.ext hfst (ha.1.trans hb.1.symm)
  have hexp_comm : (∑ y : Bool, ((pTheta.bind obsKernel) y).toReal *
        InformationTheory.pmfShannonEntropyReal (sbesBayesPosteriorPMF pTheta obsKernel y)) =
      ∑ k : ι, (pTheta k).toReal * ∑ y : Bool, (obsKernel k y).toReal *
        InformationTheory.pmfShannonEntropyReal (sbesBayesPosteriorPMF pTheta obsKernel y) := by
    simp_rw [toReal_bind_apply_fintype, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [predictiveMI_eq_thetaEntropy_sub, shannonEntropyBase2RV_fst_sbesJointMeasure,
    condEntropyBase2RV_def, hcond_eq, hexp_comm, sub_div]

/-- Perfect mutual information functional `I*(X*; ŷ | S^n)` defined as marginal observation entropy
under `pTheta` minus conditional observation entropy at the true parameter `kStar`. -/
noncomputable def perfectMICond {ι : Type*} [MeasurableSpace ι] (pTheta : PMF ι) (kStar : ι)
    (obsKernel : ι → PMF Bool) : ℝ :=
  shannonEntropyBase2RV Prod.snd (sbesJointMeasure pTheta obsKernel) -
    shannonEntropyBase2RV Prod.snd (sbesJointMeasure (PMF.pure kStar) obsKernel)

/-- Definitional equality for `perfectMICond`. -/
theorem perfectMICond_def {ι : Type*} [MeasurableSpace ι] (pTheta : PMF ι) (kStar : ι)
    (obsKernel : ι → PMF Bool) :
    perfectMICond pTheta kStar obsKernel =
      shannonEntropyBase2RV Prod.snd (sbesJointMeasure pTheta obsKernel) -
        shannonEntropyBase2RV Prod.snd (sbesJointMeasure (PMF.pure kStar) obsKernel) :=
  rfl

/-- `perfectMICond` vanishes when `pTheta = PMF.pure kStar`. -/
@[simp, grind =]
theorem perfectMICond_pure_self {ι : Type*} [MeasurableSpace ι] (kStar : ι)
    (obsKernel : ι → PMF Bool) :
    perfectMICond (PMF.pure kStar) kStar obsKernel = 0 :=
  sub_self _

/-- Binary-entropy evaluation of `perfectMICond`. -/
theorem perfectMICond_eq_binEntropy_sub {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (pTheta : PMF ι) (kStar : ι) (obsKernel : ι → PMF Bool) :
    perfectMICond pTheta kStar obsKernel =
      (Real.binEntropy (∑ k : ι, (pTheta k).toReal * (obsKernel k true).toReal) -
        Real.binEntropy ((obsKernel kStar true).toReal)) / Real.log 2 := by
  have hpure : InformationTheory.shannonEntropyRVReal Prod.snd
      (sbesJointMeasure (PMF.pure kStar) obsKernel) =
        Real.binEntropy ((obsKernel kStar true).toReal) := by
    rw [InformationTheory.shannonEntropyRVReal_def, ← Measure.snd, sbesJointMeasure_snd,
      PMF.pure_bind, InformationTheory.shannonEntropyReal_toMeasure, pmfShannonEntropyReal_bool]
  rw [perfectMICond_def, shannonEntropyBase2RV_def, shannonEntropyBase2RV_def,
    shannonEntropyRVReal_snd_sbesJointMeasure, hpure, sub_div]

/-- Posterior-entropy formulation of perfect mutual information: prior parameter entropy minus
expected Bayesian posterior entropy under observations drawn from `obsKernel kStar`. -/
noncomputable def perfectMIPost {ι : Type*} [Fintype ι] (pTheta : PMF ι) (kStar : ι)
    (obsKernel : ι → PMF Bool) : ℝ :=
  (InformationTheory.pmfShannonEntropyReal pTheta -
    ∑ y : Bool, (obsKernel kStar y).toReal *
      InformationTheory.pmfShannonEntropyReal (sbesBayesPosteriorPMF pTheta obsKernel y)) /
    Real.log 2

/-- Definitional equality for `perfectMIPost`. -/
theorem perfectMIPost_def {ι : Type*} [Fintype ι] (pTheta : PMF ι) (kStar : ι)
    (obsKernel : ι → PMF Bool) :
    perfectMIPost pTheta kStar obsKernel =
      (InformationTheory.pmfShannonEntropyReal pTheta -
        ∑ y : Bool, (obsKernel kStar y).toReal *
          InformationTheory.pmfShannonEntropyReal (sbesBayesPosteriorPMF pTheta obsKernel y)) /
        Real.log 2 :=
  rfl

/-- `perfectMIPost` vanishes when `pTheta = PMF.pure kStar`. -/
@[simp, grind =]
theorem perfectMIPost_pure_self {ι : Type*} [Fintype ι] (kStar : ι)
    (obsKernel : ι → PMF Bool) :
    perfectMIPost (PMF.pure kStar) kStar obsKernel = 0 := by
  rw [perfectMIPost_def, InformationTheory.pmfShannonEntropyReal_pure]
  have hsum : (∑ y : Bool, (obsKernel kStar y).toReal *
      InformationTheory.pmfShannonEntropyReal
        (sbesBayesPosteriorPMF (PMF.pure kStar) obsKernel y)) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : obsKernel kStar y = 0
    · simp [hy]
    · have hbind : (PMF.pure kStar).bind obsKernel y ≠ 0 := by rwa [PMF.pure_bind]
      have hpost : sbesBayesPosteriorPMF (PMF.pure kStar) obsKernel y = PMF.pure kStar := by
        ext k
        rw [sbesBayesPosteriorPMF_apply_of_ne_zero (PMF.pure kStar) obsKernel hbind k,
          PMF.pure_bind]
        by_cases hk : k = kStar
        · subst hk
          rw [PMF.pure_apply_self, one_mul,
            ENNReal.mul_inv_cancel hy ((obsKernel k).apply_ne_top y)]
        · rw [PMF.pure_apply_of_ne kStar k hk, zero_mul, zero_mul]
      rw [hpost, InformationTheory.pmfShannonEntropyReal_pure, mul_zero]
  rw [hsum, sub_zero, zero_div]

end Papers.arxiv_2302_11386
