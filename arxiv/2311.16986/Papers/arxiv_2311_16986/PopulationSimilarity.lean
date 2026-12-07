module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Bakaryan, Yuliang Gu, Naira
   Hovakimyan, Tarek Abdelzaher, Christian Lebiere, "Multi-population opinion dynamics model",
   arXiv:2311.16986 (v1), https://arxiv.org/abs/2311.16986v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.Probability.Quantile
public import Papers.arxiv_2311_16986.IntegratedMeanFieldKernels
public import Papers.arxiv_2311_16986.LocalKernel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Population Similarity Measure and Time-Varying Multi-Population Framework

This module formalizes Section 3 (`Population Similarity Measure`) and Section 5 (`Time-Variant
Multi-Population Model`, framework and population-wise kernel classes) of Tigran Bakaryan, Yuliang
Gu, Naira Hovakimyan, Tarek Abdelzaher, and Christian Lebiere, *Multi-population opinion dynamics
model* (`arXiv:2311.16986v1`), under standard Lean axioms.

## Main declarations

- **Wasserstein population similarity, one-dimensional formulas, Dirac isometry, and empirical
  perturbation stability**: `Papers.arxiv_2311_16986.multiPopDist_nonneg`,
  `Papers.arxiv_2311_16986.multiPopDist_self`, `Papers.arxiv_2311_16986.multiPopDist_comm`,
  `Papers.arxiv_2311_16986.multiPopDist_eq_zero_iff_omega`,
  `Papers.arxiv_2311_16986.multiPopDist_triangle_omega`,
  `Papers.arxiv_2311_16986.dist_omegaWasserstein_one_eq_setIntegral_cdf`,
  `Papers.arxiv_2311_16986.dist_omegaWasserstein_eq_quantile_rpow`,
  `Papers.arxiv_2311_16986.diracOmega`, `Papers.arxiv_2311_16986.isometry_diracOmega`,
  `Papers.arxiv_2311_16986.subpopMembers`, `Papers.arxiv_2311_16986.subpopEmpiricalMeasure`,
  `Papers.arxiv_2311_16986.subpopEmpiricalProba`,
  `Papers.arxiv_2311_16986.subpopEmpiricalOmega`,
  `Papers.arxiv_2311_16986.cdf_subpopEmpiricalMeasure`,
  `Papers.arxiv_2311_16986.multiPopDist_subpopEmpiricalMeasure_le`,
  `Papers.arxiv_2311_16986.lipschitzWith_two_multiPopDist_subpopEmpirical`,
  `Papers.arxiv_2311_16986.continuous_multiPopDist_subpopEmpirical`.
- **Time-varying multi-population framework and population-similarity kernel classes**:
  `Papers.arxiv_2311_16986.timeVaryingMultiPopNorm`,
  `Papers.arxiv_2311_16986.timeVaryingMultiPopField`,
  `Papers.arxiv_2311_16986.timeVaryingMultiPopField_eq_intergroup_ingroup`,
  `Papers.arxiv_2311_16986.noThresholdPopKernel`,
  `Papers.arxiv_2311_16986.thresholdAbovePopKernel`,
  `Papers.arxiv_2311_16986.thresholdBelowPopKernel`,
  `Papers.arxiv_2311_16986.groupCohesionPopKernel`.

## Source correspondence

- `Multi-population-v2.tex`, Section 3:
  - `\eqref{statistical distance}` and metric axioms (lines 515--539): `multiPopDist_nonneg`,
    `multiPopDist_self`, `multiPopDist_comm`, `multiPopDist_eq_zero_iff_omega`,
    `multiPopDist_triangle_omega`.
  - One-dimensional analytic representation (lines 518--522): for $p = 1$, CDFs agree outside
    $\Omega = [-1, 1]$ (`cdf_eq_zero_of_lt_neg_one`, `cdf_eq_one_of_one_le`), yielding the integral
    over $\Omega = [-1, 1]$ (`multiPopDist_one_eq_setIntegral_cdf`,
    `dist_omegaWasserstein_one_eq_setIntegral_cdf`); for $1 \le p < \infty$, quantile functions
    take values in $\Omega = [-1, 1]$ on $(0, 1)$ (`quantile_mem_opinionSpace`) and integrate over
    $(0, 1)$ (`multiPopDist_eq_quantile_rpow`, `dist_omegaWasserstein_eq_quantile_rpow`).
  - Dirac norm/isometric embedding and empirical perturbation stability (lines 540--542):
    `diracOmega`, `multiPopDist_dirac_eq_opinionDist`, `dist_diracOmega_eq_opinionDist`,
    `isometry_diracOmega`, `multiPopDist_subpopEmpiricalMeasure_le`,
    `lipschitzWith_one_multiPopDist_subpopEmpirical_left`,
    `lipschitzWith_two_multiPopDist_subpopEmpirical`, `continuous_multiPopDist_subpopEmpirical`.
- Section 5, `\eqref{def-multi-dyn}`, `\eqref{multi-p-decomp}`, and Example 5.1
  (lines 681--749): `timeVaryingMultiPopNorm`, `timeVaryingMultiPopField`,
  `timeVaryingMultiPop_weighted_sum_decomp`, `timeVaryingMultiPopNorm_eq_sum_subpopMembers`,
  `timeVaryingMultiPopField_eq_intergroup_ingroup`, `noThresholdPopKernel`,
  `thresholdAbovePopKernel`, `thresholdBelowPopKernel`, `groupCohesionPopKernel`,
  `groupCohesionPopKernel_anti_gamma`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_16986

/-! ## 1. Wasserstein Metric Properties and One-Dimensional Analytic Formulas -/

section WassersteinProperties

/-- Nonnegativity of the real-valued `p`-Wasserstein distance `multiPopDist p μ ν`. -/
theorem multiPopDist_nonneg (p : ℝ≥0∞) (μ ν : Measure ℝ) : 0 ≤ multiPopDist p μ ν := by
  rw [multiPopDist_def]; exact ENNReal.toReal_nonneg

/-- Vanishing of `multiPopDist p` on the diagonal. -/
@[simp, grind =]
theorem multiPopDist_self (p : ℝ≥0∞) (μ : Measure ℝ) : multiPopDist p μ μ = 0 := by
  simp [multiPopDist_def]

/-- Symmetry of `multiPopDist p` between Borel measures on `ℝ`. -/
theorem multiPopDist_comm (p : ℝ≥0∞) (μ ν : Measure ℝ) :
    multiPopDist p μ ν = multiPopDist p ν μ := by
  rw [multiPopDist_def, multiPopDist_def, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Identity of indiscernibles for `multiPopDist p` (`1 ≤ p`) on `OmegaWasserstein p`. -/
@[grind =]
theorem multiPopDist_eq_zero_iff_omega {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ ν : OmegaWasserstein p) :
    multiPopDist p ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ) = 0 ↔ μ = ν := by
  rw [multiPopDist_omegaWasserstein, dist_eq_zero]

/-- Triangle inequality for `multiPopDist p` (`1 ≤ p`) on `OmegaWasserstein p`. -/
theorem multiPopDist_triangle_omega {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ ν ρ : OmegaWasserstein p) :
    multiPopDist p ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((ρ : ProbabilityMeasure ℝ) : Measure ℝ) ≤
      multiPopDist p ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
        ((ν : ProbabilityMeasure ℝ) : Measure ℝ) +
      multiPopDist p ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
        ((ρ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  simpa only [multiPopDist_omegaWasserstein] using dist_triangle μ ν ρ

/-- For any probability measure `μ` supported in `opinionSpace = [-1, 1]`, its cumulative
distribution function vanishes strictly to the left of `-1`. -/
theorem cdf_eq_zero_of_lt_neg_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ opinionSpace) {x : ℝ} (hx : x < -1) : cdf μ x = 0 := by
  rw [cdf_eq_real, MeasureTheory.measureReal_def, ← restrict_omega_eq_self hsupp,
    Measure.restrict_apply measurableSet_Iic]
  have hempty : Set.Iic x ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hyx, h1y, _⟩; linarith
  simp [hempty]

/-- For any probability measure `μ` supported in `opinionSpace = [-1, 1]`, its cumulative
distribution function equals `1` on `[1, ∞)`. -/
theorem cdf_eq_one_of_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ opinionSpace) {x : ℝ} (hx : 1 ≤ x) : cdf μ x = 1 := by
  rw [cdf_eq_real, MeasureTheory.measureReal_def]
  have hfull : μ (Set.Icc (-1 : ℝ) 1) = 1 := by
    have hr := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) (restrict_omega_eq_self hsupp)
    simpa [Measure.restrict_apply_univ] using hr
  have hle : μ (Set.Iic x) = 1 :=
    le_antisymm prob_le_one (hfull ▸ measure_mono fun y hy ↦ hy.2.trans hx)
  simp [hle]

/-- For any probability measure `μ` supported in `opinionSpace = [-1, 1]`, every interior quantile
level `u ∈ (0, 1)` satisfies `μ.quantile u ∈ opinionSpace`. -/
theorem quantile_mem_opinionSpace {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ opinionSpace) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    μ.quantile u ∈ opinionSpace := by
  have hcompl : μ opinionSpaceᶜ = 0 := by
    have hr := congrArg (fun ν : Measure ℝ ↦ ν (Set.Icc (-1 : ℝ) 1)ᶜ) (restrict_omega_eq_self hsupp)
    simpa [Measure.restrict_apply isClosed_Icc.measurableSet.compl] using hr.symm
  exact Set.ordConnected_Icc.quantile_mem hcompl hu.1 hu.2

/-- **One-dimensional `1`-Wasserstein CDF integral formula on `[-1, 1]`.**
For any two Borel probability measures `μ` and `ν` on `ℝ` supported in `opinionSpace = [-1, 1]`,
their `1`-Wasserstein distance equals `∫ x in opinionSpace, |cdf μ x - cdf ν x|`. -/
theorem multiPopDist_one_eq_setIntegral_cdf {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ.support ⊆ opinionSpace) (hν : ν.support ⊆ opinionSpace) :
    multiPopDist 1 μ ν = ∫ x in opinionSpace, |cdf μ x - cdf ν x| := by
  let f : ℝ → ℝ := fun x ↦ |cdf μ x - cdf ν x|
  have hf_meas : Measurable f :=
    continuous_abs.measurable.comp ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable)
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ abs_nonneg _
  have hf_out : ∀ x ∉ opinionSpace, f x = 0 := fun x hx ↦ by
    rcases lt_or_ge x (-1) with hlt | hge
    · simp [f, cdf_eq_zero_of_lt_neg_one hμ hlt, cdf_eq_zero_of_lt_neg_one hν hlt]
    · have hgt : 1 < x := by by_contra hle; exact hx ⟨hge, not_lt.mp hle⟩
      simp [f, cdf_eq_one_of_one_le hμ hgt.le, cdf_eq_one_of_one_le hν hgt.le]
  have hind : (fun x ↦ ENNReal.ofReal (f x)) =
      opinionSpace.indicator (fun x ↦ ENNReal.ofReal (f x)) := by
    ext x
    by_cases hx : x ∈ opinionSpace
    · exact (Set.indicator_of_mem hx (fun y ↦ ENNReal.ofReal (f y))).symm
    · rw [Set.indicator_of_notMem hx, hf_out x hx, ENNReal.ofReal_zero]
  rw [multiPopDist_def, TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  change (∫⁻ s, ENNReal.ofReal (f s)).toReal = ∫ x in opinionSpace, f x
  rw [hind, lintegral_indicator isClosed_Icc.measurableSet,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_meas.aestronglyMeasurable]

/-- **One-dimensional `1`-Wasserstein CDF integral formula on `OmegaWasserstein 1`.** -/
theorem dist_omegaWasserstein_one_eq_setIntegral_cdf (μ ν : OmegaWasserstein 1) :
    dist μ ν = ∫ x in opinionSpace,
      |cdf ((μ : ProbabilityMeasure ℝ) : Measure ℝ) x -
        cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ) x| := by
  rw [← multiPopDist_omegaWasserstein,
    multiPopDist_one_eq_setIntegral_cdf μ.support_subset ν.support_subset]

/-- **One-dimensional `p`-Wasserstein quantile `L^p(0, 1)` formula (`1 ≤ p < ∞`).** -/
theorem multiPopDist_eq_quantile_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    multiPopDist p μ ν =
      (∫ u in Set.Ioo (0 : ℝ) 1,
        |μ.quantile u - ν.quantile u| ^ p.toReal) ^ (1 / p.toReal) := by
  let g : ℝ → ℝ := fun u ↦ |μ.quantile u - ν.quantile u| ^ p.toReal
  have hg_meas : Measurable g :=
    (continuous_abs.measurable.comp
      ((Measure.measurable_quantile μ).sub (Measure.measurable_quantile ν))).pow_const p.toReal
  have hg_nn : ∀ u, 0 ≤ g u := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [multiPopDist_def,
    TauCeti.wassersteinEDist_eq_lintegral_rpow_enorm_quantile_sub Fact.out hp,
    ← ENNReal.toReal_rpow]
  congr 1
  have hen : ∀ u : ℝ, ‖μ.quantile u - ν.quantile u‖ₑ ^ p.toReal = ENNReal.ofReal (g u) :=
    fun u ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  simp_rw [hen]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable]

/-- **One-dimensional `p`-Wasserstein quantile `L^p(0, 1)` formula on `OmegaWasserstein p`.** -/
theorem dist_omegaWasserstein_eq_quantile_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ ν : OmegaWasserstein p) :
    dist μ ν =
      (∫ u in Set.Ioo (0 : ℝ) 1,
        |((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile u -
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ).quantile u| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [← multiPopDist_omegaWasserstein, multiPopDist_eq_quantile_rpow hp]

end WassersteinProperties

/-! ## 2. Isometric Dirac Embedding of the Opinion Space -/

section DiracEmbedding

/-- The Dirac probability law at `x ∈ opinionSpace` is supported in `opinionSpace = [-1, 1]`. -/
theorem support_diracProba_subset_opinionSpace {x : ℝ} (hx : x ∈ opinionSpace) :
    (diracProba x : Measure ℝ).support ⊆ opinionSpace :=
  Measure.support_subset_of_isClosed isClosed_Icc (by
    change (Measure.dirac x) opinionSpaceᶜ = 0
    rw [Measure.dirac_apply' x isClosed_Icc.measurableSet.compl]; simp [hx])

/-- Dirac point mass at an opinion `x ∈ opinionSpace` as an element of `OmegaWasserstein p`. -/
noncomputable def diracOmega (p : ℝ≥0∞) (x : ℝ) (hx : x ∈ opinionSpace) : OmegaWasserstein p :=
  OmegaWasserstein.mk p (diracProba x) (support_diracProba_subset_opinionSpace hx)

/-- Definitional unfolding of `diracOmega`. -/
theorem diracOmega_def (p : ℝ≥0∞) (x : ℝ) (hx : x ∈ opinionSpace) :
    diracOmega p x hx =
      OmegaWasserstein.mk p (diracProba x) (support_diracProba_subset_opinionSpace hx) := by rfl

@[simp, grind =]
theorem coe_diracOmega (p : ℝ≥0∞) (x : ℝ) (hx : x ∈ opinionSpace) :
    ((diracOmega p x hx : OmegaWasserstein p) : ProbabilityMeasure ℝ) = diracProba x :=
  OmegaWasserstein.coe_mk p (diracProba x) _

/-- For every nonzero exponent `p ≠ 0` and all `x, y : ℝ`, `multiPopDist p δ_x δ_y = |x - y|`. -/
theorem multiPopDist_dirac_of_ne_zero {p : ℝ≥0∞} (hp0 : p ≠ 0) (x y : ℝ) :
    multiPopDist p (Measure.dirac x) (Measure.dirac y) = opinionDist x y := by
  rw [multiPopDist_def, TauCeti.wassersteinEDist_dirac_dirac hp0, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, opinionDist_eq_dist]

/-- Compatibility of `multiPopDist p` (`1 ≤ p`) on Dirac measures with `opinionDist`. -/
@[simp, grind =]
theorem multiPopDist_dirac_eq_opinionDist {p : ℝ≥0∞} [Fact (1 ≤ p)] (x y : ℝ) :
    multiPopDist p (Measure.dirac x) (Measure.dirac y) = opinionDist x y :=
  multiPopDist_dirac_of_ne_zero (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' x y

/-- Distance between two Dirac laws in `OmegaWasserstein p` (`1 ≤ p`) equals `opinionDist`. -/
@[grind =]
theorem dist_diracOmega_eq_opinionDist {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : ℝ}
    (hx : x ∈ opinionSpace) (hy : y ∈ opinionSpace) :
    dist (diracOmega p x hx) (diracOmega p y hy) = opinionDist x y := by
  rw [← multiPopDist_omegaWasserstein, coe_diracOmega, coe_diracOmega]
  exact multiPopDist_dirac_eq_opinionDist x y

/-- The Dirac map `x ↦ δ_x` embeds `opinionSpace = [-1, 1]` isometrically into
`OmegaWasserstein p` for every exponent `1 ≤ p`. -/
theorem isometry_diracOmega (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Isometry (fun x : opinionSpace ↦ diracOmega p x.1 x.2) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_diracOmega_eq_opinionDist, opinionDist_eq_dist, Subtype.dist_eq]

end DiracEmbedding

/-! ## 3. Empirical Sub-Population Distributions and Perturbation Stability -/

section EmpiricalSubpopulations

private theorem finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, ih]

/-- Finite set of agents belonging to sub-population `k` under group assignment `grp`. -/
def subpopMembers {N P : ℕ} (grp : Fin N → Fin P) (k : Fin P) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ grp j = k

/-- Definitional unfolding of `subpopMembers`. -/
theorem subpopMembers_def {N P : ℕ} (grp : Fin N → Fin P) (k : Fin P) :
    subpopMembers grp k = Finset.univ.filter (fun j ↦ grp j = k) := by rfl

@[simp, grind =]
theorem mem_subpopMembers_iff {N P : ℕ} {grp : Fin N → Fin P} {k : Fin P} {j : Fin N} :
    j ∈ subpopMembers grp k ↔ grp j = k := by simp [subpopMembers]

/-- Every agent's own sub-population `subpopMembers grp (grp i)` is nonempty, as it contains `i`. -/
theorem subpopMembers_self_nonempty {N P : ℕ} (grp : Fin N → Fin P) (i : Fin N) :
    (subpopMembers grp (grp i)).Nonempty := ⟨i, mem_subpopMembers_iff.mpr rfl⟩

private theorem pairwiseDisjoint_subpopMembers {N P : ℕ} (grp : Fin N → Fin P) :
    ((Finset.univ : Finset (Fin P)) : Set (Fin P)).PairwiseDisjoint (subpopMembers grp) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦
    hne ((mem_subpopMembers_iff.mp hj₁).symm.trans (mem_subpopMembers_iff.mp hj₂))

private theorem biUnion_subpopMembers {N P : ℕ} (grp : Fin N → Fin P) :
    Finset.univ.biUnion (subpopMembers grp) = Finset.univ := by ext j; simp [mem_subpopMembers_iff]

/-- The cardinalities of `subpopMembers grp k` across `k : Fin P` sum to `N`. -/
theorem card_subpopMembers_sum {N P : ℕ} (grp : Fin N → Fin P) :
    ∑ k : Fin P, (subpopMembers grp k).card = N := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_subpopMembers grp), biUnion_subpopMembers,
    Finset.card_univ, Fintype.card_fin]

/-- Empirical Borel measure `(|Λ|⁻¹) • ∑_{j ∈ Λ} δ_{X^j}` of a finite agent subset `Λ`. -/
noncomputable def subpopEmpiricalMeasure {N : ℕ} (Λ : Finset (Fin N)) (X : Fin N → ℝ) :
    Measure ℝ :=
  ((Λ.card : ℝ≥0∞)⁻¹) • ∑ j ∈ Λ, Measure.dirac (X j)

/-- Definitional unfolding of `subpopEmpiricalMeasure`. -/
theorem subpopEmpiricalMeasure_def {N : ℕ} (Λ : Finset (Fin N)) (X : Fin N → ℝ) :
    subpopEmpiricalMeasure Λ X = ((Λ.card : ℝ≥0∞)⁻¹) • ∑ j ∈ Λ, Measure.dirac (X j) := by rfl

/-- Evaluation of `subpopEmpiricalMeasure Λ X` on any set `A : Set ℝ`. -/
theorem subpopEmpiricalMeasure_apply {N : ℕ} (Λ : Finset (Fin N)) (X : Fin N → ℝ) (A : Set ℝ) :
    subpopEmpiricalMeasure Λ X A = ((Λ.card : ℝ≥0∞)⁻¹) * ∑ j ∈ Λ, Measure.dirac (X j) A := by
  rw [subpopEmpiricalMeasure_def, smul_apply, finset_sum_measure_apply, smul_eq_mul]

@[simp, grind =]
theorem subpopEmpiricalMeasure_empty {N : ℕ} (X : Fin N → ℝ) :
    subpopEmpiricalMeasure ∅ X = 0 := by simp [subpopEmpiricalMeasure]

/-- For every nonempty agent subset `Λ`, `subpopEmpiricalMeasure Λ X` is a Borel probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_subpopEmpiricalMeasure {N : ℕ} {Λ : Finset (Fin N)}
    (hΛ : Λ.Nonempty) (X : Fin N → ℝ) : IsProbabilityMeasure (subpopEmpiricalMeasure Λ X) := by
  refine ⟨?_⟩
  rw [subpopEmpiricalMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hΛ.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Whenever `X ∈ opinionCube N`, the topological support of `subpopEmpiricalMeasure Λ X` is
contained in `opinionSpace = [-1, 1]`. -/
theorem support_subpopEmpiricalMeasure_subset_opinionSpace {N : ℕ} (Λ : Finset (Fin N))
    {X : Fin N → ℝ} (hX : X ∈ opinionCube N) :
    (subpopEmpiricalMeasure Λ X).support ⊆ opinionSpace := by
  refine Measure.support_subset_of_isClosed isClosed_Icc ?_
  change subpopEmpiricalMeasure Λ X opinionSpaceᶜ = 0
  rw [subpopEmpiricalMeasure_apply, Finset.sum_eq_zero fun j _ ↦ by
    rw [Measure.dirac_apply' (X j) isClosed_Icc.measurableSet.compl]
    exact Set.indicator_of_notMem (not_notMem.mpr (hX j)) 1, mul_zero]

/-- Empirical distribution of a nonempty agent subset `Λ` bundled as a `ProbabilityMeasure ℝ`. -/
noncomputable def subpopEmpiricalProba {N : ℕ} (Λ : Finset (Fin N)) (hΛ : Λ.Nonempty)
    (X : Fin N → ℝ) : ProbabilityMeasure ℝ :=
  ⟨subpopEmpiricalMeasure Λ X, isProbabilityMeasure_subpopEmpiricalMeasure hΛ X⟩

/-- Definitional unfolding of `subpopEmpiricalProba`. -/
theorem subpopEmpiricalProba_def {N : ℕ} (Λ : Finset (Fin N)) (hΛ : Λ.Nonempty) (X : Fin N → ℝ) :
    subpopEmpiricalProba Λ hΛ X =
      ⟨subpopEmpiricalMeasure Λ X, isProbabilityMeasure_subpopEmpiricalMeasure hΛ X⟩ := by rfl

@[simp, grind =]
theorem coe_subpopEmpiricalProba {N : ℕ} (Λ : Finset (Fin N)) (hΛ : Λ.Nonempty) (X : Fin N → ℝ) :
    ((subpopEmpiricalProba Λ hΛ X : ProbabilityMeasure ℝ) : Measure ℝ) =
      subpopEmpiricalMeasure Λ X := by rfl

/-- Empirical distribution of a nonempty agent subset `Λ` for `X ∈ opinionCube N` bundled in
`OmegaWasserstein p`. -/
noncomputable def subpopEmpiricalOmega (p : ℝ≥0∞) {N : ℕ} (Λ : Finset (Fin N)) (hΛ : Λ.Nonempty)
    (X : Fin N → ℝ) (hX : X ∈ opinionCube N) : OmegaWasserstein p :=
  OmegaWasserstein.mk p (subpopEmpiricalProba Λ hΛ X)
    (by rw [coe_subpopEmpiricalProba]
        exact support_subpopEmpiricalMeasure_subset_opinionSpace Λ hX)

@[simp, grind =]
theorem coe_subpopEmpiricalOmega (p : ℝ≥0∞) {N : ℕ} (Λ : Finset (Fin N)) (hΛ : Λ.Nonempty)
    (X : Fin N → ℝ) (hX : X ∈ opinionCube N) :
    ((subpopEmpiricalOmega p Λ hΛ X hX : OmegaWasserstein p) : ProbabilityMeasure ℝ) =
      subpopEmpiricalProba Λ hΛ X := OmegaWasserstein.coe_mk p _ _

/-- **Empirical cumulative distribution function formula.** -/
theorem cdf_subpopEmpiricalMeasure {N : ℕ} {Λ : Finset (Fin N)} (hΛ : Λ.Nonempty)
    (X : Fin N → ℝ) (y : ℝ) :
    cdf (subpopEmpiricalMeasure Λ X) y =
      ((Λ.card : ℝ)⁻¹) * ∑ j ∈ Λ, if X j ≤ y then 1 else 0 := by
  have : IsProbabilityMeasure (subpopEmpiricalMeasure Λ X) :=
    isProbabilityMeasure_subpopEmpiricalMeasure hΛ X
  rw [cdf_eq_real, MeasureTheory.measureReal_def, subpopEmpiricalMeasure_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  have hterm : ∀ j : Fin N, Measure.dirac (X j) (Set.Iic y) =
      if X j ≤ y then (1 : ℝ≥0∞) else 0 := fun j ↦ by
    rw [Measure.dirac_apply' (X j) measurableSet_Iic]
    by_cases hle : X j ≤ y <;> simp [hle]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum fun j _ ↦ by split_ifs <;> simp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private theorem hasFiniteMoment_subpopEmpiricalMeasure (p : ℝ≥0∞) {N : ℕ} (Λ : Finset (Fin N))
    (X : Fin N → ℝ) : TauCeti.HasFiniteMoment p (subpopEmpiricalMeasure Λ X) := by
  have : IsFiniteMeasure (subpopEmpiricalMeasure Λ X) := by
    rcases Λ.eq_empty_or_nonempty with rfl | hne
    · rw [subpopEmpiricalMeasure_empty]; infer_instance
    · have := isProbabilityMeasure_subpopEmpiricalMeasure hne X; infer_instance
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ)
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := ‖X‖)) ?_
  rw [MeasureTheory.ae_iff, subpopEmpiricalMeasure_apply, Finset.sum_eq_zero fun j _ ↦ by
    change Measure.dirac (X j) (Metric.closedBall (0 : ℝ) ‖X‖)ᶜ = 0
    rw [Measure.dirac_apply' (X j) Metric.isClosed_closedBall.measurableSet.compl]
    exact Set.indicator_of_notMem (not_notMem.mpr
      (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact norm_le_pi_norm X j))) 1, mul_zero]

private noncomputable def subpopEmpiricalWasserstein (p : ℝ≥0∞) {N : ℕ} (Λ : Finset (Fin N))
    (hΛ : Λ.Nonempty) (X : Fin N → ℝ) : TauCeti.WassersteinSpace p ℝ :=
  TauCeti.WassersteinSpace.mk (subpopEmpiricalProba Λ hΛ X)
    (by rw [coe_subpopEmpiricalProba]; exact hasFiniteMoment_subpopEmpiricalMeasure p Λ X)

private theorem dist_subpopEmpiricalWasserstein (p : ℝ≥0∞) [Fact (1 ≤ p)] {N : ℕ}
    {S₁ S₂ : Finset (Fin N)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (Z₁ Z₂ : Fin N → ℝ) :
    dist (subpopEmpiricalWasserstein p S₁ h₁ Z₁) (subpopEmpiricalWasserstein p S₂ h₂ Z₂) =
      multiPopDist p (subpopEmpiricalMeasure S₁ Z₁) (subpopEmpiricalMeasure S₂ Z₂) := by
  rw [TauCeti.WassersteinSpace.dist_def]
  dsimp only [subpopEmpiricalWasserstein]
  rw [TauCeti.WassersteinSpace.coe_mk, TauCeti.WassersteinSpace.coe_mk,
    coe_subpopEmpiricalProba, coe_subpopEmpiricalProba, ← multiPopDist_def]

private theorem wassersteinEDist_subpopEmpiricalMeasure_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {N : ℕ}
    {Λ : Finset (Fin N)} (hΛ : Λ.Nonempty) (X Y : Fin N → ℝ) :
    TauCeti.wassersteinEDist p (subpopEmpiricalMeasure Λ X) (subpopEmpiricalMeasure Λ Y) ≤
      ENNReal.ofReal (dist X Y) := by
  let π : Measure (ℝ × ℝ) := ((Λ.card : ℝ≥0∞)⁻¹) • ∑ j ∈ Λ, Measure.dirac (X j, Y j)
  have hπ : TauCeti.IsCoupling π (subpopEmpiricalMeasure Λ X) (subpopEmpiricalMeasure Λ Y) := by
    constructor
    · refine Measure.ext fun s hs ↦ ?_
      rw [Measure.fst, Measure.map_apply measurable_fst hs, subpopEmpiricalMeasure_apply,
        smul_apply, finset_sum_measure_apply, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]; rfl
    · refine Measure.ext fun s hs ↦ ?_
      rw [Measure.snd, Measure.map_apply measurable_snd hs, subpopEmpiricalMeasure_apply,
        smul_apply, finset_sum_measure_apply, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs]; rfl
  have : IsProbabilityMeasure (subpopEmpiricalMeasure Λ X) :=
    isProbabilityMeasure_subpopEmpiricalMeasure hΛ X
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  refine (TauCeti.wassersteinEDist_le hπ p).trans ?_
  have hc : eLpNorm (fun _ : ℝ × ℝ ↦ ENNReal.ofReal (dist X Y)) p π =
      ENNReal.ofReal (dist X Y) := by
    rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero π)]; simp
  rw [← hc]
  refine eLpNorm_mono_eNorm_ae measurable_edist.aestronglyMeasurable ?_
  simp only [eNorm_eq_self]
  rw [MeasureTheory.ae_iff]
  have hmeas : MeasurableSet {z : ℝ × ℝ | ¬ edist z.1 z.2 ≤ ENNReal.ofReal (dist X Y)} := by
    simp only [not_le]; exact measurableSet_lt measurable_const measurable_edist
  dsimp only [π]
  rw [smul_apply, finset_sum_measure_apply, smul_eq_mul, Finset.sum_eq_zero fun j _ ↦ by
    rw [Measure.dirac_apply' (X j, Y j) hmeas]
    refine Set.indicator_of_notMem ?_ 1
    simp only [Set.mem_ofPred_eq, not_not, edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_le_pi_dist X Y j), mul_zero]

/-- **Empirical Wasserstein perturbation stability.**
Perturbing an `N`-agent opinion profile from `X` to `Y` shifts the empirical distribution of any
nonempty sub-population `Λ` by at most `dist X Y` in `p`-Wasserstein distance (`1 ≤ p`). -/
theorem multiPopDist_subpopEmpiricalMeasure_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    {Λ : Finset (Fin N)} (hΛ : Λ.Nonempty) (X Y : Fin N → ℝ) :
    multiPopDist p (subpopEmpiricalMeasure Λ X) (subpopEmpiricalMeasure Λ Y) ≤ dist X Y := by
  rw [multiPopDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_subpopEmpiricalMeasure_le p hΛ X Y)).trans_eq
      (ENNReal.toReal_ofReal dist_nonneg)

/-- `1`-Lipschitz stability of `X ↦ subpopEmpiricalMeasure Λ X` against any fixed reference law
`ρ` in `OmegaWasserstein p` (`1 ≤ p`). -/
theorem lipschitzWith_one_multiPopDist_subpopEmpirical_left {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    {Λ : Finset (Fin N)} (hΛ : Λ.Nonempty) (ρ : OmegaWasserstein p) :
    LipschitzWith 1 (fun X : Fin N → ℝ ↦
      multiPopDist p (subpopEmpiricalMeasure Λ X)
        ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) := by
  let ρW : TauCeti.WassersteinSpace p ℝ :=
    TauCeti.WassersteinSpace.mk (ρ : ProbabilityMeasure ℝ)
      (hasFiniteMoment_of_support_subset_omega p ρ.support_subset)
  have hre : ∀ Z : Fin N → ℝ,
      multiPopDist p (subpopEmpiricalMeasure Λ Z) ((ρ : ProbabilityMeasure ℝ) : Measure ℝ) =
        dist (subpopEmpiricalWasserstein p Λ hΛ Z) ρW := fun Z ↦ by
    rw [multiPopDist_def, TauCeti.WassersteinSpace.dist_def]
    dsimp only [subpopEmpiricalWasserstein, ρW]
    rw [TauCeti.WassersteinSpace.coe_mk, TauCeti.WassersteinSpace.coe_mk, coe_subpopEmpiricalProba]
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  rw [NNReal.coe_one, one_mul, hre X, hre Y, Real.dist_eq]
  exact (abs_dist_sub_le (subpopEmpiricalWasserstein p Λ hΛ X)
    (subpopEmpiricalWasserstein p Λ hΛ Y) ρW).trans
      ((dist_subpopEmpiricalWasserstein p hΛ hΛ X Y).trans_le
        (multiPopDist_subpopEmpiricalMeasure_le (p := p) hΛ X Y))

/-- `2`-Lipschitz continuity of `X ↦ multiPopDist p (subpopEmpiricalMeasure Λ₁ X)
(subpopEmpiricalMeasure Λ₂ X)` on `Fin N → ℝ` for nonempty subsets `Λ₁, Λ₂` and `1 ≤ p`. -/
theorem lipschitzWith_two_multiPopDist_subpopEmpirical {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    {Λ₁ Λ₂ : Finset (Fin N)} (hΛ₁ : Λ₁.Nonempty) (hΛ₂ : Λ₂.Nonempty) :
    LipschitzWith 2 (fun X : Fin N → ℝ ↦
      multiPopDist p (subpopEmpiricalMeasure Λ₁ X) (subpopEmpiricalMeasure Λ₂ X)) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  let μ₁ := subpopEmpiricalWasserstein p Λ₁ hΛ₁
  let μ₂ := subpopEmpiricalWasserstein p Λ₂ hΛ₂
  rw [← dist_subpopEmpiricalWasserstein p hΛ₁ hΛ₂ X X,
    ← dist_subpopEmpiricalWasserstein p hΛ₁ hΛ₂ Y Y,
    Real.dist_eq, show ((2 : ℝ≥0) : ℝ) = 2 by norm_num]
  calc |dist (μ₁ X) (μ₂ X) - dist (μ₁ Y) (μ₂ Y)|
      ≤ |dist (μ₁ X) (μ₂ X) - dist (μ₁ Y) (μ₂ X)| +
          |dist (μ₁ Y) (μ₂ X) - dist (μ₁ Y) (μ₂ Y)| := abs_sub_le _ _ _
    _ ≤ dist (μ₁ X) (μ₁ Y) + dist (μ₂ X) (μ₂ Y) :=
        add_le_add (abs_dist_sub_le (μ₁ X) (μ₁ Y) (μ₂ X)) (by
          rw [dist_comm (μ₁ Y) (μ₂ X), dist_comm (μ₁ Y) (μ₂ Y)]
          exact abs_dist_sub_le (μ₂ X) (μ₂ Y) (μ₁ Y))
    _ ≤ dist X Y + dist X Y :=
        add_le_add
          ((dist_subpopEmpiricalWasserstein p hΛ₁ hΛ₁ X Y).trans_le
            (multiPopDist_subpopEmpiricalMeasure_le (p := p) hΛ₁ X Y))
          ((dist_subpopEmpiricalWasserstein p hΛ₂ hΛ₂ X Y).trans_le
            (multiPopDist_subpopEmpiricalMeasure_le (p := p) hΛ₂ X Y))
    _ = 2 * dist X Y := by ring

/-- Continuity of `X ↦ multiPopDist p (subpopEmpiricalMeasure Λ₁ X) (subpopEmpiricalMeasure Λ₂ X)`
for nonempty agent subsets `Λ₁, Λ₂` and `1 ≤ p`. -/
theorem continuous_multiPopDist_subpopEmpirical {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    {Λ₁ Λ₂ : Finset (Fin N)} (hΛ₁ : Λ₁.Nonempty) (hΛ₂ : Λ₂.Nonempty) :
    Continuous (fun X : Fin N → ℝ ↦
      multiPopDist p (subpopEmpiricalMeasure Λ₁ X) (subpopEmpiricalMeasure Λ₂ X)) :=
  (lipschitzWith_two_multiPopDist_subpopEmpirical hΛ₁ hΛ₂).continuous

end EmpiricalSubpopulations

/-! ## 4. Time-Varying Multi-Population Dynamics and Population Kernel Classes -/

section TimeVaryingModel

/-- Normalization factor of the general time-varying multi-population model, summing
`K(μ_t^{Λ(i)}, μ_t^{Λ(j)}, σ_i) * κ_d(X^i, X^j, ε_i)` across all `N` agents. -/
noncomputable def timeVaryingMultiPopNorm {N P : ℕ} (grp : Fin N → Fin P)
    (μ : ℝ → Fin P → Measure ℝ) (K : Measure ℝ → Measure ℝ → ℝ → ℝ)
    (σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  nonautConsensusNorm
    (fun s Z r j ↦ K (μ s (grp r)) (μ s (grp j)) (σ r) * κ_d (Z r) (Z j) (ε r)) t X i

/-- Vector field of the general time-varying multi-population opinion dynamics model. -/
noncomputable def timeVaryingMultiPopField {N P : ℕ} (grp : Fin N → Fin P)
    (μ : ℝ → Fin P → Measure ℝ) (K : Measure ℝ → Measure ℝ → ℝ → ℝ)
    (α σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  nonautConsensusField α (fun _ _ ↦ 1)
    (fun s Z r j ↦ K (μ s (grp r)) (μ s (grp j)) (σ r) * κ_d (Z r) (Z j) (ε r)) t X i

/-- Unfolding of `timeVaryingMultiPopNorm`. -/
theorem timeVaryingMultiPopNorm_def {N P : ℕ} (grp : Fin N → Fin P)
    (μ : ℝ → Fin P → Measure ℝ) (K : Measure ℝ → Measure ℝ → ℝ → ℝ)
    (σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    timeVaryingMultiPopNorm grp μ K σ ε κ_d t X i =
      ∑ j : Fin N, K (μ t (grp i)) (μ t (grp j)) (σ i) * κ_d (X i) (X j) (ε i) := by
  rw [timeVaryingMultiPopNorm, nonautConsensusNorm_def]

/-- Unfolding of `timeVaryingMultiPopField`. -/
theorem timeVaryingMultiPopField_def {N P : ℕ} (grp : Fin N → Fin P)
    (μ : ℝ → Fin P → Measure ℝ) (K : Measure ℝ → Measure ℝ → ℝ → ℝ)
    (α σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    timeVaryingMultiPopField grp μ K α σ ε κ_d t X i =
      -α i * X i + (α i / timeVaryingMultiPopNorm grp μ K σ ε κ_d t X i) *
        ∑ j : Fin N, K (μ t (grp i)) (μ t (grp j)) (σ i) * κ_d (X i) (X j) (ε i) * X j := by
  simp [timeVaryingMultiPopField, timeVaryingMultiPopNorm, nonautConsensusField_def]

/-- **Intergroup / in-group interaction sum decomposition.**
Partitions the weighted opinion sum across all `N` agents into an outer intergroup sum over the `P`
sub-populations and an inner in-group sum over `subpopMembers grp k`. -/
theorem timeVaryingMultiPop_weighted_sum_decomp {N P : ℕ} (grp : Fin N → Fin P)
    (μ : ℝ → Fin P → Measure ℝ) (K : Measure ℝ → Measure ℝ → ℝ → ℝ)
    (σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, K (μ t (grp i)) (μ t (grp j)) (σ i) * κ_d (X i) (X j) (ε i) * X j =
      ∑ k : Fin P, K (μ t (grp i)) (μ t k) (σ i) *
        ∑ j ∈ subpopMembers grp k, κ_d (X i) (X j) (ε i) * X j := by
  conv_lhs => rw [← biUnion_subpopMembers grp]
  rw [Finset.sum_biUnion (pairwiseDisjoint_subpopMembers grp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [mem_subpopMembers_iff.mp hj, mul_assoc]

/-- Intergroup / in-group decomposition of `timeVaryingMultiPopNorm`. -/
theorem timeVaryingMultiPopNorm_eq_sum_subpopMembers {N P : ℕ} (grp : Fin N → Fin P)
    (μ : ℝ → Fin P → Measure ℝ) (K : Measure ℝ → Measure ℝ → ℝ → ℝ)
    (σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    timeVaryingMultiPopNorm grp μ K σ ε κ_d t X i =
      ∑ k : Fin P, K (μ t (grp i)) (μ t k) (σ i) *
        ∑ j ∈ subpopMembers grp k, κ_d (X i) (X j) (ε i) := by
  rw [timeVaryingMultiPopNorm_def]
  conv_lhs => rw [← biUnion_subpopMembers grp]
  rw [Finset.sum_biUnion (pairwiseDisjoint_subpopMembers grp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [mem_subpopMembers_iff.mp hj]

/-- Intergroup / in-group decomposition of `timeVaryingMultiPopField`. -/
theorem timeVaryingMultiPopField_eq_intergroup_ingroup {N P : ℕ} (grp : Fin N → Fin P)
    (μ : ℝ → Fin P → Measure ℝ) (K : Measure ℝ → Measure ℝ → ℝ → ℝ)
    (α σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    timeVaryingMultiPopField grp μ K α σ ε κ_d t X i =
      -α i * X i + (α i / timeVaryingMultiPopNorm grp μ K σ ε κ_d t X i) *
        ∑ k : Fin P, K (μ t (grp i)) (μ t k) (σ i) *
          ∑ j ∈ subpopMembers grp k, κ_d (X i) (X j) (ε i) * X j := by
  rw [timeVaryingMultiPopField_def, timeVaryingMultiPop_weighted_sum_decomp]

end TimeVaryingModel

section PopulationKernels

private theorem isPiecewiseContinuous_ite_diag {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ if q.1 ≤ q.2 then f q else g q) := by
  have hm : Measurable (fun q : ℝ × ℝ ↦ if q.1 ≤ q.2 then f q else g q) :=
    Measurable.ite (isClosed_le continuous_fst continuous_snd).measurableSet
      hf.measurable hg.measurable
  have hbdd : ∀ S : Set (ℝ × ℝ), IsCompact S →
      ∃ M : ℝ, ∀ q ∈ S, ‖if q.1 ≤ q.2 then f q else g q‖ ≤ M := fun S hS ↦ by
    obtain ⟨Mf, hMf⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨Mg, hMg⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max Mf Mg, fun q hq ↦ ?_⟩
    split_ifs
    · exact (hMf q hq).trans (le_max_left Mf Mg)
    · exact (hMg q hq).trans (le_max_right Mf Mg)
  have hdiag : volume {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ,
      Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have hslice : ∀ w : ℝ, Prod.mk w ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {w} := fun w ↦ by
      ext σ; simp [eq_comm]
    simp_rw [hslice, Real.volume_singleton, lintegral_zero]
  have hae : ∀ᵐ q : ℝ × ℝ ∂volume,
      ContinuousAt (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then f p else g p) q := by
    have hae_ne : ∀ᵐ q : ℝ × ℝ ∂volume, q.1 ≠ q.2 := by
      rw [MeasureTheory.ae_iff]; simpa [Classical.not_not] using hdiag
    filter_upwards [hae_ne] with q hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine hf.continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hlt] with p hp
      exact (ite_eq_left hp.le).symm
    · refine hg.continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hgt] with p hp
      exact (ite_eq_right (not_le_of_gt hp)).symm
  exact isPiecewiseContinuous_iff.mpr ⟨hm, hbdd, hae⟩

/-- Threshold-free exponential population-similarity kernel `K(w, σ) = exp (-w)`. -/
noncomputable def noThresholdPopKernel (w _σ : ℝ) : ℝ := Real.exp (-w)

/-- Definitional unfolding of `noThresholdPopKernel`. -/
theorem noThresholdPopKernel_def (w σ : ℝ) : noThresholdPopKernel w σ = Real.exp (-w) := by rfl

/-- Strict positivity of `noThresholdPopKernel`. -/
theorem noThresholdPopKernel_pos (w σ : ℝ) : 0 < noThresholdPopKernel w σ := Real.exp_pos (-w)

@[simp, grind =]
theorem noThresholdPopKernel_zero_left (σ : ℝ) : noThresholdPopKernel 0 σ = 1 := by
  simp [noThresholdPopKernel]

/-- `noThresholdPopKernel` is piecewise continuous on `ℝ × ℝ`. -/
theorem isPiecewiseContinuous_noThresholdPopKernel :
    IsPiecewiseContinuous (Function.uncurry noThresholdPopKernel) :=
  isPiecewiseContinuous_of_continuous (Real.continuous_exp.comp continuous_fst.neg)

/-- Population-similarity kernel with upper threshold `σ`: `K_base w` for `w ≤ σ`, `0` otherwise. -/
noncomputable def thresholdAbovePopKernel (K_base : ℝ → ℝ) (w σ : ℝ) : ℝ :=
  if w ≤ σ then K_base w else 0

/-- Definitional unfolding of `thresholdAbovePopKernel`. -/
theorem thresholdAbovePopKernel_def (K_base : ℝ → ℝ) (w σ : ℝ) :
    thresholdAbovePopKernel K_base w σ = if w ≤ σ then K_base w else 0 := by rfl

@[simp, grind =]
theorem thresholdAbovePopKernel_of_le {K_base : ℝ → ℝ} {w σ : ℝ} (h : w ≤ σ) :
    thresholdAbovePopKernel K_base w σ = K_base w := ite_eq_left h

@[simp, grind =]
theorem thresholdAbovePopKernel_of_gt {K_base : ℝ → ℝ} {w σ : ℝ} (h : σ < w) :
    thresholdAbovePopKernel K_base w σ = 0 := ite_eq_right (not_le_of_gt h)

/-- Piecewise continuity of `thresholdAbovePopKernel K_base` on `ℝ × ℝ` for continuous `K_base`. -/
theorem isPiecewiseContinuous_thresholdAbovePopKernel {K_base : ℝ → ℝ} (hK : Continuous K_base) :
    IsPiecewiseContinuous (Function.uncurry (thresholdAbovePopKernel K_base)) :=
  isPiecewiseContinuous_ite_diag (hK.comp continuous_fst) continuous_const

/-- Population-similarity kernel with lower threshold `σ`: `0` for `w ≤ σ`, `K_base w` otherwise. -/
noncomputable def thresholdBelowPopKernel (K_base : ℝ → ℝ) (w σ : ℝ) : ℝ :=
  if w ≤ σ then 0 else K_base w

/-- Definitional unfolding of `thresholdBelowPopKernel`. -/
theorem thresholdBelowPopKernel_def (K_base : ℝ → ℝ) (w σ : ℝ) :
    thresholdBelowPopKernel K_base w σ = if w ≤ σ then 0 else K_base w := by rfl

@[simp, grind =]
theorem thresholdBelowPopKernel_of_le {K_base : ℝ → ℝ} {w σ : ℝ} (h : w ≤ σ) :
    thresholdBelowPopKernel K_base w σ = 0 := ite_eq_left h

@[simp, grind =]
theorem thresholdBelowPopKernel_of_gt {K_base : ℝ → ℝ} {w σ : ℝ} (h : σ < w) :
    thresholdBelowPopKernel K_base w σ = K_base w := ite_eq_right (not_le_of_gt h)

/-- Piecewise continuity of `thresholdBelowPopKernel K_base` on `ℝ × ℝ` for continuous `K_base`. -/
theorem isPiecewiseContinuous_thresholdBelowPopKernel {K_base : ℝ → ℝ} (hK : Continuous K_base) :
    IsPiecewiseContinuous (Function.uncurry (thresholdBelowPopKernel K_base)) :=
  isPiecewiseContinuous_ite_diag continuous_const (hK.comp continuous_fst)

/-- Group-cohesion population-similarity kernel `exp (-Γ * w)` for `w ≤ σ` and `0` otherwise. -/
noncomputable def groupCohesionPopKernel (Γ w σ : ℝ) : ℝ :=
  thresholdAbovePopKernel (fun u ↦ Real.exp (-Γ * u)) w σ

/-- Definitional unfolding of `groupCohesionPopKernel`. -/
theorem groupCohesionPopKernel_def (Γ w σ : ℝ) :
    groupCohesionPopKernel Γ w σ = if w ≤ σ then Real.exp (-Γ * w) else 0 := by rfl

/-- Nonnegativity of `groupCohesionPopKernel`. -/
theorem groupCohesionPopKernel_nonneg (Γ w σ : ℝ) : 0 ≤ groupCohesionPopKernel Γ w σ := by
  rw [groupCohesionPopKernel_def]; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- At `w = 0` and nonnegative threshold `0 ≤ σ`, `groupCohesionPopKernel` evaluates to `1`. -/
@[simp, grind =]
theorem groupCohesionPopKernel_zero_left (Γ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    groupCohesionPopKernel Γ 0 σ = 1 := by simp [groupCohesionPopKernel_def, hσ]

/-- Upper bound `groupCohesionPopKernel Γ w σ ≤ 1` for `0 ≤ Γ` and `0 ≤ w`. -/
theorem groupCohesionPopKernel_le_one {Γ w : ℝ} (hΓ : 0 ≤ Γ) (hw : 0 ≤ w) (σ : ℝ) :
    groupCohesionPopKernel Γ w σ ≤ 1 := by
  rw [groupCohesionPopKernel_def]; split_ifs
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · exact zero_le_one

/-- Anti-monotonicity of `groupCohesionPopKernel Γ w σ` with respect to `Γ` for `0 ≤ w ≤ σ`. -/
theorem groupCohesionPopKernel_anti_gamma {w σ : ℝ} (hw0 : 0 ≤ w) (hwσ : w ≤ σ) :
    Antitone (fun Γ : ℝ ↦ groupCohesionPopKernel Γ w σ) := fun _ _ _ ↦ by
  simp only [groupCohesionPopKernel_def, ite_eq_left hwσ]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Piecewise continuity of `groupCohesionPopKernel Γ` on `ℝ × ℝ`. -/
theorem isPiecewiseContinuous_groupCohesionPopKernel (Γ : ℝ) :
    IsPiecewiseContinuous (Function.uncurry (groupCohesionPopKernel Γ)) :=
  isPiecewiseContinuous_thresholdAbovePopKernel
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

end PopulationKernels

end Papers.arxiv_2311_16986
