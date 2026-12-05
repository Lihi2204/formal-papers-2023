module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Fout, Bailey K. Fosdick, "Fr\'echet
   Covariance and MANOVA Tests for Random Objects in Multiple Metric Spaces", arXiv:2306.12066,
   https://arxiv.org/abs/2306.12066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2306_12066.Basic
public import Papers.arxiv_2306_12066.Consistency
public import Papers.arxiv_2306_12066.Covariance
public import Papers.arxiv_2306_12066.ManovaStatistics
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel

/-!
# Simulation Scenarios and Joint Non-Vacuity Witnesses

This module formalizes the mathematical properties underlying the two simulation scenarios in
Section 6 of Fout and Fosdick (`arXiv:2306.12066`), together with concrete intended-domain joint
satisfiability witnesses for the main theoretical results of the paper under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_12066.unitVarGaussianWasserstein`,
  `Papers.arxiv_2306_12066.isometry_unitVarGaussianWasserstein`,
  `Papers.arxiv_2306_12066.dist_unitVarGaussianWasserstein`,
  `Papers.arxiv_2306_12066.sq_integral_sub_le_dist_unitVarGaussianWasserstein_sq`,
  `Papers.arxiv_2306_12066.frechetVariance_map_unitVarGaussianWasserstein`,
  `Papers.arxiv_2306_12066.isFrechetMean_map_unitVarGaussianWasserstein`,
  `Papers.arxiv_2306_12066.isFrechetMean_map_unitVarGaussianWasserstein_iff`:
  isometric embedding $a \mapsto N(a, 1)$ into `TauCeti.WassersteinSpace 2 ℝ`, exact quadratic
  Wasserstein parallel-axis decomposition, population Fréchet variance $\mathrm{Var}(a)$, and
  existence and uniqueness of the population Fréchet mean $N(E[a], 1)$ over the entire quadratic
  Wasserstein space.
* `Papers.arxiv_2306_12066.pillaiDistTrace_eq_of_dist_eq`,
  `Papers.arxiv_2306_12066.pillaiDistTrace_eq_of_isometry_group`,
  `Papers.arxiv_2306_12066.pillaiDistTrace_scenario1_shift_invariant`:
  invariance of the distance-vector Pillai–Bartlett trace $\Lambda_{\mathrm{pillai}, d}$ under
  groupwise metric isometries and exact blindness to mean shifts $\delta \in \mathbb{R}$ in
  Scenario 1 Study 1.
* `Papers.arxiv_2306_12066.scenario2Space`,
  `Papers.arxiv_2306_12066.graphLaplacianMap`,
  `Papers.arxiv_2306_12066.frobenius_dist_lapMatrix_eq_zero_iff`,
  `Papers.arxiv_2306_12066.isBounded_range_lapMatrix`:
  product metric spaces of `k`-vertex simple graph Laplacians under the Frobenius metric and
  Euclidean node covariates, Frobenius faithfulness on simple graphs, degree-diagonal Lipschitz
  recovery, and uniform boundedness of the graph Laplacian image.
* `Papers.arxiv_2306_12066.exists_witness_sampleFrechetCov_tendstoInMeasure`,
  `Papers.arxiv_2306_12066.exists_witness_posDef_frechetCovMatrix`:
  concrete intended-domain joint satisfiability witnesses for weak consistency of sample Fréchet
  covariance on bounded Polish spaces and strict positive definiteness of population Fréchet
  covariance matrices on non-Euclidean Wasserstein spaces.

## Source correspondence

* Section 6.1 (`main.tex` lines 543–675): Scenario 1 unit-variance normal distributions in
  `WassersteinSpace 2 ℝ`, Fréchet mean $N(E[a], 1)$ and Fréchet variance $\mathrm{Var}(a)$ (lines
  546–548), Study 3 centered covariance under independence (lines 584–586), and location-shift
  invariance of $\Lambda_{\mathrm{pillai}, d}$ in Study 1 (lines 657–659).
* Section 6.2 (`main.tex` lines 677–771): Scenario 2 simple graph Laplacians equipped with the
  Frobenius metric paired with node covariates in $\mathbb{R}^k$ ($k = 10$, lines 679–682,
  708–712).

## Formalization Notes

None for the Section 6 simulation scenarios formalized here; statement discrepancies in earlier
sections are documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12066

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal BigOperators Topology

/-! ### 1. Unit-Variance Normal Distributions in `WassersteinSpace 2 ℝ` -/

section Scenario1Wasserstein

/-- Every univariate normal distribution `gaussianReal a v` has finite second Wasserstein moment
`TauCeti.HasFiniteMoment 2`. -/
theorem hasFiniteMoment_two_gaussianReal (a : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment 2 (ProbabilityTheory.gaussianReal a v) := by
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, MeasureTheory.memLp_dist_iff_memLp_edist.mp ?_⟩
  have hid : MemLp (fun y : ℝ ↦ ‖y‖) 2 (ProbabilityTheory.gaussianReal a v) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).norm
  simpa only [dist_zero_right] using hid

/-- Specialization of `hasFiniteMoment_two_gaussianReal` to unit variance `v = 1`. -/
theorem hasFiniteMoment_two_gaussianReal_unitVar (a : ℝ) :
    TauCeti.HasFiniteMoment 2 (ProbabilityTheory.gaussianReal a 1) :=
  hasFiniteMoment_two_gaussianReal a 1

/-- Canonical embedding $a \mapsto N(a, 1)$ of real means into `TauCeti.WassersteinSpace 2 ℝ`. -/
def unitVarGaussianWasserstein (a : ℝ) : TauCeti.WassersteinSpace 2 ℝ :=
  TauCeti.WassersteinSpace.mk (ProbabilityTheory.gaussianReal a 1).toProbabilityMeasure
    (hasFiniteMoment_two_gaussianReal_unitVar a)

/-- Definitional unfolding of `unitVarGaussianWasserstein`. -/
theorem unitVarGaussianWasserstein_def (a : ℝ) :
    unitVarGaussianWasserstein a =
      TauCeti.WassersteinSpace.mk (ProbabilityTheory.gaussianReal a 1).toProbabilityMeasure
        (hasFiniteMoment_two_gaussianReal_unitVar a) := by
  rfl

/-- Underlying measure of `unitVarGaussianWasserstein a`. -/
@[simp, grind =]
theorem coe_unitVarGaussianWasserstein (a : ℝ) :
    ((unitVarGaussianWasserstein a : ProbabilityMeasure ℝ) : Measure ℝ) =
      ProbabilityTheory.gaussianReal a 1 := by
  rw [unitVarGaussianWasserstein_def]
  exact (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (Measure.coe_toProbabilityMeasure _)

/-- Extended Wasserstein-2 distance between `unitVarGaussianWasserstein a` and
`unitVarGaussianWasserstein b`. -/
theorem edist_unitVarGaussianWasserstein (a b : ℝ) :
    edist (unitVarGaussianWasserstein a) (unitVarGaussianWasserstein b) =
      ENNReal.ofReal |a - b| := by
  rw [TauCeti.WassersteinSpace.edist_def, coe_unitVarGaussianWasserstein,
    coe_unitVarGaussianWasserstein, wassersteinEDist_gaussianReal_unitVar]

/-- The map `unitVarGaussianWasserstein : ℝ → TauCeti.WassersteinSpace 2 ℝ` is an isometry. -/
theorem isometry_unitVarGaussianWasserstein : Isometry unitVarGaussianWasserstein := fun a b ↦ by
  rw [edist_unitVarGaussianWasserstein, edist_dist, Real.dist_eq]

/-- In `TauCeti.WassersteinSpace 2 ℝ`, the distance between unit-variance normal distributions
equals the Euclidean distance `|a - b|` between their means. -/
theorem dist_unitVarGaussianWasserstein (a b : ℝ) :
    dist (unitVarGaussianWasserstein a) (unitVarGaussianWasserstein b) = |a - b| := by
  rw [isometry_unitVarGaussianWasserstein.dist_eq, Real.dist_eq]

/-- Injectivity of `unitVarGaussianWasserstein`. -/
theorem unitVarGaussianWasserstein_injective : Function.Injective unitVarGaussianWasserstein :=
  isometry_unitVarGaussianWasserstein.injective

/-- Measurability of `unitVarGaussianWasserstein : ℝ → TauCeti.WassersteinSpace 2 ℝ`. -/
theorem measurable_unitVarGaussianWasserstein : Measurable unitVarGaussianWasserstein := by
  have : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  exact isometry_unitVarGaussianWasserstein.continuous.measurable

/-- Every probability measure in `TauCeti.WassersteinSpace 2 ℝ` has finite second moment in
`L²(ℝ)`. -/
theorem memLp_id_of_wassersteinSpace_two (ν : TauCeti.WassersteinSpace 2 ℝ) :
    MemLp id 2 ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ edist (0 : ℝ) y)
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
    (continuous_const.edist continuous_id).aestronglyMeasurable
  have hdist : MemLp (fun y : ℝ ↦ dist y 0) 2 ((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
    MeasureTheory.memLp_dist_iff_memLp_edist.mpr
      ((TauCeti.hasFiniteMoment_iff_memLp_edist hmeas).mp ν.hasFiniteMoment)
  exact hdist.mono' aestronglyMeasurable_id (.of_forall fun y ↦ by simp [dist_zero_right])

private lemma dist_unitVarGaussianWasserstein_sq_shift_le
    (ν : TauCeti.WassersteinSpace 2 ℝ) (s t : ℝ) :
    dist ν (unitVarGaussianWasserstein t) ^ 2 ≤
      dist ν (unitVarGaussianWasserstein s) ^ 2 -
        2 * (t - s) * (∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) - s) + (t - s) ^ 2 := by
  let μ_ν : Measure ℝ := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  let μ_s : Measure ℝ := ((unitVarGaussianWasserstein s : ProbabilityMeasure ℝ) : Measure ℝ)
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow μ_ν μ_s 2
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let c : ℝ := t - s
  have hc_meas : Measurable (fun y : ℝ ↦ y + c) := measurable_id.add_const c
  have hmap_s : μ_s.map (· + c) =
      ((unitVarGaussianWasserstein t : ProbabilityMeasure ℝ) : Measure ℝ) := by
    dsimp only [μ_s, c]
    rw [coe_unitVarGaussianWasserstein, coe_unitVarGaussianWasserstein,
      ProbabilityTheory.gaussianReal_map_add_const]
    exact congrArg (fun x ↦ ProbabilityTheory.gaussianReal x 1) (by ring)
  have hπ' : TauCeti.IsCoupling (π.map (Prod.map id (· + c))) μ_ν
      ((unitVarGaussianWasserstein t : ProbabilityMeasure ℝ) : Measure ℝ) :=
    hmap_s ▸ hπ.toIsCoupling.map_right hc_meas
  have hle := TauCeti.WassersteinSpace.dist_sq_le_integral hπ'
  have hmap_int : ∫ w, ‖w.1 - w.2‖ ^ 2 ∂(π.map (Prod.map id (· + c))) =
      ∫ z, ‖z.1 - (z.2 + c)‖ ^ 2 ∂π :=
    integral_map (μ := π) (f := fun w : ℝ × ℝ ↦ ‖w.1 - w.2‖ ^ 2)
      (measurable_id.prodMap hc_meas).aemeasurable
      ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
  rw [hmap_int] at hle
  have hsq_int : Integrable (fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2) π :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
      (hπ.fst_eq ▸ ν.hasFiniteMoment) (hπ.snd_eq ▸ (unitVarGaussianWasserstein s).hasFiniteMoment)
  have hfst_int : Integrable (fun z : ℝ × ℝ ↦ z.1) π := by
    have hid_ν : Integrable id μ_ν := (memLp_id_of_wassersteinSpace_two ν).integrable one_le_two
    rw [← hπ.fst_eq] at hid_ν
    exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp hid_ν
  have hsnd_int : Integrable (fun z : ℝ × ℝ ↦ z.2) π := by
    have hid_s : Integrable id μ_s := by
      dsimp only [μ_s]
      rw [coe_unitVarGaussianWasserstein]
      exact (ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two
    rw [← hπ.snd_eq] at hid_s
    exact (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp hid_s
  have hdiff_int : Integrable (fun z : ℝ × ℝ ↦ z.1 - z.2) π := hfst_int.sub hsnd_int
  have hlin_int : Integrable (fun z : ℝ × ℝ ↦ 2 * c * (z.1 - z.2)) π :=
    hdiff_int.const_mul (2 * c)
  have hpart_int : Integrable (fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2 - 2 * c * (z.1 - z.2)) π :=
    hsq_int.sub hlin_int
  have hexpand : ∫ z, ‖z.1 - (z.2 + c)‖ ^ 2 ∂π =
      ∫ z, ((‖z.1 - z.2‖ ^ 2 - 2 * c * (z.1 - z.2)) + c ^ 2) ∂π := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  rw [hexpand, integral_add hpart_int (integrable_const _),
    integral_sub hsq_int hlin_int, integral_const_mul,
    integral_sub hfst_int hsnd_int, integral_const, probReal_univ, one_smul] at hle
  have hfst_eq : ∫ z, z.1 ∂π = ∫ x, x ∂μ_ν :=
    hπ.toIsCoupling.integral_comp_fst (f := id) aestronglyMeasurable_id
  have hsnd_eq : ∫ z, z.2 ∂π = s := by
    have hc2 := hπ.toIsCoupling.integral_comp_snd (f := id) aestronglyMeasurable_id
    dsimp only [id, μ_s] at hc2
    rw [coe_unitVarGaussianWasserstein, ProbabilityTheory.integral_id_gaussianReal] at hc2
    exact hc2
  rw [hfst_eq, hsnd_eq, ← TauCeti.WassersteinSpace.dist_sq_eq_integral hπ] at hle
  exact hle

/-- **Quadratic Wasserstein parallel-axis identity** against unit-variance Gaussians: for every
`ν : TauCeti.WassersteinSpace 2 ℝ` with mean $m_\nu = \int x \, d\nu(x)$ and every $m \in
\mathbb{R}$, $W_2^2(\nu, N(m, 1)) = W_2^2(\nu, N(m_\nu, 1)) + (m_\nu - m)^2$. -/
theorem dist_unitVarGaussianWasserstein_sq_eq (ν : TauCeti.WassersteinSpace 2 ℝ) (m : ℝ) :
    dist ν (unitVarGaussianWasserstein m) ^ 2 =
      dist ν (unitVarGaussianWasserstein (∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ))) ^ 2 +
        (∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) - m) ^ 2 := by
  set m_ν := ∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  linarith [dist_unitVarGaussianWasserstein_sq_shift_le ν m_ν m,
    dist_unitVarGaussianWasserstein_sq_shift_le ν m m_ν]

/-- Mean-difference lower bound on `TauCeti.WassersteinSpace 2 ℝ`: for every `ν` and `m : ℝ`,
$(\int x \, d\nu(x) - m)^2 \le W_2^2(\nu, N(m, 1))$. -/
theorem sq_integral_sub_le_dist_unitVarGaussianWasserstein_sq
    (ν : TauCeti.WassersteinSpace 2 ℝ) (m : ℝ) :
    (∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) - m) ^ 2 ≤
      dist ν (unitVarGaussianWasserstein m) ^ 2 := by
  rw [dist_unitVarGaussianWasserstein_sq_eq]
  nlinarith [sq_nonneg
    (dist ν (unitVarGaussianWasserstein (∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ))))]

/-- Expected squared Wasserstein-2 distance from an arbitrary `ν : TauCeti.WassersteinSpace 2 ℝ`
to a random unit-variance normal `unitVarGaussianWasserstein (a ω)` decomposes into
`dist ν (unitVarGaussianWasserstein m_ν) ^ 2 + (m_ν - E[a]) ^ 2 + Var[a]`. -/
theorem frechetVariance_map_unitVarGaussianWasserstein_eq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {a : Ω₀ → ℝ} (ha : MemLp a 2 P₀)
    (ν : TauCeti.WassersteinSpace 2 ℝ) :
    frechetVariance (P₀.map (fun ω ↦ unitVarGaussianWasserstein (a ω))) ν =
      dist ν (unitVarGaussianWasserstein
        (∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ))) ^ 2 +
        (∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) - ∫ ω, a ω ∂P₀) ^ 2 +
          ProbabilityTheory.variance a P₀ := by
  have _ : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  have ha_meas : AEMeasurable (fun ω ↦ unitVarGaussianWasserstein (a ω)) P₀ :=
    measurable_unitVarGaussianWasserstein.comp_aemeasurable ha.aestronglyMeasurable.aemeasurable
  rw [frechetVariance_def,
    integral_map ha_meas (stronglyMeasurable_dist_sq ν).aestronglyMeasurable]
  set m_ν := ∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  set μ_a := ∫ ω, a ω ∂P₀
  have ha_int : Integrable a P₀ := ha.integrable one_le_two
  have hsub_int : Integrable (fun ω ↦ a ω - μ_a) P₀ := ha_int.sub (integrable_const μ_a)
  have hlin_int : Integrable (fun ω ↦ 2 * (μ_a - m_ν) * (a ω - μ_a)) P₀ :=
    hsub_int.const_mul (2 * (μ_a - m_ν))
  have hsub_sq_int : Integrable (fun ω ↦ (a ω - μ_a) ^ 2) P₀ := by
    have hmem : MemLp (fun ω ↦ a ω - μ_a) 2 P₀ := ha.sub (memLp_const μ_a)
    simpa only [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow two_ne_zero
  have hrhs_int : Integrable (fun ω ↦ 2 * (μ_a - m_ν) * (a ω - μ_a) + (a ω - μ_a) ^ 2) P₀ :=
    hlin_int.add hsub_sq_int
  have hcongr : ∫ ω, dist ν (unitVarGaussianWasserstein (a ω)) ^ 2 ∂P₀ =
      ∫ ω, ((dist ν (unitVarGaussianWasserstein m_ν) ^ 2 + (m_ν - μ_a) ^ 2) +
        (2 * (μ_a - m_ν) * (a ω - μ_a) + (a ω - μ_a) ^ 2)) ∂P₀ := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [dist_unitVarGaussianWasserstein_sq_eq]
    ring
  rw [hcongr, integral_add (integrable_const _) hrhs_int,
    integral_const, probReal_univ, one_smul, integral_add hlin_int hsub_sq_int,
    integral_const_mul, integral_sub ha_int (integrable_const μ_a),
    integral_const, probReal_univ, one_smul, sub_self, mul_zero, zero_add,
    ProbabilityTheory.variance_eq_integral ha.aestronglyMeasurable.aemeasurable]

/-- The population Fréchet variance of $N(a, 1)$ around $N(E[a], 1)$ in
`TauCeti.WassersteinSpace 2 ℝ` equals `Var[a; P₀]`. -/
theorem frechetVariance_map_unitVarGaussianWasserstein {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {a : Ω₀ → ℝ} (ha : MemLp a 2 P₀) :
    frechetVariance (P₀.map (fun ω ↦ unitVarGaussianWasserstein (a ω)))
      (unitVarGaussianWasserstein (∫ ω, a ω ∂P₀)) =
      ProbabilityTheory.variance a P₀ := by
  rw [frechetVariance_map_unitVarGaussianWasserstein_eq ha, coe_unitVarGaussianWasserstein]
  simp [ProbabilityTheory.integral_id_gaussianReal, dist_self]

/-- Exact characterization of population Fréchet means of a random unit-variance normal
distribution $N(a, 1)$ over the entire `TauCeti.WassersteinSpace 2 ℝ`: `ν` is a Fréchet mean if
and only if `ν = N(E[a], 1)`. -/
theorem isFrechetMean_map_unitVarGaussianWasserstein_iff {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {a : Ω₀ → ℝ} (ha : MemLp a 2 P₀)
    (ν : TauCeti.WassersteinSpace 2 ℝ) :
    IsFrechetMean (P₀.map (fun ω ↦ unitVarGaussianWasserstein (a ω))) ν ↔
      ν = unitVarGaussianWasserstein (∫ ω, a ω ∂P₀) := by
  have _ : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  have ha_meas : AEMeasurable (fun ω ↦ unitVarGaussianWasserstein (a ω)) P₀ :=
    measurable_unitVarGaussianWasserstein.comp_aemeasurable ha.aestronglyMeasurable.aemeasurable
  have _ : IsProbabilityMeasure (P₀.map (fun ω ↦ unitVarGaussianWasserstein (a ω))) :=
    (Measure.isProbabilityMeasure_map_iff ha_meas).mpr inferInstance
  set μ₀ := unitVarGaussianWasserstein (∫ ω, a ω ∂P₀)
  have hInt₀ : Integrable (fun x ↦ dist μ₀ x ^ 2)
      (P₀.map (fun ω ↦ unitVarGaussianWasserstein (a ω))) := by
    rw [integrable_map_measure (stronglyMeasurable_dist_sq μ₀).aestronglyMeasurable ha_meas]
    have hmem : MemLp (fun ω ↦ a ω - ∫ ω', a ω' ∂P₀) 2 P₀ := ha.sub (memLp_const _)
    refine (hmem.integrable_norm_pow two_ne_zero).congr (.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_def]
    rw [dist_comm, dist_unitVarGaussianWasserstein, Real.norm_eq_abs, sq_abs]
  rw [isFrechetMean_iff_integral_le (integrable_dist_sq_of_one hInt₀)]
  constructor
  · intro hle
    have h0 := hle μ₀
    rw [frechetVariance_map_unitVarGaussianWasserstein_eq ha ν,
      frechetVariance_map_unitVarGaussianWasserstein ha] at h0
    set m_ν := ∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)
    have hd0 : dist ν (unitVarGaussianWasserstein m_ν) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (m_ν - ∫ ω, a ω ∂P₀)]) (sq_nonneg _)
    have hm0 : (m_ν - ∫ ω, a ω ∂P₀) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (dist ν (unitVarGaussianWasserstein m_ν))])
        (sq_nonneg _)
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hd0)).trans
      (congrArg unitVarGaussianWasserstein (sub_eq_zero.mp (sq_eq_zero_iff.mp hm0)))
  · rintro rfl ω
    rw [frechetVariance_map_unitVarGaussianWasserstein ha,
      frechetVariance_map_unitVarGaussianWasserstein_eq ha ω]
    nlinarith [sq_nonneg
      (dist ω (unitVarGaussianWasserstein (∫ x, x ∂((ω : ProbabilityMeasure ℝ) : Measure ℝ)))),
      sq_nonneg (∫ x, x ∂((ω : ProbabilityMeasure ℝ) : Measure ℝ) - ∫ ω', a ω' ∂P₀)]

/-- The normal distribution $N(E[a], 1)$ is the population Fréchet mean of $N(a, 1)$ in
`TauCeti.WassersteinSpace 2 ℝ`. -/
theorem isFrechetMean_map_unitVarGaussianWasserstein {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {a : Ω₀ → ℝ} (ha : MemLp a 2 P₀) :
    IsFrechetMean (P₀.map (fun ω ↦ unitVarGaussianWasserstein (a ω)))
      (unitVarGaussianWasserstein (∫ ω, a ω ∂P₀)) :=
  (isFrechetMean_map_unitVarGaussianWasserstein_iff ha _).mpr rfl

/-- Sample counterpart on `TauCeti.WassersteinSpace 2 ℝ`: for `0 < n` and real means
`a : Fin n → ℝ`, `ν` is a sample Fréchet mean of `fun i ↦ unitVarGaussianWasserstein (a i)` if and
only if `ν = unitVarGaussianWasserstein ((n : ℝ)⁻¹ * ∑ i, a i)`. -/
theorem isSampleFrechetMean_unitVarGaussianWasserstein_iff {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℝ) (ν : TauCeti.WassersteinSpace 2 ℝ) :
    IsSampleFrechetMean (fun i ↦ unitVarGaussianWasserstein (a i)) ν ↔
      ν = unitVarGaussianWasserstein ((n : ℝ)⁻¹ * ∑ i : Fin n, a i) := by
  have _ : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  let P_emp : Measure (Fin n) := sampleEmpiricalMeasure (id : Fin n → Fin n)
  have _ : IsProbabilityMeasure P_emp := isProbabilityMeasure_sampleEmpiricalMeasure hn id
  have hmap : P_emp.map (fun i : Fin n ↦ unitVarGaussianWasserstein (a i)) =
      sampleEmpiricalMeasure (fun i ↦ unitVarGaussianWasserstein (a i)) := by
    dsimp only [P_emp]
    rw [sampleEmpiricalMeasure_eq_inv_smul_sum, sampleEmpiricalMeasure_eq_inv_smul_sum,
      Measure.map_smul, Measure.map_finset_sum']
    · exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Measure.map_dirac (id i))
    · exact Measurable.of_discrete.aemeasurable
    · exact Measurable.of_discrete.aemeasurable
  have ha_lp : MemLp a 2 P_emp := MemLp.of_discrete
  have hmean : ∫ i, a i ∂P_emp = (n : ℝ)⁻¹ * ∑ i : Fin n, a i := by
    dsimp only [P_emp]
    rw [sampleEmpiricalMeasure_def,
      TauCeti.Probability.integral_empiricalFiniteMeasure
        Measurable.of_discrete.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul]
    rfl
  rw [isSampleFrechetMean_iff, ← hmap, isFrechetMean_map_unitVarGaussianWasserstein_iff ha_lp,
    hmean]

/-- When the random means `a` and `b` are independent in `L²(P₀)`, the centered population Fréchet
covariance between $N(a, 1)$ and $N(b, 1)$ in `TauCeti.WassersteinSpace 2 ℝ` vanishes. -/
theorem centeredFrechetCov_unitVarGaussianWasserstein_eq_zero_of_indepFun
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {a b : Ω₀ → ℝ} (hab : a ⟂ᵢ[P₀] b) (ha : MemLp a 2 P₀) (hb : MemLp b 2 P₀)
    (μ_a μ_b : ℝ) :
    centeredFrechetCov P₀ (fun ω ↦ unitVarGaussianWasserstein (a ω))
      (fun ω ↦ unitVarGaussianWasserstein (b ω)) (unitVarGaussianWasserstein μ_a)
      (unitVarGaussianWasserstein μ_b) = 0 := by
  rw [centeredFrechetCov_def]
  simp only [dist_unitVarGaussianWasserstein]
  have hind : (fun ω ↦ |a ω - μ_a|) ⟂ᵢ[P₀] (fun ω ↦ |b ω - μ_b|) :=
    hab.comp (continuous_id.sub continuous_const).abs.measurable
      (continuous_id.sub continuous_const).abs.measurable
  have ha_abs : MemLp (fun ω ↦ |a ω - μ_a|) 2 P₀ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (ha.sub (memLp_const μ_a)).norm
  have hb_abs : MemLp (fun ω ↦ |b ω - μ_b|) 2 P₀ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hb.sub (memLp_const μ_b)).norm
  exact hind.covariance_eq_zero ha_abs hb_abs

end Scenario1Wasserstein

/-! ### 2. Location-Shift Blindness of `pillaiDistTrace` -/

section PillaiDistShiftInvariance

variable {S : Type*} {Ω₁ Ω₂ : S → Type*}
  [∀ s, PseudoMetricSpace (Ω₁ s)] [∀ s, PseudoMetricSpace (Ω₂ s)]
  {J : ℕ} {n : Fin J → ℕ}

/-- `groupDistMean` depends on the samples and centers solely through the pointwise distances
`dist (X j s i) (μ_grp j s)`. -/
theorem groupDistMean_eq_of_dist_eq
    (X₁ : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₁ s) (μ₁ : Fin J → ∀ s, Ω₁ s)
    (X₂ : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₂ s) (μ₂ : Fin J → ∀ s, Ω₂ s)
    (hdist : ∀ j s i, dist (X₂ j s i) (μ₂ j s) = dist (X₁ j s i) (μ₁ j s)) :
    groupDistMean X₂ μ₂ = groupDistMean X₁ μ₁ := by
  ext j s; simp only [groupDistMean_apply, hdist]

/-- `grandDistMean` depends on the samples and centers solely through the pointwise distances
`dist (X j s i) (μ_grp j s)`. -/
theorem grandDistMean_eq_of_dist_eq
    (X₁ : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₁ s) (μ₁ : Fin J → ∀ s, Ω₁ s)
    (X₂ : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₂ s) (μ₂ : Fin J → ∀ s, Ω₂ s)
    (hdist : ∀ j s i, dist (X₂ j s i) (μ₂ j s) = dist (X₁ j s i) (μ₁ j s)) :
    grandDistMean X₂ μ₂ = grandDistMean X₁ μ₁ := by
  ext s; simp only [grandDistMean_apply, hdist]

/-- `betweenGroupDistSSP` is invariant whenever all sample-to-group-center distances agree. -/
theorem betweenGroupDistSSP_eq_of_dist_eq
    (X₁ : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₁ s) (μ₁ : Fin J → ∀ s, Ω₁ s)
    (X₂ : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₂ s) (μ₂ : Fin J → ∀ s, Ω₂ s)
    (hdist : ∀ j s i, dist (X₂ j s i) (μ₂ j s) = dist (X₁ j s i) (μ₁ j s)) :
    betweenGroupDistSSP X₂ μ₂ = betweenGroupDistSSP X₁ μ₁ := by
  rw [betweenGroupDistSSP_def, betweenGroupDistSSP_def,
    groupDistMean_eq_of_dist_eq X₁ μ₁ X₂ μ₂ hdist, grandDistMean_eq_of_dist_eq X₁ μ₁ X₂ μ₂ hdist]

/-- `withinGroupDistSSP` is invariant whenever all sample-to-group-center distances agree. -/
theorem withinGroupDistSSP_eq_of_dist_eq
    (X₁ : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₁ s) (μ₁ : Fin J → ∀ s, Ω₁ s)
    (X₂ : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₂ s) (μ₂ : Fin J → ∀ s, Ω₂ s)
    (hdist : ∀ j s i, dist (X₂ j s i) (μ₂ j s) = dist (X₁ j s i) (μ₁ j s)) :
    withinGroupDistSSP X₂ μ₂ = withinGroupDistSSP X₁ μ₁ := by
  ext s s'
  rw [withinGroupDistSSP_apply, withinGroupDistSSP_apply,
    groupDistMean_eq_of_dist_eq X₁ μ₁ X₂ μ₂ hdist]
  simp only [hdist]

/-- `pillaiDistTrace` ($\Lambda_{\mathrm{pillai}, d}$) is invariant whenever all sample-to-center
distances `dist (X j s i) (μ_grp j s)` agree. -/
theorem pillaiDistTrace_eq_of_dist_eq [Fintype S] [DecidableEq S]
    (X₁ : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₁ s) (μ₁ : Fin J → ∀ s, Ω₁ s)
    (X₂ : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₂ s) (μ₂ : Fin J → ∀ s, Ω₂ s)
    (hdist : ∀ j s i, dist (X₂ j s i) (μ₂ j s) = dist (X₁ j s i) (μ₁ j s)) :
    pillaiDistTrace X₂ μ₂ = pillaiDistTrace X₁ μ₁ := by
  rw [pillaiDistTrace_def, pillaiDistTrace_def,
    betweenGroupDistSSP_eq_of_dist_eq X₁ μ₁ X₂ μ₂ hdist,
    withinGroupDistSSP_eq_of_dist_eq X₁ μ₁ X₂ μ₂ hdist]

/-- Applying independent metric isometries `φ j s : Ω₁ s → Ω₂ s` separately to each group `j` and
each space `s` leaves `betweenGroupDistSSP`, `withinGroupDistSSP`, and `pillaiDistTrace`
identically unchanged. -/
theorem pillaiDistTrace_eq_of_isometry_group [Fintype S] [DecidableEq S]
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω₁ s) (μ_grp : Fin J → ∀ s, Ω₁ s)
    (φ : ∀ (_ : Fin J) (s : S), Ω₁ s → Ω₂ s) (hφ : ∀ j s, Isometry (φ j s)) :
    betweenGroupDistSSP (fun j s i ↦ φ j s (X j s i)) (fun j s ↦ φ j s (μ_grp j s)) =
        betweenGroupDistSSP X μ_grp ∧
      withinGroupDistSSP (fun j s i ↦ φ j s (X j s i)) (fun j s ↦ φ j s (μ_grp j s)) =
        withinGroupDistSSP X μ_grp ∧
      pillaiDistTrace (fun j s i ↦ φ j s (X j s i)) (fun j s ↦ φ j s (μ_grp j s)) =
        pillaiDistTrace X μ_grp := by
  have hdist : ∀ j s i, dist (φ j s (X j s i)) (φ j s (μ_grp j s)) = dist (X j s i) (μ_grp j s) :=
    fun j s i ↦ (hφ j s).dist_eq _ _
  exact ⟨betweenGroupDistSSP_eq_of_dist_eq X μ_grp _ _ hdist,
    withinGroupDistSSP_eq_of_dist_eq X μ_grp _ _ hdist,
    pillaiDistTrace_eq_of_dist_eq X μ_grp _ _ hdist⟩

/-- **Location-shift blindness of $\Lambda_{\mathrm{pillai}, d}$ on unit-variance normal
distributions**: shifting the Gaussian means in group `j₀` and space `s₀` by any real shift `δ`
shifts that group's sample Fréchet mean in `TauCeti.WassersteinSpace 2 ℝ` by `δ` while leaving
`pillaiDistTrace` identically invariant for all `δ ∈ ℝ`. -/
theorem pillaiDistTrace_scenario1_shift_invariant {J : ℕ} {n : Fin J → ℕ}
    (a : ∀ j : Fin J, Fin 2 → Fin (n j) → ℝ) (a_bar : Fin J → Fin 2 → ℝ)
    (j₀ : Fin J) (s₀ : Fin 2) (δ : ℝ) :
    pillaiDistTrace (Ω := fun _ : Fin 2 ↦ TauCeti.WassersteinSpace 2 ℝ)
      (fun j s i ↦ unitVarGaussianWasserstein (a j s i + if j = j₀ ∧ s = s₀ then δ else 0))
      (fun j s ↦ unitVarGaussianWasserstein (a_bar j s + if j = j₀ ∧ s = s₀ then δ else 0)) =
      pillaiDistTrace (Ω := fun _ : Fin 2 ↦ TauCeti.WassersteinSpace 2 ℝ)
        (fun j s i ↦ unitVarGaussianWasserstein (a j s i))
        (fun j s ↦ unitVarGaussianWasserstein (a_bar j s)) := by
  refine pillaiDistTrace_eq_of_dist_eq _ _ _ _ fun j s i ↦ ?_
  rw [dist_unitVarGaussianWasserstein, dist_unitVarGaussianWasserstein]
  exact congrArg abs (by ring)

end PillaiDistShiftInvariance

/-! ### 3. Simple Graph Laplacians with Node Covariates -/

section Scenario2GraphLaplacian

open scoped Matrix.Norms.Frobenius

/-- Two-space carrier family for `k`-vertex networks with node covariates: space `0` consists of
`k × k` real matrices equipped with the Frobenius metric representing graph Laplacians, and space
`1` is `EuclideanSpace ℝ (Fin k)` representing real-valued node covariates. -/
def scenario2Space (k : ℕ) : Fin 2 → Type
  | 0 => Matrix (Fin k) (Fin k) ℝ
  | 1 => EuclideanSpace ℝ (Fin k)

/-- Definitional unfolding of `scenario2Space`. -/
theorem scenario2Space_def (k : ℕ) :
    scenario2Space k = fun
      | (0 : Fin 2) => Matrix (Fin k) (Fin k) ℝ
      | (1 : Fin 2) => EuclideanSpace ℝ (Fin k) := by
  rfl

/-- Space `0` of `scenario2Space k` is `Matrix (Fin k) (Fin k) ℝ`. -/
@[simp, grind =]
theorem scenario2Space_zero (k : ℕ) : scenario2Space k 0 = Matrix (Fin k) (Fin k) ℝ := by
  rfl

/-- Space `1` of `scenario2Space k` is `EuclideanSpace ℝ (Fin k)`. -/
@[simp, grind =]
theorem scenario2Space_one (k : ℕ) : scenario2Space k 1 = EuclideanSpace ℝ (Fin k) := by
  rfl

/-- Total graph-Laplacian embedding `G ↦ G.lapMatrix ℝ` of a `k`-vertex simple graph into
`Matrix (Fin k) (Fin k) ℝ`. -/
def graphLaplacianMap {k : ℕ} (G : SimpleGraph (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  @SimpleGraph.lapMatrix (Fin k) ℝ _ G (Classical.decRel G.Adj) _ _

/-- Definitional unfolding of `graphLaplacianMap` under classical decidability. -/
theorem graphLaplacianMap_def {k : ℕ} (G : SimpleGraph (Fin k)) :
    graphLaplacianMap G =
      @SimpleGraph.lapMatrix (Fin k) ℝ _ G (Classical.decRel G.Adj) _ _ := by
  rfl

/-- Compatibility of `graphLaplacianMap` with `SimpleGraph.lapMatrix` for any decidable adjacency
relation. -/
@[simp, grind =]
theorem graphLaplacianMap_eq_lapMatrix {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    graphLaplacianMap G = G.lapMatrix ℝ := by
  rw [graphLaplacianMap_def]; congr

/-- Every `k`-vertex simple graph Laplacian `G.lapMatrix ℝ` is symmetric and positive
semidefinite. -/
theorem isSymm_and_posSemidef_lapMatrix {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsSymm ∧ (G.lapMatrix ℝ).PosSemidef :=
  ⟨G.isSymm_lapMatrix ℝ, G.posSemidef_lapMatrix ℝ⟩

/-- Diagonal entries of `graphLaplacianMap G` recover the vertex degrees `(G.degree v : ℝ)`. -/
theorem graphLaplacianMap_diag_eq_degree {k : ℕ} (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (v : Fin k) :
    graphLaplacianMap G v v = (G.degree v : ℝ) := by
  rw [graphLaplacianMap_eq_lapMatrix]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]

/-- Off-diagonal entries (`u ≠ v`) of `G.lapMatrix ℝ` equal `-1` if `G.Adj u v` and `0`
otherwise. -/
theorem lapMatrix_offDiag_apply {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    {u v : Fin k} (huv : u ≠ v) :
    G.lapMatrix ℝ u v = if G.Adj u v then -1 else 0 := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply_ne _ huv, zero_sub, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- The real Laplacian matrix uniquely determines a simple graph on `Fin k`. -/
theorem lapMatrix_eq_iff {k : ℕ} (G₁ G₂ : SimpleGraph (Fin k))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    G₁.lapMatrix ℝ = G₂.lapMatrix ℝ ↔ G₁ = G₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; congr⟩
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · have hentry := congr_fun (congr_fun h u) v
    rw [lapMatrix_offDiag_apply G₁ huv, lapMatrix_offDiag_apply G₂ huv] at hentry
    by_cases h1 : G₁.Adj u v <;> by_cases h2 : G₂.Adj u v <;> simp [h1, h2] at hentry ⊢

/-- **Frobenius metric faithfulness on simple graph Laplacians**: the Frobenius norm distance
`‖G₁.lapMatrix ℝ - G₂.lapMatrix ℝ‖` vanishes if and only if `G₁ = G₂`. -/
theorem frobenius_dist_lapMatrix_eq_zero_iff {k : ℕ} (G₁ G₂ : SimpleGraph (Fin k))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    ‖G₁.lapMatrix ℝ - G₂.lapMatrix ℝ‖ = 0 ↔ G₁ = G₂ := by
  rw [norm_sub_eq_zero_iff, lapMatrix_eq_iff]

/-- Extracting the node-degree vector `toLp 2 (Matrix.diag L)` from a matrix `L` is `1`-Lipschitz
from the Frobenius norm on `Matrix (Fin k) (Fin k) ℝ` to `EuclideanSpace ℝ (Fin k)`. -/
theorem norm_toLp_diag_le_frobenius {k : ℕ} (L : Matrix (Fin k) (Fin k) ℝ) :
    ‖WithLp.toLp 2 (Matrix.diag L)‖ ≤ ‖L‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    frobenius_norm_sq_eq_trace_transpose_mul]
  simp only [Matrix.diag_apply, Real.norm_eq_abs, sq_abs, Matrix.trace, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show L i i ^ 2 = (fun j : Fin k ↦ L j i * L j i) i by simp [sq]]
  exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (L j i)) (Finset.mem_univ i)

/-- The image `{G.lapMatrix ℝ | G : SimpleGraph (Fin k)}` (`Set.range graphLaplacianMap`) is
bounded in `Matrix (Fin k) (Fin k) ℝ` under the Frobenius metric. -/
theorem isBounded_range_lapMatrix (k : ℕ) :
    Bornology.IsBounded (Set.range (graphLaplacianMap (k := k))) :=
  (Set.finite_range (graphLaplacianMap (k := k))).isBounded

end Scenario2GraphLaplacian

/-! ### 4. Concrete Intended-Domain Joint Satisfiability Witnesses -/

section NonVacuityWitnesses

private def rademacherIcc (b : Bool) : Set.Icc (-1 : ℝ) 1 :=
  ⟨rademacherBool b, by cases b <;> simp⟩

private def sampleMeanIcc (X : ℕ → (ℕ → Bool) → Set.Icc (-1 : ℝ) 1) :
    ℕ → (ℕ → Bool) → Set.Icc (-1 : ℝ) 1
  | 0, _ => ⟨0, by norm_num⟩
  | n + 1, ω =>
      ⟨((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (X i.1 ω : ℝ), by
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hlow := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) ↦
          (X i.1 ω).2.1
        have hhigh := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) ↦
          (X i.1 ω).2.2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          at hlow hhigh
        exact ⟨(le_inv_mul_iff₀ hn_pos).mpr (by linarith),
          (inv_mul_le_iff₀ hn_pos).mpr (by linarith)⟩⟩

private lemma isSampleFrechetMean_sampleMeanIcc
    (X : ℕ → (ℕ → Bool) → Set.Icc (-1 : ℝ) 1) (n : ℕ) (ω : ℕ → Bool) :
    IsSampleFrechetMean (samplePrefix X (n + 1) ω) (sampleMeanIcc X (n + 1) ω) := by
  rw [isSampleFrechetMean_iff_unnormalized_sum_le (Nat.succ_pos n)]
  intro z
  set m : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (X i.1 ω : ℝ)
  have hm_sum : ∑ i : Fin (n + 1), ((X i.1 ω : ℝ) - m) = 0 := by
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel_left₀ hn_ne, sub_self]
  have hdist_m : ∑ i : Fin (n + 1),
      dist (sampleMeanIcc X (n + 1) ω) (samplePrefix X (n + 1) ω i) ^ 2 =
      ∑ i : Fin (n + 1), ((X i.1 ω : ℝ) - m) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [samplePrefix_apply, Subtype.dist_eq, Real.dist_eq,
      show (sampleMeanIcc X (n + 1) ω : ℝ) = m from rfl, abs_sub_comm, sq_abs]
  have hdist_z : ∑ i : Fin (n + 1), dist z (samplePrefix X (n + 1) ω i) ^ 2 =
      ∑ i : Fin (n + 1), ((X i.1 ω : ℝ) - m) ^ 2 +
        ((n + 1 : ℕ) : ℝ) * (m - (z : ℝ)) ^ 2 := by
    calc
      ∑ i : Fin (n + 1), dist z (samplePrefix X (n + 1) ω i) ^ 2
        = ∑ i : Fin (n + 1), (((X i.1 ω : ℝ) - m) ^ 2 +
            2 * (m - (z : ℝ)) * ((X i.1 ω : ℝ) - m) + (m - (z : ℝ)) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [samplePrefix_apply, Subtype.dist_eq, Real.dist_eq, sq_abs]; ring
      _ = (∑ i : Fin (n + 1), ((X i.1 ω : ℝ) - m) ^ 2) +
            2 * (m - (z : ℝ)) * (∑ i : Fin (n + 1), ((X i.1 ω : ℝ) - m)) +
            ∑ _i : Fin (n + 1), (m - (z : ℝ)) ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ i : Fin (n + 1), ((X i.1 ω : ℝ) - m) ^ 2 +
            ((n + 1 : ℕ) : ℝ) * (m - (z : ℝ)) ^ 2 := by
            rw [hm_sum, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
  rw [hdist_m, hdist_z]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- **Intended-domain joint satisfiability witness for weak consistency of sample Fréchet
covariance** (`sampleFrechetCov_tendstoInMeasure` and
`sampleFrechetCov_tendstoInMeasure_of_polish`): on the compact Polish metric spaces
`Ω₁ = Set.Icc (-1 : ℝ) 1` and `Ω₂ = Set.Icc (-1 : ℝ) 1` and infinite product probability space
`(ℕ → Bool, Measure.infinitePi fun _ ↦ fairBoolMeasure)`, there exists a non-degenerate i.i.d.
pair sequence satisfying every hypothesis of `sampleFrechetCov_tendstoInMeasure` with strictly
positive population Fréchet covariance `frechetCov = 1 > 0` and verified convergence in
probability. -/
theorem exists_witness_sampleFrechetCov_tendstoInMeasure :
    let Ω₁ := Set.Icc (-1 : ℝ) 1
    let Ω₂ := Set.Icc (-1 : ℝ) 1
    PolishSpace Ω₁ ∧ PolishSpace Ω₂ ∧
      Bornology.IsBounded (Set.univ : Set Ω₁) ∧
      Bornology.IsBounded (Set.univ : Set Ω₂) ∧
      ∃ (P₀ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P₀)
        (X₁ : ℕ → (ℕ → Bool) → Ω₁) (X₂ : ℕ → (ℕ → Bool) → Ω₂)
        (μ₁ : Ω₁) (μ₂ : Ω₂)
        (μ_hat₁ : ℕ → (ℕ → Bool) → Ω₁) (μ_hat₂ : ℕ → (ℕ → Bool) → Ω₂),
        iIndepFun (fun i ω ↦ (X₁ i ω, X₂ i ω)) P₀ ∧
        (∀ i, IdentDistrib (fun ω ↦ (X₁ i ω, X₂ i ω)) (fun ω ↦ (X₁ 0 ω, X₂ 0 ω)) P₀ P₀) ∧
        HasWellSeparatedFrechetMean (P₀.map (X₁ 0)) μ₁ ∧
        HasWellSeparatedFrechetMean (P₀.map (X₂ 0)) μ₂ ∧
        (∀ᵐ ω ∂P₀, ∀ᶠ n in atTop, IsSampleFrechetMean (samplePrefix X₁ n ω) (μ_hat₁ n ω)) ∧
        (∀ᵐ ω ∂P₀, ∀ᶠ n in atTop, IsSampleFrechetMean (samplePrefix X₂ n ω) (μ_hat₂ n ω)) ∧
        (∀ n, AEMeasurable (μ_hat₁ n) P₀) ∧
        (∀ n, AEMeasurable (μ_hat₂ n) P₀) ∧
        frechetCov P₀ (X₁ 0) (X₂ 0) μ₁ μ₂ = 1 ∧
        0 < frechetCov P₀ (X₁ 0) (X₂ 0) μ₁ μ₂ ∧
        TendstoInMeasure P₀
          (fun n ω ↦ sampleFrechetCov (samplePrefix X₁ n ω) (samplePrefix X₂ n ω)
            (μ_hat₁ n ω) (μ_hat₂ n ω))
          atTop (fun _ ↦ frechetCov P₀ (X₁ 0) (X₂ 0) μ₁ μ₂) := by
  dsimp only
  have hpol : PolishSpace (Set.Icc (-1 : ℝ) 1) := isClosed_Icc.polishSpace
  have hbdd : Bornology.IsBounded (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ.isBounded
  refine ⟨hpol, hpol, hbdd, hbdd, ?_⟩
  let P₀ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ fairBoolMeasure
  let X : ℕ → (ℕ → Bool) → Set.Icc (-1 : ℝ) 1 := fun i ω ↦ rademacherIcc (ω i)
  let μ₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let μ_hat : ℕ → (ℕ → Bool) → Set.Icc (-1 : ℝ) 1 := sampleMeanIcc X
  have hm_rad : Measurable rademacherIcc := Measurable.of_discrete
  have hm_X : ∀ i, Measurable (X i) := fun i ↦ hm_rad.comp (measurable_pi_apply i)
  have hindep : iIndepFun (fun i (ω : ℕ → Bool) ↦ (X i ω, X i ω)) P₀ :=
    ProbabilityTheory.iIndepFun_infinitePi
      (X := fun _ (b : Bool) ↦ (rademacherIcc b, rademacherIcc b))
      (fun _ ↦ Measurable.of_discrete)
  have hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, X i ω)) (fun ω ↦ (X 0 ω, X 0 ω)) P₀ P₀ := by
    intro i
    have hm_pair : Measurable (fun b : Bool ↦ (rademacherIcc b, rademacherIcc b)) :=
      Measurable.of_discrete
    refine ⟨(hm_pair.comp (measurable_pi_apply i)).aemeasurable,
      (hm_pair.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change (P₀.map ((fun b : Bool ↦ (rademacherIcc b, rademacherIcc b)) ∘ fun ω ↦ ω i)) =
      P₀.map ((fun b : Bool ↦ (rademacherIcc b, rademacherIcc b)) ∘ fun ω ↦ ω 0)
    rw [← Measure.map_map hm_pair (measurable_pi_apply i),
      ← Measure.map_map hm_pair (measurable_pi_apply 0),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hmap_X0 : P₀.map (X 0) = fairBoolMeasure.map rademacherIcc := by
    change P₀.map (rademacherIcc ∘ fun ω : ℕ → Bool ↦ ω 0) = _
    rw [← Measure.map_map hm_rad (measurable_pi_apply 0), Measure.infinitePi_map_eval]
  have hsep : HasWellSeparatedFrechetMean (P₀.map (X 0)) μ₀ := by
    have _ : IsProbabilityMeasure (P₀.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hm_X 0).aemeasurable).mpr inferInstance
    have hvar_eq : ∀ z : Set.Icc (-1 : ℝ) 1,
        frechetVariance (P₀.map (X 0)) z = 1 + (z : ℝ) ^ 2 := by
      intro z
      rw [hmap_X0, frechetVariance_def,
        integral_map hm_rad.aemeasurable (stronglyMeasurable_dist_sq z).aestronglyMeasurable,
        integral_fairBoolMeasure]
      change (dist (z : ℝ) (rademacherIcc false : ℝ) ^ 2 +
        dist (z : ℝ) (rademacherIcc true : ℝ) ^ 2) / 2 = 1 + (z : ℝ) ^ 2
      simp only [rademacherIcc, rademacherBool_false, rademacherBool_true, Real.dist_eq, sq_abs]
      ring
    have hInt_μ0 : Integrable (fun y ↦ dist μ₀ y ^ 2) (P₀.map (X 0)) := by
      refine Integrable.of_bound (stronglyMeasurable_dist_sq μ₀).aestronglyMeasurable 1
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Subtype.dist_eq, Real.dist_eq,
        show (μ₀ : ℝ) = 0 from rfl, zero_sub, abs_neg, sq_abs]
      nlinarith [y.2.1, y.2.2]
    have hmean_μ0 : IsFrechetMean (P₀.map (X 0)) μ₀ := by
      rw [isFrechetMean_iff_integral_le hInt_μ0]
      intro z; rw [hvar_eq μ₀, hvar_eq z]
      change 1 + (0 : ℝ) ^ 2 ≤ 1 + (z : ℝ) ^ 2
      nlinarith [sq_nonneg (z : ℝ)]
    have huniq_μ0 : ∀ z : Set.Icc (-1 : ℝ) 1, IsFrechetMean (P₀.map (X 0)) z → z = μ₀ := by
      intro z hz
      have hle := (isFrechetMean_iff_integral_le (integrable_dist_sq_of_one hInt_μ0)).mp hz μ₀
      rw [hvar_eq z, hvar_eq μ₀] at hle
      change 1 + (z : ℝ) ^ 2 ≤ 1 + (0 : ℝ) ^ 2 at hle
      exact Subtype.ext (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    exact hasWellSeparatedFrechetMean_of_compact_unique hmean_μ0 huniq_μ0
  have hhat : ∀ᵐ ω ∂P₀, ∀ᶠ n in atTop, IsSampleFrechetMean (samplePrefix X n ω) (μ_hat n ω) := by
    refine Filter.Eventually.of_forall fun ω ↦ eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact isSampleFrechetMean_sampleMeanIcc X k ω
  have hmeas_hat : ∀ n, AEMeasurable (μ_hat n) P₀ := fun n ↦ by
    cases n with
    | zero => exact measurable_const.aemeasurable
    | succ m =>
      exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_subtype_coe.comp (hm_X i.1))).subtype_mk.aemeasurable
  have hcov_eq : frechetCov P₀ (X 0) (X 0) μ₀ μ₀ = 1 := by
    rw [frechetCov_self_eq_frechetVariance_map P₀ (hm_X 0).aemeasurable μ₀, hmap_X0,
      frechetVariance_def, integral_map hm_rad.aemeasurable
        (stronglyMeasurable_dist_sq μ₀).aestronglyMeasurable, integral_fairBoolMeasure]
    change (dist (0 : ℝ) (rademacherIcc false : ℝ) ^ 2 +
      dist (0 : ℝ) (rademacherIcc true : ℝ) ^ 2) / 2 = 1
    simp [rademacherIcc]
  exact ⟨P₀, inferInstance, X, X, μ₀, μ₀, μ_hat, μ_hat, hindep, hident, hsep, hsep, hhat, hhat,
    hmeas_hat, hmeas_hat, hcov_eq, by rw [hcov_eq]; exact zero_lt_one,
    sampleFrechetCov_tendstoInMeasure hbdd hbdd hindep hident hsep hsep hhat hhat
      hmeas_hat hmeas_hat⟩

private def basisMeanPair : Fin 2 → Bool × Bool → ℝ
  | 0, (false, false) => -1
  | 0, (true, true) => 1
  | 0, _ => 0
  | 1, (false, true) => -1
  | 1, (true, false) => 1
  | 1, _ => 0

private lemma integral_fairBoolProd (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂(fairBoolMeasure.prod fairBoolMeasure) =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_fairBoolMeasure]
  ring

/-- **Intended-domain joint satisfiability witness for strict positive definiteness of population
Fréchet covariance matrices** (`posDef_frechetCovMatrix`): on two copies of the non-Euclidean
metric space `TauCeti.WassersteinSpace 2 ℝ` over `(Bool × Bool, fairBoolMeasure.prod
fairBoolMeasure)`, there exists a joint random object vector `X : Fin 2 → Bool × Bool →
TauCeti.WassersteinSpace 2 ℝ` with verified unique population Fréchet means `μ s =
unitVarGaussianWasserstein 0` whose population Fréchet covariance matrix `frechetCovMatrix P X μ`
is strictly positive definite via `posDef_frechetCovMatrix`. -/
theorem exists_witness_posDef_frechetCovMatrix :
    let P : Measure (Bool × Bool) := fairBoolMeasure.prod fairBoolMeasure
    let Ω : Fin 2 → Type := fun _ ↦ TauCeti.WassersteinSpace 2 ℝ
    ∃ (X : ∀ s : Fin 2, Bool × Bool → Ω s) (μ : ∀ s : Fin 2, Ω s),
      (∀ (s : Fin 2) (ν : TauCeti.WassersteinSpace 2 ℝ),
        IsFrechetMean (P.map (X s)) ν ↔ ν = μ s) ∧
      (∀ s : Fin 2, MemLp (fun ω ↦ dist (X s ω) (μ s)) 2 P) ∧
      (∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < ∫ ω, (z ⬝ᵥ popDistVec X μ ω) ^ 2 ∂P) ∧
      (frechetCovMatrix P X μ).PosDef := by
  dsimp only
  set P : Measure (Bool × Bool) := fairBoolMeasure.prod fairBoolMeasure
  let X : Fin 2 → Bool × Bool → TauCeti.WassersteinSpace 2 ℝ :=
    fun s p ↦ unitVarGaussianWasserstein (basisMeanPair s p)
  let μ : Fin 2 → TauCeti.WassersteinSpace 2 ℝ := fun _ ↦ unitVarGaussianWasserstein 0
  have hmean_zero : ∀ s : Fin 2, ∫ p, basisMeanPair s p ∂P = 0 := fun s ↦ by
    fin_cases s <;> (rw [integral_fairBoolProd]; norm_num [basisMeanPair])
  have huniq : ∀ (s : Fin 2) (ν : TauCeti.WassersteinSpace 2 ℝ),
      IsFrechetMean (P.map (X s)) ν ↔ ν = μ s := fun s ν ↦ by
    have hlp : MemLp (basisMeanPair s) 2 P := MemLp.of_discrete
    rw [isFrechetMean_map_unitVarGaussianWasserstein_iff hlp ν, hmean_zero s]
  have hX_lp : ∀ s : Fin 2, MemLp (fun ω ↦ dist (X s ω) (μ s)) 2 P := fun _ ↦ MemLp.of_discrete
  have hnondeg : ∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < ∫ ω, (z ⬝ᵥ popDistVec X μ ω) ^ 2 ∂P := by
    intro z hz
    rw [integral_fairBoolProd]
    have hval : ((z ⬝ᵥ popDistVec X μ (false, false)) ^ 2 +
        (z ⬝ᵥ popDistVec X μ (false, true)) ^ 2 +
        (z ⬝ᵥ popDistVec X μ (true, false)) ^ 2 +
        (z ⬝ᵥ popDistVec X μ (true, true)) ^ 2) / 4 = (z 0 ^ 2 + z 1 ^ 2) / 2 := by
      simp only [Fin.sum_univ_two, dotProduct, popDistVec_apply, X, μ,
        dist_unitVarGaussianWasserstein, basisMeanPair]
      norm_num; ring
    rw [hval]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h; push Not at h; apply hz; ext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1 <;> positivity
  exact ⟨X, μ, huniq, hX_lp, hnondeg, posDef_frechetCovMatrix P X μ hX_lp hnondeg⟩

end NonVacuityWitnesses

end Papers.arxiv_2306_12066
