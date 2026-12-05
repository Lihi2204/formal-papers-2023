module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ali Devran Kara and Serdar Yuksel, "Q-Learning for Stochastic Control under General Information
Structures and Non-Markovian Environments", arXiv:2311.00123 (2023),
https://arxiv.org/abs/2311.00123v2. Original paper copyright (c) 2023 Ali Devran Kara and Serdar
Yuksel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Papers.arxiv_2311_00123.FilterContraction
public import Papers.arxiv_2311_00123.FiniteMemoryPOMDP
public import Papers.arxiv_2311_00123.QuantizedMDPBounds

import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel

/-!
# Belief-MDP Quantization, Filter Contraction, and Quantitative Bounds

This module formalizes Section 3.4 of Kara and Yüksel
(`arXiv:2311.00123`):
* Compactness of the 1-Wasserstein space `TauCeti.WassersteinSpace 1 X` over a compact metric
  space `X` via the bounded-Lipschitz metric;
* The nonlinear filter transition kernel `η(· | z, u)` on
  `TauCeti.WassersteinSpace 1 X` and the equivalent belief cost `c̃(z, u) = ∫ c(x, u) z(dx)`;
* The Demirci–Kara–Yüksel 1-Wasserstein Lipschitz contraction bound for the belief kernel
  (`\label{emre_result}`, Proposition 3.1) with factor `α * D * (3 - 2 * δ(O)) / 2`, together
  with a concrete non-degenerate binary POMDP contraction witness;
* Almost-sure convergence of quantized belief Q-learning (`\label{belief_MDP_unif_erg}` and
  Theorem part (a)), quantitative Wasserstein-Lipschitz optimality-gap bounds over the full
  belief space and over invariant belief supports (`\label{uniformError}`, Theorem parts (b)
  and (c)), and asymptotic near-optimality under the weak Feller property (Theorem part (d)).

## Main declarations

* `Papers.arxiv_2311_00123.probToW1`,
  `Papers.arxiv_2311_00123.compactSpace_wassersteinSpace_one`:
  canonical identification of `ProbabilityMeasure X` with `TauCeti.WassersteinSpace 1 X` and
  compactness of `TauCeti.WassersteinSpace 1 X` when `X` is a compact metric space.
* `Papers.arxiv_2311_00123.beliefKernelW1`, `Papers.arxiv_2311_00123.beliefCost`,
  `Papers.arxiv_2311_00123.abs_beliefCost_sub_le`: nonlinear filter transition kernel
  `η(· | z, u)` and Lipschitz belief cost `c̃(z, u)`.
* `Papers.arxiv_2311_00123.w1Dist_beliefKernelW1_le`,
  `Papers.arxiv_2311_00123.w1Dist_beliefKernelW1_contraction`,
  `Papers.arxiv_2311_00123.exists_bool_pomdp_belief_contraction`: Demirci–Kara–Yüksel
  1-Wasserstein filter contraction proposition and concrete binary witness.
* `Papers.arxiv_2311_00123.IsBeliefMDPErgodic`,
  `Papers.arxiv_2311_00123.tendsto_qLearningIter_beliefQuant_ae`,
  `Papers.arxiv_2311_00123.beliefQuantizedMDP_lipschitz_gap_bound`,
  `Papers.arxiv_2311_00123.beliefQuantizedMDP_invariantSupport_gap_bound`,
  `Papers.arxiv_2311_00123.beliefQuantizedMDP_weakFeller_nearOptimal`,
  `Papers.arxiv_2311_00123.beliefQuantizedMDP_weakFeller_tendsto_zero`: quantized belief-MDP
  convergence and near-optimality theorem.

## Source correspondence

* `NonMarkov_arxiv2.tex` (`arXiv:2311.00123`, Section 1.2 lines
  546–554 and Section 3.4 lines 726–860):
  * `\label{etaDefinition}` (lines 548–550): `beliefKernelW1`, `beliefCost`.
  * `\label{belief_MDP_unif_erg}` and Theorem part (a) (lines 740–746, 831–832):
    `IsBeliefMDPErgodic`, `tendsto_qLearningIter_beliefQuant_ae`.
  * `\label{filter_reg}` and `\label{emre_result}` (lines 775–823):
    `w1Dist_beliefKernelW1_le`, `w1Dist_beliefKernelW1_contraction`.
  * `\label{uniformError}` and Theorem parts (b), (c), (d) (lines 833–856):
    `beliefQuantizedMDP_lipschitz_gap_bound`, `beliefQuantizedMDP_invariantSupport_gap_bound`,
    `beliefQuantizedMDP_weakFeller_nearOptimal`, `beliefQuantizedMDP_weakFeller_tendsto_zero`.

## Formalization Notes

* In `\label{emre_result}` (`arXiv:2311.00123`, line 814), condition 3 prints `δ(Q)` where the
  conclusion on line 820 writes `δ(O)` for the observation kernel `O` (whose Dobrushin coefficient
  was defined in Definition `\ref{dob_def}`). Both `w1Dist_beliefKernelW1_le` and
  `w1Dist_beliefKernelW1_contraction` use `dobrushinErgodicCoeff O`.
* In Theorem part (b) (`arXiv:2311.00123`, line 839), the left-hand side prints
  `J_β^*(π_0, \hat{γ}) - J_β^*(π_0)` with a typographical asterisk on the policy value
  `J_β(π_0, \hat{γ})`.
-/

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped BoundedContinuousFunction ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2311_00123

local instance instFactOneNeTop : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

public section

/-! ### Part 1: Compactness of `TauCeti.WassersteinSpace 1 X` -/

section WassersteinCompact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

/-- Canonical embedding of `ProbabilityMeasure X` into `TauCeti.WassersteinSpace 1 X` on a
compact metric space `X`. -/
noncomputable def probToW1 (z : ProbabilityMeasure X) : TauCeti.WassersteinSpace 1 X :=
  TauCeti.WassersteinSpace.mk z (TauCeti.hasFiniteMoment_of_boundedSpace (z : Measure X))

@[simp]
lemma coe_probToW1 (z : ProbabilityMeasure X) : (probToW1 z : ProbabilityMeasure X) = z :=
  TauCeti.WassersteinSpace.coe_mk z _

lemma dist_probToW1 (z₁ z₂ : ProbabilityMeasure X) :
    dist (probToW1 z₁) (probToW1 z₂) = w1Dist (z₁ : Measure X) (z₂ : Measure X) := by
  rw [TauCeti.WassersteinSpace.dist_def, coe_probToW1, coe_probToW1, w1Dist_def]

/-- On a compact nonempty metric space, `w1Dist μ ν ≤ (diam X / 2 + 1) * boundedLipschitzDist μ ν`
for all probability measures `μ, ν`. -/
theorem w1Dist_le_mul_boundedLipschitzDist (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    w1Dist μ ν ≤ (Metric.diam (univ : Set X) / 2 + 1) * boundedLipschitzDist μ ν := by
  set D : ℝ := Metric.diam (univ : Set X)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hCpos : 0 < D / 2 + 1 := by linarith
  have hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (TauCeti.hasFiniteMoment_of_boundedSpace μ)).mp (TauCeti.hasFiniteMoment_of_boundedSpace ν)
  have hE : TauCeti.wassersteinEDist 1 μ ν ≤
      ENNReal.ofReal ((D / 2 + 1) * boundedLipschitzDist μ ν) := by
    rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
    refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
    have hcomp : IsCompact (range f) := isCompact_range hf.continuous
    have hne : (range f).Nonempty := range_nonempty f
    set a : ℝ := sInf (range f)
    set b : ℝ := sSup (range f)
    set m : ℝ := (a + b) / 2 with hm_def
    have hosc : ∀ x y : X, f x - f y ≤ D := fun x y ↦ by
      have h1 : f x - f y ≤ dist (f x) (f y) := by rw [Real.dist_eq]; exact le_abs_self _
      have h2 := hf.dist_le_mul x y
      rw [NNReal.coe_one, one_mul] at h2
      have h3 : dist x y ≤ D :=
        Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
      linarith
    have hb_le : ∀ y : X, b ≤ f y + D := fun y ↦
      csSup_le hne fun _ ⟨x, hx⟩ ↦ hx ▸ by linarith [hosc x y]
    have hba : b - a ≤ D := by
      have ha_ge : b - D ≤ a := le_csInf hne fun _ ⟨y, hy⟩ ↦ hy ▸ by linarith [hb_le y]
      linarith
    have hbound : ∀ x : X, |f x - m| ≤ D / 2 := fun x ↦ by
      have hax : a ≤ f x := csInf_le hcomp.bddBelow ⟨x, rfl⟩
      have hxb : f x ≤ b := le_csSup hcomp.bddAbove ⟨x, rfl⟩
      rw [abs_le, hm_def]; constructor <;> linarith
    let c : ℝ := (D / 2 + 1)⁻¹
    have hc0 : 0 < c := inv_pos.mpr hCpos
    have hpt_le : ∀ x : X, |c * (f x - m)| ≤ 1 := fun x ↦ by
      rw [abs_mul, abs_of_pos hc0, inv_mul_le_iff₀ hCpos]
      linarith [hbound x]
    let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ c * (f x - m), continuous_const.mul (hf.continuous.sub continuous_const)⟩
      2 fun x y ↦ by
        change |c * (f x - m) - c * (f y - m)| ≤ 2
        exact (abs_sub _ _).trans (by linarith [hpt_le x, hpt_le y])
    have hg_norm : ‖g‖ ≤ (D / 2) / (D / 2 + 1) := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
      change ‖c * (f x - m)‖ ≤ (D / 2) / (D / 2 + 1)
      rw [norm_mul, Real.norm_of_nonneg hc0.le, Real.norm_eq_abs, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hbound x) hc0.le
    let K : ℝ≥0 := ⟨c, hc0.le⟩
    have hg_lip : LipschitzWith K g := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      change |c * (f x - m) - c * (f y - m)| ≤ c * dist x y
      have hsub_eq : c * (f x - m) - c * (f y - m) = c * (f x - f y) := by ring
      rw [hsub_eq, abs_mul, abs_of_pos hc0]
      have hxy := hf.dist_le_mul x y
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at hxy
      exact mul_le_mul_of_nonneg_left hxy hc0.le
    have hg_bl : ‖g‖ + (K : ℝ) ≤ 1 := by
      have hK : (K : ℝ) = (D / 2 + 1)⁻¹ := rfl
      have hsum : (D / 2) / (D / 2 + 1) + (D / 2 + 1)⁻¹ = 1 := by
        field_simp [hCpos.ne']
      linarith
    have hg_le : |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ boundedLipschitzDist μ ν := by
      rw [boundedLipschitzDist_def]
      exact le_csSup (by
        refine ⟨μ.real univ + ν.real univ, ?_⟩
        rintro r ⟨f', K', _, hK', rfl⟩
        have hf1 : ‖f'‖ ≤ 1 := by linarith [K'.coe_nonneg]
        have hμ : |∫ x, f' x ∂μ| ≤ μ.real univ := by
          have h := f'.norm_integral_le_mul_norm μ
          rw [Real.norm_eq_abs] at h
          exact h.trans (mul_le_of_le_one_right measureReal_nonneg hf1)
        have hν : |∫ x, f' x ∂ν| ≤ ν.real univ := by
          have h := f'.norm_integral_le_mul_norm ν
          rw [Real.norm_eq_abs] at h
          exact h.trans (mul_le_of_le_one_right measureReal_nonneg hf1)
        calc |∫ x, f' x ∂μ - ∫ x, f' x ∂ν|
            ≤ |∫ x, f' x ∂μ| + |∫ x, f' x ∂ν| := abs_sub _ _
          _ ≤ μ.real univ + ν.real univ := add_le_add hμ hν) ⟨g, K, hg_lip, hg_bl, rfl⟩
    have hfμ : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hfν : Integrable f ν := hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hshift : ∫ x, g x ∂μ - ∫ x, g x ∂ν = c * (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
      change ∫ x, c * (f x - m) ∂μ - ∫ x, c * (f x - m) ∂ν = _
      rw [integral_const_mul, integral_const_mul,
        integral_sub hfμ (integrable_const m), integral_sub hfν (integrable_const m)]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    have habs : c * |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ boundedLipschitzDist μ ν := by
      calc c * |∫ x, f x ∂μ - ∫ x, f x ∂ν|
          = |c * (∫ x, f x ∂μ - ∫ x, f x ∂ν)| := by rw [abs_mul, abs_of_pos hc0]
        _ = |∫ x, g x ∂μ - ∫ x, g x ∂ν| := by rw [hshift]
        _ ≤ boundedLipschitzDist μ ν := hg_le
    calc ∫ x, f x ∂μ - ∫ x, f x ∂ν
        ≤ |∫ x, f x ∂μ - ∫ x, f x ∂ν| := le_abs_self _
      _ ≤ (D / 2 + 1) * boundedLipschitzDist μ ν := by
          rwa [inv_mul_le_iff₀ hCpos] at habs
  rw [w1Dist_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hCpos.le (boundedLipschitzDist_nonneg μ ν)) hE

/-- Continuity of `probToW1 : ProbabilityMeasure X → TauCeti.WassersteinSpace 1 X` on a compact
metric space `X`. -/
theorem continuous_probToW1 : Continuous (probToW1 (X := X)) := by
  rw [continuous_iff_continuousAt]
  intro μ
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hBL : Tendsto
      (fun ν : ProbabilityMeasure X ↦
        boundedLipschitzDist (ν : Measure X) (μ : Measure X)) (𝓝 μ) (𝓝 0) :=
    (tendsto_probabilityMeasure_iff_boundedLipschitzDist (μs := id) (μ := μ)).mp tendsto_id
  have hbound : Tendsto
      (fun ν : ProbabilityMeasure X ↦
        (Metric.diam (univ : Set X) / 2 + 1) *
          boundedLipschitzDist (ν : Measure X) (μ : Measure X)) (𝓝 μ) (𝓝 0) := by
    simpa using hBL.const_mul (Metric.diam (univ : Set X) / 2 + 1)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun ν ↦ ?_) hbound
  rw [dist_probToW1]
  exact w1Dist_le_mul_boundedLipschitzDist (ν : Measure X) (μ : Measure X)

/-- On a compact nonempty metric space `X`, `TauCeti.WassersteinSpace 1 X` is compact. -/
theorem compactSpace_wassersteinSpace_one : CompactSpace (TauCeti.WassersteinSpace 1 X) where
  isCompact_univ := by
    have hrange : (univ : Set (TauCeti.WassersteinSpace 1 X)) = range (probToW1 (X := X)) := by
      ext z
      simp only [mem_univ, mem_range, true_iff]
      exact ⟨(z : ProbabilityMeasure X), TauCeti.WassersteinSpace.mk_coe z⟩
    rw [hrange]
    exact isCompact_range continuous_probToW1

end WassersteinCompact

/-! ### Part 2: Belief Transition Kernel `η` and Equivalent Belief Cost -/

section BeliefKernelMeasurability

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

private lemma measurable_prob_lintegral {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun z : ProbabilityMeasure X ↦ ∫⁻ x, f x ∂(z : Measure X) :=
  (Measure.measurable_lintegral hf).comp measurable_subtype_coe

private lemma measurable_pomdpPredMeasure (T : U → Kernel X X) (u : U) :
    Measurable fun z : ProbabilityMeasure X ↦ pomdpPredMeasure T z u := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun z : ProbabilityMeasure X ↦ pomdpPredMeasure T z u s) =
      fun z : ProbabilityMeasure X ↦ ∫⁻ x, T u x s ∂(z : Measure X) := by
    ext z
    rw [pomdpPredMeasure_def, Measure.bind_apply hs (T u).aemeasurable]
  rw [heq]
  exact measurable_prob_lintegral ((T u).measurable_coe hs)

private lemma measurable_pomdpUnnormBayes (T : U → Kernel X X) (O : Kernel X Y) (u : U) (y : Y) :
    Measurable fun z : ProbabilityMeasure X ↦ pomdpUnnormBayes T O z u y := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let φ : X → ℝ≥0∞ := fun x' ↦ s.indicator (fun x ↦ O x {y}) x'
  have hφ : Measurable φ :=
    (O.measurable_coe (MeasurableSet.singleton y)).indicator hs
  have heq : (fun z : ProbabilityMeasure X ↦ pomdpUnnormBayes T O z u y s) =
      fun z : ProbabilityMeasure X ↦ ∫⁻ x, (∫⁻ x', φ x' ∂(T u x)) ∂(z : Measure X) := by
    ext z
    rw [pomdpUnnormBayes_def, withDensity_apply _ hs, ← lintegral_indicator hs,
      pomdpPredMeasure_def, Measure.lintegral_bind (T u).aemeasurable hφ.aemeasurable]
  rw [heq]
  exact measurable_prob_lintegral (hφ.lintegral_kernel)

private lemma measurable_pomdpBayesUpdate (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (u : U) (y : Y) :
    Measurable fun z : ProbabilityMeasure X ↦ pomdpBayesUpdate T O z u y := by
  have h_unnorm := measurable_pomdpUnnormBayes T O u y
  have h_univ : Measurable fun z : ProbabilityMeasure X ↦ pomdpUnnormBayes T O z u y univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp h_unnorm
  have h_zero : MeasurableSet {z : ProbabilityMeasure X | pomdpUnnormBayes T O z u y univ = 0} :=
    h_univ (measurableSet_singleton 0)
  have h_norm : Measurable fun z : ProbabilityMeasure X ↦
      (pomdpUnnormBayes T O z u y univ)⁻¹ • pomdpUnnormBayes T O z u y := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact (h_univ.inv).mul ((Measure.measurable_coe hs).comp h_unnorm)
  have heq : (fun z : ProbabilityMeasure X ↦ (pomdpBayesUpdate T O z u y : Measure X)) =
      fun z : ProbabilityMeasure X ↦
        if z ∈ {z : ProbabilityMeasure X | pomdpUnnormBayes T O z u y univ = 0} then
          pomdpPredMeasure T z u
        else (pomdpUnnormBayes T O z u y univ)⁻¹ • pomdpUnnormBayes T O z u y := by
    ext z : 1
    simp only [Set.mem_ofPred_eq]
    by_cases h0 : pomdpUnnormBayes T O z u y univ = 0
    · simp only [h0, ↓reduceIte, pomdpBayesUpdate_def]
      exact congrArg Subtype.val (normalizeOrFallback_of_zero _ h0)
    · simp only [h0, ↓reduceIte, pomdpBayesUpdate_def]
      exact normalizeOrFallback_of_ne_zero _ h0
  have hcoe : Measurable fun z : ProbabilityMeasure X ↦
      (pomdpBayesUpdate T O z u y : Measure X) :=
    heq ▸ (measurable_pomdpPredMeasure T u).ite h_zero h_norm
  exact Measurable.subtype_mk hcoe

private lemma measurable_pomdpObsProb_ennreal (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (u : U) (y : Y) :
    Measurable fun z : ProbabilityMeasure X ↦ ENNReal.ofReal (pomdpObsProb T O z u y) := by
  have heq : (fun z : ProbabilityMeasure X ↦ ENNReal.ofReal (pomdpObsProb T O z u y)) =
      fun z : ProbabilityMeasure X ↦ pomdpUnnormBayes T O z u y univ := by
    ext z
    rw [pomdpObsProb_def, pomdpUnnormBayes_univ T O z u y, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact heq ▸ (Measure.measurable_coe MeasurableSet.univ).comp (measurable_pomdpUnnormBayes T O u y)

end BeliefKernelMeasurability

section BeliefKernel

variable {X Y U : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]
  [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- Raw belief transition measure `η(· | z, u)` on `TauCeti.WassersteinSpace 1 X`:
`η(· | z, u) = ∑_{y ∈ Y} P(Y_{t+1} = y | z, u) δ_{F(z, u, y)}`. -/
@[expose] noncomputable def beliefTransitionMeasure (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (u : U) (z : TauCeti.WassersteinSpace 1 X) :
    Measure (TauCeti.WassersteinSpace 1 X) :=
  ∑ y : Y, ENNReal.ofReal (pomdpObsProb T O (z : ProbabilityMeasure X) u y) •
    Measure.dirac (probToW1 (pomdpBayesUpdate T O (z : ProbabilityMeasure X) u y))

lemma beliefTransitionMeasure_apply (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (u : U) (z : TauCeti.WassersteinSpace 1 X) :
    beliefTransitionMeasure T O u z =
      ∑ y : Y, ENNReal.ofReal (pomdpObsProb T O (z : ProbabilityMeasure X) u y) •
        Measure.dirac (probToW1 (pomdpBayesUpdate T O (z : ProbabilityMeasure X) u y)) := rfl

lemma measurable_beliefTransitionMeasure (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (u : U) :
    Measurable (beliefTransitionMeasure T O u) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have heq : (fun z : TauCeti.WassersteinSpace 1 X ↦ beliefTransitionMeasure T O u z S) =
      fun z : TauCeti.WassersteinSpace 1 X ↦
        ∑ y : Y, ENNReal.ofReal (pomdpObsProb T O (z : ProbabilityMeasure X) u y) *
          S.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (probToW1 (pomdpBayesUpdate T O (z : ProbabilityMeasure X) u y)) := by
    ext z
    simp only [beliefTransitionMeasure, sum_apply, smul_apply,
      Measure.dirac_apply' _ hS, smul_eq_mul]
    rfl
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
  have hw : Measurable fun z : TauCeti.WassersteinSpace 1 X ↦
      ENNReal.ofReal (pomdpObsProb T O (z : ProbabilityMeasure X) u y) :=
    (measurable_pomdpObsProb_ennreal T O u y).comp
      TauCeti.WassersteinSpace.measurable_toProbabilityMeasure
  have hg : Measurable fun z : TauCeti.WassersteinSpace 1 X ↦
      probToW1 (pomdpBayesUpdate T O (z : ProbabilityMeasure X) u y) :=
    (TauCeti.WassersteinSpace.measurable_mk
      (measurable_pomdpBayesUpdate T O u y)
      (fun _ ↦ TauCeti.hasFiniteMoment_of_boundedSpace _)).comp
      TauCeti.WassersteinSpace.measurable_toProbabilityMeasure
  exact hw.mul ((measurable_const.indicator hS).comp hg)

/-- The controlled nonlinear filter transition kernel `η(· | z, u)`
as a Markov kernel on `TauCeti.WassersteinSpace 1 X`. -/
@[expose] noncomputable def beliefKernelW1 (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (u : U) :
    Kernel (TauCeti.WassersteinSpace 1 X) (TauCeti.WassersteinSpace 1 X) where
  toFun := beliefTransitionMeasure T O u
  measurable' := measurable_beliefTransitionMeasure T O u

lemma beliefKernelW1_apply (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (u : U) (z : TauCeti.WassersteinSpace 1 X) :
    beliefKernelW1 T O u z =
      ∑ y : Y, ENNReal.ofReal (pomdpObsProb T O (z : ProbabilityMeasure X) u y) •
        Measure.dirac (probToW1 (pomdpBayesUpdate T O (z : ProbabilityMeasure X) u y)) := rfl

instance instIsMarkovKernel_beliefKernelW1 (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (u : U) :
    IsMarkovKernel (beliefKernelW1 T O u) where
  isProbabilityMeasure z := by
    refine ⟨?_⟩
    simp only [beliefKernelW1_apply, sum_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ pomdpObsProb_nonneg T O _ u y),
      sum_pomdpObsProb, ENNReal.ofReal_one]

/-- Equivalent one-stage belief cost `c̃(z, u) := ∫ c(x, u) z(dx)` (Section 1.2, line 553). -/
@[expose] noncomputable def beliefCost (c : X → U → ℝ) (z : TauCeti.WassersteinSpace 1 X)
    (u : U) : ℝ :=
  ∫ x, c x u ∂((z : ProbabilityMeasure X) : Measure X)

omit [CompactSpace X] [Nonempty X] [BorelSpace X] in
lemma beliefCost_def (c : X → U → ℝ) (z : TauCeti.WassersteinSpace 1 X) (u : U) :
    beliefCost c z u = ∫ x, c x u ∂((z : ProbabilityMeasure X) : Measure X) := rfl

/-- If `x ↦ c(x, u)` is `α_c`-Lipschitz on `X`, then `z ↦ beliefCost c z u` is `α_c`-Lipschitz
with respect to the 1-Wasserstein metric on `TauCeti.WassersteinSpace 1 X`. -/
theorem abs_beliefCost_sub_le {c : X → U → ℝ} {α_c : ℝ} (hα_c : 0 ≤ α_c)
    (hc_lip : ∀ x x' u, |c x u - c x' u| ≤ α_c * dist x x')
    (z₁ z₂ : TauCeti.WassersteinSpace 1 X) (u : U) :
    |beliefCost c z₁ u - beliefCost c z₂ u| ≤ α_c * dist z₁ z₂ := by
  let L : ℝ≥0 := ⟨α_c, hα_c⟩
  have hLip : LipschitzWith L (fun x ↦ c x u) :=
    LipschitzWith.of_dist_le_mul fun x x' ↦ by
      change |c x u - c x' u| ≤ α_c * dist x x'
      exact hc_lip x x' u
  by_cases hα0 : α_c = 0
  · subst hα0
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hconst : (fun x ↦ c x u) = fun _ ↦ c x₀ u := funext fun x ↦ by
      have h := hLip.dist_le_mul x x₀
      change dist (c x u) (c x₀ u) ≤ (0 : ℝ) * dist x x₀ at h
      rw [zero_mul, dist_le_zero] at h
      exact h
    simp [beliefCost_def, hconst]
  · have hLpos : (0 : ℝ) < L := lt_of_le_of_ne hα_c (Ne.symm hα0)
    have h_one : ∀ (ρ₁ ρ₂ : TauCeti.WassersteinSpace 1 X),
        beliefCost c ρ₁ u - beliefCost c ρ₂ u ≤ α_c * dist ρ₁ ρ₂ := by
      intro ρ₁ ρ₂
      let g : X → ℝ := fun x ↦ (L : ℝ)⁻¹ * c x u
      have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x x' ↦ by
        simp only [g, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hLpos)]
        rw [inv_mul_le_iff₀ hLpos]
        simpa only [Real.dist_eq] using hLip.dist_le_mul x x'
      have hint : ∀ ρ : TauCeti.WassersteinSpace 1 X,
          Integrable g ((ρ : ProbabilityMeasure X) : Measure X) := fun _ ↦
        hg_lip.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
        (hint ρ₁) (hint ρ₂)
      have hne := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist ρ₁ ρ₂
      have hlin : ∫ x, g x ∂((ρ₁ : ProbabilityMeasure X) : Measure X) -
          ∫ x, g x ∂((ρ₂ : ProbabilityMeasure X) : Measure X) =
          (L : ℝ)⁻¹ * (beliefCost c ρ₁ u - beliefCost c ρ₂ u) := by
        simp only [g, beliefCost_def, integral_const_mul]; ring
      have htoReal := ENNReal.toReal_mono hne hkr
      rw [← TauCeti.WassersteinSpace.dist_def, hlin] at htoReal
      have hle_toReal : (L : ℝ)⁻¹ * (beliefCost c ρ₁ u - beliefCost c ρ₂ u) ≤
          (ENNReal.ofReal ((L : ℝ)⁻¹ * (beliefCost c ρ₁ u - beliefCost c ρ₂ u))).toReal := by
        rcases le_total 0 ((L : ℝ)⁻¹ * (beliefCost c ρ₁ u - beliefCost c ρ₂ u)) with h | h
        · rw [ENNReal.toReal_ofReal h]
        · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero]; exact h
      have hmul := hle_toReal.trans htoReal
      rw [inv_mul_le_iff₀ hLpos] at hmul
      exact hmul
    have h_two : -(α_c * dist z₁ z₂) ≤ beliefCost c z₁ u - beliefCost c z₂ u := by
      have h := h_one z₂ z₁
      rw [dist_comm z₂ z₁] at h
      linarith
    rw [abs_le]
    exact ⟨h_two, h_one z₁ z₂⟩

/-- If `x ↦ c(x, u)` is `α_c`-Lipschitz on compact `X`, then `z ↦ beliefCost c z u` is
continuous on `TauCeti.WassersteinSpace 1 X`. -/
theorem continuous_beliefCost {c : X → U → ℝ} {α_c : ℝ} (hα_c : 0 ≤ α_c)
    (hc_lip : ∀ x x' u, |c x u - c x' u| ≤ α_c * dist x x') (u : U) :
    Continuous fun z : TauCeti.WassersteinSpace 1 X ↦ beliefCost c z u :=
  (LipschitzWith.of_dist_le_mul (K := (⟨α_c, hα_c⟩ : ℝ≥0)) fun z₁ z₂ ↦
    abs_beliefCost_sub_le hα_c hc_lip z₁ z₂ u).continuous

end BeliefKernel

/-! ### Part 3: Demirci–Kara–Yüksel Filter Contraction -/

section BeliefContraction

variable {X Y U : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]
  [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

omit [MetricSpace X] [CompactSpace X] [Nonempty X] [BorelSpace X] in
private lemma kernel_comp_real_eq_integral_local {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel X Z) [IsMarkovKernel κ] (ρ : Measure X)
    {t : Set Z} (ht : MeasurableSet t) : (κ ∘ₘ ρ).real t = ∫ x, (κ x).real t ∂ρ := by
  rw [Measure.real, Measure.bind_apply ht κ.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((κ.measurable_coe ht).ennreal_toReal.aestronglyMeasurable)]
  congr 1; refine lintegral_congr fun x ↦ ?_
  have hle : κ x t ≤ 1 := (measure_mono (Set.subset_univ _)).trans measure_univ.le
  rw [Measure.real, ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top))]

private lemma tvDist_kernel_comp_le_mul_w1Dist (κ : Kernel X X) [IsMarkovKernel κ]
    {α : ℝ} (hα : 0 ≤ α) (hκ : ∀ x x' : X, tvDist (κ x) (κ x') ≤ α * dist x x')
    (z₁ z₂ : TauCeti.WassersteinSpace 1 X) :
    tvDist (κ ∘ₘ ((z₁ : ProbabilityMeasure X) : Measure X))
      (κ ∘ₘ ((z₂ : ProbabilityMeasure X) : Measure X)) ≤ α * dist z₁ z₂ := by
  let μ := κ ∘ₘ ((z₁ : ProbabilityMeasure X) : Measure X)
  let ν := κ ∘ₘ ((z₂ : ProbabilityMeasure X) : Measure X)
  obtain ⟨H, hH⟩ := exists_isHahnDecomposition μ ν
  have hs : MeasurableSet H := hH.measurableSet
  let f : X → ℝ := fun x ↦ (κ x).real Hᶜ - (κ x).real H
  let g : X → ℝ := fun y ↦
    Hᶜ.indicator (fun _ ↦ (1 : ℝ)) y - H.indicator (fun _ ↦ (1 : ℝ)) y
  have hg_meas : Measurable g :=
    (measurable_const.indicator hs.compl).sub (measurable_const.indicator hs)
  have hg_bound : ∀ y, |g y| ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ H <;> simp [g, hy]
  have hf_int : ∀ x : X, f x = ∫ y, g y ∂(κ x) := fun x ↦ by
    have h1 : Integrable (Hᶜ.indicator (fun _ ↦ (1 : ℝ))) (κ x) :=
      (integrable_const (1 : ℝ)).indicator hs.compl
    have h2 : Integrable (H.indicator (fun _ ↦ (1 : ℝ))) (κ x) :=
      (integrable_const (1 : ℝ)).indicator hs
    simp only [g, integral_sub h1 h2, integral_indicator_const _ hs.compl,
      integral_indicator_const _ hs, smul_eq_mul, mul_one, f]
  have hf_lip : LipschitzWith ⟨α, hα⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    change |f x - f x'| ≤ α * dist x x'
    rw [hf_int x, hf_int x']
    exact (abs_integral_sub_integral_le_mul_tvDist hg_meas.aestronglyMeasurable
      hg_meas.aestronglyMeasurable hg_bound).trans (by simpa only [one_mul] using hκ x x')
  have hκ_int : ∀ (ρ : TauCeti.WassersteinSpace 1 X) {S : Set X}, MeasurableSet S →
      Integrable (fun x : X ↦ (κ x).real S) ((ρ : ProbabilityMeasure X) : Measure X) :=
    fun _ _ hS ↦ Integrable.of_bound ((κ.measurable_coe hS).ennreal_toReal.aestronglyMeasurable) 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hρ : ∀ ρ : TauCeti.WassersteinSpace 1 X,
      ∫ x, f x ∂((ρ : ProbabilityMeasure X) : Measure X) =
        (κ ∘ₘ ((ρ : ProbabilityMeasure X) : Measure X)).real Hᶜ -
        (κ ∘ₘ ((ρ : ProbabilityMeasure X) : Measure X)).real H := fun ρ ↦ by
    rw [integral_sub (hκ_int ρ hs.compl) (hκ_int ρ hs),
      kernel_comp_real_eq_integral_local κ _ hs.compl,
      kernel_comp_real_eq_integral_local κ _ hs]
  have htv : tvDist μ ν =
      ∫ x, f x ∂((z₁ : ProbabilityMeasure X) : Measure X) -
      ∫ x, f x ∂((z₂ : ProbabilityMeasure X) : Measure X) := by
    rw [hH.tvDist_eq, hρ z₁, hρ z₂]; ring
  rw [htv]
  let L : ℝ≥0 := ⟨α, hα⟩
  by_cases hα0 : α = 0
  · subst hα0
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hconst : f = fun _ ↦ f x₀ := funext fun x ↦ by
      have h := hf_lip.dist_le_mul x x₀
      change dist (f x) (f x₀) ≤ (0 : ℝ) * dist x x₀ at h
      rw [zero_mul, dist_le_zero] at h
      exact h
    rw [hconst]; simp
  · have hLpos : (0 : ℝ) < L := lt_of_le_of_ne hα (Ne.symm hα0)
    let f₁ : X → ℝ := fun x ↦ (L : ℝ)⁻¹ * f x
    have hf₁_lip : LipschitzWith 1 f₁ := LipschitzWith.of_dist_le_mul fun x x' ↦ by
      simp only [f₁, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hLpos)]
      rw [inv_mul_le_iff₀ hLpos]
      simpa only [Real.dist_eq] using hf_lip.dist_le_mul x x'
    have hint : ∀ ρ : TauCeti.WassersteinSpace 1 X,
        Integrable f₁ ((ρ : ProbabilityMeasure X) : Measure X) := fun _ ↦
      hf₁_lip.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf₁_lip
      (hint z₁) (hint z₂)
    have hne := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist z₁ z₂
    have hlin : ∫ x, f₁ x ∂((z₁ : ProbabilityMeasure X) : Measure X) -
        ∫ x, f₁ x ∂((z₂ : ProbabilityMeasure X) : Measure X) =
        (L : ℝ)⁻¹ * (∫ x, f x ∂((z₁ : ProbabilityMeasure X) : Measure X) -
          ∫ x, f x ∂((z₂ : ProbabilityMeasure X) : Measure X)) := by
      simp only [f₁, integral_const_mul]; ring
    have htoReal := ENNReal.toReal_mono hne hkr
    rw [← TauCeti.WassersteinSpace.dist_def, hlin] at htoReal
    have hle_toReal : (L : ℝ)⁻¹ * (∫ x, f x ∂((z₁ : ProbabilityMeasure X) : Measure X) -
        ∫ x, f x ∂((z₂ : ProbabilityMeasure X) : Measure X)) ≤
        (ENNReal.ofReal ((L : ℝ)⁻¹ * (∫ x, f x ∂((z₁ : ProbabilityMeasure X) : Measure X) -
          ∫ x, f x ∂((z₂ : ProbabilityMeasure X) : Measure X)))).toReal := by
      rcases le_total 0 ((L : ℝ)⁻¹ * (∫ x, f x ∂((z₁ : ProbabilityMeasure X) : Measure X) -
          ∫ x, f x ∂((z₂ : ProbabilityMeasure X) : Measure X))) with h | h
      · rw [ENNReal.toReal_ofReal h]
      · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero]; exact h
    have hmul := hle_toReal.trans htoReal
    rw [inv_mul_le_iff₀ hLpos] at hmul
    exact hmul

omit [MetricSpace X] [CompactSpace X] [Nonempty X] [BorelSpace X] [Fintype Y] in
private lemma withDensity_singleton_real_eq_integral (O : Kernel X Y) [IsMarkovKernel O]
    (ρ : Measure X) (y : Y) {A : Set X} (hA : MeasurableSet A) :
    (ρ.withDensity (fun x ↦ O x {y})).real A =
      ∫ x, A.indicator (fun x' ↦ (O x').real {y}) x ∂ρ := by
  have hmeas_obs : Measurable fun x : X ↦ (O x).real {y} :=
    (O.measurable_coe (MeasurableSet.singleton y)).ennreal_toReal
  have h1 : ∫ x, A.indicator (fun x' ↦ (O x').real {y}) x ∂ρ =
      (∫⁻ x, ENNReal.ofReal (A.indicator (fun x' ↦ (O x').real {y}) x) ∂ρ).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) x)
      (hmeas_obs.indicator hA).aestronglyMeasurable
  rw [h1, Measure.real, withDensity_apply _ hA, ← lintegral_indicator hA]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp [hx, Measure.real, ENNReal.ofReal_toReal (measure_ne_top (O x) {y})]
  · simp [hx]

omit [MetricSpace X] [CompactSpace X] [Nonempty X] [BorelSpace X]
  [Fintype Y] [DiscreteMeasurableSpace Y] in
private lemma bayes_split_tvDist_bound {μ μ' : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (O : Kernel X Y) [IsMarkovKernel O] (y : Y) (H : Set X) :
    let ν := μ.withDensity (fun x ↦ O x {y})
    let ν' := μ'.withDensity (fun x ↦ O x {y})
    have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (lintegral_mono fun _ ↦ (measure_mono (subset_univ _)).trans measure_univ.le).trans_eq
        (by simp)) ENNReal.one_lt_top⟩
    have : IsFiniteMeasure ν' := ⟨lt_of_le_of_lt (by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (lintegral_mono fun _ ↦ (measure_mono (subset_univ _)).trans measure_univ.le).trans_eq
        (by simp)) ENNReal.one_lt_top⟩
    let z := normalizeOrFallback ν ⟨μ, inferInstance⟩
    let z' := normalizeOrFallback ν' ⟨μ', inferInstance⟩
    min (ν.real univ) (ν'.real univ) *
      (((z : Measure X).real Hᶜ - (z' : Measure X).real Hᶜ) +
       ((z' : Measure X).real H - (z : Measure X).real H)) ≤
      |ν.real Hᶜ - ν'.real Hᶜ| + |ν'.real H - ν.real H| + |ν.real univ - ν'.real univ| := by
  intro ν ν' hν_fin hν'_fin z z'
  set p := ν.real univ
  set p' := ν'.real univ
  set m := min p p'
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp'0 : 0 ≤ p' := measureReal_nonneg
  have hm0 : 0 ≤ m := le_min hp0 hp'0
  by_cases hm_zero : m = 0
  · rw [hm_zero, zero_mul]
    positivity
  · have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm_zero)
    have hp_pos : 0 < p := lt_of_lt_of_le hm_pos (min_le_left p p')
    have hp'_pos : 0 < p' := lt_of_lt_of_le hm_pos (min_le_right p p')
    have hν0 : ν univ ≠ 0 := by
      intro h0; simp [p, Measure.real, h0] at hp_pos
    have hν'0 : ν' univ ≠ 0 := by
      intro h0; simp [p', Measure.real, h0] at hp'_pos
    have hz_real : ∀ A : Set X, (z : Measure X).real A = p⁻¹ * ν.real A := fun A ↦ by
      dsimp only [z]
      rw [@normalizeOrFallback_of_ne_zero _ _ ν hν_fin ⟨μ, inferInstance⟩ hν0,
        Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
    have hz'_real : ∀ A : Set X, (z' : Measure X).real A = (p')⁻¹ * ν'.real A := fun A ↦ by
      dsimp only [z']
      rw [@normalizeOrFallback_of_ne_zero _ _ ν' hν'_fin ⟨μ', inferInstance⟩ hν'0,
        Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
    have hz'_diff : |(z' : Measure X).real Hᶜ - (z' : Measure X).real H| ≤ 1 := by
      have h1 : 0 ≤ (z' : Measure X).real Hᶜ := measureReal_nonneg
      have h2 : (z' : Measure X).real Hᶜ ≤ 1 := measureReal_le_one
      have h3 : 0 ≤ (z' : Measure X).real H := measureReal_nonneg
      have h4 : (z' : Measure X).real H ≤ 1 := measureReal_le_one
      rw [abs_le]; constructor <;> linarith
    have hz_diff : |(z : Measure X).real Hᶜ - (z : Measure X).real H| ≤ 1 := by
      have h1 : 0 ≤ (z : Measure X).real Hᶜ := measureReal_nonneg
      have h2 : (z : Measure X).real Hᶜ ≤ 1 := measureReal_le_one
      have h3 : 0 ≤ (z : Measure X).real H := measureReal_nonneg
      have h4 : (z : Measure X).real H ≤ 1 := measureReal_le_one
      rw [abs_le]; constructor <;> linarith
    rcases le_total p p' with hpp' | hp'p
    · have hm_eq : m = p := min_eq_left hpp'
      have hmp : m * p⁻¹ = 1 := by rw [hm_eq]; exact mul_inv_cancel₀ hp_pos.ne'
      have hmp' : m * (p')⁻¹ = 1 - (p' - p) * (p')⁻¹ := by
        rw [hm_eq]; field_simp [hp'_pos.ne']; ring
      have hid : m * (((z : Measure X).real Hᶜ - (z' : Measure X).real Hᶜ) +
          ((z' : Measure X).real H - (z : Measure X).real H)) =
          (ν.real Hᶜ - ν'.real Hᶜ) + (ν'.real H - ν.real H) +
            ((z' : Measure X).real Hᶜ - (z' : Measure X).real H) * (p' - p) := by
        simp only [hz_real, hz'_real]
        have h1 : m * (p⁻¹ * ν.real Hᶜ) = ν.real Hᶜ := by linear_combination ν.real Hᶜ * hmp
        have h2 : m * (p⁻¹ * ν.real H) = ν.real H := by linear_combination ν.real H * hmp
        have h3 : m * ((p')⁻¹ * ν'.real Hᶜ) =
            ν'.real Hᶜ - ((p')⁻¹ * ν'.real Hᶜ) * (p' - p) := by
          linear_combination ν'.real Hᶜ * hmp'
        have h4 : m * ((p')⁻¹ * ν'.real H) =
            ν'.real H - ((p')⁻¹ * ν'.real H) * (p' - p) := by
          linear_combination ν'.real H * hmp'
        linarith
      rw [hid]
      have habs_p : p' - p = |p - p'| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpp')]
      have hprod : ((z' : Measure X).real Hᶜ - (z' : Measure X).real H) * (p' - p) ≤
          |p - p'| := by
        rw [habs_p]
        nlinarith [(abs_le.mp hz'_diff).2, abs_nonneg (p - p')]
      linarith [le_abs_self (ν.real Hᶜ - ν'.real Hᶜ), le_abs_self (ν'.real H - ν.real H)]
    · have hm_eq : m = p' := min_eq_right hp'p
      have hmp' : m * (p')⁻¹ = 1 := by rw [hm_eq]; exact mul_inv_cancel₀ hp'_pos.ne'
      have hmp : m * p⁻¹ = 1 - (p - p') * p⁻¹ := by
        rw [hm_eq]; field_simp [hp_pos.ne']; ring
      have hid : m * (((z : Measure X).real Hᶜ - (z' : Measure X).real Hᶜ) +
          ((z' : Measure X).real H - (z : Measure X).real H)) =
          (ν.real Hᶜ - ν'.real Hᶜ) + (ν'.real H - ν.real H) +
            ((z : Measure X).real Hᶜ - (z : Measure X).real H) * (p' - p) := by
        simp only [hz_real, hz'_real]
        have h1 : m * ((p')⁻¹ * ν'.real Hᶜ) = ν'.real Hᶜ := by linear_combination ν'.real Hᶜ * hmp'
        have h2 : m * ((p')⁻¹ * ν'.real H) = ν'.real H := by linear_combination ν'.real H * hmp'
        have h3 : m * (p⁻¹ * ν.real Hᶜ) =
            ν.real Hᶜ - (p⁻¹ * ν.real Hᶜ) * (p - p') := by
          linear_combination ν.real Hᶜ * hmp
        have h4 : m * (p⁻¹ * ν.real H) =
            ν.real H - (p⁻¹ * ν.real H) * (p - p') := by
          linear_combination ν.real H * hmp
        linarith
      rw [hid]
      have habs_p : p - p' = |p - p'| := (abs_of_nonneg (sub_nonneg.mpr hp'p)).symm
      have hprod : ((z : Measure X).real Hᶜ - (z : Measure X).real H) * (p' - p) ≤ |p - p'| := by
        nlinarith [(abs_le.mp hz_diff).1, abs_nonneg (p - p')]
      linarith [le_abs_self (ν.real Hᶜ - ν'.real Hᶜ), le_abs_self (ν'.real H - ν.real H)]

omit [MetricSpace X] [CompactSpace X] [Nonempty X] [BorelSpace X] in
private lemma sum_withDensity_hahn_le_tvDist {μ μ' : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (O : Kernel X Y) [IsMarkovKernel O]
    (H : Y → Set X) (hH : ∀ y : Y, MeasurableSet (H y)) :
    ∑ y : Y,
      (|(μ.withDensity (fun x ↦ O x {y})).real (H y)ᶜ -
          (μ'.withDensity (fun x ↦ O x {y})).real (H y)ᶜ| +
       |(μ'.withDensity (fun x ↦ O x {y})).real (H y) -
          (μ.withDensity (fun x ↦ O x {y})).real (H y)|) ≤
      tvDist μ μ' := by
  classical
  let ν (y : Y) := μ.withDensity (fun x ↦ O x {y})
  let ν' (y : Y) := μ'.withDensity (fun x ↦ O x {y})
  let s₁ (y : Y) : ℝ := if (ν' y).real (H y)ᶜ ≤ (ν y).real (H y)ᶜ then 1 else -1
  let s₂ (y : Y) : ℝ := if (ν' y).real (H y) ≤ (ν y).real (H y) then 1 else -1
  let gy (y : Y) (x : X) : ℝ :=
    (s₁ y * (H y)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x +
     s₂ y * (H y).indicator (fun _ ↦ (1 : ℝ)) x) * (O x).real {y}
  let G : X → ℝ := fun x ↦ ∑ y : Y, gy y x
  have hgy_meas : ∀ y : Y, Measurable (gy y) := fun y ↦ by
    have h1 : Measurable ((H y)ᶜ.indicator (fun _ : X ↦ (1 : ℝ))) :=
      measurable_const.indicator (hH y).compl
    have h2 : Measurable ((H y).indicator (fun _ : X ↦ (1 : ℝ))) :=
      measurable_const.indicator (hH y)
    exact ((measurable_const.mul h1).add (measurable_const.mul h2)).mul
      ((O.measurable_coe (MeasurableSet.singleton y)).ennreal_toReal)
  have hG_meas : Measurable G :=
    Finset.measurable_sum Finset.univ fun y _ ↦ hgy_meas y
  have hG_bound : ∀ x : X, |G x| ≤ 1 := fun x ↦ by
    calc |G x| ≤ ∑ y : Y, |gy y x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Y, (O x).real {y} := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          dsimp only [gy]
          rw [abs_mul, abs_of_nonneg measureReal_nonneg]
          refine mul_le_of_le_one_left measureReal_nonneg ?_
          by_cases hx : x ∈ H y <;> dsimp only [s₁, s₂] <;> split_ifs <;> simp_all
      _ = (O x).real univ := by
          rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
            (fun _ _ ↦ MeasurableSet.singleton _)]
          congr 1; ext y; simp
      _ = 1 := by simp
  have hterm : ∀ y : Y,
      (|(ν y).real (H y)ᶜ - (ν' y).real (H y)ᶜ| + |(ν' y).real (H y) - (ν y).real (H y)|) =
        ∫ x, gy y x ∂μ - ∫ x, gy y x ∂μ' := by
    intro y
    have hmeas_obs : Measurable fun x : X ↦ (O x).real {y} :=
      (O.measurable_coe (MeasurableSet.singleton y)).ennreal_toReal
    have hint_obs : ∀ ρ : Measure X, [IsProbabilityMeasure ρ] →
        Integrable (fun x : X ↦ (O x).real {y}) ρ := fun ρ _ ↦
      Integrable.of_bound hmeas_obs.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hρ : ∀ ρ : Measure X, [IsProbabilityMeasure ρ] →
        ∫ x, gy y x ∂ρ =
          s₁ y * (ρ.withDensity (fun x ↦ O x {y})).real (H y)ᶜ +
          s₂ y * (ρ.withDensity (fun x ↦ O x {y})).real (H y) := by
      intro ρ _
      have heq : gy y = fun x : X ↦
          s₁ y * ((H y)ᶜ.indicator (fun x' ↦ (O x').real {y}) x) +
          s₂ y * ((H y).indicator (fun x' ↦ (O x').real {y}) x) := by
        ext x; by_cases hx : x ∈ H y <;> simp [gy, hx]
      rw [heq, integral_add
        (((hint_obs ρ).indicator (hH y).compl).const_mul (s₁ y))
        (((hint_obs ρ).indicator (hH y)).const_mul (s₂ y)),
        integral_const_mul, integral_const_mul,
        ← withDensity_singleton_real_eq_integral O ρ y (hH y).compl,
        ← withDensity_singleton_real_eq_integral O ρ y (hH y)]
    rw [hρ μ, hρ μ']
    have ha1 : |(ν y).real (H y)ᶜ - (ν' y).real (H y)ᶜ| =
        s₁ y * (ν y).real (H y)ᶜ - s₁ y * (ν' y).real (H y)ᶜ := by
      dsimp only [s₁]; split_ifs with h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
    have ha2 : |(ν' y).real (H y) - (ν y).real (H y)| =
        s₂ y * (ν y).real (H y) - s₂ y * (ν' y).real (H y) := by
      dsimp only [s₂]; split_ifs with h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · rw [abs_sub_comm, abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
    rw [ha1, ha2]; dsimp only [ν, ν']; ring
  have hsum_eq : ∑ y : Y,
      (|(ν y).real (H y)ᶜ - (ν' y).real (H y)ᶜ| + |(ν' y).real (H y) - (ν y).real (H y)|) =
      ∫ x, G x ∂μ - ∫ x, G x ∂μ' := by
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hgy_int : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ] (y : Y),
        Integrable (gy y) ρ := fun ρ _ y ↦
      Integrable.of_bound (hgy_meas y).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; dsimp only [gy]
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        refine (mul_le_of_le_one_left (measureReal_nonneg (μ := O x) (s := {y})) ?_).trans
          measureReal_le_one
        by_cases hx : x ∈ H y <;> dsimp only [s₁, s₂] <;> split_ifs <;> simp_all)
    have hint_G : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ],
        ∑ y : Y, ∫ x, gy y x ∂ρ = ∫ x, G x ∂ρ := fun ρ _ ↦ by
      dsimp only [G]
      have hgen : ∀ s : Finset Y,
          Integrable (fun x ↦ ∑ y ∈ s, gy y x) ρ ∧
            ∑ y ∈ s, ∫ x, gy y x ∂ρ = ∫ x, ∑ y ∈ s, gy y x ∂ρ := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨integrable_zero _ _ _, by simp⟩
        | @insert a s ha ih =>
          have hsum_eq : (fun x ↦ ∑ y ∈ insert a s, gy y x) =
              fun x ↦ gy a x + ∑ y ∈ s, gy y x := by
            ext x; exact Finset.sum_insert ha
          refine ⟨?_, ?_⟩
          · rw [hsum_eq]; exact (hgy_int ρ a).add ih.1
          · rw [Finset.sum_insert ha, ih.2, ← integral_add (hgy_int ρ a) ih.1]
            simp only [hsum_eq]
      exact (hgen Finset.univ).2
    rw [hint_G μ, hint_G μ']
  rw [hsum_eq]
  refine (le_abs_self _).trans ?_
  simpa only [one_mul] using abs_integral_sub_integral_le_mul_tvDist
    hG_meas.aestronglyMeasurable hG_meas.aestronglyMeasurable hG_bound

/-- **Demirci–Kara–Yüksel 1-Wasserstein filter Lipschitz bound** (`\label{emre_result}`,
Proposition 3.1): if `(X, d)` is a compact nonempty metric space of diameter `D` and
`tvDist (T u x) (T u x') ≤ α * dist x x'` for all `x, x' ∈ X` and `u ∈ U`, then for all
`z₀, z₀' ∈ TauCeti.WassersteinSpace 1 X` and `u ∈ U`,
`w1Dist (beliefKernelW1 T O u z₀) (beliefKernelW1 T O u z₀') ≤`
`(α * D * (3 - 2 * δ(O)) / 2) * dist z₀ z₀'`. -/
theorem w1Dist_beliefKernelW1_le (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] {α : ℝ} (hα : 0 ≤ α)
    (hT_tv : ∀ x x' : X, ∀ u : U, tvDist (T u x) (T u x') ≤ α * dist x x')
    (z₀ z₀' : TauCeti.WassersteinSpace 1 X) (u : U) :
    w1Dist (beliefKernelW1 T O u z₀) (beliefKernelW1 T O u z₀') ≤
      (α * Metric.diam (univ : Set X) * (3 - 2 * dobrushinErgodicCoeff O) / 2) *
        dist z₀ z₀' := by
  have _ : BorelSpace (TauCeti.WassersteinSpace 1 X) :=
    TauCeti.WassersteinSpace.borelSpace (by norm_num)
  let _ : IsMarkovKernel (T u) := ‹∀ u, IsMarkovKernel (T u)› u
  set D : ℝ := Metric.diam (univ : Set X)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  let ζ₀ : ProbabilityMeasure X := (z₀ : ProbabilityMeasure X)
  let ζ₀' : ProbabilityMeasure X := (z₀' : ProbabilityMeasure X)
  let μ : Measure X := pomdpPredMeasure T ζ₀ u
  let μ' : Measure X := pomdpPredMeasure T ζ₀' u
  have hμ_prob : IsProbabilityMeasure μ := instIsProbabilityMeasure_pomdpPredMeasure T ζ₀ u
  have hμ'_prob : IsProbabilityMeasure μ' := instIsProbabilityMeasure_pomdpPredMeasure T ζ₀' u
  let p (y : Y) : ℝ := pomdpObsProb T O ζ₀ u y
  let p' (y : Y) : ℝ := pomdpObsProb T O ζ₀' u y
  let m (y : Y) : ℝ := min (p y) (p' y)
  let F (y : Y) : TauCeti.WassersteinSpace 1 X := probToW1 (pomdpBayesUpdate T O ζ₀ u y)
  let F' (y : Y) : TauCeti.WassersteinSpace 1 X := probToW1 (pomdpBayesUpdate T O ζ₀' u y)
  have hm0 : ∀ y : Y, 0 ≤ m y := fun y ↦ le_min (pomdpObsProb_nonneg _ _ _ _ _)
    (pomdpObsProb_nonneg _ _ _ _ _)
  have hpm0 : ∀ y : Y, 0 ≤ p y - m y := fun y ↦ sub_nonneg.mpr (min_le_left _ _)
  have hp'm0 : ∀ y : Y, 0 ≤ p' y - m y := fun y ↦ sub_nonneg.mpr (min_le_right _ _)
  let α_piece (y : Y) : Measure (TauCeti.WassersteinSpace 1 X) :=
    ENNReal.ofReal (m y) • Measure.dirac (F y)
  let α'_piece (y : Y) : Measure (TauCeti.WassersteinSpace 1 X) :=
    ENNReal.ofReal (p y - m y) • Measure.dirac (F y)
  let β_piece (y : Y) : Measure (TauCeti.WassersteinSpace 1 X) :=
    ENNReal.ofReal (m y) • Measure.dirac (F' y)
  let β'_piece (y : Y) : Measure (TauCeti.WassersteinSpace 1 X) :=
    ENNReal.ofReal (p' y - m y) • Measure.dirac (F' y)
  have hsplit_lhs : beliefKernelW1 T O u z₀ = ∑ y : Y, α_piece y + ∑ y : Y, α'_piece y := by
    rw [beliefKernelW1_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [α_piece, α'_piece]
    rw [← add_smul, ← ENNReal.ofReal_add (hm0 y) (hpm0 y), add_sub_cancel]
  have hsplit_rhs : beliefKernelW1 T O u z₀' = ∑ y : Y, β_piece y + ∑ y : Y, β'_piece y := by
    rw [beliefKernelW1_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [β_piece, β'_piece]
    rw [← add_smul, ← ENNReal.ofReal_add (hm0 y) (hp'm0 y), add_sub_cancel]
  have heq_univ : (beliefKernelW1 T O u z₀) univ = (beliefKernelW1 T O u z₀') univ := by
    simp [measure_univ]
  have hαβ_univ : ∀ y : Y, α_piece y univ = β_piece y univ := fun y ↦ by
    simp [α_piece, β_piece]
  have hcell : ∀ y : Y,
      TauCeti.transportCost (fun q : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X ↦
        edist q.1 q.2) (α_piece y) (β_piece y) ≤
      ENNReal.ofReal (m y * dist (F y) (F' y)) := by
    intro y
    let c₀ := ENNReal.ofReal (m y)
    have hcoup : TauCeti.IsCoupling (c₀ • Measure.dirac (F y, F' y)) (α_piece y) (β_piece y) := by
      refine ⟨?_, ?_⟩
      · ext s hs
        rw [Measure.fst, Measure.map_apply measurable_fst hs, smul_apply,
          Measure.dirac_apply' _ (measurable_fst hs)]
        by_cases h : F y ∈ s <;> simp [α_piece, c₀, Measure.dirac_apply' _ hs, h]
      · ext s hs
        rw [Measure.snd, Measure.map_apply measurable_snd hs, smul_apply,
          Measure.dirac_apply' _ (measurable_snd hs)]
        by_cases h : F' y ∈ s <;> simp [β_piece, c₀, Measure.dirac_apply' _ hs, h]
    calc TauCeti.transportCost _ (α_piece y) (β_piece y)
        ≤ ∫⁻ q, edist q.1 q.2 ∂(c₀ • Measure.dirac (F y, F' y)) :=
          TauCeti.transportCost_le_lintegral hcoup _
      _ = c₀ * edist (F y) (F' y) := by
          rw [lintegral_smul_measure, lintegral_dirac' _ measurable_edist, smul_eq_mul]
      _ = ENNReal.ofReal (m y * dist (F y) (F' y)) := by
          rw [edist_dist, ENNReal.ofReal_mul (hm0 y)]
  have hM : ∀ q : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X,
      edist q.1 q.2 ≤ ENNReal.ofReal D := fun q ↦ by
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.WassersteinSpace.dist_def, ← w1Dist_def]
    exact w1Dist_le_diam
  have htc := TauCeti.transportCost_le_sum_of_split
    (c := fun q : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X ↦ edist q.1 q.2)
    hsplit_lhs hsplit_rhs heq_univ hαβ_univ hcell hM
    (r := fun y ↦ ENNReal.ofReal (p y - m y)) (fun y ↦ by simp [α'_piece])
  have hw1_eq : TauCeti.wassersteinEDist 1 (beliefKernelW1 T O u z₀) (beliefKernelW1 T O u z₀') =
      TauCeti.transportCost
        (fun q : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 X ↦ edist q.1 q.2)
        (beliefKernelW1 T O u z₀) (beliefKernelW1 T O u z₀') :=
    TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist _ _
  have hsum_eq : ∑ y : Y, ENNReal.ofReal (m y * dist (F y) (F' y)) +
      ENNReal.ofReal D * ∑ y : Y, ENNReal.ofReal (p y - m y) =
      ENNReal.ofReal (∑ y : Y, m y * dist (F y) (F' y) + D * ∑ y : Y, (p y - m y)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (hm0 y) dist_nonneg),
      ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hpm0 y),
      ← ENNReal.ofReal_mul hD0,
      ← ENNReal.ofReal_add
        (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hm0 y) dist_nonneg)
        (mul_nonneg hD0 (Finset.sum_nonneg fun y _ ↦ hpm0 y))]
  have hreal_bound : w1Dist (beliefKernelW1 T O u z₀) (beliefKernelW1 T O u z₀') ≤
      ∑ y : Y, m y * dist (F y) (F' y) + D * ∑ y : Y, (p y - m y) := by
    rw [w1Dist_def, hw1_eq]
    rw [hsum_eq] at htc
    exact ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hm0 y) dist_nonneg)
        (mul_nonneg hD0 (Finset.sum_nonneg fun y _ ↦ hpm0 y))) htc
  have hH_exists : ∀ y : Y, ∃ Hy : Set X,
      IsHahnDecomposition
        ((pomdpBayesUpdate T O ζ₀ u y : ProbabilityMeasure X) : Measure X)
        ((pomdpBayesUpdate T O ζ₀' u y : ProbabilityMeasure X) : Measure X) Hy :=
    fun y ↦ exists_isHahnDecomposition _ _
  choose Hy hHy using hH_exists
  have hF_dist : ∀ y : Y, m y * dist (F y) (F' y) ≤
      (D / 2) * (|(μ.withDensity (fun x ↦ O x {y})).real (Hy y)ᶜ -
          (μ'.withDensity (fun x ↦ O x {y})).real (Hy y)ᶜ| +
       |(μ'.withDensity (fun x ↦ O x {y})).real (Hy y) -
          (μ.withDensity (fun x ↦ O x {y})).real (Hy y)| +
       |p y - p' y|) := by
    intro y
    have hw1_y : dist (F y) (F' y) ≤ (D / 2) *
        tvDist ((pomdpBayesUpdate T O ζ₀ u y : ProbabilityMeasure X) : Measure X)
          ((pomdpBayesUpdate T O ζ₀' u y : ProbabilityMeasure X) : Measure X) := by
      dsimp only [F, F']
      rw [dist_probToW1]
      exact w1Dist_le_diam_half_mul_tvDist
    have hp_eq : p y = (μ.withDensity (fun x ↦ O x {y})).real univ := by
      dsimp only [p]
      rw [pomdpObsProb_def, Measure.real, ← pomdpUnnormBayes_univ T O ζ₀ u y]; rfl
    have hp'_eq : p' y = (μ'.withDensity (fun x ↦ O x {y})).real univ := by
      dsimp only [p']
      rw [pomdpObsProb_def, Measure.real, ← pomdpUnnormBayes_univ T O ζ₀' u y]; rfl
    have hsplit_y := bayes_split_tvDist_bound (μ := μ) (μ' := μ') O y (Hy y)
    dsimp only at hsplit_y
    rw [← hp_eq, ← hp'_eq] at hsplit_y
    calc m y * dist (F y) (F' y)
        ≤ m y * ((D / 2) *
            tvDist ((pomdpBayesUpdate T O ζ₀ u y : ProbabilityMeasure X) : Measure X)
              ((pomdpBayesUpdate T O ζ₀' u y : ProbabilityMeasure X) : Measure X)) :=
          mul_le_mul_of_nonneg_left hw1_y (hm0 y)
      _ = (D / 2) * (m y *
            (((pomdpBayesUpdate T O ζ₀ u y : ProbabilityMeasure X) : Measure X).real (Hy y)ᶜ -
             ((pomdpBayesUpdate T O ζ₀' u y : ProbabilityMeasure X) : Measure X).real (Hy y)ᶜ +
             (((pomdpBayesUpdate T O ζ₀' u y : ProbabilityMeasure X) : Measure X).real (Hy y) -
              ((pomdpBayesUpdate T O ζ₀ u y : ProbabilityMeasure X) :
                Measure X).real (Hy y)))) := by
          rw [(hHy y).tvDist_eq]; ring
      _ ≤ (D / 2) * _ := mul_le_mul_of_nonneg_left hsplit_y (div_nonneg hD0 zero_le_two)
  have hsum1 : ∑ y : Y,
      (|(μ.withDensity (fun x ↦ O x {y})).real (Hy y)ᶜ -
          (μ'.withDensity (fun x ↦ O x {y})).real (Hy y)ᶜ| +
       |(μ'.withDensity (fun x ↦ O x {y})).real (Hy y) -
          (μ.withDensity (fun x ↦ O x {y})).real (Hy y)|) ≤ tvDist μ μ' :=
    sum_withDensity_hahn_le_tvDist (μ := μ) (μ' := μ') O Hy (fun y ↦ (hHy y).measurableSet)
  have hsum_p : ∑ y : Y, |p y - p' y| ≤ (1 - dobrushinErgodicCoeff O) * tvDist μ μ' := by
    have h1 : ∑ y : Y, |p y - p' y| ≤ tvDist (O ∘ₘ μ) (O ∘ₘ μ') := by
      simpa [p, p', pomdpObsProb_def] using
        (sum_abs_kernel_comp_sub_le_tvDist (Kernel.id : Kernel Y Y)
          (μ := O ∘ₘ μ) (ν := O ∘ₘ μ'))
    exact h1.trans (tvDist_comp_le_one_sub_dobrushinErgodicCoeff O (by simp [measure_univ]))
  have hsum_rem : ∑ y : Y, (p y - m y) ≤ ((1 - dobrushinErgodicCoeff O) / 2) * tvDist μ μ' := by
    have h2 : 2 * ∑ y : Y, (p y - m y) = ∑ y : Y, |p y - p' y| := by
      have hterm2 : ∀ y : Y, 2 * (p y - m y) = (p y - p' y) + |p y - p' y| := fun y ↦ by
        dsimp only [m]
        rcases le_total (p y) (p' y) with hle | hle
        · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      rw [Finset.mul_sum]
      simp_rw [hterm2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hp_sum : ∑ y : Y, p y = 1 := sum_pomdpObsProb T O ζ₀ u
      have hp'_sum : ∑ y : Y, p' y = 1 := sum_pomdpObsProb T O ζ₀' u
      linarith
    linarith
  have htv_pred : tvDist μ μ' ≤ α * dist z₀ z₀' :=
    tvDist_kernel_comp_le_mul_w1Dist (T u) hα (fun x x' ↦ hT_tv x x' u) z₀ z₀'
  have hcomb1 : ∑ y : Y, m y * dist (F y) (F' y) ≤
      (D / 2) * (tvDist μ μ' + (1 - dobrushinErgodicCoeff O) * tvDist μ μ') := by
    calc ∑ y : Y, m y * dist (F y) (F' y)
        ≤ ∑ y : Y, (D / 2) * (|(μ.withDensity (fun x ↦ O x {y})).real (Hy y)ᶜ -
              (μ'.withDensity (fun x ↦ O x {y})).real (Hy y)ᶜ| +
           |(μ'.withDensity (fun x ↦ O x {y})).real (Hy y) -
              (μ.withDensity (fun x ↦ O x {y})).real (Hy y)| +
           |p y - p' y|) := Finset.sum_le_sum fun y _ ↦ hF_dist y
      _ = (D / 2) * ((∑ y : Y, (|(μ.withDensity (fun x ↦ O x {y})).real (Hy y)ᶜ -
              (μ'.withDensity (fun x ↦ O x {y})).real (Hy y)ᶜ| +
           |(μ'.withDensity (fun x ↦ O x {y})).real (Hy y) -
              (μ.withDensity (fun x ↦ O x {y})).real (Hy y)|)) +
           ∑ y : Y, |p y - p' y|) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (D / 2) * (tvDist μ μ' + (1 - dobrushinErgodicCoeff O) * tvDist μ μ') :=
          mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum_p) (div_nonneg hD0 zero_le_two)
  have hcomb2 : D * ∑ y : Y, (p y - m y) ≤
      D * (((1 - dobrushinErgodicCoeff O) / 2) * tvDist μ μ') :=
    mul_le_mul_of_nonneg_left hsum_rem hD0
  have hcomb_tv : ∑ y : Y, m y * dist (F y) (F' y) + D * ∑ y : Y, (p y - m y) ≤
      (D * (3 - 2 * dobrushinErgodicCoeff O) / 2) * tvDist μ μ' := by
    linarith [hcomb1, hcomb2]
  have hcoeff_nonneg : 0 ≤ D * (3 - 2 * dobrushinErgodicCoeff O) / 2 := by
    have hδ1 : dobrushinErgodicCoeff O ≤ 1 := dobrushinErgodicCoeff_le_one O
    have h3 : 0 ≤ 3 - 2 * dobrushinErgodicCoeff O := by linarith
    exact div_nonneg (mul_nonneg hD0 h3) zero_le_two
  calc w1Dist (beliefKernelW1 T O u z₀) (beliefKernelW1 T O u z₀')
      ≤ ∑ y : Y, m y * dist (F y) (F' y) + D * ∑ y : Y, (p y - m y) := hreal_bound
    _ ≤ (D * (3 - 2 * dobrushinErgodicCoeff O) / 2) * tvDist μ μ' := hcomb_tv
    _ ≤ (D * (3 - 2 * dobrushinErgodicCoeff O) / 2) * (α * dist z₀ z₀') :=
        mul_le_mul_of_nonneg_left htv_pred hcoeff_nonneg
    _ = (α * D * (3 - 2 * dobrushinErgodicCoeff O) / 2) * dist z₀ z₀' := by ring

/-- When `K₂ := α * D * (3 - 2 * δ(O)) / 2 < 1`, the belief transition
kernel `η(· | z, u)` is a strict 1-Wasserstein contraction. -/
theorem w1Dist_beliefKernelW1_contraction (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] {α : ℝ} (hα : 0 ≤ α)
    (hT_tv : ∀ x x' : X, ∀ u : U, tvDist (T u x) (T u x') ≤ α * dist x x')
    (hK2 : α * Metric.diam (univ : Set X) * (3 - 2 * dobrushinErgodicCoeff O) / 2 < 1) :
    let K₂ := α * Metric.diam (univ : Set X) * (3 - 2 * dobrushinErgodicCoeff O) / 2
    0 ≤ K₂ ∧ K₂ < 1 ∧
      ∀ (z₀ z₀' : TauCeti.WassersteinSpace 1 X) (u : U),
        w1Dist (beliefKernelW1 T O u z₀) (beliefKernelW1 T O u z₀') ≤ K₂ * dist z₀ z₀' := by
  have hδ1 : dobrushinErgodicCoeff O ≤ 1 := dobrushinErgodicCoeff_le_one O
  have h3 : 0 ≤ 3 - 2 * dobrushinErgodicCoeff O := by linarith
  exact ⟨div_nonneg (mul_nonneg (mul_nonneg hα Metric.diam_nonneg) h3) zero_le_two,
    hK2, fun z₀ z₀' u ↦ w1Dist_beliefKernelW1_le T O hα hT_tv z₀ z₀' u⟩

end BeliefContraction

/-! ### Part 4: Compact-Interval POMDP Witness for Demirci–Kara–Yüksel Contraction -/

section BoolBeliefContractionWitness

private lemma dirac_combo_univ_bool (a b : ℝ≥0∞) (h : a + b = 1) :
    (a • (Measure.dirac false : Measure Bool) +
      b • (Measure.dirac true : Measure Bool)) univ = 1 := by
  have h1 : (Measure.dirac false : Measure Bool) univ = 1 := measure_univ
  have h2 : (Measure.dirac true : Measure Bool) univ = 1 := measure_univ
  change a * (Measure.dirac false : Measure Bool) univ +
    b * (Measure.dirac true : Measure Bool) univ = 1
  rw [h1, h2, mul_one, mul_one, h]

private lemma three_quarters_add_quarter_bool : (3 : ℝ≥0∞) / 4 + 1 / 4 = 1 := by
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma quarter_add_three_quarters_bool : (1 : ℝ≥0∞) / 4 + 3 / 4 = 1 :=
  (add_comm _ _).trans three_quarters_add_quarter_bool

/-- Non-vacuity witness for the Demirci–Kara–Yüksel proposition: on the
compact interval `X = [0, 1]` (diameter `D = 1`) with `Y = U = Bool`, linear mixture dynamics
between endpoints (`α = 2/3`), and threshold noisy observations (`δ(O) ≥ 1/2`), the contraction
constant satisfies `K₂ = α * D * (3 - 2 * δ(O)) / 2 ≤ 2 / 3 < 1`. -/
theorem exists_bool_pomdp_belief_contraction :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (T : Bool → Kernel X X) (_ : ∀ u, IsMarkovKernel (T u))
      (O : Kernel X Bool) (_ : IsMarkovKernel O) (α : ℝ),
      0 < α ∧ (∀ x x' u, tvDist (T u x) (T u x') ≤ α * dist x x') ∧
      α * Metric.diam (univ : Set X) * (3 - 2 * dobrushinErgodicCoeff O) / 2 < 1 := by
  let X := Set.Icc (0 : ℝ) 1
  let xLo : X := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let xHi : X := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hdist_lo_hi : dist xLo xHi = 1 := by simp [xLo, xHi, Subtype.dist_eq, Real.dist_eq]
  have hdiam : Metric.diam (univ : Set X) = 1 := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ ?_) ?_
    · rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩
    · exact hdist_lo_hi ▸ Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (mem_univ _) (mem_univ _)
  let thr : X → Bool := fun x ↦ decide ((1 / 2 : ℝ) ≤ (x : ℝ))
  have hthr_meas : Measurable thr := by
    have heq : thr = fun x : X ↦ if (1 / 2 : ℝ) ≤ (x : ℝ) then true else false := by
      ext x; by_cases h : (1 / 2 : ℝ) ≤ (x : ℝ) <;> simp [thr]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const continuous_subtype_val.measurable)
      measurable_const measurable_const
  let O : Kernel X Bool :=
    (Kernel.boolKernel
      (((3 : ℝ≥0∞) / 4) • Measure.dirac false + ((1 : ℝ≥0∞) / 4) • Measure.dirac true)
      (((1 : ℝ≥0∞) / 4) • Measure.dirac false + ((3 : ℝ≥0∞) / 4) • Measure.dirac true)).comap
        thr hthr_meas
  have hO_markov : IsMarkovKernel O := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    simp only [O, Kernel.comap_apply, Kernel.boolKernel_apply]
    split_ifs
    · exact dirac_combo_univ_bool (1 / 4) (3 / 4) quarter_add_three_quarters_bool
    · exact dirac_combo_univ_bool (3 / 4) (1 / 4) three_quarters_add_quarter_bool
  let p (x : X) : ℝ := (2 / 3 : ℝ) - (1 / 3 : ℝ) * (x : ℝ)
  let q (x : X) : ℝ := (1 / 3 : ℝ) + (1 / 3 : ℝ) * (x : ℝ)
  have hp0 : ∀ x : X, 0 ≤ p x := fun x ↦ by dsimp only [p]; linarith [x.2.2]
  have hq0 : ∀ x : X, 0 ≤ q x := fun x ↦ by dsimp only [q]; linarith [x.2.1]
  have hpq1 : ∀ x : X, p x + q x = 1 := fun x ↦ by dsimp only [p, q]; ring
  let T0 : Kernel X X :=
    { toFun := fun x ↦
        ENNReal.ofReal (p x) • Measure.dirac xLo + ENNReal.ofReal (q x) • Measure.dirac xHi
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
        simp only [add_apply, smul_apply, smul_eq_mul]
        have hp_m : Measurable fun x : X ↦ ENNReal.ofReal (p x) :=
          ENNReal.measurable_ofReal.comp
            (measurable_const.sub (measurable_const.mul continuous_subtype_val.measurable))
        have hq_m : Measurable fun x : X ↦ ENNReal.ofReal (q x) :=
          ENNReal.measurable_ofReal.comp
            (measurable_const.add (measurable_const.mul continuous_subtype_val.measurable))
        exact (hp_m.mul measurable_const).add (hq_m.mul measurable_const) }
  let T : Bool → Kernel X X := fun _ ↦ T0
  have hT_markov : ∀ u : Bool, IsMarkovKernel (T u) := fun _ ↦ ⟨fun x ↦ ⟨by
    change (ENNReal.ofReal (p x) • Measure.dirac xLo +
      ENNReal.ofReal (q x) • Measure.dirac xHi) univ = 1
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (hp0 x) (hq0 x), hpq1 x, ENNReal.ofReal_one]⟩⟩
  have hT_tv : ∀ x x' : X, ∀ u : Bool, tvDist (T u x) (T u x') ≤ (2 / 3 : ℝ) * dist x x' := by
    intro x x' u
    have _ : IsProbabilityMeasure (T0 x) := (hT_markov u).isProbabilityMeasure x
    have _ : IsProbabilityMeasure (T0 x') := (hT_markov u).isProbabilityMeasure x'
    obtain ⟨H, hH⟩ := exists_isHahnDecomposition (T0 x) (T0 x')
    change tvDist (T0 x) (T0 x') ≤ (2 / 3 : ℝ) * dist x x'
    rw [hH.tvDist_eq]
    have hreal : ∀ (y : X) (S : Set X), (T0 y).real S =
        p y * S.indicator (fun _ ↦ (1 : ℝ)) xLo + q y * S.indicator (fun _ ↦ (1 : ℝ)) xHi :=
      fun y S ↦ by
        simp only [T0, Kernel.coe_mk, Measure.real, add_apply, smul_apply, smul_eq_mul,
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 y), ENNReal.toReal_ofReal (hq0 y)]
        have hdLo : (Measure.dirac xLo S).toReal = S.indicator (fun _ ↦ (1 : ℝ)) xLo := by
          by_cases h : xLo ∈ S <;> simp [h]
        have hdHi : (Measure.dirac xHi S).toReal = S.indicator (fun _ ↦ (1 : ℝ)) xHi := by
          by_cases h : xHi ∈ S <;> simp [h]
        rw [hdLo, hdHi]
    have hH_ind : ∀ z : X, (Hᶜ).indicator (fun _ ↦ (1 : ℝ)) z =
        1 - H.indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by by_cases hz : z ∈ H <;> simp [hz]
    rw [hreal x Hᶜ, hreal x' Hᶜ, hreal x' H, hreal x H]; simp only [hH_ind]
    have hdist_eq : dist x x' = |(x : ℝ) - (x' : ℝ)| := by rw [Subtype.dist_eq, Real.dist_eq]
    by_cases hxLo : xLo ∈ H <;> by_cases hxHi : xHi ∈ H
    · simp only [hxLo, hxHi, indicator_of_mem]
      linarith [hpq1 x, hpq1 x', dist_nonneg (x := x) (y := x')]
    · simp only [hxLo, hxHi, indicator_of_mem, indicator_of_notMem, not_false_eq_true]
      have hid : (p x' * 1 + q x' * 0) - (p x * 1 + q x * 0) +
          (p x * (1 - 1) + q x * (1 - 0) - (p x' * (1 - 1) + q x' * (1 - 0))) =
          (2 / 3 : ℝ) * ((x : ℝ) - (x' : ℝ)) := by dsimp only [p, q]; ring
      rw [hid, hdist_eq]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    · simp only [hxLo, hxHi, indicator_of_mem, indicator_of_notMem, not_false_eq_true]
      have hid : (p x' * 0 + q x' * 1) - (p x * 0 + q x * 1) +
          (p x * (1 - 0) + q x * (1 - 1) - (p x' * (1 - 0) + q x' * (1 - 1))) =
          (2 / 3 : ℝ) * ((x' : ℝ) - (x : ℝ)) := by dsimp only [p, q]; ring
      rw [hid, hdist_eq, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    · simp only [hxLo, hxHi, indicator_of_notMem, not_false_eq_true]
      linarith [hpq1 x, hpq1 x', dist_nonneg (x := x) (y := x')]
  have hδ_ge : (1 / 2 : ℝ) ≤ dobrushinErgodicCoeff O := by
    rw [dobrushinErgodicCoeff_def]
    have hwit : (∑ _ : Fin 1, min ((O xLo).real univ) ((O xLo).real univ)) = 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton, Measure.real, measure_univ,
        ENNReal.toReal_one, min_self]
    refine le_csInf ⟨1, xLo, xLo, 1, fun _ ↦ univ,
      (isMeasurablePartition_iff _).mpr
        ⟨fun _ ↦ MeasurableSet.univ, fun i j h ↦ (h (Subsingleton.elim i j)).elim, iUnion_const _⟩,
      hwit.symm⟩ ?_
    rintro r ⟨x, y, n, A, hA, rfl⟩
    obtain ⟨_, _, hunion⟩ := (isMeasurablePartition_iff A).mp hA
    have hpt : ∀ b : Bool, ∃ i : Fin n, b ∈ A i := fun b ↦
      mem_iUnion.mp (hunion.symm ▸ mem_univ b)
    obtain ⟨ifalse, hif⟩ := hpt false
    obtain ⟨itrue, hit⟩ := hpt true
    have hO_false : ∀ z : X, (1 / 4 : ℝ) ≤ (O z).real {false} := fun z ↦ by
      simp only [O, Kernel.comap_apply, Kernel.boolKernel_apply, Measure.real]
      split_ifs <;> simp; norm_num
    have hO_true : ∀ z : X, (1 / 4 : ℝ) ≤ (O z).real {true} := fun z ↦ by
      simp only [O, Kernel.comap_apply, Kernel.boolKernel_apply, Measure.real]
      split_ifs <;> simp; norm_num
    by_cases hsame : ifalse = itrue
    · subst hsame
      have hunivA : A ifalse = univ := by ext b; cases b <;> simp [hif, hit]
      have h1_eq : (1 : ℝ) = min ((O x).real (A ifalse)) ((O y).real (A ifalse)) := by
        simp only [hunivA, Measure.real, measure_univ, ENNReal.toReal_one, min_self]
      have hle : (1 : ℝ) ≤ ∑ i : Fin n, min ((O x).real (A i)) ((O y).real (A i)) :=
        h1_eq.trans_le (Finset.single_le_sum
          (fun _ _ ↦ le_min measureReal_nonneg measureReal_nonneg) (Finset.mem_univ ifalse))
      linarith
    · have hmin_f : (1 / 4 : ℝ) ≤ min ((O x).real (A ifalse)) ((O y).real (A ifalse)) :=
        le_min ((hO_false x).trans (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (singleton_subset_iff.mpr hif) (μ := O x))))
          ((hO_false y).trans (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (singleton_subset_iff.mpr hif) (μ := O y))))
      have hmin_t : (1 / 4 : ℝ) ≤ min ((O x).real (A itrue)) ((O y).real (A itrue)) :=
        le_min ((hO_true x).trans (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (singleton_subset_iff.mpr hit) (μ := O x))))
          ((hO_true y).trans (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (singleton_subset_iff.mpr hit) (μ := O y))))
      have hpair : min ((O x).real (A ifalse)) ((O y).real (A ifalse)) +
          min ((O x).real (A itrue)) ((O y).real (A itrue)) ≤
          ∑ i : Fin n, min ((O x).real (A i)) ((O y).real (A i)) :=
        Finset.add_le_sum (fun _ _ ↦ le_min measureReal_nonneg measureReal_nonneg)
          (Finset.mem_univ ifalse) (Finset.mem_univ itrue) hsame
      linarith
  refine ⟨X, inferInstance, inferInstance, ⟨xLo⟩, inferInstance, inferInstance,
    T, hT_markov, O, hO_markov, 2 / 3, by norm_num, hT_tv, ?_⟩
  rw [hdiam]; nlinarith [dobrushinErgodicCoeff_nonneg O]

end BoolBeliefContractionWitness

/-! ### Part 5: Belief-MDP Quantized Q-Learning Convergence and Error Bounds -/

section BeliefQuantizationTheorems

variable {Ω X Y U B : Type*} [MeasurableSpace Ω]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
  [Fintype U] [Nonempty U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
  [Fintype B] [Nonempty B] [MeasurableSpace B] [DiscreteMeasurableSpace B]

/-- **Belief-MDP unique ergodicity assumption** (`\label{belief_MDP_unif_erg}`, Section 3.4):
under the exploration policy, the quantized belief process `S_t = g(π_t)`, action process `U_t`,
and incurred cost `C_t = c(X_t, U_t)` are asymptotically ergodic with limit law `π` giving strictly
positive marginal mass to every belief quantization bin `b ∈ B` and action `u ∈ U`. -/
def IsBeliefMDPErgodic (P : Measure Ω) [IsProbabilityMeasure P] (c : X → U → ℝ)
    (Xseq : ℕ → Ω → X) (Zseq : ℕ → Ω → TauCeti.WassersteinSpace 1 X)
    (g : TauCeti.WassersteinSpace 1 X → B) (Useq : ℕ → Ω → U)
    (π : Measure (B × B × U × ℝ)) [IsProbabilityMeasure π] : Prop :=
  IsAsymptoticallyErgodic P (fun t ω ↦ g (Zseq t ω)) Useq
    (fun t ω ↦ c (Xseq t ω) (Useq t ω)) π

omit [CompactSpace X] [Nonempty X] [BorelSpace X] in
/-- **Quantized belief-MDP Q-learning convergence** (Theorem part (a)): under
`IsBeliefMDPErgodic`, the asynchronous Q-learning iterates
with quantized belief state `S_t = g(π_t)` and cost `C_t = c(X_t, U_t)` converge almost surely
to `qStar`. -/
theorem tendsto_qLearningIter_beliefQuant_ae
    (P : Measure Ω) [IsProbabilityMeasure P] (c : X → U → ℝ)
    (Xseq : ℕ → Ω → X) (Zseq : ℕ → Ω → TauCeti.WassersteinSpace 1 X)
    (g : TauCeti.WassersteinSpace 1 X → B) (Useq : ℕ → Ω → U)
    (π : Measure (B × B × U × ℝ)) [IsProbabilityMeasure π]
    (hErg : IsBeliefMDPErgodic P c Xseq Zseq g Useq π)
    (Q₀ : B → U → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∀ᵐ ω ∂P, ∀ b u,
      Tendsto
        (fun t ↦ qLearningIter (fun k ↦ g (Zseq k ω)) (fun k ↦ Useq k ω)
          (fun k ↦ c (Xseq k ω) (Useq k ω)) β
          (fun t s u ↦ qLearningRate (fun k ↦ g (Zseq k ω)) (fun k ↦ Useq k ω) s u t)
          Q₀ t b u)
        atTop (nhds (qStar (ergodicLimitCost π)
          (ergodicLimitKernel π
            (by unfold IsBeliefMDPErgodic at hErg; exact hErg.pos_marginal))
          hβ0 hβ1 b u)) :=
  tendsto_qLearningIter_ae_of_isAsymptoticallyErgodic P
    (fun t ω ↦ g (Zseq t ω)) Useq (fun t ω ↦ c (Xseq t ω) (Useq t ω)) π
    hβ0 hβ1 Q₀ hErg

/-- **Quantitative 1-Wasserstein Lipschitz error bound for quantized belief-MDP Q-learning**
(Theorem part (b), lines 833–844): when `c(·, u)` is `α_c`-Lipschitz,
`T(u)` is `α`-TV-Lipschitz, and `K₂ := α * diam(X) * (3 - 2 * δ(O)) / 2` satisfies `β * K₂ < 1`,
the greedy policy `γhat` constructed from the quantized belief-MDP Q-values satisfies
`sup_{z₀} |J_β(z₀, γhat) - J_β^*(z₀)| ≤ (2 * α_c / ((1 - β)^2 * (1 - β * K₂))) * L̄`
where `L̄ = quantizerRadius g = max_i diam_{W_1}(B_i)`. -/
theorem beliefQuantizedMDP_lipschitz_gap_bound
    (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
    (O : Kernel X Y) [IsMarkovKernel O]
    (c : X → U → ℝ) {g : TauCeti.WassersteinSpace 1 X → B} (hg : Measurable g)
    (ν : B → U → Measure (TauCeti.WassersteinSpace 1 X))
    (hν_prob : ∀ b u, IsProbabilityMeasure (ν b u))
    (hν_supp : ∀ b u, (ν b u) (g ⁻¹' {b})ᶜ = 0)
    {β αc α : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαc₀ : 0 ≤ αc) (hα₀ : 0 ≤ α)
    (hc_lip : ∀ x x' u, |c x u - c x' u| ≤ αc * dist x x')
    (hT_tv : ∀ x x' u, tvDist (T u x) (T u x') ≤ α * dist x x')
    (hβK2 : β * (α * Metric.diam (univ : Set X) * (3 - 2 * dobrushinErgodicCoeff O) / 2) < 1) :
    let _ : CompactSpace (TauCeti.WassersteinSpace 1 X) := compactSpace_wassersteinSpace_one
    let _ : Nonempty (TauCeti.WassersteinSpace 1 X) :=
      ⟨probToW1 ⟨Measure.dirac (Classical.arbitrary X), inferInstance⟩⟩
    let _ : BorelSpace (TauCeti.WassersteinSpace 1 X) :=
      TauCeti.WassersteinSpace.borelSpace (by norm_num)
    let η := beliefKernelW1 T O
    let hη_markov : ∀ u, IsMarkovKernel (η u) := fun u ↦ instIsMarkovKernel_beliefKernelW1 T O u
    let K₂ := α * Metric.diam (univ : Set X) * (3 - 2 * dobrushinErgodicCoeff O) / 2
    let hK₂₀ : 0 ≤ K₂ := by
      have hδ1 : dobrushinErgodicCoeff O ≤ 1 := dobrushinErgodicCoeff_le_one O
      exact div_nonneg (mul_nonneg (mul_nonneg hα₀ Metric.diam_nonneg) (by linarith)) zero_le_two
    let hc := continuous_of_lipschitz_bound hαc₀ (abs_beliefCost_sub_le hαc₀ hc_lip)
    let hη_wf : ∀ u, IsWeakFellerKernel (η u) := fun u ↦
      let _ : IsMarkovKernel (η u) := hη_markov u
      isWeakFellerKernel_of_wasserstein_lipschitz (η u) hK₂₀
        (fun z z' ↦ by rw [← w1Dist_def]; exact w1Dist_beliefKernelW1_le T O hα₀ hT_tv z z' u)
    (⨆ z₀ : TauCeti.WassersteinSpace 1 X,
      |mdpPolicyValue η (beliefCost c) β
          (quantizedGreedyPolicy η hη_markov hg ν hν_prob (beliefCost c) hβ₀ hβ₁) z₀ -
        mdpOptValueBCF η hη_markov hη_wf (beliefCost c) hc hβ₀ hβ₁ z₀|) ≤
      (2 * αc / ((1 - β) ^ 2 * (1 - β * K₂))) * quantizerRadius g := by
  intro _ _ _ η hη_markov K₂ hK₂₀ hc hη_wf
  exact quantizedMDP_lipschitz_iSup_gap_bound η hη_markov (beliefCost c) hg ν hν_prob hν_supp
    hβ₀ hβ₁ hαc₀ hK₂₀ hβK2 (abs_beliefCost_sub_le hαc₀ hc_lip)
    (fun z z' u ↦ by rw [← w1Dist_def]; exact w1Dist_beliefKernelW1_le T O hα₀ hT_tv z z' u)

/-- Restriction of the belief transition kernel `η(· | z, u)` to a closed `η`-invariant subset
`K ⊆ TauCeti.WassersteinSpace 1 X` (such as `supp(η^γ)` in Theorem part (c)). -/
noncomputable def restrictBeliefKernel (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] {K : Set (TauCeti.WassersteinSpace 1 X)}
    (hK_closed : IsClosed K) (u : U) : Kernel K K where
  toFun z := (beliefKernelW1 T O u z.1).comap Subtype.val
  measurable' := by
    have hEmb := MeasurableEmbedding.subtype_coe hK_closed.measurableSet
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun z : K ↦ ((beliefKernelW1 T O u z.1).comap Subtype.val) s) =
        fun z : K ↦ (beliefKernelW1 T O u z.1) (Subtype.val '' s) :=
      funext fun z ↦ hEmb.comap_apply ((beliefKernelW1 T O u) z.1) s
    rw [heq]
    exact ((beliefKernelW1 T O u).measurable_coe (hEmb.measurableSet_image.mpr hs)).comp
      measurable_subtype_coe

omit [Fintype U] [Nonempty U] [MeasurableSpace U] [DiscreteMeasurableSpace U] in
lemma isMarkovKernel_restrictBeliefKernel (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] {K : Set (TauCeti.WassersteinSpace 1 X)}
    (hK_closed : IsClosed K)
    (hK_inv : ∀ z ∈ K, ∀ u, (beliefKernelW1 T O u z) Kᶜ = 0) (u : U) :
    IsMarkovKernel (restrictBeliefKernel T O hK_closed u) := by
  refine ⟨fun z ↦ ⟨?_⟩⟩
  change ((beliefKernelW1 T O u z.1).comap Subtype.val) univ = 1
  rw [(MeasurableEmbedding.subtype_coe hK_closed.measurableSet).comap_apply]
  simp only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]
  have h1 : (beliefKernelW1 T O u z.1) univ = 1 := measure_univ
  have hadd : (beliefKernelW1 T O u z.1) K + (beliefKernelW1 T O u z.1) Kᶜ =
      (beliefKernelW1 T O u z.1) univ := measure_add_measure_compl hK_closed.measurableSet
  rw [hK_inv z.1 z.2 u, add_zero, h1] at hadd; exact hadd

omit [Fintype U] [Nonempty U] [MeasurableSpace U] [DiscreteMeasurableSpace U] in
private lemma map_restrictBeliefKernel (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] {K : Set (TauCeti.WassersteinSpace 1 X)}
    (hK_closed : IsClosed K)
    (hK_inv : ∀ z ∈ K, ∀ u, (beliefKernelW1 T O u z) Kᶜ = 0) (u : U) (z : K) :
    (restrictBeliefKernel T O hK_closed u z).map Subtype.val = beliefKernelW1 T O u z.1 := by
  change ((beliefKernelW1 T O u z.1).comap Subtype.val).map Subtype.val = _
  rw [(MeasurableEmbedding.subtype_coe hK_closed.measurableSet).map_comap]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, Subtype.range_coe_subtype, ofPred_mem_eq]
  have hcompl : (beliefKernelW1 T O u z.1) (s \ K) = 0 :=
    measure_mono_null (sdiff_subset_compl (s := s) (t := K)) (hK_inv z.1 z.2 u)
  calc (beliefKernelW1 T O u z.1) (s ∩ K)
      = (beliefKernelW1 T O u z.1) (s ∩ K) + (beliefKernelW1 T O u z.1) (s \ K) := by
          rw [hcompl, add_zero]
    _ = (beliefKernelW1 T O u z.1) (s ∩ K ∪ s \ K) :=
          (measure_union disjoint_inf_sdiff (hs.diff hK_closed.measurableSet)).symm
    _ = (beliefKernelW1 T O u z.1) s := by rw [inter_union_sdiff]

omit [Fintype U] [Nonempty U] [MeasurableSpace U] [DiscreteMeasurableSpace U] in
lemma w1Dist_restrictBeliefKernel_le (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] {K : Set (TauCeti.WassersteinSpace 1 X)}
    (hK_closed : IsClosed K)
    (hK_inv : ∀ z ∈ K, ∀ u, (beliefKernelW1 T O u z) Kᶜ = 0)
    {α : ℝ} (hα₀ : 0 ≤ α) (hT_tv : ∀ x x' u, tvDist (T u x) (T u x') ≤ α * dist x x')
    (z z' : K) (u : U) :
    (TauCeti.wassersteinEDist 1 (restrictBeliefKernel T O hK_closed u z)
      (restrictBeliefKernel T O hK_closed u z')).toReal ≤
      (α * Metric.diam (univ : Set X) * (3 - 2 * dobrushinErgodicCoeff O) / 2) * dist z z' := by
  have hpush : TauCeti.wassersteinEDist 1 (restrictBeliefKernel T O hK_closed u z)
      (restrictBeliefKernel T O hK_closed u z') =
      TauCeti.wassersteinEDist 1 (beliefKernelW1 T O u z.1) (beliefKernelW1 T O u z'.1) := by
    rw [← map_restrictBeliefKernel T O hK_closed hK_inv u z,
      ← map_restrictBeliefKernel T O hK_closed hK_inv u z']
    exact (TauCeti.wassersteinEDist_map_eq
      (MeasurableEmbedding.subtype_coe hK_closed.measurableSet)
      (isometry_subtype_coe : Isometry (Subtype.val : K → TauCeti.WassersteinSpace 1 X))
      (restrictBeliefKernel T O hK_closed u z) (restrictBeliefKernel T O hK_closed u z')).symm
  rw [hpush, ← w1Dist_def]
  exact w1Dist_beliefKernelW1_le T O hα₀ hT_tv z.1 z'.1 u

/-- **Invariant-support belief-MDP quantization bound** (Theorem part (c),
lines 848–853): when `K ⊆ TauCeti.WassersteinSpace 1 X` is a compact nonempty `η`-invariant subset
(e.g., `supp(η^γ)` when initialized at the invariant state distribution), the quantization error
bound holds with `L̄` restricted to `K`: `quantizerRadius (fun z : K ↦ g z.1)`. -/
theorem beliefQuantizedMDP_invariantSupport_gap_bound
    (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
    (O : Kernel X Y) [IsMarkovKernel O]
    {K : Set (TauCeti.WassersteinSpace 1 X)} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_inv : ∀ z ∈ K, ∀ u, (beliefKernelW1 T O u z) Kᶜ = 0)
    (c : X → U → ℝ) {g : TauCeti.WassersteinSpace 1 X → B} (hg : Measurable g)
    (ν : B → U → Measure K) (hν_prob : ∀ b u, IsProbabilityMeasure (ν b u))
    (hν_supp : ∀ b u, (ν b u) ((fun z : K ↦ g z.1) ⁻¹' {b})ᶜ = 0)
    {β αc α : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαc₀ : 0 ≤ αc) (hα₀ : 0 ≤ α)
    (hc_lip : ∀ x x' u, |c x u - c x' u| ≤ αc * dist x x')
    (hT_tv : ∀ x x' u, tvDist (T u x) (T u x') ≤ α * dist x x')
    (hβK2 : β * (α * Metric.diam (univ : Set X) * (3 - 2 * dobrushinErgodicCoeff O) / 2) < 1) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    let _ : Nonempty K := hK_ne.to_subtype
    let _ : BorelSpace (TauCeti.WassersteinSpace 1 X) :=
      TauCeti.WassersteinSpace.borelSpace (by norm_num)
    let _ : BorelSpace K := Subtype.borelSpace (· ∈ K)
    let ηK := restrictBeliefKernel T O hK_comp.isClosed
    let hηK_markov : ∀ u, IsMarkovKernel (ηK u) :=
      isMarkovKernel_restrictBeliefKernel T O hK_comp.isClosed hK_inv
    let cK : K → U → ℝ := fun z u ↦ beliefCost c z.1 u
    let gK : K → B := fun z ↦ g z.1
    let hgK : Measurable gK := hg.comp measurable_subtype_coe
    let K₂ := α * Metric.diam (univ : Set X) * (3 - 2 * dobrushinErgodicCoeff O) / 2
    let hK₂₀ : 0 ≤ K₂ := by
      have hδ1 : dobrushinErgodicCoeff O ≤ 1 := dobrushinErgodicCoeff_le_one O
      exact div_nonneg (mul_nonneg (mul_nonneg hα₀ Metric.diam_nonneg) (by linarith)) zero_le_two
    let hcK := continuous_of_lipschitz_bound hαc₀
      (fun z z' u ↦ abs_beliefCost_sub_le hαc₀ hc_lip z.1 z'.1 u)
    let hηK_wf : ∀ u, IsWeakFellerKernel (ηK u) := fun u ↦
      let _ : IsMarkovKernel (ηK u) := hηK_markov u
      isWeakFellerKernel_of_wasserstein_lipschitz (ηK u) hK₂₀
        (fun z z' ↦ w1Dist_restrictBeliefKernel_le T O hK_comp.isClosed hK_inv hα₀ hT_tv z z' u)
    (⨆ z₀ : K,
      |mdpPolicyValue ηK cK β
          (quantizedGreedyPolicy ηK hηK_markov hgK ν hν_prob cK hβ₀ hβ₁) z₀ -
        mdpOptValueBCF ηK hηK_markov hηK_wf cK hcK hβ₀ hβ₁ z₀|) ≤
      (2 * αc / ((1 - β) ^ 2 * (1 - β * K₂))) * quantizerRadius gK := by
  intro _ _ _ _ ηK hηK_markov cK gK hgK K₂ hK₂₀ hcK hηK_wf
  exact quantizedMDP_lipschitz_iSup_gap_bound ηK hηK_markov cK hgK ν hν_prob hν_supp
    hβ₀ hβ₁ hαc₀ hK₂₀ hβK2 (fun z z' u ↦ abs_beliefCost_sub_le hαc₀ hc_lip z.1 z'.1 u)
    (w1Dist_restrictBeliefKernel_le T O hK_comp.isClosed hK_inv hα₀ hT_tv)

/-- **Weak Feller asymptotic near-optimality for quantized belief-MDP Q-learning**
(Theorem part (d), line 855): when the filter kernel `η(· | z, u)` is weakly Feller and `c(·, u)`
is continuous, for every `ε > 0` there exists `δ > 0` such that any finite belief quantizer `g`
with `quantizerRadius g ≤ δ` achieves worst-case optimality gap at most `ε`. -/
theorem beliefQuantizedMDP_weakFeller_nearOptimal
    (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O]
    (hη_wf : ∀ u, IsWeakFellerKernel (beliefKernelW1 T O u))
    (c : X → U → ℝ) (hc : ∀ u, Continuous (fun z : TauCeti.WassersteinSpace 1 X ↦ beliefCost c z u))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {ε : ℝ} (hε : 0 < ε) :
    let _ : BorelSpace (TauCeti.WassersteinSpace 1 X) :=
      TauCeti.WassersteinSpace.borelSpace (by norm_num)
    let _ : CompactSpace (TauCeti.WassersteinSpace 1 X) := compactSpace_wassersteinSpace_one
    let _ : Nonempty (TauCeti.WassersteinSpace 1 X) :=
      ⟨probToW1 ⟨Measure.dirac (Classical.arbitrary X), inferInstance⟩⟩
    let η := beliefKernelW1 T O
    let hη_markov : ∀ u, IsMarkovKernel (η u) := fun u ↦ instIsMarkovKernel_beliefKernelW1 T O u
    ∃ δ > 0, ∀ (S : Type) [Fintype S] [Nonempty S] [MeasurableSpace S]
      [DiscreteMeasurableSpace S] (g : TauCeti.WassersteinSpace 1 X → S) (hg : Measurable g)
      (ν : S → U → Measure (TauCeti.WassersteinSpace 1 X))
      (hν_prob : ∀ s u, IsProbabilityMeasure (ν s u))
      (_hν_supp : ∀ s u, (ν s u) (g ⁻¹' {s})ᶜ = 0),
      quantizerRadius g ≤ δ →
      ∀ z₀ : TauCeti.WassersteinSpace 1 X,
        |mdpPolicyValue η (beliefCost c) β
            (quantizedGreedyPolicy η hη_markov hg ν hν_prob (beliefCost c) hβ₀ hβ₁) z₀ -
          mdpOptValueBCF η hη_markov hη_wf (beliefCost c) hc hβ₀ hβ₁ z₀| ≤ ε := by
  intro _ _ _ η hη_markov
  exact quantizedMDP_weakFeller_nearOptimal η hη_markov hη_wf (beliefCost c) hc hβ₀ hβ₁ hε

/-- **Sequential weak Feller asymptotic optimality for quantized belief-MDP Q-learning**
(Theorem part (d), line 855): as the belief quantization radius `L̄(g_n) → 0`, the worst-case
optimality gap converges to `0`. -/
theorem beliefQuantizedMDP_weakFeller_tendsto_zero
    (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O]
    (hη_wf : ∀ u, IsWeakFellerKernel (beliefKernelW1 T O u))
    (c : X → U → ℝ) (hc : ∀ u, Continuous (fun z : TauCeti.WassersteinSpace 1 X ↦ beliefCost c z u))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (S : ℕ → Type) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, DiscreteMeasurableSpace (S n)]
    (g : ∀ n, TauCeti.WassersteinSpace 1 X → S n) (hg : ∀ n, Measurable (g n))
    (ν : ∀ n, S n → U → Measure (TauCeti.WassersteinSpace 1 X))
    (hν_prob : ∀ n s u, IsProbabilityMeasure (ν n s u))
    (hν_supp : ∀ n s u, (ν n s u) ((g n) ⁻¹' {s})ᶜ = 0)
    (hrad : Tendsto (fun n ↦ quantizerRadius (g n)) atTop (𝓝 0)) :
    let _ : Nonempty (TauCeti.WassersteinSpace 1 X) :=
      ⟨probToW1 ⟨Measure.dirac (Classical.arbitrary X), inferInstance⟩⟩
    let _ : BorelSpace (TauCeti.WassersteinSpace 1 X) :=
      TauCeti.WassersteinSpace.borelSpace (by norm_num)
    let _ : CompactSpace (TauCeti.WassersteinSpace 1 X) := compactSpace_wassersteinSpace_one
    let η := beliefKernelW1 T O
    let hη_markov : ∀ u, IsMarkovKernel (η u) := fun u ↦ instIsMarkovKernel_beliefKernelW1 T O u
    Tendsto
      (fun n ↦ ⨆ z₀ : TauCeti.WassersteinSpace 1 X,
        |mdpPolicyValue η (beliefCost c) β
            (quantizedGreedyPolicy η hη_markov (hg n) (ν n) (hν_prob n) (beliefCost c) hβ₀ hβ₁) z₀ -
          mdpOptValueBCF η hη_markov hη_wf (beliefCost c) hc hβ₀ hβ₁ z₀|)
      atTop (𝓝 0) := by
  intro _ _ _ η hη_markov
  exact quantizedMDP_weakFeller_tendsto_zero η hη_markov hη_wf (beliefCost c) hc
    hβ₀ hβ₁ S g hg ν hν_prob hν_supp hrad
end BeliefQuantizationTheorems
end
end Papers.arxiv_2311_00123
