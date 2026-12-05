module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.PointProcess.TimeRescaling.Theorem
public import Papers.arxiv_2301_06726.GeneralSuperposition
public import Papers.arxiv_2301_06726.SingleExponential
public import Papers.arxiv_2301_06726.TimeRescalingAlgorithm
public import TauCeti.Probability.Distributions.InverseGamma.Quantile

import PaperLib.Analysis.Calculus.MonotoneRiemannSum
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.LogarithmicSeries.Transforms
import TauCeti.Probability.Independence.InfinitePi

/-!
# Time-Rescaling Sampling and Inverse-Gamma Quantile Grid

This module formalizes Section 4 ("Numerical verification") of Sakuraba, Kurebayashi, Hisakado,
and Mori (`arXiv:2301.06726`, `20230501.v2.2.tex`), building on the compensator, inter-jump root
equation `\eqref{eq:solve}`, and Algorithm 1 recursion exported by
`Papers.«arxiv-2301.06726».TimeRescalingAlgorithm`. It formalizes the canonical product probability
space `hawkesSamplingMeasure`, almost-sure non-explosion and the
Brown--Barbieri--Ventura--Kass--Frank time-rescaling theorem, the Section 4.d inverse-gamma
midpoint quantile grid, and midpoint-quantile quadrature convergence for the effective relaxation
scale, excess power-law exponent, and memory kernel.

## Main declarations

- **Canonical marked Hawkes sampling measure, non-explosion, time-rescaling theorem, and quantile
  grid**:
  `HawkesNBD.hawkesSamplingMeasure`, `HawkesNBD.isProbabilityMeasure_hawkesSamplingMeasure`,
  `HawkesNBD.ae_algJumpTime_strictMono_and_tendsto_atTop`,
  `HawkesNBD.ae_rescaledInterarrival_algCountingMeasure_eq`,
  `HawkesNBD.map_rescaledInterarrival_hawkesSamplingMeasure`,
  `HawkesNBD.isPoissonRandomMeasure_timeRescaled_hawkesSamplingMeasure`,
  `HawkesNBD.isStochasticIntensity_and_timeRescaled_fixedMarks`,
  `HawkesNBD.algorithm1_step3_literal_counterexample`,
  `HawkesNBD.invGammaQuantileGrid`, `HawkesNBD.invGammaQuantileGrid_pos`,
  `HawkesNBD.strictMono_invGammaQuantileGrid`, `HawkesNBD.uniformBranchingWeights`,
  `HawkesNBD.sum_uniformBranchingWeights`, `HawkesNBD.ae_algJumpTime_invGammaQuantileGrid`.
- **Section 4.d midpoint-quantile quadrature convergence**:
  `HawkesNBD.tendsto_expKernelAlpha_invGammaQuantileGrid`,
  `HawkesNBD.tendsto_expKernelAlpha_invGammaQuantileGrid_eq`,
  `HawkesNBD.tendsto_expKernelExcessExponent_invGammaQuantileGrid`,
  `HawkesNBD.tendsto_contMemoryKernel_invGammaQuantileGrid`,
  `HawkesNBD.section4d_invGamma11_quadrature_witness`.

## Source correspondence

- `20230501.v2.2.tex` (`\label{sec:Numerical}`, lines 757--1006):
  - Algorithm 1 sampling space and time-rescaling theorem: `hawkesSamplingMeasure`,
    `ae_algJumpTime_strictMono_and_tendsto_atTop`, `map_rescaledInterarrival_hawkesSamplingMeasure`,
    `isPoissonRandomMeasure_timeRescaled_hawkesSamplingMeasure`,
    `isStochasticIntensity_and_timeRescaled_fixedMarks`, `algorithm1_step3_literal_counterexample`.
  - `\label{fig:dist_lambda_11}` (Section 4.d inverse-gamma discretization and quadrature
    convergence): `invGammaQuantileGrid`, `invGammaQuantileGrid_pos`,
    `strictMono_invGammaQuantileGrid`, `uniformBranchingWeights`, `sum_uniformBranchingWeights`,
    `ae_algJumpTime_invGammaQuantileGrid`, `tendsto_expKernelAlpha_invGammaQuantileGrid`,
    `tendsto_expKernelAlpha_invGammaQuantileGrid_eq`,
    `tendsto_expKernelExcessExponent_invGammaQuantileGrid`,
    `tendsto_contMemoryKernel_invGammaQuantileGrid`, `section4d_invGamma11_quadrature_witness`.

## Formalization Notes

- Algorithm 1, Step 3 (`20230501.v2.2.tex`, line 800) writes $t_1 \leftarrow \Lambda' / \nu_0$
  without the arrival-rate factor $\ln(\omega + 1)/\omega$ from `\eqref{eq:intensity}` (line 425)
  and `\eqref{eq:solve}` (lines 785--786). Formalized with the exact step $t_1 = \omega \Lambda' /
  (\nu_0 \ln(\omega + 1))$ in `algJumpTime_zero` and `algJumpTime_zero_eq_div_nbdArrivalRate`, and
  disproved for the literal Step 3 formula in `algorithm1_step3_literal_counterexample`; see
  `Papers/arxiv-2301.06726/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2301_06726
namespace HawkesNBD

/-! ### 1. Canonical sampling measure, time-rescaling theorem, quantile grid, and benchmarks -/

section SamplingMeasureAndBenchmarks

/-- Canonical Algorithm 1 product probability measure on `(ℕ → ℝ≥0) × (ℕ → ℕ)`: independent
unit-exponential waiting times `nnrealExpMeasure 1` paired with independent logarithmic-series
marks `nbdMarkPMF ω`. -/
def hawkesSamplingMeasure (ω : ℝ) : Measure ((ℕ → ℝ≥0) × (ℕ → ℕ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).prod
    (Measure.infinitePi fun _ : ℕ ↦ nbdMarkPMF ω)

/-- Definitional unfolding of `HawkesNBD.hawkesSamplingMeasure`. -/
theorem hawkesSamplingMeasure_def (ω : ℝ) :
    hawkesSamplingMeasure ω =
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).prod
        (Measure.infinitePi fun _ : ℕ ↦ nbdMarkPMF ω) := rfl

/-- For `0 < ω`, `hawkesSamplingMeasure ω` is a probability measure on `(ℕ → ℝ≥0) × (ℕ → ℕ)`. -/
theorem isProbabilityMeasure_hawkesSamplingMeasure {ω : ℝ} (hω : 0 < ω) :
    IsProbabilityMeasure (hawkesSamplingMeasure ω) := by
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have := isProbabilityMeasure_nbdMarkPMF hω
  rw [hawkesSamplingMeasure_def]
  infer_instance

private lemma memLp_two_map_cast_nbdMarkPMF {ω : ℝ} (hω : 0 < ω) :
    MemLp id 2 ((nbdMarkPMF ω).map (Nat.cast : ℕ → ℝ)) := by
  have hq0 : 0 < ω / (ω + 1) := div_pos hω (by linarith)
  have hq1 : ω / (ω + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [nbdMarkPMF_def]
  refine memLp_of_mem_interior_integrableExpSet ?_ 2
  rw [integrableExpSet_id_map_cast_logarithmicSeriesMeasure hq0 hq1, interior_Iio]
  exact neg_pos.mpr (Real.log_neg hq0 hq1)

private lemma integrable_natCast_nbdMarkPMF_aux {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun m : ℕ ↦ (m : ℝ)) (nbdMarkPMF ω) := by
  have := isProbabilityMeasure_nbdMarkPMF hω
  have hmem := (memLp_two_map_cast_nbdMarkPMF hω).integrable one_le_two
  exact ((MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff).mp hmem

private lemma ae_linear_bound_marks_infinitePi {ω : ℝ} (hω : 0 < ω) :
    ∀ᵐ mSeq ∂(Measure.infinitePi fun _ : ℕ ↦ nbdMarkPMF ω),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∑ r ∈ Finset.range n, (mSeq r : ℝ) ≤ C * n := by
  let P_mark := Measure.infinitePi fun _ : ℕ ↦ nbdMarkPMF ω
  have := isProbabilityMeasure_nbdMarkPMF hω
  let X : ℕ → (ℕ → ℕ) → ℝ := fun r mSeq ↦ (mSeq r : ℝ)
  have hint0 : Integrable (X 0) P_mark := by
    have hi := integrable_natCast_nbdMarkPMF_aux hω
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ nbdMarkPMF ω) 0] at hi
    exact (integrable_map_measure hi.1 (measurable_pi_apply 0).aemeasurable).mp hi
  have hindep : Pairwise ((· ⟂ᵢ[P_mark] ·) on X) := fun _ _ hij ↦
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ nbdMarkPMF ω)).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ measurable_from_top)).indepFun hij
  have hident : ∀ r : ℕ, IdentDistrib (X r) (X 0) P_mark P_mark := fun r ↦
    (Measure.identDistrib_eval_infinitePi (nbdMarkPMF ω) r 0).comp measurable_from_top
  filter_upwards [ProbabilityTheory.strong_law_ae_real X hint0 hindep hident] with mSeq hlim
  obtain ⟨C, hC_pos, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_pos_norm_le
  refine ⟨C, hC_pos.le, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    exact (div_le_iff₀ hn_pos).mp ((le_abs_self _).trans
      (by simpa [X, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos] using hC _ ⟨n, rfl⟩))

private lemma measurableSet_tendsto_atTop {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x : α | Tendsto (fun n ↦ f n x) atTop atTop} := by
  have heq : {x : α | Tendsto (fun n ↦ f n x) atTop atTop} =
      ⋂ N : ℕ, ⋃ m : ℕ, ⋂ k : ℕ, {x | m ≤ k → (N : ℝ) ≤ f k x} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact ⟨fun h N ↦ eventually_atTop.mp (tendsto_atTop.mp h (N : ℝ)),
      fun h ↦ tendsto_atTop_atTop.mpr fun b ↦
        let ⟨N, hN⟩ := exists_nat_ge b; let ⟨m, hm⟩ := h N; ⟨m, fun k hk ↦ hN.trans (hm k hk)⟩⟩
  rw [heq]
  refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun k ↦ ?_
  by_cases hmk : m ≤ k
  · simpa [hmk] using measurableSet_le measurable_const (hf k)
  · simp [hmk]

private lemma ae_nonexplosive_hawkesSamplingMeasure {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k) :
    ∀ᵐ p ∂hawkesSamplingMeasure ω,
      p.1 ∈ nonexplosivePosSeq (hawkesFixedMarkKernel ν₀ ω nVec τVec p.2) := by
  let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  let P_mark := Measure.infinitePi fun _ : ℕ ↦ nbdMarkPMF ω
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have := isProbabilityMeasure_nbdMarkPMF hω
  let S : Set ((ℕ → ℝ≥0) × (ℕ → ℕ)) :=
    {p | (∀ i, 0 < p.1 i) ∧ Tendsto (algJumpTime ν₀ ω nVec τVec p) atTop atTop}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : (ℕ → ℝ≥0) × (ℕ → ℕ) | ∀ i : ℕ, 0 < p.1 i} := by
      simpa [Set.ofPred_forall] using MeasurableSet.iInter fun i ↦
        measurableSet_lt measurable_const ((measurable_pi_apply i).comp
          (measurable_fst : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → ℕ) ↦ p.1))
    exact h1.inter (measurableSet_tendsto_atTop (measurable_algJumpTime ν₀ ω nVec τVec))
  have hswap : ∀ᵐ q ∂(P_mark.prod P_exp), q.swap ∈ S := by
    rw [Measure.ae_prod_iff_ae_ae (measurable_swap hS_meas)]
    filter_upwards [ae_linear_bound_marks_infinitePi hω] with mSeq ⟨C, hC, hm_bd⟩
    have hae_e := ae_mem_nonexplosivePosSeq
      (measurable_hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq)
      (fun n u v _ ↦ hawkesFixedMarkKernel_pos hν₀ hω hn hτ mSeq n u v)
      (fun n v T hT ↦ integrableOn_hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n v hT)
      (fun n v a ha ↦ tendsto_integral_hawkesFixedMarkKernel_atTop hν₀ hω hn hτ mSeq n v ha)
      (hawkesFixedMarkKernel_linear_growth hν₀ hω hn hτ hC hm_bd)
    filter_upwards [hae_e] with e he
    exact ⟨he.1, he.2.congr fun i ↦ (algJumpTime_eq_invRescaleTime hν₀ hω hn hτ (e, mSeq) i).symm⟩
  have hprod : ∀ᵐ p ∂hawkesSamplingMeasure ω, p ∈ S := by
    rw [hawkesSamplingMeasure_def, ← Measure.prod_swap (μ := P_mark) (ν := P_exp)]
    exact (ae_map_iff measurable_swap.aemeasurable hS_meas).mpr hswap
  filter_upwards [hprod] with p hp
  exact ⟨hp.1, hp.2.congr (algJumpTime_eq_invRescaleTime hν₀ hω hn hτ p)⟩

/-- **Almost-sure strict monotonicity and non-explosion of Algorithm 1**: for every `0 < ν₀`,
`0 < ω`, `0 ≤ nVec k`, and `0 < τVec k` (including subcritical, critical, and supercritical
branching ratios), `algJumpTime` is strictly positive, strictly increasing, and diverges to `+∞`
almost surely under `hawkesSamplingMeasure ω`. -/
theorem ae_algJumpTime_strictMono_and_tendsto_atTop {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) :
    ∀ᵐ p ∂hawkesSamplingMeasure ω,
      0 < algJumpTime ν₀ ω nVec τVec p 0 ∧
      StrictMono (algJumpTime ν₀ ω nVec τVec p) ∧
      Tendsto (algJumpTime ν₀ ω nVec τVec p) atTop atTop := by
  filter_upwards [ae_nonexplosive_hawkesSamplingMeasure hν₀ hω hn hτ] with p hp
  obtain ⟨h0, hmono⟩ := strictMono_algJumpTime_of_pos hν₀ hω hn hτ hp.1
  exact ⟨h0, hmono, hp.2.congr fun i ↦ (algJumpTime_eq_invRescaleTime hν₀ hω hn hτ p i).symm⟩

private lemma rescaledInterarrival_algCountingMeasure_of_nonexplosive {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) {p : (ℕ → ℝ≥0) × (ℕ → ℕ)}
    (hp : p.1 ∈ nonexplosivePosSeq (hawkesFixedMarkKernel ν₀ ω nVec τVec p.2)) (i : ℕ) :
    rescaledInterarrival (algCountingMeasure ν₀ ω nVec τVec p)
        (markedArrivalRatePath ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec p) p.2) i = p.1 i := by
  let Λ := hawkesFixedMarkKernel ν₀ ω nVec τVec p.2
  have hΛ_pos := fun n u v (_ : 0 ≤ u) ↦ hawkesFixedMarkKernel_pos hν₀ hω hn hτ p.2 n u v
  have hΛ_loc := fun n v T (hT : 0 ≤ T) ↦
    integrableOn_hawkesFixedMarkKernel ν₀ ω nVec τVec p.2 n v hT
  have hΛ_div := fun n v a (ha : 0 ≤ a) ↦
    tendsto_integral_hawkesFixedMarkKernel_atTop hν₀ hω hn hτ p.2 n v ha
  have hfin := invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div p.1
  have hjump := (invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div hp).2.2.2
  rw [algCountingMeasure_eq_invRescaleMeasure hν₀ hω hn hτ p]
  cases i with
  | zero =>
    rw [rescaledInterarrival_zero, hjump 0, ite_eq_right (hfin 0),
      ← algJumpTime_eq_invRescaleTime hν₀ hω hn hτ p 0,
      integral_markedArrivalRatePath_algJumpTime_zero hν₀ hω hn hτ hp.1, Real.toNNReal_coe]
  | succ m =>
    rw [rescaledInterarrival_succ, hjump m, hjump (m + 1), ite_eq_right (hfin (m + 1)),
      ← algJumpTime_eq_invRescaleTime hν₀ hω hn hτ p m,
      ← algJumpTime_eq_invRescaleTime hν₀ hω hn hτ p (m + 1),
      integral_markedArrivalRatePath_algJumpTime_succ hν₀ hω hn hτ hp.1 m, Real.toNNReal_coe]

/-- Almost surely under `hawkesSamplingMeasure ω`, the time-rescaled inter-arrival sequence
`rescaledInterarrival` of `algCountingMeasure` with respect to `markedArrivalRatePath` recovers the
original unit-exponential sequence `p.1`. -/
theorem ae_rescaledInterarrival_algCountingMeasure_eq {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) :
    ∀ᵐ p ∂hawkesSamplingMeasure ω,
      (fun i ↦ rescaledInterarrival (algCountingMeasure ν₀ ω nVec τVec p)
        (markedArrivalRatePath ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec p) p.2) i) = p.1 := by
  filter_upwards [ae_nonexplosive_hawkesSamplingMeasure hν₀ hω hn hτ] with p hp
  ext i
  exact congrArg NNReal.toReal
    (rescaledInterarrival_algCountingMeasure_of_nonexplosive hν₀ hω hn hτ hp i)

/-- **Joint Time-Rescaling Theorem (sequence law)** under `hawkesSamplingMeasure ω`: the rescaled
inter-arrival sequence of the sampled marked Hawkes process has the exact i.i.d. unit-exponential
product distribution `Measure.infinitePi (fun _ ↦ nnrealExpMeasure 1)`. -/
theorem map_rescaledInterarrival_hawkesSamplingMeasure {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) :
    (hawkesSamplingMeasure ω).map
        (fun p i ↦ rescaledInterarrival (algCountingMeasure ν₀ ω nVec τVec p)
          (markedArrivalRatePath ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec p) p.2) i) =
      Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1 := by
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have := isProbabilityMeasure_nbdMarkPMF hω
  rw [Measure.map_congr (ae_rescaledInterarrival_algCountingMeasure_eq hν₀ hω hn hτ),
    hawkesSamplingMeasure_def]
  exact MeasureTheory.measurePreserving_fst.map_eq

private lemma measurable_uncurry_algArrivalRate {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) :
    Measurable (uncurry fun u (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) ↦
      markedArrivalRatePath ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec p) p.2 u) := by
  change Measurable fun q : ℝ × ((ℕ → ℝ≥0) × (ℕ → ℕ)) ↦
    markedArrivalRatePath ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec q.2) q.2.2 q.1
  simp_rw [markedArrivalRatePath_def, nbdArrivalRate_def, markedIntensityPath_def,
    markedExcessPath_def]
  refine (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)).const_mul _
  refine Measurable.tsum (L := SummationFilter.unconditional ℕ) fun i ↦ ?_
  have ht : Measurable (fun q : ℝ × ((ℕ → ℝ≥0) × (ℕ → ℕ)) ↦
      algJumpTime ν₀ ω nVec τVec q.2 i) :=
    (measurable_algJumpTime ν₀ ω nVec τVec i).comp measurable_snd
  have hm : Measurable (fun q : ℝ × ((ℕ → ℝ≥0) × (ℕ → ℕ)) ↦ (q.2.2 i : ℝ)) :=
    measurable_from_top.comp (((measurable_pi_apply i).comp measurable_snd).comp measurable_snd)
  exact ((((((measurable_fst.sub ht).neg.div_const (τVec k)).exp).const_mul
    (nVec k / τVec k)).mul hm).ite (measurableSet_le ht measurable_fst) measurable_const)

/-- **Joint Time-Rescaling Theorem (unit-rate Poisson random measure)** under
`hawkesSamplingMeasure ω`: the renewal arrival measure of the rescaled inter-arrival times is a
unit-rate Poisson random measure on `[0, ∞)` with Lebesgue intensity `nnvolume`. -/
theorem isPoissonRandomMeasure_timeRescaled_hawkesSamplingMeasure {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) :
    IsPoissonRandomMeasure (hawkesSamplingMeasure ω)
      (fun p ↦ renewalArrivalMeasure
        (fun i p' ↦ rescaledInterarrival (algCountingMeasure ν₀ ω nVec τVec p')
          (markedArrivalRatePath ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec p') p'.2) i) p)
      TauCeti.nnvolume := by
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have := isProbabilityMeasure_hawkesSamplingMeasure hω
  let Z : ℕ → ((ℕ → ℝ≥0) × (ℕ → ℕ)) → ℝ≥0 := fun i p ↦
    rescaledInterarrival (algCountingMeasure ν₀ ω nVec τVec p)
      (markedArrivalRatePath ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec p) p.2) i
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    measurable_rescaledInterarrival_of_measurable
      (measurable_algCountingMeasure ν₀ ω nVec τVec)
      (measurable_uncurry_algArrivalRate ν₀ ω nVec τVec) i
  have hmap := map_rescaledInterarrival_hawkesSamplingMeasure hν₀ hω hn hτ
  have hZ_law : ∀ i, HasLaw (Z i) (nnrealExpMeasure 1) (hawkesSamplingMeasure ω) := fun i ↦ by
    refine ⟨(hZ_meas i).aemeasurable, ?_⟩
    rw [show Z i = (fun w : ℕ → ℝ≥0 ↦ w i) ∘ (fun p j ↦ Z j p) from rfl,
      ← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hZ_meas),
      hmap, Measure.infinitePi_map_eval]
  have hZ_real_law : ∀ i, HasLaw (fun p ↦ (Z i p : ℝ)) (expMeasure 1)
      (hawkesSamplingMeasure ω) := fun i ↦ by
    have hm := (hasLaw_map (P := nnrealExpMeasure 1) (X := NNReal.toReal)
      measurable_coe_nnreal_real.aemeasurable).fun_comp (hZ_law i)
    rwa [map_nnrealExpMeasure_toReal] at hm
  have hZ_indep : ProbabilityTheory.iIndepFun Z (hawkesSamplingMeasure ω) := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hZ_meas, hmap]
    exact congrArg Measure.infinitePi (funext fun i ↦ (hZ_law i).map_eq.symm)
  simpa only [ENNReal.ofReal_one, one_smul] using
    isPoissonRandomMeasure_renewalArrivalMeasure zero_lt_one hZ_meas hZ_indep hZ_real_law

/-- **Direct Brown--Barbieri--Ventura--Kass--Frank stochastic-intensity & time-rescaling bridge**
on the canonical non-explosive space conditioned on any linearly bounded mark sequence `mSeq`:
`algCountingMeasure` has stochastic intensity `invRescaleIntensity` with respect to its natural
restriction filtration and transforms into a unit-rate Poisson random measure via
`ProbabilityTheory.isPoissonRandomMeasure_timeRescaled`. -/
theorem isStochasticIntensity_and_timeRescaled_fixedMarks {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) {mSeq : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hm_bd : ∀ n : ℕ, ∑ r ∈ Finset.range n, (mSeq r : ℝ) ≤ C * n) :
    let Λ := hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq
    let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
    let P_can : Measure ↥(nonexplosivePosSeq Λ) := P_exp.comap Subtype.val
    let M_can : ↥(nonexplosivePosSeq Λ) → Measure ℝ :=
      fun y ↦ algCountingMeasure ν₀ ω nVec τVec (y.1, mSeq)
    IsProbabilityMeasure P_can ∧
      IsStochasticIntensity (poissonRestrictionFiltration M_can) P_can
        (fun t y ↦ (M_can y).real (Ioc 0 t)) (fun t y ↦ invRescaleIntensity Λ t y.1) ∧
      IsPoissonRandomMeasure P_can
        (fun y ↦ renewalArrivalMeasure
          (fun i y' ↦ rescaledInterarrival (M_can y')
            (fun u ↦ invRescaleIntensity Λ u y'.1) i) y)
        TauCeti.nnvolume := by
  intro Λ P_exp P_can M_can
  have hΛ_meas := measurable_hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq
  have hΛ_pos := fun n u v (_ : 0 ≤ u) ↦ hawkesFixedMarkKernel_pos hν₀ hω hn hτ mSeq n u v
  have hΛ_loc := fun n v T (hT : 0 ≤ T) ↦
    integrableOn_hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq n v hT
  have hΛ_div := fun n v a (ha : 0 ≤ a) ↦
    tendsto_integral_hawkesFixedMarkKernel_atTop hν₀ hω hn hτ mSeq n v ha
  have hΛ_lin := hawkesFixedMarkKernel_linear_growth hν₀ hω hn hτ hC hm_bd
  have hM_eq : M_can = fun y : ↥(nonexplosivePosSeq Λ) ↦ invRescaleMeasure Λ y.1 :=
    funext fun y ↦ algCountingMeasure_eq_invRescaleMeasure hν₀ hω hn hτ (y.1, mSeq)
  obtain ⟨_, _, hProb, _⟩ :=
    nonexplosivePosSeq_prob_data hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
  have := hProb
  have hint := isStochasticIntensity_invRescale hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
  have hM_meas : Measurable (fun y : ↥(nonexplosivePosSeq Λ) ↦ invRescaleMeasure Λ y.1) :=
    (measurable_invRescaleMeasure hΛ_meas hΛ_pos hΛ_loc hΛ_div).comp measurable_subtype_coe
  have hord : IsOrderlyCountingMeasure (fun y : ↥(nonexplosivePosSeq Λ) ↦ invRescaleMeasure Λ y.1)
      P_can := Eventually.of_forall fun y ↦ by
    obtain ⟨h1, h2, h3, _⟩ := invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div y.2
    exact ⟨h1, h2, h3⟩
  have hagree : ∀ n : ℕ, ∀ᵐ y ∂P_can, ∀ a b, 0 ≤ a → a ≤ b →
      (invRescaleMeasure Λ y.1).real (Ioc 0 a) = n →
      (invRescaleMeasure Λ y.1).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, invRescaleIntensity Λ u y.1 =
        ∫ u in Ioc a b, Λ n u (fun j ↦ countingJumpTime (invRescaleMeasure Λ y.1) j) :=
    fun n ↦ Eventually.of_forall fun y a b ha hab hca hcb ↦ by
      obtain ⟨_, _, hfin, _⟩ := invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div y.2
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hu_cnt : (invRescaleMeasure Λ y.1).real (Ioc 0 u) = n := le_antisymm
        (hcb ▸ measureReal_mono (Ioc_subset_Ioc_right hu.2) (hfin b (ha.trans hab)).ne)
        (hca ▸ measureReal_mono (Ioc_subset_Ioc_right hu.1.le) (hfin u (ha.trans hu.1.le)).ne)
      rw [invRescaleIntensity_def, hu_cnt, Nat.floor_natCast]
  have hlam_meas : Measurable
      (uncurry fun u (y : ↥(nonexplosivePosSeq Λ)) ↦ invRescaleIntensity Λ u y.1) := by
    change Measurable fun q : ℝ × ↥(nonexplosivePosSeq Λ) ↦ invRescaleIntensity Λ q.1 q.2.1
    simp_rw [invRescaleIntensity_def]
    have hcnt : Measurable (fun q : ℝ × ↥(nonexplosivePosSeq Λ) ↦
        ⌊(invRescaleMeasure Λ q.2.1).real (Ioc 0 q.1)⌋₊) := by
      let cnt_part (N : ℕ) (q : ℝ × ↥(nonexplosivePosSeq Λ)) : ℝ :=
        if 0 < q.1 then ∑ k ∈ Finset.range N,
          if (invRescaleTime Λ q.2.1 k).toReal ≤ q.1 then 1 else 0 else 0
      have hpart_meas (N : ℕ) : Measurable (cnt_part N) :=
        (Finset.measurable_sum _ fun k _ ↦ measurable_const.ite
          (measurableSet_le (((measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div k).comp
            (measurable_subtype_coe.comp measurable_snd)).ennreal_toReal) measurable_fst)
          measurable_const).ite (measurableSet_lt measurable_const measurable_fst) measurable_const
      have htend : ∀ q : ℝ × ↥(nonexplosivePosSeq Λ),
          Tendsto (fun N ↦ cnt_part N q) atTop
            (𝓝 ((invRescaleMeasure Λ q.2.1).real (Ioc 0 q.1))) := fun ⟨u, y⟩ ↦ by
        rcases le_or_gt u 0 with hu | hu
        · simp [cnt_part, hu.not_gt]
        · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (y.2.2.eventually_gt_atTop u)
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
          dsimp only [cnt_part]; rw [ite_eq_left hu]
          have hfin := invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div y.1
          rw [measureReal_def, invRescaleMeasure_Ioc_eq_tsum hΛ_pos hΛ_loc hΛ_div y.2.1 hu.le,
            tsum_eq_sum (s := Finset.range N) fun k hk ↦ ?_,
            ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hiff : (invRescaleTime Λ y.1 k).toReal ≤ u ↔
                invRescaleTime Λ y.1 k ≤ ENNReal.ofReal u := by
              rw [← ENNReal.ofReal_le_ofReal_iff hu.le, ENNReal.ofReal_toReal (hfin k)]
            dsimp only [Λ] at hiff ⊢
            by_cases hle : invRescaleTime (hawkesFixedMarkKernel ν₀ ω nVec τVec mSeq) y.1 k ≤
                ENNReal.ofReal u <;> simp [hiff, hle]
          · have hgt := hN₀ k (hN.trans (not_lt.mp (Finset.mem_range.not.mp hk)))
            have hnot : ¬ (invRescaleTime Λ y.1 k ≤ ENNReal.ofReal u) := fun hle ↦
              hgt.not_ge (by simpa [ENNReal.toReal_ofReal hu.le] using
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hle)
            dsimp only [Λ] at hnot; simp [hnot]
      exact Nat.measurable_floor.comp
        (measurable_of_tendsto_metrizable' atTop hpart_meas (tendsto_pi_nhds.mpr htend))
    let s_part (N : ℕ) (q : ℝ × ↥(nonexplosivePosSeq Λ)) : ℝ :=
      ∑ n ∈ Finset.range N, if ⌊(invRescaleMeasure Λ q.2.1).real (Ioc 0 q.1)⌋₊ = n then
        Λ n q.1 (fun j ↦ countingJumpTime (invRescaleMeasure Λ q.2.1) j.1)
      else 0
    have hs_meas (N : ℕ) : Measurable (s_part N) :=
      Finset.measurable_sum _ fun n _ ↦
        ((hΛ_meas n).comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦
          (measurable_countingJumpTime j.1).comp (hM_meas.comp measurable_snd)))).ite
          (measurableSet_eq_fun hcnt measurable_const) measurable_const
    have hs_tend : ∀ q : ℝ × ↥(nonexplosivePosSeq Λ),
        Tendsto (fun N ↦ s_part N q) atTop
          (𝓝 (Λ ⌊(invRescaleMeasure Λ q.2.1).real (Ioc 0 q.1)⌋₊ q.1
            (fun j ↦ countingJumpTime (invRescaleMeasure Λ q.2.1) j.1))) := fun q ↦ by
      refine tendsto_atTop_of_eventually_const
        (i₀ := ⌊(invRescaleMeasure Λ q.2.1).real (Ioc 0 q.1)⌋₊ + 1) fun N hN ↦ ?_
      dsimp only [s_part]
      rw [Finset.sum_eq_single ⌊(invRescaleMeasure Λ q.2.1).real (Ioc 0 q.1)⌋₊
        (fun _ _ hb ↦ ite_eq_right hb.symm) (fun hnot ↦ (hnot (Finset.mem_range.mpr hN)).elim),
        ite_eq_left rfl]
    exact measurable_of_tendsto_metrizable' atTop hs_meas (tendsto_pi_nhds.mpr hs_tend)
  have hprm := isPoissonRandomMeasure_timeRescaled hord
    (fun s _ ↦ adapted_Ioc_poissonRestrictionFiltration hM_meas s)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl) hint hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
    hagree hlam_meas
  rw [hM_eq]; exact ⟨hProb, hint, hprm⟩

/-- **Source discrepancy counterexample (Algorithm 1, Step 3, `20230501.v2.2.tex`, line 800)**:
setting `t_1 = Λ' / ν₀` literally omits the factor `log (ω + 1) / ω` from `\eqref{eq:intensity}`,
so for every `ν₀ > 0`, `ω > 0`, and `Λ' > 0`, the pre-jump compensator integral equals
`(log (ω + 1) / ω) * Λ' < Λ'`, and under `hawkesSamplingMeasure ω` the resulting first rescaled
waiting time has mean `log (ω + 1) / ω < 1` and pushforward unequal to `nnrealExpMeasure 1`. -/
theorem algorithm1_step3_literal_counterexample {K : ℕ} {ν₀ ω : ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω)
    (nVec τVec : Fin K → ℝ) (m : ℕ → ℕ) :
    (∀ {Λ' : ℝ}, 0 < Λ' → ∀ {t : ℕ → ℝ}, Monotone t → t 0 = Λ' / ν₀ →
      (∫ u in Ioc 0 (Λ' / ν₀), markedArrivalRatePath ν₀ ω nVec τVec t m u) =
        (Real.log (ω + 1) / ω) * Λ' ∧
      (∫ u in Ioc 0 (Λ' / ν₀), markedArrivalRatePath ν₀ ω nVec τVec t m u) < Λ') ∧
    (let litFirst (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) : ℝ :=
        ∫ u in Ioc 0 ((p.1 0 : ℝ) / ν₀),
          markedArrivalRatePath ν₀ ω nVec τVec (fun i ↦ (p.1 0 : ℝ) / ν₀ + i) p.2 u;
      (∫ p, litFirst p ∂hawkesSamplingMeasure ω) = Real.log (ω + 1) / ω ∧
        Real.log (ω + 1) / ω < 1 ∧
        (∫ x : ℝ≥0, (x : ℝ) ∂nnrealExpMeasure 1) = 1 ∧
        (hawkesSamplingMeasure ω).map (fun p ↦ (litFirst p).toNNReal) ≠ nnrealExpMeasure 1) := by
  have hlog_pos : 0 < Real.log (ω + 1) := Real.log_pos (by linarith)
  have hrat_lt : Real.log (ω + 1) / ω < 1 := (div_lt_one hω).mpr
    ((Real.log_lt_iff_lt_exp (by linarith)).mpr (by linarith [Real.add_one_lt_exp hω.ne']))
  have hrat_pos : 0 < Real.log (ω + 1) / ω := div_pos hlog_pos hω
  refine ⟨fun {Λ'} hΛ' {t} ht_mono ht0 ↦ ?_, ?_⟩
  · have h_eq : (∫ u in Ioc 0 (Λ' / ν₀), markedArrivalRatePath ν₀ ω nVec τVec t m u) =
        (Real.log (ω + 1) / ω) * Λ' := by
      rw [integral_Ioc_markedArrivalRatePath_before_first ν₀ ω nVec τVec ht_mono m
        (div_nonneg hΛ'.le hν₀.le) ht0.symm.le]; field_simp [hν₀.ne']
    exact ⟨h_eq, h_eq ▸ mul_lt_of_lt_one_left hΛ' hrat_lt⟩
  · intro litFirst
    have _ := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
    have _ := isProbabilityMeasure_nbdMarkPMF hω
    have hlit_eq (p : (ℕ → ℝ≥0) × (ℕ → ℕ)) : litFirst p = (Real.log (ω + 1) / ω) * (p.1 0 : ℝ) := by
      have hm : Monotone (fun i : ℕ ↦ (p.1 0 : ℝ) / ν₀ + i) := fun _ _ hij ↦ by dsimp; gcongr
      dsimp only [litFirst]
      rw [integral_Ioc_markedArrivalRatePath_before_first ν₀ ω nVec τVec hm p.2
        (div_nonneg (p.1 0).coe_nonneg hν₀.le) (by simp)]; field_simp [hν₀.ne']
    have hlaw0 : HasLaw (fun p : (ℕ → ℝ≥0) × (ℕ → ℕ) ↦ (p.1 0 : ℝ)) (expMeasure 1)
        (hawkesSamplingMeasure ω) :=
      (hasLaw_coe_eval_expMeasure_one 0).comp ⟨measurable_fst.aemeasurable, by
        rw [hawkesSamplingMeasure_def]; exact MeasureTheory.measurePreserving_fst.map_eq⟩
    have hint_coord0 : ∫ p : (ℕ → ℝ≥0) × (ℕ → ℕ), (p.1 0 : ℝ) ∂hawkesSamplingMeasure ω = 1 := by
      simpa [integral_id_expMeasure zero_lt_one] using
        hlaw0.integral_comp (f := id) measurable_id.aestronglyMeasurable
    have hint_exp1 : ∫ x : ℝ≥0, (x : ℝ) ∂nnrealExpMeasure 1 = 1 := by
      simpa [map_nnrealExpMeasure_toReal, integral_id_expMeasure zero_lt_one] using
        (integral_map (μ := nnrealExpMeasure 1) (φ := NNReal.toReal) (f := id)
          measurable_coe_nnreal_real.aemeasurable measurable_id.aestronglyMeasurable).symm
    have hint_lit : (∫ p, litFirst p ∂hawkesSamplingMeasure ω) = Real.log (ω + 1) / ω := by
      simp_rw [hlit_eq, integral_const_mul, hint_coord0, mul_one]
    refine ⟨hint_lit, hrat_lt, hint_exp1, fun hmap_eq ↦ ?_⟩
    have hmeas : Measurable (fun p ↦ (litFirst p).toNNReal) := by
      simp_rw [hlit_eq]
      exact (measurable_const.mul (measurable_coe_nnreal_real.comp
        ((measurable_pi_apply 0).comp measurable_fst))).real_toNNReal
    have heq_int := congrArg (fun μ : Measure ℝ≥0 ↦ ∫ x : ℝ≥0, (x : ℝ) ∂μ) hmap_eq
    rw [integral_map hmeas.aemeasurable measurable_coe_nnreal_real.aestronglyMeasurable,
      hint_exp1, show (fun p ↦ ((litFirst p).toNNReal : ℝ)) =
        fun p ↦ (Real.log (ω + 1) / ω) * (p.1 0 : ℝ) from funext fun p ↦ by
          rw [hlit_eq, Real.coe_toNNReal _ (mul_nonneg hrat_pos.le (p.1 0).coe_nonneg)],
      integral_const_mul, hint_coord0, mul_one] at heq_int
    linarith

/-- Midpoint quantile grid `\tau_k = F_{\mathrm{InvGamma}(\gamma, 1)}^{-1}((k + 1/2) / K)` for
discretizing the power-law memory kernel (`20230501.v2.2.tex`, Section 4.d, lines 968--971). -/
def invGammaQuantileGrid (γ : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  (inverseGammaMeasure γ 1).quantile (((k.1 : ℝ) + 1 / 2) / (K : ℝ))

/-- Definitional unfolding of `HawkesNBD.invGammaQuantileGrid`. -/
theorem invGammaQuantileGrid_def (γ : ℝ) (K : ℕ) (k : Fin K) :
    invGammaQuantileGrid γ K k =
      (inverseGammaMeasure γ 1).quantile (((k.1 : ℝ) + 1 / 2) / (K : ℝ)) := rfl

private lemma midpoint_mem_Ioo {K : ℕ} (k : Fin K) :
    ((k.1 : ℝ) + 1 / 2) / (K : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos k).ne')
  have hk_lt : (k.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  exact ⟨div_pos (by positivity) hK, (div_lt_one hK).mpr (by linarith)⟩

/-- Strict positivity of every quantile grid point `invGammaQuantileGrid γ K k` for `0 < γ`. -/
theorem invGammaQuantileGrid_pos {γ : ℝ} (hγ : 0 < γ) {K : ℕ} (k : Fin K) :
    0 < invGammaQuantileGrid γ K k := by
  have hu := midpoint_mem_Ioo k
  rw [invGammaQuantileGrid_def, quantile_inverseGammaMeasure one_pos]
  exact div_pos one_pos
    (TauCeti.inverseRegularizedGamma_pos hγ ⟨by linarith [hu.2], by linarith [hu.1]⟩)

/-- Strict monotonicity of `invGammaQuantileGrid γ K` across `k : Fin K` for `0 < γ`. -/
theorem strictMono_invGammaQuantileGrid {γ : ℝ} (hγ : 0 < γ) {K : ℕ} :
    StrictMono (invGammaQuantileGrid γ K) := fun i j hij ↦ by
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hi := midpoint_mem_Ioo i; have hj := midpoint_mem_Ioo j
  have hci : 1 - ((i.1 : ℝ) + 1 / 2) / (K : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hi.2], by linarith [hi.1]⟩
  have hcj : 1 - ((j.1 : ℝ) + 1 / 2) / (K : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hj.2], by linarith [hj.1]⟩
  have hij_cast : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  have hinv_lt := TauCeti.strictMonoOn_inverseRegularizedGamma hγ hcj hci (by
    linarith [div_lt_div_of_pos_right (by linarith : (i.1 : ℝ) + 1 / 2 < (j.1 : ℝ) + 1 / 2) hK])
  rw [invGammaQuantileGrid_def, invGammaQuantileGrid_def,
    quantile_inverseGammaMeasure one_pos, quantile_inverseGammaMeasure one_pos]
  exact div_lt_div_of_pos_left one_pos (TauCeti.inverseRegularizedGamma_pos hγ hcj) hinv_lt

/-- Uniform branching-weight vector `n_k = n / K` used in Section 4.d (`K = 100`, line 971). -/
def uniformBranchingWeights (n : ℝ) (K : ℕ) (_ : Fin K) : ℝ := n / (K : ℝ)

/-- Definitional unfolding of `HawkesNBD.uniformBranchingWeights`. -/
theorem uniformBranchingWeights_def (n : ℝ) (K : ℕ) (k : Fin K) :
    uniformBranchingWeights n K k = n / (K : ℝ) := rfl

/-- Total branching ratio `∑ k : Fin K, uniformBranchingWeights n K k = n` for `0 < K`. -/
@[simp, grind =]
theorem sum_uniformBranchingWeights (n : ℝ) {K : ℕ} (hK : 0 < K) :
    ∑ k : Fin K, uniformBranchingWeights n K k = n := by
  simp only [uniformBranchingWeights_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hK.ne']

/-- Concrete instantiation of Algorithm 1 on the Section 4.d `K = 100`, `γ = 11` inverse-gamma
quantile grid: for every `0 < ν₀`, `0 < ω`, and `0 ≤ n`, `algJumpTime` is almost surely strictly
increasing and non-explosive, and its time-rescaled arrivals form a unit-rate Poisson random
measure. -/
theorem ae_algJumpTime_invGammaQuantileGrid {ν₀ ω n : ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω)
    (hn : 0 ≤ n) :
    let nVec := uniformBranchingWeights n 100
    let τVec := invGammaQuantileGrid 11 100
    ∑ k : Fin 100, nVec k = n ∧
      (∀ᵐ p ∂hawkesSamplingMeasure ω,
        0 < algJumpTime ν₀ ω nVec τVec p 0 ∧
        StrictMono (algJumpTime ν₀ ω nVec τVec p) ∧
        Tendsto (algJumpTime ν₀ ω nVec τVec p) atTop atTop) ∧
      IsPoissonRandomMeasure (hawkesSamplingMeasure ω)
        (fun p ↦ renewalArrivalMeasure
          (fun i p' ↦ rescaledInterarrival (algCountingMeasure ν₀ ω nVec τVec p')
            (markedArrivalRatePath ν₀ ω nVec τVec (algJumpTime ν₀ ω nVec τVec p') p'.2) i) p)
        TauCeti.nnvolume := by
  intro nVec τVec
  have hn_nn : ∀ k : Fin 100, 0 ≤ nVec k := fun _ ↦ div_nonneg hn (by norm_num)
  have hτ_pos : ∀ k : Fin 100, 0 < τVec k := invGammaQuantileGrid_pos (by norm_num)
  exact ⟨sum_uniformBranchingWeights n (by norm_num),
    ae_algJumpTime_strictMono_and_tendsto_atTop hν₀ hω hn_nn hτ_pos,
    isPoissonRandomMeasure_timeRescaled_hawkesSamplingMeasure hν₀ hω hn_nn hτ_pos⟩

end SamplingMeasureAndBenchmarks

/-! ### 2. Section 4.d midpoint-quantile quadrature convergence -/

section QuantileQuadratureConvergence

/-- Midpoint-quantile quadrature convergence for the effective relaxation scale
`\alpha = \sum_{k=1}^K (n/K)\tau_k \to n \cdot \alpha(\gamma)` (`\gamma > 1`). -/
theorem tendsto_expKernelAlpha_invGammaQuantileGrid {γ : ℝ} (hγ : 1 < γ) (n : ℝ) :
    Tendsto
      (fun K : ℕ ↦ expKernelAlpha (uniformBranchingWeights n K) (invGammaQuantileGrid γ K))
      atTop (𝓝 (n * powerLawAlpha γ)) := by
  have _ := isProbabilityMeasure_inverseGammaMeasure (by linarith : 0 < γ) one_pos
  have hint : Integrable id (inverseGammaMeasure γ 1) :=
    (TauCeti.Probability.integrable_id_inverseGammaMeasure_iff
      (by linarith : 0 < γ) one_pos).mpr hγ
  have hlim := (MeasureTheory.tendsto_midpointRiemannSum_quantile
    (inverseGammaMeasure γ 1) hint).const_mul n
  rw [← powerLawAlpha_def] at hlim
  refine hlim.congr fun K ↦ ?_
  simp only [expKernelAlpha_def, uniformBranchingWeights_def, invGammaQuantileGrid_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact midpoint-quantile quadrature limit for `expKernelAlpha` (`\gamma > 1`):
`\sum_{k=1}^K (n/K)\tau_k \to \frac{n}{\gamma - 1}`. -/
theorem tendsto_expKernelAlpha_invGammaQuantileGrid_eq {γ : ℝ} (hγ : 1 < γ) (n : ℝ) :
    Tendsto
      (fun K : ℕ ↦ expKernelAlpha (uniformBranchingWeights n K) (invGammaQuantileGrid γ K))
      atTop (𝓝 (n / (γ - 1))) := by
  simpa only [powerLawAlpha_eq hγ, mul_one_div] using
    tendsto_expKernelAlpha_invGammaQuantileGrid hγ n

/-- Midpoint-quantile quadrature convergence for the excess-intensity power-law exponent:
`1 - \frac{2\nu_0 \alpha_K}{\omega + 1} \to 1 - \frac{2\nu_0}{(\omega + 1)(\gamma - 1)}`
for `\gamma > 1` and `\omega \ge 0`. -/
theorem tendsto_expKernelExcessExponent_invGammaQuantileGrid {γ ν₀ ω : ℝ} (hγ : 1 < γ)
    (hω : 0 ≤ ω) :
    Tendsto (fun K : ℕ ↦
        expKernelExcessExponent ν₀
          (expKernelAlpha (uniformBranchingWeights 1 K) (invGammaQuantileGrid γ K)) ω)
      atTop (𝓝 (powerLawExcessExponent ν₀ γ ω)) := by
  have hω1 : ω + 1 ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hα := tendsto_expKernelAlpha_invGammaQuantileGrid_eq hγ 1
  have hlim : Tendsto (fun K : ℕ ↦
      1 - 2 * ν₀ * expKernelAlpha (uniformBranchingWeights 1 K)
        (invGammaQuantileGrid γ K) / (ω + 1))
      atTop (𝓝 (1 - 2 * ν₀ * (1 / (γ - 1)) / (ω + 1))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul hα).div_const (ω + 1))
  have h_eq : 1 - 2 * ν₀ * (1 / (γ - 1)) / (ω + 1) = powerLawExcessExponent ν₀ γ ω := by
    rw [powerLawExcessExponent_def]
    field_simp [hω1, hγ1]
  simpa only [expKernelExcessExponent_def, h_eq] using hlim

/-- Midpoint-quantile quadrature convergence for the multi-exponential memory kernel on
`invGammaQuantileGrid \gamma K` to `powerLawMemoryKernel \gamma t` (`\gamma > 0`, `n \ne 0`,
`t \ge 0`). -/
theorem tendsto_contMemoryKernel_invGammaQuantileGrid {γ n t : ℝ} (hγ : 0 < γ) (hn : n ≠ 0)
    (ht : 0 ≤ t) :
    Tendsto (fun K : ℕ ↦
        contMemoryKernel (uniformBranchingWeights n K) (invGammaQuantileGrid γ K) t)
      atTop (𝓝 (powerLawMemoryKernel γ t)) := by
  let μ := inverseGammaMeasure γ 1
  have _ := isProbabilityMeasure_inverseGammaMeasure hγ one_pos
  let Q : ℝ → ℝ := μ.quantile
  let f₁ : ℝ → ℝ := fun u ↦ 1 / Q u
  let f₂ : ℝ → ℝ := fun u ↦ (1 - Real.exp (-t / Q u)) / Q u
  have hQ_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < Q u := fun u hu ↦ by
    dsimp only [Q, μ]
    rw [quantile_inverseGammaMeasure one_pos]
    exact div_pos one_pos
      (TauCeti.inverseRegularizedGamma_pos hγ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  have hf₁_anti : AntitoneOn f₁ (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦
    one_div_le_one_div_of_le (hQ_pos u hu) (Measure.monotoneOn_quantile μ hu hv huv)
  have hf₂_anti : AntitoneOn f₂ (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    dsimp only [f₂]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hQu : 0 < Q u := hQ_pos u hu
      have hQv : 0 < Q v := hQ_pos v hv
      have hQ_le : Q u ≤ Q v := Measure.monotoneOn_quantile μ hu hv huv
      have hy_le : t / Q v ≤ t / Q u := div_le_div_of_nonneg_left ht_pos.le hQu hQ_le
      have hexp_le : 1 - Real.exp (-t / Q v) ≤ 1 - Real.exp (-t / Q u) := by
        have : Real.exp (-t / Q u) ≤ Real.exp (-t / Q v) :=
          Real.exp_le_exp.mpr (by simpa [neg_div] using neg_le_neg hy_le)
        linarith
      have h1_nn : 0 ≤ 1 - Real.exp (-t / Q v) := by
        have : Real.exp (-t / Q v) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht_pos.le) hQv.le)
        linarith
      have hprod := mul_le_mul hy_le hexp_le h1_nn (div_nonneg ht_pos.le hQu.le)
      calc (1 - Real.exp (-t / Q v)) / Q v
          = (t / Q v) * (1 - Real.exp (-t / Q v)) / t := by field_simp [ht_pos.ne']
        _ ≤ (t / Q u) * (1 - Real.exp (-t / Q u)) / t := div_le_div_of_nonneg_right hprod ht_pos.le
        _ = (1 - Real.exp (-t / Q u)) / Q u := by field_simp [ht_pos.ne']
  have hinv_int : Integrable (fun x : ℝ ↦ 1 / x) μ := by
    have hr := (TauCeti.Probability.integrable_rpow_inverseGammaMeasure_iff
      hγ one_pos (-1)).mpr (by linarith)
    refine hr.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.rpow_neg_one, one_div]
  have hf₁_int : IntegrableOn f₁ (Ioo (0 : ℝ) 1) := by
    rw [← Measure.map_quantile_volume_Ioo μ] at hinv_int
    exact (integrable_map_measure (by fun_prop : Measurable fun x : ℝ ↦ 1 / x).aestronglyMeasurable
      (Measure.measurable_quantile μ).aemeasurable).mp hinv_int
  have hf₂_int : IntegrableOn f₂ (Ioo (0 : ℝ) 1) := by
    have hmeas : Measurable f₂ :=
      (measurable_const.sub ((measurable_const.div (Measure.measurable_quantile μ)).exp)).div
        (Measure.measurable_quantile μ)
    refine hf₁_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hQu : 0 < Q u := hQ_pos u hu
    have hexp_pos : 0 < Real.exp (-t / Q u) := Real.exp_pos _
    have hexp_le : Real.exp (-t / Q u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hQu.le)
    have hf₂_nn : 0 ≤ f₂ u := div_nonneg (by linarith) hQu.le
    rw [Real.norm_of_nonneg hf₂_nn]
    exact div_le_div_of_nonneg_right (by linarith) hQu.le
  have hlim := (MeasureTheory.tendsto_midpointRiemannSum_antitone_Ioo hf₁_anti hf₁_int).sub
    (MeasureTheory.tendsto_midpointRiemannSum_antitone_Ioo hf₂_anti hf₂_int)
  have hlim_eq : (∫ u in Ioo (0 : ℝ) 1, f₁ u) - ∫ u in Ioo (0 : ℝ) 1, f₂ u =
      powerLawMemoryKernel γ t := by
    rw [← integral_sub hf₁_int hf₂_int]
    have hcongr : ∫ u in Ioo (0 : ℝ) 1, (f₁ u - f₂ u) =
        ∫ u in Ioo (0 : ℝ) 1, (1 / Q u) * Real.exp (-t / Q u) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hQu : Q u ≠ 0 := (hQ_pos u hu).ne'
      dsimp only [f₁, f₂]
      field_simp [hQu]
      ring
    rw [hcongr, ← integral_map (Measure.measurable_quantile μ).aemeasurable
      (by fun_prop : Measurable fun τ : ℝ ↦ (1 / τ) * Real.exp (-t / τ)).aestronglyMeasurable,
      Measure.map_quantile_volume_Ioo μ,
      ← powerLawMemoryKernel_eq_integral_inverseGammaMeasure hγ ht]
  rw [hlim_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK_pos : 0 < K := by omega
  have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  rw [contMemoryKernel_def, sum_uniformBranchingWeights n hK_pos,
    midpointRiemannSum_def, midpointRiemannSum_def, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum_eq : ∑ k : Fin K, uniformBranchingWeights n K k *
      contExpKernel (invGammaQuantileGrid γ K k) t =
      n * ((1 / (K : ℝ)) * ∑ k : Fin K,
        (f₁ (((k.1 : ℝ) + 1 / 2) / (K : ℝ)) - f₂ (((k.1 : ℝ) + 1 / 2) / (K : ℝ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hu_mem := midpoint_mem_Ioo k
    have hQu : Q (((k.1 : ℝ) + 1 / 2) / (K : ℝ)) ≠ 0 := (hQ_pos _ hu_mem).ne'
    rw [uniformBranchingWeights_def, contExpKernel_def, invGammaQuantileGrid_def]
    change (n / (K : ℝ)) * ((1 / Q (((k.1 : ℝ) + 1 / 2) / (K : ℝ))) *
        Real.exp (-t / Q (((k.1 : ℝ) + 1 / 2) / (K : ℝ)))) =
      n * ((1 / (K : ℝ)) * (f₁ (((k.1 : ℝ) + 1 / 2) / (K : ℝ)) -
        f₂ (((k.1 : ℝ) + 1 / 2) / (K : ℝ))))
    dsimp only [f₁, f₂]
    field_simp [hK_real, hQu]
    ring
  rw [hsum_eq, mul_div_cancel_left₀ _ hn]

/-- Concrete Section 4.d `\gamma = 11` quadrature convergence witness (`20230501.v2.2.tex`,
Section 4.d, `\label{fig:dist_lambda_11}`): as the quantile grid size `K \to \infty`, the effective
relaxation scale converges to `n / 10`, the excess-intensity power-law exponent converges to
`1 - 2\nu_0 / (10(\omega + 1))`, and the multi-exponential memory kernel converges to
`powerLawMemoryKernel 11 t`. -/
theorem section4d_invGamma11_quadrature_witness (ν₀ ω n t : ℝ) (hω : 0 ≤ ω) (hn : n ≠ 0)
    (ht : 0 ≤ t) :
    Tendsto
      (fun K : ℕ ↦ expKernelAlpha (uniformBranchingWeights n K) (invGammaQuantileGrid 11 K))
      atTop (𝓝 (n / 10)) ∧
    Tendsto (fun K : ℕ ↦
        expKernelExcessExponent ν₀
          (expKernelAlpha (uniformBranchingWeights 1 K) (invGammaQuantileGrid 11 K)) ω)
      atTop (𝓝 (1 - 2 * ν₀ / (10 * (ω + 1)))) ∧
    Tendsto (fun K : ℕ ↦
        contMemoryKernel (uniformBranchingWeights n K) (invGammaQuantileGrid 11 K) t)
      atTop (𝓝 (powerLawMemoryKernel 11 t)) := by
  have h11_pos : (0 : ℝ) < 11 := by norm_num
  have h11_gt : (1 : ℝ) < 11 := by norm_num
  have hω1 : ω + 1 ≠ 0 := by linarith
  have hα := tendsto_expKernelAlpha_invGammaQuantileGrid_eq h11_gt n
  have hexp := tendsto_expKernelExcessExponent_invGammaQuantileGrid (ν₀ := ν₀) h11_gt hω
  have hkern := tendsto_contMemoryKernel_invGammaQuantileGrid h11_pos hn ht
  rw [show (11 : ℝ) - 1 = 10 by norm_num] at hα
  rw [show powerLawExcessExponent ν₀ 11 ω = 1 - 2 * ν₀ / (10 * (ω + 1)) by
    rw [powerLawExcessExponent_def]; field_simp [hω1]; ring] at hexp
  exact ⟨hα, hexp, hkern⟩

end QuantileQuadratureConvergence

end HawkesNBD
end Papers.arxiv_2301_06726
