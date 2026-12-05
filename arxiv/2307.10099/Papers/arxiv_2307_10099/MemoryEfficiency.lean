module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Matthew Jacobs, Lekha Patel, Anirban
   Bhattacharya, Debdeep Pati, "Memory Efficient And Minimax Distribution Estimation Under
   Wasserstein Distance Using Bayesian Histograms", arXiv:2307.10099,
   https://arxiv.org/abs/2307.10099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10099.BayesianHistogram
public import Papers.arxiv_2307_10099.DyadicPartitions
public import Papers.arxiv_2307_10099.FrequentistRate
public import Papers.arxiv_2307_10099.UnitCube
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-! # Discretized Histogram Estimator, Memory Efficiency, and Distance Estimation

This module formalizes the bin-discretized posterior mean histogram $\tilde{P}_n$, the
memory-efficiency and symmetric-prior parameter constraints of Sections 3.3.2–3.3.3, the streaming
memory bound of Section 4.2, and the one-sample and two-sample Wasserstein distance estimation
bounds of Section 4.3 (Equations (4.2)–(4.3)) of `arXiv:2307.10099v1` under standard Lean axioms.

## Main declarations

- `discretizedHistogram`, `discretizedHistogramCenter`, `frequentistDwasser_discretized_uniform`,
  `frequentistDwasser_discretized`, `frequentistDwasser_discretizedCenter`: bin-discretized
  estimator $\tilde{P}_n$ and proof that it achieves the identical Theorem 1 rate.
- `bnSeq_pow_asymptoticEquiv`, `uniform_priorMeanHistogram_eq_unitCubeVolume`,
  `priorTotalBound_const_of_le`, `priorTotalBound_symmetric_intermediate`,
  `priorTotalBound_symmetric_highDim`, `streaming_memory_bound`: Section 3.3.2–3.3.3 and
  Section 4.2 bin-count, symmetric-prior, and streaming memory bounds.
- `estWassDist_le`, `estWassDist_iSup_le`, `estWassDist_rate`, `estWassDist_twoSample_le`,
  `estWassDist_twoSample_rate`: Section 4.3 Equations (4.2)–(4.3) for estimating $W_v(P_0, P_1)$
  in the one-sample and two-sample settings.

## Source correspondence

- Discretized estimator (`5mem_eff.tex:30`, `6simulations.tex:92`):
  `discretizedHistogram`, `discretizedHistogramCenter`, `frequentistDwasser_discretized_uniform`,
  `frequentistDwasser_discretized`, `frequentistDwasser_discretizedCenter`.
- Memory efficiency & prior constraints (`4ddim_bayes_hist.tex:387-410`):
  `bnSeq_pow_asymptoticEquiv`, `uniform_priorMeanHistogram_eq_unitCubeVolume`,
  `priorTotalBound_const_of_le`, `priorTotalBound_symmetric_intermediate`,
  `priorTotalBound_symmetric_highDim`.
- Streaming memory bound (`5mem_eff.tex:18`): `streaming_memory_bound`.
- Wasserstein distance estimation (`5mem_eff.tex:24-39`, `\label{estWassDist}`):
  `estWassDist_le`, `estWassDist_iSup_le`, `estWassDist_rate`, `estWassDist_twoSample_le`,
  `estWassDist_twoSample_rate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10099

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### 1. Discretized histogram estimator $\tilde{P}_n$ -/

/-- Discretized posterior mean histogram placing the mass of each grid cell $A_{\mathbf{j}, b}$
as a Dirac point mass at a chosen point `pts j ∈ gridCell d p b j`. -/
def discretizedHistogram (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) (pts : GridIdx d b → UnitCube d p)
    (_hpts : ∀ j, pts j ∈ gridCell d p b j)
    {n : ℕ} (hn : 1 ≤ n) (hα : ∀ j, 0 ≤ α j)
    (Y : Fin n → UnitCube d p) : ProbSpace d p :=
  ⟨∑ j : GridIdx d b,
      ENNReal.ofReal (posteriorMeanWeights d p hb α Y j) • Measure.dirac (pts j),
    by
      have hw := (isProbWeights_iff _).mp (isProbWeights_posteriorMeanWeights d p hb hα hn Y)
      refine ⟨?_⟩
      rw [measure_finset_sum_apply]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw.1 j), hw.2, ENNReal.ofReal_one]⟩

/-- Underlying-measure formula for `discretizedHistogram`. -/
theorem discretizedHistogram_toMeasure_def (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) (pts : GridIdx d b → UnitCube d p)
    (hpts : ∀ j, pts j ∈ gridCell d p b j)
    {n : ℕ} (hn : 1 ≤ n) (hα : ∀ j, 0 ≤ α j) (Y : Fin n → UnitCube d p) :
    (discretizedHistogram d p hb α pts hpts hn hα Y : Measure (UnitCube d p)) =
      ∑ j : GridIdx d b,
        ENNReal.ofReal (posteriorMeanWeights d p hb α Y j) • Measure.dirac (pts j) := by
  rfl

/-- `discretizedHistogram` assigns exact posterior-mean mass to every regular grid cell. -/
theorem discretizedHistogram_gridCell (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) (pts : GridIdx d b → UnitCube d p)
    (hpts : ∀ j, pts j ∈ gridCell d p b j)
    {n : ℕ} (hn : 1 ≤ n) (hα : ∀ j, 0 ≤ α j) (Y : Fin n → UnitCube d p) (j : GridIdx d b) :
    ((discretizedHistogram d p hb α pts hpts hn hα Y : Measure (UnitCube d p))
        (gridCell d p b j)).toReal =
      (α j + (binCount d p hb Y j : ℝ)) / ((n : ℝ) + ∑ i : GridIdx d b, α i) := by
  have hw := (isProbWeights_iff _).mp (isProbWeights_posteriorMeanWeights d p hb hα hn Y)
  rw [discretizedHistogram_toMeasure_def, measure_finset_sum_apply, Finset.sum_eq_single j]
  · rw [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_gridCell d p b j),
      Set.indicator_of_mem (hpts j), Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (hw.1 j), posteriorMeanWeights_apply, alphaStar_apply, sum_alphaStar]
  · intro i _ hij
    have hnot : pts i ∉ gridCell d p b j :=
      Set.disjoint_left.mp (pairwise_disjoint_gridCell d p b hij) (hpts i)
    rw [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_gridCell d p b j),
      Set.indicator_of_notMem hnot, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- `discretizedHistogram` and `posteriorMeanHistogram` assign identical mass to every grid cell. -/
theorem discretizedHistogram_gridCell_eq_posteriorMeanHistogram
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) (pts : GridIdx d b → UnitCube d p)
    (hpts : ∀ j, pts j ∈ gridCell d p b j)
    {n : ℕ} (hn : 1 ≤ n) (hα : ∀ j, 0 ≤ α j) (Y : Fin n → UnitCube d p) (j : GridIdx d b) :
    ((discretizedHistogram d p hb α pts hpts hn hα Y : Measure (UnitCube d p))
        (gridCell d p b j)).toReal =
      ((posteriorMeanHistogram d p hb α Y : Measure (UnitCube d p)) (gridCell d p b j)).toReal := by
  rw [discretizedHistogram_gridCell, posteriorMeanHistogram_gridCell d p hb hα hn Y j]

/-- `discretizedHistogram` and `posteriorMeanHistogram` assign identical mass to every coarser
dyadic cell at every resolution $k \le K$. -/
theorem discretizedHistogram_dyadicCell_eq_posteriorMeanHistogram
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {k K : ℕ} (hk : k ≤ K)
    (α : GridIdx d (2 ^ K) → ℝ) (pts : GridIdx d (2 ^ K) → UnitCube d p)
    (hpts : ∀ j, pts j ∈ gridCell d p (2 ^ K) j)
    {n : ℕ} (hn : 1 ≤ n) (hα : ∀ j, 0 ≤ α j) (Y : Fin n → UnitCube d p) (i : GridIdx d (2 ^ k)) :
    ((discretizedHistogram d p Nat.one_le_two_pow α pts hpts hn hα Y : Measure (UnitCube d p))
        (dyadicCell d p k i)).toReal =
      ((posteriorMeanHistogram d p Nat.one_le_two_pow α Y : Measure (UnitCube d p))
        (dyadicCell d p k i)).toReal := by
  rw [measure_dyadicCell_eq_sum_dyadicSubIndices d p hk _ i,
    measure_dyadicCell_eq_sum_dyadicSubIndices d p hk _ i,
    ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _),
    ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dyadicCell_eq_gridCell]
  exact discretizedHistogram_gridCell_eq_posteriorMeanHistogram d p Nat.one_le_two_pow
    α pts hpts hn hα Y j

/-- Giry measurability of `Y ↦ discretizedHistogram d p hb α pts hpts hn hα Y`. -/
theorem measurable_discretizedHistogram (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) (pts : GridIdx d b → UnitCube d p)
    (hpts : ∀ j, pts j ∈ gridCell d p b j)
    {n : ℕ} (hn : 1 ≤ n) (hα : ∀ j, 0 ≤ α j) :
    Measurable (discretizedHistogram d p hb α pts hpts hn hα) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun S _ ↦ ?_)
  simp_rw [measure_finset_sum_apply, smul_apply, smul_eq_mul]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (ENNReal.measurable_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp
      (measurable_posteriorMeanWeights d p hb α n))).mul_const _

/-- Bin-center discretized histogram estimator $\tilde{P}_n$, placing each grid cell's posterior
mean mass at `gridCellCenter`. -/
def discretizedHistogramCenter (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) {n : ℕ} (hn : 1 ≤ n) (hα : ∀ j, 0 ≤ α j)
    (Y : Fin n → UnitCube d p) : ProbSpace d p :=
  discretizedHistogram d p hb α (gridCellCenter d p b hb)
    (gridCellCenter_mem_gridCell d p hb) hn hα Y

/-- Unapplied definition of `discretizedHistogramCenter`. -/
theorem discretizedHistogramCenter_def (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) {n : ℕ} (hn : 1 ≤ n) (hα : ∀ j, 0 ≤ α j) :
    discretizedHistogramCenter d p hb α hn hα =
      discretizedHistogram d p hb α (gridCellCenter d p b hb)
        (gridCellCenter_mem_gridCell d p hb) hn hα := by
  rfl

/-- Uniform frequentist Wasserstein convergence rate for any in-bin discretization of $\bar{P}_n$
over all $P_0 \in \mathcal{P}_d$. -/
theorem frequentistDwasser_discretized_uniform
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α)
    (pts : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → UnitCube d p)
    (hpts : ∀ n j, pts n j ∈ gridCell d p (bnSeq (knSeq d v) n) j) :
    ∃ C > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ (P₀ : ProbSpace d p)
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (n : ℕ), N ≤ n → ∀ (hn1 : 1 ≤ n)
      (Y : Fin n → Ω → UnitCube d p),
      iIndepFun Y μ →
      (∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ) →
        (∫ ω, wassersteinDist d p v P₀
          (discretizedHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) (pts n) (hpts n)
            hn1 (hα_nonneg n) (fun t ↦ Y t ω)) ∂μ) ≤ C * frequentistRate d v n := by
  obtain ⟨C, hC, N, hN3, hbound⟩ :=
    expected_wassersteinDist_uniform_of_cell_eq d p hp hd hv α hα_nonneg hα_bound
  refine ⟨C, hC, N, by omega, fun P₀ Ω _ μ _ n hn hn1 Y hind hY ↦ ?_⟩
  exact hbound P₀ n hn Y
    (discretizedHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) (pts n) (hpts n)
      hn1 (hα_nonneg n))
    hind hY
    (measurable_discretizedHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) (pts n) (hpts n)
      hn1 (hα_nonneg n))
    (fun y j ↦ discretizedHistogram_gridCell d p (one_le_bnSeq (knSeq d v) n) (α n) (pts n)
      (hpts n) hn1 (hα_nonneg n) y j)

/-- Asymptotic frequentist Wasserstein convergence rate for any in-bin discretization of
$\bar{P}_n$. -/
theorem frequentistDwasser_discretized
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (P₀ : ProbSpace d p)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α)
    (pts : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → UnitCube d p)
    (hpts : ∀ n j, pts n j ∈ gridCell d p (bnSeq (knSeq d v) n) j)
    (Y : ∀ n, Fin n → Ω → UnitCube d p)
    (hind : ∀ n, iIndepFun (Y n) μ)
    (hY : ∀ n (t : Fin n), HasLaw (Y n t) (P₀ : Measure (UnitCube d p)) μ) :
    AsymptoticLe
      (fun n ↦ if hn1 : 1 ≤ n then
        ∫ ω, wassersteinDist d p v P₀
          (discretizedHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) (pts n) (hpts n)
            hn1 (hα_nonneg n) (fun t ↦ Y n t ω)) ∂μ
        else 0)
      (frequentistRate d v) := by
  obtain ⟨C, hC, N, hN1, hbound⟩ :=
    frequentistDwasser_discretized_uniform d p hp hd hv α hα_nonneg hα_bound pts hpts
  refine asymptoticLe_iff.mpr ⟨C, hC, N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans hN1 hn
  simp only [hn1, ↓reduceDIte]
  exact hbound P₀ n hn hn1 (Y n) (hind n) (hY n)

/-- Asymptotic frequentist Wasserstein convergence rate for the bin-center discretized estimator
$\tilde{P}_n$. -/
theorem frequentistDwasser_discretizedCenter
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (P₀ : ProbSpace d p)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α)
    (Y : ∀ n, Fin n → Ω → UnitCube d p)
    (hind : ∀ n, iIndepFun (Y n) μ)
    (hY : ∀ n (t : Fin n), HasLaw (Y n t) (P₀ : Measure (UnitCube d p)) μ) :
    AsymptoticLe
      (fun n ↦ if hn1 : 1 ≤ n then
        ∫ ω, wassersteinDist d p v P₀
          (discretizedHistogramCenter d p (one_le_bnSeq (knSeq d v) n) (α n)
            hn1 (hα_nonneg n) (fun t ↦ Y n t ω)) ∂μ
        else 0)
      (frequentistRate d v) :=
  frequentistDwasser_discretized d p hp hd hv P₀ α hα_nonneg hα_bound
    (fun n ↦ gridCellCenter d p (bnSeq (knSeq d v) n) (one_le_bnSeq (knSeq d v) n))
    (fun n ↦ gridCellCenter_mem_gridCell d p (one_le_bnSeq (knSeq d v) n))
    Y hind hY

/-! ### 2. Memory efficiency, symmetric constant prior, and streaming memory bound -/

private lemma knSeq_pow_d {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (n : ℕ) :
    (knSeq d v n) ^ d =
      if (d : ℝ) ≤ 2 * v then (n : ℝ) ^ ((d : ℝ) / (2 * v)) else (n : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [knSeq_apply]
  split_ifs
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nn, one_div_mul_eq_div]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nn, one_div_mul_cancel hd_pos.ne', Real.rpow_one]

/-- Asymptotic bin count $b_n^d \asymp n^{d / (2v)}$ for $d \le 2v$ and $b_n^d \asymp n$ for
$d > 2v$. -/
theorem bnSeq_pow_asymptoticEquiv {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v) :
    AsymptoticEquiv
      (fun n ↦ ((bnSeq (knSeq d v) n) ^ d : ℝ))
      (fun n ↦ if (d : ℝ) ≤ 2 * v then (n : ℝ) ^ ((d : ℝ) / (2 * v)) else (n : ℝ)) := by
  rw [asymptoticEquiv_iff]
  constructor
  · rw [asymptoticLe_iff]
    refine ⟨(2 : ℝ) ^ d, by positivity, 1, fun n hn ↦ ?_⟩
    have hle := bnSeq_le_two_mul_knSeq hd hv hn
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hle d
    rw [mul_pow, knSeq_pow_d hd n] at hpow
    exact hpow
  · rw [asymptoticLe_iff]
    refine ⟨1, zero_lt_one, 1, fun n hn ↦ ?_⟩
    rw [one_mul, ← knSeq_pow_d hd n]
    have hle := knSeq_le_bnSeq hd hv hn
    have hk_nn : 0 ≤ knSeq d v n := le_trans zero_le_one (one_le_knSeq hd hv hn)
    exact pow_le_pow_left₀ hk_nn hle d

/-- For any positive constant prior concentration $c > 0$, the prior mean histogram with weights
$w_{\mathbf{j}} = c / \sum_{\mathbf{i}} c$ equals the uniform measure `unitCubeVolume d p`. -/
theorem uniform_priorMeanHistogram_eq_unitCubeVolume
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b) {c : ℝ} (hc : 0 < c) :
    psiMap d p b hb
        (WithLp.toLp 2 fun _ : GridIdx d b ↦ c / ∑ _ : GridIdx d b, c) =
      unitCubeVolume d p := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hb) d
  have hsum : ∑ _ : GridIdx d b, c = (b : ℝ) ^ d * c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  have hw_eq : (fun _ : GridIdx d b ↦ c / ∑ _ : GridIdx d b, c) = fun _ ↦ ((b : ℝ) ^ d)⁻¹ := by
    ext _
    rw [hsum]
    field_simp [hc.ne', hb_pos.ne']
  have hprob : IsProbWeights (fun _ : GridIdx d b ↦ c / ∑ _ : GridIdx d b, c) := by
    rw [hw_eq, isProbWeights_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ hb_pos.ne']
  apply Subtype.ext
  change (psiMap d p b hb _ : Measure (UnitCube d p)) =
    (unitCubeVolume d p : Measure (UnitCube d p))
  rw [psiMap_toMeasure_of_isProbWeights d p b hb hprob, histogramMeasure_def]
  have hdens : (fun y : UnitCube d p ↦
      ENNReal.ofReal (histogramDensity d p b (fun _ ↦ c / ∑ _ : GridIdx d b, c) y)) =
      (1 : UnitCube d p → ℝ≥0∞) := by
    ext y
    rw [histogramDensity_apply_binIndex d p hb, congrFun hw_eq (binIndex d p b hb y),
      mul_inv_cancel₀ hb_pos.ne', ENNReal.ofReal_one, Pi.one_apply]
  change (unitCubeVolume d p : Measure (UnitCube d p)).withDensity
      (fun y ↦ ENNReal.ofReal (histogramDensity d p b (fun _ ↦ c / ∑ _ : GridIdx d b, c) y)) =
    (unitCubeVolume d p : Measure (UnitCube d p))
  rw [hdens, withDensity_one]

/-- Symmetric constant prior $\alpha_{\mathbf{j}, b_n} \equiv c \ge 0$ satisfies `PriorTotalBound`
when $d \le v$. -/
theorem priorTotalBound_const_of_le {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v) (hdv : (d : ℝ) ≤ v)
    {c : ℝ} (hc : 0 ≤ c) :
    PriorTotalBound d v (knSeq d v) (fun _ _ ↦ c) := by
  have hle2v : (d : ℝ) ≤ 2 * v := by linarith
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  rw [priorTotalBound_iff, asymptoticLe_iff]
  refine ⟨(2 : ℝ) ^ d * max c 1, by positivity, 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbn := pow_le_pow_left₀ (Nat.cast_nonneg _) (bnSeq_le_two_mul_knSeq hd hv hn) d
  rw [mul_pow, knSeq_pow_d hd n, ite_eq_left_iff.mpr (fun h ↦ absurd hle2v h)] at hbn
  have hsum : (∑ _ : GridIdx d (bnSeq (knSeq d v) n), c) =
      (bnSeq (knSeq d v) n : ℝ) ^ d * c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  have hexp : (d : ℝ) / (2 * v) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hrpow : (n : ℝ) ^ ((d : ℝ) / (2 * v)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp
  rw [hsum, ite_eq_left_iff.mpr (fun h ↦ absurd hle2v h)]
  calc
    (bnSeq (knSeq d v) n : ℝ) ^ d * c
      ≤ ((2 : ℝ) ^ d * (n : ℝ) ^ ((d : ℝ) / (2 * v))) * max c 1 :=
        mul_le_mul hbn (le_max_left c 1) hc (by positivity)
    _ ≤ ((2 : ℝ) ^ d * (n : ℝ) ^ (1 / 2 : ℝ)) * max c 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity))
          (le_trans zero_le_one (le_max_right c 1))
    _ = (2 : ℝ) ^ d * max c 1 * (n : ℝ) ^ (1 / 2 : ℝ) := by ring

/-- Symmetric prior $\alpha_{\mathbf{j}, b_n} = n^{1/2 - d/(2v)}$ satisfies `PriorTotalBound` in
the intermediate regime $v < d \le 2v$. -/
theorem priorTotalBound_symmetric_intermediate {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (_hgt : v < (d : ℝ)) (hle : (d : ℝ) ≤ 2 * v) :
    PriorTotalBound d v (knSeq d v)
      (fun n _ ↦ (n : ℝ) ^ (1 / 2 - (d : ℝ) / (2 * v))) := by
  rw [priorTotalBound_iff, asymptoticLe_iff]
  refine ⟨(2 : ℝ) ^ d, by positivity, 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbn := pow_le_pow_left₀ (Nat.cast_nonneg _) (bnSeq_le_two_mul_knSeq hd hv hn) d
  rw [mul_pow, knSeq_pow_d hd n, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)] at hbn
  have hsum : (∑ _ : GridIdx d (bnSeq (knSeq d v) n), (n : ℝ) ^ (1 / 2 - (d : ℝ) / (2 * v))) =
      (bnSeq (knSeq d v) n : ℝ) ^ d * (n : ℝ) ^ (1 / 2 - (d : ℝ) / (2 * v)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  rw [hsum, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
  calc
    (bnSeq (knSeq d v) n : ℝ) ^ d * (n : ℝ) ^ (1 / 2 - (d : ℝ) / (2 * v))
      ≤ ((2 : ℝ) ^ d * (n : ℝ) ^ ((d : ℝ) / (2 * v))) * (n : ℝ) ^ (1 / 2 - (d : ℝ) / (2 * v)) :=
        mul_le_mul_of_nonneg_right hbn (Real.rpow_nonneg hn_pos.le _)
    _ = (2 : ℝ) ^ d * ((n : ℝ) ^ ((d : ℝ) / (2 * v)) * (n : ℝ) ^ (1 / 2 - (d : ℝ) / (2 * v))) := by
        ring
    _ = (2 : ℝ) ^ d * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        congr 2; ring

/-- Symmetric prior $\alpha_{\mathbf{j}, b_n} = n^{-v/d}$ satisfies `PriorTotalBound` in the
high-dimensional regime $d > 2v$. -/
theorem priorTotalBound_symmetric_highDim {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (hgt : 2 * v < (d : ℝ)) :
    PriorTotalBound d v (knSeq d v) (fun n _ ↦ (n : ℝ) ^ (-(v / (d : ℝ)))) := by
  have hnot : ¬ (d : ℝ) ≤ 2 * v := not_le.mpr hgt
  rw [priorTotalBound_iff, asymptoticLe_iff]
  refine ⟨(2 : ℝ) ^ d, by positivity, 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbn := pow_le_pow_left₀ (Nat.cast_nonneg _) (bnSeq_le_two_mul_knSeq hd hv hn) d
  rw [mul_pow, knSeq_pow_d hd n, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hbn
  have hsum : (∑ _ : GridIdx d (bnSeq (knSeq d v) n), (n : ℝ) ^ (-(v / (d : ℝ)))) =
      (bnSeq (knSeq d v) n : ℝ) ^ d * (n : ℝ) ^ (-(v / (d : ℝ))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  rw [hsum, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  calc
    (bnSeq (knSeq d v) n : ℝ) ^ d * (n : ℝ) ^ (-(v / (d : ℝ)))
      ≤ ((2 : ℝ) ^ d * (n : ℝ)) * (n : ℝ) ^ (-(v / (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hbn (Real.rpow_nonneg hn_pos.le _)
    _ = (2 : ℝ) ^ d * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(v / (d : ℝ)))) := by
        rw [Real.rpow_one]; ring
    _ = (2 : ℝ) ^ d * (n : ℝ) ^ (1 - v / (d : ℝ)) := by
        rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

/-- Streaming memory bound in the memory-efficient regime $d < 2v$: for every conservative upper
bound $M \ge 1$ on stream length,
$\sum_{R=1}^{K_M} 2^{Rd} \le 2 \cdot 2^{K_M d} \le 2^{d+1} M^{d/(2v)}$. -/
theorem streaming_memory_bound {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (hlt : (d : ℝ) < 2 * v) {M : ℕ} (hM : 1 ≤ M) :
    (∑ R ∈ Finset.Icc 1 (KnSeq (knSeq d v) M), (2 : ℝ) ^ (R * d)) ≤
        2 * (2 : ℝ) ^ (KnSeq (knSeq d v) M * d) ∧
      2 * (2 : ℝ) ^ (KnSeq (knSeq d v) M * d) ≤
        (2 : ℝ) ^ (d + 1) * (M : ℝ) ^ ((d : ℝ) / (2 * v)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · have hgeo := sum_Icc_two_rpow_pos_le hd_pos (KnSeq (knSeq d v) M)
    have h2d_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (d : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd)
    have hfrac : (2 : ℝ) ^ (d : ℝ) / ((2 : ℝ) ^ (d : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hcast_lhs : (∑ R ∈ Finset.Icc 1 (KnSeq (knSeq d v) M), (2 : ℝ) ^ (R * d)) =
        ∑ R ∈ Finset.Icc 1 (KnSeq (knSeq d v) M), (2 : ℝ) ^ ((R : ℝ) * (d : ℝ)) := by
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [← Real.rpow_natCast, Nat.cast_mul]
    have hcast_rhs : ((2 : ℝ) ^ KnSeq (knSeq d v) M) ^ (d : ℝ) =
        (2 : ℝ) ^ (KnSeq (knSeq d v) M * d) := by
      rw [Real.rpow_natCast, ← pow_mul]
    rw [hcast_lhs]
    refine hgeo.trans ?_
    rw [hcast_rhs]
    exact mul_le_mul_of_nonneg_right hfrac (by positivity)
  · have hbn := pow_le_pow_left₀ (Nat.cast_nonneg _) (bnSeq_le_two_mul_knSeq hd hv hM) d
    rw [bnSeq_apply, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_pow, knSeq_pow_d hd M,
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)] at hbn
    calc
      2 * (2 : ℝ) ^ (KnSeq (knSeq d v) M * d)
        ≤ 2 * ((2 : ℝ) ^ d * (M : ℝ) ^ ((d : ℝ) / (2 * v))) :=
          mul_le_mul_of_nonneg_left hbn (by norm_num)
      _ = (2 : ℝ) ^ (d + 1) * (M : ℝ) ^ ((d : ℝ) / (2 * v)) := by
          rw [pow_succ]; ring

/-! ### 3. Wasserstein distance estimation bounds -/

/-- One-sample Wasserstein distance estimation error is bounded by the distribution estimation
error of $\bar{P}_n$ for every reference distribution $P_1 \in \mathcal{P}_d$. -/
theorem estWassDist_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {v : ℝ} (hv : 1 ≤ v)
    {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ) (P₀ P₁ : ProbSpace d p)
    {n : ℕ} {Y : Fin n → Ω → UnitCube d p}
    (hY : ∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ) :
    (∫ ω, |wassersteinDist d p v P₀ P₁ -
        wassersteinDist d p v
          (posteriorMeanHistogram d p hb α (fun t ↦ Y t ω)) P₁| ∂μ) ≤
      ∫ ω, wassersteinDist d p v P₀
        (posteriorMeanHistogram d p hb α (fun t ↦ Y t ω)) ∂μ := by
  have hY_meas : AEMeasurable (fun ω t ↦ Y t ω) μ :=
    AEMeasurable.of_eval fun t ↦ (hY t).aemeasurable
  have hest := measurable_posteriorMeanHistogram d p hb α n
  have hmeas_lhs : Measurable (fun y : Fin n → UnitCube d p ↦
      |wassersteinDist d p v P₀ P₁ -
        wassersteinDist d p v (posteriorMeanHistogram d p hb α y) P₁|) :=
    continuous_abs.measurable.comp
      (measurable_const.sub ((measurable_wassersteinDist d p v).comp
        (hest.prodMk measurable_const)))
  have hint_lhs : Integrable (fun ω ↦ |wassersteinDist d p v P₀ P₁ -
      wassersteinDist d p v (posteriorMeanHistogram d p hb α (fun t ↦ Y t ω)) P₁|) μ := by
    refine Integrable.of_bound (hmeas_lhs.comp_aemeasurable hY_meas).aestronglyMeasurable
      ((d : ℝ) ^ (1 / p.toReal)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_wassersteinDist_sub_le d p hv P₀ _ P₁).trans
      (wassersteinDist_le_diam d p hp hv P₀ _)
  have hint_rhs := (integrable_wasserstein_of_measurable d p hp hv P₀ hY
    (posteriorMeanHistogram d p hb α) hest).1
  exact integral_mono hint_lhs hint_rhs fun ω ↦ abs_wassersteinDist_sub_le d p hv P₀ _ P₁

/-- Supremum form of the one-sample Wasserstein distance estimation bound over all
$P_1 \in \mathcal{P}_d$. -/
theorem estWassDist_iSup_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {v : ℝ} (hv : 1 ≤ v)
    {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ) (P₀ : ProbSpace d p)
    {n : ℕ} {Y : Fin n → Ω → UnitCube d p}
    (hY : ∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ) :
    (⨆ P₁ : ProbSpace d p,
      ∫ ω, |wassersteinDist d p v P₀ P₁ -
        wassersteinDist d p v
          (posteriorMeanHistogram d p hb α (fun t ↦ Y t ω)) P₁| ∂μ) ≤
      ∫ ω, wassersteinDist d p v P₀
        (posteriorMeanHistogram d p hb α (fun t ↦ Y t ω)) ∂μ := by
  let _ : Nonempty (ProbSpace d p) := ⟨unitCubeVolume d p⟩
  exact ciSup_le fun P₁ ↦ estWassDist_le d p hp hv hb α P₀ P₁ hY

/-- One-sample Wasserstein distance estimation achieves the same frequentist convergence rate as
Theorem 1 for every $P_0, P_1 \in \mathcal{P}_d$. -/
theorem estWassDist_rate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (P₀ P₁ : ProbSpace d p)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α)
    (Y : ∀ n, Fin n → Ω → UnitCube d p)
    (hind : ∀ n, iIndepFun (Y n) μ)
    (hY : ∀ n (t : Fin n), HasLaw (Y n t) (P₀ : Measure (UnitCube d p)) μ) :
    AsymptoticLe
      (fun n ↦ ∫ ω, |wassersteinDist d p v P₀ P₁ -
        wassersteinDist d p v
          (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) (fun t ↦ Y n t ω))
          P₁| ∂μ)
      (frequentistRate d v) :=
  (frequentistDwasser d p hp hd hv P₀ α hα_nonneg hα_bound Y hind hY).mono_left fun n ↦
    estWassDist_le d p hp hv (one_le_bnSeq (knSeq d v) n) (α n) P₀ P₁ (hY n)

/-- Two-sample Wasserstein distance estimation bound under independent samples on the product
probability space $(\Omega_0 \times \Omega_1, \mu_0 \times \mu_1)$. -/
theorem estWassDist_twoSample_le
    {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {v : ℝ} (hv : 1 ≤ v)
    {b : ℕ} (hb : 1 ≤ b) (α₀ α₁ : GridIdx d b → ℝ) (P₀ P₁ : ProbSpace d p)
    {n : ℕ} {Y₀ : Fin n → Ω₀ → UnitCube d p} {Y₁ : Fin n → Ω₁ → UnitCube d p}
    (hY₀ : ∀ t : Fin n, HasLaw (Y₀ t) (P₀ : Measure (UnitCube d p)) μ₀)
    (hY₁ : ∀ t : Fin n, HasLaw (Y₁ t) (P₁ : Measure (UnitCube d p)) μ₁) :
    (∫ z : Ω₀ × Ω₁,
      |wassersteinDist d p v P₀ P₁ -
        wassersteinDist d p v
          (posteriorMeanHistogram d p hb α₀ (fun t ↦ Y₀ t z.1))
          (posteriorMeanHistogram d p hb α₁ (fun t ↦ Y₁ t z.2))| ∂(μ₀.prod μ₁)) ≤
      (∫ ω₀, wassersteinDist d p v
        (posteriorMeanHistogram d p hb α₀ (fun t ↦ Y₀ t ω₀)) P₀ ∂μ₀) +
      (∫ ω₁, wassersteinDist d p v
        (posteriorMeanHistogram d p hb α₁ (fun t ↦ Y₁ t ω₁)) P₁ ∂μ₁) := by
  let f₀ : Ω₀ → ℝ := fun ω₀ ↦
    wassersteinDist d p v (posteriorMeanHistogram d p hb α₀ (fun t ↦ Y₀ t ω₀)) P₀
  let f₁ : Ω₁ → ℝ := fun ω₁ ↦
    wassersteinDist d p v (posteriorMeanHistogram d p hb α₁ (fun t ↦ Y₁ t ω₁)) P₁
  have hY₀_meas : AEMeasurable (fun ω₀ t ↦ Y₀ t ω₀) μ₀ :=
    AEMeasurable.of_eval fun t ↦ (hY₀ t).aemeasurable
  have hY₁_meas : AEMeasurable (fun ω₁ t ↦ Y₁ t ω₁) μ₁ :=
    AEMeasurable.of_eval fun t ↦ (hY₁ t).aemeasurable
  have hpair_meas : AEMeasurable (fun z : Ω₀ × Ω₁ ↦
      ((fun t ↦ Y₀ t z.1), (fun t ↦ Y₁ t z.2))) (μ₀.prod μ₁) :=
    (hY₀_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (hY₁_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hcont_lhs : Measurable (fun y : (Fin n → UnitCube d p) × (Fin n → UnitCube d p) ↦
      |wassersteinDist d p v P₀ P₁ -
        wassersteinDist d p v
          (posteriorMeanHistogram d p hb α₀ y.1)
          (posteriorMeanHistogram d p hb α₁ y.2)|) :=
    continuous_abs.measurable.comp
      (measurable_const.sub ((measurable_wassersteinDist d p v).comp
        (((measurable_posteriorMeanHistogram d p hb α₀ n).comp measurable_fst).prodMk
          ((measurable_posteriorMeanHistogram d p hb α₁ n).comp measurable_snd))))
  have hpt : ∀ z : Ω₀ × Ω₁,
      |wassersteinDist d p v P₀ P₁ -
        wassersteinDist d p v
          (posteriorMeanHistogram d p hb α₀ (fun t ↦ Y₀ t z.1))
          (posteriorMeanHistogram d p hb α₁ (fun t ↦ Y₁ t z.2))| ≤
      f₀ z.1 + f₁ z.2 := by
    intro z
    let Q₀ := posteriorMeanHistogram d p hb α₀ (fun t ↦ Y₀ t z.1)
    let Q₁ := posteriorMeanHistogram d p hb α₁ (fun t ↦ Y₁ t z.2)
    have h1 := abs_wassersteinDist_sub_le d p hv P₀ Q₀ P₁
    have h2 : |wassersteinDist d p v Q₀ P₁ - wassersteinDist d p v Q₀ Q₁| ≤
        wassersteinDist d p v Q₁ P₁ := by
      rw [wassersteinDist_comm d p v Q₀ P₁, wassersteinDist_comm d p v Q₀ Q₁,
        wassersteinDist_comm d p v Q₁ P₁]
      exact abs_wassersteinDist_sub_le d p hv P₁ Q₁ Q₀
    have htri := abs_sub_le (wassersteinDist d p v P₀ P₁) (wassersteinDist d p v Q₀ P₁)
      (wassersteinDist d p v Q₀ Q₁)
    rw [wassersteinDist_comm d p v P₀ Q₀] at h1
    linarith
  have hint_f₀ : Integrable f₀ μ₀ := by
    have h := (integrable_wasserstein_of_measurable d p hp hv P₀ hY₀
      (posteriorMeanHistogram d p hb α₀) (measurable_posteriorMeanHistogram d p hb α₀ n)).1
    exact h.congr (Filter.Eventually.of_forall fun ω₀ ↦ wassersteinDist_comm d p v _ _)
  have hint_f₁ : Integrable f₁ μ₁ := by
    have h := (integrable_wasserstein_of_measurable d p hp hv P₁ hY₁
      (posteriorMeanHistogram d p hb α₁) (measurable_posteriorMeanHistogram d p hb α₁ n)).1
    exact h.congr (Filter.Eventually.of_forall fun ω₁ ↦ wassersteinDist_comm d p v _ _)
  have hint_lhs : Integrable (fun z : Ω₀ × Ω₁ ↦
      |wassersteinDist d p v P₀ P₁ -
        wassersteinDist d p v
          (posteriorMeanHistogram d p hb α₀ (fun t ↦ Y₀ t z.1))
          (posteriorMeanHistogram d p hb α₁ (fun t ↦ Y₁ t z.2))|) (μ₀.prod μ₁) := by
    refine Integrable.of_bound (hcont_lhs.comp_aemeasurable hpair_meas).aestronglyMeasurable
      (2 * (d : ℝ) ^ (1 / p.toReal)) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have hle := hpt z
    have hb0 := wassersteinDist_le_diam d p hp hv
      (posteriorMeanHistogram d p hb α₀ (fun t ↦ Y₀ t z.1)) P₀
    have hb1 := wassersteinDist_le_diam d p hp hv
      (posteriorMeanHistogram d p hb α₁ (fun t ↦ Y₁ t z.2)) P₁
    linarith
  have hint_sum : Integrable (fun z : Ω₀ × Ω₁ ↦ f₀ z.1 + f₁ z.2) (μ₀.prod μ₁) :=
    (hint_f₀.comp_fst μ₁).add (hint_f₁.comp_snd μ₀)
  refine (integral_mono hint_lhs hint_sum hpt).trans_eq ?_
  rw [integral_add (hint_f₀.comp_fst μ₁) (hint_f₁.comp_snd μ₀),
    integral_prod _ (hint_f₀.comp_fst μ₁), integral_prod _ (hint_f₁.comp_snd μ₀)]
  simp only [integral_const, probReal_univ, one_smul]
  rfl

/-- Two-sample Wasserstein distance estimation achieves the same frequentist convergence rate as
Theorem 1 on the product probability space $(\Omega_0 \times \Omega_1, \mu_0 \times \mu_1)$. -/
theorem estWassDist_twoSample_rate
    {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (P₀ P₁ : ProbSpace d p)
    (α₀ α₁ : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα₀_nonneg : ∀ n j, 0 ≤ α₀ n j)
    (hα₁_nonneg : ∀ n j, 0 ≤ α₁ n j)
    (hα₀_bound : PriorTotalBound d v (knSeq d v) α₀)
    (hα₁_bound : PriorTotalBound d v (knSeq d v) α₁)
    (Y₀ : ∀ n, Fin n → Ω₀ → UnitCube d p)
    (Y₁ : ∀ n, Fin n → Ω₁ → UnitCube d p)
    (hind₀ : ∀ n, iIndepFun (Y₀ n) μ₀)
    (hind₁ : ∀ n, iIndepFun (Y₁ n) μ₁)
    (hY₀ : ∀ n (t : Fin n), HasLaw (Y₀ n t) (P₀ : Measure (UnitCube d p)) μ₀)
    (hY₁ : ∀ n (t : Fin n), HasLaw (Y₁ n t) (P₁ : Measure (UnitCube d p)) μ₁) :
    AsymptoticLe
      (fun n ↦ ∫ z : Ω₀ × Ω₁,
        |wassersteinDist d p v P₀ P₁ -
          wassersteinDist d p v
            (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α₀ n) (fun t ↦ Y₀ n t z.1))
            (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α₁ n) (fun t ↦ Y₁ n t z.2))|
        ∂(μ₀.prod μ₁))
      (frequentistRate d v) := by
  have hr₀ := frequentistDwasser d p hp hd hv P₀ α₀ hα₀_nonneg hα₀_bound Y₀ hind₀ hY₀
  have hr₁ := frequentistDwasser d p hp hd hv P₁ α₁ hα₁_nonneg hα₁_bound Y₁ hind₁ hY₁
  have hsum := hr₀.add hr₁
  refine hsum.mono_left fun n ↦ ?_
  have hle := estWassDist_twoSample_le d p hp hv (one_le_bnSeq (knSeq d v) n)
    (α₀ n) (α₁ n) P₀ P₁ (hY₀ n) (hY₁ n)
  refine hle.trans_eq ?_
  congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun ω₀ ↦ wassersteinDist_comm d p v _ _)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun ω₁ ↦ wassersteinDist_comm d p v _ _)

end Papers.arxiv_2307_10099
