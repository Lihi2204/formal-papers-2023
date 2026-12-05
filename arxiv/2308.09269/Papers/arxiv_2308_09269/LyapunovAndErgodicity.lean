module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, Moitrish Majumdar, Stefano Ruffo,
   Yuzuru Sato, Christian Beck, Rainer Klages, "Transition to anomalous dynamics in a simple
   random map", arXiv:2308.09269 (v1), https://arxiv.org/abs/2308.09269, DOI:
   https://doi.org/10.1063/5.0176310. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.KrylovBogolyubov
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2308_09269.Basic
public import Papers.arxiv_2308_09269.GenLyapunov
public import Papers.arxiv_2308_09269.InvariantDensity
public import Papers.arxiv_2308_09269.MomentsAndExactACF

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pelikan Random Dynamical System: Lyapunov Exponents and Ergodic Properties

Formalization of the dynamical instability (Lyapunov exponents), Bernoulli process law, invariant
and critical measures, cocycle/transition-kernel stationarity, strong law convergence, and centered
Birkhoff sum ergodic characterization for the Pelikan random dynamical system on $[0, 1)$ from
Yan et al., *Transition to anomalous dynamics in a simple random map* (`arXiv:2308.09269v1`,
Section 2.3 and Section 2.4), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09269.pelikanLogSlope`, `Papers.arxiv_2308_09269.hasDerivAt_pelikanStep`,
  `Papers.arxiv_2308_09269.genLogSlope`, `Papers.arxiv_2308_09269.hasDerivAt_genStep`,
  `Papers.arxiv_2308_09269.expandCount`, `Papers.arxiv_2308_09269.finiteTimeLyapunov`,
  `Papers.arxiv_2308_09269.finiteTimeLyapunov_eq`,
  `Papers.arxiv_2308_09269.finiteTimeLyapunov_eq_deriv_orbit`,
  `Papers.arxiv_2308_09269.genFiniteTimeLyapunov`,
  `Papers.arxiv_2308_09269.genFiniteTimeLyapunov_eq_card`: local log slopes, branch
  derivatives, expanding-branch counts, and finite-time Lyapunov exponents.
- `Papers.arxiv_2308_09269.bernoulliStepMeasure`,
  `Papers.arxiv_2308_09269.bernoulliProcessMeasure`,
  `Papers.arxiv_2308_09269.pelikanCriticalMeasure`,
  `Papers.arxiv_2308_09269.genCriticalMeasure`,
  `Papers.arxiv_2308_09269.pelikanInvariantMeasure`,
  `Papers.arxiv_2308_09269.isProbabilityMeasure_pelikanInvariantMeasure`,
  `Papers.arxiv_2308_09269.pelikanCriticalMeasure_univ`,
  `Papers.arxiv_2308_09269.genCriticalMeasure_univ`,
  `Papers.arxiv_2308_09269.not_integrable_const_pelikanCriticalMeasure`,
  `Papers.arxiv_2308_09269.not_integrable_const_genCriticalMeasure`: Bernoulli($p$) process,
  invariant probability measures ($p \neq 1/2$), and infinite critical measures ($p = 1/2$).
- `Papers.arxiv_2308_09269.finiteTimeLyapunovWord`, `Papers.arxiv_2308_09269.timeAvgLyapunov`,
  `Papers.arxiv_2308_09269.timeAvgLyapunov_eq`, `Papers.arxiv_2308_09269.ensembleAvgLyapunov`,
  `Papers.arxiv_2308_09269.ae_tendsto_finiteTimeLyapunov`,
  `Papers.arxiv_2308_09269.ae_tendsto_deriv_orbit_lyapunov`,
  `Papers.arxiv_2308_09269.integral_limUnder_finiteTimeLyapunov`,
  `Papers.arxiv_2308_09269.ae_tendsto_pelikanOrbit_zero`,
  `Papers.arxiv_2308_09269.exists_pos_wordProb_pos_finiteTimeLyapunovWord`,
  `Papers.arxiv_2308_09269.ensembleAvgLyapunov_eq`,
  `Papers.arxiv_2308_09269.timeAvgLyapunov_eq_ensembleAvgLyapunov`,
  `Papers.arxiv_2308_09269.genTimeAvgLyapunov`, `Papers.arxiv_2308_09269.genTimeAvgLyapunov_eq`,
  `Papers.arxiv_2308_09269.ae_tendsto_genFiniteTimeLyapunov`,
  `Papers.arxiv_2308_09269.integral_limUnder_genFiniteTimeLyapunov`,
  `Papers.arxiv_2308_09269.ae_tendsto_genOrbit_zero`: dynamical and ensemble Lyapunov exponents
  $(2p - 1)\ln 2$, SLLN convergence, $p < 1/2$ collapse, transients, and symmetric slopes.
- `Papers.arxiv_2308_09269.measurable_pelikanOrbit`,
  `Papers.arxiv_2308_09269.pelikanOrbit_cocycle`,
  `Papers.arxiv_2308_09269.pelikanTransitionKernel`,
  `Papers.arxiv_2308_09269.invariant_pelikanTransitionKernel_dirac_zero`,
  `Papers.arxiv_2308_09269.invariant_pelikanTransitionKernel_half_dirac`,
  `Papers.arxiv_2308_09269.invariant_pelikanTransitionKernel`,
  `Papers.arxiv_2308_09269.map_pelikanInvariantMeasure_prod_bernoulliStepMeasure`: Bernoulli shift
  cocycle and stationarity of `pelikanInvariantMeasure` and $\delta_0$ (including at $p = 1/2$).
- `Papers.arxiv_2308_09269.centeredBirkhoffSum`,
  `Papers.arxiv_2308_09269.sum_wordProb_centeredBirkhoffSum`,
  `Papers.arxiv_2308_09269.weak_ergodicity_breaking_iff`,
  `Papers.arxiv_2308_09269.pelikanExpect_birkhoffSum_eq`,
  `Papers.arxiv_2308_09269.pelikanExpect_centeredBirkhoffSum_eq_zero`,
  `Papers.arxiv_2308_09269.pelikanExpect_weak_ergodicity_breaking_iff`,
  `Papers.arxiv_2308_09269.pelikanExpect_weak_ergodicity_breaking_witness`,
  `Papers.arxiv_2308_09269.measure_weak_ergodicity_breaking_iff`,
  `Papers.arxiv_2308_09269.uniform_birkhoffSum_one`,
  `Papers.arxiv_2308_09269.uniform_birkhoffMean_ge_half_div`,
  `Papers.arxiv_2308_09269.uniform_weak_ergodicity_breaking_near_half`,
  `Papers.arxiv_2308_09269.tendsto_pelikanMean_half_right`,
  `Papers.arxiv_2308_09269.eventually_uniform_weak_ergodicity_breaking`: centered Birkhoff sums
  $y_{n+1}$, stationary and general-measure characterizations, exact $p = 1$ uniform ergodicity, and
  uniform-ensemble weak ergodicity breaking as $p \to (1/2)^+$.

## Source correspondence

- `rds_arxiv.tex:333-339`, `454-461`: invariant probability measures ($p \neq 1/2$) and critical
  infinite measure at $p = 1/2$.
- `rds_arxiv.tex:549-661`: time- and ensemble-averaged
  Lyapunov exponents, deterministic limits, chaotic transients, and symmetric slopes $s_1 = 1/s_2$.
- `rds_arxiv.tex:669-714`: centered Birkhoff sums $y_{n+1}$ and weak ergodicity
  breaking.
-/

public section

namespace Papers.arxiv_2308_09269

open scoped BigOperators
open MeasureTheory Set

noncomputable section

/-! ### Local logarithmic slopes and branch derivatives -/

/-- Local logarithmic expansion/contraction rate $\ln |T_{\omega}'(x)|$: $\ln 2$ on `true` and
$\ln(1/2)$ on `false`. -/
def pelikanLogSlope (ω : Bool) : ℝ :=
  if ω then Real.log 2 else Real.log (1 / 2)

lemma pelikanLogSlope_def (ω : Bool) :
    pelikanLogSlope ω = if ω then Real.log 2 else Real.log (1 / 2) := by
  unfold pelikanLogSlope; rfl

@[simp]
lemma pelikanLogSlope_true : pelikanLogSlope true = Real.log 2 := by simp [pelikanLogSlope]

@[simp]
lemma pelikanLogSlope_false : pelikanLogSlope false = Real.log (1 / 2) := by simp [pelikanLogSlope]

lemma pelikanLogSlope_false_eq : pelikanLogSlope false = -Real.log 2 := by
  rw [pelikanLogSlope_false, one_div, Real.log_inv]

lemma pelikanLogSlope_eq_ite_sub (ω : Bool) :
    pelikanLogSlope ω = (if ω then (2 : ℝ) else 0) * Real.log 2 - Real.log 2 := by
  cases ω <;> simp [pelikanLogSlope]; ring

/-- On $(0, 1/2) \cup (1/2, 1)$, the expanding branch `pelikanStep true` has derivative $2$. -/
theorem hasDerivAt_pelikanStep_true {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1) :
    HasDerivAt (pelikanStep true) 2 x := by
  rcases hx with hxL | hxR
  · have hev : pelikanStep true =ᶠ[nhds x] fun y : ℝ ↦ 2 * y := by
      filter_upwards [Ioo_mem_nhds hxL.1 hxL.2] with y hy
      rw [pelikanStep_true, pelikanExpand_eq_two_mul (le_of_lt hy.1) hy.2]
    exact (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ) :
      HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x).congr_of_eventuallyEq hev
  · have hev : pelikanStep true =ᶠ[nhds x] fun y : ℝ ↦ 2 * y - 1 := by
      filter_upwards [Ioo_mem_nhds hxR.1 hxR.2] with y hy
      rw [pelikanStep_true, pelikanExpand_eq_two_mul_sub_one (le_of_lt hy.1) hy.2]
    exact (by simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ) :
      HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 x).congr_of_eventuallyEq hev

/-- Everywhere on $\mathbb{R}$, the contracting branch `pelikanStep false` has derivative $1/2$. -/
theorem hasDerivAt_pelikanStep_false (x : ℝ) : HasDerivAt (pelikanStep false) (1 / 2) x := by
  rw [show pelikanStep false = fun y : ℝ ↦ (1 / 2 : ℝ) * y by
    ext y; rw [pelikanStep_false, pelikanContract_apply]; ring]
  simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)

lemma log_abs_deriv_pelikanStep_true : Real.log |(2 : ℝ)| = pelikanLogSlope true := by
  rw [abs_of_pos (by norm_num), pelikanLogSlope_true]

lemma log_abs_deriv_pelikanStep_false : Real.log |(1 / 2 : ℝ)| = pelikanLogSlope false := by
  rw [abs_of_pos (by norm_num), pelikanLogSlope_false]

/-- Derivative and logarithmic slope verification for both branches of `pelikanStep`. -/
theorem hasDerivAt_pelikanStep :
    (∀ x ∈ Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1,
      HasDerivAt (pelikanStep true) 2 x ∧ Real.log |(2 : ℝ)| = pelikanLogSlope true) ∧
    (∀ x : ℝ,
      HasDerivAt (pelikanStep false) (1 / 2) x ∧
        Real.log |(1 / 2 : ℝ)| = pelikanLogSlope false) :=
  ⟨fun _ hx ↦ ⟨hasDerivAt_pelikanStep_true hx, log_abs_deriv_pelikanStep_true⟩,
    fun x ↦ ⟨hasDerivAt_pelikanStep_false x, log_abs_deriv_pelikanStep_false⟩⟩

/-! ### Finite-time Lyapunov exponents along noise sequences -/

/-- Number of expanding steps ($\omega_i = \mathrm{true}$) among the first $n$ iterations. -/
def expandCount (ω : ℕ → Bool) (n : ℕ) : ℕ := ((Finset.range n).filter (fun i ↦ ω i)).card

lemma expandCount_def (ω : ℕ → Bool) (n : ℕ) :
    expandCount ω n = ((Finset.range n).filter (fun i ↦ ω i)).card := by
  unfold expandCount; rfl

@[simp]
lemma expandCount_zero (ω : ℕ → Bool) : expandCount ω 0 = 0 := by simp [expandCount]

lemma expandCount_succ (ω : ℕ → Bool) (n : ℕ) :
    expandCount ω (n + 1) = expandCount ω n + if ω n then 1 else 0 := by
  rw [expandCount_def, expandCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp

lemma expandCount_le (ω : ℕ → Bool) (n : ℕ) : expandCount ω n ≤ n := by
  rw [expandCount_def]; exact (Finset.card_filter_le _ _).trans (by simp)

lemma expandCount_const_true (n : ℕ) : expandCount (fun _ ↦ true) n = n := by simp [expandCount]

lemma expandCount_const_false (n : ℕ) : expandCount (fun _ ↦ false) n = 0 := by simp [expandCount]

/-- Finite-time Lyapunov exponent $\frac{1}{n} \sum_{i=0}^{n-1} \ln |T_{\omega_i}'(x_i)|$ along a
binary noise sequence $\omega : \mathbb{N} \to \mathrm{Bool}$. -/
def finiteTimeLyapunov (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, pelikanLogSlope (ω i)

lemma finiteTimeLyapunov_def (ω : ℕ → Bool) (n : ℕ) :
    finiteTimeLyapunov ω n = (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, pelikanLogSlope (ω i) := by
  unfold finiteTimeLyapunov; rfl

@[simp]
lemma finiteTimeLyapunov_zero (ω : ℕ → Bool) : finiteTimeLyapunov ω 0 = 0 := by
  simp [finiteTimeLyapunov]

private lemma finiteTimeLyapunov_eq_genFiniteTimeLyapunov (ω : ℕ → Bool) (n : ℕ) :
    finiteTimeLyapunov ω n = genFiniteTimeLyapunov 2 ω n := by
  rw [finiteTimeLyapunov_def, genFiniteTimeLyapunov_two]
  simp [pelikanLogSlope]

/-- Exact combinatorial formula for the finite-time Lyapunov exponent in terms of the number
`expandCount ω n` of expanding steps. -/
theorem finiteTimeLyapunov_eq (ω : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    finiteTimeLyapunov ω n = (2 * (expandCount ω n : ℝ) / (n : ℝ) - 1) * Real.log 2 := by
  rw [finiteTimeLyapunov_eq_genFiniteTimeLyapunov,
    genFiniteTimeLyapunov_eq_card (by norm_num) ω hn, expandCount_def]

/-- Deterministic expanding limit ($p = 1$, doubling map $T_1$): $\lambda_t^d = \ln 2$. -/
theorem finiteTimeLyapunov_const_true {n : ℕ} (hn : 1 ≤ n) :
    finiteTimeLyapunov (fun _ ↦ true) n = Real.log 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [finiteTimeLyapunov_eq _ hn, expandCount_const_true]
  field_simp; ring

/-- Deterministic contracting limit ($p = 0$, map $T_2$): $\lambda_t^d = -\ln 2$. -/
theorem finiteTimeLyapunov_const_false {n : ℕ} (hn : 1 ≤ n) :
    finiteTimeLyapunov (fun _ ↦ false) n = -Real.log 2 := by
  rw [finiteTimeLyapunov_eq _ hn, expandCount_const_false]; simp

lemma finiteTimeLyapunov_ge_neg_log_two (ω : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    -Real.log 2 ≤ finiteTimeLyapunov ω n := by
  rw [finiteTimeLyapunov_eq_genFiniteTimeLyapunov]
  exact genFiniteTimeLyapunov_ge_neg_log (by norm_num) ω hn

lemma finiteTimeLyapunov_le_log_two (ω : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    finiteTimeLyapunov ω n ≤ Real.log 2 := by
  rw [finiteTimeLyapunov_eq_genFiniteTimeLyapunov]
  exact genFiniteTimeLyapunov_le_log (by norm_num) ω hn

/-! ### Bernoulli noise law, invariant measures, and critical infinite measure -/

/-- One-step Bernoulli($p$) noise law on `Bool` for $p \in [0, 1]$. -/
def bernoulliStepMeasure (p : ℝ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)

lemma bernoulliStepMeasure_def (p : ℝ) :
    bernoulliStepMeasure p =
      ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p) := by
  unfold bernoulliStepMeasure; rfl

instance instIsProbabilityMeasureBernoulliStepMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliStepMeasure p) := by
  rw [bernoulliStepMeasure_def]; infer_instance

lemma integral_bernoulliStepMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ ω, f ω ∂bernoulliStepMeasure p = p * f true + (1 - p) * f false := by
  rw [bernoulliStepMeasure_def, Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩,
    ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]

/-- Infinite i.i.d. product measure $\varrho_p$ on binary noise sequences
$\mathbb{N} \to \mathrm{Bool}$. -/
def bernoulliProcessMeasure (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliStepMeasure p

lemma bernoulliProcessMeasure_def (p : ℝ) :
    bernoulliProcessMeasure p = Measure.infinitePi fun _ : ℕ ↦ bernoulliStepMeasure p := by
  unfold bernoulliProcessMeasure; rfl

instance instIsProbabilityMeasureBernoulliProcessMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliProcessMeasure p) := by
  rw [bernoulliProcessMeasure_def]; infer_instance

private lemma measurable_tsum_disjoint_genInterval {s : ℝ} (hs : 1 < s) (c : ℕ → ℝ) :
    Measurable fun x ↦ ∑' n : ℕ, (genInterval s n).indicator (fun _ ↦ c n) x := by
  let f : ℕ → ℝ → ℝ := fun N x ↦
    ∑ n ∈ Finset.range N, (genInterval s n).indicator (fun _ ↦ c n) x
  have hf_meas : ∀ N : ℕ, Measurable (f N) := fun N ↦
    Finset.measurable_sum _ fun n _ ↦ measurable_const.indicator (measurableSet_genInterval s n)
  have hlim : Filter.Tendsto f Filter.atTop
      (nhds fun x ↦ ∑' n : ℕ, (genInterval s n).indicator (fun _ ↦ c n) x) := by
    rw [tendsto_pi_nhds]
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · obtain ⟨n, hxn, _⟩ := mem_genInterval_of_mem_Ioo hs hx
      have hnot : ∀ m ≠ n, x ∉ genInterval s m := fun m hmn ↦
        Set.disjoint_left.mp (pairwise_disjoint_genInterval hs hmn.symm) hxn
      have hval : (∑' m : ℕ, (genInterval s m).indicator (fun _ ↦ c m) x) = c n := by
        rw [tsum_eq_single n (fun m hm ↦ by simp [hnot m hm])]; simp [hxn]
      have hev : ∀ᶠ N in Filter.atTop, f N x = c n := by
        refine Filter.eventually_atTop.mpr ⟨n + 1, fun N hN ↦ ?_⟩
        dsimp only [f]
        rw [Finset.sum_eq_single n (fun m _ hm ↦ by simp [hnot m hm])
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
        simp [hxn]
      rw [hval]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have h0 : ∀ m : ℕ, (genInterval s m).indicator (fun _ ↦ c m) x = 0 := fun m ↦
        indicator_of_notMem (fun hm ↦ hx (genInterval_subset_Ioo hs m hm)) _
      simp [f, h0]
  exact measurable_of_tendsto_metrizable hf_meas hlim

lemma measurable_pelikanDensity (p : ℝ) : Measurable (pelikanDensity p) := by
  rw [show pelikanDensity p =
      fun x ↦ ∑' n : ℕ, (genInterval 2 n).indicator (fun _ ↦ pelikanAmplitude p n) x by
    ext x; simp [pelikanDensity_def, genInterval_two]]
  exact measurable_tsum_disjoint_genInterval (by norm_num) (pelikanAmplitude p)

lemma measurable_pelikanCriticalDensity : Measurable pelikanCriticalDensity := by
  rw [show pelikanCriticalDensity =
      fun x ↦ ∑' n : ℕ, (genInterval 2 n).indicator (fun _ ↦ (2 : ℝ) ^ (n + 1) - 1) x by
    ext x; simp [pelikanCriticalDensity_def, genInterval_two]]
  exact measurable_tsum_disjoint_genInterval (by norm_num) fun n ↦ (2 : ℝ) ^ (n + 1) - 1

lemma measurable_genDensity {s : ℝ} (hs : 1 < s) (p : ℝ) : Measurable (genDensity s p) := by
  rw [genDensity_def]; exact measurable_tsum_disjoint_genInterval hs (genAmplitude s p)

lemma measurable_genCriticalDensity {s : ℝ} (hs : 1 < s) : Measurable (genCriticalDensity s) := by
  rw [genCriticalDensity_def]
  exact measurable_tsum_disjoint_genInterval hs (genCriticalAmplitude s)

/-- Critical $\sigma$-finite invariant measure $\rho_{1/2}(x)\,dx$ at $p_c = 1 / 2$
(`rds_arxiv.tex:457-458, 600-601`). -/
def pelikanCriticalMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (pelikanCriticalDensity x)

lemma pelikanCriticalMeasure_def :
    pelikanCriticalMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (pelikanCriticalDensity x) :=
  by unfold pelikanCriticalMeasure; rfl

/-- General critical $\sigma$-finite invariant measure $\rho_{s, 1/2}(x)\,dx$ at $p_c = 1 / 2$ for
symmetric slopes $s_1 = s = 1 / s_2 > 1$ (`rds_arxiv.tex:656-659`). -/
def genCriticalMeasure (s : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (genCriticalDensity s x)

lemma genCriticalMeasure_def (s : ℝ) :
    genCriticalMeasure s = volume.withDensity fun x ↦ ENNReal.ofReal (genCriticalDensity s x) := by
  unfold genCriticalMeasure; rfl

lemma genCriticalMeasure_two : genCriticalMeasure 2 = pelikanCriticalMeasure := by
  rw [genCriticalMeasure_def, pelikanCriticalMeasure_def]
  congr 1; ext x; rw [genCriticalDensity_two]

private lemma lintegral_ofReal_tsum_genInterval {s : ℝ} (hs : 1 < s) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, 0 ≤ c n) :
    ∫⁻ x, ENNReal.ofReal (∑' n : ℕ, (genInterval s n).indicator (fun _ ↦ c n) x) =
      ∑' n : ℕ, ENNReal.ofReal (((s - 1) / s ^ (n + 1)) * c n) := by
  have hind :
      (fun x : ℝ ↦ ENNReal.ofReal (∑' n : ℕ, (genInterval s n).indicator (fun _ ↦ c n) x)) =
        fun x : ℝ ↦ ∑' n : ℕ, (genInterval s n).indicator (fun _ ↦ ENNReal.ofReal (c n)) x := by
    ext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · obtain ⟨n, hxn, _⟩ := mem_genInterval_of_mem_Ioo hs hx
      have hnot : ∀ m ≠ n, x ∉ genInterval s m := fun m hmn ↦
        Set.disjoint_left.mp (pairwise_disjoint_genInterval hs hmn.symm) hxn
      rw [tsum_eq_single n (fun m hm ↦ by simp [hnot m hm]),
        tsum_eq_single n (fun m hm ↦ by simp [hnot m hm])]
      simp [hxn]
    · have hnot : ∀ m : ℕ, x ∉ genInterval s m := fun m hm ↦ hx (genInterval_subset_Ioo hs m hm)
      simp [hnot]
  rw [hind, lintegral_tsum fun n ↦
    (measurable_const.indicator (measurableSet_genInterval s n)).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_indicator_const (measurableSet_genInterval s n), volume_genInterval hs,
    ← ENNReal.ofReal_mul (hc n), mul_comm]

/-- Infinite total mass of `genCriticalMeasure s` for $s > 1$ (`rds_arxiv.tex:656-659`). -/
theorem genCriticalMeasure_univ {s : ℝ} (hs : 1 < s) : genCriticalMeasure s univ = ⊤ := by
  have hs0 : 0 < s := by linarith
  rw [genCriticalMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    genCriticalDensity_def,
    lintegral_ofReal_tsum_genInterval hs _ (genCriticalAmplitude_nonneg hs0.le)]
  have hterm : (fun n : ℕ ↦ ENNReal.ofReal ((s - 1) / s ^ (n + 1) * genCriticalAmplitude s n)) =
      fun n : ℕ ↦ ENNReal.ofReal (1 - s⁻¹ ^ (n + 1)) := by
    ext n; rw [← genCriticalMass_apply, genCriticalMass_eq hs n]
  rw [hterm]
  have hle : ∀ n : ℕ, ENNReal.ofReal (1 - s⁻¹) ≤ ENNReal.ofReal (1 - s⁻¹ ^ (n + 1)) := fun n ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : s⁻¹ ^ (n + 1) ≤ s⁻¹ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (inv_nonneg.mpr hs0.le)
        (pow_le_one₀ (inv_nonneg.mpr hs0.le) (inv_le_one_of_one_le₀ hs.le))
    linarith
  have hne : ENNReal.ofReal (1 - s⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    have hlt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
    linarith
  exact top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hne) ▸
    tsum_le_tsum (Pi.le_def.mpr hle))

/-- Infinite total mass of the critical invariant measure $\rho_{1/2}(x)\,dx$
(`rds_arxiv.tex:457-458, 600-601`). -/
theorem pelikanCriticalMeasure_univ : pelikanCriticalMeasure univ = ⊤ := by
  rw [← genCriticalMeasure_two]
  exact genCriticalMeasure_univ (by norm_num)

/-- Non-integrability of any nonzero constant against the general critical infinite measure
`genCriticalMeasure s` for $s > 1$ (`rds_arxiv.tex:656-659`). -/
theorem not_integrable_const_genCriticalMeasure {s : ℝ} (hs : 1 < s) {c : ℝ} (hc : c ≠ 0) :
    ¬ Integrable (fun _ : ℝ ↦ c) (genCriticalMeasure s) := by
  rw [integrable_const_iff_isFiniteMeasure hc, not_isFiniteMeasure_iff]
  exact genCriticalMeasure_univ hs

/-- Non-integrability of any nonzero constant (such as $\ln 2$ or $-\ln 2$) against the critical
infinite measure `pelikanCriticalMeasure` (`rds_arxiv.tex:600-601`). -/
theorem not_integrable_const_pelikanCriticalMeasure {c : ℝ} (hc : c ≠ 0) :
    ¬ Integrable (fun _ : ℝ ↦ c) pelikanCriticalMeasure := by
  rw [integrable_const_iff_isFiniteMeasure hc, not_isFiniteMeasure_iff]
  exact pelikanCriticalMeasure_univ

/-- Normalizable stationary measure of the Pelikan map for $p \in [0, 1] \setminus \{1 / 2\}$:
the Dirac mass $\delta_0$ for $0 \le p < 1 / 2$, and the absolutely continuous measure
$\rho_p(x)\,dx$ for $1 / 2 < p \le 1$ (`rds_arxiv.tex:333-339`). -/
def pelikanInvariantMeasure (p : ℝ) : Measure ℝ :=
  if p < 1 / 2 then Measure.dirac 0
  else volume.withDensity fun x ↦ ENNReal.ofReal (pelikanDensity p x)

lemma pelikanInvariantMeasure_def (p : ℝ) :
    pelikanInvariantMeasure p =
      if p < 1 / 2 then Measure.dirac 0
      else volume.withDensity fun x ↦ ENNReal.ofReal (pelikanDensity p x) := by
  unfold pelikanInvariantMeasure; rfl

lemma pelikanInvariantMeasure_of_lt {p : ℝ} (hp : p < 1 / 2) :
    pelikanInvariantMeasure p = Measure.dirac 0 := by
  rw [pelikanInvariantMeasure_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd hp hnot)]

lemma pelikanInvariantMeasure_of_gt {p : ℝ} (hp : 1 / 2 < p) :
    pelikanInvariantMeasure p = volume.withDensity fun x ↦ ENNReal.ofReal (pelikanDensity p x) := by
  rw [pelikanInvariantMeasure_def, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hp.le))]

/-- Probability measure normalization of `pelikanInvariantMeasure p` across $p \le 1$ with
$p \neq 1 / 2$. -/
theorem isProbabilityMeasure_pelikanInvariantMeasure {p : ℝ} (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    IsProbabilityMeasure (pelikanInvariantMeasure p) := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · rw [pelikanInvariantMeasure_of_lt hlt]
    infer_instance
  · rw [pelikanInvariantMeasure_of_gt hgt]
    refine ⟨?_⟩
    have hdens : pelikanDensity p =
        fun x ↦ ∑' n : ℕ, (genInterval 2 n).indicator (fun _ ↦ pelikanAmplitude p n) x := by
      ext x; simp [pelikanDensity_def, genInterval_two]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hdens,
      lintegral_ofReal_tsum_genInterval (by norm_num) _ (pelikanAmplitude_nonneg hgt.le hp1)]
    have hterm : (fun n : ℕ ↦ ENNReal.ofReal (((2 : ℝ) - 1) / 2 ^ (n + 1) * pelikanAmplitude p n)) =
        fun n : ℕ ↦ ENNReal.ofReal (pelikanMass p n) := by
      ext n; rw [pelikanMass_apply, inv_pow]; ring_nf
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pelikanMass_nonneg hgt.le hp1 n)
      (hasSum_pelikanMass hgt hp1).summable, tsum_pelikanMass_eq_one hgt hp1, ENNReal.ofReal_one]

lemma integral_pelikanInvariantMeasure_eq_pelikanExpect {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂pelikanInvariantMeasure p = pelikanExpect p g := by
  rw [pelikanInvariantMeasure_of_gt hp0]
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (pelikanDensity p x) :=
    ENNReal.measurable_ofReal.comp (measurable_pelikanDensity p)
  have htop : ∀ᵐ x ∂volume, ENNReal.ofReal (pelikanDensity p x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas htop g]
  have hcongr : (fun x ↦ (ENNReal.ofReal (pelikanDensity p x)).toReal • g x) =
      fun x ↦ pelikanDensity p x * g x := by
    ext x
    rw [ENNReal.toReal_ofReal (pelikanDensity_nonneg hp0.le hp1 x), smul_eq_mul]
  rw [hcongr, pelikanExpect_apply]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
  rw [pelikanDensity_eq_zero_of_notMem p hx, zero_mul]

/-! ### Time-averaged and ensemble-averaged Lyapunov exponents -/

/-- Finite-time Lyapunov exponent $\frac{1}{k} \sum_{i < k} \ln |T_{w_i}'|$ associated with a
finite noise word $w : \mathrm{Fin}\,k \to \mathrm{Bool}$. -/
def finiteTimeLyapunovWord {k : ℕ} (w : Fin k → Bool) : ℝ :=
  (1 / (k : ℝ)) * ∑ i : Fin k, pelikanLogSlope (w i)

lemma finiteTimeLyapunovWord_def {k : ℕ} (w : Fin k → Bool) :
    finiteTimeLyapunovWord w = (1 / (k : ℝ)) * ∑ i : Fin k, pelikanLogSlope (w i) := by
  unfold finiteTimeLyapunovWord; rfl

@[simp]
lemma finiteTimeLyapunovWord_zero (w : Fin 0 → Bool) : finiteTimeLyapunovWord w = 0 := by
  simp [finiteTimeLyapunovWord]

/-- Time-averaged Lyapunov exponent
$\lambda_t = \int \left(\lim_{n \to \infty} \frac{1}{n}\sum_{i=0}^{n-1} \ln |T_{\omega_i}'|\right)
\,d\varrho_p(\omega)$ (`rds_arxiv.tex:552, 556`). -/
def timeAvgLyapunov (p : ℝ) : ℝ :=
  ∫ ω, Filter.limUnder Filter.atTop (fun n : ℕ ↦ finiteTimeLyapunov ω n)
    ∂bernoulliProcessMeasure p

lemma timeAvgLyapunov_def (p : ℝ) :
    timeAvgLyapunov p =
      ∫ ω, Filter.limUnder Filter.atTop (fun n : ℕ ↦ finiteTimeLyapunov ω n)
        ∂bernoulliProcessMeasure p := by
  unfold timeAvgLyapunov; rfl

private lemma ae_tendsto_finiteTimeLyapunov_formula {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂bernoulliProcessMeasure p,
      Filter.Tendsto (fun n : ℕ ↦ finiteTimeLyapunov ω n)
        Filter.atTop (nhds (p * Real.log 2 + (1 - p) * Real.log (1 / 2))) := by
  rw [bernoulliProcessMeasure_def]
  simp_rw [bernoulliStepMeasure_def]
  refine (ae_tendsto_genFiniteTimeLyapunov_bernoulli 2 hp0 hp1).mono fun ω hω ↦ ?_
  simpa only [finiteTimeLyapunov_eq_genFiniteTimeLyapunov, one_div] using hω

/-- Closed-form formula $\lambda_t = (2p - 1)\ln 2$ for $p \in [0, 1]$ (`rds_arxiv.tex:584`). -/
theorem timeAvgLyapunov_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    timeAvgLyapunov p = (2 * p - 1) * Real.log 2 := by
  have hae : ∀ᵐ ω ∂bernoulliProcessMeasure p,
      Filter.limUnder Filter.atTop (fun n : ℕ ↦ finiteTimeLyapunov ω n) =
        p * Real.log 2 + (1 - p) * Real.log (1 / 2) :=
    (ae_tendsto_finiteTimeLyapunov_formula hp0 hp1).mono fun _ hω ↦ hω.limUnder_eq
  rw [timeAvgLyapunov_def, integral_congr_ae hae, integral_const, probReal_univ, one_smul,
    one_div, Real.log_inv]
  ring

lemma timeAvgLyapunov_eq_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    timeAvgLyapunov p = p * Real.log 2 + (1 - p) * Real.log (1 / 2) := by
  rw [timeAvgLyapunov_eq hp0 hp1, one_div, Real.log_inv]; ring

/-- Vanishing of the time-averaged Lyapunov exponent at the critical transition $p_c = 1 / 2$. -/
theorem timeAvgLyapunov_half : timeAvgLyapunov (1 / 2) = 0 := by
  rw [timeAvgLyapunov_eq (by norm_num) (by norm_num)]; norm_num

/-- Positivity of $\lambda_t$ characterizes the chaotic/intermittent regime $p > 1 / 2$ within
$p \in [0, 1]$. -/
theorem timeAvgLyapunov_pos_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < timeAvgLyapunov p ↔ 1 / 2 < p := by
  rw [timeAvgLyapunov_eq hp0 hp1]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨fun h ↦ by nlinarith, fun hp ↦ mul_pos (by linarith) hlog⟩

/-- Negativity of $\lambda_t$ characterizes the globally contracting regime $p < 1 / 2$ within
$p \in [0, 1]$. -/
theorem timeAvgLyapunov_neg_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    timeAvgLyapunov p < 0 ↔ p < 1 / 2 := by
  rw [timeAvgLyapunov_eq hp0 hp1]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨fun h ↦ by nlinarith, fun hp ↦ mul_neg_of_neg_of_pos (by linarith) hlog⟩

private lemma sum_wordProb_mul_coord {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin k) :
    ∑ w : Fin k → Bool, wordProb p w * pelikanLogSlope (w i) = timeAvgLyapunov p := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [← (Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ Bool) i).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
      wordProb_def]
    have hterm :
        ∀ (b : Bool) (w' : Fin m → Bool),
          (∏ j : Fin (m + 1),
            if (Fin.insertNth i b w' : Fin (m + 1) → Bool) j then p else 1 - p) *
              pelikanLogSlope b =
            ((if b then p else 1 - p) * pelikanLogSlope b) * wordProb p w' := by
      intro b w'
      rw [Fin.prod_univ_succAbove
        (fun j : Fin (m + 1) ↦
          if (Fin.insertNth i b w' : Fin (m + 1) → Bool) j then p else 1 - p) i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ← wordProb_def]
      ring
    simp_rw [hterm, ← Finset.mul_sum, sum_wordProb, mul_one, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, pelikanLogSlope_true, pelikanLogSlope_false]
    rw [timeAvgLyapunov_eq_add hp0 hp1]

/-- Exact cylinder-average identity: averaging the finite-time Lyapunov exponent over all $2^k$
Bernoulli($p$) noise words of length $k \ge 1$ equals $\lambda_t$ for $p \in [0, 1]$. -/
theorem sum_wordProb_mul_finiteTimeLyapunovWord {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∑ w : Fin k → Bool, wordProb p w * finiteTimeLyapunovWord w = timeAvgLyapunov p := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [finiteTimeLyapunovWord_def, ← mul_assoc, mul_comm _ (1 / (k : ℝ)), mul_assoc,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hcoord :
      (∑ i : Fin k, ∑ w : Fin k → Bool, wordProb p w * pelikanLogSlope (w i)) =
        ∑ _i : Fin k, timeAvgLyapunov p :=
    Finset.sum_congr rfl fun i _ ↦ sum_wordProb_mul_coord hp0 hp1 i
  rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Strong law of large numbers for finite-time Lyapunov exponents for $p \in [0, 1]$
(`rds_arxiv.tex:556, 584`). -/
theorem ae_tendsto_finiteTimeLyapunov {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂bernoulliProcessMeasure p,
      Filter.Tendsto (fun n : ℕ ↦ finiteTimeLyapunov ω n)
        Filter.atTop (nhds (timeAvgLyapunov p)) := by
  rw [timeAvgLyapunov_eq_add hp0 hp1]
  exact ae_tendsto_finiteTimeLyapunov_formula hp0 hp1

/-- Noise-average identity $\lambda_t = \int \lambda_t(\Omega)\,\varrho_p(\Omega)\,d\Omega$
(`rds_arxiv.tex:552`). -/
theorem integral_limUnder_finiteTimeLyapunov (p : ℝ) :
    ∫ ω, Filter.limUnder Filter.atTop (fun n : ℕ ↦ finiteTimeLyapunov ω n)
        ∂bernoulliProcessMeasure p =
      timeAvgLyapunov p :=
  (timeAvgLyapunov_def p).symm

private lemma pelikanOrbit_mem_Ioo_and_not_dyadic {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hnd : ∀ m k : ℕ, x₀ ≠ (k : ℝ) / (2 : ℝ) ^ m) (ω : ℕ → Bool) (i : ℕ) :
    pelikanOrbit ω i x₀ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ m k : ℕ, pelikanOrbit ω i x₀ ≠ (k : ℝ) / (2 : ℝ) ^ m := by
  induction i with
  | zero => simpa using ⟨hx₀, hnd⟩
  | succ i ih =>
    rcases ih with ⟨hi_mem, hi_nd⟩
    rw [pelikanOrbit_succ]
    cases ω i
    · rw [pelikanStep_false, pelikanContract_apply]
      refine ⟨⟨by linarith [hi_mem.1], by linarith [hi_mem.2]⟩, fun m k h_eq ↦ hi_nd m (2 * k) ?_⟩
      push_cast; rw [eq_div_iff (by positivity)] at h_eq ⊢; linear_combination 2 * h_eq
    · rw [pelikanStep_true]
      have hhalf_ne : pelikanOrbit ω i x₀ ≠ 1 / 2 := by
        have h1 := hi_nd 1 1; norm_num at h1; exact h1
      rcases lt_or_gt_of_ne hhalf_ne with hlt | hgt
      · rw [pelikanExpand_eq_two_mul hi_mem.1.le hlt]
        refine ⟨⟨by linarith [hi_mem.1], by linarith⟩, fun m k h_eq ↦ hi_nd (m + 1) k ?_⟩
        rw [pow_succ']; rw [eq_div_iff (by positivity)] at h_eq ⊢; linear_combination h_eq
      · rw [pelikanExpand_eq_two_mul_sub_one hgt.le hi_mem.2]
        refine ⟨⟨by linarith, by linarith [hi_mem.2]⟩,
          fun m k h_eq ↦ hi_nd (m + 1) (k + 2 ^ m) ?_⟩
        push_cast; rw [pow_succ']
        rw [eq_div_iff (by positivity)] at h_eq ⊢; linear_combination h_eq

/-- Equivalence between `finiteTimeLyapunov ω n` and the actual trajectory-derivative average
$\frac{1}{n} \sum_{i=0}^{n-1} \ln |T_{\omega_i}'(x_i(\omega))|$ (Eq. (8), `rds_arxiv.tex:556`)
for any non-dyadic initial condition $x_0 \in (0, 1)$. -/
theorem finiteTimeLyapunov_eq_deriv_orbit {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hnd : ∀ m k : ℕ, x₀ ≠ (k : ℝ) / (2 : ℝ) ^ m) (ω : ℕ → Bool) (n : ℕ) :
    finiteTimeLyapunov ω n =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        Real.log |deriv (pelikanStep (ω i)) (pelikanOrbit ω i x₀)| := by
  rw [finiteTimeLyapunov_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases pelikanOrbit_mem_Ioo_and_not_dyadic hx₀ hnd ω i with ⟨hi_mem, hi_nd⟩
  cases hω : ω i
  · rw [(hasDerivAt_pelikanStep_false (pelikanOrbit ω i x₀)).deriv,
      log_abs_deriv_pelikanStep_false]
  · have hhalf_ne : pelikanOrbit ω i x₀ ≠ 1 / 2 := by
      have h1 := hi_nd 1 1; norm_num at h1; exact h1
    have hi_split : pelikanOrbit ω i x₀ ∈ Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 := by
      rcases lt_or_gt_of_ne hhalf_ne with hlt | hgt
      · exact Or.inl ⟨hi_mem.1, hlt⟩
      · exact Or.inr ⟨hgt, hi_mem.2⟩
    rw [(hasDerivAt_pelikanStep_true hi_split).deriv, log_abs_deriv_pelikanStep_true]

/-- Almost-sure convergence of the orbit-derivative finite-time Lyapunov exponent to $\lambda_t$
for Lebesgue-a.e. $x_0 \in (0, 1)$ and `bernoulliProcessMeasure p`-a.e. $\omega$
(`rds_arxiv.tex:556, 584`). -/
theorem ae_tendsto_deriv_orbit_lyapunov {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ x₀ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ᵐ ω ∂bernoulliProcessMeasure p,
        Filter.Tendsto
          (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
            Real.log |deriv (pelikanStep (ω i)) (pelikanOrbit ω i x₀)|)
          Filter.atTop (nhds (timeAvgLyapunov p)) := by
  let D : Set ℝ := ⋃ m : ℕ, ⋃ k : ℕ, {(k : ℝ) / (2 : ℝ) ^ m}
  have hD_cnt : D.Countable :=
    Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  have hD_ae : ∀ᵐ x₀ ∂volume, x₀ ∉ D := compl_mem_ae_iff.mpr (hD_cnt.measure_zero volume)
  have hae_x₀ : ∀ᵐ x₀ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      x₀ ∈ Ioo (0 : ℝ) 1 ∧ ∀ m k : ℕ, x₀ ≠ (k : ℝ) / (2 : ℝ) ^ m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hD_ae]
      with x₀ hx₀ hxD
    exact ⟨hx₀, fun m k h_eq ↦ hxD (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨k, h_eq⟩⟩)⟩
  refine hae_x₀.mono fun x₀ ⟨hx₀, hnd⟩ ↦ (ae_tendsto_finiteTimeLyapunov hp0 hp1).mono fun ω hω ↦ ?_
  simpa only [← finiteTimeLyapunov_eq_deriv_orbit hx₀ hnd ω] using hω

/-- Trajectory upper bound $x_n(\omega) \le x_0 \exp(n \lambda_n(\omega))$ for $x_0 \ge 0$. -/
lemma pelikanOrbit_le_mul_exp_finiteTimeLyapunov (ω : ℕ → Bool) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    pelikanOrbit ω n x ≤ x * Real.exp ((n : ℝ) * finiteTimeLyapunov ω n) := by
  rw [← genOrbit_two_half, one_div, finiteTimeLyapunov_eq_genFiniteTimeLyapunov]
  exact genOrbit_le_mul_exp_genFiniteTimeLyapunov (by norm_num) ω n hx

/-- Almost-sure collapse of Pelikan trajectories onto $0$ for $0 \le p < 1 / 2$
(`rds_arxiv.tex:333-335`). -/
theorem ae_tendsto_pelikanOrbit_zero {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p < 1 / 2) {x : ℝ}
    (hx : 0 ≤ x) :
    ∀ᵐ ω ∂bernoulliProcessMeasure p,
      Filter.Tendsto (fun n : ℕ ↦ pelikanOrbit ω n x) Filter.atTop (nhds 0) := by
  rw [bernoulliProcessMeasure_def]
  simp_rw [bernoulliStepMeasure_def]
  refine (ae_tendsto_genOrbit_zero_bernoulli (by norm_num : (1 : ℝ) < 2) hp0 hp12 hx).mono
    fun ω hω ↦ ?_
  simpa only [← one_div, genOrbit_two_half] using hω

/-- Chaotic finite-time transients in $0 < p < 1 / 2$: the all-expanding word of length
$k \ge 1$ has probability $p^k > 0$ and finite-time Lyapunov exponent $\ln 2 > 0$
(`rds_arxiv.tex:615-618`). -/
theorem exists_pos_wordProb_pos_finiteTimeLyapunovWord {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ w : Fin k → Bool,
      0 < wordProb p w ∧ 0 < finiteTimeLyapunovWord w ∧ timeAvgLyapunov p < 0 := by
  refine ⟨fun _ ↦ true, ?_, ?_, ?_⟩
  · rw [wordProb_def]
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_pos hp0 k
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [finiteTimeLyapunovWord_def]
    simp only [pelikanLogSlope_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [show (1 / (k : ℝ)) * ((k : ℝ) * Real.log 2) = Real.log 2 by field_simp]
    exact Real.log_pos (by norm_num)
  · rw [timeAvgLyapunov_eq hp0.le (by linarith)]
    exact mul_neg_of_neg_of_pos (by linarith) (Real.log_pos (by norm_num))

/-- Ensemble-averaged Lyapunov exponent
$\lambda_e = \int \left(\int \ln |T_\omega'(x)|\,\varrho_p(d\omega)\right) d\mu_p(x)$
with respect to the Bernoulli step law and `pelikanInvariantMeasure p` (`\label{eq:le}`,
`rds_arxiv.tex:569`). -/
def ensembleAvgLyapunov (p : ℝ) : ℝ :=
  ∫ _x, (∫ ω, pelikanLogSlope ω ∂bernoulliStepMeasure p) ∂pelikanInvariantMeasure p

lemma ensembleAvgLyapunov_def (p : ℝ) :
    ensembleAvgLyapunov p =
      ∫ _x, (∫ ω, pelikanLogSlope ω ∂bernoulliStepMeasure p) ∂pelikanInvariantMeasure p := by
  unfold ensembleAvgLyapunov; rfl

/-- Closed-form evaluation $\lambda_e = (2p - 1)\ln 2$ for $p \in [0, 1] \setminus \{1 / 2\}$
(`rds_arxiv.tex:598`). -/
theorem ensembleAvgLyapunov_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    ensembleAvgLyapunov p = (2 * p - 1) * Real.log 2 := by
  have : IsProbabilityMeasure (pelikanInvariantMeasure p) :=
    isProbabilityMeasure_pelikanInvariantMeasure hp1 hp
  rw [ensembleAvgLyapunov_def, integral_const, probReal_univ, one_smul,
    integral_bernoulliStepMeasure hp0 hp1, pelikanLogSlope_true, pelikanLogSlope_false,
    one_div, Real.log_inv]
  ring

/-- Equality $\lambda_t = \lambda_e$ of time-averaged and ensemble-averaged Lyapunov exponents
for $p \in [0, 1] \setminus \{1 / 2\}$ (`rds_arxiv.tex:603`). -/
theorem timeAvgLyapunov_eq_ensembleAvgLyapunov {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≠ 1 / 2) : timeAvgLyapunov p = ensembleAvgLyapunov p := by
  rw [timeAvgLyapunov_eq hp0 hp1, ensembleAvgLyapunov_eq hp0 hp1 hp]

/-- Deterministic expanding limit ($p = 1$): $\lambda_e^d = \ln 2$ (`rds_arxiv.tex:632`). -/
theorem ensembleAvgLyapunov_one : ensembleAvgLyapunov 1 = Real.log 2 := by
  rw [ensembleAvgLyapunov_eq (by norm_num) le_rfl (by norm_num)]; ring

/-- Deterministic contracting limit ($p = 0$): $\lambda_e^d = -\ln 2$ (`rds_arxiv.tex:642`). -/
theorem ensembleAvgLyapunov_zero : ensembleAvgLyapunov 0 = -Real.log 2 := by
  rw [ensembleAvgLyapunov_eq le_rfl (by norm_num) (by norm_num)]; ring

/-- Time-averaged Lyapunov exponent
$\lambda_t = \int \left(\lim_{n \to \infty} \frac{1}{n}\sum_{i=0}^{n-1} \ln |T_{\omega_i}'|\right)
\,d\varrho_p(\omega)$ for general reciprocal slopes $s_1 = s = 1 / s_2$ (`rds_arxiv.tex:659`). -/
def genTimeAvgLyapunov (s p : ℝ) : ℝ :=
  ∫ ω, Filter.limUnder Filter.atTop (fun n : ℕ ↦ genFiniteTimeLyapunov s ω n)
    ∂bernoulliProcessMeasure p

lemma genTimeAvgLyapunov_def (s p : ℝ) :
    genTimeAvgLyapunov s p =
      ∫ ω, Filter.limUnder Filter.atTop (fun n : ℕ ↦ genFiniteTimeLyapunov s ω n)
        ∂bernoulliProcessMeasure p := by
  unfold genTimeAvgLyapunov; rfl

lemma genTimeAvgLyapunov_two (p : ℝ) : genTimeAvgLyapunov 2 p = timeAvgLyapunov p := by
  simp_rw [genTimeAvgLyapunov_def, timeAvgLyapunov_def,
    ← finiteTimeLyapunov_eq_genFiniteTimeLyapunov]

private lemma genTimeAvgLyapunov_eq_add (s : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    genTimeAvgLyapunov s p = p * Real.log s + (1 - p) * Real.log s⁻¹ := by
  rw [genTimeAvgLyapunov_def, bernoulliProcessMeasure_def]
  simp_rw [bernoulliStepMeasure_def]
  exact integral_limUnder_genFiniteTimeLyapunov_bernoulli s hp0 hp1

/-- Strong law of large numbers for generalized finite-time Lyapunov exponents under
`bernoulliProcessMeasure p` for $p \in [0, 1]$ (`rds_arxiv.tex:653-661`). -/
theorem ae_tendsto_genFiniteTimeLyapunov (s : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂bernoulliProcessMeasure p,
      Filter.Tendsto (fun n : ℕ ↦ genFiniteTimeLyapunov s ω n)
        Filter.atTop (nhds (genTimeAvgLyapunov s p)) := by
  rw [genTimeAvgLyapunov_eq_add s hp0 hp1, bernoulliProcessMeasure_def]
  simp_rw [bernoulliStepMeasure_def]
  exact ae_tendsto_genFiniteTimeLyapunov_bernoulli s hp0 hp1

/-- Noise-average identity for the generalized symmetric-slope time-averaged Lyapunov exponent
(`rds_arxiv.tex:552, 659`). -/
theorem integral_limUnder_genFiniteTimeLyapunov (s : ℝ) (p : ℝ) :
    ∫ ω, Filter.limUnder Filter.atTop (fun n : ℕ ↦ genFiniteTimeLyapunov s ω n)
        ∂bernoulliProcessMeasure p =
      genTimeAvgLyapunov s p :=
  (genTimeAvgLyapunov_def s p).symm

/-- Closed-form identity $\lambda_t = (2p - 1)\ln s$ for symmetric slopes $s_1 = s = 1 / s_2$
with $s > 0$ and $p \in [0, 1]$ (`rds_arxiv.tex:659`). -/
theorem genTimeAvgLyapunov_eq {s : ℝ} (hs : 0 < s) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    genTimeAvgLyapunov s p = (2 * p - 1) * Real.log s := by
  rw [genTimeAvgLyapunov_eq_add s hp0 hp1, ← one_div, Real.log_div one_ne_zero hs.ne',
    Real.log_one]
  ring

/-- Vanishing of the symmetric-slope Lyapunov exponent at $p = 1 / 2$ (`rds_arxiv.tex:657-659`). -/
theorem genTimeAvgLyapunov_half {s : ℝ} (hs : 0 < s) :
    genTimeAvgLyapunov s (1 / 2) = 0 := by
  rw [genTimeAvgLyapunov_eq hs (by norm_num) (by norm_num)]; norm_num

/-- Positivity characterization $\lambda_t > 0 \iff 1 / 2 < p$ for general symmetric slopes
$s > 1$ and $p \in [0, 1]$ (`rds_arxiv.tex:657-659`). -/
theorem genTimeAvgLyapunov_pos_iff {s : ℝ} (hs : 1 < s) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < genTimeAvgLyapunov s p ↔ 1 / 2 < p := by
  rw [genTimeAvgLyapunov_eq (by linarith) hp0 hp1]
  have hlog : 0 < Real.log s := Real.log_pos hs
  exact ⟨fun h ↦ by nlinarith, fun hp ↦ mul_pos (by linarith) hlog⟩

/-- Negativity characterization $\lambda_t < 0 \iff p < 1 / 2$ for general symmetric slopes
$s > 1$ and $p \in [0, 1]$ (`rds_arxiv.tex:657-659`). -/
theorem genTimeAvgLyapunov_neg_iff {s : ℝ} (hs : 1 < s) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    genTimeAvgLyapunov s p < 0 ↔ p < 1 / 2 := by
  rw [genTimeAvgLyapunov_eq (by linarith) hp0 hp1]
  have hlog : 0 < Real.log s := Real.log_pos hs
  exact ⟨fun h ↦ by nlinarith, fun hp ↦ mul_neg_of_neg_of_pos (by linarith) hlog⟩

/-- Almost-sure collapse of generalized symmetric-slope trajectories onto $0$ under
`bernoulliProcessMeasure p` when $s > 1$ and $0 \le p < 1 / 2$ (`rds_arxiv.tex:653-661`). -/
theorem ae_tendsto_genOrbit_zero {s p : ℝ} (hs : 1 < s) (hp0 : 0 ≤ p) (hp12 : p < 1 / 2) {x : ℝ}
    (hx : 0 ≤ x) :
    ∀ᵐ ω ∂bernoulliProcessMeasure p,
      Filter.Tendsto (fun n : ℕ ↦ genOrbit s s⁻¹ ω n x) Filter.atTop (nhds 0) := by
  rw [bernoulliProcessMeasure_def]
  simp_rw [bernoulliStepMeasure_def]
  exact ae_tendsto_genOrbit_zero_bernoulli hs hp0 hp12 hx

/-! ### Shift-cocycle structure and Markov transition-kernel invariance -/

private lemma shift_iterate_apply (s : ℕ) (ω : ℕ → Bool) :
    (fun (σ : ℕ → Bool) (i : ℕ) ↦ σ (i + 1))^[s] ω = fun i ↦ ω (i + s) := by
  induction s generalizing ω with
  | zero => ext i; simp
  | succ s ih => rw [Function.iterate_succ_apply', ih]; ext i; simp only [add_assoc, add_comm 1 s]

/-- Joint measurability of the one-step Pelikan transition map $(x, b) \mapsto T_b(x)$. -/
lemma measurable_pelikanStep_prod : Measurable (fun q : ℝ × Bool ↦ pelikanStep q.2 q.1) := by
  rw [show (fun q : ℝ × Bool ↦ pelikanStep q.2 q.1) =
      fun q : ℝ × Bool ↦ if q.2 = true then pelikanExpand q.1 else pelikanContract q.1 by
    ext ⟨x, b⟩; cases b <;> simp]
  exact (measurable_pelikanExpand.comp measurable_fst).ite
    ((measurableSet_singleton true).preimage measurable_snd)
    (measurable_pelikanContract.comp measurable_fst)

/-- Joint measurability of the $t$-step Pelikan trajectory $(\omega, x) \mapsto x_t(\omega, x)$. -/
theorem measurable_pelikanOrbit (t : ℕ) :
    Measurable (fun q : (ℕ → Bool) × ℝ ↦ pelikanOrbit q.1 t q.2) := by
  induction t with
  | zero => simpa using measurable_snd
  | succ t ih =>
    rw [show (fun q : (ℕ → Bool) × ℝ ↦ pelikanOrbit q.1 (t + 1) q.2) =
        fun q : (ℕ → Bool) × ℝ ↦ if q.1 t = true then pelikanExpand (pelikanOrbit q.1 t q.2)
          else pelikanContract (pelikanOrbit q.1 t q.2) by
      ext ⟨ω, x⟩; rw [pelikanOrbit_succ]; cases h : ω t <;> simp [h]]
    exact (measurable_pelikanExpand.comp ih).ite
      ((measurableSet_singleton true).preimage ((measurable_pi_apply t).comp measurable_fst))
      (measurable_pelikanContract.comp ih)

/-- Cocycle identity of `pelikanOrbit` over the one-sided Bernoulli shift
$\theta(\omega)(i) = \omega(i + 1)$ (`rds_arxiv.tex:534-545`). -/
theorem pelikanOrbit_cocycle (t s : ℕ) (ω : ℕ → Bool) (x : ℝ) :
    pelikanOrbit ω (t + s) x =
      pelikanOrbit ((fun (σ : ℕ → Bool) (i : ℕ) ↦ σ (i + 1))^[s] ω) t (pelikanOrbit ω s x) := by
  rw [pelikanOrbit_add, shift_iterate_apply]

/-- Markov transition kernel of the Pelikan random dynamical system sending $x \in \mathbb{R}$ to
$p\,\delta_{T_1(x)} + (1 - p)\,\delta_{T_2(x)}$ (`rds_arxiv.tex:306-312`). -/
def pelikanTransitionKernel (p : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  ProbabilityTheory.randomMapKernel (bernoulliStepMeasure p)
    (fun q : ℝ × Bool ↦ pelikanStep q.2 q.1) measurable_pelikanStep_prod

lemma pelikanTransitionKernel_def (p : ℝ) :
    pelikanTransitionKernel p =
      ProbabilityTheory.randomMapKernel (bernoulliStepMeasure p)
        (fun q : ℝ × Bool ↦ pelikanStep q.2 q.1) measurable_pelikanStep_prod := by
  unfold pelikanTransitionKernel; rfl

@[simp]
lemma pelikanTransitionKernel_apply (p x : ℝ) :
    pelikanTransitionKernel p x = (bernoulliStepMeasure p).map (fun b ↦ pelikanStep b x) := by
  rw [pelikanTransitionKernel_def, ProbabilityTheory.randomMapKernel_apply]

instance instIsMarkovKernelPelikanTransitionKernel (p : ℝ) :
    ProbabilityTheory.IsMarkovKernel (pelikanTransitionKernel p) := by
  rw [pelikanTransitionKernel_def]; infer_instance

/-- Consistency between `pelikanTransitionKernel p` and pushing forward `bernoulliProcessMeasure p`
along the one-step Pelikan orbit `fun q ↦ pelikanOrbit q.2 1 q.1`. -/
theorem pelikanTransitionKernel_eq_oneStepOrbit (p : ℝ) :
    pelikanTransitionKernel p =
      ProbabilityTheory.randomMapKernel (bernoulliProcessMeasure p)
        (fun q : ℝ × (ℕ → Bool) ↦ pelikanOrbit q.2 1 q.1)
        ((measurable_pelikanOrbit 1).comp measurable_swap) := by
  ext x s hs
  rw [pelikanTransitionKernel_def,
    ProbabilityTheory.randomMapKernel_apply_measurableSet _ _ _ x hs,
    ProbabilityTheory.randomMapKernel_apply_measurableSet _ _ _ x hs]
  have hset : {ω : ℕ → Bool | pelikanOrbit ω 1 x ∈ s} =
      (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {b : Bool | pelikanStep b x ∈ s} := by
    ext ω; simp [pelikanOrbit_succ]
  have hmap : (bernoulliProcessMeasure p).map (fun ω : ℕ → Bool ↦ ω 0) =
      bernoulliStepMeasure p := by
    rw [bernoulliProcessMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliStepMeasure p) 0
  rw [hset, ← hmap, Measure.map_apply (measurable_pi_apply 0)
    ((measurable_of_countable (fun b : Bool ↦ pelikanStep b x)) hs)]

private lemma invariant_pelikanTransitionKernel_of_integral (p : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (h : ∀ g : BoundedContinuousFunction ℝ ℝ,
      (∫ x, ∫ y, g y ∂pelikanTransitionKernel p x ∂μ) = ∫ x, g x ∂μ) :
    (pelikanTransitionKernel p).Invariant μ := by
  let μprob : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  change (pelikanTransitionKernel p).Invariant (μprob : Measure ℝ)
  rw [← ProbabilityTheory.isFixedPt_bindProbMeasure_iff (pelikanTransitionKernel p) μprob,
    Function.IsFixedPt, ← ProbabilityMeasure.toMeasure_injective.eq_iff]
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  rw [ProbabilityTheory.integral_bindProbMeasure_bcf]
  exact h g

/-- Stationarity of $\delta_0$ for `pelikanTransitionKernel p` across all $p \in [0, 1]$, including
the critical parameter $p = 1 / 2$ (`rds_arxiv.tex:333-339, 454-458`). -/
theorem invariant_pelikanTransitionKernel_dirac_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (pelikanTransitionKernel p).Invariant (Measure.dirac 0) := by
  refine invariant_pelikanTransitionKernel_of_integral p (Measure.dirac 0) fun g ↦ ?_
  rw [integral_dirac, integral_dirac, pelikanTransitionKernel_def,
    ProbabilityTheory.integral_randomMapKernel_bcf, integral_bernoulliStepMeasure hp0 hp1,
    pelikanStep_true, pelikanStep_false, pelikanExpand_zero, pelikanContract_zero]
  ring

/-- At $p = 1 / 2$, $\delta_0$ is an invariant probability measure alongside the infinite critical
density (`rds_arxiv.tex:454-458`). -/
theorem invariant_pelikanTransitionKernel_half_dirac :
    (pelikanTransitionKernel (1 / 2)).Invariant (Measure.dirac 0) :=
  invariant_pelikanTransitionKernel_dirac_zero (by norm_num) (by norm_num)

/-- Stationarity of `pelikanInvariantMeasure p` for `pelikanTransitionKernel p` across
$p \in [0, 1] \setminus \{1 / 2\}$ (`rds_arxiv.tex:333-339`). -/
theorem invariant_pelikanTransitionKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≠ 1 / 2) :
    (pelikanTransitionKernel p).Invariant (pelikanInvariantMeasure p) := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · rw [pelikanInvariantMeasure_of_lt hlt]
    exact invariant_pelikanTransitionKernel_dirac_zero hp0 hp1
  · have : IsProbabilityMeasure (pelikanInvariantMeasure p) :=
      isProbabilityMeasure_pelikanInvariantMeasure hp1 hp
    refine invariant_pelikanTransitionKernel_of_integral p (pelikanInvariantMeasure p) fun g ↦ ?_
    have hkernel : ∀ x : ℝ,
        (∫ y, g y ∂pelikanTransitionKernel p x) = pelikanExpectOp p g x := fun x ↦ by
      rw [pelikanTransitionKernel_def, ProbabilityTheory.integral_randomMapKernel_bcf,
        integral_bernoulliStepMeasure hp0 hp1, pelikanStep_true, pelikanStep_false,
        pelikanExpectOp_apply]
    simp_rw [hkernel, integral_pelikanInvariantMeasure_eq_pelikanExpect hgt hp1]
    exact pelikanExpect_pelikanExpectOp hgt hp1 g.continuous.measurable
      ⟨‖g‖, fun x _ ↦ g.norm_coe_le_norm x⟩

/-- Equivalent product-pushforward stationarity `(μ_p × ϱ_p^1)_* Φ = μ_p` for
`pelikanInvariantMeasure p` via `ProbabilityTheory.randomMapKernel_invariant_iff`
(`rds_arxiv.tex:333-339`). -/
theorem map_pelikanInvariantMeasure_prod_bernoulliStepMeasure {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    ((pelikanInvariantMeasure p).prod (bernoulliStepMeasure p)).map
      (fun q : ℝ × Bool ↦ pelikanStep q.2 q.1) = pelikanInvariantMeasure p := by
  have : IsProbabilityMeasure (pelikanInvariantMeasure p) :=
    isProbabilityMeasure_pelikanInvariantMeasure hp1 hp
  rw [← ProbabilityTheory.randomMapKernel_invariant_iff (bernoulliStepMeasure p)
    (fun q : ℝ × Bool ↦ pelikanStep q.2 q.1) measurable_pelikanStep_prod]
  exact invariant_pelikanTransitionKernel hp0 hp1 hp

/-! ### Ergodic properties and centered Birkhoff sums -/

private lemma nat_succ_iterate_zero (n : ℕ) : (fun k : ℕ ↦ k + 1)^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]

/-- Centered Birkhoff sum $y_n = \sum_{k=0}^{n-1} (x_k - \mu)$ of a real sequence
$x : \mathbb{N} \to \mathbb{R}$ relative to a reference mean $\mu \in \mathbb{R}$, realized via
Mathlib's `birkhoffSum` (`rds_arxiv.tex:677`). -/
def centeredBirkhoffSum (x : ℕ → ℝ) (μ : ℝ) (n : ℕ) : ℝ :=
  birkhoffSum (fun k ↦ k + 1) (fun k ↦ x k - μ) n 0

lemma centeredBirkhoffSum_def (x : ℕ → ℝ) (μ : ℝ) (n : ℕ) :
    centeredBirkhoffSum x μ n = birkhoffSum (fun k ↦ k + 1) (fun k ↦ x k - μ) n 0 := by
  unfold centeredBirkhoffSum; rfl

@[simp]
lemma centeredBirkhoffSum_zero (x : ℕ → ℝ) (μ : ℝ) : centeredBirkhoffSum x μ 0 = 0 := by
  simp [centeredBirkhoffSum]

/-- Recurrence $y_{n+1} = y_n + x_n - \mu$ for the centered Birkhoff sum. -/
theorem centeredBirkhoffSum_succ (x : ℕ → ℝ) (μ : ℝ) (n : ℕ) :
    centeredBirkhoffSum x μ (n + 1) = centeredBirkhoffSum x μ n + (x n - μ) := by
  rw [centeredBirkhoffSum_def, centeredBirkhoffSum_def, birkhoffSum_succ_apply,
    nat_succ_iterate_zero]

/-- Decomposition $y_n = \sum_{k=0}^{n-1} x_k - n \mu$ of the centered Birkhoff sum. -/
theorem centeredBirkhoffSum_eq_sum_sub (x : ℕ → ℝ) (μ : ℝ) (n : ℕ) :
    centeredBirkhoffSum x μ n = (∑ k ∈ Finset.range n, x k) - (n : ℝ) * μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [centeredBirkhoffSum_succ, ih, Finset.sum_range_succ, Nat.cast_succ]
    ring

/-- Noise-ensemble expectation identity for centered Birkhoff sums along finite Pelikan
trajectories (`rds_arxiv.tex:683`):
$\langle y_n \rangle = \langle \sum_{k=0}^{n-1} x_k \rangle - n \mu$. -/
theorem sum_wordProb_centeredBirkhoffSum (p : ℝ) (n : ℕ) (μ x₀ : ℝ) :
    (∑ w : Fin n → Bool, wordProb p w *
      centeredBirkhoffSum
        (fun k ↦ if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0)
        μ n) =
    (∑ w : Fin n → Bool, wordProb p w *
      ∑ k ∈ Finset.range n,
        if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0) -
      (n : ℝ) * μ := by
  simp_rw [centeredBirkhoffSum_eq_sum_sub, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_wordProb, one_mul]

/-- Weak ergodicity breaking criterion along finite Pelikan trajectories starting from $x_0$
(`rds_arxiv.tex:692-695`): for $n \ge 1$, the noise-averaged centered Birkhoff sum
$\langle y_{n+1} \rangle$ is nonzero if and only if the time-averaged Birkhoff mean
$\frac{1}{n} \langle \sum_{k=0}^{n-1} x_k \rangle$ differs from $\mu$. -/
theorem weak_ergodicity_breaking_iff {n : ℕ} (hn : 1 ≤ n) (p μ x₀ : ℝ) :
    (∑ w : Fin n → Bool, wordProb p w *
      centeredBirkhoffSum
        (fun k ↦ if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0)
        μ n) ≠ 0 ↔
    (1 / (n : ℝ)) *
      (∑ w : Fin n → Bool, wordProb p w *
        ∑ k ∈ Finset.range n,
          if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0) ≠
      μ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_wordProb_centeredBirkhoffSum, one_div, ne_eq, ne_eq, sub_eq_zero,
    inv_mul_eq_iff_eq_mul₀ hn0, eq_comm]

private def wordSplitEquiv {n k : ℕ} (hk : k ≤ n) :
    (Fin k → Bool) × (Fin (n - k) → Bool) ≃ (Fin n → Bool) where
  toFun q := (Fin.append q.1 q.2) ∘ (finCongr (Nat.add_sub_cancel' hk)).symm
  invFun w :=
    (fun i ↦ w (finCongr (Nat.add_sub_cancel' hk) (Fin.castAdd (n - k) i)),
      fun j ↦ w (finCongr (Nat.add_sub_cancel' hk) (Fin.natAdd k j)))
  left_inv q := by ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv w := by
    ext m
    dsimp only [Function.comp_apply]
    conv_rhs => rw [← (finCongr (Nat.add_sub_cancel' hk)).apply_symm_apply m]
    generalize (finCongr (Nat.add_sub_cancel' hk)).symm m = a
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a <;> simp [Fin.append_left, Fin.append_right]

private lemma take_wordSplitEquiv {n k : ℕ} (hk : k ≤ n) (u : Fin k → Bool)
    (v : Fin (n - k) → Bool) :
    Fin.take k hk (wordSplitEquiv hk (u, v)) = u := by
  ext i
  simp only [Fin.take_apply, wordSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply]
  have hcast :
      (finCongr (Nat.add_sub_cancel' hk)).symm (Fin.castLE hk i) = Fin.castAdd (n - k) i := by
    ext; simp
  rw [hcast, Fin.append_left]

private lemma wordProb_wordSplitEquiv (p : ℝ) {n k : ℕ} (hk : k ≤ n) (u : Fin k → Bool)
    (v : Fin (n - k) → Bool) :
    wordProb p (wordSplitEquiv hk (u, v)) = wordProb p u * wordProb p v := by
  rw [wordProb_def, wordProb_def, wordProb_def]
  let σ : Fin (k + (n - k)) ≃ Fin n := finCongr (Nat.add_sub_cancel' hk)
  have hσ : (∏ i : Fin n, if wordSplitEquiv hk (u, v) i then p else 1 - p) =
      ∏ a : Fin (k + (n - k)), if Fin.append u v a then p else 1 - p :=
    (Fintype.prod_equiv σ _ _ fun a ↦ by simp [wordSplitEquiv, σ]).symm
  rw [hσ, ← Fintype.prod_equiv finSumFinEquiv
      (fun s : Fin k ⊕ Fin (n - k) ↦ if Fin.append u v (finSumFinEquiv s) then p else 1 - p)
      (fun a : Fin (k + (n - k)) ↦ if Fin.append u v a then p else 1 - p) (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · rw [finSumFinEquiv_apply_left, Fin.append_left]
  · rw [finSumFinEquiv_apply_right, Fin.append_right]

private lemma sum_wordProb_mul_take {n k : ℕ} (hk : k ≤ n) (p : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    ∑ w : Fin n → Bool, wordProb p w * g (pelikanWordOrbit (Fin.take k hk w) x₀) =
      (pelikanExpectOp p)^[k] g x₀ := by
  rw [← (wordSplitEquiv hk).sum_comp]
  simp only [Fintype.sum_prod_type, take_wordSplitEquiv, wordProb_wordSplitEquiv]
  have hterm : ∀ u : Fin k → Bool,
      (∑ v : Fin (n - k) → Bool, wordProb p u * wordProb p v * g (pelikanWordOrbit u x₀)) =
        wordProb p u * g (pelikanWordOrbit u x₀) := fun u ↦ by
    simp_rw [mul_right_comm (wordProb p u), ← Finset.mul_sum, sum_wordProb, mul_one]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← iterate_pelikanExpectOp_eq_sum]

private lemma sum_wordProb_birkhoff_eq_sum_iterate (p : ℝ) (n : ℕ) (x₀ : ℝ) :
    (∑ w : Fin n → Bool, wordProb p w *
      ∑ k ∈ Finset.range n,
        if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0) =
      ∑ k ∈ Finset.range n, (pelikanExpectOp p)^[k] id x₀ := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have heq :
      (∑ w : Fin n → Bool, wordProb p w *
        if hk' : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk') w) x₀ else 0) =
      ∑ w : Fin n → Bool, wordProb p w * id (pelikanWordOrbit (Fin.take k hkn.le w) x₀) :=
    Finset.sum_congr rfl fun w _ ↦ by simp [hkn]
  rw [heq, sum_wordProb_mul_take hkn.le]

private lemma measurable_pelikanExpectOp_id (p : ℝ) (k : ℕ) :
    Measurable ((pelikanExpectOp p)^[k] id) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih =>
    have heq : (pelikanExpectOp p)^[k + 1] id = fun x ↦
        p * ((pelikanExpectOp p)^[k] id) (pelikanExpand x) +
          (1 - p) * ((pelikanExpectOp p)^[k] id) (pelikanContract x) :=
      funext fun _ ↦ by rw [Function.iterate_succ_apply', pelikanExpectOp_apply]
    rw [heq]
    exact (measurable_const.mul (ih.comp measurable_pelikanExpand)).add
      (measurable_const.mul (ih.comp measurable_pelikanContract))

private lemma iterate_pelikanExpectOp_id_mem_Ico {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    ∀ x ∈ Ico (0 : ℝ) 1, (pelikanExpectOp p)^[k] id x ∈ Ico (0 : ℝ) 1 := by
  induction k with
  | zero => exact fun _ hx ↦ hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', pelikanExpectOp_apply]
    have hex := ih _ (pelikanExpand_mem_Ico x)
    have hco := ih _ (pelikanContract_mem_Ico hx)
    have h1p : 0 ≤ 1 - p := by linarith
    refine ⟨add_nonneg (mul_nonneg hp0 hex.1) (mul_nonneg h1p hco.1), ?_⟩
    have hsum : p * (pelikanExpectOp p)^[k] id (pelikanExpand x) +
        (1 - p) * (pelikanExpectOp p)^[k] id (pelikanContract x) < p * 1 + (1 - p) * 1 := by
      rcases eq_or_lt_of_le hp0 with rfl | hp_pos
      · simp only [zero_mul, zero_add, sub_zero, one_mul]; exact hco.2
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hex.2 hp_pos)
          (mul_le_mul_of_nonneg_left hco.2.le h1p)
    linarith

private lemma abs_iterate_pelikanExpectOp_le_one_Ico {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : |(pelikanExpectOp p)^[k] id x| ≤ 1 := by
  have h := iterate_pelikanExpectOp_id_mem_Ico hp0 hp1 k x hx; rw [abs_of_nonneg h.1]; exact h.2.le

private lemma abs_sum_iterate_pelikanExpectOp_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    |∑ k ∈ Finset.range n, (pelikanExpectOp p)^[k] id x| ≤ (n : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ abs_iterate_pelikanExpectOp_le_one_Ico hp0 hp1 k hx).trans ?_)
  simp

private lemma integrableOn_iterate_pelikanExpectOp_id {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k : ℕ) : IntegrableOn ((pelikanExpectOp p)^[k] id) (Ioo (0 : ℝ) 1) := by
  have h_fin : volume (Ioo (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine (integrableOn_const h_fin : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) _).mono'
    (measurable_pelikanExpectOp_id p k).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
  simpa [Real.norm_eq_abs] using
    abs_iterate_pelikanExpectOp_le_one_Ico hp0 hp1 k (Ioo_subset_Ico_self hx)

/-- Combined noise-and-stationary-ensemble expectation of the $n$-step Birkhoff sum equals
$n \langle x \rangle$ for $1 / 2 < p \le 1$ (`rds_arxiv.tex:687-688`). -/
theorem pelikanExpect_birkhoffSum_eq {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (n : ℕ) :
    pelikanExpect p (fun x₀ ↦
      ∑ w : Fin n → Bool, wordProb p w *
        ∑ k ∈ Finset.range n,
          if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0) =
      (n : ℝ) * pelikanMean p := by
  rw [pelikanExpect_congr fun x₀ _ ↦ sum_wordProb_birkhoff_eq_sum_iterate p n x₀,
    pelikanExpect_finsetSum hp0 hp1 (Finset.range n) (fun k _ ↦ measurable_pelikanExpectOp_id p k)
      (fun k _ ↦ ⟨1, fun x hx ↦
        abs_iterate_pelikanExpectOp_le_one_Ico (by linarith) hp1 k (Ioo_subset_Ico_self hx)⟩)]
  have hid_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |id x| ≤ M := ⟨1, fun x hx ↦ by
    simpa [abs_of_nonneg hx.1.le] using hx.2.le⟩
  have hterm : ∀ k ∈ Finset.range n,
      pelikanExpect p ((pelikanExpectOp p)^[k] id) = pelikanMean p := fun k _ ↦ by
    rw [pelikanExpect_iterate_pelikanExpectOp hp0 hp1 measurable_id hid_bdd k, pelikanMean_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Combined noise-and-stationary-ensemble expectation of $y_n$ against $\mu$ for $1 / 2 < p \le 1$
(`rds_arxiv.tex:683`). -/
theorem pelikanExpect_centeredBirkhoffSum_eq {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    (n : ℕ) (μ : ℝ) :
    pelikanExpect p (fun x₀ ↦
      ∑ w : Fin n → Bool, wordProb p w *
        centeredBirkhoffSum
          (fun k ↦ if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀
            else 0)
          μ n) =
      pelikanExpect p (fun x₀ ↦
        ∑ w : Fin n → Bool, wordProb p w *
          ∑ k ∈ Finset.range n,
            if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0) -
        (n : ℝ) * μ := by
  rw [pelikanExpect_congr fun x₀ _ ↦ by
      rw [sum_wordProb_centeredBirkhoffSum, sum_wordProb_birkhoff_eq_sum_iterate],
    pelikanExpect_sub hp0 hp1
      (Finset.measurable_sum _ fun k _ ↦ measurable_pelikanExpectOp_id p k)
      ⟨(n : ℝ), fun x hx ↦ abs_sum_iterate_pelikanExpectOp_le (by linarith) hp1 n
        (Ioo_subset_Ico_self hx)⟩
      measurable_const ⟨|(n : ℝ) * μ|, fun _ _ ↦ le_rfl⟩,
    pelikanExpect_const hp0 hp1 ((n : ℝ) * μ)]
  congr 1
  exact pelikanExpect_congr fun x₀ _ ↦ (sum_wordProb_birkhoff_eq_sum_iterate p n x₀).symm

/-- Vanishing of the stationary-ensemble centered Birkhoff expectation relative to `pelikanMean p`
in the normalizable regime $1 / 2 < p \le 1$. -/
theorem pelikanExpect_centeredBirkhoffSum_eq_zero {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    (n : ℕ) :
    pelikanExpect p (fun x₀ ↦
      ∑ w : Fin n → Bool, wordProb p w *
        centeredBirkhoffSum
          (fun k ↦ if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀
            else 0)
          (pelikanMean p) n) = 0 := by
  rw [pelikanExpect_centeredBirkhoffSum_eq hp0 hp1 n (pelikanMean p),
    pelikanExpect_birkhoffSum_eq hp0 hp1 n, sub_self]

/-- Weak ergodicity breaking criterion for the combined noise-and-ensemble average relative to an
arbitrary reference mean $\mu$ (`rds_arxiv.tex:692-695`): for $n \ge 1$ and $1 / 2 < p \le 1$,
$\langle y_{n+1} \rangle \neq 0$ if and only if
$\frac{1}{n} \langle \sum_{k=0}^{n-1} x_k \rangle \neq \mu$. -/
theorem pelikanExpect_weak_ergodicity_breaking_iff {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) :
    pelikanExpect p (fun x₀ ↦
      ∑ w : Fin n → Bool, wordProb p w *
        centeredBirkhoffSum
          (fun k ↦ if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀
            else 0)
          μ n) ≠ 0 ↔
    (1 / (n : ℝ)) *
      pelikanExpect p (fun x₀ ↦
        ∑ w : Fin n → Bool, wordProb p w *
          ∑ k ∈ Finset.range n,
            if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0) ≠
      μ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pelikanExpect_centeredBirkhoffSum_eq hp0 hp1 n μ, one_div, ne_eq, ne_eq,
    sub_eq_zero, inv_mul_eq_iff_eq_mul₀ hn0, eq_comm]

/-- Non-vacuity witness for `pelikanExpect_weak_ergodicity_breaking_iff` at $p = 3 / 4, n = 1$:
both sides hold at $\mu = 0$ and both sides are falsified at $\mu = \mathrm{pelikanMean}(3 / 4)$. -/
theorem pelikanExpect_weak_ergodicity_breaking_witness :
    (pelikanExpect (3 / 4) (fun x₀ ↦
      ∑ w : Fin 1 → Bool, wordProb (3 / 4) w *
        centeredBirkhoffSum
          (fun k ↦ if hk : k < 1 then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀
            else 0)
          0 1) ≠ 0 ∧
     (1 / ((1 : ℕ) : ℝ)) *
      pelikanExpect (3 / 4) (fun x₀ ↦
        ∑ w : Fin 1 → Bool, wordProb (3 / 4) w *
          ∑ k ∈ Finset.range 1,
            if hk : k < 1 then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0) ≠
      0) ∧
    (pelikanExpect (3 / 4) (fun x₀ ↦
      ∑ w : Fin 1 → Bool, wordProb (3 / 4) w *
        centeredBirkhoffSum
          (fun k ↦ if hk : k < 1 then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀
            else 0)
          (pelikanMean (3 / 4)) 1) = 0 ∧
     (1 / ((1 : ℕ) : ℝ)) *
      pelikanExpect (3 / 4) (fun x₀ ↦
        ∑ w : Fin 1 → Bool, wordProb (3 / 4) w *
          ∑ k ∈ Finset.range 1,
            if hk : k < 1 then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0) =
      pelikanMean (3 / 4)) := by
  have hmean : pelikanMean (3 / 4) ≠ 0 := by
    rw [pelikanMean_eq (by norm_num) (by norm_num)]; norm_num
  have h_sum1 := pelikanExpect_birkhoffSum_eq (p := 3 / 4) (by norm_num) (by norm_num) 1
  rw [Nat.cast_one, one_mul] at h_sum1
  refine ⟨⟨(pelikanExpect_weak_ergodicity_breaking_iff (by norm_num) (by norm_num) le_rfl 0).mpr
      ?_, ?_⟩,
    pelikanExpect_centeredBirkhoffSum_eq_zero (by norm_num) (by norm_num) 1,
    by rw [h_sum1, Nat.cast_one, div_one, one_mul]⟩
  all_goals rw [h_sum1, Nat.cast_one, div_one, one_mul]; exact hmean

/-- Centered Birkhoff expectation identity for an arbitrary initial probability measure $\nu$
supported a.e. on $[0, 1)$ and $p \in [0, 1]$ (`rds_arxiv.tex:683`). -/
theorem measure_centeredBirkhoffSum_eq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x₀ ∂ν, x₀ ∈ Ico (0 : ℝ) 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (μ : ℝ) :
    (∫ x₀,
      ∑ w : Fin n → Bool, wordProb p w *
        centeredBirkhoffSum
          (fun k ↦ if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀
            else 0)
          μ n ∂ν) =
    (∫ x₀,
      ∑ w : Fin n → Bool, wordProb p w *
        ∑ k ∈ Finset.range n,
          if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0 ∂ν) -
      (n : ℝ) * μ := by
  simp_rw [sum_wordProb_centeredBirkhoffSum, sum_wordProb_birkhoff_eq_sum_iterate]
  have hint_sum : Integrable (fun x₀ ↦ ∑ k ∈ Finset.range n, (pelikanExpectOp p)^[k] id x₀) ν := by
    refine (integrable_const (n : ℝ)).mono'
      (Finset.measurable_sum _ fun k _ ↦ measurable_pelikanExpectOp_id p k).aestronglyMeasurable
      (hν.mono fun x₀ hx₀ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_sum_iterate_pelikanExpectOp_le hp0 hp1 n hx₀
  rw [integral_sub hint_sum (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Weak ergodicity breaking characterization for an arbitrary initial probability measure $\nu$
supported a.e. on $[0, 1)$ (`rds_arxiv.tex:692-695`). -/
theorem measure_weak_ergodicity_breaking_iff {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x₀ ∂ν, x₀ ∈ Ico (0 : ℝ) 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) :
    (∫ x₀,
      ∑ w : Fin n → Bool, wordProb p w *
        centeredBirkhoffSum
          (fun k ↦ if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀
            else 0)
          μ n ∂ν) ≠ 0 ↔
    (1 / (n : ℝ)) *
      (∫ x₀,
        ∑ w : Fin n → Bool, wordProb p w *
          ∑ k ∈ Finset.range n,
            if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0
        ∂ν) ≠
      μ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [measure_centeredBirkhoffSum_eq hν hp0 hp1 n μ, one_div, ne_eq, ne_eq,
    sub_eq_zero, inv_mul_eq_iff_eq_mul₀ hn0, eq_comm]

/-- Uniform-ensemble ergodicity at $p = 1$ against Lebesgue measure on $(0, 1)$
(`rds_arxiv.tex:687-695`). -/
theorem uniform_birkhoffSum_one {n : ℕ} (hn : 1 ≤ n) :
    (∫ x₀ in Ioo (0 : ℝ) 1,
      ∑ w : Fin n → Bool, wordProb 1 w *
        centeredBirkhoffSum
          (fun k ↦ if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀
            else 0)
          (pelikanMean 1) n) = 0 ∧
    (1 / (n : ℝ)) *
      (∫ x₀ in Ioo (0 : ℝ) 1,
        ∑ w : Fin n → Bool, wordProb 1 w *
          ∑ k ∈ Finset.range n,
            if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0) =
      pelikanMean 1 := by
  have h1 : ∀ g : ℝ → ℝ, ∫ x₀ in Ioo (0 : ℝ) 1, g x₀ = pelikanExpect 1 g := fun g ↦ by
    rw [pelikanExpect_apply]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [pelikanDensity_one hx, one_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_⟩
  · rw [h1, pelikanExpect_centeredBirkhoffSum_eq_zero (by norm_num) le_rfl n]
  · rw [h1, pelikanExpect_birkhoffSum_eq (by norm_num) le_rfl n]; field_simp

/-- Uniform-ensemble lower bound $\frac{1}{2n} \le \frac{1}{n}\int_0^1 \langle \sum_{k=0}^{n-1}
x_k \rangle\,dx_0$ across $p \in [0, 1]$ and $n \ge 1$. -/
theorem uniform_birkhoffMean_ge_half_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ)) ≤
      (1 / (n : ℝ)) *
        ∫ x₀ in Ioo (0 : ℝ) 1,
          ∑ w : Fin n → Bool, wordProb p w *
            ∑ k ∈ Finset.range n,
              if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0 := by
  have h0_eq : ∫ x₀ in Ioo (0 : ℝ) 1, (pelikanExpectOp p)^[0] id x₀ = 1 / 2 := by
    simp only [Function.iterate_zero, id_eq]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]; norm_num
  have hsum_ge : 1 / 2 ≤ ∫ x₀ in Ioo (0 : ℝ) 1,
      ∑ k ∈ Finset.range n, (pelikanExpectOp p)^[k] id x₀ := by
    rw [integral_finsetSum _ fun k _ ↦ integrableOn_iterate_pelikanExpectOp_id hp0 hp1 k, ← h0_eq]
    refine Finset.single_le_sum (fun k _ ↦ setIntegral_nonneg measurableSet_Ioo fun x₀ hx₀ ↦
      (iterate_pelikanExpectOp_id_mem_Ico hp0 hp1 k x₀ (Ioo_subset_Ico_self hx₀)).1)
      (Finset.mem_range.mpr (by omega))
  rw [setIntegral_congr_fun measurableSet_Ioo fun x₀ _ ↦
    sum_wordProb_birkhoff_eq_sum_iterate p n x₀]
  simpa only [one_div, mul_inv, mul_comm (2 : ℝ)⁻¹ (n : ℝ)⁻¹] using
    mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (n : ℝ))

private lemma isProbabilityMeasure_volume_restrict_Ioo :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩

/-- Weak ergodicity breaking against the uniform initial ensemble on $(0, 1)$ whenever
$\langle x \rangle < \frac{1}{2n}$ (`rds_arxiv.tex:687-695`). -/
theorem uniform_weak_ergodicity_breaking_near_half {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (hsmall : pelikanMean p < 1 / (2 * (n : ℝ))) :
    0 < ∫ x₀ in Ioo (0 : ℝ) 1,
      ∑ w : Fin n → Bool, wordProb p w *
        centeredBirkhoffSum
          (fun k ↦ if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀
            else 0)
          (pelikanMean p) n ∧
    pelikanMean p <
      (1 / (n : ℝ)) *
        ∫ x₀ in Ioo (0 : ℝ) 1,
          ∑ w : Fin n → Bool, wordProb p w *
            ∑ k ∈ Finset.range n,
              if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0 := by
  have hmean_lt := lt_of_lt_of_le hsmall (uniform_birkhoffMean_ge_half_div (by linarith) hp1 hn)
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Ioo
  have hae : ∀ᵐ x₀ ∂(volume.restrict (Ioo (0 : ℝ) 1)), x₀ ∈ Ico (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ Ioo_subset_Ico_self hx
  have hsub := measure_centeredBirkhoffSum_eq hae (by linarith) hp1 n (pelikanMean p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul_lt := mul_lt_mul_of_pos_left hmean_lt hn_pos
  rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul_lt
  exact ⟨by linarith [hsub, hmul_lt], hmean_lt⟩

/-- Vanishing of the stationary mean $\langle x \rangle \to 0$ as $p \to (1/2)^+$. -/
theorem tendsto_pelikanMean_half_right :
    Filter.Tendsto pelikanMean (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds 0) := by
  have hev : ∀ᶠ p in nhdsWithin (1 / 2) (Ioi (1 / 2)),
      pelikanMean p = (2 * p - 1) / (3 * p - 1) := by
    filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with p hp0 hp1
    exact pelikanMean_eq hp0 hp1.le
  refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hcont : ContinuousAt (fun p : ℝ ↦ (2 * p - 1) / (3 * p - 1)) (1 / 2) :=
    ((continuousAt_id.const_mul 2).sub continuousAt_const).div
      ((continuousAt_id.const_mul 3).sub continuousAt_const) (by norm_num)
  rw [show (0 : ℝ) = (2 * (1 / 2 : ℝ) - 1) / (3 * (1 / 2 : ℝ) - 1) by norm_num]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Asymptotic onset of weak ergodicity breaking against the uniform initial ensemble on $(0, 1)$
as $p \to (1/2)^+$ for every horizon $n \ge 1$ (`rds_arxiv.tex:687-695`). -/
theorem eventually_uniform_weak_ergodicity_breaking {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ p in nhdsWithin (1 / 2) (Ioi (1 / 2)),
      1 / 2 < p ∧ p ≤ 1 ∧
        (∫ x₀ in Ioo (0 : ℝ) 1,
          ∑ w : Fin n → Bool, wordProb p w *
            centeredBirkhoffSum
              (fun k ↦ if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀
                else 0)
              (pelikanMean p) n) ≠ 0 ∧
        (1 / (n : ℝ)) *
          (∫ x₀ in Ioo (0 : ℝ) 1,
            ∑ w : Fin n → Bool, wordProb p w *
              ∑ k ∈ Finset.range n,
                if hk : k < n then pelikanWordOrbit (Fin.take k (Nat.le_of_lt hk) w) x₀ else 0) ≠
          pelikanMean p := by
  have hlt1 : ∀ᶠ p : ℝ in nhdsWithin (1 / 2) (Ioi (1 / 2)), p ≤ 1 :=
    Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      fun _ h ↦ h.le
  have hsmall : ∀ᶠ p in nhdsWithin (1 / 2) (Ioi (1 / 2)),
      pelikanMean p < 1 / (2 * (n : ℝ)) :=
    tendsto_pelikanMean_half_right.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hlt1, hsmall] with p hp0 hp1 hs
  obtain ⟨hpos, hgt⟩ := uniform_weak_ergodicity_breaking_near_half hp0 hp1 hn hs
  exact ⟨hp0, hp1, hpos.ne', hgt.ne'⟩

end

end Papers.arxiv_2308_09269
