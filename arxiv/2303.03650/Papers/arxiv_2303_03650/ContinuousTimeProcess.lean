module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Geoffrey Wolfer,
   "Systematic Approaches to Generate Reversiblizations of Markov Chains", arXiv:2303.03650
   (arXiv:2303.03650v4), https://arxiv.org/abs/2303.03650,
   DOI: https://doi.org/10.1109/tit.2023.3304685. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Renewal.Count

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Uniformized Continuous-Time Markov Chains and First Hitting Times

Concrete probability-space construction of finite-state continuous-time Markov jump processes via
Poisson uniformization under standard Lean axioms, together with pathwise first hitting times,
matrix-exponential marginal and two-time Markov laws, Dirichlet resolvent equations for
hitting-time Laplace transforms, uniqueness of Dirichlet resolvent solutions, and the
monotone-convergence bridge to expected and stationary-average hitting times for Michael C. H. Choi
and Geoffrey Wolfer, *Systematic Approaches to Generate Reversiblizations of Markov Chains*
(`arXiv:2303.03650v4`).

## Main declarations

* `CTMCSpace`, `ctmcClockRate`,
  `ctmcJumpLaw`, `diracProbDist`,
  `ctmcLaw`, `ctmcPointLaw`,
  `ctmcPath`: canonical uniformized CTMC sample space, clock rate, exponential
  jump-time law, path measure, Dirac-started path measure, and right-continuous jump sample path.
* `lintegral_ctmcLaw_eq_sum_pointLaw`,
  `integral_ctmcLaw_eq_sum_pointLaw`,
  `measurable_ctmcPath`, `measurable_ctmcPath_uncurry`,
  `ctmcLaw_path_eq`, `ctmcLaw_path_pair_eq`: initial-state
  mixture disintegrations, path measurability, semigroup marginal law, and two-time Markov joint
  law.
* `ctmcHittingTime`, `measurable_ctmcHittingTime`,
  `ae_ctmcHittingTime_eq_arrival`,
  `ae_ctmcHittingTime_eq_arrival_sInf`: pathwise first hitting time
  $\tau_A(\omega) = \inf\{t \ge 0 : X_t(\omega) \in A\}$, measurability, and almost-sure discrete
  arrival-time identification.
* `expNegENNReal`, `ctmcHittingLaplace`,
  `ctmcExpectedHittingTime`, `ctmcAvgHittingTime`,
  `ctmcHittingLaplace_dirichlet_eq`,
  `eq_ctmcHittingLaplace_of_dirichlet`,
  `ctmcExpectedHittingTime_eq_iSup_laplace`: hitting-time Laplace transform,
  Dirichlet resolvent boundary-value problem and uniqueness, expected and stationary-average
  hitting times, and monotone-convergence Laplace limit formula.

## Source correspondence

* `paper.tex` (`arXiv:2303.03650v4`), Section 3.5 (lines 1063–1217),
  continuous-time Markov chain $(X_t)_{t \ge 0}$ with generator $L$,
  first hitting time $\tau_A(L) = \inf\{t \ge 0 : X_t \in A\}$, Laplace transform
  $\mathbb{E}_\mu[e^{-\lambda \tau_A(L)}]$, expected hitting time $\mathbb{E}_\mu[\tau_A(L)]$, and
  average hitting time $t_{\mathrm{av}}(L, \pi)$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Matrix Topology

namespace Papers.arxiv_2303_03650

/-! ### 1. Canonical Uniformized CTMC Sample Space, Clock Law, and Path Measure -/

/-- Canonical product sample space `(ℕ → X) × (ℕ → ℝ≥0)` of a uniformized continuous-time Markov
chain, pairing the discrete jump-chain trajectory with the sequence of exponential inter-arrival
clock increments. -/
abbrev CTMCSpace (X : Type*) := (ℕ → X) × (ℕ → ℝ≥0)

section ClockRate
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Canonical strictly positive Poisson uniformization clock rate `L.maxDepartureRate + 1`. -/
def ctmcClockRate (L : Matrix X X ℝ) : ℝ := L.maxDepartureRate + 1

/-- Definitional expansion of `ctmcClockRate`. -/
theorem ctmcClockRate_def (L : Matrix X X ℝ) : ctmcClockRate L = L.maxDepartureRate + 1 := by rfl

/-- Every Markov generator has strictly positive canonical uniformization clock rate. -/
theorem ctmcClockRate_pos {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) : 0 < ctmcClockRate L := by
  linarith [ctmcClockRate_def L, Matrix.maxDepartureRate_nonneg hL.isMetzler]

/-- The canonical uniformization clock rate of a Markov generator is nonzero. -/
theorem ctmcClockRate_ne_zero {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    ctmcClockRate L ≠ 0 := (ctmcClockRate_pos hL).ne'

/-- Every state's departure rate is bounded above by `ctmcClockRate L`. -/
theorem departureRate_le_ctmcClockRate (L : Matrix X X ℝ) (x : X) :
    L.departureRate x ≤ ctmcClockRate L := by
  linarith [ctmcClockRate_def L, L.departureRate_le_maxDepartureRate x]

end ClockRate

section JumpLaw

/-- Product law on `ℕ → ℝ≥0` of i.i.d. `ℝ≥0`-valued exponential holding times of rate `r`. -/
def ctmcJumpLaw (r : ℝ≥0) : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi (fun _ : ℕ ↦ (expMeasure r).map Real.toNNReal)

/-- Definitional expansion of `ctmcJumpLaw`. -/
theorem ctmcJumpLaw_def (r : ℝ≥0) :
    ctmcJumpLaw r = Measure.infinitePi (fun _ : ℕ ↦ (expMeasure r).map Real.toNNReal) := by rfl

private lemma isProb_map_toNNReal_expMeasure {r : ℝ≥0} (hr : 0 < r) :
    IsProbabilityMeasure ((expMeasure (r : ℝ)).map Real.toNNReal) :=
  TauCeti.Probability.nnrealExpMeasure_def (r : ℝ) ▸
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (NNReal.coe_pos.mpr hr)

/-- For `0 < r`, `ctmcJumpLaw r` is a probability measure on `ℕ → ℝ≥0`. -/
theorem isProbabilityMeasure_ctmcJumpLaw {r : ℝ≥0} (hr : 0 < r) :
    IsProbabilityMeasure (ctmcJumpLaw r) := by
  let _ := isProb_map_toNNReal_expMeasure hr; rw [ctmcJumpLaw_def]; infer_instance

/-- Under `ctmcJumpLaw r` (`0 < r`), the coordinate projections `ξ ↦ ξ n` are mutually
independent. -/
theorem iIndepFun_eval_ctmcJumpLaw {r : ℝ≥0} (hr : 0 < r) :
    iIndepFun (fun n (ξ : ℕ → ℝ≥0) ↦ ξ n) (ctmcJumpLaw r) := by
  let _ := isProb_map_toNNReal_expMeasure hr; rw [ctmcJumpLaw_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ (expMeasure (r : ℝ)).map Real.toNNReal)
    (X := fun _ (x : ℝ≥0) ↦ x) (fun _ ↦ measurable_id)

/-- Under `ctmcJumpLaw r` (`0 < r`), each coerced coordinate `ξ ↦ (ξ n : ℝ)` has law
`expMeasure r`. -/
theorem hasLaw_eval_ctmcJumpLaw {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    HasLaw (fun ξ : ℕ → ℝ≥0 ↦ (ξ n : ℝ)) (expMeasure r) (ctmcJumpLaw r) := by
  let _ := isProb_map_toNNReal_expMeasure hr
  refine ⟨(measurable_coe_nnreal_real.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
  have hcomp : (fun ξ : ℕ → ℝ≥0 ↦ (ξ n : ℝ)) = (fun x : ℝ≥0 ↦ (x : ℝ)) ∘ (fun ξ ↦ ξ n) := by rfl
  rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply n),
    ctmcJumpLaw_def, Measure.infinitePi_map_eval,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : ((fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Real.toNNReal) =ᵐ[expMeasure (r : ℝ)] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (r : ℝ)] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

end JumpLaw

section LawAndMixture

/-- The coordinate unit vector `Pi.single x 1` at `x : X` is a probability distribution. -/
theorem diracProbDist {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    IsProbDist (Pi.single x (1 : ℝ)) := isProbDist_pi_single x

private lemma finset_sum_measure_apply {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (m : ι → Measure Ω) (E : Set Ω) : (∑ i ∈ s, m i) E = ∑ i ∈ s, m i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lintegral_finset_sum_measure' {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (m : ι → Measure Ω) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫⁻ ω, f ω ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma integral_finset_sum_measure' {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (m : ι → Measure Ω) {f : Ω → ℝ} (hf : Integrable f (∑ i ∈ s, m i)) :
    ∫ ω, f ω ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ ω, f ω ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hf ⊢; obtain ⟨h1, h2⟩ := integrable_add_measure.mp hf
    rw [integral_add_measure h1 h2, ih h2, Finset.sum_insert ha]

private lemma probVecMeasure_pi_single_eq_dirac {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (x : X) :
    probVecMeasure (Pi.single x (1 : ℝ)) (diracProbDist x).nonneg (diracProbDist x).sum_eq_one =
      Measure.dirac x := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [probVecMeasure_apply_singleton, Measure.dirac_apply' x (measurableSet_singleton y)]
  by_cases hyx : y = x <;> simp [hyx]

private lemma measure_eq_sum_dirac_of_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (m : Measure X) (w : X → ℝ)
    (hm : ∀ y, m {y} = ENNReal.ofReal (w y)) :
    m = ∑ x : X, ENNReal.ofReal (w x) • Measure.dirac x := by
  classical
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [hm y, finset_sum_measure_apply]
  have hterm : ∀ x : X, (ENNReal.ofReal (w x) • Measure.dirac x) {y} =
      if y = x then ENNReal.ofReal (w x) else 0 := fun x ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x (measurableSet_singleton y)]
    by_cases hyx : y = x <;> simp [hyx]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma markovChainLaw_sum_dirac {X : Type*} [Fintype X] [MeasurableSpace X]
    (ν : Measure X) (w : X → ℝ)
    (hν : ν = ∑ x : X, ENNReal.ofReal (w x) • Measure.dirac x)
    (κ : Kernel X X) [IsMarkovKernel κ] :
    TauCeti.Probability.markovChainLaw ν κ =
      ∑ x : X, ENNReal.ofReal (w x) • TauCeti.Probability.markovChainLaw (Measure.dirac x) κ := by
  ext S hS
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hS κ.markovChainKernel.aemeasurable, hν,
    lintegral_finset_sum_measure', finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' x (κ.markovChainKernel.measurable_coe hS),
    Kernel.markovChainKernel_apply, smul_apply, smul_eq_mul]

private def ctmcRateNNReal {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) : ℝ≥0 :=
  ⟨ctmcClockRate L, (ctmcClockRate_pos hL).le⟩

private lemma ctmcRateNNReal_pos {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) : 0 < ctmcRateNNReal L hL :=
  Subtype.mk_lt_mk.mpr (ctmcClockRate_pos hL)

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]

private def ctmcUniformizedKernel (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) : Kernel X X :=
  stochasticMatrixKernel (L.uniformizedChain (ctmcClockRate L))
    (Matrix.isStochasticMatrix_uniformizedChain hL (ctmcClockRate_pos hL)
      (departureRate_le_ctmcClockRate L)).nonneg
    (Matrix.isStochasticMatrix_uniformizedChain hL (ctmcClockRate_pos hL)
      (departureRate_le_ctmcClockRate L)).row_sum

private instance instIsMarkovKernel_ctmcUniformizedKernel (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) :
    IsMarkovKernel (ctmcUniformizedKernel L hL) := by
  dsimp only [ctmcUniformizedKernel]; infer_instance

/-- Product probability measure on `CTMCSpace X` realizing a continuous-time Markov chain with
initial distribution `μ` and Markov generator `L` via Poisson uniformization at clock rate
`ctmcClockRate L`. -/
def ctmcLaw (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) :
    Measure (CTMCSpace X) :=
  (TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ.nonneg hμ.sum_eq_one)
    (stochasticMatrixKernel (L.uniformizedChain (ctmcClockRate L))
      (Matrix.isStochasticMatrix_uniformizedChain hL (ctmcClockRate_pos hL)
        (departureRate_le_ctmcClockRate L)).nonneg
      (Matrix.isStochasticMatrix_uniformizedChain hL (ctmcClockRate_pos hL)
        (departureRate_le_ctmcClockRate L)).row_sum)).prod
    (ctmcJumpLaw ⟨ctmcClockRate L, (ctmcClockRate_pos hL).le⟩)

/-- Definitional expansion of `ctmcLaw`. -/
theorem ctmcLaw_def (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) :
    ctmcLaw μ hμ L hL =
      (TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ.nonneg hμ.sum_eq_one)
        (stochasticMatrixKernel (L.uniformizedChain (ctmcClockRate L))
          (Matrix.isStochasticMatrix_uniformizedChain hL (ctmcClockRate_pos hL)
            (departureRate_le_ctmcClockRate L)).nonneg
          (Matrix.isStochasticMatrix_uniformizedChain hL (ctmcClockRate_pos hL)
            (departureRate_le_ctmcClockRate L)).row_sum)).prod
        (ctmcJumpLaw ⟨ctmcClockRate L, (ctmcClockRate_pos hL).le⟩) := by rfl

private lemma ctmcLaw_eq_prod (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) :
    ctmcLaw μ hμ L hL =
      (TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ.nonneg hμ.sum_eq_one)
        (ctmcUniformizedKernel L hL)).prod (ctmcJumpLaw (ctmcRateNNReal L hL)) := by rfl

/-- `ctmcLaw μ hμ L hL` is a probability measure on `CTMCSpace X`. -/
instance isProbabilityMeasure_ctmcLaw (μ : X → ℝ) (hμ : IsProbDist μ)
    (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) :
    IsProbabilityMeasure (ctmcLaw μ hμ L hL) := by
  let _ := isProbabilityMeasure_ctmcJumpLaw (ctmcRateNNReal_pos hL)
  rw [ctmcLaw_eq_prod]; infer_instance

/-- Law on `CTMCSpace X` of the uniformized continuous-time Markov chain started at `x : X`. -/
def ctmcPointLaw (x : X) (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) : Measure (CTMCSpace X) :=
  ctmcLaw (Pi.single x 1) (diracProbDist x) L hL

/-- Definitional expansion of `ctmcPointLaw`. -/
theorem ctmcPointLaw_def (x : X) (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) :
    ctmcPointLaw x L hL = ctmcLaw (Pi.single x 1) (diracProbDist x) L hL := by rfl

/-- `ctmcPointLaw x L hL` is a probability measure on `CTMCSpace X`. -/
instance isProbabilityMeasure_ctmcPointLaw (x : X) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) : IsProbabilityMeasure (ctmcPointLaw x L hL) := by
  rw [ctmcPointLaw_def]; infer_instance

private lemma ctmcPointLaw_eq_dirac_prod (x : X) (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) :
    ctmcPointLaw x L hL =
      (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ctmcUniformizedKernel L hL)).prod
        (ctmcJumpLaw (ctmcRateNNReal L hL)) := by
  rw [ctmcPointLaw_def, ctmcLaw_eq_prod, probVecMeasure_pi_single_eq_dirac x]

/-- Measure-level mixture decomposition of `ctmcLaw μ hμ L hL` into Dirac-started laws. -/
theorem ctmcLaw_eq_sum_pointLaw (μ : X → ℝ) (hμ : IsProbDist μ)
    (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) :
    ctmcLaw μ hμ L hL = ∑ x : X, ENNReal.ofReal (μ x) • ctmcPointLaw x L hL := by
  let _ := isProbabilityMeasure_ctmcJumpLaw (ctmcRateNNReal_pos hL)
  have hmc := markovChainLaw_sum_dirac (probVecMeasure μ hμ.nonneg hμ.sum_eq_one) μ
    (measure_eq_sum_dirac_of_singleton _ μ (probVecMeasure_apply_singleton μ hμ.nonneg
      hμ.sum_eq_one)) (ctmcUniformizedKernel L hL)
  ext W hW
  rw [ctmcLaw_eq_prod, Measure.prod_apply hW, hmc, lintegral_finset_sum_measure',
    finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [lintegral_smul_measure, smul_apply, smul_eq_mul, smul_eq_mul,
    ctmcPointLaw_eq_dirac_prod x L hL, Measure.prod_apply hW]

/-- Lebesgue-integral mixture disintegration of `ctmcLaw` over initial states `x : X`. -/
theorem lintegral_ctmcLaw_eq_sum_pointLaw (μ : X → ℝ) (hμ : IsProbDist μ)
    (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) (f : CTMCSpace X → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂(ctmcLaw μ hμ L hL) =
      ∑ x : X, ENNReal.ofReal (μ x) * ∫⁻ ω, f ω ∂(ctmcPointLaw x L hL) := by
  rw [ctmcLaw_eq_sum_pointLaw, lintegral_finset_sum_measure']
  exact Finset.sum_congr rfl fun x _ ↦ by rw [lintegral_smul_measure, smul_eq_mul]

/-- Bochner-integral mixture disintegration of `ctmcLaw` over initial states `x : X`. -/
theorem integral_ctmcLaw_eq_sum_pointLaw (μ : X → ℝ) (hμ : IsProbDist μ)
    (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) {f : CTMCSpace X → ℝ}
    (hf : Integrable f (ctmcLaw μ hμ L hL)) :
    ∫ ω, f ω ∂(ctmcLaw μ hμ L hL) =
      ∑ x : X, μ x * ∫ ω, f ω ∂(ctmcPointLaw x L hL) := by
  rw [ctmcLaw_eq_sum_pointLaw] at hf ⊢; rw [integral_finset_sum_measure' _ _ hf]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hμ.nonneg x)]

end LawAndMixture

/-! ### 2. Continuous-Time Sample Path, Measurability, and Semigroup Marginals -/

section SamplePath

/-- Continuous-time jump sample path `X_t(ω) = ω.1 (N_t(ω))`, evaluating the discrete jump chain
`ω.1` at the natural renewal count of the exponential clock sequence `ω.2` up to time `t`. -/
def ctmcPath {X : Type*} (ω : CTMCSpace X) (t : ℝ≥0) : X :=
  ω.1 (TauCeti.Probability.renewalCountNat (fun n (p : CTMCSpace X) ↦ p.2 n) t ω)

/-- Definitional expansion of `ctmcPath`. -/
theorem ctmcPath_def {X : Type*} (ω : CTMCSpace X) (t : ℝ≥0) :
    ctmcPath ω t =
      ω.1 (TauCeti.Probability.renewalCountNat (fun n (p : CTMCSpace X) ↦ p.2 n) t ω) := by rfl

private lemma ctmcPath_eq_snd_count {X : Type*} (ω : CTMCSpace X) (t : ℝ≥0) :
    ctmcPath ω t =
      ω.1 (TauCeti.Probability.renewalCountNat (fun n (ξ : ℕ → ℝ≥0) ↦ ξ n) t ω.2) :=
  congrArg ω.1
    (TauCeti.Probability.renewalCountNat_comp (fun n (ξ : ℕ → ℝ≥0) ↦ ξ n) Prod.snd t ω)

private lemma measurable_eval_nat_index {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {Y : Ω → ℕ → X} (hY : Measurable Y) {K : Ω → ℕ} (hK : Measurable K) :
    Measurable (fun ω ↦ Y ω (K ω)) := fun S hS ↦ by
  have heq : (fun ω ↦ Y ω (K ω)) ⁻¹' S = ⋃ n : ℕ, (K ⁻¹' {n}) ∩ ((fun ω ↦ Y ω n) ⁻¹' S) := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨K ω, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
  rw [heq]; exact MeasurableSet.iUnion fun n ↦
    (hK (measurableSet_singleton n)).inter (((measurable_pi_apply n).comp hY) hS)

/-- For every fixed `t : ℝ≥0`, the state-space evaluation `ω ↦ ctmcPath ω t` is measurable. -/
@[fun_prop]
theorem measurable_ctmcPath {X : Type*} [MeasurableSpace X] (t : ℝ≥0) :
    Measurable (fun ω : CTMCSpace X ↦ ctmcPath ω t) :=
  measurable_eval_nat_index measurable_fst
    (TauCeti.Probability.measurable_renewalCountNat
      (fun n ↦ (measurable_pi_apply n).comp measurable_snd) t)

private lemma measurable_renewalCountNat_uncurry {X : Type*} [MeasurableSpace X] :
    Measurable (fun p : CTMCSpace X × ℝ≥0 ↦
      TauCeti.Probability.renewalCountNat (fun n (q : CTMCSpace X) ↦ q.2 n) p.2 p.1) := by
  let T : ℕ → CTMCSpace X → ℝ≥0 := fun n q ↦ q.2 n
  have hT : ∀ n, Measurable (T n) := fun n ↦ (measurable_pi_apply n).comp measurable_snd
  let E : Set (CTMCSpace X) := {ω | Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop}
  have hE : MeasurableSet E :=
    measurableSet_tendsto atTop (fun n ↦ TauCeti.Probability.measurable_arrival hT n)
  refine measurable_to_countable' fun n ↦ ?_
  have hpre : (fun p : CTMCSpace X × ℝ≥0 ↦ TauCeti.Probability.renewalCountNat T p.2 p.1) ⁻¹'
      {n} = ({p : CTMCSpace X × ℝ≥0 | p.1 ∈ E} ∩
        {p : CTMCSpace X × ℝ≥0 | TauCeti.Probability.arrival T n p.1 ≤ p.2 ∧
          p.2 < TauCeti.Probability.arrival T (n + 1) p.1}) ∪
      (if n = 0 then {p : CTMCSpace X × ℝ≥0 | p.1 ∉ E} else ∅) := by
    ext ⟨ω, t⟩; by_cases hω : ω ∈ E
    · have hiff := TauCeti.Probability.renewalCountNat_eq_iff (T := T) hω (t := t) (n := n)
      by_cases hn : n = 0
      · subst hn; simp [hω, hiff]
      · simp [hω, hn, hiff]
    · have hz := TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto T hω t
      by_cases hn : n = 0
      · subst hn; simp [hω, hz]
      · simp [hω, hn, hz, Ne.symm hn]
  rw [hpre]
  refine ((hE.preimage measurable_fst).inter ((measurableSet_le
      ((TauCeti.Probability.measurable_arrival hT n).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd
      ((TauCeti.Probability.measurable_arrival hT (n + 1)).comp measurable_fst)))).union ?_
  by_cases hn : n = 0
  · rw [ite_eq_left hn]; exact hE.compl.preimage measurable_fst
  · rw [ite_eq_right hn]; exact MeasurableSet.empty

/-- Joint measurability of `(ω, t) ↦ ctmcPath ω t` on `CTMCSpace X × ℝ≥0`. -/
theorem measurable_ctmcPath_uncurry {X : Type*} [MeasurableSpace X] :
    Measurable (fun p : CTMCSpace X × ℝ≥0 ↦ ctmcPath p.1 p.2) :=
  measurable_eval_nat_index (measurable_fst.comp measurable_fst) measurable_renewalCountNat_uncurry

section SemigroupLaws

private lemma measureReal_markovChainLaw_eval_eq_vecMul_pow
    {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : X → ℝ} (hμ : IsProbDist μ) {A : Matrix X X ℝ} (hA : IsStochasticMatrix A)
    (n : ℕ) (y : X) :
    (TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ.nonneg hμ.sum_eq_one)
      (stochasticMatrixKernel A hA.nonneg hA.row_sum)).real {w | w n = y} = (μ ᵥ* (A ^ n)) y := by
  let ν := probVecMeasure μ hμ.nonneg hμ.sum_eq_one
  let κ := stochasticMatrixKernel A hA.nonneg hA.row_sum
  let MC := TauCeti.Probability.markovChainLaw ν κ
  induction n generalizing y with
  | zero =>
    have hm : MC {w | w 0 = y} = ν {y} := by
      rw [← TauCeti.Probability.markovChainLaw_map_eval_zero ν κ,
        Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton y)]; rfl
    rw [Measure.real, hm, probVecMeasure_apply_singleton, ENNReal.toReal_ofReal (hμ.nonneg y),
      pow_zero, Matrix.vecMul_one]
  | succ n ih =>
    have hm : MC {w | w (n + 1) = y} = ∑ x : X, MC {w | w n = x} * κ x {y} := by
      rw [show ({w : ℕ → X | w (n + 1) = y} : Set (ℕ → X)) = (fun w ↦ w (n + 1)) ⁻¹' {y} from rfl,
        ← Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton y),
        TauCeti.Probability.markovChainLaw_map_eval_succ,
        Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable, lintegral_fintype]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton x), mul_comm]; rfl
    rw [Measure.real, hm, ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _)), pow_succ, ← Matrix.vecMul_vecMul]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [ENNReal.toReal_mul, ← Measure.real_def, ih x, stochasticMatrixKernel_apply_singleton,
        ENNReal.toReal_ofReal (hA.nonneg x y)]

private lemma measureReal_markovChainLaw_pair_eq_mul_pow
    {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : X → ℝ} (hμ : IsProbDist μ) {A : Matrix X X ℝ} (hA : IsStochasticMatrix A)
    (m k : ℕ) (x y : X) :
    (TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ.nonneg hμ.sum_eq_one)
      (stochasticMatrixKernel A hA.nonneg hA.row_sum)).real {w | w m = x ∧ w (m + k) = y} =
      (μ ᵥ* (A ^ m)) x * (A ^ k) x y := by
  let ν := probVecMeasure μ hμ.nonneg hμ.sum_eq_one
  let κ := stochasticMatrixKernel A hA.nonneg hA.row_sum
  let MC := TauCeti.Probability.markovChainLaw ν κ
  induction k generalizing y with
  | zero =>
    rw [Nat.add_zero, pow_zero]
    by_cases hxy : x = y
    · subst hxy; simp only [and_self, Matrix.one_apply_eq, mul_one]
      exact measureReal_markovChainLaw_eval_eq_vecMul_pow hμ hA m x
    · have hset : ({w : ℕ → X | w m = x ∧ w m = y} : Set (ℕ → X)) = ∅ := by
        ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨rfl, rfl⟩; exact hxy rfl
      rw [hset, measureReal_empty, Matrix.one_apply_ne hxy, mul_zero]
  | succ k ih =>
    let E : Set (Fin (m + k + 1) → X) := {u | u ⟨m, by omega⟩ = x}
    have hE : MeasurableSet E := MeasurableSet.of_discrete
    have hproj : Measurable (fun (w : ℕ → X) (i : Fin (m + k + 1)) ↦ w i.1) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
    have hpre : ({w : ℕ → X | w m = x ∧ w (m + (k + 1)) = y} : Set (ℕ → X)) =
        (fun w : ℕ → X ↦ ((fun i : Fin (m + k + 1) ↦ w i.1), w (m + k + 1))) ⁻¹'
          (E ×ˢ {y}) := by ext w; simp [E, Nat.add_assoc]
    have hm_pair : ∀ z : X, MeasurableSet ({w : ℕ → X | w m = x ∧ w (m + k) = z} : Set (ℕ → X)) :=
      fun z ↦ ((measurable_pi_apply (X := fun _ : ℕ ↦ X) m) (measurableSet_singleton x)).inter
        ((measurable_pi_apply (X := fun _ : ℕ ↦ X) (m + k)) (measurableSet_singleton z))
    have hm : MC {w | w m = x ∧ w (m + (k + 1)) = y} =
        ∑ z : X, MC {w | w m = x ∧ w (m + k) = z} * κ z {y} := by
      rw [hpre, ← Measure.map_apply (hproj.prodMk (measurable_pi_apply (m + k + 1)))
        (hE.prod (measurableSet_singleton y)),
        TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν κ (m + k),
        Measure.compProd_apply_prod hE (measurableSet_singleton y)]
      simp only [Kernel.comap_apply]
      rw [setLIntegral_map (f := fun u : Fin (m + k + 1) → X ↦ κ (u (Fin.last (m + k))) {y}) hE
        ((κ.measurable_coe (measurableSet_singleton y)).comp (measurable_pi_apply _)) hproj]
      have hpart : ((fun (w : ℕ → X) (i : Fin (m + k + 1)) ↦ w i.1) ⁻¹' E) =
          ⋃ z ∈ (Finset.univ : Finset X), {w : ℕ → X | w m = x ∧ w (m + k) = z} := by
        ext w; simp [E]
      have hdisj : ∀ z₁ ∈ (Finset.univ : Finset X), ∀ z₂ ∈ (Finset.univ : Finset X), z₁ ≠ z₂ →
          Disjoint {w : ℕ → X | w m = x ∧ w (m + k) = z₁}
            {w : ℕ → X | w m = x ∧ w (m + k) = z₂} := fun z₁ _ z₂ _ hz ↦
        Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ hz (hw₁.2.symm.trans hw₂.2)
      rw [hpart, lintegral_biUnion_finset hdisj (fun z _ ↦ hm_pair z)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hcongr : ∀ w ∈ ({w : ℕ → X | w m = x ∧ w (m + k) = z} : Set (ℕ → X)),
          κ ((fun i : Fin (m + k + 1) ↦ w i.1) (Fin.last (m + k))) {y} = κ z {y} :=
        fun _ hw ↦ by simp [Fin.last, hw.2]
      rw [setLIntegral_congr_fun (hm_pair z) hcongr, setLIntegral_const, mul_comm]
    rw [Measure.real, hm, ENNReal.toReal_sum (fun z _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _)), pow_succ, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [ENNReal.toReal_mul, ← Measure.real_def, ih z, stochasticMatrixKernel_apply_singleton,
        ENNReal.toReal_ofReal (hA.nonneg z y), mul_assoc]

private lemma hasSum_vecMul_exp_smul_uniformizedChain {X : Type*} [Fintype X] [DecidableEq X]
    (μ : X → ℝ) (L : Matrix X X ℝ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) (y : X) :
    HasSum (fun n : ℕ ↦ (Real.exp (-(r * t)) * ((r * t) ^ n / (n.factorial : ℝ))) *
        (μ ᵥ* (L.uniformizedChain r ^ n)) y) ((μ ᵥ* NormedSpace.exp (t • L)) y) := by
  let act : Matrix X X ℝ →+ ℝ :=
    ⟨⟨fun M ↦ (μ ᵥ* M) y, by simp⟩, fun M₁ M₂ ↦ by simp [Matrix.vecMul_add]⟩
  have hcont : Continuous act :=
    continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply_apply x y)
  refine ((Matrix.hasSum_exp_smul_uniformizedChain L hr t).map act hcont).congr_fun fun n ↦ ?_
  change _ = (μ ᵥ* ((Real.exp (-(r * t)) * ((r * t) ^ n / (n.factorial : ℝ))) •
    L.uniformizedChain r ^ n)) y
  rw [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Semigroup marginal law of `ctmcPath`.** Under `ctmcLaw μ hμ L hL`, the state distribution at
time `t : ℝ≥0` equals `μ ᵥ* exp (t • L)`. -/
theorem ctmcLaw_path_eq (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (t : ℝ≥0) (y : X) :
    (ctmcLaw μ hμ L hL).real {ω | ctmcPath ω t = y} =
      (μ ᵥ* NormedSpace.exp ((t : ℝ) • L)) y := by
  let r : ℝ := ctmcClockRate L
  have hr : 0 < r := ctmcClockRate_pos hL
  have hr_nn : 0 < ctmcRateNNReal L hL := ctmcRateNNReal_pos hL
  have hP_stoch :=
    Matrix.isStochasticMatrix_uniformizedChain hL hr (departureRate_le_ctmcClockRate L)
  let MC := TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ.nonneg hμ.sum_eq_one)
    (ctmcUniformizedKernel L hL)
  let J := ctmcJumpLaw (ctmcRateNNReal L hL)
  let _ := isProbabilityMeasure_ctmcJumpLaw hr_nn
  let N : (ℕ → ℝ≥0) → ℕ := TauCeti.Probability.renewalCountNat (fun n ξ ↦ ξ n) t
  have hN_meas : Measurable N :=
    TauCeti.Probability.measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) t
  let E : ℕ → Set (CTMCSpace X) := fun n ↦ {w : ℕ → X | w n = y} ×ˢ {ξ : ℕ → ℝ≥0 | N ξ = n}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    ((measurable_pi_apply (X := fun _ : ℕ ↦ X) n) (measurableSet_singleton y)).prod
      (hN_meas (measurableSet_singleton n))
  have hE_disj : Pairwise fun m n ↦ Disjoint (E m) (E n) := fun _ _ hmn ↦
    Set.disjoint_left.mpr fun _ hωm hωn ↦ hmn (hωm.2.symm.trans hωn.2)
  have hE_union : {ω : CTMCSpace X | ctmcPath ω t = y} = ⋃ n : ℕ, E n := by
    ext ⟨w, ξ⟩; simp only [mem_ofPred_eq, ctmcPath_eq_snd_count, mem_iUnion, E, mem_prod]
    exact ⟨fun h ↦ ⟨N ξ, h, rfl⟩, fun ⟨n, h1, h2⟩ ↦ by simpa only [N, h2] using h1⟩
  have hterm : ∀ n : ℕ, (MC.prod J).real (E n) =
      (Real.exp (-(r * (t : ℝ))) * ((r * (t : ℝ)) ^ n / (n.factorial : ℝ))) *
        (μ ᵥ* (L.uniformizedChain r ^ n)) y := fun n ↦ by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    dsimp only [MC, ctmcUniformizedKernel]
    rw [measureReal_markovChainLaw_eval_eq_vecMul_pow hμ hP_stoch n y,
      TauCeti.Probability.measureReal_renewalCountNat_eq_of_expMeasure
        (iIndepFun_eval_ctmcJumpLaw hr_nn) (hasLaw_eval_ctmcJumpLaw hr_nn) t n]
    have hr_coe : ((ctmcRateNNReal L hL : ℝ≥0) : ℝ) = r := by rfl
    rw [hr_coe]; ring
  rw [hE_union, ctmcLaw_eq_prod]
  change (MC.prod J).real (⋃ n : ℕ, E n) = _
  rw [Measure.real, measure_iUnion hE_disj hE_meas,
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  simp_rw [← Measure.real_def, hterm]
  exact (hasSum_vecMul_exp_smul_uniformizedChain μ L hr.ne' (t : ℝ) y).tsum_eq

/-- **Two-time Markov joint law of `ctmcPath`.** For `s ≤ t : ℝ≥0` and `x, y : X`, the joint
probability that `ctmcPath ω s = x` and `ctmcPath ω t = y` equals
`(μ ᵥ* exp (s • L)) x * (exp ((t - s) • L)) x y`. -/
theorem ctmcLaw_path_pair_eq (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) {s t : ℝ≥0} (hst : s ≤ t) (x y : X) :
    (ctmcLaw μ hμ L hL).real {ω | ctmcPath ω s = x ∧ ctmcPath ω t = y} =
      (μ ᵥ* NormedSpace.exp ((s : ℝ) • L)) x *
        (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • L)) x y := by
  let r : ℝ := ctmcClockRate L
  have hr : 0 < r := ctmcClockRate_pos hL
  have hr_nn : 0 < ctmcRateNNReal L hL := ctmcRateNNReal_pos hL
  let d : ℝ≥0 := t - s
  have hsd : s + d = t := add_tsub_cancel_of_le hst
  have hd_coe : (d : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
  have hP_stoch :=
    Matrix.isStochasticMatrix_uniformizedChain hL hr (departureRate_le_ctmcClockRate L)
  let MC := TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ.nonneg hμ.sum_eq_one)
    (ctmcUniformizedKernel L hL)
  let J := ctmcJumpLaw (ctmcRateNNReal L hL)
  let _ := isProbabilityMeasure_ctmcJumpLaw hr_nn
  let Ns : (ℕ → ℝ≥0) → ℕ := TauCeti.Probability.renewalCountNat (fun n ξ ↦ ξ n) s
  let Nt : (ℕ → ℝ≥0) → ℕ := TauCeti.Probability.renewalCountNat (fun n ξ ↦ ξ n) (s + d)
  let Δ : (ℕ → ℝ≥0) → ℕ := fun ξ ↦ Nt ξ - Ns ξ
  have hNs_meas : Measurable Ns :=
    TauCeti.Probability.measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) s
  have hΔ_meas : Measurable Δ :=
    (TauCeti.Probability.measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) (s + d)).sub
      hNs_meas
  let F : ℕ → ℕ → Set (CTMCSpace X) := fun m k ↦
    {w : ℕ → X | w m = x ∧ w (m + k) = y} ×ˢ {ξ : ℕ → ℝ≥0 | Ns ξ = m ∧ Δ ξ = k}
  have hF_meas : ∀ m k, MeasurableSet (F m k) := fun m k ↦
    (((measurable_pi_apply (X := fun _ : ℕ ↦ X) m) (measurableSet_singleton x)).inter
      ((measurable_pi_apply (X := fun _ : ℕ ↦ X) (m + k)) (measurableSet_singleton y))).prod
      ((hNs_meas (measurableSet_singleton m)).inter (hΔ_meas (measurableSet_singleton k)))
  have hF_disj_k : ∀ m, Pairwise fun k₁ k₂ ↦ Disjoint (F m k₁) (F m k₂) := fun _ _ _ hk ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hk (h₁.2.2.symm.trans h₂.2.2)
  have hF_disj_m : Pairwise fun m₁ m₂ ↦ Disjoint (⋃ k : ℕ, F m₁ k) (⋃ k : ℕ, F m₂ k) :=
    fun _ _ hm ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨_, hk₁⟩ := mem_iUnion.mp h₁; obtain ⟨_, hk₂⟩ := mem_iUnion.mp h₂
      exact hm (hk₁.2.1.symm.trans hk₂.2.1)
  have hF_union : {ω : CTMCSpace X | ctmcPath ω s = x ∧ ctmcPath ω t = y} =
      ⋃ m : ℕ, ⋃ k : ℕ, F m k := by
    ext ⟨w, ξ⟩
    have hle : Ns ξ ≤ Nt ξ :=
      TauCeti.Probability.monotone_renewalCountNat (fun n q ↦ q n) ξ (hsd ▸ hst)
    simp only [mem_ofPred_eq, ctmcPath_eq_snd_count, ← hsd, mem_iUnion, F, mem_prod]
    refine ⟨fun ⟨hx, hy⟩ ↦ ⟨Ns ξ, Δ ξ, ⟨hx, by simpa only [Δ, Nat.add_sub_of_le hle] using hy⟩,
      rfl, rfl⟩, fun ⟨m, k, ⟨hx, hy⟩, hNs_eq, hΔ_eq⟩ ↦ ?_⟩
    dsimp only [Δ] at hΔ_eq; have hNt_eq : Nt ξ = m + k := by omega
    exact ⟨by simpa only [Ns, hNs_eq] using hx, by simpa only [Nt, hNt_eq] using hy⟩
  have hindep_Δ_Ns : IndepFun Δ Ns J := by
    simpa only [Function.comp_def] using
      (TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
        (fun n ↦ measurable_pi_apply n) (iIndepFun_eval_ctmcJumpLaw hr_nn)
        (hasLaw_eval_ctmcJumpLaw hr_nn) s).comp (measurable_pi_apply d)
        (measurable_pi_apply ⟨s, le_rfl⟩)
  have hΔ_law : HasLaw Δ (poissonMeasure (ctmcRateNNReal L hL * d)) J :=
    TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure
      (fun n ↦ measurable_pi_apply n) (iIndepFun_eval_ctmcJumpLaw hr_nn)
      (hasLaw_eval_ctmcJumpLaw hr_nn) s d
  let a : ℕ → ℝ := fun m ↦ (Real.exp (-(r * (s : ℝ))) * ((r * (s : ℝ)) ^ m / (m.factorial : ℝ))) *
    (μ ᵥ* (L.uniformizedChain r ^ m)) x
  let b : ℕ → ℝ := fun k ↦ (Real.exp (-(r * (d : ℝ))) * ((r * (d : ℝ)) ^ k / (k.factorial : ℝ))) *
    (L.uniformizedChain r ^ k) x y
  have hterm : ∀ m k : ℕ, (MC.prod J).real (F m k) = a m * b k := fun m k ↦ by
    have hJ_inter : J {ξ | Ns ξ = m ∧ Δ ξ = k} = J {ξ | Ns ξ = m} * J {ξ | Δ ξ = k} :=
      indepFun_iff_measure_inter_preimage_eq_mul.mp hindep_Δ_Ns.symm
        {m} {k} (measurableSet_singleton m) (measurableSet_singleton k)
    have hr_coe : ((ctmcRateNNReal L hL : ℝ≥0) : ℝ) = r := by rfl
    have hJ_Δ : J.real {ξ | Δ ξ = k} =
        Real.exp (-(r * (d : ℝ))) * ((r * (d : ℝ)) ^ k / (k.factorial : ℝ)) := by
      rw [hΔ_law.measureReal_eq (p := fun j ↦ j = k) .of_discrete, ofPred_eq_eq_singleton,
        poissonMeasure_real_singleton]
      simp only [NNReal.coe_mul, hr_coe]; ring
    have hJ_Ns : J.real {ξ | Ns ξ = m} =
        Real.exp (-(r * (s : ℝ))) * ((r * (s : ℝ)) ^ m / (m.factorial : ℝ)) := by
      rw [TauCeti.Probability.measureReal_renewalCountNat_eq_of_expMeasure
        (iIndepFun_eval_ctmcJumpLaw hr_nn) (hasLaw_eval_ctmcJumpLaw hr_nn) s m, hr_coe]; ring
    rw [Measure.real, Measure.prod_prod, hJ_inter, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, ← Measure.real_def]
    dsimp only [MC, ctmcUniformizedKernel]
    rw [measureReal_markovChainLaw_pair_eq_mul_pow hμ hP_stoch m k x y, hJ_Ns, hJ_Δ]
    dsimp only [a, b]; ring
  have ha_sum := hasSum_vecMul_exp_smul_uniformizedChain μ L hr.ne' (s : ℝ) x
  have hb_sum : HasSum b ((NormedSpace.exp (((t : ℝ) - (s : ℝ)) • L)) x y) :=
    hd_coe ▸ Matrix.hasSum_exp_smul_uniformizedChain_apply L hr.ne' (d : ℝ) x y
  rw [hF_union, ctmcLaw_eq_prod]
  change (MC.prod J).real (⋃ m : ℕ, ⋃ k : ℕ, F m k) = _
  rw [Measure.real, measure_iUnion hF_disj_m (fun m ↦ MeasurableSet.iUnion (hF_meas m)),
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  have hinner : ∀ m : ℕ, ((MC.prod J) (⋃ k : ℕ, F m k)).toReal =
      a m * (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • L)) x y := fun m ↦ by
    rw [measure_iUnion (hF_disj_k m) (hF_meas m),
      ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _),
      tsum_congr fun k ↦ by rw [← Measure.real_def, hterm m k], tsum_mul_left, hb_sum.tsum_eq]
  rw [tsum_congr hinner, tsum_mul_right, ha_sum.tsum_eq]

end SemigroupLaws
end SamplePath

/-! ### 3. Pathwise First Hitting Time, Measurability, and Arrival Identification -/

section HittingTime

/-- Pathwise first hitting time `τ_A(ω) = inf {t ≥ 0 : X_t(ω) ∈ A}` into `A : Set X` in `ℝ≥0∞`. -/
def ctmcHittingTime {X : Type*} (A : Set X) (ω : CTMCSpace X) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | ctmcPath ω t ∈ A})

/-- Definitional expansion of `ctmcHittingTime`. -/
theorem ctmcHittingTime_def {X : Type*} (A : Set X) (ω : CTMCSpace X) :
    ctmcHittingTime A ω =
      sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | ctmcPath ω t ∈ A}) := by rfl

/-- The pathwise hitting time of the empty set is `⊤` on every sample path. -/
@[simp, grind =]
theorem ctmcHittingTime_empty {X : Type*} (ω : CTMCSpace X) :
    ctmcHittingTime (∅ : Set X) ω = ⊤ := by simp [ctmcHittingTime_def]

/-- The pathwise hitting time of `Set.univ` is `0` on every sample path. -/
@[simp, grind =]
theorem ctmcHittingTime_univ {X : Type*} (ω : CTMCSpace X) :
    ctmcHittingTime (Set.univ : Set X) ω = 0 := by
  rw [ctmcHittingTime_def, ← bot_eq_zero, eq_bot_iff]; exact sInf_le ⟨0, trivial, rfl⟩

private def ctmcHittingTimePiecewise {X : Type*} (A : Set X) (ω : CTMCSpace X) : ℝ≥0∞ := by
  classical
  let T : ℕ → CTMCSpace X → ℝ≥0 := fun k p ↦ p.2 k
  exact if Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop then
    ⨅ n : ℕ,
      if TauCeti.Probability.arrival T n ω < TauCeti.Probability.arrival T (n + 1) ω ∧ ω.1 n ∈ A
        then (TauCeti.Probability.arrival T n ω : ℝ≥0∞) else ⊤
  else if ω.1 0 ∈ A then 0 else ⊤

private lemma ctmcHittingTime_eq_piecewise {X : Type*} (A : Set X) (ω : CTMCSpace X) :
    ctmcHittingTime A ω = ctmcHittingTimePiecewise A ω := by
  classical
  let T : ℕ → CTMCSpace X → ℝ≥0 := fun k p ↦ p.2 k
  dsimp only [ctmcHittingTimePiecewise]
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop
  · rw [ite_eq_left hω, ctmcHittingTime_def]
    refine le_antisymm (le_iInf fun n ↦ ?_) (le_sInf ?_)
    · split_ifs with hn
      · refine sInf_le ⟨TauCeti.Probability.arrival T n ω, ?_, rfl⟩
        have hcnt := (TauCeti.Probability.renewalCountNat_eq_iff (T := T) hω).mpr ⟨le_rfl, hn.1⟩
        change ctmcPath ω (TauCeti.Probability.arrival T n ω) ∈ A
        rw [ctmcPath_def]; exact hcnt.symm ▸ hn.2
      · exact le_top
    · rintro _ ⟨t, ht, rfl⟩
      let n : ℕ := TauCeti.Probability.renewalCountNat T t ω
      have hb := (TauCeti.Probability.renewalCountNat_eq_iff hω (t := t) (n := n)).mp rfl
      refine iInf_le_of_le n ?_
      rw [ite_eq_left ⟨lt_of_le_of_lt hb.1 hb.2, ht⟩]; exact ENNReal.coe_le_coe.mpr hb.1
  · rw [ite_eq_right hω, ctmcHittingTime_def]
    have hpath : ∀ t : ℝ≥0, ctmcPath ω t = ω.1 0 := fun t ↦ by
      rw [ctmcPath_def, TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto T hω t]
    by_cases h0 : ω.1 0 ∈ A
    · rw [ite_eq_left h0, ← bot_eq_zero, eq_bot_iff]
      exact sInf_le ⟨0, by simp [hpath 0, h0], rfl⟩
    · rw [ite_eq_right h0]
      have hemp : {t : ℝ≥0 | ctmcPath ω t ∈ A} = ∅ := by ext t; simp [hpath t, h0]
      simp [hemp]

/-- Measurability of `ctmcHittingTime A` for any measurable target set `A : Set X`. -/
theorem measurable_ctmcHittingTime_of_measurableSet {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) : Measurable (ctmcHittingTime A) := by
  classical
  let T : ℕ → CTMCSpace X → ℝ≥0 := fun k p ↦ p.2 k
  have hT : ∀ k, Measurable (T k) := fun k ↦ (measurable_pi_apply k).comp measurable_snd
  rw [funext (ctmcHittingTime_eq_piecewise A)]; unfold ctmcHittingTimePiecewise
  have hE : MeasurableSet {ω : CTMCSpace X |
      Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop} :=
    measurableSet_tendsto atTop (fun n ↦ TauCeti.Probability.measurable_arrival hT n)
  refine Measurable.ite hE (Measurable.iInf fun n ↦ ?_)
    (Measurable.ite (hA.preimage ((measurable_pi_apply 0).comp measurable_fst))
      measurable_const measurable_const)
  exact Measurable.ite ((measurableSet_lt (TauCeti.Probability.measurable_arrival hT n)
      (TauCeti.Probability.measurable_arrival hT (n + 1))).inter
      (hA.preimage ((measurable_pi_apply n).comp measurable_fst)))
    (measurable_coe_nnreal_ennreal.comp (TauCeti.Probability.measurable_arrival hT n))
    measurable_const

/-- On a countable state space with measurable singletons, `ctmcHittingTime A` is measurable. -/
@[fun_prop]
theorem measurable_ctmcHittingTime {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (A : Set X) : Measurable (ctmcHittingTime A) :=
  measurable_ctmcHittingTime_of_measurableSet MeasurableSet.of_discrete

private lemma ae_prod_of_ae_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {P : α → Prop}
    (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ z ∂(μ.prod ν), P z.1 := by
  rw [ae_iff] at hP ⊢
  have heq : {z : α × β | ¬ P z.1} = {x : α | ¬ P x} ×ˢ Set.univ := by ext ⟨_, _⟩; simp
  rw [heq, Measure.prod_prod, hP, zero_mul]

private lemma ae_prod_of_ae_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {Q : β → Prop}
    (hQ : ∀ᵐ y ∂ν, Q y) : ∀ᵐ z ∂(μ.prod ν), Q z.2 := by
  rw [ae_iff] at hQ ⊢
  have heq : {z : α × β | ¬ Q z.2} = Set.univ ×ˢ {y : β | ¬ Q y} := by ext ⟨_, _⟩; simp
  rw [heq, Measure.prod_prod, hQ, mul_zero]

/-- **Decidability-free almost-sure discrete arrival identification of `ctmcHittingTime`.** -/
theorem ae_ctmcHittingTime_eq_arrival_sInf {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) (A : Set X) :
    ∀ᵐ ω ∂(ctmcLaw μ hμ L hL),
      ((∃ n, ω.1 n ∈ A) → ctmcHittingTime A ω =
        (TauCeti.Probability.arrival (fun k (p : CTMCSpace X) ↦ p.2 k)
          (sInf {n : ℕ | ω.1 n ∈ A}) ω : ℝ≥0∞)) ∧
      ((∀ n, ω.1 n ∉ A) → ctmcHittingTime A ω = ⊤) := by
  classical
  have hr_nn : 0 < ctmcRateNNReal L hL := ctmcRateNNReal_pos hL
  let _ := isProbabilityMeasure_ctmcJumpLaw hr_nn
  have hJ_tend := TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
    (iIndepFun_eval_ctmcJumpLaw hr_nn) (hasLaw_eval_ctmcJumpLaw hr_nn)
  have hJ_pos : ∀ᵐ ξ ∂(ctmcJumpLaw (ctmcRateNNReal L hL)), ∀ n : ℕ, 0 < ξ n :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
        (hasLaw_eval_ctmcJumpLaw hr_nn n)] with ξ hξ using NNReal.coe_pos.mp hξ
  let T : ℕ → CTMCSpace X → ℝ≥0 := fun k p ↦ p.2 k
  rw [ctmcLaw_eq_prod]
  filter_upwards [ae_prod_of_ae_snd hJ_tend, ae_prod_of_ae_snd hJ_pos] with ω hω_tend hω_pos
  have htend : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop := by
    simpa only [TauCeti.Probability.arrival_def] using hω_tend
  have hstrict : ∀ n : ℕ,
      TauCeti.Probability.arrival T n ω < TauCeti.Probability.arrival T (n + 1) ω := fun n ↦ by
    rw [TauCeti.Probability.arrival_succ]; exact lt_add_of_pos_right _ (hω_pos n)
  have hhit_eq : ctmcHittingTime A ω =
      ⨅ n : ℕ, if ω.1 n ∈ A then (TauCeti.Probability.arrival T n ω : ℝ≥0∞) else ⊤ := by
    rw [ctmcHittingTime_eq_piecewise A ω]; unfold ctmcHittingTimePiecewise; rw [ite_eq_left htend]
    refine iInf_congr fun n ↦ ?_
    have hs : TauCeti.Probability.arrival (fun k (p : CTMCSpace X) ↦ p.2 k) n ω <
        TauCeti.Probability.arrival (fun k (p : CTMCSpace X) ↦ p.2 k) (n + 1) ω := hstrict n
    by_cases hnA : ω.1 n ∈ A
    · rw [ite_eq_left ⟨hs, hnA⟩, ite_eq_left hnA]
    · simp [hnA]
  rw [hhit_eq]
  refine ⟨fun hex ↦ le_antisymm ?_ (le_iInf fun n ↦ ?_), fun hnone ↦ by simp [hnone]⟩
  · have hmem : ω.1 (sInf {n : ℕ | ω.1 n ∈ A}) ∈ A := Nat.sInf_mem (s := {n : ℕ | ω.1 n ∈ A}) hex
    refine iInf_le_of_le (sInf {n : ℕ | ω.1 n ∈ A}) ?_; rw [ite_eq_left hmem]
  · split_ifs with hn
    · exact ENNReal.coe_le_coe.mpr (TauCeti.Probability.monotone_arrival T ω (Nat.sInf_le hn))
    · exact le_top

/-- **Almost-sure discrete arrival identification of `ctmcHittingTime`.** Under `ctmcLaw μ hμ L hL`,
almost surely `ctmcHittingTime A ω` equals `arrival T (Nat.find hex) ω` when the embedded jump chain
visits `A`, and `⊤` when it never visits `A`. -/
theorem ae_ctmcHittingTime_eq_arrival {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator)
    (A : Set X) [DecidablePred (· ∈ A)] :
    ∀ᵐ ω ∂(ctmcLaw μ hμ L hL),
      (∀ hex : ∃ n, ω.1 n ∈ A, ctmcHittingTime A ω =
        (TauCeti.Probability.arrival (fun k (p : CTMCSpace X) ↦ p.2 k)
          (Nat.find hex) ω : ℝ≥0∞)) ∧
      ((∀ n, ω.1 n ∉ A) → ctmcHittingTime A ω = ⊤) := by
  filter_upwards [ae_ctmcHittingTime_eq_arrival_sInf μ hμ L hL A] with ω hω
  refine ⟨fun hex ↦ ?_, hω.2⟩
  have heq : sInf {n : ℕ | ω.1 n ∈ A} = Nat.find hex :=
    le_antisymm (Nat.sInf_le (s := {n : ℕ | ω.1 n ∈ A}) (Nat.find_spec hex))
      (Nat.find_min' hex (Nat.sInf_mem (s := {n : ℕ | ω.1 n ∈ A}) hex))
  rw [hω.1 hex, heq]

end HittingTime

/-! ### 4. Laplace Transform, Dirichlet Resolvent Equation, and Expected Hitting Times -/

section LaplaceAndResolvent

/-- Extended-real negative exponential `z ↦ e^{-lam * z}` on `ℝ≥0∞`, mapping `⊤` to `0` and finite
`z` to `Real.exp (-lam * z.toReal)`. -/
def expNegENNReal (lam : ℝ) (z : ℝ≥0∞) : ℝ :=
  if z = ⊤ then 0 else Real.exp (-lam * z.toReal)

/-- Definitional expansion of `expNegENNReal`. -/
theorem expNegENNReal_def (lam : ℝ) (z : ℝ≥0∞) :
    expNegENNReal lam z = if z = ⊤ then 0 else Real.exp (-lam * z.toReal) := by rfl

/-- At `⊤`, `expNegENNReal lam ⊤` evaluates to `0`. -/
@[simp, grind =]
theorem expNegENNReal_top (lam : ℝ) : expNegENNReal lam ⊤ = 0 := by simp [expNegENNReal_def]

/-- At `0`, `expNegENNReal lam 0` evaluates to `1`. -/
@[simp, grind =]
theorem expNegENNReal_zero (lam : ℝ) : expNegENNReal lam 0 = 1 := by simp [expNegENNReal_def]

/-- On a coerced finite `t : ℝ≥0`, `expNegENNReal lam t` equals `Real.exp (-lam * t)`. -/
@[simp, grind =]
theorem expNegENNReal_coe (lam : ℝ) (t : ℝ≥0) :
    expNegENNReal lam (t : ℝ≥0∞) = Real.exp (-lam * (t : ℝ)) := by simp [expNegENNReal_def]

/-- `expNegENNReal lam z` is nonnegative for all `lam : ℝ` and `z : ℝ≥0∞`. -/
theorem expNegENNReal_nonneg (lam : ℝ) (z : ℝ≥0∞) : 0 ≤ expNegENNReal lam z := by
  rw [expNegENNReal_def]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]

/-- For `0 ≤ lam`, `expNegENNReal lam z ≤ 1` for all `z : ℝ≥0∞`. -/
theorem expNegENNReal_le_one {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ≥0∞) :
    expNegENNReal lam z ≤ 1 := by
  rw [expNegENNReal_def]; split_ifs
  · exact zero_le_one
  · exact Real.exp_le_one_iff.mpr (by nlinarith [ENNReal.toReal_nonneg (a := z)])

/-- Measurability of `expNegENNReal lam : ℝ≥0∞ → ℝ`. -/
@[fun_prop]
theorem measurable_expNegENNReal (lam : ℝ) : Measurable (expNegENNReal lam) := by
  rw [funext (expNegENNReal_def lam)]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (Real.measurable_exp.comp (measurable_const.mul ENNReal.measurable_toReal))

private lemma integrable_expNegENNReal_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {lam : ℝ} (hlam : 0 ≤ lam) {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) :
    Integrable (fun ω ↦ expNegENNReal lam (Z ω)) P :=
  (integrable_const (1 : ℝ)).mono' ((measurable_expNegENNReal lam).comp hZ).aestronglyMeasurable
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (expNegENNReal_nonneg lam (Z ω))]
      exact expNegENNReal_le_one hlam (Z ω))

section LaplaceDefs
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Laplace transform `𝔼_μ[e^{-lam * τ_A(L)}]` of `ctmcHittingTime A` under `ctmcLaw μ hμ L hL`. -/
def ctmcHittingLaplace (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (A : Set X) (lam : ℝ) : ℝ :=
  ∫ ω, expNegENNReal lam (ctmcHittingTime A ω) ∂(ctmcLaw μ hμ L hL)

/-- Definitional expansion of `ctmcHittingLaplace`. -/
theorem ctmcHittingLaplace_def (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (A : Set X) (lam : ℝ) :
    ctmcHittingLaplace μ hμ L hL A lam =
      ∫ ω, expNegENNReal lam (ctmcHittingTime A ω) ∂(ctmcLaw μ hμ L hL) := by rfl

/-- Expected first hitting time `𝔼_μ[τ_A(L)] ∈ ℝ≥0∞` of `A : Set X` under `ctmcLaw μ hμ L hL`. -/
def ctmcExpectedHittingTime (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (A : Set X) : ℝ≥0∞ :=
  ∫⁻ ω, ctmcHittingTime A ω ∂(ctmcLaw μ hμ L hL)

/-- Definitional expansion of `ctmcExpectedHittingTime`. -/
theorem ctmcExpectedHittingTime_def (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (A : Set X) :
    ctmcExpectedHittingTime μ hμ L hL A = ∫⁻ ω, ctmcHittingTime A ω ∂(ctmcLaw μ hμ L hL) := by rfl

/-- Stationary-weighted average hitting time `t_av(L, π) = ∑_{x, y} π(x) π(y) 𝔼_x[τ_{y}(L)]`. -/
def ctmcAvgHittingTime (π : X → ℝ) (hπ : IsProbDist π) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) : ℝ≥0∞ :=
  ∑ x : X, ∑ y : X, hπ.toPMF x * hπ.toPMF y *
    ctmcExpectedHittingTime (Pi.single x 1) (diracProbDist x) L hL {y}

/-- Expansion of `ctmcAvgHittingTime` with `ENNReal.ofReal (π x * π y)`. -/
theorem ctmcAvgHittingTime_def (π : X → ℝ) (hπ : IsProbDist π) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) :
    ctmcAvgHittingTime π hπ L hL = ∑ x : X, ∑ y : X, ENNReal.ofReal (π x * π y) *
      ctmcExpectedHittingTime (Pi.single x 1) (diracProbDist x) L hL {y} :=
  Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [hπ.toPMF_apply, hπ.toPMF_apply, ← ENNReal.ofReal_mul (hπ.nonneg x)]

/-- Mixture disintegration of `ctmcHittingLaplace` over initial states `x : X` for `0 < lam`. -/
theorem ctmcHittingLaplace_eq_sum (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (A : Set X) {lam : ℝ} (hlam : 0 < lam) :
    ctmcHittingLaplace μ hμ L hL A lam =
      ∑ x : X, μ x * ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL A lam :=
  integral_ctmcLaw_eq_sum_pointLaw μ hμ L hL
    (integrable_expNegENNReal_comp hlam.le (measurable_ctmcHittingTime A))

/-- Mixture disintegration of `ctmcExpectedHittingTime` over initial states `x : X`. -/
theorem ctmcExpectedHittingTime_eq_sum (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (A : Set X) :
    ctmcExpectedHittingTime μ hμ L hL A = ∑ x : X, ENNReal.ofReal (μ x) *
      ctmcExpectedHittingTime (Pi.single x 1) (diracProbDist x) L hL A :=
  lintegral_ctmcLaw_eq_sum_pointLaw μ hμ L hL _

/-- Random-target identity expressing `ctmcAvgHittingTime π hπ L hL` as the `π`-weighted sum of
singleton expected hitting times `𝔼_π[τ_{y}(L)]`. -/
theorem ctmcAvgHittingTime_eq_sum_expected (π : X → ℝ) (hπ : IsProbDist π)
    (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) :
    ctmcAvgHittingTime π hπ L hL =
      ∑ y : X, ENNReal.ofReal (π y) * ctmcExpectedHittingTime π hπ L hL {y} := by
  rw [ctmcAvgHittingTime_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ctmcExpectedHittingTime_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [mul_comm (π x) (π y), ENNReal.ofReal_mul (hπ.nonneg y), mul_assoc]

/-- Nonnegativity of `ctmcHittingLaplace`. -/
theorem ctmcHittingLaplace_nonneg (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (A : Set X) (lam : ℝ) :
    0 ≤ ctmcHittingLaplace μ hμ L hL A lam :=
  integral_nonneg fun ω ↦ expNegENNReal_nonneg lam (ctmcHittingTime A ω)

/-- Upper bound `ctmcHittingLaplace ≤ 1` for `0 < lam`. -/
theorem ctmcHittingLaplace_le_one (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (A : Set X) {lam : ℝ} (hlam : 0 < lam) :
    ctmcHittingLaplace μ hμ L hL A lam ≤ 1 := by
  rw [ctmcHittingLaplace_def]
  exact (integral_mono (integrable_expNegENNReal_comp hlam.le (measurable_ctmcHittingTime A))
    (integrable_const 1) (fun ω ↦ expNegENNReal_le_one hlam.le (ctmcHittingTime A ω))).trans_eq
    (by simp)

/-- For `0 < lam`, `ctmcHittingLaplace μ hμ L hL A lam ∈ [0, 1]`. -/
theorem ctmcHittingLaplace_mem_Icc (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (A : Set X) {lam : ℝ} (hlam : 0 < lam) :
    ctmcHittingLaplace μ hμ L hL A lam ∈ Icc (0 : ℝ) 1 :=
  ⟨ctmcHittingLaplace_nonneg μ hμ L hL A lam, ctmcHittingLaplace_le_one μ hμ L hL A hlam⟩

/-- The Laplace transform of the hitting time of the empty set vanishes. -/
@[simp, grind =]
theorem ctmcHittingLaplace_empty (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (lam : ℝ) :
    ctmcHittingLaplace μ hμ L hL ∅ lam = 0 := by simp [ctmcHittingLaplace_def]

/-- The Laplace transform of the hitting time of `Set.univ` equals `1`. -/
@[simp, grind =]
theorem ctmcHittingLaplace_univ (μ : X → ℝ) (hμ : IsProbDist μ) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (lam : ℝ) :
    ctmcHittingLaplace μ hμ L hL Set.univ lam = 1 := by simp [ctmcHittingLaplace_def]

/-- **Dirichlet boundary condition for `ctmcHittingLaplace`.** Started from any state `x ∈ A`,
the hitting-time Laplace transform equals `1`. -/
theorem ctmcHittingLaplace_point_of_mem (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator)
    {A : Set X} {x : X} (hx : x ∈ A) (lam : ℝ) :
    ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL A lam = 1 := by
  let _ := isProbabilityMeasure_ctmcJumpLaw (ctmcRateNNReal_pos hL)
  have hae0 : ∀ᵐ ω ∂(ctmcLaw (Pi.single x 1) (diracProbDist x) L hL), ω.1 0 = x := by
    rw [← ctmcPointLaw_def, ctmcPointLaw_eq_dirac_prod]
    exact ae_prod_of_ae_fst (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero _ x)
  have hae : ∀ᵐ ω ∂(ctmcLaw (Pi.single x 1) (diracProbDist x) L hL),
      expNegENNReal lam (ctmcHittingTime A ω) = 1 := by
    filter_upwards [hae0, ae_ctmcHittingTime_eq_arrival_sInf (Pi.single x 1) (diracProbDist x)
      L hL A] with ω hω0 hhit
    have h0A : ω.1 0 ∈ A := hω0 ▸ hx
    rw [hhit.1 ⟨0, h0A⟩, Nat.le_zero.mp (Nat.sInf_le h0A), TauCeti.Probability.arrival_zero,
      ENNReal.coe_zero, expNegENNReal_zero]
  rw [ctmcHittingLaplace_def, integral_congr_ae hae]; simp

end LaplaceDefs

private def hittingArrivalENNReal {X : Type*} (A : Set X) (p : CTMCSpace X) : ℝ≥0∞ := by
  classical
  exact ⨅ n : ℕ, if p.1 n ∈ A then
    (TauCeti.Probability.arrival (fun k (q : ℕ → ℝ≥0) ↦ q k) n p.2 : ℝ≥0∞) else ⊤

private lemma measurable_hittingArrivalENNReal {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] (A : Set X) :
    Measurable (hittingArrivalENNReal A) := by
  classical
  unfold hittingArrivalENNReal
  exact Measurable.iInf fun n ↦ Measurable.ite
    (MeasurableSet.of_discrete.preimage ((measurable_pi_apply n).comp measurable_fst))
    (measurable_coe_nnreal_ennreal.comp
      ((TauCeti.Probability.measurable_arrival (fun k ↦ measurable_pi_apply k) n).comp
        measurable_snd))
    measurable_const

private lemma hittingArrivalENNReal_of_exists {X : Type*} {A : Set X} {w : ℕ → X} (ξ : ℕ → ℝ≥0)
    (hex : ∃ n, w n ∈ A) :
    hittingArrivalENNReal A (w, ξ) =
      (TauCeti.Probability.arrival (fun k (q : ℕ → ℝ≥0) ↦ q k)
        (sInf {n : ℕ | w n ∈ A}) ξ : ℝ≥0∞) := by
  classical
  unfold hittingArrivalENNReal
  have hmem : w (sInf {n : ℕ | w n ∈ A}) ∈ A := Nat.sInf_mem (s := {n : ℕ | w n ∈ A}) hex
  refine le_antisymm (iInf_le_of_le (sInf {n : ℕ | w n ∈ A}) (by rw [ite_eq_left hmem]))
    (le_iInf fun n ↦ ?_)
  by_cases hn : w n ∈ A
  · rw [ite_eq_left hn]
    exact ENNReal.coe_le_coe.mpr (TauCeti.Probability.monotone_arrival _ ξ (Nat.sInf_le hn))
  · rw [ite_eq_right hn]; exact le_top

private lemma hittingArrivalENNReal_of_forall_notMem {X : Type*} {A : Set X} {w : ℕ → X}
    (ξ : ℕ → ℝ≥0) (hnone : ∀ n, w n ∉ A) : hittingArrivalENNReal A (w, ξ) = ⊤ := by
  classical unfold hittingArrivalENNReal; simp [hnone]

private lemma integral_prod_exp_arrival_ctmcJumpLaw {r : ℝ≥0} (hr : 0 < r) {lam : ℝ}
    (hlam : 0 < lam) (m : ℕ) :
    ∫ ξ, Real.exp (-lam *
        (TauCeti.Probability.arrival (fun k (q : ℕ → ℝ≥0) ↦ q k) m ξ : ℝ))
      ∂(ctmcJumpLaw r) = ((r : ℝ) / ((r : ℝ) + lam)) ^ m := by
  let J := ctmcJumpLaw r
  let _ := isProbabilityMeasure_ctmcJumpLaw hr
  let g : ℕ → (ℕ → ℝ≥0) → ℝ := fun k ξ ↦ Real.exp (-lam * (ξ k : ℝ))
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    Real.measurable_exp.comp (measurable_const.mul
      (measurable_coe_nnreal_real.comp (measurable_pi_apply k)))
  have hg_indep : iIndepFun g J :=
    (iIndepFun_eval_ctmcJumpLaw hr).comp (fun _ (x : ℝ≥0) ↦ Real.exp (-lam * (x : ℝ)))
      (fun _ ↦ Real.measurable_exp.comp (measurable_const.mul measurable_coe_nnreal_real))
  have hg_int : ∀ k, ∫ ξ, g k ξ ∂J = (r : ℝ) / ((r : ℝ) + lam) := fun k ↦ by
    have hcomp := (hasLaw_eval_ctmcJumpLaw hr k).integral_comp
      (f := fun x : ℝ ↦ Real.exp (-lam * x))
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    have hr_real : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
    have hmgf := TauCeti.Probability.mgf_id_expMeasure hr_real (t := -lam) (by linarith)
    rw [ProbabilityTheory.mgf] at hmgf
    exact hcomp.trans (by simpa only [id_eq, sub_neg_eq_add] using hmgf)
  have hprod_int : ∀ n : ℕ, ∫ ξ, (∏ k ∈ Finset.range n, g k ξ) ∂J =
      ((r : ℝ) / ((r : ℝ) + lam)) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.prod_range_succ]
      have hind := (hg_indep.indepFun_finsetProd_of_notMem hg_meas
        (Finset.mem_range.not.mpr (Nat.lt_irrefl n))).congr
        (ae_of_all _ fun ξ ↦ Finset.prod_apply ξ (Finset.range n) g) EventuallyEq.rfl
      rw [hind.integral_fun_mul_eq_mul_integral
        (Finset.measurable_prod (Finset.range n) fun k _ ↦ hg_meas k).aestronglyMeasurable
        (hg_meas n).aestronglyMeasurable, ih, hg_int n, pow_succ]
  have hprod_eq : ∀ ξ : ℕ → ℝ≥0,
      Real.exp (-lam * (TauCeti.Probability.arrival (fun k (q : ℕ → ℝ≥0) ↦ q k) m ξ : ℝ)) =
        ∏ k ∈ Finset.range m, g k ξ := fun ξ ↦ by
    rw [TauCeti.Probability.arrival_def, NNReal.coe_sum, Finset.mul_sum, ← Real.exp_sum]
  simp_rw [hprod_eq]; exact hprod_int m

private def discreteDiscountedHit {X : Type*} (A : Set X) (α : ℝ) (w : ℕ → X) : ℝ :=
  {w : ℕ → X | ∃ n, w n ∈ A}.indicator (fun w ↦ α ^ sInf {n : ℕ | w n ∈ A}) w

private lemma measurable_discreteDiscountedHit {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] (A : Set X) (α : ℝ) :
    Measurable (discreteDiscountedHit A α) := by
  let H : ℕ → Set (ℕ → X) := fun m ↦ {w | w m ∈ A ∧ ∀ k < m, w k ∉ A}
  have hA_meas : MeasurableSet A := MeasurableSet.of_discrete
  have hH_meas : ∀ m, MeasurableSet (H m) := fun m ↦ by
    have heq : H m = {w : ℕ → X | w m ∈ A} ∩ ⋂ k ∈ Finset.range m, {w : ℕ → X | w k ∉ A} := by
      ext w; simp [H, Finset.mem_range]
    rw [heq]; exact ((measurable_pi_apply (X := fun _ : ℕ ↦ X) m) hA_meas).inter
      (MeasurableSet.biInter (Finset.range m).countable_toSet fun k _ ↦
        (measurable_pi_apply (X := fun _ : ℕ ↦ X) k) hA_meas.compl)
  have hsInf_meas : Measurable (fun w : ℕ → X ↦ sInf {n : ℕ | w n ∈ A}) := by
    refine measurable_to_countable' fun m ↦ ?_
    have hpre : (fun w : ℕ → X ↦ sInf {n : ℕ | w n ∈ A}) ⁻¹' {m} =
        H m ∪ (if m = 0 then {w : ℕ → X | ∀ n, w n ∉ A} else ∅) := by
      ext w; simp only [mem_preimage, mem_singleton_iff, mem_union, H, mem_ofPred_eq]
      by_cases hex : ∃ n, w n ∈ A
      · have hs := Nat.sInf_mem (s := {n : ℕ | w n ∈ A}) hex
        have hnot : ¬ ∀ n, w n ∉ A := fun hall ↦ let ⟨n, hn⟩ := hex; hall n hn
        refine ⟨fun h ↦ h ▸ Or.inl ⟨hs, fun k hk hkA ↦
          hk.not_ge (Nat.sInf_le (s := {n : ℕ | w n ∈ A}) hkA)⟩, ?_⟩
        rintro (⟨hmA, hmin⟩ | h2)
        · exact le_antisymm (Nat.sInf_le (s := {n : ℕ | w n ∈ A}) hmA)
            (not_lt.mp fun hlt ↦ hmin _ hlt hs)
        · by_cases hm0 : m = 0
          · rw [ite_eq_left hm0] at h2; exact absurd h2 hnot
          · rw [ite_eq_right hm0] at h2; exact False.elim h2
      · have hnone : ∀ n, w n ∉ A := by push Not at hex; exact hex
        have hs0 : sInf {n : ℕ | w n ∈ A} = 0 := by
          have hemp : {n : ℕ | w n ∈ A} = ∅ := by ext n; simp [hnone n]
          simp [hemp]
        rw [hs0]; by_cases hm0 : m = 0
        · subst hm0; simp [hnone]
        · simp [hm0, hnone, Ne.symm hm0]
    rw [hpre]; refine (hH_meas m).union ?_
    by_cases hm0 : m = 0
    · rw [ite_eq_left hm0]
      have hc : {w : ℕ → X | ∀ n, w n ∉ A} = ⋂ n : ℕ, {w | w n ∉ A} := by ext w; simp
      rw [hc]
      exact MeasurableSet.iInter fun n ↦ (measurable_pi_apply (X := fun _ : ℕ ↦ X) n) hA_meas.compl
    · rw [ite_eq_right hm0]; exact MeasurableSet.empty
  have hex_meas : MeasurableSet {w : ℕ → X | ∃ n, w n ∈ A} := by
    have hu : {w : ℕ → X | ∃ n, w n ∈ A} = ⋃ n : ℕ, {w | w n ∈ A} := by ext w; simp
    rw [hu]; exact MeasurableSet.iUnion fun n ↦ (measurable_pi_apply (X := fun _ : ℕ ↦ X) n) hA_meas
  exact ((measurable_of_countable (fun m : ℕ ↦ α ^ m)).comp hsInf_meas).indicator hex_meas

private lemma discreteDiscountedHit_eq_mul_shift_of_notMem {X : Type*} {A : Set X} {α : ℝ}
    {w : ℕ → X} (hw0 : w 0 ∉ A) :
    discreteDiscountedHit A α w =
      α * discreteDiscountedHit A α (TauCeti.Probability.shift X w) := by
  dsimp only [discreteDiscountedHit]
  by_cases hex' : ∃ k, TauCeti.Probability.shift X w k ∈ A
  · have hex : ∃ n, w n ∈ A := let ⟨k, hk⟩ := hex'; ⟨k + 1, hk⟩
    have hsInf : sInf {n : ℕ | w n ∈ A} =
        sInf {k : ℕ | TauCeti.Probability.shift X w k ∈ A} + 1 := by
      have hs' : w (sInf {k : ℕ | TauCeti.Probability.shift X w k ∈ A} + 1) ∈ A :=
        Nat.sInf_mem (s := {k : ℕ | TauCeti.Probability.shift X w k ∈ A}) hex'
      have hs : w (sInf {n : ℕ | w n ∈ A}) ∈ A := Nat.sInf_mem (s := {n : ℕ | w n ∈ A}) hex
      refine le_antisymm (Nat.sInf_le (s := {n : ℕ | w n ∈ A}) hs') ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.mpr
        (Nat.pos_of_ne_zero fun h0 ↦ hw0 (h0 ▸ hs))
      have hkA : TauCeti.Probability.shift X w k ∈ A := by
        simpa only [TauCeti.Probability.shift_apply, ← hk] using hs
      have hle := Nat.sInf_le (s := {k : ℕ | TauCeti.Probability.shift X w k ∈ A}) hkA
      omega
    rw [Set.indicator_of_mem hex, Set.indicator_of_mem hex', hsInf, pow_succ']
  · have hex : ¬ ∃ n, w n ∈ A := by rintro ⟨_ | k, hn⟩; exacts [hw0 hn, hex' ⟨k, hn⟩]
    rw [Set.indicator_of_notMem hex, Set.indicator_of_notMem hex', mul_zero]

section DirichletResolvent
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma ae_ctmcHittingTime_eq_hittingArrivalENNReal (μ : X → ℝ) (hμ : IsProbDist μ)
    (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) (A : Set X) :
    ∀ᵐ ω ∂(ctmcLaw μ hμ L hL), ctmcHittingTime A ω = hittingArrivalENNReal A ω := by
  filter_upwards [ae_ctmcHittingTime_eq_arrival_sInf μ hμ L hL A] with ⟨w, ξ⟩ hhit
  by_cases hex : ∃ n, w n ∈ A
  · rw [hhit.1 hex, hittingArrivalENNReal_of_exists ξ hex]
    simp only [TauCeti.Probability.arrival_def]
  · push Not at hex; rw [hhit.2 hex, hittingArrivalENNReal_of_forall_notMem ξ hex]

private lemma ctmcHittingLaplace_point_eq_integral_discrete (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (A : Set X) {lam : ℝ} (hlam : 0 < lam) (z : X) :
    ctmcHittingLaplace (Pi.single z 1) (diracProbDist z) L hL A lam =
      ∫ w, discreteDiscountedHit A (ctmcClockRate L / (ctmcClockRate L + lam)) w
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac z) (ctmcUniformizedKernel L hL)) := by
  have hr_nn : 0 < ctmcRateNNReal L hL := ctmcRateNNReal_pos hL
  let _ := isProbabilityMeasure_ctmcJumpLaw hr_nn
  have hae := ae_ctmcHittingTime_eq_hittingArrivalENNReal (Pi.single z 1) (diracProbDist z) L hL A
  rw [ctmcHittingLaplace_def, integral_congr_ae (hae.mono fun ω hω ↦ by rw [hω]),
    ← ctmcPointLaw_def, ctmcPointLaw_eq_dirac_prod,
    integral_prod _ (integrable_expNegENNReal_comp hlam.le (measurable_hittingArrivalENNReal A))]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  by_cases hex : ∃ n, w n ∈ A
  · have hcongr : (fun y : ℕ → ℝ≥0 ↦ expNegENNReal lam (hittingArrivalENNReal A (w, y))) =
        fun y ↦ Real.exp (-lam * (TauCeti.Probability.arrival (fun k (q : ℕ → ℝ≥0) ↦ q k)
          (sInf {n : ℕ | w n ∈ A}) y : ℝ)) :=
      funext fun y ↦ by rw [hittingArrivalENNReal_of_exists y hex, expNegENNReal_coe]
    rw [hcongr, integral_prod_exp_arrival_ctmcJumpLaw hr_nn hlam (sInf {n : ℕ | w n ∈ A})]
    dsimp only [discreteDiscountedHit, ctmcRateNNReal]; rw [Set.indicator_of_mem hex]; rfl
  · have hnone : ∀ n, w n ∉ A := by push Not at hex; exact hex
    have hcongr : (fun y : ℕ → ℝ≥0 ↦ expNegENNReal lam (hittingArrivalENNReal A (w, y))) =
        fun _ ↦ 0 :=
      funext fun y ↦ by rw [hittingArrivalENNReal_of_forall_notMem y hnone, expNegENNReal_top]
    rw [hcongr, integral_zero]
    dsimp only [discreteDiscountedHit]; rw [Set.indicator_of_notMem hex]

/-- **Dirichlet resolvent equation for `ctmcHittingLaplace`.** For `0 < lam` and every state
`x ∉ A`, the point-started Laplace transform vector
`u y = ctmcHittingLaplace (Pi.single y 1) (diracProbDist y) L hL A lam` satisfies
`lam * u x - (L *ᵥ u) x = 0`. -/
theorem ctmcHittingLaplace_dirichlet_eq (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator)
    (A : Set X) {lam : ℝ} (hlam : 0 < lam) {x : X} (hx : x ∉ A) :
    lam * ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL A lam -
      (L *ᵥ fun y ↦ ctmcHittingLaplace (Pi.single y 1) (diracProbDist y) L hL A lam) x = 0 := by
  let r : ℝ := ctmcClockRate L
  have hr : 0 < r := ctmcClockRate_pos hL
  have hrlam : 0 < r + lam := by linarith
  let α : ℝ := r / (r + lam)
  let P_mat : Matrix X X ℝ := L.uniformizedChain r
  have hP := Matrix.isStochasticMatrix_uniformizedChain hL hr (departureRate_le_ctmcClockRate L)
  let κ := ctmcUniformizedKernel L hL
  let u : X → ℝ := fun y ↦ ctmcHittingLaplace (Pi.single y 1) (diracProbDist y) L hL A lam
  let ψ : (ℕ → X) → ℝ := discreteDiscountedHit A α
  have hψ_meas : Measurable ψ := measurable_discreteDiscountedHit A α
  have hψ_bdd : ∀ w : ℕ → X, ‖ψ w‖ ≤ 1 := fun w ↦ by
    dsimp only [ψ, discreteDiscountedHit]
    by_cases hex : ∃ n, w n ∈ A
    · rw [Set.indicator_of_mem hex, Real.norm_of_nonneg (pow_nonneg (div_nonneg hr.le hrlam.le) _)]
      exact pow_le_one₀ (div_nonneg hr.le hrlam.le) ((div_le_one hrlam).mpr (by linarith))
    · rw [Set.indicator_of_notMem hex]; simp
  have hu_eq : ∀ z : X, u z = ∫ w, ψ w ∂(TauCeti.Probability.markovChainLaw (Measure.dirac z) κ) :=
    fun z ↦ ctmcHittingLaplace_point_eq_integral_discrete L hL A hlam z
  have hshift_ae : ∀ᵐ w ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) κ),
      ψ w = α * ψ ((TauCeti.Probability.shift X)^[1] w) := by
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x] with w hw0
    rw [Function.iterate_one]; exact discreteDiscountedHit_eq_mul_shift_of_notMem (hw0 ▸ hx)
  have hmc_κx := markovChainLaw_sum_dirac (κ x) (fun y ↦ P_mat x y)
    (measure_eq_sum_dirac_of_singleton _ _ fun y ↦
      stochasticMatrixKernel_apply_singleton P_mat hP.nonneg hP.row_sum x y) κ
  have hint_κx : Integrable ψ (TauCeti.Probability.markovChainLaw (κ x) κ) :=
    (integrable_const (1 : ℝ)).mono' hψ_meas.aestronglyMeasurable (ae_of_all _ hψ_bdd)
  have hstep : u x = α * (P_mat *ᵥ u) x := by
    rw [hu_eq x, integral_congr_ae hshift_ae, integral_const_mul,
      ← integral_map (TauCeti.Probability.measurable_shift_iterate 1).aemeasurable
        hψ_meas.aestronglyMeasurable,
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable]
    congr 1; rw [hmc_κx] at hint_κx ⊢
    rw [integral_finset_sum_measure' _ _ hint_κx, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hP.nonneg x y), ← hu_eq y]
  have hPu : (P_mat *ᵥ u) x = u x + r⁻¹ * (L *ᵥ u) x := by
    dsimp only [P_mat]
    rw [Matrix.uniformizedChain_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : (r + lam) * u x = r * (P_mat *ᵥ u) x := by
    rw [hstep]; dsimp only [α]; field_simp [hrlam.ne']
  rw [hPu] at hlin
  have hrL : r * (r⁻¹ * (L *ᵥ u) x) = (L *ᵥ u) x := by
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  change lam * u x - (L *ᵥ u) x = 0; linarith

/-- **Uniqueness of the Dirichlet resolvent solution.** For `0 < lam`, any vector `v : X → ℝ`
satisfying `v x = 1` on `A` and `lam * v x - (L *ᵥ v) x = 0` outside `A` coincides with the
point-started Laplace transform of `ctmcHittingTime A`. -/
theorem eq_ctmcHittingLaplace_of_dirichlet (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator)
    (A : Set X) {lam : ℝ} (hlam : 0 < lam) {v : X → ℝ} (hmem : ∀ x ∈ A, v x = 1)
    (hdir : ∀ x ∉ A, lam * v x - (L *ᵥ v) x = 0) :
    v = fun x ↦ ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL A lam := by
  let u : X → ℝ := fun x ↦ ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL A lam
  let w : X → ℝ := fun x ↦ v x - u x
  obtain ⟨x₀, -, hx₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun x : X ↦ |w x|) Finset.univ_nonempty
  have hmax_zero : |w x₀| ≤ 0 := by
    by_cases hx₀ : x₀ ∈ A
    · have hw0 : w x₀ = 0 := by
        dsimp only [w, u]; rw [hmem x₀ hx₀, ctmcHittingLaplace_point_of_mem L hL hx₀ lam, sub_self]
      simp [hw0]
    · have hLw : lam * w x₀ = (L *ᵥ w) x₀ := by
        have hsub : (L *ᵥ v) x₀ - (L *ᵥ u) x₀ = (L *ᵥ w) x₀ := by
          change (L *ᵥ v - L *ᵥ u) x₀ = (L *ᵥ (v - u)) x₀; rw [Matrix.mulVec_sub]
        linarith [hdir x₀ hx₀, ctmcHittingLaplace_dirichlet_eq L hL A hlam hx₀, hsub]
      have hsplit : (L *ᵥ w) x₀ = L x₀ x₀ * w x₀ + ∑ y ∈ Finset.univ.erase x₀, L x₀ y * w y := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      have heq : (lam + L.departureRate x₀) * w x₀ = ∑ y ∈ Finset.univ.erase x₀, L x₀ y * w y := by
        linarith [hLw, hsplit,
          show (-L.departureRate x₀) * w x₀ = L x₀ x₀ * w x₀ by
            rw [hL.diag_eq_neg_departureRate x₀]]
      have hpos : 0 < lam + L.departureRate x₀ := by
        linarith [Matrix.departureRate_nonneg hL.isMetzler x₀]
      have habs_lhs : (lam + L.departureRate x₀) * |w x₀| =
          |∑ y ∈ Finset.univ.erase x₀, L x₀ y * w y| := by rw [← heq, abs_mul, abs_of_pos hpos]
      have habs_rhs : |∑ y ∈ Finset.univ.erase x₀, L x₀ y * w y| ≤
          L.departureRate x₀ * |w x₀| := by
        calc |∑ y ∈ Finset.univ.erase x₀, L x₀ y * w y|
            ≤ ∑ y ∈ Finset.univ.erase x₀, |L x₀ y * w y| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ y ∈ Finset.univ.erase x₀, L x₀ y * |w y| := Finset.sum_congr rfl fun y hy ↦ by
                rw [abs_mul, abs_of_nonneg (hL.offDiag (Finset.ne_of_mem_erase hy).symm)]
          _ ≤ ∑ y ∈ Finset.univ.erase x₀, L x₀ y * |w x₀| :=
              Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
                (hx₀_max y (Finset.mem_univ y)) (hL.offDiag (Finset.ne_of_mem_erase hy).symm)
          _ = L.departureRate x₀ * |w x₀| := by rw [← Finset.sum_mul, Matrix.departureRate_def]
      nlinarith
  ext x
  have hwx0 : w x = 0 := abs_nonpos_iff.mp ((hx₀_max x (Finset.mem_univ x)).trans hmax_zero)
  dsimp only [w, u] at hwx0; linarith

end DirichletResolvent

private lemma exp_diff_quot_monotoneOn (t : ℝ) :
    MonotoneOn (fun c : ℝ ↦ c * (1 - Real.exp (-t * c⁻¹))) (Ici 1) := by
  let f : ℝ → ℝ := fun c ↦ c * (1 - Real.exp (-t * c⁻¹))
  have hderiv : ∀ c : ℝ, 0 < c →
      HasDerivAt f (1 - (1 + t * c⁻¹) * Real.exp (-(t * c⁻¹))) c := fun c hc ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -t * x⁻¹) (-t * -(c ^ 2)⁻¹) c :=
      (hasDerivAt_inv hc.ne').const_mul (-t)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-t * x⁻¹))
        (0 - Real.exp (-t * c⁻¹) * (-t * -(c ^ 2)⁻¹)) c :=
      (hasDerivAt_const c (1 : ℝ)).sub h1.exp
    refine ((hasDerivAt_id' c).mul h2).congr_deriv ?_
    rw [show -t * c⁻¹ = -(t * c⁻¹) by ring]; field_simp [hc.ne']; ring
  have hcont : ContinuousOn f (Ici 1) := fun c hc ↦
    (hderiv c (lt_of_lt_of_le zero_lt_one hc)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Ici 1)) := fun c hc ↦ by
    rw [interior_Ici] at hc
    exact (hderiv c (lt_trans zero_lt_one hc)).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont hdiff fun c hc ↦ ?_
  rw [interior_Ici] at hc; rw [(hderiv c (lt_trans zero_lt_one hc)).deriv]
  set u : ℝ := t * c⁻¹
  have hmul := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u] : 1 + u ≤ Real.exp u)
    (Real.exp_pos (-u)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith

private lemma laplaceDiffQuot_mono (z : ℝ≥0∞) :
    Monotone (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 - expNegENNReal (1 / ((n + 1 : ℕ) : ℝ)) z)) := by
  intro i j hij; dsimp only
  rcases eq_or_ne z ⊤ with rfl | hz
  · rw [expNegENNReal_top, expNegENNReal_top, sub_zero, mul_one, mul_one]
    exact_mod_cast Nat.add_le_add_right hij 1
  · rw [expNegENNReal_def, expNegENNReal_def, ite_eq_right hz, ite_eq_right hz]
    simpa only [one_div, neg_mul, mul_comm (((i + 1 : ℕ) : ℝ))⁻¹,
      mul_comm (((j + 1 : ℕ) : ℝ))⁻¹] using exp_diff_quot_monotoneOn z.toReal
      (mem_Ici.mpr (by exact_mod_cast Nat.succ_pos i))
      (mem_Ici.mpr (by exact_mod_cast Nat.succ_pos j))
      (by exact_mod_cast Nat.add_le_add_right hij 1)

private lemma iSup_laplaceDiffQuot_eq (z : ℝ≥0∞) :
    (⨆ n : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) *
      (1 - expNegENNReal (1 / ((n + 1 : ℕ) : ℝ)) z))) = z := by
  rcases eq_or_ne z ⊤ with rfl | hz
  · have hg_top : ∀ n : ℕ,
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (1 - expNegENNReal (1 / ((n + 1 : ℕ) : ℝ)) ⊤)) =
          ((n + 1 : ℕ) : ℝ≥0∞) := fun n ↦ by
      rw [expNegENNReal_top, sub_zero, mul_one]; exact ENNReal.ofReal_natCast (n + 1)
    rw [iSup_congr hg_top, eq_top_iff, le_iSup_iff]; intro b hb
    rcases eq_or_ne b ⊤ with rfl | hb_ne
    · exact le_rfl
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb_ne
      exact False.elim (hn.not_ge ((Nat.cast_le.mpr (Nat.le_succ n)).trans (hb n)))
  · let g : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * (1 - expNegENNReal (1 / ((n + 1 : ℕ) : ℝ)) z)
    set t : ℝ := z.toReal
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    have hg_eq : ∀ n : ℕ, g n = ((n + 1 : ℕ) : ℝ) *
        (1 - Real.exp (-t * (((n + 1 : ℕ) : ℝ))⁻¹)) := fun n ↦ by
      dsimp only [g]; rw [expNegENNReal_def, ite_eq_right hz]; congr 3; ring
    have hg_le : ∀ n : ℕ, g n ≤ t := fun n ↦ by
      rw [hg_eq n]; set c : ℝ := ((n + 1 : ℕ) : ℝ); have hc : 0 < c := by positivity
      calc c * (1 - Real.exp (-t * c⁻¹))
          ≤ c * (t * c⁻¹) := mul_le_mul_of_nonneg_left
              (by linarith [Real.add_one_le_exp (-t * c⁻¹)]) hc.le
        _ = t := by field_simp [hc.ne']
    have hg_ge : ∀ n : ℕ, t / (1 + t / ((n + 1 : ℕ) : ℝ)) ≤ g n := fun n ↦ by
      rw [hg_eq n]; set c : ℝ := ((n + 1 : ℕ) : ℝ)
      have hc : 0 < c := by positivity
      have hden : 0 < 1 + t * c⁻¹ := by positivity
      have hexp : Real.exp (-(t * c⁻¹)) * (1 + t * c⁻¹) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (t * c⁻¹)] : 1 + t * c⁻¹ ≤ Real.exp (t * c⁻¹))
          (Real.exp_pos (-(t * c⁻¹))).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      have hexp' : Real.exp (-t * c⁻¹) ≤ (1 + t * c⁻¹)⁻¹ := by
        have hdiv := (le_div_iff₀ hden).mpr hexp; rwa [one_div, ← neg_mul] at hdiv
      calc t / (1 + t / c)
          = c * (1 - (1 + t * c⁻¹)⁻¹) := by
              rw [div_eq_mul_inv (a := t) (b := c)]; field_simp [hc.ne', hden.ne']; ring
        _ ≤ c * (1 - Real.exp (-t * c⁻¹)) :=
              mul_le_mul_of_nonneg_left (sub_le_sub_left hexp' 1) hc.le
    have hlim_low : Tendsto (fun n : ℕ ↦ t / (1 + t / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 t) := by
      have hc_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      have hden1 : Tendsto (fun n : ℕ ↦ 1 + t / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := t)).div_atTop hc_top)
      have hdiv := (tendsto_const_nhds (x := t)).div hden1 one_ne_zero
      rwa [div_one] at hdiv
    have hg_tend :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds hg_ge hg_le
    have hofReal_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (g n)) atTop (𝓝 z) :=
      ENNReal.ofReal_toReal hz ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg_tend
    exact tendsto_nhds_unique
      (tendsto_atTop_iSup fun _ _ hij ↦ ENNReal.ofReal_le_ofReal (laplaceDiffQuot_mono z hij))
      hofReal_tend

section ExpectedHittingBridge
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Monotone-convergence Laplace bridge for `ctmcExpectedHittingTime`.** The expected first
hitting time `𝔼_μ[τ_A(L)]` equals the supremum over `n : ℕ` of the scaled Laplace difference
quotients `(n + 1) * (1 - 𝔼_μ[e^{-\tau_A(L) / (n + 1)}])`. -/
theorem ctmcExpectedHittingTime_eq_iSup_laplace (μ : X → ℝ) (hμ : IsProbDist μ)
    (L : Matrix X X ℝ) (hL : L.IsMarkovGenerator) (A : Set X) :
    ctmcExpectedHittingTime μ hμ L hL A =
      ⨆ n : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) *
        (1 - ctmcHittingLaplace μ hμ L hL A (1 / ((n + 1 : ℕ) : ℝ)))) := by
  let P := ctmcLaw μ hμ L hL
  let τ : CTMCSpace X → ℝ≥0∞ := ctmcHittingTime A
  have hτ_meas : Measurable τ := measurable_ctmcHittingTime A
  let g : ℕ → CTMCSpace X → ℝ := fun n ω ↦
    ((n + 1 : ℕ) : ℝ) * (1 - expNegENNReal (1 / ((n + 1 : ℕ) : ℝ)) (τ ω))
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦
    measurable_const.mul (measurable_const.sub
      ((measurable_expNegENNReal (1 / ((n + 1 : ℕ) : ℝ))).comp hτ_meas))
  have hg_nonneg : ∀ (n : ℕ) (ω : CTMCSpace X), 0 ≤ g n ω := fun _ ω ↦
    mul_nonneg (by positivity) (sub_nonneg.mpr (expNegENNReal_le_one (by positivity) (τ ω)))
  have hg_int : ∀ n : ℕ, Integrable (g n) P := fun _ ↦
    ((integrable_const (1 : ℝ)).sub
      (integrable_expNegENNReal_comp (by positivity) hτ_meas)).const_mul _
  have hg_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → ∀ ω,
      ENNReal.ofReal (g i ω) ≤ ENNReal.ofReal (g j ω) :=
    fun _ _ hij ω ↦ ENNReal.ofReal_le_ofReal (laplaceDiffQuot_mono (τ ω) hij)
  have hint_eq : ∀ n : ℕ, ∫ ω, g n ω ∂P =
      ((n + 1 : ℕ) : ℝ) * (1 - ctmcHittingLaplace μ hμ L hL A (1 / ((n + 1 : ℕ) : ℝ))) :=
    fun n ↦ by
      dsimp only [g]
      rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ))
        (integrable_expNegENNReal_comp (by positivity) hτ_meas), integral_const, probReal_univ,
        one_smul, ← ctmcHittingLaplace_def]
  rw [ctmcExpectedHittingTime_def]
  change ∫⁻ ω, τ ω ∂P = _
  rw [lintegral_congr (fun ω ↦ (iSup_laplaceDiffQuot_eq (τ ω)).symm),
    lintegral_iSup (f := fun n ω ↦ ENNReal.ofReal (g n ω))
      (fun n ↦ ENNReal.measurable_ofReal.comp (hg_meas n)) hg_mono]
  refine iSup_congr fun n ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n) (ae_of_all P (hg_nonneg n)), hint_eq n]

end ExpectedHittingBridge
end LaplaceAndResolvent

end Papers.arxiv_2303_03650

end

end
