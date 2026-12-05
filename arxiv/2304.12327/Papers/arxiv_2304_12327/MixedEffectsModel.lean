module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12327.Errata
public import Papers.arxiv_2304_12327.ProhorovFramework

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Discrete-Time Mixed-Effects Model, Likelihoods, and Finite-Dimensional MLE Convergence

Formalization of Section 3 (discrete-time dynamical mixed-effects observation model, densities,
likelihoods, finite-dimensional Dirac-mixture approximating likelihoods, and `logsumexp`
reformulation), Section 4 Theorem 1 (existence of a measurable nonparametric maximum likelihood
estimator), and Section 5 Theorem 3 (existence and subsequence convergence of finite-dimensional
Galerkin/Dirac-mixture approximations) of Asserian, Luczak, and Rosen (`arXiv:2304.12327v1`).

## Main declarations

- **Section 3 (Discrete-time model and likelihoods)**: `discreteTrajectoryState`,
  `discreteTrajectoryOutput`, `obsDensity`, `mixedSubjectLikelihood`, `mixedJointLikelihood`,
  `IsGlobalMLE`, `approxSubjectLikelihood`, `approxJointLikelihood`, `IsApproxMLE`,
  `approxJointLikelihood_diracMixture`, `log_approxJointLikelihood_eq_logsumexp`.
- **Section 4, Theorem 1 (Measurable MLE existence)**: `exists_measurable_mle`.
- **Section 5, Assumptions A1–A3 and Theorem 3**: `ApproxLikelihoodAssumptions`,
  `exists_approx_mle`, `exists_subseq_tendsto_mle`.
- **Non-vacuity witness on `ParamBox`**: `witness_paramBox_approxAssumptions_and_convergence`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (`\label{sec:3}`, lines 277–345): discrete-time state/output recurrence (lines
  281–289), observation density `f_i` (`\ref{eq.f}`, line 302), subject likelihood `\mathcal{L}_i`
  (`\ref{eq.Li}`, line 310), joint likelihood `\mathcal{L}_{\mathbf{n},m}` (`\ref{eq.Lnm}`, line
  316), global MLE (`\ref{eq.Pnm}`/`\ref{Phatnm}`, lines 323, 330), and finite-dimensional
  approximating MLE (`\ref{eq.PhatnmNM}`, line 341).
- Section 4 (`\label{sec:4}`, Theorem 1, lines 355–363): `exists_measurable_mle`.
- Section 5 (`\label{sec:5}`, Assumptions A1–A3, Theorem 3 `\label{Thm:compconv}`, and
  `logsumexp` identity `\ref{eq.logsumexp}`, lines 391–443): `ApproxLikelihoodAssumptions`,
  `exists_approx_mle`, `exists_subseq_tendsto_mle`, `log_approxJointLikelihood_eq_logsumexp`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Real Topology BoundedContinuousFunction

namespace Papers.arxiv_2304_12327

/-! ### Section 3: Discrete-Time Mixed-Effects Model and Likelihoods -/

section DiscreteModelAndLikelihoods

/-- Recursive discrete-time state trajectory `x_{k,i}(q_i)` (`main.tex` lines 281–284) starting
from initial state `x_{0,i} = φ₀` under transition maps `g k : H → U → Q → H` and inputs
`u : ℕ → U`. -/
@[expose] def discreteTrajectoryState {H U Q : Type*} (g : ℕ → H → U → Q → H)
    (φ₀ : H) (u : ℕ → U) (q : Q) : ℕ → H
  | 0 => φ₀
  | k + 1 => g k (discreteTrajectoryState g φ₀ u q k) (u k) q

/-- Initial value `x_{0,i}(q_i) = φ₀` of `discreteTrajectoryState`. -/
@[simp, grind =]
theorem discreteTrajectoryState_zero {H U Q : Type*} (g : ℕ → H → U → Q → H)
    (φ₀ : H) (u : ℕ → U) (q : Q) :
    discreteTrajectoryState g φ₀ u q 0 = φ₀ := rfl

/-- One-step recurrence `x_{k+1,i}(q_i) = g_k(x_{k,i}(q_i), u_{k,i}; q_i)` of
`discreteTrajectoryState`. -/
@[simp, grind =]
theorem discreteTrajectoryState_succ {H U Q : Type*} (g : ℕ → H → U → Q → H)
    (φ₀ : H) (u : ℕ → U) (q : Q) (k : ℕ) :
    discreteTrajectoryState g φ₀ u q (k + 1) =
      g k (discreteTrajectoryState g φ₀ u q k) (u k) q := rfl

/-- Discrete-time scalar output `y_{k+1,i}(q_i) = h_k(x_{k+1,i}(q_i), φ₀, u_{k+1,i}; q_i)`
(`main.tex` line 287, indexed by `k : ℕ` for observation step `k + 1`). -/
@[expose] def discreteTrajectoryOutput {H U Q : Type*} (g : ℕ → H → U → Q → H)
    (h : ℕ → H → H → U → Q → ℝ) (φ₀ : H) (u : ℕ → U) (q : Q) (k : ℕ) : ℝ :=
  h k (discreteTrajectoryState g φ₀ u q (k + 1)) φ₀ (u (k + 1)) q

/-- Definitional unfolding of `discreteTrajectoryOutput`. -/
theorem discreteTrajectoryOutput_def {H U Q : Type*} (g : ℕ → H → U → Q → H)
    (h : ℕ → H → H → U → Q → ℝ) (φ₀ : H) (u : ℕ → U) (q : Q) :
    discreteTrajectoryOutput g h φ₀ u q =
      fun k ↦ h k (discreteTrajectoryState g φ₀ u q (k + 1)) φ₀ (u (k + 1)) q := rfl

/-- Pointwise evaluation of `discreteTrajectoryOutput`. -/
@[simp, grind =]
theorem discreteTrajectoryOutput_apply {H U Q : Type*} (g : ℕ → H → U → Q → H)
    (h : ℕ → H → H → U → Q → ℝ) (φ₀ : H) (u : ℕ → U) (q : Q) (k : ℕ) :
    discreteTrajectoryOutput g h φ₀ u q k =
      h k (discreteTrajectoryState g φ₀ u q (k + 1)) φ₀ (u (k + 1)) q := rfl

/-- Subject-level observation density `f_i(v; q_i) = ∏_{k=1}^{n_i} φ(v_k - y_{k,i}(q_i))`
(`main.tex`, `\ref{eq.f}`, line 302). -/
@[expose] def obsDensity {n : ℕ} {Q : Type*} (φ : ℝ → ℝ) (y : Q → Fin n → ℝ)
    (v : Fin n → ℝ) (q : Q) : ℝ :=
  ∏ k : Fin n, φ (v k - y q k)

/-- Definitional unfolding of `obsDensity`. -/
theorem obsDensity_def {n : ℕ} {Q : Type*} (φ : ℝ → ℝ) (y : Q → Fin n → ℝ)
    (v : Fin n → ℝ) (q : Q) :
    obsDensity φ y v q = ∏ k : Fin n, φ (v k - y q k) := rfl

/-- Pointwise evaluation of `obsDensity`. -/
@[simp, grind =]
theorem obsDensity_apply {n : ℕ} {Q : Type*} (φ : ℝ → ℝ) (y : Q → Fin n → ℝ)
    (v : Fin n → ℝ) (q : Q) :
    obsDensity φ y v q = ∏ k : Fin n, φ (v k - y q k) := rfl

/-- Nonnegativity of `obsDensity` when the error density `φ` is nonnegative. -/
theorem obsDensity_nonneg {n : ℕ} {Q : Type*} {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (y : Q → Fin n → ℝ) (v : Fin n → ℝ) (q : Q) :
    0 ≤ obsDensity φ y v q :=
  Finset.prod_nonneg fun k _ ↦ hφ (v k - y q k)

/-- Strict positivity of `obsDensity` when the error density `φ` is strictly positive. -/
theorem obsDensity_pos {n : ℕ} {Q : Type*} {φ : ℝ → ℝ} (hφ : ∀ x, 0 < φ x)
    (y : Q → Fin n → ℝ) (v : Fin n → ℝ) (q : Q) :
    0 < obsDensity φ y v q :=
  Finset.prod_pos fun k _ ↦ hφ (v k - y q k)

/-- Continuity of `q ↦ obsDensity φ y v q` when `φ` and `q ↦ y q k` are continuous. -/
theorem continuous_obsDensity {n : ℕ} {Q : Type*} [TopologicalSpace Q] {φ : ℝ → ℝ}
    (hφ : Continuous φ) {y : Q → Fin n → ℝ} (hy : ∀ k, Continuous fun q ↦ y q k)
    (v : Fin n → ℝ) :
    Continuous (obsDensity φ y v) := by
  classical
  rw [show obsDensity φ y v = fun q ↦ ∏ k : Fin n, φ (v k - y q k) from rfl]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact (hφ.comp (continuous_const.sub (hy k))).mul ih

/-- Measurability of `v ↦ obsDensity φ y v q` when `φ` is measurable. -/
theorem measurable_obsDensity {n : ℕ} {Q : Type*} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (y : Q → Fin n → ℝ) (q : Q) :
    Measurable fun v ↦ obsDensity φ y v q :=
  Finset.measurable_prod Finset.univ fun k _ ↦
    hφ.comp ((measurable_pi_apply k).sub measurable_const)

/-- Subject-level likelihood contribution `L_i(P; Y_i) = ∫_Q f_i(Y_i; q_i) dP(q_i)`
(`main.tex`, `\ref{eq.Li}`, line 310). -/
@[expose] def mixedSubjectLikelihood {n : ℕ} {Q : Type*} [MeasurableSpace Q]
    (f : (Fin n → ℝ) → Q → ℝ) (P : ProbabilityMeasure Q) (v : Fin n → ℝ) : ℝ :=
  ∫ q, f v q ∂(P : Measure Q)

/-- Definitional unfolding of `mixedSubjectLikelihood`. -/
theorem mixedSubjectLikelihood_def {n : ℕ} {Q : Type*} [MeasurableSpace Q]
    (f : (Fin n → ℝ) → Q → ℝ) (P : ProbabilityMeasure Q) (v : Fin n → ℝ) :
    mixedSubjectLikelihood f P v = ∫ q, f v q ∂(P : Measure Q) := rfl

/-- Pointwise evaluation of `mixedSubjectLikelihood`. -/
@[simp, grind =]
theorem mixedSubjectLikelihood_apply {n : ℕ} {Q : Type*} [MeasurableSpace Q]
    (f : (Fin n → ℝ) → Q → ℝ) (P : ProbabilityMeasure Q) (v : Fin n → ℝ) :
    mixedSubjectLikelihood f P v = ∫ q, f v q ∂(P : Measure Q) := rfl

/-- Joint `m`-subject likelihood `L_{n,m}(P; Y) = ∏_{i=1}^m L_i(P; Y_i)`
(`main.tex`, `\ref{eq.Lnm}`, line 316). -/
@[expose] def mixedJointLikelihood {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ) (P : ProbabilityMeasure Q)
    (Y : ∀ i : Fin m, Fin (n i) → ℝ) : ℝ :=
  ∏ i : Fin m, mixedSubjectLikelihood (f i) P (Y i)

/-- Definitional unfolding of `mixedJointLikelihood`. -/
theorem mixedJointLikelihood_def {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ) (P : ProbabilityMeasure Q)
    (Y : ∀ i : Fin m, Fin (n i) → ℝ) :
    mixedJointLikelihood f P Y = ∏ i : Fin m, mixedSubjectLikelihood (f i) P (Y i) := rfl

/-- Pointwise evaluation of `mixedJointLikelihood`. -/
@[simp, grind =]
theorem mixedJointLikelihood_apply {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ) (P : ProbabilityMeasure Q)
    (Y : ∀ i : Fin m, Fin (n i) → ℝ) :
    mixedJointLikelihood f P Y = ∏ i : Fin m, mixedSubjectLikelihood (f i) P (Y i) := rfl

/-- Global nonparametric maximum likelihood estimator predicate (`main.tex`, `\ref{eq.Pnm}` and
`\ref{Phatnm}`, lines 323, 330): `P_hat ∈ P(Q)` maximizes `L_{n,m}(·; Y)` over `P(Q)`. -/
@[expose] def IsGlobalMLE {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ)
    (Y : ∀ i : Fin m, Fin (n i) → ℝ) (P_hat : ProbabilityMeasure Q) : Prop :=
  ∀ P : ProbabilityMeasure Q, mixedJointLikelihood f P Y ≤ mixedJointLikelihood f P_hat Y

/-- Definitional unfolding of `IsGlobalMLE`. -/
theorem isGlobalMLE_def {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ)
    (Y : ∀ i : Fin m, Fin (n i) → ℝ) (P_hat : ProbabilityMeasure Q) :
    IsGlobalMLE f Y P_hat =
      (∀ P : ProbabilityMeasure Q, mixedJointLikelihood f P Y ≤ mixedJointLikelihood f P_hat Y) :=
  rfl

/-- Characterization of `IsGlobalMLE`. -/
@[simp]
theorem isGlobalMLE_iff {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ)
    (Y : ∀ i : Fin m, Fin (n i) → ℝ) (P_hat : ProbabilityMeasure Q) :
    IsGlobalMLE f Y P_hat ↔
      ∀ P : ProbabilityMeasure Q, mixedJointLikelihood f P Y ≤ mixedJointLikelihood f P_hat Y :=
  Iff.rfl

/-- Approximating subject likelihood `L_i^N(P; ŷ_i) = ∫_Q f_i^N(ŷ_i; q_i) dP(q_i)` at Galerkin
discretization level `N` (`main.tex`, `\ref{eq.PhatnmNM}`, line 342). -/
@[expose] def approxSubjectLikelihood {n : ℕ} {Q : Type*} [MeasurableSpace Q]
    (fN : ℕ → (Fin n → ℝ) → Q → ℝ) (N : ℕ) (P : ProbabilityMeasure Q) (v : Fin n → ℝ) : ℝ :=
  mixedSubjectLikelihood (fN N) P v

/-- Definitional unfolding of `approxSubjectLikelihood`. -/
theorem approxSubjectLikelihood_def {n : ℕ} {Q : Type*} [MeasurableSpace Q]
    (fN : ℕ → (Fin n → ℝ) → Q → ℝ) (N : ℕ) (P : ProbabilityMeasure Q) (v : Fin n → ℝ) :
    approxSubjectLikelihood fN N P v = ∫ q, fN N v q ∂(P : Measure Q) := rfl

/-- Pointwise evaluation of `approxSubjectLikelihood`. -/
@[simp, grind =]
theorem approxSubjectLikelihood_apply {n : ℕ} {Q : Type*} [MeasurableSpace Q]
    (fN : ℕ → (Fin n → ℝ) → Q → ℝ) (N : ℕ) (P : ProbabilityMeasure Q) (v : Fin n → ℝ) :
    approxSubjectLikelihood fN N P v = ∫ q, fN N v q ∂(P : Measure Q) := rfl

/-- Approximating joint `m`-subject likelihood `L_{n,m}^N(P; ŷ) = ∏_{i=1}^m L_i^N(P; ŷ_i)`
(`main.tex`, `\ref{eq.PhatnmNM}`, line 341). -/
@[expose] def approxJointLikelihood {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ) (N : ℕ) (P : ProbabilityMeasure Q)
    (Y : ∀ i : Fin m, Fin (n i) → ℝ) : ℝ :=
  ∏ i : Fin m, approxSubjectLikelihood (fN i) N P (Y i)

/-- Definitional unfolding of `approxJointLikelihood`. -/
theorem approxJointLikelihood_def {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ) (N : ℕ) (P : ProbabilityMeasure Q)
    (Y : ∀ i : Fin m, Fin (n i) → ℝ) :
    approxJointLikelihood fN N P Y = ∏ i : Fin m, approxSubjectLikelihood (fN i) N P (Y i) := rfl

/-- Pointwise evaluation of `approxJointLikelihood`. -/
@[simp, grind =]
theorem approxJointLikelihood_apply {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ) (N : ℕ) (P : ProbabilityMeasure Q)
    (Y : ∀ i : Fin m, Fin (n i) → ℝ) :
    approxJointLikelihood fN N P Y = ∏ i : Fin m, approxSubjectLikelihood (fN i) N P (Y i) := rfl

/-- Finite-dimensional approximating maximum likelihood estimator predicate (`main.tex`,
`\ref{eq.PhatnmNM}`, line 341) over a compact real-simplex Dirac-mixture class `S`. -/
@[expose] def IsApproxMLE {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ) (N : ℕ)
    (S : Set (ProbabilityMeasure Q)) (Y : ∀ i : Fin m, Fin (n i) → ℝ)
    (P_hat : ProbabilityMeasure Q) : Prop :=
  P_hat ∈ S ∧ ∀ P ∈ S, approxJointLikelihood fN N P Y ≤ approxJointLikelihood fN N P_hat Y

/-- Definitional unfolding of `IsApproxMLE`. -/
theorem isApproxMLE_def {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ) (N : ℕ)
    (S : Set (ProbabilityMeasure Q)) (Y : ∀ i : Fin m, Fin (n i) → ℝ)
    (P_hat : ProbabilityMeasure Q) :
    IsApproxMLE fN N S Y P_hat =
      (P_hat ∈ S ∧ ∀ P ∈ S, approxJointLikelihood fN N P Y ≤ approxJointLikelihood fN N P_hat Y) :=
  rfl

/-- Characterization of `IsApproxMLE`. -/
@[simp]
theorem isApproxMLE_iff {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MeasurableSpace Q]
    (fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ) (N : ℕ)
    (S : Set (ProbabilityMeasure Q)) (Y : ∀ i : Fin m, Fin (n i) → ℝ)
    (P_hat : ProbabilityMeasure Q) :
    IsApproxMLE fN N S Y P_hat ↔
      P_hat ∈ S ∧ ∀ P ∈ S, approxJointLikelihood fN N P Y ≤ approxJointLikelihood fN N P_hat Y :=
  Iff.rfl

/-- Evaluation of `approxJointLikelihood` at a finite Dirac mixture `∑_{j=1}^M p_j δ_{q_j}`
(`main.tex`, lines 431–433). -/
theorem approxJointLikelihood_diracMixture {m : ℕ} {n : Fin m → ℕ} {Q : Type*}
    [TopologicalSpace Q] [MeasurableSpace Q] [OpensMeasurableSpace Q]
    [SecondCountableTopologyEither Q ℝ]
    {fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ} {N : ℕ}
    {Y : ∀ i : Fin m, Fin (n i) → ℝ}
    (hf_cont : ∀ i : Fin m, Continuous fun q ↦ fN i N (Y i) q)
    {M : ℕ} (nodes : Fin M → Q) (p : Fin M → ℝ) (hp : p ∈ realSimplex M) :
    approxJointLikelihood fN N (diracMixture nodes p hp) Y =
      ∏ i : Fin m, ∑ j : Fin M, p j * fN i N (Y i) (nodes j) := by
  rw [approxJointLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [approxSubjectLikelihood_def,
    integral_diracMixture_of_continuous nodes p hp (hf_cont i)]
  simp only [smul_eq_mul]

/-- **`logsumexp` log-likelihood equivalence (`main.tex`, `\ref{eq.logsumexp}`, lines 437–443)**:
for strictly positive simplex weights `p_j > 0` and strictly positive error densities
`φ(ŷ_{k,i} - y_{k,i}^N(q_j)) > 0`, the log approximating likelihood at `∑_{j=1}^M p_j δ_{q_j}`
equals `∑_{i=1}^m log ∑_{j=1}^M exp(log p_j + ∑_{k=1}^{n_i} log φ(ŷ_{k,i} - y_{k,i}^N(q_j)))`. -/
theorem log_approxJointLikelihood_eq_logsumexp {m : ℕ} {n : Fin m → ℕ} {Q : Type*}
    [TopologicalSpace Q] [MeasurableSpace Q] [OpensMeasurableSpace Q]
    [SecondCountableTopologyEither Q ℝ]
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {yN : ∀ i : Fin m, ℕ → Q → Fin (n i) → ℝ} {N : ℕ}
    (hy_cont : ∀ (i : Fin m) (k : Fin (n i)), Continuous fun q ↦ yN i N q k)
    {Y : ∀ i : Fin m, Fin (n i) → ℝ}
    {M : ℕ} (nodes : Fin M → Q) (p : Fin M → ℝ) (hp : p ∈ realSimplex M)
    (hp_pos : ∀ j : Fin M, 0 < p j)
    (hφ_pos : ∀ (i : Fin m) (k : Fin (n i)) (j : Fin M), 0 < φ (Y i k - yN i N (nodes j) k)) :
    Real.log (approxJointLikelihood (fun i N v q ↦ obsDensity φ (yN i N) v q) N
        (diracMixture nodes p hp) Y) =
      ∑ i : Fin m, Real.log (∑ j : Fin M,
        Real.exp (Real.log (p j) +
          ∑ k : Fin (n i), Real.log (φ (Y i k - yN i N (nodes j) k)))) := by
  have hM_ne : Nonempty (Fin M) := by
    by_contra h_empty
    have hsum0 : ∑ j : Fin M, p j = 0 := Finset.sum_eq_zero fun j _ ↦ False.elim (h_empty ⟨j⟩)
    linarith [hp.2]
  have hf_cont : ∀ i : Fin m, Continuous fun q ↦ obsDensity φ (yN i N) (Y i) q :=
    fun i ↦ continuous_obsDensity hφ_cont (hy_cont i) (Y i)
  rw [approxJointLikelihood_diracMixture hf_cont nodes p hp]
  have hterm_eq : ∀ (i : Fin m) (j : Fin M),
      p j * obsDensity φ (yN i N) (Y i) (nodes j) =
        Real.exp (Real.log (p j) +
          ∑ k : Fin (n i), Real.log (φ (Y i k - yN i N (nodes j) k))) := by
    intro i j
    rw [Real.exp_add, Real.exp_log (hp_pos j), Real.exp_sum, obsDensity_apply]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact (Real.exp_log (hφ_pos i k j)).symm
  have hsum_pos : ∀ i : Fin m,
      0 < ∑ j : Fin M, p j * obsDensity φ (yN i N) (Y i) (nodes j) := by
    intro i
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    exact mul_pos (hp_pos j) (Finset.prod_pos fun k _ ↦ hφ_pos i k j)
  rw [Real.log_prod fun i _ ↦ (hsum_pos i).ne']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [hterm_eq i]

end DiscreteModelAndLikelihoods

/-! ### Section 4, Theorem 1: Existence of a Measurable Maximum Likelihood Estimator -/

section MeasurableMLEExistence

/-- **Section 4, Theorem 1 (`main.tex`, lines 355–363)**: on a compact nonempty metric Borel
parameter space `Q`, if `P ↦ L_i(P; ŷ_i)` is continuous on `P(Q)` for every `ŷ_i` and
`ŷ_i ↦ L_i(P; ŷ_i)` is measurable on `ℝ^{n_i}` for every `P ∈ P(Q)`, then there exists a
measurable estimator `P_hat_{n,m} : (∏_{i=1}^m ℝ^{n_i}) → P(Q)` achieving the global supremum
`L_{n,m}(P_hat_{n,m}(ŷ); ŷ) = sup_{P ∈ P(Q)} L_{n,m}(P; ŷ)` for every realization `ŷ`. -/
theorem exists_measurable_mle {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MetricSpace Q]
    [CompactSpace Q] [Nonempty Q] [MeasurableSpace Q] [BorelSpace Q]
    (f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ)
    (hf_cont : ∀ (i : Fin m) (v : Fin (n i) → ℝ),
      Continuous fun P : ProbabilityMeasure Q ↦ mixedSubjectLikelihood (f i) P v)
    (hf_meas : ∀ (i : Fin m) (P : ProbabilityMeasure Q),
      Measurable fun v : Fin (n i) → ℝ ↦ mixedSubjectLikelihood (f i) P v) :
    ∃ P_hat : (∀ i : Fin m, Fin (n i) → ℝ) → ProbabilityMeasure Q,
      Measurable P_hat ∧
      ∀ Y : ∀ i : Fin m, Fin (n i) → ℝ,
        IsGlobalMLE f Y (P_hat Y) ∧
          mixedJointLikelihood f (P_hat Y) Y =
            sSup (Set.range fun P : ProbabilityMeasure Q ↦ mixedJointLikelihood f P Y) := by
  classical
  have hL_cont : ∀ Y : ∀ i : Fin m, Fin (n i) → ℝ,
      Continuous fun P : ProbabilityMeasure Q ↦ mixedJointLikelihood f P Y := by
    intro Y
    dsimp only [mixedJointLikelihood]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hf_cont i (Y i)).mul ih
  have hL_meas : ∀ P : ProbabilityMeasure Q,
      Measurable fun Y : ∀ i : Fin m, Fin (n i) → ℝ ↦ mixedJointLikelihood f P Y := fun P ↦
    Finset.measurable_prod Finset.univ fun i _ ↦
      (hf_meas i P).comp (measurable_pi_apply i)
  obtain ⟨P_hat, hP_meas, hP_max⟩ :=
    exists_measurable_argmax_probabilityMeasure (fun Y P ↦ mixedJointLikelihood f P Y)
      hL_cont hL_meas
  have : Nonempty (ProbabilityMeasure Q) := ⟨diracProb (Classical.arbitrary Q)⟩
  refine ⟨P_hat, hP_meas, fun Y ↦ ⟨fun P ↦ hP_max Y P, ?_⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_csSup ?_ ⟨P_hat Y, rfl⟩
    refine ⟨mixedJointLikelihood f (P_hat Y) Y, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact hP_max Y P
  · exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun P ↦ hP_max Y P)

end MeasurableMLEExistence

/-! ### Section 5: Assumptions A1–A3 and Convergence of Finite-Dimensional Approximations -/

section FiniteDimConvergence

/-- **Section 5 Assumptions A1–A3 (`main.tex`, lines 391–397)** for the finite-dimensional
Galerkin approximating likelihoods `L_{n,m}^N(P; ŷ)` at realization `ŷ`. -/
structure ApproxLikelihoodAssumptions {m : ℕ} {n : Fin m → ℕ} {Q : Type*}
    [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ)
    (f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ)
    (Y : ∀ i : Fin m, Fin (n i) → ℝ) : Prop where
  /-- **A1**: For every discretization level `N`, `P ↦ L_{n,m}^N(P; ŷ)` is continuous on
  `P(Q)`. -/
  a1_continuous : ∀ N : ℕ, Continuous fun P : ProbabilityMeasure Q ↦ approxJointLikelihood fN N P Y
  /-- **A2**: Whenever `ρ(P_M, P) → 0` as `M → ∞`, `L_i^N(P_M; ŷ_i) → L_i(P; ŷ_i)` jointly as
  `(N, M) → ∞` for every subject `i`. -/
  a2_tendsto : ∀ (P_seq : ℕ → ProbabilityMeasure Q) (P : ProbabilityMeasure Q),
    Filter.Tendsto (fun M ↦ prohorovDist (P_seq M) P) Filter.atTop (nhds 0) →
    ∀ i : Fin m,
      Filter.Tendsto (fun p : ℕ × ℕ ↦ approxSubjectLikelihood (fN i) p.1 (P_seq p.2) (Y i))
        (Filter.atTop ×ˢ Filter.atTop) (nhds (mixedSubjectLikelihood (f i) P (Y i)))
  /-- **A3**: Uniform boundedness of `L_i^N(P'; ŷ_i)` and `L_i(P'; ŷ_i)` across all `N`,
  `P' ∈ P(Q)`, and subjects `i`. -/
  a3_bdd : ∃ C : ℝ, ∀ (N : ℕ) (P' : ProbabilityMeasure Q) (i : Fin m),
    |approxSubjectLikelihood (fN i) N P' (Y i)| ≤ C ∧
      |mixedSubjectLikelihood (f i) P' (Y i)| ≤ C

/-- Joint convergence of the `m`-subject approximating product likelihood
`L_{n,m}^{N_r}(P_{M_r}; ŷ) → L_{n,m}(P; ŷ)` along sequences `N_r → ∞`, `M_r → ∞` whenever
`ρ(P_M, P) → 0` (`main.tex`, lines 408–411). -/
private theorem tendsto_approxJointLikelihood_of_tendsto_prohorov {m : ℕ} {n : Fin m → ℕ}
    {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ}
    {f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ}
    {Y : ∀ i : Fin m, Fin (n i) → ℝ}
    (hA : ApproxLikelihoodAssumptions fN f Y)
    {P_seq : ℕ → ProbabilityMeasure Q} {P : ProbabilityMeasure Q}
    (hP_lim : Filter.Tendsto (fun M ↦ prohorovDist (P_seq M) P) Filter.atTop (nhds 0))
    {N_seq M_seq : ℕ → ℕ}
    (hN : Filter.Tendsto N_seq Filter.atTop Filter.atTop)
    (hM : Filter.Tendsto M_seq Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun r ↦ approxJointLikelihood fN (N_seq r) (P_seq (M_seq r)) Y)
      Filter.atTop (nhds (mixedJointLikelihood f P Y)) := by
  classical
  have hNM : Filter.Tendsto (fun r ↦ (N_seq r, M_seq r)) Filter.atTop
      (Filter.atTop ×ˢ Filter.atTop) := hN.prodMk hM
  have h_each : ∀ i : Fin m,
      Filter.Tendsto (fun r ↦ approxSubjectLikelihood (fN i) (N_seq r) (P_seq (M_seq r)) (Y i))
        Filter.atTop (nhds (mixedSubjectLikelihood (f i) P (Y i))) :=
    fun i ↦ (hA.a2_tendsto P_seq P hP_lim i).comp hNM
  dsimp only [approxJointLikelihood, mixedJointLikelihood]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h_each i).mul ih

/-- **Section 5, Theorem 3 (Part 1: existence of finite-dimensional maximizers, `main.tex` line
400)**: under **A1**, for every `N`, `M ≥ 1`, and node family `nodes : Fin M → Q`, there exists a
maximizer `P_hat_{n,m,M}^N ∈ diracMixtureSet nodes` of `L_{n,m}^N(·; ŷ)`. -/
theorem exists_approx_mle {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ}
    {f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ}
    {Y : ∀ i : Fin m, Fin (n i) → ℝ}
    (hA : ApproxLikelihoodAssumptions fN f Y)
    (N : ℕ) {M : ℕ} (hM : 0 < M) (nodes : Fin M → Q) :
    ∃ P_hat : ProbabilityMeasure Q, IsApproxMLE fN N (diracMixtureSet nodes) Y P_hat := by
  have hcont : ContinuousOn
      (fun P : ProbabilityMeasure Q ↦ approxJointLikelihood fN N P Y)
      (diracMixtureSet nodes) := (hA.a1_continuous N).continuousOn
  obtain ⟨P_hat, hP_mem, hP_max⟩ :=
    (isCompact_diracMixtureSet nodes).exists_isMaxOn (nonempty_diracMixtureSet nodes hM) hcont
  exact ⟨P_hat, hP_mem, fun P hP ↦ hP_max hP⟩

private theorem secondCountable_of_compact_metric_model {Q : Type*} [MetricSpace Q]
    [CompactSpace Q] : SecondCountableTopology Q := by
  refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ : IsCompact (Set.univ : Set Q)).totallyBounded ε hε
  exact ⟨t, ht_fin.countable, fun x ↦
    let ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    ⟨y, hyt, (Metric.mem_ball.mp hxy).le⟩⟩

/-- **Section 5, Theorem 3 (`\label{Thm:compconv}`, `main.tex`, lines 399–424)**: on a compact
metric Borel space `Q`, under **A1–A3** and a dense node sequence `q_seq : ℕ → Q`, any sequence
`P_hat r ∈ prefixDiracMixtures q_seq (M_r)` of finite-dimensional maximizers along `N_r → ∞`,
`M_r → ∞` (`M_r ≥ 1`) admits a subsequence `P_hat (φ j)` converging in the Lévy–Prokhorov
metric to a global nonparametric maximum likelihood estimator `P_star ∈ P(Q)`. -/
theorem exists_subseq_tendsto_mle {m : ℕ} {n : Fin m → ℕ} {Q : Type*} [MetricSpace Q]
    [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {fN : ∀ i : Fin m, ℕ → (Fin (n i) → ℝ) → Q → ℝ}
    {f : ∀ i : Fin m, (Fin (n i) → ℝ) → Q → ℝ}
    {Y : ∀ i : Fin m, Fin (n i) → ℝ}
    (hA : ApproxLikelihoodAssumptions fN f Y)
    {q_seq : ℕ → Q} (hq_dense : DenseRange q_seq)
    {N_seq M_seq : ℕ → ℕ}
    (hN_tendsto : Filter.Tendsto N_seq Filter.atTop Filter.atTop)
    (hM_tendsto : Filter.Tendsto M_seq Filter.atTop Filter.atTop)
    (hM_pos : ∀ r : ℕ, 0 < M_seq r)
    {P_hat : ℕ → ProbabilityMeasure Q}
    (hP_hat : ∀ r : ℕ, IsApproxMLE fN (N_seq r) (prefixDiracMixtures q_seq (M_seq r)) Y (P_hat r)) :
    ∃ (P_star : ProbabilityMeasure Q) (φ : ℕ → ℕ),
      StrictMono φ ∧
      IsGlobalMLE f Y P_star ∧
      Filter.Tendsto (fun j ↦ prohorovDist (P_hat (φ j)) P_star) Filter.atTop (nhds 0) := by
  have : SecondCountableTopology Q := secondCountable_of_compact_metric_model
  have : SeparableSpace Q := TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨P_star, φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_prohorovDist P_hat
  refine ⟨P_star, φ, hφ_mono, fun P ↦ ?_, hφ_lim⟩
  obtain ⟨R_seq, hR_rat, hR_lim⟩ := exists_tendsto_rationalDiracMixture_prefix hq_dense P
  have hN_sub : Filter.Tendsto (fun j ↦ N_seq (φ j)) Filter.atTop Filter.atTop :=
    hN_tendsto.comp hφ_mono.tendsto_atTop
  have hM_sub : Filter.Tendsto (fun j ↦ M_seq (φ j)) Filter.atTop Filter.atTop :=
    hM_tendsto.comp hφ_mono.tendsto_atTop
  have hlim_hat :
      Filter.Tendsto (fun j ↦ approxJointLikelihood fN (N_seq (φ j)) (P_hat (φ j)) Y)
        Filter.atTop (nhds (mixedJointLikelihood f P_star Y)) :=
    tendsto_approxJointLikelihood_of_tendsto_prohorov hA hφ_lim hN_sub tendsto_id
  have hlim_R :
      Filter.Tendsto (fun j ↦ approxJointLikelihood fN (N_seq (φ j)) (R_seq (M_seq (φ j))) Y)
        Filter.atTop (nhds (mixedJointLikelihood f P Y)) :=
    tendsto_approxJointLikelihood_of_tendsto_prohorov hA hR_lim hN_sub hM_sub
  exact asymptotic_maximizer_ge_of_tendsto
    (L_seq := fun j μ ↦ approxJointLikelihood fN (N_seq (φ j)) μ Y)
    (L := fun μ ↦ mixedJointLikelihood f μ Y)
    (S_seq := fun j ↦ prefixDiracMixtures q_seq (M_seq (φ j)))
    (fun j R hR ↦ (hP_hat (φ j)).2 R hR)
    (fun j ↦ prefixRationalDiracMixtures_subset_prefixDiracMixtures q_seq (M_seq (φ j))
      (hR_rat (M_seq (φ j)) (hM_pos (φ j))))
    hlim_hat hlim_R

end FiniteDimConvergence

/-! ### Non-Vacuity Witness on `ParamBox` -/

section NonVacuityWitness

private lemma stdNormalPdf_lipschitz : ∀ a b : ℝ, |stdNormalPdf a - stdNormalPdf b| ≤ |a - b| := by
  have heq_fn : stdNormalPdf =
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    ext t
    simp [stdNormalPdf_def, ProbabilityTheory.gaussianPDFReal]
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (-x * Real.exp (-x ^ 2 / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
        (Real.exp (-x ^ 2 / 2) * (-x)) x := h1.exp
    exact (h2.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)
  have hbound : ∀ x ∈ (Set.univ : Set ℝ),
      ‖(Real.sqrt (2 * Real.pi))⁻¹ * (-x * Real.exp (-x ^ 2 / 2))‖ ≤ 1 := by
    intro x _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      abs_of_pos (Real.exp_pos _)]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
    have habs_le : |x| ≤ Real.exp (x ^ 2 / 2) := by
      have hsq : |x| ≤ x ^ 2 / 2 + 1 := by
        nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
      exact hsq.trans (Real.add_one_le_exp _)
    have hprod : |x| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
      calc |x| * Real.exp (-x ^ 2 / 2)
          ≤ Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right habs_le (Real.exp_pos _).le
        _ = Real.exp (x ^ 2 / 2 + -x ^ 2 / 2) := (Real.exp_add _ _).symm
        _ = 1 := by ring_nf; exact Real.exp_zero
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-x ^ 2 / 2))
        ≤ 1 * 1 := mul_le_mul hinv hprod (by positivity) zero_le_one
      _ = 1 := mul_one 1
  intro a b
  rw [heq_fn]
  simpa [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) hbound trivial trivial

private lemma abs_integral_sub_le_of_compact {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (P : MeasureTheory.ProbabilityMeasure Q)
    {g₁ g₂ : Q → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {C : ℝ}
    (hdiff : ∀ q, |g₁ q - g₂ q| ≤ C) :
    |∫ q, g₁ q ∂(P : Measure Q) - ∫ q, g₂ q ∂(P : Measure Q)| ≤ C := by
  have hi₁ : Integrable g₁ (P : Measure Q) :=
    hg₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable g₂ (P : Measure Q) :=
    hg₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono := integral_mono
    ((hg₁.sub hg₂).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const (μ := (P : Measure Q)) C)
    (fun q ↦ by simpa [Real.norm_eq_abs] using hdiff q)
  simpa [integral_const, probReal_univ] using hmono

private lemma abs_integral_le_of_compact {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (P : MeasureTheory.ProbabilityMeasure Q)
    {g : Q → ℝ} (hg : Continuous g) (hnn : ∀ q, 0 ≤ g q) {C : ℝ} (hle : ∀ q, g q ≤ C) :
    |∫ q, g q ∂(P : Measure Q)| ≤ C := by
  rw [abs_of_nonneg (integral_nonneg hnn)]
  have hmono := integral_mono
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const (μ := (P : Measure Q)) C) hle
  simpa [integral_const, probReal_univ] using hmono

/-- **Unconditional joint-hypothesis non-vacuity witness**: on the compact rectangular parameter
space `ParamBox = [1/4, 2] × [1/4, 2]` with standard normal error density `stdNormalPdf`, a
1-subject discrete-time model with Galerkin decay `1 - q₁ / (N + 2)` satisfies
`ApproxLikelihoodAssumptions` (`A1–A3`) together with the hypotheses of `exists_measurable_mle`
(Section 4, Theorem 1) and `exists_subseq_tendsto_mle` (Section 5, Theorem 3) simultaneously. -/
theorem witness_paramBox_approxAssumptions_and_convergence :
    let n : Fin 1 → ℕ := fun _ ↦ 1
    let y : ∀ i : Fin 1, ParamBox → Fin (n i) → ℝ := fun _ q _ ↦
      discreteTrajectoryOutput (fun _ x u (_ : ParamBox) ↦ x + u) (fun _ x _ _ _ ↦ x)
        q.1.2 (fun _ ↦ 0) q 0
    let yN : ∀ i : Fin 1, ℕ → ParamBox → Fin (n i) → ℝ := fun _ N q _ ↦
      discreteTrajectoryOutput
        (fun _ x u (q : ParamBox) ↦ (1 - q.1.1 / ((N : ℝ) + 2)) * x + u)
        (fun _ x _ _ _ ↦ x) q.1.2 (fun _ ↦ 0) q 0
    let f : ∀ i : Fin 1, (Fin (n i) → ℝ) → ParamBox → ℝ :=
      fun i v q ↦ obsDensity stdNormalPdf (y i) v q
    let fN : ∀ i : Fin 1, ℕ → (Fin (n i) → ℝ) → ParamBox → ℝ :=
      fun i N v q ↦ obsDensity stdNormalPdf (yN i N) v q
    let Y : ∀ i : Fin 1, Fin (n i) → ℝ := fun _ _ ↦ 1
    ApproxLikelihoodAssumptions fN f Y ∧
      (∃ P_hat : (∀ i : Fin 1, Fin (n i) → ℝ) → MeasureTheory.ProbabilityMeasure ParamBox,
        Measurable P_hat ∧ ∀ Y', IsGlobalMLE f Y' (P_hat Y')) ∧
      (∃ q_seq : ℕ → ParamBox, DenseRange q_seq ∧
        ∀ P_hat : ℕ → MeasureTheory.ProbabilityMeasure ParamBox,
          (∀ r : ℕ, IsApproxMLE fN (r + 1) (prefixDiracMixtures q_seq (r + 1)) Y (P_hat r)) →
          ∃ (P_star : MeasureTheory.ProbabilityMeasure ParamBox) (φ : ℕ → ℕ),
            StrictMono φ ∧ IsGlobalMLE f Y P_star ∧
            Filter.Tendsto (fun j ↦ prohorovDist (P_hat (φ j)) P_star) Filter.atTop (nhds 0)) := by
  intro n y yN f fN Y
  have hy_val : ∀ (i : Fin 1) (q : ParamBox) (k : Fin (n i)), y i q k = q.1.2 := fun _ q _ ↦ by
    simp [y, discreteTrajectoryOutput, discreteTrajectoryState]
  have hyN_val : ∀ (i : Fin 1) (N : ℕ) (q : ParamBox) (k : Fin (n i)),
      yN i N q k = (1 - q.1.1 / ((N : ℝ) + 2)) * q.1.2 := fun _ N q _ ↦ by
    simp [yN, discreteTrajectoryOutput, discreteTrajectoryState]
  have hf_cont_q : ∀ (i : Fin 1) (v : Fin (n i) → ℝ), Continuous (f i v) := by
    intro i v
    rw [show f i v = fun q : ParamBox ↦ stdNormalPdf (v 0 - q.1.2) from
      funext fun q ↦ by simp [f, obsDensity, hy_val]]
    exact continuous_stdNormalPdf.comp
      (continuous_const.sub (continuous_snd.comp continuous_subtype_val))
  have hfN_cont_q : ∀ (i : Fin 1) (N : ℕ) (v : Fin (n i) → ℝ), Continuous (fN i N v) := by
    intro i N v
    rw [show fN i N v = fun q : ParamBox ↦
        stdNormalPdf (v 0 - (1 - q.1.1 / ((N : ℝ) + 2)) * q.1.2) from
      funext fun q ↦ by simp [fN, obsDensity, hyN_val]]
    exact continuous_stdNormalPdf.comp (continuous_const.sub
      ((continuous_const.sub ((continuous_fst.comp continuous_subtype_val).div_const _)).mul
        (continuous_snd.comp continuous_subtype_val)))
  have h_cont_int : ∀ (g : ParamBox → ℝ), Continuous g →
      Continuous fun P : MeasureTheory.ProbabilityMeasure ParamBox ↦
        ∫ q, g q ∂(P : Measure ParamBox) := fun g hg ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)
  have hA1 : ∀ N : ℕ, Continuous fun P : MeasureTheory.ProbabilityMeasure ParamBox ↦
      approxJointLikelihood fN N P Y := fun N ↦ by
    rw [show (fun P : MeasureTheory.ProbabilityMeasure ParamBox ↦
        approxJointLikelihood fN N P Y) =
        fun P : MeasureTheory.ProbabilityMeasure ParamBox ↦
          ∫ q, fN 0 N (Y 0) q ∂(P : Measure ParamBox) from
      funext fun P ↦ by simp [approxJointLikelihood, approxSubjectLikelihood]]
    exact h_cont_int _ (hfN_cont_q 0 N (Y 0))
  have hA2 : ∀ (P_seq : ℕ → MeasureTheory.ProbabilityMeasure ParamBox)
      (P : MeasureTheory.ProbabilityMeasure ParamBox),
      Filter.Tendsto (fun M ↦ prohorovDist (P_seq M) P) Filter.atTop (nhds 0) →
      ∀ i : Fin 1,
        Filter.Tendsto (fun p : ℕ × ℕ ↦ approxSubjectLikelihood (fN i) p.1 (P_seq p.2) (Y i))
          (Filter.atTop ×ˢ Filter.atTop) (nhds (mixedSubjectLikelihood (f i) P (Y i))) := by
    intro P_seq P hP_lim i
    fin_cases i
    have h_diff_pt : ∀ (N : ℕ) (q : ParamBox),
        |fN 0 N (Y 0) q - f 0 (Y 0) q| ≤ 4 / ((N : ℝ) + 2) := fun N q ↦ by
      rw [show fN 0 N (Y 0) q = stdNormalPdf (1 - (1 - q.1.1 / ((N : ℝ) + 2)) * q.1.2) by
          simp [fN, obsDensity, hyN_val, Y],
        show f 0 (Y 0) q = stdNormalPdf (1 - q.1.2) by simp [f, obsDensity, hy_val, Y]]
      refine (stdNormalPdf_lipschitz _ _).trans ?_
      rw [show (1 - (1 - q.1.1 / ((N : ℝ) + 2)) * q.1.2) - (1 - q.1.2) =
          q.1.1 * q.1.2 / ((N : ℝ) + 2) by ring,
        abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
      have hq1 : |q.1.1| ≤ 2 := abs_le.mpr ⟨by linarith [q.2.1.1], q.2.1.2⟩
      have hq2 : |q.1.2| ≤ 2 := abs_le.mpr ⟨by linarith [q.2.2.1], q.2.2.2⟩
      exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg q.1.1, abs_nonneg q.1.2])
        (by positivity)
    have h_tendsto_M : Filter.Tendsto (fun M ↦ mixedSubjectLikelihood (f 0) (P_seq M) (Y 0))
        Filter.atTop (nhds (mixedSubjectLikelihood (f 0) P (Y 0))) :=
      (h_cont_int _ (hf_cont_q 0 (Y 0))).continuousAt.tendsto.comp
        (tendsto_prohorovDist_iff_tendsto.mp hP_lim)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 / ε)
    have h_ev1 : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop, N₀ ≤ p.1 :=
      (Filter.eventually_ge_atTop N₀).filter_mono Filter.tendsto_fst
    have h_ev2 : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop,
        dist (mixedSubjectLikelihood (f 0) (P_seq p.2) (Y 0))
          (mixedSubjectLikelihood (f 0) P (Y 0)) < ε / 2 :=
      (Metric.tendsto_nhds.mp h_tendsto_M (ε / 2) (half_pos hε)).filter_mono Filter.tendsto_snd
    filter_upwards [h_ev1, h_ev2] with p hp1 hp2
    have hN_bound : 4 / ((p.1 : ℝ) + 2) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have hN_cast : (N₀ : ℝ) ≤ (p.1 : ℝ) := Nat.cast_le.mpr hp1
      have h1 : 8 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
      nlinarith
    have h_diff_int := abs_integral_sub_le_of_compact (P_seq p.2) (hfN_cont_q 0 p.1 (Y 0))
      (hf_cont_q 0 (Y 0)) (h_diff_pt p.1)
    rw [Real.dist_eq] at hp2 ⊢
    exact (abs_sub_le _ (mixedSubjectLikelihood (f 0) (P_seq p.2) (Y 0)) _).trans_lt
      ((add_lt_add_of_le_of_lt h_diff_int hp2).trans (by linarith))
  have hA3 : ∃ C : ℝ, ∀ (N : ℕ) (P' : MeasureTheory.ProbabilityMeasure ParamBox) (i : Fin 1),
      |approxSubjectLikelihood (fN i) N P' (Y i)| ≤ C ∧
        |mixedSubjectLikelihood (f i) P' (Y i)| ≤ C := by
    refine ⟨stdNormalPdf 0, fun N P' i ↦ ?_⟩
    fin_cases i
    exact ⟨abs_integral_le_of_compact P' (hfN_cont_q 0 N (Y 0))
        (fun q ↦ obsDensity_nonneg (fun x ↦ (stdNormalPdf_pos x).le) _ _ q)
        (fun q ↦ by simp [fN, obsDensity, stdNormalPdf_le_zero]),
      abs_integral_le_of_compact P' (hf_cont_q 0 (Y 0))
        (fun q ↦ obsDensity_nonneg (fun x ↦ (stdNormalPdf_pos x).le) _ _ q)
        (fun q ↦ by simp [f, obsDensity, stdNormalPdf_le_zero])⟩
  have hA : ApproxLikelihoodAssumptions fN f Y := ⟨hA1, hA2, hA3⟩
  have : Nonempty ParamBox := ⟨paramNodeA⟩
  obtain ⟨P_mle, hP_mle_meas, hP_mle_spec⟩ := exists_measurable_mle f
    (fun i v ↦ h_cont_int _ (hf_cont_q i v))
    (fun i P' ↦ by
      rw [show (fun v : Fin (n i) → ℝ ↦ mixedSubjectLikelihood (f i) P' v) =
          fun v ↦ ∫ q, stdNormalPdf (v 0 - q.1.2) ∂(P' : Measure ParamBox) from
        funext fun v ↦ by fin_cases i; simp [mixedSubjectLikelihood, f, obsDensity, hy_val]]
      have h_snd_param : Continuous fun q : ParamBox ↦ q.1.2 :=
        continuous_snd.comp continuous_subtype_val
      have h_joint : Continuous fun p : (Fin (n i) → ℝ) × ParamBox ↦
          stdNormalPdf (p.1 0 - p.2.1.2) :=
        continuous_stdNormalPdf.comp
          (((continuous_apply (0 : Fin (n i))).comp continuous_fst).sub
            (h_snd_param.comp continuous_snd))
      have h_lint : Measurable fun v : Fin (n i) → ℝ ↦
          ∫⁻ q, ENNReal.ofReal (stdNormalPdf (v 0 - q.1.2)) ∂(P' : Measure ParamBox) :=
        (Measurable.ennreal_ofReal h_joint.measurable).lintegral_prod_right'
      rw [show (fun v : Fin (n i) → ℝ ↦
          ∫ q, stdNormalPdf (v 0 - q.1.2) ∂(P' : Measure ParamBox)) =
          fun v ↦ (∫⁻ q, ENNReal.ofReal (stdNormalPdf (v 0 - q.1.2))
            ∂(P' : Measure ParamBox)).toReal from
        funext fun v ↦ integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ (stdNormalPdf_pos _).le)
          (continuous_stdNormalPdf.comp (continuous_const.sub h_snd_param)).aestronglyMeasurable]
      exact h_lint.ennreal_toReal)
  have : SecondCountableTopology ParamBox := secondCountable_of_compact_metric_model
  have : SeparableSpace ParamBox := TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨q_seq, hq_dense⟩ := TopologicalSpace.exists_dense_seq ParamBox
  refine ⟨hA, ⟨P_mle, hP_mle_meas, fun Y' ↦ (hP_mle_spec Y').1⟩,
    ⟨q_seq, hq_dense, fun P_hat hP_hat ↦ ?_⟩⟩
  exact exists_subseq_tendsto_mle hA hq_dense
    (tendsto_add_atTop_nat 1) (tendsto_add_atTop_nat 1) (fun r ↦ Nat.succ_pos r) hP_hat

end NonVacuityWitness

end Papers.arxiv_2304_12327
