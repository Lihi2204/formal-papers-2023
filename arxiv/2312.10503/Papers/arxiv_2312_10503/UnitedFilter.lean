module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Bao, Zezhong Zhang, Guannan Zhang, "A
   Unified Filter Method for Jointly Estimating State and Parameters of Stochastic Dynamical
   Systems via the Ensemble Score Filter", arXiv:2312.10503 (v1),
   https://arxiv.org/abs/2312.10503v1. Original paper copyright (c) 2023 the author(s) (including
   UT-Battelle, LLC under US DOE contract DE-AC05-00OR22725), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10503.DirectFilter
public import Papers.arxiv_2312_10503.EnsembleScoreFilter

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The United Filter: Alternating Iterative Calibration and Algorithm 1

This module formalizes the alternating joint state-parameter assimilation algorithm (Algorithm 1)
of the United Filter under standard Lean axioms, uniting Stage (I) Ensemble Score Filter state
estimation (`EnsembleScoreFilter.lean`) with Stage (II) Direct Filter online parameter estimation
(`DirectFilter.lean`):
1. **Pure-data grid, random-draw, and state structures**: `ReverseSDEGrid`,
   `uniformReverseSDEGrid`, `EnSFStageDraws`, `UnitedFilterStageDraws`, `EnSFStageOutput`,
   `DirectFilterStageOutput`, `UnitedFilterParamIterate`, `UnitedFilterState`, and
   `unitedFilterInit`.
2. **Stage (I), Stage (II), $L$-stage inner loop, and Algorithm 1**: `unitedFilterStageI`,
   `unitedFilterStageII`, `unitedFilterInnerIter`, `unitedFilterInnerLoop`, `unitedFilterStep`,
   and `unitedFilterRun`.
3. **Structural invariance, consistency, and joint non-vacuity**: $L = 0$ pure-EnSF reduction
   (`unitedFilterStep_zero`, `unitedFilterRun_zero_param_invariant`), estimator consistency
   (`unitedFilterStep_stateEst_eq`, `unitedFilterStep_paramEst_eq`, `unitedFilterRun_est_eq`),
   terminal Gaussian score invariance (`unitedFilterStep_postScore_one`,
   `unitedFilterRun_postScore_one`), convex-hull stability
   (`unitedFilterStep_stateEst_mem_convexHull`, `unitedFilterStep_paramEst_mem_convexHull`), and a
   concrete 2D nonlinear stochastic benchmark (`nonlinearBenchmark_joint_satisfiability`).

## Main declarations

* `Papers.arxiv_2312_10503.ReverseSDEGrid`, `Papers.arxiv_2312_10503.uniformReverseSDEGrid`,
  `Papers.arxiv_2312_10503.EnSFStageDraws`, `Papers.arxiv_2312_10503.UnitedFilterStageDraws`,
  `Papers.arxiv_2312_10503.UnitedFilterState`, `Papers.arxiv_2312_10503.unitedFilterInit`.
* `Papers.arxiv_2312_10503.unitedFilterStageI`, `Papers.arxiv_2312_10503.unitedFilterStageII`,
  `Papers.arxiv_2312_10503.unitedFilterInnerLoop`, `Papers.arxiv_2312_10503.unitedFilterStep`,
  `Papers.arxiv_2312_10503.unitedFilterRun`.
* `Papers.arxiv_2312_10503.unitedFilterStep_zero`,
  `Papers.arxiv_2312_10503.unitedFilterRun_zero_param_invariant`,
  `Papers.arxiv_2312_10503.unitedFilterStep_stateEst_eq`,
  `Papers.arxiv_2312_10503.unitedFilterStep_paramEst_eq`,
  `Papers.arxiv_2312_10503.unitedFilterStep_postScore_one`,
  `Papers.arxiv_2312_10503.unitedFilterRun_postScore_one`,
  `Papers.arxiv_2312_10503.unitedFilterStep_paramEst_mem_convexHull`,
  `Papers.arxiv_2312_10503.nonlinearBenchmark_joint_satisfiability`.

## Source correspondence

Source file: `United_Filter_arXiv.tex` (`arXiv:2312.10503v1`,
Section 3.3  and Section 3.4 , lines 379--448):
*  and Stage (I) (lines 385--393): `unitedFilterStageI`.
*  and Stage (II) (lines 398--408): `unitedFilterStageII`.
* Alternating $L$-stage loop and Algorithm 1 (lines 411--446): `ReverseSDEGrid`,
  `UnitedFilterStageDraws`, `UnitedFilterState`, `unitedFilterInnerLoop`, `unitedFilterStep`,
  `unitedFilterRun`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real
open scoped ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2312_10503

/-! ### 1. Pure-Data Grid, Random-Draw, and Filter State Structures -/

/-- Pure-data backward Euler--Maruyama pseudo-time grid for reverse-time SDE sampling. -/
@[ext]
structure ReverseSDEGrid (N : ℕ) where
  /-- Pseudo-time evaluation points $t_0, \dots, t_{N-1}$. -/
  tGrid : Fin N → ℝ
  /-- Backward pseudo-time step sizes $\Delta\tau_0, \dots, \Delta\tau_{N-1}$. -/
  stepSize : Fin N → ℝ

/-- Uniform $N$-step backward pseudo-time grid $t_i = 1 - \frac{i}{N}$ with step size
$\Delta\tau_i = \frac{1}{N}$. -/
def uniformReverseSDEGrid (N : ℕ) : ReverseSDEGrid N where
  tGrid i := 1 - (i.1 : ℝ) / (N : ℝ)
  stepSize _ := (N : ℝ)⁻¹

/-- Evaluation of `(uniformReverseSDEGrid N).tGrid i`. -/
@[simp, grind =] lemma uniformReverseSDEGrid_tGrid (N : ℕ) (i : Fin N) :
    (uniformReverseSDEGrid N).tGrid i = 1 - (i.1 : ℝ) / (N : ℝ) := rfl

/-- Evaluation of `(uniformReverseSDEGrid N).stepSize i`. -/
@[simp, grind =] lemma uniformReverseSDEGrid_stepSize (N : ℕ) (i : Fin N) :
    (uniformReverseSDEGrid N).stepSize i = (N : ℝ)⁻¹ := rfl

/-- Pure-data random draws consumed by a single EnSF state-estimation stage. -/
@[ext]
structure EnSFStageDraws (d J N : ℕ) where
  /-- Process noise realizations $\{\omega_{n, j}\}_{j=1}^J$ for ensemble state prediction. -/
  stateNoise : Fin J → EuclideanSpace ℝ (Fin d)
  /-- Terminal standard Gaussian draws $\{Z_1^j\}_{j=1}^J$ at $t = 1$. -/
  sdeTerm : Fin J → EuclideanSpace ℝ (Fin d)
  /-- Backward Brownian increment realizations along the $N$-step reverse SDE grid. -/
  sdeNoise : Fin J → Fin N → EuclideanSpace ℝ (Fin d)

/-- Pure-data random draws consumed by one combined state-and-parameter stage of the United Filter
inner loop. -/
@[ext]
structure UnitedFilterStageDraws (d l J K N : ℕ) where
  /-- Process noise realizations $\{\omega_{n, j}^{(l)}\}_{j=1}^J$ for EnSF state prediction. -/
  stateNoise : Fin J → EuclideanSpace ℝ (Fin d)
  /-- Terminal standard Gaussian draws $\{Z_1^{j, (l)}\}_{j=1}^J$ for reverse-time SDE sampling. -/
  sdeTerm : Fin J → EuclideanSpace ℝ (Fin d)
  /-- Backward Brownian increments along the $N$-step reverse SDE grid. -/
  sdeNoise : Fin J → Fin N → EuclideanSpace ℝ (Fin d)
  /-- Pseudo-parameter random-walk exploration perturbations $\{\xi_n^{k, (l+1)}\}_{k=1}^K$. -/
  paramWalkNoise : Fin K → EuclideanSpace ℝ (Fin l)
  /-- Process noise realizations $\{\omega_n^{k, (l+1)}\}_{k=1}^K$ for particle state prediction. -/
  paramStateNoise : Fin K → EuclideanSpace ℝ (Fin d)
  /-- Categorical resampling ancestor index map $k \mapsto a_k \in \mathrm{Fin}\,K$. -/
  resampleIdx : Fin K → Fin K

/-- Projection of `UnitedFilterStageDraws` onto its Stage-(I) EnSF random draws. -/
def UnitedFilterStageDraws.toEnSFStageDraws {d l J K N : ℕ}
    (draws : UnitedFilterStageDraws d l J K N) : EnSFStageDraws d J N where
  stateNoise := draws.stateNoise
  sdeTerm := draws.sdeTerm
  sdeNoise := draws.sdeNoise

/-- Pure-data output of Stage (I) EnSF state estimation. -/
@[ext]
structure EnSFStageOutput (d J : ℕ) where
  /-- Prior predicted state ensemble $\{x_{n+1\mid n}^{(l), j}\}_{j=1}^J$. -/
  predSamples : Fin J → EuclideanSpace ℝ (Fin d)
  /-- Assimilated posterior score $\bar{S}_{n+1\mid n+1}^{(l)}$. -/
  postScore : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)
  /-- Posterior state ensemble $\{x_{n+1\mid n+1}^{(l), j}\}_{j=1}^J$ generated by reverse SDE. -/
  stateSamples : Fin J → EuclideanSpace ℝ (Fin d)
  /-- Empirical posterior state mean $\bar{X}_{n+1}^{(l)}$. -/
  stateEst : EuclideanSpace ℝ (Fin d)

/-- Pure-data output of Stage (II) Direct Filter parameter estimation. -/
@[ext]
structure DirectFilterStageOutput (l K : ℕ) where
  /-- Perturbed parameter particle cloud $\{\tilde{\gamma}_{n+1}^{k, (l+1)}\}_{k=1}^K$. -/
  predictedParticles : Fin K → EuclideanSpace ℝ (Fin l)
  /-- Normalized Gaussian state-discrepancy weights $\{w_k^{(l+1)}\}_{k=1}^K$. -/
  weights : Fin K → ℝ
  /-- Resampled equally-weighted parameter particles $\{\gamma_{n+1}^{k, (l+1)}\}_{k=1}^K$. -/
  paramParticles : Fin K → EuclideanSpace ℝ (Fin l)
  /-- Empirical Direct Filter parameter mean $\bar{\gamma}_{n+1}^{(l+1)}$. -/
  paramEst : EuclideanSpace ℝ (Fin l)

/-- Pure-data parameter particle cloud and parameter estimate carried across the $L$-stage inner
calibration loop. -/
@[ext]
structure UnitedFilterParamIterate (l K : ℕ) where
  /-- Current stage parameter particle cloud $\{\gamma_{n+1}^{k, (l)}\}_{k=1}^K$. -/
  paramParticles : Fin K → EuclideanSpace ℝ (Fin l)
  /-- Current stage parameter estimate $\bar{\gamma}_{n+1}^{(l)}$. -/
  paramEst : EuclideanSpace ℝ (Fin l)

/-- Complete assimilated state of the United Filter at discrete time instant $n$. -/
@[ext]
structure UnitedFilterState (d l J K : ℕ) where
  /-- Posterior state ensemble $\{x_{n\mid n}^j\}_{j=1}^J$. -/
  stateSamples : Fin J → EuclideanSpace ℝ (Fin d)
  /-- Estimated state vector $\bar{X}_n \in \mathbb{R}^d$. -/
  stateEst : EuclideanSpace ℝ (Fin d)
  /-- Equally-weighted parameter particle cloud $\{\gamma_n^k\}_{k=1}^K$. -/
  paramParticles : Fin K → EuclideanSpace ℝ (Fin l)
  /-- Estimated parameter vector $\bar{\gamma}_n \in \mathbb{R}^l$. -/
  paramEst : EuclideanSpace ℝ (Fin l)
  /-- Assimilated posterior score function $\bar{S}_{n\mid n}$. -/
  postScore : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)

/-- Initial United Filter state constructed from prior state samples $\{x_{0\mid 0}^j\}_{j=1}^J$
and initial parameter particles $\{\gamma_0^k\}_{k=1}^K$. -/
def unitedFilterInit {d l J K : ℕ}
    (xInit : Fin J → EuclideanSpace ℝ (Fin d))
    (γInit : Fin K → EuclideanSpace ℝ (Fin l)) : UnitedFilterState d l J K where
  stateSamples := xInit
  stateEst := ensfStateEstimate xInit
  paramParticles := γInit
  paramEst := directFilterEstimate γInit
  postScore := fun z _ ↦ -z

/-! ### 2. Stage (I), Stage (II), Inner Calibration Loop, and Algorithm 1 -/

/-- Stage (I) of the United Filter: propagates `xCurrSamples` through `ensfPredictEnsemble` with
current parameter estimate `γEst`, forms `ensfPosteriorScore` incorporating observation `yObs`,
samples the posterior ensemble via `reverseSDESample`, and computes `ensfStateEstimate`. -/
def unitedFilterStageI {d l m J N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (xCurrSamples : Fin J → EuclideanSpace ℝ (Fin d))
    (γEst : EuclideanSpace ℝ (Fin l)) (yObs : EuclideanSpace ℝ (Fin m))
    (draws : EnSFStageDraws d J N) : EnSFStageOutput d J :=
  let xPred := ensfPredictEnsemble f xCurrSamples γEst draws.stateNoise
  let sPost := ensfPosteriorScore xPred g S yObs h
  let xPost := fun j ↦
    reverseSDESample sPost N grid.tGrid grid.stepSize (draws.sdeTerm j) (draws.sdeNoise j)
  { predSamples := xPred
    postScore := sPost
    stateSamples := xPost
    stateEst := ensfStateEstimate xPost }

/-- Predicted ensemble field of `unitedFilterStageI`. -/
@[simp, grind =] lemma unitedFilterStageI_predSamples {d l m J N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (xCurrSamples : Fin J → EuclideanSpace ℝ (Fin d))
    (γEst : EuclideanSpace ℝ (Fin l)) (yObs : EuclideanSpace ℝ (Fin m))
    (draws : EnSFStageDraws d J N) :
    (unitedFilterStageI f g S h grid xCurrSamples γEst yObs draws).predSamples =
      ensfPredictEnsemble f xCurrSamples γEst draws.stateNoise := rfl

/-- Posterior score field of `unitedFilterStageI`. -/
@[simp, grind =] lemma unitedFilterStageI_postScore {d l m J N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (xCurrSamples : Fin J → EuclideanSpace ℝ (Fin d))
    (γEst : EuclideanSpace ℝ (Fin l)) (yObs : EuclideanSpace ℝ (Fin m))
    (draws : EnSFStageDraws d J N) :
    (unitedFilterStageI f g S h grid xCurrSamples γEst yObs draws).postScore =
      ensfPosteriorScore (ensfPredictEnsemble f xCurrSamples γEst draws.stateNoise)
        g S yObs h := rfl

/-- State estimate consistency of `unitedFilterStageI`. -/
theorem unitedFilterStageI_stateEst_eq {d l m J N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (xCurrSamples : Fin J → EuclideanSpace ℝ (Fin d))
    (γEst : EuclideanSpace ℝ (Fin l)) (yObs : EuclideanSpace ℝ (Fin m))
    (draws : EnSFStageDraws d J N) :
    (unitedFilterStageI f g S h grid xCurrSamples γEst yObs draws).stateEst =
      ensfStateEstimate
        (unitedFilterStageI f g S h grid xCurrSamples γEst yObs draws).stateSamples := rfl

/-- Terminal $t = 1$ Gaussian score identity for `unitedFilterStageI`. -/
theorem unitedFilterStageI_postScore_one {d l m J N : ℕ} [NeZero J]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) {h : ℝ → ℝ} (hh : IsDampingFunction h)
    (grid : ReverseSDEGrid N) (xCurrSamples : Fin J → EuclideanSpace ℝ (Fin d))
    (γEst : EuclideanSpace ℝ (Fin l)) (yObs : EuclideanSpace ℝ (Fin m))
    (draws : EnSFStageDraws d J N) (z : EuclideanSpace ℝ (Fin d)) :
    (unitedFilterStageI f g S h grid xCurrSamples γEst yObs draws).postScore z 1 = -z :=
  ensfPosteriorScore_one _ g S yObs hh z

/-- Stage (II) of the United Filter: perturbs parameter particles via `perturbParamParticles`,
evaluates state predictions via `paramPredictedState` and normalized likelihood weights via
`directFilterWeights` against `xStageIEst`, resamples via `resampledParticles`, and computes
`directFilterEstimate`. -/
def unitedFilterStageII {d l K : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xPrevEst xStageIEst : EuclideanSpace ℝ (Fin d))
    (γPart : Fin K → EuclideanSpace ℝ (Fin l))
    (paramWalkNoise : Fin K → EuclideanSpace ℝ (Fin l))
    (paramStateNoise : Fin K → EuclideanSpace ℝ (Fin d))
    (resampleIdx : Fin K → Fin K) : DirectFilterStageOutput l K :=
  let γTilde := perturbParamParticles γPart paramWalkNoise
  let xParamPred := paramPredictedState f xPrevEst γTilde paramStateNoise
  let w := directFilterWeights Ω xStageIEst xParamPred
  let γNext := resampledParticles γTilde resampleIdx
  { predictedParticles := γTilde
    weights := w
    paramParticles := γNext
    paramEst := directFilterEstimate γNext }

/-- Perturbed particle field of `unitedFilterStageII`. -/
@[simp, grind =] lemma unitedFilterStageII_predictedParticles {d l K : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (xPrevEst xStageIEst : EuclideanSpace ℝ (Fin d))
    (γPart paramWalkNoise : Fin K → EuclideanSpace ℝ (Fin l))
    (paramStateNoise : Fin K → EuclideanSpace ℝ (Fin d)) (resampleIdx : Fin K → Fin K) :
    (unitedFilterStageII f Ω xPrevEst xStageIEst γPart
      paramWalkNoise paramStateNoise resampleIdx).predictedParticles =
      perturbParamParticles γPart paramWalkNoise := rfl

/-- Normalized importance weight field of `unitedFilterStageII`. -/
@[simp, grind =] lemma unitedFilterStageII_weights {d l K : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (xPrevEst xStageIEst : EuclideanSpace ℝ (Fin d))
    (γPart paramWalkNoise : Fin K → EuclideanSpace ℝ (Fin l))
    (paramStateNoise : Fin K → EuclideanSpace ℝ (Fin d)) (resampleIdx : Fin K → Fin K) :
    (unitedFilterStageII f Ω xPrevEst xStageIEst γPart
      paramWalkNoise paramStateNoise resampleIdx).weights =
      directFilterWeights Ω xStageIEst
        (paramPredictedState f xPrevEst (perturbParamParticles γPart paramWalkNoise)
          paramStateNoise) := rfl

/-- Resampled particle field of `unitedFilterStageII`. -/
@[simp, grind =] lemma unitedFilterStageII_paramParticles {d l K : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (xPrevEst xStageIEst : EuclideanSpace ℝ (Fin d))
    (γPart paramWalkNoise : Fin K → EuclideanSpace ℝ (Fin l))
    (paramStateNoise : Fin K → EuclideanSpace ℝ (Fin d)) (resampleIdx : Fin K → Fin K) :
    (unitedFilterStageII f Ω xPrevEst xStageIEst γPart
      paramWalkNoise paramStateNoise resampleIdx).paramParticles =
      resampledParticles (perturbParamParticles γPart paramWalkNoise) resampleIdx := rfl

/-- Parameter estimate field of `unitedFilterStageII`. -/
@[simp, grind =] lemma unitedFilterStageII_paramEst {d l K : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (xPrevEst xStageIEst : EuclideanSpace ℝ (Fin d))
    (γPart paramWalkNoise : Fin K → EuclideanSpace ℝ (Fin l))
    (paramStateNoise : Fin K → EuclideanSpace ℝ (Fin d)) (resampleIdx : Fin K → Fin K) :
    (unitedFilterStageII f Ω xPrevEst xStageIEst γPart
      paramWalkNoise paramStateNoise resampleIdx).paramEst =
      directFilterEstimate
        (resampledParticles (perturbParamParticles γPart paramWalkNoise) resampleIdx) := rfl

/-- The normalized likelihood weights produced by `unitedFilterStageII` form a valid finite
probability distribution when $K \ge 1$. -/
theorem isProbDist_unitedFilterStageII_weights {d l K : ℕ} [NeZero K]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (xPrevEst xStageIEst : EuclideanSpace ℝ (Fin d))
    (γPart paramWalkNoise : Fin K → EuclideanSpace ℝ (Fin l))
    (paramStateNoise : Fin K → EuclideanSpace ℝ (Fin d)) (resampleIdx : Fin K → Fin K) :
    ProbabilityTheory.IsProbDist
      (unitedFilterStageII f Ω xPrevEst xStageIEst γPart
        paramWalkNoise paramStateNoise resampleIdx).weights :=
  isProbDist_directFilterWeights Ω xStageIEst _

/-- Single combined Stage-(I)-then-Stage-(II) inner iteration updating
`UnitedFilterParamIterate`. -/
def unitedFilterInnerIter {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (iter : UnitedFilterParamIterate l K)
    (draws : UnitedFilterStageDraws d l J K N) : UnitedFilterParamIterate l K :=
  let sI := unitedFilterStageI f g S h grid curr.stateSamples iter.paramEst yObs
    draws.toEnSFStageDraws
  let sII := unitedFilterStageII f Ω curr.stateEst sI.stateEst iter.paramParticles
    draws.paramWalkNoise draws.paramStateNoise draws.resampleIdx
  { paramParticles := sII.paramParticles
    paramEst := sII.paramEst }

/-- $L$-stage alternating United Filter inner calibration loop ($l = 0, \dots, L - 1$),
initialized from $\gamma_{n+1}^{k, (0)} = \gamma_n^k$ and
$\bar{\gamma}_{n+1}^{(0)} = \bar{\gamma}_n$. -/
def unitedFilterInnerLoop {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m)) :
    (L : ℕ) → (Fin L → UnitedFilterStageDraws d l J K N) → UnitedFilterParamIterate l K
  | 0, _ => { paramParticles := curr.paramParticles, paramEst := curr.paramEst }
  | L + 1, stageDraws =>
    let prev := unitedFilterInnerLoop f g Ω S h grid curr yObs L
      (fun i ↦ stageDraws i.castSucc)
    unitedFilterInnerIter f g Ω S h grid curr yObs prev (stageDraws (Fin.last L))

/-- Zero-iteration evaluation of `unitedFilterInnerLoop`. -/
@[simp, grind =] lemma unitedFilterInnerLoop_zero {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin 0 → UnitedFilterStageDraws d l J K N) :
    unitedFilterInnerLoop f g Ω S h grid curr yObs 0 stageDraws =
      { paramParticles := curr.paramParticles, paramEst := curr.paramEst } := rfl

/-- $(L + 1)$-iteration recursion of `unitedFilterInnerLoop`. -/
@[simp, grind =] lemma unitedFilterInnerLoop_succ {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (L : ℕ) (stageDraws : Fin (L + 1) → UnitedFilterStageDraws d l J K N) :
    unitedFilterInnerLoop f g Ω S h grid curr yObs (L + 1) stageDraws =
      unitedFilterInnerIter f g Ω S h grid curr yObs
        (unitedFilterInnerLoop f g Ω S h grid curr yObs L (fun i ↦ stageDraws i.castSucc))
        (stageDraws (Fin.last L)) := rfl

/-- Complete single-time-step United Filter update from time $n$ to $n + 1$: executes $L$
alternating calibration stages via `unitedFilterInnerLoop`, followed by the final Stage-(I) EnSF
state assimilation at the calibrated parameter estimate $\bar{\gamma}_{n+1}^{(L)}$. -/
def unitedFilterStep {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L : ℕ)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin L → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) : UnitedFilterState d l J K :=
  let paramOut := unitedFilterInnerLoop f g Ω S h grid curr yObs L stageDraws
  let stateOut := unitedFilterStageI f g S h grid curr.stateSamples paramOut.paramEst
    yObs finalDraws
  { stateSamples := stateOut.stateSamples
    stateEst := stateOut.stateEst
    paramParticles := paramOut.paramParticles
    paramEst := paramOut.paramEst
    postScore := stateOut.postScore }

/-- Definitional unfolding of `unitedFilterStep`. -/
lemma unitedFilterStep_def {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L : ℕ)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin L → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) :
    unitedFilterStep f g Ω S h grid L curr yObs stageDraws finalDraws =
      let paramOut := unitedFilterInnerLoop f g Ω S h grid curr yObs L stageDraws
      let stateOut := unitedFilterStageI f g S h grid curr.stateSamples paramOut.paramEst
        yObs finalDraws
      { stateSamples := stateOut.stateSamples
        stateEst := stateOut.stateEst
        paramParticles := paramOut.paramParticles
        paramEst := paramOut.paramEst
        postScore := stateOut.postScore } := rfl

/-- Multi-step sequential United Filter recursion assimilating observation sequence `ySeq` across
discrete time steps $n = 0, 1, \dots$. -/
def unitedFilterRun {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L : ℕ)
    (init : UnitedFilterState d l J K)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin m))
    (stageDrawsSeq : ℕ → Fin L → UnitedFilterStageDraws d l J K N)
    (finalDrawsSeq : ℕ → EnSFStageDraws d J N) : ℕ → UnitedFilterState d l J K
  | 0 => init
  | n + 1 =>
    unitedFilterStep f g Ω S h grid L
      (unitedFilterRun f g Ω S h grid L init ySeq stageDrawsSeq finalDrawsSeq n)
      (ySeq n) (stageDrawsSeq n) (finalDrawsSeq n)

/-- Initial state of `unitedFilterRun` at $n = 0$. -/
@[simp, grind =] lemma unitedFilterRun_zero {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L : ℕ)
    (init : UnitedFilterState d l J K)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin m))
    (stageDrawsSeq : ℕ → Fin L → UnitedFilterStageDraws d l J K N)
    (finalDrawsSeq : ℕ → EnSFStageDraws d J N) :
    unitedFilterRun f g Ω S h grid L init ySeq stageDrawsSeq finalDrawsSeq 0 = init := rfl

/-- One-step recursion of `unitedFilterRun` at time $n + 1$. -/
@[simp, grind =] lemma unitedFilterRun_succ {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L : ℕ)
    (init : UnitedFilterState d l J K)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin m))
    (stageDrawsSeq : ℕ → Fin L → UnitedFilterStageDraws d l J K N)
    (finalDrawsSeq : ℕ → EnSFStageDraws d J N) (n : ℕ) :
    unitedFilterRun f g Ω S h grid L init ySeq stageDrawsSeq finalDrawsSeq (n + 1) =
      unitedFilterStep f g Ω S h grid L
        (unitedFilterRun f g Ω S h grid L init ySeq stageDrawsSeq finalDrawsSeq n)
        (ySeq n) (stageDrawsSeq n) (finalDrawsSeq n) := rfl

/-! ### 3. Structural Reduction, Estimator Consistency, Score Invariance, and Convex-Hull Bounds -/

/-- **Pure-EnSF Reduction at $L = 0$**: when $L = 0$, `unitedFilterStep` preserves `paramParticles`
and `paramEst` unchanged ($\gamma_{n+1}^k = \gamma_n^k$, $\bar{\gamma}_{n+1} = \bar{\gamma}_n$) and
reduces to a single Stage-(I) EnSF state update at `curr.paramEst`. -/
theorem unitedFilterStep_zero {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin 0 → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) :
    unitedFilterStep f g Ω S h grid 0 curr yObs stageDraws finalDraws =
      let stateOut := unitedFilterStageI f g S h grid curr.stateSamples curr.paramEst
        yObs finalDraws
      { stateSamples := stateOut.stateSamples
        stateEst := stateOut.stateEst
        paramParticles := curr.paramParticles
        paramEst := curr.paramEst
        postScore := stateOut.postScore } := rfl

/-- Parameter particles are invariant under `unitedFilterStep` when $L = 0$. -/
@[simp, grind =] theorem unitedFilterStep_zero_paramParticles {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin 0 → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) :
    (unitedFilterStep f g Ω S h grid 0 curr yObs stageDraws finalDraws).paramParticles =
      curr.paramParticles := rfl

/-- Parameter estimate is invariant under `unitedFilterStep` when $L = 0$. -/
@[simp, grind =] theorem unitedFilterStep_zero_paramEst {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin 0 → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) :
    (unitedFilterStep f g Ω S h grid 0 curr yObs stageDraws finalDraws).paramEst =
      curr.paramEst := rfl

/-- Across all discrete time steps $n \in \mathbb{N}$, running `unitedFilterRun` with $L = 0$ keeps
both `paramParticles` and `paramEst` frozen at their initial values. -/
theorem unitedFilterRun_zero_param_invariant {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N)
    (init : UnitedFilterState d l J K)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin m))
    (stageDrawsSeq : ℕ → Fin 0 → UnitedFilterStageDraws d l J K N)
    (finalDrawsSeq : ℕ → EnSFStageDraws d J N) (n : ℕ) :
    (unitedFilterRun f g Ω S h grid 0 init ySeq stageDrawsSeq finalDrawsSeq n).paramParticles =
        init.paramParticles ∧
      (unitedFilterRun f g Ω S h grid 0 init ySeq stageDrawsSeq finalDrawsSeq n).paramEst =
        init.paramEst := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih => simp [unitedFilterRun_succ, ih.1, ih.2]

/-- State estimator consistency: `(unitedFilterStep ...).stateEst` always equals the empirical mean
`ensfStateEstimate` of `(unitedFilterStep ...).stateSamples`. -/
theorem unitedFilterStep_stateEst_eq {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L : ℕ)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin L → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) :
    (unitedFilterStep f g Ω S h grid L curr yObs stageDraws finalDraws).stateEst =
      ensfStateEstimate
        (unitedFilterStep f g Ω S h grid L curr yObs stageDraws finalDraws).stateSamples := rfl

/-- Parameter estimator consistency for $L = L' + 1 \ge 1$: `(unitedFilterStep ...).paramEst`
equals `directFilterEstimate` of `(unitedFilterStep ...).paramParticles` unconditionally. -/
theorem unitedFilterStep_paramEst_eq_succ {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L' : ℕ)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin (L' + 1) → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) :
    (unitedFilterStep f g Ω S h grid (L' + 1) curr yObs stageDraws finalDraws).paramEst =
      directFilterEstimate
        (unitedFilterStep f g Ω S h grid (L' + 1) curr yObs
          stageDraws finalDraws).paramParticles := rfl

/-- Parameter estimator consistency for all $L \in \mathbb{N}$ whenever `curr` satisfies
`curr.paramEst = directFilterEstimate curr.paramParticles`. -/
theorem unitedFilterStep_paramEst_eq {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L : ℕ)
    {curr : UnitedFilterState d l J K}
    (hcurr : curr.paramEst = directFilterEstimate curr.paramParticles)
    (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin L → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) :
    (unitedFilterStep f g Ω S h grid L curr yObs stageDraws finalDraws).paramEst =
      directFilterEstimate
        (unitedFilterStep f g Ω S h grid L curr yObs stageDraws finalDraws).paramParticles := by
  cases L with
  | zero => exact hcurr
  | succ L' => rfl

/-- Along `unitedFilterRun` initialized by `unitedFilterInit xInit γInit`, both `stateEst` and
`paramEst` equal the empirical means of `stateSamples` and `paramParticles` at every time $n$ and
every loop count $L \in \mathbb{N}$. -/
theorem unitedFilterRun_est_eq {d l m J K N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L : ℕ)
    (xInit : Fin J → EuclideanSpace ℝ (Fin d))
    (γInit : Fin K → EuclideanSpace ℝ (Fin l))
    (ySeq : ℕ → EuclideanSpace ℝ (Fin m))
    (stageDrawsSeq : ℕ → Fin L → UnitedFilterStageDraws d l J K N)
    (finalDrawsSeq : ℕ → EnSFStageDraws d J N) (n : ℕ) :
    let st := unitedFilterRun f g Ω S h grid L (unitedFilterInit xInit γInit)
      ySeq stageDrawsSeq finalDrawsSeq n
    st.stateEst = ensfStateEstimate st.stateSamples ∧
      st.paramEst = directFilterEstimate st.paramParticles := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    exact ⟨unitedFilterStep_stateEst_eq _ _ _ _ _ _ _ _ _ _ _,
      unitedFilterStep_paramEst_eq _ _ _ _ _ _ _ ih.2 _ _ _⟩

/-- Terminal Gaussian score invariance of `unitedFilterStep`: for $J \ge 1$ and any damping
function $h$, `(unitedFilterStep ...).postScore z 1 = -z` for every $L \in \mathbb{N}$. -/
theorem unitedFilterStep_postScore_one {d l m J K N : ℕ} [NeZero J]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    {h : ℝ → ℝ} (hh : IsDampingFunction h) (grid : ReverseSDEGrid N) (L : ℕ)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin L → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) (z : EuclideanSpace ℝ (Fin d)) :
    (unitedFilterStep f g Ω S h grid L curr yObs stageDraws finalDraws).postScore z 1 = -z :=
  unitedFilterStageI_postScore_one f g S hh grid curr.stateSamples _ yObs finalDraws z

/-- Terminal Gaussian score invariance along `unitedFilterRun`: for $J \ge 1$ and any damping
function $h$, at every assimilated time step $n + 1$ ($n \in \mathbb{N}$) and any $L \in
\mathbb{N}$, the assimilated posterior score evaluates to $-z$ at $t = 1$. -/
theorem unitedFilterRun_postScore_one {d l m J K N : ℕ} [NeZero J]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    {h : ℝ → ℝ} (hh : IsDampingFunction h) (grid : ReverseSDEGrid N) (L : ℕ)
    (init : UnitedFilterState d l J K)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin m))
    (stageDrawsSeq : ℕ → Fin L → UnitedFilterStageDraws d l J K N)
    (finalDrawsSeq : ℕ → EnSFStageDraws d J N) (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    (unitedFilterRun f g Ω S h grid L init ySeq stageDrawsSeq finalDrawsSeq
      (n + 1)).postScore z 1 = -z := by
  rw [unitedFilterRun_succ]
  exact unitedFilterStep_postScore_one f g Ω S hh grid L _ _ _ _ z

/-- Convex-hull stability of the assimilated state estimate in `unitedFilterStep` for $J \ge 1$. -/
theorem unitedFilterStep_stateEst_mem_convexHull {d l m J K N : ℕ} [NeZero J]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L : ℕ)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin L → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) :
    (unitedFilterStep f g Ω S h grid L curr yObs stageDraws finalDraws).stateEst ∈
      convexHull ℝ
        (Set.range
          (unitedFilterStep f g Ω S h grid L curr yObs stageDraws finalDraws).stateSamples) :=
  ensfStateEstimate_mem_convexHull _

/-- **Convex-Hull Stability of the Parameter Estimate**: for $K \ge 1$ and $L = L' + 1$,
`(unitedFilterStep ...).paramEst` lies in the convex hull of the final perturbed parameter cloud
$\{\tilde{\gamma}_{n+1}^{k, (L' + 1)}\}_{k=1}^K$. -/
theorem unitedFilterStep_paramEst_mem_convexHull {d l m J K N : ℕ} [NeZero K]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ → ℝ) (grid : ReverseSDEGrid N) (L' : ℕ)
    (curr : UnitedFilterState d l J K) (yObs : EuclideanSpace ℝ (Fin m))
    (stageDraws : Fin (L' + 1) → UnitedFilterStageDraws d l J K N)
    (finalDraws : EnSFStageDraws d J N) :
    (unitedFilterStep f g Ω S h grid (L' + 1) curr yObs stageDraws finalDraws).paramEst ∈
      convexHull ℝ
        (Set.range
          (perturbParamParticles
            (unitedFilterInnerLoop f g Ω S h grid curr yObs L'
              (fun i ↦ stageDraws i.castSucc)).paramParticles
            (stageDraws (Fin.last L')).paramWalkNoise)) :=
  directFilterEstimate_mem_convexHull _ _

/-! ### 4. Joint Intended-Domain Non-Vacuity on a Nonlinear 2D State-Parameter System -/

/-- Two-dimensional nonlinear oscillatory state drift
$f(x, \gamma) = (\gamma_0 \sin(x_0) + x_1,\, \gamma_1 x_1)$ used to witness joint satisfiability of
all United Filter, score-bridge, and Direct Filter hypotheses. -/
def nonlinearBenchmarkDrift (x : EuclideanSpace ℝ (Fin 2))
    (γ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (γ 0 * Real.sin (x 0) + x 1) +
    EuclideanSpace.single 1 (γ 1 * x 1)

/-- Nonlinear partial observation map $g(x) = (\arctan(x_0)) \in \mathbb{R}^1$. -/
def nonlinearBenchmarkObs (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (Real.arctan (x 0))

/-- Joint non-vacuity and strict Bayesian parameter discrimination on the 2D nonlinear benchmark
($d = 2$, $l = 2$, $m = 1$, $J = 2$, $K = 2$, $N = 2$, $L = 2$): all regularity, positivity,
damping, and density hypotheses of the score-bridge and Direct Filter theorems hold simultaneously,
and `directFilterWeights` assigns strictly larger weight to $\gamma_{\mathrm{true}} = (1, 1)$
than to $\gamma_{\mathrm{bad}} = (0, 0)$ at state $(\pi / 2, 0)$. -/
theorem nonlinearBenchmark_joint_satisfiability :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let p₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal 0 Ω
    let γPart : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k = 0 then 0 else EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let xCurr : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.pi / 2)
    let xEst : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let xPred : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      paramPredictedState nonlinearBenchmarkDrift xCurr γPart 0
    Ω.PosDef ∧ S.PosDef ∧ IsProbDensity p₀ ∧
      (∀ γ, Measurable fun x ↦ nonlinearBenchmarkDrift x γ) ∧
      Measurable nonlinearBenchmarkObs ∧
      (∀ z, DifferentiableAt ℝ nonlinearBenchmarkObs z) ∧
      IsDampingFunction linearDamping ∧
      directFilterWeights Ω xEst xPred 0 < directFilterWeights Ω xEst xPred 1 := by
  dsimp only
  have hΩ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hp₀ : IsProbDensity (TauCeti.Probability.multivariateGaussianPDFReal 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    isProbDensity_multivariateGaussianPDFReal 0 hΩ
  have hf_meas : ∀ γ, Measurable fun x ↦ nonlinearBenchmarkDrift x γ := fun γ ↦ by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ nonlinearBenchmarkDrift x γ := by
      let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
      let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ nonlinearBenchmarkDrift x γ) =
          fun x ↦ (γ 0 * Real.sin (p0 x) + p1 x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (γ 1 * p1 x) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext x i; fin_cases i <;> simp [nonlinearBenchmarkDrift, p0, p1]
      rw [heq]
      fun_prop
    exact hcont.measurable
  have hg_diff_all : Differentiable ℝ nonlinearBenchmarkObs := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have heq : nonlinearBenchmarkObs =
        fun x ↦ Real.arctan (p0 x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i; fin_cases i; simp [nonlinearBenchmarkObs, p0]
    rw [heq]
    exact (Real.differentiable_arctan.comp p0.differentiable).smul_const _
  have hg_diff : ∀ z, DifferentiableAt ℝ nonlinearBenchmarkObs z := fun z ↦ hg_diff_all z
  have hg_meas : Measurable nonlinearBenchmarkObs := hg_diff_all.continuous.measurable
  refine ⟨hΩ, hS, hp₀, hf_meas, hg_meas, hg_diff, isDampingFunction_linearDamping, ?_⟩
  let γPart : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if k = 0 then 0 else EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let xCurr : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.pi / 2)
  let xEst : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let xPred : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    paramPredictedState nonlinearBenchmarkDrift xCurr γPart 0
  have hxPred0 : xPred 0 = 0 := by
    ext i; fin_cases i <;> simp [xPred, γPart, xCurr, nonlinearBenchmarkDrift]
  have hxPred1 : xPred 1 = xEst := by
    ext i; fin_cases i <;> simp [xPred, γPart, xCurr, xEst, nonlinearBenchmarkDrift]
  have hEst_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ xEst := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [xEst] at hcoord
  have hlik0_lt : directFilterLikelihood (1 : Matrix (Fin 2) (Fin 2) ℝ) xEst (xPred 0) < 1 := by
    rw [hxPred0]
    exact lt_of_le_of_ne (directFilterLikelihood_le_one hΩ xEst 0)
      (fun h1 ↦ hEst_ne ((directFilterLikelihood_eq_one_iff hΩ xEst 0).mp h1))
  have hlik1_eq : directFilterLikelihood (1 : Matrix (Fin 2) (Fin 2) ℝ) xEst (xPred 1) = 1 := by
    rw [hxPred1, (directFilterLikelihood_eq_one_iff hΩ xEst xEst).mpr rfl]
  have hden_pos : 0 < ∑ i : Fin 2,
      directFilterLikelihood (1 : Matrix (Fin 2) (Fin 2) ℝ) xEst (xPred i) :=
    Finset.sum_pos (fun i _ ↦ directFilterLikelihood_pos _ _ _) Finset.univ_nonempty
  have hlik_lt : directFilterLikelihood (1 : Matrix (Fin 2) (Fin 2) ℝ) xEst (xPred 0) <
      directFilterLikelihood (1 : Matrix (Fin 2) (Fin 2) ℝ) xEst (xPred 1) := by
    calc directFilterLikelihood (1 : Matrix (Fin 2) (Fin 2) ℝ) xEst (xPred 0) < 1 := hlik0_lt
      _ = directFilterLikelihood (1 : Matrix (Fin 2) (Fin 2) ℝ) xEst (xPred 1) := hlik1_eq.symm
  rw [directFilterWeights_apply, directFilterWeights_apply,
    ProbabilityTheory.normalizeWeights_apply, ProbabilityTheory.normalizeWeights_apply]
  exact div_lt_div_of_pos_right hlik_lt hden_pos

end Papers.arxiv_2312_10503
