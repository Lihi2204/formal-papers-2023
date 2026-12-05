module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaoqing Chen, Ross Bannister, Gavin Shaddick, and James V. Zidek, "On the Stochasticity of
Reanalysis Outputs of 4D-Var", arXiv:2304.03648 (v1), https://arxiv.org/abs/2304.03648v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2304_03648.CostFunction
public import Papers.arxiv_2304_03648.StochasticProcess

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Error Dissection, Propagation, Independence Structure, and Covariance Rescaling

This module formalizes Section 5 of Chen–Bannister–Shaddick–Zidek, *On the Stochasticity of
Reanalysis Outputs of 4D-Var* (`arXiv:2304.03648v1`) under standard Lean axioms, reusing the
canonical correlation carrier `ProbabilityTheory.pearsonCorr` from
`PaperLib.Statistics.Dependence.Correlation` and `ProbabilityTheory.HasGaussianLaw` from
`Mathlib`:

1. **Error decomposition, Gaussianity, and temporal propagation (Section 5.1)**:
   - Exact derivation from the closed-form 4D-Var minimizer `analysisState`: for any true state
     `xTrue`, background error `ε_in`, step discrepancy operators `C_k`, persistent model
     discrepancy `δ_mod`, and window observation errors `ε_obs,k`,
     `analysisState Binv Rinv A (xTrue + ε_in) (k ↦ A_k xTrue + C_k δ_mod + ε_obs,k) - xTrue`
     equals `analysisErrorStep L D K ε_in δ_mod ε_obs` with `L = backgroundGain Binv Rinv A`,
     `D = ∑_k obsGain Binv Rinv A k * C_k`, and `K = obsGain Binv Rinv A`
     (`analysisState_sub_true_eq_analysisErrorStep`), preserving joint Gaussianity under the
     standing Gaussian assumption (`hasGaussianLaw_analysisErrorStep`,
     `hasGaussianLaw_analysisState_error`).
   - Multi-cycle recursion `cycleAnalysisError` and `cycleInputError`, together with the closed-form
     unrolled decomposition `cycleInputError_eq_decomp` (`cycleInputGain`, `cycleModGain`).
   - Cycle-0 pairwise independence (`indepFun_cycleZero_errors`), all-cycle independence with fresh
     observation errors (`indepFun_cycleInputError_obsError`, `indepFun_modelDisc_obsError`), exact
     propagated covariance (`cov_cycleInputError_modelDisc`, `cov_cycleInputError_one_modelDisc`,
     `cov_cycleInputError_one_modelDisc_apply`), non-independence `ε_in,t ̸⟂ δ_mod` whenever the
     propagated discrepancy covariance is nonzero (`not_indepFun_cycleInputError_modelDisc`,
     `not_indepFun_cycleInputError_one_modelDisc`,
     `not_indepFun_cycleInputError_one_modelDisc_apply`), and a concrete 2-state probability-space
     4D-Var witness satisfying all independence and non-independence relations simultaneously
     (`exists_twoState_errorPropagation_witness`).
2. **Spatial-wise and composition-wise error correlations (Sections 5.2 & 5.3)**:
   - Formulated directly on `ProbabilityTheory.pearsonCorr` and `spatialComponent`:
     unit correlation for identical non-degenerate grid or composition errors
     (`pearsonCorr_spatialComponent_eq_one_of_grid_eq`,
     `pearsonCorr_spatialComponent_eq_one_of_comp_eq`), positive-denominator independence vanishing
     (`pearsonCorr_eq_zero_and_denom_pos_of_indepFun`), exact equivalence (`↔`) between grid-wise
     independence and vanishing cross-grid Pearson correlations under the standing Gaussian error
     assumption (`iIndepFun_spatialComponent_iff_pearsonCorr_eq_zero`,
     `iIndepFun_iff_pearsonCorr_eq_zero_of_hasGaussianLaw`, with non-Gaussian sharpness note
     `exists_pearsonCorr_eq_zero_and_not_indepFun`), `[0, 1]` range under nonnegative covariance
     (`pearsonCorr_mem_Icc_zero_one`), and a genuine 2-grid Gaussian 4D-Var `analysisState`
     counterexample with positive-definite covariances and smoothing weights in `(0, 1)` whose
     posterior error correlation equals `-1/3 ∉ [0, 1]`
     (`exists_gaussian_fourDVar_error_pearsonCorr_neg`).
3. **Role of error covariance matrices `B` and `R` in `J` (Section 5.4)**:
   - Weighting by `B⁻¹` and `R_k⁻¹` rescales misfits without eliminating random errors in `x^B` or
     `y`: injectivity in `x^B` (`analysisState_injective_background`,
     `analysisState_injective_background_cov`), non-almost-everywhere constancy under non-constant
     random background states (`not_ae_const_analysisState_of_background`), and non-vanishing
     observation gains and perturbations (`obsGain_ne_zero_of_posDef`,
     `exists_analysisState_ne_of_obsPerturb`, `exists_analysisState_ne_of_obsPerturb_cov`).

## Main declarations

* `Papers.arxiv_2304_03648.analysisErrorStep`,
  `Papers.arxiv_2304_03648.analysisState_sub_true_eq_analysisErrorStep`,
  `Papers.arxiv_2304_03648.hasGaussianLaw_analysisErrorStep`,
  `Papers.arxiv_2304_03648.hasGaussianLaw_analysisState_error`,
  `Papers.arxiv_2304_03648.cycleAnalysisError`, `Papers.arxiv_2304_03648.cycleInputError`,
  `Papers.arxiv_2304_03648.cycleInputGain`, `Papers.arxiv_2304_03648.cycleModGain`,
  `Papers.arxiv_2304_03648.cycleInputError_eq_decomp`.
* `Papers.arxiv_2304_03648.indepFun_cycleZero_errors`,
  `Papers.arxiv_2304_03648.indepFun_modelDisc_obsError`,
  `Papers.arxiv_2304_03648.indepFun_cycleInputError_obsError`,
  `Papers.arxiv_2304_03648.cov_cycleInputError_modelDisc`,
  `Papers.arxiv_2304_03648.not_indepFun_cycleInputError_modelDisc`,
  `Papers.arxiv_2304_03648.cov_cycleInputError_one_modelDisc`,
  `Papers.arxiv_2304_03648.cov_cycleInputError_one_modelDisc_apply`,
  `Papers.arxiv_2304_03648.not_indepFun_cycleInputError_one_modelDisc`,
  `Papers.arxiv_2304_03648.not_indepFun_cycleInputError_one_modelDisc_apply`,
  `Papers.arxiv_2304_03648.exists_twoState_errorPropagation_witness`.
* `Papers.arxiv_2304_03648.pearsonCorr_spatialComponent_eq_one_of_grid_eq`,
  `Papers.arxiv_2304_03648.pearsonCorr_spatialComponent_eq_one_of_comp_eq`,
  `Papers.arxiv_2304_03648.pearsonCorr_eq_zero_and_denom_pos_of_indepFun`,
  `Papers.arxiv_2304_03648.iIndepFun_iff_pearsonCorr_eq_zero_of_hasGaussianLaw`,
  `Papers.arxiv_2304_03648.iIndepFun_spatialComponent_iff_pearsonCorr_eq_zero`,
  `Papers.arxiv_2304_03648.pearsonCorr_mem_Icc_zero_one`,
  `Papers.arxiv_2304_03648.exists_gaussian_fourDVar_error_pearsonCorr_neg`,
  `Papers.arxiv_2304_03648.exists_pearsonCorr_eq_zero_and_not_indepFun`.
* `Papers.arxiv_2304_03648.analysisState_injective_background`,
  `Papers.arxiv_2304_03648.analysisState_injective_background_cov`,
  `Papers.arxiv_2304_03648.not_ae_const_analysisState_of_background`,
  `Papers.arxiv_2304_03648.obsGain_ne_zero_of_posDef`,
  `Papers.arxiv_2304_03648.exists_analysisState_ne_of_obsPerturb`,
  `Papers.arxiv_2304_03648.exists_analysisState_ne_of_obsPerturb_cov`.

## Source correspondence

* `main.tex` (`arXiv:2304.03648v1`):
  * Section 5.1 (`\label{temp-error}`, Figure `\label{appfig:error_propagate}`):
    `analysisErrorStep`, `analysisState_sub_true_eq_analysisErrorStep`,
    `hasGaussianLaw_analysisErrorStep`, `hasGaussianLaw_analysisState_error`, `cycleAnalysisError`,
    `cycleInputError`, `cycleInputError_eq_decomp`, `indepFun_cycleZero_errors`,
    `indepFun_modelDisc_obsError`, `indepFun_cycleInputError_obsError`,
    `cov_cycleInputError_modelDisc`, `not_indepFun_cycleInputError_modelDisc`,
    `exists_twoState_errorPropagation_witness`.
  * Section 5.2 (Spatial-wise Dissection of Errors) and Section 5.3:
    `pearsonCorr_spatialComponent_eq_one_of_grid_eq`,
    `pearsonCorr_spatialComponent_eq_one_of_comp_eq`,
    `pearsonCorr_eq_zero_and_denom_pos_of_indepFun`,
    `iIndepFun_iff_pearsonCorr_eq_zero_of_hasGaussianLaw`,
    `iIndepFun_spatialComponent_iff_pearsonCorr_eq_zero`,
    `pearsonCorr_mem_Icc_zero_one`, `exists_gaussian_fourDVar_error_pearsonCorr_neg`,
    `exists_pearsonCorr_eq_zero_and_not_indepFun`.
  * Section 5.4 (The Role of Error Covariance Matrices in $J$):
    `analysisState_injective_background`, `analysisState_injective_background_cov`,
    `not_ae_const_analysisState_of_background`, `obsGain_ne_zero_of_posDef`,
    `exists_analysisState_ne_of_obsPerturb`, `exists_analysisState_ne_of_obsPerturb_cov`.

## Formalization Notes

Documents and repairs the correlation-range discrepancy in Sections 5.2–5.3 (`arXiv:2304.03648v1`,
lines 920 and 936) with a genuine 2-grid Gaussian 4D-Var `analysisState` counterexample
(`exists_gaussian_fourDVar_error_pearsonCorr_neg`; see `README.md#formalization-notes` item 5).
-/

public section

namespace Papers.arxiv_2304_03648

open Matrix MeasureTheory ProbabilityTheory Finset

/-! ### 1. Temporal Error Propagation and Independence Structure -/

section TemporalErrors

variable {n m W : ℕ}

/-- Single-cycle linear error propagation
$e^A = L \varepsilon_{\mathrm{in}} + D \delta_{\mathrm{mod}}
  + \sum_k K_k \varepsilon_{\mathrm{obs}, k}$,
combining model input error, model discrepancy, and window observation errors. -/
def analysisErrorStep (L D : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    (εIn δMod : Fin n → ℝ) (εObs : Fin W → Fin m → ℝ) : Fin n → ℝ :=
  L.mulVec εIn + D.mulVec δMod + ∑ k : Fin W, (K k).mulVec (εObs k)

/-- Definitional unfolding of `analysisErrorStep`. -/
lemma analysisErrorStep_def (L D : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    (εIn δMod : Fin n → ℝ) (εObs : Fin W → Fin m → ℝ) :
    analysisErrorStep L D K εIn δMod εObs =
      L.mulVec εIn + D.mulVec δMod + ∑ k : Fin W, (K k).mulVec (εObs k) := by rfl

/-- Exact derivation of `analysisErrorStep` from the closed-form 4D-Var minimizer `analysisState`:
when $x^B = x^{\mathrm{true}} + \varepsilon_{\mathrm{in}}$ and
$y_k = A_k x^{\mathrm{true}} + C_k \delta_{\mathrm{mod}} + \varepsilon_{\mathrm{obs}, k}$, the
analysis error $x^A - x^{\mathrm{true}}$ equals `analysisErrorStep` with `backgroundGain`,
$\sum_k K_k C_k$, and `obsGain`. -/
theorem analysisState_sub_true_eq_analysisErrorStep {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A C : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xTrue εIn δMod : Fin n → ℝ) (εObs : Fin W → Fin m → ℝ) :
    analysisState Binv Rinv A (xTrue + εIn)
        (fun k ↦ (A k).mulVec xTrue + (C k).mulVec δMod + εObs k) - xTrue =
      analysisErrorStep (backgroundGain Binv Rinv A)
        (∑ k : Fin W, obsGain Binv Rinv A k * C k)
        (obsGain Binv Rinv A) εIn δMod εObs := by
  rw [analysisState_def, analysisErrorStep_def]
  have hpart := congrArg (fun M ↦ M.mulVec xTrue)
    (backgroundGain_add_sum_obsGain_mul hB hR A)
  simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.one_mulVec] at hpart
  simp only [Matrix.mulVec_add, Finset.sum_add_distrib, Matrix.sum_mulVec, Matrix.mulVec_mulVec]
  conv_lhs =>
    arg 2
    rw [← hpart]
  abel

/-- Sequential 4D-Var analysis error $e^A_t$ across cycles $t \in \mathbb{N}$, where cycle $t + 1$
receives the propagated model input error $M_{\mathrm{win}} e^A_t$ while the model discrepancy
$\delta_{\mathrm{mod}}$ persists across cycles. -/
def cycleAnalysisError {Ω : Type*} (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    (εIn0 δMod : Ω → Fin n → ℝ)
    (εObs : ℕ → Ω → Fin W → Fin m → ℝ) : ℕ → Ω → Fin n → ℝ
  | 0, ω => analysisErrorStep L D K (εIn0 ω) (δMod ω) (εObs 0 ω)
  | t + 1, ω =>
      analysisErrorStep L D K
        (Mwin.mulVec (cycleAnalysisError L D Mwin K εIn0 δMod εObs t ω))
        (δMod ω) (εObs (t + 1) ω)

@[simp, grind =]
lemma cycleAnalysisError_zero {Ω : Type*} (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    (εIn0 δMod : Ω → Fin n → ℝ)
    (εObs : ℕ → Ω → Fin W → Fin m → ℝ) (ω : Ω) :
    cycleAnalysisError L D Mwin K εIn0 δMod εObs 0 ω =
      analysisErrorStep L D K (εIn0 ω) (δMod ω) (εObs 0 ω) := by rfl

@[simp, grind =]
lemma cycleAnalysisError_succ {Ω : Type*} (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    (εIn0 δMod : Ω → Fin n → ℝ)
    (εObs : ℕ → Ω → Fin W → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    cycleAnalysisError L D Mwin K εIn0 δMod εObs (t + 1) ω =
      analysisErrorStep L D K
        (Mwin.mulVec (cycleAnalysisError L D Mwin K εIn0 δMod εObs t ω))
        (δMod ω) (εObs (t + 1) ω) := by rfl

/-- Model input error $\varepsilon_{\mathrm{in}, t}$ entering cycle $t$: equal to the initial guess
error $\varepsilon_{\mathrm{in}, 0}$ at $t = 0$ and to $M_{\mathrm{win}} e^A_{t-1}$ for
$t \ge 1$. -/
def cycleInputError {Ω : Type*} (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    (εIn0 δMod : Ω → Fin n → ℝ)
    (εObs : ℕ → Ω → Fin W → Fin m → ℝ) : ℕ → Ω → Fin n → ℝ
  | 0, ω => εIn0 ω
  | t + 1, ω => Mwin.mulVec (cycleAnalysisError L D Mwin K εIn0 δMod εObs t ω)

@[simp, grind =]
lemma cycleInputError_zero {Ω : Type*} (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    (εIn0 δMod : Ω → Fin n → ℝ)
    (εObs : ℕ → Ω → Fin W → Fin m → ℝ) (ω : Ω) :
    cycleInputError L D Mwin K εIn0 δMod εObs 0 ω = εIn0 ω := by rfl

@[simp, grind =]
lemma cycleInputError_succ {Ω : Type*} (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    (εIn0 δMod : Ω → Fin n → ℝ)
    (εObs : ℕ → Ω → Fin W → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    cycleInputError L D Mwin K εIn0 δMod εObs (t + 1) ω =
      Mwin.mulVec (cycleAnalysisError L D Mwin K εIn0 δMod εObs t ω) := by rfl

/-- Propagated linear operator $(M_{\mathrm{win}} L)^t$ acting on the initial input error inside
`cycleInputError ... t`. -/
def cycleInputGain (L Mwin : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | t + 1 => Mwin * L * cycleInputGain L Mwin t

@[simp, grind =]
lemma cycleInputGain_zero (L Mwin : Matrix (Fin n) (Fin n) ℝ) :
    cycleInputGain L Mwin 0 = 1 := by rfl

@[simp, grind =]
lemma cycleInputGain_succ (L Mwin : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    cycleInputGain L Mwin (t + 1) = Mwin * L * cycleInputGain L Mwin t := by rfl

/-- Propagated linear operator acting on the persistent model discrepancy $\delta_{\mathrm{mod}}$
inside `cycleInputError ... t`: $0$ at $t = 0$ and $M_{\mathrm{win}}(L G_t + D)$ at $t + 1$. -/
def cycleModGain (L D Mwin : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 0
  | t + 1 => Mwin * (L * cycleModGain L D Mwin t + D)

@[simp, grind =]
lemma cycleModGain_zero (L D Mwin : Matrix (Fin n) (Fin n) ℝ) :
    cycleModGain L D Mwin 0 = 0 := by rfl

@[simp, grind =]
lemma cycleModGain_succ (L D Mwin : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    cycleModGain L D Mwin (t + 1) = Mwin * (L * cycleModGain L D Mwin t + D) := by rfl

/-- Closed-form decomposition of `cycleInputError ... t` into initial input error, accumulated
persistent model discrepancy, and past window observation errors ($s < t$). -/
theorem cycleInputError_eq_decomp {Ω : Type*} (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    (εIn0 δMod : Ω → Fin n → ℝ)
    (εObs : ℕ → Ω → Fin W → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    cycleInputError L D Mwin K εIn0 δMod εObs t ω =
      (cycleInputGain L Mwin t).mulVec (εIn0 ω) +
        (cycleModGain L D Mwin t).mulVec (δMod ω) +
        ∑ s : Fin t, ∑ k : Fin W,
          ((Mwin * L) ^ (t - 1 - s.1) * Mwin * K k).mulVec (εObs s.1 ω k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cycleInputError_succ]
    have hstep : cycleAnalysisError L D Mwin K εIn0 δMod εObs t ω =
        analysisErrorStep L D K
          (cycleInputError L D Mwin K εIn0 δMod εObs t ω)
          (δMod ω) (εObs t ω) := by
      cases t <;> simp
    rw [hstep, analysisErrorStep_def, ih]
    rw [Fin.sum_univ_castSucc]
    have hpow : (Mwin * L) ^ (t + 1 - 1 - (Fin.last t).1) = 1 := by simp
    simp only [Fin.val_last, Fin.val_castSucc] at hpow ⊢
    rw [hpow, Matrix.one_mul]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sum]
    have hsum : (∑ x : Fin t, ∑ x_1 : Fin W,
          Mwin.mulVec (L.mulVec (((Mwin * L) ^ (t - 1 - x.1) * Mwin * K x_1).mulVec
            (εObs x.1 ω x_1)))) =
        ∑ s : Fin t, ∑ k : Fin W,
          ((Mwin * L) ^ (t + 1 - 1 - s.1) * Mwin * K k).mulVec (εObs s.1 ω k) := by
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hst : s.1 < t := s.2
      have hexp : t + 1 - 1 - s.1 = (t - 1 - s.1) + 1 := by omega
      rw [hexp, pow_succ']
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hsum]
    simp only [cycleInputGain_succ, cycleModGain_succ, Matrix.mul_add, Matrix.add_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel

/-- Joint Borel measurability of `analysisErrorStep` in its three error arguments. -/
theorem measurable_analysisErrorStep (L D : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ) :
    Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin W → Fin m → ℝ) ↦
      analysisErrorStep L D K p.1.1 p.1.2 p.2) := by
  simp only [analysisErrorStep_def]
  have h1 : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin W → Fin m → ℝ) ↦
      L.mulVec p.1.1) :=
    (Matrix.mulVecLin L).continuous_of_finiteDimensional.measurable.comp
      (measurable_fst.comp measurable_fst)
  have h2 : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin W → Fin m → ℝ) ↦
      D.mulVec p.1.2) :=
    (Matrix.mulVecLin D).continuous_of_finiteDimensional.measurable.comp
      (measurable_snd.comp measurable_fst)
  have h3 : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin W → Fin m → ℝ) ↦
      ∑ k : Fin W, (K k).mulVec (p.2 k)) := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact (Matrix.mulVecLin (K k)).continuous_of_finiteDimensional.measurable.comp
      ((measurable_pi_apply k).comp measurable_snd)
  exact (h1.add h2).add h3

/-- Under the standing Gaussian error assumption (`main.tex` line 360), when `(εIn, δMod, εObs)` is
jointly Gaussian, the single-cycle linear 4D-Var analysis error `analysisErrorStep L D K` has a
Gaussian law. -/
theorem hasGaussianLaw_analysisErrorStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L D : Matrix (Fin n) (Fin n) ℝ) (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    {εIn δMod : Ω → Fin n → ℝ} {εObs : Ω → Fin W → Fin m → ℝ}
    (hG : HasGaussianLaw (fun ω ↦ ((εIn ω, δMod ω), εObs ω)) μ) :
    HasGaussianLaw (fun ω ↦ analysisErrorStep L D K (εIn ω) (δMod ω) (εObs ω)) μ := by
  let φ : (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin W → Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun p ↦ analysisErrorStep L D K p.1.1 p.1.2 p.2
      map_add' := fun p q ↦ by
        simp only [analysisErrorStep_def, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Matrix.mulVec_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p ↦ by
        simp only [analysisErrorStep_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          Matrix.mulVec_smul, RingHom.id_apply, smul_add, Finset.smul_sum] }
  exact hG.map_fun φ.toContinuousLinearMap

/-- Under positive definite background precision `Binv`, positive semidefinite observation
precisions `Rinv k`, and jointly Gaussian `(εIn, δMod, εObs)`, the 4D-Var reanalysis-output error
`x^A - x^true` has a Gaussian law. -/
theorem hasGaussianLaw_analysisState_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Binv : Matrix (Fin n) (Fin n) ℝ} {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A C : Fin W → Matrix (Fin m) (Fin n) ℝ) (xTrue : Fin n → ℝ)
    {εIn δMod : Ω → Fin n → ℝ} {εObs : Ω → Fin W → Fin m → ℝ}
    (hG : HasGaussianLaw (fun ω ↦ ((εIn ω, δMod ω), εObs ω)) μ) :
    HasGaussianLaw (fun ω ↦ analysisState Binv Rinv A (xTrue + εIn ω)
      (fun k ↦ (A k).mulVec xTrue + (C k).mulVec (δMod ω) + εObs ω k) - xTrue) μ := by
  simp only [analysisState_sub_true_eq_analysisErrorStep hB hR]
  exact hasGaussianLaw_analysisErrorStep _ _ _ hG

/-- At cycle $t = 0$, when `εIn0 ⟂ δMod` and `(εIn0, δMod) ⟂ εObs 0`, the three error sources
`(cycleInputError ... 0, δMod, εObs 0)` are pairwise independent. -/
theorem indepFun_cycleZero_errors {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    {εIn0 δMod : Ω → Fin n → ℝ}
    {εObs : ℕ → Ω → Fin W → Fin m → ℝ}
    (h12 : IndepFun εIn0 δMod μ)
    (h12_3 : IndepFun (fun ω ↦ (εIn0 ω, δMod ω)) (εObs 0) μ) :
    IndepFun (cycleInputError L D Mwin K εIn0 δMod εObs 0) δMod μ ∧
      IndepFun (cycleInputError L D Mwin K εIn0 δMod εObs 0) (εObs 0) μ ∧
      IndepFun δMod (εObs 0) μ :=
  ⟨h12, h12_3.comp measurable_fst measurable_id, h12_3.comp measurable_snd measurable_id⟩

/-- Whenever `εObs t` is independent of the history `(εIn0, δMod, (εObs 0, ..., εObs (t - 1)))`,
the model discrepancy `δMod` is independent of `εObs t`. -/
theorem indepFun_modelDisc_obsError {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {εIn0 δMod : Ω → Fin n → ℝ}
    {εObs : ℕ → Ω → Fin W → Fin m → ℝ}
    (t : ℕ)
    (hind : IndepFun (fun ω ↦ ((εIn0 ω, δMod ω), fun j : Fin t ↦ εObs j.1 ω)) (εObs t) μ) :
    IndepFun δMod (εObs t) μ :=
  hind.comp (measurable_snd.comp measurable_fst) measurable_id

/-- Whenever `εObs t` is independent of the history `(εIn0, δMod, (εObs 0, ..., εObs (t - 1)))`,
the propagated cycle-`t` model input error `cycleInputError ... t` is independent of `εObs t`. -/
theorem indepFun_cycleInputError_obsError {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    {εIn0 δMod : Ω → Fin n → ℝ}
    {εObs : ℕ → Ω → Fin W → Fin m → ℝ}
    (t : ℕ)
    (hind : IndepFun (fun ω ↦ ((εIn0 ω, δMod ω), fun j : Fin t ↦ εObs j.1 ω)) (εObs t) μ) :
    IndepFun (cycleInputError L D Mwin K εIn0 δMod εObs t) (εObs t) μ := by
  have hfactor : ∀ s : ℕ, s ≤ t →
      ∃ φ : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin t → Fin W → Fin m → ℝ) → Fin n → ℝ,
        Measurable φ ∧
        (∀ ω, cycleInputError L D Mwin K εIn0 δMod εObs s ω =
          φ ((εIn0 ω, δMod ω), fun j : Fin t ↦ εObs j.1 ω)) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨fun p ↦ p.1.1, measurable_fst.comp measurable_fst, fun _ ↦ by simp⟩
    | succ s ih =>
      obtain ⟨φ, hφ_meas, hφ_eq⟩ := ih (Nat.le_of_succ_le hs)
      let j₀ : Fin t := ⟨s, hs⟩
      let ψ : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin t → Fin W → Fin m → ℝ) → Fin n → ℝ :=
        fun p ↦ Mwin.mulVec (analysisErrorStep L D K (φ p) p.1.2 (p.2 j₀))
      refine ⟨ψ, ?_, fun ω ↦ ?_⟩
      · have harg : Measurable
            (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin t → Fin W → Fin m → ℝ) ↦
              ((φ p, p.1.2), p.2 j₀)) :=
          (hφ_meas.prodMk (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_pi_apply j₀).comp measurable_snd)
        exact (Matrix.mulVecLin Mwin).continuous_of_finiteDimensional.measurable.comp
          ((measurable_analysisErrorStep L D K).comp harg)
      · rw [cycleInputError_succ]
        have hstep : cycleAnalysisError L D Mwin K εIn0 δMod εObs s ω =
            analysisErrorStep L D K (cycleInputError L D Mwin K εIn0 δMod εObs s ω)
              (δMod ω) (εObs s ω) := by
          cases s <;> simp
        rw [hstep, hφ_eq ω]
  obtain ⟨φ, hφ_meas, hφ_eq⟩ := hfactor t le_rfl
  have heq : cycleInputError L D Mwin K εIn0 δMod εObs t =
      φ ∘ (fun ω ↦ ((εIn0 ω, δMod ω), fun j : Fin t ↦ εObs j.1 ω)) := by
    funext ω; exact hφ_eq ω
  rw [heq]
  exact hind.comp hφ_meas measurable_id

private lemma memLp_finset_sum_fun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  have heq : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by
    funext ω; simp [Finset.sum_apply]
  rw [heq]
  classical
  refine Finset.sum_induction f (fun g ↦ MemLp g 2 μ) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    MemLp.zero hf

/-- For arbitrary dimensions `n, m, W` and cycle `t : ℕ`, when `εIn0` and all past observation
errors `εObs s` (`s < t`) are independent of `δMod · j₀`, the covariance between component `i₀` of
`cycleInputError ... t` and component `j₀` of `δMod` equals
`∑ j, cycleModGain L D Mwin t i₀ j * cov[δMod · j, δMod · j₀; μ]`. -/
theorem cov_cycleInputError_modelDisc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    {εIn0 δMod : Ω → Fin n → ℝ} {εObs : ℕ → Ω → Fin W → Fin m → ℝ}
    (t : ℕ) (i₀ j₀ : Fin n)
    (hεIn0 : ∀ j, MemLp (fun ω ↦ εIn0 ω j) 2 μ)
    (hδMod : ∀ j, MemLp (fun ω ↦ δMod ω j) 2 μ)
    (hεObs : ∀ s < t, ∀ k l, MemLp (fun ω ↦ εObs s ω k l) 2 μ)
    (h12 : ∀ j, IndepFun (fun ω ↦ εIn0 ω j) (fun ω ↦ δMod ω j₀) μ)
    (h32 : ∀ s < t, ∀ k l, IndepFun (fun ω ↦ εObs s ω k l) (fun ω ↦ δMod ω j₀) μ) :
    covariance (fun ω ↦ cycleInputError L D Mwin K εIn0 δMod εObs t ω i₀)
        (fun ω ↦ δMod ω j₀) μ =
      ∑ j : Fin n, cycleModGain L D Mwin t i₀ j *
        covariance (fun ω ↦ δMod ω j) (fun ω ↦ δMod ω j₀) μ := by
  let f1 : Ω → ℝ := fun ω ↦ ∑ j : Fin n, cycleInputGain L Mwin t i₀ j * εIn0 ω j
  let f2 : Ω → ℝ := fun ω ↦ ∑ j : Fin n, cycleModGain L D Mwin t i₀ j * δMod ω j
  let f3 : Ω → ℝ := fun ω ↦ ∑ s : Fin t, ∑ k : Fin W, ∑ l : Fin m,
    ((Mwin * L) ^ (t - 1 - s.1) * Mwin * K k) i₀ l * εObs s.1 ω k l
  have heq : (fun ω ↦ cycleInputError L D Mwin K εIn0 δMod εObs t ω i₀) = (f1 + f2) + f3 := by
    funext ω
    rw [cycleInputError_eq_decomp]
    simp only [f1, f2, f3, Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  have hm1 : MemLp f1 2 μ := memLp_finset_sum_fun Finset.univ _ fun j _ ↦ (hεIn0 j).const_mul _
  have hm2 : MemLp f2 2 μ := memLp_finset_sum_fun Finset.univ _ fun j _ ↦ (hδMod j).const_mul _
  have hm3 : MemLp f3 2 μ := by
    refine memLp_finset_sum_fun Finset.univ _ fun s _ ↦ ?_
    refine memLp_finset_sum_fun Finset.univ _ fun k _ ↦ ?_
    refine memLp_finset_sum_fun Finset.univ _ fun l _ ↦ ?_
    exact (hεObs s.1 s.2 k l).const_mul _
  rw [covariance_add_left (hm1.add hm2) hm3 (hδMod j₀),
    covariance_add_left hm1 hm2 (hδMod j₀)]
  have hcov1 : covariance f1 (fun ω ↦ δMod ω j₀) μ = 0 := by
    rw [covariance_fun_sum_left (fun j ↦ (hεIn0 j).const_mul _) (hδMod j₀)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [covariance_const_mul_left, (h12 j).covariance_eq_zero (hεIn0 j) (hδMod j₀), mul_zero]
  have hcov3 : covariance f3 (fun ω ↦ δMod ω j₀) μ = 0 := by
    rw [covariance_fun_sum_left (fun s ↦ memLp_finset_sum_fun Finset.univ _ fun k _ ↦
      memLp_finset_sum_fun Finset.univ _ fun l _ ↦ (hεObs s.1 s.2 k l).const_mul _) (hδMod j₀)]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [covariance_fun_sum_left (fun k ↦ memLp_finset_sum_fun Finset.univ _ fun l _ ↦
      (hεObs s.1 s.2 k l).const_mul _) (hδMod j₀)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [covariance_fun_sum_left (fun l ↦ (hεObs s.1 s.2 k l).const_mul _) (hδMod j₀)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [covariance_const_mul_left,
      (h32 s.1 s.2 k l).covariance_eq_zero (hεObs s.1 s.2 k l) (hδMod j₀), mul_zero]
  rw [hcov1, hcov3, zero_add, add_zero]
  rw [covariance_fun_sum_left (fun j ↦ (hδMod j).const_mul _) (hδMod j₀)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left]

/-- For arbitrary dimensions `n, m, W` and cycle `t : ℕ`, whenever some propagated discrepancy
covariance entry `∑ j, cycleModGain L D Mwin t i₀ j * cov[δMod · j, δMod · j₀; μ]` is nonzero, the
cycle-`t` model input error `cycleInputError ... t` and model discrepancy `δMod` are not
independent. -/
theorem not_indepFun_cycleInputError_modelDisc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (L D Mwin : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin W → Matrix (Fin n) (Fin m) ℝ)
    {εIn0 δMod : Ω → Fin n → ℝ} {εObs : ℕ → Ω → Fin W → Fin m → ℝ}
    (t : ℕ) (i₀ j₀ : Fin n)
    (hεIn0 : ∀ j, MemLp (fun ω ↦ εIn0 ω j) 2 μ)
    (hδMod : ∀ j, MemLp (fun ω ↦ δMod ω j) 2 μ)
    (hεObs : ∀ s < t, ∀ k l, MemLp (fun ω ↦ εObs s ω k l) 2 μ)
    (h12 : ∀ j, IndepFun (fun ω ↦ εIn0 ω j) (fun ω ↦ δMod ω j₀) μ)
    (h32 : ∀ s < t, ∀ k l, IndepFun (fun ω ↦ εObs s ω k l) (fun ω ↦ δMod ω j₀) μ)
    (hne : ∑ j : Fin n, cycleModGain L D Mwin t i₀ j *
        covariance (fun ω ↦ δMod ω j) (fun ω ↦ δMod ω j₀) μ ≠ 0) :
    ¬ IndepFun (cycleInputError L D Mwin K εIn0 δMod εObs t) δMod μ := by
  intro hind
  have hind_comp : IndepFun (fun ω ↦ cycleInputError L D Mwin K εIn0 δMod εObs t ω i₀)
      (fun ω ↦ δMod ω j₀) μ :=
    hind.comp (measurable_pi_apply i₀) (measurable_pi_apply j₀)
  have hmem_in : MemLp (fun ω ↦ cycleInputError L D Mwin K εIn0 δMod εObs t ω i₀) 2 μ := by
    have heq : (fun ω ↦ cycleInputError L D Mwin K εIn0 δMod εObs t ω i₀) =
        fun ω ↦ (∑ j : Fin n, cycleInputGain L Mwin t i₀ j * εIn0 ω j) +
          (∑ j : Fin n, cycleModGain L D Mwin t i₀ j * δMod ω j) +
          ∑ s : Fin t, ∑ k : Fin W, ∑ l : Fin m,
            ((Mwin * L) ^ (t - 1 - s.1) * Mwin * K k) i₀ l * εObs s.1 ω k l := by
      funext ω
      rw [cycleInputError_eq_decomp]
      simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine ((memLp_finset_sum_fun Finset.univ _ fun j _ ↦ (hεIn0 j).const_mul _).add
      (memLp_finset_sum_fun Finset.univ _ fun j _ ↦ (hδMod j).const_mul _)).add ?_
    refine memLp_finset_sum_fun Finset.univ _ fun s _ ↦ ?_
    refine memLp_finset_sum_fun Finset.univ _ fun k _ ↦ ?_
    refine memLp_finset_sum_fun Finset.univ _ fun l _ ↦ ?_
    exact (hεObs s.1 s.2 k l).const_mul _
  have hzero := hind_comp.covariance_eq_zero hmem_in (hδMod j₀)
  have hcov := cov_cycleInputError_modelDisc L D Mwin K t i₀ j₀ hεIn0 hδMod hεObs h12 h32
  exact hne (hcov.symm.trans hzero)

/-- Scalar cycle-1 covariance identity: for square-integrable `εIn0`, `δMod`, `εObs0` with
`εIn0 ⟂ δMod` and `εObs0 ⟂ δMod`, the covariance between
`m * (l * εIn0 + d * δMod + k * εObs0)` and `δMod` equals `(m * d) * Var[δMod; μ]`. -/
theorem cov_cycleInputError_one_modelDisc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (l d m k : ℝ)
    {εIn0 δMod εObs0 : Ω → ℝ}
    (hεIn0 : MemLp εIn0 2 μ) (hδMod : MemLp δMod 2 μ) (hεObs0 : MemLp εObs0 2 μ)
    (h12 : IndepFun εIn0 δMod μ) (h32 : IndepFun εObs0 δMod μ) :
    covariance (fun ω ↦ m * (l * εIn0 ω + d * δMod ω + k * εObs0 ω)) δMod μ =
      (m * d) * variance δMod μ := by
  have hlin : (fun ω ↦ m * (l * εIn0 ω + d * δMod ω + k * εObs0 ω)) =
      (fun ω ↦ (m * l) * εIn0 ω) + (fun ω ↦ (m * d) * δMod ω) +
        (fun ω ↦ (m * k) * εObs0 ω) := by
    funext ω; simp only [Pi.add_apply]; ring
  rw [hlin]
  have hm1 : MemLp (fun ω ↦ (m * l) * εIn0 ω) 2 μ := hεIn0.const_mul (m * l)
  have hm2 : MemLp (fun ω ↦ (m * d) * δMod ω) 2 μ := hδMod.const_mul (m * d)
  have hm3 : MemLp (fun ω ↦ (m * k) * εObs0 ω) 2 μ := hεObs0.const_mul (m * k)
  rw [covariance_add_left (hm1.add hm2) hm3 hδMod, covariance_add_left hm1 hm2 hδMod,
    covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_left,
    h12.covariance_eq_zero hεIn0 hδMod,
    h32.covariance_eq_zero hεObs0 hδMod,
    covariance_self hδMod.aemeasurable]
  ring

/-- Cycle-1 covariance specialization directly on `cycleInputError` in dimension `1`. -/
theorem cov_cycleInputError_one_modelDisc_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (L D Mwin : Matrix (Fin 1) (Fin 1) ℝ)
    (K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
    {εIn0 δMod : Ω → Fin 1 → ℝ} {εObs : ℕ → Ω → Fin 1 → Fin 1 → ℝ}
    (hεIn0 : MemLp (fun ω ↦ εIn0 ω 0) 2 μ)
    (hδMod : MemLp (fun ω ↦ δMod ω 0) 2 μ)
    (hεObs0 : MemLp (fun ω ↦ εObs 0 ω 0 0) 2 μ)
    (h12 : IndepFun (fun ω ↦ εIn0 ω 0) (fun ω ↦ δMod ω 0) μ)
    (h32 : IndepFun (fun ω ↦ εObs 0 ω 0 0) (fun ω ↦ δMod ω 0) μ) :
    covariance (fun ω ↦ cycleInputError L D Mwin K εIn0 δMod εObs 1 ω 0)
        (fun ω ↦ δMod ω 0) μ =
      (Mwin 0 0 * D 0 0) * variance (fun ω ↦ δMod ω 0) μ := by
  have heq : (fun ω ↦ cycleInputError L D Mwin K εIn0 δMod εObs 1 ω 0) =
      fun ω ↦ Mwin 0 0 * (L 0 0 * εIn0 ω 0 + D 0 0 * δMod ω 0 + K 0 0 0 * εObs 0 ω 0 0) := by
    funext ω
    simp [cycleInputError_succ, analysisErrorStep_def, Matrix.mulVec, dotProduct]
  rw [heq]
  exact cov_cycleInputError_one_modelDisc (L 0 0) (D 0 0) (Mwin 0 0) (K 0 0 0)
    hεIn0 hδMod hεObs0 h12 h32

/-- Scalar cycle-1 non-independence: whenever `m * d ≠ 0` and `0 < Var[δMod; μ]`, the cycle-1
propagated input error `m * (l * εIn0 + d * δMod + k * εObs0)` is not independent of `δMod`. -/
theorem not_indepFun_cycleInputError_one_modelDisc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (l d m k : ℝ) (hmd : m * d ≠ 0)
    {εIn0 δMod εObs0 : Ω → ℝ}
    (hεIn0 : MemLp εIn0 2 μ) (hδMod : MemLp δMod 2 μ) (hεObs0 : MemLp εObs0 2 μ)
    (h12 : IndepFun εIn0 δMod μ) (h32 : IndepFun εObs0 δMod μ)
    (hvar : 0 < variance δMod μ) :
    ¬ IndepFun (fun ω ↦ m * (l * εIn0 ω + d * δMod ω + k * εObs0 ω)) δMod μ := by
  intro hind
  have hmem : MemLp (fun ω ↦ m * (l * εIn0 ω + d * δMod ω + k * εObs0 ω)) 2 μ :=
    (((hεIn0.const_mul l).add (hδMod.const_mul d)).add (hεObs0.const_mul k)).const_mul m
  have hzero : covariance (fun ω ↦ m * (l * εIn0 ω + d * δMod ω + k * εObs0 ω)) δMod μ = 0 :=
    hind.covariance_eq_zero hmem hδMod
  have hcov := cov_cycleInputError_one_modelDisc l d m k hεIn0 hδMod hεObs0 h12 h32
  have hne : (m * d) * variance δMod μ ≠ 0 := mul_ne_zero hmd hvar.ne'
  exact hne (hcov.symm.trans hzero)

/-- Dimension-`1` specialization of cycle-1 non-independence directly on `cycleInputError`. -/
theorem not_indepFun_cycleInputError_one_modelDisc_apply {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (L D Mwin : Matrix (Fin 1) (Fin 1) ℝ)
    (K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (hmd : Mwin 0 0 * D 0 0 ≠ 0)
    {εIn0 δMod : Ω → Fin 1 → ℝ} {εObs : ℕ → Ω → Fin 1 → Fin 1 → ℝ}
    (hεIn0 : MemLp (fun ω ↦ εIn0 ω 0) 2 μ)
    (hδMod : MemLp (fun ω ↦ δMod ω 0) 2 μ)
    (hεObs0 : MemLp (fun ω ↦ εObs 0 ω 0 0) 2 μ)
    (h12 : IndepFun (fun ω ↦ εIn0 ω 0) (fun ω ↦ δMod ω 0) μ)
    (h32 : IndepFun (fun ω ↦ εObs 0 ω 0 0) (fun ω ↦ δMod ω 0) μ)
    (hvar : 0 < variance (fun ω ↦ δMod ω 0) μ) :
    ¬ IndepFun (fun ω ↦ cycleInputError L D Mwin K εIn0 δMod εObs 1 ω 0)
        (fun ω ↦ δMod ω 0) μ := by
  have heq : (fun ω ↦ cycleInputError L D Mwin K εIn0 δMod εObs 1 ω 0) =
      fun ω ↦ Mwin 0 0 * (L 0 0 * εIn0 ω 0 + D 0 0 * δMod ω 0 + K 0 0 0 * εObs 0 ω 0 0) := by
    funext ω
    simp [cycleInputError_succ, analysisErrorStep_def, Matrix.mulVec, dotProduct]
  rw [heq]
  exact not_indepFun_cycleInputError_one_modelDisc (L 0 0) (D 0 0) (Mwin 0 0) (K 0 0 0) hmd
    hεIn0 hδMod hεObs0 h12 h32 hvar

end TemporalErrors

/-! ### 2. Spatial-Wise and Composition-Wise Correlation Properties -/

section Correlation

/-- Special Case 1 of Section 5.2 (`main.tex` line 917): when reanalysis-output errors at two grid
locations `s₁` and `s₂` for composition `p` coincide almost everywhere and have finite second moment
and strictly positive variance, their Pearson correlation equals `1`. -/
theorem pearsonCorr_spatialComponent_eq_one_of_grid_eq {N P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {e : Ω → Fin (N * P) → ℝ} {s₁ s₂ : Fin N} {p : Fin P}
    (hlp : MemLp (fun ω ↦ spatialComponent (e ω) s₁ p) 2 μ)
    (hvar : 0 < variance (fun ω ↦ spatialComponent (e ω) s₁ p) μ)
    (heq : (fun ω ↦ spatialComponent (e ω) s₁ p) =ᵐ[μ] (fun ω ↦ spatialComponent (e ω) s₂ p)) :
    pearsonCorr (fun ω ↦ spatialComponent (e ω) s₁ p)
      (fun ω ↦ spatialComponent (e ω) s₂ p) μ = 1 := by
  rw [pearsonCorr_congr Filter.EventuallyEq.rfl heq.symm]
  exact pearsonCorr_self hlp hvar

/-- Special Case 1 of Section 5.3 (`main.tex` line 935): when reanalysis-output errors at grid
location `s` across two atmospheric compositions `p₁` and `p₂` coincide almost everywhere and have
finite second moment and strictly positive variance, their Pearson correlation equals `1`. -/
theorem pearsonCorr_spatialComponent_eq_one_of_comp_eq {N P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {e : Ω → Fin (N * P) → ℝ} {s : Fin N} {p₁ p₂ : Fin P}
    (hlp : MemLp (fun ω ↦ spatialComponent (e ω) s p₁) 2 μ)
    (hvar : 0 < variance (fun ω ↦ spatialComponent (e ω) s p₁) μ)
    (heq : (fun ω ↦ spatialComponent (e ω) s p₁) =ᵐ[μ] (fun ω ↦ spatialComponent (e ω) s p₂)) :
    pearsonCorr (fun ω ↦ spatialComponent (e ω) s p₁)
      (fun ω ↦ spatialComponent (e ω) s p₂) μ = 1 := by
  rw [pearsonCorr_congr Filter.EventuallyEq.rfl heq.symm]
  exact pearsonCorr_self hlp hvar

/-- For independent square-integrable error random variables `X` and `Y` with strictly positive
variances, the normalizing denominator `√Var[X; μ] * √Var[Y; μ]` is strictly positive and
`ProbabilityTheory.pearsonCorr X Y μ = 0`. -/
theorem pearsonCorr_eq_zero_and_denom_pos_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hvarX : 0 < variance X μ) (hvarY : 0 < variance Y μ)
    (hind : IndepFun X Y μ) :
    0 < Real.sqrt (variance X μ) * Real.sqrt (variance Y μ) ∧ pearsonCorr X Y μ = 0 :=
  ⟨mul_pos (Real.sqrt_pos.mpr hvarX) (Real.sqrt_pos.mpr hvarY), hind.pearsonCorr_eq_zero hX hY⟩

/-- Under a jointly Gaussian law with strictly positive component variances, mutual independence of
a finite family of real-valued error variables is equivalent to vanishing pairwise Pearson
correlations. -/
theorem iIndepFun_iff_pearsonCorr_eq_zero_of_hasGaussianLaw {ι : Type*} [Finite ι] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) μ)
    (hvar : ∀ i, 0 < variance (X i) μ) :
    iIndepFun X μ ↔ ∀ i j : ι, i ≠ j → pearsonCorr (X i) (X j) μ = 0 := by
  have hlp : ∀ i, MemLp (X i) 2 μ := fun i ↦ (hX.eval i).memLp_two
  refine ⟨fun hind i j hij ↦ (hind.indepFun hij).pearsonCorr_eq_zero (hlp i) (hlp j),
    fun hcorr ↦ hX.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_⟩
  have hden : Real.sqrt (variance (X i) μ) * Real.sqrt (variance (X j) μ) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr (hvar i)) (Real.sqrt_pos.mpr (hvar j))).ne'
  have hc := hcorr i j hij
  rw [pearsonCorr_def, div_eq_zero_iff] at hc
  exact hc.resolve_right hden

/-- Special Case 2 of Section 5.2 (`main.tex` line 918) under the standing Gaussian error
assumption (`main.tex` line 360): for jointly Gaussian reanalysis-output errors `e : Ω → ℝ^{N · P}`
with strictly positive component variances, grid-wise mutual independence across `s : Fin N` is
equivalent to vanishing Pearson correlations across distinct grid locations. -/
theorem iIndepFun_spatialComponent_iff_pearsonCorr_eq_zero {N P : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {e : Ω → Fin (N * P) → ℝ}
    (he : HasGaussianLaw e μ)
    (hvar : ∀ (s : Fin N) (p : Fin P), 0 < variance (fun ω ↦ spatialComponent (e ω) s p) μ) :
    iIndepFun (fun (s : Fin N) (ω : Ω) ↦ spatialComponent (e ω) s) μ ↔
      ∀ s₁ s₂ : Fin N, s₁ ≠ s₂ → ∀ p₁ p₂ : Fin P,
        pearsonCorr (fun ω ↦ spatialComponent (e ω) s₁ p₁)
          (fun ω ↦ spatialComponent (e ω) s₂ p₂) μ = 0 := by
  have hlp : ∀ (s : Fin N) (p : Fin P), MemLp (fun ω ↦ spatialComponent (e ω) s p) 2 μ := by
    intro s p
    simpa only [spatialComponent_apply] using (he.eval (finProdFinEquiv (s, p))).memLp_two
  refine ⟨fun hind s₁ s₂ hs p₁ p₂ ↦ ?_, fun hcorr ↦ ?_⟩
  · have hind_sp : IndepFun (fun ω ↦ spatialComponent (e ω) s₁ p₁)
        (fun ω ↦ spatialComponent (e ω) s₂ p₂) μ :=
      (hind.indepFun hs).comp (measurable_pi_apply p₁) (measurable_pi_apply p₂)
    exact hind_sp.pearsonCorr_eq_zero (hlp s₁ p₁) (hlp s₂ p₂)
  · let ψ : (Fin (N * P) → ℝ) →ₗ[ℝ] (Fin N → Fin P → ℝ) :=
      { toFun := fun x s p ↦ spatialComponent x s p
        map_add' := fun _ _ ↦ by funext s p; simp
        map_smul' := fun _ _ ↦ by funext s p; simp }
    have hG_sp : HasGaussianLaw (fun ω (s : Fin N) (p : Fin P) ↦ spatialComponent (e ω) s p) μ :=
      he.map_fun ψ.toContinuousLinearMap
    refine hG_sp.iIndepFun_of_covariance_eval fun s₁ s₂ hs p₁ p₂ ↦ ?_
    have hden : Real.sqrt (variance (fun ω ↦ spatialComponent (e ω) s₁ p₁) μ) *
        Real.sqrt (variance (fun ω ↦ spatialComponent (e ω) s₂ p₂) μ) ≠ 0 :=
      (mul_pos (Real.sqrt_pos.mpr (hvar s₁ p₁)) (Real.sqrt_pos.mpr (hvar s₂ p₂))).ne'
    have hc := hcorr s₁ s₂ hs p₁ p₂
    rw [pearsonCorr_def, div_eq_zero_iff] at hc
    exact hc.resolve_right hden

/-- Under a finite measure, whenever `X` and `Y` are square-integrable with nonnegative covariance
`0 ≤ cov[X, Y; μ]`, their Pearson correlation `pearsonCorr X Y μ` lies in `[0, 1]`. -/
theorem pearsonCorr_mem_Icc_zero_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hcov : 0 ≤ covariance X Y μ) :
    pearsonCorr X Y μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, (pearsonCorr_mem_Icc hX hY).2⟩
  rw [pearsonCorr_def]
  exact div_nonneg hcov (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Genuine 2-grid Gaussian 4D-Var counterexample for Sections 5.2–5.3 (`main.tex` lines 920 and
936): on `Ω = Fin 4 → ℝ` equipped with the product of four standard Gaussian measures
`gaussianReal 0 1`, unit positive-definite covariances `B = I₂` and `R₀ = I₂`, spatial smoothing
operator `H₀ = (1/2) 1_{2×2}` with entries in `(0, 1)`, independent Gaussian background and
observation errors `εIn` and `εObs`, and zero model discrepancy, the resulting 4D-Var analysis
error `eA ω = analysisState B⁻¹ (k ↦ (R k)⁻¹) A (εIn ω) (εObs ω)` is jointly Gaussian with strictly
positive component variances `3/4` and negative cross-component Pearson correlation
`-1/3 ∉ [0, 1]`. -/
theorem exists_gaussian_fourDVar_error_pearsonCorr_neg :
    let μ : Measure (Fin 4 → ℝ) := Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 1)
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (R : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (εIn : (Fin 4 → ℝ) → Fin 2 → ℝ)
      (εObs : (Fin 4 → ℝ) → Fin 1 → Fin 2 → ℝ),
      B.PosDef ∧ (∀ k, (R k).PosDef) ∧
        (∀ i j, A 0 i j ∈ Set.Ioo (0 : ℝ) 1) ∧
        HasGaussianLaw εIn μ ∧ HasGaussianLaw εObs μ ∧ IndepFun εIn εObs μ ∧
        let eA : (Fin 4 → ℝ) → Fin 2 → ℝ :=
          fun ω ↦ analysisState B⁻¹ (fun k ↦ (R k)⁻¹) A (εIn ω) (εObs ω)
        HasGaussianLaw eA μ ∧
          MemLp (fun ω ↦ eA ω 0) 2 μ ∧ MemLp (fun ω ↦ eA ω 1) 2 μ ∧
          0 < variance (fun ω ↦ eA ω 0) μ ∧ 0 < variance (fun ω ↦ eA ω 1) μ ∧
          pearsonCorr (fun ω ↦ eA ω 0) (fun ω ↦ eA ω 1) μ = -1 / 3 ∧
          pearsonCorr (fun ω ↦ eA ω 0) (fun ω ↦ eA ω 1) μ ∉ Set.Icc (0 : ℝ) 1 := by
  intro μ
  let P : Fin 4 → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hμ_inf : μ = Measure.infinitePi P := (Measure.infinitePi_eq_pi P).symm
  have hiind : iIndepFun (fun (q : Fin 4) (ω : Fin 4 → ℝ) ↦ ω q) μ := by
    rw [hμ_inf]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi P
  have hcoord_map : ∀ q : Fin 4, μ.map (fun ω : Fin 4 → ℝ ↦ ω q) = gaussianReal 0 1 := by
    intro q
    rw [hμ_inf]
    exact Measure.infinitePi_map_eval P q
  have hcoord_gauss : ∀ q : Fin 4, HasGaussianLaw (fun ω : Fin 4 → ℝ ↦ ω q) μ := by
    intro q
    have : IsGaussian (μ.map (fun ω : Fin 4 → ℝ ↦ ω q)) := by
      rw [hcoord_map q]
      infer_instance
    exact IsGaussian.hasGaussianLaw (measurable_pi_apply q).aemeasurable
  have hω_gauss : HasGaussianLaw (fun ω : Fin 4 → ℝ ↦ ω) μ :=
    hiind.hasGaussianLaw hcoord_gauss
  have hcoord_lp : ∀ q : Fin 4, MemLp (fun ω : Fin 4 → ℝ ↦ ω q) 2 μ :=
    fun q ↦ (hcoord_gauss q).memLp_two
  have hcoord_var : ∀ q : Fin 4, variance (fun ω : Fin 4 → ℝ ↦ ω q) μ = 1 := by
    intro q
    have hv := variance_map aemeasurable_id (measurable_pi_apply q).aemeasurable (μ := μ)
    rw [hcoord_map q, variance_id_gaussianReal, NNReal.coe_one] at hv
    exact hv.symm
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ H₀
  let εIn : (Fin 4 → ℝ) → Fin 2 → ℝ := fun ω i ↦ if i = 0 then ω 0 else ω 1
  let εObs : (Fin 4 → ℝ) → Fin 1 → Fin 2 → ℝ := fun ω _ i ↦ if i = 0 then ω 2 else ω 3
  let φIn : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := εIn
      map_add' := fun u v ↦ by funext i; by_cases hi : i = 0 <;> simp [εIn, hi]
      map_smul' := fun c u ↦ by funext i; by_cases hi : i = 0 <;> simp [εIn, hi] }
  let φObs : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 1 → Fin 2 → ℝ) :=
    { toFun := εObs
      map_add' := fun u v ↦ by funext _ i; by_cases hi : i = 0 <;> simp [εObs, hi]
      map_smul' := fun c u ↦ by funext _ i; by_cases hi : i = 0 <;> simp [εObs, hi] }
  have hG_in : HasGaussianLaw εIn μ := hω_gauss.map_fun φIn.toContinuousLinearMap
  have hG_obs : HasGaussianLaw εObs μ := hω_gauss.map_fun φObs.toContinuousLinearMap
  have hind_in_obs : IndepFun εIn εObs μ := by
    rw [hμ_inf]
    let S₁ : Set (Fin 4) := {q | q = 0 ∨ q = 1}
    let S₂ : Set (Fin 4) := {q | q = 2 ∨ q = 3}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      intro q h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with h | h <;> revert h <;> decide
    have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi P hdisj
    let ψ₁ : (S₁ → ℝ) → Fin 2 → ℝ :=
      fun u i ↦ if i = 0 then u ⟨0, Or.inl rfl⟩ else u ⟨1, Or.inr rfl⟩
    let ψ₂ : (S₂ → ℝ) → Fin 1 → Fin 2 → ℝ :=
      fun u _ i ↦ if i = 0 then u ⟨2, Or.inl rfl⟩ else u ⟨3, Or.inr rfl⟩
    have hψ₁ : Measurable ψ₁ := by
      refine Measurable.of_eval fun i ↦ ?_
      by_cases hi : i = 0 <;> simp only [ψ₁, hi, ↓reduceIte] <;> exact measurable_pi_apply _
    have hψ₂ : Measurable ψ₂ := by
      refine Measurable.of_eval fun k ↦ Measurable.of_eval fun i ↦ ?_
      by_cases hi : i = 0 <;> simp only [ψ₂, hi, ↓reduceIte] <;> exact measurable_pi_apply _
    exact hdom.comp hψ₁ hψ₂
  let eA : (Fin 4 → ℝ) → Fin 2 → ℝ :=
    fun ω ↦ analysisState B⁻¹ (fun k ↦ (R k)⁻¹) A (εIn ω) (εObs ω)
  let c₀ : Fin 4 → ℝ := ![3 / 4, -1 / 4, 1 / 4, 1 / 4]
  let c₁ : Fin 4 → ℝ := ![-1 / 4, 3 / 4, 1 / 4, 1 / 4]
  let v : (Fin 4 → ℝ) → Fin 2 → ℝ :=
    fun ω i ↦ if i = 0 then ∑ q : Fin 4, c₀ q * ω q else ∑ q : Fin 4, c₁ q * ω q
  have hB : B.PosDef := Matrix.PosDef.one
  have hR : ∀ k, (R k).PosDef := fun _ ↦ Matrix.PosDef.one
  have heA_eq : eA = v := by
    funext ω
    let Q := hessian B⁻¹ (fun k ↦ (R k)⁻¹) A
    have hQ₁ : Q.mulVec (eA ω) = normalRhs B⁻¹ (fun k ↦ (R k)⁻¹) A (εIn ω) (εObs ω) :=
      hessian_mulVec_analysisState hB.inv (fun k ↦ (hR k).inv.posSemidef) A (εIn ω) (εObs ω)
    have hQ₂ : Q.mulVec (v ω) = normalRhs B⁻¹ (fun k ↦ (R k)⁻¹) A (εIn ω) (εObs ω) := by
      funext i
      fin_cases i <;>
        simp [Q, hessian_def, normalRhs_def, B, R, A, H₀, v, c₀, c₁, εIn, εObs, inv_one,
          Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
        ring
    have hQeq : Q.mulVec (eA ω) = Q.mulVec (v ω) := hQ₁.trans hQ₂.symm
    have hdetQ : IsUnit Q.det := isUnit_det_hessian hB.inv (fun k ↦ (hR k).inv.posSemidef) A
    have hinv := congrArg Q⁻¹.mulVec hQeq
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetQ, Matrix.one_mulVec] using hinv
  let φv : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := v
      map_add' := fun x y ↦ by
        funext i
        by_cases hi : i = 0 <;> simp [v, hi, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        funext i
        by_cases hi : i = 0 <;>
          simp [v, hi, Finset.mul_sum, mul_left_comm] }
  have hG_eA : HasGaussianLaw eA μ := by
    rw [heA_eq]
    exact hω_gauss.map_fun φv.toContinuousLinearMap
  have hcov_lin : ∀ a b : Fin 4 → ℝ,
      covariance (fun ω : Fin 4 → ℝ ↦ ∑ q : Fin 4, a q * ω q)
        (fun ω : Fin 4 → ℝ ↦ ∑ q : Fin 4, b q * ω q) μ =
        ∑ q : Fin 4, a q * b q := by
    intro a b
    rw [covariance_fun_sum_fun_sum (fun q ↦ (hcoord_lp q).const_mul (a q))
      (fun q ↦ (hcoord_lp q).const_mul (b q))]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_eq_single q₁]
    · rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_self (measurable_pi_apply q₁).aemeasurable, hcoord_var q₁, mul_one]
    · intro q₂ _ hne
      rw [covariance_const_mul_left, covariance_const_mul_right,
        (hiind.indepFun hne.symm).covariance_eq_zero (hcoord_lp q₁) (hcoord_lp q₂),
        mul_zero, mul_zero]
    · intro hq; exact absurd (Finset.mem_univ q₁) hq
  have heA0 : (fun ω ↦ eA ω 0) = fun ω ↦ ∑ q : Fin 4, c₀ q * ω q := by
    funext ω; simp [heA_eq, v]
  have heA1 : (fun ω ↦ eA ω 1) = fun ω ↦ ∑ q : Fin 4, c₁ q * ω q := by
    funext ω; simp [heA_eq, v]
  have hlp0 : MemLp (fun ω ↦ eA ω 0) 2 μ := (hG_eA.eval 0).memLp_two
  have hlp1 : MemLp (fun ω ↦ eA ω 1) 2 μ := (hG_eA.eval 1).memLp_two
  have hvar0 : variance (fun ω ↦ eA ω 0) μ = 3 / 4 := by
    rw [← covariance_self hlp0.aemeasurable, heA0, hcov_lin c₀ c₀]
    norm_num [Fin.sum_univ_four, c₀]
  have hvar1 : variance (fun ω ↦ eA ω 1) μ = 3 / 4 := by
    rw [← covariance_self hlp1.aemeasurable, heA1, hcov_lin c₁ c₁]
    norm_num [Fin.sum_univ_four, c₁]
  have hcov01 : covariance (fun ω ↦ eA ω 0) (fun ω ↦ eA ω 1) μ = -1 / 4 := by
    rw [heA0, heA1, hcov_lin c₀ c₁]
    norm_num [Fin.sum_univ_four, c₀, c₁]
  have hcorr : pearsonCorr (fun ω ↦ eA ω 0) (fun ω ↦ eA ω 1) μ = -1 / 3 := by
    rw [pearsonCorr_def, hcov01, hvar0, hvar1,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  refine ⟨B, R, A, εIn, εObs, hB, hR, fun _ _ ↦ by norm_num [A, H₀, Set.mem_Ioo],
    hG_in, hG_obs, hind_in_obs, hG_eA, hlp0, hlp1,
    by linarith, by linarith, hcorr, ?_⟩
  rw [hcorr]
  norm_num [Set.mem_Icc]

private lemma integral_fairBoolProd (g : Bool × Bool → ℝ) :
    ∫ p, g p ∂(fairBoolMeasure.prod fairBoolMeasure) =
      (g (false, false) + g (false, true) + g (true, false) + g (true, true)) / 4 := by
  have hint : Integrable g (fairBoolMeasure.prod fairBoolMeasure) :=
    Integrable.of_finite
  rw [integral_prod g hint]
  simp only [integral_fairBoolMeasure]
  ring

/-- Non-Gaussian sharpness witness for `iIndepFun_iff_pearsonCorr_eq_zero_of_hasGaussianLaw`: on
`(Bool × Bool, fairBoolMeasure.prod fairBoolMeasure)`, there exist square-integrable non-Gaussian
random variables `U, V` with strictly positive variances whose Pearson correlation vanishes
(`pearsonCorr U V μ = 0`) even though `U` and `V` are statistically dependent
(`¬ IndepFun U V μ`). -/
theorem exists_pearsonCorr_eq_zero_and_not_indepFun :
    let μ := fairBoolMeasure.prod fairBoolMeasure
    ∃ (U V : Bool × Bool → ℝ),
      MemLp U 2 μ ∧ MemLp V 2 μ ∧
        0 < variance U μ ∧ 0 < variance V μ ∧
        pearsonCorr U V μ = 0 ∧ ¬ IndepFun U V μ := by
  intro μ
  let U : Bool × Bool → ℝ := fun p ↦ rademacherBool p.1 + rademacherBool p.2
  let V : Bool × Bool → ℝ := fun p ↦ rademacherBool p.1 * rademacherBool p.2
  have hU_meas : Measurable U := Measurable.of_discrete
  have hV_meas : Measurable V := Measurable.of_discrete
  have hU_lp : MemLp U 2 μ := MemLp.of_discrete
  have hV_lp : MemLp V 2 μ := MemLp.of_discrete
  have hintU : ∫ p, U p ∂μ = 0 := by
    rw [integral_fairBoolProd]
    norm_num [U, rademacherBool_false, rademacherBool_true]
  have hintV : ∫ p, V p ∂μ = 0 := by
    rw [integral_fairBoolProd]
    norm_num [V, rademacherBool_false, rademacherBool_true]
  have hvarU : variance U μ = 2 := by
    rw [variance_eq_integral hU_meas.aemeasurable, hintU, integral_fairBoolProd]
    norm_num [U, rademacherBool_false, rademacherBool_true]
  have hvarV : variance V μ = 1 := by
    rw [variance_eq_integral hV_meas.aemeasurable, hintV, integral_fairBoolProd]
    norm_num [V, rademacherBool_false, rademacherBool_true]
  have hcov : covariance U V μ = 0 := by
    rw [covariance, hintU, hintV, integral_fairBoolProd]
    norm_num [U, V, rademacherBool_false, rademacherBool_true]
  have hcorr : pearsonCorr U V μ = 0 := by
    rw [pearsonCorr_def, hcov, zero_div]
  refine ⟨U, V, hU_lp, hV_lp, by linarith, by linarith, hcorr, ?_⟩
  intro hind
  let φ : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - 1
  have hφ : Measurable φ := by
    unfold φ
    fun_prop
  have hcomp : φ ∘ U = V := by
    funext ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;>
      norm_num [Function.comp, φ, U, V, rademacherBool_false, rademacherBool_true]
  have hindV : IndepFun V V μ := by
    simpa only [hcomp, Function.id_comp] using hind.comp hφ measurable_id
  have hzero : variance V μ = 0 := by
    rw [← covariance_self hV_meas.aemeasurable]
    exact hindV.covariance_eq_zero hV_lp hV_lp
  linarith

end Correlation

/-! ### 3. Role of Error Covariance Matrices `B` and `R` in `J` and Joint Witness -/

section CovarianceMatrices

variable {n m W : ℕ}

/-- Because the Hessian $Q$ and background precision $B^{-1}$ are nonsingular, the background gain
$L = Q^{-1} B^{-1}$ is injective, so distinct background states always yield distinct 4D-Var
analysis states. -/
theorem analysisState_injective_background {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (y : Fin W → Fin m → ℝ) :
    Function.Injective (fun xB : Fin n → ℝ ↦ analysisState Binv Rinv A xB y) := by
  intro xB₁ xB₂ heq
  have hQ : (hessian Binv Rinv A).mulVec (analysisState Binv Rinv A xB₁ y) =
      (hessian Binv Rinv A).mulVec (analysisState Binv Rinv A xB₂ y) :=
    congrArg (hessian Binv Rinv A).mulVec heq
  rw [hessian_mulVec_analysisState hB hR, hessian_mulVec_analysisState hB hR,
    normalRhs_def, normalRhs_def] at hQ
  have hBx : Binv.mulVec xB₁ = Binv.mulVec xB₂ := add_right_cancel hQ
  have hdetB : IsUnit Binv.det := hB.det_pos.ne'.isUnit
  have hinv := congrArg Binv⁻¹.mulVec hBx
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mulVec] using hinv

/-- Covariance-matrix form of background-state injectivity: for positive definite covariance
matrices $B$ and $R_k$, weighting by $B^{-1}$ and $R_k^{-1}$ cannot collapse distinct background
states. -/
theorem analysisState_injective_background_cov {B : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : B.PosDef) (hR : ∀ k, (R k).PosDef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (y : Fin W → Fin m → ℝ) :
    Function.Injective (fun xB : Fin n → ℝ ↦
      analysisState B⁻¹ (fun k ↦ (R k)⁻¹) A xB y) :=
  analysisState_injective_background hB.inv (fun k ↦ (hR k).inv.posSemidef) A y

/-- If a random background state $X^B : \Omega \to \mathbb{R}^n$ is not $\mu$-almost-everywhere
constant, then for any fixed observations $y$, positive definite $B^{-1}$, and positive semidefinite
$R_k^{-1}$, the resulting 4D-Var analysis state is also not $\mu$-almost-everywhere constant. -/
theorem not_ae_const_analysisState_of_background {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Binv : Matrix (Fin n) (Fin n) ℝ} {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ k, (Rinv k).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (y : Fin W → Fin m → ℝ)
    {XB : Ω → Fin n → ℝ} (hXB : ∀ c : Fin n → ℝ, ¬ ∀ᵐ ω ∂μ, XB ω = c) :
    ∀ c : Fin n → ℝ, ¬ ∀ᵐ ω ∂μ, analysisState Binv Rinv A (XB ω) y = c := by
  intro c hconst
  by_cases hex : ∃ ω₀ : Ω, analysisState Binv Rinv A (XB ω₀) y = c
  · obtain ⟨ω₀, hω₀⟩ := hex
    apply hXB (XB ω₀)
    refine hconst.mono fun ω hω ↦ ?_
    exact analysisState_injective_background hB hR A y (hω.trans hω₀.symm)
  · apply hXB 0
    refine hconst.mono fun ω hω ↦ ?_
    exact absurd ⟨ω, hω⟩ hex

/-- Whenever $B^{-1}$ and $R_k^{-1}$ are positive definite and $A_k \neq 0$, the observation gain
matrix $K_k = Q^{-1} A_k^\top R_k^{-1}$ is nonzero. -/
theorem obsGain_ne_zero_of_posDef {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ j, (Rinv j).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) {k : Fin W}
    (hRk : (Rinv k).PosDef) (hAk : A k ≠ 0) :
    obsGain Binv Rinv A k ≠ 0 := by
  intro hzero
  have hQ : hessian Binv Rinv A * obsGain Binv Rinv A k = 0 := by
    rw [hzero, Matrix.mul_zero]
  rw [obsGain_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_hessian hB hR A), Matrix.one_mul] at hQ
  have hdetR : IsUnit (Rinv k).det := hRk.det_pos.ne'.isUnit
  have hAT : (A k)ᵀ = 0 := by
    have := congrArg (· * (Rinv k)⁻¹) hQ
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetR, Matrix.mul_one,
      Matrix.zero_mul] using this
  apply hAk
  rw [← Matrix.transpose_transpose (A k), hAT, Matrix.transpose_zero]

/-- Whenever $B^{-1}$ and $R_k^{-1}$ are positive definite and $A_k \neq 0$, there exist observation
perturbations at step $k$ that strictly alter the 4D-Var analysis output. -/
theorem exists_analysisState_ne_of_obsPerturb {Binv : Matrix (Fin n) (Fin n) ℝ}
    {Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : Binv.PosDef) (hR : ∀ j, (Rinv j).PosSemidef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) {k : Fin W}
    (hRk : (Rinv k).PosDef) (hAk : A k ≠ 0)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    ∃ y' : Fin W → Fin m → ℝ,
      analysisState Binv Rinv A xB y' ≠ analysisState Binv Rinv A xB y := by
  have hK := obsGain_ne_zero_of_posDef hB hR A hRk hAk
  have hex : ∃ i j, obsGain Binv Rinv A k i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hK (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hKij⟩ := hex
  classical
  let δ : Fin m → ℝ := fun j ↦ if j = j₀ then 1 else 0
  let y' : Fin W → Fin m → ℝ := fun r ↦ if r = k then y r + δ else y r
  refine ⟨y', fun heq ↦ hKij ?_⟩
  have hdiff : analysisState Binv Rinv A xB y' - analysisState Binv Rinv A xB y =
      (obsGain Binv Rinv A k).mulVec δ := by
    rw [analysisState_def, analysisState_def]
    have hsum : (∑ r : Fin W, (obsGain Binv Rinv A r).mulVec (y' r)) -
        (∑ r : Fin W, (obsGain Binv Rinv A r).mulVec (y r)) =
        (obsGain Binv Rinv A k).mulVec δ := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_eq_single k
          (fun r _ hrk ↦ by simp [y', hrk])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [y', Matrix.mulVec_add]
    calc (backgroundGain Binv Rinv A).mulVec xB +
            ∑ r : Fin W, (obsGain Binv Rinv A r).mulVec (y' r) -
            ((backgroundGain Binv Rinv A).mulVec xB +
              ∑ r : Fin W, (obsGain Binv Rinv A r).mulVec (y r))
        = (∑ r : Fin W, (obsGain Binv Rinv A r).mulVec (y' r)) -
            (∑ r : Fin W, (obsGain Binv Rinv A r).mulVec (y r)) := by abel
      _ = (obsGain Binv Rinv A k).mulVec δ := hsum
  rw [heq, sub_self] at hdiff
  have h0 := congrFun hdiff i₀
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, δ, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  exact h0.symm

/-- Covariance-matrix form of observation sensitivity: for positive definite covariance matrices $B$
and $R_j$ and $A_k \neq 0$, multiplying by $B^{-1}$ and $R_j^{-1}$ in $J$ cannot eliminate
observation perturbations. -/
theorem exists_analysisState_ne_of_obsPerturb_cov {B : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin W → Matrix (Fin m) (Fin m) ℝ}
    (hB : B.PosDef) (hR : ∀ j, (R j).PosDef)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) {k : Fin W} (hAk : A k ≠ 0)
    (xB : Fin n → ℝ) (y : Fin W → Fin m → ℝ) :
    ∃ y' : Fin W → Fin m → ℝ,
      analysisState B⁻¹ (fun j ↦ (R j)⁻¹) A xB y' ≠
        analysisState B⁻¹ (fun j ↦ (R j)⁻¹) A xB y :=
  exists_analysisState_ne_of_obsPerturb hB.inv (fun j ↦ (hR j).inv.posSemidef) A (hR k).inv hAk xB y

end CovarianceMatrices

/-! ### 4. Joint Non-Vacuity Witness on a 2-State 4D-Var Error Process -/

section ErrorWitness

private abbrev ErrIdx : Type := (Fin 2 ⊕ Fin 2) ⊕ (ℕ × Fin 2 × Fin 2)

/-- Concrete 2-state, 2-step 4D-Var stochastic error witness on a probability space verifying joint
satisfiability of positive definite covariances, cycle-0 pairwise independence, all-cycle
independence of propagated input error and model discrepancy from fresh observation errors, and
cycle-1 non-independence between propagated input error and persistent model discrepancy. -/
theorem exists_twoState_errorPropagation_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Binv : Matrix (Fin 2) (Fin 2) ℝ) (Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (D Mwin : Matrix (Fin 2) (Fin 2) ℝ)
      (εIn0 δMod : Ω → Fin 2 → ℝ) (εObs : ℕ → Ω → Fin 2 → Fin 2 → ℝ),
      let L := backgroundGain Binv Rinv A
      let K := obsGain Binv Rinv A
      Binv.PosDef ∧ (∀ k, (Rinv k).PosDef) ∧
        (IndepFun (cycleInputError L D Mwin K εIn0 δMod εObs 0) δMod μ ∧
          IndepFun (cycleInputError L D Mwin K εIn0 δMod εObs 0) (εObs 0) μ ∧
          IndepFun δMod (εObs 0) μ) ∧
        (∀ t : ℕ, IndepFun (cycleInputError L D Mwin K εIn0 δMod εObs t) (εObs t) μ ∧
          IndepFun δMod (εObs t) μ) ∧
        ¬ IndepFun (cycleInputError L D Mwin K εIn0 δMod εObs 1) δMod μ := by
  let P : ErrIdx → Measure Bool := fun _ ↦ fairBoolMeasure
  let μ : Measure (ErrIdx → Bool) := Measure.infinitePi P
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else (1 / 4 : ℝ)
  let L := backgroundGain Binv Rinv A
  let K := obsGain Binv Rinv A
  let D : Matrix (Fin 2) (Fin 2) ℝ := K 0
  let Mwin : Matrix (Fin 2) (Fin 2) ℝ := 1
  let εIn0 : (ErrIdx → Bool) → Fin 2 → ℝ := fun ω i ↦ rademacherBool (ω (Sum.inl (Sum.inl i)))
  let δMod : (ErrIdx → Bool) → Fin 2 → ℝ := fun ω i ↦ rademacherBool (ω (Sum.inl (Sum.inr i)))
  let εObs : ℕ → (ErrIdx → Bool) → Fin 2 → Fin 2 → ℝ :=
    fun t ω k l ↦ rademacherBool (ω (Sum.inr (t, k, l)))
  have hrad_meas : Measurable rademacherBool := Measurable.of_discrete
  have hcoord_lp : ∀ q : ErrIdx, MemLp (fun ω : ErrIdx → Bool ↦ rademacherBool (ω q)) 2 μ :=
    fun q ↦ memLp_rademacherBool.comp_measurePreserving
      (measurePreserving_eval_infinitePi (μ := P) q)
  have hcoord_var : ∀ q : ErrIdx, variance (fun ω : ErrIdx → Bool ↦ rademacherBool (ω q)) μ = 1 :=
    fun q ↦ by
      have hmap : μ.map (fun ω : ErrIdx → Bool ↦ ω q) = fairBoolMeasure :=
        (measurePreserving_eval_infinitePi (μ := P) q).map_eq
      have hv := variance_map hrad_meas.aemeasurable (measurable_pi_apply q).aemeasurable
        (μ := μ)
      rw [hmap, variance_rademacherBool] at hv
      exact hv.symm
  have hiind : iIndepFun (fun (q : ErrIdx) (ω : ErrIdx → Bool) ↦ ω q) μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi P
  have hcoord_indep : ∀ {q₁ q₂ : ErrIdx}, q₁ ≠ q₂ →
      IndepFun (fun ω : ErrIdx → Bool ↦ rademacherBool (ω q₁))
        (fun ω : ErrIdx → Bool ↦ rademacherBool (ω q₂)) μ :=
    fun hne ↦ (hiind.indepFun hne).comp hrad_meas hrad_meas
  have h12_block : IndepFun εIn0 δMod μ := by
    let S₁ : Set ErrIdx := {q | ∃ i, q = Sum.inl (Sum.inl i)}
    let S₂ : Set ErrIdx := {q | ∃ i, q = Sum.inl (Sum.inr i)}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      cases hj
    have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi P hdisj
    let φ₁ : (S₁ → Bool) → Fin 2 → ℝ :=
      fun u i ↦ rademacherBool (u ⟨Sum.inl (Sum.inl i), ⟨i, rfl⟩⟩)
    let φ₂ : (S₂ → Bool) → Fin 2 → ℝ :=
      fun u i ↦ rademacherBool (u ⟨Sum.inl (Sum.inr i), ⟨i, rfl⟩⟩)
    have hφ₁ : Measurable φ₁ :=
      Measurable.of_eval fun i ↦ hrad_meas.comp (measurable_pi_apply _)
    have hφ₂ : Measurable φ₂ :=
      Measurable.of_eval fun i ↦ hrad_meas.comp (measurable_pi_apply _)
    exact hdom.comp hφ₁ hφ₂
  have hhist : ∀ t : ℕ,
      IndepFun (fun ω ↦ ((εIn0 ω, δMod ω), fun j : Fin t ↦ εObs j.1 ω)) (εObs t) μ := by
    intro t
    let S : Set ErrIdx := {q | ∀ k l, q ≠ Sum.inr (t, k, l)}
    let T : Set ErrIdx := {q | ∃ k l, q = Sum.inr (t, k, l)}
    have hdisj : Disjoint S T := by
      rw [Set.disjoint_left]
      rintro _ hS ⟨k, l, rfl⟩
      exact hS k l rfl
    have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi P hdisj
    have hinl₁ : ∀ i : Fin 2, Sum.inl (Sum.inl i) ∈ S := fun _ _ _ h ↦ by cases h
    have hinl₂ : ∀ i : Fin 2, Sum.inl (Sum.inr i) ∈ S := fun _ _ _ h ↦ by cases h
    have hinr : ∀ (j : Fin t) (k l : Fin 2), Sum.inr (j.1, k, l) ∈ S := by
      intro j k l k' l' h
      have hjt : j.1 = t := by injection h with h'; injection h'
      exact j.2.ne hjt
    let ψS : (S → Bool) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin t → Fin 2 → Fin 2 → ℝ) :=
      fun u ↦
        (((fun i ↦ rademacherBool (u ⟨Sum.inl (Sum.inl i), hinl₁ i⟩)),
          (fun i ↦ rademacherBool (u ⟨Sum.inl (Sum.inr i), hinl₂ i⟩))),
         fun j k l ↦ rademacherBool (u ⟨Sum.inr (j.1, k, l), hinr j k l⟩))
    let ψT : (T → Bool) → Fin 2 → Fin 2 → ℝ :=
      fun u k l ↦ rademacherBool (u ⟨Sum.inr (t, k, l), ⟨k, l, rfl⟩⟩)
    have hψS : Measurable ψS := by
      refine ((Measurable.of_eval fun i ↦ hrad_meas.comp (measurable_pi_apply _)).prodMk
        (Measurable.of_eval fun i ↦ hrad_meas.comp (measurable_pi_apply _))).prodMk ?_
      exact Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦
        Measurable.of_eval fun l ↦ hrad_meas.comp (measurable_pi_apply _)
    have hψT : Measurable ψT :=
      Measurable.of_eval fun k ↦ Measurable.of_eval fun l ↦
        hrad_meas.comp (measurable_pi_apply _)
    exact hdom.comp hψS hψT
  have h12_3 : IndepFun (fun ω ↦ (εIn0 ω, δMod ω)) (εObs 0) μ :=
    (hhist 0).comp measurable_fst measurable_id
  have hA0_ne : A 0 ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 0) 0
    simp [A] at hval
  have hK0_ne : K 0 ≠ 0 :=
    obsGain_ne_zero_of_posDef Matrix.PosDef.one (fun _ ↦ Matrix.PosDef.one.posSemidef)
      A Matrix.PosDef.one hA0_ne
  have hex_ij : ∃ i₀ j₀ : Fin 2, D i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hK0_ne (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hDij⟩ := hex_ij
  have hnot_indep : ¬ IndepFun (cycleInputError L D Mwin K εIn0 δMod εObs 1) δMod μ := by
    refine not_indepFun_cycleInputError_modelDisc L D Mwin K 1 i₀ j₀
      (fun j ↦ hcoord_lp _) (fun j ↦ hcoord_lp _)
      (fun s _ k l ↦ hcoord_lp _)
      (fun j ↦ hcoord_indep (by intro h; cases h))
      (fun s _ k l ↦ hcoord_indep (by intro h; cases h)) ?_
    have hsum : (∑ j : Fin 2, cycleModGain L D Mwin 1 i₀ j *
        covariance (fun ω ↦ δMod ω j) (fun ω ↦ δMod ω j₀) μ) = D i₀ j₀ := by
      rw [Finset.sum_eq_single j₀]
      · have hgain : cycleModGain L D Mwin 1 i₀ j₀ = D i₀ j₀ := by
          simp [Mwin]
        have hself : covariance (fun ω ↦ δMod ω j₀) (fun ω ↦ δMod ω j₀) μ = 1 := by
          rw [covariance_self (hcoord_lp _).aemeasurable, hcoord_var]
        rw [hgain, hself, mul_one]
      · intro j _ hj
        have hind_j : IndepFun (fun ω ↦ δMod ω j) (fun ω ↦ δMod ω j₀) μ :=
          hcoord_indep fun h ↦ hj (by injection h with h'; injection h')
        rw [hind_j.covariance_eq_zero (hcoord_lp _) (hcoord_lp _), mul_zero]
      · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
    rw [hsum]
    exact hDij
  refine ⟨ErrIdx → Bool, inferInstance, μ, inferInstance, Binv, Rinv, A, D, Mwin,
    εIn0, δMod, εObs, Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one,
    indepFun_cycleZero_errors L D Mwin K h12_block h12_3,
    fun t ↦ ⟨indepFun_cycleInputError_obsError L D Mwin K t (hhist t),
      indepFun_modelDisc_obsError t (hhist t)⟩,
    hnot_indep⟩

end ErrorWitness

end Papers.arxiv_2304_03648
