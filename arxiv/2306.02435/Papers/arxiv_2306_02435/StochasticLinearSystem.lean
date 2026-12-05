module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wendel, John Baillieul, Joseph
   Hollmann, "On the complexity of linear systems: an approach via rate distortion theory and
   emulating systems", arXiv:2306.02435 (v1), https://arxiv.org/abs/2306.02435v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Continuous-Time Stochastic Linear Systems, Process-Noise Gramians, and Lyapunov Evolution

This module formalizes the continuous-time stochastic linear system theory of Section 3 of
Wendel, Baillieul, and Hollmann (`arXiv:2306.02435v1`), connecting the linear Itô stochastic
differential equation `dx(t) = A(t) x(t) dt + G dw(t)` to its variation-of-constants Gaussian
state-increment distribution, finite-horizon and infinite-horizon process-noise Gramians,
differential and algebraic Lyapunov equations, and Jacobi log-determinant derivative. All results
are proved under standard Lean axioms.

## Main declarations

- **Time-varying process-noise Gramian**: `processNoiseGramian`, `processNoiseGramian_def`,
  `processNoiseGramian_zero`, `processNoiseGramian_apply`, `isSymm_processNoiseGramian`,
  `dotProduct_processNoiseGramian_mulVec`, `posSemidef_processNoiseGramian`,
  `posDef_processNoiseGramian`.
- **Time-invariant Gramian and Lyapunov equations**: `ltiNoiseGramian`, `ltiNoiseGramian_def`,
  `ltiNoiseGramian_zero`, `processNoiseGramian_const_eq_ltiNoiseGramian`,
  `ltiNoiseGramian_mul_transpose_eq_continuousControllabilityGramian`,
  `ltiNoiseGramian_eq_continuousControllabilityGramian_sqrt`, `isSymm_ltiNoiseGramian`,
  `posSemidef_ltiNoiseGramian`, `posSemidef_ltiNoiseGramian_sub_of_le`,
  `posDef_ltiNoiseGramian`, `posDef_ltiNoiseGramian_mul_transpose_iff`,
  `hasDerivAt_ltiNoiseGramian`, `hasDerivAt_det_ltiNoiseGramian`,
  `hasDerivAt_half_log_det_ltiNoiseGramian`, `ltiInfiniteGramian`, `ltiInfiniteGramian_def`,
  `ltiInfiniteGramian_mul_transpose_eq_infiniteControllabilityGramian`,
  `ltiInfiniteGramian_eq_infiniteControllabilityGramian_sqrt`,
  `tendsto_ltiNoiseGramian_atTop`, `mul_ltiInfiniteGramian_add_mul_transpose_add_eq_zero`,
  `existsUnique_lyapunov_solution`, `posSemidef_ltiInfiniteGramian_sub`,
  `posDef_ltiInfiniteGramian`, `posDef_ltiInfiniteGramian_mul_transpose_iff`.
- **Stochastic increment and Gaussian law**: `stateIncrementMean`, `stateIncrementMean_def`,
  `stateIncrementMean_apply`, `stateIncrementMean_zero`, `incrementKernelLp`,
  `coeFn_incrementKernelLp`, `pastKernelLp`, `coeFn_pastKernelLp`, `stochasticNoiseIncrement`,
  `stochasticNoiseIncrement_def`, `stochasticNoiseIncrement_apply`, `stateIncrement`,
  `stateIncrement_def`, `stateIncrement_apply`, `integral_stochasticNoiseIncrement`,
  `covariance_stochasticNoiseIncrement_apply`, `hasGaussianLaw_stochasticNoiseIncrement`,
  `hasLaw_stochasticNoiseIncrement`, `hasLaw_stateIncrement`, `hasLaw_stateIncrement_const`,
  `indepFun_stochasticNoiseIncrement_past`, `integral_isLinearItoSDESolution_sub_eq`.

## Source correspondence

Corresponds to `rate-distortion-final.tex` (Section 3,
`arXiv:2306.02435v1`), equations `\eqref{eqn:stoch-lin-sys}`, `\eqref{eqn:noise-gramian}`,
`\eqref{eqn:noise-gramian-LTI}`, `\eqref{eqn:lyap-eqn}`, `\eqref{eqn:W-diff-eqn}`, and the
log-determinant derivative in the proof of Proposition `\ref{prop:max-code-rate}`.

## Formalization Notes

1. In `arXiv:2306.02435v1`, equation `\eqref{eqn:noise-gramian}` prints
   `Φ(t + Δt, τ) N Φ(t + Δt, τ)` omitting the transpose on the right propagator factor, whereas
   the time-invariant specialization `\eqref{eqn:noise-gramian-LTI}` writes the standard symmetric
   integrand `exp((Δt - τ) A) N exp((Δt - τ) Aᵀ)`. Here `processNoiseGramian` uses the standard
   covariance integrand `Φ(t + Δt, τ) N Φ(t + Δt, τ)ᵀ`.
2. In the proof of Proposition `\ref{prop:max-code-rate}`, the displayed derivative of
   `(1 / 2) log det W(Δt)` omits the leading factor `1 / 2` before
   `tr (W(Δt)⁻¹ dW(Δt)/dΔt)`. Here `hasDerivAt_half_log_det_ltiNoiseGramian` proves the exact
   derivative `(1 / 2) tr (W(Δt)⁻¹ (A W(Δt) + W(Δt) Aᵀ + N))`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2306_02435

/-! ### 1. Time-Varying Process-Noise Gramian -/

section TimeVaryingGramian

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private def entryOpCLM (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private def transposeOpCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap

private def quadFormOpCLM (v : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ v ⬝ᵥ M *ᵥ v
    map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
    cont := Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const) }

private lemma continuous_processNoiseIntegrand {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (N : Matrix n n ℝ) (t₁ : ℝ) :
    Continuous (fun τ : ℝ ↦
      TauCeti.linearPropagator A t₁ τ * N * (TauCeti.linearPropagator A t₁ τ)ᵀ) := by
  have hΦ : Continuous (fun τ : ℝ ↦ TauCeti.linearPropagator A t₁ τ) :=
    (TauCeti.continuous_linearPropagator hA).comp (continuous_const.prodMk continuous_id)
  have hΦT : Continuous (fun τ : ℝ ↦ (TauCeti.linearPropagator A t₁ τ)ᵀ) :=
    (transposeOpCLM (n := n)).continuous.comp hΦ
  exact (hΦ.mul continuous_const).mul hΦT

/-- The time-varying process-noise covariance Gramian
`∫ τ in t..(t + Δt), Φ(t + Δt, τ) * N * Φ(t + Δt, τ)ᵀ` associated with the linear system
generator `A` and process-noise covariance matrix `N`. -/
def processNoiseGramian (A : ℝ → Matrix n n ℝ) (N : Matrix n n ℝ) (t Δt : ℝ) : Matrix n n ℝ :=
  ∫ τ in t..(t + Δt),
    TauCeti.linearPropagator A (t + Δt) τ * N * (TauCeti.linearPropagator A (t + Δt) τ)ᵀ

/-- Definitional expansion of `processNoiseGramian`. -/
theorem processNoiseGramian_def (A : ℝ → Matrix n n ℝ) (N : Matrix n n ℝ) (t Δt : ℝ) :
    processNoiseGramian A N t Δt =
      ∫ τ in t..(t + Δt),
        TauCeti.linearPropagator A (t + Δt) τ * N * (TauCeti.linearPropagator A (t + Δt) τ)ᵀ := by
  rfl

/-- Over a zero time increment, the process-noise Gramian vanishes. -/
@[simp]
theorem processNoiseGramian_zero (A : ℝ → Matrix n n ℝ) (N : Matrix n n ℝ) (t : ℝ) :
    processNoiseGramian A N t 0 = 0 := by
  simp [processNoiseGramian_def]

/-- Entrywise integral formula for `processNoiseGramian`. -/
theorem processNoiseGramian_apply {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (N : Matrix n n ℝ) (t Δt : ℝ) (i j : n) :
    processNoiseGramian A N t Δt i j =
      ∫ τ in t..(t + Δt),
        (TauCeti.linearPropagator A (t + Δt) τ * N * (TauCeti.linearPropagator A (t + Δt) τ)ᵀ)
          i j := by
  rw [processNoiseGramian_def]
  exact ((entryOpCLM i j).intervalIntegral_comp_comm (μ := volume)
    ((continuous_processNoiseIntegrand hA N (t + Δt)).intervalIntegrable t (t + Δt))).symm

/-- Transposing `processNoiseGramian` preserves it whenever `N` is symmetric. -/
theorem transpose_processNoiseGramian {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {N : Matrix n n ℝ} (hN : N.IsSymm) (t Δt : ℝ) :
    (processNoiseGramian A N t Δt)ᵀ = processNoiseGramian A N t Δt := by
  rw [processNoiseGramian_def]
  have h := (transposeOpCLM (n := n)).intervalIntegral_comp_comm (μ := volume)
    ((continuous_processNoiseIntegrand hA N (t + Δt)).intervalIntegrable t (t + Δt))
  refine h.symm.trans (intervalIntegral.integral_congr fun τ _ ↦ ?_)
  change (TauCeti.linearPropagator A (t + Δt) τ * N * (TauCeti.linearPropagator A (t + Δt) τ)ᵀ)ᵀ =
    TauCeti.linearPropagator A (t + Δt) τ * N * (TauCeti.linearPropagator A (t + Δt) τ)ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hN.eq,
    Matrix.mul_assoc]

/-- For symmetric noise covariance `N`, `processNoiseGramian A N t Δt` is symmetric. -/
theorem isSymm_processNoiseGramian {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {N : Matrix n n ℝ} (hN : N.IsSymm) (t Δt : ℝ) :
    (processNoiseGramian A N t Δt).IsSymm :=
  transpose_processNoiseGramian hA hN t Δt

omit [DecidableEq n] in
private lemma quadForm_conj_transpose (M N : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((M * N * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ (N *ᵥ (Mᵀ *ᵥ v)) := by
  calc v ⬝ᵥ ((M * N * Mᵀ) *ᵥ v)
      = v ⬝ᵥ (M *ᵥ (N *ᵥ (Mᵀ *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (Mᵀ *ᵥ v) ⬝ᵥ (N *ᵥ (Mᵀ *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Quadratic-form integral representation of `processNoiseGramian`. -/
theorem dotProduct_processNoiseGramian_mulVec {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (N : Matrix n n ℝ) (t Δt : ℝ) (v : n → ℝ) :
    v ⬝ᵥ (processNoiseGramian A N t Δt *ᵥ v) =
      ∫ τ in t..(t + Δt),
        ((TauCeti.linearPropagator A (t + Δt) τ)ᵀ *ᵥ v) ⬝ᵥ
          (N *ᵥ ((TauCeti.linearPropagator A (t + Δt) τ)ᵀ *ᵥ v)) := by
  rw [processNoiseGramian_def]
  have h := (quadFormOpCLM v).intervalIntegral_comp_comm (μ := volume)
    ((continuous_processNoiseIntegrand hA N (t + Δt)).intervalIntegrable t (t + Δt))
  refine h.symm.trans (intervalIntegral.integral_congr fun τ _ ↦ ?_)
  exact quadForm_conj_transpose (TauCeti.linearPropagator A (t + Δt) τ) N v

/-- For a continuous generator `A`, positive semidefinite `N`, and `0 ≤ Δt`, the process-noise
Gramian `processNoiseGramian A N t Δt` is positive semidefinite. -/
theorem posSemidef_processNoiseGramian {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) (t : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    (processNoiseGramian A N t Δt).PosSemidef := by
  have hN_symm : N.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hN.isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      transpose_processNoiseGramian hA hN_symm t Δt
  · rw [star_trivial, dotProduct_processNoiseGramian_mulVec hA N t Δt v]
    refine intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ ?_
    simpa [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hN).2
        ((TauCeti.linearPropagator A (t + Δt) τ)ᵀ *ᵥ v)

/-- For a continuous generator `A`, positive definite `N`, and strictly positive `0 < Δt`, the
process-noise Gramian `processNoiseGramian A N t Δt` is strictly positive definite. -/
theorem posDef_processNoiseGramian {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {N : Matrix n n ℝ} (hN : N.PosDef) (t : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    (processNoiseGramian A N t Δt).PosDef := by
  have hN_symm : N.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hN.isHermitian
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      transpose_processNoiseGramian hA hN_symm t Δt
  · rw [star_trivial, dotProduct_processNoiseGramian_mulVec hA N t Δt v]
    have hcont : Continuous fun τ : ℝ ↦
        ((TauCeti.linearPropagator A (t + Δt) τ)ᵀ *ᵥ v) ⬝ᵥ
          (N *ᵥ ((TauCeti.linearPropagator A (t + Δt) τ)ᵀ *ᵥ v)) := by
      have hq := (quadFormOpCLM v).continuous.comp (continuous_processNoiseIntegrand hA N (t + Δt))
      refine hq.congr fun τ ↦ ?_
      exact quadForm_conj_transpose (TauCeti.linearPropagator A (t + Δt) τ) N v
    refine intervalIntegral.integral_pos (by linarith) hcont.continuousOn (fun τ _ ↦ ?_) ?_
    · simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hN.posSemidef).2
          ((TauCeti.linearPropagator A (t + Δt) τ)ᵀ *ᵥ v)
    · refine ⟨t + Δt, ⟨by linarith, le_rfl⟩, ?_⟩
      rw [TauCeti.linearPropagator_self hA (t + Δt), Matrix.transpose_one, Matrix.one_mulVec]
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hN).2 hv

end TimeVaryingGramian

/-! ### 2. Time-Invariant Gramian, Lyapunov Equations, and Log-Determinant Derivative -/

section TimeInvariantGramian

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_exp_smul_l2 (A : Matrix n n ℝ) :
    open scoped Matrix.Norms.L2Operator in
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_exp_conj_l2 (A N : Matrix n n ℝ) :
    open scoped Matrix.Norms.L2Operator in
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) * N * NormedSpace.exp (t • Aᵀ) := by
  open scoped Matrix.Norms.L2Operator in
  exact ((continuous_exp_smul_l2 A).mul continuous_const).mul (continuous_exp_smul_l2 Aᵀ)

private def entryL2CLM (i j : n) :
    open scoped Matrix.Norms.L2Operator in
    Matrix n n ℝ →L[ℝ] ℝ := by
  open scoped Matrix.Norms.L2Operator in
  exact (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private def sylvesterL2CLM (A : Matrix n n ℝ) :
    open scoped Matrix.Norms.L2Operator in
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ := by
  open scoped Matrix.Norms.L2Operator in
  exact
    { toFun := fun X ↦ A * X + X * Aᵀ
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]
      cont := (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const) }

open scoped Matrix.Norms.L2Operator in
/-- The time-invariant finite-horizon process-noise Gramian
`∫ τ in 0..Δt, exp ((Δt - τ) • A) * N * exp ((Δt - τ) • Aᵀ)`. -/
def ltiNoiseGramian (A N : Matrix n n ℝ) (Δt : ℝ) : Matrix n n ℝ :=
  ∫ τ in (0 : ℝ)..Δt, NormedSpace.exp ((Δt - τ) • A) * N * NormedSpace.exp ((Δt - τ) • Aᵀ)

open scoped Matrix.Norms.L2Operator in
/-- Definitional expansion of `ltiNoiseGramian`. -/
theorem ltiNoiseGramian_def (A N : Matrix n n ℝ) (Δt : ℝ) :
    ltiNoiseGramian A N Δt =
      ∫ τ in (0 : ℝ)..Δt,
        NormedSpace.exp ((Δt - τ) • A) * N * NormedSpace.exp ((Δt - τ) • Aᵀ) := by
  rfl

/-- At `Δt = 0`, the time-invariant noise Gramian vanishes. -/
@[simp]
theorem ltiNoiseGramian_zero (A N : Matrix n n ℝ) :
    ltiNoiseGramian A N 0 = 0 := by
  open scoped Matrix.Norms.L2Operator in
  simp [ltiNoiseGramian_def]

open scoped Matrix.Norms.L2Operator in
/-- Reversing the integration variable `v = Δt - τ` rewrites `ltiNoiseGramian A N Δt` as
`∫ v in 0..Δt, exp (v • A) * N * exp (v • Aᵀ)`. -/
theorem ltiNoiseGramian_eq_integral_zero (A N : Matrix n n ℝ) (Δt : ℝ) :
    ltiNoiseGramian A N Δt =
      ∫ v in (0 : ℝ)..Δt, NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ) := by
  rw [ltiNoiseGramian_def]
  have h := intervalIntegral.integral_comp_sub_left
    (fun v ↦ NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ)) Δt (a := 0) (b := Δt)
  simpa only [sub_self, sub_zero] using h

/-- Entrywise integral representation of `ltiNoiseGramian`. -/
theorem ltiNoiseGramian_apply (A N : Matrix n n ℝ) (Δt : ℝ) (i j : n) :
    ltiNoiseGramian A N Δt i j =
      ∫ v in (0 : ℝ)..Δt, (NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ)) i j := by
  open scoped Matrix.Norms.L2Operator in
  rw [ltiNoiseGramian_eq_integral_zero]
  exact ((entryL2CLM i j).intervalIntegral_comp_comm (μ := volume)
    ((continuous_exp_conj_l2 A N).intervalIntegrable 0 Δt)).symm

/-- For a constant generator `A`, `processNoiseGramian (fun _ ↦ A) N t Δt` is independent of `t`
and equals `ltiNoiseGramian A N Δt`. -/
theorem processNoiseGramian_const_eq_ltiNoiseGramian (A N : Matrix n n ℝ) (t Δt : ℝ) :
    processNoiseGramian (fun _ ↦ A) N t Δt = ltiNoiseGramian A N Δt := by
  ext i j
  rw [processNoiseGramian_apply continuous_const N t Δt i j, ltiNoiseGramian_apply]
  have hcongr (τ : ℝ) :
      (open scoped Matrix.Norms.Operator in
        (TauCeti.linearPropagator (fun _ ↦ A) (t + Δt) τ * N *
          (TauCeti.linearPropagator (fun _ ↦ A) (t + Δt) τ)ᵀ) i j) =
      (NormedSpace.exp ((t + Δt - τ) • A) * N * NormedSpace.exp ((t + Δt - τ) • Aᵀ)) i j := by
    have hprop :
        (open scoped Matrix.Norms.Operator in
          TauCeti.linearPropagator (fun _ ↦ A) (t + Δt) τ) =
        NormedSpace.exp ((t + Δt - τ) • A) := by
      open scoped Matrix.Norms.Operator in
      exact TauCeti.linearPropagator_const A (t + Δt) τ
    exact congrArg (fun M : Matrix n n ℝ ↦ M i j) <| by
      rw [hprop, ← Matrix.exp_transpose, Matrix.transpose_smul]
  rw [intervalIntegral.integral_congr fun τ _ ↦ hcongr τ]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun v ↦ (NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ)) i j)
    (t + Δt) (a := t) (b := t + Δt)
  simpa only [sub_self, add_sub_cancel_left] using hsub

/-- When `N = B * Bᵀ`, `ltiNoiseGramian A (B * Bᵀ) Δt` coincides with
`Matrix.continuousControllabilityGramian A B Δt`. -/
theorem ltiNoiseGramian_mul_transpose_eq_continuousControllabilityGramian {m : Type*} [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δt : ℝ) :
    ltiNoiseGramian A (B * Bᵀ) Δt = Matrix.continuousControllabilityGramian A B Δt := by
  rw [ltiNoiseGramian_eq_integral_zero, Matrix.continuousControllabilityGramian_def]

/-- For any positive semidefinite `N`, `ltiNoiseGramian A N Δt` coincides with
`Matrix.continuousControllabilityGramian A (CFC.sqrt N) Δt`. -/
theorem ltiNoiseGramian_eq_continuousControllabilityGramian_sqrt (A : Matrix n n ℝ)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) (Δt : ℝ) :
    ltiNoiseGramian A N Δt = Matrix.continuousControllabilityGramian A (CFC.sqrt N) Δt := by
  have hsymm : (CFC.sqrt N)ᵀ = CFC.sqrt N := by
    simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg N).isSelfAdjoint
  rw [← ltiNoiseGramian_mul_transpose_eq_continuousControllabilityGramian, hsymm,
    CFC.sqrt_mul_sqrt_self N hN.nonneg]

/-- For symmetric `N`, `ltiNoiseGramian A N Δt` is symmetric. -/
theorem isSymm_ltiNoiseGramian (A : Matrix n n ℝ) {N : Matrix n n ℝ} (hN : N.IsSymm) (Δt : ℝ) :
    (ltiNoiseGramian A N Δt).IsSymm := by
  rw [← processNoiseGramian_const_eq_ltiNoiseGramian A N 0 Δt]
  exact isSymm_processNoiseGramian continuous_const hN 0 Δt

/-- For positive semidefinite `N` and `0 ≤ Δt`, `ltiNoiseGramian A N Δt` is positive
semidefinite. -/
theorem posSemidef_ltiNoiseGramian (A : Matrix n n ℝ) {N : Matrix n n ℝ} (hN : N.PosSemidef)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    (ltiNoiseGramian A N Δt).PosSemidef := by
  rw [ltiNoiseGramian_eq_continuousControllabilityGramian_sqrt A hN Δt]
  exact Matrix.posSemidef_continuousControllabilityGramian A (CFC.sqrt N) hΔt

/-- Loewner monotonicity of `ltiNoiseGramian`: for positive semidefinite `N` and `Δt₁ ≤ Δt₂`,
`ltiNoiseGramian A N Δt₂ - ltiNoiseGramian A N Δt₁` is positive semidefinite. -/
theorem posSemidef_ltiNoiseGramian_sub_of_le (A : Matrix n n ℝ) {N : Matrix n n ℝ}
    (hN : N.PosSemidef) {Δt₁ Δt₂ : ℝ} (h : Δt₁ ≤ Δt₂) :
    (ltiNoiseGramian A N Δt₂ - ltiNoiseGramian A N Δt₁).PosSemidef := by
  rw [ltiNoiseGramian_eq_continuousControllabilityGramian_sqrt A hN Δt₂,
    ltiNoiseGramian_eq_continuousControllabilityGramian_sqrt A hN Δt₁]
  exact Matrix.posSemidef_continuousControllabilityGramian_sub_of_le A (CFC.sqrt N) h

/-- For positive definite `N` and `0 < Δt`, `ltiNoiseGramian A N Δt` is strictly positive
definite. -/
theorem posDef_ltiNoiseGramian (A : Matrix n n ℝ) {N : Matrix n n ℝ} (hN : N.PosDef)
    {Δt : ℝ} (hΔt : 0 < Δt) :
    (ltiNoiseGramian A N Δt).PosDef := by
  rw [← processNoiseGramian_const_eq_ltiNoiseGramian A N 0 Δt]
  exact posDef_processNoiseGramian continuous_const hN 0 hΔt

/-- Kalman controllability criterion for `ltiNoiseGramian A (B * Bᵀ) Δt`: for `0 < Δt`, the
Gramian is positive definite if and only if `(A, B)` is controllable. -/
theorem posDef_ltiNoiseGramian_mul_transpose_iff {m : Type*} [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    (ltiNoiseGramian A (B * Bᵀ) Δt).PosDef ↔ A.IsControllable B := by
  rw [ltiNoiseGramian_mul_transpose_eq_continuousControllabilityGramian]
  exact Matrix.posDef_continuousControllabilityGramian_iff A B hΔt

/-- Finite-horizon continuous Lyapunov identity:
`A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ = exp (Δt • A) * N * exp (Δt • Aᵀ) - N`.
-/
theorem mul_ltiNoiseGramian_add_mul_transpose (A N : Matrix n n ℝ) (Δt : ℝ) :
    A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ =
      NormedSpace.exp (Δt • A) * N * NormedSpace.exp (Δt • Aᵀ) - N := by
  open scoped Matrix.Norms.L2Operator in
  have hcomm := (sylvesterL2CLM A).intervalIntegral_comp_comm (μ := volume)
    ((continuous_exp_conj_l2 A N).intervalIntegrable 0 Δt)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) Δt,
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) * N * NormedSpace.exp (r • Aᵀ))
        (sylvesterL2CLM A (NormedSpace.exp (s • A) * N * NormedSpace.exp (s • Aᵀ))) s :=
    fun s _ ↦ Matrix.hasDerivAt_exp_smul_mul_exp_smul_transpose A N s
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ sylvesterL2CLM A (NormedSpace.exp (s • A) * N * NormedSpace.exp (s • Aᵀ)))
      volume 0 Δt :=
    ((sylvesterL2CLM A).continuous.comp (continuous_exp_conj_l2 A N)).intervalIntegrable 0 Δt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlhs : A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ =
      sylvesterL2CLM A (ltiNoiseGramian A N Δt) := rfl
  rw [hlhs, ltiNoiseGramian_eq_integral_zero, ← hcomm, hftc]
  simp

open scoped Matrix.Norms.L2Operator in
/-- **Differential Lyapunov equation** for `ltiNoiseGramian`: the derivative of
`ltiNoiseGramian A N` at `Δt` is `A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ + N`.
-/
theorem hasDerivAt_ltiNoiseGramian (A N : Matrix n n ℝ) (Δt : ℝ) :
    HasDerivAt (ltiNoiseGramian A N)
      (A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ + N) Δt := by
  have hc := continuous_exp_conj_l2 A N
  have hd : HasDerivAt
      (fun s ↦ ∫ v in (0 : ℝ)..s, NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ))
      (NormedSpace.exp (Δt • A) * N * NormedSpace.exp (Δt • Aᵀ)) Δt :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 Δt)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hfun : ltiNoiseGramian A N =
      fun s ↦ ∫ v in (0 : ℝ)..s, NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ) :=
    funext (ltiNoiseGramian_eq_integral_zero A N)
  have hd' : HasDerivAt (ltiNoiseGramian A N)
      (NormedSpace.exp (Δt • A) * N * NormedSpace.exp (Δt • Aᵀ)) Δt := by
    rwa [← hfun] at hd
  refine hd'.congr_deriv ?_
  rw [mul_ltiNoiseGramian_add_mul_transpose A N Δt, sub_add_cancel]

/-- Entrywise derivative of `ltiNoiseGramian` without requiring a matrix-norm scope. -/
theorem hasDerivAt_ltiNoiseGramian_apply (A N : Matrix n n ℝ) (Δt : ℝ) (i j : n) :
    HasDerivAt (fun s ↦ ltiNoiseGramian A N s i j)
      ((A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ + N) i j) Δt := by
  open scoped Matrix.Norms.L2Operator in
  exact (entryL2CLM i j).hasFDerivAt.comp_hasDerivAt Δt (hasDerivAt_ltiNoiseGramian A N Δt)

/-- **Jacobi determinant derivative** for `ltiNoiseGramian`: at any `Δt` where
`ltiNoiseGramian A N Δt` has invertible determinant,
`d/dΔt det W(Δt) = det W(Δt) * tr (W(Δt)⁻¹ * (A W(Δt) + W(Δt) Aᵀ + N))`. -/
theorem hasDerivAt_det_ltiNoiseGramian (A N : Matrix n n ℝ) {Δt : ℝ}
    (hW : IsUnit (ltiNoiseGramian A N Δt).det) :
    HasDerivAt (fun s ↦ (ltiNoiseGramian A N s).det)
      ((ltiNoiseGramian A N Δt).det *
        ((ltiNoiseGramian A N Δt)⁻¹ *
          (A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ + N)).trace) Δt := by
  let W' : Matrix n n ℝ := A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ + N
  let D : ℝ →L[ℝ] (n → n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (W' i j)
  have hrows : HasFDerivAt (fun s i j ↦ ltiNoiseGramian A N s i j) D Δt :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
      (hasDerivAt_ltiNoiseGramian_apply A N Δt i j).hasFDerivAt
  open scoped Matrix.Norms.Operator in
  let rowsToMat : (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : n → n → ℝ ↦ M)).matrixOf }
  open scoped Matrix.Norms.Operator in
  have hW_op : HasDerivAt (ltiNoiseGramian A N) W' Δt := by
    have hcomp := (rowsToMat.hasFDerivAt.comp Δt hrows).hasDerivAt
    refine hcomp.congr_deriv ?_
    ext i j
    simp [rowsToMat, D]
  open scoped Matrix.Norms.Operator in
  have hdet := (Matrix.hasFDerivAt_det hW).comp_hasDerivAt Δt hW_op
  refine hdet.congr_deriv ?_
  change (ltiNoiseGramian A N Δt).det *
      (Matrix.traceLinearMap n ℝ ℝ ((ltiNoiseGramian A N Δt)⁻¹ * W')) = _
  rw [Matrix.traceLinearMap_apply]

/-- **Log-determinant derivative** of `ltiNoiseGramian`: whenever `ltiNoiseGramian A N Δt` is
positive definite,
`d/dΔt ((1 / 2) log det W(Δt)) = (1 / 2) tr (W(Δt)⁻¹ * (A W(Δt) + W(Δt) Aᵀ + N))`. -/
theorem hasDerivAt_half_log_det_ltiNoiseGramian (A N : Matrix n n ℝ) {Δt : ℝ}
    (hW : (ltiNoiseGramian A N Δt).PosDef) :
    HasDerivAt (fun s ↦ (2⁻¹ : ℝ) * Real.log (ltiNoiseGramian A N s).det)
      ((2⁻¹ : ℝ) * ((ltiNoiseGramian A N Δt)⁻¹ *
        (A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ + N)).trace) Δt := by
  have hdet_pos : 0 < (ltiNoiseGramian A N Δt).det := hW.det_pos
  have hdet_ne : (ltiNoiseGramian A N Δt).det ≠ 0 := hdet_pos.ne'
  have hdet := hasDerivAt_det_ltiNoiseGramian A N (isUnit_iff_ne_zero.mpr hdet_ne)
  have hlog := (Real.hasDerivAt_log hdet_ne).comp Δt hdet
  have hhalf := hlog.const_mul (2⁻¹ : ℝ)
  refine hhalf.congr_deriv ?_
  field_simp [hdet_ne]

open scoped Matrix.Norms.L2Operator in
/-- The infinite-horizon time-invariant process-noise Gramian
`∫ v in Set.Ici 0, exp (v • A) * N * exp (v • Aᵀ)`. -/
def ltiInfiniteGramian (A N : Matrix n n ℝ) : Matrix n n ℝ :=
  ∫ v in Set.Ici (0 : ℝ), NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ)

open scoped Matrix.Norms.L2Operator in
/-- Definitional expansion of `ltiInfiniteGramian`. -/
theorem ltiInfiniteGramian_def (A N : Matrix n n ℝ) :
    ltiInfiniteGramian A N =
      ∫ v in Set.Ici (0 : ℝ), NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ) := by
  rfl

/-- When `N = B * Bᵀ`, `ltiInfiniteGramian A (B * Bᵀ)` equals
`Matrix.infiniteControllabilityGramian A B`. -/
theorem ltiInfiniteGramian_mul_transpose_eq_infiniteControllabilityGramian {m : Type*} [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    ltiInfiniteGramian A (B * Bᵀ) = Matrix.infiniteControllabilityGramian A B := by
  rw [ltiInfiniteGramian_def, Matrix.infiniteControllabilityGramian_def]

/-- For positive semidefinite `N`, `ltiInfiniteGramian A N` equals
`Matrix.infiniteControllabilityGramian A (CFC.sqrt N)`. -/
theorem ltiInfiniteGramian_eq_infiniteControllabilityGramian_sqrt (A : Matrix n n ℝ)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) :
    ltiInfiniteGramian A N = Matrix.infiniteControllabilityGramian A (CFC.sqrt N) := by
  have hsymm : (CFC.sqrt N)ᵀ = CFC.sqrt N := by
    simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg N).isSelfAdjoint
  rw [← ltiInfiniteGramian_mul_transpose_eq_infiniteControllabilityGramian, hsymm,
    CFC.sqrt_mul_sqrt_self N hN.nonneg]

/-- Entrywise improper integral formula for `ltiInfiniteGramian` when `A` is Hurwitz stable. -/
theorem ltiInfiniteGramian_apply {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (N : Matrix n n ℝ)
    (i j : n) :
    ltiInfiniteGramian A N i j =
      ∫ v in Set.Ici (0 : ℝ), (NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ)) i j := by
  open scoped Matrix.Norms.L2Operator in
  rw [ltiInfiniteGramian_def]
  exact ((entryL2CLM i j).integral_comp_comm
    (hA.integrableOn_exp_smul_mul_exp_smul_transpose N)).symm

/-- For Hurwitz-stable `A` and arbitrary `N`, `ltiNoiseGramian A N Δt` converges to
`ltiInfiniteGramian A N` as `Δt → +∞`. -/
theorem tendsto_ltiNoiseGramian_atTop {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (N : Matrix n n ℝ) :
    Tendsto (ltiNoiseGramian A N) atTop (𝓝 (ltiInfiniteGramian A N)) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  have hint_ij : IntegrableOn
      (fun v : ℝ ↦ (NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ)) i j)
      (Set.Ioi (0 : ℝ)) := by
    open scoped Matrix.Norms.L2Operator in
    have hIci : IntegrableOn
        (fun v : ℝ ↦ (NormedSpace.exp (v • A) * N * NormedSpace.exp (v • Aᵀ)) i j)
        (Set.Ici (0 : ℝ)) :=
      (entryL2CLM i j).integrable_comp (hA.integrableOn_exp_smul_mul_exp_smul_transpose N)
    exact hIci.mono_set Set.Ioi_subset_Ici_self
  have htend := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint_ij tendsto_id
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, ← ltiInfiniteGramian_apply hA N i j] at htend
  exact htend.congr fun Δt ↦ (ltiNoiseGramian_apply A N Δt i j).symm

/-- **Continuous algebraic Lyapunov equation**: for Hurwitz-stable `A` and any `N`,
`A * ltiInfiniteGramian A N + ltiInfiniteGramian A N * Aᵀ + N = 0`. -/
theorem mul_ltiInfiniteGramian_add_mul_transpose_add_eq_zero {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (N : Matrix n n ℝ) :
    A * ltiInfiniteGramian A N + ltiInfiniteGramian A N * Aᵀ + N = 0 := by
  have hsylv_cont : Continuous fun X : Matrix n n ℝ ↦ A * X + X * Aᵀ + N :=
    ((continuous_const.mul continuous_id).add (continuous_id.mul continuous_const)).add
      continuous_const
  have hlhs : Tendsto (fun Δt : ℝ ↦ A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ + N)
      atTop (𝓝 (A * ltiInfiniteGramian A N + ltiInfiniteGramian A N * Aᵀ + N)) :=
    hsylv_cont.continuousAt.tendsto.comp (tendsto_ltiNoiseGramian_atTop hA N)
  have hrhs : Tendsto (fun Δt : ℝ ↦ NormedSpace.exp (Δt • A) * N * NormedSpace.exp (Δt • Aᵀ))
      atTop (𝓝 0) := by
    simpa [Matrix.zero_mul, Matrix.mul_zero] using
      (hA.tendsto_exp_smul_atTop_zero.mul tendsto_const_nhds).mul
        hA.transpose.tendsto_exp_smul_atTop_zero
  have heq : (fun Δt : ℝ ↦ A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ + N) =
      fun Δt : ℝ ↦ NormedSpace.exp (Δt • A) * N * NormedSpace.exp (Δt • Aᵀ) :=
    funext fun Δt ↦ by rw [mul_ltiNoiseGramian_add_mul_transpose A N Δt, sub_add_cancel]
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- **Existence and uniqueness of the Lyapunov equilibrium**: if `A` is Hurwitz stable, there
exists a unique matrix `W` solving `A * W + W * Aᵀ + N = 0`, namely `ltiInfiniteGramian A N`. -/
theorem existsUnique_lyapunov_solution {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (N : Matrix n n ℝ) :
    ∃! W : Matrix n n ℝ, A * W + W * Aᵀ + N = 0 := by
  refine ⟨ltiInfiniteGramian A N, mul_ltiInfiniteGramian_add_mul_transpose_add_eq_zero hA N,
    fun W hW ↦ hA.eq_of_mul_add_mul_transpose_eq ?_⟩
  rw [eq_neg_of_add_eq_zero_left hW,
    eq_neg_of_add_eq_zero_left (mul_ltiInfiniteGramian_add_mul_transpose_add_eq_zero hA N)]

/-- Symmetry of the infinite-horizon Gramian for positive semidefinite `N`. -/
theorem isSymm_ltiInfiniteGramian (A : Matrix n n ℝ) {N : Matrix n n ℝ} (hN : N.PosSemidef) :
    (ltiInfiniteGramian A N).IsSymm := by
  rw [ltiInfiniteGramian_eq_infiniteControllabilityGramian_sqrt A hN]
  exact Matrix.isSymm_infiniteControllabilityGramian A (CFC.sqrt N)

/-- **Loewner upper bound**: for Hurwitz-stable `A` and positive semidefinite `N`,
`ltiInfiniteGramian A N - ltiNoiseGramian A N Δt` is positive semidefinite for all `Δt`. -/
theorem posSemidef_ltiInfiniteGramian_sub {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) (Δt : ℝ) :
    (ltiInfiniteGramian A N - ltiNoiseGramian A N Δt).PosSemidef := by
  rw [ltiInfiniteGramian_eq_infiniteControllabilityGramian_sqrt A hN,
    ltiNoiseGramian_eq_continuousControllabilityGramian_sqrt A hN Δt]
  exact hA.posSemidef_infiniteControllabilityGramian_sub (CFC.sqrt N) Δt

/-- For Hurwitz-stable `A` and positive definite `N`, `ltiInfiniteGramian A N` is strictly
positive definite. -/
theorem posDef_ltiInfiniteGramian {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosDef) :
    (ltiInfiniteGramian A N).PosDef := by
  simpa only [add_sub_cancel] using (posDef_ltiNoiseGramian A hN zero_lt_one).add_posSemidef
    (posSemidef_ltiInfiniteGramian_sub hA hN.posSemidef 1)

/-- Kalman controllability criterion for the infinite-horizon Gramian of a Hurwitz-stable matrix:
`(ltiInfiniteGramian A (B * Bᵀ)).PosDef ↔ A.IsControllable B`. -/
theorem posDef_ltiInfiniteGramian_mul_transpose_iff {m : Type*} [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    (ltiInfiniteGramian A (B * Bᵀ)).PosDef ↔ A.IsControllable B := by
  rw [ltiInfiniteGramian_mul_transpose_eq_infiniteControllabilityGramian]
  exact hA.posDef_infiniteControllabilityGramian_iff B

end TimeInvariantGramian

/-! ### 3. Variation-of-Constants Stochastic Increment and Multivariate Gaussian Law -/

section StochasticIncrement

open TauCeti.Probability
open scoped Matrix.Norms.Operator

variable {n m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The deterministic mean increment `(Φ(t + Δt, t) - I) x_t` of the state change
`ΔX(t) = X(t + Δt) - X(t)` conditioned on `X(t) = x_t`. -/
def stateIncrementMean (A : ℝ → Matrix n n ℝ) (x_t : EuclideanSpace ℝ n) (t Δt : ℝ) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2 ((TauCeti.linearPropagator A (t + Δt) t - 1) *ᵥ x_t.ofLp)

/-- Definitional expansion of `stateIncrementMean`. -/
theorem stateIncrementMean_def (A : ℝ → Matrix n n ℝ) (x_t : EuclideanSpace ℝ n) (t Δt : ℝ) :
    stateIncrementMean A x_t t Δt =
      WithLp.toLp 2 ((TauCeti.linearPropagator A (t + Δt) t - 1) *ᵥ x_t.ofLp) := by
  rfl

/-- Coordinatewise evaluation of `stateIncrementMean`. -/
@[simp]
theorem stateIncrementMean_apply (A : ℝ → Matrix n n ℝ) (x_t : EuclideanSpace ℝ n) (t Δt : ℝ)
    (i : n) :
    stateIncrementMean A x_t t Δt i =
      ((TauCeti.linearPropagator A (t + Δt) t - 1) *ᵥ x_t.ofLp) i := by
  rfl

/-- At `Δt = 0`, the deterministic mean increment vanishes for any continuous generator `A`. -/
@[simp]
theorem stateIncrementMean_zero {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (x_t : EuclideanSpace ℝ n) (t : ℝ) :
    stateIncrementMean A x_t t 0 = 0 := by
  ext i
  simp [stateIncrementMean_apply, TauCeti.linearPropagator_self hA t]

omit [Fintype m] [DecidableEq m] in
private lemma continuous_prop_mul_entry {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (G : Matrix n m ℝ) (t₁ : ℝ) (i : n) (k : m) :
    Continuous fun τ : ℝ ↦ (TauCeti.linearPropagator A t₁ τ * G) i k := by
  have hΦ : Continuous fun τ : ℝ ↦ TauCeti.linearPropagator A t₁ τ :=
    (TauCeti.continuous_linearPropagator hA).comp (continuous_const.prodMk continuous_id)
  have hsum : (fun τ : ℝ ↦ (TauCeti.linearPropagator A t₁ τ * G) i k) =
      fun τ : ℝ ↦ ∑ j : n, TauCeti.linearPropagator A t₁ τ i j * G j k :=
    funext fun _ ↦ Matrix.mul_apply
  rw [hsum]
  exact continuous_finsetSum _ fun j _ ↦ ((entryOpCLM i j).continuous.comp hΦ).mul continuous_const

omit [Fintype m] [DecidableEq m] in
private lemma memLp_prop_entry_timeMeasure {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (G : Matrix n m ℝ) (T : ℝ≥0) (t₁ : ℝ) (i : n) (k : m) :
    MemLp (fun τ : ℝ≥0 ↦ (TauCeti.linearPropagator A t₁ (τ : ℝ) * G) i k) 2 (timeMeasure T) :=
  IsPreBrownianReal.memLp_continuous_timeMeasure T
    ((continuous_prop_mul_entry hA G t₁ i k).comp NNReal.continuous_coe)

omit [Fintype m] [DecidableEq m] in
private lemma memLp_prop_indicator_Ioc {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (G : Matrix n m ℝ) (t Δt : ℝ≥0) (i : n) (k : m) :
    MemLp ((Ioc t (t + Δt)).indicator
      (fun τ : ℝ≥0 ↦ (TauCeti.linearPropagator A ((t + Δt : ℝ≥0) : ℝ) (τ : ℝ) * G) i k))
      2 (timeMeasure (t + Δt)) :=
  (memLp_prop_entry_timeMeasure hA G (t + Δt) ((t + Δt : ℝ≥0) : ℝ) i k).indicator
    measurableSet_Ioc.nullMeasurableSet

/-- The `L²(timeMeasure (t + Δt))` deterministic kernel
`τ ↦ 1_{(t, t + Δt]}(τ) · (Φ(t + Δt, τ) G)_{i, k}` used to build the variation-of-constants
Wiener integral over `[t, t + Δt]`. -/
def incrementKernelLp {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ)
    (t Δt : ℝ≥0) (i : n) (k : m) : Lp ℝ 2 (timeMeasure (t + Δt)) :=
  (memLp_prop_indicator_Ioc hA G t Δt i k).toLp _

omit [Fintype m] [DecidableEq m] in
/-- Almost-everywhere evaluation of `incrementKernelLp`. -/
theorem coeFn_incrementKernelLp {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ)
    (t Δt : ℝ≥0) (i : n) (k : m) :
    ⇑(incrementKernelLp hA G t Δt i k) =ᵐ[timeMeasure (t + Δt)]
      (Ioc t (t + Δt)).indicator
        (fun τ : ℝ≥0 ↦ (TauCeti.linearPropagator A ((t + Δt : ℝ≥0) : ℝ) (τ : ℝ) * G) i k) :=
  MemLp.coeFn_toLp _

/-- The `L²(timeMeasure t)` deterministic kernel `τ ↦ (Φ(t, τ) G)_{i, k}` for the variation-of-
constants noise state `∫_0^t Φ(t, τ) G dW(τ)` up to time `t`. -/
def pastKernelLp {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ)
    (t : ℝ≥0) (i : n) (k : m) : Lp ℝ 2 (timeMeasure t) :=
  (memLp_prop_entry_timeMeasure hA G t (t : ℝ) i k).toLp _

omit [Fintype m] [DecidableEq m] in
/-- Almost-everywhere evaluation of `pastKernelLp`. -/
theorem coeFn_pastKernelLp {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ)
    (t : ℝ≥0) (i : n) (k : m) :
    ⇑(pastKernelLp hA G t i k) =ᵐ[timeMeasure t]
      fun τ : ℝ≥0 ↦ (TauCeti.linearPropagator A (t : ℝ) (τ : ℝ) * G) i k :=
  MemLp.coeFn_toLp _

section WithProbMeasure

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- The stochastic Wiener-integral noise increment
`∫_t^{t + Δt} Φ(t + Δt, τ) G dB(τ)` as an `EuclideanSpace ℝ n`-valued random vector. -/
def stochasticNoiseIncrement {B : m → ℝ≥0 → Ω → ℝ} (hB : ∀ k, IsPreBrownianReal (B k) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ) (t Δt : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun i : n ↦
    ∑ k : m, (hB k).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt i k) ω

omit [DecidableEq m] in
/-- Definitional expansion of `stochasticNoiseIncrement`. -/
theorem stochasticNoiseIncrement_def {B : m → ℝ≥0 → Ω → ℝ} (hB : ∀ k, IsPreBrownianReal (B k) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ) (t Δt : ℝ≥0) :
    stochasticNoiseIncrement hB hA G t Δt = fun ω ↦
      WithLp.toLp 2 fun i : n ↦
        ∑ k : m, (hB k).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt i k) ω := by
  rfl

omit [DecidableEq m] in
/-- Coordinatewise evaluation of `stochasticNoiseIncrement`. -/
@[simp]
theorem stochasticNoiseIncrement_apply {B : m → ℝ≥0 → Ω → ℝ} (hB : ∀ k, IsPreBrownianReal (B k) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ) (t Δt : ℝ≥0) (ω : Ω) (i : n) :
    stochasticNoiseIncrement hB hA G t Δt ω i =
      ∑ k : m, (hB k).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt i k) ω := by
  rfl

/-- The variation-of-constants state change
`ΔX(t, Δt) = (Φ(t + Δt, t) - I) x_t + ∫_t^{t + Δt} Φ(t + Δt, τ) G dB(τ)` conditioned on
`X(t) = x_t`. -/
def stateIncrement {B : m → ℝ≥0 → Ω → ℝ} (hB : ∀ k, IsPreBrownianReal (B k) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ) (x_t : EuclideanSpace ℝ n)
    (t Δt : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ n :=
  stateIncrementMean A x_t (t : ℝ) (Δt : ℝ) + stochasticNoiseIncrement hB hA G t Δt ω

omit [DecidableEq m] in
/-- Definitional expansion of `stateIncrement`. -/
theorem stateIncrement_def {B : m → ℝ≥0 → Ω → ℝ} (hB : ∀ k, IsPreBrownianReal (B k) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ) (x_t : EuclideanSpace ℝ n)
    (t Δt : ℝ≥0) :
    stateIncrement hB hA G x_t t Δt = fun ω ↦
      stateIncrementMean A x_t (t : ℝ) (Δt : ℝ) + stochasticNoiseIncrement hB hA G t Δt ω := by
  rfl

omit [DecidableEq m] in
/-- Evaluation of `stateIncrement` at `ω`. -/
@[simp]
theorem stateIncrement_apply {B : m → ℝ≥0 → Ω → ℝ} (hB : ∀ k, IsPreBrownianReal (B k) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ) (x_t : EuclideanSpace ℝ n)
    (t Δt : ℝ≥0) (ω : Ω) :
    stateIncrement hB hA G x_t t Δt ω =
      stateIncrementMean A x_t (t : ℝ) (Δt : ℝ) + stochasticNoiseIncrement hB hA G t Δt ω := by
  rfl

private lemma map_coe_timeMeasure (T : ℝ≥0) :
    (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
  have hsub : Ioc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun _ hu ↦ mem_Ici.mpr hu.1.le
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]

private lemma integral_timeMeasure_eq_intervalIntegral_real (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ s, f (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..T, f u := by
  have hmap := map_coe_timeMeasure T
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) T) volume
  · have hmeas : AEStronglyMeasurable f ((timeMeasure T).map ((↑) : ℝ≥0 → ℝ)) := by
      rw [hmap]; exact hint.aestronglyMeasurable
    rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable hmeas]
  · have hnot_dom : ¬ Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := fun h ↦ by
      have hm := (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr h
      rw [hmap] at hm
      exact hint hm
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot_dom, integral_undef hint]

omit [Fintype m] [DecidableEq m] in
private lemma inner_incrementKernelLp {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (G : Matrix n m ℝ) (t Δt : ℝ≥0) (i j : n) (k : m) :
    ⟪incrementKernelLp hA G t Δt i k, incrementKernelLp hA G t Δt j k⟫_ℝ =
      ∫ τ in (t : ℝ)..((t : ℝ) + (Δt : ℝ)),
        (TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) τ * G) i k *
          (TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) τ * G) j k := by
  rw [L2.inner_def]
  have hae : (fun s : ℝ≥0 ↦
      ⟪(incrementKernelLp hA G t Δt i k : ℝ≥0 → ℝ) s,
        (incrementKernelLp hA G t Δt j k : ℝ≥0 → ℝ) s⟫_ℝ) =ᵐ[timeMeasure (t + Δt)]
      fun s : ℝ≥0 ↦ (Ioc (t : ℝ) ((t : ℝ) + (Δt : ℝ))).indicator
        (fun τ : ℝ ↦
          (TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) τ * G) i k *
            (TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) τ * G) j k) (s : ℝ) := by
    filter_upwards [coeFn_incrementKernelLp hA G t Δt i k,
      coeFn_incrementKernelLp hA G t Δt j k] with s hsi hsj
    rw [hsi, hsj, RCLike.inner_apply, conj_trivial]
    have hmem : (s ∈ Ioc t (t + Δt)) ↔ ((s : ℝ) ∈ Ioc (t : ℝ) ((t : ℝ) + (Δt : ℝ))) := by
      simp only [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, NNReal.coe_add]
    by_cases hs : s ∈ Ioc t (t + Δt)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs,
        Set.indicator_of_mem (hmem.mp hs), NNReal.coe_add, mul_comm]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (mt hmem.mpr hs), mul_zero]
  have hinter : Ioc (0 : ℝ) ((t : ℝ) + (Δt : ℝ)) ∩ Ioc (t : ℝ) ((t : ℝ) + (Δt : ℝ)) =
      Ioc (t : ℝ) ((t : ℝ) + (Δt : ℝ)) :=
    Set.inter_eq_right.mpr fun _ hu ↦ ⟨lt_of_le_of_lt t.coe_nonneg hu.1, hu.2⟩
  rw [integral_congr_ae hae, integral_timeMeasure_eq_intervalIntegral_real (t + Δt),
    NNReal.coe_add, intervalIntegral.integral_of_le (add_nonneg t.coe_nonneg Δt.coe_nonneg),
    setIntegral_indicator measurableSet_Ioc, hinter,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right Δt.coe_nonneg)]

omit [Fintype n] [DecidableEq n] in
private lemma hasGaussianLaw_wienerVec [Finite n] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (f : n → Lp ℝ 2 (timeMeasure T)) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 fun i : n ↦ hB.wienerIntegralL2 T (f i) ω) P := by
  cases nonempty_fintype n
  have := hB.isGaussianProcess.isProbabilityMeasure
  have haemeas : AEMeasurable
      (fun ω ↦ WithLp.toLp 2 fun i : n ↦ hB.wienerIntegralL2 T (f i) ω) P :=
    (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.aemeasurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (Lp.stronglyMeasurable _).aemeasurable)
  refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let c : n → ℝ := fun i ↦ L (EuclideanSpace.basisFun n ℝ i)
  have hL_eval (x : EuclideanSpace ℝ n) : L x = ∑ i : n, c i * x i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun n ℝ).sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, EuclideanSpace.basisFun_repr, smul_eq_mul, mul_comm]
  let h : Lp ℝ 2 (timeMeasure T) := ∑ i : n, c i • f i
  refine ⟨0, ‖h‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
  have hae : L ∘ (fun ω ↦ WithLp.toLp 2 fun i : n ↦ hB.wienerIntegralL2 T (f i) ω) =ᵐ[P]
      hB.wienerIntegralL2 T h := by
    have hlin : hB.wienerIntegralL2 T h = ∑ i : n, c i • hB.wienerIntegralL2 T (f i) := by
      simp [h, map_sum, map_smul]
    rw [hlin]
    have hsmul_ae : ∀ᵐ ω ∂P, ∀ i : n,
        (c i • hB.wienerIntegralL2 T (f i) : Lp ℝ 2 P) ω =
          c i * hB.wienerIntegralL2 T (f i) ω :=
      (eventually_all (ι := n)).mpr fun i ↦
        (Lp.coeFn_smul (c i) (hB.wienerIntegralL2 T (f i))).mono fun ω hω ↦ by
          simpa [Pi.smul_apply, smul_eq_mul] using hω
    filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ)
      (fun i : n ↦ c i • hB.wienerIntegralL2 T (f i)), hsmul_ae] with ω hsum hsmul
    simp only [Function.comp_apply, hL_eval, hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsmul i]
  rw [Measure.map_congr hae, (hB.hasLaw_wienerIntegralL2 T h).map_eq]

private lemma exists_measurable_path_wienerIntegralL2 {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (T : ℝ≥0) (g : Lp ℝ 2 (timeMeasure T)) :
    ∃ φ : (ℝ≥0 → ℝ) → ℝ, Measurable φ ∧
      (fun ω ↦ hB.wienerIntegralL2 T g ω) =ᵐ[P] fun ω ↦ φ (fun t ↦ B t ω) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let stepInd (q : ℝ≥0 × ℝ≥0) (c : ℝ) : Lp ℝ 2 (timeMeasure T) :=
    indicatorConstLp 2 (s := Ioc q.1 q.2) measurableSet_Ioc (measure_ne_top _ _) c
  let S : Submodule ℝ (Lp ℝ 2 (timeMeasure T)) :=
    (Submodule.span ℝ (Set.range fun q : ℝ≥0 × ℝ≥0 ↦ stepInd q 1)).topologicalClosure
  have hg_mem : g ∈ S := by
    have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let proj : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
      S.subtypeL.comp S.orthogonalProjectionOnto
    let L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P :=
      (hB.wienerIntegralL2 T).toContinuousLinearMap.comp proj
    have hL : ∀ ⦃a b : ℝ≥0⦄, a ≤ b →
        L (stepInd (a, b) 1) = hB.toL2 (min b T) - hB.toL2 (min a T) := by
      intro a b hab
      have hmem : stepInd (a, b) 1 ∈ S :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(a, b), rfl⟩)
      have hproj : proj (stepInd (a, b) 1) = stepInd (a, b) 1 := by
        simp [proj, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩]
      change hB.wienerIntegralL2 T (proj _) = _
      rw [hproj, hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hab 1, one_smul]
    have hEq := hB.eq_wienerIntegralL2_of_indicatorConstLp_Ioc T L hL
    have hpg : proj g = g := (hB.wienerIntegralL2 T).injective
      (congrArg (fun M : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P ↦ M g) hEq)
    rw [← hpg]; exact (S.orthogonalProjectionOnto g).2
  have hstep_dense : ∀ ε > 0, ∃ (s : Finset (ℝ≥0 × ℝ≥0)) (c : ℝ≥0 × ℝ≥0 → ℝ),
      ‖g - ∑ p ∈ s, stepInd p (c p)‖ < ε := by
    intro ε hε
    have hg_cl : g ∈ closure (Submodule.span ℝ (Set.range fun q ↦ stepInd q 1) :
        Set (Lp ℝ 2 (timeMeasure T))) := by
      rw [← Submodule.topologicalClosure_coe]; exact hg_mem
    obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hg_cl ε hε
    obtain ⟨F, hFy⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_span
    refine ⟨F.support, fun q ↦ F q, ?_⟩
    have hsum : (F.sum fun q a ↦ a • stepInd q 1) = ∑ q ∈ F.support, stepInd q (F q) :=
      Finset.sum_congr rfl fun q _ ↦ by
        change F q • indicatorConstLp 2 measurableSet_Ioc (measure_ne_top _ _) 1 = _
        rw [← TauCeti.indicatorConstLp_smul, smul_eq_mul, mul_one]
    rw [← hsum, hFy]; simpa [dist_eq_norm] using hy_dist
  choose s c hsc using fun j : ℕ ↦ hstep_dense (1 / (j + 1 : ℝ)) (by positivity)
  let g_seq : ℕ → Lp ℝ 2 (timeMeasure T) := fun j ↦ ∑ p ∈ s j, stepInd p (c j p)
  have hgtend : Tendsto g_seq atTop (𝓝 g) := by
    rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with j hj
    rw [dist_comm, dist_eq_norm]
    exact (hsc j).trans_le ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hj 1)).trans hN.le)
  let W_seq : ℕ → Lp ℝ 2 P := fun j ↦ hB.wienerIntegralL2 T (g_seq j)
  have hprob : TendstoInMeasure P (fun j ω ↦ W_seq j ω) atTop
      (fun ω ↦ hB.wienerIntegralL2 T g ω) :=
    tendstoInMeasure_of_tendsto_Lp (((hB.wienerIntegralL2 T).continuous.tendsto g).comp hgtend)
  obtain ⟨ns, _, hns_ae⟩ := hprob.exists_seq_tendsto_ae
  let ψ : ℕ → (ℝ≥0 → ℝ) → ℝ := fun j path ↦
    ∑ p ∈ s j, if p.1 ≤ p.2 then c j p * (path (min p.2 T) - path (min p.1 T)) else 0
  have hψ_meas (j : ℕ) : Measurable (ψ j) := Finset.measurable_sum (s j) fun p _ ↦ by
    split_ifs
    · exact measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
    · exact measurable_const
  have hW_ae_ψ (j : ℕ) : (fun ω ↦ W_seq j ω) =ᵐ[P] fun ω ↦ ψ j (fun t ↦ B t ω) := by
    have hmap : W_seq j = ∑ p ∈ s j, hB.wienerIntegralL2 T (stepInd p (c j p)) := by
      simp [W_seq, g_seq, map_sum]
    rw [hmap]
    have hterm_ae : ∀ᵐ ω ∂P, ∀ p ∈ s j,
        (hB.wienerIntegralL2 T (stepInd p (c j p))) ω =
        if p.1 ≤ p.2 then c j p * (B (min p.2 T) ω - B (min p.1 T) ω) else 0 := by
      refine (eventually_all_finset (s j)).mpr fun p _ ↦ ?_
      split_ifs with hp
      · rw [hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hp (c j p)]
        filter_upwards [Lp.coeFn_smul (c j p) (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)),
          Lp.coeFn_sub (hB.toL2 (min p.2 T)) (hB.toL2 (min p.1 T)),
          hB.coeFn_toL2 (min p.2 T), hB.coeFn_toL2 (min p.1 T)] with ω h1 h2 h3 h4
        rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, smul_eq_mul]
      · have hempty : Ioc p.1 p.2 = ∅ := Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hp))
        have hzero : stepInd p (c j p) = 0 := by simp [stepInd, hempty]
        rw [hzero, map_zero]; exact Lp.coeFn_zero ℝ 2 P
    filter_upwards [Lp.coeFn_finsetSum (s := s j)
      (fun p ↦ hB.wienerIntegralL2 T (stepInd p (c j p))), hterm_ae] with ω hsum hterm
    rw [hsum, Finset.sum_apply]; exact Finset.sum_congr rfl fun p hp ↦ hterm p hp
  let φ : (ℝ≥0 → ℝ) → ℝ := fun path ↦
    EReal.toReal (limsup (fun r : ℕ ↦ ((ψ (ns r) path : ℝ) : EReal)) atTop)
  refine ⟨φ, measurable_ereal_toReal.comp (Measurable.limsup fun r ↦
    measurable_coe_real_ereal.comp (hψ_meas (ns r))), ?_⟩
  filter_upwards [hns_ae, ae_all_iff.mpr fun r ↦ hW_ae_ψ (ns r)] with ω hlim heq
  have hlim' : Tendsto (fun r : ℕ ↦ ((ψ (ns r) (fun t ↦ B t ω) : ℝ) : EReal)) atTop
      (𝓝 ((hB.wienerIntegralL2 T g ω : ℝ) : EReal)) :=
    ((continuous_coe_real_ereal.tendsto _).comp hlim).congr fun r ↦ congrArg Real.toEReal (heq r)
  dsimp only [φ]; rw [hlim'.limsup_eq, EReal.toReal_coe]

omit [Fintype m] [DecidableEq m] in
private lemma indepFun_wienerVec_of_iIndepFun {ι : Type*} [Finite ι] {B : m → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P) (hB_indep : iIndepFun (fun k ω t ↦ B k t ω) P)
    (T : ℝ≥0) (f : m → ι → Lp ℝ 2 (timeMeasure T)) :
    iIndepFun (fun k ω ↦ WithLp.toLp 2 fun i : ι ↦ (hB k).wienerIntegralL2 T (f k i) ω) P := by
  choose φ hφ_meas hφ_ae using fun k i ↦ exists_measurable_path_wienerIntegralL2 (hB k) T (f k i)
  let Φ : m → (ℝ≥0 → ℝ) → EuclideanSpace ℝ ι := fun k path ↦ WithLp.toLp 2 fun i : ι ↦ φ k i path
  have hΦ_meas : ∀ k, Measurable (Φ k) := fun k ↦
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr (hφ_meas k))
  refine (hB_indep.comp Φ hΦ_meas).congr fun k ↦ ?_
  filter_upwards [(eventually_all (ι := ι)).mpr (hφ_ae k)] with ω hω
  ext i; exact (hω i).symm

omit [DecidableEq m] in
/-- **Mean of the stochastic noise increment**: the expected value of
`stochasticNoiseIncrement hB hA G t Δt` is `0`. -/
theorem integral_stochasticNoiseIncrement [IsProbabilityMeasure P] {B : m → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P) {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (G : Matrix n m ℝ) (t Δt : ℝ≥0) :
    ∫ ω, stochasticNoiseIncrement hB hA G t Δt ω ∂P = 0 := by
  have hint : Integrable (stochasticNoiseIncrement hB hA G t Δt) P :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).symm.toContinuousLinearMap.integrable_comp
      (integrable_pi_iff.mpr fun i ↦ integrable_finsetSum Finset.univ fun k _ ↦
        (Lp.memLp ((hB k).wienerIntegralL2 (t + Δt)
          (incrementKernelLp hA G t Δt i k))).integrable one_le_two)
  ext i
  rw [show (∫ ω, stochasticNoiseIncrement hB hA G t Δt ω ∂P) i =
        (EuclideanSpace.proj i) (∫ ω, stochasticNoiseIncrement hB hA G t Δt ω ∂P) from rfl,
    ← (EuclideanSpace.proj i).integral_comp_comm hint]
  change ∫ ω, stochasticNoiseIncrement hB hA G t Δt ω i ∂P = 0
  simp only [stochasticNoiseIncrement_apply]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (Lp.memLp ((hB k).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt i k))).integrable
      one_le_two]
  exact Finset.sum_eq_zero fun k _ ↦ (hB k).integral_wienerIntegralL2_eq_zero _ _

omit [DecidableEq m] in
/-- **Covariance of the stochastic noise increment**: for independent real Brownian motions `B`,
the `(i, j)`-entry of the covariance of `stochasticNoiseIncrement hB hA G t Δt` equals
`processNoiseGramian A (G * Gᵀ) t Δt i j`. -/
theorem covariance_stochasticNoiseIncrement_apply {B : m → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P) (hB_indep : iIndepFun (fun k ω t ↦ B k t ω) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ) (t Δt : ℝ≥0) (i j : n) :
    cov[fun ω ↦ stochasticNoiseIncrement hB hA G t Δt ω i,
        fun ω ↦ stochasticNoiseIncrement hB hA G t Δt ω j; P] =
      processNoiseGramian A (G * Gᵀ) (t : ℝ) (Δt : ℝ) i j := by
  have := hB_indep.isProbabilityMeasure
  have hmem (r : n) (k : m) :
      MemLp (fun ω ↦ (hB k).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt r k) ω) 2 P :=
    Lp.memLp _
  have hind := indepFun_wienerVec_of_iIndepFun hB hB_indep (t + Δt)
    (fun k r ↦ incrementKernelLp hA G t Δt r k)
  simp only [stochasticNoiseIncrement_apply]
  rw [covariance_fun_sum_fun_sum (fun k ↦ hmem i k) (fun k ↦ hmem j k)]
  have hdiag (k : m) : ∑ l : m,
      cov[fun ω ↦ (hB k).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt i k) ω,
          fun ω ↦ (hB l).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt j l) ω; P] =
      ⟪incrementKernelLp hA G t Δt i k, incrementKernelLp hA G t Δt j k⟫_ℝ := by
    rw [Finset.sum_eq_single k]
    · exact (hB k).covariance_wienerIntegralL2 _ _ _
    · exact fun l _ hlk ↦
        ((hind.indepFun hlk.symm).comp (EuclideanSpace.proj i).continuous.measurable
          (EuclideanSpace.proj j).continuous.measurable).covariance_eq_zero (hmem i k) (hmem j l)
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  simp_rw [hdiag, inner_incrementKernelLp]
  rw [processNoiseGramian_apply hA (G * Gᵀ) (t : ℝ) (Δt : ℝ) i j]
  have hint : ∀ k ∈ (Finset.univ : Finset m), IntervalIntegrable (fun τ : ℝ ↦
      (TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) τ * G) i k *
        (TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) τ * G) j k)
      volume (t : ℝ) ((t : ℝ) + (Δt : ℝ)) := fun k _ ↦
    ((continuous_prop_mul_entry hA G ((t : ℝ) + (Δt : ℝ)) i k).mul
      (continuous_prop_mul_entry hA G ((t : ℝ) + (Δt : ℝ)) j k)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hmat : TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) τ * (G * Gᵀ) *
      (TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) τ)ᵀ =
      (TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) τ * G) *
        (TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) τ * G)ᵀ := by
    rw [Matrix.transpose_mul, _root_.Matrix.mul_assoc]; simp only [_root_.Matrix.mul_assoc]
  rw [hmat, Matrix.mul_apply]; rfl

omit [DecidableEq m] in
/-- **Gaussianity of the stochastic noise increment**: for independent real Brownian motions `B`,
`stochasticNoiseIncrement hB hA G t Δt` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_stochasticNoiseIncrement {B : m → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P) (hB_indep : iIndepFun (fun k ω t ↦ B k t ω) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ) (t Δt : ℝ≥0) :
    HasGaussianLaw (stochasticNoiseIncrement hB hA G t Δt) P := by
  have := hB_indep.isProbabilityMeasure
  let V : m → Ω → EuclideanSpace ℝ n := fun k ω ↦
    WithLp.toLp 2 fun i : n ↦ (hB k).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt i k) ω
  have hsum : HasGaussianLaw (fun ω ↦ ∑ k : m, V k ω) P :=
    ((indepFun_wienerVec_of_iIndepFun hB hB_indep (t + Δt)
      (fun k i ↦ incrementKernelLp hA G t Δt i k)).hasGaussianLaw fun k ↦
        hasGaussianLaw_wienerVec (hB k) (t + Δt) (fun i ↦ incrementKernelLp hA G t Δt i k)).fun_sum
  have heq : (fun ω ↦ ∑ k : m, V k ω) = stochasticNoiseIncrement hB hA G t Δt := by
    ext ω i; simp [V, stochasticNoiseIncrement_apply]
  rwa [heq] at hsum

private lemma hasLaw_multivariateGaussian_of_hasGaussianLaw {Z : Ω → EuclideanSpace ℝ n}
    (hZ : HasGaussianLaw Z P) (μ : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (hmean : ∫ ω, Z ω ∂P = μ)
    (hcov : ∀ i j : n, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = S i j) :
    HasLaw Z (multivariateGaussian μ S) P := by
  have := hZ.isProbabilityMeasure
  refine ⟨hZ.aemeasurable, Measure.ext_of_charFun ?_⟩; ext x
  rw [hZ.charFun_map_eq x, charFun_multivariateGaussian hS x]
  have hint_inner : (∫ ω, ⟪x, Z ω⟫_ℝ ∂P) = ⟪x, μ⟫_ℝ := by
    simpa only [innerSL_apply_apply, hmean] using (innerSL ℝ x).integral_comp_comm hZ.integrable
  have hvar_inner : Var[fun ω ↦ ⟪x, Z ω⟫_ℝ; P] = x.ofLp ⬝ᵥ S *ᵥ x.ofLp := by
    have hexpand : (fun ω ↦ ⟪x, Z ω⟫_ℝ) = fun ω ↦ ∑ i : n, x i * Z ω i := funext fun ω ↦ by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hmem (i : n) : MemLp (fun ω ↦ x i * Z ω i) 2 P :=
      ((hZ.map_fun (EuclideanSpace.proj i)).memLp_two).const_mul (x i)
    rw [hexpand, variance_fun_sum hmem]
    have hquad : x.ofLp ⬝ᵥ S *ᵥ x.ofLp = ∑ i : n, ∑ j : n, x i * (S i j * x j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hquad]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov i j]; ring
  rw [hint_inner, hvar_inner]

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
private lemma posSemidef_mul_transpose_real [Finite n] (G : Matrix n m ℝ) :
    (G * Gᵀ).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun v ↦ ?_⟩
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

omit [DecidableEq m] in
/-- **Multivariate Gaussian law of the stochastic noise increment**:
`∫_t^{t + Δt} Φ(t + Δt, τ) G dB(τ) ~ N(0, processNoiseGramian A (G * Gᵀ) t Δt)`. -/
theorem hasLaw_stochasticNoiseIncrement {B : m → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P) (hB_indep : iIndepFun (fun k ω t ↦ B k t ω) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ) (t Δt : ℝ≥0) :
    HasLaw (stochasticNoiseIncrement hB hA G t Δt)
      (multivariateGaussian 0 (processNoiseGramian A (G * Gᵀ) (t : ℝ) (Δt : ℝ))) P := by
  have := hB_indep.isProbabilityMeasure
  exact hasLaw_multivariateGaussian_of_hasGaussianLaw
    (hasGaussianLaw_stochasticNoiseIncrement hB hB_indep hA G t Δt)
    0 (posSemidef_processNoiseGramian hA (posSemidef_mul_transpose_real G) (t : ℝ) Δt.coe_nonneg)
    (integral_stochasticNoiseIncrement hB hA G t Δt)
    (covariance_stochasticNoiseIncrement_apply hB hB_indep hA G t Δt)

omit [DecidableEq m] in
/-- **Multivariate Gaussian law of the variation-of-constants state change** (`eqn:stoch-lin-sys`,
`eqn:noise-gramian`): for independent real Brownian motions `B`, continuous `A`, and `t, Δt ≥ 0`,
`ΔX(t, Δt) = (Φ(t + Δt, t) - I) x_t + ∫_t^{t + Δt} Φ(t + Δt, τ) G dB(τ)` has exact law
`N(stateIncrementMean A x_t t Δt, processNoiseGramian A (G * Gᵀ) t Δt)`. -/
theorem hasLaw_stateIncrement {B : m → ℝ≥0 → Ω → ℝ} (hB : ∀ k, IsPreBrownianReal (B k) P)
    (hB_indep : iIndepFun (fun k ω t ↦ B k t ω) P) {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (G : Matrix n m ℝ) (x_t : EuclideanSpace ℝ n) (t Δt : ℝ≥0) :
    HasLaw (stateIncrement hB hA G x_t t Δt)
      (multivariateGaussian (stateIncrementMean A x_t (t : ℝ) (Δt : ℝ))
        (processNoiseGramian A (G * Gᵀ) (t : ℝ) (Δt : ℝ))) P := by
  have hlaw0 := hasLaw_stochasticNoiseIncrement hB hB_indep hA G t Δt
  have hμ_meas : Measurable (fun z : EuclideanSpace ℝ n ↦
      stateIncrementMean A x_t (t : ℝ) (Δt : ℝ) + z) := measurable_const_add _
  refine ⟨hμ_meas.aemeasurable.comp_aemeasurable hlaw0.aemeasurable, ?_⟩
  change P.map ((fun z ↦ stateIncrementMean A x_t (t : ℝ) (Δt : ℝ) + z) ∘
    stochasticNoiseIncrement hB hA G t Δt) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hμ_meas.aemeasurable hlaw0.aemeasurable, hlaw0.map_eq]
  simp only [multivariateGaussian, zero_add]
  rw [Measure.map_map hμ_meas (by fun_prop)]; rfl

omit [DecidableEq m] in
/-- **Time-invariant Gaussian state-increment law** (`eqn:noise-gramian-LTI`): when `A(s) = A` is
constant, the state increment `ΔX(t, Δt)` has law
`N((exp (Δt • A) - 1) x_t, ltiNoiseGramian A (G * Gᵀ) Δt)`. -/
theorem hasLaw_stateIncrement_const {B : m → ℝ≥0 → Ω → ℝ} (hB : ∀ k, IsPreBrownianReal (B k) P)
    (hB_indep : iIndepFun (fun k ω t ↦ B k t ω) P) (A : Matrix n n ℝ) (G : Matrix n m ℝ)
    (x_t : EuclideanSpace ℝ n) (t Δt : ℝ≥0) :
    HasLaw (stateIncrement hB (A := fun _ ↦ A) continuous_const G x_t t Δt)
      (multivariateGaussian (stateIncrementMean (fun _ ↦ A) x_t (t : ℝ) (Δt : ℝ))
        (ltiNoiseGramian A (G * Gᵀ) (Δt : ℝ))) P := by
  simpa only [processNoiseGramian_const_eq_ltiNoiseGramian] using
    hasLaw_stateIncrement hB hB_indep (A := fun _ ↦ A) continuous_const G x_t t Δt

private lemma wienerIntegralL2_extend_Ioc {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {t T : ℝ≥0} (htT : t ≤ T) (f : Lp ℝ 2 (timeMeasure t)) (g : Lp ℝ 2 (timeMeasure T))
    (hfg : ⇑g =ᵐ[timeMeasure T] (Ioc 0 t).indicator (⇑f)) :
    hB.wienerIntegralL2 T g = hB.wienerIntegralL2 t f := by
  have hrestr : (timeMeasure T).restrict (Ioc 0 t) = timeMeasure t := by
    rw [timeMeasure_restrict, min_eq_left htT]
  have hind_mem (u : Lp ℝ 2 (timeMeasure t)) :
      MemLp ((Ioc 0 t).indicator (⇑u)) 2 (timeMeasure T) := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet, hrestr]; exact Lp.memLp u
  have hind_ae {u v : ℝ≥0 → ℝ} (h : u =ᵐ[timeMeasure t] v) :
      (Ioc 0 t).indicator u =ᵐ[timeMeasure T] (Ioc 0 t).indicator v := by
    rw [← hrestr] at h
    exact ((ae_restrict_iff' measurableSet_Ioc).mp h).mono fun s hs ↦ by
      by_cases hst : s ∈ Ioc 0 t <;> simp [hst, hs]
  let extLM : Lp ℝ 2 (timeMeasure t) →ₗ[ℝ] Lp ℝ 2 (timeMeasure T) :=
    { toFun := fun u ↦ (hind_mem u).toLp _
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (hind_mem (u + v)), MemLp.coeFn_toLp (hind_mem u),
          MemLp.coeFn_toLp (hind_mem v), Lp.coeFn_add ((hind_mem u).toLp _) ((hind_mem v).toLp _),
          hind_ae (Lp.coeFn_add u v)] with s h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5]; by_cases hst : s ∈ Ioc 0 t <;> simp [hst]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (hind_mem (c • u)), MemLp.coeFn_toLp (hind_mem u),
          Lp.coeFn_smul c ((hind_mem u).toLp _),
          hind_ae (Lp.coeFn_smul c u)] with s h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4]
        by_cases hst : s ∈ Ioc 0 t <;> simp [hst] }
  let extendCLM : Lp ℝ 2 (timeMeasure t) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
    extLM.mkContinuous 1 fun u ↦ by
      change ‖(hind_mem u).toLp _‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hind_mem u)),
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet, hrestr]
  have hcomp_eq := hB.eq_wienerIntegralL2_of_indicatorConstLp_Ioc t
    ((hB.wienerIntegralL2 T).toContinuousLinearMap.comp extendCLM) fun a b hab ↦ by
      have hext : extendCLM (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
          (measure_ne_top _ _) (1 : ℝ)) = indicatorConstLp 2 (s := Ioc (min a t) (min b t))
            measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) := by
        refine Lp.ext <| (MemLp.coeFn_toLp (hind_mem _)).trans <|
          (hind_ae indicatorConstLp_coeFn).trans <| EventuallyEq.trans ?_
            indicatorConstLp_coeFn.symm
        filter_upwards [show ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T from
          timeMeasure_def T ▸ ae_restrict_mem measurableSet_Ioc] with s hpos
        by_cases hst : s ∈ Ioc 0 t
        · rw [Set.indicator_of_mem hst]
          by_cases hsab : s ∈ Ioc a b
          · rw [Set.indicator_of_mem hsab, Set.indicator_of_mem (Set.mem_Ioc.mpr
              ⟨lt_of_le_of_lt (min_le_left _ _) hsab.1, le_min hsab.2 hst.2⟩)]
          · have hsm : s ∉ Ioc (min a t) (min b t) := fun h ↦ hsab <| Set.mem_Ioc.mpr
              ⟨by rcases lt_or_ge a t with hat | hta
                  · exact min_eq_left hat.le ▸ h.1
                  · rw [min_eq_right hta] at h; exact absurd hst.2 (not_le_of_gt h.1),
                h.2.trans (min_le_left _ _)⟩
            rw [Set.indicator_of_notMem hsab, Set.indicator_of_notMem hsm]
        · have hsm : s ∉ Ioc (min a t) (min b t) := fun h ↦
            hst ⟨hpos.1, h.2.trans (min_le_right _ _)⟩
          rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem hsm]
      change hB.wienerIntegralL2 T (extendCLM _) = _
      rw [hext, hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le T (min_le_min_right t hab) 1,
        one_smul, min_eq_left ((min_le_right b t).trans htT),
        min_eq_left ((min_le_right a t).trans htT)]
  have hg_eq : extendCLM f = g := Lp.ext ((MemLp.coeFn_toLp (hind_mem f)).trans hfg.symm)
  rw [← hg_eq]
  exact congrArg (fun L : Lp ℝ 2 (timeMeasure t) →L[ℝ] Lp ℝ 2 P ↦ L f) hcomp_eq

omit [DecidableEq m] in
/-- **Orthogonality and independence of future noise increments from past noise integrals**:
for independent real Brownian motions `B`, the future noise increment
`∫_t^{t + Δt} Φ(t + Δt, τ) G dB(τ)` is independent of the past noise integral
`∫_0^t Φ(t, τ) G dB(τ)`. -/
theorem indepFun_stochasticNoiseIncrement_past {B : m → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P) (hB_indep : iIndepFun (fun k ω t ↦ B k t ω) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ) (t Δt : ℝ≥0) :
    IndepFun
      (fun ω ↦ WithLp.toLp 2 fun i : n ↦
        ∑ k : m, (hB k).wienerIntegralL2 t (pastKernelLp hA G t i k) ω)
      (stochasticNoiseIncrement hB hA G t Δt) P := by
  have := hB_indep.isProbabilityMeasure
  have hmem_past (i : n) (k : m) : MemLp ((Ioc 0 t).indicator
      (fun τ : ℝ≥0 ↦ (TauCeti.linearPropagator A (t : ℝ) (τ : ℝ) * G) i k))
      2 (timeMeasure (t + Δt)) :=
    (memLp_prop_entry_timeMeasure hA G (t + Δt) (t : ℝ) i k).indicator
      measurableSet_Ioc.nullMeasurableSet
  let pastExt : m → n → Lp ℝ 2 (timeMeasure (t + Δt)) := fun k i ↦ (hmem_past i k).toLp _
  have hpast_eq (k : m) (i : n) :
      (hB k).wienerIntegralL2 (t + Δt) (pastExt k i) =
        (hB k).wienerIntegralL2 t (pastKernelLp hA G t i k) := by
    refine wienerIntegralL2_extend_Ioc (hB k) le_self_add (pastKernelLp hA G t i k) (pastExt k i) ?_
    have hcoe : (⇑(pastKernelLp hA G t i k)) =ᵐ[(timeMeasure (t + Δt)).restrict (Ioc 0 t)]
        fun τ : ℝ≥0 ↦ (TauCeti.linearPropagator A (t : ℝ) (τ : ℝ) * G) i k := by
      rw [timeMeasure_restrict, min_eq_left le_self_add]; exact coeFn_pastKernelLp hA G t i k
    exact (MemLp.coeFn_toLp _).trans <|
      ((ae_restrict_iff' measurableSet_Ioc).mp hcoe).mono fun s hs ↦ by
        by_cases hst : s ∈ Ioc 0 t <;> simp [hst, hs]
  let F : m → n ⊕ n → Lp ℝ 2 (timeMeasure (t + Δt)) := fun k s ↦
    Sum.elim (pastExt k) (fun i ↦ incrementKernelLp hA G t Δt i k) s
  let U : m → Ω → EuclideanSpace ℝ (n ⊕ n) := fun k ω ↦
    WithLp.toLp 2 fun s : n ⊕ n ↦ (hB k).wienerIntegralL2 (t + Δt) (F k s) ω
  have hU_indep : iIndepFun U P := indepFun_wienerVec_of_iIndepFun hB hB_indep (t + Δt) F
  have hS_gauss : HasGaussianLaw (fun ω ↦ ∑ k : m, U k ω) P :=
    (hU_indep.hasGaussianLaw fun k ↦ hasGaussianLaw_wienerVec (hB k) (t + Δt) (F k)).fun_sum
  let projSum (ι : n → n ⊕ n) : EuclideanSpace ℝ (n ⊕ n) →L[ℝ] EuclideanSpace ℝ n :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i : n ↦ z (ι i)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl
      cont := (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).comp
        (continuous_pi fun i ↦ (EuclideanSpace.proj (ι i)).continuous) }
  let π₁ := projSum Sum.inl; let π₂ := projSum Sum.inr
  have hmem_F (k : m) (s : n ⊕ n) :
      MemLp (fun ω ↦ (hB k).wienerIntegralL2 (t + Δt) (F k s) ω) 2 P := Lp.memLp _
  have hpair_indep : IndepFun (fun ω ↦ π₁ (∑ k : m, U k ω)) (fun ω ↦ π₂ (∑ k : m, U k ω)) P := by
    refine (hS_gauss.map_fun (π₁.prod π₂)).indepFun_of_covariance_inner fun x y ↦ ?_
    have hx : (fun ω ↦ ⟪x, π₁ (∑ k : m, U k ω)⟫_ℝ) =
        fun ω ↦ ∑ i : n, x i * (∑ k : m, (hB k).wienerIntegralL2 (t + Δt) (pastExt k i) ω) :=
      funext fun ω ↦ by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]; simp [π₁, projSum, U, F]
    have hy : (fun ω ↦ ⟪y, π₂ (∑ k : m, U k ω)⟫_ℝ) = fun ω ↦ ∑ j : n, y j *
        (∑ l : m, (hB l).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt j l) ω) :=
      funext fun ω ↦ by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]; simp [π₂, projSum, U, F]
    change cov[fun ω ↦ ⟪x, π₁ (∑ k : m, U k ω)⟫_ℝ, fun ω ↦ ⟪y, π₂ (∑ k : m, U k ω)⟫_ℝ; P] = 0
    have hm1 (i : n) : MemLp (fun ω ↦ x i *
        ∑ k : m, (hB k).wienerIntegralL2 (t + Δt) (pastExt k i) ω) 2 P :=
      (memLp_finsetSum Finset.univ (fun k _ ↦ hmem_F k (Sum.inl i))).const_mul (x i)
    have hm2 (j : n) : MemLp (fun ω ↦ y j *
        ∑ l : m, (hB l).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt j l) ω) 2 P :=
      (memLp_finsetSum Finset.univ (fun l _ ↦ hmem_F l (Sum.inr j))).const_mul (y j)
    rw [hx, hy, covariance_fun_sum_fun_sum hm1 hm2]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fun_sum_fun_sum
      (X := fun k ω ↦ (hB k).wienerIntegralL2 (t + Δt) (pastExt k i) ω)
      (Y := fun l ω ↦ (hB l).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt j l) ω)
      (fun k ↦ hmem_F k (Sum.inl i)) (fun l ↦ hmem_F l (Sum.inr j))]
    suffices h0 : ∑ k : m, ∑ l : m,
        cov[fun ω ↦ (hB k).wienerIntegralL2 (t + Δt) (pastExt k i) ω,
          fun ω ↦ (hB l).wienerIntegralL2 (t + Δt) (incrementKernelLp hA G t Δt j l) ω; P] = 0 by
      rw [h0, mul_zero, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hkl : k = l
    · subst hkl; rw [(hB k).covariance_wienerIntegralL2, L2.inner_def]
      have hae0 : (fun s : ℝ≥0 ↦ ⟪(pastExt k i : ℝ≥0 → ℝ) s,
          (incrementKernelLp hA G t Δt j k : ℝ≥0 → ℝ) s⟫_ℝ) =ᵐ[timeMeasure (t + Δt)] 0 := by
        filter_upwards [MemLp.coeFn_toLp (hmem_past i k),
          coeFn_incrementKernelLp hA G t Δt j k] with s hs1 hs2
        rw [hs1, hs2, RCLike.inner_apply, conj_trivial, Pi.zero_apply]
        by_cases hst : s ∈ Ioc 0 t
        · rw [Set.indicator_of_notMem (fun h : s ∈ Ioc t (t + Δt) ↦ not_lt_of_ge hst.2 h.1),
            zero_mul]
        · rw [Set.indicator_of_notMem hst, mul_zero]
      change ∫ s : ℝ≥0, ⟪(pastExt k i : ℝ≥0 → ℝ) s,
          (incrementKernelLp hA G t Δt j k : ℝ≥0 → ℝ) s⟫_ℝ ∂timeMeasure (t + Δt) = 0
      rw [integral_congr_ae hae0]; simp
    · exact ((hU_indep.indepFun hkl).comp (EuclideanSpace.proj (Sum.inl i)).continuous.measurable
        (EuclideanSpace.proj (Sum.inr j)).continuous.measurable).covariance_eq_zero
        (hmem_F k (Sum.inl i)) (hmem_F l (Sum.inr j))
  have h1_eq : (fun ω ↦ π₁ (∑ k : m, U k ω)) = fun ω ↦ WithLp.toLp 2 fun i : n ↦
      ∑ k : m, (hB k).wienerIntegralL2 t (pastKernelLp hA G t i k) ω := by
    ext ω i; simp [π₁, projSum, U, F, hpast_eq]
  have h2_eq : (fun ω ↦ π₂ (∑ k : m, U k ω)) = stochasticNoiseIncrement hB hA G t Δt := by
    ext ω i; simp [π₂, projSum, U, F, stochasticNoiseIncrement_apply]
  rwa [h1_eq, h2_eq] at hpair_indep

end WithProbMeasure

omit [DecidableEq m] in
/-- **Linear Itô SDE mean-increment bridge**: for any solution `X` of the additive-noise linear
Itô SDE `dX_s = A(s) X_s ds + ∑_k σ_k(s) dW^{(k)}_s` (`b = 0`, `C = 0`), the expected state change
over `[t, t + Δt]` equals `stateIncrementMean A (∫ ω, X t ω ∂P) t Δt`. -/
theorem integral_isLinearItoSDESolution_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {W : m → ℝ≥0 → Ω → ℝ}
    {hW : ∀ k : m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {σ : m → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW (fun s : ℝ≥0 ↦ A (s : ℝ)) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) σ X₀ X) (t Δt : ℝ≥0) :
    ∫ ω, (X (t + Δt) ω - X t ω) ∂P =
      stateIncrementMean A (∫ ω, X t ω ∂P) (t : ℝ) (Δt : ℝ) := by
  let μ : ℝ≥0 → n → ℝ := fun s i ↦ ∫ ω, (X s ω).ofLp i ∂P
  have hμ_int (s : ℝ≥0) : Integrable (X s) P := (hX.memLp s).integrable one_le_two
  have hμ_eval (s : ℝ≥0) (i : n) : (∫ ω, X s ω ∂P) i = μ s i := by
    rw [show (∫ ω, X s ω ∂P) i = (EuclideanSpace.proj i) (∫ ω, X s ω ∂P) from rfl,
      ← (EuclideanSpace.proj i).integral_comp_comm (hμ_int s)]; rfl
  have hdrift (u : ℝ≥0) (i : n) :
      (∫ ω, ((A (u : ℝ) *ᵥ (X u ω).ofLp) i + (0 : EuclideanSpace ℝ n).ofLp i) ∂P) =
        (A (u : ℝ) *ᵥ μ u) i := by
    simp only [PiLp.zero_apply, add_zero, Matrix.mulVec, dotProduct]
    have hsum_int (j : n) : Integrable (fun ω ↦ A (u : ℝ) i j * (X u ω).ofLp j) P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hμ_int u)).const_mul (A (u : ℝ) i j)
    rw [integral_finsetSum Finset.univ fun j _ ↦ hsum_int j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (A (u : ℝ) i j) fun ω ↦ (X u ω).ofLp j
  have hμ_ode_int (s : ℝ≥0) (i : n) :
      μ s i = μ 0 i + ∫ u in (0 : ℝ)..(s : ℝ), (A u *ᵥ μ u.toNNReal) i := by
    have hi := (hX.coord i).integral_eq hW_cont s
    have h0 : μ 0 i = ∫ ω, (X₀ ω).ofLp i ∂P := integral_congr_ae ((hX.coord i).zero_ae_eq hW_cont)
    have h1 : ∫ u in Ioc (0 : ℝ≥0) s,
        (∫ ω, ((A (u : ℝ) *ᵥ (X u ω).ofLp) i + (0 : EuclideanSpace ℝ n).ofLp i) ∂P)
        ∂TauCeti.nnvolume = ∫ u, (A (u : ℝ) *ᵥ μ u) i ∂timeMeasure s := by
      simp_rw [hdrift]; rw [timeMeasure_def, TauCeti.nnvolume_def]
    have h2 := integral_timeMeasure_eq_intervalIntegral_real s (fun r : ℝ ↦ (A r *ᵥ μ r.toNNReal) i)
    simp only [Real.toNNReal_coe] at h2; rw [h0, ← h2, ← h1]; exact hi
  have hμ_int_on (T : ℝ≥0) (i : n) :
      IntegrableOn (fun u : ℝ ↦ (A u *ᵥ μ u.toNNReal) i) (Ioc 0 (T : ℝ)) volume := by
    have hint_prod : Integrable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
        (A (s : ℝ) *ᵥ (X s ω).ofLp) i + (0 : EuclideanSpace ℝ n).ofLp i) ((timeMeasure T).prod P) :=
      ((hX.coord i).brownianIntegrable_drift.memLp_timeMeasure T).integrable one_le_two
    have hint_time : Integrable (fun u : ℝ≥0 ↦ (A (u : ℝ) *ᵥ μ u) i) (timeMeasure T) :=
      hint_prod.integral_prod_left.congr (Filter.Eventually.of_forall fun u ↦ hdrift u i)
    rw [IntegrableOn, ← map_coe_timeMeasure T]
    exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr
      (by simpa only [Function.comp_def, Real.toNNReal_coe] using hint_time)
  have hμ_contOn : ContinuousOn (fun r : ℝ ↦ μ r.toNNReal) (Ici (0 : ℝ)) := by
    rw [continuousOn_pi]; intro i r hr
    have hr1 : (0 : ℝ) ≤ ((r.toNNReal + 1 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hr_lt : r < ((r.toNNReal + 1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal r hr]; linarith
    have hint_uIcc : IntegrableOn (fun u : ℝ ↦ (A u *ᵥ μ u.toNNReal) i)
        (uIcc (0 : ℝ) ((r.toNNReal + 1 : ℝ≥0) : ℝ)) volume := by
      rw [uIcc_of_le hr1, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hμ_int_on (r.toNNReal + 1) i
    have hprim := ContinuousOn.add
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ μ 0 i) (uIcc 0 ((r.toNNReal + 1 : ℝ≥0) : ℝ)))
      (intervalIntegral.continuousOn_primitive_interval hint_uIcc) r
      (by rw [uIcc_of_le hr1]; exact ⟨hr, hr_lt.le⟩)
    have hmem : uIcc (0 : ℝ) ((r.toNNReal + 1 : ℝ≥0) : ℝ) ∈ 𝓝[Ici (0 : ℝ)] r := by
      rw [uIcc_of_le hr1]
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hr_lt),
        self_mem_nhdsWithin] with x hx1 hx2
      exact ⟨hx2, hx1.le⟩
    refine (hprim.mono_of_mem_nhdsWithin hmem).congr (fun x hx ↦ ?_) ?_
    · change μ x.toNNReal i = μ 0 i + ∫ u in (0 : ℝ)..x, (A u *ᵥ μ u.toNNReal) i
      rw [hμ_ode_int x.toNNReal i, Real.coe_toNNReal x hx]
    · change μ r.toNNReal i = μ 0 i + ∫ u in (0 : ℝ)..r, (A u *ᵥ μ u.toNNReal) i
      rw [hμ_ode_int r.toNNReal i, Real.coe_toNNReal r hr]
  have hμ_cont : Continuous (fun r : ℝ ↦ μ r.toNNReal) := by
    have hcomp : (fun r : ℝ ↦ μ r.toNNReal) =
        (fun r : ℝ ↦ μ r.toNNReal) ∘ (fun r : ℝ ↦ max r 0) := by
      ext r j; simp only [Function.comp_apply]; congr 1
      rcases le_total 0 r with hr | hr
      · rw [max_eq_left hr]
      · rw [max_eq_right hr, Real.toNNReal_of_nonpos hr, Real.toNNReal_zero]
    rw [hcomp]
    exact hμ_contOn.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  let z : ℝ → n → ℝ := fun r ↦ TauCeti.linearPropagator A 0 r *ᵥ μ r.toNNReal
  have hz_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt z 0 (Ici 0) r := fun r hr ↦ by
    have hμ_d (j : n) : HasDerivWithinAt (fun x : ℝ ↦ μ x.toNNReal j)
        ((A r *ᵥ μ r.toNNReal) j) (Ici 0) r := by
      have hcont_j : Continuous (fun x : ℝ ↦ (A x *ᵥ μ x.toNNReal) j) :=
        continuous_finsetSum Finset.univ fun l _ ↦
          ((entryOpCLM j l).continuous.comp hA).mul ((continuous_apply l).comp hμ_cont)
      have hprim := ((intervalIntegral.integral_hasDerivAt_right (hcont_j.intervalIntegrable 0 r)
        hcont_j.aestronglyMeasurable.stronglyMeasurableAtFilter hcont_j.continuousAt).const_add
          (μ 0 j)).hasDerivWithinAt (s := Ici 0)
      exact hprim.congr (fun x hx ↦ by rw [hμ_ode_int x.toNNReal j, Real.coe_toNNReal x hx])
        (by rw [hμ_ode_int r.toNNReal j, Real.coe_toNNReal r hr])
    have hΦ_d (i j : n) : HasDerivWithinAt (fun x : ℝ ↦ TauCeti.linearPropagator A 0 x i j)
        ((-(TauCeti.linearPropagator A 0 r * A r)) i j) (Ici 0) r :=
      ((entryOpCLM i j).hasFDerivAt.comp_hasDerivAt r
        (TauCeti.hasDerivAt_linearPropagator_right hA 0 r)).hasDerivWithinAt
    refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    refine (HasDerivWithinAt.fun_sum fun j _ ↦ (hΦ_d i j).mul (hμ_d j)).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have h1 : (∑ j : n, (-(TauCeti.linearPropagator A 0 r * A r)) i j * μ r.toNNReal j) =
        -((TauCeti.linearPropagator A 0 r * A r) *ᵥ μ r.toNNReal) i := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    have h2 : (∑ j : n, TauCeti.linearPropagator A 0 r i j * (A r *ᵥ μ r.toNNReal) j) =
        ((TauCeti.linearPropagator A 0 r * A r) *ᵥ μ r.toNNReal) i := by
      rw [← Matrix.mulVec_mulVec]; rfl
    rw [h1, h2, neg_add_cancel]; rfl
  have hμ_trans : μ (t + Δt) =
      TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) (t : ℝ) *ᵥ μ t := by
    have hz_eq : z ((t : ℝ) + (Δt : ℝ)) = z (t : ℝ) := by
      have hnorm : ‖z ((t : ℝ) + (Δt : ℝ)) - z (t : ℝ)‖ ≤ 0 * ‖((t : ℝ) + (Δt : ℝ)) - t‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ici (0 : ℝ))
          (f' := fun _ ↦ (0 : n → ℝ)) hz_deriv (fun _ _ ↦ by simp) (convex_Ici 0)
          t.coe_nonneg (add_nonneg t.coe_nonneg Δt.coe_nonneg)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hnorm))
    have hmul := congrArg (fun v : n → ℝ ↦
      TauCeti.linearPropagator A ((t : ℝ) + (Δt : ℝ)) 0 *ᵥ v) hz_eq
    dsimp only [z] at hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      TauCeti.linearPropagator_mul_linearPropagator hA _ 0 _,
      TauCeti.linearPropagator_mul_linearPropagator hA _ 0 _,
      TauCeti.linearPropagator_self hA, Matrix.one_mulVec, Real.toNNReal_coe] at hmul
    have hcoe : ((t : ℝ) + (Δt : ℝ)).toNNReal = t + Δt := by ext; simp
    rwa [hcoe] at hmul
  rw [integral_sub (hμ_int (t + Δt)) (hμ_int t)]; ext i
  rw [PiLp.sub_apply, stateIncrementMean_apply, hμ_eval (t + Δt) i, hμ_eval t i,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    show (∫ ω, X t ω ∂P).ofLp = μ t from funext (hμ_eval t), hμ_trans]

end StochasticIncrement

end Papers.arxiv_2306_02435
