module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Moya, Amirhossein Mollaali,
   Guang Lin, and Meng Yue, "On Approximating the Dynamic Response of Synchronous
   Generators via Operator Learning: A Step Towards Building Deep Operator-based Power Grid
   Simulators", arXiv:2301.12538 (v2), https://arxiv.org/abs/2301.12538. Original paper
   copyright (c) 2023-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2301_12538.NonautonomousODE

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Residual DeepONet Architecture and Numerical Scheme for Synchronous Generators

This module formalizes under standard Lean axioms the residual Deep Operator Network
(residual DeepONet) architecture and recursive numerical time-stepping scheme from Sections 4.1–4.2
of Moya, Mollaali, Lin, and Yue (*On Approximating the Dynamic Response of Synchronous Generators
via Operator Learning: A Step Towards Building Deep Operator-based Power Grid Simulators*,
`arXiv:2301.12538v2`; Section 5 DAgger is formalized in `Papers.arxiv_2301_12538.DAgger`):

1. **Approximate model and residual local operator (`approxModelLocalOp`, `residualOp`)**:
   local solution operator `\tilde{G}_{\mathrm{approx}}` of the approximate nonautonomous ODE
   `x'(t) = f_{\mathrm{approx}}(x(t), y(t); λ)` and the affine residual correction operator
   `G_ε = \tilde{G} - \tilde{G}_{\mathrm{approx}}`, together with initial-value vanishing,
   additive decomposition `localSolutionOp_eq_approx_add_residual`, within-interval
   differentiability, and Picard integral representation `residualOp_eq_integral`.
2. **Residual DeepONet samples and empirical training loss (`ResidualSample`,
   `residualTrainingLoss`)**: supervised residual samples recording
   `e_k(t_n + h_{n,k}) = x_k(t_n + h_{n,k}) - x_{\mathrm{approx},k}(t_n + h_{n,k})`, coercion to
   `TrainingSample`, empirical mean squared error training loss, nonnegativity, zero-loss
   interpolation characterization, and global optimality of exact residual interpolants.
3. **Residual DeepONet numerical scheme (`residualDeepONetStepOp`, `residualDeepONetScheme`)**:
   the recursive time-stepping scheme (Algorithm 2) combining an approximate model solver
   `approxOp` with a trained residual `LocalDeepONet` over per-step sensor discretizations in
   `[0, h_n]`, closed-loop simulator coupling (`closedLoopResidualDeepONetStepOp`), specialization
   to direct and incremental DeepONet schemes, and exact trajectory recovery
   (`residualDeepONetScheme_eq_solutionOp_of_exact`) at all partition nodes.

## Main declarations

- **Approximate model & residual operator**: `approxModelLocalOp`, `approxModelLocalOp_def`,
  `approxModelLocalOp_zero`, `continuousOn_approxModelLocalOp`, `approxModelLocalOp_eq_integral`,
  `hasDerivWithinAt_approxModelLocalOp`, `eq_approxModelLocalOp_of_hasDerivWithinAt`, `residualOp`,
  `residualOp_def`, `residualOp_eq_sub_approx`, `residualOp_eq_sub_incremental`,
  `residualOp_zero`, `residualOp_self`, `localSolutionOp_eq_approx_add_residual`,
  `continuousOn_residualOp`, `hasDerivWithinAt_residualOp`, `residualOp_eq_integral`.
- **Residual samples & training loss**: `ResidualSample`, `ResidualSample.residualTarget`,
  `ResidualSample.toTrainingSample`, `ResidualSample.ofOperators`, `residualTrainingLoss`,
  `residualTrainingLoss_def`, `residualTrainingLoss_nonneg`,
  `residualTrainingLoss_eq_zero_of_exact`, `residualTrainingLoss_eq_zero_iff`,
  `isMinOn_residualTrainingLoss_of_exact`.
- **Residual DeepONet numerical scheme**: `closedLoopResidualDeepONetStepOp`,
  `closedLoopResidualDeepONetStepOp_lt`, `residualDeepONetStepOp`, `residualDeepONetStepOp_lt`,
  `residualDeepONetStepOp_of_le`, `residualDeepONetStepOp_eq_closedLoop`,
  `residualDeepONetStepOp_zero_approx_lt`, `residualDeepONetStepOp_id_approx_lt`,
  `residualDeepONetScheme`, `residualDeepONetScheme_zero`, `residualDeepONetScheme_succ`,
  `residualDeepONetScheme_zero_approx`, `residualDeepONetScheme_id_approx`,
  `residualDeepONetScheme_eq_solutionOp_of_step_sum`,
  `residualDeepONetScheme_eq_solutionOp_of_exact`.

## Source correspondence

- Section 4.1 (*The Residual DeepONet Design*): `approxModelLocalOp`, `residualOp`,
  `localSolutionOp_eq_approx_add_residual`, `residualOp_eq_integral`, `ResidualSample`,
  `residualTrainingLoss`.
- Section 4.2 (*Predicting the Dynamic Response over `[0, T]`* / Algorithm 2):
  `closedLoopResidualDeepONetStepOp`, `residualDeepONetStepOp`, `residualDeepONetScheme`,
  `residualDeepONetScheme_eq_solutionOp_of_exact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12538

/-! ### 1. Approximate Mathematical Model and Residual Operator -/

section ResidualOperator

variable {nx ny np : ℕ}

/-- Local solution operator `\tilde{G}_{\mathrm{approx}}(z, y_{\mathrm{local}}, \lambda)(\tau)`
of the approximate nonautonomous IVP
`x'(s) = f_{\mathrm{approx}}(x(s), y_{\mathrm{local}}(s); \lambda)` on `[0, h_n]` starting from
state `z`. -/
@[expose] noncomputable def approxModelLocalOp
    (fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) : EuclideanSpace ℝ (Fin nx) :=
  localSolutionOp fApprox hn z yLocal lam τ

/-- Definitional expansion of `approxModelLocalOp`. -/
theorem approxModelLocalOp_def
    (fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    approxModelLocalOp fApprox hn z yLocal lam τ =
      localSolutionOp fApprox hn z yLocal lam τ := rfl

/-- Initial value `approxModelLocalOp fApprox hn z yLocal lam 0 = z` whenever `0 ≤ hn`. -/
@[simp]
theorem approxModelLocalOp_zero
    (fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    approxModelLocalOp fApprox hn z yLocal lam 0 = z :=
  localSolutionOp_zero fApprox hn hhn z yLocal lam

/-- Continuity of `τ ↦ approxModelLocalOp fApprox hn z yLocal lam τ` on `[0, hn]`. -/
theorem continuousOn_approxModelLocalOp
    (fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn KApprox : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hfApprox_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ fApprox p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hfApprox_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖fApprox w₁ (yLocal s) lam - fApprox w₂ (yLocal s) lam‖ ≤ KApprox * ‖w₁ - w₂‖) :
    ContinuousOn (approxModelLocalOp fApprox hn z yLocal lam) (Set.Icc 0 hn) :=
  continuousOn_localSolutionOp fApprox hhn z yLocal lam hfApprox_cont hfApprox_lip

/-- Picard integral representation of `approxModelLocalOp` on `[0, hn]`. -/
theorem approxModelLocalOp_eq_integral
    (fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn KApprox : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hfApprox_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ fApprox p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hfApprox_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖fApprox w₁ (yLocal s) lam - fApprox w₂ (yLocal s) lam‖ ≤ KApprox * ‖w₁ - w₂‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 hn) :
    approxModelLocalOp fApprox hn z yLocal lam τ =
      z + ∫ s in (0 : ℝ)..τ,
        fApprox (approxModelLocalOp fApprox hn z yLocal lam s) (yLocal s) lam :=
  localSolutionOp_eq_integral fApprox hhn z yLocal lam hfApprox_cont hfApprox_lip hτ

/-- Within-interval derivative of `approxModelLocalOp` on `[0, hn]`. -/
theorem hasDerivWithinAt_approxModelLocalOp
    (fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn KApprox : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hfApprox_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ fApprox p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hfApprox_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖fApprox w₁ (yLocal s) lam - fApprox w₂ (yLocal s) lam‖ ≤ KApprox * ‖w₁ - w₂‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 hn) :
    HasDerivWithinAt (approxModelLocalOp fApprox hn z yLocal lam)
      (fApprox (approxModelLocalOp fApprox hn z yLocal lam τ) (yLocal τ) lam)
      (Set.Icc 0 hn) τ :=
  hasDerivWithinAt_localSolutionOp fApprox hhn z yLocal lam hfApprox_cont hfApprox_lip hτ

/-- Grönwall uniqueness for `approxModelLocalOp` on `[0, hn]`. -/
theorem eq_approxModelLocalOp_of_hasDerivWithinAt
    (fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn KApprox : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hfApprox_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ fApprox p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hfApprox_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖fApprox w₁ (yLocal s) lam - fApprox w₂ (yLocal s) lam‖ ≤ KApprox * ‖w₁ - w₂‖)
    {w : ℝ → EuclideanSpace ℝ (Fin nx)} (hw₀ : w 0 = z)
    (hw_deriv : ∀ τ ∈ Set.Icc 0 hn,
      HasDerivWithinAt w (fApprox (w τ) (yLocal τ) lam) (Set.Icc 0 hn) τ) :
    Set.EqOn w (approxModelLocalOp fApprox hn z yLocal lam) (Set.Icc 0 hn) :=
  eq_localSolutionOp_of_hasDerivWithinAt fApprox hhn z yLocal lam hfApprox_cont hfApprox_lip
    hw₀ hw_deriv

/-- Residual (error correction) local operator
`G_ε(z, y_{\mathrm{local}}, \lambda)(\tau) =`
`\tilde{G}(z, y_{\mathrm{local}}, \lambda)(\tau) -`
`\tilde{G}_{\mathrm{approx}}(z, y_{\mathrm{local}}, \lambda)(\tau)`
capturing the discrepancy between the true local flow and the approximate model flow. -/
@[expose] noncomputable def residualOp
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) : EuclideanSpace ℝ (Fin nx) :=
  localSolutionOp f hn z yLocal lam τ - approxModelLocalOp fApprox hn z yLocal lam τ

/-- Definitional expansion of `residualOp` as the difference of true and approximate local
solution operators. -/
theorem residualOp_def
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    residualOp f fApprox hn z yLocal lam τ =
      localSolutionOp f hn z yLocal lam τ - localSolutionOp fApprox hn z yLocal lam τ := rfl

/-- Expression of `residualOp` in terms of `localSolutionOp` and `approxModelLocalOp`. -/
theorem residualOp_eq_sub_approx
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    residualOp f fApprox hn z yLocal lam τ =
      localSolutionOp f hn z yLocal lam τ - approxModelLocalOp fApprox hn z yLocal lam τ := rfl

/-- Expression of `residualOp` as the difference of incremental local operators
`\tilde{G}_\Delta(f) - \tilde{G}_\Delta(f_{\mathrm{approx}})`. -/
theorem residualOp_eq_sub_incremental
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    residualOp f fApprox hn z yLocal lam τ =
      incrementalLocalOp f hn z yLocal lam τ -
        incrementalLocalOp fApprox hn z yLocal lam τ := by
  rw [residualOp_def, incrementalLocalOp_def, incrementalLocalOp_def, sub_sub_sub_cancel_right]

/-- Initial condition `residualOp f fApprox hn z yLocal lam 0 = 0` whenever `0 ≤ hn`. -/
@[simp]
theorem residualOp_zero
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    residualOp f fApprox hn z yLocal lam 0 = 0 := by
  rw [residualOp_def, localSolutionOp_zero f hn hhn z yLocal lam,
    localSolutionOp_zero fApprox hn hhn z yLocal lam, sub_self]

/-- The residual operator vanishes identically when the approximate model matches the true vector
field (`fApprox = f`). -/
@[simp]
theorem residualOp_self
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    residualOp f f hn z yLocal lam τ = 0 := by
  rw [residualOp_def, sub_self]

/-- Affine residual decomposition `\tilde{G} = \tilde{G}_{\mathrm{approx}} + G_ε` of the local
solution operator. -/
theorem localSolutionOp_eq_approx_add_residual
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    localSolutionOp f hn z yLocal lam τ =
      approxModelLocalOp fApprox hn z yLocal lam τ +
        residualOp f fApprox hn z yLocal lam τ := by
  rw [residualOp_eq_sub_approx, add_sub_cancel]

/-- Continuity of `τ ↦ residualOp f fApprox hn z yLocal lam τ` on `[0, hn]`. -/
theorem continuousOn_residualOp
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn K KApprox : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ K * ‖w₁ - w₂‖)
    (hfApprox_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ fApprox p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hfApprox_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖fApprox w₁ (yLocal s) lam - fApprox w₂ (yLocal s) lam‖ ≤ KApprox * ‖w₁ - w₂‖) :
    ContinuousOn (residualOp f fApprox hn z yLocal lam) (Set.Icc 0 hn) := by
  change ContinuousOn
    (fun τ ↦ localSolutionOp f hn z yLocal lam τ - approxModelLocalOp fApprox hn z yLocal lam τ)
    (Set.Icc 0 hn)
  exact (continuousOn_localSolutionOp f hhn z yLocal lam hf_cont hf_lip).sub
    (continuousOn_approxModelLocalOp fApprox hhn z yLocal lam hfApprox_cont hfApprox_lip)

/-- Within-interval derivative of `residualOp f fApprox hn z yLocal lam` on `[0, hn]`. -/
theorem hasDerivWithinAt_residualOp
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn K KApprox : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ K * ‖w₁ - w₂‖)
    (hfApprox_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ fApprox p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hfApprox_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖fApprox w₁ (yLocal s) lam - fApprox w₂ (yLocal s) lam‖ ≤ KApprox * ‖w₁ - w₂‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 hn) :
    HasDerivWithinAt (residualOp f fApprox hn z yLocal lam)
      (f (localSolutionOp f hn z yLocal lam τ) (yLocal τ) lam -
        fApprox (approxModelLocalOp fApprox hn z yLocal lam τ) (yLocal τ) lam)
      (Set.Icc 0 hn) τ := by
  change HasDerivWithinAt
    (fun r ↦ localSolutionOp f hn z yLocal lam r - approxModelLocalOp fApprox hn z yLocal lam r)
    _ (Set.Icc 0 hn) τ
  exact (hasDerivWithinAt_localSolutionOp f hhn z yLocal lam hf_cont hf_lip hτ).sub
    (hasDerivWithinAt_approxModelLocalOp fApprox hhn z yLocal lam hfApprox_cont hfApprox_lip hτ)

private lemma intervalIntegrable_field_comp
    (g : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn K : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hg_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ g p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hg_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖g w₁ (yLocal s) lam - g w₂ (yLocal s) lam‖ ≤ K * ‖w₁ - w₂‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 hn) :
    IntervalIntegrable (fun s ↦ g (localSolutionOp g hn z yLocal lam s) (yLocal s) lam)
      MeasureTheory.volume 0 τ := by
  have hx_cont : ContinuousOn (localSolutionOp g hn z yLocal lam) (Set.Icc 0 hn) :=
    continuousOn_localSolutionOp g hhn z yLocal lam hg_cont hg_lip
  have hcomp : ContinuousOn (fun s ↦ g (localSolutionOp g hn z yLocal lam s) (yLocal s) lam)
      (Set.Icc 0 hn) :=
    hg_cont.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  refine (hcomp.mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le hτ.1]
  exact Set.Icc_subset_Icc_right hτ.2

/-- Integral representation of the residual operator:
`G_ε(z, y_{\mathrm{local}}, \lambda)(\tau) =`
`\int_0^\tau (f(x(s), y_{\mathrm{local}}(s); \lambda) -`
`f_{\mathrm{approx}}(x_{\mathrm{approx}}(s), y_{\mathrm{local}}(s); \lambda)) ds`
on `[0, hn]`. -/
theorem residualOp_eq_integral
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn K KApprox : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ K * ‖w₁ - w₂‖)
    (hfApprox_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ fApprox p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hfApprox_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖fApprox w₁ (yLocal s) lam - fApprox w₂ (yLocal s) lam‖ ≤ KApprox * ‖w₁ - w₂‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 hn) :
    residualOp f fApprox hn z yLocal lam τ =
      ∫ s in (0 : ℝ)..τ,
        (f (localSolutionOp f hn z yLocal lam s) (yLocal s) lam -
          fApprox (approxModelLocalOp fApprox hn z yLocal lam s) (yLocal s) lam) := by
  rw [residualOp_eq_sub_approx,
    localSolutionOp_eq_integral f hhn z yLocal lam hf_cont hf_lip hτ,
    approxModelLocalOp_eq_integral fApprox hhn z yLocal lam hfApprox_cont hfApprox_lip hτ,
    add_sub_add_left_eq_sub]
  have hint1 := intervalIntegrable_field_comp f hhn z yLocal lam hf_cont hf_lip hτ
  have hint2 :=
    intervalIntegrable_field_comp fApprox hhn z yLocal lam hfApprox_cont hfApprox_lip hτ
  exact (intervalIntegral.integral_sub hint1 hint2).symm

end ResidualOperator

/-! ### 2. Residual DeepONet Samples and Training Loss -/

section ResidualTraining

/-- Supervised residual training sample recording current state `x_k(t_n)`, flattened sensor
observations `\tilde{y}_{m,k}^n`, relative sensor locations `d_k`, generator parameters
`\lambda_k`, step size `h_{n,k}`, true next state `x_k(t_n + h_{n,k})`, and approximate model
next state `\tilde{x}_{\mathrm{approx},k}(t_n + h_{n,k})`. -/
@[ext]
structure ResidualSample (nx ny m np : ℕ) where
  /-- Current state `x_k(t_n) ∈ ℝ^{n_x}`. -/
  state : EuclideanSpace ℝ (Fin nx)
  /-- Flattened sensor observations `\tilde{y}_{m,k}^n ∈ ℝ^{m · n_y}`. -/
  sensorValues : EuclideanSpace ℝ (Fin (m * ny))
  /-- Relative sensor locations `{d_{k-1}}_{k=1}^m ∈ ℝ^m`. -/
  sensorLocs : Fin m → ℝ
  /-- Generator parameter vector `\lambda_k ∈ ℝ^{n_p}`. -/
  params : EuclideanSpace ℝ (Fin np)
  /-- Local time step size `h_{n,k} ∈ ℝ`. -/
  stepSize : ℝ
  /-- Ground-truth next state `x_k(t_n + h_{n,k}) ∈ ℝ^{n_x}`. -/
  trueState : EuclideanSpace ℝ (Fin nx)
  /-- Approximate model next state `\tilde{x}_{\mathrm{approx},k}(t_n + h_{n,k}) ∈ ℝ^{n_x}`. -/
  approxState : EuclideanSpace ℝ (Fin nx)

namespace ResidualSample

variable {nx ny m np : ℕ}

/-- Residual target
`\tilde{e}_k(t_n + h_{n,k}) = x_k(t_n + h_{n,k}) - \tilde{x}_{\mathrm{approx},k}(t_n + h_{n,k})`.
-/
@[expose] def residualTarget (s : ResidualSample nx ny m np) : EuclideanSpace ℝ (Fin nx) :=
  s.trueState - s.approxState

/-- Definitional expansion of `ResidualSample.residualTarget`. -/
lemma residualTarget_def (s : ResidualSample nx ny m np) :
    s.residualTarget = s.trueState - s.approxState := rfl

/-- Convert a `ResidualSample` into a `TrainingSample` whose target is `s.residualTarget`. -/
@[expose] def toTrainingSample (s : ResidualSample nx ny m np) : TrainingSample nx ny m np where
  state := s.state
  sensorValues := s.sensorValues
  sensorLocs := s.sensorLocs
  params := s.params
  stepSize := s.stepSize
  target := s.residualTarget

/-- State projection of `ResidualSample.toTrainingSample`. -/
@[simp, grind =]
lemma toTrainingSample_state (s : ResidualSample nx ny m np) :
    s.toTrainingSample.state = s.state := rfl

/-- Sensor-values projection of `ResidualSample.toTrainingSample`. -/
@[simp, grind =]
lemma toTrainingSample_sensorValues (s : ResidualSample nx ny m np) :
    s.toTrainingSample.sensorValues = s.sensorValues := rfl

/-- Sensor-locations projection of `ResidualSample.toTrainingSample`. -/
@[simp, grind =]
lemma toTrainingSample_sensorLocs (s : ResidualSample nx ny m np) :
    s.toTrainingSample.sensorLocs = s.sensorLocs := rfl

/-- Parameter projection of `ResidualSample.toTrainingSample`. -/
@[simp, grind =]
lemma toTrainingSample_params (s : ResidualSample nx ny m np) :
    s.toTrainingSample.params = s.params := rfl

/-- Step-size projection of `ResidualSample.toTrainingSample`. -/
@[simp, grind =]
lemma toTrainingSample_stepSize (s : ResidualSample nx ny m np) :
    s.toTrainingSample.stepSize = s.stepSize := rfl

/-- Target projection of `ResidualSample.toTrainingSample`. -/
@[simp, grind =]
lemma toTrainingSample_target (s : ResidualSample nx ny m np) :
    s.toTrainingSample.target = s.residualTarget := rfl

/-- Construct a `ResidualSample` on the `n`-th subinterval `[t_n, t_n + h_n]` of `P` from the
exact local flow of `f` and the approximate model flow of `fApprox` using per-step sensor
discretizations `S n` in `[0, h_n]`. -/
@[expose] noncomputable def ofOperators {T h : ℝ}
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (n : Fin P.numSteps) (z : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    ResidualSample nx ny m np where
  state := z
  sensorValues := flattenSensors (sampleSensors (S n) y (P.node n.castSucc))
  sensorLocs := (S n).loc
  params := lam
  stepSize := P.stepSize n
  trueState :=
    localSolutionOp f (P.stepSize n) z (fun s ↦ y (P.node n.castSucc + s)) lam (P.stepSize n)
  approxState :=
    approxModelLocalOp fApprox (P.stepSize n) z (fun s ↦ y (P.node n.castSucc + s))
      lam (P.stepSize n)

/-- The residual target of `ResidualSample.ofOperators` equals `residualOp` evaluated at `h_n`. -/
@[simp, grind =]
theorem ofOperators_residualTarget {T h : ℝ}
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (n : Fin P.numSteps) (z : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    (ofOperators f fApprox P S n z y lam).residualTarget =
      residualOp f fApprox (P.stepSize n) z (fun s ↦ y (P.node n.castSucc + s))
        lam (P.stepSize n) := rfl

end ResidualSample

/-- Empirical mean squared Euclidean training loss for a residual `LocalDeepONet`:
`\mathcal{L}(\theta; \mathcal{D}_{\mathrm{train}}) = N^{-1} \sum_{k=1}^N`
`\|\tilde{e}_k(t_n + h_{n,k}) -`
`G_\theta^\epsilon(x_k(t_n), \tilde{y}_{m,k}^n, \lambda_k)(h_{n,k})\|_2^2`.
-/
@[expose] noncomputable def residualTrainingLoss {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (samples : Fin N → ResidualSample nx ny m np)
    (D : LocalDeepONet nx ny m np q withSensorLocs) : ℝ :=
  deepONetTrainingLoss (fun k ↦ (samples k).toTrainingSample) D

/-- Explicit sum expansion of `residualTrainingLoss`. -/
theorem residualTrainingLoss_def {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (samples : Fin N → ResidualSample nx ny m np)
    (D : LocalDeepONet nx ny m np q withSensorLocs) :
    residualTrainingLoss samples D =
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        ‖(samples k).residualTarget -
          D.eval (samples k).state (samples k).sensorValues
            (samples k).sensorLocs (samples k).params (samples k).stepSize‖ ^ 2 := by
  rw [residualTrainingLoss, deepONetTrainingLoss_def _ D]
  rfl

/-- The empirical residual training loss `residualTrainingLoss` is always nonnegative. -/
theorem residualTrainingLoss_nonneg {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (samples : Fin N → ResidualSample nx ny m np)
    (D : LocalDeepONet nx ny m np q withSensorLocs) :
    0 ≤ residualTrainingLoss samples D :=
  deepONetTrainingLoss_nonneg (fun k ↦ (samples k).toTrainingSample) D

/-- Any residual `LocalDeepONet` matching every sample's residual target achieves zero training
loss. -/
theorem residualTrainingLoss_eq_zero_of_exact {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (samples : Fin N → ResidualSample nx ny m np)
    {D : LocalDeepONet nx ny m np q withSensorLocs}
    (hexact : ∀ k : Fin N,
      D.eval (samples k).state (samples k).sensorValues
        (samples k).sensorLocs (samples k).params (samples k).stepSize =
        (samples k).residualTarget) :
    residualTrainingLoss samples D = 0 :=
  deepONetTrainingLoss_eq_zero_of_exact (fun k ↦ (samples k).toTrainingSample) hexact

/-- On a nonempty dataset (`0 < N`), `residualTrainingLoss` vanishes if and only if `D` matches
every residual target `e_k(t_n + h_{n,k})`. -/
theorem residualTrainingLoss_eq_zero_iff {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (hN : 0 < N) (samples : Fin N → ResidualSample nx ny m np)
    (D : LocalDeepONet nx ny m np q withSensorLocs) :
    residualTrainingLoss samples D = 0 ↔
      ∀ k : Fin N,
        D.eval (samples k).state (samples k).sensorValues
          (samples k).sensorLocs (samples k).params (samples k).stepSize =
          (samples k).residualTarget :=
  deepONetTrainingLoss_eq_zero_iff hN (fun k ↦ (samples k).toTrainingSample) D

/-- Global optimality of an exact residual interpolant for `residualTrainingLoss`. -/
theorem isMinOn_residualTrainingLoss_of_exact {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (samples : Fin N → ResidualSample nx ny m np)
    {D : LocalDeepONet nx ny m np q withSensorLocs}
    (hexact : ∀ k : Fin N,
      D.eval (samples k).state (samples k).sensorValues
        (samples k).sensorLocs (samples k).params (samples k).stepSize =
        (samples k).residualTarget) :
    IsMinOn (residualTrainingLoss samples) Set.univ D :=
  isMinOn_deepONetTrainingLoss_of_exact (fun k ↦ (samples k).toTrainingSample) hexact

end ResidualTraining

/-! ### 3. Residual DeepONet Numerical Time-Stepping Scheme -/

section ResidualScheme

/-- Closed-loop single-step update operator for the residual DeepONet numerical scheme
interacting with simulator input map `ySim n z` on `[0, h_n]`. -/
@[expose] def closedLoopResidualDeepONetStepOp {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (ySim : ∀ _ : Fin P.numSteps, EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : ℕ) (z : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nx) :=
  if hn : n < P.numSteps then
    let idx : Fin P.numSteps := ⟨n, hn⟩
    approxOp n z +
      D.eval z (flattenSensors (sampleSensors (S idx) (ySim idx z) 0))
        (S idx).loc lam (P.stepSize idx)
  else
    z

/-- Unfolding of `closedLoopResidualDeepONetStepOp` at an active partition step
`n : Fin P.numSteps`. -/
@[simp]
theorem closedLoopResidualDeepONetStepOp_lt {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (ySim : ∀ _ : Fin P.numSteps, EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : Fin P.numSteps)
    (z : EuclideanSpace ℝ (Fin nx)) :
    closedLoopResidualDeepONetStepOp approxOp D P S ySim lam n.val z =
      approxOp n.val z +
        D.eval z (flattenSensors (sampleSensors (S n) (ySim n z) 0))
          (S n).loc lam (P.stepSize n) := by
  change (if hn : n.val < P.numSteps then
    let idx : Fin P.numSteps := ⟨n.val, hn⟩
    approxOp n.val z + D.eval z (flattenSensors (sampleSensors (S idx) (ySim idx z) 0))
      (S idx).loc lam (P.stepSize idx) else z) = _
  simp [n.isLt]

/-- Single-step update operator for the residual DeepONet numerical scheme: at active partition
step `n < P.numSteps`, combines the approximate model step `approxOp n z` with the trained residual
DeepONet correction `D.eval z yFlat (S n).loc lam h_n` over per-step sensor discretizations
`S n` in `[0, h_n]`. -/
@[expose] def residualDeepONetStepOp {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : ℕ) (z : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nx) :=
  if hn : n < P.numSteps then
    let idx : Fin P.numSteps := ⟨n, hn⟩
    approxOp n z +
      D.eval z (flattenSensors (sampleSensors (S idx) y (P.node idx.castSucc)))
        (S idx).loc lam (P.stepSize idx)
  else
    z

/-- Unfolding of `residualDeepONetStepOp` at an active partition step `n : Fin P.numSteps`. -/
@[simp]
theorem residualDeepONetStepOp_lt {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : Fin P.numSteps)
    (z : EuclideanSpace ℝ (Fin nx)) :
    residualDeepONetStepOp approxOp D P S y lam n.val z =
      approxOp n.val z +
        D.eval z (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
          (S n).loc lam (P.stepSize n) := by
  change (if hn : n.val < P.numSteps then
    let idx : Fin P.numSteps := ⟨n.val, hn⟩
    approxOp n.val z + D.eval z (flattenSensors (sampleSensors (S idx) y (P.node idx.castSucc)))
      (S idx).loc lam (P.stepSize idx) else z) = _
  simp [n.isLt]

/-- Past the partition horizon (`P.numSteps ≤ n`), `residualDeepONetStepOp` acts as the
identity. -/
theorem residualDeepONetStepOp_of_le {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) {n : ℕ} (hn : P.numSteps ≤ n)
    (z : EuclideanSpace ℝ (Fin nx)) :
    residualDeepONetStepOp approxOp D P S y lam n z = z := by
  change (if hn' : n < P.numSteps then
    let idx : Fin P.numSteps := ⟨n, hn'⟩
    approxOp n z + D.eval z (flattenSensors (sampleSensors (S idx) y (P.node idx.castSucc)))
      (S idx).loc lam (P.stepSize idx) else z) = z
  simp [Nat.not_lt.mpr hn]

/-- Open-loop `residualDeepONetStepOp` is the state-independent specialization of
`closedLoopResidualDeepONetStepOp`. -/
theorem residualDeepONetStepOp_eq_closedLoop {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    residualDeepONetStepOp approxOp D P S y lam =
      closedLoopResidualDeepONetStepOp approxOp D P S
        (fun idx _ s ↦ y (P.node idx.castSucc + s)) lam := by
  funext n z
  by_cases hn : n < P.numSteps
  · let idx : Fin P.numSteps := ⟨n, hn⟩
    change residualDeepONetStepOp approxOp D P S y lam idx.val z =
      closedLoopResidualDeepONetStepOp approxOp D P S
        (fun i _ s ↦ y (P.node i.castSucc + s)) lam idx.val z
    rw [residualDeepONetStepOp_lt, closedLoopResidualDeepONetStepOp_lt, sampleSensors_zero_shift]
  · simp [residualDeepONetStepOp, closedLoopResidualDeepONetStepOp, hn]

/-- At active partition steps `n : Fin P.numSteps`, `residualDeepONetStepOp` with zero approximate
model (`approxOp = 0`) coincides with `deepONetStepOp`. -/
theorem residualDeepONetStepOp_zero_approx_lt {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : Fin P.numSteps)
    (z : EuclideanSpace ℝ (Fin nx)) :
    residualDeepONetStepOp (fun _ _ ↦ 0) D P S y lam n.val z =
      deepONetStepOp D P S y lam n.val z := by
  rw [residualDeepONetStepOp_lt _ D P S y lam n z, deepONetStepOp_lt D P S y lam n z, zero_add]

/-- At active partition steps `n : Fin P.numSteps`, `residualDeepONetStepOp` with identity
approximate model (`approxOp _ z = z`) coincides with `incrementalDeepONetStepOp`. -/
theorem residualDeepONetStepOp_id_approx_lt {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : Fin P.numSteps)
    (z : EuclideanSpace ℝ (Fin nx)) :
    residualDeepONetStepOp (fun _ z ↦ z) D P S y lam n.val z =
      incrementalDeepONetStepOp D P S y lam n.val z := by
  rw [residualDeepONetStepOp_lt _ D P S y lam n z, incrementalDeepONetStepOp_lt D P S y lam n z]

/-- Recursive residual DeepONet numerical time-stepping scheme on partition `P` starting from `x₀`
with approximate model solver `approxOp` and trained residual DeepONet `D`. -/
@[expose] def residualDeepONetScheme {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    ℕ → EuclideanSpace ℝ (Fin nx) :=
  deepONetScheme (residualDeepONetStepOp approxOp D P S y lam) x₀

/-- Initial condition `residualDeepONetScheme approxOp D P S x₀ y lam 0 = x₀`. -/
@[simp, grind =]
theorem residualDeepONetScheme_zero {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    residualDeepONetScheme approxOp D P S x₀ y lam 0 = x₀ :=
  deepONetScheme_zero (residualDeepONetStepOp approxOp D P S y lam) x₀

/-- Recursive step equation for `residualDeepONetScheme`. -/
@[simp, grind =]
theorem residualDeepONetScheme_succ {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) (n : ℕ) :
    residualDeepONetScheme approxOp D P S x₀ y lam (n + 1) =
      residualDeepONetStepOp approxOp D P S y lam n
        (residualDeepONetScheme approxOp D P S x₀ y lam n) :=
  deepONetScheme_succ (residualDeepONetStepOp approxOp D P S y lam) x₀ n

private theorem scheme_prefix_eq {nx : ℕ}
    (stepOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) {M : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin nx))
    (hg0 : g 0 = x₀) (hstep : ∀ n < M, g (n + 1) = stepOp n (g n)) :
    ∀ k ≤ M, deepONetScheme stepOp x₀ k = g k
  | 0, _ => by rw [deepONetScheme_zero, hg0]
  | k + 1, hk => by
    rw [deepONetScheme_succ,
      scheme_prefix_eq stepOp x₀ g hg0 hstep k (Nat.le_of_succ_le hk),
      (hstep k hk).symm]

/-- With zero approximate model (`approxOp = 0`), `residualDeepONetScheme` coincides with the
direct DeepONet scheme at every partition node `t_k`. -/
theorem residualDeepONetScheme_zero_approx {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (k : Fin (P.numSteps + 1)) :
    residualDeepONetScheme (fun _ _ ↦ 0) D P S x₀ y lam k.val =
      deepONetScheme (deepONetStepOp D P S y lam) x₀ k.val := by
  rw [residualDeepONetScheme]
  refine scheme_prefix_eq _ x₀ _ (deepONetScheme_zero _ x₀) (fun n hn ↦ ?_)
    k.val (Nat.lt_succ_iff.mp k.isLt)
  rw [deepONetScheme_succ, residualDeepONetStepOp_zero_approx_lt D P S y lam ⟨n, hn⟩]

/-- With identity approximate model (`approxOp _ z = z`), `residualDeepONetScheme` coincides with
the incremental DeepONet scheme at every partition node `t_k`. -/
theorem residualDeepONetScheme_id_approx {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (k : Fin (P.numSteps + 1)) :
    residualDeepONetScheme (fun _ z ↦ z) D P S x₀ y lam k.val =
      deepONetScheme (incrementalDeepONetStepOp D P S y lam) x₀ k.val := by
  rw [residualDeepONetScheme]
  refine scheme_prefix_eq _ x₀ _ (deepONetScheme_zero _ x₀) (fun n hn ↦ ?_)
    k.val (Nat.lt_succ_iff.mp k.isLt)
  rw [deepONetScheme_succ, residualDeepONetStepOp_id_approx_lt D P S y lam ⟨n, hn⟩]

/-- Exact trajectory recovery for `residualDeepONetScheme` whenever the combined update
`approxOp n z + D.eval z ...` reproduces `localSolutionOp f` at every step of `P`. -/
theorem residualDeepONetScheme_eq_solutionOp_of_step_sum
    {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h K : ℝ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (hstep_sum : ∀ n : Fin P.numSteps, ∀ z : EuclideanSpace ℝ (Fin nx),
      approxOp n.val z +
        D.eval z (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
          (S n).loc lam (P.stepSize n) =
        localSolutionOp f (P.stepSize n) z (fun s ↦ y (P.node n.castSucc + s))
          lam (P.stepSize n))
    (k : Fin (P.numSteps + 1)) :
    residualDeepONetScheme approxOp D P S x₀ y lam k.val =
      solutionOp f T x₀ y lam (P.node k) := by
  let g : ℕ → EuclideanSpace ℝ (Fin nx) := fun r ↦
    if hr : r ≤ P.numSteps then
      solutionOp f T x₀ y lam (P.node ⟨r, Nat.lt_succ_of_le hr⟩)
    else
      0
  have hg0 : g 0 = x₀ := by
    simp [g, P.node_zero, solutionOp_zero f T P.T_pos.le]
  have hstep : ∀ n < P.numSteps, g (n + 1) =
      residualDeepONetStepOp approxOp D P S y lam n (g n) := by
    intro n hn
    let idx : Fin P.numSteps := ⟨n, hn⟩
    have hgn : g n = solutionOp f T x₀ y lam (P.node idx.castSucc) := by
      simp [g, hn.le, idx]
    have hgn1 : g (n + 1) = solutionOp f T x₀ y lam (P.node idx.succ) := by
      simp [g, hn, idx]
    rw [hgn1, hgn, show n = idx.val from rfl, residualDeepONetStepOp_lt, hstep_sum idx,
      localSolutionOp_def]
    have hsub := solutionOp_subinterval_eq f P idx x₀ y lam hf_cont hf_lip
      ⟨P.stepSize_nonneg idx, le_rfl⟩
    have hnode_add : P.node idx.castSucc + P.stepSize idx = P.node idx.succ := by
      rw [P.stepSize_def, add_sub_cancel]
    rw [hnode_add] at hsub
    exact hsub
  have hpref := scheme_prefix_eq (residualDeepONetStepOp approxOp D P S y lam) x₀ g hg0 hstep
    k.val (Nat.lt_succ_iff.mp k.isLt)
  rw [residualDeepONetScheme, hpref]
  simp [g, Nat.lt_succ_iff.mp k.isLt]

/-- Exact trajectory recovery for `residualDeepONetScheme`: when `approxOp` matches the approximate
model local operator `approxModelLocalOp fApprox` and `D` matches the residual operator
`residualOp f fApprox`, `residualDeepONetScheme` recovers `solutionOp f T x₀ y lam` at every
partition node `t_k`. -/
theorem residualDeepONetScheme_eq_solutionOp_of_exact
    {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h K : ℝ}
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (happrox_exact : ∀ n : Fin P.numSteps, ∀ z : EuclideanSpace ℝ (Fin nx),
      approxOp n.val z =
        approxModelLocalOp fApprox (P.stepSize n) z (fun s ↦ y (P.node n.castSucc + s))
          lam (P.stepSize n))
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (hres_exact : ∀ n : Fin P.numSteps, ∀ z : EuclideanSpace ℝ (Fin nx),
      D.eval z (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
        (S n).loc lam (P.stepSize n) =
        residualOp f fApprox (P.stepSize n) z (fun s ↦ y (P.node n.castSucc + s))
          lam (P.stepSize n))
    (k : Fin (P.numSteps + 1)) :
    residualDeepONetScheme approxOp D P S x₀ y lam k.val =
      solutionOp f T x₀ y lam (P.node k) := by
  refine residualDeepONetScheme_eq_solutionOp_of_step_sum f P S x₀ y lam hf_cont hf_lip
    approxOp D (fun n z ↦ ?_) k
  rw [happrox_exact n z, hres_exact n z, ← localSolutionOp_eq_approx_add_residual]

end ResidualScheme

end Papers.arxiv_2301_12538
