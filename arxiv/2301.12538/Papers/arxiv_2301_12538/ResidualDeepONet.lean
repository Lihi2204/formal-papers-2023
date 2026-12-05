module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Moya, Guang Lin, Tianqiao Zhao,
   Meng Yue, and Amirhossein Mollaali, "On Approximating the Dynamic Response of Synchronous
   Generators via Operator Learning: A Step Towards Building Deep Operator-based Power Grid
   Simulators", arXiv:2301.12538 (v1), https://arxiv.org/abs/2301.12538. Original paper
   copyright (c) 2023-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2301_12538.NonautonomousODE
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Residual DeepONet and Data Aggregation (DAgger) for Synchronous Generators

This module formalizes under standard Lean axioms the residual Deep Operator Network
(residual DeepONet) architecture, recursive numerical time-stepping scheme, and iterative Data
Aggregation (DAgger) algorithm from Sections 4.1–4.2 and Section 5 of Moya, Lin, Zhao, Yue, and
Mollaali (*On Approximating the Dynamic Response of Synchronous Generators via Operator Learning: A
Step Towards Building Deep Operator-based Power Grid Simulators*, `arXiv:2301.12538v1`):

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
   `approxOp` with a trained residual `LocalDeepONet`, specialization to direct and incremental
   DeepONet schemes, and exact trajectory recovery (`residualDeepONetScheme_eq_solutionOp_of_exact`)
   at all partition nodes.
4. **Iterative Data Aggregation (`collectRolloutSamples`, `daggerIteration`, `daggerAggregate`)**:
   rollout collection and `nIter`-step dataset aggregation (Algorithm 3) for both direct and
   residual DeepONet rollouts, together with step monotonicity, subset inclusion, initial-data
   retention, cardinality monotonicity, rollout membership (`mem_daggerAggregate_of_rollout`),
   and ground-truth oracle label preservation (`daggerAggregate_labels_exact`).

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
- **Residual DeepONet numerical scheme**: `residualDeepONetStepOp`, `residualDeepONetStepOp_lt`,
  `residualDeepONetStepOp_of_le`, `residualDeepONetStepOp_zero_approx_lt`,
  `residualDeepONetStepOp_id_approx_lt`, `residualDeepONetScheme`, `residualDeepONetScheme_zero`,
  `residualDeepONetScheme_succ`, `residualDeepONetScheme_zero_approx`,
  `residualDeepONetScheme_id_approx`, `residualDeepONetScheme_eq_solutionOp_of_step_sum`,
  `residualDeepONetScheme_eq_solutionOp_of_exact`.
- **Data Aggregation (DAgger)**: `stepRolloutSample`, `collectStepRolloutSamples`,
  `stepDaggerIteration`, `stepDaggerAggregate`, `rolloutSample`, `collectRolloutSamples`,
  `rolloutSample_mem_collectRolloutSamples`, `collectRolloutSamples_labels_exact`,
  `daggerIteration`, `daggerAggregate`, `daggerAggregate_zero`, `daggerAggregate_succ`,
  `daggerAggregate_subset_succ`, `daggerAggregate_mono`, `init_subset_daggerAggregate`,
  `card_daggerAggregate_mono`, `mem_daggerAggregate_of_rollout`, `daggerAggregate_labels_exact`,
  `eval_eq_oracleOp_of_daggerAggregate_loss_eq_zero`, `residualRolloutSample`,
  `collectResidualRolloutSamples`, `residualDaggerIteration`, `residualDaggerAggregate`,
  `residualDaggerAggregate_mono`, `mem_residualDaggerAggregate_of_rollout`,
  `residualDaggerAggregate_labels_exact`.
- **Non-vacuity witnesses**: `exists_nontrivial_residualOp_and_daggerAggregate`.

## Source correspondence

- Section 4.1 (*The Residual DeepONet Design*): `approxModelLocalOp`, `residualOp`,
  `localSolutionOp_eq_approx_add_residual`, `residualOp_eq_integral`, `ResidualSample`,
  `residualTrainingLoss`.
- Section 4.2 (*Predicting the Dynamic Response over `[0, T]`* / Algorithm 2):
  `residualDeepONetStepOp`, `residualDeepONetScheme`,
  `residualDeepONetScheme_eq_solutionOp_of_exact`.
- Section 5 (*The Data Aggregation (DAgger) Algorithm* / Algorithm 3): `rolloutSample`,
  `collectRolloutSamples`, `daggerIteration`, `daggerAggregate`, `daggerAggregate_subset_succ`,
  `daggerAggregate_mono`, `init_subset_daggerAggregate`, `card_daggerAggregate_mono`,
  `mem_daggerAggregate_of_rollout`, `daggerAggregate_labels_exact`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12538

/-! ### 1. Approximate Mathematical Model and Residual Operator -/

section ResidualOperator

variable {nx ny np : ℕ}

/-- Local solution operator `\tilde{G}_{\mathrm{approx}}(z, y_{\mathrm{local}}, \lambda)(\tau)`
of the approximate nonautonomous IVP
`x'(s) = f_{\mathrm{approx}}(x(s), y_{\mathrm{local}}(s); \lambda)` on `[0, h_n]` starting from
state `z`. -/
noncomputable def approxModelLocalOp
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
noncomputable def residualOp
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
def residualTarget (s : ResidualSample nx ny m np) : EuclideanSpace ℝ (Fin nx) :=
  s.trueState - s.approxState

/-- Definitional expansion of `ResidualSample.residualTarget`. -/
lemma residualTarget_def (s : ResidualSample nx ny m np) :
    s.residualTarget = s.trueState - s.approxState := rfl

/-- Convert a `ResidualSample` into a `TrainingSample` whose target is `s.residualTarget`. -/
def toTrainingSample (s : ResidualSample nx ny m np) : TrainingSample nx ny m np where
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
exact local flow of `f` and the approximate model flow of `fApprox`. -/
noncomputable def ofOperators {T h : ℝ}
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (n : Fin P.numSteps) (z : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    ResidualSample nx ny m np where
  state := z
  sensorValues := flattenSensors (sampleSensors S y (P.node n.castSucc))
  sensorLocs := S.loc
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
    (P : TimePartition T h) (S : SensorDiscretization m h)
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
noncomputable def residualTrainingLoss {nx ny m np q N : ℕ} {withSensorLocs : Bool}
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
  rw [residualTrainingLoss, deepONetTrainingLoss_def]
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

/-- Single-step update operator for the residual DeepONet numerical scheme: at active partition
step `n < P.numSteps`, combines the approximate model step `approxOp n z` with the trained residual
DeepONet correction `D.eval z yFlat S.loc lam h_n`. -/
def residualDeepONetStepOp {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : SensorDiscretization m h) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : ℕ) (z : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nx) :=
  if hn : n < P.numSteps then
    let idx : Fin P.numSteps := ⟨n, hn⟩
    approxOp n z +
      D.eval z (flattenSensors (sampleSensors S y (P.node idx.castSucc)))
        S.loc lam (P.stepSize idx)
  else
    z

/-- Unfolding of `residualDeepONetStepOp` at an active partition step `n : Fin P.numSteps`. -/
@[simp]
theorem residualDeepONetStepOp_lt {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : SensorDiscretization m h) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : Fin P.numSteps)
    (z : EuclideanSpace ℝ (Fin nx)) :
    residualDeepONetStepOp approxOp D P S y lam n.val z =
      approxOp n.val z +
        D.eval z (flattenSensors (sampleSensors S y (P.node n.castSucc)))
          S.loc lam (P.stepSize n) := by
  rw [residualDeepONetStepOp, dite_eq_left n.isLt]

/-- Past the partition horizon (`P.numSteps ≤ n`), `residualDeepONetStepOp` acts as the
identity. -/
theorem residualDeepONetStepOp_of_le {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : SensorDiscretization m h) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) {n : ℕ} (hn : P.numSteps ≤ n)
    (z : EuclideanSpace ℝ (Fin nx)) :
    residualDeepONetStepOp approxOp D P S y lam n z = z := by
  rw [residualDeepONetStepOp, dite_eq_right (Nat.not_lt.mpr hn)]

/-- At active partition steps `n : Fin P.numSteps`, `residualDeepONetStepOp` with zero approximate
model (`approxOp = 0`) coincides with `deepONetStepOp`. -/
theorem residualDeepONetStepOp_zero_approx_lt {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : SensorDiscretization m h) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : Fin P.numSteps)
    (z : EuclideanSpace ℝ (Fin nx)) :
    residualDeepONetStepOp (fun _ _ ↦ 0) D P S y lam n.val z =
      deepONetStepOp D P S y lam n.val z := by
  rw [residualDeepONetStepOp_lt, deepONetStepOp_lt, zero_add]

/-- At active partition steps `n : Fin P.numSteps`, `residualDeepONetStepOp` with identity
approximate model (`approxOp _ z = z`) coincides with `incrementalDeepONetStepOp`. -/
theorem residualDeepONetStepOp_id_approx_lt {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : SensorDiscretization m h) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : Fin P.numSteps)
    (z : EuclideanSpace ℝ (Fin nx)) :
    residualDeepONetStepOp (fun _ z ↦ z) D P S y lam n.val z =
      incrementalDeepONetStepOp D P S y lam n.val z := by
  rw [residualDeepONetStepOp_lt, incrementalDeepONetStepOp_lt]

/-- Recursive residual DeepONet numerical time-stepping scheme on partition `P` starting from `x₀`
with approximate model solver `approxOp` and trained residual DeepONet `D`. -/
def residualDeepONetScheme {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : SensorDiscretization m h) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    ℕ → EuclideanSpace ℝ (Fin nx) :=
  deepONetScheme (residualDeepONetStepOp approxOp D P S y lam) x₀

/-- Initial condition `residualDeepONetScheme approxOp D P S x₀ y lam 0 = x₀`. -/
@[simp, grind =]
theorem residualDeepONetScheme_zero {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : SensorDiscretization m h) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    residualDeepONetScheme approxOp D P S x₀ y lam 0 = x₀ :=
  deepONetScheme_zero _ x₀

/-- Recursive step equation for `residualDeepONetScheme`. -/
@[simp, grind =]
theorem residualDeepONetScheme_succ {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : SensorDiscretization m h) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) (n : ℕ) :
    residualDeepONetScheme approxOp D P S x₀ y lam (n + 1) =
      residualDeepONetStepOp approxOp D P S y lam n
        (residualDeepONetScheme approxOp D P S x₀ y lam n) :=
  deepONetScheme_succ _ x₀ n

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
    (S : SensorDiscretization m h) (x₀ : EuclideanSpace ℝ (Fin nx))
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
    (S : SensorDiscretization m h) (x₀ : EuclideanSpace ℝ (Fin nx))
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
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (hstep_sum : ∀ n : Fin P.numSteps, ∀ z : EuclideanSpace ℝ (Fin nx),
      approxOp n.val z +
        D.eval z (flattenSensors (sampleSensors S y (P.node n.castSucc)))
          S.loc lam (P.stepSize n) =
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
    (P : TimePartition T h) (S : SensorDiscretization m h)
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
      D.eval z (flattenSensors (sampleSensors S y (P.node n.castSucc)))
        S.loc lam (P.stepSize n) =
        residualOp f fApprox (P.stepSize n) z (fun s ↦ y (P.node n.castSucc + s))
          lam (P.stepSize n))
    (k : Fin (P.numSteps + 1)) :
    residualDeepONetScheme approxOp D P S x₀ y lam k.val =
      solutionOp f T x₀ y lam (P.node k) := by
  refine residualDeepONetScheme_eq_solutionOp_of_step_sum f P S x₀ y lam hf_cont hf_lip
    approxOp D (fun n z ↦ ?_) k
  rw [happrox_exact n z, hres_exact n z, ← localSolutionOp_eq_approx_add_residual]

end ResidualScheme

/-! ### 4. Data Aggregation (DAgger) Algorithm and Mathematical Invariants -/

section DAgger

variable
  {nx ny m np q nRollout : ℕ} {withSensorLocs : Bool} {T h : ℝ}

/-- Single visited rollout sample along an arbitrary rollout step operator `stepOp` at rollout
index `r` and partition step `n`, labeled by the ground-truth oracle operator `oracleOp`. -/
noncomputable def stepRolloutSample
    (stepOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))
    (r : Fin nRollout) (n : Fin P.numSteps) :
    TrainingSample nx ny m np :=
  let xTraj := deepONetScheme (stepOp r) (x₀s r)
  let yFlat := flattenSensors (sampleSensors S (ys r) (P.node n.castSucc))
  { state := xTraj n.val
    sensorValues := yFlat
    sensorLocs := S.loc
    params := lams r
    stepSize := P.stepSize n
    target := oracleOp (xTraj n.val) yFlat S.loc (lams r) (P.stepSize n) }

/-- Finite dataset of all rollout samples visited across `nRollout` trajectories and `P.numSteps`
partition steps under `stepOp`, labeled with `oracleOp`. -/
noncomputable def collectStepRolloutSamples
    (stepOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx)) :
    Finset (TrainingSample nx ny m np) := by
  classical
  exact Finset.univ.image fun rn : Fin nRollout × Fin P.numSteps ↦
    stepRolloutSample stepOp x₀s ys lams P S oracleOp rn.1 rn.2

private lemma stepRolloutSample_mem_collectStepRolloutSamples
    (stepOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))
    (r : Fin nRollout) (n : Fin P.numSteps) :
    stepRolloutSample stepOp x₀s ys lams P S oracleOp r n ∈
      collectStepRolloutSamples stepOp x₀s ys lams P S oracleOp := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (r, n))

private lemma collectStepRolloutSamples_labels_exact
    (stepOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx)) :
    ∀ s ∈ collectStepRolloutSamples stepOp x₀s ys lams P S oracleOp,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize := by
  classical
  intro s hs
  rcases Finset.mem_image.mp hs with ⟨rn, _, rfl⟩
  rfl

/-- Single rollout sample generated by a trained `LocalDeepONet` `D` at rollout `r` and partition
step `n`, labeled by the ground-truth operator `oracleOp`. -/
noncomputable def rolloutSample
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))
    (r : Fin nRollout) (n : Fin P.numSteps) :
    TrainingSample nx ny m np :=
  stepRolloutSample (fun r ↦ deepONetStepOp D P S (ys r) (lams r))
    x₀s ys lams P S oracleOp r n

/-- Collect the finite dataset `Finset (TrainingSample nx ny m np)` of all rollout points
`(x_r(t_n), \tilde{y}_{m,r}^n, d, \lambda_r, h_n)` visited by rolling out the recursive scheme
with trained `LocalDeepONet` `D`, labeled by the ground-truth operator `oracleOp`. -/
noncomputable def collectRolloutSamples
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx)) :
    Finset (TrainingSample nx ny m np) :=
  collectStepRolloutSamples (fun r ↦ deepONetStepOp D P S (ys r) (lams r))
    x₀s ys lams P S oracleOp

/-- Every rollout sample `(r, n)` belongs to `collectRolloutSamples`. -/
theorem rolloutSample_mem_collectRolloutSamples
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))
    (r : Fin nRollout) (n : Fin P.numSteps) :
    rolloutSample D x₀s ys lams P S oracleOp r n ∈
      collectRolloutSamples D x₀s ys lams P S oracleOp :=
  stepRolloutSample_mem_collectStepRolloutSamples _ x₀s ys lams P S oracleOp r n

/-- Every sample returned by `collectRolloutSamples` carries the exact ground-truth label
assigned by `oracleOp`. -/
theorem collectRolloutSamples_labels_exact
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx)) :
    ∀ s ∈ collectRolloutSamples D x₀s ys lams P S oracleOp,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize :=
  collectStepRolloutSamples_labels_exact _ x₀s ys lams P S oracleOp

section Iteration

variable
  (stepOpOf : LocalDeepONet nx ny m np q withSensorLocs →
    Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
  (train : Finset (TrainingSample nx ny m np) →
    LocalDeepONet nx ny m np q withSensorLocs)
  (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
  (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
  (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
  (P : TimePartition T h) (S : SensorDiscretization m h)
  (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
    (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))

/-- Single DAgger aggregation step for a general rollout step-operator family `stepOpOf`. -/
noncomputable def stepDaggerIteration
    (D_train : Finset (TrainingSample nx ny m np)) :
    Finset (TrainingSample nx ny m np) := by
  classical
  exact D_train ∪
    collectStepRolloutSamples (stepOpOf (train D_train)) x₀s ys lams P S oracleOp

/-- Multi-step DAgger aggregation for a general rollout step-operator family `stepOpOf`. -/
noncomputable def stepDaggerAggregate
    (D_init : Finset (TrainingSample nx ny m np))
    (nIter : ℕ) : Finset (TrainingSample nx ny m np) :=
  Nat.rec D_init
    (fun _ acc ↦ stepDaggerIteration stepOpOf train x₀s ys lams P S oracleOp acc) nIter

private lemma stepDaggerAggregate_subset_succ
    (D_init : Finset (TrainingSample nx ny m np)) (k : ℕ) :
    stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init k ⊆
      stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init (k + 1) := by
  classical
  change stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init k ⊆
    stepDaggerIteration stepOpOf train x₀s ys lams P S oracleOp
      (stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init k)
  rw [stepDaggerIteration]
  exact Finset.subset_union_left

private lemma stepDaggerAggregate_mono
    (D_init : Finset (TrainingSample nx ny m np)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init k₁ ⊆
      stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init k₂ :=
  monotone_nat_of_le_succ
    (stepDaggerAggregate_subset_succ stepOpOf train x₀s ys lams P S oracleOp D_init) hk

private lemma mem_stepDaggerAggregate_of_rollout
    (D_init : Finset (TrainingSample nx ny m np))
    {k nIter : ℕ} (hk : k < nIter) (r : Fin nRollout) (n : Fin P.numSteps) :
    stepRolloutSample
      (stepOpOf
        (train (stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init k)))
      x₀s ys lams P S oracleOp r n ∈
      stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init nIter := by
  have hmem_succ :
      stepRolloutSample
        (stepOpOf
          (train (stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init k)))
        x₀s ys lams P S oracleOp r n ∈
        stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init (k + 1) := by
    classical
    change _ ∈ stepDaggerIteration stepOpOf train x₀s ys lams P S oracleOp
      (stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init k)
    rw [stepDaggerIteration]
    exact Finset.mem_union_right _
      (stepRolloutSample_mem_collectStepRolloutSamples _ x₀s ys lams P S oracleOp r n)
  exact stepDaggerAggregate_mono stepOpOf train x₀s ys lams P S oracleOp D_init hk hmem_succ

private lemma stepDaggerAggregate_labels_exact
    (D_init : Finset (TrainingSample nx ny m np))
    (hinit : ∀ s ∈ D_init,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize)
    (k : ℕ) :
    ∀ s ∈ stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init k,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize := by
  induction k with
  | zero => exact hinit
  | succ k ih =>
    intro s hs
    classical
    change s ∈ stepDaggerIteration stepOpOf train x₀s ys lams P S oracleOp
      (stepDaggerAggregate stepOpOf train x₀s ys lams P S oracleOp D_init k) at hs
    rw [stepDaggerIteration] at hs
    rcases Finset.mem_union.mp hs with hs_prev | hs_new
    · exact ih s hs_prev
    · exact collectStepRolloutSamples_labels_exact _ x₀s ys lams P S oracleOp s hs_new

end Iteration

section StandardDAgger

variable
  (train : Finset (TrainingSample nx ny m np) →
    LocalDeepONet nx ny m np q withSensorLocs)
  (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
  (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
  (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
  (P : TimePartition T h) (S : SensorDiscretization m h)
  (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
    (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))

/-- Single iteration of the Data Aggregation (DAgger) algorithm: given a training procedure `train`
producing a `LocalDeepONet` from the current dataset `D_train`, rolls out `nRollout` trajectories
and aggregates `D_train ∪ collectRolloutSamples (train D_train) x₀s ys lams P S oracleOp`. -/
noncomputable def daggerIteration
    (D_train : Finset (TrainingSample nx ny m np)) :
    Finset (TrainingSample nx ny m np) :=
  stepDaggerIteration (fun D r ↦ deepONetStepOp D P S (ys r) (lams r))
    train x₀s ys lams P S oracleOp D_train

/-- Multi-step iterative DAgger dataset aggregation starting from `D_init` and executing `nIter`
iterations via `Nat.rec`. -/
noncomputable def daggerAggregate
    (D_init : Finset (TrainingSample nx ny m np))
    (nIter : ℕ) : Finset (TrainingSample nx ny m np) :=
  stepDaggerAggregate (fun D r ↦ deepONetStepOp D P S (ys r) (lams r))
    train x₀s ys lams P S oracleOp D_init nIter

/-- At `0` iterations, `daggerAggregate` returns the initial training dataset `D_init`. -/
@[simp]
theorem daggerAggregate_zero
    (D_init : Finset (TrainingSample nx ny m np)) :
    daggerAggregate train x₀s ys lams P S oracleOp D_init 0 = D_init := rfl

/-- Recursive step relation for `daggerAggregate`. -/
@[simp]
theorem daggerAggregate_succ
    (D_init : Finset (TrainingSample nx ny m np)) (k : ℕ) :
    daggerAggregate train x₀s ys lams P S oracleOp D_init (k + 1) =
      daggerIteration train x₀s ys lams P S oracleOp
        (daggerAggregate train x₀s ys lams P S oracleOp D_init k) := rfl

/-- Single-step inclusion invariant of DAgger: the aggregated dataset at iteration `k` is a subset
of the dataset at iteration `k + 1`. -/
theorem daggerAggregate_subset_succ
    (D_init : Finset (TrainingSample nx ny m np)) (k : ℕ) :
    daggerAggregate train x₀s ys lams P S oracleOp D_init k ⊆
      daggerAggregate train x₀s ys lams P S oracleOp D_init (k + 1) :=
  stepDaggerAggregate_subset_succ _ train x₀s ys lams P S oracleOp D_init k

/-- Monotonicity of `daggerAggregate` with respect to iteration count: `k₁ ≤ k₂` implies
`daggerAggregate ... k₁ ⊆ daggerAggregate ... k₂`. -/
theorem daggerAggregate_mono
    (D_init : Finset (TrainingSample nx ny m np)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    daggerAggregate train x₀s ys lams P S oracleOp D_init k₁ ⊆
      daggerAggregate train x₀s ys lams P S oracleOp D_init k₂ :=
  stepDaggerAggregate_mono _ train x₀s ys lams P S oracleOp D_init hk

/-- Retention of initial training data across all iterations of DAgger:
`D_init ⊆ daggerAggregate ... k`. -/
theorem init_subset_daggerAggregate
    (D_init : Finset (TrainingSample nx ny m np)) (k : ℕ) :
    D_init ⊆ daggerAggregate train x₀s ys lams P S oracleOp D_init k :=
  daggerAggregate_mono train x₀s ys lams P S oracleOp D_init (Nat.zero_le k)

/-- Monotonicity of dataset cardinality across DAgger iterations:
`k₁ ≤ k₂ → (daggerAggregate ... k₁).card ≤ (daggerAggregate ... k₂).card`. -/
theorem card_daggerAggregate_mono
    (D_init : Finset (TrainingSample nx ny m np)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (daggerAggregate train x₀s ys lams P S oracleOp D_init k₁).card ≤
      (daggerAggregate train x₀s ys lams P S oracleOp D_init k₂).card :=
  Finset.card_le_card (daggerAggregate_mono train x₀s ys lams P S oracleOp D_init hk)

/-- Every sample generated by any rollout `r : Fin nRollout` at step `n : Fin P.numSteps` during
iteration `k < nIter` is retained in the final aggregated dataset `daggerAggregate ... nIter`. -/
theorem mem_daggerAggregate_of_rollout
    (D_init : Finset (TrainingSample nx ny m np))
    {k nIter : ℕ} (hk : k < nIter) (r : Fin nRollout) (n : Fin P.numSteps) :
    rolloutSample (train (daggerAggregate train x₀s ys lams P S oracleOp D_init k))
      x₀s ys lams P S oracleOp r n ∈
      daggerAggregate train x₀s ys lams P S oracleOp D_init nIter :=
  mem_stepDaggerAggregate_of_rollout (fun D r ↦ deepONetStepOp D P S (ys r) (lams r))
    train x₀s ys lams P S oracleOp D_init hk r n

/-- Label consistency invariant of DAgger: if every sample in `D_init` carries the ground-truth
label assigned by `oracleOp`, then every sample in `daggerAggregate ... k` carries the exact
ground-truth label assigned by `oracleOp`. -/
theorem daggerAggregate_labels_exact
    (D_init : Finset (TrainingSample nx ny m np))
    (hinit : ∀ s ∈ D_init,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize)
    (k : ℕ) :
    ∀ s ∈ daggerAggregate train x₀s ys lams P S oracleOp D_init k,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize :=
  stepDaggerAggregate_labels_exact _ train x₀s ys lams P S oracleOp D_init hinit k

/-- If `D` achieves zero empirical training loss on an indexed enumeration of
`daggerAggregate ... k` and `D_init` is labeled by `oracleOp`, then `D.eval` matches `oracleOp` on
every sample in `daggerAggregate ... k`. -/
theorem eval_eq_oracleOp_of_daggerAggregate_loss_eq_zero
    {N : ℕ} (D_init : Finset (TrainingSample nx ny m np))
    (hinit : ∀ s ∈ D_init,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize)
    (k : ℕ) (hN : 0 < N) (samples : Fin N → TrainingSample nx ny m np)
    (hrange : ∀ s ∈ daggerAggregate train x₀s ys lams P S oracleOp D_init k,
      ∃ j : Fin N, samples j = s)
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (hloss : deepONetTrainingLoss samples D = 0) :
    ∀ s ∈ daggerAggregate train x₀s ys lams P S oracleOp D_init k,
      D.eval s.state s.sensorValues s.sensorLocs s.params s.stepSize =
        oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize := by
  intro s hs
  obtain ⟨j, hj⟩ := hrange s hs
  have hmatch := (deepONetTrainingLoss_eq_zero_iff hN samples D).mp hloss j
  rw [hj] at hmatch
  exact hmatch.trans
    (daggerAggregate_labels_exact train x₀s ys lams P S oracleOp D_init hinit k s hs)

end StandardDAgger

/-- Single rollout sample generated by the residual DeepONet numerical scheme with approximate
operator `approxOp` and trained residual DeepONet `D`, labeled by `oracleOp`. -/
noncomputable def residualRolloutSample
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))
    (r : Fin nRollout) (n : Fin P.numSteps) :
    TrainingSample nx ny m np :=
  stepRolloutSample (fun r ↦ residualDeepONetStepOp approxOp D P S (ys r) (lams r))
    x₀s ys lams P S oracleOp r n

/-- Collect the finite dataset of rollout points visited by the residual DeepONet numerical scheme
with approximate operator `approxOp` and trained residual DeepONet `D`, labeled by `oracleOp`. -/
noncomputable def collectResidualRolloutSamples
    (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (P : TimePartition T h) (S : SensorDiscretization m h)
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx)) :
    Finset (TrainingSample nx ny m np) :=
  collectStepRolloutSamples (fun r ↦ residualDeepONetStepOp approxOp D P S (ys r) (lams r))
    x₀s ys lams P S oracleOp

section ResidualDAgger

variable
  (approxOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
  (train : Finset (TrainingSample nx ny m np) →
    LocalDeepONet nx ny m np q withSensorLocs)
  (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
  (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny))
  (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
  (P : TimePartition T h) (S : SensorDiscretization m h)
  (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
    (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))

/-- Single DAgger iteration using the residual DeepONet rollout scheme. -/
noncomputable def residualDaggerIteration
    (D_train : Finset (TrainingSample nx ny m np)) :
    Finset (TrainingSample nx ny m np) :=
  stepDaggerIteration (fun D r ↦ residualDeepONetStepOp approxOp D P S (ys r) (lams r))
    train x₀s ys lams P S oracleOp D_train

/-- Multi-step iterative DAgger aggregation using the residual DeepONet rollout scheme. -/
noncomputable def residualDaggerAggregate
    (D_init : Finset (TrainingSample nx ny m np))
    (nIter : ℕ) : Finset (TrainingSample nx ny m np) :=
  stepDaggerAggregate (fun D r ↦ residualDeepONetStepOp approxOp D P S (ys r) (lams r))
    train x₀s ys lams P S oracleOp D_init nIter

/-- Monotonicity of `residualDaggerAggregate` with respect to iteration count. -/
theorem residualDaggerAggregate_mono
    (D_init : Finset (TrainingSample nx ny m np)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    residualDaggerAggregate approxOp train x₀s ys lams P S oracleOp D_init k₁ ⊆
      residualDaggerAggregate approxOp train x₀s ys lams P S oracleOp D_init k₂ :=
  stepDaggerAggregate_mono _ train x₀s ys lams P S oracleOp D_init hk

/-- Every sample generated by any residual rollout `r` at step `n` during iteration `k < nIter`
lies in `residualDaggerAggregate ... nIter`. -/
theorem mem_residualDaggerAggregate_of_rollout
    (D_init : Finset (TrainingSample nx ny m np))
    {k nIter : ℕ} (hk : k < nIter) (r : Fin nRollout) (n : Fin P.numSteps) :
    residualRolloutSample approxOp
      (train
        (residualDaggerAggregate approxOp train x₀s ys lams P S oracleOp D_init k))
      x₀s ys lams P S oracleOp r n ∈
      residualDaggerAggregate approxOp train x₀s ys lams P S oracleOp D_init nIter :=
  mem_stepDaggerAggregate_of_rollout
    (fun D r ↦ residualDeepONetStepOp approxOp D P S (ys r) (lams r))
    train x₀s ys lams P S oracleOp D_init hk r n

/-- Label consistency invariant for `residualDaggerAggregate`. -/
theorem residualDaggerAggregate_labels_exact
    (D_init : Finset (TrainingSample nx ny m np))
    (hinit : ∀ s ∈ D_init,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize)
    (k : ℕ) :
    ∀ s ∈ residualDaggerAggregate approxOp train x₀s ys lams P S oracleOp D_init k,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize :=
  stepDaggerAggregate_labels_exact _ train x₀s ys lams P S oracleOp D_init hinit k

end ResidualDAgger

end DAgger

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

private def witnessBranchLayer : NeuralNetwork.AffineLayer 4 1 :=
  ⟨Matrix.of fun _ j ↦ if j.val = 1 then 1 else 0, 0⟩

private def witnessTrunkLayer : NeuralNetwork.AffineLayer 1 1 :=
  ⟨Matrix.of fun _ _ ↦ 1, 0⟩

private noncomputable def witnessResidualNet : LocalDeepONet 1 1 1 1 1 true where
  net :=
    ⟨⟨4, 1, NeuralNetwork.ANNChain.single witnessBranchLayer⟩,
     ⟨1, 1, NeuralNetwork.ANNChain.single witnessTrunkLayer⟩,
     rfl, rfl, rfl, rfl⟩
  act := id

private lemma witnessResidualNet_eval_apply
    (x yFlat : EuclideanSpace ℝ (Fin 1)) (locs : Fin 1 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 1)) (hn : ℝ) :
    witnessResidualNet.eval x yFlat locs lam hn 0 = yFlat 0 * hn := by
  have hpair : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin 1) := rfl
  rw [LocalDeepONet.eval_apply, Fin.sum_univ_one, hpair]
  have henc1 : encodeBranchInput (ny := 1) true x yFlat locs lam 1 = yFlat 0 := by
    have h1 : (1 : Fin 4) = Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd 1 (0 : Fin 1))) := rfl
    rw [h1, encodeBranchInput_true, Fin.append_left, Fin.append_left, Fin.append_right]
  have hb : witnessResidualNet.net.branchEval id
      (encodeBranchInput (ny := 1) true x yFlat locs lam) 0 = yFlat 0 := by
    simp [DeepOperator.DeepONet.branchEval_def, witnessResidualNet, witnessBranchLayer,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, henc1]
  have ht : witnessResidualNet.net.trunkEval id
      (WithLp.toLp 2 fun _ : Fin 1 ↦ hn) 0 = hn := by
    simp [DeepOperator.DeepONet.trunkEval_def, witnessResidualNet, witnessTrunkLayer,
      Matrix.mulVec, dotProduct]
  have hact : witnessResidualNet.act = id := rfl
  rw [hact, hb, ht]

/-- Non-vacuity witness establishing that for concrete nonautonomous vector fields `f ≠ fApprox`
with constant unit forcing `y(t) = 1`:
1. `residualOp f fApprox` is strictly nonzero (`residualOp ≠ 0`);
2. `residualDeepONetScheme` with an explicit `LocalDeepONet` recovers `solutionOp` exactly at all
   partition nodes; and
3. `daggerAggregate` strictly expands the training dataset
   (`D_init.card < (daggerAggregate ... 1).card`) while preserving exact oracle labels. -/
theorem exists_nontrivial_residualOp_and_daggerAggregate :
    ∃ (f fApprox : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (P : TimePartition 1 1) (S : SensorDiscretization 1 1)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (y : ℝ → EuclideanSpace ℝ (Fin 1))
      (lam : EuclideanSpace ℝ (Fin 1))
      (approxOp : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (D : LocalDeepONet 1 1 1 1 1 true)
      (D_init : Finset (TrainingSample 1 1 1 1))
      (oracleOp : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1)),
      residualOp f fApprox 1 x₀ y lam 1 ≠ 0 ∧
      (∀ k : Fin (P.numSteps + 1),
        residualDeepONetScheme approxOp D P S x₀ y lam k.val =
          solutionOp f 1 x₀ y lam (P.node k)) ∧
      D_init.card <
        (daggerAggregate (fun _ ↦ D) (fun _ : Fin 1 ↦ x₀) (fun _ ↦ y) (fun _ ↦ lam)
          P S oracleOp D_init 1).card := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ yv _ ↦ yv
  let fApprox : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  let P : TimePartition 1 1 :=
    { numSteps := 1
      numSteps_pos := Nat.one_pos
      node := fun k ↦ (k.val : ℝ)
      node_zero := by simp
      node_last := Nat.cast_one
      node_lt_succ := fun n ↦ by simp
      stepSize_le := fun n ↦ by simp }
  let S : SensorDiscretization 1 1 :=
    { m_pos := Nat.one_pos
      loc := fun _ ↦ 0
      loc_nonneg := fun _ ↦ le_rfl
      loc_le := fun _ ↦ zero_le_one }
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  let lam : EuclideanSpace ℝ (Fin 1) := 0
  let approxOp : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ z ↦ z
  let oracleOp : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun z yFlat _ _ hn ↦ z + hn • yFlat
  have hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 1 ×ˢ Set.univ) := by fun_prop
  have hf_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ x₂,
      ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ 0 * ‖x₁ - x₂‖ := by
    intro s _ x₁ x₂; simp [f]
  have hfApprox_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ fApprox p.2 (y p.1) lam)
      (Set.Icc 0 1 ×ˢ Set.univ) := by fun_prop
  have hfApprox_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ x₂,
      ‖fApprox x₁ (y s) lam - fApprox x₂ (y s) lam‖ ≤ 0 * ‖x₁ - x₂‖ := by
    intro s _ x₁ x₂; simp [fApprox]
  have hsol_f : ∀ z : EuclideanSpace ℝ (Fin 1), ∀ hn : ℝ, 0 ≤ hn →
      localSolutionOp f hn z (fun _ ↦ WithLp.toLp 2 ![1]) lam hn =
        z + hn • WithLp.toLp 2 ![1] := by
    intro z hn hhn
    have hcont' : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ f p.2 (WithLp.toLp 2 ![1]) lam)
        (Set.Icc 0 hn ×ˢ Set.univ) := by fun_prop
    have hlip' : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
        ‖f w₁ (WithLp.toLp 2 ![1]) lam - f w₂ (WithLp.toLp 2 ![1]) lam‖ ≤ 0 * ‖w₁ - w₂‖ := by
      intro s _ w₁ w₂; simp [f]
    have huniq := eq_localSolutionOp_of_hasDerivWithinAt f hhn z
      (fun _ ↦ WithLp.toLp 2 ![1]) lam hcont' hlip'
      (w := fun τ ↦ z + τ • WithLp.toLp 2 ![1]) (by simp)
      (fun τ _ ↦ by
        simpa [f] using
          (((hasDerivAt_id τ).smul_const (WithLp.toLp 2 ![1])).const_add z).hasDerivWithinAt)
    exact (huniq ⟨hhn, le_rfl⟩).symm
  have hsol_approx : ∀ z : EuclideanSpace ℝ (Fin 1), ∀ hn : ℝ, 0 ≤ hn →
      approxModelLocalOp fApprox hn z (fun _ ↦ WithLp.toLp 2 ![1]) lam hn = z := by
    intro z hn hhn
    have hcont' : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ fApprox p.2 (WithLp.toLp 2 ![1]) lam)
        (Set.Icc 0 hn ×ˢ Set.univ) := by fun_prop
    have hlip' : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
        ‖fApprox w₁ (WithLp.toLp 2 ![1]) lam - fApprox w₂ (WithLp.toLp 2 ![1]) lam‖ ≤
          0 * ‖w₁ - w₂‖ := by
      intro s _ w₁ w₂; simp [fApprox]
    have huniq := eq_localSolutionOp_of_hasDerivWithinAt fApprox hhn z
      (fun _ ↦ WithLp.toLp 2 ![1]) lam hcont' hlip'
      (w := fun _ ↦ z) rfl (fun τ _ ↦ by simpa [fApprox] using hasDerivWithinAt_const τ _ z)
    rw [approxModelLocalOp_def]
    exact (huniq ⟨hhn, le_rfl⟩).symm
  refine ⟨f, fApprox, P, S, x₀, y, lam, approxOp, witnessResidualNet, ∅, oracleOp, ?_, ?_, ?_⟩
  · have hres1 : residualOp f fApprox 1 x₀ y lam 1 = WithLp.toLp 2 ![1] := by
      rw [residualOp_eq_sub_approx]
      have h1 : localSolutionOp f 1 x₀ y lam 1 = x₀ + (1 : ℝ) • WithLp.toLp 2 ![1] :=
        hsol_f x₀ 1 zero_le_one
      have h2 : approxModelLocalOp fApprox 1 x₀ y lam 1 = x₀ := hsol_approx x₀ 1 zero_le_one
      rw [h1, h2]
      simp [x₀]
    rw [hres1]
    intro hzero
    have hcoord : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by rw [hzero]; rfl
    have hone : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
    linarith
  · refine residualDeepONetScheme_eq_solutionOp_of_exact f fApprox P S x₀ y lam hf_cont hf_lip
      approxOp (fun n z ↦ (hsol_approx z (P.stepSize n) (P.stepSize_nonneg n)).symm)
      witnessResidualNet (fun n z ↦ ?_)
    have hstep1 : P.stepSize n = 1 := by
      rw [Fin.eq_zero n, P.stepSize_def]
      simp [P]
    have hy_eq : (fun s ↦ y (P.node n.castSucc + s)) = fun _ ↦ WithLp.toLp 2 ![1] := rfl
    rw [residualOp_eq_sub_approx, hy_eq, hstep1, hsol_f z 1 zero_le_one,
      hsol_approx z 1 zero_le_one, add_sub_cancel_left]
    ext i
    rw [Fin.eq_zero i, witnessResidualNet_eval_apply]
    have hyflat0 : flattenSensors (sampleSensors S y (P.node n.castSucc)) 0 = 1 := by
      have h0 : (0 : Fin (1 * 1)) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := rfl
      rw [h0, flattenSensors_finProdFinEquiv, sampleSensors_apply]
      rfl
    rw [hyflat0, one_mul]
    simp
  · classical
    rw [daggerAggregate_succ, daggerAggregate_zero, daggerIteration, stepDaggerIteration,
      Finset.empty_union, Finset.card_empty, Finset.card_pos]
    exact ⟨_, stepRolloutSample_mem_collectStepRolloutSamples _
      (fun _ : Fin 1 ↦ x₀) (fun _ ↦ y) (fun _ ↦ lam) P S oracleOp 0 ⟨0, Nat.one_pos⟩⟩

end NonVacuity

end Papers.arxiv_2301_12538
