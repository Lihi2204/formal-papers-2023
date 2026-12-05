/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Swati
Bhattacharya, K. V. S. Hari, and Yonina C. Eldar, "Unfolding for Joint Channel Estimation and Symbol
Detection in MIMO Communication Systems", arXiv:2308.08917 (v1), https://arxiv.org/abs/2308.08917v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2308_08917/README.md. -/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2308_08917.JEDADMM

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Deep-Unfolded JED-U-ADMM Architecture, Training Loss, and Parameter Sharing

Formalizes Section V and Section VI-B (Experiment 2) of `arXiv:2308.08917v1` (Bhattacharya, Hari,
and Eldar):

1. **Real-valued MIMO system model
   (`Papers.arxiv_2308_08917.UplinkRealization.pilotRx_realStack_eq`,
   `Papers.arxiv_2308_08917.UplinkRealization.dataRx_realStack_eq`,
   `Papers.arxiv_2308_08917.UplinkRealization.fullRx_realStack_eq`)**: recasts the complex
   uplink block-fading MIMO model into real block-stacked vectors and realified channel matrices.
2. **Real-valued scaled augmented Lagrangian (`Papers.arxiv_2308_08917.realJedScaledLagrangian`,
   `Papers.arxiv_2308_08917.realJedScaledLagrangianRepaired`,
   `Papers.arxiv_2308_08917.realJedScaledLagrangian_eq_jedScaledLagrangian_add`,
   `Papers.arxiv_2308_08917.realJedScaledLagrangian_erratum_witness`)**: formalizes the
   real-valued augmented Lagrangian and proves that keeping the complex regularization coefficient
   `σ_v^2 / σ_h^2` on `‖H̄‖_F^2` doubles the channel penalty because
   `‖H.realify‖_F^2 = 2 * ‖H‖_F^2`.
3. **JED-U-ADMM unfolded network (`Papers.arxiv_2308_08917.jedUAdmmInit`,
   `Papers.arxiv_2308_08917.jedUAdmmStep1`, `Papers.arxiv_2308_08917.jedUAdmmStep2`,
   `Papers.arxiv_2308_08917.jedUAdmmStep3`, `Papers.arxiv_2308_08917.jedUAdmmStep4`,
   `Papers.arxiv_2308_08917.jedUAdmmLayer`, `Papers.arxiv_2308_08917.jedUAdmmForward`,
   `Papers.arxiv_2308_08917.realPamHardSlice`, `Papers.arxiv_2308_08917.jedUAdmmDetect`,
   `Papers.arxiv_2308_08917.unstackComplex`)**: defines initialization, all four layer updates,
   `L`-layer forward propagation, entrywise `(-1, 1)` bounds for `tanh`, unique quadratic optimality
   of Steps 1 and 4, and hard-decision symbol recovery in `𝕊_β^{K × T_d}`.
4. **Relationship to JED-ADMM (`Papers.arxiv_2308_08917.jedUAdmmStep1_realify_eq`,
   `Papers.arxiv_2308_08917.realBoxClamp_realStack_eq`,
   `Papers.arxiv_2308_08917.jedUAdmmStep3_realStack_eq`,
   `Papers.arxiv_2308_08917.jedUAdmm_penalty_factor_two_erratum_witness`,
   `Papers.arxiv_2308_08917.jedUAdmmInit_not_realify_witness`)**: proves exact commutation of
   Steps 1–3 with complex-to-real lifting when `ρ_l = ρ / 2`, `α_l = 1`, and `tanh` is replaced by
   box clamping of radius `√β - 1`, while witnessing the `ρ_l = ρ` factor-of-two discrepancy on
   Step 1 and the higher-dimensional unconstrained real parameterization of `H̄ ∈ ℝ^{2N × 2K}` in
   initialization and Step 4.
5. **Training loss and parameter sharing (`Papers.arxiv_2308_08917.jedUAdmmLoss`,
   `Papers.arxiv_2308_08917.SharedUnfoldedWeights`,
   `Papers.arxiv_2308_08917.sharedUnfoldedWeightsEquiv`,
   `Papers.arxiv_2308_08917.unfoldedNetworkWeightsEquiv`)**: formalizes the Frobenius MSE
   backpropagation loss and explicit bijections establishing `L + 4` trainable parameters for
   shared-parameter JED-U-ADMM versus `4 * L` per-layer parameters (`4 * L + 1` including `γ_0`)
   for unshared JED-U-ADMM.

## Source correspondence

- `arXiv:2308.08917v1` (`doubleColumn_finalJournal_ver1.tex`), Section V
  (`\label{unfolded_proposed_approach}` and `\label{unfolded_JED_ADMM}`, lines 401–518) and
  Section VI-B Experiment 2 (`\label{sim_unfolded}`, lines 626–635):
  - Real-valued MIMO system model Eq. (20) (`\label{eq: real_systemModel}`, lines 409–428).
  - Real-valued scaled augmented Lagrangian Eq. (21) (`\label{eq: real_lagrangian_ADMM}`,
    lines 432–438).
  - JED-U-ADMM network architecture, initialization, Steps 1–4, and final hard slicing in
    Algorithm 3 (`\label{alg: JED-U-ADMM}`, lines 478–510) and Fig. 3
    (`\label{fig:blockDiag_DLJEDADMM}`, lines 460–465).
  - Training MSE loss $\mathbf{L}_\Theta = \|\overline{\mathbf{X}}_d -
    \tilde{\overline{\mathbf{X}}}_d^{(L)}\|_F^2$ (line 470).
  - Unshared ($4L$ layer weights plus $\gamma_0$) vs shared ($L + 4$ parameters) parameter
    architectures (lines 475, 512–516, and 626–635).

## Formalization Notes

- **Eq. (21) channel regularization factor of `2`**: Keeping the coefficient `σ_v^2 / σ_h^2` on
  `‖H̄‖_F^2` doubles the channel penalty relative to `jedScaledLagrangian` because
  `‖H.realify‖_F^2 = 2 * ‖H‖_F^2`
  (`Papers.arxiv_2308_08917.realJedScaledLagrangian_erratum_witness`). Halving the coefficient to
  `σ_v^2 / (2 * σ_h^2)` (`Papers.arxiv_2308_08917.realJedScaledLagrangianRepaired`) restores
  exact equality (`Papers.arxiv_2308_08917.realJedScaledLagrangianRepaired_eq`).
- **Line 457 penalty scaling factor of `2`**: Line 457 states that setting `ρ_l = σ_v^2 / σ_h^2`,
  `γ_l = σ_v^2 / σ_h^2`, `α_l = 1`, and replacing `tanh` with `𝒫_{∞, √β}` recovers Algorithm 2.
  Because Algorithm 2 Step 1 uses `ρ / 2` while Algorithm 3 Step 1 uses `ρ_l`, matching Algorithm 2
  with penalty `ρ` requires `ρ_l = ρ / 2` (alongside repaired projection radius `√β - 1`), as
  witnessed by `Papers.arxiv_2308_08917.jedUAdmm_penalty_factor_two_erratum_witness`. Moreover,
  optimizing `H̄` over all of `ℝ^{2N × 2K}` in initialization and Step 4 allows `4NK` real degrees
  of freedom rather than the `2NK`-dimensional image of `Matrix.realify`
  (`Papers.arxiv_2308_08917.jedUAdmmInit_not_realify_witness`).
- **Algorithm 3 Step 4 iterate notation (line 500)**: Line 500 omits the tilde on two of the
  three occurrences of `X̃̄_d^{(l)}`, whereas line 455 and Fig. 3 route the current-layer output
  `X̃̄_d^{(l)}` of Step 1 into
  Step 4; `Papers.arxiv_2308_08917.jedUAdmmStep4` uses `X_next` accordingly.

Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2308_08917

/-! ### Real-valued uplink MIMO system model -/

/-- Under linear channel consistency, the real-stacked pilot observation satisfies
`Ȳ_t = H̄ * X̄_t + V̄_t`. -/
theorem UplinkRealization.pilotRx_realStack_eq {N K T_t T_d : ℕ}
    (r : UplinkRealization N K T_t T_d) (hcons : r.IsConsistent) :
    r.pilotRx.realStack = r.channel.realify * r.pilotTx.realStack + r.pilotNoise.realStack := by
  obtain ⟨ht, _⟩ := (r.isConsistent_def).mp hcons
  rw [ht, Matrix.realStack_add, Matrix.realStack_mul]

/-- Under linear channel consistency, the real-stacked data observation satisfies
`Ȳ_d = H̄ * X̄_d + V̄_d`. -/
theorem UplinkRealization.dataRx_realStack_eq {N K T_t T_d : ℕ}
    (r : UplinkRealization N K T_t T_d) (hcons : r.IsConsistent) :
    r.dataRx.realStack = r.channel.realify * r.dataTx.realStack + r.dataNoise.realStack := by
  obtain ⟨_, hd⟩ := (r.isConsistent_def).mp hcons
  rw [hd, Matrix.realStack_add, Matrix.realStack_mul]

/-- Under linear channel consistency, the full real-stacked received block matrix satisfies
`Ȳ = H̄ * X̄ + V̄`. -/
theorem UplinkRealization.fullRx_realStack_eq {N K T_t T_d : ℕ}
    (r : UplinkRealization N K T_t T_d) (hcons : r.IsConsistent) :
    r.fullRx.realStack = r.channel.realify * r.fullTx.realStack + r.fullNoise.realStack := by
  rw [r.fullRx_eq hcons, Matrix.realStack_add, Matrix.realStack_mul]

/-! ### Real-valued augmented Lagrangian and channel regularization discrepancy -/

/-- Real-valued scaled augmented Lagrangian with unadjusted channel regularization weight
`σ_v^2 / σ_h^2` on `‖H̄‖_F^2`. -/
noncomputable def realJedScaledLagrangian {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (ρ : ℝ)
    (X_bar Z_bar dual_bar : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ)
    (H_bar : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ) : ℝ :=
  ‖obs.pilotRx.realStack - H_bar * obs.pilotTx.realStack‖ ^ 2 +
    ‖obs.dataRx.realStack - H_bar * X_bar‖ ^ 2 -
    (ρ / 2) * ‖dual_bar‖ ^ 2 +
    (ρ / 2) * ‖X_bar - Z_bar + dual_bar‖ ^ 2 +
    (obs.noiseVar / obs.channelVar) * ‖H_bar‖ ^ 2

/-- Definitional formula for `realJedScaledLagrangian`. -/
theorem realJedScaledLagrangian_def {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (ρ : ℝ)
    (X_bar Z_bar dual_bar : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ)
    (H_bar : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ) :
    realJedScaledLagrangian obs ρ X_bar Z_bar dual_bar H_bar =
      ‖obs.pilotRx.realStack - H_bar * obs.pilotTx.realStack‖ ^ 2 +
        ‖obs.dataRx.realStack - H_bar * X_bar‖ ^ 2 -
        (ρ / 2) * ‖dual_bar‖ ^ 2 +
        (ρ / 2) * ‖X_bar - Z_bar + dual_bar‖ ^ 2 +
        (obs.noiseVar / obs.channelVar) * ‖H_bar‖ ^ 2 := by rfl

/-- Repaired real-valued scaled augmented Lagrangian with halved channel regularization weight
`σ_v^2 / (2 * σ_h^2)` on `‖H̄‖_F^2` compensating for `‖H.realify‖_F^2 = 2 * ‖H‖_F^2`. -/
noncomputable def realJedScaledLagrangianRepaired {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (ρ : ℝ)
    (X_bar Z_bar dual_bar : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ)
    (H_bar : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ) : ℝ :=
  ‖obs.pilotRx.realStack - H_bar * obs.pilotTx.realStack‖ ^ 2 +
    ‖obs.dataRx.realStack - H_bar * X_bar‖ ^ 2 -
    (ρ / 2) * ‖dual_bar‖ ^ 2 +
    (ρ / 2) * ‖X_bar - Z_bar + dual_bar‖ ^ 2 +
    (obs.noiseVar / (2 * obs.channelVar)) * ‖H_bar‖ ^ 2

/-- Definitional formula for `realJedScaledLagrangianRepaired`. -/
theorem realJedScaledLagrangianRepaired_def {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (ρ : ℝ)
    (X_bar Z_bar dual_bar : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ)
    (H_bar : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ) :
    realJedScaledLagrangianRepaired obs ρ X_bar Z_bar dual_bar H_bar =
      ‖obs.pilotRx.realStack - H_bar * obs.pilotTx.realStack‖ ^ 2 +
        ‖obs.dataRx.realStack - H_bar * X_bar‖ ^ 2 -
        (ρ / 2) * ‖dual_bar‖ ^ 2 +
        (ρ / 2) * ‖X_bar - Z_bar + dual_bar‖ ^ 2 +
        (obs.noiseVar / (2 * obs.channelVar)) * ‖H_bar‖ ^ 2 := by rfl

/-- **Exact discrepancy between `realJedScaledLagrangian` and `jedScaledLagrangian`.**
Evaluating `realJedScaledLagrangian` at `(X_d.realStack, Z_d.realStack, dual.realStack, H.realify)`
exceeds `jedScaledLagrangian obs ρ X_d Z_d dual H` by `(obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2`
because `‖H.realify‖ ^ 2 = 2 * ‖H‖ ^ 2`. -/
theorem realJedScaledLagrangian_eq_jedScaledLagrangian_add {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (ρ : ℝ)
    (X_d Z_d dual : Matrix (Fin K) (Fin T_d) ℂ) (H : Matrix (Fin N) (Fin K) ℂ) :
    realJedScaledLagrangian obs ρ X_d.realStack Z_d.realStack dual.realStack H.realify =
      jedScaledLagrangian obs ρ X_d Z_d dual H +
        (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2 := by
  rw [realJedScaledLagrangian_def, jedScaledLagrangian_def, ← Matrix.realStack_mul,
    ← Matrix.realStack_sub, ← Matrix.realStack_mul, ← Matrix.realStack_sub,
    ← Matrix.realStack_sub, ← Matrix.realStack_add, Matrix.frobenius_norm_sq_realStack,
    Matrix.frobenius_norm_sq_realStack, Matrix.frobenius_norm_sq_realStack,
    Matrix.frobenius_norm_sq_realStack, Matrix.frobenius_norm_sq_realify]
  ring

/-- **Exact equivalence for `realJedScaledLagrangianRepaired`.** Halving the channel
regularization coefficient to `obs.noiseVar / (2 * obs.channelVar)` makes the real-domain
augmented Lagrangian identically equal to `jedScaledLagrangian` for all complex matrices. -/
theorem realJedScaledLagrangianRepaired_eq {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (ρ : ℝ)
    (X_d Z_d dual : Matrix (Fin K) (Fin T_d) ℂ) (H : Matrix (Fin N) (Fin K) ℂ) :
    realJedScaledLagrangianRepaired obs ρ X_d.realStack Z_d.realStack dual.realStack H.realify =
      jedScaledLagrangian obs ρ X_d Z_d dual H := by
  rw [realJedScaledLagrangianRepaired_def, jedScaledLagrangian_def, ← Matrix.realStack_mul,
    ← Matrix.realStack_sub, ← Matrix.realStack_mul, ← Matrix.realStack_sub,
    ← Matrix.realStack_sub, ← Matrix.realStack_add, Matrix.frobenius_norm_sq_realStack,
    Matrix.frobenius_norm_sq_realStack, Matrix.frobenius_norm_sq_realStack,
    Matrix.frobenius_norm_sq_realStack, Matrix.frobenius_norm_sq_realify]
  ring

/-- **Counterexample witness for the channel regularization factor of `2`.** On a `1 × 1`
observation with unit variances and `H = 1`, `realJedScaledLagrangian` exceeds
`jedScaledLagrangian` by `1`, whereas `realJedScaledLagrangianRepaired` matches identically. -/
theorem realJedScaledLagrangian_erratum_witness :
    let obs : UplinkObservation 1 1 1 1 := ⟨1, 1, 1, 1, 1⟩
    let H : Matrix (Fin 1) (Fin 1) ℂ := 1
    realJedScaledLagrangian obs 1 0 0 0 H.realify =
        jedScaledLagrangian obs 1 0 0 0 H + 1 ∧
      realJedScaledLagrangian obs 1 0 0 0 H.realify ≠
        jedScaledLagrangian obs 1 0 0 0 H ∧
      realJedScaledLagrangianRepaired obs 1 0 0 0 H.realify =
        jedScaledLagrangian obs 1 0 0 0 H := by
  intro obs H
  have hnorm : ‖H‖ ^ 2 = 1 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [H]
  have h1 := realJedScaledLagrangian_eq_jedScaledLagrangian_add obs 1 0 0 0 H
  have h2 := realJedScaledLagrangianRepaired_eq obs 1 0 0 0 H
  simp only [Matrix.realStack_zero] at h1 h2
  have hdiff : (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2 = 1 := by
    rw [hnorm]
    dsimp only [obs]
    norm_num
  rw [hdiff] at h1
  refine ⟨h1, ?_, h2⟩
  linarith

/-! ### Deep-unfolded JED-U-ADMM network definitions and properties -/

/-- Initial real-valued JED-U-ADMM state
`(Ȳ_t * X̄_t^T * (X̄_t * X̄_t^T + γ_0 * I_{2K})⁻¹, 0, 0, 0)`. -/
noncomputable def jedUAdmmInit {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (net : UnfoldedNetworkWeights L) :
    RealJedState N K T_d :=
  ⟨Matrix.frobeniusTwoBlockRightRidgeSol obs.pilotRx.realStack obs.pilotTx.realStack
      (0 : Matrix (Fin N ⊕ Fin N) (Fin 1) ℝ) (0 : Matrix (Fin K ⊕ Fin K) (Fin 1) ℝ)
      net.initReg,
    0, 0, 0⟩

/-- Closed-form matrix expression for `jedUAdmmInit`. -/
theorem jedUAdmmInit_def {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (net : UnfoldedNetworkWeights L) :
    jedUAdmmInit obs net =
      ⟨obs.pilotRx.realStack * obs.pilotTx.realStackᵀ *
          (obs.pilotTx.realStack * obs.pilotTx.realStackᵀ +
            net.initReg • (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ))⁻¹,
        0, 0, 0⟩ := by
  rw [jedUAdmmInit, Matrix.frobeniusTwoBlockRightRidgeSol_zero_right]
  rfl

/-- **Global optimality of the initial real channel estimate `(jedUAdmmInit obs net).channelEst`.**
For `0 < net.initReg`, `(jedUAdmmInit obs net).channelEst` is the unique global minimizer of
`H_bar ↦ ‖obs.pilotRx.realStack - H_bar * obs.pilotTx.realStack‖ ^ 2 +
  net.initReg * ‖H_bar‖ ^ 2`. -/
theorem isLeast_jedUAdmmInit {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (net : UnfoldedNetworkWeights L)
    (hgam : 0 < net.initReg) :
    IsLeast
      (Set.range fun H_bar : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ ↦
        ‖obs.pilotRx.realStack - H_bar * obs.pilotTx.realStack‖ ^ 2 +
          net.initReg * ‖H_bar‖ ^ 2)
      (‖obs.pilotRx.realStack - (jedUAdmmInit obs net).channelEst * obs.pilotTx.realStack‖ ^ 2 +
        net.initReg * ‖(jedUAdmmInit obs net).channelEst‖ ^ 2) := by
  have hleast := Matrix.isLeast_frobeniusTwoBlockRightRidgeObj obs.pilotRx.realStack
    obs.pilotTx.realStack (0 : Matrix (Fin N ⊕ Fin N) (Fin 1) ℝ)
    (0 : Matrix (Fin K ⊕ Fin K) (Fin 1) ℝ) hgam
  have hobj : (fun H_bar : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ ↦
      Matrix.frobeniusTwoBlockRightRidgeObj obs.pilotRx.realStack obs.pilotTx.realStack
        (0 : Matrix (Fin N ⊕ Fin N) (Fin 1) ℝ) (0 : Matrix (Fin K ⊕ Fin K) (Fin 1) ℝ)
        net.initReg H_bar) =
      (fun H_bar : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ ↦
        ‖obs.pilotRx.realStack - H_bar * obs.pilotTx.realStack‖ ^ 2 +
          net.initReg * ‖H_bar‖ ^ 2) := by
    funext H_bar
    rw [Matrix.frobeniusTwoBlockRightRidgeObj_def, Matrix.mul_zero, sub_zero, norm_zero,
      zero_pow two_ne_zero, add_zero]
  have hval := congrArg
    (fun f : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ → ℝ ↦ f (jedUAdmmInit obs net).channelEst)
    hobj
  rw [← hobj, ← hval]
  exact hleast

/-- Unfolded Step 1 primal symbol update:
`X̃̄_d^{(l)} = (H̃̄^{(l-1)T} * H̃̄^{(l-1)} + ρ_l * I)⁻¹ *
  (H̃̄^{(l-1)T} * Ȳ_d + ρ_l * (Z̃̄_d^{(l-1)} - Λ̃̄^{(l-1)}))`. -/
noncomputable def jedUAdmmStep1 {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (w : UnfoldedLayerWeights)
    (st : RealJedState N K T_d) : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ :=
  Matrix.frobeniusRidgeSol st.channelEst obs.dataRx.realStack (st.auxEst - st.dualEst) w.penalty

/-- Closed-form matrix expression for `jedUAdmmStep1`. -/
theorem jedUAdmmStep1_def {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (w : UnfoldedLayerWeights)
    (st : RealJedState N K T_d) :
    jedUAdmmStep1 obs w st =
      (st.channelEstᵀ * st.channelEst +
          w.penalty • (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ))⁻¹ *
        (st.channelEstᵀ * obs.dataRx.realStack + w.penalty • (st.auxEst - st.dualEst)) := by
  rw [jedUAdmmStep1, Matrix.frobeniusRidgeSol_def]
  rfl

private lemma realJedScaledLagrangian_eq_step1_obj {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (lam : ℝ) (st : RealJedState N K T_d)
    (X_bar : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    realJedScaledLagrangian obs (2 * lam) X_bar st.auxEst st.dualEst st.channelEst =
      (‖obs.pilotRx.realStack - st.channelEst * obs.pilotTx.realStack‖ ^ 2 -
          lam * ‖st.dualEst‖ ^ 2 + (obs.noiseVar / obs.channelVar) * ‖st.channelEst‖ ^ 2) +
        st.channelEst.frobeniusRidgeObj obs.dataRx.realStack (st.auxEst - st.dualEst)
          lam X_bar := by
  rw [realJedScaledLagrangian_def, Matrix.frobeniusRidgeObj_def,
    norm_sub_rev (st.channelEst * X_bar) obs.dataRx.realStack]
  have hnorm : ‖X_bar - (st.auxEst - st.dualEst)‖ ^ 2 = ‖X_bar - st.auxEst + st.dualEst‖ ^ 2 := by
    have hsub : X_bar - (st.auxEst - st.dualEst) = X_bar - st.auxEst + st.dualEst := by abel
    rw [hsub]
  rw [hnorm]
  ring

/-- **Global optimality of the unfolded primal symbol update.** For `0 < w.penalty`,
`jedUAdmmStep1 obs w st` is the unique global minimizer of
`X_bar ↦ realJedScaledLagrangian obs (2 * w.penalty) X_bar st.auxEst st.dualEst st.channelEst`. -/
theorem isLeast_jedUAdmmStep1 {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) {w : UnfoldedLayerWeights} (hw : 0 < w.penalty)
    (st : RealJedState N K T_d) :
    IsLeast
      (Set.range fun X_bar : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ ↦
        realJedScaledLagrangian obs (2 * w.penalty) X_bar st.auxEst st.dualEst st.channelEst)
      (realJedScaledLagrangian obs (2 * w.penalty) (jedUAdmmStep1 obs w st)
        st.auxEst st.dualEst st.channelEst) := by
  have hleast := Matrix.isLeast_frobeniusRidgeObj st.channelEst obs.dataRx.realStack
    (st.auxEst - st.dualEst) hw
  refine ⟨⟨jedUAdmmStep1 obs w st, rfl⟩, ?_⟩
  rintro _ ⟨X_bar, rfl⟩
  dsimp only
  rw [realJedScaledLagrangian_eq_step1_obj obs w.penalty st X_bar,
    realJedScaledLagrangian_eq_step1_obj obs w.penalty st (jedUAdmmStep1 obs w st), jedUAdmmStep1]
  have hle := hleast.2 ⟨X_bar, rfl⟩
  linarith

/-- Uniqueness of the unfolded primal symbol minimizer: for `0 < w.penalty`, `X_bar` attains the
global minimum of `X ↦ realJedScaledLagrangian obs (2 * w.penalty) X st.auxEst st.dualEst
st.channelEst` if and only if `X_bar = jedUAdmmStep1 obs w st`. -/
theorem jedUAdmmStep1_eq_iff {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) {w : UnfoldedLayerWeights} (hw : 0 < w.penalty)
    (st : RealJedState N K T_d) (X_bar : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    realJedScaledLagrangian obs (2 * w.penalty) X_bar st.auxEst st.dualEst st.channelEst =
        realJedScaledLagrangian obs (2 * w.penalty) (jedUAdmmStep1 obs w st)
          st.auxEst st.dualEst st.channelEst ↔
      X_bar = jedUAdmmStep1 obs w st := by
  rw [realJedScaledLagrangian_eq_step1_obj obs w.penalty st X_bar,
    realJedScaledLagrangian_eq_step1_obj obs w.penalty st (jedUAdmmStep1 obs w st),
    add_left_cancel_iff, jedUAdmmStep1]
  exact Matrix.frobeniusRidgeObj_eq_iff st.channelEst obs.dataRx.realStack
    (st.auxEst - st.dualEst) hw X_bar

/-- Unfolded Step 2 entrywise hyperbolic-tangent auxiliary update:
`Z̃̄_d^{(l)} = tanh((X̃̄_d^{(l)} + Λ̃̄^{(l-1)}) / |θ_l|)`. -/
noncomputable def jedUAdmmStep2 {K T_d : ℕ} (w : UnfoldedLayerWeights)
    (X_next dual_prev : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ :=
  Matrix.of fun a j ↦ Real.tanh ((X_next a j + dual_prev a j) / |w.temp|)

/-- Definitional formula for `jedUAdmmStep2`. -/
theorem jedUAdmmStep2_def {K T_d : ℕ} (w : UnfoldedLayerWeights)
    (X_next dual_prev : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    jedUAdmmStep2 w X_next dual_prev =
      Matrix.of fun a j ↦ Real.tanh ((X_next a j + dual_prev a j) / |w.temp|) := by rfl

/-- Entrywise evaluation of `jedUAdmmStep2`. -/
@[simp]
theorem jedUAdmmStep2_apply {K T_d : ℕ} (w : UnfoldedLayerWeights)
    (X_next dual_prev : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ)
    (a : Fin K ⊕ Fin K) (j : Fin T_d) :
    jedUAdmmStep2 w X_next dual_prev a j =
      Real.tanh ((X_next a j + dual_prev a j) / |w.temp|) := by rfl

/-- Every entry of `jedUAdmmStep2` lies strictly inside `(-1, 1)` (the interior of the `4`-QAM
interval). -/
theorem jedUAdmmStep2_abs_lt_one {K T_d : ℕ} (w : UnfoldedLayerWeights)
    (X_next dual_prev : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ)
    (a : Fin K ⊕ Fin K) (j : Fin T_d) :
    |jedUAdmmStep2 w X_next dual_prev a j| < 1 := by
  rw [jedUAdmmStep2_apply, abs_lt]
  set u : ℝ := (X_next a j + dual_prev a j) / |w.temp|
  refine ⟨?_, Real.tanh_lt_one u⟩
  have hneg : Real.tanh (-u) < 1 := Real.tanh_lt_one (-u)
  rw [Real.tanh_neg] at hneg
  linarith

/-- Odd symmetry of `jedUAdmmStep2`: negating both inputs negates the output. -/
theorem jedUAdmmStep2_neg {K T_d : ℕ} (w : UnfoldedLayerWeights)
    (X_next dual_prev : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    jedUAdmmStep2 w (-X_next) (-dual_prev) = -jedUAdmmStep2 w X_next dual_prev := by
  ext a j
  simp only [jedUAdmmStep2_apply, Matrix.neg_apply, ← neg_add, neg_div, Real.tanh_neg]

/-- Entrywise monotonicity of `jedUAdmmStep2` with respect to `X_next + dual_prev`. -/
theorem jedUAdmmStep2_mono {K T_d : ℕ} (w : UnfoldedLayerWeights)
    {X₁ X₂ dual₁ dual₂ : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ}
    (hle : ∀ a j, X₁ a j + dual₁ a j ≤ X₂ a j + dual₂ a j)
    (a : Fin K ⊕ Fin K) (j : Fin T_d) :
    jedUAdmmStep2 w X₁ dual₁ a j ≤ jedUAdmmStep2 w X₂ dual₂ a j := by
  simp only [jedUAdmmStep2_apply]
  exact Real.tanh_strictMono.monotone (div_le_div_of_nonneg_right (hle a j) (abs_nonneg w.temp))

/-- Unfolded Step 3 scaled dual update:
`Λ̃̄^{(l)} = Λ̃̄^{(l-1)} + α_l * (X̃̄_d^{(l)} - Z̃̄_d^{(l)})`. -/
def jedUAdmmStep3 {K T_d : ℕ} (w : UnfoldedLayerWeights)
    (X_next Z_next dual_prev : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ :=
  dual_prev + w.dualStep • (X_next - Z_next)

/-- Definitional formula for `jedUAdmmStep3`. -/
theorem jedUAdmmStep3_def {K T_d : ℕ} (w : UnfoldedLayerWeights)
    (X_next Z_next dual_prev : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    jedUAdmmStep3 w X_next Z_next dual_prev = dual_prev + w.dualStep • (X_next - Z_next) := by rfl

/-- Unfolded Step 4 MMSE channel update using the current-layer symbol estimate `X_next`:
`H̃̄^{(l)} = (Ȳ_t * X̄_t^T + Ȳ_d * X_next^T) *
  (X̄_t * X̄_t^T + X_next * X_next^T + γ_l * I_{2K})⁻¹`. -/
noncomputable def jedUAdmmStep4 {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (w : UnfoldedLayerWeights)
    (X_next : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ :=
  Matrix.frobeniusTwoBlockRightRidgeSol obs.pilotRx.realStack obs.pilotTx.realStack
    obs.dataRx.realStack X_next w.regWeight

/-- Closed-form matrix expression for `jedUAdmmStep4`. -/
theorem jedUAdmmStep4_def {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (w : UnfoldedLayerWeights)
    (X_next : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    jedUAdmmStep4 obs w X_next =
      (obs.pilotRx.realStack * obs.pilotTx.realStackᵀ + obs.dataRx.realStack * X_nextᵀ) *
        (obs.pilotTx.realStack * obs.pilotTx.realStackᵀ + X_next * X_nextᵀ +
          w.regWeight • (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ))⁻¹ := by
  rw [jedUAdmmStep4, Matrix.frobeniusTwoBlockRightRidgeSol_def]
  rfl

/-- **Global optimality of the unfolded channel update.** For `0 < w.regWeight`,
`jedUAdmmStep4 obs w X_next` is the unique global minimizer of the regularized real-domain
channel objective `H_bar ↦ ‖Ȳ_t - H_bar * X̄_t‖ ^ 2 + ‖Ȳ_d - H_bar * X_next‖ ^ 2 + w.regWeight *
‖H_bar‖ ^ 2`. -/
theorem isLeast_jedUAdmmStep4 {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) {w : UnfoldedLayerWeights} (hw : 0 < w.regWeight)
    (X_next : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    IsLeast
      (Set.range fun H_bar : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ ↦
        ‖obs.pilotRx.realStack - H_bar * obs.pilotTx.realStack‖ ^ 2 +
          ‖obs.dataRx.realStack - H_bar * X_next‖ ^ 2 + w.regWeight * ‖H_bar‖ ^ 2)
      (‖obs.pilotRx.realStack - jedUAdmmStep4 obs w X_next * obs.pilotTx.realStack‖ ^ 2 +
        ‖obs.dataRx.realStack - jedUAdmmStep4 obs w X_next * X_next‖ ^ 2 +
        w.regWeight * ‖jedUAdmmStep4 obs w X_next‖ ^ 2) :=
  Matrix.isLeast_frobeniusTwoBlockRightRidgeObj obs.pilotRx.realStack obs.pilotTx.realStack
    obs.dataRx.realStack X_next hw

/-- Uniqueness of the unfolded channel minimizer: for `0 < w.regWeight`, `H_bar` attains the
global minimum of `H ↦ ‖Ȳ_t - H * X̄_t‖ ^ 2 + ‖Ȳ_d - H * X_next‖ ^ 2 + w.regWeight * ‖H‖ ^ 2` if
and only if `H_bar = jedUAdmmStep4 obs w X_next`. -/
theorem jedUAdmmStep4_eq_iff {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) {w : UnfoldedLayerWeights} (hw : 0 < w.regWeight)
    (X_next : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ)
    (H_bar : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ) :
    ‖obs.pilotRx.realStack - H_bar * obs.pilotTx.realStack‖ ^ 2 +
        ‖obs.dataRx.realStack - H_bar * X_next‖ ^ 2 + w.regWeight * ‖H_bar‖ ^ 2 =
      ‖obs.pilotRx.realStack - jedUAdmmStep4 obs w X_next * obs.pilotTx.realStack‖ ^ 2 +
        ‖obs.dataRx.realStack - jedUAdmmStep4 obs w X_next * X_next‖ ^ 2 +
        w.regWeight * ‖jedUAdmmStep4 obs w X_next‖ ^ 2 ↔
      H_bar = jedUAdmmStep4 obs w X_next :=
  Matrix.frobeniusTwoBlockRightRidgeObj_eq_iff obs.pilotRx.realStack obs.pilotTx.realStack
    obs.dataRx.realStack X_next hw H_bar

/-- Single unfolded layer update of JED-U-ADMM with layer weights `w`. -/
noncomputable def jedUAdmmLayer {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (w : UnfoldedLayerWeights)
    (st : RealJedState N K T_d) : RealJedState N K T_d :=
  let X_next := jedUAdmmStep1 obs w st
  let Z_next := jedUAdmmStep2 w X_next st.dualEst
  let dual_next := jedUAdmmStep3 w X_next Z_next st.dualEst
  let H_next := jedUAdmmStep4 obs w X_next
  ⟨H_next, X_next, Z_next, dual_next⟩

/-- Definitional formula for `jedUAdmmLayer`. -/
theorem jedUAdmmLayer_def {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (w : UnfoldedLayerWeights)
    (st : RealJedState N K T_d) :
    jedUAdmmLayer obs w st =
      let X_next := jedUAdmmStep1 obs w st
      let Z_next := jedUAdmmStep2 w X_next st.dualEst
      let dual_next := jedUAdmmStep3 w X_next Z_next st.dualEst
      let H_next := jedUAdmmStep4 obs w X_next
      ⟨H_next, X_next, Z_next, dual_next⟩ := by rfl

/-- Forward pass of an `L`-layer JED-U-ADMM network starting from `jedUAdmmInit obs net` and
applying layers `0, 1, ..., L - 1` sequentially. -/
noncomputable def jedUAdmmForward {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (net : UnfoldedNetworkWeights L) :
    RealJedState N K T_d :=
  Fin.foldl L (fun st l ↦ jedUAdmmLayer obs (net.layers l) st) (jedUAdmmInit obs net)

/-- Definitional formula for `jedUAdmmForward`. -/
theorem jedUAdmmForward_def {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (net : UnfoldedNetworkWeights L) :
    jedUAdmmForward obs net =
      Fin.foldl L (fun st l ↦ jedUAdmmLayer obs (net.layers l) st) (jedUAdmmInit obs net) := by
  rfl

/-- A `0`-layer JED-U-ADMM network outputs the initial state `jedUAdmmInit obs net`. -/
@[simp]
theorem jedUAdmmForward_zero {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (net : UnfoldedNetworkWeights 0) :
    jedUAdmmForward obs net = jedUAdmmInit obs net := by
  rw [jedUAdmmForward_def, Fin.foldl_zero]

/-- Appending an `(L + 1)`-th layer applies `jedUAdmmLayer obs (net.layers (Fin.last L))` to the
output of the `L`-layer prefix network. -/
theorem jedUAdmmForward_succ {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (net : UnfoldedNetworkWeights (L + 1)) :
    jedUAdmmForward obs net =
      jedUAdmmLayer obs (net.layers (Fin.last L))
        (jedUAdmmForward obs ⟨net.initReg, fun l ↦ net.layers l.castSucc⟩) := by
  rw [jedUAdmmForward_def, Fin.foldl_succ_last]
  rfl

/-- Entrywise hard-decision PAM slicer on real stacked matrices. -/
noncomputable def realPamHardSlice {K T_d : ℕ} (m : ℕ)
    (W : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ :=
  Matrix.of fun a j ↦ pamHardSlice m (W a j)

/-- Definitional formula for `realPamHardSlice`. -/
theorem realPamHardSlice_def {K T_d : ℕ} (m : ℕ)
    (W : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    realPamHardSlice m W = Matrix.of fun a j ↦ pamHardSlice m (W a j) := by rfl

/-- Entrywise evaluation of `realPamHardSlice`. -/
@[simp]
theorem realPamHardSlice_apply {K T_d : ℕ} (m : ℕ)
    (W : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) (a : Fin K ⊕ Fin K) (j : Fin T_d) :
    realPamHardSlice m W a j = pamHardSlice m (W a j) := by rfl

/-- Final hard-decision JED-U-ADMM estimator after `L` unfolded layers:
`X̂̄_d = 𝕊_β(X̃̄_d^{(L)})`, `Ĥ̄ = H̃̄^{(L)}`. -/
noncomputable def jedUAdmmDetect {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (m : ℕ) (net : UnfoldedNetworkWeights L) :
    RealJedState N K T_d :=
  let st := jedUAdmmForward obs net
  ⟨st.channelEst, realPamHardSlice m st.dataEst, st.auxEst, st.dualEst⟩

/-- Definitional formula for `jedUAdmmDetect`. -/
theorem jedUAdmmDetect_def {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (m : ℕ) (net : UnfoldedNetworkWeights L) :
    jedUAdmmDetect obs m net =
      let st := jedUAdmmForward obs net
      ⟨st.channelEst, realPamHardSlice m st.dataEst, st.auxEst, st.dualEst⟩ := by rfl

/-- Inverse of `Matrix.realStack`: reconstructs a `K × T_d` complex matrix from a `2K × T_d`
vertically stacked real matrix. -/
noncomputable def unstackComplex {K T_d : ℕ}
    (W : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) : Matrix (Fin K) (Fin T_d) ℂ :=
  Matrix.of fun i j ↦ (W (Sum.inl i) j : ℂ) + (W (Sum.inr i) j : ℂ) * Complex.I

/-- Definitional formula for `unstackComplex`. -/
theorem unstackComplex_def {K T_d : ℕ}
    (W : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    unstackComplex W =
      Matrix.of fun i j ↦ (W (Sum.inl i) j : ℂ) + (W (Sum.inr i) j : ℂ) * Complex.I := by rfl

/-- Entrywise evaluation of `unstackComplex`. -/
@[simp]
theorem unstackComplex_apply {K T_d : ℕ}
    (W : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) (i : Fin K) (j : Fin T_d) :
    unstackComplex W i j = (W (Sum.inl i) j : ℂ) + (W (Sum.inr i) j : ℂ) * Complex.I := by rfl

/-- `unstackComplex` is a left inverse to `Matrix.realStack`. -/
@[simp]
theorem unstackComplex_realStack {K T_d : ℕ} (X : Matrix (Fin K) (Fin T_d) ℂ) :
    unstackComplex X.realStack = X := by
  ext i j
  simp [Complex.re_add_im]

/-- `unstackComplex` is a right inverse to `Matrix.realStack`. -/
@[simp]
theorem realStack_unstackComplex {K T_d : ℕ}
    (W : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    (unstackComplex W).realStack = W := by
  ext a j
  rcases a with i | i <;> simp

/-- For `4`-QAM (`m = 2`), the complex reconstruction of `jedUAdmmStep2` always lies inside the
`4`-QAM convex hull `qamConvexHull K T_d 2`. -/
theorem unstackComplex_jedUAdmmStep2_mem_qamConvexHull {K T_d : ℕ} (w : UnfoldedLayerWeights)
    (X_next dual_prev : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    unstackComplex (jedUAdmmStep2 w X_next dual_prev) ∈ qamConvexHull K T_d 2 := by
  rw [mem_qamConvexHull]
  intro i j
  have h1 := (jedUAdmmStep2_abs_lt_one w X_next dual_prev (Sum.inl i) j).le
  have h2 := (jedUAdmmStep2_abs_lt_one w X_next dual_prev (Sum.inr i) j).le
  simp only [unstackComplex_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  norm_num
  exact ⟨h1, h2⟩

/-- Reconstructing a complex matrix after `realPamHardSlice m` coincides with complex QAM hard
slicing `qamHardSlice K T_d m`. -/
theorem unstackComplex_realPamHardSlice {K T_d : ℕ} (m : ℕ)
    (W : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    unstackComplex (realPamHardSlice m W) = qamHardSlice K T_d m (unstackComplex W) := by
  ext i j
  simp [unstackComplex_apply, qamHardSlice_apply, realPamHardSlice_apply]

/-- For `1 ≤ m`, the complex reconstruction of the final JED-U-ADMM hard-decision symbol
estimate lies in the discrete constellation matrix set `qamMatrixSet K T_d m`. -/
theorem jedUAdmmDetect_unstackComplex_mem {N K T_t T_d L m : ℕ} (hm : 1 ≤ m)
    (obs : UplinkObservation N K T_t T_d) (net : UnfoldedNetworkWeights L) :
    unstackComplex (jedUAdmmDetect obs m net).dataEst ∈ qamMatrixSet K T_d m := by
  rw [jedUAdmmDetect_def]
  dsimp only
  rw [unstackComplex_realPamHardSlice]
  exact qamHardSlice_mem K T_d hm (unstackComplex (jedUAdmmForward obs net).dataEst)

/-! ### Relationship to JED-ADMM and factor-of-two discrepancy -/

/-- Entrywise real box clamping onto `[-B, B]`. -/
def realBoxClamp {K T_d : ℕ} (B : ℝ)
    (W : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ :=
  Matrix.of fun a j ↦ max (-B) (min B (W a j))

/-- Definitional formula for `realBoxClamp`. -/
theorem realBoxClamp_def {K T_d : ℕ} (B : ℝ)
    (W : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ) :
    realBoxClamp B W = Matrix.of fun a j ↦ max (-B) (min B (W a j)) := by rfl

/-- Real box clamping commutes with `Matrix.realStack` and complex `qamProj`. -/
theorem realBoxClamp_realStack_eq {K T_d : ℕ} (m : ℕ)
    (W : Matrix (Fin K) (Fin T_d) ℂ) :
    realBoxClamp ((m : ℝ) - 1) W.realStack = (qamProj K T_d m W).realStack := by
  ext a j
  rcases a with i | i <;>
    simp [realBoxClamp_def, qamProj_def, Matrix.complexBoxClamp_def]

private lemma realify_nonsing_inv {K : ℕ} {A : Matrix (Fin K) (Fin K) ℂ} (hA : IsUnit A) :
    (A.realify)⁻¹ = (A⁻¹).realify := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.realify_mul, Matrix.mul_nonsing_inv A hdet, Matrix.realify_one]

/-- **Exact complex-to-real equivalence for Step 1.** When `0 < ρ`, `w.penalty = ρ / 2`, and the
input real state is the lifted complex state `(st.channelEst.realify, st.dataEst.realStack,
st.auxEst.realStack, st.dualEst.realStack)`, `jedUAdmmStep1 obs w` outputs
`(jedAdmmStep1 obs ρ st).realStack`. -/
theorem jedUAdmmStep1_realify_eq {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) {ρ : ℝ} (hρ : 0 < ρ)
    {w : UnfoldedLayerWeights} (hpen : w.penalty = ρ / 2)
    (st : JedAdmmState N K T_d) :
    jedUAdmmStep1 obs w
        ⟨st.channelEst.realify, st.dataEst.realStack, st.auxEst.realStack, st.dualEst.realStack⟩ =
      (jedAdmmStep1 obs ρ st).realStack := by
  have hrho2 : 0 < ρ / 2 := half_pos hρ
  have hsmul : ∀ (r : ℝ) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ),
      ((r : ℝ) : ℂ) • X = r • X := fun r {m n} X ↦ by
    ext i j
    simp [Complex.real_smul]
  let M : Matrix (Fin K) (Fin K) ℂ :=
    st.channelEstᴴ * st.channelEst + ((ρ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)
  have hM_unit : IsUnit M :=
    Matrix.isUnit_conjTranspose_mul_self_add_smul_one st.channelEst hrho2
  have hM_realify :
      st.channelEst.realifyᵀ * st.channelEst.realify +
        (ρ / 2) • (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ) = M.realify := by
    dsimp only [M]
    rw [hsmul, Matrix.realify_add, Matrix.realify_mul, Matrix.realify_conjTranspose,
      Matrix.realify_smul, Matrix.realify_one]
  rw [jedUAdmmStep1_def, jedAdmmStep1_def, hpen, hM_realify, realify_nonsing_inv hM_unit,
    ← Matrix.realify_conjTranspose, ← Matrix.realStack_mul, ← Matrix.realStack_sub,
    hsmul, ← Matrix.realStack_smul, ← Matrix.realStack_add, ← Matrix.realStack_mul]
  simp only [M, hsmul]

/-- **Exact complex-to-real equivalence for Step 3.** When `w.dualStep = 1`, `jedUAdmmStep3`
commutes with `Matrix.realStack`. -/
theorem jedUAdmmStep3_realStack_eq {K T_d : ℕ}
    {w : UnfoldedLayerWeights} (hstep : w.dualStep = 1)
    (X_next Z_next dual_prev : Matrix (Fin K) (Fin T_d) ℂ) :
    jedUAdmmStep3 w X_next.realStack Z_next.realStack dual_prev.realStack =
      (jedAdmmStep3 X_next Z_next dual_prev).realStack := by
  rw [jedUAdmmStep3_def, jedAdmmStep3_def, hstep, one_smul, ← Matrix.realStack_sub,
    ← Matrix.realStack_add]

/-- Single-layer real-domain ADMM reduction using `jedUAdmmStep1` (with `ρ_l = ρ / 2`),
`realBoxClamp ((m : ℝ) - 1)` in place of `tanh`, `jedUAdmmStep3` (with `α_l = 1`), and
complex-projected channel minimization `jedAdmmStep4`: commutes with lifting
`jedAdmmStateLift st := ⟨st.channelEst.realify, st.dataEst.realStack, st.auxEst.realStack,
st.dualEst.realStack⟩` for every iteration `l`. -/
noncomputable def jedAdmmRealLift {N K T_d : ℕ} (st : JedAdmmState N K T_d) :
    RealJedState N K T_d :=
  ⟨st.channelEst.realify, st.dataEst.realStack, st.auxEst.realStack, st.dualEst.realStack⟩

/-- Definitional formula for `jedAdmmRealLift`. -/
theorem jedAdmmRealLift_def {N K T_d : ℕ} (st : JedAdmmState N K T_d) :
    jedAdmmRealLift st =
      ⟨st.channelEst.realify, st.dataEst.realStack, st.auxEst.realStack, st.dualEst.realStack⟩ :=
  by rfl

/-- Complex-subspace realified channel update minimizing
`realJedScaledLagrangianRepaired` over `H.realify` with regularization `γ = σ_v^2 / σ_h^2`,
agreeing identically with `(jedAdmmStep4 obs X_next).realify` when `0 < obs.channelVar` and
`0 < obs.noiseVar`. -/
theorem jedUAdmmStep4_realify_proj_eq {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (hcv : 0 < obs.channelVar) (hnv : 0 < obs.noiseVar)
    (X_next : Matrix (Fin K) (Fin T_d) ℂ) :
    (jedAdmmStep4 obs X_next).realify =
      (obs.pilotRx * obs.pilotTxᴴ + obs.dataRx * X_nextᴴ).realify *
        ((obs.pilotTx * obs.pilotTxᴴ + X_next * X_nextᴴ).realify +
          (obs.noiseVar / obs.channelVar) •
            (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ))⁻¹ := by
  have hgam : 0 < obs.noiseVar / obs.channelVar := div_pos hnv hcv
  have hsmul : ∀ (r : ℝ) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ),
      ((r : ℝ) : ℂ) • X = r • X := fun r {m n} X ↦ by
    ext i j
    simp [Complex.real_smul]
  let M : Matrix (Fin K) (Fin K) ℂ :=
    obs.pilotTx * obs.pilotTxᴴ + X_next * X_nextᴴ +
      ((obs.noiseVar / obs.channelVar : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)
  have hM_unit : IsUnit M := by
    have h1 := Matrix.isUnit_self_mul_conjTranspose_add_smul_one
      (Matrix.fromCols obs.pilotTx X_next) hgam
    have hblk : Matrix.fromCols obs.pilotTx X_next * (Matrix.fromCols obs.pilotTx X_next)ᴴ =
        obs.pilotTx * obs.pilotTxᴴ + X_next * X_nextᴴ := by
      ext i j
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    have hM_eq : Matrix.fromCols obs.pilotTx X_next * (Matrix.fromCols obs.pilotTx X_next)ᴴ +
        ((obs.noiseVar / obs.channelVar : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) = M := by
      rw [hblk]
    exact hM_eq ▸ h1
  have hM_realify :
      (obs.pilotTx * obs.pilotTxᴴ + X_next * X_nextᴴ).realify +
        (obs.noiseVar / obs.channelVar) •
          (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ) = M.realify := by
    simp only [M, hsmul, Matrix.realify_add, Matrix.realify_smul, Matrix.realify_one]
  rw [jedAdmmStep4_def, hM_realify, realify_nonsing_inv hM_unit, ← Matrix.realify_mul]

/-- **Real-to-complex layer reduction for `jedUAdmmStep1`–`Step3`.** Replacing `tanh` in Step 2 by
`realBoxClamp ((m : ℝ) - 1)` and setting `w.penalty = ρ / 2` and `w.dualStep = 1` reproduces the
exact real-stacked symbol, auxiliary, and dual iterates `(X̃_d^{(l)}, Z̃_d^{(l)}, Λ̃^{(l)})` of
`jedAdmmStep` at every step from `jedAdmmRealLift st`. -/
theorem jedUAdmm_steps123_reduce_to_jedAdmm {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {w : UnfoldedLayerWeights} (hpen : w.penalty = ρ / 2) (hstep : w.dualStep = 1)
    (st : JedAdmmState N K T_d) :
    let stR := jedAdmmRealLift st
    let X_bar := jedUAdmmStep1 obs w stR
    let Z_bar := realBoxClamp ((m : ℝ) - 1) (X_bar + stR.dualEst)
    let dual_bar := jedUAdmmStep3 w X_bar Z_bar stR.dualEst
    let stC' := jedAdmmStep obs m ρ st
    X_bar = stC'.dataEst.realStack ∧
      Z_bar = stC'.auxEst.realStack ∧
      dual_bar = stC'.dualEst.realStack := by
  intro stR X_bar Z_bar dual_bar stC'
  have hX : X_bar = stC'.dataEst.realStack := by
    simp only [X_bar, stR, stC', jedAdmmRealLift_def, jedAdmmStep_def]
    exact jedUAdmmStep1_realify_eq obs hρ hpen st
  have hZ : Z_bar = stC'.auxEst.realStack := by
    simp only [Z_bar, stR, jedAdmmRealLift_def]
    rw [hX]
    simp only [stC', jedAdmmStep_def, jedAdmmStep2_def, ← Matrix.realStack_add,
      realBoxClamp_realStack_eq]
  have hdual : dual_bar = stC'.dualEst.realStack := by
    simp only [dual_bar, stR, jedAdmmRealLift_def]
    rw [hX, hZ]
    simp only [stC', jedAdmmStep_def, jedUAdmmStep3_realStack_eq hstep]
  exact ⟨hX, hZ, hdual⟩

/-- **Exact multi-iteration reduction when channel estimates stay in the `realify` subspace.**
Starting from `jedAdmmRealLift (jedAdmmInit obs)` and stepping with `jedUAdmmStep1` (`ρ_l = ρ / 2`),
`realBoxClamp ((m : ℝ) - 1)` in Step 2, `jedUAdmmStep3` (`α_l = 1`), and the realified complex
channel update (`(jedAdmmStep4 obs _).realify`), the state after `l` iterations equals
`jedAdmmRealLift (jedAdmmIterate obs m ρ l)` for every `l : ℕ`. -/
theorem jedUAdmm_boxClamp_iterate_eq_jedAdmm {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {w : UnfoldedLayerWeights} (hpen : w.penalty = ρ / 2) (hstep : w.dualStep = 1) (l : ℕ) :
    let step : RealJedState N K T_d → RealJedState N K T_d := fun stR ↦
      let X_bar := jedUAdmmStep1 obs w stR
      let Z_bar := realBoxClamp ((m : ℝ) - 1) (X_bar + stR.dualEst)
      let dual_bar := jedUAdmmStep3 w X_bar Z_bar stR.dualEst
      let H_bar := (jedAdmmStep4 obs (unstackComplex X_bar)).realify
      ⟨H_bar, X_bar, Z_bar, dual_bar⟩
    Nat.iterate step l (jedAdmmRealLift (jedAdmmInit obs)) =
      jedAdmmRealLift (jedAdmmIterate obs m ρ l) := by
  intro step
  induction l with
  | zero => simp [jedAdmmIterate_zero]
  | succ l ih =>
      rw [Function.iterate_succ_apply', ih, jedAdmmIterate_succ]
      obtain ⟨hX, hZ, hdual⟩ := jedUAdmm_steps123_reduce_to_jedAdmm obs m hρ hpen hstep
        (jedAdmmIterate obs m ρ l)
      dsimp only [step]
      rw [hdual, hZ, hX, unstackComplex_realStack, jedAdmmRealLift_def]
      simp only [jedAdmmStep_def]

/-- **Counterexample witness for the factor-of-two penalty discrepancy in Step 1.** Setting
`ρ_l = ρ = 2` in `jedUAdmmStep1` on a `1 × 1` system with `H = 1`, `Y_d = 1`, `Z = 0`, `Λ = 0`
yields `1 / 3` in the real entry, whereas `jedAdmmStep1` uses `ρ / 2 = 1` and yields `1 / 2`. -/
theorem jedUAdmm_penalty_factor_two_erratum_witness :
    let obs : UplinkObservation 1 1 1 1 := ⟨1, 1, 1, 1, 1⟩
    let stC : JedAdmmState 1 1 1 := ⟨1, 0, 0, 0⟩
    let stR : RealJedState 1 1 1 := ⟨(1 : Matrix (Fin 1) (Fin 1) ℂ).realify, 0, 0, 0⟩
    let w : UnfoldedLayerWeights := ⟨2, 1, 1, 1⟩
    jedUAdmmStep1 obs w stR (Sum.inl 0) 0 = 1 / 3 ∧
      (jedAdmmStep1 obs 2 stC).realStack (Sum.inl 0) 0 = 1 / 2 ∧
      jedUAdmmStep1 obs w stR ≠ (jedAdmmStep1 obs 2 stC).realStack := by
  intro obs stC stR w
  have hreal : jedUAdmmStep1 obs w stR (Sum.inl 0) 0 = 1 / 3 := by
    have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℂ).realifyᵀ * (1 : Matrix (Fin 1) (Fin 1) ℂ).realify +
        (2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))⁻¹ =
        ((1 / 3 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.realify_one, Matrix.transpose_one, Matrix.one_mul]
      ext a b
      rcases a with i | i <;> rcases b with j | j <;>
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
    rw [jedUAdmmStep1_def]
    dsimp only [stR, w, obs]
    rw [hinv, sub_zero, smul_zero, add_zero, Matrix.realify_one, Matrix.transpose_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul]
    simp [Matrix.realStack_def]
  have hcplx : (jedAdmmStep1 obs 2 stC).realStack (Sum.inl 0) 0 = 1 / 2 := by
    have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * (1 : Matrix (Fin 1) (Fin 1) ℂ) +
        ((2 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
        ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
      norm_num
    rw [jedAdmmStep1_def]
    dsimp only [stC, obs]
    rw [hinv, sub_zero, smul_zero, add_zero, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.one_mul]
    simp
  refine ⟨hreal, hcplx, ?_⟩
  intro heq
  have h00 := congr_fun₂ heq (Sum.inl 0) 0
  rw [hreal, hcplx] at h00
  norm_num at h00

/-- **Witness showing `jedUAdmmInit` leaves the `Matrix.realify` subspace.** On a `1 × 1`
observation with `X_t = [1]`, `Y_t = [1 + i]`, and `γ_0 = 1`, `jedUAdmmInit` optimizes over all
`2 × 2` real matrices and produces `[[1/2, 0], [1/2, 0]]`, whereas
`(jedAdmmInit obs).channelEst.realify` equals `[[1/2, -1/2], [1/2, 1/2]]`. -/
theorem jedUAdmmInit_not_realify_witness :
    let obs : UplinkObservation 1 1 1 1 := ⟨1, (1 + Complex.I) • 1, 0, 1, 1⟩
    let net : UnfoldedNetworkWeights 1 := ⟨1, fun _ ↦ ⟨1, 1, 1, 1⟩⟩
    (jedUAdmmInit obs net).channelEst (Sum.inl 0) (Sum.inr 0) = 0 ∧
      (jedAdmmInit obs).channelEst.realify (Sum.inl 0) (Sum.inr 0) = -(1 / 2) ∧
      (jedUAdmmInit obs net).channelEst ≠ (jedAdmmInit obs).channelEst.realify := by
  intro obs net
  have hreal : (jedUAdmmInit obs net).channelEst (Sum.inl 0) (Sum.inr 0) = 0 := by
    have hinv : (obs.pilotTx.realStack * obs.pilotTx.realStackᵀ +
        net.initReg • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))⁻¹ =
        Matrix.fromBlocks ((1 / 2 : ℝ) • 1) 0 0 1 := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b
      rcases a with i | i <;> rcases b with j | j <;>
        fin_cases i <;> fin_cases j <;>
        simp [obs, net, Matrix.realStack_def, Matrix.mul_apply, Fintype.sum_sum_type];
        norm_num
    rw [jedUAdmmInit_def]
    dsimp only
    rw [hinv]
    simp [obs, Matrix.realStack_def, Matrix.mul_apply, Fintype.sum_sum_type]
  have hcplx : (jedAdmmInit obs).channelEst.realify (Sum.inl 0) (Sum.inr 0) = -(1 / 2) := by
    have hinv : (obs.pilotTx * obs.pilotTxᴴ +
        ((obs.noiseVar / obs.channelVar : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
        ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i; fin_cases j
      simp [obs, Matrix.mul_apply]
      norm_num
    rw [jedAdmmInit_def, jedAmInit_def]
    dsimp only
    rw [hinv]
    simp [obs, Matrix.realify_apply_inl_inr]
  refine ⟨hreal, hcplx, ?_⟩
  intro heq
  have h01 := congr_fun₂ heq (Sum.inl 0) (Sum.inr 0)
  rw [hreal, hcplx] at h01
  norm_num at h01

/-! ### Training loss and shared vs. unshared parameter architectures -/

/-- Frobenius MSE training loss `L_Θ = ‖X̄_d - X̃̄_d^{(L)}‖_F^2` of an `L`-layer JED-U-ADMM
network. -/
noncomputable def jedUAdmmLoss {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (dataTx : Matrix (Fin K) (Fin T_d) ℂ)
    (net : UnfoldedNetworkWeights L) : ℝ :=
  ‖dataTx.realStack - (jedUAdmmForward obs net).dataEst‖ ^ 2

/-- Definitional formula for `jedUAdmmLoss`. -/
theorem jedUAdmmLoss_def {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (dataTx : Matrix (Fin K) (Fin T_d) ℂ)
    (net : UnfoldedNetworkWeights L) :
    jedUAdmmLoss obs dataTx net = ‖dataTx.realStack - (jedUAdmmForward obs net).dataEst‖ ^ 2 := by
  rfl

/-- `jedUAdmmLoss` is always nonnegative. -/
theorem jedUAdmmLoss_nonneg {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (dataTx : Matrix (Fin K) (Fin T_d) ℂ)
    (net : UnfoldedNetworkWeights L) :
    0 ≤ jedUAdmmLoss obs dataTx net := by
  rw [jedUAdmmLoss_def]
  positivity

/-- `jedUAdmmLoss` vanishes if and only if the final layer data estimate equals
`dataTx.realStack`. -/
theorem jedUAdmmLoss_eq_zero_iff {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (dataTx : Matrix (Fin K) (Fin T_d) ℂ)
    (net : UnfoldedNetworkWeights L) :
    jedUAdmmLoss obs dataTx net = 0 ↔
      (jedUAdmmForward obs net).dataEst = dataTx.realStack := by
  rw [jedUAdmmLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- `jedUAdmmLoss` equals the squared complex Frobenius error
`‖X_d - unstackComplex X̃̄_d^{(L)}‖_F^2`. -/
theorem jedUAdmmLoss_eq_complex_norm_sq {N K T_t T_d L : ℕ}
    (obs : UplinkObservation N K T_t T_d) (dataTx : Matrix (Fin K) (Fin T_d) ℂ)
    (net : UnfoldedNetworkWeights L) :
    jedUAdmmLoss obs dataTx net =
      ‖dataTx - unstackComplex (jedUAdmmForward obs net).dataEst‖ ^ 2 := by
  rw [jedUAdmmLoss_def,
    ← Matrix.frobenius_norm_sq_realStack
      (dataTx - unstackComplex (jedUAdmmForward obs net).dataEst),
    Matrix.realStack_sub, realStack_unstackComplex]

/-- Shared-parameter JED-U-ADMM weight configuration with layer-varying penalties `ρ_1, ..., ρ_L`,
initial regularization `γ_0`, and shared `(θ, α, γ)` across all `L` layers (`L + 4` scalar
parameters). -/
@[ext]
structure SharedUnfoldedWeights (L : ℕ) where
  /-- Initial channel estimation regularization weight `γ_0`. -/
  initReg : ℝ
  /-- Layer-specific MMSE data penalty parameters `ρ_1, ..., ρ_L`. -/
  penalties : Fin L → ℝ
  /-- Shared `tanh` temperature parameter `θ`. -/
  sharedTemp : ℝ
  /-- Shared dual step size `α`. -/
  sharedDualStep : ℝ
  /-- Shared channel regularization weight `γ`. -/
  sharedRegWeight : ℝ

/-- Embeds a `SharedUnfoldedWeights L` configuration into `UnfoldedNetworkWeights L` by repeating
`(sharedTemp, sharedDualStep, sharedRegWeight)` across all `L` layers. -/
def SharedUnfoldedWeights.toNetworkWeights {L : ℕ} (s : SharedUnfoldedWeights L) :
    UnfoldedNetworkWeights L where
  initReg := s.initReg
  layers := fun l ↦
    { penalty := s.penalties l
      temp := s.sharedTemp
      dualStep := s.sharedDualStep
      regWeight := s.sharedRegWeight }

/-- Definitional formula for `SharedUnfoldedWeights.toNetworkWeights`. -/
theorem SharedUnfoldedWeights.toNetworkWeights_def {L : ℕ} (s : SharedUnfoldedWeights L) :
    s.toNetworkWeights =
      { initReg := s.initReg
        layers := fun l ↦
          { penalty := s.penalties l
            temp := s.sharedTemp
            dualStep := s.sharedDualStep
            regWeight := s.sharedRegWeight } } := by rfl

/-- Explicit equivalence `SharedUnfoldedWeights L ≃ (Fin (L + 4) → ℝ)` showing that the
shared-parameter architecture has `L + 4` trainable real parameters. -/
def sharedUnfoldedWeightsEquiv (L : ℕ) : SharedUnfoldedWeights L ≃ (Fin (L + 4) → ℝ) where
  toFun s i :=
    if h : i.val < L then
      s.penalties ⟨i.val, h⟩
    else if i.val = L then
      s.initReg
    else if i.val = L + 1 then
      s.sharedTemp
    else if i.val = L + 2 then
      s.sharedDualStep
    else
      s.sharedRegWeight
  invFun v :=
    { initReg := v ⟨L, by omega⟩
      penalties := fun l ↦ v ⟨l.val, by omega⟩
      sharedTemp := v ⟨L + 1, by omega⟩
      sharedDualStep := v ⟨L + 2, by omega⟩
      sharedRegWeight := v ⟨L + 3, by omega⟩ }
  left_inv s := by
    ext l
    · simp
    · simp
    · simp
    · simp
    · simp
  right_inv v := by
    ext i
    dsimp only
    split_ifs with h0 h1 h2 h3
    · congr 1
    · congr 1; exact Fin.ext h1.symm
    · congr 1; exact Fin.ext h2.symm
    · congr 1; exact Fin.ext h3.symm
    · have h4 : L + 3 = i.val := by omega
      congr 1; exact Fin.ext h4

/-- Explicit equivalence `UnfoldedLayerWeights ≃ (Fin 4 → ℝ)` for the four trainable weights
`{ρ_l, θ_l, α_l, γ_l}` of a single unfolded layer. -/
def unfoldedLayerWeightsEquiv : UnfoldedLayerWeights ≃ (Fin 4 → ℝ) where
  toFun w := ![w.penalty, w.temp, w.dualStep, w.regWeight]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv w := by
    ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

/-- Explicit equivalence `UnfoldedNetworkWeights L ≃ (Fin (4 * L + 1) → ℝ)` showing that the
unshared architecture has `4 * L` per-layer trainable parameters plus `γ_0` (`4 * L + 1` total). -/
def unfoldedNetworkWeightsEquiv (L : ℕ) : UnfoldedNetworkWeights L ≃ (Fin (4 * L + 1) → ℝ) where
  toFun net i :=
    if h : i.val < 4 * L then
      unfoldedLayerWeightsEquiv (net.layers ⟨i.val / 4, Nat.div_lt_of_lt_mul h⟩)
        ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    else
      net.initReg
  invFun v :=
    { initReg := v ⟨4 * L, by omega⟩
      layers := fun l ↦
        unfoldedLayerWeightsEquiv.symm fun k ↦ v ⟨4 * l.val + k.val, by omega⟩ }
  left_inv net := by
    ext l
    · simp
    · dsimp only
      have hlt : 4 * l.val < 4 * L := by omega
      have hdiv : (4 * l.val) / 4 = l.val := by omega
      simp [hlt, hdiv, unfoldedLayerWeightsEquiv]
    · dsimp only
      have hlt : 4 * l.val + 1 < 4 * L := by omega
      have hdiv : (4 * l.val + 1) / 4 = l.val := by omega
      simp [hlt, hdiv, unfoldedLayerWeightsEquiv]
    · dsimp only
      have hlt : 4 * l.val + 2 < 4 * L := by omega
      have hdiv : (4 * l.val + 2) / 4 = l.val := by omega
      simp [hlt, hdiv, unfoldedLayerWeightsEquiv]
    · dsimp only
      have hlt : 4 * l.val + 3 < 4 * L := by omega
      have hdiv : (4 * l.val + 3) / 4 = l.val := by omega
      simp [hlt, hdiv, unfoldedLayerWeightsEquiv]
  right_inv v := by
    ext i
    dsimp only
    split_ifs with h
    · rw [Equiv.apply_symm_apply]
      congr 1
      ext
      dsimp only
      omega
    · have hi : 4 * L = i.val := by omega
      congr 1
      exact Fin.ext hi

/-- Parameter count comparison for `L = 10` unfolded layers: `10 + 4 = 14` shared trainable
parameters versus `4 * 10 = 40` unshared per-layer parameters (`41` including `γ_0`). -/
theorem jedUAdmm_param_counts_ten :
    10 + 4 = 14 ∧ 4 * 10 = 40 ∧ 4 * 10 + 1 = 41 := by
  norm_num

end Papers.arxiv_2308_08917
