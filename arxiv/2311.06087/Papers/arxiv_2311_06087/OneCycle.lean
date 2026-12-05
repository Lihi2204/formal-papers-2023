module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton Proskurnikov, and
   Zhanybai T. Zhusubaliyev, "Impulsive feedback control for dosing applications", arXiv:2311.06087
   (v1), https://arxiv.org/abs/2311.06087. Original paper copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2311_06087.ImpulsiveDynamics

/-!
# Impulsive 1-Cycle Periodic Orbits, Return-Map Fixed Points, and Orbital Stability

This module formalizes the impulsive 1-cycle periodic orbit theory, discrete pre-jump return map,
fixed-point and post-jump state formulas, normalized output profile, and closed-loop return-map
linearization from Section IV (together with the 1-cycle trajectory representation used in
Section V.B) of Medvedev, Proskurnikov, and Zhusubaliyev, *Impulsive feedback control for dosing
applications* (`arXiv:2311.06087v1`):

1. **Absence of constant equilibria**: `Papers.«arxiv-2311.06087».not_exists_const_impulsiveState`,
   `Papers.«arxiv-2311.06087».not_isImpulsiveSolution_const`, and
   `Papers.«arxiv-2311.06087».not_exists_const_closedLoop_impulsiveState`, proving that strictly
   positive bolus
   impulses along `Papers.«arxiv-2311.06087».cascadeInput` preclude constant trajectories on $(t_0,
   \infty)$.
2. **Pre-jump discrete return map**: `Papers.«arxiv-2311.06087».returnMap`, establishing iteration
equivalence
   `Papers.«arxiv-2311.06087».closedLoopPreJump_eq_iterate_returnMap` and generation of
   constant-period,
   constant-amplitude closed-loop 1-cycles from fixed points of
   `Papers.«arxiv-2311.06087».returnMap`.
3. **Invertibility of $I - e^{T A}$, pre-jump fixed point vs. post-jump state, and discrepancy in
   `\eqref{eq.1-cycle-X}`**: factored determinant
   `Papers.«arxiv-2311.06087».det_one_sub_exp_cascadeMatrix`,
   positivity and unit invertibility `Papers.«arxiv-2311.06087».isUnit_one_sub_exp_cascadeMatrix`,
   genuine pre-jump
   fixed point `Papers.«arxiv-2311.06087».oneCycleFixedPoint` alongside post-jump state
   `Papers.«arxiv-2311.06087».oneCyclePostJump`,
   uniqueness of the 1-cycle fixed point `Papers.«arxiv-2311.06087».eq_oneCycleFixedPoint_iff` and
   `Papers.«arxiv-2311.06087».existsUnique_fixedPoint_oneCycle`, output agreement
   `Papers.«arxiv-2311.06087».dotProduct_oneCycleFixedPoint_eq_oneCyclePostJump` when $C B = 0$,
   explicit residual
   `Papers.«arxiv-2311.06087».oneCyclePostJump_sub_exp_mulVec` and non-fixed-point refutation
   `Papers.«arxiv-2311.06087».oneCyclePostJump_ne_exp_mulVec_cascade` for `\eqref{eq.1-cycle-X}`,
   first-compartment
   closed forms, and orthant nonnegativity.
4. **Normalized 1-cycle output profile and periodic trajectories**:
`Papers.«arxiv-2311.06087».xiProfile`,
   `Papers.«arxiv-2311.06087».oneCycleLinearOutput`, and
   `Papers.«arxiv-2311.06087».oneCycleWienerOutput`, proving continuity,
   endpoint periodicity $\xi_T(0) = \xi_T(T)$, nonnegativity, exact scaling
   $\bar{y}(t_0 + n T + \tau) = \lambda \xi_T(\tau)$ across the full closed interval $\tau \in
   [0, T]$, $T$-periodicity on $[t_0, \infty)$, global continuity on $[t_0, \infty)$, and output
   nonnegativity.
5. **Exact return-map Jacobian and local orbital stability**: sensitivity vectors
   `Papers.«arxiv-2311.06087».returnGainJ`, `Papers.«arxiv-2311.06087».returnGainD`,
   `Papers.«arxiv-2311.06087».returnGainK` and rank-one-updated
   Jacobian `Papers.«arxiv-2311.06087».returnJacobian`, proving the exact Fréchet derivative
   `Papers.«arxiv-2311.06087».hasFDerivAt_returnMap`, Schur-linearized discrete local asymptotic
   stability
   `Papers.«arxiv-2311.06087».isDiscreteLocallyAsymptoticallyStable_returnMap`, and local
   convergence of closed-loop
   pre-jump states, inter-dose periods, and bolus doses
   (`Papers.«arxiv-2311.06087».exists_nhds_tendsto_closedLoop_oneCycle`).

## Main declarations

- `Papers.«arxiv-2311.06087».not_exists_const_impulsiveState`,
  `Papers.«arxiv-2311.06087».not_isImpulsiveSolution_const`,
  `Papers.«arxiv-2311.06087».not_exists_const_closedLoop_impulsiveState`.
- `Papers.«arxiv-2311.06087».returnMap`,
  `Papers.«arxiv-2311.06087».closedLoopPreJump_succ_eq_returnMap`,
  `Papers.«arxiv-2311.06087».closedLoopPreJump_eq_iterate_returnMap`,
  `Papers.«arxiv-2311.06087».closedLoopPreJump_of_returnMap_eq`,
  `Papers.«arxiv-2311.06087».closedLoopTSeq_of_returnMap_eq`,
  `Papers.«arxiv-2311.06087».closedLoopLamSeq_of_returnMap_eq`.
- `Papers.«arxiv-2311.06087».det_one_sub_exp_cascadeMatrix`,
  `Papers.«arxiv-2311.06087».det_one_sub_exp_cascadeMatrix_pos`,
  `Papers.«arxiv-2311.06087».isUnit_one_sub_exp_cascadeMatrix`,
  `Papers.«arxiv-2311.06087».oneCyclePostJump`,
  `Papers.«arxiv-2311.06087».oneCycleFixedPoint`,
  `Papers.«arxiv-2311.06087».eq_oneCycleFixedPoint_iff`,
  `Papers.«arxiv-2311.06087».existsUnique_fixedPoint_oneCycle`,
  `Papers.«arxiv-2311.06087».eq_oneCycleFixedPoint_cascade_iff`,
  `Papers.«arxiv-2311.06087».existsUnique_fixedPoint_oneCycle_cascade`,
  `Papers.«arxiv-2311.06087».eq_oneCycleFixedPoint_of_returnMap_eq`,
  `Papers.«arxiv-2311.06087».returnMap_oneCycleFixedPoint`,
  `Papers.«arxiv-2311.06087».oneCycleFixedPoint_add_smul_eq_oneCyclePostJump`,
  `Papers.«arxiv-2311.06087».oneCycleFixedPoint_add_smul_eq_oneCyclePostJump_cascade`,
  `Papers.«arxiv-2311.06087».exp_mulVec_oneCyclePostJump`,
  `Papers.«arxiv-2311.06087».exp_mulVec_oneCyclePostJump_cascade`,
  `Papers.«arxiv-2311.06087».dotProduct_oneCycleFixedPoint_eq_oneCyclePostJump`,
  `Papers.«arxiv-2311.06087».dotProduct_oneCycleFixedPoint_eq_oneCyclePostJump_cascade`,
  `Papers.«arxiv-2311.06087».oneCyclePostJump_sub_exp_mulVec_self`,
  `Papers.«arxiv-2311.06087».oneCyclePostJump_sub_exp_mulVec`,
  `Papers.«arxiv-2311.06087».oneCyclePostJump_ne_oneCycleFixedPoint_cascade`,
  `Papers.«arxiv-2311.06087».oneCyclePostJump_ne_exp_mulVec_cascade`,
  `Papers.«arxiv-2311.06087».oneCyclePostJump_ne_exp_mulVec_cascade_of_pos`,
  `Papers.«arxiv-2311.06087».oneCyclePostJump_cascade_zero`,
  `Papers.«arxiv-2311.06087».oneCycleFixedPoint_cascade_zero`,
  `Papers.«arxiv-2311.06087».isEntrywiseNonneg_inv_one_sub_exp_cascadeMatrix`,
  `Papers.«arxiv-2311.06087».oneCyclePostJump_cascade_nonneg`,
  `Papers.«arxiv-2311.06087».oneCycleFixedPoint_cascade_nonneg`.
- `Papers.«arxiv-2311.06087».xiProfile`, `Papers.«arxiv-2311.06087».oneCycleLinearOutput`,
  `Papers.«arxiv-2311.06087».oneCycleWienerOutput`,
  `Papers.«arxiv-2311.06087».oneCycleWienerOutput_eq_hillPD`,
  `Papers.«arxiv-2311.06087».continuous_xiProfile`,
  `Papers.«arxiv-2311.06087».xiProfile_zero_eq_xiProfile_self`,
  `Papers.«arxiv-2311.06087».xiProfile_nonneg`,
  `Papers.«arxiv-2311.06087».preJumpState_oneCycleFixedPoint`,
  `Papers.«arxiv-2311.06087».oneCycleLinearOutput_eq_mul_xiProfile`,
  `Papers.«arxiv-2311.06087».oneCycleLinearOutput_add_period`,
  `Papers.«arxiv-2311.06087».oneCycleWienerOutput_add_period`,
  `Papers.«arxiv-2311.06087».continuousOn_oneCycleLinearOutput`,
  `Papers.«arxiv-2311.06087».image_oneCycleLinearOutput_Ici`,
  `Papers.«arxiv-2311.06087».oneCycleLinearOutput_nonneg`.
- `Papers.«arxiv-2311.06087».returnGainJ`, `Papers.«arxiv-2311.06087».returnGainD`,
  `Papers.«arxiv-2311.06087».returnGainK`,
  `Papers.«arxiv-2311.06087».returnJacobian`, `Papers.«arxiv-2311.06087».returnJacobian_mulVec`,
  `Papers.«arxiv-2311.06087».hasFDerivAt_returnMap`,
  `Papers.«arxiv-2311.06087».isDiscreteLocallyAsymptoticallyStable_returnMap`,
  `Papers.«arxiv-2311.06087».exists_nhds_tendsto_closedLoop_oneCycle`.

## Source correspondence

- Section IV (`\label{sec:problems}`, lines 156–208) of `ecc24.tex` (`arXiv:2311.06087v1`):
  - Line 158 (absence of constant equilibria):
    `Papers.«arxiv-2311.06087».not_exists_const_impulsiveState`,
    `Papers.«arxiv-2311.06087».not_isImpulsiveSolution_const`,
    `Papers.«arxiv-2311.06087».not_exists_const_closedLoop_impulsiveState`.
  - `\eqref{eq:1-cycle}` (lines 181–186): `Papers.«arxiv-2311.06087».returnMap`,
    `Papers.«arxiv-2311.06087».closedLoopPreJump_eq_iterate_returnMap`,
    `Papers.«arxiv-2311.06087».closedLoopPreJump_of_returnMap_eq`,
    `Papers.«arxiv-2311.06087».closedLoopTSeq_of_returnMap_eq`,
    `Papers.«arxiv-2311.06087».closedLoopLamSeq_of_returnMap_eq`.
  - Lines 187–194 and `\eqref{eq.1-cycle-X}`:
    `Papers.«arxiv-2311.06087».det_one_sub_exp_cascadeMatrix`,
    `Papers.«arxiv-2311.06087».det_one_sub_exp_cascadeMatrix_pos`,
    `Papers.«arxiv-2311.06087».isUnit_one_sub_exp_cascadeMatrix`,
    `Papers.«arxiv-2311.06087».oneCyclePostJump`, `Papers.«arxiv-2311.06087».oneCycleFixedPoint`,
    `Papers.«arxiv-2311.06087».eq_oneCycleFixedPoint_iff`,
    `Papers.«arxiv-2311.06087».existsUnique_fixedPoint_oneCycle`,
    `Papers.«arxiv-2311.06087».oneCycleFixedPoint_add_smul_eq_oneCyclePostJump`,
    `Papers.«arxiv-2311.06087».exp_mulVec_oneCyclePostJump`,
    `Papers.«arxiv-2311.06087».dotProduct_oneCycleFixedPoint_eq_oneCyclePostJump`,
    `Papers.«arxiv-2311.06087».oneCyclePostJump_sub_exp_mulVec`,
    `Papers.«arxiv-2311.06087».oneCyclePostJump_ne_exp_mulVec_cascade`,
    `Papers.«arxiv-2311.06087».oneCyclePostJump_cascade_zero`,
    `Papers.«arxiv-2311.06087».oneCycleFixedPoint_cascade_zero`,
    `Papers.«arxiv-2311.06087».oneCyclePostJump_cascade_nonneg`,
    `Papers.«arxiv-2311.06087».oneCycleFixedPoint_cascade_nonneg`.
  - `\eqref{eq:closed_loop}` and `\eqref{eq:gain}` (lines 196–208):
    `Papers.«arxiv-2311.06087».returnGainJ`,
    `Papers.«arxiv-2311.06087».returnGainD`, `Papers.«arxiv-2311.06087».returnGainK`,
    `Papers.«arxiv-2311.06087».returnJacobian`,
    `Papers.«arxiv-2311.06087».hasFDerivAt_returnMap`,
    `Papers.«arxiv-2311.06087».isDiscreteLocallyAsymptoticallyStable_returnMap`,
    `Papers.«arxiv-2311.06087».exists_nhds_tendsto_closedLoop_oneCycle`.
- Section V.B (`\eqref{eq:1-cycle-suffic}`, lines 303–309 and 321–329) of `ecc24.tex`
  (`arXiv:2311.06087v1`):
  - `Papers.«arxiv-2311.06087».xiProfile`, `Papers.«arxiv-2311.06087».oneCycleLinearOutput`,
    `Papers.«arxiv-2311.06087».oneCycleWienerOutput`,
    `Papers.«arxiv-2311.06087».continuous_xiProfile`,
    `Papers.«arxiv-2311.06087».xiProfile_zero_eq_xiProfile_self`,
    `Papers.«arxiv-2311.06087».xiProfile_nonneg`,
    `Papers.«arxiv-2311.06087».preJumpState_oneCycleFixedPoint`,
    `Papers.«arxiv-2311.06087».oneCycleLinearOutput_eq_mul_xiProfile`,
    `Papers.«arxiv-2311.06087».oneCycleLinearOutput_add_period`,
    `Papers.«arxiv-2311.06087».oneCycleWienerOutput_add_period`,
    `Papers.«arxiv-2311.06087».continuousOn_oneCycleLinearOutput`,
    `Papers.«arxiv-2311.06087».oneCycleLinearOutput_nonneg`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2311_06087

open Dynamics

/-! ### 1. Absence of constant equilibria -/

section NoConstantEquilibria

/-- Under strictly positive inter-firing periods $T_n > 0$ and bolus doses $\lambda_n > 0$ injected
along `Papers.«arxiv-2311.06087».cascadeInput`, `Papers.«arxiv-2311.06087».impulsiveState` cannot
remain equal to a constant vector on
$(t_0, \infty)$. -/
theorem not_exists_const_impulsiveState {A : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (hT : ∀ n, 0 < TSeq n) (hlam : ∀ n, 0 < lamSeq n) :
    ¬ ∃ xEq : Fin 3 → ℝ, ∀ t > t₀,
      impulsiveState A cascadeInput t₀ TSeq lamSeq X₀ t = xEq := by
  rintro ⟨xEq, hxEq⟩
  set t₁ := firingTime t₀ TSeq 1
  have ht₀₁ : t₀ < t₁ := by
    simpa [t₁, firingTime_zero] using strictMono_firingTime (t₀ := t₀) hT Nat.zero_lt_one
  have hleft_const : Tendsto (impulsiveState A cascadeInput t₀ TSeq lamSeq X₀)
      (𝓝[<] t₁) (𝓝 xEq) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀₁] with s hs
    exact (hxEq s hs.1).symm
  have hleft_pre : preJumpState A cascadeInput TSeq lamSeq X₀ 1 = xEq :=
    tendsto_nhds_unique (tendsto_impulsiveState_left hT 0) hleft_const
  have hfire : xEq = preJumpState A cascadeInput TSeq lamSeq X₀ 1 + lamSeq 1 • cascadeInput := by
    rw [← hxEq t₁ ht₀₁, impulsiveState_firingTime hT 1]
  have hcoord := congr_fun hfire 0
  simp only [hleft_pre, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cascadeInput_zero,
    mul_one] at hcoord
  linarith [hlam 1]

/-- No constant function $t \mapsto x_{\mathrm{eq}}$ satisfies
`Papers.«arxiv-2311.06087».IsImpulsiveSolution` with
input vector `Papers.«arxiv-2311.06087».cascadeInput` when $T_n > 0$ and $\lambda_n > 0$. -/
theorem not_isImpulsiveSolution_const {A : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (hT : ∀ n, 0 < TSeq n) (hlam : ∀ n, 0 < lamSeq n) (xEq : Fin 3 → ℝ) :
    ¬ IsImpulsiveSolution A cascadeInput t₀ TSeq lamSeq X₀ (fun _ ↦ xEq) := by
  intro hsol
  have hleft : Tendsto (fun _ : ℝ ↦ xEq) (𝓝[<] (firingTime t₀ TSeq 1))
      (𝓝 (preJumpState A cascadeInput TSeq lamSeq X₀ 1)) :=
    hsol.tendsto_left_preJumpState hT 0
  have hright : Tendsto (fun _ : ℝ ↦ xEq) (𝓝[>] (firingTime t₀ TSeq 1))
      (𝓝 (preJumpState A cascadeInput TSeq lamSeq X₀ 1 + lamSeq 1 • cascadeInput)) :=
    hsol.tendsto_right_firingTime hT 1
  have hpre : xEq = preJumpState A cascadeInput TSeq lamSeq X₀ 1 :=
    tendsto_nhds_unique tendsto_const_nhds hleft
  have hpost : xEq = preJumpState A cascadeInput TSeq lamSeq X₀ 1 + lamSeq 1 • cascadeInput :=
    tendsto_nhds_unique tendsto_const_nhds hright
  have hcoord := congr_fun (hpre.symm.trans hpost) 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cascadeInput_zero, mul_one] at hcoord
  linarith [hlam 1]

/-- Under any admissible pulse-modulation pair `Papers.«arxiv-2311.06087».IsAdmissibleModulation`,
the autonomous
closed-loop trajectory driven by `Papers.«arxiv-2311.06087».cascadeInput` admits no constant
equilibrium state on
$(t_0, \infty)$. -/
theorem not_exists_const_closedLoop_impulsiveState {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (C : Fin 3 → ℝ) (t₀ : ℝ) (X₀ : Fin 3 → ℝ) :
    ¬ ∃ xEq : Fin 3 → ℝ, ∀ t > t₀,
      impulsiveState A cascadeInput t₀
        (closedLoopTSeq A cascadeInput C Φ F X₀)
        (closedLoopLamSeq A cascadeInput C Φ F X₀) X₀ t = xEq :=
  not_exists_const_impulsiveState
    (closedLoopTSeq_pos hMod A cascadeInput C X₀)
    (closedLoopLamSeq_pos hMod A cascadeInput C X₀)

end NoConstantEquilibria

/-! ### 2. Pre-jump discrete return map -/

section ReturnMap

/-- Pre-jump discrete return map $Q(\xi) = e^{\Phi(C \xi) A} (\xi + F(C \xi) B)$ advancing the state
immediately before a firing instant to the state immediately before the next firing instant. -/
noncomputable def returnMap (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  NormedSpace.exp (Φ (dotProduct C ξ) • A) *ᵥ (ξ + F (dotProduct C ξ) • B)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».returnMap` as a self-map on $\mathbb{R}^3$.
-/
theorem returnMap_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (Φ F : ℝ → ℝ) :
    returnMap A B C Φ F =
      fun ξ ↦ NormedSpace.exp (Φ (dotProduct C ξ) • A) *ᵥ (ξ + F (dotProduct C ξ) • B) := rfl

@[simp, grind =]
lemma returnMap_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (Φ F : ℝ → ℝ)
    (ξ : Fin 3 → ℝ) :
    returnMap A B C Φ F ξ =
      NormedSpace.exp (Φ (dotProduct C ξ) • A) *ᵥ (ξ + F (dotProduct C ξ) • B) := rfl

/-- One-step recurrence expressing `Papers.«arxiv-2311.06087».closedLoopPreJump` via
`Papers.«arxiv-2311.06087».returnMap`. -/
theorem closedLoopPreJump_succ_eq_returnMap (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) :
    closedLoopPreJump A B C Φ F X₀ (n + 1) =
      returnMap A B C Φ F (closedLoopPreJump A B C Φ F X₀ n) := by
  rw [closedLoopPreJump_succ, closedLoopTSeq_def, closedLoopLamSeq_def, returnMap_apply]

/-- The autonomous pre-jump sequence `Papers.«arxiv-2311.06087».closedLoopPreJump` equals the
$n$-fold iterate of
`Papers.«arxiv-2311.06087».returnMap`. -/
theorem closedLoopPreJump_eq_iterate_returnMap (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) :
    closedLoopPreJump A B C Φ F X₀ n = (returnMap A B C Φ F)^[n] X₀ := by
  induction n with
  | zero => simp
  | succ k ih => rw [closedLoopPreJump_succ_eq_returnMap, ih, Function.iterate_succ_apply']

/-- Starting at a fixed point $Q(X) = X$ of `Papers.«arxiv-2311.06087».returnMap` yields the
constant pre-jump
sequence $X_n = X$ for all $n \in \mathbb{N}$. -/
theorem closedLoopPreJump_of_returnMap_eq {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ}
    {Φ F : ℝ → ℝ} {X : Fin 3 → ℝ} (hfix : returnMap A B C Φ F X = X) (n : ℕ) :
    closedLoopPreJump A B C Φ F X n = X := by
  rw [closedLoopPreJump_eq_iterate_returnMap, Function.IsFixedPt.iterate hfix n]

/-- Starting at a fixed point $Q(X) = X$ of `Papers.«arxiv-2311.06087».returnMap` yields the
constant inter-firing
period $T_n = \Phi(C X)$ for all $n \in \mathbb{N}$. -/
theorem closedLoopTSeq_of_returnMap_eq {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ}
    {Φ F : ℝ → ℝ} {X : Fin 3 → ℝ} (hfix : returnMap A B C Φ F X = X) (n : ℕ) :
    closedLoopTSeq A B C Φ F X n = Φ (dotProduct C X) := by
  rw [closedLoopTSeq_def, closedLoopPreJump_of_returnMap_eq hfix]

/-- Starting at a fixed point $Q(X) = X$ of `Papers.«arxiv-2311.06087».returnMap` yields the
constant bolus amplitude
$\lambda_n = F(C X)$ for all $n \in \mathbb{N}$. -/
theorem closedLoopLamSeq_of_returnMap_eq {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ}
    {Φ F : ℝ → ℝ} {X : Fin 3 → ℝ} (hfix : returnMap A B C Φ F X = X) (n : ℕ) :
    closedLoopLamSeq A B C Φ F X n = F (dotProduct C X) := by
  rw [closedLoopLamSeq_def, closedLoopPreJump_of_returnMap_eq hfix]

end ReturnMap

/-! ### 3. Invertibility of `1 - exp (T • A)`, fixed point vs. post-jump state, and refutation -/

section FixedPointAndPostJump

/-- Factored determinant
$\det(I - e^{T A}) = (1 - e^{-a_1 T})(1 - e^{-a_2 T})(1 - e^{-a_3 T})$ for
`Papers.«arxiv-2311.06087».cascadeMatrix`. -/
theorem det_one_sub_exp_cascadeMatrix (a₁ a₂ a₃ g₁ g₂ T : ℝ) :
    (1 - NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂)).det =
      (1 - Real.exp (-a₁ * T)) * (1 - Real.exp (-a₂ * T)) * (1 - Real.exp (-a₃ * T)) := by
  rw [Matrix.det_fin_three]
  simp

private lemma one_sub_exp_neg_mul_pos {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    0 < 1 - Real.exp (-a * T) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos ha hT)))

private lemma cascadeInput_nonneg (j : Fin 3) : 0 ≤ cascadeInput j := by
  fin_cases j <;> simp

/-- For $a_1, a_2, a_3 > 0$ and $T > 0$, $\det(I - e^{T A})$ is strictly positive for
`Papers.«arxiv-2311.06087».cascadeMatrix`. -/
theorem det_one_sub_exp_cascadeMatrix_pos {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    0 < (1 - NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂)).det := by
  rw [det_one_sub_exp_cascadeMatrix]
  exact mul_pos (mul_pos (one_sub_exp_neg_mul_pos ha₁ hT) (one_sub_exp_neg_mul_pos ha₂ hT))
    (one_sub_exp_neg_mul_pos ha₃ hT)

/-- For $a_1, a_2, a_3 > 0$ and $T > 0$, $I - e^{T A}$ is invertible (`IsUnit`) for
`Papers.«arxiv-2311.06087».cascadeMatrix`. -/
theorem isUnit_one_sub_exp_cascadeMatrix {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    IsUnit (1 - NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (det_one_sub_exp_cascadeMatrix_pos ha₁ ha₂ ha₃ hT).ne'.isUnit

/-- Post-jump state $x(t_n^+) = \lambda (I - e^{T A})^{-1} B$ of a $T$-periodic 1-cycle with bolus
dose $\lambda$. -/
noncomputable def oneCyclePostJump (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ)
    (lam T : ℝ) : Fin 3 → ℝ :=
  lam • ((1 - NormedSpace.exp (T • A))⁻¹ *ᵥ B)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».oneCyclePostJump`. -/
theorem oneCyclePostJump_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ) (lam T : ℝ) :
    oneCyclePostJump A B lam T = lam • ((1 - NormedSpace.exp (T • A))⁻¹ *ᵥ B) := rfl

/-- Pre-jump fixed point $X = \lambda (I - e^{T A})^{-1} e^{T A} B$ solving the 1-cycle return
equation $X = e^{T A}(X + \lambda B)$. -/
noncomputable def oneCycleFixedPoint (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ)
    (lam T : ℝ) : Fin 3 → ℝ :=
  lam • ((1 - NormedSpace.exp (T • A))⁻¹ *ᵥ (NormedSpace.exp (T • A) *ᵥ B))

/-- Definitional expansion of `Papers.«arxiv-2311.06087».oneCycleFixedPoint`. -/
theorem oneCycleFixedPoint_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ) (lam T : ℝ) :
    oneCycleFixedPoint A B lam T =
      lam • ((1 - NormedSpace.exp (T • A))⁻¹ *ᵥ (NormedSpace.exp (T • A) *ᵥ B)) := rfl

/-- When $I - e^{T A}$ is invertible, $X = e^{T A}(X + \lambda B)$ holds if and only if
$X = \lambda (I - e^{T A})^{-1} e^{T A} B$ (`Papers.«arxiv-2311.06087».oneCycleFixedPoint`). -/
theorem eq_oneCycleFixedPoint_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ} {lam T : ℝ}
    (hU : IsUnit (1 - NormedSpace.exp (T • A))) (X : Fin 3 → ℝ) :
    X = NormedSpace.exp (T • A) *ᵥ (X + lam • B) ↔ X = oneCycleFixedPoint A B lam T := by
  set E := NormedSpace.exp (T • A)
  have hdet : IsUnit (1 - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hlin : X = E *ᵥ (X + lam • B) ↔ (1 - E) *ᵥ X = lam • (E *ᵥ B) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_iff_eq_add'.symm
  rw [hlin, oneCycleFixedPoint_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv := congr_arg ((1 - E)⁻¹ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hinv
  · rw [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

/-- When $I - e^{T A}$ is invertible, `Papers.«arxiv-2311.06087».oneCycleFixedPoint` is the unique
solution of
$X = e^{T A}(X + \lambda B)$. -/
theorem existsUnique_fixedPoint_oneCycle {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {lam T : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A))) :
    ∃! X : Fin 3 → ℝ, X = NormedSpace.exp (T • A) *ᵥ (X + lam • B) :=
  ⟨oneCycleFixedPoint A B lam T, (eq_oneCycleFixedPoint_iff hU _).mpr rfl,
    fun _ hX ↦ (eq_oneCycleFixedPoint_iff hU _).mp hX⟩

/-- Specialization of `Papers.«arxiv-2311.06087».eq_oneCycleFixedPoint_iff` to
`Papers.«arxiv-2311.06087».cascadeMatrix` for
$a_1, a_2, a_3 > 0$ and $T > 0$. -/
theorem eq_oneCycleFixedPoint_cascade_iff {a₁ a₂ a₃ g₁ g₂ : ℝ} (B : Fin 3 → ℝ) (lam : ℝ) {T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) (X : Fin 3 → ℝ) :
    X = NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ (X + lam • B) ↔
      X = oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) B lam T :=
  eq_oneCycleFixedPoint_iff (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT) X

/-- Specialization of `Papers.«arxiv-2311.06087».existsUnique_fixedPoint_oneCycle` to
`Papers.«arxiv-2311.06087».cascadeMatrix` for
$a_1, a_2, a_3 > 0$ and $T > 0$. -/
theorem existsUnique_fixedPoint_oneCycle_cascade {a₁ a₂ a₃ g₁ g₂ : ℝ} (B : Fin 3 → ℝ) (lam : ℝ)
    {T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    ∃! X : Fin 3 → ℝ,
      X = NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ (X + lam • B) :=
  existsUnique_fixedPoint_oneCycle (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT)

/-- When $I - e^{T A}$ is invertible, any fixed point $Q(X) = X$ of
`Papers.«arxiv-2311.06087».returnMap` with
$\Phi(C X) = T$ and $F(C X) = \lambda$ coincides with
`Papers.«arxiv-2311.06087».oneCycleFixedPoint`. -/
theorem eq_oneCycleFixedPoint_of_returnMap_eq {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ}
    {Φ F : ℝ → ℝ} {X : Fin 3 → ℝ} {lam T : ℝ}
    (hU : IsUnit (1 - NormedSpace.exp (T • A)))
    (hfix : returnMap A B C Φ F X = X)
    (hT : Φ (dotProduct C X) = T) (hlam : F (dotProduct C X) = lam) :
    X = oneCycleFixedPoint A B lam T := by
  refine (eq_oneCycleFixedPoint_iff hU X).mp ?_
  have h := hfix.symm
  rwa [returnMap_apply, hT, hlam] at h

/-- Conversely, when $I - e^{T A}$ is invertible and $\Phi, F$ evaluate to $T, \lambda$ at the
output of `Papers.«arxiv-2311.06087».oneCycleFixedPoint`,
`Papers.«arxiv-2311.06087».oneCycleFixedPoint` is a fixed point of
`Papers.«arxiv-2311.06087».returnMap`. -/
theorem returnMap_oneCycleFixedPoint {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ}
    {Φ F : ℝ → ℝ} {lam T : ℝ}
    (hU : IsUnit (1 - NormedSpace.exp (T • A)))
    (hT : Φ (dotProduct C (oneCycleFixedPoint A B lam T)) = T)
    (hlam : F (dotProduct C (oneCycleFixedPoint A B lam T)) = lam) :
    returnMap A B C Φ F (oneCycleFixedPoint A B lam T) = oneCycleFixedPoint A B lam T := by
  rw [returnMap_apply, hT, hlam]
  exact ((eq_oneCycleFixedPoint_iff hU (oneCycleFixedPoint A B lam T)).mpr rfl).symm

/-- Adding the bolus jump $\lambda B$ to the pre-jump fixed point
`Papers.«arxiv-2311.06087».oneCycleFixedPoint`
recovers the post-jump vector `Papers.«arxiv-2311.06087».oneCyclePostJump`. -/
theorem oneCycleFixedPoint_add_smul_eq_oneCyclePostJump {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B : Fin 3 → ℝ} {lam T : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A))) :
    oneCycleFixedPoint A B lam T + lam • B = oneCyclePostJump A B lam T := by
  set E := NormedSpace.exp (T • A)
  have hdet : IsUnit (1 - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [oneCycleFixedPoint_def, oneCyclePostJump_def, ← smul_add]
  congr 1
  have hB : B = (1 - E)⁻¹ *ᵥ ((1 - E) *ᵥ B) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  calc (1 - E)⁻¹ *ᵥ (E *ᵥ B) + B
      = (1 - E)⁻¹ *ᵥ (E *ᵥ B) + (1 - E)⁻¹ *ᵥ ((1 - E) *ᵥ B) := by nth_rw 2 [hB]
    _ = (1 - E)⁻¹ *ᵥ (E *ᵥ B + (1 - E) *ᵥ B) := (Matrix.mulVec_add _ _ _).symm
    _ = (1 - E)⁻¹ *ᵥ B := by rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]

/-- Specialization of `Papers.«arxiv-2311.06087».oneCycleFixedPoint_add_smul_eq_oneCyclePostJump` to
`Papers.«arxiv-2311.06087».cascadeMatrix` for $a_1, a_2, a_3 > 0$ and $T > 0$. -/
theorem oneCycleFixedPoint_add_smul_eq_oneCyclePostJump_cascade {a₁ a₂ a₃ g₁ g₂ : ℝ}
    (B : Fin 3 → ℝ) (lam : ℝ) {T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) B lam T + lam • B =
      oneCyclePostJump (cascadeMatrix a₁ a₂ a₃ g₁ g₂) B lam T :=
  oneCycleFixedPoint_add_smul_eq_oneCyclePostJump
    (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT)

/-- Propagating `Papers.«arxiv-2311.06087».oneCyclePostJump` over one period $T$ under $e^{T A}$
yields the pre-jump
fixed point `Papers.«arxiv-2311.06087».oneCycleFixedPoint`. -/
theorem exp_mulVec_oneCyclePostJump {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ} {lam T : ℝ}
    (hU : IsUnit (1 - NormedSpace.exp (T • A))) :
    NormedSpace.exp (T • A) *ᵥ oneCyclePostJump A B lam T = oneCycleFixedPoint A B lam T := by
  rw [← oneCycleFixedPoint_add_smul_eq_oneCyclePostJump hU]
  exact ((eq_oneCycleFixedPoint_iff hU _).mpr rfl).symm

/-- Specialization of `Papers.«arxiv-2311.06087».exp_mulVec_oneCyclePostJump` to
`Papers.«arxiv-2311.06087».cascadeMatrix` for
$a_1, a_2, a_3 > 0$ and $T > 0$. -/
theorem exp_mulVec_oneCyclePostJump_cascade {a₁ a₂ a₃ g₁ g₂ : ℝ} (B : Fin 3 → ℝ) (lam : ℝ) {T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
        oneCyclePostJump (cascadeMatrix a₁ a₂ a₃ g₁ g₂) B lam T =
      oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) B lam T :=
  exp_mulVec_oneCyclePostJump (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT)

/-- Whenever $C B = 0$ and $I - e^{T A}$ is invertible, the pre-jump fixed point
`Papers.«arxiv-2311.06087».oneCycleFixedPoint` and post-jump state
`Papers.«arxiv-2311.06087».oneCyclePostJump` have identical linear
output $C X$. -/
theorem dotProduct_oneCycleFixedPoint_eq_oneCyclePostJump {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B C : Fin 3 → ℝ} {lam T : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A)))
    (hCB : dotProduct C B = 0) :
    dotProduct C (oneCycleFixedPoint A B lam T) =
      dotProduct C (oneCyclePostJump A B lam T) := by
  rw [← oneCycleFixedPoint_add_smul_eq_oneCyclePostJump hU, dotProduct_add, dotProduct_smul,
    hCB, smul_zero, add_zero]

/-- Specialization of `Papers.«arxiv-2311.06087».dotProduct_oneCycleFixedPoint_eq_oneCyclePostJump`
to the cascaded
PK triple `(cascadeMatrix, cascadeInput, cascadeOutput)`. -/
theorem dotProduct_oneCycleFixedPoint_eq_oneCyclePostJump_cascade {a₁ a₂ a₃ g₁ g₂ : ℝ}
    (lam : ℝ) {T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    dotProduct cascadeOutput
        (oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T) =
      dotProduct cascadeOutput
        (oneCyclePostJump (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T) :=
  dotProduct_oneCycleFixedPoint_eq_oneCyclePostJump
    (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT) dotProduct_cascadeOutput_cascadeInput

/-- Identity $(I - e^{T A}) X_{\mathrm{post}} = \lambda B$ satisfied by
`Papers.«arxiv-2311.06087».oneCyclePostJump`
whenever $I - e^{T A}$ is invertible. -/
theorem oneCyclePostJump_sub_exp_mulVec_self {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {lam T : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A))) :
    oneCyclePostJump A B lam T - NormedSpace.exp (T • A) *ᵥ oneCyclePostJump A B lam T =
      lam • B := by
  set E := NormedSpace.exp (T • A)
  have hdet : IsUnit (1 - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  calc oneCyclePostJump A B lam T - E *ᵥ oneCyclePostJump A B lam T
      = (1 - E) *ᵥ oneCyclePostJump A B lam T := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    _ = lam • (((1 - E) * (1 - E)⁻¹) *ᵥ B) := by
        rw [oneCyclePostJump_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = lam • B := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Exact fixed-point residual of `Papers.«arxiv-2311.06087».oneCyclePostJump` in the 1-cycle
equation
$X = e^{T A}(X + \lambda B)$: substituting $X_{\mathrm{post}} = \lambda (I - e^{T A})^{-1} B$ leaves
the nonzero discrepancy $\lambda (I - e^{T A}) B$. -/
theorem oneCyclePostJump_sub_exp_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {lam T : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A))) :
    oneCyclePostJump A B lam T -
        NormedSpace.exp (T • A) *ᵥ (oneCyclePostJump A B lam T + lam • B) =
      lam • ((1 - NormedSpace.exp (T • A)) *ᵥ B) := by
  rw [Matrix.mulVec_add, sub_add_eq_sub_sub, oneCyclePostJump_sub_exp_mulVec_self hU,
    Matrix.mulVec_smul, ← smul_sub, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- For `Papers.«arxiv-2311.06087».cascadeMatrix` with $a_1, a_2, a_3 > 0$, $T > 0$, and $\lambda
\ne 0$, the
post-jump vector $\lambda (I - e^{T A})^{-1} B$ is strictly distinct from the pre-jump fixed point
`Papers.«arxiv-2311.06087».oneCycleFixedPoint`. -/
theorem oneCyclePostJump_ne_oneCycleFixedPoint_cascade {a₁ a₂ a₃ g₁ g₂ lam T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) (hlam : lam ≠ 0) :
    oneCyclePostJump (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T ≠
      oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T := by
  intro heq
  have hadd := oneCycleFixedPoint_add_smul_eq_oneCyclePostJump_cascade (g₁ := g₁) (g₂ := g₂)
    cascadeInput lam ha₁ ha₂ ha₃ hT
  rw [← heq] at hadd
  have hcoord := congr_fun hadd 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cascadeInput_zero, mul_one,
    add_eq_left] at hcoord
  exact hlam hcoord

/-- Non-fixed-point property of the post-jump vector: for `Papers.«arxiv-2311.06087».cascadeMatrix`
with
$a_1, a_2, a_3 > 0$, $T > 0$, and $\lambda \ne 0$, the vector $\lambda (I - e^{T A})^{-1} B$
(`Papers.«arxiv-2311.06087».oneCyclePostJump`) does not satisfy $X = e^{T A}(X + \lambda B)$. -/
theorem oneCyclePostJump_ne_exp_mulVec_cascade {a₁ a₂ a₃ g₁ g₂ lam T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) (hlam : lam ≠ 0) :
    oneCyclePostJump (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T ≠
      NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
        (oneCyclePostJump (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T +
          lam • cascadeInput) := by
  intro heq
  have hU := isUnit_one_sub_exp_cascadeMatrix (g₁ := g₁) (g₂ := g₂) ha₁ ha₂ ha₃ hT
  have hres := oneCyclePostJump_sub_exp_mulVec (B := cascadeInput) (lam := lam) hU
  rw [sub_eq_zero.mpr heq] at hres
  have hcoord := congr_fun hres.symm 0
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply_eq, exp_cascadeMatrix_zero_zero,
    cascadeInput_zero, cascadeInput_one, cascadeInput_two, mul_one, mul_zero, add_zero] at hcoord
  exact mul_ne_zero hlam (one_sub_exp_neg_mul_pos ha₁ hT).ne' hcoord

/-- Positive-dose specialization of
`Papers.«arxiv-2311.06087».oneCyclePostJump_ne_exp_mulVec_cascade` for
$\lambda > 0$. -/
theorem oneCyclePostJump_ne_exp_mulVec_cascade_of_pos {a₁ a₂ a₃ g₁ g₂ lam T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) (hlam : 0 < lam) :
    oneCyclePostJump (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T ≠
      NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
        (oneCyclePostJump (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T +
          lam • cascadeInput) :=
  oneCyclePostJump_ne_exp_mulVec_cascade ha₁ ha₂ ha₃ hT hlam.ne'

private lemma inv_one_sub_exp_cascadeMatrix_mulVec_zero {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) (v : Fin 3 → ℝ) :
    ((1 - NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂))⁻¹ *ᵥ v) 0 =
      v 0 / (1 - Real.exp (-a₁ * T)) := by
  set E := NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂)
  set z := (1 - E)⁻¹ *ᵥ v
  have hU := isUnit_one_sub_exp_cascadeMatrix (g₁ := g₁) (g₂ := g₂) ha₁ ha₂ ha₃ hT
  have hdet : IsUnit (1 - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hz : ((1 - E) *ᵥ z) 0 = v 0 := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  simp only [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2), exp_cascadeMatrix_zero_zero,
    exp_cascadeMatrix_zero_one, exp_cascadeMatrix_zero_two, sub_zero, zero_mul, add_zero] at hz
  exact eq_div_of_mul_eq (one_sub_exp_neg_mul_pos ha₁ hT).ne' (by linarith)

/-- Exact first-compartment coordinate $\frac{\lambda}{1 - e^{-a_1 T}}$ of
`Papers.«arxiv-2311.06087».oneCyclePostJump` for `Papers.«arxiv-2311.06087».cascadeMatrix`. -/
theorem oneCyclePostJump_cascade_zero {a₁ a₂ a₃ g₁ g₂ : ℝ} (lam : ℝ) {T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    oneCyclePostJump (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T 0 =
      lam / (1 - Real.exp (-a₁ * T)) := by
  rw [oneCyclePostJump_def, Pi.smul_apply, smul_eq_mul,
    inv_one_sub_exp_cascadeMatrix_mulVec_zero ha₁ ha₂ ha₃ hT cascadeInput, cascadeInput_zero,
    mul_one_div]

/-- Exact first-compartment coordinate $\frac{\lambda e^{-a_1 T}}{1 - e^{-a_1 T}}$ of
`Papers.«arxiv-2311.06087».oneCycleFixedPoint` for `Papers.«arxiv-2311.06087».cascadeMatrix`. -/
theorem oneCycleFixedPoint_cascade_zero {a₁ a₂ a₃ g₁ g₂ : ℝ} (lam : ℝ) {T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T 0 =
      lam * Real.exp (-a₁ * T) / (1 - Real.exp (-a₁ * T)) := by
  have hadd := congr_fun
    (oneCycleFixedPoint_add_smul_eq_oneCyclePostJump_cascade (g₁ := g₁) (g₂ := g₂)
      cascadeInput lam ha₁ ha₂ ha₃ hT) 0
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cascadeInput_zero, mul_one,
    oneCyclePostJump_cascade_zero lam ha₁ ha₂ ha₃ hT] at hadd
  have hsub : oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T 0 =
      lam / (1 - Real.exp (-a₁ * T)) - lam := eq_sub_of_add_eq hadd
  rw [hsub, div_sub' (one_sub_exp_neg_mul_pos ha₁ hT).ne']
  congr 1
  ring

private lemma inv_one_sub_exp_cascadeMatrix_mulVec_nonneg {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hT : 0 < T)
    {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∀ i : Fin 3, 0 ≤ ((1 - NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂))⁻¹ *ᵥ v) i := by
  set E := NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂)
  set z := (1 - E)⁻¹ *ᵥ v
  have hU := isUnit_one_sub_exp_cascadeMatrix (g₁ := g₁) (g₂ := g₂) ha₁ ha₂ ha₃ hT
  have hdet : IsUnit (1 - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hz_eq : (1 - E) *ᵥ z = v := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hEnn := isEntrywiseNonneg_exp_cascadeMatrix (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) hg₁ hg₂ hT.le
  have hz0 : 0 ≤ z 0 := by
    rw [show z 0 = v 0 / (1 - Real.exp (-a₁ * T)) from
      inv_one_sub_exp_cascadeMatrix_mulVec_zero ha₁ ha₂ ha₃ hT v]
    exact div_nonneg (hv 0) (one_sub_exp_neg_mul_pos ha₁ hT).le
  have hz1 : 0 ≤ z 1 := by
    have h1 := congr_fun hz_eq 1
    simp only [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2), exp_cascadeMatrix_one_one,
      exp_cascadeMatrix_one_two, zero_sub, sub_zero, zero_mul, add_zero] at h1
    have hprod : 0 ≤ (1 - Real.exp (-a₂ * T)) * z 1 := by
      have heq : (1 - Real.exp (-a₂ * T)) * z 1 = v 1 + E 1 0 * z 0 := by linarith
      rw [heq]
      exact add_nonneg (hv 1) (mul_nonneg (hEnn.apply 1 0) hz0)
    exact nonneg_of_mul_nonneg_right hprod (one_sub_exp_neg_mul_pos ha₂ hT)
  have hz2 : 0 ≤ z 2 := by
    have h2 := congr_fun hz_eq 2
    simp only [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
      Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1), exp_cascadeMatrix_two_two,
      zero_sub] at h2
    have hprod : 0 ≤ (1 - Real.exp (-a₃ * T)) * z 2 := by
      have heq : (1 - Real.exp (-a₃ * T)) * z 2 = v 2 + E 2 0 * z 0 + E 2 1 * z 1 := by linarith
      rw [heq]
      exact add_nonneg (add_nonneg (hv 2) (mul_nonneg (hEnn.apply 2 0) hz0))
        (mul_nonneg (hEnn.apply 2 1) hz1)
    exact nonneg_of_mul_nonneg_right hprod (one_sub_exp_neg_mul_pos ha₃ hT)
  intro i
  fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2

/-- Entrywise nonnegativity of $(I - e^{T A})^{-1}$ for `Papers.«arxiv-2311.06087».cascadeMatrix`
when
$a_1, a_2, a_3 > 0$, $g_1, g_2 \ge 0$, and $T > 0$. -/
theorem isEntrywiseNonneg_inv_one_sub_exp_cascadeMatrix {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hT : 0 < T) :
    ((1 - NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂))⁻¹).IsEntrywiseNonneg :=
  (Matrix.isEntrywiseNonneg_iff_forall_mulVec_nonneg _).mpr fun _ hx ↦
    inv_one_sub_exp_cascadeMatrix_mulVec_nonneg ha₁ ha₂ ha₃ hg₁ hg₂ hT hx

/-- Coordinatewise nonnegativity of `Papers.«arxiv-2311.06087».oneCyclePostJump` for
`Papers.«arxiv-2311.06087».cascadeMatrix` and
`Papers.«arxiv-2311.06087».cascadeInput` when $a_1, a_2, a_3 > 0$, $g_1, g_2 \ge 0$, $\lambda \ge
0$, and $T > 0$. -/
theorem oneCyclePostJump_cascade_nonneg {a₁ a₂ a₃ g₁ g₂ lam T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hlam : 0 ≤ lam) (hT : 0 < T) (i : Fin 3) :
    0 ≤ oneCyclePostJump (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T i := by
  rw [oneCyclePostJump_def, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hlam
    (inv_one_sub_exp_cascadeMatrix_mulVec_nonneg ha₁ ha₂ ha₃ hg₁ hg₂ hT cascadeInput_nonneg i)

/-- Coordinatewise nonnegativity of `Papers.«arxiv-2311.06087».oneCycleFixedPoint` for
`Papers.«arxiv-2311.06087».cascadeMatrix` and
`Papers.«arxiv-2311.06087».cascadeInput` when $a_1, a_2, a_3 > 0$, $g_1, g_2 \ge 0$, $\lambda \ge
0$, and $T > 0$. -/
theorem oneCycleFixedPoint_cascade_nonneg {a₁ a₂ a₃ g₁ g₂ lam T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hlam : 0 ≤ lam) (hT : 0 < T) (i : Fin 3) :
    0 ≤ oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T i := by
  have hEB : ∀ j : Fin 3,
      0 ≤ (NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ cascadeInput) j :=
    (isEntrywiseNonneg_exp_cascadeMatrix hg₁ hg₂ hT.le).mulVec_nonneg cascadeInput_nonneg
  rw [oneCycleFixedPoint_def, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hlam
    (inv_one_sub_exp_cascadeMatrix_mulVec_nonneg ha₁ ha₂ ha₃ hg₁ hg₂ hT hEB i)

end FixedPointAndPostJump

/-! ### 4. Normalized 1-cycle output profile and periodic 1-cycle trajectories -/

section XiProfileAndPeriodicOrbit

/-- Normalized 1-cycle linear-output profile
$\xi_T(\tau) = C e^{\tau A} (I - e^{T A})^{-1} B$. -/
noncomputable def xiProfile (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (T τ : ℝ) : ℝ :=
  dotProduct C (NormedSpace.exp (τ • A) *ᵥ ((1 - NormedSpace.exp (T • A))⁻¹ *ᵥ B))

/-- Definitional expansion of `Papers.«arxiv-2311.06087».xiProfile`. -/
theorem xiProfile_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (T τ : ℝ) :
    xiProfile A B C T τ =
      dotProduct C (NormedSpace.exp (τ • A) *ᵥ ((1 - NormedSpace.exp (T • A))⁻¹ *ᵥ B)) := rfl

/-- Continuous-time linear PK output $\bar{y}(t)$ along the $(\lambda, T)$ 1-cycle initialized at
`Papers.«arxiv-2311.06087».oneCycleFixedPoint`. -/
noncomputable def oneCycleLinearOutput (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (t₀ lam T t : ℝ) : ℝ :=
  impulsiveLinearOutput A B C t₀ (fun _ ↦ T) (fun _ ↦ lam) (oneCycleFixedPoint A B lam T) t

/-- Definitional expansion of `Papers.«arxiv-2311.06087».oneCycleLinearOutput`. -/
theorem oneCycleLinearOutput_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (t₀ lam T t : ℝ) :
    oneCycleLinearOutput A B C t₀ lam T t =
      impulsiveLinearOutput A B C t₀ (fun _ ↦ T) (fun _ ↦ lam)
        (oneCycleFixedPoint A B lam T) t := rfl

/-- Continuous-time nonlinear Wiener PK/PD output $y(t) = \varphi(\bar{y}(t))$ along the
$(\lambda, T)$ 1-cycle initialized at `Papers.«arxiv-2311.06087».oneCycleFixedPoint`. -/
noncomputable def oneCycleWienerOutput (C₅₀ γ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B C : Fin 3 → ℝ) (t₀ lam T t : ℝ) : ℝ :=
  impulsiveWienerOutput C₅₀ γ A B C t₀ (fun _ ↦ T) (fun _ ↦ lam)
    (oneCycleFixedPoint A B lam T) t

/-- Definitional expansion of `Papers.«arxiv-2311.06087».oneCycleWienerOutput`. -/
theorem oneCycleWienerOutput_def (C₅₀ γ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (t₀ lam T t : ℝ) :
    oneCycleWienerOutput C₅₀ γ A B C t₀ lam T t =
      impulsiveWienerOutput C₅₀ γ A B C t₀ (fun _ ↦ T) (fun _ ↦ lam)
        (oneCycleFixedPoint A B lam T) t := rfl

/-- Pointwise Hill-function composition identity $y(t) = \varphi(\bar{y}(t))$ relating
`Papers.«arxiv-2311.06087».oneCycleWienerOutput` to
`Papers.«arxiv-2311.06087».oneCycleLinearOutput`. -/
theorem oneCycleWienerOutput_eq_hillPD (C₅₀ γ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B C : Fin 3 → ℝ) (t₀ lam T t : ℝ) :
    oneCycleWienerOutput C₅₀ γ A B C t₀ lam T t =
      hillPD C₅₀ γ (oneCycleLinearOutput A B C t₀ lam T t) := by
  rw [oneCycleWienerOutput_def, impulsiveWienerOutput_def, oneCycleLinearOutput_def]

/-- Continuity of the normalized 1-cycle profile $\tau \mapsto \xi_T(\tau)$ on $\mathbb{R}$. -/
theorem continuous_xiProfile (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (T : ℝ) :
    Continuous (xiProfile A B C T) := by
  set v := (1 - NormedSpace.exp (T • A))⁻¹ *ᵥ B
  have hexp : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • A) *ᵥ v) := by
    refine continuous_iff_continuousAt.mpr fun τ ↦ ?_
    have hd := hasDerivAt_exp_sub_mulVec A 0 v τ
    simpa only [sub_zero] using hd.continuousAt
  exact continuous_const.dotProduct hexp

private lemma xiProfile_zero_eq_xiProfile_self_of_isUnit {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B C : Fin 3 → ℝ} {T : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A)))
    (hCB : dotProduct C B = 0) :
    xiProfile A B C T 0 = xiProfile A B C T T := by
  set E := NormedSpace.exp (T • A)
  have hdet : IsUnit (1 - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hv : (1 - E)⁻¹ *ᵥ B - E *ᵥ ((1 - E)⁻¹ *ᵥ B) = B := by
    calc (1 - E)⁻¹ *ᵥ B - E *ᵥ ((1 - E)⁻¹ *ᵥ B)
        = (1 - E) *ᵥ ((1 - E)⁻¹ *ᵥ B) := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      _ = ((1 - E) * (1 - E)⁻¹) *ᵥ B := by rw [Matrix.mulVec_mulVec]
      _ = B := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsub : xiProfile A B C T 0 - xiProfile A B C T T = 0 := by
    rw [xiProfile_def, xiProfile_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
      ← dotProduct_sub, hv, hCB]
  exact sub_eq_zero.mp hsub

/-- Endpoint matching $\xi_T(0) = \xi_T(T)$ for the cascaded PK realization when
$a_1, a_2, a_3 > 0$ and $T > 0$. -/
theorem xiProfile_zero_eq_xiProfile_self {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    xiProfile (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T 0 =
      xiProfile (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T T :=
  xiProfile_zero_eq_xiProfile_self_of_isUnit
    (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT) dotProduct_cascadeOutput_cascadeInput

/-- Nonnegativity $\xi_T(\tau) \ge 0$ of the normalized 1-cycle profile for the cascaded PK
realization when $a_1, a_2, a_3 > 0$, $g_1, g_2 \ge 0$, $T > 0$, and $\tau \ge 0$. -/
theorem xiProfile_nonneg {a₁ a₂ a₃ g₁ g₂ T τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hT : 0 < T) (hτ : 0 ≤ τ) :
    0 ≤ xiProfile (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T τ := by
  have hz := inv_one_sub_exp_cascadeMatrix_mulVec_nonneg (g₁ := g₁) (g₂ := g₂)
    ha₁ ha₂ ha₃ hg₁ hg₂ hT cascadeInput_nonneg
  rw [xiProfile_def, dotProduct_cascadeOutput]
  exact (isEntrywiseNonneg_exp_cascadeMatrix hg₁ hg₂ hτ).mulVec_nonneg hz 2

private lemma preJumpState_oneCycleFixedPoint_of_isUnit {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B : Fin 3 → ℝ} {lam T : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A))) (n : ℕ) :
    preJumpState A B (fun _ ↦ T) (fun _ ↦ lam) (oneCycleFixedPoint A B lam T) n =
      oneCycleFixedPoint A B lam T := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [preJumpState_succ, ih]
    exact ((eq_oneCycleFixedPoint_iff hU _).mpr rfl).symm

/-- Stationarity of `Papers.«arxiv-2311.06087».preJumpState` at
`Papers.«arxiv-2311.06087».oneCycleFixedPoint` for
`Papers.«arxiv-2311.06087».cascadeMatrix` and `Papers.«arxiv-2311.06087».cascadeInput` when $a_1,
a_2, a_3 > 0$ and $T > 0$. -/
theorem preJumpState_oneCycleFixedPoint {a₁ a₂ a₃ g₁ g₂ : ℝ} (lam : ℝ) {T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) (n : ℕ) :
    preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput (fun _ ↦ T) (fun _ ↦ lam)
        (oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T) n =
      oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T :=
  preJumpState_oneCycleFixedPoint_of_isUnit (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT) n

private lemma oneCycleLinearOutput_eq_mul_xiProfile_of_mem_Ico {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B C : Fin 3 → ℝ} {t₀ lam T τ : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A)))
    (hT : 0 < T) (n : ℕ) (hτ : τ ∈ Set.Ico 0 T) :
    oneCycleLinearOutput A B C t₀ lam T (t₀ + n * T + τ) = lam * xiProfile A B C T τ := by
  have hmem : t₀ + n * T + τ ∈
      Set.Ico (firingTime t₀ (fun _ ↦ T) n) (firingTime t₀ (fun _ ↦ T) (n + 1)) := by
    rw [firingTime_const, firingTime_const, Nat.cast_succ, right_distrib, one_mul]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [oneCycleLinearOutput_def, impulsiveLinearOutput_def,
    impulsiveState_eq_of_mem_Ico (fun _ ↦ hT) hmem, firingTime_const, add_sub_cancel_left,
    preJumpState_oneCycleFixedPoint_of_isUnit hU n,
    oneCycleFixedPoint_add_smul_eq_oneCyclePostJump hU, oneCyclePostJump_def,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, xiProfile_def]

private lemma oneCycleLinearOutput_eq_mul_xiProfile_of_isUnit {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B C : Fin 3 → ℝ} {t₀ lam T τ : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A)))
    (hCB : dotProduct C B = 0) (hT : 0 < T) (n : ℕ) (hτ : τ ∈ Set.Icc 0 T) :
    oneCycleLinearOutput A B C t₀ lam T (t₀ + n * T + τ) = lam * xiProfile A B C T τ := by
  rcases lt_or_eq_of_le hτ.2 with hlt | hEq
  · exact oneCycleLinearOutput_eq_mul_xiProfile_of_mem_Ico hU hT n ⟨hτ.1, hlt⟩
  · rw [hEq]
    have hshift : t₀ + (n : ℝ) * T + T = t₀ + ((n + 1 : ℕ) : ℝ) * T + 0 := by
      push_cast; ring
    rw [hshift, oneCycleLinearOutput_eq_mul_xiProfile_of_mem_Ico hU hT (n + 1) ⟨le_rfl, hT⟩,
      xiProfile_zero_eq_xiProfile_self_of_isUnit hU hCB]

/-- Exact scaling identity $\bar{y}(t_0 + n T + \tau) = \lambda \xi_T(\tau)$ for all $n \in
\mathbb{N}$ and $\tau \in [0, T]$ along the cascaded PK 1-cycle when $a_1, a_2, a_3 > 0$ and
$T > 0$. -/
theorem oneCycleLinearOutput_eq_mul_xiProfile {a₁ a₂ a₃ g₁ g₂ : ℝ} (t₀ lam : ℝ) {T τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) (n : ℕ) (hτ : τ ∈ Set.Icc 0 T) :
    oneCycleLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ lam T (t₀ + n * T + τ) =
      lam * xiProfile (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T τ :=
  oneCycleLinearOutput_eq_mul_xiProfile_of_isUnit
    (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT)
    dotProduct_cascadeOutput_cascadeInput hT n hτ

private lemma impulsiveState_oneCycleFixedPoint_add_period_of_isUnit {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B : Fin 3 → ℝ} {t₀ lam T t : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A)))
    (hT : 0 < T) (ht : t₀ ≤ t) :
    impulsiveState A B t₀ (fun _ ↦ T) (fun _ ↦ lam) (oneCycleFixedPoint A B lam T) (t + T) =
      impulsiveState A B t₀ (fun _ ↦ T) (fun _ ↦ lam) (oneCycleFixedPoint A B lam T) t := by
  have hdiv : Tendsto (firingTime t₀ (fun _ ↦ T)) atTop atTop :=
    tendsto_firingTime_atTop_of_le hT fun _ ↦ le_rfl
  obtain ⟨n, htn⟩ := exists_mem_Ico_firingTime hdiv ht
  have htT : t + T ∈
      Set.Ico (firingTime t₀ (fun _ ↦ T) (n + 1)) (firingTime t₀ (fun _ ↦ T) (n + 2)) := by
    rw [firingTime_const, firingTime_const] at htn ⊢
    push_cast at htn ⊢
    exact ⟨by linarith [htn.1], by linarith [htn.2]⟩
  rw [impulsiveState_eq_of_mem_Ico (fun _ ↦ hT) htT,
    impulsiveState_eq_of_mem_Ico (fun _ ↦ hT) htn,
    preJumpState_oneCycleFixedPoint_of_isUnit hU (n + 1),
    preJumpState_oneCycleFixedPoint_of_isUnit hU n,
    firingTime_const, firingTime_const]
  have htime : t + T - (t₀ + ((n + 1 : ℕ) : ℝ) * T) = t - (t₀ + (n : ℝ) * T) := by
    push_cast; ring
  rw [htime]

/-- Periodicity $\bar{y}(t + T) = \bar{y}(t)$ on $[t_0, \infty)$ of
`Papers.«arxiv-2311.06087».oneCycleLinearOutput`
for the cascaded PK realization when $a_1, a_2, a_3 > 0$ and $T > 0$. -/
theorem oneCycleLinearOutput_add_period {a₁ a₂ a₃ g₁ g₂ : ℝ} (t₀ lam : ℝ) {T t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) (ht : t₀ ≤ t) :
    oneCycleLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ lam T (t + T) =
      oneCycleLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ lam T t := by
  rw [oneCycleLinearOutput_def, oneCycleLinearOutput_def, impulsiveLinearOutput_def,
    impulsiveLinearOutput_def, impulsiveState_oneCycleFixedPoint_add_period_of_isUnit
      (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT) hT ht]

/-- Periodicity $y(t + T) = y(t)$ on $[t_0, \infty)$ of
`Papers.«arxiv-2311.06087».oneCycleWienerOutput` for the
cascaded PK/PD realization when $a_1, a_2, a_3 > 0$ and $T > 0$. -/
theorem oneCycleWienerOutput_add_period (C₅₀ γ : ℝ) {a₁ a₂ a₃ g₁ g₂ : ℝ} (t₀ lam : ℝ) {T t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) (ht : t₀ ≤ t) :
    oneCycleWienerOutput C₅₀ γ (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ lam T (t + T) =
      oneCycleWienerOutput C₅₀ γ (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ lam T t := by
  rw [oneCycleWienerOutput_eq_hillPD, oneCycleWienerOutput_eq_hillPD,
    oneCycleLinearOutput_add_period t₀ lam ha₁ ha₂ ha₃ hT ht]

/-- Continuity on $[t_0, \infty)$ of `Papers.«arxiv-2311.06087».oneCycleLinearOutput` for the
cascaded PK
realization when $T > 0$. -/
theorem continuousOn_oneCycleLinearOutput {a₁ a₂ a₃ g₁ g₂ t₀ lam T : ℝ} (hT : 0 < T) :
    ContinuousOn
      (oneCycleLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput t₀ lam T)
      (Set.Ici t₀) :=
  continuousOn_impulsiveLinearOutput dotProduct_cascadeOutput_cascadeInput (fun _ ↦ hT)
    (tendsto_firingTime_atTop_of_le hT fun _ ↦ le_rfl)

private lemma image_oneCycleLinearOutput_Ici_of_isUnit {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B C : Fin 3 → ℝ} {t₀ lam T : ℝ} (hU : IsUnit (1 - NormedSpace.exp (T • A)))
    (hCB : dotProduct C B = 0) (hT : 0 < T) :
    oneCycleLinearOutput A B C t₀ lam T '' Set.Ici t₀ =
      (fun τ ↦ lam * xiProfile A B C T τ) '' Set.Icc 0 T := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hdiv : Tendsto (firingTime t₀ (fun _ ↦ T)) atTop atTop :=
      tendsto_firingTime_atTop_of_le hT fun _ ↦ le_rfl
    obtain ⟨n, htn⟩ := exists_mem_Ico_firingTime hdiv ht
    rw [firingTime_const, firingTime_const, Nat.cast_succ, right_distrib, one_mul] at htn
    refine ⟨t - (t₀ + n * T), ⟨by linarith [htn.1], by linarith [htn.2]⟩, ?_⟩
    have hdecomp : t = t₀ + n * T + (t - (t₀ + n * T)) := by ring
    conv_rhs => rw [hdecomp]
    exact (oneCycleLinearOutput_eq_mul_xiProfile_of_isUnit hU hCB hT n
      ⟨by linarith [htn.1], by linarith [htn.2]⟩).symm
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨t₀ + (0 : ℕ) * T + τ, ?_, ?_⟩
    · rw [Set.mem_Ici]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith [hτ.1]
    · exact oneCycleLinearOutput_eq_mul_xiProfile_of_isUnit hU hCB hT 0 hτ

/-- Image identity equating the range of `Papers.«arxiv-2311.06087».oneCycleLinearOutput` over
$[t_0, \infty)$ to
the range of $\tau \mapsto \lambda \xi_T(\tau)$ over $[0, T]$ for the cascaded PK realization when
$a_1, a_2, a_3 > 0$ and $T > 0$. -/
theorem image_oneCycleLinearOutput_Ici {a₁ a₂ a₃ g₁ g₂ : ℝ} (t₀ lam : ℝ) {T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    oneCycleLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput t₀ lam T ''
        Set.Ici t₀ =
      (fun τ ↦ lam *
        xiProfile (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T τ) ''
        Set.Icc 0 T :=
  image_oneCycleLinearOutput_Ici_of_isUnit
    (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT) dotProduct_cascadeOutput_cascadeInput hT

/-- Nonnegativity $\bar{y}(t) \ge 0$ for all $t \ge t_0$ of
`Papers.«arxiv-2311.06087».oneCycleLinearOutput` along
the cascaded PK 1-cycle when $a_1, a_2, a_3 > 0$, $g_1, g_2 \ge 0$, $\lambda \ge 0$, and $T > 0$.
-/
theorem oneCycleLinearOutput_nonneg {a₁ a₂ a₃ g₁ g₂ : ℝ} (t₀ : ℝ) {lam T t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hlam : 0 ≤ lam) (hT : 0 < T) (ht : t₀ ≤ t) :
    0 ≤ oneCycleLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      t₀ lam T t := by
  have hmem : oneCycleLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      t₀ lam T t ∈
      oneCycleLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ lam T '' Set.Ici t₀ := ⟨t, ht, rfl⟩
  rw [image_oneCycleLinearOutput_Ici t₀ lam ha₁ ha₂ ha₃ hT] at hmem
  rcases hmem with ⟨τ, hτ, hEq⟩
  rw [← hEq]
  exact mul_nonneg hlam (xiProfile_nonneg ha₁ ha₂ ha₃ hg₁ hg₂ hT hτ.1)

end XiProfileAndPeriodicOrbit

/-! ### 5. Exact Jacobian of `returnMap` and local orbital stability -/

section ReturnJacobianAndStability

/-- Dose-sensitivity vector $J = e^{T A} B$ in the closed-loop 1-cycle linearization. -/
noncomputable def returnGainJ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ) (T : ℝ) :
    Fin 3 → ℝ :=
  NormedSpace.exp (T • A) *ᵥ B

/-- Definitional expansion of `Papers.«arxiv-2311.06087».returnGainJ`. -/
theorem returnGainJ_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ) (T : ℝ) :
    returnGainJ A B T = NormedSpace.exp (T • A) *ᵥ B := rfl

/-- Period-sensitivity vector $D = A X$ in the closed-loop 1-cycle linearization. -/
def returnGainD (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  A *ᵥ X

/-- Definitional expansion of `Papers.«arxiv-2311.06087».returnGainD`. -/
theorem returnGainD_def (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Fin 3 → ℝ) :
    returnGainD A X = A *ᵥ X := rfl

/-- Combined modulation feedback column vector
$K = F'(C X) J + \Phi'(C X) D$ in the closed-loop 1-cycle linearization. -/
noncomputable def returnGainK (A : Matrix (Fin 3) (Fin 3) ℝ) (B X : Fin 3 → ℝ)
    (T dF dPhi : ℝ) : Fin 3 → ℝ :=
  dF • returnGainJ A B T + dPhi • returnGainD A X

/-- Definitional expansion of `Papers.«arxiv-2311.06087».returnGainK`. -/
theorem returnGainK_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B X : Fin 3 → ℝ)
    (T dF dPhi : ℝ) :
    returnGainK A B X T dF dPhi = dF • returnGainJ A B T + dPhi • returnGainD A X := rfl

/-- Closed-loop return-map Jacobian matrix $Q'(X) = e^{T A} + K C$ at a fixed point $X$ with
inter-dose period $T = \Phi(C X)$ and modulation slopes $d_F = F'(C X)$, $d_\Phi = \Phi'(C X)$. -/
noncomputable def returnJacobian (A : Matrix (Fin 3) (Fin 3) ℝ) (B C X : Fin 3 → ℝ)
    (T dF dPhi : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (T • A) + Matrix.vecMulVec (returnGainK A B X T dF dPhi) C

/-- Definitional expansion of `Papers.«arxiv-2311.06087».returnJacobian`. -/
theorem returnJacobian_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B C X : Fin 3 → ℝ)
    (T dF dPhi : ℝ) :
    returnJacobian A B C X T dF dPhi =
      NormedSpace.exp (T • A) + Matrix.vecMulVec (returnGainK A B X T dF dPhi) C := rfl

/-- Action of `Papers.«arxiv-2311.06087».returnJacobian` on a perturbation vector $v \in
\mathbb{R}^3$:
$Q'(X) v = e^{T A} v + (C v) K$. -/
theorem returnJacobian_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (B C X : Fin 3 → ℝ)
    (T dF dPhi : ℝ) (v : Fin 3 → ℝ) :
    returnJacobian A B C X T dF dPhi *ᵥ v =
      NormedSpace.exp (T • A) *ᵥ v + dotProduct C v • returnGainK A B X T dF dPhi := by
  rw [returnJacobian_def, Matrix.add_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply]
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

private noncomputable def dotProductCLM (C : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin 3, C k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k

private lemma dotProductCLM_apply (C v : Fin 3 → ℝ) :
    dotProductCLM C v = dotProduct C v := by
  simp [dotProductCLM, dotProduct]

private lemma hasFDerivAt_dotProduct (C X : Fin 3 → ℝ) :
    HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ dotProduct C ξ) (dotProductCLM C) X := by
  have heq : (fun ξ : Fin 3 → ℝ ↦ dotProduct C ξ) = dotProductCLM C := by
    funext ξ; exact (dotProductCLM_apply C ξ).symm
  rw [heq]
  exact (dotProductCLM C).hasFDerivAt

/-- Exact Fréchet derivative of `Papers.«arxiv-2311.06087».returnMap` at a 1-cycle fixed point $Q(X)
= X$ with
$\Phi(C X) = T$, $F'(C X) = d_F$, and $\Phi'(C X) = d_\Phi$: its Jacobian matrix is
`Papers.«arxiv-2311.06087».returnJacobian`. -/
theorem hasFDerivAt_returnMap {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ}
    {Φ F : ℝ → ℝ} {X : Fin 3 → ℝ} {T dF dPhi : ℝ}
    (hfix : returnMap A B C Φ F X = X)
    (hT : Φ (dotProduct C X) = T)
    (hdF : HasDerivAt F dF (dotProduct C X))
    (hdPhi : HasDerivAt Φ dPhi (dotProduct C X)) :
    HasFDerivAt (returnMap A B C Φ F)
      (Matrix.mulVecLin (returnJacobian A B C X T dF dPhi)).toContinuousLinearMap X := by
  set y₀ := dotProduct C X
  have hcomm : NormedSpace.exp (T • A) * A = A * NormedSpace.exp (T • A) :=
    ((Commute.refl A).smul_left T).exp_left.eq
  have hC : HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ dotProduct C ξ) (dotProductCLM C) X :=
    hasFDerivAt_dotProduct C X
  have hF_fd : HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ F (dotProduct C ξ))
      (dF • dotProductCLM C) X :=
    hdF.comp_hasFDerivAt X hC
  have hexp_ij : ∀ i j : Fin 3,
      HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ NormedSpace.exp (Φ (dotProduct C ξ) • A) i j)
        ((((A * NormedSpace.exp (T • A)) i j) * dPhi) • dotProductCLM C) X := by
    intro i j
    have hexp_u : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
        ((A * NormedSpace.exp (T • A)) i j) (Φ y₀) := by
      rw [hT, ← hcomm]
      exact Matrix.hasDerivAt_exp_smul_const_apply A T i j
    have hcomp_u : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (Φ u • A) i j)
        (((A * NormedSpace.exp (T • A)) i j) * dPhi) y₀ :=
      hexp_u.comp y₀ hdPhi
    exact hcomp_u.comp_hasFDerivAt X hC
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ returnMap A B C Φ F ξ i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
          (Matrix.mulVecLin (returnJacobian A B C X T dF dPhi)).toContinuousLinearMap) X := by
    intro i
    have hterm : ∀ j : Fin 3,
        HasFDerivAt
          (fun ξ : Fin 3 → ℝ ↦
            NormedSpace.exp (Φ (dotProduct C ξ) • A) i j * (ξ j + F (dotProduct C ξ) * B j))
          (NormedSpace.exp (Φ y₀ • A) i j •
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j +
                B j • (dF • dotProductCLM C)) +
            (X j + F y₀ * B j) •
              ((((A * NormedSpace.exp (T • A)) i j) * dPhi) • dotProductCLM C)) X := by
      intro j
      have hw : HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ ξ j + F (dotProduct C ξ) * B j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j +
            B j • (dF • dotProductCLM C)) X :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.add
          (hF_fd.mul_const (B j))
      exact (hexp_ij i j).mul hw
    have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm j
    have hfun : (fun ξ : Fin 3 → ℝ ↦
        ∑ j ∈ (Finset.univ : Finset (Fin 3)),
          NormedSpace.exp (Φ (dotProduct C ξ) • A) i j * (ξ j + F (dotProduct C ξ) * B j)) =
        fun ξ ↦ returnMap A B C Φ F ξ i := by
      funext ξ
      simp [returnMap_apply, Matrix.mulVec, dotProduct]
    rw [hfun] at hsum
    refine hsum.congr_fderiv ?_
    ext v
    have hAX : ∑ j : Fin 3, (A * NormedSpace.exp (T • A)) i j * (X j + F y₀ * B j) =
        (A *ᵥ X) i := by
      have h1 : ∑ j : Fin 3, (A * NormedSpace.exp (T • A)) i j * (X j + F y₀ * B j) =
          ((A * NormedSpace.exp (T • A)) *ᵥ (X + F y₀ • B)) i := rfl
      rw [h1, ← Matrix.mulVec_mulVec, ← hT]
      have hret : NormedSpace.exp (Φ y₀ • A) *ᵥ (X + F y₀ • B) = X := by
        simpa [returnMap_apply, y₀] using hfix
      rw [hret]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, dotProductCLM_apply, hT, smul_eq_mul,
      returnJacobian_mulVec, returnGainK_def, returnGainJ_def, returnGainD_def,
      Pi.add_apply, Pi.smul_apply]
    have hlhs :
        ∑ x : Fin 3,
            (NormedSpace.exp (T • A) i x * (v x + B x * (dF * dotProduct C v)) +
              (X x + F y₀ * B x) * (((A * NormedSpace.exp (T • A)) i x * dPhi) * dotProduct C v)) =
          (∑ x : Fin 3, NormedSpace.exp (T • A) i x * v x) +
            dotProduct C v * (dF * ∑ x : Fin 3, NormedSpace.exp (T • A) i x * B x +
              dPhi * ∑ x : Fin 3, (A * NormedSpace.exp (T • A)) i x * (X x + F y₀ * B x)) := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hlhs, hAX]
    rfl
  refine (hasFDerivAt_pi'.mpr hcoord).congr_fderiv ?_
  ext v i
  rfl

/-- Local discrete-time asymptotic stability of a 1-cycle fixed point $X$ of
`Papers.«arxiv-2311.06087».returnMap`
whenever its Jacobian `Papers.«arxiv-2311.06087».returnJacobian` is Schur stable. -/
theorem isDiscreteLocallyAsymptoticallyStable_returnMap {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B C : Fin 3 → ℝ} {Φ F : ℝ → ℝ} {X : Fin 3 → ℝ} {T dF dPhi : ℝ}
    (hfix : returnMap A B C Φ F X = X)
    (hT : Φ (dotProduct C X) = T)
    (hdF : HasDerivAt F dF (dotProduct C X))
    (hdPhi : HasDerivAt Φ dPhi (dotProduct C X))
    (hSchur : (returnJacobian A B C X T dF dPhi).IsSchurStable) :
    IsDiscreteLocallyAsymptoticallyStable (returnMap A B C Φ F) X :=
  isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hfix
    (hasFDerivAt_returnMap hfix hT hdF hdPhi) hSchur

/-- Whenever `Papers.«arxiv-2311.06087».returnJacobian` is Schur stable at a 1-cycle fixed point $X$
with
$\Phi(C X) = T$ and $F(C X) = \lambda$, there exists a neighborhood $W \in \mathcal{N}(X)$ such
that for every initial pre-jump state $X_0 \in W$, the closed-loop pre-jump states $X_n \to X$,
inter-firing periods $T_n \to T$, and bolus doses $\lambda_n \to \lambda$ as $n \to \infty$. -/
theorem exists_nhds_tendsto_closedLoop_oneCycle {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B C : Fin 3 → ℝ} {Φ F : ℝ → ℝ} {X : Fin 3 → ℝ} {lam T dF dPhi : ℝ}
    (hfix : returnMap A B C Φ F X = X)
    (hT : Φ (dotProduct C X) = T)
    (hlam : F (dotProduct C X) = lam)
    (hdF : HasDerivAt F dF (dotProduct C X))
    (hdPhi : HasDerivAt Φ dPhi (dotProduct C X))
    (hSchur : (returnJacobian A B C X T dF dPhi).IsSchurStable) :
    ∃ W ∈ 𝓝 X, ∀ X₀ ∈ W,
      Tendsto (closedLoopPreJump A B C Φ F X₀) atTop (𝓝 X) ∧
        Tendsto (closedLoopTSeq A B C Φ F X₀) atTop (𝓝 T) ∧
        Tendsto (closedLoopLamSeq A B C Φ F X₀) atTop (𝓝 lam) := by
  have hst := isDiscreteLocallyAsymptoticallyStable_returnMap hfix hT hdF hdPhi hSchur
  obtain ⟨W, hW, hattr⟩ := hst.exists_mem_nhds_tendsto
  refine ⟨W, hW, fun X₀ hX₀ ↦ ?_⟩
  have hX : Tendsto (closedLoopPreJump A B C Φ F X₀) atTop (𝓝 X) :=
    (hattr X₀ hX₀).congr fun n ↦ (closedLoopPreJump_eq_iterate_returnMap A B C Φ F X₀ n).symm
  have hy : Tendsto (fun n ↦ dotProduct C (closedLoopPreJump A B C Φ F X₀ n))
      atTop (𝓝 (dotProduct C X)) :=
    ((continuous_const.dotProduct continuous_id).tendsto X).comp hX
  have hT_lim : Tendsto (closedLoopTSeq A B C Φ F X₀) atTop (𝓝 T) := by
    rw [← hT]
    exact (hdPhi.continuousAt.tendsto.comp hy).congr fun n ↦
      (closedLoopTSeq_def A B C Φ F X₀ n).symm
  have hlam_lim : Tendsto (closedLoopLamSeq A B C Φ F X₀) atTop (𝓝 lam) := by
    rw [← hlam]
    exact (hdF.continuousAt.tendsto.comp hy).congr fun n ↦
      (closedLoopLamSeq_def A B C Φ F X₀ n).symm
  exact ⟨hX, hT_lim, hlam_lim⟩

end ReturnJacobianAndStability

end Papers.arxiv_2311_06087

end
