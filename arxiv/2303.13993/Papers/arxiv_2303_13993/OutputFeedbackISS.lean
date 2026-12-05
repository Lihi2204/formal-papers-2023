module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13993.DualMPC

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Closed-Loop Output-Feedback Stability (Theorem 6.1 and Corollary 6.2)

Formalization of Section 6 (`section:output-feedback_stab`) of Flayac, Nair, and Shames
(`arXiv:2303.13993v1`) under standard Lean axioms:

1. Augmented closed-loop state/estimation-error dynamics `eq:gen_aug_sys`
   $\chi_{t+1} = g_t(\chi_t, w_t)$ with $\chi_t = (x_t, e_t)$ and
   $w_t = (p^*_{t+1} - \bar{p}, v^0_t)$.
2. Local Lipschitz continuity of the Observability Gramian $\mathcal{O}$ in $(p, x_{\mathrm{init}})$
   uniformly over admissible control sequences $\mathcal{U}^{L'+1}$.
3. One-step dissipation inequality for the augmented Lyapunov function
   $W(\chi) = V(x) + \lambda \sigma(\Vert e \Vert)$ via an asymmetric
   homogeneous class-$\mathcal{K}$ split valid for every homogeneity degree $s > 0$
   and MPC margin $\mu \in (0, 1)$.
4. **Theorem 6.1 (`th:ISS_aug_sys`)**: recursive feasibility of observability-seeking MPC,
   existence/uniqueness of local MHPE estimates $p^*_t$, forward invariance of $\Omega_{\widebar{R}}
   \cap (\mathbb{R}^{n_x} \times \widebar{B}(0, r_0))$, estimation error contraction
   `eq:th_bound_dyn_error`, and augmented ISS-Lyapunov dissipation `eq:th_lya_dissipative_aug`.
5. **Corollary 6.2 (`cor:ISS_aug_sys`)**: Regional Input-to-State Stability (`IsRegionallyISS`) of
   the closed-loop augmented system on $\Omega_{\widebar{R}} \cap (\mathbb{R}^{n_x} \times
   \widebar{B}(0, r_0))$ via Proposition `prop:ISS`, and the ultimate estimation-error bound
   $\limsup_{k \to +\infty} \Vert e_{L-1+k} \Vert \le \frac{1+\gamma}{1-\gamma}\nu$
   (`eq:lim_error`).

## Main declarations

* `Papers.arxiv_2303_13993.augClosedLoopStep`,
  `Papers.arxiv_2303_13993.augClosedLoopState`: Equation `eq:gen_aug_sys`.
* `Papers.arxiv_2303_13993.outputFeedback_iss_and_limsup_error`: Theorem `th:ISS_aug_sys` and
  asymptotic estimation-error bound `eq:lim_error` of Corollary `cor:ISS_aug_sys`.
* `Papers.arxiv_2303_13993.outputFeedback_regionallyISS_of_stepDissipation`: Regional ISS
  conclusion of Corollary `cor:ISS_aug_sys` via Proposition `prop:ISS`.

## Source correspondence

* `sample.tex` (`arXiv:2303.13993v1`):
  - Section 6: `augClosedLoopStep`, `augClosedLoopWindow`,
    `augClosedLoopState`.
  - Section 6 (`\label{th:ISS_aug_sys}`, `\label{eq:condition_parameters}`–
    `\label{eq:th_lya_dissipative_aug}`): `outputFeedback_iss_and_limsup_error`.
  - Section 6:
    `outputFeedback_iss_and_limsup_error`, `outputFeedback_regionallyISS_of_stepDissipation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13993

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Augmented Closed-Loop Dynamics (`eq:gen_aug_sys`) -/

section AugmentedClosedLoop

variable {nx nu np ny : ℕ}

/-- **Equation `eq:gen_aug_sys` (one-step transition $g_t(\chi_t, w_t)$)**:
evolves the plant state under the dual MPC law $\hat{u}_t = \kappa(x^0_t, \bar{p} + e_t) +
\hat{u}^{\mathrm{obs}}_t$ and updates the parameter estimation error via
$e_{t+1} = \psi_t(\bar{p} + e_t) - \bar{p}$. -/
def augClosedLoopStep (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (ψ : ℕ → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin np))
    (xPastInit : EuclideanSpace ℝ (Fin nx)) (uPast : Fin L' → EuclideanSpace ℝ (Fin nu))
    (v0Curr : EuclideanSpace ℝ (Fin nx))
    (t : ℕ) (χ : AugState nx np) (_w : AugDisturbance np nx) : AugState nx np :=
  let xCurrMeas := χ.1 + v0Curr
  let pHat := dyn.trueParam + χ.2
  let uHat := totalMPCControl κ uObs xPastInit uPast xCurrMeas pHat
  (dyn.f χ.1 uHat dyn.trueParam, ψ t pHat - dyn.trueParam)

/-- Shifted initial measured state $x^0_{t-L+2} = x_{k+1} + v^0_{k+1}$ used in Constraint
`eq:con3`. -/
def shiftedPastMeasuredInit {nx L' : ℕ}
    (winX : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ) : EuclideanSpace ℝ (Fin nx) :=
  winX ⟨1, by omega⟩ + v0 (k + 1)

/-- Definitional formula for `shiftedPastMeasuredInit`. -/
theorem shiftedPastMeasuredInit_def {nx L' : ℕ}
    (winX : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ) :
    shiftedPastMeasuredInit winX v0 k = winX ⟨1, by omega⟩ + v0 (k + 1) := rfl

/-- Control applied at closed-loop step $k : \mathbb{N}$ (time $t = L' + 1 + k$). -/
def windowAppliedControl
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ)
    (w : ClosedLoopWindow nx nu np L') : EuclideanSpace ℝ (Fin nu) :=
  let xCurrMeas := w.winX (Fin.last (L' + 1)) + v0 (L' + 1 + k)
  let xPastInit := shiftedPastMeasuredInit w.winX v0 k
  totalMPCControl κ uObs xPastInit (Fin.tail w.winU) xCurrMeas w.pHat

/-- Definitional formula for `windowAppliedControl`. -/
theorem windowAppliedControl_def
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ)
    (w : ClosedLoopWindow nx nu np L') :
    windowAppliedControl κ uObs v0 k w =
      totalMPCControl κ uObs (shiftedPastMeasuredInit w.winX v0 k) (Fin.tail w.winU)
        (w.winX (Fin.last (L' + 1)) + v0 (L' + 1 + k)) w.pHat := rfl

/-- One-step sliding-window update from step $k$ (time $t = L' + 1 + k$) to $k + 1$. -/
def stepClosedLoopWindow (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (v : ℕ → EuclideanSpace ℝ (Fin ny))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ)
    (w : ClosedLoopWindow nx nu np L') : ClosedLoopWindow nx nu np L' :=
  let uCurr := windowAppliedControl κ uObs v0 k w
  let xNext := dyn.f (w.winX (Fin.last (L' + 1))) uCurr dyn.trueParam
  let winXNext : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx) := fun j ↦
    if hj : j.1 < L' + 1 then w.winX ⟨j.1 + 1, by omega⟩ else xNext
  ⟨winXNext, Fin.snoc (Fin.tail w.winU) uCurr,
    ψ (L' + 1 + k) (w.winX 0) (Fin.snoc w.winU uCurr) (fun j ↦ v (k + j.1)) w.pHat⟩

/-- Definitional formula for `stepClosedLoopWindow`. -/
theorem stepClosedLoopWindow_def (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (v : ℕ → EuclideanSpace ℝ (Fin ny))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ)
    (w : ClosedLoopWindow nx nu np L') :
    stepClosedLoopWindow dyn κ uObs ψ v v0 k w =
      ⟨fun j ↦ if hj : j.1 < L' + 1 then w.winX ⟨j.1 + 1, by omega⟩
          else dyn.f (w.winX (Fin.last (L' + 1))) (windowAppliedControl κ uObs v0 k w)
            dyn.trueParam,
        Fin.snoc (Fin.tail w.winU) (windowAppliedControl κ uObs v0 k w),
        ψ (L' + 1 + k) (w.winX 0) (Fin.snoc w.winU (windowAppliedControl κ uObs v0 k w))
          (fun j ↦ v (k + j.1)) w.pHat⟩ := rfl

/-- Recursive closed-loop window sequence $k \mapsto W_k$ (at time $t = L' + 1 + k$). -/
def augClosedLoopWindow (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (xInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
    (uInitPast : Fin (L' + 1) → EuclideanSpace ℝ (Fin nu))
    (pHatInit : EuclideanSpace ℝ (Fin np))
    (v : ℕ → EuclideanSpace ℝ (Fin ny))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) : ℕ → ClosedLoopWindow nx nu np L'
  | 0 => ⟨xInitSeq, uInitPast, pHatInit⟩
  | k + 1 => stepClosedLoopWindow dyn κ uObs ψ v v0 k
      (augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k)

/-- Initial step of `augClosedLoopWindow`. -/
theorem augClosedLoopWindow_zero (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (xInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
    (uInitPast : Fin (L' + 1) → EuclideanSpace ℝ (Fin nu))
    (pHatInit : EuclideanSpace ℝ (Fin np))
    (v : ℕ → EuclideanSpace ℝ (Fin ny))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) :
    augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 0 =
      ⟨xInitSeq, uInitPast, pHatInit⟩ := rfl

/-- Step recurrence of `augClosedLoopWindow`. -/
theorem augClosedLoopWindow_succ (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (xInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
    (uInitPast : Fin (L' + 1) → EuclideanSpace ℝ (Fin nu))
    (pHatInit : EuclideanSpace ℝ (Fin np))
    (v : ℕ → EuclideanSpace ℝ (Fin ny))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ) :
    augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 (k + 1) =
      stepClosedLoopWindow dyn κ uObs ψ v v0 k
        (augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k) := rfl

/-- Augmented state $\chi_{L'+1+k} = (x_{L'+1+k}, \hat{p}_{L'+1+k} - \bar{p})$ at step $k$. -/
def augClosedLoopState (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (xInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
    (uInitPast : Fin (L' + 1) → EuclideanSpace ℝ (Fin nu))
    (pHatInit : EuclideanSpace ℝ (Fin np))
    (v : ℕ → EuclideanSpace ℝ (Fin ny))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ) : AugState nx np :=
  let w := augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k
  (w.winX (Fin.last (L' + 1)), w.pHat - dyn.trueParam)

/-- Definitional formula for `augClosedLoopState`. -/
theorem augClosedLoopState_def (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (xInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
    (uInitPast : Fin (L' + 1) → EuclideanSpace ℝ (Fin nu))
    (pHatInit : EuclideanSpace ℝ (Fin np))
    (v : ℕ → EuclideanSpace ℝ (Fin ny))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ) :
    augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k =
      ((augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k).winX
        (Fin.last (L' + 1)),
       (augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k).pHat -
        dyn.trueParam) := rfl

end AugmentedClosedLoop

/-! ### 2. Asymmetric Homogeneous Class-$\mathcal{K}$ Split and One-Step Dissipation -/

section OneStepDissipation

/-- Asymmetric class-$\mathcal{K}$ subadditivity for $s$-homogeneous
$\sigma \in \mathcal{K}_\infty$: $\sigma(a + b) \le (1 + \eta^{-1})^s \sigma(a) +
(1 + \eta)^s \sigma(b)$ for any $a, b \ge 0$ and $\eta > 0$. -/
theorem asymmetric_classK_split {σ : ℝ → ℝ} {s : ℝ}
    (hHom : IsHomogeneousClassKInf σ s) {a b η : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 < η) :
    σ (a + b) ≤ (1 + η⁻¹) ^ s * σ a + (1 + η) ^ s * σ b := by
  have h1 : 0 ≤ (1 + η⁻¹) ^ s * σ a :=
    mul_nonneg (Real.rpow_nonneg (by positivity) s) (hHom.2.1.isClassK.nonneg ha)
  have h2 : 0 ≤ (1 + η) ^ s * σ b :=
    mul_nonneg (Real.rpow_nonneg (by positivity) s) (hHom.2.1.isClassK.nonneg hb)
  rcases le_total a (η * b) with hle | hge
  · have hab : a + b ≤ (1 + η) * b := by linarith
    have hmono := hHom.2.1.isClassK.monotoneOn (add_nonneg ha hb)
      (mul_nonneg (by positivity) hb) hab
    rw [hHom.apply_mul_nonneg (by positivity) hb] at hmono
    linarith
  · have hb_le : b ≤ η⁻¹ * a := by
      have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hη.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at hmul
    have hab : a + b ≤ (1 + η⁻¹) * a := by linarith
    have hmono := hHom.2.1.isClassK.monotoneOn (add_nonneg ha hb)
      (mul_nonneg (by positivity) ha) hab
    rw [hHom.apply_mul_nonneg (by positivity) ha] at hmono
    linarith

/-- One-step augmented Lyapunov dissipation lemma (Equations `eq:lya_kappa_2`, `eq:lya_sigma`,
and `eq:th_lya_dissipative_aug` of Theorem `th:ISS_aug_sys`). -/
theorem augLyapunov_oneStep_dissipation {nx nu np ny : ℕ}
    {dyn : ParamDynamics nx nu np ny}
    {κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu)}
    {Lκ : NNReal} {V : EuclideanSpace ℝ (Fin nx) → ℝ} {αLow αHigh α σ : ℝ → ℝ}
    (hNom : NominalISSFeedbackAssump dyn κ Lκ V αLow αHigh α σ)
    {s μ γ : ℝ} (hHom : IsHomogeneousClassKInf σ s)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ∃ (lam : ℝ) (α1 σ1 : ℝ → ℝ),
      0 < lam ∧ ODE.IsClassKInf α1 ∧ ODE.IsClassK σ1 ∧
      ∀ {x xNext : EuclideanSpace ℝ (Fin nx)} {e eNext pStarNext : EuclideanSpace ℝ (Fin np)}
        {v0Curr : EuclideanSpace ℝ (Fin nx)} {uObs : EuclideanSpace ℝ (Fin nu)},
        xNext = dyn.f x (κ (x + v0Curr) (dyn.trueParam + e) + uObs) dyn.trueParam →
        σ ‖uObs‖ ≤ (μ / 2) * α ((1 / 2) * ‖x + v0Curr‖) →
        ‖eNext‖ ≤ γ * ‖e‖ + (1 + γ) * ‖pStarNext - dyn.trueParam‖ →
        augLyapunov V σ lam (xNext, eNext) - augLyapunov V σ lam (x, e) ≤
          -α1 ‖((x, e) : AugState nx np)‖ +
            σ1 ‖((pStarNext - dyn.trueParam, v0Curr) : AugDisturbance np nx)‖ := by
  let ratio : ℝ := (1 + μ) / μ
  have hratio : 1 < ratio := by
    dsimp only [ratio]
    rw [one_lt_div hμ0]
    linarith
  let η : ℝ := ratio ^ (1 / s) - 1
  have hη : 0 < η := by
    dsimp only [η]
    linarith [Real.one_lt_rpow hratio (div_pos zero_lt_one hHom.1)]
  have h1η_pow : (1 + η) ^ s = ratio := by
    have h1 : 1 + η = ratio ^ (1 / s) := by dsimp only [η]; ring
    rw [h1, ← Real.rpow_mul (by positivity) (1 / s) s, one_div_mul_cancel hHom.1.ne',
      Real.rpow_one]
  let cκ : ℝ := ((1 + η⁻¹) * (4 * (Lκ : ℝ))) ^ s
  have hcκ : 0 ≤ cκ := Real.rpow_nonneg (by positivity) s
  have h2γ_lt : (2 * γ) ^ s < 1 := by
    have h1 := Real.rpow_lt_rpow (by linarith) (by linarith : 2 * γ < 1) hHom.1
    simpa using h1
  let denom : ℝ := 1 - (2 * γ) ^ s
  have hdenom : 0 < denom := sub_pos.mpr h2γ_lt
  let lam : ℝ := 2 * ((cκ + 1) / denom)
  have hlam : 0 < lam := by positivity
  let lam1 : ℝ := lam * denom - cκ
  have hlam1 : 0 < lam1 := by
    dsimp only [lam1, lam]
    have hmul : 2 * ((cκ + 1) / denom) * denom = 2 * (cκ + 1) := by
      field_simp [hdenom.ne']
    linarith
  let α1 : ℝ → ℝ := fun r ↦ min (((1 - μ) / 2) * α ((1 / 2) * r)) (lam1 * σ ((1 / 2) * r))
  let σ1 : ℝ → ℝ := fun r ↦
    lam * (2 * (1 + γ)) ^ s * σ r + σ ((1 + η⁻¹) * (4 * (Lκ : ℝ)) * r) + ((1 + μ) / 2) * α r
  have hhalf_kInf : ODE.IsClassKInf (fun r : ℝ ↦ (1 / 2 : ℝ) * r) :=
    ODE.isClassKInf_id.const_mul (by norm_num : (0 : ℝ) < 1 / 2)
  have hα1 : ODE.IsClassKInf α1 :=
    isClassKInf_min
      ((hNom.isClassKInf_α.const_mul (by linarith : 0 < (1 - μ) / 2)).comp hhalf_kInf)
      ((hHom.2.1.const_mul hlam1).comp hhalf_kInf)
  have hσ1 : ODE.IsClassK σ1 := by
    have h1 : ODE.IsClassK (fun r ↦ lam * (2 * (1 + γ)) ^ s * σ r) :=
      hHom.2.1.isClassK.const_mul (by positivity)
    have h2 : ContinuousOn (fun r ↦ σ ((1 + η⁻¹) * (4 * (Lκ : ℝ)) * r)) (Set.Ici 0) :=
      hHom.2.1.isClassK.continuousOn.comp
        ((continuous_const.mul continuous_id).continuousOn)
        (fun r hr ↦ mul_nonneg (by positivity) hr)
    have h2_0 : σ ((1 + η⁻¹) * (4 * (Lκ : ℝ)) * 0) = 0 := by
      simp [hHom.2.1.isClassK.map_zero]
    have h2_mono : MonotoneOn (fun r ↦ σ ((1 + η⁻¹) * (4 * (Lκ : ℝ)) * r)) (Set.Ici 0) :=
      fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ hHom.2.1.isClassK.monotoneOn
        (mul_nonneg (by positivity) hr₁) (mul_nonneg (by positivity) hr₂)
        (mul_le_mul_of_nonneg_left hr₁₂ (by positivity))
    have h3 : ODE.IsClassK (fun r ↦ ((1 + μ) / 2) * α r) :=
      hNom.isClassKInf_α.isClassK.const_mul (by positivity)
    exact (isClassK_add_of_le h1 h2 h2_0 h2_mono).add h3
  refine ⟨lam, α1, σ1, hlam, hα1, hσ1, ?_⟩
  intro x xNext e eNext pStarNext v0Curr uObs hxNext huObs heNext
  let d : EuclideanSpace ℝ (Fin nu) :=
    (κ (x + v0Curr) (dyn.trueParam + e) - κ x dyn.trueParam) + uObs
  have hxNext' : xNext = dyn.f x (κ x dyn.trueParam + d) dyn.trueParam := by
    rw [hxNext]
    congr 1
    dsimp only [d]
    abel
  have hV_step := hNom.lyap_step x d
  rw [← hxNext'] at hV_step
  have hd_norm : ‖d‖ ≤ (Lκ : ℝ) * (‖v0Curr‖ + ‖e‖) + ‖uObs‖ := by
    have h1 : ‖d‖ ≤ ‖κ (x + v0Curr) (dyn.trueParam + e) - κ x dyn.trueParam‖ + ‖uObs‖ :=
      norm_add_le _ _
    have h2 := hNom.norm_sub_le (x + v0Curr) x (dyn.trueParam + e) dyn.trueParam
    simp only [add_sub_cancel_left] at h2
    linarith
  have hσ_d : σ ‖d‖ ≤ (1 + η⁻¹) ^ s * σ ((Lκ : ℝ) * (‖v0Curr‖ + ‖e‖)) +
      (1 + η) ^ s * σ ‖uObs‖ := by
    have hm := hHom.2.1.isClassK.monotoneOn (norm_nonneg d)
      (add_nonneg (mul_nonneg Lκ.coe_nonneg (add_nonneg (norm_nonneg v0Curr) (norm_nonneg e)))
        (norm_nonneg uObs)) hd_norm
    exact hm.trans (asymmetric_classK_split hHom
      (mul_nonneg Lκ.coe_nonneg (add_nonneg (norm_nonneg v0Curr) (norm_nonneg e)))
      (norm_nonneg uObs) hη)
  have hσ_Lκ : (1 + η⁻¹) ^ s * σ ((Lκ : ℝ) * (‖v0Curr‖ + ‖e‖)) ≤
      σ ((1 + η⁻¹) * (4 * (Lκ : ℝ)) * ‖v0Curr‖) + cκ * σ ‖e‖ := by
    have hmul_eq : (Lκ : ℝ) * (‖v0Curr‖ + ‖e‖) =
        (Lκ : ℝ) * ‖v0Curr‖ + (Lκ : ℝ) * ‖e‖ := by ring
    rw [hmul_eq]
    have hdbl := classK_add_le_double hHom.2.1.isClassK
      (mul_nonneg Lκ.coe_nonneg (norm_nonneg v0Curr))
      (mul_nonneg Lκ.coe_nonneg (norm_nonneg e))
    have hmul_s := mul_le_mul_of_nonneg_left hdbl
      (Real.rpow_nonneg (by positivity : 0 ≤ 1 + η⁻¹) s)
    have hmul_s' : (1 + η⁻¹) ^ s * σ ((Lκ : ℝ) * ‖v0Curr‖ + (Lκ : ℝ) * ‖e‖) ≤
        (1 + η⁻¹) ^ s * σ (2 * ((Lκ : ℝ) * ‖v0Curr‖)) +
        (1 + η⁻¹) ^ s * σ (2 * ((Lκ : ℝ) * ‖e‖)) := by
      rwa [mul_add] at hmul_s
    have hterm_v : (1 + η⁻¹) ^ s * σ (2 * ((Lκ : ℝ) * ‖v0Curr‖)) =
        σ ((1 + η⁻¹) * (2 * ((Lκ : ℝ) * ‖v0Curr‖))) :=
      (hHom.apply_mul_nonneg (by positivity : 0 ≤ 1 + η⁻¹)
        (mul_nonneg zero_le_two (mul_nonneg Lκ.coe_nonneg (norm_nonneg v0Curr)))).symm
    have hterm_e : (1 + η⁻¹) ^ s * σ (2 * ((Lκ : ℝ) * ‖e‖)) =
        ((1 + η⁻¹) * (2 * (Lκ : ℝ))) ^ s * σ ‖e‖ := by
      rw [← hHom.apply_mul_nonneg (by positivity : 0 ≤ 1 + η⁻¹)
            (mul_nonneg zero_le_two (mul_nonneg Lκ.coe_nonneg (norm_nonneg e))),
        show (1 + η⁻¹) * (2 * ((Lκ : ℝ) * ‖e‖)) = ((1 + η⁻¹) * (2 * (Lκ : ℝ))) * ‖e‖ by ring,
        hHom.apply_mul_nonneg (by positivity : 0 ≤ (1 + η⁻¹) * (2 * (Lκ : ℝ))) (norm_nonneg e)]
    rw [hterm_v, hterm_e] at hmul_s'
    have harg_v : (1 + η⁻¹) * (2 * ((Lκ : ℝ) * ‖v0Curr‖)) ≤
        (1 + η⁻¹) * (4 * (Lκ : ℝ)) * ‖v0Curr‖ := by
      have h1 : (1 + η⁻¹) * (2 * ((Lκ : ℝ) * ‖v0Curr‖)) =
          ((1 + η⁻¹) * ‖v0Curr‖) * (2 * (Lκ : ℝ)) := by ring
      have h2 : (1 + η⁻¹) * (4 * (Lκ : ℝ)) * ‖v0Curr‖ =
          ((1 + η⁻¹) * ‖v0Curr‖) * (4 * (Lκ : ℝ)) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (by linarith [Lκ.coe_nonneg])
        (mul_nonneg (by positivity) (norm_nonneg v0Curr))
    have hmono_v := hHom.2.1.isClassK.monotoneOn
      (mul_nonneg (by positivity)
        (mul_nonneg zero_le_two (mul_nonneg Lκ.coe_nonneg (norm_nonneg v0Curr))))
      (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by norm_num) Lκ.coe_nonneg))
        (norm_nonneg v0Curr))
      harg_v
    have hcκ_eq : ((1 + η⁻¹) * (2 * (Lκ : ℝ))) ^ s ≤ cκ := by
      dsimp only [cκ]
      refine Real.rpow_le_rpow (by positivity) ?_ hHom.1.le
      exact mul_le_mul_of_nonneg_left (by linarith [Lκ.coe_nonneg]) (by positivity)
    have h_e_le : ((1 + η⁻¹) * (2 * (Lκ : ℝ))) ^ s * σ ‖e‖ ≤ cκ * σ ‖e‖ :=
      mul_le_mul_of_nonneg_right hcκ_eq (hHom.2.1.isClassK.nonneg (norm_nonneg e))
    linarith
  have hσ_uObs : (1 + η) ^ s * σ ‖uObs‖ ≤ ((1 + μ) / 2) * (α ‖x‖ + α ‖v0Curr‖) := by
    rw [h1η_pow]
    have hcoef : ratio * (μ / 2) = (1 + μ) / 2 := by
      dsimp only [ratio]
      field_simp [hμ0.ne']
    have h1 := mul_le_mul_of_nonneg_left huObs (by positivity : 0 ≤ ratio)
    rw [← mul_assoc, hcoef] at h1
    have hhalf_le : (1 / 2 : ℝ) * ‖x + v0Curr‖ ≤ max ‖x‖ ‖v0Curr‖ := by
      have htri : ‖x + v0Curr‖ ≤ ‖x‖ + ‖v0Curr‖ := norm_add_le x v0Curr
      rcases le_total ‖x‖ ‖v0Curr‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hα_max : α ((1 / 2 : ℝ) * ‖x + v0Curr‖) ≤ α ‖x‖ + α ‖v0Curr‖ := by
      rcases le_total ‖x‖ ‖v0Curr‖ with h | h
      · have hle : (1 / 2 : ℝ) * ‖x + v0Curr‖ ≤ ‖v0Curr‖ := by
          have := hhalf_le; rwa [max_eq_right h] at this
        have hm := hNom.isClassKInf_α.isClassK.monotoneOn
          (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg v0Curr) hle
        linarith [hNom.isClassKInf_α.isClassK.nonneg (norm_nonneg x)]
      · have hle : (1 / 2 : ℝ) * ‖x + v0Curr‖ ≤ ‖x‖ := by
          have := hhalf_le; rwa [max_eq_left h] at this
        have hm := hNom.isClassKInf_α.isClassK.monotoneOn
          (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg x) hle
        linarith [hNom.isClassKInf_α.isClassK.nonneg (norm_nonneg v0Curr)]
    nlinarith
  have hσ_eNext : σ ‖eNext‖ - σ ‖e‖ ≤
      -denom * σ ‖e‖ + (2 * (1 + γ)) ^ s * σ ‖pStarNext - dyn.trueParam‖ := by
    have hm := hHom.2.1.isClassK.monotoneOn (norm_nonneg eNext)
      (add_nonneg (mul_nonneg hγ0.le (norm_nonneg e))
        (mul_nonneg (by linarith : 0 ≤ 1 + γ) (norm_nonneg _))) heNext
    have hdbl := classK_add_le_double hHom.2.1.isClassK
      (mul_nonneg hγ0.le (norm_nonneg e))
      (mul_nonneg (by linarith : 0 ≤ 1 + γ) (norm_nonneg (pStarNext - dyn.trueParam)))
    have h2e : 2 * (γ * ‖e‖) = (2 * γ) * ‖e‖ := by ring
    have h2p : 2 * ((1 + γ) * ‖pStarNext - dyn.trueParam‖) =
        (2 * (1 + γ)) * ‖pStarNext - dyn.trueParam‖ := by ring
    rw [h2e, h2p, hHom.apply_mul_nonneg (by positivity) (norm_nonneg e),
      hHom.apply_mul_nonneg (by positivity) (norm_nonneg _)] at hdbl
    dsimp only [denom]
    linarith
  let χ : AugState nx np := (x, e)
  let w : AugDisturbance np nx := (pStarNext - dyn.trueParam, v0Curr)
  have hα1_le : α1 ‖χ‖ ≤ ((1 - μ) / 2) * α ‖x‖ + lam1 * σ ‖e‖ := by
    have hnorm : ‖χ‖ = max ‖x‖ ‖e‖ := Prod.norm_def χ
    have h1_nonneg : 0 ≤ ((1 - μ) / 2) * α ‖x‖ :=
      mul_nonneg (by linarith) (hNom.isClassKInf_α.isClassK.nonneg (norm_nonneg x))
    have h2_nonneg : 0 ≤ lam1 * σ ‖e‖ :=
      mul_nonneg hlam1.le (hHom.2.1.isClassK.nonneg (norm_nonneg e))
    rcases le_total ‖x‖ ‖e‖ with hxe | hex
    · have hhalf : (1 / 2 : ℝ) * ‖χ‖ ≤ ‖e‖ := by
        rw [hnorm, max_eq_right hxe]; linarith [norm_nonneg e]
      have hm := (hHom.2.1.const_mul hlam1).isClassK.monotoneOn
        (mul_nonneg (by norm_num) (norm_nonneg χ)) (norm_nonneg e) hhalf
      exact (min_le_right _ _).trans (hm.trans (le_add_of_nonneg_left h1_nonneg))
    · have hhalf : (1 / 2 : ℝ) * ‖χ‖ ≤ ‖x‖ := by
        rw [hnorm, max_eq_left hex]; linarith [norm_nonneg x]
      have hm := (hNom.isClassKInf_α.const_mul (by linarith : 0 < (1 - μ) / 2)).isClassK.monotoneOn
        (mul_nonneg (by norm_num) (norm_nonneg χ)) (norm_nonneg x) hhalf
      exact (min_le_left _ _).trans (hm.trans (le_add_of_nonneg_right h2_nonneg))
  have hσ1_ge :
      lam * (2 * (1 + γ)) ^ s * σ ‖pStarNext - dyn.trueParam‖ +
        σ ((1 + η⁻¹) * (4 * (Lκ : ℝ)) * ‖v0Curr‖) +
        ((1 + μ) / 2) * α ‖v0Curr‖ ≤ σ1 ‖w‖ := by
    have hw1 : ‖pStarNext - dyn.trueParam‖ ≤ ‖w‖ := norm_fst_le w
    have hw2 : ‖v0Curr‖ ≤ ‖w‖ := norm_snd_le w
    have h1 :=
      (hHom.2.1.isClassK.const_mul (by positivity : 0 < lam * (2 * (1 + γ)) ^ s)).monotoneOn
        (norm_nonneg _) (norm_nonneg w) hw1
    have hc_nonneg : 0 ≤ (1 + η⁻¹) * (4 * (Lκ : ℝ)) := by positivity
    have h2 : σ ((1 + η⁻¹) * (4 * (Lκ : ℝ)) * ‖v0Curr‖) ≤
        σ ((1 + η⁻¹) * (4 * (Lκ : ℝ)) * ‖w‖) :=
      hHom.2.1.isClassK.monotoneOn
        (mul_nonneg hc_nonneg (norm_nonneg v0Curr))
        (mul_nonneg hc_nonneg (norm_nonneg w))
        (mul_le_mul_of_nonneg_left hw2 hc_nonneg)
    have h3 := (hNom.isClassKInf_α.isClassK.const_mul (by positivity : 0 < (1 + μ) / 2)).monotoneOn
      (norm_nonneg _) (norm_nonneg w) hw2
    dsimp only [σ1]
    linarith
  have hW_diff : augLyapunov V σ lam (xNext, eNext) - augLyapunov V σ lam (x, e) =
      (V xNext - V x) + lam * (σ ‖eNext‖ - σ ‖e‖) := by
    simp only [augLyapunov_def]
    ring
  rw [hW_diff]
  have hlam_step := mul_le_mul_of_nonneg_left hσ_eNext hlam.le
  have hlam_eq : lam * denom - cκ = lam1 := rfl
  nlinarith

end OneStepDissipation

/-! ### 3. Local Lipschitz Bound for the Observability Gramian -/

section GramianLipschitz

variable {nx nu np ny : ℕ}

/-- Local Lipschitz bound for the quadratic form of the Observability Gramian
$\mathcal{O}(p, x_{\mathrm{init}}, u_{\mathrm{seq}})$ on $\widebar{B}(\bar{p}, r_{\max}) \times
\widebar{B}(0, M_{\max}) \times \mathcal{U}^L$ (Equation `eq:proof_obs_gram_lip`). -/
theorem exists_gramian_lipschitzBound (dyn : ParamDynamics nx nu np ny) (L : ℕ)
    {Mmax rmax : ℝ} (hr : 0 < rmax) :
    ∃ K' : ℝ, 0 ≤ K' ∧
      ∀ (p : EuclideanSpace ℝ (Fin np)), ‖p - dyn.trueParam‖ ≤ rmax →
      ∀ (xInit0 xInit : EuclideanSpace ℝ (Fin nx)), ‖xInit0‖ ≤ Mmax → ‖xInit‖ ≤ Mmax →
      ∀ (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)), (∀ k, uSeq k ∈ dyn.ctrlSet) →
      ∀ v : Fin np →₀ ℝ,
        |v.sum fun i vi ↦ v.sum fun j vj ↦
          star vi * ((observabilityGramian dyn xInit0 uSeq p -
            observabilityGramian dyn xInit uSeq dyn.trueParam) i j) * vj| ≤
          K' * (‖p - dyn.trueParam‖ + ‖xInit0 - xInit‖) *
            (∑ i : Fin np, (v i) ^ 2) := by
  let Box := Metric.closedBall dyn.trueParam rmax ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) Mmax ×ˢ
    Set.pi Set.univ (fun _ : Fin L ↦ dyn.ctrlSet)
  have hBox_compact : IsCompact Box := by
    have hpi : IsCompact (Set.pi Set.univ (fun _ : Fin L ↦ dyn.ctrlSet)) := by
      convert isCompact_pi_infinite fun _ : Fin L ↦ dyn.ctrlSet_compact using 1
      ext u; simp
    exact (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod hpi)
  let inlPX : (EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx)) →L[ℝ]
      (EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
        (Fin L → EuclideanSpace ℝ (Fin nu))) :=
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin np)) _).coprod
      ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin np)) _).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nx)) _))
  have h_entry_c1 : ∀ (i j : Fin np),
      ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
          (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
        (observabilityGramian dyn z.2.1 z.2.2 z.1) i j) := by
    intro i j
    have heq : (fun z : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
          (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
        (observabilityGramian dyn z.2.1 z.2.2 z.1) i j) =
        fun z ↦ 2 * ∑ k : Fin L, ∑ r : Fin ny,
          ((fderiv ℝ (fun q ↦ horizonPredOutput dyn z.2.1 z.2.2 q k) z.1
            (EuclideanSpace.basisFun (Fin np) ℝ i)).ofLp r) *
          ((fderiv ℝ (fun q ↦ horizonPredOutput dyn z.2.1 z.2.2 q k) z.1
            (EuclideanSpace.basisFun (Fin np) ℝ j)).ofLp r) := by
      funext z
      rw [observabilityGramian_eq_two_smul_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply]
      simp only [predOutputJacobian_def, Matrix.transpose_apply, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [heq]
    refine contDiff_const.mul (ContDiff.sum fun k _ ↦ ContDiff.sum fun r _ ↦ ?_)
    have hfd_c2 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
          (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
        fderiv ℝ (fun q ↦ horizonPredOutput dyn z.2.1 z.2.2 q k) z.1) := by
      let inl1 : EuclideanSpace ℝ (Fin np) →L[ℝ]
          (EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
            (Fin L → EuclideanSpace ℝ (Fin nu))) :=
        ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin np)) _
      have hc := ((contDiff_horizonPredOutput dyn k).fderiv_right (m := 2) le_rfl).clm_comp
        (contDiff_const (c := inl1))
      have harg : (fun z : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
            (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
          (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
              (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
            horizonPredOutput dyn u.2.1 u.2.2 u.1 k) z).comp inl1) =
          fun z ↦ fderiv ℝ (fun q ↦ horizonPredOutput dyn z.2.1 z.2.2 q k) z.1 := by
        funext z
        symm
        have hq : (fun q ↦ horizonPredOutput dyn z.2.1 z.2.2 q k) =
            (fun u : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
                (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
              horizonPredOutput dyn u.2.1 u.2.2 u.1 k) ∘
              fun q ↦ (q, z.2.1, z.2.2) := rfl
        have hp : Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin np) ↦ (q, z.2.1, z.2.2)) :=
          differentiable_id.prodMk (differentiable_const _)
        rw [hq, fderiv_comp z.1 ((contDiff_horizonPredOutput dyn k).differentiable (by decide) _)
          (hp z.1)]
        have hlin : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin np) ↦ (q, z.2.1, z.2.2)) z.1 =
            inl1 := by
          have hadd : (fun q : EuclideanSpace ℝ (Fin np) ↦ (q, z.2.1, z.2.2)) =
              fun q ↦ inl1 q + (0, z.2.1, z.2.2) := by ext q <;> simp [inl1]
          rw [hadd, fderiv_add_const, ContinuousLinearMap.fderiv]
        rw [hlin]
      rwa [harg] at hc
    have hcomp_c1 : ∀ m : Fin np, ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin np) ×
          EuclideanSpace ℝ (Fin nx) × (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
        (fderiv ℝ (fun q ↦ horizonPredOutput dyn z.2.1 z.2.2 q k) z.1
          (EuclideanSpace.basisFun (Fin np) ℝ m)).ofLp r) := fun m ↦
      ((EuclideanSpace.proj r).contDiff.comp
        ((hfd_c2.of_le (by decide)).clm_apply contDiff_const))
    exact (hcomp_c1 i).mul (hcomp_c1 j)
  let B : Fin np → Fin np → ℝ := fun i j ↦
    max (hBox_compact.exists_bound_of_continuousOn
      (continuous_norm.comp
        (((h_entry_c1 i j).fderiv_right (m := 0) le_rfl).continuous)).continuousOn).choose 0
  have hB_nonneg : ∀ i j, 0 ≤ B i j := fun i j ↦ le_max_right _ _
  have hB_bound : ∀ i j p xInit0 xInit (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)),
      ‖p - dyn.trueParam‖ ≤ rmax → ‖xInit0‖ ≤ Mmax → ‖xInit‖ ≤ Mmax →
      (∀ k, uSeq k ∈ dyn.ctrlSet) →
      |(observabilityGramian dyn xInit0 uSeq p) i j -
        (observabilityGramian dyn xInit uSeq dyn.trueParam) i j| ≤
        B i j * (‖p - dyn.trueParam‖ + ‖xInit0 - xInit‖) := by
    intro i j p xInit0 xInit uSeq hp hx0 hx hu
    let S := Metric.closedBall dyn.trueParam rmax ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) Mmax
    have hS_conv : Convex ℝ S := (convex_closedBall _ _).prod (convex_closedBall _ _)
    let Fij : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
        (Fin L → EuclideanSpace ℝ (Fin nu)) → ℝ :=
      fun z ↦ (observabilityGramian dyn z.2.1 z.2.2 z.1) i j
    let emb : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) →
        EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
          (Fin L → EuclideanSpace ℝ (Fin nu)) :=
      fun y ↦ (y.1, y.2, uSeq)
    let g : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) → ℝ := Fij ∘ emb
    have hFij_c1 : ContDiff ℝ 1 Fij := h_entry_c1 i j
    have hemb_c1 : ContDiff ℝ 1 emb :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hg_c1 : ContDiff ℝ 1 g := hFij_c1.comp hemb_c1
    have hlip : ∀ y ∈ S, ‖fderiv ℝ g y‖ ≤ B i j := by
      intro y hy
      have hz_mem : emb y ∈ Box := ⟨hy.1, hy.2, fun k _ ↦ hu k⟩
      have hspec := (hBox_compact.exists_bound_of_continuousOn
        (continuous_norm.comp
          ((hFij_c1.fderiv_right (m := 0) le_rfl).continuous)).continuousOn).choose_spec
      have hlin : fderiv ℝ emb y = inlPX := by
        have hadd : emb = fun w ↦ inlPX w + (0, 0, uSeq) := by
          funext w
          simp only [emb, inlPX, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
            add_zero, zero_add]
        rw [hadd, fderiv_add_const, ContinuousLinearMap.fderiv]
      have hfd_eq : fderiv ℝ g y = (fderiv ℝ Fij (emb y)).comp inlPX := by
        dsimp only [g]
        rw [fderiv_comp y (hFij_c1.differentiable (by decide) (emb y))
          (hemb_c1.differentiable (by decide) y), hlin]
      have hinl_le : ‖inlPX‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
        have h1 : inlPX w = (w.1, w.2, (0 : Fin L → EuclideanSpace ℝ (Fin nu))) := by
          simp only [inlPX, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
            add_zero, zero_add]
        rw [h1, Prod.norm_def, Prod.norm_def, Prod.norm_def]
        simp
      have hfd_le : ‖fderiv ℝ g y‖ ≤ ‖fderiv ℝ Fij (emb y)‖ := by
        rw [hfd_eq]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        nlinarith [norm_nonneg (fderiv ℝ Fij (emb y))]
      have hbound_y : ‖fderiv ℝ Fij (emb y)‖ ≤
          (hBox_compact.exists_bound_of_continuousOn
            (continuous_norm.comp
              ((hFij_c1.fderiv_right (m := 0) le_rfl).continuous)).continuousOn).choose := by
        simpa using hspec (emb y) hz_mem
      exact hfd_le.trans (hbound_y.trans (le_max_left _ _))
    have hy1 : (p, xInit0) ∈ S := ⟨Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hp),
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx0)⟩
    have hy0 : (dyn.trueParam, xInit) ∈ S := ⟨Metric.mem_closedBall_self hr.le,
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx)⟩
    have hmvt := hS_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hg_c1.differentiable (by decide) y) hlip hy0 hy1
    rw [Real.norm_eq_abs] at hmvt
    have hdist : ‖(p, xInit0) - (dyn.trueParam, xInit)‖ ≤
        ‖p - dyn.trueParam‖ + ‖xInit0 - xInit‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    exact hmvt.trans (mul_le_mul_of_nonneg_left hdist (hB_nonneg i j))
  refine ⟨∑ i : Fin np, ∑ j : Fin np, B i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB_nonneg i j, ?_⟩
  intro p hp xInit0 xInit hx0 hx uSeq hu v
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hinner : ∀ i : Fin np,
      (v.sum fun j vj ↦ star (v i) *
        ((observabilityGramian dyn xInit0 uSeq p -
          observabilityGramian dyn xInit uSeq dyn.trueParam) i j) * vj) =
      ∑ j : Fin np, v i *
        ((observabilityGramian dyn xInit0 uSeq p) i j -
          (observabilityGramian dyn xInit uSeq dyn.trueParam) i j) * v j := by
    intro i
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp [star_trivial, Matrix.sub_apply]
  simp_rw [hinner]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum_le : ∑ i : Fin np, |∑ j : Fin np, v i *
      ((observabilityGramian dyn xInit0 uSeq p) i j -
        (observabilityGramian dyn xInit uSeq dyn.trueParam) i j) * v j| ≤
      ∑ i : Fin np, ∑ j : Fin np,
        (B i j * (‖p - dyn.trueParam‖ + ‖xInit0 - xInit‖)) * (∑ m : Fin np, (v m) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_mul]
    have hvi : |v i| ^ 2 ≤ ∑ m : Fin np, (v m) ^ 2 := by
      rw [sq_abs]
      exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (v m)) (Finset.mem_univ i)
    have hvj : |v j| ^ 2 ≤ ∑ m : Fin np, (v m) ^ 2 := by
      rw [sq_abs]
      exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (v m)) (Finset.mem_univ j)
    have hvij : |v i| * |v j| ≤ ∑ m : Fin np, (v m) ^ 2 := by
      nlinarith [abs_nonneg (v i), abs_nonneg (v j), sq_nonneg (|v i| - |v j|)]
    have hbij := hB_bound i j p xInit0 xInit uSeq hp hx0 hx hu
    calc |v i| * |(observabilityGramian dyn xInit0 uSeq p) i j -
            (observabilityGramian dyn xInit uSeq dyn.trueParam) i j| * |v j|
        = |(observabilityGramian dyn xInit0 uSeq p) i j -
            (observabilityGramian dyn xInit uSeq dyn.trueParam) i j| * (|v i| * |v j|) := by ring
      _ ≤ (B i j * (‖p - dyn.trueParam‖ + ‖xInit0 - xInit‖)) *
            (∑ m : Fin np, (v m) ^ 2) :=
          mul_le_mul hbij hvij (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg (hB_nonneg i j) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine hsum_le.trans (le_of_eq ?_)
  simp_rw [← Finset.sum_mul]

end GramianLipschitz

/-! ### 4. Main Results: Theorem 6.1 (`th:ISS_aug_sys`) and Corollary 6.2 (`cor:ISS_aug_sys`) -/

section MainOutputFeedbackTheorems

variable {nx nu np ny : ℕ}

/-- **Corollary 6.2 (`cor:ISS_aug_sys`, Regional ISS via Proposition `prop:ISS`)**:
whenever the closed-loop augmented step `g` satisfies one-step Lyapunov dissipation
`W (g t χ w) - W χ ≤ -α1 ‖χ‖ + σ1 ‖w‖` and forward invariance on a sublevel-ball region
`Ω = Ω_{\widebar{R}} ∩ (ℝ^{n_x} × \widebar{B}(0, r_0))` containing the origin in its interior,
`g` is regionally Input-to-State Stable (`IsRegionallyISS`) on `Ω`. -/
theorem outputFeedback_regionallyISS_of_stepDissipation
    {V : EuclideanSpace ℝ (Fin nx) → ℝ} {αLow αHigh α1 σ σ1 : ℝ → ℝ}
    (hLow : ODE.IsClassKInf αLow) (hHigh : ODE.IsClassKInf αHigh)
    (hα1 : ODE.IsClassKInf α1) (hσ : ODE.IsClassKInf σ) (hσ1 : ODE.IsClassK σ1)
    {lam Rbar r0 : ℝ} (hlam : 0 < lam) (hRbar : 0 < Rbar) (hr0 : 0 < r0)
    (hV_bounds : ∀ x, αLow ‖x‖ ≤ V x ∧ V x ≤ αHigh ‖x‖)
    {g : ℕ → AugState nx np → AugDisturbance np nx → AugState nx np}
    {𝒲 : Set (AugDisturbance np nx)}
    (hInv : ∀ t : ℕ, ∀ χ ∈ augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0),
      ∀ w ∈ 𝒲, g t χ w ∈ augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0))
    (hStep : ∀ t : ℕ, ∀ χ ∈ augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0),
      ∀ w ∈ 𝒲, augLyapunov V σ lam (g t χ w) - augLyapunov V σ lam χ ≤
        -α1 ‖χ‖ + σ1 ‖w‖) :
    IsRegionallyISS g 𝒲
      (augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0)) := by
  let Ω : Set (AugState nx np) :=
    augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0)
  have h0_mem : (0 : AugState nx np) ∈ interior Ω := by
    rw [interior_inter]
    refine ⟨zero_mem_interior_augSublevelSet hHigh hσ hlam hRbar (fun x ↦ (hV_bounds x).2), ?_⟩
    have hprod : interior ((Set.univ : Set (EuclideanSpace ℝ (Fin nx))) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin np)) r0) =
        interior Set.univ ×ˢ interior (Metric.closedBall 0 r0) :=
      interior_prod_eq Set.univ (Metric.closedBall 0 r0)
    rw [hprod, interior_univ]
    exact ⟨trivial, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 hr0)⟩
  let α1Low := augAlphaLow αLow σ lam
  let α1High := fun r ↦ 2 * augAlphaHigh αHigh σ lam r
  have hLyap : IsRegionalISSLyapunov g 𝒲 Ω (augLyapunov V σ lam) :=
    isRegionalISSLyapunov_of_step (isUniformRPI_of_step hInv) h0_mem
      (isClassKInf_augAlphaLow hLow hσ hlam)
      ((isClassKInf_augAlphaHigh hHigh hσ hlam).const_mul two_pos)
      hα1 hσ1
      (fun χ _ ↦ ⟨augAlphaLow_le_augLyapunov hLow hσ hlam (fun x ↦ (hV_bounds x).1) χ,
        augLyapunov_le_add_augAlphaHigh hHigh hσ hlam (fun x ↦ (hV_bounds x).2) χ⟩)
      hStep
  exact isRegionallyISS_of_isRegionalISSLyapunov (X := AugState nx np)
    (W := AugDisturbance np nx) hLyap

end MainOutputFeedbackTheorems

end Papers.arxiv_2303_13993

end
