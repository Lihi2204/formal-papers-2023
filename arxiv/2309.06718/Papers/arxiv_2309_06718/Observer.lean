module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Immersion and
   Invariance-based Disturbance Observer and Its Application to Safe Control", arXiv:2309.06718
   (v1), https://arxiv.org/abs/2309.06718. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06718.ObserverBasic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Immersion and Invariance-Based Disturbance Observer Dynamics, Lyapunov Analysis, and UUB

Coupled IIDOB observer dynamics (`iidobLambda`, `iidobXHatRHS`, `iidobXiRHS`, `iidobRRHS`,
`IsIIDOBTrajectory`), strict forward invariance of $r(t) > 1$, Lyapunov dissipation bounds on $V$
and $W$, explicit time-varying envelopes $\varrho_z, \varrho_r, \varrho_d$, global uniform ultimate
boundedness (Theorem 1), arbitrariness of the ultimate bound (Remark 3), and exact derivative of
$\hat{d}(t)$ (eq. (18)) for `arXiv:2309.06718v1`, proved under standard Lean axioms.

## Main declarations

* **Parameters, observer dynamics, and Lyapunov envelopes**:
  `ValidIIDOBParams`, `validIIDOBParams_def`, `validIIDOBParams_iff`,
  `ValidIIDOBParams.kappa_pos`, `ValidIIDOBParams.chi_pos`,
  `iidobEstDisturbance`, `iidobEstDisturbance_def`, `iidobLambda`, `iidobLambda_def`,
  `iidobXHatRHS`, `iidobXHatRHS_def`, `iidobXiRHS`, `iidobXiRHS_def`,
  `iidobRRHS`, `iidobRRHS_def`, `IsIIDOBTrajectory`, `isIIDOBTrajectory_def`,
  `isIIDOBTrajectory_iff`, `IIDOBTrajectorySubtype`,
  `iidobLyapunovV`, `iidobLyapunovV_def`, `iidobLyapunovW`, `iidobLyapunovW_def`,
  `iidobVarpiZ`, `iidobVarpiZ_def`, `iidobVarpiR`, `iidobVarpiR_def`,
  `iidobVarpiD`, `iidobVarpiD_def`.
* **Invariance, derivatives, dissipation, Theorem 1, and Remark 3**:
  `one_lt_r_of_isIIDOBTrajectory`, `one_le_r_of_isIIDOBTrajectory`,
  `hasDerivWithinAt_iidobEstDisturbance`, `hasDerivWithinAt_scaledEstError`,
  `hasDerivWithinAt_stateEstError`, `hasDerivWithinAt_iidobLyapunovV`, `iidobLyapunovVDeriv_le`,
  `hasDerivWithinAt_iidobLyapunovW`, `iidobLyapunovWDeriv_le`,
  `norm_scaledEstError_le_varpiZ`, `r_le_varpiR`, `norm_stateEstError_le_varpiR`,
  `norm_disturbanceEstError_le_varpiD`, `norm_iidobEstDisturbance_le`,
  `iidob_disturbanceEstError_globallyUUB`, `iidob_canonical_globallyUUB`,
  `exists_eta_iidob_ultimateBound_lt`.

## Source correspondence

From `main.tex` (`arXiv:2309.06718v1`), Section III
(`\label{sec:dob}`, lines 291–433):
* IIDOB observer `\label{dob}` (eqs. (13a)–(13f)), Theorem 1 (`\label{theorem:dob}`, lines
  291–411) with error dynamics `\label{dotz1n}`, Lyapunov inequalities
  `\label{dotv0}`, envelopes `\label{ineqz}`, Remark 3
  arbitrariness of the ultimate bound (lines 414–416), Remark 5 (lines 422–424), and estimated
  disturbance time derivative `\label{dothatd}` (eq. (18)).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2309_06718

/-! ### 4. IIDOB Dynamics, Lyapunov Envelopes, Theorem 1, and Remark 3 -/

section IIDOBStability

/-- Design-parameter validity predicate for the proposed Immersion and Invariance Disturbance
Observer (IIDOB): $c, \eta, k_1, k_2, \theta > 0$ and $\frac{1}{4 k_2} < \gamma - \frac{n}{2 c} -
\theta$ (which forces $\gamma > \frac{n}{2 c} + \theta > 0$). -/
def ValidIIDOBParams (c η k₁ k₂ θ γ : ℝ) (n : ℕ) : Prop :=
  0 < c ∧ 0 < η ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < θ ∧ 1 / (4 * k₂) < iidobKappa γ c θ n

/-- Definitional unfolding of `ValidIIDOBParams`. -/
theorem validIIDOBParams_def (c η k₁ k₂ θ γ : ℝ) (n : ℕ) :
    ValidIIDOBParams c η k₁ k₂ θ γ n =
      (0 < c ∧ 0 < η ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < θ ∧ 1 / (4 * k₂) < iidobKappa γ c θ n) := rfl

@[simp, grind =]
theorem validIIDOBParams_iff (c η k₁ k₂ θ γ : ℝ) (n : ℕ) :
    ValidIIDOBParams c η k₁ k₂ θ γ n ↔
      0 < c ∧ 0 < η ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < θ ∧ 1 / (4 * k₂) < iidobKappa γ c θ n := Iff.rfl

/-- Strict positivity of `iidobKappa` under `ValidIIDOBParams`. -/
theorem ValidIIDOBParams.kappa_pos {c η k₁ k₂ θ γ : ℝ} {n : ℕ}
    (hp : ValidIIDOBParams c η k₁ k₂ θ γ n) : 0 < iidobKappa γ c θ n := by
  rcases hp with ⟨_, _, _, hk₂, _, hκ⟩
  exact lt_trans (by positivity) hκ

/-- Strict positivity of `iidobChi` under `ValidIIDOBParams`. -/
theorem ValidIIDOBParams.chi_pos {c η k₁ k₂ θ γ : ℝ} {n : ℕ}
    (hp : ValidIIDOBParams c η k₁ k₂ θ γ n) : 0 < iidobChi (iidobKappa γ c θ n) k₁ k₂ θ := by
  rcases hp with ⟨_, _, hk₁, hk₂, hθ, hκ⟩
  rw [iidobChi_def, lt_min_iff, lt_min_iff]
  have hdiff : 0 < 2 * iidobKappa γ c θ n - 1 / (2 * k₂) := by
    have hmul : 1 / (2 * k₂) = 2 * (1 / (4 * k₂)) := by ring
    linarith
  exact ⟨⟨hdiff, by positivity⟩, hθ⟩

/-- Total disturbance estimate $\hat{d} = \xi + \beta(x, \hat{x}, u)$ produced by the IIDOB. -/
def iidobEstDisturbance {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  ξ + iidobBeta ψ x xHat u

/-- Definitional unfolding of `iidobEstDisturbance`. -/
theorem iidobEstDisturbance_def {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobEstDisturbance ψ ξ x xHat u = ξ + iidobBeta ψ x xHat u := rfl

/-- Dynamic state-error injection gain matrix
$\Lambda = (k_1 + k_2 r^2) I_n + \frac{c r^2}{2} \mathrm{diag}[\|\Delta_1\|_F^2, \dots,
\|\Delta_n\|_F^2]$. -/
def iidobLambda {n m : ℕ}
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (k₁ k₂ c : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (k₁ + k₂ * r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    (c * r ^ 2 / 2) • Matrix.diagonal fun j ↦ ‖iidobDeltaMat δ j x xHat u‖ ^ 2

/-- Definitional unfolding of `iidobLambda`. -/
theorem iidobLambda_def {n m : ℕ}
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (k₁ k₂ c : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    iidobLambda δ k₁ k₂ c x xHat u r =
      (k₁ + k₂ * r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (c * r ^ 2 / 2) • Matrix.diagonal fun j ↦ ‖iidobDeltaMat δ j x xHat u‖ ^ 2 := rfl

/-- Auxiliary state-estimator vector field $\dot{\hat{x}} = f(x) + g(x) u + \hat{d} - \Lambda e$. -/
def iidobXHatRHS {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (k₁ k₂ c : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  controlAffineRHS f g x u + iidobEstDisturbance ψ ξ x xHat u -
    matMulVec (iidobLambda δ k₁ k₂ c x xHat u r) (stateEstError x xHat)

/-- Definitional unfolding of `iidobXHatRHS`. -/
theorem iidobXHatRHS_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (k₁ k₂ c : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    iidobXHatRHS f g ψ δ k₁ k₂ c x xHat u ξ r =
      controlAffineRHS f g x u + iidobEstDisturbance ψ ξ x xHat u -
        matMulVec (iidobLambda δ k₁ k₂ c x xHat u r) (stateEstError x xHat) := rfl

/-- Internal filter vector field
$\dot{\xi} = -\frac{\partial \beta}{\partial x}(f(x) + g(x) u + \hat{d}) -
\frac{\partial \beta}{\partial u} v - \frac{\partial \beta}{\partial \hat{x}} \dot{\hat{x}}$. -/
def iidobXiRHS {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (k₁ k₂ c : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  -matMulVec (iidobBetaJacX ψ x xHat u)
      (controlAffineRHS f g x u + iidobEstDisturbance ψ ξ x xHat u) -
    matMulVec (iidobBetaJacU ψ x xHat u) v -
    matMulVec (iidobBetaJacXHat ψ x xHat u) (iidobXHatRHS f g ψ δ k₁ k₂ c x xHat u ξ r)

/-- Definitional unfolding of `iidobXiRHS`. -/
theorem iidobXiRHS_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (k₁ k₂ c : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    iidobXiRHS f g ψ δ k₁ k₂ c x xHat u v ξ r =
      -matMulVec (iidobBetaJacX ψ x xHat u)
          (controlAffineRHS f g x u + iidobEstDisturbance ψ ξ x xHat u) -
        matMulVec (iidobBetaJacU ψ x xHat u) v -
        matMulVec (iidobBetaJacXHat ψ x xHat u) (iidobXHatRHS f g ψ δ k₁ k₂ c x xHat u ξ r) := rfl

/-- Dynamic scaling ODE right-hand side
$\dot{r} = -\theta (r - 1) + \frac{c r}{2} \sum_{j=1}^n e_j^2 \|\Delta_j\|_F^2$. -/
def iidobRRHS {n m : ℕ}
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ c : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ) : ℝ :=
  -θ * (r - 1) +
    c * r / 2 * ∑ j : Fin n, (stateEstError x xHat).ofLp j ^ 2 * ‖iidobDeltaMat δ j x xHat u‖ ^ 2

/-- Definitional unfolding of `iidobRRHS`. -/
theorem iidobRRHS_def {n m : ℕ}
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ c : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    iidobRRHS δ θ c x xHat u r =
      -θ * (r - 1) + c * r / 2 *
        ∑ j : Fin n, (stateEstError x xHat).ofLp j ^ 2 * ‖iidobDeltaMat δ j x xHat u‖ ^ 2 := rfl

/-- Full coupled plant-and-observer trajectory predicate for the proposed IIDOB on `Set.Ici 0`,
with initial dynamic scaling $r(0) > 1$. -/
def IsIIDOBTrajectory {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (c η k₁ k₂ θ γ : ℝ)
    (x xHat : ℝ → EuclideanSpace ℝ (Fin n))
    (u v : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ → ℝ) : Prop :=
  IsAugmentedPlantTrajectory f g p w x u v ∧
  1 < r 0 ∧
  (∀ t ∈ Set.Ici 0, HasDerivWithinAt xHat
    (iidobXHatRHS f g (iidobPsi f g p η γ) δ k₁ k₂ c (x t) (xHat t) (u t) (ξ t) (r t))
    (Set.Ici 0) t) ∧
  (∀ t ∈ Set.Ici 0, HasDerivWithinAt ξ
    (iidobXiRHS f g (iidobPsi f g p η γ) δ k₁ k₂ c (x t) (xHat t) (u t) (v t) (ξ t) (r t))
    (Set.Ici 0) t) ∧
  (∀ t ∈ Set.Ici 0, HasDerivWithinAt r
    (iidobRRHS δ θ c (x t) (xHat t) (u t) (r t)) (Set.Ici 0) t)

/-- Definitional unfolding of `IsIIDOBTrajectory`. -/
theorem isIIDOBTrajectory_def {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (c η k₁ k₂ θ γ : ℝ)
    (x xHat : ℝ → EuclideanSpace ℝ (Fin n))
    (u v : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ → ℝ) :
    IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r =
      (IsAugmentedPlantTrajectory f g p w x u v ∧ 1 < r 0 ∧
        (∀ t ∈ Set.Ici 0, HasDerivWithinAt xHat
          (iidobXHatRHS f g (iidobPsi f g p η γ) δ k₁ k₂ c (x t) (xHat t) (u t) (ξ t) (r t))
          (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici 0, HasDerivWithinAt ξ
          (iidobXiRHS f g (iidobPsi f g p η γ) δ k₁ k₂ c (x t) (xHat t) (u t) (v t) (ξ t) (r t))
          (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici 0, HasDerivWithinAt r
          (iidobRRHS δ θ c (x t) (xHat t) (u t) (r t)) (Set.Ici 0) t)) := rfl

@[simp, grind =]
theorem isIIDOBTrajectory_iff {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (c η k₁ k₂ θ γ : ℝ)
    (x xHat : ℝ → EuclideanSpace ℝ (Fin n))
    (u v : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ → ℝ) :
    IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r ↔
      IsAugmentedPlantTrajectory f g p w x u v ∧ 1 < r 0 ∧
        (∀ t ∈ Set.Ici 0, HasDerivWithinAt xHat
          (iidobXHatRHS f g (iidobPsi f g p η γ) δ k₁ k₂ c (x t) (xHat t) (u t) (ξ t) (r t))
          (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici 0, HasDerivWithinAt ξ
          (iidobXiRHS f g (iidobPsi f g p η γ) δ k₁ k₂ c (x t) (xHat t) (u t) (v t) (ξ t) (r t))
          (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici 0, HasDerivWithinAt r
          (iidobRRHS δ θ c (x t) (xHat t) (u t) (r t)) (Set.Ici 0) t) := Iff.rfl

/-- Subtype of all coupled plant-and-observer trajectories satisfying `IsIIDOBTrajectory`. -/
def IIDOBTrajectorySubtype {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (c η k₁ k₂ θ γ : ℝ) : Type :=
  {q : (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → EuclideanSpace ℝ (Fin n)) ×
      (ℝ → EuclideanSpace ℝ (Fin m)) × (ℝ → EuclideanSpace ℝ (Fin m)) ×
      (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → ℝ) //
    IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2}

/-- Scaled estimation-error Lyapunov candidate $V(z) = \frac{1}{2} \|z\|^2$. -/
def iidobLyapunovV {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ := (1 / 2 : ℝ) * ‖z‖ ^ 2

/-- Definitional unfolding of `iidobLyapunovV`. -/
theorem iidobLyapunovV_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    iidobLyapunovV z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl

/-- Augmented Lyapunov candidate $W(z, e, r) = \frac{1}{2} \|z\|^2 + \frac{1}{2} \|e\|^2 +
\frac{1}{2} r^2$. -/
def iidobLyapunovW {n : ℕ} (z e : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖e‖ ^ 2 + (1 / 2 : ℝ) * r ^ 2

/-- Definitional unfolding of `iidobLyapunovW`. -/
theorem iidobLyapunovW_def {n : ℕ} (z e : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    iidobLyapunovW z e r =
      (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖e‖ ^ 2 + (1 / 2 : ℝ) * r ^ 2 := rfl

/-- Scaled estimation-error norm envelope $\varrho_z(z_0, t) = \sqrt{\|z_0\|^2 e^{-2 \kappa t} +
\frac{\omega}{\kappa}}$. -/
def iidobVarpiZ {n : ℕ} (κ obsOmega : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  Real.sqrt (‖z₀‖ ^ 2 * Real.exp (-2 * κ * t) + obsOmega / κ)

/-- Definitional unfolding of `iidobVarpiZ`. -/
theorem iidobVarpiZ_def {n : ℕ} (κ obsOmega : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    iidobVarpiZ κ obsOmega z₀ t = Real.sqrt (‖z₀‖ ^ 2 * Real.exp (-2 * κ * t) + obsOmega / κ) := rfl

/-- Dynamic scaling and state-error envelope
$\varrho_r(W_0, t) = \sqrt{2 W_0 e^{-\chi t} + \frac{2 \omega + \theta}{\chi}}$. -/
def iidobVarpiR (χ obsOmega θ W₀ t : ℝ) : ℝ :=
  Real.sqrt (2 * W₀ * Real.exp (-χ * t) + (2 * obsOmega + θ) / χ)

/-- Definitional unfolding of `iidobVarpiR`. -/
theorem iidobVarpiR_def (χ obsOmega θ W₀ t : ℝ) :
    iidobVarpiR χ obsOmega θ W₀ t =
      Real.sqrt (2 * W₀ * Real.exp (-χ * t) + (2 * obsOmega + θ) / χ) :=
  rfl

/-- Total disturbance estimation-error envelope
$\varrho_d(z_0, W_0, t) = \varrho_z(z_0, t) \varrho_r(W_0, t)$. -/
def iidobVarpiD {n : ℕ} (κ χ obsOmega θ : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (W₀ t : ℝ) : ℝ :=
  iidobVarpiZ κ obsOmega z₀ t * iidobVarpiR χ obsOmega θ W₀ t

/-- Definitional unfolding of `iidobVarpiD`. -/
theorem iidobVarpiD_def {n : ℕ} (κ χ obsOmega θ : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (W₀ t : ℝ) :
    iidobVarpiD κ χ obsOmega θ z₀ W₀ t =
      iidobVarpiZ κ obsOmega z₀ t * iidobVarpiR χ obsOmega θ W₀ t :=
  rfl

/-- Strict forward invariance $r(t) > 1$ for all $t \ge 0$ along any `IsIIDOBTrajectory` when
$c \ge 0$ (proved via earliest crossing of $r(s) \le 1$ and exponential lower comparison on
$[0, t_*]$, giving $r(t_*) \ge (r(0) - 1) e^{-\theta t_*} + 1 > 1$). -/
theorem one_lt_r_of_isIIDOBTrajectory {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ : ℝ} (hc : 0 ≤ c)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) : 1 < r t := by
  by_contra hnot
  push Not at hnot
  have hr_cont : ContinuousOn r (Set.Ici 0) := fun _ hs ↦ (htraj.2.2.2.2 _ hs).continuousWithinAt
  let S : Set ℝ := {s ∈ Set.Icc 0 t | r s ≤ 1}
  have hS_closed : IsClosed S :=
    (hr_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_pos : 0 < tstar :=
    lt_of_le_of_ne hmem.1.1 (fun h0 ↦ by linarith [h0 ▸ hmem.2, htraj.2.1])
  have hgt : ∀ s ∈ Set.Ico 0 tstar, 1 < r s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hle⟩)
  have hge1 : 1 ≤ r tstar := by
    have hcw : ContinuousWithinAt r (Set.Ico 0 tstar) tstar :=
      (hr_cont tstar hmem.1.1).mono (fun _ hs ↦ hs.1)
    have hne : (𝓝[Set.Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le)
  have heq1 : r tstar = 1 := le_antisymm hmem.2 hge1
  let φ : ℝ → ℝ := fun s ↦ -(r s - 1)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 tstar) :=
    ((hr_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const).neg
  have hφ_deriv : ∀ s ∈ Set.Ico 0 tstar,
      HasDerivWithinAt φ (-iidobRRHS δ θ c (x s) (xHat s) (u s) (r s)) (Set.Ici s) s :=
    fun s hs ↦ (((htraj.2.2.2.2 s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)).sub_const 1).neg
  have hφ_le : ∀ s ∈ Set.Ico 0 tstar,
      -iidobRRHS δ θ c (x s) (xHat s) (u s) (r s) ≤ -θ * φ s := fun s hs ↦ by
    have hrs_pos : 0 < r s := lt_trans zero_lt_one (hgt s hs)
    have hsum : 0 ≤ c * r s / 2 * ∑ j : Fin n,
        (stateEstError (x s) (xHat s)).ofLp j ^ 2 * ‖iidobDeltaMat δ j (x s) (xHat s) (u s)‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    rw [iidobRRHS_def]; dsimp [φ] at *; linarith
  have hexp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hφ_cont hφ_deriv hφ_le
    ⟨htstar_pos.le, le_rfl⟩
  dsimp [φ] at hexp
  linarith [heq1, mul_pos (sub_pos.mpr htraj.2.1) (Real.exp_pos (-(θ * (tstar - 0))))]

/-- Non-strict forward invariance $1 \le r(t)$ for all $t \ge 0$ along any `IsIIDOBTrajectory`. -/
theorem one_le_r_of_isIIDOBTrajectory {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ : ℝ} (hc : 0 ≤ c)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) : 1 ≤ r t :=
  (one_lt_r_of_isIIDOBTrajectory hc htraj ht).le

/-- Exact time derivative of the estimated total disturbance
$\dot{\hat{d}}(t) = -\frac{\partial \beta}{\partial x}(x(t), \hat{x}(t), u(t)) e_d(t) =
-r(t) \frac{\partial \beta}{\partial x}(x(t), \hat{x}(t), u(t)) z(t)$. -/
theorem hasDerivWithinAt_iidobEstDisturbance {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ : ℝ} (hc : 0 ≤ c)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let dHat : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s)
    let zt := scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)
    HasDerivWithinAt dHat
      (-matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t))
        (disturbanceEstError (dHat t) (totalDisturbance p w (x t) t))) (Set.Ici 0) t ∧
    HasDerivWithinAt dHat
      (-r t • matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) zt) (Set.Ici 0) t := by
  intro ψ dHat zt
  have hβ := hasDerivWithinAt_iidobBeta_comp (contDiff_iidobPsi hf hg hp η γ)
    (htraj.1.hasDerivWithinAt_x ht) (htraj.2.2.1 t ht) (htraj.1.hasDerivWithinAt_u ht)
  have h1 : HasDerivWithinAt dHat
      (-matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t))
        (disturbanceEstError (dHat t) (totalDisturbance p w (x t) t))) (Set.Ici 0) t := by
    refine ((htraj.2.2.2.1 t ht).add hβ).congr_deriv ?_
    simp only [dHat, iidobXiRHS_def, iidobEstDisturbance_def, disturbanceEstError_def,
      disturbedControlAffineRHS_eq_add_totalDisturbance, matMulVec_add, matMulVec_sub]
    abel
  refine ⟨h1, h1.congr_deriv ?_⟩
  have hr_ne : r t ≠ 0 := (lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hc htraj ht)).ne'
  have hed_eq := disturbanceEstError_eq_smul_scaledEstError (ξ t)
    (iidobBeta ψ (x t) (xHat t) (u t)) (totalDisturbance p w (x t) t) hr_ne
  dsimp only [dHat, iidobEstDisturbance, zt] at *
  rw [hed_eq, matMulVec_smul, neg_smul]

/-- Exact right-hand derivative of the scaled off-the-manifold error $z(s) = r(s)^{-1} e_d(s)$ along
any `IsIIDOBTrajectory`. -/
theorem hasDerivWithinAt_scaledEstError {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ} (hc : 0 ≤ c)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let dDeriv : EuclideanSpace ℝ (Fin n) :=
      matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
        matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
          (disturbedControlAffineRHS f g p w (x t) (u t) t)
    HasDerivWithinAt z
      (-(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t) • z t -
        matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) (z t) - (r t)⁻¹ • dDeriv)
      (Set.Ici 0) t := by
  intro ψ z dDeriv
  have hr_pos : 0 < r t := lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hc htraj ht)
  have hrinv : HasDerivWithinAt (fun s ↦ (r s)⁻¹)
      (-iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t ^ 2) (Set.Ici 0) t :=
    (htraj.2.2.2.2 t ht).inv hr_pos.ne'
  have hdHat := (hasDerivWithinAt_iidobEstDisturbance hc hf hg hp htraj ht).2
  have hdd := hasDerivWithinAt_totalDisturbance
    (((hp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable one_ne_zero) (x t))
    (htraj.1.hasDerivWithinAt_x ht) (hw.hasDerivWithinAt ht)
  refine (hrinv.smul (hdHat.sub hdd)).congr_deriv ?_
  have hed_eq : ξ t + iidobBeta ψ (x t) (xHat t) (u t) - totalDisturbance p w (x t) t =
      r t • z t := by
    simpa [disturbanceEstError_def] using disturbanceEstError_eq_smul_scaledEstError
      (ξ t) (iidobBeta ψ (x t) (xHat t) (u t)) (totalDisturbance p w (x t) t) hr_pos.ne'
  have hr_cancel : (-iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t ^ 2) * r t =
      -(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t) := by field_simp [hr_pos.ne']
  have hsub_at : ((fun s ↦ ξ s + iidobBeta ψ (x s) (xHat s) (u s)) -
      fun s ↦ totalDisturbance p w (x s) s) t = r t • z t := hed_eq
  change (r t)⁻¹ • (-r t • matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) (z t) - dDeriv) +
      (-iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t ^ 2) •
        ((fun s ↦ ξ s + iidobBeta ψ (x s) (xHat s) (u s)) -
          fun s ↦ totalDisturbance p w (x s) s) t = _
  rw [hsub_at, smul_sub, smul_smul, mul_neg, inv_mul_cancel₀ hr_pos.ne', neg_smul, one_smul,
    smul_smul, hr_cancel]
  abel

/-- Exact right-hand derivative of the state estimation error $e(s) = \hat{x}(s) - x(s)$ along any
`IsIIDOBTrajectory`: $\dot{e}(t) = r(t) z(t) - \Lambda e(t)$. -/
theorem hasDerivWithinAt_stateEstError {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ : ℝ} (hc : 0 ≤ c)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let zt := scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)
    HasDerivWithinAt (fun s ↦ stateEstError (x s) (xHat s))
      (r t • zt -
        matMulVec (iidobLambda δ k₁ k₂ c (x t) (xHat t) (u t) (r t))
          (stateEstError (x t) (xHat t)))
      (Set.Ici 0) t := by
  intro ψ zt
  have hr_ne : r t ≠ 0 := (lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hc htraj ht)).ne'
  refine ((htraj.2.2.1 t ht).sub (htraj.1.hasDerivWithinAt_x ht)).congr_deriv ?_
  have hrz := disturbanceEstError_eq_smul_scaledEstError (ξ t)
    (iidobBeta ψ (x t) (xHat t) (u t)) (totalDisturbance p w (x t) t) hr_ne
  rw [disturbanceEstError_def] at hrz
  simp only [iidobXHatRHS_def, iidobEstDisturbance_def,
    disturbedControlAffineRHS_eq_add_totalDisturbance, zt, ← hrz]
  abel

/-- Right-hand derivative of $V(s) = \frac{1}{2} \|z(s)\|^2$ along any `IsIIDOBTrajectory`. -/
theorem hasDerivWithinAt_iidobLyapunovV {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ} (hc : 0 ≤ c)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let dDeriv : EuclideanSpace ℝ (Fin n) :=
      matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
        matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
          (disturbedControlAffineRHS f g p w (x t) (u t) t)
    let z' : EuclideanSpace ℝ (Fin n) :=
      (-(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t)) • z t -
        matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) (z t) - (r t)⁻¹ • dDeriv
    HasDerivWithinAt (fun s ↦ iidobLyapunovV (z s)) ⟪z t, z'⟫ (Set.Ici 0) t := by
  simpa only [iidobLyapunovV, neg_smul] using
    hasDerivWithinAt_half_norm_sq (hasDerivWithinAt_scaledEstError hc hf hg hp hw htraj ht)

/-- Pointwise Lyapunov dissipation inequality for the scaled estimation error:
$\dot{V}(t) \le -\kappa \|z(t)\|^2 + \frac{\omega}{r(t)^2} \le -\kappa \|z(t)\|^2 + \omega$. -/
theorem iidobLyapunovVDeriv_le {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let zt := scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)
    let dDeriv := matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
      matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
        (disturbedControlAffineRHS f g p w (x t) (u t) t)
    let z' := (-(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t)) • zt -
      matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) zt - (r t)⁻¹ • dDeriv
    ⟪zt, z'⟫ ≤ -iidobKappa γ c θ n * ‖zt‖ ^ 2 + iidobOmega η ω₀ ω₁ l / r t ^ 2 ∧
      ⟪zt, z'⟫ ≤ -iidobKappa γ c θ n * ‖zt‖ ^ 2 + iidobOmega η ω₀ ω₁ l := by
  rcases hparams with ⟨hc, hη, _, _, hθ, _⟩
  intro ψ zt dDeriv z'
  have hr1 : 1 < r t := one_lt_r_of_isIIDOBTrajectory hc.le htraj ht
  have hr_pos : 0 < r t := lt_trans zero_lt_one hr1
  let et := stateEstError (x t) (xHat t)
  have hjac_exp := iidobBetaJacX_eq_sub_sum_deltaMat (contDiff_iidobPsi hf hg hp η γ) hδ
    (x t) (xHat t) (u t)
  have hrr_div : -(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t) =
      θ * (r t - 1) / r t -
        c / 2 * ∑ j : Fin n, et.ofLp j ^ 2 * ‖iidobDeltaMat δ j (x t) (xHat t) (u t)‖ ^ 2 := by
    rw [iidobRRHS_def]; field_simp [hr_pos.ne']; ring
  have hθ_le : θ * (r t - 1) / r t * ‖zt‖ ^ 2 ≤ θ * ‖zt‖ ^ 2 := by
    have h1 : (r t - 1) / r t ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
    calc θ * (r t - 1) / r t * ‖zt‖ ^ 2
        = θ * ((r t - 1) / r t) * ‖zt‖ ^ 2 := by ring
      _ ≤ θ * 1 * ‖zt‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hθ.le) (sq_nonneg _)
      _ = θ * ‖zt‖ ^ 2 := by ring
  have hcross : ⟪zt, matMulVec (∑ j : Fin n, et.ofLp j • iidobDeltaMat δ j (x t) (xHat t) (u t))
      zt⟫ ≤ (c / 2 * ∑ j : Fin n, et.ofLp j ^ 2 * ‖iidobDeltaMat δ j (x t) (xHat t) (u t)‖ ^ 2 +
        (n : ℝ) / (2 * c)) * ‖zt‖ ^ 2 := by
    have hmv : matMulVec (∑ j : Fin n, et.ofLp j • iidobDeltaMat δ j (x t) (xHat t) (u t)) zt =
        ∑ j : Fin n, et.ofLp j • matMulVec (iidobDeltaMat δ j (x t) (xHat t) (u t)) zt := by
      rw [sum_matMulVec]
      exact Finset.sum_congr rfl fun j _ ↦ smul_matMulVec _ _ _
    rw [hmv, inner_sum]
    have hterm : ∀ j : Fin n,
        ⟪zt, et.ofLp j • matMulVec (iidobDeltaMat δ j (x t) (xHat t) (u t)) zt⟫ ≤
          (c / 2 * (et.ofLp j ^ 2 * ‖iidobDeltaMat δ j (x t) (xHat t) (u t)‖ ^ 2) +
            1 / (2 * c)) * ‖zt‖ ^ 2 := fun j ↦ by
      let Δj := iidobDeltaMat δ j (x t) (xHat t) (u t)
      have hcs : ⟪zt, et.ofLp j • matMulVec Δj zt⟫ ≤ (|et.ofLp j| * ‖Δj‖) * ‖zt‖ ^ 2 := by
        calc ⟪zt, et.ofLp j • matMulVec Δj zt⟫ ≤ ‖zt‖ * ‖et.ofLp j • matMulVec Δj zt‖ :=
              real_inner_le_norm _ _
          _ = |et.ofLp j| * (‖zt‖ * ‖matMulVec Δj zt‖) := by
              rw [norm_smul, Real.norm_eq_abs]; ring
          _ ≤ |et.ofLp j| * (‖zt‖ * (‖Δj‖ * ‖zt‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_matMulVec_le _ _)
                (norm_nonneg _)) (abs_nonneg _)
          _ = (|et.ofLp j| * ‖Δj‖) * ‖zt‖ ^ 2 := by ring
      have hyoung : |et.ofLp j| * ‖Δj‖ ≤ c / 2 * (et.ofLp j ^ 2 * ‖Δj‖ ^ 2) + 1 / (2 * c) := by
        have hsq : 0 ≤ (c * (|et.ofLp j| * ‖Δj‖) - 1) ^ 2 := sq_nonneg _
        have habs : |et.ofLp j| ^ 2 = et.ofLp j ^ 2 := sq_abs _
        have hid : c / 2 * (et.ofLp j ^ 2 * ‖Δj‖ ^ 2) + 1 / (2 * c) - |et.ofLp j| * ‖Δj‖ =
            (c * (|et.ofLp j| * ‖Δj‖) - 1) ^ 2 / (2 * c) := by
          field_simp [hc.ne']
          rw [← habs]; ring
        linarith [div_nonneg hsq (show (0 : ℝ) ≤ 2 * c by positivity)]
      exact hcs.trans (mul_le_mul_of_nonneg_right hyoung (sq_nonneg _))
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hdiss := disturbance_dissipation_le f g p hη hw.omega0_pos.le hr_pos.ne' (x t) (u t)
    (w t) (derivWithin w (Set.Ici 0) t) (hw.norm_le ht) (hw.norm_derivWithin_le ht) zt
  have hsplit : ⟪zt, z'⟫ =
      (-(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t)) * ‖zt‖ ^ 2 -
        ψ (x t) (u t) * ‖zt‖ ^ 2 +
        ⟪zt, matMulVec (∑ j : Fin n, et.ofLp j • iidobDeltaMat δ j (x t) (xHat t) (u t)) zt⟫ +
        ⟪zt, -((r t)⁻¹ • (matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) +
          ∑ i : Fin l, (w t).ofLp i • matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
            (controlAffineRHS f g (x t) (u t) + matMulVec (p (x t)) (w t))))⟫ := by
    dsimp only [z', dDeriv]
    rw [hjac_exp, sub_matMulVec, smul_matMulVec, matMulVec_one,
      disturbedControlAffineRHS_eq_add_totalDisturbance, totalDisturbance_def]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, inner_add_right, inner_neg_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hfirst : ⟪zt, z'⟫ ≤ -iidobKappa γ c θ n * ‖zt‖ ^ 2 + iidobOmega η ω₀ ω₁ l / r t ^ 2 := by
    rw [hsplit, hrr_div, iidobKappa_def]
    have hψ_def : ψ (x t) (u t) = iidobPsi f g p η γ (x t) (u t) := rfl
    rw [hψ_def, iidobPsi_def]
    linarith
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hr_sq : 1 ≤ r t ^ 2 := by nlinarith
  have hdiv_le : iidobOmega η ω₀ ω₁ l / r t ^ 2 ≤ iidobOmega η ω₀ ω₁ l :=
    div_le_self (iidobOmega_nonneg hη.le ω₀ ω₁ l) hr_sq
  linarith

/-- Right-hand derivative of the augmented Lyapunov function
$W(s) = \frac{1}{2} \|z(s)\|^2 + \frac{1}{2} \|e(s)\|^2 + \frac{1}{2} r(s)^2$ along any
`IsIIDOBTrajectory`. -/
theorem hasDerivWithinAt_iidobLyapunovW {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ} (hc : 0 ≤ c)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let e : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ stateEstError (x s) (xHat s)
    let dDeriv : EuclideanSpace ℝ (Fin n) :=
      matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
        matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
          (disturbedControlAffineRHS f g p w (x t) (u t) t)
    let z' : EuclideanSpace ℝ (Fin n) :=
      (-(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t)) • z t -
        matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) (z t) - (r t)⁻¹ • dDeriv
    let e' : EuclideanSpace ℝ (Fin n) :=
      r t • z t - matMulVec (iidobLambda δ k₁ k₂ c (x t) (xHat t) (u t) (r t)) (e t)
    HasDerivWithinAt (fun s ↦ iidobLyapunovW (z s) (e s) (r s))
      (⟪z t, z'⟫ + ⟪e t, e'⟫ + r t * iidobRRHS δ θ c (x t) (xHat t) (u t) (r t))
      (Set.Ici 0) t := by
  intro ψ z e dDeriv z' e'
  have hVz := hasDerivWithinAt_iidobLyapunovV hc hf hg hp hw htraj ht
  have hVe := hasDerivWithinAt_half_norm_sq (hasDerivWithinAt_stateEstError hc htraj ht)
  have hr2 : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * r s ^ 2)
      (r t * iidobRRHS δ θ c (x t) (xHat t) (u t) (r t)) (Set.Ici 0) t := by
    have hmul := (htraj.2.2.2.2 t ht).mul (htraj.2.2.2.2 t ht)
    have hsq : (fun s ↦ (1 / 2 : ℝ) * r s ^ 2) = fun s ↦ (1 / 2 : ℝ) * (r s * r s) :=
      funext fun s ↦ by ring
    rw [hsq]
    exact (hmul.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  exact (hVz.add hVe).add hr2

/-- Pointwise exponential dissipation inequality for the augmented Lyapunov function $W$:
$\dot{W}(t) \le -\chi W(t) + \left(\omega + \frac{\theta}{2}\right)$. -/
theorem iidobLyapunovWDeriv_le {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let zt := scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)
    let et := stateEstError (x t) (xHat t)
    let dDeriv := matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
      matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
        (disturbedControlAffineRHS f g p w (x t) (u t) t)
    let z' := (-(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t)) • zt -
      matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) zt - (r t)⁻¹ • dDeriv
    let e' := r t • zt - matMulVec (iidobLambda δ k₁ k₂ c (x t) (xHat t) (u t) (r t)) et
    ⟪zt, z'⟫ + ⟪et, e'⟫ + r t * iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) ≤
      -iidobChi (iidobKappa γ c θ n) k₁ k₂ θ * iidobLyapunovW zt et (r t) +
        (iidobOmega η ω₀ ω₁ l + θ / 2) := by
  have hVd := (iidobLyapunovVDeriv_le hparams hf hg hp hw hδ htraj ht).2
  rcases hparams with ⟨hc, _, hk₁, hk₂, hθ, _⟩
  intro ψ zt et dDeriv z' e'
  have hΛ : ⟪et, matMulVec (iidobLambda δ k₁ k₂ c (x t) (xHat t) (u t) (r t)) et⟫ =
      (k₁ + k₂ * r t ^ 2) * ‖et‖ ^ 2 + c * r t ^ 2 / 2 *
        ∑ j : Fin n, et.ofLp j ^ 2 * ‖iidobDeltaMat δ j (x t) (xHat t) (u t)‖ ^ 2 := by
    rw [iidobLambda_def, add_matMulVec, smul_matMulVec, matMulVec_one, smul_matMulVec,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_smul_right]
    congr 1
    rw [inner_matMulVec_diagonal]
    calc (c * r t ^ 2 / 2) * ∑ j : Fin n, ‖iidobDeltaMat δ j (x t) (xHat t) (u t)‖ ^ 2 *
            (et.ofLp j * et.ofLp j)
        = ∑ j : Fin n, (c * r t ^ 2 / 2) *
            (‖iidobDeltaMat δ j (x t) (xHat t) (u t)‖ ^ 2 * (et.ofLp j * et.ofLp j)) :=
          Finset.mul_sum _ _ _
      _ = ∑ j : Fin n, c * r t ^ 2 / 2 *
            (et.ofLp j ^ 2 * ‖iidobDeltaMat δ j (x t) (xHat t) (u t)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = c * r t ^ 2 / 2 * ∑ j : Fin n,
            et.ofLp j ^ 2 * ‖iidobDeltaMat δ j (x t) (xHat t) (u t)‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
  have hee' : ⟪et, e'⟫ = r t * ⟪et, zt⟫ - (k₁ + k₂ * r t ^ 2) * ‖et‖ ^ 2 - c * r t ^ 2 / 2 *
      ∑ j : Fin n, et.ofLp j ^ 2 * ‖iidobDeltaMat δ j (x t) (xHat t) (u t)‖ ^ 2 := by
    dsimp only [e']
    rw [sub_eq_add_neg, inner_add_right, inner_smul_right, inner_neg_right, hΛ]
    ring
  have hrz_young : r t * ⟪et, zt⟫ ≤ k₂ * r t ^ 2 * ‖et‖ ^ 2 + 1 / (4 * k₂) * ‖zt‖ ^ 2 := by
    have hr_pos : 0 < r t := lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hc.le htraj ht)
    have hcs : r t * ⟪et, zt⟫ ≤ (r t * ‖et‖) * ‖zt‖ := by
      calc r t * ⟪et, zt⟫ ≤ r t * (‖et‖ * ‖zt‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hr_pos.le
        _ = (r t * ‖et‖) * ‖zt‖ := by ring
    have hy : (r t * ‖et‖) * ‖zt‖ ≤ k₂ * r t ^ 2 * ‖et‖ ^ 2 + 1 / (4 * k₂) * ‖zt‖ ^ 2 := by
      have hsq : 0 ≤ (2 * k₂ * (r t * ‖et‖) - ‖zt‖) ^ 2 := sq_nonneg _
      have hid : k₂ * r t ^ 2 * ‖et‖ ^ 2 + 1 / (4 * k₂) * ‖zt‖ ^ 2 - (r t * ‖et‖) * ‖zt‖ =
          (2 * k₂ * (r t * ‖et‖) - ‖zt‖) ^ 2 / (4 * k₂) := by field_simp [hk₂.ne']; ring
      linarith [div_nonneg hsq (show (0 : ℝ) ≤ 4 * k₂ by positivity)]
    exact hcs.trans hy
  have hrr : r t * iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) =
      -θ * r t * (r t - 1) + c * r t ^ 2 / 2 *
        ∑ j : Fin n, et.ofLp j ^ 2 * ‖iidobDeltaMat δ j (x t) (xHat t) (u t)‖ ^ 2 := by
    rw [iidobRRHS_def]; ring
  have hθr : -θ * r t * (r t - 1) ≤ -(θ / 2) * r t ^ 2 + θ / 2 := by
    have hsq : 0 ≤ θ / 2 * (r t - 1) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  let χ := iidobChi (iidobKappa γ c θ n) k₁ k₂ θ
  have hχ1 : χ * ((1 / 2 : ℝ) * ‖zt‖ ^ 2) ≤ (iidobKappa γ c θ n - 1 / (4 * k₂)) * ‖zt‖ ^ 2 := by
    have hle : χ ≤ 2 * iidobKappa γ c θ n - 1 / (2 * k₂) :=
      (min_le_left _ _).trans (min_le_left _ _)
    calc χ * ((1 / 2 : ℝ) * ‖zt‖ ^ 2)
        ≤ (2 * iidobKappa γ c θ n - 1 / (2 * k₂)) * ((1 / 2 : ℝ) * ‖zt‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (iidobKappa γ c θ n - 1 / (4 * k₂)) * ‖zt‖ ^ 2 := by ring
  have hχ2 : χ * ((1 / 2 : ℝ) * ‖et‖ ^ 2) ≤ k₁ * ‖et‖ ^ 2 := by
    have hle : χ ≤ 2 * k₁ := (min_le_left _ _).trans (min_le_right _ _)
    calc χ * ((1 / 2 : ℝ) * ‖et‖ ^ 2) ≤ (2 * k₁) * ((1 / 2 : ℝ) * ‖et‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = k₁ * ‖et‖ ^ 2 := by ring
  have hχ3 : χ * ((1 / 2 : ℝ) * r t ^ 2) ≤ θ / 2 * r t ^ 2 := by
    have hle : χ ≤ θ := min_le_right _ _
    calc χ * ((1 / 2 : ℝ) * r t ^ 2) ≤ θ * ((1 / 2 : ℝ) * r t ^ 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = θ / 2 * r t ^ 2 := by ring
  rw [iidobLyapunovW_def]
  linarith

/-- Explicit exponential envelope bound $\|z(t)\| \le \varrho_z(z(0), t)$ for all $t \ge 0$ along
any `IsIIDOBTrajectory`. -/
theorem norm_scaledEstError_le_varpiZ {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    ‖z t‖ ≤ iidobVarpiZ (iidobKappa γ c θ n) (iidobOmega η ω₀ ω₁ l) (z 0) t := by
  intro ψ z
  have hκ : 0 < iidobKappa γ c θ n := hparams.kappa_pos
  have hV := (le_affine_exp_const_of_hasDerivWithinAt_Ici
    (V := fun s ↦ iidobLyapunovV (z s))
    (μ := 2 * iidobKappa γ c θ n) (c := iidobOmega η ω₀ ω₁ l)
    (by positivity) (iidobOmega_nonneg hparams.2.1.le ω₀ ω₁ l)
    (fun s hs ↦ hasDerivWithinAt_iidobLyapunovV hparams.1.le hf hg hp hw htraj hs)
    (fun s hs ↦ by
      have hd := (iidobLyapunovVDeriv_le hparams hf hg hp hw hδ htraj hs).2
      rw [iidobLyapunovV_def]; linarith) ht).2
  rw [iidobVarpiZ_def]
  refine Real.le_sqrt_of_sq_le ?_
  simp only [iidobLyapunovV_def] at hV
  have hdiv : iidobOmega η ω₀ ω₁ l / (2 * iidobKappa γ c θ n) =
      (iidobOmega η ω₀ ω₁ l / iidobKappa γ c θ n) / 2 := by ring
  have hexp : -(2 * iidobKappa γ c θ n) * t = -2 * iidobKappa γ c θ n * t := by ring
  rw [hdiv, hexp] at hV; linarith

/-- Explicit exponential envelope bound $W(t) \le W(0) e^{-\chi t} + \frac{\omega + \theta /
2}{\chi}$ along any `IsIIDOBTrajectory`. -/
private lemma iidobLyapunovW_le_exp {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let e : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ stateEstError (x s) (xHat s)
    let χ := iidobChi (iidobKappa γ c θ n) k₁ k₂ θ
    iidobLyapunovW (z t) (e t) (r t) ≤
      iidobLyapunovW (z 0) (e 0) (r 0) * Real.exp (-χ * t) +
        (iidobOmega η ω₀ ω₁ l + θ / 2) / χ := by
  intro ψ z e χ
  have hχ : 0 < χ := hparams.chi_pos
  have hω_nn : 0 ≤ iidobOmega η ω₀ ω₁ l + θ / 2 :=
    add_nonneg (iidobOmega_nonneg hparams.2.1.le ω₀ ω₁ l) (by linarith [hparams.2.2.2.2.1])
  exact (le_affine_exp_const_of_hasDerivWithinAt_Ici
    (V := fun s ↦ iidobLyapunovW (z s) (e s) (r s)) (μ := χ)
    (c := iidobOmega η ω₀ ω₁ l + θ / 2) hχ hω_nn
    (fun s hs ↦ hasDerivWithinAt_iidobLyapunovW hparams.1.le hf hg hp hw htraj hs)
    (fun s hs ↦ iidobLyapunovWDeriv_le hparams hf hg hp hw hδ htraj hs) ht).2

/-- Explicit envelope bound $r(t) \le \varrho_r(W(0), t)$ for the dynamic scaling factor along any
`IsIIDOBTrajectory`. -/
theorem r_le_varpiR {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
      (totalDisturbance p w (x 0) 0) (r 0)
    let e0 := stateEstError (x 0) (xHat 0)
    r t ≤ iidobVarpiR (iidobChi (iidobKappa γ c θ n) k₁ k₂ θ) (iidobOmega η ω₀ ω₁ l) θ
      (iidobLyapunovW z0 e0 (r 0)) t := by
  intro ψ z0 e0
  have hW := iidobLyapunovW_le_exp hparams hf hg hp hw hδ htraj ht
  rw [iidobVarpiR_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hr2 : (1 / 2 : ℝ) * r t ^ 2 ≤
      iidobLyapunovW
        (scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
          (totalDisturbance p w (x t) t) (r t))
        (stateEstError (x t) (xHat t)) (r t) := by
    rw [iidobLyapunovW_def]
    exact le_add_of_nonneg_left (add_nonneg (by positivity) (by positivity))
  have hdiv : 2 * ((iidobOmega η ω₀ ω₁ l + θ / 2) / iidobChi (iidobKappa γ c θ n) k₁ k₂ θ) =
      (2 * iidobOmega η ω₀ ω₁ l + θ) / iidobChi (iidobKappa γ c θ n) k₁ k₂ θ := by ring
  linarith

/-- Explicit envelope bound $\|e(t)\| \le \varrho_r(W(0), t)$ for the state estimation error along
any `IsIIDOBTrajectory`. -/
theorem norm_stateEstError_le_varpiR {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
      (totalDisturbance p w (x 0) 0) (r 0)
    let e0 := stateEstError (x 0) (xHat 0)
    ‖stateEstError (x t) (xHat t)‖ ≤
      iidobVarpiR (iidobChi (iidobKappa γ c θ n) k₁ k₂ θ) (iidobOmega η ω₀ ω₁ l) θ
        (iidobLyapunovW z0 e0 (r 0)) t := by
  intro ψ z0 e0
  have hW := iidobLyapunovW_le_exp hparams hf hg hp hw hδ htraj ht
  rw [iidobVarpiR_def]
  refine Real.le_sqrt_of_sq_le ?_
  have he2 : (1 / 2 : ℝ) * ‖stateEstError (x t) (xHat t)‖ ^ 2 ≤
      iidobLyapunovW
        (scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
          (totalDisturbance p w (x t) t) (r t))
        (stateEstError (x t) (xHat t)) (r t) := by
    rw [iidobLyapunovW_def]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)‖ ^ 2 by positivity,
      show (0 : ℝ) ≤ (1 / 2 : ℝ) * r t ^ 2 by positivity]
  have hdiv : 2 * ((iidobOmega η ω₀ ω₁ l + θ / 2) / iidobChi (iidobKappa γ c θ n) k₁ k₂ θ) =
      (2 * iidobOmega η ω₀ ω₁ l + θ) / iidobChi (iidobKappa γ c θ n) k₁ k₂ θ := by ring
  linarith

/-- Explicit envelope bound $\|e_d(t)\| \le \varrho_d(z(0), W(0), t)$ for the total disturbance
estimation error along any `IsIIDOBTrajectory`. -/
theorem norm_disturbanceEstError_le_varpiD {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let dHat := iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)
    let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
      (totalDisturbance p w (x 0) 0) (r 0)
    let e0 := stateEstError (x 0) (xHat 0)
    ‖disturbanceEstError dHat (totalDisturbance p w (x t) t)‖ ≤
      iidobVarpiD (iidobKappa γ c θ n) (iidobChi (iidobKappa γ c θ n) k₁ k₂ θ)
        (iidobOmega η ω₀ ω₁ l) θ z0 (iidobLyapunovW z0 e0 (r 0)) t := by
  intro ψ dHat z0 e0
  have hr_pos : 0 < r t :=
    lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hparams.1.le htraj ht)
  have hed := disturbanceEstError_eq_smul_scaledEstError (ξ t)
    (iidobBeta ψ (x t) (xHat t) (u t)) (totalDisturbance p w (x t) t) hr_pos.ne'
  dsimp only [dHat, iidobEstDisturbance]
  rw [hed, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, iidobVarpiD_def, mul_comm (r t)]
  exact mul_le_mul (norm_scaledEstError_le_varpiZ hparams hf hg hp hw hδ htraj ht)
    (r_le_varpiR hparams hf hg hp hw hδ htraj ht) hr_pos.le (Real.sqrt_nonneg _)

/-- Pointwise norm bound $\|\hat{d}(t)\| \le \|p(x(t))\|_F \omega_0 + \varrho_d(z(0), W(0), t)$
along any `IsIIDOBTrajectory`. -/
theorem norm_iidobEstDisturbance_le {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let dHat := iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)
    let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
      (totalDisturbance p w (x 0) 0) (r 0)
    let e0 := stateEstError (x 0) (xHat 0)
    ‖dHat‖ ≤ ‖p (x t)‖ * ω₀ +
      iidobVarpiD (iidobKappa γ c θ n) (iidobChi (iidobKappa γ c θ n) k₁ k₂ θ)
        (iidobOmega η ω₀ ω₁ l) θ z0 (iidobLyapunovW z0 e0 (r 0)) t := by
  intro ψ dHat z0 e0
  have hsplit : dHat = totalDisturbance p w (x t) t +
      disturbanceEstError dHat (totalDisturbance p w (x t) t) := by
    simp [disturbanceEstError_def]
  have hd_le : ‖totalDisturbance p w (x t) t‖ ≤ ‖p (x t)‖ * ω₀ := by
    rw [totalDisturbance_def]
    exact (norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_left (hw.norm_le ht) (norm_nonneg _))
  exact (hsplit ▸ norm_add_le _ _).trans
    (add_le_add hd_le (norm_disturbanceEstError_le_varpiD hparams hf hg hp hw hδ htraj ht))

/-- Main global uniform ultimate boundedness theorem for the proposed Immersion and Invariance
Disturbance Observer (IIDOB): when $f, g \in C^1$, $p \in C^2$, `SatisfiesDisturbanceBound w ω₀ ω₁`,
`ValidIIDOBParams c η k₁ k₂ θ γ n`, and `IsHadamardDecomposition (iidobPsi f g p η γ) δ`, both the
scaled error $z$ and the total disturbance estimation error $e_d = \hat{d} - d$ are globally
uniformly ultimately bounded (`IsGloballyUUB`), with explicit asymptotic ultimate bound
$\sqrt{\frac{\omega (2 \omega + \theta)}{\kappa \chi}}$. -/
theorem iidob_disturbanceEstError_globallyUUB {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ) :
    let ψ := iidobPsi f g p η γ
    let κ := iidobKappa γ c θ n
    let obsOmega := iidobOmega η ω₀ ω₁ l
    let χ := iidobChi κ k₁ k₂ θ
    let zOf (q : IIDOBTrajectorySubtype f g p w δ c η k₁ k₂ θ γ) (t : ℝ) :=
      scaledEstError (q.1.2.2.2.2.1 t) (iidobBeta ψ (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
        (totalDisturbance p w (q.1.1 t) t) (q.1.2.2.2.2.2 t)
    let edOf (q : IIDOBTrajectorySubtype f g p w δ c η k₁ k₂ θ γ) (t : ℝ) :=
      disturbanceEstError
        (iidobEstDisturbance ψ (q.1.2.2.2.2.1 t) (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
        (totalDisturbance p w (q.1.1 t) t)
    let initNorm (q : IIDOBTrajectorySubtype f g p w δ c η k₁ k₂ θ γ) : ℝ :=
      Real.sqrt (‖zOf q 0‖ ^ 2 + ‖stateEstError (q.1.1 0) (q.1.2.1 0)‖ ^ 2 + q.1.2.2.2.2.2 0 ^ 2)
    IsGloballyUUB (fun q ↦ ‖zOf q 0‖) zOf ∧
      IsGloballyUUB initNorm edOf ∧
      ∀ q : IIDOBTrajectorySubtype f g p w δ c η k₁ k₂ θ γ,
        IsUltimatelyBounded (edOf q) (Real.sqrt ((obsOmega / κ) * ((2 * obsOmega + θ) / χ))) := by
  intro ψ κ obsOmega χ zOf edOf initNorm
  have hκ : 0 < κ := hparams.kappa_pos
  have hχ : 0 < χ := hparams.chi_pos
  have hω : 0 ≤ obsOmega := iidobOmega_nonneg hparams.2.1.le ω₀ ω₁ l
  have hθ : 0 < θ := hparams.2.2.2.2.1
  have hz_uub := isGloballyUUB_of_sqrt_exp_bound (initNorm := fun q ↦ ‖zOf q 0‖) (err := zOf)
    (μ := 2 * κ) (B := obsOmega / κ) (by positivity) (div_nonneg hω hκ.le) (fun _ ↦ norm_nonneg _)
    (fun q t ht ↦ by
      have hb := norm_scaledEstError_le_varpiZ hparams hf hg hp hw hδ q.2 ht
      dsimp only [iidobVarpiZ] at hb
      simpa only [neg_mul] using hb)
  have hed_uub := isGloballyUUB_of_prod_sqrt_exp_bound (initNorm := initNorm) (err := edOf)
    (μ₁ := 2 * κ) (μ₂ := χ) (B₁ := obsOmega / κ) (B₂ := (2 * obsOmega + θ) / χ)
    (by positivity) hχ (div_nonneg hω hκ.le) (div_nonneg (by positivity) hχ.le)
    (fun _ ↦ Real.sqrt_nonneg _)
    (fun q t ht ↦ by
      have hb := norm_disturbanceEstError_le_varpiD hparams hf hg hp hw hδ q.2 ht
      dsimp only [iidobVarpiD, iidobVarpiZ, iidobVarpiR] at hb
      have hsq_init : initNorm q ^ 2 =
          ‖zOf q 0‖ ^ 2 + ‖stateEstError (q.1.1 0) (q.1.2.1 0)‖ ^ 2 + q.1.2.2.2.2.2 0 ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hz0_le : ‖zOf q 0‖ ^ 2 ≤ initNorm q ^ 2 := by
        rw [hsq_init]; exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (sq_nonneg _))
          (sq_nonneg _)
      have h2W0_eq : 2 * iidobLyapunovW (zOf q 0) (stateEstError (q.1.1 0) (q.1.2.1 0))
          (q.1.2.2.2.2.2 0) = initNorm q ^ 2 := by
        rw [hsq_init, iidobLyapunovW_def]; ring
      refine hb.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · change ‖zOf q 0‖ ^ 2 * Real.exp (-2 * κ * t) + obsOmega / κ ≤
            initNorm q ^ 2 * Real.exp (-(2 * κ) * t) + obsOmega / κ
        have hexp : -2 * κ * t = -(2 * κ) * t := by ring
        rw [hexp]
        exact add_le_add (mul_le_mul_of_nonneg_right hz0_le (Real.exp_nonneg _)) le_rfl
      · change 2 * iidobLyapunovW (zOf q 0) (stateEstError (q.1.1 0) (q.1.2.1 0))
            (q.1.2.2.2.2.2 0) * Real.exp (-χ * t) + (2 * obsOmega + θ) / χ ≤
            initNorm q ^ 2 * Real.exp (-χ * t) + (2 * obsOmega + θ) / χ
        rw [h2W0_eq])
  exact ⟨hz_uub.1, hed_uub.1, hed_uub.2⟩

/-- Concrete specialization of `iidob_disturbanceEstError_globallyUUB` to the canonical
averaged-derivative Hadamard factors `canonicalHadamardDelta (iidobPsi f g p η γ)` (requiring zero
external decomposition witness beyond $f, g \in C^1$ and $p \in C^2$). -/
theorem iidob_canonical_globallyUUB {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) :
    let ψ := iidobPsi f g p η γ
    let δ := canonicalHadamardDelta ψ
    let κ := iidobKappa γ c θ n
    let obsOmega := iidobOmega η ω₀ ω₁ l
    let χ := iidobChi κ k₁ k₂ θ
    let zOf (q : IIDOBTrajectorySubtype f g p w δ c η k₁ k₂ θ γ) (t : ℝ) :=
      scaledEstError (q.1.2.2.2.2.1 t) (iidobBeta ψ (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
        (totalDisturbance p w (q.1.1 t) t) (q.1.2.2.2.2.2 t)
    let edOf (q : IIDOBTrajectorySubtype f g p w δ c η k₁ k₂ θ γ) (t : ℝ) :=
      disturbanceEstError
        (iidobEstDisturbance ψ (q.1.2.2.2.2.1 t) (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
        (totalDisturbance p w (q.1.1 t) t)
    let initNorm (q : IIDOBTrajectorySubtype f g p w δ c η k₁ k₂ θ γ) : ℝ :=
      Real.sqrt (‖zOf q 0‖ ^ 2 + ‖stateEstError (q.1.1 0) (q.1.2.1 0)‖ ^ 2 + q.1.2.2.2.2.2 0 ^ 2)
    IsGloballyUUB (fun q ↦ ‖zOf q 0‖) zOf ∧
      IsGloballyUUB initNorm edOf ∧
      ∀ q : IIDOBTrajectorySubtype f g p w δ c η k₁ k₂ θ γ,
        IsUltimatelyBounded (edOf q) (Real.sqrt ((obsOmega / κ) * ((2 * obsOmega + θ) / χ))) :=
  iidob_disturbanceEstError_globallyUUB hparams hf hg hp hw
    (isHadamardDecomposition_canonicalHadamardDelta (contDiff_iidobPsi hf hg hp η γ))

/-- Arbitrariness of the ultimate disturbance-estimation bound: for any fixed positive Young
parameter $\eta > 0$, disturbance constants $\omega_0, \omega_1$, and target tolerance
$\varepsilon > 0$, there exist admissible IIDOB tuning parameters $(c, k_1, k_2, \theta, \gamma)$
satisfying `ValidIIDOBParams` such that the asymptotic ultimate bound
$\sqrt{\frac{\omega (2 \omega + \theta)}{\kappa \chi}}$ is strictly less than $\varepsilon$. -/
theorem exists_eta_iidob_ultimateBound_lt (n l : ℕ) (ω₀ ω₁ : ℝ) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ c k₁ k₂ θ γ : ℝ,
      ValidIIDOBParams c η k₁ k₂ θ γ n ∧
      let κ := iidobKappa γ c θ n
      let obsOmega := iidobOmega η ω₀ ω₁ l
      let χ := iidobChi κ k₁ k₂ θ
      Real.sqrt ((obsOmega / κ) * ((2 * obsOmega + θ) / χ)) < ε := by
  let obsOmega := iidobOmega η ω₀ ω₁ l
  have hω : 0 ≤ obsOmega := iidobOmega_nonneg hη.le ω₀ ω₁ l
  let κ : ℝ := 2 * (obsOmega + 1) ^ 2 / ε ^ 2 + 1
  have hκ : 1 < κ := lt_add_of_pos_left 1 (by positivity)
  let γ : ℝ := κ + (n : ℝ) / 2 + 1
  have hκ_eq : iidobKappa γ 1 1 n = κ := by rw [iidobKappa_def]; dsimp [γ]; ring
  have hvalid : ValidIIDOBParams 1 η 1 1 1 γ n :=
    ⟨zero_lt_one, hη, zero_lt_one, zero_lt_one, zero_lt_one, by rw [hκ_eq]; linarith⟩
  have hχ_eq : iidobChi κ 1 1 1 = 1 := by
    rw [iidobChi_def, min_eq_right]
    rw [le_min_iff]; constructor <;> linarith
  refine ⟨1, 1, 1, 1, γ, hvalid, ?_⟩
  change Real.sqrt ((obsOmega / iidobKappa γ 1 1 n) *
      ((2 * obsOmega + 1) / iidobChi (iidobKappa γ 1 1 n) 1 1 1)) < ε
  rw [hκ_eq, hχ_eq, div_one, Real.sqrt_lt' hε]
  have hnum : obsOmega * (2 * obsOmega + 1) ≤ 2 * (obsOmega + 1) ^ 2 := by nlinarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  have hκ_mul : ε ^ 2 * κ = 2 * (obsOmega + 1) ^ 2 + ε ^ 2 := by
    dsimp [κ]; field_simp [hε.ne']
  linarith [sq_pos_of_pos hε]

end IIDOBStability

end Papers.arxiv_2309_06718
