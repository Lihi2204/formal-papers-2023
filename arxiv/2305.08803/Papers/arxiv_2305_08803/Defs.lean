module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Kirsten, Luca Saluzzi, "A
   multilinear HJB-POD method for the optimal control of PDEs", arXiv:2305.08803 (v1),
   https://arxiv.org/abs/2305.08803. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import PaperLib.Optimization.Control.DirectTranscription
public import PaperLib.Optimization.Control.HJBVerification
public import PaperLib.Optimization.Control.HamiltonJacobiBellman.Bolza
public import PaperLib.Optimization.Control.HamiltonJacobiBellman.TreeDP
public import PaperLib.Optimization.Control.StateRollout

/-!
# Core Definitions for Multilinear HJB-POD-DEIM Optimal Control

This module formalizes the core definitions across Sections 2, 3, 4, and 6 of Gerhard Kirsten and
Luca Saluzzi, *A multilinear HJB-POD method for the optimal control of PDEs* (`arXiv:2305.08803v1`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `admissibleControls`, `IsBoundedControlProblem`, `IsStateLipschitzControlProblem`,
  `IsTimeLipschitzControlProblem`, `IsStateTrajectoryOn`, `costFunctional`, `valueFunction`,
  `hjbHamiltonian`, `IsClassicalHJBSolution`, `IsOptimalFeedbackControl`: continuous finite-horizon
  optimal control problem, Bolza cost, value function, and Hamilton-Jacobi-Bellman equation.
- `eulerStep`, `tsaTrajectory`, `tsaParentIndex`, `tsaControlDigit`, `tsaBranchNodeIndex`,
  `tsaBranchControlFin`, `treeLevel`, `fullTree`, `discreteHJB`, `discreteRolloutCost`: Tree
  Structure Algorithm (TSA) discrete trajectories, tree levels, and backward dynamic programming.
- `semilinearRHS`, `podReducedRHS`, `deimApproxNonlinear`: vector POD-DEIM operators.
- `TensorIdx`, `kroneckerModeSumMatrix`, `arrayModeSumOp`, `hoPodLift`, `hoPodProject`,
  `hoPodReducedModeMatrix`, `hoPodNonlinear`, `hoDeimModeFactor`, `hoDeimApprox`,
  `hoReducedRunningCost`, `hoReducedFinalCost`, `IsArraySemiImplicitStep`: multilinear array and
  HO-POD-DEIM operators.
- `hoPodKronBasis`, `hoDeimKronBasis`, `hoDeimKronSelection`, `hoDeimKronProj`,
  `semiImplicitFullStep`, `semiImplicitRedStep`, `IsSemiImplicitFullSeq`, `IsSemiImplicitRedSeq`,
  `complexRayleighLogNorm`, `podProjErrorSq`, `deimBasisErrorSq`: vectorized semi-implicit schemes,
  Kronecker projectors, complex Rayleigh logarithmic norm, and POD/DEIM projection error sums.

## Source correspondence

- `KS_JSC.tex` lines 274–436 (Section 2 & 2.1: `\eqref{eq}`,
  `\eqref{cost}`, `\eqref{Mf}`, `\eqref{Lf}`, `\eqref{Lg}`, `\eqref{value_fun}`, `\eqref{HJB}`,
  `\eqref{feedback}`, `\eqref{SL}`, `\eqref{def:ddyn}`, `\eqref{HJBt2}`).
- `KS_JSC.tex` lines 482–699, 756–761 (Sections 3.2, 3.3, 4.3:
  `\eqref{eq2}`, `\eqref{eq2reduced}`, `\eqref{A3}`, `\eqref{arraybigsystem}`,
  `\eqref{arraysmallsystem}`, `\eqref{fbottle}`, `\eqref{ABC}`, `\eqref{tensordeim}`,
  `\eqref{tensoreq}`, `\eqref{fullsmallsystem}`, `\eqref{HJB-2S}`, `\eqref{tensorlinearsystem}`).
- `KS_JSC.tex` lines 1002–1050 (Section 6:
  `\eqref{semi_implicit_full}`, `\eqref{semi_implicit_red}`, `\eqref{log_norm}`).

## Formalization notes

- In `KS_JSC.tex` lines 687–690 (`\eqref{HJB-2S}`), `\widehat{L}` and `\widehat{g}` write
  `\widehat{\zeta} \bigtimes_{m=1}^d V_m^\top` (and `\widehat{\zeta}_i^{N_t}` inside
  `\widehat{g}(\widehat{\zeta})`); since `V_m` has size `n_m × k_m`, lifting a reduced state
  `\widehat{\zeta}` of shape `k_1 × ⋯ × k_d` to the full space uses `V_m` (`hoPodLift V`), matching
  `KS_JSC.tex` line 569.
- In `KS_JSC.tex` line 1047 and line 1730, `\mathcal{E}_f` writes `f(y^j, t^j, u^j)` swapping the
  control and time arguments relative to `\eqref{semi_implicit_full}` (`f(y^j, u^j, t^j)`).
-/

public section

namespace Papers.arxiv_2305_08803

open MeasureTheory PaperLib Set
open scoped InnerProductSpace Matrix

/-! ### 1. Continuous Finite-Horizon Optimal Control Problem (Section 2) -/

section AdmissibleControls

/-- The set `\mathcal{U}` of measurable admissible controls `u : ℝ → U_sp` taking values in
`U ⊆ U_sp` on `[t, T]` (`KS_JSC.tex` line 283). -/
def admissibleControls {U_sp : Type*} [MeasurableSpace U_sp] (t T : ℝ) (U : Set U_sp) :
    Set (ℝ → U_sp) :=
  OptimalControl.admissibleControls U t T

/-- Definitional expansion of `admissibleControls`. -/
theorem admissibleControls_def {U_sp : Type*} [MeasurableSpace U_sp] (t T : ℝ) (U : Set U_sp) :
    admissibleControls t T U = {u | Measurable u ∧ ∀ s ∈ Icc t T, u s ∈ U} := by
  exact OptimalControl.admissibleControls_def U t T

@[simp, grind =]
theorem mem_admissibleControls_iff {U_sp : Type*} [MeasurableSpace U_sp] {t T : ℝ} {U : Set U_sp}
    {u : ℝ → U_sp} :
    u ∈ admissibleControls t T U ↔ Measurable u ∧ ∀ s ∈ Icc t T, u s ∈ U := by
  exact OptimalControl.mem_admissibleControls_iff

/-- Finite-horizon Bolza cost functional `J_{x,t}(u) = ∫_t^T L(y(s), u(s), s) ds + g(y(T))`
(`\eqref{cost}`, `KS_JSC.tex` line 288). -/
noncomputable def costFunctional {E U_sp : Type*} (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (t T : ℝ)
    (y : ℝ → E) (u : ℝ → U_sp) : ℝ :=
  (∫ s in t..T, L (y s) (u s) s) + g (y T)

/-- Definitional expansion of `costFunctional`. -/
theorem costFunctional_def {E U_sp : Type*} (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (t T : ℝ)
    (y : ℝ → E) (u : ℝ → U_sp) :
    costFunctional L g t T y u = (∫ s in t..T, L (y s) (u s) s) + g (y T) := by rfl

@[simp, grind =]
theorem costFunctional_apply {E U_sp : Type*} (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (t T : ℝ)
    (y : ℝ → E) (u : ℝ → U_sp) :
    costFunctional L g t T y u = (∫ s in t..T, L (y s) (u s) s) + g (y T) := by rfl

end AdmissibleControls

section RegularityHypotheses

variable {E U_sp : Type*} [NormedAddCommGroup E]

/-- Standing uniform boundedness hypotheses `|f| ≤ M_f`, `|L| ≤ M_L`, `|g| ≤ M_g` from `\eqref{Mf}`
(`KS_JSC.tex` lines 292–296). -/
def IsBoundedControlProblem (f : E → U_sp → ℝ → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ)
    (U : Set U_sp) (t T M_f M_L M_g : ℝ) : Prop :=
  0 ≤ M_f ∧ 0 ≤ M_L ∧ 0 ≤ M_g ∧
    (∀ x, ∀ u ∈ U, ∀ s ∈ Icc t T, ‖f x u s‖ ≤ M_f) ∧
    (∀ x, ∀ u ∈ U, ∀ s ∈ Icc t T, |L x u s| ≤ M_L) ∧
    (∀ x, |g x| ≤ M_g)

/-- Definitional expansion of `IsBoundedControlProblem`. -/
theorem isBoundedControlProblem_def (f : E → U_sp → ℝ → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ)
    (U : Set U_sp) (t T M_f M_L M_g : ℝ) :
    IsBoundedControlProblem f L g U t T M_f M_L M_g =
      (0 ≤ M_f ∧ 0 ≤ M_L ∧ 0 ≤ M_g ∧
        (∀ x, ∀ u ∈ U, ∀ s ∈ Icc t T, ‖f x u s‖ ≤ M_f) ∧
        (∀ x, ∀ u ∈ U, ∀ s ∈ Icc t T, |L x u s| ≤ M_L) ∧
        (∀ x, |g x| ≤ M_g)) := by rfl

@[simp, grind =]
theorem isBoundedControlProblem_iff {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ}
    {U : Set U_sp} {t T M_f M_L M_g : ℝ} :
    IsBoundedControlProblem f L g U t T M_f M_L M_g ↔
      0 ≤ M_f ∧ 0 ≤ M_L ∧ 0 ≤ M_g ∧
        (∀ x, ∀ u ∈ U, ∀ s ∈ Icc t T, ‖f x u s‖ ≤ M_f) ∧
        (∀ x, ∀ u ∈ U, ∀ s ∈ Icc t T, |L x u s| ≤ M_L) ∧
        (∀ x, |g x| ≤ M_g) := by rfl

/-- Standing state-variable Lipschitz hypotheses with constants `L_f, L_L, L_g` from
`\eqref{Lf}`–`\eqref{Lg}` (`KS_JSC.tex` lines 299–313). -/
def IsStateLipschitzControlProblem (f : E → U_sp → ℝ → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ)
    (U : Set U_sp) (t T L_f L_L L_g : ℝ) : Prop :=
  0 ≤ L_f ∧ 0 ≤ L_L ∧ 0 ≤ L_g ∧
    (∀ x y, ∀ u ∈ U, ∀ s ∈ Icc t T, ‖f x u s - f y u s‖ ≤ L_f * ‖x - y‖) ∧
    (∀ x y, ∀ u ∈ U, ∀ s ∈ Icc t T, |L x u s - L y u s| ≤ L_L * ‖x - y‖) ∧
    (∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)

/-- Definitional expansion of `IsStateLipschitzControlProblem`. -/
theorem isStateLipschitzControlProblem_def (f : E → U_sp → ℝ → E) (L : E → U_sp → ℝ → ℝ)
    (g : E → ℝ) (U : Set U_sp) (t T L_f L_L L_g : ℝ) :
    IsStateLipschitzControlProblem f L g U t T L_f L_L L_g =
      (0 ≤ L_f ∧ 0 ≤ L_L ∧ 0 ≤ L_g ∧
        (∀ x y, ∀ u ∈ U, ∀ s ∈ Icc t T, ‖f x u s - f y u s‖ ≤ L_f * ‖x - y‖) ∧
        (∀ x y, ∀ u ∈ U, ∀ s ∈ Icc t T, |L x u s - L y u s| ≤ L_L * ‖x - y‖) ∧
        (∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)) := by rfl

@[simp, grind =]
theorem isStateLipschitzControlProblem_iff {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ}
    {g : E → ℝ} {U : Set U_sp} {t T L_f L_L L_g : ℝ} :
    IsStateLipschitzControlProblem f L g U t T L_f L_L L_g ↔
      0 ≤ L_f ∧ 0 ≤ L_L ∧ 0 ≤ L_g ∧
        (∀ x y, ∀ u ∈ U, ∀ s ∈ Icc t T, ‖f x u s - f y u s‖ ≤ L_f * ‖x - y‖) ∧
        (∀ x y, ∀ u ∈ U, ∀ s ∈ Icc t T, |L x u s - L y u s| ≤ L_L * ‖x - y‖) ∧
        (∀ x y, |g x - g y| ≤ L_g * ‖x - y‖) := by rfl

/-- Time-variable Lipschitz regularity of `f` and `L` on `[t, T]`, invoked via Theorem 5.1 of
Alla and Saluzzi (2020) for first-order `O(Δt)` semi-Lagrangian time discretization. -/
def IsTimeLipschitzControlProblem (f : E → U_sp → ℝ → E) (L : E → U_sp → ℝ → ℝ)
    (U : Set U_sp) (t T K_f K_L : ℝ) : Prop :=
  0 ≤ K_f ∧ 0 ≤ K_L ∧
    (∀ x, ∀ u ∈ U, ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, ‖f x u s₁ - f x u s₂‖ ≤ K_f * |s₁ - s₂|) ∧
    (∀ x, ∀ u ∈ U, ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, |L x u s₁ - L x u s₂| ≤ K_L * |s₁ - s₂|)

/-- Definitional expansion of `IsTimeLipschitzControlProblem`. -/
theorem isTimeLipschitzControlProblem_def (f : E → U_sp → ℝ → E) (L : E → U_sp → ℝ → ℝ)
    (U : Set U_sp) (t T K_f K_L : ℝ) :
    IsTimeLipschitzControlProblem f L U t T K_f K_L =
      (0 ≤ K_f ∧ 0 ≤ K_L ∧
        (∀ x, ∀ u ∈ U, ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T,
          ‖f x u s₁ - f x u s₂‖ ≤ K_f * |s₁ - s₂|) ∧
        (∀ x, ∀ u ∈ U, ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T,
          |L x u s₁ - L x u s₂| ≤ K_L * |s₁ - s₂|)) := by rfl

@[simp, grind =]
theorem isTimeLipschitzControlProblem_iff {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ}
    {U : Set U_sp} {t T K_f K_L : ℝ} :
    IsTimeLipschitzControlProblem f L U t T K_f K_L ↔
      0 ≤ K_f ∧ 0 ≤ K_L ∧
        (∀ x, ∀ u ∈ U, ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T,
          ‖f x u s₁ - f x u s₂‖ ≤ K_f * |s₁ - s₂|) ∧
        (∀ x, ∀ u ∈ U, ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T,
          |L x u s₁ - L x u s₂| ≤ K_L * |s₁ - s₂|) := by rfl

end RegularityHypotheses

section ContinuousTrajectories

variable {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Carathéodory integral solution of `\dot{y}(s) = f(y(s), u(s), s)` on `[t, T]` starting at
`y(t) = x` (`\eqref{eq}`, `KS_JSC.tex` lines 276–281). -/
def IsStateTrajectoryOn (f : E → U_sp → ℝ → E) (t T : ℝ) (x : E) (u : ℝ → U_sp)
    (y : ℝ → E) : Prop :=
  t ≤ T ∧ ContinuousOn y (Icc t T) ∧ IntegrableOn (fun τ ↦ f (y τ) (u τ) τ) (Icc t T) ∧
    ∀ s ∈ Icc t T, y s = x + ∫ τ in t..s, f (y τ) (u τ) τ

/-- Definitional expansion of `IsStateTrajectoryOn`. -/
theorem isStateTrajectoryOn_def (f : E → U_sp → ℝ → E) (t T : ℝ) (x : E) (u : ℝ → U_sp)
    (y : ℝ → E) :
    IsStateTrajectoryOn f t T x u y =
      (t ≤ T ∧ ContinuousOn y (Icc t T) ∧ IntegrableOn (fun τ ↦ f (y τ) (u τ) τ) (Icc t T) ∧
        ∀ s ∈ Icc t T, y s = x + ∫ τ in t..s, f (y τ) (u τ) τ) := by rfl

@[simp, grind =]
theorem isStateTrajectoryOn_iff {f : E → U_sp → ℝ → E} {t T : ℝ} {x : E} {u : ℝ → U_sp}
    {y : ℝ → E} :
    IsStateTrajectoryOn f t T x u y ↔
      t ≤ T ∧ ContinuousOn y (Icc t T) ∧ IntegrableOn (fun τ ↦ f (y τ) (u τ) τ) (Icc t T) ∧
        ∀ s ∈ Icc t T, y s = x + ∫ τ in t..s, f (y τ) (u τ) τ := by rfl

/-- The set of achievable cost values from initial datum `(x, t)` over admissible controls `u ∈ U`
and corresponding state trajectories `y`. -/
def achievableCosts [MeasurableSpace U_sp] (f : E → U_sp → ℝ → E) (L : E → U_sp → ℝ → ℝ)
    (g : E → ℝ) (U : Set U_sp) (T : ℝ) (x : E) (t : ℝ) : Set ℝ :=
  {J : ℝ | ∃ u ∈ admissibleControls t T U, ∃ y : ℝ → E,
    IsStateTrajectoryOn f t T x u y ∧
      IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) ∧
      J = costFunctional L g t T y u}

/-- Definitional expansion of `achievableCosts`. -/
theorem achievableCosts_def [MeasurableSpace U_sp] (f : E → U_sp → ℝ → E)
    (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U : Set U_sp) (T : ℝ) (x : E) (t : ℝ) :
    achievableCosts f L g U T x t =
      {J : ℝ | ∃ u ∈ admissibleControls t T U, ∃ y : ℝ → E,
        IsStateTrajectoryOn f t T x u y ∧
          IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) ∧
          J = costFunctional L g t T y u} := by rfl

@[simp, grind =]
theorem mem_achievableCosts_iff [MeasurableSpace U_sp] {f : E → U_sp → ℝ → E}
    {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp} {T : ℝ} {x : E} {t J : ℝ} :
    J ∈ achievableCosts f L g U T x t ↔
      ∃ u ∈ admissibleControls t T U, ∃ y : ℝ → E,
        IsStateTrajectoryOn f t T x u y ∧
          IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) ∧
          J = costFunctional L g t T y u := by rfl

/-- Continuous-time value function `v(x, t) := inf_{u ∈ \mathcal{U}} J_{x,t}(u)`
(`\eqref{value_fun}`, `KS_JSC.tex` line 341). -/
noncomputable def valueFunction [MeasurableSpace U_sp] (f : E → U_sp → ℝ → E)
    (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U : Set U_sp) (T : ℝ) (x : E) (t : ℝ) : ℝ :=
  sInf (achievableCosts f L g U T x t)

/-- Definitional expansion of `valueFunction`. -/
theorem valueFunction_def [MeasurableSpace U_sp] (f : E → U_sp → ℝ → E)
    (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U : Set U_sp) (T : ℝ) (x : E) (t : ℝ) :
    valueFunction f L g U T x t = sInf (achievableCosts f L g U T x t) := by rfl

end ContinuousTrajectories

section ContinuousHJB

variable {H U_sp : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The HJB Hamiltonian `max_{u ∈ U} {-L(x, u, s) - ⟪p, f(x, u, s)⟫}` appearing in `\eqref{HJB}`
(`KS_JSC.tex` line 352). -/
noncomputable def hjbHamiltonian (f : H → U_sp → ℝ → H) (L : H → U_sp → ℝ → ℝ)
    (U : Set U_sp) (x : H) (s : ℝ) (p : H) : ℝ :=
  Dynamics.hjbHamiltonian (fun τ z v ↦ f z v τ) (fun τ z v ↦ L z v τ) U s x p

/-- Definitional expansion of `hjbHamiltonian`. -/
theorem hjbHamiltonian_def (f : H → U_sp → ℝ → H) (L : H → U_sp → ℝ → ℝ)
    (U : Set U_sp) (x : H) (s : ℝ) (p : H) :
    hjbHamiltonian f L U x s p = sSup ((fun u ↦ -L x u s - ⟪p, f x u s⟫_ℝ) '' U) := by
  dsimp only [hjbHamiltonian]
  rw [Dynamics.hjbHamiltonian_apply]
  congr 1
  ext q
  simp only [Set.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, by ring⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, by ring⟩

/-- Classical solution predicate for the Hamilton-Jacobi-Bellman PDE `\eqref{HJB}` on `H × [t, T]`
with spatial gradient map `grad_v` and time derivative `dt_v` (`KS_JSC.tex` lines 349–356). -/
def IsClassicalHJBSolution (f : H → U_sp → ℝ → H) (L : H → U_sp → ℝ → ℝ) (g : H → ℝ)
    (U : Set U_sp) (t T : ℝ) (v : H × ℝ → ℝ) (grad_v : H → ℝ → H) (dt_v : H → ℝ → ℝ) : Prop :=
  t ≤ T ∧ (∀ x, v (x, T) = g x) ∧
    (∀ x, ∀ s ∈ Icc t T,
      HasFDerivAt v
        ((innerSL ℝ (grad_v x s)).comp (ContinuousLinearMap.fst ℝ H ℝ) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dt_v x s)).comp
            (ContinuousLinearMap.snd ℝ H ℝ))
        (x, s)) ∧
    (∀ x, ∀ s ∈ Ico t T, -dt_v x s + hjbHamiltonian f L U x s (grad_v x s) = 0)

/-- Definitional expansion of `IsClassicalHJBSolution`. -/
theorem isClassicalHJBSolution_def (f : H → U_sp → ℝ → H) (L : H → U_sp → ℝ → ℝ) (g : H → ℝ)
    (U : Set U_sp) (t T : ℝ) (v : H × ℝ → ℝ) (grad_v : H → ℝ → H) (dt_v : H → ℝ → ℝ) :
    IsClassicalHJBSolution f L g U t T v grad_v dt_v =
      (t ≤ T ∧ (∀ x, v (x, T) = g x) ∧
        (∀ x, ∀ s ∈ Icc t T,
          HasFDerivAt v
            ((innerSL ℝ (grad_v x s)).comp (ContinuousLinearMap.fst ℝ H ℝ) +
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dt_v x s)).comp
                (ContinuousLinearMap.snd ℝ H ℝ))
            (x, s)) ∧
        (∀ x, ∀ s ∈ Ico t T, -dt_v x s + hjbHamiltonian f L U x s (grad_v x s) = 0)) := by rfl

/-- Optimal feedback control condition `u^* ∈ argmax_{u ∈ U} {-L(x, u, s) - ⟪p, f(x, u, s)⟫}`
(`\eqref{feedback}`, `KS_JSC.tex` line 359). -/
def IsOptimalFeedbackControl (f : H → U_sp → ℝ → H) (L : H → U_sp → ℝ → ℝ) (U : Set U_sp)
    (x : H) (s : ℝ) (p : H) (u_star : U_sp) : Prop :=
  Dynamics.IsHJBMaximizer (fun τ z v ↦ f z v τ) (fun τ z v ↦ L z v τ) U s x p u_star

/-- Definitional expansion of `IsOptimalFeedbackControl`. -/
theorem isOptimalFeedbackControl_def (f : H → U_sp → ℝ → H) (L : H → U_sp → ℝ → ℝ)
    (U : Set U_sp) (x : H) (s : ℝ) (p : H) (u_star : U_sp) :
    IsOptimalFeedbackControl f L U x s p u_star =
      (u_star ∈ U ∧
        ∀ u ∈ U, -L x u s - ⟪p, f x u s⟫_ℝ ≤ -L x u_star s - ⟪p, f x u_star s⟫_ℝ) := by
  dsimp only [IsOptimalFeedbackControl]
  rw [Dynamics.isHJBMaximizer_def, isMaxOn_iff]
  simp only [sub_eq_add_neg, add_comm]

@[simp, grind =]
theorem isOptimalFeedbackControl_iff {f : H → U_sp → ℝ → H} {L : H → U_sp → ℝ → ℝ}
    {U : Set U_sp} {x : H} {s : ℝ} {p : H} {u_star : U_sp} :
    IsOptimalFeedbackControl f L U x s p u_star ↔
      u_star ∈ U ∧
        ∀ u ∈ U, -L x u s - ⟪p, f x u s⟫_ℝ ≤ -L x u_star s - ⟪p, f x u_star s⟫_ℝ := by
  rw [isOptimalFeedbackControl_def]

end ContinuousHJB

/-! ### 2. Tree Structure Algorithm (TSA) and Discrete Dynamic Programming (Section 2.1) -/

section DiscreteTSA

/-- Explicit Euler one-step map `z + Δt • f(z, u, s)` (`\eqref{def:ddyn}`, `KS_JSC.tex` line 393).
-/
def eulerStep {E U_sp : Type*} [AddCommGroup E] [Module ℝ E] (dt : ℝ) (f : E → U_sp → ℝ → E)
    (s : ℝ) (z : E) (u : U_sp) : E :=
  OptimalControl.eulerStep f dt z u s

/-- Definitional expansion of `eulerStep`. -/
theorem eulerStep_def {E U_sp : Type*} [AddCommGroup E] [Module ℝ E] (dt : ℝ)
    (f : E → U_sp → ℝ → E) (s : ℝ) (z : E) (u : U_sp) :
    eulerStep dt f s z u = z + dt • f z u s := by
  exact OptimalControl.eulerStep_def f dt z u s

@[simp, grind =]
theorem eulerStep_apply {E U_sp : Type*} [AddCommGroup E] [Module ℝ E] (dt : ℝ)
    (f : E → U_sp → ℝ → E) (s : ℝ) (z : E) (u : U_sp) :
    eulerStep dt f s z u = z + dt • f z u s := by
  exact OptimalControl.eulerStep_def f dt z u s

/-- Discrete TSA trajectory `n ↦ ζ^n` starting at `x` under control sequence `u : ℕ → U_sp` on
the uniform grid `Dynamics.timeGridNode t T N_t` (`KS_JSC.tex` line 406). -/
noncomputable def tsaTrajectory {E U_sp : Type*} [AddCommGroup E] [Module ℝ E]
    (t T : ℝ) (N_t : ℕ) (f : E → U_sp → ℝ → E) (x : E) (u : ℕ → U_sp) : ℕ → E :=
  Dynamics.stateRollout
    (fun k z uk ↦
      eulerStep (Dynamics.timeGridStep t T N_t) f (Dynamics.timeGridNode t T N_t k) z uk)
    x u

/-- Definitional expansion of `tsaTrajectory`. -/
theorem tsaTrajectory_def {E U_sp : Type*} [AddCommGroup E] [Module ℝ E]
    (t T : ℝ) (N_t : ℕ) (f : E → U_sp → ℝ → E) (x : E) (u : ℕ → U_sp) :
    tsaTrajectory t T N_t f x u =
      Dynamics.stateRollout
        (fun k z uk ↦
          eulerStep (Dynamics.timeGridStep t T N_t) f (Dynamics.timeGridNode t T N_t k) z uk)
        x u := by rfl

@[simp, grind =]
theorem tsaTrajectory_zero {E U_sp : Type*} [AddCommGroup E] [Module ℝ E]
    (t T : ℝ) (N_t : ℕ) (f : E → U_sp → ℝ → E) (x : E) (u : ℕ → U_sp) :
    tsaTrajectory t T N_t f x u 0 = x := by rfl

@[simp, grind =]
theorem tsaTrajectory_succ {E U_sp : Type*} [AddCommGroup E] [Module ℝ E]
    (t T : ℝ) (N_t : ℕ) (f : E → U_sp → ℝ → E) (x : E) (u : ℕ → U_sp) (k : ℕ) :
    tsaTrajectory t T N_t f x u (k + 1) =
      eulerStep (Dynamics.timeGridStep t T N_t) f (Dynamics.timeGridNode t T N_t k)
        (tsaTrajectory t T N_t f x u k) (u k) := by rfl

/-- Base-`M` parent node index `i_k = ⌊i_{k+1} / M⌋` on the `0`-indexed TSA tree (`KS_JSC.tex`
line 407, where `\floor*{\cdot}` denotes the integer floor function). -/
def tsaParentIndex (M idx : ℕ) : ℕ := idx / M

/-- Definitional expansion of `tsaParentIndex`. -/
theorem tsaParentIndex_def (M idx : ℕ) : tsaParentIndex M idx = idx / M := by rfl

@[simp, grind =]
theorem tsaParentIndex_apply (M idx : ℕ) : tsaParentIndex M idx = idx / M := by rfl

/-- Base-`M` control digit `j_k = i_{k+1} mod M` on the `0`-indexed TSA tree (`KS_JSC.tex`
line 407). -/
def tsaControlDigit (M idx : ℕ) : ℕ := idx % M

/-- Definitional expansion of `tsaControlDigit`. -/
theorem tsaControlDigit_def (M idx : ℕ) : tsaControlDigit M idx = idx % M := by rfl

@[simp, grind =]
theorem tsaControlDigit_apply (M idx : ℕ) : tsaControlDigit M idx = idx % M := by rfl

/-- Ancestor index `i_k` at level `k ≤ n` along the branch ending at `idx` at level `n`, obtained
by `n - k` applications of `⌊· / M⌋` (`KS_JSC.tex` lines 406–407). -/
def tsaBranchNodeIndex (M n idx k : ℕ) : ℕ := idx / M ^ (n - k)

/-- Definitional expansion of `tsaBranchNodeIndex`. -/
theorem tsaBranchNodeIndex_def (M n idx k : ℕ) :
    tsaBranchNodeIndex M n idx k = idx / M ^ (n - k) := by rfl

@[simp, grind =]
theorem tsaBranchNodeIndex_apply (M n idx k : ℕ) :
    tsaBranchNodeIndex M n idx k = idx / M ^ (n - k) := by rfl

/-- Control digit `j_k ∈ Fin M` applied from level `k` to `k + 1` along the branch ending at
`idx` at level `n` (`KS_JSC.tex` lines 406–407). -/
def tsaBranchControlFin {M : ℕ} [NeZero M] (n idx k : ℕ) : Fin M :=
  ⟨tsaControlDigit M (tsaBranchNodeIndex M n idx (k + 1)),
    by rw [tsaControlDigit_def]; exact Nat.mod_lt _ (NeZero.pos M)⟩

/-- Underlying natural-number digit of `tsaBranchControlFin`. -/
@[simp, grind =]
theorem val_tsaBranchControlFin {M : ℕ} [NeZero M] (n idx k : ℕ) :
    (tsaBranchControlFin (M := M) n idx k : ℕ) =
      tsaControlDigit M (tsaBranchNodeIndex M n idx (k + 1)) := by rfl

/-- The `n`-th time level `\mathcal{T}^n` of a discrete tree generated by a one-step map
`step : ℕ → E → U_sp → E` and finite control set `U_fin` (`KS_JSC.tex` line 402). -/
def treeLevel {E U_sp : Type*} [DecidableEq E] (step : ℕ → E → U_sp → E) (x : E)
    (U_fin : Finset U_sp) : ℕ → Finset E
  | 0 => {x}
  | n + 1 => (treeLevel step x U_fin n).biUnion fun z ↦ U_fin.image fun u ↦ step n z u

@[simp, grind =]
theorem treeLevel_zero {E U_sp : Type*} [DecidableEq E] (step : ℕ → E → U_sp → E) (x : E)
    (U_fin : Finset U_sp) :
    treeLevel step x U_fin 0 = {x} := by rfl

@[simp, grind =]
theorem treeLevel_succ {E U_sp : Type*} [DecidableEq E] (step : ℕ → E → U_sp → E) (x : E)
    (U_fin : Finset U_sp) (n : ℕ) :
    treeLevel step x U_fin (n + 1) =
      (treeLevel step x U_fin n).biUnion fun z ↦ U_fin.image fun u ↦ step n z u := by rfl

/-- The full discrete tree `\mathcal{T} = ⋃_{n=0}^{N_t} \mathcal{T}^n` (`KS_JSC.tex` line 404). -/
def fullTree {E U_sp : Type*} [DecidableEq E] (step : ℕ → E → U_sp → E) (x : E)
    (U_fin : Finset U_sp) (N_t : ℕ) : Finset E :=
  (Finset.range (N_t + 1)).biUnion (treeLevel step x U_fin)

/-- Definitional expansion of `fullTree`. -/
theorem fullTree_def {E U_sp : Type*} [DecidableEq E] (step : ℕ → E → U_sp → E) (x : E)
    (U_fin : Finset U_sp) (N_t : ℕ) :
    fullTree step x U_fin N_t = (Finset.range (N_t + 1)).biUnion (treeLevel step x U_fin) := by
  rfl

/-- Backward dynamic programming value function `V^n(z)` on a discrete one-step scheme `step` with
finite control set `U_fin` (`\eqref{SL}`, `\eqref{HJBt2}`, `\eqref{HJB-2S}`; `KS_JSC.tex` lines
380–386, 426–433, 676–683). -/
noncomputable def discreteHJB {E U_sp : Type*} (t T : ℝ) (N_t : ℕ) (step : ℕ → E → U_sp → E)
    (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp) (hU : U_fin.Nonempty) :
    ℕ → E → ℝ
  | n, z =>
      if _h : n < N_t then
        let dt := Dynamics.timeGridStep t T N_t
        let t_n := Dynamics.timeGridNode t T N_t n
        U_fin.inf' hU fun u ↦
          discreteHJB t T N_t step L g U_fin hU (n + 1) (step n z u) + dt * L z u t_n
      else
        g z
termination_by n _ => N_t - n

/-- Terminal condition `V^{N_t}(z) = g(z)` of `discreteHJB` (and for `n ≥ N_t`). -/
@[simp, grind =]
theorem discreteHJB_of_ge {E U_sp : Type*} (t T : ℝ) (N_t : ℕ) (step : ℕ → E → U_sp → E)
    (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp) (hU : U_fin.Nonempty)
    {n : ℕ} (hn : N_t ≤ n) (z : E) :
    discreteHJB t T N_t step L g U_fin hU n z = g z := by
  rw [discreteHJB]
  simp [not_lt_of_ge hn]

/-- Bellman backward step of `discreteHJB` for `n < N_t`. -/
theorem discreteHJB_of_lt {E U_sp : Type*} (t T : ℝ) (N_t : ℕ) (step : ℕ → E → U_sp → E)
    (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp) (hU : U_fin.Nonempty)
    {n : ℕ} (hn : n < N_t) (z : E) :
    discreteHJB t T N_t step L g U_fin hU n z =
      U_fin.inf' hU fun u ↦
        discreteHJB t T N_t step L g U_fin hU (n + 1) (step n z u) +
          Dynamics.timeGridStep t T N_t * L z u (Dynamics.timeGridNode t T N_t n) := by
  rw [discreteHJB]
  simp [hn]

/-- Discrete Bolza cost along a rollout of `step` from level `n` to `N_t` under control sequence
`u : ℕ → U_sp`. -/
noncomputable def discreteRolloutCost {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (n : ℕ) (z : E)
    (u : ℕ → U_sp) : ℝ :=
  let traj := Dynamics.stateRollout (fun k ↦ step (n + k)) z (fun k ↦ u (n + k))
  let dt := Dynamics.timeGridStep t T N_t
  (∑ k ∈ Finset.range (N_t - n),
      dt * L (traj k) (u (n + k)) (Dynamics.timeGridNode t T N_t (n + k))) +
    g (traj (N_t - n))

/-- Definitional expansion of `discreteRolloutCost`. -/
theorem discreteRolloutCost_def {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (n : ℕ) (z : E)
    (u : ℕ → U_sp) :
    discreteRolloutCost t T N_t step L g n z u =
      (∑ k ∈ Finset.range (N_t - n),
        Dynamics.timeGridStep t T N_t *
          L (Dynamics.stateRollout (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) k) (u (n + k))
            (Dynamics.timeGridNode t T N_t (n + k))) +
        g (Dynamics.stateRollout (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) (N_t - n)) := by
  rfl

end DiscreteTSA

/-! ### 3. Vector POD-DEIM and Multilinear HO-POD-DEIM Operators (Sections 3.2, 3.3, 4.3) -/

section MultilinearMOR

/-- Semilinear vector right-hand side `L_mat *ᵥ y + f_nl y u s` (`\eqref{eq2}`, `KS_JSC.tex`
line 487). -/
def semilinearRHS {ι U_sp : Type*} [Fintype ι] (L_mat : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (y : ι → ℝ) (u : U_sp) (s : ℝ) : ι → ℝ :=
  L_mat *ᵥ y + f_nl y u s

/-- Definitional expansion of `semilinearRHS`. -/
theorem semilinearRHS_def {ι U_sp : Type*} [Fintype ι] (L_mat : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (y : ι → ℝ) (u : U_sp) (s : ℝ) :
    semilinearRHS L_mat f_nl y u s = L_mat *ᵥ y + f_nl y u s := by rfl

@[simp, grind =]
theorem semilinearRHS_apply {ι U_sp : Type*} [Fintype ι] (L_mat : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (y : ι → ℝ) (u : U_sp) (s : ℝ) (i : ι) :
    semilinearRHS L_mat f_nl y u s i = (L_mat *ᵥ y) i + f_nl y u s i := by rfl

/-- Standard POD reduced right-hand side `(V_kᵀ L V_k) ŷ + V_kᵀ f(V_k ŷ, u, s)`
(`\eqref{eq2reduced}`, `KS_JSC.tex` line 506). -/
def podReducedRHS {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] (V_k : Matrix ι κ ℝ)
    (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (yhat : κ → ℝ) (u : U_sp)
    (s : ℝ) : κ → ℝ :=
  (V_kᵀ * L_mat * V_k) *ᵥ yhat + V_kᵀ *ᵥ f_nl (V_k *ᵥ yhat) u s

/-- Definitional expansion of `podReducedRHS`. -/
theorem podReducedRHS_def {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] (V_k : Matrix ι κ ℝ)
    (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (yhat : κ → ℝ) (u : U_sp)
    (s : ℝ) :
    podReducedRHS V_k L_mat f_nl yhat u s =
      (V_kᵀ * L_mat * V_k) *ᵥ yhat + V_kᵀ *ᵥ f_nl (V_k *ᵥ yhat) u s := by rfl

/-- Standard DEIM oblique-interpolated nonlinear term
`\widetilde{f}(ŷ, u, s) = Φ_p (Pᵀ Φ_p)⁻¹ Pᵀ f(V_k ŷ, u, s)` (`KS_JSC.tex` line 518). -/
noncomputable def deimApproxNonlinear {ι κ ρ U_sp : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype ρ] [DecidableEq ρ] (Φ_p : Matrix ι ρ ℝ) (p : ρ → ι)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (V_k : Matrix ι κ ℝ) (yhat : κ → ℝ) (u : U_sp)
    (s : ℝ) : ι → ℝ :=
  Matrix.deimProj Φ_p (Matrix.deimSelectionMatrix p) *ᵥ f_nl (V_k *ᵥ yhat) u s

/-- Definitional expansion of `deimApproxNonlinear`. -/
theorem deimApproxNonlinear_def {ι κ ρ U_sp : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype ρ] [DecidableEq ρ] (Φ_p : Matrix ι ρ ℝ) (p : ρ → ι)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (V_k : Matrix ι κ ℝ) (yhat : κ → ℝ) (u : U_sp)
    (s : ℝ) :
    deimApproxNonlinear Φ_p p f_nl V_k yhat u s =
      Matrix.deimProj Φ_p (Matrix.deimSelectionMatrix p) *ᵥ f_nl (V_k *ᵥ yhat) u s := by rfl

/-- Order-`d` finite tensor multi-index `(m : Fin d) → Fin (n m)` (`KS_JSC.tex` line 551). -/
abbrev TensorIdx (d : ℕ) (n : Fin d → ℕ) : Type := (m : Fin d) → Fin (n m)

/-- Kronecker-sum matrix `∑_{m=1}^d I ⊗ ⋯ ⊗ A_m ⊗ ⋯ ⊗ I` on `TensorIdx d n` representing a
separable differential operator (`{\bm L}` and `{\bm D}`, `KS_JSC.tex` lines 543, 548). -/
def kroneckerModeSumMatrix {d : ℕ} {n : Fin d → ℕ}
    (A : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) :
    Matrix (TensorIdx d n) (TensorIdx d n) ℝ :=
  Matrix.sepKronOp (fun m m' ↦ Matrix.singleModeEndo (Θ := fun j ↦ Fin (n j)) m (A m) m')

/-- Definitional expansion of `kroneckerModeSumMatrix`. -/
theorem kroneckerModeSumMatrix_def {d : ℕ} {n : Fin d → ℕ}
    (A : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) :
    kroneckerModeSumMatrix A =
      Matrix.sepKronOp (fun m m' ↦ Matrix.singleModeEndo (Θ := fun j ↦ Fin (n j)) m (A m) m') := by
  rfl

/-- Multilinear mode-sum operator `\mathcal{A}(\mathcal{Y}) = ∑_{m=1}^d \mathcal{Y} ×_m A_m`
(`\eqref{A3}`, `KS_JSC.tex` line 553). -/
def arrayModeSumOp {d : ℕ} {n : Fin d → ℕ}
    (A : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (Y : TensorIdx d n → ℝ) :
    TensorIdx d n → ℝ :=
  ∑ m : Fin d, Matrix.modeEndo m (A m) Y

/-- Definitional expansion of `arrayModeSumOp`. -/
theorem arrayModeSumOp_def {d : ℕ} {n : Fin d → ℕ}
    (A : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (Y : TensorIdx d n → ℝ) :
    arrayModeSumOp A Y = ∑ m : Fin d, Matrix.modeEndo m (A m) Y := by rfl

/-- HO-POD multilinear lift `\widetilde{\mathcal{Y}} = \widehat{\mathcal{Y}} \bigtimes_{m=1}^d V_m`
from reduced tensor shape `k` to full tensor shape `n` (`KS_JSC.tex` line 569). -/
def hoPodLift {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (Yhat : TensorIdx d k → ℝ) :
    TensorIdx d n → ℝ :=
  Matrix.multilinearContract V Yhat

/-- Definitional expansion of `hoPodLift`. -/
theorem hoPodLift_def {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (Yhat : TensorIdx d k → ℝ) :
    hoPodLift V Yhat = Matrix.multilinearContract V Yhat := by rfl

/-- HO-POD multilinear projection `\mathcal{X} \bigtimes_{m=1}^d V_mᵀ` from full tensor shape `n`
to reduced tensor shape `k` (`\eqref{arraysmallsystem}`, `KS_JSC.tex` line 575). -/
def hoPodProject {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (X : TensorIdx d n → ℝ) :
    TensorIdx d k → ℝ :=
  Matrix.multilinearContract (fun m ↦ (V m)ᵀ) X

/-- Definitional expansion of `hoPodProject`. -/
theorem hoPodProject_def {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (X : TensorIdx d n → ℝ) :
    hoPodProject V X = Matrix.multilinearContract (fun m ↦ (V m)ᵀ) X := by rfl

/-- Modewise Galerkin-compressed matrix `\widehat{A}_m = V_mᵀ A_m V_m` (`\eqref{ABC}`,
`KS_JSC.tex` line 586). -/
def hoPodReducedModeMatrix {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (m : Fin d) :
    Matrix (Fin (k m)) (Fin (k m)) ℝ :=
  (V m)ᵀ * A m * V m

/-- Definitional expansion of `hoPodReducedModeMatrix`. -/
theorem hoPodReducedModeMatrix_def {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (m : Fin d) :
    hoPodReducedModeMatrix V A m = (V m)ᵀ * A m * V m := by rfl

@[simp, grind =]
theorem hoPodReducedModeMatrix_apply {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (m : Fin d) :
    hoPodReducedModeMatrix V A m = (V m)ᵀ * A m * V m := by rfl

/-- Exact HO-POD projected nonlinear operator
`\widehat{\mathcal{F}} = \mathcal{F}(\mathcal{D}(\widetilde{\mathcal{Y}}), \widetilde{\mathcal{Y}},
u, s) \bigtimes_{m=1}^d V_mᵀ` (`\eqref{fbottle}`, `KS_JSC.tex` line 581). -/
def hoPodNonlinear {d : ℕ} {n k : Fin d → ℕ} {U_sp : Type*}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (Yhat : TensorIdx d k → ℝ) (u : U_sp) (s : ℝ) : TensorIdx d k → ℝ :=
  hoPodProject V (F_arr (arrayModeSumOp B (hoPodLift V Yhat)) (hoPodLift V Yhat) u s)

/-- Definitional expansion of `hoPodNonlinear`. -/
theorem hoPodNonlinear_def {d : ℕ} {n k : Fin d → ℕ} {U_sp : Type*}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (Yhat : TensorIdx d k → ℝ) (u : U_sp) (s : ℝ) :
    hoPodNonlinear V B F_arr Yhat u s =
      hoPodProject V (F_arr (arrayModeSumOp B (hoPodLift V Yhat)) (hoPodLift V Yhat) u s) := by
  rfl

/-- Modewise HO-DEIM oblique projection factor `F_m = V_mᵀ Φ_m (P_mᵀ Φ_m)⁻¹ P_mᵀ`
(`KS_JSC.tex` line 627). -/
noncomputable def hoDeimModeFactor {d : ℕ} {n k r : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) (m : Fin d) :
    Matrix (Fin (k m)) (Fin (n m)) ℝ :=
  (V m)ᵀ * Φ m * ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m)⁻¹ *
    (Matrix.deimSelectionMatrix (p m))ᵀ

/-- Definitional expansion of `hoDeimModeFactor`. -/
theorem hoDeimModeFactor_def {d : ℕ} {n k r : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) (m : Fin d) :
    hoDeimModeFactor V Φ p m =
      (V m)ᵀ * Φ m * ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m)⁻¹ *
        (Matrix.deimSelectionMatrix (p m))ᵀ := by rfl

/-- HO-DEIM reduced nonlinear term `\widehat{\mathcal{F}}^{\mathrm{DEIM}}` (`\eqref{tensordeim}`,
`KS_JSC.tex` lines 619–624). -/
noncomputable def hoDeimApprox {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (Yhat : TensorIdx d k → ℝ) (u : U_sp) (s : ℝ) : TensorIdx d k → ℝ :=
  Matrix.multilinearContract (hoDeimModeFactor V Φ p)
    (F_arr (arrayModeSumOp B (hoPodLift V Yhat)) (hoPodLift V Yhat) u s)

/-- Definitional expansion of `hoDeimApprox`. -/
theorem hoDeimApprox_def {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (Yhat : TensorIdx d k → ℝ) (u : U_sp) (s : ℝ) :
    hoDeimApprox V Φ p B F_arr Yhat u s =
      Matrix.multilinearContract (hoDeimModeFactor V Φ p)
        (F_arr (arrayModeSumOp B (hoPodLift V Yhat)) (hoPodLift V Yhat) u s) := by rfl

/-- Reduced running cost `\widehat{L}(\widehat{ζ}, u, s) = L(\widehat{ζ} \bigtimes_{m=1}^d V_m, u,
s)` using the dimensionally consistent lift `hoPodLift V` (`\eqref{HJB-2S}`, `KS_JSC.tex` line
687). -/
def hoReducedRunningCost {d : ℕ} {n k : Fin d → ℕ} {U_sp : Type*}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (L : (TensorIdx d n → ℝ) → U_sp → ℝ → ℝ) (Yhat : TensorIdx d k → ℝ) (u : U_sp) (s : ℝ) : ℝ :=
  L (hoPodLift V Yhat) u s

/-- Definitional expansion of `hoReducedRunningCost`. -/
theorem hoReducedRunningCost_def {d : ℕ} {n k : Fin d → ℕ} {U_sp : Type*}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (L : (TensorIdx d n → ℝ) → U_sp → ℝ → ℝ) (Yhat : TensorIdx d k → ℝ) (u : U_sp) (s : ℝ) :
    hoReducedRunningCost V L Yhat u s = L (hoPodLift V Yhat) u s := by rfl

@[simp, grind =]
theorem hoReducedRunningCost_apply {d : ℕ} {n k : Fin d → ℕ} {U_sp : Type*}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (L : (TensorIdx d n → ℝ) → U_sp → ℝ → ℝ) (Yhat : TensorIdx d k → ℝ) (u : U_sp) (s : ℝ) :
    hoReducedRunningCost V L Yhat u s = L (hoPodLift V Yhat) u s := by rfl

/-- Reduced terminal cost `\widehat{g}(\widehat{ζ}) = g(\widehat{ζ} \bigtimes_{m=1}^d V_m)` using
the dimensionally consistent lift `hoPodLift V` (`\eqref{HJB-2S}`, `KS_JSC.tex` line 690). -/
def hoReducedFinalCost {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (g : (TensorIdx d n → ℝ) → ℝ)
    (Yhat : TensorIdx d k → ℝ) : ℝ :=
  g (hoPodLift V Yhat)

/-- Definitional expansion of `hoReducedFinalCost`. -/
theorem hoReducedFinalCost_def {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (g : (TensorIdx d n → ℝ) → ℝ)
    (Yhat : TensorIdx d k → ℝ) :
    hoReducedFinalCost V g Yhat = g (hoPodLift V Yhat) := by rfl

@[simp, grind =]
theorem hoReducedFinalCost_apply {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (g : (TensorIdx d n → ℝ) → ℝ)
    (Yhat : TensorIdx d k → ℝ) :
    hoReducedFinalCost V g Yhat = g (hoPodLift V Yhat) := by rfl

/-- Array-form semi-implicit Euler step
`(\widehat{\mathcal{I}} - Δt \widehat{\mathcal{A}}) \widehat{\mathcal{Y}}^{(j)} =
\widehat{\mathcal{Y}}^{(j-1)} + Δt \widehat{\mathcal{F}}^{\mathrm{DEIM}}`
(`\eqref{tensorlinearsystem}`, `KS_JSC.tex` lines 758–760). -/
def IsArraySemiImplicitStep {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*} (dt : ℝ)
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (u_prev : U_sp) (s_prev : ℝ) (Y_prev Y_curr : TensorIdx d k → ℝ) : Prop :=
  Y_curr - dt • arrayModeSumOp (hoPodReducedModeMatrix V A) Y_curr =
    Y_prev + dt • hoDeimApprox V Φ p B F_arr Y_prev u_prev s_prev

/-- Definitional expansion of `IsArraySemiImplicitStep`. -/
theorem isArraySemiImplicitStep_def {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*} (dt : ℝ)
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (u_prev : U_sp) (s_prev : ℝ) (Y_prev Y_curr : TensorIdx d k → ℝ) :
    IsArraySemiImplicitStep dt V A B Φ p F_arr u_prev s_prev Y_prev Y_curr =
      (Y_curr - dt • arrayModeSumOp (hoPodReducedModeMatrix V A) Y_curr =
        Y_prev + dt • hoDeimApprox V Φ p B F_arr Y_prev u_prev s_prev) := by rfl

@[simp, grind =]
theorem isArraySemiImplicitStep_iff {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*} {dt : ℝ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    {A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ}
    {Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ}
    {p : (m : Fin d) → Fin (r m) → Fin (n m)}
    {F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ)}
    {u_prev : U_sp} {s_prev : ℝ} {Y_prev Y_curr : TensorIdx d k → ℝ} :
    IsArraySemiImplicitStep dt V A B Φ p F_arr u_prev s_prev Y_prev Y_curr ↔
      Y_curr - dt • arrayModeSumOp (hoPodReducedModeMatrix V A) Y_curr =
        Y_prev + dt • hoDeimApprox V Φ p B F_arr Y_prev u_prev s_prev := by rfl

end MultilinearMOR

/-! ### 4. Vectorized Semi-Implicit Schemes, Kronecker Projectors, and Error Quantities -/

section SemiImplicitErrorDefs

/-- Kronecker-product HO-POD basis `V_Y = V_d ⊗ ⋯ ⊗ V_1` represented on `TensorIdx d n ×
TensorIdx d k` via `Matrix.modeKronOp` (`KS_JSC.tex` line 1014). -/
def hoPodKronBasis {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) :
    Matrix (TensorIdx d n) (TensorIdx d k) ℝ :=
  Matrix.modeKronOp V

/-- Definitional expansion of `hoPodKronBasis`. -/
theorem hoPodKronBasis_def {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) :
    hoPodKronBasis V = Matrix.modeKronOp V := by rfl

/-- Kronecker-product HO-DEIM basis `V_F = Φ_d ⊗ ⋯ ⊗ Φ_1` represented via `Matrix.modeKronOp`
(`KS_JSC.tex` line 1015). -/
def hoDeimKronBasis {d : ℕ} {n r : Fin d → ℕ}
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ) :
    Matrix (TensorIdx d n) (TensorIdx d r) ℝ :=
  Matrix.modeKronOp Φ

/-- Definitional expansion of `hoDeimKronBasis`. -/
theorem hoDeimKronBasis_def {d : ℕ} {n r : Fin d → ℕ}
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ) :
    hoDeimKronBasis Φ = Matrix.modeKronOp Φ := by rfl

/-- Kronecker-product DEIM selection matrix `P_d ⊗ ⋯ ⊗ P_1` represented via `Matrix.modeKronOp`
(`KS_JSC.tex` line 1018). -/
def hoDeimKronSelection {d : ℕ} {n r : Fin d → ℕ}
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) :
    Matrix (TensorIdx d n) (TensorIdx d r) ℝ :=
  Matrix.modeKronOp (fun m ↦ Matrix.deimSelectionMatrix (p m))

/-- Definitional expansion of `hoDeimKronSelection`. -/
theorem hoDeimKronSelection_def {d : ℕ} {n r : Fin d → ℕ}
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) :
    hoDeimKronSelection p = Matrix.modeKronOp (fun m ↦ Matrix.deimSelectionMatrix (p m)) := by
  rfl

/-- Kronecker-product HO-DEIM projector `\mathbb{P} = V_F (Pᵀ V_F)⁻¹ Pᵀ` (`KS_JSC.tex` line
1018). -/
noncomputable def hoDeimKronProj {d : ℕ} {n r : Fin d → ℕ}
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) :
    Matrix (TensorIdx d n) (TensorIdx d n) ℝ :=
  Matrix.deimProj (hoDeimKronBasis Φ) (hoDeimKronSelection p)

/-- Definitional expansion of `hoDeimKronProj`. -/
theorem hoDeimKronProj_def {d : ℕ} {n r : Fin d → ℕ}
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) :
    hoDeimKronProj Φ p = Matrix.deimProj (hoDeimKronBasis Φ) (hoDeimKronSelection p) := by rfl

/-- Explicit resolved one-step map `(I - Δt L)⁻¹ (z + Δt f(z, u, s))` of the full-order
semi-implicit Euler scheme `\eqref{semi_implicit_full}` (`KS_JSC.tex` line 1008). -/
noncomputable def semiImplicitFullStep {ι U_sp : Type*} [Fintype ι] [DecidableEq ι] (dt : ℝ)
    (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (s : ℝ) (z : ι → ℝ)
    (u : U_sp) : ι → ℝ :=
  (1 - dt • L_mat)⁻¹ *ᵥ (z + dt • f_nl z u s)

/-- Definitional expansion of `semiImplicitFullStep`. -/
theorem semiImplicitFullStep_def {ι U_sp : Type*} [Fintype ι] [DecidableEq ι] (dt : ℝ)
    (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (s : ℝ) (z : ι → ℝ)
    (u : U_sp) :
    semiImplicitFullStep dt L_mat f_nl s z u =
      (1 - dt • L_mat)⁻¹ *ᵥ (z + dt • f_nl z u s) := by rfl

/-- Explicit resolved one-step map `(I - Δt V_Yᵀ L V_Y)⁻¹ (ẑ + Δt V_Yᵀ \mathbb{P} f(V_Y ẑ, u, s))`
of the reduced-order semi-implicit Euler scheme `\eqref{semi_implicit_red}` (`KS_JSC.tex` line
1022). -/
noncomputable def semiImplicitRedStep {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (s : ℝ) (zhat : κ → ℝ) (u : U_sp) : κ → ℝ :=
  (1 - dt • (V_Yᵀ * L_mat * V_Y))⁻¹ *ᵥ
    (zhat + dt • ((V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ zhat) u s))

/-- Definitional expansion of `semiImplicitRedStep`. -/
theorem semiImplicitRedStep_def {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (s : ℝ) (zhat : κ → ℝ) (u : U_sp) :
    semiImplicitRedStep dt L_mat V_Y P_deim f_nl s zhat u =
      (1 - dt • (V_Yᵀ * L_mat * V_Y))⁻¹ *ᵥ
        (zhat + dt • ((V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ zhat) u s)) := by rfl

/-- Full-order semi-implicit Euler discretization `\frac{y^j - y^{j-1}}{Δt} = L y^j +
f(y^{j-1}, u^{j-1}, t^{j-1})` for `j = 1, …, N_t` (`\eqref{semi_implicit_full}`, `KS_JSC.tex`
lines 1007–1010). -/
def IsSemiImplicitFullSeq {ι U_sp : Type*} [Fintype ι] (dt : ℝ) (L_mat : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ)
    (y : ℕ → ι → ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 1 N_t,
    y j - y (j - 1) = dt • (L_mat *ᵥ y j + f_nl (y (j - 1)) (u (j - 1)) (t_grid (j - 1)))

/-- Definitional expansion of `IsSemiImplicitFullSeq`. -/
theorem isSemiImplicitFullSeq_def {ι U_sp : Type*} [Fintype ι] (dt : ℝ) (L_mat : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ)
    (y : ℕ → ι → ℝ) :
    IsSemiImplicitFullSeq dt L_mat f_nl u t_grid N_t y =
      (∀ j ∈ Finset.Icc 1 N_t,
        y j - y (j - 1) =
          dt • (L_mat *ᵥ y j + f_nl (y (j - 1)) (u (j - 1)) (t_grid (j - 1)))) := by rfl

@[simp, grind =]
theorem isSemiImplicitFullSeq_iff {ι U_sp : Type*} [Fintype ι] {dt : ℝ} {L_mat : Matrix ι ι ℝ}
    {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)} {u : ℕ → U_sp} {t_grid : ℕ → ℝ} {N_t : ℕ}
    {y : ℕ → ι → ℝ} :
    IsSemiImplicitFullSeq dt L_mat f_nl u t_grid N_t y ↔
      ∀ j ∈ Finset.Icc 1 N_t,
        y j - y (j - 1) =
          dt • (L_mat *ᵥ y j + f_nl (y (j - 1)) (u (j - 1)) (t_grid (j - 1))) := by rfl

/-- Reduced-order semi-implicit Euler discretization `\frac{ŷ^j - ŷ^{j-1}}{Δt} = V_Yᵀ L V_Y ŷ^j +
V_Yᵀ \mathbb{P} f(V_Y ŷ^{j-1}, u^{j-1}, t^{j-1})` (`\eqref{semi_implicit_red}`, `KS_JSC.tex`
lines 1021–1024). -/
def IsSemiImplicitRedSeq {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] (dt : ℝ)
    (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ)
    (yhat : ℕ → κ → ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 1 N_t,
    yhat j - yhat (j - 1) =
      dt • ((V_Yᵀ * L_mat * V_Y) *ᵥ yhat j +
        (V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ yhat (j - 1)) (u (j - 1)) (t_grid (j - 1)))

/-- Definitional expansion of `IsSemiImplicitRedSeq`. -/
theorem isSemiImplicitRedSeq_def {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] (dt : ℝ)
    (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ)
    (yhat : ℕ → κ → ℝ) :
    IsSemiImplicitRedSeq dt L_mat V_Y P_deim f_nl u t_grid N_t yhat =
      (∀ j ∈ Finset.Icc 1 N_t,
        yhat j - yhat (j - 1) =
          dt • ((V_Yᵀ * L_mat * V_Y) *ᵥ yhat j +
            (V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ yhat (j - 1)) (u (j - 1)) (t_grid (j - 1)))) := by
  rfl

@[simp, grind =]
theorem isSemiImplicitRedSeq_iff {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] {dt : ℝ}
    {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ} {P_deim : Matrix ι ι ℝ}
    {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)} {u : ℕ → U_sp} {t_grid : ℕ → ℝ} {N_t : ℕ}
    {yhat : ℕ → κ → ℝ} :
    IsSemiImplicitRedSeq dt L_mat V_Y P_deim f_nl u t_grid N_t yhat ↔
      ∀ j ∈ Finset.Icc 1 N_t,
        yhat j - yhat (j - 1) =
          dt • ((V_Yᵀ * L_mat * V_Y) *ᵥ yhat j +
            (V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ yhat (j - 1)) (u (j - 1)) (t_grid (j - 1))) := by
  rfl

/-- Complex Euclidean Rayleigh logarithmic norm `μ(A) = sup_{x ∈ ℂ^ι \ {0}} Re⟨Ax, x⟩ / ‖x‖²`
(`\eqref{log_norm}`, `KS_JSC.tex` line 1031). -/
noncomputable def complexRayleighLogNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  sSup {q : ℝ | ∃ x : EuclideanSpace ℂ ι, x ≠ 0 ∧
    q = Complex.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) A x, x⟫_ℂ / ‖x‖ ^ 2}

/-- Definitional expansion of `complexRayleighLogNorm`. -/
theorem complexRayleighLogNorm_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    complexRayleighLogNorm A =
      sSup {q : ℝ | ∃ x : EuclideanSpace ℂ ι, x ≠ 0 ∧
        q = Complex.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) A x, x⟫_ℂ / ‖x‖ ^ 2} := by rfl

/-- Squared POD state projection error `\mathcal{E}_y = ∑_{j=0}^{N_t} ‖y^j - V_Y V_Yᵀ y^j‖₂²`
(`KS_JSC.tex` line 1046). -/
noncomputable def podProjErrorSq {ι κ : Type*} [Fintype ι] [Fintype κ] (V_Y : Matrix ι κ ℝ)
    (N_t : ℕ) (y : ℕ → ι → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N_t + 1), ‖WithLp.toLp 2 (y j - (V_Y * V_Yᵀ) *ᵥ y j)‖ ^ 2

/-- Definitional expansion of `podProjErrorSq`. -/
theorem podProjErrorSq_def {ι κ : Type*} [Fintype ι] [Fintype κ] (V_Y : Matrix ι κ ℝ)
    (N_t : ℕ) (y : ℕ → ι → ℝ) :
    podProjErrorSq V_Y N_t y =
      ∑ j ∈ Finset.range (N_t + 1), ‖WithLp.toLp 2 (y j - (V_Y * V_Yᵀ) *ᵥ y j)‖ ^ 2 := by rfl

/-- Squared DEIM nonlinear-snapshot projection error `\mathcal{E}_f = ∑_{j=0}^{N_t-1}
‖f(y^j, u^j, t^j) - V_F V_Fᵀ f(y^j, u^j, t^j)‖₂²` (`KS_JSC.tex` line 1047, with `(u^j, t^j)`
ordered consistently with `\eqref{semi_implicit_full}`). -/
noncomputable def deimBasisErrorSq {ι ρ U_sp : Type*} [Fintype ι] [Fintype ρ] (V_F : Matrix ι ρ ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ)
    (y : ℕ → ι → ℝ) : ℝ :=
  ∑ j ∈ Finset.range N_t,
    ‖WithLp.toLp 2 (f_nl (y j) (u j) (t_grid j) -
      (V_F * V_Fᵀ) *ᵥ f_nl (y j) (u j) (t_grid j))‖ ^ 2

/-- Definitional expansion of `deimBasisErrorSq`. -/
theorem deimBasisErrorSq_def {ι ρ U_sp : Type*} [Fintype ι] [Fintype ρ] (V_F : Matrix ι ρ ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ)
    (y : ℕ → ι → ℝ) :
    deimBasisErrorSq V_F f_nl u t_grid N_t y =
      ∑ j ∈ Finset.range N_t,
        ‖WithLp.toLp 2 (f_nl (y j) (u j) (t_grid j) -
          (V_F * V_Fᵀ) *ᵥ f_nl (y j) (u j) (t_grid j))‖ ^ 2 := by rfl

end SemiImplicitErrorDefs

end Papers.arxiv_2305_08803
