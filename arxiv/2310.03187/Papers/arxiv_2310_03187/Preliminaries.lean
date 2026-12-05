module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Tang, "Synthesis of Data-Driven
   Nonlinear State Observers using Lipschitz-Bounded Neural Networks", arXiv:2310.03187 (v1),
   https://arxiv.org/abs/2310.03187v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
public import PaperLib.NumericalAnalysis.NeuralNetwork.LipschitzSandwich
public import PaperLib.Optimization.Control.KKLObserver
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Optimization.Control.Controllability.Gramian

/-!
# Preliminaries: KKL Observers, Backward Distinguishability, and Lipschitz-Bounded Neural Networks

This module formalizes Section 2 ("Preliminaries") of Wentao Tang, *"Synthesis of Data-Driven
Nonlinear State Observers using Lipschitz-Bounded Neural Networks"* (`arXiv:2310.03187v1`), under
standard Lean axioms:

1. **Nonlinear Autonomous Systems**: `AutonomousSystem n m`, the single-output specialization
   `ScalarAutonomousSystem n := AutonomousSystem n 1`, and global trajectories
   `AutonomousSystem.IsTrajectory`.
2. **KKL Observer and Defining PDE**: `KKLObserverSystem n m nz` bundling Hurwitz-stable `stateMat`,
   controllable `(stateMat, inputMat)`, and dimension condition `2 * n + 1 ≤ nz`; continuous-time
   LTI $H_2$ norm (`KKLObserverSystem.h2NormSq`, `KKLObserverSystem.h2Norm`); the KKL immersion PDE
   `KKLObserverSystem.SolvesPDE`; observer trajectories `KKLObserverSystem.IsObserverTrajectory`;
   chain-rule differentiation along plant trajectories
   (`KKLObserverSystem.hasDerivAt_immersion_along_trajectory`); exponential and asymptotic decay of
   immersion error (`KKLObserverSystem.exists_l2_opNorm_immersionError_le`,
   `KKLObserverSystem.tendsto_immersionError_zero`); and asymptotic state estimation for any
   Lipschitz left-inverse (`KKLObserverSystem.tendsto_stateEstimate_zero`).
3. **Backward Distinguishability and KKL Immersion Existence**: the $\varepsilon$-thickened set
   `thickenedSet`, the literal infimum expression `paperLiteralInfTime` alongside the backward
   escape time `backwardEscapeTime`, backward distinguishability `IsBackwardDistinguishable`, and
   constructive/algebraic KKL immersion existence theorems (`exists_kklImmersion_of_spectralGap`
   via improper Bochner integrals and `exists_linear_kklImmersion_of_disjointSpectrum` via the
   Sylvester–Rosenblum theorem).
4. **Wang–Manchester Lipschitz-Bounded Neural Observer**: `SandwichLayer`, `NeuralObserverNet`,
   ReLU forward evaluation `evalNeuralObserver`, global `net.lipBound`-Lipschitz continuity
   `lipschitzWith_evalNeuralObserver`, finite-time state-estimation bound
   `norm_neuralObserverEstimate_sub_le`, and asymptotic observation error bound
   `tendsto_neuralObserver_error_limsup_le`.
5. **Non-Vacuity Witnesses**: concrete `(n = 2, m = 1, nz = 5)` harmonic-oscillator KKL observer
   and Wang–Manchester neural observer witnesses, plus a separation witness between
   `paperLiteralInfTime` and `backwardEscapeTime`.

## Main declarations

- `AutonomousSystem`, `ScalarAutonomousSystem`, `AutonomousSystem.IsTrajectory`,
  `AutonomousSystem.isTrajectory_def`, `AutonomousSystem.isTrajectory_iff`,
  `AutonomousSystem.IsTrajectory.mem_domain`, `AutonomousSystem.IsTrajectory.hasDerivAt`.
- `KKLObserverSystem`, `KKLObserverSystem.h2NormSq`, `KKLObserverSystem.h2Norm`,
  `KKLObserverSystem.h2NormSq_nonneg`, `KKLObserverSystem.sq_h2Norm`,
  `KKLObserverSystem.SolvesPDE`, `KKLObserverSystem.IsObserverTrajectory`,
  `KKLObserverSystem.hasDerivAt_immersion_along_trajectory`,
  `KKLObserverSystem.exists_l2_opNorm_immersionError_le`,
  `KKLObserverSystem.tendsto_immersionError_zero`,
  `KKLObserverSystem.tendsto_stateEstimate_zero`.
- `thickenedSet`, `mem_thickenedSet_iff`, `subset_thickenedSet`, `isOpen_thickenedSet`,
  `isBounded_thickenedSet`, `paperLiteralInfTime`, `backwardEscapeTime`,
  `paperLiteralInfTime_le_backwardEscapeTime`, `IsBackwardDistinguishable`,
  `isBackwardDistinguishable_def`, `isBackwardDistinguishable_iff`,
  `IsBackwardDistinguishable.mono`, `IsBackwardDistinguishable.exists_mem_thickened_and_ne`,
  `exists_kklImmersion_of_spectralGap`, `exists_linear_kklImmersion_of_disjointSpectrum`.
- `SandwichLayer`, `NeuralObserverNet`, `evalNeuralObserver`, `evalNeuralObserver_def`,
  `evalNeuralObserver_eq`, `lipschitzWith_evalNeuralObserver`,
  `norm_neuralObserverEstimate_sub_le`, `tendsto_neuralObserver_error_limsup_le`.

## Source correspondence

From `LipschitzNeuralObserver_20230911.tex`, Section 2
("Preliminaries", lines 76–163):

- Eq. (1) (lines 79–81): `AutonomousSystem`, `ScalarAutonomousSystem`,
  `AutonomousSystem.IsTrajectory`.
- Eqs. (2)–(3) (lines 86–93): `KKLObserverSystem`, `KKLObserverSystem.h2NormSq`,
  `KKLObserverSystem.h2Norm`, `KKLObserverSystem.SolvesPDE`,
  `KKLObserverSystem.IsObserverTrajectory`,
  `KKLObserverSystem.hasDerivAt_immersion_along_trajectory`,
  `KKLObserverSystem.exists_l2_opNorm_immersionError_le`,
  `KKLObserverSystem.tendsto_immersionError_zero`,
  `KKLObserverSystem.tendsto_stateEstimate_zero`.
- Definition 1 & Fact 1 (lines 95–101): `thickenedSet`, `paperLiteralInfTime`,
  `backwardEscapeTime`, `IsBackwardDistinguishable`, `exists_kklImmersion_of_spectralGap`,
  `exists_linear_kklImmersion_of_disjointSpectrum`.
- Definitions 2–3, Eqs. (4)–(6) (lines 132–162): `SandwichLayer`, `NeuralObserverNet`,
  `evalNeuralObserver`, `lipschitzWith_evalNeuralObserver`,
  `norm_neuralObserverEstimate_sub_le`, `tendsto_neuralObserver_error_limsup_le`.

## Formalization Notes

In `arXiv:2310.03187v1`, Section 2.1 (Definition 1 & Fact 1, lines 95–101):
1. Definition 1 writes $\varsigma_{\mathcal{O}}(\xi) = \inf \{ t \mid \Phi_t(\xi) \in
   \mathcal{O} \}$ without restricting to backward-invariant intervals $[t, 0]$, and combines
   the two trajectories' escape times with $\wedge$ ($\min$) instead of $\max$
   (`backwardEscapeTime` and `IsBackwardDistinguishable` formalize the backward-invariant escape
   time and $\max$ bound; see `exists_paperLiteralInfTime_lt_backwardEscapeTime`).
2. Fact 1 permits $\mathcal{O} \subseteq \bar{\mathcal{X}}$ and omits boundedness of $\mathcal{X}$;
   see `README.md#formalization-notes` and `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2310_03187

/-! ### 1. Nonlinear Autonomous Systems -/

section AutonomousSystems

/-- A continuous-time nonlinear autonomous dynamical system
`\dot{x}(t) = f(x(t))`, `y(t) = h(x(t))` on a state domain `𝒳 ⊆ ℝ^n` with output in `ℝ^m`. -/
@[ext]
structure AutonomousSystem (n m : ℕ) where
  /-- State-space domain `𝒳 ⊆ ℝ^n`. -/
  domain : Set (EuclideanSpace ℝ (Fin n))
  /-- Plant drift vector field `f : ℝ^n → ℝ^n`. -/
  drift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Plant output map `h : ℝ^n → ℝ^m`. -/
  output : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)

/-- Single-output (`m = 1`) specialization of `AutonomousSystem`. -/
abbrev ScalarAutonomousSystem (n : ℕ) := AutonomousSystem n 1

namespace AutonomousSystem

/-- A global trajectory `x : ℝ → EuclideanSpace ℝ (Fin n)` of `sys` remains in `sys.domain`
and satisfies `HasDerivAt x (sys.drift (x t)) t` for all `t : ℝ`. -/
def IsTrajectory {n m : ℕ} (sys : AutonomousSystem n m)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℝ, x t ∈ sys.domain ∧ HasDerivAt x (sys.drift (x t)) t

/-- Definitional unfolding of `AutonomousSystem.IsTrajectory`. -/
theorem isTrajectory_def {n m : ℕ} (sys : AutonomousSystem n m)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    sys.IsTrajectory x =
      (∀ t : ℝ, x t ∈ sys.domain ∧ HasDerivAt x (sys.drift (x t)) t) := rfl

/-- Characterization of `AutonomousSystem.IsTrajectory`. -/
@[simp, grind =]
theorem isTrajectory_iff {n m : ℕ} (sys : AutonomousSystem n m)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    sys.IsTrajectory x ↔
      ∀ t : ℝ, x t ∈ sys.domain ∧ HasDerivAt x (sys.drift (x t)) t := Iff.rfl

/-- Every point along a trajectory of `sys` lies in `sys.domain`. -/
theorem IsTrajectory.mem_domain {n m : ℕ} {sys : AutonomousSystem n m}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : sys.IsTrajectory x) (t : ℝ) :
    x t ∈ sys.domain :=
  (hx t).1

/-- Every trajectory of `sys` satisfies the ODE `HasDerivAt x (sys.drift (x t)) t`. -/
theorem IsTrajectory.hasDerivAt {n m : ℕ} {sys : AutonomousSystem n m}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : sys.IsTrajectory x) (t : ℝ) :
    HasDerivAt x (sys.drift (x t)) t :=
  (hx t).2

end AutonomousSystem

end AutonomousSystems

/-! ### 2. KKL Observer and Defining PDE -/

section KKLObserver

/-- Parameters `(A, B)` of a real continuous-time Kazantzis–Kravaris/Luenberger (KKL) observer
`\dot{z}(t) = A z(t) + B y(t)` of dimension `nz` for an `n`-state, `m`-output plant, with `A`
Hurwitz stable, `(A, B)` controllable, and `2 * n + 1 ≤ nz`. -/
@[ext]
structure KKLObserverSystem (n m nz : ℕ) where
  /-- Observer state matrix `A ∈ ℝ^{nz × nz}`. -/
  stateMat : Matrix (Fin nz) (Fin nz) ℝ
  /-- Observer input matrix `B ∈ ℝ^{nz × m}`. -/
  inputMat : Matrix (Fin nz) (Fin m) ℝ
  /-- Hurwitz stability requirement on `A`. -/
  hurwitz : stateMat.IsHurwitzStable
  /-- Kalman controllability requirement on `(A, B)`. -/
  controllable : stateMat.IsControllable inputMat
  /-- Real embedding dimension requirement `2 * n + 1 ≤ nz`. -/
  dim_ge : 2 * n + 1 ≤ nz

namespace KKLObserverSystem

/-- Squared continuous-time LTI $H_2$ norm of `obs`, defined as the trace of the infinite
controllability Gramian of `(obs.stateMat, obs.inputMat)`. -/
noncomputable def h2NormSq {n m nz : ℕ} (obs : KKLObserverSystem n m nz) : ℝ :=
  Dynamics.ltiH2NormSq obs.stateMat obs.inputMat

/-- Definitional unfolding of `KKLObserverSystem.h2NormSq`. -/
theorem h2NormSq_def {n m nz : ℕ} (obs : KKLObserverSystem n m nz) :
    obs.h2NormSq = Dynamics.ltiH2NormSq obs.stateMat obs.inputMat := rfl

/-- Continuous-time LTI $H_2$ norm `Real.sqrt obs.h2NormSq` of `obs`. -/
noncomputable def h2Norm {n m nz : ℕ} (obs : KKLObserverSystem n m nz) : ℝ :=
  Dynamics.ltiH2Norm obs.stateMat obs.inputMat

/-- Definitional unfolding of `KKLObserverSystem.h2Norm`. -/
theorem h2Norm_def {n m nz : ℕ} (obs : KKLObserverSystem n m nz) :
    obs.h2Norm = Dynamics.ltiH2Norm obs.stateMat obs.inputMat := rfl

/-- The squared $H_2$ norm of `obs` is nonnegative by Hurwitz stability of `obs.stateMat`. -/
theorem h2NormSq_nonneg {n m nz : ℕ} (obs : KKLObserverSystem n m nz) :
    0 ≤ obs.h2NormSq :=
  Dynamics.ltiH2NormSq_nonneg_of_isHurwitzStable obs.hurwitz obs.inputMat

/-- The $H_2$ norm of `obs` is nonnegative. -/
theorem h2Norm_nonneg {n m nz : ℕ} (obs : KKLObserverSystem n m nz) :
    0 ≤ obs.h2Norm :=
  Dynamics.ltiH2Norm_nonneg obs.stateMat obs.inputMat

/-- Squaring `obs.h2Norm` recovers `obs.h2NormSq`. -/
theorem sq_h2Norm {n m nz : ℕ} (obs : KKLObserverSystem n m nz) :
    obs.h2Norm ^ 2 = obs.h2NormSq :=
  Dynamics.sq_ltiH2Norm_of_isHurwitzStable obs.hurwitz obs.inputMat

/-- `T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)` solves the KKL defining PDE
`\frac{\partial T}{\partial x}(x) f(x) = A T(x) + B h(x)` on `sys.domain`. -/
def SolvesPDE {n m nz : ℕ} (obs : KKLObserverSystem n m nz) (sys : AutonomousSystem n m)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)) : Prop :=
  Dynamics.IsKKLImmersion sys.drift sys.output obs.stateMat obs.inputMat sys.domain T

/-- Definitional unfolding of `KKLObserverSystem.SolvesPDE`. -/
theorem solvesPDE_def {n m nz : ℕ} (obs : KKLObserverSystem n m nz)
    (sys : AutonomousSystem n m)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)) :
    obs.SolvesPDE sys T =
      Dynamics.IsKKLImmersion sys.drift sys.output obs.stateMat obs.inputMat sys.domain T := rfl

/-- Characterization of `KKLObserverSystem.SolvesPDE`. -/
@[simp, grind =]
theorem solvesPDE_iff {n m nz : ℕ} (obs : KKLObserverSystem n m nz)
    (sys : AutonomousSystem n m)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)) :
    obs.SolvesPDE sys T ↔
      Dynamics.IsKKLImmersion sys.drift sys.output obs.stateMat obs.inputMat sys.domain T :=
  Iff.rfl

/-- `z : ℝ → EuclideanSpace ℝ (Fin nz)` is an observer trajectory driven by output signal `y`
if `\dot{z}(t) = obs.stateMat * z(t) + obs.inputMat * y(t)` for all `t : ℝ`. -/
def IsObserverTrajectory {n m nz : ℕ} (obs : KKLObserverSystem n m nz)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (z : ℝ → EuclideanSpace ℝ (Fin nz)) : Prop :=
  ∀ t : ℝ, HasDerivAt z
    ((EuclideanSpace.equiv (Fin nz) ℝ).symm
      (obs.stateMat *ᵥ (z t).ofLp + obs.inputMat *ᵥ (y t).ofLp)) t

/-- Definitional unfolding of `KKLObserverSystem.IsObserverTrajectory`. -/
theorem isObserverTrajectory_def {n m nz : ℕ} (obs : KKLObserverSystem n m nz)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (z : ℝ → EuclideanSpace ℝ (Fin nz)) :
    obs.IsObserverTrajectory y z =
      (∀ t : ℝ, HasDerivAt z
        ((EuclideanSpace.equiv (Fin nz) ℝ).symm
          (obs.stateMat *ᵥ (z t).ofLp + obs.inputMat *ᵥ (y t).ofLp)) t) := rfl

/-- Characterization of `KKLObserverSystem.IsObserverTrajectory`. -/
@[simp, grind =]
theorem isObserverTrajectory_iff {n m nz : ℕ} (obs : KKLObserverSystem n m nz)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (z : ℝ → EuclideanSpace ℝ (Fin nz)) :
    obs.IsObserverTrajectory y z ↔
      ∀ t : ℝ, HasDerivAt z
        ((EuclideanSpace.equiv (Fin nz) ℝ).symm
          (obs.stateMat *ᵥ (z t).ofLp + obs.inputMat *ᵥ (y t).ofLp)) t := Iff.rfl

/-- Along any plant trajectory `x` in an open domain `sys.domain`, a PDE solution `T` satisfies
`\frac{d}{dt} T(x(t)) = A T(x(t)) + B h(x(t))`. -/
theorem hasDerivAt_immersion_along_trajectory {n m nz : ℕ}
    (obs : KKLObserverSystem n m nz) (sys : AutonomousSystem n m)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    (hdom : IsOpen sys.domain) (hT : obs.SolvesPDE sys T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : sys.IsTrajectory x) (t : ℝ) :
    HasDerivAt (fun s ↦ T (x s))
      ((EuclideanSpace.equiv (Fin nz) ℝ).symm
        (obs.stateMat *ᵥ (T (x t)).ofLp +
          obs.inputMat *ᵥ (sys.output (x t)).ofLp)) t :=
  Dynamics.hasDerivAt_comp_isKKLImmersion hT hdom (hx.mem_domain t) (hx.hasDerivAt t)

open scoped Matrix.Norms.L2Operator in
/-- Exponential decay of the immersion error `‖z t - T (x t)‖` under Hurwitz stability of
`obs.stateMat`. -/
theorem exists_l2_opNorm_immersionError_le {n m nz : ℕ}
    (obs : KKLObserverSystem n m nz) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ {sys : AutonomousSystem n m}
        {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)},
        IsOpen sys.domain → obs.SolvesPDE sys T →
        ∀ {x : ℝ → EuclideanSpace ℝ (Fin n)}
          {z : ℝ → EuclideanSpace ℝ (Fin nz)},
          sys.IsTrajectory x →
          obs.IsObserverTrajectory (sys.output ∘ x) z →
          ∀ t : ℝ, 0 ≤ t →
            ‖z t - T (x t)‖ ≤ K * Real.exp (-α * t) * ‖z 0 - T (x 0)‖ := by
  obtain ⟨K, α, hK, hα, hbound⟩ :=
    Dynamics.exists_l2_opNorm_kklObserverError_le (n := n) (m := m) obs.hurwitz
  refine ⟨K, α, hK, hα, ?_⟩
  intro sys T hdom hT x z hx hz t ht
  exact hbound hT hdom hx.mem_domain hx.hasDerivAt hz t ht

/-- Asymptotic convergence `z t - T (x t) → 0` as `t → +∞` for any plant trajectory `x` in an
open domain `sys.domain` and corresponding KKL observer trajectory `z`. -/
theorem tendsto_immersionError_zero {n m nz : ℕ}
    (obs : KKLObserverSystem n m nz) (sys : AutonomousSystem n m)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    (hdom : IsOpen sys.domain) (hT : obs.SolvesPDE sys T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {z : ℝ → EuclideanSpace ℝ (Fin nz)}
    (hx : sys.IsTrajectory x)
    (hz : obs.IsObserverTrajectory (sys.output ∘ x) z) :
    Tendsto (fun t ↦ z t - T (x t)) atTop (𝓝 0) :=
  Dynamics.tendsto_kklObserverError_atTop_zero obs.hurwitz hT hdom
    hx.mem_domain hx.hasDerivAt hz

/-- Asymptotic state estimation `T_dag (z t) - x t → 0` as `t → +∞` for any globally
Lipschitz left-inverse `T_dag` of `T` on `sys.domain`. -/
theorem tendsto_stateEstimate_zero {n m nz : ℕ}
    (obs : KKLObserverSystem n m nz) (sys : AutonomousSystem n m)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {T_dag : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)}
    {L_T : ℝ≥0}
    (hdom : IsOpen sys.domain) (hT : obs.SolvesPDE sys T)
    (hLip : LipschitzWith L_T T_dag)
    (hinv : ∀ ξ ∈ sys.domain, T_dag (T ξ) = ξ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {z : ℝ → EuclideanSpace ℝ (Fin nz)}
    (hx : sys.IsTrajectory x)
    (hz : obs.IsObserverTrajectory (sys.output ∘ x) z) :
    Tendsto (fun t ↦ T_dag (z t) - x t) atTop (𝓝 0) :=
  Dynamics.tendsto_stateEstimate_atTop_of_leftInverse hLip
    (fun t ↦ hinv (x t) (hx.mem_domain t))
    (obs.tendsto_immersionError_zero sys hdom hT hx hz)

end KKLObserverSystem

end KKLObserver

/-! ### 3. Backward Distinguishability and KKL Immersion Existence -/

section BackwardDistinguishabilityAndExistence

/-- The `ε`-thickening `𝒪 + ε = { z | ∃ ξ ∈ 𝒪, ‖z - ξ‖ < ε }` of a set `𝒪 ⊆ ℝ^n`. -/
def thickenedSet {n : ℕ} (𝒪 : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  { z | ∃ ξ ∈ 𝒪, ‖z - ξ‖ < ε }

/-- Definitional unfolding of `thickenedSet`. -/
theorem thickenedSet_def {n : ℕ} (𝒪 : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    thickenedSet 𝒪 ε = { z | ∃ ξ ∈ 𝒪, ‖z - ξ‖ < ε } := rfl

/-- Membership characterization of `thickenedSet`. -/
@[simp, grind =]
theorem mem_thickenedSet_iff {n : ℕ} (𝒪 : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ thickenedSet 𝒪 ε ↔ ∃ ξ ∈ 𝒪, ‖z - ξ‖ < ε := Iff.rfl

/-- For `0 < ε`, `𝒪` is contained in `thickenedSet 𝒪 ε`. -/
theorem subset_thickenedSet {n : ℕ} (𝒪 : Set (EuclideanSpace ℝ (Fin n)))
    {ε : ℝ} (hε : 0 < ε) :
    𝒪 ⊆ thickenedSet 𝒪 ε :=
  fun ξ hξ ↦ ⟨ξ, hξ, by simpa using hε⟩

/-- The `ε`-thickening `thickenedSet 𝒪 ε` is always open. -/
theorem isOpen_thickenedSet {n : ℕ} (𝒪 : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    IsOpen (thickenedSet 𝒪 ε) := by
  have heq : thickenedSet 𝒪 ε = ⋃ ξ ∈ 𝒪, Metric.ball ξ ε := by
    ext z
    simp [Metric.mem_ball, dist_eq_norm]
  rw [heq]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- The `ε`-thickening of a bounded set is bounded. -/
theorem isBounded_thickenedSet {n : ℕ} {𝒪 : Set (EuclideanSpace ℝ (Fin n))}
    (h𝒪 : Bornology.IsBounded 𝒪) (ε : ℝ) :
    Bornology.IsBounded (thickenedSet 𝒪 ε) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h𝒪
  refine isBounded_iff_forall_norm_le.mpr ⟨ε + C, fun z hz ↦ ?_⟩
  obtain ⟨ξ, hξ, hzξ⟩ := hz
  calc
    ‖z‖ = ‖(z - ξ) + ξ‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - ξ‖ + ‖ξ‖ := norm_add_le _ _
    _ ≤ ε + C := add_le_add hzξ.le (hC ξ hξ)

/-- Literal infimum formula `\inf \{ t \mid \Phi_t(\xi) \in U \}` appearing in Section 2 of the
source paper. -/
noncomputable def paperLiteralInfTime {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : EReal :=
  sInf { t : EReal | ∃ r : ℝ, t = r ∧ Φ r ξ ∈ U }

/-- Definitional unfolding of `paperLiteralInfTime`. -/
theorem paperLiteralInfTime_def {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    paperLiteralInfTime Φ U ξ = sInf { t : EReal | ∃ r : ℝ, t = r ∧ Φ r ξ ∈ U } := rfl

/-- Backward escape time after which the backward trajectory `s ↦ Φ s ξ` remains in `U`,
defined via `Dynamics.backwardExitTime`. -/
noncomputable def backwardEscapeTime {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : EReal :=
  Dynamics.backwardExitTime Φ U ξ

/-- Definitional unfolding of `backwardEscapeTime`. -/
theorem backwardEscapeTime_def {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    backwardEscapeTime Φ U ξ = Dynamics.backwardExitTime Φ U ξ := rfl

/-- `paperLiteralInfTime Φ U ξ` is always less than or equal to `backwardEscapeTime Φ U ξ`. -/
theorem paperLiteralInfTime_le_backwardEscapeTime {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    paperLiteralInfTime Φ U ξ ≤ backwardEscapeTime Φ U ξ := by
  refine sInf_le_sInf fun t ht ↦ ?_
  rcases ht with ⟨r, rfl, hr0, hIcc⟩
  exact ⟨r, rfl, hIcc r ⟨le_rfl, hr0⟩⟩

/-- Definition 1 (Backward distinguishability): `sys` is `(𝒪, ε)`-backward distinguishable under
flow `Φ` if `0 < ε` and any two distinct states `ξ₁, ξ₂ ∈ sys.domain` are separated by
`sys.output` at some strictly negative backward time `t < 0` strictly after
`max (backwardEscapeTime Φ (thickenedSet 𝒪 ε) ξ₁) (backwardEscapeTime Φ (thickenedSet 𝒪 ε) ξ₂)`.
-/
def IsBackwardDistinguishable {n m : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (sys : AutonomousSystem n m)
    (𝒪 : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ ξ₁ ∈ sys.domain, ∀ ξ₂ ∈ sys.domain, ξ₁ ≠ ξ₂ →
      ∃ t : ℝ,
        max (backwardEscapeTime Φ (thickenedSet 𝒪 ε) ξ₁)
            (backwardEscapeTime Φ (thickenedSet 𝒪 ε) ξ₂) < (t : EReal) ∧
        t < 0 ∧ sys.output (Φ t ξ₁) ≠ sys.output (Φ t ξ₂)

/-- Definitional unfolding of `IsBackwardDistinguishable`. -/
theorem isBackwardDistinguishable_def {n m : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (sys : AutonomousSystem n m)
    (𝒪 : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    IsBackwardDistinguishable Φ sys 𝒪 ε =
      (0 < ε ∧
        ∀ ξ₁ ∈ sys.domain, ∀ ξ₂ ∈ sys.domain, ξ₁ ≠ ξ₂ →
          ∃ t : ℝ,
            max (backwardEscapeTime Φ (thickenedSet 𝒪 ε) ξ₁)
                (backwardEscapeTime Φ (thickenedSet 𝒪 ε) ξ₂) < (t : EReal) ∧
            t < 0 ∧ sys.output (Φ t ξ₁) ≠ sys.output (Φ t ξ₂)) := rfl

/-- Characterization of `IsBackwardDistinguishable`. -/
@[simp, grind =]
theorem isBackwardDistinguishable_iff {n m : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (sys : AutonomousSystem n m)
    (𝒪 : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    IsBackwardDistinguishable Φ sys 𝒪 ε ↔
      0 < ε ∧
        ∀ ξ₁ ∈ sys.domain, ∀ ξ₂ ∈ sys.domain, ξ₁ ≠ ξ₂ →
          ∃ t : ℝ,
            max (backwardEscapeTime Φ (thickenedSet 𝒪 ε) ξ₁)
                (backwardEscapeTime Φ (thickenedSet 𝒪 ε) ξ₂) < (t : EReal) ∧
            t < 0 ∧ sys.output (Φ t ξ₁) ≠ sys.output (Φ t ξ₂) :=
  Iff.rfl

/-- Monotonicity of `(𝒪, ε)`-backward distinguishability with respect to the spatial
thickening radius `ε`. -/
theorem IsBackwardDistinguishable.mono {n m : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {sys : AutonomousSystem n m}
    {𝒪 : Set (EuclideanSpace ℝ (Fin n))} {ε₁ ε₂ : ℝ}
    (hdist : IsBackwardDistinguishable Φ sys 𝒪 ε₁) (hε : ε₁ ≤ ε₂) :
    IsBackwardDistinguishable Φ sys 𝒪 ε₂ := by
  refine ⟨lt_of_lt_of_le hdist.1 hε, fun ξ₁ h₁ ξ₂ h₂ hne ↦ ?_⟩
  obtain ⟨t, hmax, ht0, hne_out⟩ := hdist.2 ξ₁ h₁ ξ₂ h₂ hne
  have hsub : thickenedSet 𝒪 ε₁ ⊆ thickenedSet 𝒪 ε₂ :=
    fun z ⟨ξ, hξ, hz⟩ ↦ ⟨ξ, hξ, lt_of_lt_of_le hz hε⟩
  have hanti1 := Dynamics.backwardExitTime_antitone_set Φ hsub ξ₁
  have hanti2 := Dynamics.backwardExitTime_antitone_set Φ hsub ξ₂
  exact ⟨t, lt_of_le_of_lt (max_le_max hanti1 hanti2) hmax, ht0, hne_out⟩

/-- From backward distinguishability, any two distinct states `ξ₁, ξ₂ ∈ sys.domain` admit a
strictly negative backward time `t < 0` where both trajectories stay in `thickenedSet 𝒪 ε` and
their outputs differ. -/
theorem IsBackwardDistinguishable.exists_mem_thickened_and_ne {n m : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {sys : AutonomousSystem n m}
    {𝒪 : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hdist : IsBackwardDistinguishable Φ sys 𝒪 ε)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : ξ₁ ∈ sys.domain) (h₂ : ξ₂ ∈ sys.domain) (hne : ξ₁ ≠ ξ₂) :
    ∃ t : ℝ, t < 0 ∧
      Φ t ξ₁ ∈ thickenedSet 𝒪 ε ∧ Φ t ξ₂ ∈ thickenedSet 𝒪 ε ∧
      sys.output (Φ t ξ₁) ≠ sys.output (Φ t ξ₂) := by
  obtain ⟨t, hmax, ht0, hne_out⟩ := hdist.2 ξ₁ h₁ ξ₂ h₂ hne
  have ht_le : t ∈ Set.Icc t 0 := ⟨le_rfl, ht0.le⟩
  exact ⟨t, ht0,
    Dynamics.forall_mem_Icc_of_backwardExitTime_lt Φ
      (lt_of_le_of_lt (le_max_left _ _) hmax) t ht_le,
    Dynamics.forall_mem_Icc_of_backwardExitTime_lt Φ
      (lt_of_le_of_lt (le_max_right _ _) hmax) t ht_le,
    hne_out⟩

open scoped Matrix.Norms.L2Operator in
/-- **Spectral-gap KKL immersion existence**: for any global $C^1$ flow `Φ` of `sys.drift` with
bounded $C^1$ output `sys.output`, if `obs.stateMat` has exponential decay rate `lamA > 0`
dominating the backward flow sensitivity growth rate `μ < lamA`, then the improper-integral
immersion `Dynamics.kklIntegralImmersion obs.stateMat obs.inputMat Φ sys.output` solves
`obs.SolvesPDE sys`. -/
theorem exists_kklImmersion_of_spectralGap {n m nz : ℕ}
    (obs : KKLObserverSystem n m nz) (sys : AutonomousSystem n m)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {M_h M_dh K_A lamA K_Φ μ : ℝ}
    (hΦ_c1 : ContDiff ℝ 1 (Function.uncurry Φ))
    (hΦ_zero : ∀ x, Φ 0 x = x)
    (hΦ_ode : ∀ t x, HasDerivAt (fun s ↦ Φ s x) (sys.drift (Φ t x)) t)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hh_c1 : ContDiff ℝ 1 sys.output)
    (hh_bound : ∀ x, ‖sys.output x‖ ≤ M_h)
    (hdh_bound : ∀ x, ‖fderiv ℝ sys.output x‖ ≤ M_dh)
    (hlam : 0 < lamA)
    (hA_decay : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • obs.stateMat)‖ ≤ K_A * Real.exp (-lamA * t))
    (hμ : μ < lamA)
    (hΦ_deriv_bound : ∀ x : EuclideanSpace ℝ (Fin n), ∀ s : ℝ, s ≤ 0 →
      ‖fderiv ℝ (Φ s) x‖ ≤ K_Φ * Real.exp (-μ * s)) :
    ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz),
      obs.SolvesPDE sys T := by
  refine ⟨Dynamics.kklIntegralImmersion obs.stateMat obs.inputMat Φ sys.output, ?_⟩
  exact (Dynamics.isKKLImmersion_kklIntegralImmersion hΦ_c1 hΦ_zero hΦ_ode hΦ_add
    hh_c1 hh_bound hdh_bound hlam hA_decay hμ hΦ_deriv_bound).mono
    (Set.subset_univ sys.domain)

/-- **Linear KKL immersion existence via Sylvester–Rosenblum**: for any linear autonomous system
`\dot{x} = F x`, `y = C x` on a nonempty open domain `sys.domain` and any observer
`obs : KKLObserverSystem n m nz`, if `obs.stateMat.charpoly` and `F.charpoly` are coprime, then
there exists a unique matrix `M : Matrix (Fin nz) (Fin n) ℝ` whose induced linear map
`T x = M x` solves `obs.SolvesPDE sys T`. -/
theorem exists_linear_kklImmersion_of_disjointSpectrum {n m nz : ℕ}
    (obs : KKLObserverSystem n m nz) (sys : AutonomousSystem n m)
    (F : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (hdom_open : IsOpen sys.domain) (hdom_ne : sys.domain.Nonempty)
    (hdrift : ∀ x, sys.drift x = (EuclideanSpace.equiv (Fin n) ℝ).symm (F *ᵥ x.ofLp))
    (houtput : ∀ x, sys.output x = (EuclideanSpace.equiv (Fin m) ℝ).symm (C *ᵥ x.ofLp))
    (hcop : IsCoprime obs.stateMat.charpoly F.charpoly) :
    ∃! M : Matrix (Fin nz) (Fin n) ℝ,
      obs.SolvesPDE sys (fun x ↦ (EuclideanSpace.equiv (Fin nz) ℝ).symm (M *ᵥ x.ofLp)) := by
  have hsylv : ∀ M : Matrix (Fin nz) (Fin n) ℝ,
      obs.SolvesPDE sys (fun x ↦ (EuclideanSpace.equiv (Fin nz) ℝ).symm (M *ᵥ x.ofLp)) ↔
        obs.stateMat * M - M * F = -(obs.inputMat * C) := by
    intro M
    let Tlin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin nz) :=
      (Matrix.toEuclideanLin M).toContinuousLinearMap
    have hT_eq : (fun x ↦ (EuclideanSpace.equiv (Fin nz) ℝ).symm (M *ᵥ x.ofLp)) = Tlin := rfl
    rw [KKLObserverSystem.solvesPDE_iff, Dynamics.isKKLImmersion_iff, hT_eq]
    constructor
    · rintro ⟨_, hpde⟩
      obtain ⟨x₀, hx₀⟩ := hdom_ne
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hdom_open x₀ hx₀
      set δ : ℝ := r / 2
      have hδ_pos : 0 < δ := half_pos hr
      have hpde_vec : ∀ x ∈ sys.domain,
          (M * F) *ᵥ x.ofLp = (obs.stateMat * M + obs.inputMat * C) *ᵥ x.ofLp := by
        intro x hx
        have hfx := hpde x hx
        rw [Tlin.fderiv, hdrift x, houtput x] at hfx
        have hcoe := congrArg WithLp.ofLp hfx
        change M *ᵥ (F *ᵥ x.ofLp) =
          obs.stateMat *ᵥ (M *ᵥ x.ofLp) + obs.inputMat *ᵥ (C *ᵥ x.ofLp) at hcoe
        simpa [Matrix.mulVec_mulVec, Matrix.add_mulVec] using hcoe
      have hmat : M * F = obs.stateMat * M + obs.inputMat * C := by
        ext i j
        let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
        have hej_norm : ‖ej‖ = 1 := by simp [ej]
        have hx₁_mem : x₀ + δ • ej ∈ sys.domain := by
          refine hball ?_
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hδ_pos.le, hej_norm, mul_one]
          exact half_lt_self hr
        have h1 := hpde_vec (x₀ + δ • ej) hx₁_mem
        have h0 := hpde_vec x₀ hx₀
        have hsub : (M * F) *ᵥ (x₀ + δ • ej).ofLp - (M * F) *ᵥ x₀.ofLp =
            (obs.stateMat * M + obs.inputMat * C) *ᵥ (x₀ + δ • ej).ofLp -
              (obs.stateMat * M + obs.inputMat * C) *ᵥ x₀.ofLp := by
          rw [h1, h0]
        have hdiff : (x₀ + δ • ej).ofLp - x₀.ofLp = δ • ej.ofLp := by
          ext k
          simp [ej]
        have hL_eq : (M * F) *ᵥ (x₀ + δ • ej).ofLp - (M * F) *ᵥ x₀.ofLp =
            δ • ((M * F) *ᵥ ej.ofLp) := by
          rw [← Matrix.mulVec_sub, hdiff, Matrix.mulVec_smul]
        have hR_eq : (obs.stateMat * M + obs.inputMat * C) *ᵥ (x₀ + δ • ej).ofLp -
            (obs.stateMat * M + obs.inputMat * C) *ᵥ x₀.ofLp =
            δ • ((obs.stateMat * M + obs.inputMat * C) *ᵥ ej.ofLp) := by
          rw [← Matrix.mulVec_sub, hdiff, Matrix.mulVec_smul]
        rw [hL_eq, hR_eq] at hsub
        have h_ej : (M * F) *ᵥ ej.ofLp =
            (obs.stateMat * M + obs.inputMat * C) *ᵥ ej.ofLp :=
          smul_right_injective (Fin nz → ℝ) hδ_pos.ne' hsub
        have hcoord := congrFun h_ej i
        simpa [ej, Matrix.mulVec, dotProduct] using hcoord
      rw [hmat]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
      ring
    · intro hM
      refine ⟨Tlin.differentiable.differentiableOn, fun x _ ↦ ?_⟩
      rw [Tlin.fderiv, hdrift x, houtput x]
      have hMF : M * F = obs.stateMat * M + obs.inputMat * C := by
        ext i j
        have hij := congr_fun₂ hM i j
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply] at hij ⊢
        linarith
      ext i
      change (M *ᵥ (F *ᵥ x.ofLp)) i =
        (obs.stateMat *ᵥ (M *ᵥ x.ofLp) + obs.inputMat *ᵥ (C *ᵥ x.ofLp)) i
      rw [Matrix.mulVec_mulVec, hMF, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
  obtain ⟨M, hM, huniq⟩ := Matrix.existsUnique_sylvester_of_isCoprime_charpoly
    obs.stateMat F hcop (-(obs.inputMat * C))
  exact ⟨M, (hsylv M).mpr hM, fun M' hM' ↦ huniq M' ((hsylv M').mp hM')⟩

end BackwardDistinguishabilityAndExistence

/-! ### 4. Wang–Manchester Lipschitz-Bounded Neural Observer -/

section WangManchesterNeuralObserver

/-- A 1-Lipschitz Cayley-transform sandwich layer mapping `EuclideanSpace ℝ (Fin c)` to
`EuclideanSpace ℝ (Fin d)` (Definition 2, Eq. (4)). -/
abbrev SandwichLayer (c d : ℕ) := NeuralNetwork.SandwichLayer c d

/-- A multi-layer Wang–Manchester Lipschitz-bounded neural observer network mapping
`EuclideanSpace ℝ (Fin nz)` to `EuclideanSpace ℝ (Fin n)` with certified global Euclidean
Lipschitz bound `net.lipBound ≥ 0` (Definition 3, Eq. (5)). -/
abbrev NeuralObserverNet (nz hiddenOutDim n : ℕ) :=
  NeuralNetwork.WangManchesterNet nz hiddenOutDim n

/-- Forward evaluation of a Wang–Manchester neural observer network `net` using ReLU activation
`NeuralNetwork.relu`. -/
noncomputable def evalNeuralObserver {nz hiddenOutDim n : ℕ}
    (net : NeuralObserverNet nz hiddenOutDim n)
    (z : EuclideanSpace ℝ (Fin nz)) : EuclideanSpace ℝ (Fin n) :=
  net.eval NeuralNetwork.relu z

/-- Definitional unfolding of `evalNeuralObserver`. -/
theorem evalNeuralObserver_def {nz hiddenOutDim n : ℕ}
    (net : NeuralObserverNet nz hiddenOutDim n)
    (z : EuclideanSpace ℝ (Fin nz)) :
    evalNeuralObserver net z = net.eval NeuralNetwork.relu z := rfl

/-- Evaluation equation for `evalNeuralObserver`. -/
@[simp, grind =]
theorem evalNeuralObserver_eq {nz hiddenOutDim n : ℕ}
    (net : NeuralObserverNet nz hiddenOutDim n)
    (z : EuclideanSpace ℝ (Fin nz)) :
    evalNeuralObserver net z = net.eval NeuralNetwork.relu z := rfl

/-- Global `net.lipBound`-Lipschitz continuity of `evalNeuralObserver net` (Eq. (6)). -/
theorem lipschitzWith_evalNeuralObserver {nz hiddenOutDim n : ℕ}
    (net : NeuralObserverNet nz hiddenOutDim n) :
    LipschitzWith ⟨net.lipBound, net.lipBound_nonneg⟩ (evalNeuralObserver net) :=
  net.lipschitzWith_relu

/-- Pointwise state-estimation error decomposition:
`‖evalNeuralObserver net (z t) - x t‖ ≤`
`net.lipBound * ‖z t - T (x t)‖ + ‖evalNeuralObserver net (T (x t)) - x t‖`. -/
theorem norm_neuralObserverEstimate_sub_le {n nz hiddenOutDim : ℕ}
    (net : NeuralObserverNet nz hiddenOutDim n)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz))
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) (t : ℝ) :
    ‖evalNeuralObserver net (z t) - x t‖ ≤
      net.lipBound * ‖z t - T (x t)‖ + ‖evalNeuralObserver net (T (x t)) - x t‖ :=
  Dynamics.norm_stateEstimate_sub_le (lipschitzWith_evalNeuralObserver net) T x z t

/-- Asymptotic observation error bound: if `z` is a KKL observer trajectory for
`y = sys.output ∘ x`, `obs.SolvesPDE sys T`, and `evalNeuralObserver net ∘ T` approximates the
identity on `sys.domain` within uniform error `δ`, then for every `ε > 0`, eventually
`‖evalNeuralObserver net (z t) - x t‖ ≤ δ + ε`. -/
theorem tendsto_neuralObserver_error_limsup_le {n m nz hiddenOutDim : ℕ}
    (obs : KKLObserverSystem n m nz) (sys : AutonomousSystem n m)
    (net : NeuralObserverNet nz hiddenOutDim n)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz))
    (δ : ℝ)
    (hdom : IsOpen sys.domain) (hT : obs.SolvesPDE sys T)
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin nz))
    (hx : sys.IsTrajectory x)
    (hz : obs.IsObserverTrajectory (sys.output ∘ x) z)
    (happrox : ∀ ξ ∈ sys.domain, ‖evalNeuralObserver net (T ξ) - ξ‖ ≤ δ) :
    ∀ ε > 0, ∃ t₀ : ℝ, ∀ t ≥ t₀, ‖evalNeuralObserver net (z t) - x t‖ ≤ δ + ε := by
  intro ε hε
  have htend : Tendsto (fun t ↦ z t - T (x t)) atTop (𝓝 0) :=
    obs.tendsto_immersionError_zero sys hdom hT hx hz
  have hprod : Tendsto (fun t ↦ net.lipBound * ‖z t - T (x t)‖) atTop (𝓝 0) := by
    simpa [mul_zero] using htend.norm.const_mul net.lipBound
  obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.mp hprod ε hε
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hdist : net.lipBound * ‖z t - T (x t)‖ < ε := by
    have hnonneg : 0 ≤ net.lipBound * ‖z t - T (x t)‖ :=
      mul_nonneg net.lipBound_nonneg (norm_nonneg _)
    have hmem := ht₀ t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hmem
  have hdecomp := norm_neuralObserverEstimate_sub_le net T x z t
  have hdom_err := happrox (x t) (hx.mem_domain t)
  linarith

end WangManchesterNeuralObserver

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Separation witness showing that the literal infimum `paperLiteralInfTime` can be strictly
smaller than the backward escape time `backwardEscapeTime` when a trajectory exits `U` and
re-enters `U` at an earlier negative time. -/
theorem exists_paperLiteralInfTime_lt_backwardEscapeTime :
    ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (U : Set (EuclideanSpace ℝ (Fin 1))) (ξ : EuclideanSpace ℝ (Fin 1)),
      paperLiteralInfTime Φ U ξ < backwardEscapeTime Φ U ξ := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun s _ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm ![s * (s + 2)]
  let U : Set (EuclideanSpace ℝ (Fin 1)) := { x | (-1 / 2 : ℝ) < x 0 }
  let ξ : EuclideanSpace ℝ (Fin 1) := 0
  refine ⟨Φ, U, ξ, ?_⟩
  have hlit : paperLiteralInfTime Φ U ξ ≤ (-2 : ℝ) := by
    refine sInf_le ⟨-2, rfl, ?_⟩
    simp [Φ, U]
    norm_num
  have hesc : ((-1 : ℝ) : EReal) ≤ backwardEscapeTime Φ U ξ := by
    refine le_sInf fun t ht ↦ ?_
    rcases ht with ⟨r, rfl, hr0, hIcc⟩
    rw [EReal.coe_le_coe_iff]
    by_contra! hrlt
    have hmem := hIcc (-1) ⟨hrlt.le, by norm_num⟩
    have hval : (-1 / 2 : ℝ) < (-1 : ℝ) * (-1 + 2) := by simpa [Φ, U] using hmem
    norm_num at hval
  have hlt : ((-2 : ℝ) : EReal) < ((-1 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by norm_num)
  exact lt_of_le_of_lt hlit (lt_of_lt_of_le hlt hesc)

private noncomputable def witnessObsA : Matrix (Fin 5) (Fin 5) ℝ :=
  -Matrix.diagonal ![2, 3, 4, 5, 6]

private noncomputable def witnessObsB : Matrix (Fin 5) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

private noncomputable def witnessPlantF : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

private noncomputable def witnessPlantC : Matrix (Fin 1) (Fin 2) ℝ :=
  !![1, 0]

private theorem isHurwitzStable_witnessObsA : witnessObsA.IsHurwitzStable := by
  refine Dynamics.isHurwitzStable_neg_diagonal ![2, 3, 4, 5, 6] fun i ↦ ?_
  fin_cases i <;> norm_num

private theorem isControllable_witnessObsAB : witnessObsA.IsControllable witnessObsB := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_fin]
  intro v hv
  let d : Fin 5 → ℝ := ![2, 3, 4, 5, 6]
  have hd_inj : Function.Injective d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  refine Matrix.eq_zero_of_scaledVandermonde_mulVec_eq_zero
    (neg_injective.comp hd_inj) (fun _ ↦ one_ne_zero) ?_
  ext k
  have hk := congrFun (hv k) 0
  rw [Matrix.mulVec, dotProduct] at hk ⊢
  refine Eq.trans ?_ hk
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.scaledVandermonde_apply, Function.comp_apply, one_mul]
  have hpow : ∀ m : ℕ, (witnessObsBᵀ * (witnessObsAᵀ) ^ m) 0 j = (-d j) ^ m := by
    intro m
    induction m with
    | zero =>
      simp [witnessObsB]
    | succ m ihm =>
      rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      have hrow : ∀ l : Fin 5, (witnessObsAᵀ) l j = if l = j then -d j else 0 := by
        intro l
        rw [Matrix.transpose_apply, witnessObsA, Matrix.neg_apply, Matrix.diagonal_apply]
        by_cases hlj : l = j
        · subst hlj
          simp [d]
        · simp [hlj, Ne.symm hlj]
      simp only [hrow, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ihm,
        pow_succ]
  rw [hpow k]

/-- Concrete `(n = 2, m = 1, nz = 5)` harmonic-oscillator KKL observer witness, verifying joint
satisfiability of `KKLObserverSystem`, `ScalarAutonomousSystem`,
`exists_linear_kklImmersion_of_disjointSpectrum`, and
`tendsto_neuralObserver_error_limsup_le`. -/
theorem exists_harmonic_kkl_and_neural_observer_witness :
    ∃ (obs : KKLObserverSystem 2 1 5) (sys : ScalarAutonomousSystem 2)
      (net : NeuralObserverNet 5 8 2),
      0 ≤ obs.h2NormSq ∧
      net.lipBound = 5 / 2 ∧
      (∃! M : Matrix (Fin 5) (Fin 2) ℝ,
        obs.SolvesPDE sys (fun x ↦ (EuclideanSpace.equiv (Fin 5) ℝ).symm (M *ᵥ x.ofLp))) ∧
      (∀ ε > 0, ∀ (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5))
        (x : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → EuclideanSpace ℝ (Fin 5)) (δ : ℝ),
        obs.SolvesPDE sys T → sys.IsTrajectory x →
        obs.IsObserverTrajectory (sys.output ∘ x) z →
        (∀ ξ ∈ sys.domain, ‖evalNeuralObserver net (T ξ) - ξ‖ ≤ δ) →
        ∃ t₀ : ℝ, ∀ t ≥ t₀, ‖evalNeuralObserver net (z t) - x t‖ ≤ δ + ε) := by
  let obs : KKLObserverSystem 2 1 5 :=
    { stateMat := witnessObsA
      inputMat := witnessObsB
      hurwitz := isHurwitzStable_witnessObsA
      controllable := isControllable_witnessObsAB
      dim_ge := by norm_num }
  let sys : ScalarAutonomousSystem 2 :=
    { domain := Set.univ
      drift := fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm (witnessPlantF *ᵥ x.ofLp)
      output := fun x ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (witnessPlantC *ᵥ x.ofLp) }
  let L₁ : SandwichLayer 5 8 := ⟨1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩
  let H : NeuralNetwork.HalfSandwichLayer 8 2 := ⟨1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  let net : NeuralObserverNet 5 8 2 :=
    ⟨NeuralNetwork.SandwichChain.cons L₁ NeuralNetwork.SandwichChain.nil, H, 5 / 2, by norm_num⟩
  have hcharA : witnessObsA.charpoly =
      ∏ i : Fin 5, (Polynomial.X + Polynomial.C ((![2, 3, 4, 5, 6] : Fin 5 → ℝ) i)) := by
    have hdiag : witnessObsA = Matrix.diagonal (fun i : Fin 5 ↦ -![2, 3, 4, 5, 6] i) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [witnessObsA]
    rw [hdiag, Matrix.charpoly_diagonal]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_neg, sub_neg_eq_add]
  have hcharF : witnessPlantF.charpoly = Polynomial.X ^ 2 + 1 := by
    rw [Matrix.charpoly_fin_two]
    have htr : witnessPlantF.trace = 0 := by
      rw [Matrix.trace_fin_two]
      simp [witnessPlantF]
    have hdet : witnessPlantF.det = 1 := by
      rw [Matrix.det_fin_two]
      simp [witnessPlantF]
    rw [htr, hdet]
    simp
  have hcop : IsCoprime obs.stateMat.charpoly witnessPlantF.charpoly := by
    change IsCoprime witnessObsA.charpoly witnessPlantF.charpoly
    rw [hcharA, hcharF]
    refine IsCoprime.prod_left fun i _ ↦ ?_
    set c : ℝ := (![2, 3, 4, 5, 6] : Fin 5 → ℝ) i
    have hne : (1 + c ^ 2 : ℝ) ≠ 0 := by positivity
    let a : ℝ := 1 / (1 + c ^ 2)
    refine ⟨Polynomial.C (-a) * (Polynomial.X - Polynomial.C c), Polynomial.C a, ?_⟩
    rw [map_neg]
    have hid : Polynomial.X ^ 2 + 1 -
        (Polynomial.X - Polynomial.C c) * (Polynomial.X + Polynomial.C c) =
        Polynomial.C (1 + c ^ 2) := by
      simp only [map_add, map_one, map_pow]
      ring
    calc
      -Polynomial.C a * (Polynomial.X - Polynomial.C c) * (Polynomial.X + Polynomial.C c) +
          Polynomial.C a * (Polynomial.X ^ 2 + 1)
        = Polynomial.C a *
            ((Polynomial.X ^ 2 + 1) -
              (Polynomial.X - Polynomial.C c) * (Polynomial.X + Polynomial.C c)) := by ring
      _ = Polynomial.C a * Polynomial.C (1 + c ^ 2) := by rw [hid]
      _ = Polynomial.C (a * (1 + c ^ 2)) := (map_mul _ _ _).symm
      _ = 1 := by rw [one_div_mul_cancel hne, map_one]
  refine ⟨obs, sys, net, obs.h2NormSq_nonneg, rfl, ?_, fun ε hε T x z δ hT hx hz happrox ↦ ?_⟩
  · exact exists_linear_kklImmersion_of_disjointSpectrum obs sys witnessPlantF witnessPlantC
      isOpen_univ Set.univ_nonempty (fun _ ↦ rfl) (fun _ ↦ rfl) hcop
  · exact tendsto_neuralObserver_error_limsup_le obs sys net T δ isOpen_univ hT x z hx hz happrox
      ε hε

end Witnesses

end Papers.arxiv_2310_03187
