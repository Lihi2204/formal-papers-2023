module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhava Srivastava, Kwadwo Antwi-Fordjour,
   Rana D. Parshad, "Exploring unique dynamics in a predator-prey model with generalist predator
   and group defence in prey", arXiv:2306.13666 (v1), https://arxiv.org/abs/2306.13666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definitions for the Generalist Predator–Prey Model with Group Defence

This file defines the ordinary differential equation (ODE) and delay differential equation (DDE)
systems, finite-time blow-up and quenching predicates, equilibria, Jacobian matrices, Hopf
bifurcation threshold, and open dynamical conjectures studied in
Srivastava, Antwi-Fordjour, and Parshad (`arXiv:2306.13666v1`).

## Main declarations

- `preyRhs`, `predatorRhs`, `vectorField`: right-hand side of the non-delayed system
  `\eqref{model}`.
- `IsClassicalSolution`, `IsPositiveSolution`: classical and positive trajectories on `[0, T)`.
- `BlowsUpAt`, `BlowsUpInFiniteTime`: finite-time blow-up (`Definition 1`, lines 140–148).
- `QuenchesAt`, `QuenchesInFiniteTime`: finite-time quenching (`Definition 2`, lines 169–177).
- `IsPreyDelayedSolution`, `IsPredatorDelayedSolution`: trajectories of the prey-delayed system
  `\eqref{delay_model}` and predator-delayed system `\eqref{delay_model1}`.
- `feedbackPreyRhs`, `feedbackPredatorRhs`, `IsFeedbackSolution`: linear feedback control system
  `\eqref{f1model}`.
- `extinctionEq`, `predatorFreeEq`, `interiorEq`, `hopfThreshold`: equilibria `E₀, E₁, E₂` and
  Hopf threshold `C_H` (`Appendix A.1`, `Theorem 8`, `Theorem 9`).
- `jacobianMatrix`, `feedbackJacobianMatrix`: `2 × 2` Jacobian matrices (`Appendix A.2`,
  `\eqref{45}`).
- `BlowUpBoundaryConjecture`, `DelayedBlowUpBoundaryConjecture`, `TwoLimitCyclesConjecture`,
  `BautinBifurcationConjecture`, `CyclicalFoldBifurcationConjecture`: conjectures
  (`Conjectures 1–5`).

## Source correspondence

- `sn-article.tex`, `\eqref{model}` (lines 77–83), `Definition 1` (lines 140–148),
  `Definition 2` (lines 169–177), `\eqref{delay_model}` (lines 399–411),
  `\eqref{delay_model1}` (lines 449–461), `\eqref{f1model}`–`\eqref{48}` (lines 523–553),
  `Conjectures 1–5` (lines 598–608, 657–660, 741–756), and `Appendix A` (lines 1221–1325).

## Formalization notes

See `Papers/arxiv_2306_13666/README.md` (`## Formalization Notes`) for discrepancies in downstream
claims and proofs.
-/

@[expose] public section

namespace Papers.arxiv_2306_13666

open Filter Topology

noncomputable section

/-! ### Non-delayed ODE vector field and solution predicates -/

/-- Prey right-hand side `R X (1 - X / K) - M X Y / (X ^ p + C)` of system `\eqref{model}`
(with delay `τ = 0`). -/
def preyRhs (R K M C p X Y : ℝ) : ℝ :=
  R * X * (1 - X / K) - M * X * Y / (X ^ p + C)

theorem preyRhs_def (R K M C p X Y : ℝ) :
    preyRhs R K M C p X Y = R * X * (1 - X / K) - M * X * Y / (X ^ p + C) := rfl

/-- Predator right-hand side `(D - E / (X + A)) Y ^ 2` of system `\eqref{model}`. -/
def predatorRhs (D E A X Y : ℝ) : ℝ :=
  (D - E / (X + A)) * Y ^ 2

theorem predatorRhs_def (D E A X Y : ℝ) :
    predatorRhs D E A X Y = (D - E / (X + A)) * Y ^ 2 := rfl

/-- Combined vector field `(preyRhs, predatorRhs)` on `ℝ × ℝ` for the non-delayed model
`\eqref{model}`. -/
def vectorField (R K M C D E A p : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (preyRhs R K M C p z.1 z.2, predatorRhs D E A z.1 z.2)

@[simp]
theorem vectorField_fst (R K M C D E A p : ℝ) (z : ℝ × ℝ) :
    (vectorField R K M C D E A p z).1 = preyRhs R K M C p z.1 z.2 := rfl

@[simp]
theorem vectorField_snd (R K M C D E A p : ℝ) (z : ℝ × ℝ) :
    (vectorField R K M C D E A p z).2 = predatorRhs D E A z.1 z.2 := rfl

/-- A pair of functions `(X, Y)` is a classical solution of the non-delayed system `\eqref{model}`
on `[0, T)` if both are differentiable with the prescribed derivatives at every `t ∈ [0, T)`. -/
def IsClassicalSolution (R K M C D E A p T : ℝ) (X Y : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ico 0 T,
    HasDerivAt X (preyRhs R K M C p (X t) (Y t)) t ∧
    HasDerivAt Y (predatorRhs D E A (X t) (Y t)) t

/-- A positive classical solution of the non-delayed system `\eqref{model}` on `[0, T)`,
satisfying `0 < X t` and `0 < Y t` for all `t ∈ [0, T)`. -/
def IsPositiveSolution (R K M C D E A p T : ℝ) (X Y : ℝ → ℝ) : Prop :=
  IsClassicalSolution R K M C D E A p T X Y ∧ ∀ t ∈ Set.Ico 0 T, 0 < X t ∧ 0 < Y t

/-! ### Finite-time blow-up and quenching definitions -/

/-- Finite-time blow-up of `u : ℝ → ℝ` at `T > 0`: `|u t| → +∞` as `t ↗ T`. -/
def BlowsUpAt (u : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ Tendsto (fun t ↦ |u t|) (𝓝[<] T) atTop

/-- `u : ℝ → ℝ` blows up in finite time if there exists `T > 0` such that `BlowsUpAt u T`. -/
def BlowsUpInFiniteTime (u : ℝ → ℝ) : Prop :=
  ∃ T : ℝ, BlowsUpAt u T

/-- Finite-time quenching of `u : ℝ → ℝ` at `T > 0`: `|deriv u t| → +∞` as `t ↗ T`. -/
def QuenchesAt (u : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ Tendsto (fun t ↦ |deriv u t|) (𝓝[<] T) atTop

/-- `u : ℝ → ℝ` quenches in finite time if there exists `T > 0` such that `QuenchesAt u T`. -/
def QuenchesInFiniteTime (u : ℝ → ℝ) : Prop :=
  ∃ T : ℝ, QuenchesAt u T

/-! ### Delayed differential equation models -/

/-- Positive classical solution on `[0, T)` of the prey-delayed system `\eqref{delay_model}`
(`R = K = 1`, gestation delay `τ > 0` in the prey logistic term) with continuous positive history
on `[-τ, 0]`. Using `HasDerivWithinAt` on `[0, T)` enforces the right-hand derivative at `t = 0`
and two-sided `HasDerivAt` at every `t ∈ (0, T)`, matching standard DDE theory with arbitrary
continuous histories. -/
def IsPreyDelayedSolution (M C D E A p τ T : ℝ) (X Y : ℝ → ℝ) : Prop :=
  ContinuousOn X (Set.Icc (-τ) 0) ∧ ContinuousOn Y (Set.Icc (-τ) 0) ∧
  (∀ θ ∈ Set.Icc (-τ) 0, 0 < X θ ∧ 0 < Y θ) ∧
  (∀ t ∈ Set.Ico 0 T, 0 < X t ∧ 0 < Y t) ∧
  (∀ t ∈ Set.Ico 0 T,
    HasDerivWithinAt X (X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C)) (Set.Ico 0 T) t ∧
    HasDerivWithinAt Y (predatorRhs D E A (X t) (Y t)) (Set.Ico 0 T) t)

/-- Positive classical solution on `[0, T)` of the predator-delayed system `\eqref{delay_model1}`
(`R = K = 1`, gestation delay `τ > 0` in the predator reproduction term `D * Y (t - τ) ^ 2`) with
continuous positive history on `[-τ, 0]`. -/
def IsPredatorDelayedSolution (M C D E A p τ T : ℝ) (X Y : ℝ → ℝ) : Prop :=
  ContinuousOn X (Set.Icc (-τ) 0) ∧ ContinuousOn Y (Set.Icc (-τ) 0) ∧
  (∀ θ ∈ Set.Icc (-τ) 0, 0 < X θ ∧ 0 < Y θ) ∧
  (∀ t ∈ Set.Ico 0 T, 0 < X t ∧ 0 < Y t) ∧
  (∀ t ∈ Set.Ico 0 T,
    HasDerivWithinAt X (preyRhs 1 1 M C p (X t) (Y t)) (Set.Ico 0 T) t ∧
    HasDerivWithinAt Y (D * Y (t - τ) ^ 2 - E / (X t + A) * Y t ^ 2) (Set.Ico 0 T) t)

/-! ### Linear feedback control model -/

/-- Prey right-hand side with linear feedback control `- u * (X - Xstar)` in `\eqref{f1model}`
(for `τ = 0`). -/
def feedbackPreyRhs (M C p u Xstar X Y : ℝ) : ℝ :=
  preyRhs 1 1 M C p X Y - u * (X - Xstar)

theorem feedbackPreyRhs_def (M C p u Xstar X Y : ℝ) :
    feedbackPreyRhs M C p u Xstar X Y = preyRhs 1 1 M C p X Y - u * (X - Xstar) := rfl

/-- Predator right-hand side with linear feedback control `- u * (Y - Ystar)` in `\eqref{f1model}`.
-/
def feedbackPredatorRhs (D E A u Ystar X Y : ℝ) : ℝ :=
  predatorRhs D E A X Y - u * (Y - Ystar)

theorem feedbackPredatorRhs_def (D E A u Ystar X Y : ℝ) :
    feedbackPredatorRhs D E A u Ystar X Y = predatorRhs D E A X Y - u * (Y - Ystar) := rfl

/-- Positive classical solution on `[0, T)` of the non-delayed linear feedback control system
`\eqref{f1model}` (`τ = 0`). -/
def IsFeedbackSolution (M C D E A p u Xstar Ystar T : ℝ) (X Y : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ico 0 T, 0 < X t ∧ 0 < Y t) ∧
  (∀ t ∈ Set.Ico 0 T,
    HasDerivAt X (feedbackPreyRhs M C p u Xstar (X t) (Y t)) t ∧
    HasDerivAt Y (feedbackPredatorRhs D E A u Ystar (X t) (Y t)) t)

/-- Positive classical solution on `[0, T)` of the delayed linear feedback control system
`\eqref{f1model}` (`τ > 0`) with continuous positive history on `[-τ, 0]`. -/
def IsDelayedFeedbackSolution (M C D E A p u τ Xstar Ystar T : ℝ) (X Y : ℝ → ℝ) : Prop :=
  ContinuousOn X (Set.Icc (-τ) 0) ∧ ContinuousOn Y (Set.Icc (-τ) 0) ∧
  (∀ θ ∈ Set.Icc (-τ) 0, 0 < X θ ∧ 0 < Y θ) ∧
  (∀ t ∈ Set.Ico 0 T, 0 < X t ∧ 0 < Y t) ∧
  (∀ t ∈ Set.Ico 0 T,
    HasDerivWithinAt X
      (X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C) - u * (X t - Xstar))
      (Set.Ico 0 T) t ∧
    HasDerivWithinAt Y (feedbackPredatorRhs D E A u Ystar (X t) (Y t)) (Set.Ico 0 T) t)

/-- Characteristic frequency conditions `\eqref{48}` for pure imaginary roots `λ = i ω₀` of the
delayed feedback control system `\eqref{f1model}`. -/
def feedbackDelayCharEq (M C D E A p u τ ω : ℝ) : Prop :=
  let Xstar := E / D - A
  let Ystar := (1 - Xstar) * (Xstar ^ p + C) / M
  let A11 := M * p * Ystar * Xstar ^ p / (Xstar ^ p + C) ^ 2
  let A12 := M * Xstar / (Xstar ^ p + C)
  let A21 := D ^ 2 * Ystar ^ 2 / E
  u ^ 2 - A11 * u + A12 * A21 + Xstar * u * Real.cos (ω * τ) - ω ^ 2 +
    Xstar * ω * Real.sin (ω * τ) = 0 ∧
  (2 * u - A11) * ω + Xstar * ω * Real.cos (ω * τ) - Xstar * u * Real.sin (ω * τ) > 0

theorem feedbackDelayCharEq_def (M C D E A p u τ ω : ℝ) :
    feedbackDelayCharEq M C D E A p u τ ω ↔
      let Xstar := E / D - A
      let Ystar := (1 - Xstar) * (Xstar ^ p + C) / M
      let A11 := M * p * Ystar * Xstar ^ p / (Xstar ^ p + C) ^ 2
      let A12 := M * Xstar / (Xstar ^ p + C)
      let A21 := D ^ 2 * Ystar ^ 2 / E
      u ^ 2 - A11 * u + A12 * A21 + Xstar * u * Real.cos (ω * τ) - ω ^ 2 +
        Xstar * ω * Real.sin (ω * τ) = 0 ∧
      (2 * u - A11) * ω + Xstar * ω * Real.cos (ω * τ) - Xstar * u * Real.sin (ω * τ) > 0 :=
  Iff.rfl

/-! ### Equilibria, Hopf threshold, and Jacobian matrices -/

/-- Extinction equilibrium `E₀ = (0, 0)`. -/
def extinctionEq : ℝ × ℝ := (0, 0)

/-- Predator-free (axial) equilibrium `E₁ = (K, 0)`. -/
def predatorFreeEq (K : ℝ) : ℝ × ℝ := (K, 0)

/-- Interior equilibrium prey coordinate `X* = E / D - A`. -/
def interiorPreyEq (D E A : ℝ) : ℝ :=
  E / D - A

theorem interiorPreyEq_def (D E A : ℝ) : interiorPreyEq D E A = E / D - A := rfl

/-- Interior equilibrium predator coordinate `Y* = R (1 - X* / K) ((X*)^p + C) / M`. -/
def interiorPredatorEq (R K M C D E A p : ℝ) : ℝ :=
  R * (1 - interiorPreyEq D E A / K) * (interiorPreyEq D E A ^ p + C) / M

theorem interiorPredatorEq_def (R K M C D E A p : ℝ) :
    interiorPredatorEq R K M C D E A p =
      R * (1 - interiorPreyEq D E A / K) * (interiorPreyEq D E A ^ p + C) / M := rfl

/-- Interior coexistence equilibrium `E₂ = (X*, Y*)` of system `\eqref{model}`. -/
def interiorEq (R K M C D E A p : ℝ) : ℝ × ℝ :=
  (interiorPreyEq D E A, interiorPredatorEq R K M C D E A p)

@[simp]
theorem interiorEq_fst (R K M C D E A p : ℝ) :
    (interiorEq R K M C D E A p).1 = interiorPreyEq D E A := rfl

@[simp]
theorem interiorEq_snd (R K M C D E A p : ℝ) :
    (interiorEq R K M C D E A p).2 = interiorPredatorEq R K M C D E A p := rfl

/-- Parametric restrictions `\eqref{res}` of `Theorem 3.2` of Patra et al. (2022)
(`sn-article.tex`, lines 101–107). -/
def SatisfiesPatraBoundednessCond (R K M C D E A p : ℝ) : Prop :=
  let Xstar := interiorPreyEq D E A
  let Ystar := interiorPredatorEq R K M C D E A p
  min M E < D * Xstar / (Xstar ^ p + C) ∧
  D - E / (Xstar + A) < D / M * (Xstar / Ystar) ^ 2

theorem SatisfiesPatraBoundednessCond_def (R K M C D E A p : ℝ) :
    SatisfiesPatraBoundednessCond R K M C D E A p ↔
      let Xstar := interiorPreyEq D E A
      let Ystar := interiorPredatorEq R K M C D E A p
      min M E < D * Xstar / (Xstar ^ p + C) ∧
      D - E / (Xstar + A) < D / M * (Xstar / Ystar) ^ 2 :=
  Iff.rfl

/-- Critical Hopf bifurcation threshold `C_H` for the environmental protection parameter `C`
around the interior equilibrium `E₂` (`Theorem 8` and `Theorem 9`). -/
def hopfThreshold (K D E A p : ℝ) : ℝ :=
  ((E / D - A) ^ p * (A * D * p + A * D + D * K * p - E * p - E)) / (E - A * D)

theorem hopfThreshold_def (K D E A p : ℝ) :
    hopfThreshold K D E A p =
      ((E / D - A) ^ p * (A * D * p + A * D + D * K * p - E * p - E)) / (E - A * D) := rfl

/-- `2 × 2` Jacobian matrix `J(X, Y)` of the non-delayed vector field `\eqref{model}`
(`Appendix A.2`, lines 1241–1249). -/
def jacobianMatrix (R K M C D E A p X Y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => M * Y * ((p - 1) * X ^ p - C) / (C + X ^ p) ^ 2 - 2 * R * X / K + R
    | 0, 1 => -(M * X / (C + X ^ p))
    | 1, 0 => E * Y ^ 2 / (A + X) ^ 2
    | 1, 1 => 2 * Y * (D - E / (A + X))

@[simp]
theorem jacobianMatrix_zero_zero (R K M C D E A p X Y : ℝ) :
    jacobianMatrix R K M C D E A p X Y 0 0 =
      M * Y * ((p - 1) * X ^ p - C) / (C + X ^ p) ^ 2 - 2 * R * X / K + R := rfl

@[simp]
theorem jacobianMatrix_zero_one (R K M C D E A p X Y : ℝ) :
    jacobianMatrix R K M C D E A p X Y 0 1 = -(M * X / (C + X ^ p)) := rfl

@[simp]
theorem jacobianMatrix_one_zero (R K M C D E A p X Y : ℝ) :
    jacobianMatrix R K M C D E A p X Y 1 0 = E * Y ^ 2 / (A + X) ^ 2 := rfl

@[simp]
theorem jacobianMatrix_one_one (R K M C D E A p X Y : ℝ) :
    jacobianMatrix R K M C D E A p X Y 1 1 = 2 * Y * (D - E / (A + X)) := rfl

/-- `2 × 2` Jacobian matrix `J_u(X, Y)` of the non-delayed linear feedback control system
`\eqref{f1model}` (`τ = 0`). -/
def feedbackJacobianMatrix (M C D E A p u X Y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianMatrix 1 1 M C D E A p X Y - u • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem feedbackJacobianMatrix_def (M C D E A p u X Y : ℝ) :
    feedbackJacobianMatrix M C D E A p u X Y =
      jacobianMatrix 1 1 M C D E A p X Y - u • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-! ### Conjectures stated in Sections 5 and 6 -/

/-- Formal statement of `Conjecture 1` (`\ref{ode_blowup}`, lines 598–608) for the non-delayed
system `\eqref{model}` with `R = K = 1`. -/
def BlowUpBoundaryConjecture : Prop :=
  ∀ (M C D E A p δ₁ X₀ Y₀ : ℝ),
    0 < M → 0 < C → 0 < D → 0 < E → 0 < A → 1 ≤ p → 0 < δ₁ →
    0 < X₀ → 0 < Y₀ →
    0 < E / (D - δ₁) - A →
    1 / (δ₁ * |Y₀|) < Real.log (|X₀| / (E / (D - δ₁) - A)) →
    ∃ (X Y : ℝ → ℝ) (T : ℝ),
      X 0 = X₀ ∧ Y 0 = Y₀ ∧
      IsPositiveSolution 1 1 M C D E A p T X Y ∧
      BlowsUpAt Y T ∧
      T ≤ 1 / (δ₁ * |Y₀|)

/-- Formal statement of `Conjecture 2` (`\ref{con:delay_ode_blowup}`, lines 657–660) for the
prey-delayed system `\eqref{delay_model}`. -/
def DelayedBlowUpBoundaryConjecture : Prop :=
  ∀ (M C D E A p τ δ₁ : ℝ) (φ₁ φ₂ : ℝ → ℝ),
    0 < M → 0 < C → 0 < D → 0 < E → 0 < A → 1 ≤ p → 0 < τ → 0 < δ₁ →
    ContinuousOn φ₁ (Set.Icc (-τ) 0) → ContinuousOn φ₂ (Set.Icc (-τ) 0) →
    (∀ θ ∈ Set.Icc (-τ) 0, 0 < φ₁ θ ∧ 0 < φ₂ θ) →
    0 < E / (D - δ₁) - A →
    1 / (δ₁ * |φ₂ 0|) < Real.log (|φ₁ 0| / (E / (D - δ₁) - A)) →
    ∃ (X Y : ℝ → ℝ) (T : ℝ),
      (∀ θ ∈ Set.Icc (-τ) 0, X θ = φ₁ θ ∧ Y θ = φ₂ θ) ∧
      IsPreyDelayedSolution M C D E A p τ T X Y ∧
      BlowsUpAt Y T

/-- A non-constant periodic orbit of period `ω > 0` in `(0, ∞)²` for the non-delayed system
`\eqref{model}`. -/
def IsPositivePeriodicOrbit (R K M C D E A p ω : ℝ) (X Y : ℝ → ℝ) : Prop :=
  0 < ω ∧
  (∀ t : ℝ, 0 < X t ∧ 0 < Y t) ∧
  (∀ t : ℝ, HasDerivAt X (preyRhs R K M C p (X t) (Y t)) t ∧
    HasDerivAt Y (predatorRhs D E A (X t) (Y t)) t) ∧
  (∀ t : ℝ, X (t + ω) = X t ∧ Y (t + ω) = Y t) ∧
  ∃ t : ℝ, (X t, Y t) ≠ (X 0, Y 0)

/-- `Conjecture 3` (`\ref{con3}`, lines 741–743): existence of single-parameter regimes (varying
`C`) in which system `\eqref{model}` possesses at least two distinct concurrent limit cycles. -/
def TwoLimitCyclesConjecture : Prop :=
  ∃ (R K M D E A p C : ℝ),
    0 < R ∧ 0 < K ∧ 0 < M ∧ 0 < C ∧ 0 < D ∧ 0 < E ∧ 0 < A ∧ 1 ≤ p ∧
    ∃ (ω₁ ω₂ : ℝ) (X₁ Y₁ X₂ Y₂ : ℝ → ℝ),
      IsPositivePeriodicOrbit R K M C D E A p ω₁ X₁ Y₁ ∧
      IsPositivePeriodicOrbit R K M C D E A p ω₂ X₂ Y₂ ∧
      ∀ t : ℝ, (X₁ t, Y₁ t) ≠ (X₂ 0, Y₂ 0)

/-- `Conjecture 4` (`\ref{con4}`, lines 747–749): existence of two-parameter regimes `(D, C)`
exhibiting a Bautin (generalized Hopf) bifurcation point where `C = C_H` and nearby parameters
support two concurrent limit cycles. -/
def BautinBifurcationConjecture : Prop :=
  ∃ (R K M E A p D₀ C₀ : ℝ),
    0 < R ∧ 0 < K ∧ 0 < M ∧ 0 < C₀ ∧ 0 < D₀ ∧ 0 < E ∧ 0 < A ∧ 1 ≤ p ∧
    A * D₀ < E ∧ E < D₀ * (A + K) ∧
    C₀ = hopfThreshold K D₀ E A p ∧
    ∀ ε > 0, ∃ (D C : ℝ), |D - D₀| < ε ∧ |C - C₀| < ε ∧ 0 < D ∧ 0 < C ∧
      ∃ (ω₁ ω₂ : ℝ) (X₁ Y₁ X₂ Y₂ : ℝ → ℝ),
        IsPositivePeriodicOrbit R K M C D E A p ω₁ X₁ Y₁ ∧
        IsPositivePeriodicOrbit R K M C D E A p ω₂ X₂ Y₂ ∧
        ∀ t : ℝ, (X₁ t, Y₁ t) ≠ (X₂ 0, Y₂ 0)

/-- `Conjecture 5` (`\ref{con5}`, lines 754–756): existence of a cyclical fold (limit point cycle)
bifurcation parameter threshold `D_c` across which two concurrent limit cycles coalesce and
disappear. -/
def CyclicalFoldBifurcationConjecture : Prop :=
  ∃ (R K M C E A p Dc : ℝ),
    0 < R ∧ 0 < K ∧ 0 < M ∧ 0 < C ∧ 0 < Dc ∧ 0 < E ∧ 0 < A ∧ 1 ≤ p ∧
    ∀ ε > 0, ∃ D₁ ∈ Set.Ioo (Dc - ε) (Dc + ε), ∃ D₂ ∈ Set.Ioo (Dc - ε) (Dc + ε),
      0 < D₁ ∧ 0 < D₂ ∧
      (∃ (ω₁ ω₂ : ℝ) (X₁ Y₁ X₂ Y₂ : ℝ → ℝ),
        IsPositivePeriodicOrbit R K M C D₁ E A p ω₁ X₁ Y₁ ∧
        IsPositivePeriodicOrbit R K M C D₁ E A p ω₂ X₂ Y₂ ∧
        ∀ t : ℝ, (X₁ t, Y₁ t) ≠ (X₂ 0, Y₂ 0)) ∧
      ¬ ∃ (ω : ℝ) (X Y : ℝ → ℝ), IsPositivePeriodicOrbit R K M C D₂ E A p ω X Y

end

end Papers.arxiv_2306_13666
