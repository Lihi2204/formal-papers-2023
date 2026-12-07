module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yin, Bayu Jayawardhana, Stephan Trenn,
   "Contraction analysis of time-varying DAE systems via auxiliary ODE systems",
   arXiv:2312.06180 (v1), https://arxiv.org/abs/2312.06180. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Core Definitions: Time-Varying and Time-Invariant DAEs, Variational Systems, and Observers

Defines the shared mathematical objects and stability predicates across Sections II–IV of Yin,
Jayawardhana, and Trenn (*Contraction analysis of time-varying DAE systems via auxiliary ODE
systems*, arXiv:2312.06180v1):

1. **Time-varying index-1 DAE systems and contraction**:
   semi-explicit nonlinear time-varying DAEs $\dot{w} = f(t, w, z)$, $0 = g(t, w, z)$
   (`TimeVaryingDAE`), admissible initial conditions (`TimeVaryingDAE.IsAdmissibleInit`),
   classical solutions (`TimeVaryingDAE.IsSolution`), partial Jacobian matrices (`jacFw`, `jacFz`,
   `jacGw`, `jacGz`, `jacGt`), the index-1 condition (`TimeVaryingDAE.IsIndexOne`), and $\ell^p$
   contraction (`TimeVaryingDAE.IsContracting`, `TimeVaryingDAE.IsContractingOn`).
2. **Variational DAE systems and UGES**:
   linear time-varying variational DAE solutions (`IsVariationalDAESolution`), variational
   solutions along a trajectory (`TimeVaryingDAE.IsVariationalSolutionAlong`), uniform global
   exponential stability (`TimeVaryingDAE.IsVariationalUGES`), and the reduced variational matrix
   (`reducedVariationalMatrix`).
3. **Time-invariant DAE systems and equilibria (Eq. (47), Section IV-B)**:
   autonomous DAEs (`TimeInvariantDAE`), embedding into `TimeVaryingDAE`
   (`TimeInvariantDAE.toTimeVaryingDAE`), and equilibria (`TimeInvariantDAE.IsEquilibrium`).
4. **Time-varying ODE plants and state observers (Eq. (51), Section IV-C)**:
   time-varying ODE systems with outputs (`TimeVaryingPlant`, `TimeVaryingPlant.IsSolution`),
   state observers (`TimeVaryingObserver`), and their embedding as time-varying DAE systems
   (`TimeVaryingObserver.toDAE`).

## Main declarations

* `Papers.arxiv_2312_06180.TimeVaryingDAE`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.IsAdmissibleInit`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.IsSolution`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.jacFw`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.jacFz`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.jacGw`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.jacGz`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.jacGt`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.IsIndexOne`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.IsContracting`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.IsContractingOn`.
* `Papers.arxiv_2312_06180.IsVariationalDAESolution`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.IsVariationalSolutionAlong`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.IsVariationalUGES`,
  `Papers.arxiv_2312_06180.reducedVariationalMatrix`.
* `Papers.arxiv_2312_06180.TimeInvariantDAE`,
  `Papers.arxiv_2312_06180.TimeInvariantDAE.toTimeVaryingDAE`,
  `Papers.arxiv_2312_06180.TimeInvariantDAE.IsEquilibrium`.
* `Papers.arxiv_2312_06180.TimeVaryingPlant`,
  `Papers.arxiv_2312_06180.TimeVaryingPlant.IsSolution`,
  `Papers.arxiv_2312_06180.TimeVaryingObserver`,
  `Papers.arxiv_2312_06180.TimeVaryingObserver.toDAE`.

## Source correspondence

* `ieeecolor.tex` (`arXiv:2312.06180v1`):
  - System Eq. (1), initial constraint Eq. (2), Definition II.1 (Eq. (3)),
    variational system Eq. (4), Definition II.2 (Eq. (5)), and reduced system
    Eq. (6) (lines 113–192).
  - Time-invariant DAE Eq. (47) and variational system Eq. (48) (lines 982–996).
  - Time-varying ODE plant Eq. (51), observer Eq. (52), and error bound Eq. (53)
    (lines 1110–1134).

## Formalization Notes

None in definitions.
-/

public section

namespace Papers.arxiv_2312_06180

open Filter Function Matrix Set
open scoped ENNReal NNReal Topology

/-! ### 1. Time-varying index-1 DAE systems and contraction -/

/-- A semi-explicit nonlinear time-varying differential-algebraic equation (DAE) system
$\dot{w} = f(t, w, z)$, $0 = g(t, w, z)$ with differential state
$w(t) \in \mathbb{R}^n$ and algebraic state $z(t) \in \mathbb{R}^m$. -/
@[ext]
structure TimeVaryingDAE (n m : Type*) where
  /-- The differential vector field $f : \mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^m \to
  \mathbb{R}^n$ governing $\dot{w} = f(t, w, z)$. -/
  f : ℝ → (n → ℝ) → (m → ℝ) → (n → ℝ)
  /-- The algebraic constraint map $g : \mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^m \to
  \mathbb{R}^m$ defining the constraint manifold $0 = g(t, w, z)$. -/
  g : ℝ → (n → ℝ) → (m → ℝ) → (m → ℝ)

section BasicDAE
variable {n m : Type*}

/-- An initial state pair $(w_0, z_0)$ at initial time $t_0$ is **admissible**
for a time-varying DAE system if it lies on the constraint manifold $g(t_0, w_0, z_0) = 0$. -/
def TimeVaryingDAE.IsAdmissibleInit (sys : TimeVaryingDAE n m) (t₀ : ℝ) (w₀ : n → ℝ)
    (z₀ : m → ℝ) : Prop :=
  sys.g t₀ w₀ z₀ = 0

/-- Definitional unfolding of `TimeVaryingDAE.IsAdmissibleInit`. -/
theorem TimeVaryingDAE.isAdmissibleInit_def (sys : TimeVaryingDAE n m) (t₀ : ℝ) (w₀ : n → ℝ)
    (z₀ : m → ℝ) :
    sys.IsAdmissibleInit t₀ w₀ z₀ = (sys.g t₀ w₀ z₀ = 0) := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.isAdmissibleInit_iff (sys : TimeVaryingDAE n m) (t₀ : ℝ) (w₀ : n → ℝ)
    (z₀ : m → ℝ) :
    sys.IsAdmissibleInit t₀ w₀ z₀ ↔ sys.g t₀ w₀ z₀ = 0 := by exact Iff.rfl

/-- A pair of trajectories $(w, z)$ is a classical **solution** of `sys : TimeVaryingDAE n m` on
$[t_0, \infty)$ if $\dot{w}(t) = f(t, w(t), z(t))$ and $g(t, w(t), z(t)) = 0$ hold for all
$t \ge t_0$. -/
def TimeVaryingDAE.IsSolution (sys : TimeVaryingDAE n m) (t₀ : ℝ) (w : ℝ → n → ℝ)
    (z : ℝ → m → ℝ) : Prop :=
  ∀ t ≥ t₀, HasDerivAt w (sys.f t (w t) (z t)) t ∧ sys.g t (w t) (z t) = 0

/-- Definitional unfolding of `TimeVaryingDAE.IsSolution`. -/
theorem TimeVaryingDAE.isSolution_def (sys : TimeVaryingDAE n m) (t₀ : ℝ) (w : ℝ → n → ℝ)
    (z : ℝ → m → ℝ) :
    sys.IsSolution t₀ w z =
      (∀ t ≥ t₀, HasDerivAt w (sys.f t (w t) (z t)) t ∧ sys.g t (w t) (z t) = 0) := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.isSolution_iff (sys : TimeVaryingDAE n m) (t₀ : ℝ) (w : ℝ → n → ℝ)
    (z : ℝ → m → ℝ) :
    sys.IsSolution t₀ w z ↔
      ∀ t ≥ t₀, HasDerivAt w (sys.f t (w t) (z t)) t ∧ sys.g t (w t) (z t) = 0 := by
  exact Iff.rfl

/-- Evaluating a DAE solution at the initial time $t_0$ yields an admissible initial condition
$g(t_0, w(t_0), z(t_0)) = 0$. -/
theorem TimeVaryingDAE.isAdmissibleInit_of_isSolution {sys : TimeVaryingDAE n m} {t₀ : ℝ}
    {w : ℝ → n → ℝ} {z : ℝ → m → ℝ} (h : sys.IsSolution t₀ w z) :
    sys.IsAdmissibleInit t₀ (w t₀) (z t₀) := by
  exact (h t₀ le_rfl).2

end BasicDAE

section PartialJacobians
variable {n m : Type*}

/-- Partial Jacobian matrix $\frac{\partial f}{\partial w}(t, w, z) \in \mathbb{R}^{n \times n}$
of the differential vector field with respect to $w$. -/
noncomputable def TimeVaryingDAE.jacFw [Fintype n] [DecidableEq n] (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) : Matrix n n ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ sys.f t w' z) w).toLinearMap

/-- Definitional unfolding of `TimeVaryingDAE.jacFw`. -/
theorem TimeVaryingDAE.jacFw_def [Fintype n] [DecidableEq n] (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.jacFw t w z =
      LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ sys.f t w' z) w).toLinearMap := by rfl

/-- Partial Jacobian matrix $\frac{\partial f}{\partial z}(t, w, z) \in \mathbb{R}^{n \times m}$
of the differential vector field with respect to $z$. -/
noncomputable def TimeVaryingDAE.jacFz [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) : Matrix n m ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ sys.f t w z') z).toLinearMap

/-- Definitional unfolding of `TimeVaryingDAE.jacFz`. -/
theorem TimeVaryingDAE.jacFz_def [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.jacFz t w z =
      LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ sys.f t w z') z).toLinearMap := by rfl

/-- Partial Jacobian matrix $\frac{\partial g}{\partial w}(t, w, z) \in \mathbb{R}^{m \times n}$
of the algebraic constraint map with respect to $w$. -/
noncomputable def TimeVaryingDAE.jacGw [Fintype n] [DecidableEq n] (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) : Matrix m n ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ sys.g t w' z) w).toLinearMap

/-- Definitional unfolding of `TimeVaryingDAE.jacGw`. -/
theorem TimeVaryingDAE.jacGw_def [Fintype n] [DecidableEq n] (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.jacGw t w z =
      LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ sys.g t w' z) w).toLinearMap := by rfl

/-- Partial Jacobian matrix $\frac{\partial g}{\partial z}(t, w, z) \in \mathbb{R}^{m \times m}$
of the algebraic constraint map with respect to $z$. -/
noncomputable def TimeVaryingDAE.jacGz [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) : Matrix m m ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ sys.g t w z') z).toLinearMap

/-- Definitional unfolding of `TimeVaryingDAE.jacGz`. -/
theorem TimeVaryingDAE.jacGz_def [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.jacGz t w z =
      LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ sys.g t w z') z).toLinearMap := by rfl

/-- Partial time-derivative vector $\frac{\partial g}{\partial t}(t, w, z) \in \mathbb{R}^m$ of
the algebraic constraint map with respect to $t$. -/
noncomputable def TimeVaryingDAE.jacGt (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) : m → ℝ :=
  deriv (fun s ↦ sys.g s w z) t

/-- Definitional unfolding of `TimeVaryingDAE.jacGt`. -/
theorem TimeVaryingDAE.jacGt_def (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.jacGt t w z = deriv (fun s ↦ sys.g s w z) t := by rfl

/-- A time-varying DAE system is of **index 1** if the partial Jacobian matrix
$\frac{\partial g}{\partial z}(t, w, z)$ is nonsingular for all $t \ge 0$, $w$, and $z$. -/
def TimeVaryingDAE.IsIndexOne [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m) : Prop :=
  ∀ t ≥ 0, ∀ w z, IsUnit (sys.jacGz t w z).det

/-- Definitional unfolding of `TimeVaryingDAE.IsIndexOne`. -/
theorem TimeVaryingDAE.isIndexOne_def [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m) :
    sys.IsIndexOne = (∀ t ≥ 0, ∀ w z, IsUnit (sys.jacGz t w z).det) := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.isIndexOne_iff [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m) :
    sys.IsIndexOne ↔ ∀ t ≥ 0, ∀ w z, IsUnit (sys.jacGz t w z).det := by exact Iff.rfl

end PartialJacobians

section Contraction
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Contracting time-varying DAE system** with respect to the
$\ell^p$ norm from initial time $t_0$: there exist constants $c > 0$ and $\alpha > 0$ such that
for any two solutions $W_1 = (w_1, z_1)$ and $W_2 = (w_2, z_2)$ on $[t_0, \infty)$,
$\|W_1(t) - W_2(t)\|_p \le c e^{-\alpha t} \|W_1(t_0) - W_2(t_0)\|_p$ for all $t \ge t_0$. -/
def TimeVaryingDAE.IsContracting (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) (t₀ : ℝ) : Prop :=
  ∃ c > 0, ∃ α > 0, ∀ w₁ z₁ w₂ z₂,
    sys.IsSolution t₀ w₁ z₁ → sys.IsSolution t₀ w₂ z₂ → ∀ t ≥ t₀,
      ‖WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ ≤
        c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖

/-- Definitional unfolding of `TimeVaryingDAE.IsContracting`. -/
theorem TimeVaryingDAE.isContracting_def (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) (t₀ : ℝ) :
    sys.IsContracting p t₀ =
      (∃ c > 0, ∃ α > 0, ∀ w₁ z₁ w₂ z₂,
        sys.IsSolution t₀ w₁ z₁ → sys.IsSolution t₀ w₂ z₂ → ∀ t ≥ t₀,
          ‖WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ ≤
            c * Real.exp (-α * t) *
              ‖WithLp.toLp p (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖) := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.isContracting_iff (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) (t₀ : ℝ) :
    sys.IsContracting p t₀ ↔
      ∃ c > 0, ∃ α > 0, ∀ w₁ z₁ w₂ z₂,
        sys.IsSolution t₀ w₁ z₁ → sys.IsSolution t₀ w₂ z₂ → ∀ t ≥ t₀,
          ‖WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ ≤
            c * Real.exp (-α * t) *
              ‖WithLp.toLp p (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖ := by exact Iff.rfl

/-- **Local contraction on a state-constraint set $W \times Z$** (Section IV-B, lines 995–1010):
there exist constants $c > 0$ and $\alpha > 0$ such that any two solutions $(w_1, z_1)$ and
$(w_2, z_2)$ on $[t_0, \infty)$ remaining inside $W \times Z$ satisfy
$\|W_1(t) - W_2(t)\|_p \le c e^{-\alpha t} \|W_1(t_0) - W_2(t_0)\|_p$ for all $t \ge t_0$. -/
def TimeVaryingDAE.IsContractingOn (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) (t₀ : ℝ)
    (W : Set (n → ℝ)) (Z : Set (m → ℝ)) : Prop :=
  ∃ c > 0, ∃ α > 0, ∀ w₁ z₁ w₂ z₂,
    sys.IsSolution t₀ w₁ z₁ → (∀ t ≥ t₀, w₁ t ∈ W ∧ z₁ t ∈ Z) →
    sys.IsSolution t₀ w₂ z₂ → (∀ t ≥ t₀, w₂ t ∈ W ∧ z₂ t ∈ Z) → ∀ t ≥ t₀,
      ‖WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ ≤
        c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖

/-- Definitional unfolding of `TimeVaryingDAE.IsContractingOn`. -/
theorem TimeVaryingDAE.isContractingOn_def (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) (t₀ : ℝ)
    (W : Set (n → ℝ)) (Z : Set (m → ℝ)) :
    sys.IsContractingOn p t₀ W Z =
      (∃ c > 0, ∃ α > 0, ∀ w₁ z₁ w₂ z₂,
        sys.IsSolution t₀ w₁ z₁ → (∀ t ≥ t₀, w₁ t ∈ W ∧ z₁ t ∈ Z) →
        sys.IsSolution t₀ w₂ z₂ → (∀ t ≥ t₀, w₂ t ∈ W ∧ z₂ t ∈ Z) → ∀ t ≥ t₀,
          ‖WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ ≤
            c * Real.exp (-α * t) *
              ‖WithLp.toLp p (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖) := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.isContractingOn_iff (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) (t₀ : ℝ)
    (W : Set (n → ℝ)) (Z : Set (m → ℝ)) :
    sys.IsContractingOn p t₀ W Z ↔
      ∃ c > 0, ∃ α > 0, ∀ w₁ z₁ w₂ z₂,
        sys.IsSolution t₀ w₁ z₁ → (∀ t ≥ t₀, w₁ t ∈ W ∧ z₁ t ∈ Z) →
        sys.IsSolution t₀ w₂ z₂ → (∀ t ≥ t₀, w₂ t ∈ W ∧ z₂ t ∈ Z) → ∀ t ≥ t₀,
          ‖WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ ≤
            c * Real.exp (-α * t) *
              ‖WithLp.toLp p (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖ := by exact Iff.rfl

/-- Equivalence of `TimeVaryingDAE.IsContracting` with the elapsed-time exponential bound
$c e^{-\alpha (t - t_0)}$ via absorption of $e^{\pm \alpha t_0}$ into the prefactor $c > 0$. -/
theorem TimeVaryingDAE.isContracting_iff_sub_initTime (sys : TimeVaryingDAE n m) (p : ℝ≥0∞)
    (t₀ : ℝ) :
    sys.IsContracting p t₀ ↔
      ∃ c > 0, ∃ α > 0, ∀ w₁ z₁ w₂ z₂,
        sys.IsSolution t₀ w₁ z₁ → sys.IsSolution t₀ w₂ z₂ → ∀ t ≥ t₀,
          ‖WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ ≤
            c * Real.exp (-α * (t - t₀)) *
              ‖WithLp.toLp p (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖ := by
  constructor
  · rintro ⟨c, hc, α, hα, hbound⟩
    refine ⟨c * Real.exp (-α * t₀), mul_pos hc (Real.exp_pos _), α, hα,
      fun w₁ z₁ w₂ z₂ h₁ h₂ t ht ↦ ?_⟩
    have hexp : c * Real.exp (-α * t₀) * Real.exp (-α * (t - t₀)) = c * Real.exp (-α * t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hexp]
    exact hbound w₁ z₁ w₂ z₂ h₁ h₂ t ht
  · rintro ⟨c, hc, α, hα, hbound⟩
    refine ⟨c * Real.exp (α * t₀), mul_pos hc (Real.exp_pos _), α, hα,
      fun w₁ z₁ w₂ z₂ h₁ h₂ t ht ↦ ?_⟩
    have hexp : c * Real.exp (α * t₀) * Real.exp (-α * t) =
        c * Real.exp (-α * (t - t₀)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hexp]
    exact hbound w₁ z₁ w₂ z₂ h₁ h₂ t ht

end Contraction

/-! ### 2. Variational DAE system, UGES, and reduced variational matrix -/

section VariationalDAE
variable {n m : Type*}

/-- A pair of trajectories $(\xi, \nu)$ is a solution of the linear time-varying **variational DAE
system** $\dot{\xi}(t) = A(t)\xi(t) + B(t)\nu(t)$, $0 = E(t)\xi(t) + F(t)\nu(t)$ on
$[t_0, \infty)$. -/
def IsVariationalDAESolution [Fintype n] [Fintype m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (t₀ : ℝ) (ξ : ℝ → n → ℝ) (ν : ℝ → m → ℝ) : Prop :=
  ∀ t ≥ t₀, HasDerivAt ξ (A t *ᵥ ξ t + B t *ᵥ ν t) t ∧ E t *ᵥ ξ t + F t *ᵥ ν t = 0

/-- Definitional unfolding of `IsVariationalDAESolution`. -/
theorem isVariationalDAESolution_def [Fintype n] [Fintype m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (t₀ : ℝ) (ξ : ℝ → n → ℝ) (ν : ℝ → m → ℝ) :
    IsVariationalDAESolution A B E F t₀ ξ ν =
      (∀ t ≥ t₀, HasDerivAt ξ (A t *ᵥ ξ t + B t *ᵥ ν t) t ∧
        E t *ᵥ ξ t + F t *ᵥ ν t = 0) := by rfl

@[simp, grind =]
theorem isVariationalDAESolution_iff [Fintype n] [Fintype m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (t₀ : ℝ) (ξ : ℝ → n → ℝ) (ν : ℝ → m → ℝ) :
    IsVariationalDAESolution A B E F t₀ ξ ν ↔
      ∀ t ≥ t₀, HasDerivAt ξ (A t *ᵥ ξ t + B t *ᵥ ν t) t ∧
        E t *ᵥ ξ t + F t *ᵥ ν t = 0 := by exact Iff.rfl

/-- A pair $(\xi, \nu)$ is a **variational DAE solution along** a trajectory $(w, z)$ of
`sys : TimeVaryingDAE n m` on $[t_0, \infty)$ if it solves the linear variational
DAE system generated by the partial Jacobians of $f$ and $g$ evaluated at $(t, w(t), z(t))$. -/
def TimeVaryingDAE.IsVariationalSolutionAlong [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m) (t₀ : ℝ)
    (w : ℝ → n → ℝ) (z : ℝ → m → ℝ) (ξ : ℝ → n → ℝ) (ν : ℝ → m → ℝ) : Prop :=
  IsVariationalDAESolution
    (fun t ↦ sys.jacFw t (w t) (z t))
    (fun t ↦ sys.jacFz t (w t) (z t))
    (fun t ↦ sys.jacGw t (w t) (z t))
    (fun t ↦ sys.jacGz t (w t) (z t)) t₀ ξ ν

/-- Definitional unfolding of `TimeVaryingDAE.IsVariationalSolutionAlong`. -/
theorem TimeVaryingDAE.isVariationalSolutionAlong_def [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m) (t₀ : ℝ)
    (w : ℝ → n → ℝ) (z : ℝ → m → ℝ) (ξ : ℝ → n → ℝ) (ν : ℝ → m → ℝ) :
    sys.IsVariationalSolutionAlong t₀ w z ξ ν =
      IsVariationalDAESolution
        (fun t ↦ sys.jacFw t (w t) (z t))
        (fun t ↦ sys.jacFz t (w t) (z t))
        (fun t ↦ sys.jacGw t (w t) (z t))
        (fun t ↦ sys.jacGz t (w t) (z t)) t₀ ξ ν := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.isVariationalSolutionAlong_iff [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m) (t₀ : ℝ)
    (w : ℝ → n → ℝ) (z : ℝ → m → ℝ) (ξ : ℝ → n → ℝ) (ν : ℝ → m → ℝ) :
    sys.IsVariationalSolutionAlong t₀ w z ξ ν ↔
      IsVariationalDAESolution
        (fun t ↦ sys.jacFw t (w t) (z t))
        (fun t ↦ sys.jacFz t (w t) (z t))
        (fun t ↦ sys.jacGw t (w t) (z t))
        (fun t ↦ sys.jacGz t (w t) (z t)) t₀ ξ ν := by exact Iff.rfl

/-- **Uniform global exponential stability (UGES)** of the
variational DAE system of `sys` with respect to the $\ell^p$ norm from initial time $t_0$: there
exist constants $c > 0$ and $\alpha > 0$ (independent of $(w, z)$) such that every variational
solution $\Xi = (\xi, \nu)$ along any solution $(w, z)$ of `sys` satisfies
$\|\Xi(t)\|_p \le c e^{-\alpha t} \|\Xi(t_0)\|_p$ for all $t \ge t_0$. -/
def TimeVaryingDAE.IsVariationalUGES [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) (t₀ : ℝ) : Prop :=
  ∃ c > 0, ∃ α > 0, ∀ w z, sys.IsSolution t₀ w z →
    ∀ ξ ν, sys.IsVariationalSolutionAlong t₀ w z ξ ν → ∀ t ≥ t₀,
      ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
        c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖

/-- Definitional unfolding of `TimeVaryingDAE.IsVariationalUGES`. -/
theorem TimeVaryingDAE.isVariationalUGES_def [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) (t₀ : ℝ) :
    sys.IsVariationalUGES p t₀ =
      (∃ c > 0, ∃ α > 0, ∀ w z, sys.IsSolution t₀ w z →
        ∀ ξ ν, sys.IsVariationalSolutionAlong t₀ w z ξ ν → ∀ t ≥ t₀,
          ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
            c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖) := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.isVariationalUGES_iff [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) (t₀ : ℝ) :
    sys.IsVariationalUGES p t₀ ↔
      ∃ c > 0, ∃ α > 0, ∀ w z, sys.IsSolution t₀ w z →
        ∀ ξ ν, sys.IsVariationalSolutionAlong t₀ w z ξ ν → ∀ t ≥ t₀,
          ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
            c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖ := by exact Iff.rfl

/-- Equivalence of `TimeVaryingDAE.IsVariationalUGES` with the elapsed-time exponential bound
$c e^{-\alpha (t - t_0)}$ via absorption of $e^{\pm \alpha t_0}$ into the prefactor $c > 0$. -/
theorem TimeVaryingDAE.isVariationalUGES_iff_sub_initTime [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) (t₀ : ℝ) :
    sys.IsVariationalUGES p t₀ ↔
      ∃ c > 0, ∃ α > 0, ∀ w z, sys.IsSolution t₀ w z →
        ∀ ξ ν, sys.IsVariationalSolutionAlong t₀ w z ξ ν → ∀ t ≥ t₀,
          ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
            c * Real.exp (-α * (t - t₀)) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖ := by
  constructor
  · rintro ⟨c, hc, α, hα, hbound⟩
    refine ⟨c * Real.exp (-α * t₀), mul_pos hc (Real.exp_pos _), α, hα,
      fun w z hwz ξ ν hξν t ht ↦ ?_⟩
    have hexp : c * Real.exp (-α * t₀) * Real.exp (-α * (t - t₀)) = c * Real.exp (-α * t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hexp]
    exact hbound w z hwz ξ ν hξν t ht
  · rintro ⟨c, hc, α, hα, hbound⟩
    refine ⟨c * Real.exp (α * t₀), mul_pos hc (Real.exp_pos _), α, hα,
      fun w z hwz ξ ν hξν t ht ↦ ?_⟩
    have hexp : c * Real.exp (α * t₀) * Real.exp (-α * t) =
        c * Real.exp (-α * (t - t₀)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hexp]
    exact hbound w z hwz ξ ν hξν t ht

/-- Coefficient matrix $A_{\mathrm{red}}(t) = A(t) - B(t) F(t)^{-1} E(t)$ of the **reduced
variational ODE system** $\dot{\xi} = (A - B F^{-1} E)\xi$. -/
noncomputable def reducedVariationalMatrix [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ) (t : ℝ) : Matrix n n ℝ :=
  A t - B t * (F t)⁻¹ * E t

/-- Definitional unfolding of `reducedVariationalMatrix`. -/
theorem reducedVariationalMatrix_def [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ) :
    reducedVariationalMatrix A B E F = fun t ↦ A t - B t * (F t)⁻¹ * E t := by rfl

@[simp, grind =]
theorem reducedVariationalMatrix_apply [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ) (t : ℝ) :
    reducedVariationalMatrix A B E F t = A t - B t * (F t)⁻¹ * E t := by rfl

end VariationalDAE

/-! ### 3. Time-invariant DAE systems and equilibria -/

/-- A semi-explicit nonlinear **time-invariant DAE system**
$\dot{w} = f(w, z)$, $0 = g(w, z)$ with differential state $w \in \mathbb{R}^n$
and algebraic state $z \in \mathbb{R}^m$. -/
@[ext]
structure TimeInvariantDAE (n m : Type*) where
  /-- Autonomous differential vector field $f : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^n$
  governing $\dot{w} = f(w, z)$. -/
  f : (n → ℝ) → (m → ℝ) → (n → ℝ)
  /-- Autonomous algebraic constraint map $g : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^m$
  defining $0 = g(w, z)$. -/
  g : (n → ℝ) → (m → ℝ) → (m → ℝ)

section TimeInvariantBasic
variable {n m : Type*}

/-- Canonical embedding of a time-invariant DAE system into `TimeVaryingDAE`. -/
def TimeInvariantDAE.toTimeVaryingDAE (sys : TimeInvariantDAE n m) : TimeVaryingDAE n m where
  f _ := sys.f
  g _ := sys.g

/-- Definitional unfolding of `TimeInvariantDAE.toTimeVaryingDAE`. -/
theorem TimeInvariantDAE.toTimeVaryingDAE_def (sys : TimeInvariantDAE n m) :
    sys.toTimeVaryingDAE = { f := fun _ ↦ sys.f, g := fun _ ↦ sys.g } := by rfl

@[simp, grind =]
theorem TimeInvariantDAE.toTimeVaryingDAE_f (sys : TimeInvariantDAE n m) (t : ℝ)
    (w : n → ℝ) (z : m → ℝ) :
    sys.toTimeVaryingDAE.f t w z = sys.f w z := by rfl

@[simp, grind =]
theorem TimeInvariantDAE.toTimeVaryingDAE_g (sys : TimeInvariantDAE n m) (t : ℝ)
    (w : n → ℝ) (z : m → ℝ) :
    sys.toTimeVaryingDAE.g t w z = sys.g w z := by rfl

/-- A state pair $(w^*, z^*)$ is an **equilibrium** of `sys : TimeInvariantDAE n m` if
$f(w^*, z^*) = 0$ and $g(w^*, z^*) = 0$. -/
def TimeInvariantDAE.IsEquilibrium (sys : TimeInvariantDAE n m) (w_eq : n → ℝ)
    (z_eq : m → ℝ) : Prop :=
  sys.f w_eq z_eq = 0 ∧ sys.g w_eq z_eq = 0

/-- Definitional unfolding of `TimeInvariantDAE.IsEquilibrium`. -/
theorem TimeInvariantDAE.isEquilibrium_def (sys : TimeInvariantDAE n m) (w_eq : n → ℝ)
    (z_eq : m → ℝ) :
    sys.IsEquilibrium w_eq z_eq = (sys.f w_eq z_eq = 0 ∧ sys.g w_eq z_eq = 0) := by rfl

@[simp, grind =]
theorem TimeInvariantDAE.isEquilibrium_iff (sys : TimeInvariantDAE n m) (w_eq : n → ℝ)
    (z_eq : m → ℝ) :
    sys.IsEquilibrium w_eq z_eq ↔ sys.f w_eq z_eq = 0 ∧ sys.g w_eq z_eq = 0 := by exact Iff.rfl

end TimeInvariantBasic

/-! ### 4. Time-varying ODE plants and state observers -/

/-- A nonlinear **time-varying ODE plant with output**
$\dot{w} = k(t, w)$, $z = h(t, w)$ with state $w(t) \in \mathbb{R}^n$ and output
$z(t) \in \mathbb{R}^m$. -/
@[ext]
structure TimeVaryingPlant (n m : Type*) where
  /-- State vector field $k : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ governing
  $\dot{w} = k(t, w)$. -/
  k : ℝ → (n → ℝ) → (n → ℝ)
  /-- Output measurement map $h : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^m$ defining
  $z = h(t, w)$. -/
  h : ℝ → (n → ℝ) → (m → ℝ)

/-- A state-output trajectory pair $(w, z)$ is a classical **solution** of
`sys : TimeVaryingPlant n m` on $[t_0, \infty)$ if $\dot{w}(t) = k(t, w(t))$ and
$z(t) = h(t, w(t))$ hold for all $t \ge t_0$. -/
def TimeVaryingPlant.IsSolution {n m : Type*} (sys : TimeVaryingPlant n m) (t₀ : ℝ)
    (w : ℝ → n → ℝ) (z : ℝ → m → ℝ) : Prop :=
  ∀ t ≥ t₀, HasDerivAt w (sys.k t (w t)) t ∧ z t = sys.h t (w t)

/-- Definitional unfolding of `TimeVaryingPlant.IsSolution`. -/
theorem TimeVaryingPlant.isSolution_def {n m : Type*} (sys : TimeVaryingPlant n m) (t₀ : ℝ)
    (w : ℝ → n → ℝ) (z : ℝ → m → ℝ) :
    sys.IsSolution t₀ w z =
      (∀ t ≥ t₀, HasDerivAt w (sys.k t (w t)) t ∧ z t = sys.h t (w t)) := by rfl

@[simp, grind =]
theorem TimeVaryingPlant.isSolution_iff {n m : Type*} (sys : TimeVaryingPlant n m) (t₀ : ℝ)
    (w : ℝ → n → ℝ) (z : ℝ → m → ℝ) :
    sys.IsSolution t₀ w z ↔
      ∀ t ≥ t₀, HasDerivAt w (sys.k t (w t)) t ∧ z t = sys.h t (w t) := by rfl

/-- A nonlinear **time-varying state observer**
$\dot{\hat{w}} = k(t, \hat{w}) + l(t, \hat{z}, z)$, $\hat{z} = h(t, \hat{w})$ with innovation
injection map $l$ vanishing on the diagonal $l(t, z, z) = 0$. -/
structure TimeVaryingObserver (n m : Type*) extends TimeVaryingPlant n m where
  /-- Output-error innovation map $l : \mathbb{R} \times \mathbb{R}^m \times \mathbb{R}^m \to
  \mathbb{R}^n$. -/
  l : ℝ → (m → ℝ) → (m → ℝ) → (n → ℝ)
  /-- Zero-innovation consistency condition $l(t, z, z) = 0$. -/
  l_diag_zero : ∀ t z, l t z z = 0

/-- Embedding of the observer (Eq. (52)) driven by a measured plant output signal
$z_{\mathrm{out}}(t)$ as a time-varying DAE system (Eq. (1), line 1133) with
$f(t, \hat{w}, \hat{z}) = k(t, \hat{w}) + l(t, \hat{z}, z_{\mathrm{out}}(t))$ and
$g(t, \hat{w}, \hat{z}) = h(t, \hat{w}) - \hat{z}$. -/
def TimeVaryingObserver.toDAE {n m : Type*} (obs : TimeVaryingObserver n m)
    (z_out : ℝ → m → ℝ) : TimeVaryingDAE n m where
  f t w_hat z_hat := obs.k t w_hat + obs.l t z_hat (z_out t)
  g t w_hat z_hat := obs.h t w_hat - z_hat

/-- Definitional unfolding of `TimeVaryingObserver.toDAE`. -/
theorem TimeVaryingObserver.toDAE_def {n m : Type*} (obs : TimeVaryingObserver n m)
    (z_out : ℝ → m → ℝ) :
    obs.toDAE z_out =
      { f := fun t w_hat z_hat ↦ obs.k t w_hat + obs.l t z_hat (z_out t)
        g := fun t w_hat z_hat ↦ obs.h t w_hat - z_hat } := by rfl

@[simp, grind =]
theorem TimeVaryingObserver.toDAE_f {n m : Type*} (obs : TimeVaryingObserver n m)
    (z_out : ℝ → m → ℝ) (t : ℝ) (w_hat : n → ℝ) (z_hat : m → ℝ) :
    (obs.toDAE z_out).f t w_hat z_hat = obs.k t w_hat + obs.l t z_hat (z_out t) := by rfl

@[simp, grind =]
theorem TimeVaryingObserver.toDAE_g {n m : Type*} (obs : TimeVaryingObserver n m)
    (z_out : ℝ → m → ℝ) (t : ℝ) (w_hat : n → ℝ) (z_hat : m → ℝ) :
    (obs.toDAE z_out).g t w_hat z_hat = obs.h t w_hat - z_hat := by rfl

end Papers.arxiv_2312_06180
