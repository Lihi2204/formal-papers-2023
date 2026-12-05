module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Mei, Muhammad Nadeem, MirSaleh
   Bahavarnia, Ahmad F. Taha, "Learning for System Identification of NDAE-modeled Power
   Systems", arXiv:2312.07707 (v1), https://arxiv.org/abs/2312.07707v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Control.InvariantTube.QuadraticRiccati
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core Definitions for NDAE-Modeled Power Systems and Neural System Identification

This module defines the paper-specific mathematical structures, signal spaces, Lyapunov objects,
neural network architectures, identification error nonlinearities, and error-analysis hypotheses
from Sections 1–3.4 of Wenjie Mei, Muhammad Nadeem, MirSaleh Bahavarnia, and Ahmad F. Taha,
*Learning for System Identification of NDAE-modeled Power Systems* (`arXiv:2312.07707v1`),
formalized under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers
(`EuclideanSpace ℝ (Fin n)`, `ContDiffOn ℝ 1`, `Matrix.toEuclideanLin`, `Matrix.quadForm`,
`Matrix.IsHermitian.minEigenvalue`, and `CFC.sqrt`).

## Main declarations

* `Papers.arxiv_2312_07707.IsC1OnInterval`, `Papers.arxiv_2312_07707.c1IntervalNorm`, and
  `Papers.arxiv_2312_07707.IsC1OnNonneg`: the signal spaces $C^1_n([t_1, t_2])$ (on
  `ContDiffOn ℝ 1`) with norm $\|\psi\|_{[t_1, t_2]}$ and $C^1_n(\mathbb{R}_{\ge 0})$.
* `Papers.arxiv_2312_07707.descriptorMatrix` and `Papers.arxiv_2312_07707.PowerSystemNDAE`:
  the 4th-order power system NDAE model ($E_d = I_{n_d}$), `tildeF`, `tildeG`, `algebraicManifold`,
  `IsNDAESolutionOn`, `IsAlgebraicSolver`, `explicitAlgebraicSolver`, `reducedNODEField`,
  `IsReducedNODESolutionOn`, `ndaeOutput`, and `dataCollectionSet`.
* `Papers.arxiv_2312_07707.IRKStepIterate`: $\nu$-stage Implicit Runge-Kutta (IRK) stage/step
  iterate structure.
* `Papers.arxiv_2312_07707.tildeW` and `Papers.arxiv_2312_07707.lyapunovV`: congruent matrix
  $\tilde{W} = P^{-1/2} W P^{-1/2}$ via `CFC.sqrt` and quadratic Lyapunov function
  $V(e) = e^\top P e$ via `Matrix.quadForm`.
* `Papers.arxiv_2312_07707.CoupledDNNArchitecture`, `Papers.arxiv_2312_07707.DifferentialNN`,
  `Papers.arxiv_2312_07707.idError`, `Papers.arxiv_2312_07707.tildePhi`,
  `Papers.arxiv_2312_07707.phi`, `Papers.arxiv_2312_07707.phi0`,
  `Papers.arxiv_2312_07707.phi1`, `Papers.arxiv_2312_07707.Assumption1`,
  `Papers.arxiv_2312_07707.Assumption2`, `Papers.arxiv_2312_07707.Assumption2OnInterval`, and
  `Papers.arxiv_2312_07707.Assumption3`.

## Source correspondence

* Section 1, Notation (`l4dc2024-sample.tex`, lines 103–113): `IsC1OnInterval`, `c1IntervalNorm`,
  `IsC1OnNonneg`, `descriptorMatrix`.
* Section 2 (`\label{sec:problem_state}`,
  lines 169–202): `PowerSystemNDAE`, `PowerSystemNDAE.tildeF`, `PowerSystemNDAE.tildeG`,
  `PowerSystemNDAE.algebraicManifold`, `PowerSystemNDAE.IsNDAESolutionOn`,
  `PowerSystemNDAE.IsAlgebraicSolver`, `PowerSystemNDAE.explicitAlgebraicSolver`,
  `PowerSystemNDAE.reducedNODEField`, `PowerSystemNDAE.IsReducedNODESolutionOn`, `ndaeOutput`,
  `dataCollectionSet`.
* Section 3.1 (`\label{eq:Runge-Kutta}`, lines 207–230): `IRKStepIterate`.
* Section 3.2 (`\label{Fig:NN_architecture}`, lines 232–241): `CoupledDNNArchitecture`,
  `CoupledDNNArchitecture.rhoHat`, `CoupledDNNArchitecture.vectorField`,
  `CoupledDNNArchitecture.IsSolutionOn`.
* Section 3.4 (`\label{eq:DNN}`, lines 282–346):
  `DifferentialNN`, `DifferentialNN.vectorField`, `DifferentialNN.IsSolutionOn`, `idError`,
  `tildePhi`, `phi`, `phi0`, `phi1`, `Assumption1`, `Assumption2`, `Assumption2OnInterval`,
  `Assumption3`, `tildeW`, `lyapunovV`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Equation (7)).
-/

public section

namespace Papers.arxiv_2312_07707

open Filter Matrix PaperLib Set Topology
open scoped MatrixOrder

/-! ### Section 1: $C^1_n([t_1, t_2])$ and $C^1_n(\mathbb{R}_{\ge 0})$ Signal Spaces -/

/-- Predicate for a signal $\psi : \mathbb{R} \to \mathbb{R}^n$ belonging to $C^1_n([t_1, t_2])$ on
a non-degenerate closed interval $[t_1, t_2]$ with $t_1 < t_2$, defined directly via Mathlib's
`ContDiffOn ℝ 1`. -/
def IsC1OnInterval {n : ℕ} (t₁ t₂ : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  t₁ < t₂ ∧ ContDiffOn ℝ 1 ψ (Set.Icc t₁ t₂)

theorem isC1OnInterval_def {n : ℕ} (t₁ t₂ : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsC1OnInterval t₁ t₂ ψ = (t₁ < t₂ ∧ ContDiffOn ℝ 1 ψ (Set.Icc t₁ t₂)) := by rfl

@[simp, grind =] theorem isC1OnInterval_iff {n : ℕ} {t₁ t₂ : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsC1OnInterval t₁ t₂ ψ ↔ t₁ < t₂ ∧ ContDiffOn ℝ 1 ψ (Set.Icc t₁ t₂) := by
  rw [isC1OnInterval_def]

/-- The $C^1_n([t_1, t_2])$ norm
$\|\psi\|_{[t_1, t_2]} = \sup_{r \in [t_1, t_2]} \|\psi(r)\| +
\sup_{r \in [t_1, t_2]} \|d\psi(r)/dr\|$. -/
noncomputable def c1IntervalNorm {n : ℕ} (t₁ t₂ : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun r ↦ ‖ψ r‖) '' Set.Icc t₁ t₂) +
    sSup ((fun r ↦ ‖derivWithin ψ (Set.Icc t₁ t₂) r‖) '' Set.Icc t₁ t₂)

theorem c1IntervalNorm_def {n : ℕ} (t₁ t₂ : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n)) :
    c1IntervalNorm t₁ t₂ ψ =
      sSup ((fun r ↦ ‖ψ r‖) '' Set.Icc t₁ t₂) +
        sSup ((fun r ↦ ‖derivWithin ψ (Set.Icc t₁ t₂) r‖) '' Set.Icc t₁ t₂) := by rfl

/-- Predicate for a signal $\psi : \mathbb{R} \to \mathbb{R}^n$ belonging to
$C^1_n(\mathbb{R}_{\ge 0})$, defined directly via `ContDiffOn ℝ 1` on $[0, +\infty)$. -/
def IsC1OnNonneg {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ 1 ψ (Set.Ici 0)

theorem isC1OnNonneg_def {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsC1OnNonneg ψ = ContDiffOn ℝ 1 ψ (Set.Ici 0) := by rfl

@[simp, grind =] theorem isC1OnNonneg_iff {n : ℕ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsC1OnNonneg ψ ↔ ContDiffOn ℝ 1 ψ (Set.Ici 0) := by
  rw [isC1OnNonneg_def]

/-! ### Section 2: 4th-Order Power System NDAE Model -/

/-- The generator dynamic descriptor matrix $E_d = I_{n_d}$. -/
def descriptorMatrix (n_d : ℕ) : Matrix (Fin n_d) (Fin n_d) ℝ := 1

theorem descriptorMatrix_def (n_d : ℕ) : descriptorMatrix n_d = 1 := by rfl

@[simp, grind =] theorem descriptorMatrix_eq_one (n_d : ℕ) : descriptorMatrix n_d = 1 := by rfl

/-- The 4th-order power system nonlinear differential-algebraic equation (NDAE) model:
$E_d \dot{x}_d = A_d x_d + C_d f(x_d, x_a) + B u + h w_0$ and $0 = A_a x_a + C_a g(x_d, x_a)$. -/
@[ext] structure PowerSystemNDAE (n_d n_a m n_f n_g : ℕ) where
  /-- Dynamic state matrix $A_d \in \mathbb{R}^{n_d \times n_d}$. -/
  matAd : Matrix (Fin n_d) (Fin n_d) ℝ
  /-- Dynamic nonlinearity coefficient matrix $C_d \in \mathbb{R}^{n_d \times n_f}$. -/
  matCd : Matrix (Fin n_d) (Fin n_f) ℝ
  /-- Control input matrix $B \in \mathbb{R}^{n_d \times m}$. -/
  matB : Matrix (Fin n_d) (Fin m) ℝ
  /-- Algebraic state matrix $A_a \in \mathbb{R}^{n_a \times n_a}$. -/
  matAa : Matrix (Fin n_a) (Fin n_a) ℝ
  /-- Algebraic nonlinearity coefficient matrix $C_a \in \mathbb{R}^{n_a \times n_g}$. -/
  matCa : Matrix (Fin n_a) (Fin n_g) ℝ
  /-- Synchronous speed $w_0 \in \mathbb{R}$. -/
  w0 : ℝ
  /-- Constant synchronous speed direction vector $h \in \mathbb{R}^{n_d}$. -/
  h : EuclideanSpace ℝ (Fin n_d)
  /-- Generator dynamic nonlinearity $f : \mathbb{R}^{n_d} \times \mathbb{R}^{n_a} \to
  \mathbb{R}^{n_f}$. -/
  f : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a) → EuclideanSpace ℝ (Fin n_f)
  /-- Power-flow algebraic nonlinearity $g : \mathbb{R}^{n_d} \times \mathbb{R}^{n_a} \to
  \mathbb{R}^{n_g}$. -/
  g : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a) → EuclideanSpace ℝ (Fin n_g)

namespace PowerSystemNDAE

variable {n_d n_a m n_f n_g : ℕ} (sys : PowerSystemNDAE n_d n_a m n_f n_g)

/-- Dynamic vector field $\tilde{f}(x_d, x_a, u) := A_d x_d + C_d f(x_d, x_a) + B u + h w_0$. -/
noncomputable def tildeF (x_d : EuclideanSpace ℝ (Fin n_d)) (x_a : EuclideanSpace ℝ (Fin n_a))
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n_d) :=
  Matrix.toEuclideanLin sys.matAd x_d + Matrix.toEuclideanLin sys.matCd (sys.f x_d x_a) +
    Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h

theorem tildeF_def (x_d : EuclideanSpace ℝ (Fin n_d)) (x_a : EuclideanSpace ℝ (Fin n_a))
    (u : EuclideanSpace ℝ (Fin m)) :
    sys.tildeF x_d x_a u =
      Matrix.toEuclideanLin sys.matAd x_d + Matrix.toEuclideanLin sys.matCd (sys.f x_d x_a) +
        Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h := by rfl

@[simp, grind =] theorem tildeF_apply (x_d : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) (u : EuclideanSpace ℝ (Fin m)) :
    sys.tildeF x_d x_a u =
      Matrix.toEuclideanLin sys.matAd x_d + Matrix.toEuclideanLin sys.matCd (sys.f x_d x_a) +
        Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h := by rfl

/-- Algebraic constraint map $\tilde{g}(x_d, x_a) := A_a x_a + C_a g(x_d, x_a)$. -/
noncomputable def tildeG (x_d : EuclideanSpace ℝ (Fin n_d)) (x_a : EuclideanSpace ℝ (Fin n_a)) :
    EuclideanSpace ℝ (Fin n_a) :=
  Matrix.toEuclideanLin sys.matAa x_a + Matrix.toEuclideanLin sys.matCa (sys.g x_d x_a)

theorem tildeG_def (x_d : EuclideanSpace ℝ (Fin n_d)) (x_a : EuclideanSpace ℝ (Fin n_a)) :
    sys.tildeG x_d x_a =
      Matrix.toEuclideanLin sys.matAa x_a + Matrix.toEuclideanLin sys.matCa (sys.g x_d x_a) := by
  rfl

@[simp, grind =] theorem tildeG_apply (x_d : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) :
    sys.tildeG x_d x_a =
      Matrix.toEuclideanLin sys.matAa x_a + Matrix.toEuclideanLin sys.matCa (sys.g x_d x_a) := by
  rfl

/-- The algebraic constraint manifold $M := \{(x_d, x_a) \mid \tilde{g}(x_d, x_a) = 0\}$. -/
def algebraicManifold : Set (EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a)) :=
  {p | sys.tildeG p.1 p.2 = 0}

theorem algebraicManifold_def :
    sys.algebraicManifold = {p | sys.tildeG p.1 p.2 = 0} := by rfl

@[simp, grind =] theorem mem_algebraicManifold_iff
    {p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a)} :
    p ∈ sys.algebraicManifold ↔ sys.tildeG p.1 p.2 = 0 := by
  rw [algebraicManifold_def]; rfl

/-- A trajectory pair $(x_d(t), x_a(t))$ driven by control input $u(t)$ is a solution of the power
system NDAE on $S \subseteq \mathbb{R}$ if $\dot{x}_d(t) = \tilde{f}(x_d(t), x_a(t), u(t))$ and
$0 = \tilde{g}(x_d(t), x_a(t))$ for all $t \in S$. -/
def IsNDAESolutionOn (S : Set ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_d))
    (x_a : ℝ → EuclideanSpace ℝ (Fin n_a)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ S, HasDerivAt x_d (sys.tildeF (x_d t) (x_a t) (u t)) t ∧ sys.tildeG (x_d t) (x_a t) = 0

theorem isNDAESolutionOn_def (S : Set ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_d))
    (x_a : ℝ → EuclideanSpace ℝ (Fin n_a)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    sys.IsNDAESolutionOn S x_d x_a u =
      (∀ t ∈ S,
        HasDerivAt x_d (sys.tildeF (x_d t) (x_a t) (u t)) t ∧ sys.tildeG (x_d t) (x_a t) = 0) := by
  rfl

@[simp, grind =] theorem isNDAESolutionOn_iff {S : Set ℝ}
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_d)} {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    sys.IsNDAESolutionOn S x_d x_a u ↔
      ∀ t ∈ S,
        HasDerivAt x_d (sys.tildeF (x_d t) (x_a t) (u t)) t ∧ sys.tildeG (x_d t) (x_a t) = 0 := by
  rw [isNDAESolutionOn_def]

/-- A function $\ell : \mathbb{R}^{n_d} \to \mathbb{R}^{n_a}$ is an algebraic solver for the
power-flow equation if $\tilde{g}(x_d, \ell(x_d)) = 0$ for all $x_d \in \mathbb{R}^{n_d}$. -/
def IsAlgebraicSolver (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)) : Prop :=
  ∀ x_d, sys.tildeG x_d (ℓ x_d) = 0

theorem isAlgebraicSolver_def (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)) :
    sys.IsAlgebraicSolver ℓ = ∀ x_d, sys.tildeG x_d (ℓ x_d) = 0 := by rfl

@[simp, grind =] theorem isAlgebraicSolver_iff
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)} :
    sys.IsAlgebraicSolver ℓ ↔ ∀ x_d, sys.tildeG x_d (ℓ x_d) = 0 := by
  rw [isAlgebraicSolver_def]

/-- Explicit index-1 algebraic solver $\ell(x_d) = -A_a^{-1} C_a g_0(x_d)$ for power systems whose
algebraic nonlinearity depends only on $x_d$ and whose matrix $A_a$ is invertible. -/
noncomputable def explicitAlgebraicSolver
    (g₀ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_g))
    (x_d : EuclideanSpace ℝ (Fin n_d)) : EuclideanSpace ℝ (Fin n_a) :=
  -Matrix.toEuclideanLin sys.matAa⁻¹ (Matrix.toEuclideanLin sys.matCa (g₀ x_d))

theorem explicitAlgebraicSolver_def
    (g₀ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_g))
    (x_d : EuclideanSpace ℝ (Fin n_d)) :
    sys.explicitAlgebraicSolver g₀ x_d =
      -Matrix.toEuclideanLin sys.matAa⁻¹ (Matrix.toEuclideanLin sys.matCa (g₀ x_d)) := by rfl

@[simp, grind =] theorem explicitAlgebraicSolver_apply
    (g₀ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_g))
    (x_d : EuclideanSpace ℝ (Fin n_d)) :
    sys.explicitAlgebraicSolver g₀ x_d =
      -Matrix.toEuclideanLin sys.matAa⁻¹ (Matrix.toEuclideanLin sys.matCa (g₀ x_d)) := by rfl

/-- The reduced nonlinear ODE (NODE) vector field obtained by substituting $x_a = \ell(x_d)$:
$\dot{x}_d = A_d x_d + C_d f(x_d, \ell(x_d)) + B u + h w_0$. -/
noncomputable def reducedNODEField (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n_d) := sys.tildeF x_d (ℓ x_d) u

theorem reducedNODEField_def (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    sys.reducedNODEField ℓ x_d u = sys.tildeF x_d (ℓ x_d) u := by rfl

@[simp, grind =] theorem reducedNODEField_apply
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    sys.reducedNODEField ℓ x_d u = sys.tildeF x_d (ℓ x_d) u := by rfl

/-- A state trajectory $x_d(t)$ driven by control input $u(t)$ is a solution of the index-1 reduced
NODE on $S \subseteq \mathbb{R}$ if $\dot{x}_d(t) = \tilde{f}(x_d(t), \ell(x_d(t)), u(t))$ for all
$t \in S$. -/
def IsReducedNODESolutionOn (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (S : Set ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ S, HasDerivAt x_d (sys.reducedNODEField ℓ (x_d t) (u t)) t

theorem isReducedNODESolutionOn_def
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (S : Set ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    sys.IsReducedNODESolutionOn ℓ S x_d u =
      ∀ t ∈ S, HasDerivAt x_d (sys.reducedNODEField ℓ (x_d t) (u t)) t := by rfl

@[simp, grind =] theorem isReducedNODESolutionOn_iff
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    {S : Set ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_d)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    sys.IsReducedNODESolutionOn ℓ S x_d u ↔
      ∀ t ∈ S, HasDerivAt x_d (sys.reducedNODEField ℓ (x_d t) (u t)) t := by
  rw [isReducedNODESolutionOn_def]

end PowerSystemNDAE

/-- Stacked NDAE output vector $y = [x_d^\top \; x_a^\top]^\top \in \mathbb{R}^{n_d + n_a}$. -/
def ndaeOutput {n_d n_a : ℕ} (x_d : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) : EuclideanSpace ℝ (Fin (n_d + n_a)) :=
  WithLp.toLp 2 (Fin.append x_d.ofLp x_a.ofLp)

theorem ndaeOutput_def {n_d n_a : ℕ} (x_d : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) :
    ndaeOutput x_d x_a = WithLp.toLp 2 (Fin.append x_d.ofLp x_a.ofLp) := by rfl

@[simp, grind =] theorem ofLp_ndaeOutput {n_d n_a : ℕ} (x_d : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) :
    (ndaeOutput x_d x_a).ofLp = Fin.append x_d.ofLp x_a.ofLp := by
  rw [ndaeOutput_def]

/-- The complete input-output data collection
$N_{\eta, T} := \{(y(t_k), u(s)) \mid k = 1, \dots, \eta, \; s \in [0, T]\}$. -/
def dataCollectionSet {n_d n_a m η : ℕ} (T : ℝ) (tSample : Fin η → ℝ)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_d)) (x_a : ℝ → EuclideanSpace ℝ (Fin n_a))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin (n_d + n_a)) × EuclideanSpace ℝ (Fin m)) :=
  {p | ∃ (k : Fin η) (s : ℝ),
    s ∈ Set.Icc 0 T ∧ p = (ndaeOutput (x_d (tSample k)) (x_a (tSample k)), u s)}

theorem dataCollectionSet_def {n_d n_a m η : ℕ} (T : ℝ) (tSample : Fin η → ℝ)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_d)) (x_a : ℝ → EuclideanSpace ℝ (Fin n_a))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    dataCollectionSet T tSample x_d x_a u =
      {p | ∃ (k : Fin η) (s : ℝ),
        s ∈ Set.Icc 0 T ∧ p = (ndaeOutput (x_d (tSample k)) (x_a (tSample k)), u s)} := by rfl

@[simp, grind =] theorem mem_dataCollectionSet_iff {n_d n_a m η : ℕ} {T : ℝ}
    {tSample : Fin η → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_d)}
    {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin (n_d + n_a)) × EuclideanSpace ℝ (Fin m)} :
    p ∈ dataCollectionSet T tSample x_d x_a u ↔
      ∃ (k : Fin η) (s : ℝ),
        s ∈ Set.Icc 0 T ∧ p = (ndaeOutput (x_d (tSample k)) (x_a (tSample k)), u s) := by
  rw [dataCollectionSet_def]; rfl

/-! ### Section 3.1: Implicit Runge-Kutta Stage and Step Iterates -/

/-- A parameterized iterate $(\alpha_1^\theta, \dots, \alpha_\nu^\theta, x_d^{n+1, \theta})$ and
$(\beta_1^\theta, \dots, \beta_\nu^\theta, x_a^{n+1, \theta})$ for a single $\nu$-stage IRK step
of the power system NDAE. -/
@[ext] structure IRKStepIterate (n_d n_a ν : ℕ) where
  /-- Internal dynamic stage vectors $\alpha_j^\theta \in \mathbb{R}^{n_d}$. -/
  α : Fin ν → EuclideanSpace ℝ (Fin n_d)
  /-- Internal algebraic stage vectors $\beta_j^\theta \in \mathbb{R}^{n_a}$. -/
  β : Fin ν → EuclideanSpace ℝ (Fin n_a)
  /-- Next-step dynamic state vector $x_d^{n+1, \theta} \in \mathbb{R}^{n_d}$. -/
  xdNext : EuclideanSpace ℝ (Fin n_d)
  /-- Next-step algebraic state vector $x_a^{n+1, \theta} \in \mathbb{R}^{n_a}$. -/
  xaNext : EuclideanSpace ℝ (Fin n_a)

/-! ### Section 3.4: Congruent Matrix $\tilde{W}$ and Quadratic Lyapunov Function -/

/-- The congruent matrix $\tilde{W} = P^{-1/2} W P^{-1/2}$ associated with $P$ and $W$, where
$P^{-1/2} = \mathrm{CFC.sqrt}(P^{-1})$ is the principal square root of $P^{-1}$. -/
noncomputable def tildeW {n : ℕ} (P W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt P⁻¹ * W * CFC.sqrt P⁻¹

theorem tildeW_def {n : ℕ} (P W : Matrix (Fin n) (Fin n) ℝ) :
    tildeW P W = CFC.sqrt P⁻¹ * W * CFC.sqrt P⁻¹ := by rfl

/-- Quadratic Lyapunov function $V(e) := e^\top P e$ for the identification error $e$, defined on
canonical `Matrix.quadForm`. -/
noncomputable def lyapunovV {n_d : ℕ} (P : Matrix (Fin n_d) (Fin n_d) ℝ)
    (e : EuclideanSpace ℝ (Fin n_d)) : ℝ := Matrix.quadForm P e

theorem lyapunovV_def {n_d : ℕ} (P : Matrix (Fin n_d) (Fin n_d) ℝ)
    (e : EuclideanSpace ℝ (Fin n_d)) : lyapunovV P e = Matrix.quadForm P e := by rfl

@[simp, grind =] theorem lyapunovV_apply {n_d : ℕ} (P : Matrix (Fin n_d) (Fin n_d) ℝ)
    (e : EuclideanSpace ℝ (Fin n_d)) : lyapunovV P e = Matrix.quadForm P e := by rfl

/-! ### Sections 3.2 & 3.4: Neural Network Architectures and Identification Error -/

/-- Coupled feedforward/differential neural network architecture from Figure 1: a lower FNN
$\hat{\ell}$ approximates $x_a = \hat{\ell}(x_{nn})$, an upper FNN $\rho_{\mathrm{upper}}$ takes
$(x_{nn}, x_a)$ to produce $\hat{\rho}(x_{nn}) = \rho_{\mathrm{upper}}(x_{nn}, \hat{\ell}(x_{nn}))$,
and the DNN evolves with integrator feedback according to
$\dot{x}_{nn} = A_{nn} x_{nn} + B_{nn} \hat{\rho}(x_{nn}) + h \omega_0 + C_{nn} \gamma(u_{nn})$. -/
@[ext] structure CoupledDNNArchitecture (n_d n_a m n_B n_C : ℕ) where
  /-- Linear state feedback matrix $A_{nn} \in \mathbb{R}^{n_d \times n_d}$. -/
  matAnn : Matrix (Fin n_d) (Fin n_d) ℝ
  /-- Hidden-layer output weight matrix $B_{nn} \in \mathbb{R}^{n_d \times n_B}$. -/
  matBnn : Matrix (Fin n_d) (Fin n_B) ℝ
  /-- Input channel weight matrix $C_{nn} \in \mathbb{R}^{n_d \times n_C}$. -/
  matCnn : Matrix (Fin n_d) (Fin n_C) ℝ
  /-- Constant synchronous speed direction vector $h \in \mathbb{R}^{n_d}$. -/
  h : EuclideanSpace ℝ (Fin n_d)
  /-- Synchronous speed scalar $\omega_0 \in \mathbb{R}$. -/
  w0 : ℝ
  /-- Lower FNN $\hat{\ell} : \mathbb{R}^{n_d} \to \mathbb{R}^{n_a}$ approximating $x_a$. -/
  ellHat : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)
  /-- Upper FNN $\rho_{\mathrm{upper}} : \mathbb{R}^{n_d} \times \mathbb{R}^{n_a} \to
  \mathbb{R}^{n_B}$ receiving $(x_{nn}, x_a)$. -/
  rhoUpper : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a) → EuclideanSpace ℝ (Fin n_B)
  /-- Known input transformation $\gamma : \mathbb{R}^m \to \mathbb{R}^{n_C}$. -/
  gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C)

namespace CoupledDNNArchitecture

variable {n_d n_a m n_B n_C : ℕ} (arch : CoupledDNNArchitecture n_d n_a m n_B n_C)

/-- Composite upper-network nonlinearity
$\hat{\rho}(x_{nn}) := \rho_{\mathrm{upper}}(x_{nn}, \hat{\ell}(x_{nn}))$. -/
def rhoHat (x_nn : EuclideanSpace ℝ (Fin n_d)) : EuclideanSpace ℝ (Fin n_B) :=
  arch.rhoUpper x_nn (arch.ellHat x_nn)

theorem rhoHat_def (x_nn : EuclideanSpace ℝ (Fin n_d)) :
    arch.rhoHat x_nn = arch.rhoUpper x_nn (arch.ellHat x_nn) := by rfl

@[simp, grind =] theorem rhoHat_apply (x_nn : EuclideanSpace ℝ (Fin n_d)) :
    arch.rhoHat x_nn = arch.rhoUpper x_nn (arch.ellHat x_nn) := by rfl

/-- Right-hand side vector field of the coupled differential neural network:
$\dot{x}_{nn} = A_{nn} x_{nn} + B_{nn} \hat{\rho}(x_{nn}) + \omega_0 h + C_{nn} \gamma(u_{nn})$. -/
noncomputable def vectorField (x_nn : EuclideanSpace ℝ (Fin n_d))
    (u_nn : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n_d) :=
  Matrix.toEuclideanLin arch.matAnn x_nn + Matrix.toEuclideanLin arch.matBnn (arch.rhoHat x_nn) +
    arch.w0 • arch.h + Matrix.toEuclideanLin arch.matCnn (arch.gamma u_nn)

theorem vectorField_def (x_nn : EuclideanSpace ℝ (Fin n_d)) (u_nn : EuclideanSpace ℝ (Fin m)) :
    arch.vectorField x_nn u_nn =
      Matrix.toEuclideanLin arch.matAnn x_nn +
        Matrix.toEuclideanLin arch.matBnn (arch.rhoHat x_nn) +
        arch.w0 • arch.h + Matrix.toEuclideanLin arch.matCnn (arch.gamma u_nn) := by rfl

@[simp, grind =] theorem vectorField_apply (x_nn : EuclideanSpace ℝ (Fin n_d))
    (u_nn : EuclideanSpace ℝ (Fin m)) :
    arch.vectorField x_nn u_nn =
      Matrix.toEuclideanLin arch.matAnn x_nn +
        Matrix.toEuclideanLin arch.matBnn (arch.rhoHat x_nn) +
        arch.w0 • arch.h + Matrix.toEuclideanLin arch.matCnn (arch.gamma u_nn) := by rfl

/-- Closed-loop integrator trajectory condition $\dot{x}_{nn}(t) = \mathrm{vectorField}(x_{nn}(t),
u_{nn}(t))$ on $S \subseteq \mathbb{R}$. -/
def IsSolutionOn (S : Set ℝ) (x_nn : ℝ → EuclideanSpace ℝ (Fin n_d))
    (u_nn : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ S, HasDerivAt x_nn (arch.vectorField (x_nn t) (u_nn t)) t

theorem isSolutionOn_def (S : Set ℝ) (x_nn : ℝ → EuclideanSpace ℝ (Fin n_d))
    (u_nn : ℝ → EuclideanSpace ℝ (Fin m)) :
    arch.IsSolutionOn S x_nn u_nn =
      ∀ t ∈ S, HasDerivAt x_nn (arch.vectorField (x_nn t) (u_nn t)) t := by rfl

@[simp, grind =] theorem isSolutionOn_iff {S : Set ℝ} {x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)}
    {u_nn : ℝ → EuclideanSpace ℝ (Fin m)} :
    arch.IsSolutionOn S x_nn u_nn ↔
      ∀ t ∈ S, HasDerivAt x_nn (arch.vectorField (x_nn t) (u_nn t)) t := by
  rw [isSolutionOn_def]

end CoupledDNNArchitecture

/-- General Differential Neural Network (DNN) for dynamic system identification:
$\dot{x}_{nn} = A_{nn} x_{nn} + B_{nn} \rho(x_{nn}) + C_{nn} \gamma(u_{nn})$. -/
@[ext] structure DifferentialNN (n_d m n_B n_C : ℕ) where
  /-- State matrix $A_{nn} \in \mathbb{R}^{n_d \times n_d}$ of the DNN. -/
  matAnn : Matrix (Fin n_d) (Fin n_d) ℝ
  /-- Nonlinearity weight matrix $B_{nn} \in \mathbb{R}^{n_d \times n_B}$. -/
  matBnn : Matrix (Fin n_d) (Fin n_B) ℝ
  /-- Input weight matrix $C_{nn} \in \mathbb{R}^{n_d \times n_C}$. -/
  matCnn : Matrix (Fin n_d) (Fin n_C) ℝ
  /-- Nonlinear activation mapping $\rho : \mathbb{R}^{n_d} \to \mathbb{R}^{n_B}$. -/
  rho : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_B)
  /-- Input operator $\gamma : \mathbb{R}^m \to \mathbb{R}^{n_C}$. -/
  gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C)

namespace DifferentialNN

variable {n_d m n_B n_C : ℕ} (dnn : DifferentialNN n_d m n_B n_C)

/-- Right-hand side vector field $A_{nn} x_{nn} + B_{nn} \rho(x_{nn}) + C_{nn} \gamma(u)$. -/
noncomputable def vectorField (x_nn : EuclideanSpace ℝ (Fin n_d))
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n_d) :=
  Matrix.toEuclideanLin dnn.matAnn x_nn + Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_nn) +
    Matrix.toEuclideanLin dnn.matCnn (dnn.gamma u)

theorem vectorField_def (x_nn : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    dnn.vectorField x_nn u =
      Matrix.toEuclideanLin dnn.matAnn x_nn + Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_nn) +
        Matrix.toEuclideanLin dnn.matCnn (dnn.gamma u) := by rfl

@[simp, grind =] theorem vectorField_apply (x_nn : EuclideanSpace ℝ (Fin n_d))
    (u : EuclideanSpace ℝ (Fin m)) :
    dnn.vectorField x_nn u =
      Matrix.toEuclideanLin dnn.matAnn x_nn + Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_nn) +
        Matrix.toEuclideanLin dnn.matCnn (dnn.gamma u) := by rfl

/-- A trajectory $x_{nn} : \mathbb{R} \to \mathbb{R}^{n_d}$ driven by input
$u : \mathbb{R} \to \mathbb{R}^m$ is a solution of the DNN on $S \subseteq \mathbb{R}$ if
$\dot{x}_{nn}(t) = A_{nn} x_{nn}(t) + B_{nn} \rho(x_{nn}(t)) + C_{nn} \gamma(u(t))$ on $S$. -/
def IsSolutionOn (S : Set ℝ) (x_nn : ℝ → EuclideanSpace ℝ (Fin n_d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ S, HasDerivAt x_nn (dnn.vectorField (x_nn t) (u t)) t

theorem isSolutionOn_def (S : Set ℝ) (x_nn : ℝ → EuclideanSpace ℝ (Fin n_d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    dnn.IsSolutionOn S x_nn u = ∀ t ∈ S, HasDerivAt x_nn (dnn.vectorField (x_nn t) (u t)) t := by
  rfl

@[simp, grind =] theorem isSolutionOn_iff {S : Set ℝ} {x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    dnn.IsSolutionOn S x_nn u ↔ ∀ t ∈ S, HasDerivAt x_nn (dnn.vectorField (x_nn t) (u t)) t := by
  rw [isSolutionOn_def]

end DifferentialNN

/-- State identification error vector $e := x_d - x_{nn} \in \mathbb{R}^{n_d}$. -/
def idError {n_d : ℕ} (x_d x_nn : EuclideanSpace ℝ (Fin n_d)) : EuclideanSpace ℝ (Fin n_d) :=
  x_d - x_nn

theorem idError_def {n_d : ℕ} (x_d x_nn : EuclideanSpace ℝ (Fin n_d)) :
    idError x_d x_nn = x_d - x_nn := by rfl

@[simp, grind =] theorem idError_apply {n_d : ℕ} (x_d x_nn : EuclideanSpace ℝ (Fin n_d))
    (i : Fin n_d) : idError x_d x_nn i = x_d i - x_nn i := by
  rw [idError_def]; rfl

/-- Unreduced error nonlinearity
$\tilde{\phi}(e, x_d, x_a, u, t) := A_d x_d + C_d f(x_d, x_a) + B u + w_0 h -
A_{nn} x_{nn} - B_{nn} \rho(x_{nn}) - C_{nn} \gamma(u) - A e$. -/
noncomputable def tildePhi {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) (e x_d x_nn : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n_d) :=
  Matrix.toEuclideanLin sys.matAd x_d + Matrix.toEuclideanLin sys.matCd (sys.f x_d x_a) +
    Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h -
    Matrix.toEuclideanLin dnn.matAnn x_nn - Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_nn) -
    Matrix.toEuclideanLin dnn.matCnn (dnn.gamma u) - Matrix.toEuclideanLin A e

theorem tildePhi_def {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) (e x_d x_nn : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) (u : EuclideanSpace ℝ (Fin m)) :
    tildePhi sys dnn A e x_d x_nn x_a u =
      Matrix.toEuclideanLin sys.matAd x_d + Matrix.toEuclideanLin sys.matCd (sys.f x_d x_a) +
        Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h -
        Matrix.toEuclideanLin dnn.matAnn x_nn - Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_nn) -
        Matrix.toEuclideanLin dnn.matCnn (dnn.gamma u) - Matrix.toEuclideanLin A e := by rfl

/-- Index-1 reduced error nonlinearity obtained by substituting $x_a = \ell(x_d)$ and
$x_{nn} = x_d - e$:
$\phi(e, x_d, u, t) := A_d x_d + C_d f(x_d, \ell(x_d)) + B u + w_0 h -
A_{nn} x_d - (A - A_{nn}) e - B_{nn} \rho(x_d - e) - C_{nn} \gamma(u)$. -/
noncomputable def phi {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) (e x_d : EuclideanSpace ℝ (Fin n_d))
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n_d) :=
  Matrix.toEuclideanLin sys.matAd x_d + Matrix.toEuclideanLin sys.matCd (sys.f x_d (ℓ x_d)) +
    Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h -
    Matrix.toEuclideanLin dnn.matAnn x_d - Matrix.toEuclideanLin (A - dnn.matAnn) e -
    Matrix.toEuclideanLin dnn.matBnn (dnn.rho (x_d - e)) -
    Matrix.toEuclideanLin dnn.matCnn (dnn.gamma u)

theorem phi_def {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) (e x_d : EuclideanSpace ℝ (Fin n_d))
    (u : EuclideanSpace ℝ (Fin m)) :
    phi sys dnn ℓ A e x_d u =
      Matrix.toEuclideanLin sys.matAd x_d + Matrix.toEuclideanLin sys.matCd (sys.f x_d (ℓ x_d)) +
        Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h -
        Matrix.toEuclideanLin dnn.matAnn x_d - Matrix.toEuclideanLin (A - dnn.matAnn) e -
        Matrix.toEuclideanLin dnn.matBnn (dnn.rho (x_d - e)) -
        Matrix.toEuclideanLin dnn.matCnn (dnn.gamma u) := by rfl

/-- Error-independent part $\phi_0(x_d, u)$ of $\phi$:
$\phi_0(x_d, u) := (A_d - A_{nn}) x_d + C_d f(x_d, \ell(x_d)) + B u + w_0 h -
B_{nn} \rho(x_d) - C_{nn} \gamma(u)$. -/
noncomputable def phi0 {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n_d) :=
  Matrix.toEuclideanLin (sys.matAd - dnn.matAnn) x_d +
    Matrix.toEuclideanLin sys.matCd (sys.f x_d (ℓ x_d)) +
    Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h -
    Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_d) - Matrix.toEuclideanLin dnn.matCnn (dnn.gamma u)

theorem phi0_def {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    phi0 sys dnn ℓ x_d u =
      Matrix.toEuclideanLin (sys.matAd - dnn.matAnn) x_d +
        Matrix.toEuclideanLin sys.matCd (sys.f x_d (ℓ x_d)) +
        Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h -
        Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_d) -
        Matrix.toEuclideanLin dnn.matCnn (dnn.gamma u) := by rfl

/-- Error-dependent part $\phi_1(e, x_d) := -(A - A_{nn}) e +
(B_{nn} \rho(x_d) - B_{nn} \rho(x_d - e))$. -/
noncomputable def phi1 {n_d m n_B n_C : ℕ} (dnn : DifferentialNN n_d m n_B n_C)
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) (e x_d : EuclideanSpace ℝ (Fin n_d)) :
    EuclideanSpace ℝ (Fin n_d) :=
  -Matrix.toEuclideanLin (A - dnn.matAnn) e +
    (Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_d) -
      Matrix.toEuclideanLin dnn.matBnn (dnn.rho (x_d - e)))

theorem phi1_def {n_d m n_B n_C : ℕ} (dnn : DifferentialNN n_d m n_B n_C)
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) (e x_d : EuclideanSpace ℝ (Fin n_d)) :
    phi1 dnn A e x_d =
      -Matrix.toEuclideanLin (A - dnn.matAnn) e +
        (Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_d) -
          Matrix.toEuclideanLin dnn.matBnn (dnn.rho (x_d - e))) := by rfl

/-- **Quadratic Sector-Bound Hypothesis on $\phi$** (Assumption 1):
There exist $L \succ 0$, $K \succ 0$, positive functions $c_0(x_d, u, t), c_1(x_d, u, t) > 0$
with finite suprema $\sup c_0 = c^0 < +\infty$ and $\sup c_1 = c^1 < +\infty$ over
$x_d \in C^1_{n_d}(\mathbb{R}_{\ge 0})$, $u \in C^1_m(\mathbb{R}_{\ge 0})$, $t \ge 0$, such that
$\phi(e, x_d(t), u(t))^\top L \phi(e, x_d(t), u(t)) \le
c_0(x_d, u, t) + c_1(x_d, u, t) e^\top K e$. -/
structure Assumption1 {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (A L K : Matrix (Fin n_d) (Fin n_d) ℝ)
    (c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin n_d)) → (ℝ → EuclideanSpace ℝ (Fin m)) → ℝ → ℝ)
    (c0_sup c1_sup : ℝ) : Prop where
  /-- Weight matrix $L \succ 0$. -/
  posDef_L : L.PosDef
  /-- Error-sector matrix $K \succ 0$. -/
  posDef_K : K.PosDef
  /-- Strict positivity $c_0(x_d, u, t) > 0$ on $C^1$ signals for $t \ge 0$. -/
  c0_pos : ∀ x_d u t, IsC1OnNonneg x_d → IsC1OnNonneg u → 0 ≤ t → 0 < c_0 x_d u t
  /-- Strict positivity $c_1(x_d, u, t) > 0$ on $C^1$ signals for $t \ge 0$. -/
  c1_pos : ∀ x_d u t, IsC1OnNonneg x_d → IsC1OnNonneg u → 0 ≤ t → 0 < c_1 x_d u t
  /-- Exact finite supremum $\sup c_0(x_d, u, t) = c^0$ over $C^1$ signals for $t \ge 0$. -/
  isLUB_c0 : IsLUB {r : ℝ | ∃ x_d u t, IsC1OnNonneg x_d ∧ IsC1OnNonneg u ∧ 0 ≤ t ∧
    r = c_0 x_d u t} c0_sup
  /-- Exact finite supremum $\sup c_1(x_d, u, t) = c^1$ over $C^1$ signals for $t \ge 0$. -/
  isLUB_c1 : IsLUB {r : ℝ | ∃ x_d u t, IsC1OnNonneg x_d ∧ IsC1OnNonneg u ∧ 0 ≤ t ∧
    r = c_1 x_d u t} c1_sup
  /-- Quadratic sector inequality
  $\phi^\top L \phi \le c_0(x_d, u, t) + c_1(x_d, u, t) e^\top K e$. -/
  sector_ineq : ∀ x_d u t e, IsC1OnNonneg x_d → IsC1OnNonneg u → 0 ≤ t →
    Matrix.quadForm L (phi sys dnn ℓ A e (x_d t) (u t)) ≤
      c_0 x_d u t + c_1 x_d u t * Matrix.quadForm K e

/-- **Regularity and Boundedness Hypothesis on $\rho, \gamma, f$** (Assumption 2):
The nonlinearity $\rho$ is Lipschitz, $\gamma(u(t))$ is bounded along every bounded signal
$u \in C^1_m(\mathbb{R}_{\ge 0})$, and $f(s(t), \ell(s(t)))$ is bounded for every bounded signal
$s \in C^1_{n_d}(\mathbb{R}_{\ge 0})$. -/
structure Assumption2 {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)) : Prop where
  /-- Global Lipschitz continuity of $\rho : \mathbb{R}^{n_d} \to \mathbb{R}^{n_B}$. -/
  lipschitz_rho : ∃ K_rho : NNReal, LipschitzWith K_rho dnn.rho
  /-- Boundedness of $\gamma(u(t))$ on $t \ge 0$ for bounded $u \in C^1_m(\mathbb{R}_{\ge 0})$. -/
  bounded_gamma : ∀ u : ℝ → EuclideanSpace ℝ (Fin m), IsC1OnNonneg u →
    (∃ B_u : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ B_u) →
      ∃ M_gamma : ℝ, 0 ≤ M_gamma ∧ ∀ t ≥ 0, ‖dnn.gamma (u t)‖ ≤ M_gamma
  /-- Boundedness of $f(s(t), \ell(s(t)))$ on $t \ge 0$ for bounded
  $s \in C^1_{n_d}(\mathbb{R}_{\ge 0})$. -/
  bounded_f_on_c1 : ∀ s : ℝ → EuclideanSpace ℝ (Fin n_d), IsC1OnNonneg s →
    (∃ B_s : ℝ, ∀ t ≥ 0, ‖s t‖ ≤ B_s) →
      ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ t ≥ 0, ‖sys.f (s t) (ℓ (s t))‖ ≤ M_f

/-- Finite-horizon relaxation of `Assumption2` on a compact interval $[r_1, r_2]$ ($r_1 < r_2$). -/
structure Assumption2OnInterval {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)) (r₁ r₂ : ℝ) : Prop where
  /-- Non-degeneracy of the time interval $[r_1, r_2]$. -/
  lt_interval : r₁ < r₂
  /-- Lipschitz continuity of $\rho$. -/
  lipschitz_rho : ∃ K_rho : NNReal, LipschitzWith K_rho dnn.rho
  /-- Boundedness of $\gamma(u(t))$ on $[r_1, r_2]$ for $u \in C^1_m([r_1, r_2])$. -/
  bounded_gamma : ∀ u : ℝ → EuclideanSpace ℝ (Fin m), IsC1OnInterval r₁ r₂ u →
    ∃ M_gamma : ℝ, 0 ≤ M_gamma ∧ ∀ t ∈ Set.Icc r₁ r₂, ‖dnn.gamma (u t)‖ ≤ M_gamma
  /-- Boundedness of $f(s(t), \ell(s(t)))$ on $[r_1, r_2]$ for $s \in C^1_{n_d}([r_1, r_2])$. -/
  bounded_f_on_interval : ∀ s : ℝ → EuclideanSpace ℝ (Fin n_d), IsC1OnInterval r₁ r₂ s →
    ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ t ∈ Set.Icc r₁ r₂, ‖sys.f (s t) (ℓ (s t))‖ ≤ M_f

/-- **Lyapunov and Riccati-Type Matrix Inequality Hypothesis** (Assumption 3):
There exist $P = P^\top \succ 0$ and $W = W^\top \succ 0$ satisfying
$A^\top P + P A + P L^{-1} P + c^1 K + W \preceq 0$. -/
structure Assumption3 {n_d : ℕ}
    (A L K P W : Matrix (Fin n_d) (Fin n_d) ℝ) (c1_sup : ℝ) : Prop where
  /-- Lyapunov matrix $P = P^\top \succ 0$. -/
  posDef_P : P.PosDef
  /-- Decay rate weight matrix $W = W^\top \succ 0$. -/
  posDef_W : W.PosDef
  /-- Matrix inequality $A^\top P + P A + P L^{-1} P + c^1 K + W \preceq 0$. -/
  lmi_neg_posSemidef : (-(Aᵀ * P + P * A + P * L⁻¹ * P + c1_sup • K + W)).PosSemidef

end Papers.arxiv_2312_07707
