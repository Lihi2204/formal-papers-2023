module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomi Saleva, Jukka Tuomela, "A Method for
   Finding Exact Solutions to the 2D and 3D Euler-Boussinesq Equations in Lagrangian
   Coordinates", arXiv:2309.09692, https://arxiv.org/abs/2309.09692v1, DOI:
   https://doi.org/10.1007/s00021-023-00835-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Definitions for the 2D and 3D Euler--Boussinesq Equations in Lagrangian Coordinates

This module formalizes the foundational notation, differential operators, matrix and Jacobian
minors, Lagrangian momentum and vorticity equations, Cauchy invariants, and separation-of-variables
structures from Section 2 of Tomi Saleva and Jukka Tuomela, *A Method for Finding Exact Solutions
to the 2D and 3D Euler--Boussinesq Equations in Lagrangian Coordinates* (`arXiv:2309.09692v1`).

## Main declarations

* `Papers.arxiv_2309_09692.partialDeriv`: spatial partial derivative $\partial_{z_i} f(z)$ via
  `fderiv`.
* `Papers.arxiv_2309_09692.spatialGrad`: spatial gradient $\nabla f(z) \in \mathbb{R}^n$.
* `Papers.arxiv_2309_09692.jacobianMatrix`: spatial Jacobian matrix
  $dv(z) \in \mathbb{R}^{m\times n}$.
* `Papers.arxiv_2309_09692.det2Vec`: 2D vector determinant $\det(u, w) = u_1 w_2 - u_2 w_1$.
* `Papers.arxiv_2309_09692.det3Vec`: 3D vector determinant
  $\det(u, w, r) = \langle u \times w, r\rangle$.
* `Papers.arxiv_2309_09692.matrixMinor2D`, `Papers.arxiv_2309_09692.matrixMinor3D`: minors
  $p_{ij}$ and $p_{ijk}$ of $A(t)$ (Eq. (2.1)).
* `Papers.arxiv_2309_09692.spatialMinor2D`, `Papers.arxiv_2309_09692.spatialMinor3D`: minors
  $g_{ij}$ and $g_{ijk}$ of $dv(z)$ (Eq. (2.2)).
* `Papers.arxiv_2309_09692.columnWronskian`: $Q_{ij} = \langle A_i', A_j\rangle -
  \langle A_j', A_i\rangle$ (Eq. (2.3)).
* `Papers.arxiv_2309_09692.spatialCrossGrad`: $G_{ij} = \nabla v^i \times \nabla v^j$ (Eq. (2.3)).
* `Papers.arxiv_2309_09692.IsAntiCRPair`, `Papers.arxiv_2309_09692.IsAntiCRPair3D`:
  anti-Cauchy--Riemann pair predicates.
* `Papers.arxiv_2309_09692.cauchyInvariant2D`, `Papers.arxiv_2309_09692.cauchyInvariant3D`:
  2D scalar and 3D vector Cauchy invariants $h$ (Eqs. (2.10)--(2.11)).
* `Papers.arxiv_2309_09692.IsEulerBoussinesqSolution2D`,
  `Papers.arxiv_2309_09692.IsEulerBoussinesqSolution3D`: solutions to the 2D and 3D
  Euler--Boussinesq equations in Lagrangian coordinates.
* `Papers.arxiv_2309_09692.separatedFlow`, `Papers.arxiv_2309_09692.separatedDet2D`,
  `Papers.arxiv_2309_09692.separatedDet3D`, `Papers.arxiv_2309_09692.separatedCauchy2D`,
  `Papers.arxiv_2309_09692.separatedCauchy3D`: separation-of-variables ansatz $\varphi(z,t) =
  A(t)v(z)$ and its Cauchy--Binet and Cauchy-invariant expansions (Eqs. (2.12)--(2.13)).

## Source correspondence

* `main.tex:148-187` (Section 2.1, Eqs. `\label{min-A}`, and
  anti-CR pair definition).
* `main.tex:190-260` (Section 2.2, Eqs. `\label{euler}`).
* `main.tex:266-294` (Section 2.3, Eqs. `\label{det2dja3d}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_09692

open Matrix BigOperators

/-! ### Spatial and temporal differential operators -/

/-- The $i$-th standard basis vector $e_i$ in $\mathbb{R}^n$. -/
noncomputable def stdBasisVec (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

lemma stdBasisVec_def (n : ℕ) (i : Fin n) :
    stdBasisVec n i = Pi.single i 1 := by rfl

@[simp]
lemma stdBasisVec_apply (n : ℕ) (i j : Fin n) :
    stdBasisVec n i j = if j = i then 1 else 0 := by
  simp [stdBasisVec, Pi.single_apply]

/-- Spatial partial derivative $\frac{\partial f}{\partial z_i}(z)$ of
$f : \mathbb{R}^n \to \mathbb{R}$ defined via the Fréchet derivative evaluated on the $i$-th
standard basis vector. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  fderiv ℝ f z (stdBasisVec n i)

lemma partialDeriv_def {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
    partialDeriv i f z = fderiv ℝ f z (stdBasisVec n i) := by rfl

/-- Spatial gradient $\nabla f(z) \in \mathbb{R}^n$ of a scalar function
$f : \mathbb{R}^n \to \mathbb{R}$. -/
noncomputable def spatialGrad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ partialDeriv i f z

lemma spatialGrad_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
    spatialGrad f z = fun i ↦ partialDeriv i f z := by rfl

@[simp]
lemma spatialGrad_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (i : Fin n) :
    spatialGrad f z i = partialDeriv i f z := by rfl

/-- Spatial divergence $\nabla \cdot u(x)$ of a vector field $u : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def spatialDiv {n : ℕ} (u : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, partialDeriv i (fun y ↦ u y i) x

lemma spatialDiv_def {n : ℕ} (u : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    spatialDiv u x = ∑ i : Fin n, partialDeriv i (fun y ↦ u y i) x := by rfl

/-- Spatial Jacobian matrix $dv(z) \in \mathbb{R}^{m \times n}$ of a map
$v : \mathbb{R}^n \to \mathbb{R}^m$, with $(i, j)$-entry $\frac{\partial v^i}{\partial z_j}(z)$. -/
noncomputable def jacobianMatrix {n m : ℕ} (v : (Fin n → ℝ) → (Fin m → ℝ))
    (z : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ partialDeriv j (fun w ↦ v w i) z

lemma jacobianMatrix_def {n m : ℕ} (v : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) :
    jacobianMatrix v z = Matrix.of fun i j ↦ partialDeriv j (fun w ↦ v w i) z := by rfl

@[simp]
lemma jacobianMatrix_apply {n m : ℕ} (v : (Fin n → ℝ) → (Fin m → ℝ))
    (z : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    jacobianMatrix v z i j = partialDeriv j (fun w ↦ v w i) z := by rfl

/-- First time derivative $\varphi'(z, t) = \frac{\partial \varphi}{\partial t}(z, t)$ of a
time-dependent spatial map $\varphi : \mathbb{R}^n \to \mathbb{R} \to \mathbb{R}^k$. -/
noncomputable def timeDerivVec {n k : ℕ} (φ : (Fin n → ℝ) → ℝ → (Fin k → ℝ))
    (z : Fin n → ℝ) (t : ℝ) : Fin k → ℝ :=
  fun i ↦ deriv (fun s ↦ φ z s i) t

lemma timeDerivVec_def {n k : ℕ} (φ : (Fin n → ℝ) → ℝ → (Fin k → ℝ))
    (z : Fin n → ℝ) (t : ℝ) :
    timeDerivVec φ z t = fun i ↦ deriv (fun s ↦ φ z s i) t := by rfl

@[simp]
lemma timeDerivVec_apply {n k : ℕ} (φ : (Fin n → ℝ) → ℝ → (Fin k → ℝ))
    (z : Fin n → ℝ) (t : ℝ) (i : Fin k) :
    timeDerivVec φ z t i = deriv (fun s ↦ φ z s i) t := by rfl

/-- Second time derivative $\varphi''(z, t) = \frac{\partial^2 \varphi}{\partial t^2}(z, t)$ of a
time-dependent spatial map $\varphi : \mathbb{R}^n \to \mathbb{R} \to \mathbb{R}^k$. -/
noncomputable def timeDeriv2Vec {n k : ℕ} (φ : (Fin n → ℝ) → ℝ → (Fin k → ℝ))
    (z : Fin n → ℝ) (t : ℝ) : Fin k → ℝ :=
  timeDerivVec (timeDerivVec φ) z t

lemma timeDeriv2Vec_def {n k : ℕ} (φ : (Fin n → ℝ) → ℝ → (Fin k → ℝ))
    (z : Fin n → ℝ) (t : ℝ) :
    timeDeriv2Vec φ z t = timeDerivVec (timeDerivVec φ) z t := by rfl

@[simp]
lemma timeDeriv2Vec_apply {n k : ℕ} (φ : (Fin n → ℝ) → ℝ → (Fin k → ℝ))
    (z : Fin n → ℝ) (t : ℝ) (i : Fin k) :
    timeDeriv2Vec φ z t i = deriv (fun s ↦ deriv (fun τ ↦ φ z τ i) s) t := by rfl

/-- Entrywise time derivative $A'(t)$ of a matrix-valued function of time
$A : \mathbb{R} \to \mathbb{R}^{n \times m}$. -/
noncomputable def matrixTimeDeriv {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ A s i j) t

lemma matrixTimeDeriv_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ) :
    matrixTimeDeriv A t = Matrix.of fun i j ↦ deriv (fun s ↦ A s i j) t := by rfl

@[simp]
lemma matrixTimeDeriv_apply {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (i : Fin n) (j : Fin m) :
    matrixTimeDeriv A t i j = deriv (fun s ↦ A s i j) t := by rfl

/-! ### Section 2.1: Minors, Wronskians, cross gradients, and anti-CR pairs -/

/-- Two-dimensional determinant $\det(u, w) = u_1 w_2 - u_2 w_1$ of two vectors
$u, w \in \mathbb{R}^2$. -/
def det2Vec (u w : Fin 2 → ℝ) : ℝ :=
  u 0 * w 1 - u 1 * w 0

lemma det2Vec_def (u w : Fin 2 → ℝ) :
    det2Vec u w = u 0 * w 1 - u 1 * w 0 := by rfl

@[simp]
lemma det2Vec_self (u : Fin 2 → ℝ) : det2Vec u u = 0 := by
  simp only [det2Vec]
  ring

lemma det2Vec_swap (u w : Fin 2 → ℝ) : det2Vec w u = -det2Vec u w := by
  simp only [det2Vec]
  ring

/-- Three-dimensional determinant $\det(u, w, r) = \langle u \times w, r\rangle$ of three vectors
$u, w, r \in \mathbb{R}^3$. -/
def det3Vec (u w r : Fin 3 → ℝ) : ℝ :=
  crossProduct u w ⬝ᵥ r

lemma det3Vec_def (u w r : Fin 3 → ℝ) :
    det3Vec u w r = crossProduct u w ⬝ᵥ r := by rfl

/-- The $j$-th column vector $A_j(t) \in \mathbb{R}^n$ of $A(t) \in \mathbb{R}^{n \times m}$. -/
def matrixCol {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) : Fin n → ℝ :=
  fun r ↦ A r j

lemma matrixCol_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    matrixCol A j = fun r ↦ A r j := by rfl

@[simp]
lemma matrixCol_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (r : Fin n) :
    matrixCol A j r = A r j := by rfl

/-- 2D matrix minor $p_{ij}(t) = \det(A_i(t), A_j(t))$ of
$A : \mathbb{R} \to \mathbb{R}^{2\times m}$ (Section 2.1, Eq. (2.1)). -/
def matrixMinor2D {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin m) ℝ) (i j : Fin m) (t : ℝ) : ℝ :=
  det2Vec (matrixCol (A t) i) (matrixCol (A t) j)

lemma matrixMinor2D_def {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin m) ℝ) (i j : Fin m) (t : ℝ) :
    matrixMinor2D A i j t = det2Vec (matrixCol (A t) i) (matrixCol (A t) j) := by rfl

@[simp]
lemma matrixMinor2D_apply {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin m) ℝ) (i j : Fin m) (t : ℝ) :
    matrixMinor2D A i j t = A t 0 i * A t 1 j - A t 1 i * A t 0 j := by rfl

/-- 3D matrix minor $p_{ijk}(t) = \det(A_i(t), A_j(t), A_k(t))$ of
$A : \mathbb{R} \to \mathbb{R}^{3\times m}$ (Section 2.1, Eq. (2.1)). -/
def matrixMinor3D {m : ℕ} (A : ℝ → Matrix (Fin 3) (Fin m) ℝ) (i j k : Fin m) (t : ℝ) : ℝ :=
  det3Vec (matrixCol (A t) i) (matrixCol (A t) j) (matrixCol (A t) k)

lemma matrixMinor3D_def {m : ℕ} (A : ℝ → Matrix (Fin 3) (Fin m) ℝ) (i j k : Fin m) (t : ℝ) :
    matrixMinor3D A i j k t =
      det3Vec (matrixCol (A t) i) (matrixCol (A t) j) (matrixCol (A t) k) := by rfl

/-- 2D Jacobian minor $g_{ij}(z) = \det(\nabla v^i(z), \nabla v^j(z))$ of
$v : \mathbb{R}^2 \to \mathbb{R}^m$ (Section 2.1, Eq. (2.2)). -/
noncomputable def spatialMinor2D {m : ℕ} (v : (Fin 2 → ℝ) → (Fin m → ℝ))
    (i j : Fin m) (z : Fin 2 → ℝ) : ℝ :=
  det2Vec (spatialGrad (fun w ↦ v w i) z) (spatialGrad (fun w ↦ v w j) z)

lemma spatialMinor2D_def {m : ℕ} (v : (Fin 2 → ℝ) → (Fin m → ℝ))
    (i j : Fin m) (z : Fin 2 → ℝ) :
    spatialMinor2D v i j z =
      det2Vec (spatialGrad (fun w ↦ v w i) z) (spatialGrad (fun w ↦ v w j) z) := by rfl

/-- 3D Jacobian minor $g_{ijk}(z) = \det(\nabla v^i(z), \nabla v^j(z), \nabla v^k(z))$ of
$v : \mathbb{R}^3 \to \mathbb{R}^m$ (Section 2.1, Eq. (2.2)). -/
noncomputable def spatialMinor3D {m : ℕ} (v : (Fin 3 → ℝ) → (Fin m → ℝ))
    (i j k : Fin m) (z : Fin 3 → ℝ) : ℝ :=
  det3Vec (spatialGrad (fun w ↦ v w i) z)
    (spatialGrad (fun w ↦ v w j) z) (spatialGrad (fun w ↦ v w k) z)

lemma spatialMinor3D_def {m : ℕ} (v : (Fin 3 → ℝ) → (Fin m → ℝ))
    (i j k : Fin m) (z : Fin 3 → ℝ) :
    spatialMinor3D v i j k z =
      det3Vec (spatialGrad (fun w ↦ v w i) z)
        (spatialGrad (fun w ↦ v w j) z) (spatialGrad (fun w ↦ v w k) z) := by rfl

/-- Column Wronskian pairing $Q_{ij}(t) = \langle A_i'(t), A_j(t)\rangle -
\langle A_j'(t), A_i(t)\rangle$ of $A : \mathbb{R} \to \mathbb{R}^{n \times m}$
(Section 2.1, Eq. (2.3)). -/
noncomputable def columnWronskian {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin m) (t : ℝ) : ℝ :=
  matrixCol (matrixTimeDeriv A t) i ⬝ᵥ matrixCol (A t) j -
    matrixCol (matrixTimeDeriv A t) j ⬝ᵥ matrixCol (A t) i

lemma columnWronskian_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin m) (t : ℝ) :
    columnWronskian A i j t =
      matrixCol (matrixTimeDeriv A t) i ⬝ᵥ matrixCol (A t) j -
        matrixCol (matrixTimeDeriv A t) j ⬝ᵥ matrixCol (A t) i := by rfl

@[simp]
lemma columnWronskian_self {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (i : Fin m) (t : ℝ) :
    columnWronskian A i i t = 0 := by
  simp [columnWronskian]

lemma columnWronskian_swap {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin m) (t : ℝ) :
    columnWronskian A j i t = -columnWronskian A i j t := by
  simp only [columnWronskian]
  ring

/-- Spatial cross-gradient vector $G_{ij}(z) = \nabla v^i(z) \times \nabla v^j(z)$ for
$v : \mathbb{R}^3 \to \mathbb{R}^m$ (Section 2.1, Eq. (2.3)). -/
noncomputable def spatialCrossGrad {m : ℕ} (v : (Fin 3 → ℝ) → (Fin m → ℝ))
    (i j : Fin m) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  crossProduct (spatialGrad (fun w ↦ v w i) z) (spatialGrad (fun w ↦ v w j) z)

lemma spatialCrossGrad_def {m : ℕ} (v : (Fin 3 → ℝ) → (Fin m → ℝ))
    (i j : Fin m) (z : Fin 3 → ℝ) :
    spatialCrossGrad v i j z =
      crossProduct (spatialGrad (fun w ↦ v w i) z) (spatialGrad (fun w ↦ v w j) z) := by rfl

/-- Two scalar functions $f^1, f^2 : \mathbb{R}^2 \to \mathbb{R}$ form an anti-Cauchy--Riemann
(anti-CR) pair on a domain $D \subseteq \mathbb{R}^2$ if $f^1_{10} + f^2_{01} = 0$ and
$f^1_{01} - f^2_{10} = 0$ on $D$ (Section 2.1, `main.tex:181-187`). -/
def IsAntiCRPair (D : Set (Fin 2 → ℝ)) (f₁ f₂ : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ z ∈ D,
    partialDeriv 0 f₁ z + partialDeriv 1 f₂ z = 0 ∧
      partialDeriv 1 f₁ z - partialDeriv 0 f₂ z = 0

@[simp]
lemma isAntiCRPair_iff (D : Set (Fin 2 → ℝ)) (f₁ f₂ : (Fin 2 → ℝ) → ℝ) :
    IsAntiCRPair D f₁ f₂ ↔
      ∀ z ∈ D,
        partialDeriv 0 f₁ z + partialDeriv 1 f₂ z = 0 ∧
          partialDeriv 1 f₁ z - partialDeriv 0 f₂ z = 0 := by rfl

/-- Two scalar functions $f^1, f^2 : \mathbb{R}^3 \to \mathbb{R}$ form an anti-Cauchy--Riemann
pair with respect to $(z_1, z_2)$ on $D \subseteq \mathbb{R}^3$ if $f^1_{100} + f^2_{010} = 0$
and $f^1_{010} - f^2_{100} = 0$ on $D$ (Section 5.2, `main.tex:818-819`). -/
def IsAntiCRPair3D (D : Set (Fin 3 → ℝ)) (f₁ f₂ : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ z ∈ D,
    partialDeriv 0 f₁ z + partialDeriv 1 f₂ z = 0 ∧
      partialDeriv 1 f₁ z - partialDeriv 0 f₂ z = 0

@[simp]
lemma isAntiCRPair3D_iff (D : Set (Fin 3 → ℝ)) (f₁ f₂ : (Fin 3 → ℝ) → ℝ) :
    IsAntiCRPair3D D f₁ f₂ ↔
      ∀ z ∈ D,
        partialDeriv 0 f₁ z + partialDeriv 1 f₂ z = 0 ∧
          partialDeriv 1 f₁ z - partialDeriv 0 f₂ z = 0 := by rfl

/-! ### Section 2.2: Eulerian and Lagrangian Euler--Boussinesq equations -/

/-- A function $F : \mathbb{R}^n \to \mathbb{R} \to \alpha$ is independent of time on a spatial
domain $D \subseteq \mathbb{R}^n$ if $F(z, t_1) = F(z, t_2)$ for all $z \in D$ and
$t_1, t_2 \in \mathbb{R}$. -/
def IsTimeIndependent {n : ℕ} {α : Type*} (D : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → ℝ → α) : Prop :=
  ∀ z ∈ D, ∀ t₁ t₂ : ℝ, F z t₁ = F z t₂

@[simp]
lemma isTimeIndependent_iff {n : ℕ} {α : Type*} (D : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → ℝ → α) :
    IsTimeIndependent D F ↔ ∀ z ∈ D, ∀ t₁ t₂ : ℝ, F z t₁ = F z t₂ := by rfl

/-- Eq. (2.5): the Lagrangian flow map $\varphi$ and Eulerian velocity field $u$
are linked by $\frac{\partial \varphi}{\partial t}(z, t) = u(\varphi(z, t), t)$. -/
def LinksEulerianVelocity {n : ℕ} (D : Set (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) : Prop :=
  ∀ z ∈ D, ∀ t : ℝ, timeDerivVec φ z t = u (φ z t) t

@[simp]
lemma linksEulerianVelocity_iff {n : ℕ} (D : Set (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    LinksEulerianVelocity D φ u ↔
      ∀ z ∈ D, ∀ t : ℝ, timeDerivVec φ z t = u (φ z t) t := by rfl

/-- Eq. (2.6b): Lagrangian momentum equation for the heterogeneous
incompressible Euler equations, $\hat{\rho} d\varphi^T (\varphi'' + g e_n) + \nabla \hat{p} = 0$. -/
def SatisfiesLagrangianMomentum {n : ℕ} (lastIdx : Fin n) (g : ℝ)
    (D : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ρHat pHat : (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∀ z ∈ D, ∀ t : ℝ,
    ρHat z t • ((jacobianMatrix (fun w ↦ φ w t) z)ᵀ.mulVec
      (timeDeriv2Vec φ z t + g • stdBasisVec n lastIdx)) +
      spatialGrad (fun w ↦ pHat w t) z = 0

@[simp]
lemma satisfiesLagrangianMomentum_iff {n : ℕ} (lastIdx : Fin n) (g : ℝ)
    (D : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ρHat pHat : (Fin n → ℝ) → ℝ → ℝ) :
    SatisfiesLagrangianMomentum lastIdx g D φ ρHat pHat ↔
      ∀ z ∈ D, ∀ t : ℝ,
        ρHat z t • ((jacobianMatrix (fun w ↦ φ w t) z)ᵀ.mulVec
          (timeDeriv2Vec φ z t + g • stdBasisVec n lastIdx)) +
          spatialGrad (fun w ↦ pHat w t) z = 0 := by rfl

/-- Eq. (2.7): standard Boussinesq approximation in Lagrangian coordinates,
$d\varphi^T(\overline{\rho}\varphi'' + \hat{\rho} g e_n) + \nabla \hat{p} = 0$. -/
def SatisfiesStandardBoussinesqMomentum {n : ℕ} (lastIdx : Fin n) (ρBar g : ℝ)
    (D : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ρHat pHat : (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∀ z ∈ D, ∀ t : ℝ,
    (jacobianMatrix (fun w ↦ φ w t) z)ᵀ.mulVec
      (ρBar • timeDeriv2Vec φ z t + (ρHat z t * g) • stdBasisVec n lastIdx) +
      spatialGrad (fun w ↦ pHat w t) z = 0

@[simp]
lemma satisfiesStandardBoussinesqMomentum_iff {n : ℕ} (lastIdx : Fin n) (ρBar g : ℝ)
    (D : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ρHat pHat : (Fin n → ℝ) → ℝ → ℝ) :
    SatisfiesStandardBoussinesqMomentum lastIdx ρBar g D φ ρHat pHat ↔
      ∀ z ∈ D, ∀ t : ℝ,
        (jacobianMatrix (fun w ↦ φ w t) z)ᵀ.mulVec
          (ρBar • timeDeriv2Vec φ z t + (ρHat z t * g) • stdBasisVec n lastIdx) +
          spatialGrad (fun w ↦ pHat w t) z = 0 := by rfl

/-- LHS of the 2D Lagrangian Boussinesq vorticity equation (2D version of Eq. (2.9)):
$\sum_{i=1}^2 \det(\nabla \varphi_i'', \nabla \varphi_i) + \det(\nabla \rho, \nabla \varphi_2)$. -/
noncomputable def vorticityLHS2D (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    (ρ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin 2, det2Vec (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
      (spatialGrad (fun w ↦ φ w t i) z)) +
    det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ φ w t 1) z)

lemma vorticityLHS2D_def (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    (ρ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) (t : ℝ) :
    vorticityLHS2D φ ρ z t =
      (∑ i : Fin 2, det2Vec (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
          (spatialGrad (fun w ↦ φ w t i) z)) +
        det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ φ w t 1) z) := by rfl

/-- LHS of the 3D Lagrangian Boussinesq vorticity equation (Eq. (2.9)):
$\sum_{i=1}^3 \nabla \varphi_i'' \times \nabla \varphi_i + \nabla \rho \times \nabla \varphi_3$. -/
noncomputable def vorticityLHS3D (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (ρ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (∑ i : Fin 3, crossProduct (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
      (spatialGrad (fun w ↦ φ w t i) z)) +
    crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ φ w t 2) z)

lemma vorticityLHS3D_def (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (ρ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ) :
    vorticityLHS3D φ ρ z t =
      (∑ i : Fin 3, crossProduct (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
          (spatialGrad (fun w ↦ φ w t i) z)) +
        crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ φ w t 2) z) := by rfl

/-- Eq. (2.11): 2D scalar Cauchy invariant
$h(z, t) = \sum_{i=1}^2 \det(\nabla \varphi_i', \nabla \varphi_i) +
\det(\nabla \rho, \nabla \Phi_2)$, where $\Phi_2$ is a time antiderivative of $\varphi_2$. -/
noncomputable def cauchyInvariant2D (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    (ρ : (Fin 2 → ℝ) → ℝ) (Φ₂ : (Fin 2 → ℝ) → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin 2, det2Vec (spatialGrad (fun w ↦ timeDerivVec φ w t i) z)
      (spatialGrad (fun w ↦ φ w t i) z)) +
    det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ Φ₂ w t) z)

lemma cauchyInvariant2D_def (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    (ρ : (Fin 2 → ℝ) → ℝ) (Φ₂ : (Fin 2 → ℝ) → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ) :
    cauchyInvariant2D φ ρ Φ₂ z t =
      (∑ i : Fin 2, det2Vec (spatialGrad (fun w ↦ timeDerivVec φ w t i) z)
          (spatialGrad (fun w ↦ φ w t i) z)) +
        det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ Φ₂ w t) z) := by rfl

/-- Eq. (2.10): 3D vector Cauchy invariant
$h(z, t) = \sum_{i=1}^3 \nabla \varphi_i' \times \nabla \varphi_i +
\nabla \rho \times \nabla \Phi_3$, where $\Phi_3$ is a time antiderivative of $\varphi_3$. -/
noncomputable def cauchyInvariant3D (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (ρ : (Fin 3 → ℝ) → ℝ) (Φ₃ : (Fin 3 → ℝ) → ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (∑ i : Fin 3, crossProduct (spatialGrad (fun w ↦ timeDerivVec φ w t i) z)
      (spatialGrad (fun w ↦ φ w t i) z)) +
    crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ Φ₃ w t) z)

lemma cauchyInvariant3D_def (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (ρ : (Fin 3 → ℝ) → ℝ) (Φ₃ : (Fin 3 → ℝ) → ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) :
    cauchyInvariant3D φ ρ Φ₃ z t =
      (∑ i : Fin 3, crossProduct (spatialGrad (fun w ↦ timeDerivVec φ w t i) z)
          (spatialGrad (fun w ↦ φ w t i) z)) +
        crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ Φ₃ w t) z) := by rfl

/-- Differential form of the 2D Lagrangian Euler--Boussinesq equations on a domain
$D \subseteq \mathbb{R}^2$: non-vanishing Jacobian determinant $\det(d\varphi) \ne 0$,
volume preservation $\frac{d}{dt}\det(d\varphi) = 0$, mass conservation $\frac{d}{dt}\rho = 0$,
and 2D Boussinesq vorticity balance $\sum_{i=1}^2 \det(\nabla \varphi_i'', \nabla \varphi_i) +
\det(\nabla \rho, \nabla \varphi_2) = 0$. -/
def IsEulerBoussinesqSolution2D (D : Set (Fin 2 → ℝ))
    (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ → ℝ) : Prop :=
  (∀ z ∈ D, ∀ t : ℝ, (jacobianMatrix (fun w ↦ φ w t) z).det ≠ 0) ∧
    (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ (jacobianMatrix (fun w ↦ φ w s) z).det) t = 0) ∧
    (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ ρ z s) t = 0) ∧
    (∀ z ∈ D, ∀ t : ℝ, vorticityLHS2D φ (fun w ↦ ρ w t) z t = 0)

@[simp]
lemma isEulerBoussinesqSolution2D_iff (D : Set (Fin 2 → ℝ))
    (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ → ℝ) :
    IsEulerBoussinesqSolution2D D φ ρ ↔
      (∀ z ∈ D, ∀ t : ℝ, (jacobianMatrix (fun w ↦ φ w t) z).det ≠ 0) ∧
        (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ (jacobianMatrix (fun w ↦ φ w s) z).det) t = 0) ∧
        (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ ρ z s) t = 0) ∧
        (∀ z ∈ D, ∀ t : ℝ, vorticityLHS2D φ (fun w ↦ ρ w t) z t = 0) := by rfl

/-- Differential form of the 3D Lagrangian Euler--Boussinesq equations on a domain
$D \subseteq \mathbb{R}^3$: non-vanishing Jacobian determinant $\det(d\varphi) \ne 0$,
volume preservation $\frac{d}{dt}\det(d\varphi) = 0$, mass conservation $\frac{d}{dt}\rho = 0$,
and 3D Boussinesq vorticity balance (Eq. (2.9))
$\sum_{i=1}^3 \nabla \varphi_i'' \times \nabla \varphi_i +
\nabla \rho \times \nabla \varphi_3 = 0$. -/
def IsEulerBoussinesqSolution3D (D : Set (Fin 3 → ℝ))
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ → ℝ) : Prop :=
  (∀ z ∈ D, ∀ t : ℝ, (jacobianMatrix (fun w ↦ φ w t) z).det ≠ 0) ∧
    (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ (jacobianMatrix (fun w ↦ φ w s) z).det) t = 0) ∧
    (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ ρ z s) t = 0) ∧
    (∀ z ∈ D, ∀ t : ℝ, vorticityLHS3D φ (fun w ↦ ρ w t) z t = 0)

@[simp]
lemma isEulerBoussinesqSolution3D_iff (D : Set (Fin 3 → ℝ))
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ → ℝ) :
    IsEulerBoussinesqSolution3D D φ ρ ↔
      (∀ z ∈ D, ∀ t : ℝ, (jacobianMatrix (fun w ↦ φ w t) z).det ≠ 0) ∧
        (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ (jacobianMatrix (fun w ↦ φ w s) z).det) t = 0) ∧
        (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ ρ z s) t = 0) ∧
        (∀ z ∈ D, ∀ t : ℝ, vorticityLHS3D φ (fun w ↦ ρ w t) z t = 0) := by rfl

/-! ### Section 2.3: Separation of variables ansatz and minor expansions -/

/-- Separation of variables fluid particle map $\varphi(z, t) = A(t) v(z)$
(Section 2.3, `main.tex:268`). -/
def separatedFlow {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (v : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  (A t).mulVec (v z)

lemma separatedFlow_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (v : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) (t : ℝ) :
    separatedFlow A v z t = (A t).mulVec (v z) := by rfl

@[simp]
lemma separatedFlow_apply {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (v : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) (t : ℝ) (r : Fin n) :
    separatedFlow A v z t r = ∑ j : Fin m, A t r j * v z j := by rfl

/-- Ordered 2D Cauchy--Binet minor expansion $\sum_{1 \le i < j \le m} p_{ij}(t) g_{ij}(z)$
(Eq. (2.12)). -/
noncomputable def separatedDet2D {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin m) ℝ)
    (v : (Fin 2 → ℝ) → (Fin m → ℝ)) (z : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then matrixMinor2D A i j t * spatialMinor2D v i j z else 0

lemma separatedDet2D_def {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin m) ℝ)
    (v : (Fin 2 → ℝ) → (Fin m → ℝ)) (z : Fin 2 → ℝ) (t : ℝ) :
    separatedDet2D A v z t =
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then matrixMinor2D A i j t * spatialMinor2D v i j z else 0 := by rfl

/-- Ordered 3D Cauchy--Binet minor expansion $\sum_{1 \le i < j < k \le m} p_{ijk}(t) g_{ijk}(z)$
(Eq. (2.12)). -/
noncomputable def separatedDet3D {m : ℕ} (A : ℝ → Matrix (Fin 3) (Fin m) ℝ)
    (v : (Fin 3 → ℝ) → (Fin m → ℝ)) (z : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
    if i < j ∧ j < k then matrixMinor3D A i j k t * spatialMinor3D v i j k z else 0

lemma separatedDet3D_def {m : ℕ} (A : ℝ → Matrix (Fin 3) (Fin m) ℝ)
    (v : (Fin 3 → ℝ) → (Fin m → ℝ)) (z : Fin 3 → ℝ) (t : ℝ) :
    separatedDet3D A v z t =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        if i < j ∧ j < k then matrixMinor3D A i j k t * spatialMinor3D v i j k z else 0 := by rfl

/-- Separated 2D Cauchy invariant expansion
$\sum_{1 \le i < j \le m} Q_{ij}(t) g_{ij}(z) +
\sum_{i=1}^m y_i(t) \det(\nabla \rho(z), \nabla v^i(z))$ (Eq. (2.13)). -/
noncomputable def separatedCauchy2D {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin m) ℝ)
    (v : (Fin 2 → ℝ) → (Fin m → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ)
    (y : Fin m → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin m,
      if i < j then columnWronskian A i j t * spatialMinor2D v i j z else 0) +
    ∑ i : Fin m, y i t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w i) z)

lemma separatedCauchy2D_def {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin m) ℝ)
    (v : (Fin 2 → ℝ) → (Fin m → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ)
    (y : Fin m → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ) :
    separatedCauchy2D A v ρ y z t =
      (∑ i : Fin m, ∑ j : Fin m,
          if i < j then columnWronskian A i j t * spatialMinor2D v i j z else 0) +
        ∑ i : Fin m, y i t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w i) z) := by rfl

/-- Separated 3D Cauchy invariant expansion
$\sum_{1 \le i < j \le m} Q_{ij}(t) G_{ij}(z) +
\sum_{i=1}^m y_i(t) (\nabla \rho(z) \times \nabla v^i(z))$ (Eq. (2.13)). -/
noncomputable def separatedCauchy3D {m : ℕ} (A : ℝ → Matrix (Fin 3) (Fin m) ℝ)
    (v : (Fin 3 → ℝ) → (Fin m → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ)
    (y : Fin m → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (∑ i : Fin m, ∑ j : Fin m,
      if i < j then columnWronskian A i j t • spatialCrossGrad v i j z else 0) +
    ∑ i : Fin m, y i t • crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ v w i) z)

lemma separatedCauchy3D_def {m : ℕ} (A : ℝ → Matrix (Fin 3) (Fin m) ℝ)
    (v : (Fin 3 → ℝ) → (Fin m → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ)
    (y : Fin m → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ) :
    separatedCauchy3D A v ρ y z t =
      (∑ i : Fin m, ∑ j : Fin m,
          if i < j then columnWronskian A i j t • spatialCrossGrad v i j z else 0) +
        ∑ i : Fin m, y i t • crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ v w i) z) := by
  rfl

/-- Standard 2D rotation matrix $R(\theta) = \begin{pmatrix}\cos\theta & -\sin\theta\\
\sin\theta & \cos\theta\end{pmatrix}$. -/
noncomputable def rotMatrix2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

lemma rotMatrix2D_def (θ : ℝ) :
    rotMatrix2D θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl

@[simp]
lemma rotMatrix2D_zero_zero (θ : ℝ) : rotMatrix2D θ 0 0 = Real.cos θ := by rfl

@[simp]
lemma rotMatrix2D_zero_one (θ : ℝ) : rotMatrix2D θ 0 1 = -Real.sin θ := by rfl

@[simp]
lemma rotMatrix2D_one_zero (θ : ℝ) : rotMatrix2D θ 1 0 = Real.sin θ := by rfl

@[simp]
lemma rotMatrix2D_one_one (θ : ℝ) : rotMatrix2D θ 1 1 = Real.cos θ := by rfl

@[simp]
lemma det_rotMatrix2D (θ : ℝ) : (rotMatrix2D θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMatrix2D_zero_zero, rotMatrix2D_one_one, rotMatrix2D_zero_one, rotMatrix2D_one_zero]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- 3D rotation matrix around the vertical $z_3$-axis (Eq. (5.2)). -/
noncomputable def rotMatrix3DZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]]

lemma rotMatrix3DZ_def (θ : ℝ) :
    rotMatrix3DZ θ =
      Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]] := by
  rfl

@[simp]
lemma det_rotMatrix3DZ (θ : ℝ) : (rotMatrix3DZ θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [rotMatrix3DZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linarith [Real.cos_sq_add_sin_sq θ]

/-! ### Shared calculus API for spatial partial derivatives, gradients, and separated flows -/

@[simp]
lemma partialDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (z : Fin n → ℝ) :
    partialDeriv i (fun _ ↦ c) z = 0 := by
  rw [partialDeriv_def, (hasFDerivAt_const c z).fderiv, zero_apply]

@[simp]
lemma partialDeriv_id_apply {n : ℕ} (i j : Fin n) (z : Fin n → ℝ) :
    partialDeriv i (fun w : Fin n → ℝ ↦ w j) z = if j = i then 1 else 0 := by
  rw [partialDeriv_def]
  have h : HasFDerivAt (fun w : Fin n → ℝ ↦ w j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) z :=
    hasFDerivAt_apply j z
  rw [h.fderiv, ContinuousLinearMap.proj_apply, stdBasisVec_apply]

lemma partialDeriv_add {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialDeriv i (fun w ↦ f w + g w) z = partialDeriv i f z + partialDeriv i g z := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def]
  have h : HasFDerivAt (fun w ↦ f w + g w) (fderiv ℝ f z + fderiv ℝ g z) z :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [h.fderiv, add_apply]

lemma partialDeriv_sub {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialDeriv i (fun w ↦ f w - g w) z = partialDeriv i f z - partialDeriv i g z := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def]
  have h : HasFDerivAt (fun w ↦ f w - g w) (fderiv ℝ f z - fderiv ℝ g z) z :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [h.fderiv, sub_apply]

lemma partialDeriv_neg {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f z) :
    partialDeriv i (fun w ↦ -f w) z = -partialDeriv i f z := by
  rw [partialDeriv_def, partialDeriv_def]
  have h : HasFDerivAt (fun w ↦ -f w) (-fderiv ℝ f z) z := hf.hasFDerivAt.neg
  rw [h.fderiv, neg_apply]

lemma partialDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    {z : Fin n → ℝ} (hf : DifferentiableAt ℝ f z) :
    partialDeriv i (fun w ↦ c * f w) z = c * partialDeriv i f z := by
  rw [partialDeriv_def, partialDeriv_def, (hf.hasFDerivAt.const_mul c).fderiv,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

lemma partialDeriv_mul_const {n : ℕ} (i : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    {z : Fin n → ℝ} (hf : DifferentiableAt ℝ f z) :
    partialDeriv i (fun w ↦ f w * c) z = partialDeriv i f z * c := by
  have h : (fun w ↦ f w * c) = (fun w ↦ c * f w) := by
    ext w
    ring
  rw [h, partialDeriv_const_mul i c hf, mul_comm]

lemma partialDeriv_mul {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialDeriv i (fun w ↦ f w * g w) z =
      partialDeriv i f z * g z + f z * partialDeriv i g z := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def]
  have h : HasFDerivAt (fun w ↦ f w * g w) (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [h.fderiv, add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma partialDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    {F : ι → (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) z) :
    partialDeriv i (fun w ↦ ∑ k ∈ s, F k w) z = ∑ k ∈ s, partialDeriv i (F k) z := by
  rw [partialDeriv_def]
  have hsum : HasFDerivAt (∑ k ∈ s, F k) (∑ k ∈ s, fderiv ℝ (F k) z) z :=
    HasFDerivAt.sum fun k hk ↦ (hF k hk).hasFDerivAt
  have heq : (fun w ↦ ∑ k ∈ s, F k w) = ∑ k ∈ s, F k := by
    ext w
    simp
  rw [heq, hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_def]

lemma partialDeriv_comp_coord {n : ℕ} (i j : Fin n) {f : ℝ → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (z j)) :
    partialDeriv i (fun w : Fin n → ℝ ↦ f (w j)) z =
      if j = i then deriv f (z j) else 0 := by
  rw [partialDeriv_def]
  have hproj : HasFDerivAt (fun w : Fin n → ℝ ↦ w j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) z :=
    hasFDerivAt_apply j z
  have hcomp : HasFDerivAt (fun w : Fin n → ℝ ↦ f (w j))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f (z j))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)) z :=
    (hf.hasDerivAt.hasFDerivAt).comp z hproj
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply, stdBasisVec_apply, smul_eq_mul]
  split_ifs <;> ring

@[simp]
lemma spatialGrad_const {n : ℕ} (c : ℝ) (z : Fin n → ℝ) :
    spatialGrad (fun _ ↦ c) z = 0 := by
  ext i
  simp [spatialGrad_apply]

@[simp]
lemma spatialGrad_coord {n : ℕ} (j : Fin n) (z : Fin n → ℝ) :
    spatialGrad (fun w : Fin n → ℝ ↦ w j) z = stdBasisVec n j := by
  ext i
  rw [spatialGrad_apply, partialDeriv_id_apply, stdBasisVec_apply]
  by_cases hij : j = i <;> simp [hij, eq_comm]

lemma spatialGrad_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    spatialGrad (fun w ↦ f w + g w) z = spatialGrad f z + spatialGrad g z := by
  ext i
  rw [spatialGrad_apply, Pi.add_apply, spatialGrad_apply, spatialGrad_apply,
    partialDeriv_add i hf hg]

lemma spatialGrad_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    spatialGrad (fun w ↦ f w - g w) z = spatialGrad f z - spatialGrad g z := by
  ext i
  rw [spatialGrad_apply, Pi.sub_apply, spatialGrad_apply, spatialGrad_apply,
    partialDeriv_sub i hf hg]

lemma spatialGrad_const_mul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f z) :
    spatialGrad (fun w ↦ c * f w) z = c • spatialGrad f z := by
  ext i
  rw [spatialGrad_apply, Pi.smul_apply, spatialGrad_apply, smul_eq_mul,
    partialDeriv_const_mul i c hf]

lemma spatialGrad_mul_const {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f z) :
    spatialGrad (fun w ↦ f w * c) z = c • spatialGrad f z := by
  have h : (fun w ↦ f w * c) = (fun w ↦ c * f w) := by
    ext w
    ring
  rw [h, spatialGrad_const_mul c hf]

lemma spatialGrad_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) z) :
    spatialGrad (fun w ↦ ∑ k ∈ s, F k w) z = ∑ k ∈ s, spatialGrad (F k) z := by
  ext i
  rw [spatialGrad_apply, Finset.sum_apply, partialDeriv_sum s i hF]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [spatialGrad_apply]

lemma spatialGrad_comp_coord {n : ℕ} (j : Fin n) {f : ℝ → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (z j)) :
    spatialGrad (fun w : Fin n → ℝ ↦ f (w j)) z = deriv f (z j) • stdBasisVec n j := by
  ext i
  rw [spatialGrad_apply, partialDeriv_comp_coord i j hf, Pi.smul_apply, stdBasisVec_apply,
    smul_eq_mul]
  by_cases hij : j = i <;> simp [hij, eq_comm]

/-- Time derivative of a separated flow $\varphi(z, t) = A(t) v(z)$ equals $A'(t) v(z)$ whenever
the entries of $A$ are differentiable at $t$. -/
theorem timeDerivVec_separatedFlow {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (v : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) (t : ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) t) :
    timeDerivVec (separatedFlow A v) z t = (matrixTimeDeriv A t).mulVec (v z) := by
  ext i
  rw [timeDerivVec_apply, Matrix.mulVec, dotProduct]
  have hsum : HasDerivAt (∑ j : Fin m, fun s ↦ A s i j * v z j)
      (∑ j : Fin m, deriv (fun s ↦ A s i j) t * v z j) t :=
    HasDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) ↦
      (hA i j).hasDerivAt.mul_const (v z j)
  have heq : (fun s ↦ separatedFlow A v z s i) = ∑ j : Fin m, fun s ↦ A s i j * v z j := by
    ext s
    simp [separatedFlow_apply]
  rw [heq, hsum.deriv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matrixTimeDeriv_apply]

/-- Second time derivative of a separated flow $\varphi(z, t) = A(t) v(z)$ equals $A''(t) v(z)$. -/
theorem timeDeriv2Vec_separatedFlow {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (v : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) (t : ℝ)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ A τ i j) s)
    (hA' : ∀ i j, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv A s i j) t) :
    timeDeriv2Vec (separatedFlow A v) z t =
      (matrixTimeDeriv (matrixTimeDeriv A) t).mulVec (v z) := by
  rw [timeDeriv2Vec_def]
  have h1 : timeDerivVec (separatedFlow A v) = separatedFlow (matrixTimeDeriv A) v := by
    ext w s i
    rw [timeDerivVec_separatedFlow A v w s (hA s), separatedFlow_def]
  rw [h1]
  exact timeDerivVec_separatedFlow (matrixTimeDeriv A) v z t hA'

/-- The spatial Jacobian matrix of a separated flow $\varphi(z, t) = A(t) v(z)$ factors as
$d\varphi(z, t) = A(t) dv(z)$. -/
theorem jacobianMatrix_separatedFlow {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (v : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) (t : ℝ)
    (hv : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    jacobianMatrix (fun w ↦ separatedFlow A v w t) z = A t * jacobianMatrix v z := by
  ext r j
  rw [jacobianMatrix_apply, Matrix.mul_apply]
  have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      DifferentiableAt ℝ (fun w ↦ A t r k * v w k) z :=
    fun k _ ↦ (hv k).const_mul (A t r k)
  change partialDeriv j (fun w ↦ ∑ k : Fin m, A t r k * v w k) z =
    ∑ k : Fin m, A t r k * jacobianMatrix v z k j
  rw [partialDeriv_sum Finset.univ j hdiff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_const_mul j (A t r k) (hv k), jacobianMatrix_apply]

@[simp]
theorem jacobianMatrix_id (n : ℕ) (z : Fin n → ℝ) :
    jacobianMatrix (id : (Fin n → ℝ) → (Fin n → ℝ)) z = 1 := by
  ext i j
  rw [jacobianMatrix_apply]
  change partialDeriv j (fun w : Fin n → ℝ ↦ w i) z = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  rw [partialDeriv_id_apply, Matrix.one_apply]

end Papers.arxiv_2309_09692
