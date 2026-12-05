module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kiyoshi Sogo, "Discrete Spinning Tops -- Difference equations for Euler, Lagrange, and Kowalevski
tops", arXiv:2309.11746, https://arxiv.org/abs/2309.11746 (DOI: 10.7566/JPSJ.92.114002). Original
paper copyright (c) 2023 Kiyoshi Sogo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.DualNumber

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Euler–Poisson Equations and Integrable Tops

This module formalizes Section 1.1 of Kiyoshi Sogo,
*Discrete Spinning Tops -- Difference equations for Euler, Lagrange, and Kowalevski tops*
(`dKgeneric.tex`).

We model the inertia tensor `diag(A, B, C)`, angular momentum `m = diag(A, B, C) ω`,
the continuous Euler–Poisson differential equations in vector, component, $3 \times 3$
antisymmetric matrix, dual-number (`DualNumber (Matrix (Fin 3) (Fin 3) ℝ)`), and $6 \times 6$
block-matrix Lax–Moser forms, together with the three general conservation laws
(`γ² = const.`, `m · γ = const.`, and total energy `E = (1/2) m · ω + g · γ = const.`)
and the fourth conserved integral for each of the three integrable cases (Euler, Lagrange, and
Kowalevski).

## Main declarations

- `RigidBody.TopParams`: physical parameters `(A, B, C, g)` of a heavy rigid body with inertia
  moments and gravity torque vector `g = m_body g_grav (x₀, y₀, z₀)`.
- `RigidBody.angularMomentum`, `RigidBody.kineticEnergy`, `RigidBody.totalEnergy`,
  `RigidBody.hatMatrix`, `RigidBody.laxMatrix`, `RigidBody.laxGenerator`.
- `RigidBody.IsEulerPoissonSol`: predicate asserting that `(ω, γ)` satisfies the continuous
  Euler–Poisson equations on `ℝ`.
- `RigidBody.isEulerPoissonSol_iff_components`, `RigidBody.isEulerPoissonSol_iff_hatMatrix`,
  `RigidBody.isEulerPoissonSol_iff_dualNumber`, `RigidBody.isEulerPoissonSol_iff_laxBlock`.
- General conservation laws: `RigidBody.IsEulerPoissonSol.gamma_sq_const`,
  `RigidBody.IsEulerPoissonSol.angularMomentum_dot_gamma_const`,
  `RigidBody.IsEulerPoissonSol.totalEnergy_const`.
- Fourth integrals: `RigidBody.IsEulerPoissonSol.euler_angularMomentum_sq_const`,
  `RigidBody.IsEulerPoissonSol.lagrange_omega3_const`,
  `RigidBody.IsEulerPoissonSol.kowalevski_integral_const`,
  `RigidBody.IsEulerPoissonSol.kowalevski_integral_const_of_C_eq_one`,
  `RigidBody.isEulerPoissonSol_kowalevski_separatrix`,
  `RigidBody.exists_kowalevski_unnormalized_c0_not_const`.

## Source correspondence

From `dKgeneric.tex` (Section 1.1, lines 35–140):
- Vector and component Euler–Poisson equations (`\label{EulerPoisson}`, `\label{Euler}`,
  `\label{Poisson}`, lines 39–59): `IsEulerPoissonSol`, `isEulerPoissonSol_iff_components`.
- General conservation laws (`\label{constant}`, lines 61–68):
  `IsEulerPoissonSol.gamma_sq_const`, `IsEulerPoissonSol.angularMomentum_dot_gamma_const`,
  `IsEulerPoissonSol.totalEnergy_const`.
- Integrable fourth integrals (lines 69–78):
  `IsEulerPoissonSol.euler_angularMomentum_sq_const`,
  `IsEulerPoissonSol.lagrange_omega3_const`,
  `IsEulerPoissonSol.kowalevski_integral_const`,
  `IsEulerPoissonSol.kowalevski_integral_const_of_C_eq_one`,
  `exists_kowalevski_unnormalized_c0_not_const`.
- Antisymmetric $3 \times 3$ matrix form, dual-number form (`\label{Audin}`), and $6 \times 6$
  block-matrix form (lines 81–140): `hatMatrix`, `isEulerPoissonSol_iff_hatMatrix`,
  `isEulerPoissonSol_iff_dualNumber`, `isEulerPoissonSol_iff_laxBlock`.

## Formalization notes

In eq. (1.7) (line 78), `c₀` is written as `mg x₀` alongside arbitrary `C` in `A = B = 2C`,
implicitly assuming the `C = 1` normalization introduced later in Section 3.1 (line 293); for
general `C ≠ 0`, `c₀ = mg x₀ / C` is required. See
`exists_kowalevski_unnormalized_c0_not_const` and `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2309_11746.RigidBody

/-- Physical parameters of a heavy rigid body in principal-axis coordinates:
principal moments of inertia `A`, `B`, `C` and gravitational torque vector
`g = m_body g_grav (x₀, y₀, z₀)`. -/
@[ext]
structure TopParams where
  /-- First principal moment of inertia `A`. -/
  A : ℝ
  /-- Second principal moment of inertia `B`. -/
  B : ℝ
  /-- Third principal moment of inertia `C`. -/
  C : ℝ
  /-- Gravity vector `g = mg(x₀, y₀, z₀)` in the body frame. -/
  g : Fin 3 → ℝ

/-- Principal moments of inertia assembled as a `Fin 3 → ℝ` vector `![A, B, C]`. -/
def TopParams.inertia (p : TopParams) : Fin 3 → ℝ :=
  ![p.A, p.B, p.C]

theorem TopParams.inertia_def (p : TopParams) :
    p.inertia = ![p.A, p.B, p.C] := rfl

@[simp]
theorem TopParams.inertia_zero (p : TopParams) : p.inertia 0 = p.A := rfl

@[simp]
theorem TopParams.inertia_one (p : TopParams) : p.inertia 1 = p.B := rfl

@[simp]
theorem TopParams.inertia_two (p : TopParams) : p.inertia 2 = p.C := rfl

/-- Angular momentum `m = diag(A, B, C) ω` in body coordinates. -/
def angularMomentum (p : TopParams) (ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p.A * ω 0, p.B * ω 1, p.C * ω 2]

theorem angularMomentum_def (p : TopParams) (ω : Fin 3 → ℝ) :
    angularMomentum p ω = ![p.A * ω 0, p.B * ω 1, p.C * ω 2] := rfl

@[simp]
theorem angularMomentum_zero (p : TopParams) (ω : Fin 3 → ℝ) :
    angularMomentum p ω 0 = p.A * ω 0 := rfl

@[simp]
theorem angularMomentum_one (p : TopParams) (ω : Fin 3 → ℝ) :
    angularMomentum p ω 1 = p.B * ω 1 := rfl

@[simp]
theorem angularMomentum_two (p : TopParams) (ω : Fin 3 → ℝ) :
    angularMomentum p ω 2 = p.C * ω 2 := rfl

theorem angularMomentum_eq_mulVec (p : TopParams) (ω : Fin 3 → ℝ) :
    angularMomentum p ω = (Matrix.diagonal p.inertia).mulVec ω := by
  ext i
  fin_cases i <;> simp [angularMomentum, TopParams.inertia, Matrix.mulVec_diagonal]

theorem angularMomentum_add (p : TopParams) (ω₁ ω₂ : Fin 3 → ℝ) :
    angularMomentum p (ω₁ + ω₂) = angularMomentum p ω₁ + angularMomentum p ω₂ := by
  ext i
  fin_cases i <;> simp [angularMomentum, mul_add]

theorem angularMomentum_sub (p : TopParams) (ω₁ ω₂ : Fin 3 → ℝ) :
    angularMomentum p (ω₁ - ω₂) = angularMomentum p ω₁ - angularMomentum p ω₂ := by
  ext i
  fin_cases i <;> simp [angularMomentum, mul_sub]

theorem angularMomentum_smul (p : TopParams) (c : ℝ) (ω : Fin 3 → ℝ) :
    angularMomentum p (c • ω) = c • angularMomentum p ω := by
  ext i
  fin_cases i <;> simp [angularMomentum] <;> ring

/-- Symmetry of the inertia pairing: `m(ω₁) · ω₂ = m(ω₂) · ω₁`. -/
theorem angularMomentum_dot_comm (p : TopParams) (ω₁ ω₂ : Fin 3 → ℝ) :
    angularMomentum p ω₁ ⬝ᵥ ω₂ = angularMomentum p ω₂ ⬝ᵥ ω₁ := by
  simp only [angularMomentum, vec3_dotProduct, cons_val]
  ring

/-- Rotational kinetic energy `(1/2) m · ω`. -/
noncomputable def kineticEnergy (p : TopParams) (ω : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (angularMomentum p ω ⬝ᵥ ω)

theorem kineticEnergy_def (p : TopParams) (ω : Fin 3 → ℝ) :
    kineticEnergy p ω = (1 / 2 : ℝ) * (angularMomentum p ω ⬝ᵥ ω) := rfl

/-- Total mechanical energy `E = (1/2) m · ω + g · γ`. -/
noncomputable def totalEnergy (p : TopParams) (ω γ : Fin 3 → ℝ) : ℝ :=
  kineticEnergy p ω + p.g ⬝ᵥ γ

theorem totalEnergy_def (p : TopParams) (ω γ : Fin 3 → ℝ) :
    totalEnergy p ω γ = (1 / 2 : ℝ) * (angularMomentum p ω ⬝ᵥ ω) + p.g ⬝ᵥ γ := rfl

/-! ### Antisymmetric `3 × 3` Matrix Representation and Block Lax–Moser Form -/

/-- The `3 × 3` antisymmetric matrix associated to `v = (v₁, v₂, v₃)` following Sogo (1.8)–(1.9):
`hatMatrix v = [[0, v₃, -v₂], [-v₃, 0, v₁], [v₂, -v₁, 0]]`. -/
def hatMatrix {R : Type*} [Ring R] (v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => v 2
    | 0, 2 => -v 1
    | 1, 0 => -v 2
    | 1, 1 => 0
    | 1, 2 => v 0
    | 2, 0 => v 1
    | 2, 1 => -v 0
    | 2, 2 => 0

theorem hatMatrix_def {R : Type*} [Ring R] (v : Fin 3 → R) :
    hatMatrix v = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 0
      | 0, 1 => v 2
      | 0, 2 => -v 1
      | 1, 0 => -v 2
      | 1, 1 => 0
      | 1, 2 => v 0
      | 2, 0 => v 1
      | 2, 1 => -v 0
      | 2, 2 => 0 := rfl

@[simp]
theorem hatMatrix_transpose {R : Type*} [Ring R] (v : Fin 3 → R) :
    (hatMatrix v)ᵀ = -hatMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMatrix]

theorem hatMatrix_injective {R : Type*} [Ring R] :
    Function.Injective (hatMatrix (R := R)) := by
  intro u v h
  ext i
  fin_cases i
  · exact congr_fun (congr_fun h 1) 2
  · exact congr_fun (congr_fun h 2) 0
  · exact congr_fun (congr_fun h 0) 1

theorem hatMatrix_add {R : Type*} [Ring R] (u v : Fin 3 → R) :
    hatMatrix (u + v) = hatMatrix u + hatMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMatrix, neg_add_rev, add_comm]

theorem hatMatrix_smul {R : Type*} [CommRing R] (c : R) (v : Fin 3 → R) :
    hatMatrix (c • v) = c • hatMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMatrix]

/-- Matrix commutator `[X, Y] = X * Y - Y * X`. -/
def matComm {n R : Type*} [Fintype n] [Ring R] (X Y : Matrix n n R) : Matrix n n R :=
  X * Y - Y * X

theorem matComm_def {n R : Type*} [Fintype n] [Ring R] (X Y : Matrix n n R) :
    matComm X Y = X * Y - Y * X := rfl

/-- The commutator of `hatMatrix` matrices corresponds to the reversed cross product:
`[hatMatrix u, hatMatrix v] = hatMatrix (v × u)`. -/
theorem matComm_hatMatrix {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    matComm (hatMatrix u) (hatMatrix v) = hatMatrix (v ⨯₃ u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matComm, hatMatrix, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_three, cross_apply, cons_val] <;> ring

/-- Action of `hatMatrix u` on a vector `v`: `(hatMatrix u) *ᵥ v = v × u`. -/
theorem hatMatrix_mulVec {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    (hatMatrix u).mulVec v = v ⨯₃ u := by
  refine funext fun
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
  all_goals
    simp only [hatMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
      cross_apply, cons_val]
    ring

/-- The upper-triangular `2 × 2` block matrix `ℒ = [[Γ, M], [0, Γ]]` from Sogo (1.14). -/
def laxMatrix {R : Type*} [Ring R] (Γ M : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R :=
  Matrix.fromBlocks Γ M 0 Γ

theorem laxMatrix_def {R : Type*} [Ring R] (Γ M : Matrix (Fin 3) (Fin 3) R) :
    laxMatrix Γ M = Matrix.fromBlocks Γ M 0 Γ := rfl

/-- The upper-triangular `2 × 2` block generator `ℳ = [[Ω, G], [0, Ω]]` from Sogo (1.14). -/
def laxGenerator {R : Type*} [Ring R] (Ω G : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R :=
  Matrix.fromBlocks Ω G 0 Ω

theorem laxGenerator_def {R : Type*} [Ring R] (Ω G : Matrix (Fin 3) (Fin 3) R) :
    laxGenerator Ω G = Matrix.fromBlocks Ω G 0 Ω := rfl

/-- Commutator identity for the `6 × 6` block matrices:
`[ℳ, ℒ] = [[ [Ω, Γ], [Ω, M] + [G, Γ] ], [ 0, [Ω, Γ] ]]`. -/
theorem matComm_laxGenerator_laxMatrix {R : Type*} [Ring R]
    (Ω G Γ M : Matrix (Fin 3) (Fin 3) R) :
    matComm (laxGenerator Ω G) (laxMatrix Γ M) =
      laxMatrix (matComm Ω Γ) (matComm Ω M + matComm G Γ) := by
  rw [matComm, laxGenerator, laxMatrix, laxMatrix, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [mul_zero, zero_mul, add_zero, zero_add, neg_zero]
  congr 1 <;> simp only [matComm] <;> abel

/-- Commutator in the dual-number ring `DualNumber (Matrix (Fin 3) (Fin 3) R)` implementing
`ε² = 0` from Sogo (1.12). -/
theorem dualNumber_comm {R : Type*} [Ring R]
    (Ω G Γ M : Matrix (Fin 3) (Fin 3) R) :
    let X : DualNumber (Matrix (Fin 3) (Fin 3) R) := ⟨Ω, G⟩
    let Y : DualNumber (Matrix (Fin 3) (Fin 3) R) := ⟨Γ, M⟩
    X * Y - Y * X = ⟨matComm Ω Γ, matComm Ω M + matComm G Γ⟩ := by
  dsimp only
  apply TrivSqZeroExt.ext
  · rfl
  · change (Ω * M + G * Γ) - (Γ * G + M * Ω) = matComm Ω M + matComm G Γ
    simp only [matComm]
    abel

/-! ### Continuous Euler–Poisson Equations and Conservation Laws -/

/-- A differentiable trajectory `(ω, γ) : ℝ → (Fin 3 → ℝ)` satisfies the continuous Euler–Poisson
equations `ṁ = m × ω + γ × g`, `γ̇ = γ × ω` everywhere on `ℝ` (Sogo, eq. (1.1)). -/
def IsEulerPoissonSol (p : TopParams) (ω γ : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s ↦ angularMomentum p (ω s))
      (angularMomentum p (ω t) ⨯₃ ω t + γ t ⨯₃ p.g) t ∧
    HasDerivAt γ (γ t ⨯₃ ω t) t

theorem isEulerPoissonSol_def (p : TopParams) (ω γ : ℝ → Fin 3 → ℝ) :
    IsEulerPoissonSol p ω γ ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ angularMomentum p (ω s))
          (angularMomentum p (ω t) ⨯₃ ω t + γ t ⨯₃ p.g) t ∧
        HasDerivAt γ (γ t ⨯₃ ω t) t := Iff.rfl

/-- Componentwise characterization of the Euler–Poisson equations (Sogo, eqs. (1.2)–(1.3)). -/
theorem isEulerPoissonSol_iff_components (p : TopParams) (ω γ : ℝ → Fin 3 → ℝ) :
    IsEulerPoissonSol p ω γ ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ p.A * ω s 0)
          ((p.B - p.C) * ω t 1 * ω t 2 + (γ t 1 * p.g 2 - γ t 2 * p.g 1)) t ∧
        HasDerivAt (fun s ↦ p.B * ω s 1)
          ((p.C - p.A) * ω t 2 * ω t 0 + (γ t 2 * p.g 0 - γ t 0 * p.g 2)) t ∧
        HasDerivAt (fun s ↦ p.C * ω s 2)
          ((p.A - p.B) * ω t 0 * ω t 1 + (γ t 0 * p.g 1 - γ t 1 * p.g 0)) t ∧
        HasDerivAt (fun s ↦ γ s 0) (γ t 1 * ω t 2 - γ t 2 * ω t 1) t ∧
        HasDerivAt (fun s ↦ γ s 1) (γ t 2 * ω t 0 - γ t 0 * ω t 2) t ∧
        HasDerivAt (fun s ↦ γ s 2) (γ t 0 * ω t 1 - γ t 1 * ω t 0) t := by
  constructor
  · intro h t
    obtain ⟨hm, hγ⟩ := h t
    have hm' := hasDerivAt_pi.mp hm
    have hγ' := hasDerivAt_pi.mp hγ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert hm' 0 using 1
      · ext s; rfl
      · simp only [angularMomentum, cross_apply, Pi.add_apply, cons_val]; ring
    · convert hm' 1 using 1
      · ext s; rfl
      · simp only [angularMomentum, cross_apply, Pi.add_apply, cons_val]; ring
    · convert hm' 2 using 1
      · ext s; rfl
      · simp only [angularMomentum, cross_apply, Pi.add_apply, cons_val]; ring
    · convert hγ' 0 using 1
      simp only [cross_apply, cons_val]
    · convert hγ' 1 using 1
      simp only [cross_apply, cons_val]
    · convert hγ' 2 using 1
      simp only [cross_apply, cons_val]
  · intro h t
    obtain ⟨h0, h1, h2, g0, g1, g2⟩ := h t
    constructor
    · refine hasDerivAt_pi.mpr fun
        | 0 => ?_
        | 1 => ?_
        | 2 => ?_
      · convert h0 using 1
        · ext s; rfl
        · simp only [angularMomentum, cross_apply, Pi.add_apply, cons_val]; ring
      · convert h1 using 1
        · ext s; rfl
        · simp only [angularMomentum, cross_apply, Pi.add_apply, cons_val]; ring
      · convert h2 using 1
        · ext s; rfl
        · simp only [angularMomentum, cross_apply, Pi.add_apply, cons_val]; ring
    · refine hasDerivAt_pi.mpr fun
        | 0 => ?_
        | 1 => ?_
        | 2 => ?_
      · convert g0 using 1
        simp only [cross_apply, cons_val]
      · convert g1 using 1
        simp only [cross_apply, cons_val]
      · convert g2 using 1
        simp only [cross_apply, cons_val]

/-- Helper: entrywise derivative of `hatMatrix (v ·)` equals `hatMatrix (v' t)`. -/
private theorem hasDerivAt_hatMatrix_iff {v : ℝ → Fin 3 → ℝ} {v' : Fin 3 → ℝ} {t : ℝ} :
    (∀ i j : Fin 3, HasDerivAt (fun s ↦ hatMatrix (v s) i j) (hatMatrix v' i j) t) ↔
      HasDerivAt v v' t := by
  constructor
  · intro h
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [hatMatrix] using h 1 2
    · simpa [hatMatrix] using h 2 0
    · simpa [hatMatrix] using h 0 1
  · intro h i j
    have hc := hasDerivAt_pi.mp h
    fin_cases i <;> fin_cases j <;> simp only [hatMatrix, Matrix.of_apply]
    · exact hasDerivAt_const t 0
    · exact hc 2
    · exact (hc 1).neg
    · exact (hc 2).neg
    · exact hasDerivAt_const t 0
    · exact hc 0
    · exact hc 1
    · exact (hc 0).neg
    · exact hasDerivAt_const t 0

/-- Equivalence between the vector Euler–Poisson equations and the `3 × 3` antisymmetric matrix
commutator equations `Ṁ = [Ω, M] + [G, Γ]`, `Γ̇ = [Ω, Γ]` (Sogo, eqs. (1.10)–(1.11)). -/
theorem isEulerPoissonSol_iff_hatMatrix (p : TopParams) (ω γ : ℝ → Fin 3 → ℝ) :
    IsEulerPoissonSol p ω γ ↔
      ∀ t : ℝ,
        (∀ i j : Fin 3,
          HasDerivAt (fun s ↦ hatMatrix (angularMomentum p (ω s)) i j)
            ((matComm (hatMatrix (ω t)) (hatMatrix (angularMomentum p (ω t))) +
              matComm (hatMatrix p.g) (hatMatrix (γ t))) i j) t) ∧
        (∀ i j : Fin 3,
          HasDerivAt (fun s ↦ hatMatrix (γ s) i j)
            (matComm (hatMatrix (ω t)) (hatMatrix (γ t)) i j) t) := by
  constructor
  · intro h t
    obtain ⟨hm, hγ⟩ := h t
    constructor
    · rw [matComm_hatMatrix, matComm_hatMatrix, ← hatMatrix_add]
      exact hasDerivAt_hatMatrix_iff.mpr hm
    · rw [matComm_hatMatrix]
      exact hasDerivAt_hatMatrix_iff.mpr hγ
  · intro h t
    obtain ⟨hM, hΓ⟩ := h t
    rw [matComm_hatMatrix, matComm_hatMatrix, ← hatMatrix_add] at hM
    rw [matComm_hatMatrix] at hΓ
    exact ⟨hasDerivAt_hatMatrix_iff.mp hM, hasDerivAt_hatMatrix_iff.mp hΓ⟩

/-- Equivalence with the `6 × 6` block Lax–Moser matrix equation `dℒ/dt = [ℳ, ℒ]`
(Sogo, eq. (1.14)). -/
theorem isEulerPoissonSol_iff_laxBlock (p : TopParams) (ω γ : ℝ → Fin 3 → ℝ) :
    IsEulerPoissonSol p ω γ ↔
      ∀ t : ℝ, ∀ i j : Fin 3 ⊕ Fin 3,
        HasDerivAt
          (fun s ↦ laxMatrix (hatMatrix (γ s)) (hatMatrix (angularMomentum p (ω s))) i j)
          (matComm (laxGenerator (hatMatrix (ω t)) (hatMatrix p.g))
            (laxMatrix (hatMatrix (γ t)) (hatMatrix (angularMomentum p (ω t)))) i j) t := by
  rw [isEulerPoissonSol_iff_hatMatrix]
  constructor
  · intro h t i j
    obtain ⟨hM, hΓ⟩ := h t
    rw [matComm_laxGenerator_laxMatrix]
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [laxMatrix] using hΓ i j
      | inr j => simpa [laxMatrix] using hM i j
    | inr i =>
      cases j with
      | inl j => simpa [laxMatrix] using hasDerivAt_const t (0 : ℝ)
      | inr j => simpa [laxMatrix] using hΓ i j
  · intro h t
    constructor
    · intro i j
      have hij := h t (Sum.inl i) (Sum.inr j)
      rw [matComm_laxGenerator_laxMatrix] at hij
      simpa [laxMatrix] using hij
    · intro i j
      have hij := h t (Sum.inl i) (Sum.inl j)
      rw [matComm_laxGenerator_laxMatrix] at hij
      simpa [laxMatrix] using hij

/-- Equivalence with the dual-number Lax equation `(d/dt)(Γ + ε M) = [Ω + ε G, Γ + ε M]`
with `ε² = 0` (Sogo, eq. (1.12)). -/
theorem isEulerPoissonSol_iff_dualNumber (p : TopParams) (ω γ : ℝ → Fin 3 → ℝ) :
    IsEulerPoissonSol p ω γ ↔
      ∀ t : ℝ,
        let X : DualNumber (Matrix (Fin 3) (Fin 3) ℝ) := ⟨hatMatrix (ω t), hatMatrix p.g⟩
        let Y : ℝ → DualNumber (Matrix (Fin 3) (Fin 3) ℝ) :=
          fun s ↦ ⟨hatMatrix (γ s), hatMatrix (angularMomentum p (ω s))⟩
        (∀ i j : Fin 3, HasDerivAt (fun s ↦ (Y s).fst i j) ((X * Y t - Y t * X).fst i j) t) ∧
        (∀ i j : Fin 3, HasDerivAt (fun s ↦ (Y s).snd i j) ((X * Y t - Y t * X).snd i j) t) := by
  rw [isEulerPoissonSol_iff_hatMatrix]
  constructor
  · intro h t
    obtain ⟨hM, hΓ⟩ := h t
    have hcomm := dualNumber_comm (hatMatrix (ω t)) (hatMatrix p.g)
      (hatMatrix (γ t)) (hatMatrix (angularMomentum p (ω t)))
    dsimp only
    rw [hcomm]
    exact ⟨hΓ, hM⟩
  · intro h t
    have ht := h t
    dsimp only at ht
    have hcomm := dualNumber_comm (hatMatrix (ω t)) (hatMatrix p.g)
      (hatMatrix (γ t)) (hatMatrix (angularMomentum p (ω t)))
    rw [hcomm] at ht
    exact ⟨ht.2, ht.1⟩

/-- Helper: derivative of the dot product of two differentiable `ℝ → (Fin 3 → ℝ)` curves. -/
private theorem hasDerivAt_dotProduct {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have hu' := hasDerivAt_pi.mp hu
  have hv' := hasDerivAt_pi.mp hv
  have h0 := (hu' 0).mul (hv' 0)
  have h1 := (hu' 1).mul (hv' 1)
  have h2 := (hu' 2).mul (hv' 2)
  have hsum := (h0.add h1).add h2
  convert hsum using 1
  · ext s; simp [vec3_dotProduct]
  · simp [vec3_dotProduct]; ring

/-- Conservation law 1 (Sogo, eq. (1.4)): `γ(t) · γ(t)` is constant along any Euler–Poisson
solution. In particular, if `γ(t₀)² = 1` then `γ(t)² = 1` for all `t`. -/
theorem IsEulerPoissonSol.gamma_sq_const {p : TopParams} {ω γ : ℝ → Fin 3 → ℝ}
    (h : IsEulerPoissonSol p ω γ) (t₁ t₂ : ℝ) :
    γ t₁ ⬝ᵥ γ t₁ = γ t₂ ⬝ᵥ γ t₂ := by
  have hzero : ∀ t : ℝ, deriv (fun s ↦ γ s ⬝ᵥ γ s) t = 0 := by
    intro t
    have hd := hasDerivAt_dotProduct (h t).2 (h t).2
    rw [hd.deriv, dotProduct_comm (γ t ⨯₃ ω t) (γ t), dot_self_cross, add_zero]
  exact is_const_of_deriv_eq_zero
    (fun t ↦ (hasDerivAt_dotProduct (h t).2 (h t).2).differentiableAt) hzero t₁ t₂

/-- Conservation law 2 (Sogo, eq. (1.4)): the vertical angular momentum `m(t) · γ(t)` is constant
along any Euler–Poisson solution. -/
theorem IsEulerPoissonSol.angularMomentum_dot_gamma_const {p : TopParams} {ω γ : ℝ → Fin 3 → ℝ}
    (h : IsEulerPoissonSol p ω γ) (t₁ t₂ : ℝ) :
    angularMomentum p (ω t₁) ⬝ᵥ γ t₁ = angularMomentum p (ω t₂) ⬝ᵥ γ t₂ := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ angularMomentum p (ω s) ⬝ᵥ γ s) 0 t := by
    intro t
    have hd := hasDerivAt_dotProduct (h t).1 (h t).2
    convert hd using 1
    simp only [add_dotProduct, dotProduct_comm (γ t ⨯₃ p.g) (γ t), dot_self_cross, add_zero]
    rw [dotProduct_comm (angularMomentum p (ω t) ⨯₃ ω t) (γ t),
      triple_product_permutation, ← cross_anticomm (ω t) (γ t),
      dotProduct_neg, triple_product_permutation]
    simp only [vec3_dotProduct, cross_apply, cons_val]
    ring
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) t₁ t₂

/-- Conservation law 3 (Sogo, eq. (1.4)): the total energy `E = (1/2) m · ω + g · γ` is constant
along any Euler–Poisson solution when `A, B, C ≠ 0`. -/
theorem IsEulerPoissonSol.totalEnergy_const {p : TopParams} {ω γ : ℝ → Fin 3 → ℝ}
    (h : IsEulerPoissonSol p ω γ) (hA : p.A ≠ 0) (hB : p.B ≠ 0) (hC : p.C ≠ 0)
    (t₁ t₂ : ℝ) :
    totalEnergy p (ω t₁) (γ t₁) = totalEnergy p (ω t₂) (γ t₂) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ totalEnergy p (ω s) (γ s)) 0 t := by
    intro t
    have hm := (h t).1
    have hγ := (h t).2
    have hω : HasDerivAt ω
        ![(angularMomentum p (ω t) ⨯₃ ω t + γ t ⨯₃ p.g) 0 / p.A,
          (angularMomentum p (ω t) ⨯₃ ω t + γ t ⨯₃ p.g) 1 / p.B,
          (angularMomentum p (ω t) ⨯₃ ω t + γ t ⨯₃ p.g) 2 / p.C] t := by
      have hm' := hasDerivAt_pi.mp hm
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · have h0 := (hm' 0).div_const p.A
        simpa [angularMomentum, mul_div_cancel_left₀ _ hA] using h0
      · have h1 := (hm' 1).div_const p.B
        simpa [angularMomentum, mul_div_cancel_left₀ _ hB] using h1
      · have h2 := (hm' 2).div_const p.C
        simpa [angularMomentum, mul_div_cancel_left₀ _ hC] using h2
    have hkin := (hasDerivAt_dotProduct hm hω).const_mul (1 / 2 : ℝ)
    have hpot := hasDerivAt_dotProduct (hasDerivAt_const t p.g) hγ
    have htot := hkin.add hpot
    convert htot using 1
    · ext s
      simp [totalEnergy, kineticEnergy]
    · simp only [vec3_dotProduct, angularMomentum, cross_apply, Pi.add_apply, cons_val,
        Pi.zero_apply]
      field_simp [hA, hB, hC]
      ring
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) t₁ t₂

/-! ### Fourth Conserved Integrals in the Three Integrable Cases -/

/-- Euler top (`g = 0`, Sogo eq. (1.5)): `m(t)² = m(t) · m(t)` is conserved. -/
theorem IsEulerPoissonSol.euler_angularMomentum_sq_const {p : TopParams} {ω γ : ℝ → Fin 3 → ℝ}
    (h : IsEulerPoissonSol p ω γ) (hg : p.g = 0) (t₁ t₂ : ℝ) :
    angularMomentum p (ω t₁) ⬝ᵥ angularMomentum p (ω t₁) =
      angularMomentum p (ω t₂) ⬝ᵥ angularMomentum p (ω t₂) := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ angularMomentum p (ω s) ⬝ᵥ angularMomentum p (ω s)) 0 t := by
    intro t
    have hm := (h t).1
    rw [hg, map_zero, add_zero] at hm
    have hd := hasDerivAt_dotProduct hm hm
    convert hd using 1
    rw [dotProduct_comm (angularMomentum p (ω t) ⨯₃ ω t) (angularMomentum p (ω t)),
      dot_self_cross, add_zero]
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) t₁ t₂

/-- Lagrange top (`A = B`, `g₀ = g₁ = 0`, `C ≠ 0`, Sogo eq. (1.6)): `ω₃(t)` is conserved. -/
theorem IsEulerPoissonSol.lagrange_omega3_const {p : TopParams} {ω γ : ℝ → Fin 3 → ℝ}
    (h : IsEulerPoissonSol p ω γ) (hAB : p.A = p.B) (hg0 : p.g 0 = 0) (hg1 : p.g 1 = 0)
    (hC : p.C ≠ 0) (t₁ t₂ : ℝ) :
    ω t₁ 2 = ω t₂ 2 := by
  have hcomp := (isEulerPoissonSol_iff_components p ω γ).mp h
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ ω s 2) 0 t := by
    intro t
    have h2 := (hcomp t).2.2.1
    rw [hAB, sub_self, zero_mul, zero_mul, hg0, hg1, mul_zero, mul_zero, sub_self, add_zero] at h2
    have h2' := h2.div_const p.C
    simpa [mul_div_cancel_left₀ _ hC] using h2'
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) t₁ t₂

/-- Kowalevski complex coordinate `ξ = (ω₁ + i ω₂)² - c₀ (γ₁ + i γ₂)` squared modulus
`k² = |ξ|² = ((ω₁² - ω₂²) - c₀ γ₁)² + (2 ω₁ ω₂ - c₀ γ₂)²` (Sogo, eq. (1.7)). -/
def kowalevskiIntegral (c₀ : ℝ) (ω γ : Fin 3 → ℝ) : ℝ :=
  (ω 0 ^ 2 - ω 1 ^ 2 - c₀ * γ 0) ^ 2 + (2 * ω 0 * ω 1 - c₀ * γ 1) ^ 2

theorem kowalevskiIntegral_def (c₀ : ℝ) (ω γ : Fin 3 → ℝ) :
    kowalevskiIntegral c₀ ω γ =
      (ω 0 ^ 2 - ω 1 ^ 2 - c₀ * γ 0) ^ 2 + (2 * ω 0 * ω 1 - c₀ * γ 1) ^ 2 := rfl

/-- Kowalevski top (`A = B = 2C`, `C ≠ 0`, `g₁ = g₂ = 0`, `c₀ = g₀ / C`, Sogo eq. (1.7)):
the Kowalevski fourth integral `k² = |(ω₁ + i ω₂)² - (g₀ / C)(γ₁ + i γ₂)|²` is conserved.
Note that for the paper's normalization `C = 1` (Section 3.1), `g₀ / C = c₀ = mgx₀`. -/
theorem IsEulerPoissonSol.kowalevski_integral_const {p : TopParams} {ω γ : ℝ → Fin 3 → ℝ}
    (h : IsEulerPoissonSol p ω γ) (hA : p.A = 2 * p.C) (hB : p.B = 2 * p.C) (hC : p.C ≠ 0)
    (hg1 : p.g 1 = 0) (hg2 : p.g 2 = 0) (t₁ t₂ : ℝ) :
    kowalevskiIntegral (p.g 0 / p.C) (ω t₁) (γ t₁) =
      kowalevskiIntegral (p.g 0 / p.C) (ω t₂) (γ t₂) := by
  have hcomp := (isEulerPoissonSol_iff_components p ω γ).mp h
  have h2C : 2 * p.C ≠ 0 := mul_ne_zero two_ne_zero hC
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ kowalevskiIntegral (p.g 0 / p.C) (ω s) (γ s)) 0 t := by
    intro t
    obtain ⟨h0, h1, _, hg0, hg1', _⟩ := hcomp t
    have hω0 : HasDerivAt (fun s ↦ ω s 0) ((1 / 2 : ℝ) * ω t 1 * ω t 2) t := by
      have hd := h0.div_const p.A
      have hA_ne : p.A ≠ 0 := hA ▸ h2C
      convert hd using 1
      · ext s; exact (mul_div_cancel_left₀ _ hA_ne).symm
      · rw [hA, hB, hg1, hg2]; field_simp [hC]; ring
    have hω1 : HasDerivAt (fun s ↦ ω s 1)
        (-(1 / 2 : ℝ) * ω t 2 * ω t 0 + (p.g 0 / (2 * p.C)) * γ t 2) t := by
      have hd := h1.div_const p.B
      have hB_ne : p.B ≠ 0 := hB ▸ h2C
      convert hd using 1
      · ext s; exact (mul_div_cancel_left₀ _ hB_ne).symm
      · rw [hA, hB, hg2]; field_simp [hC]; ring
    have hu : HasDerivAt (fun s ↦ ω s 0 ^ 2 - ω s 1 ^ 2 - (p.g 0 / p.C) * γ s 0)
        (ω t 2 * (2 * ω t 0 * ω t 1 - (p.g 0 / p.C) * γ t 1)) t := by
      have hd := ((hω0.pow 2).sub (hω1.pow 2)).sub (hg0.const_mul (p.g 0 / p.C))
      convert hd using 1
      field_simp [hC]
      ring
    have hv : HasDerivAt (fun s ↦ 2 * ω s 0 * ω s 1 - (p.g 0 / p.C) * γ s 1)
        (-ω t 2 * (ω t 0 ^ 2 - ω t 1 ^ 2 - (p.g 0 / p.C) * γ t 0)) t := by
      have hd := ((hω0.const_mul 2).mul hω1).sub (hg1'.const_mul (p.g 0 / p.C))
      convert hd using 1
      field_simp [hC]
      ring
    have hsq := (hu.pow 2).add (hv.pow 2)
    convert hsq using 1
    · ext s; simp [kowalevskiIntegral]
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) t₁ t₂

/-- Normalized Kowalevski top (`A = B = 2`, `C = 1`, `g₁ = g₂ = 0`, Sogo eq. (1.7) under `C = 1`):
`k² = |(ω₁ + i ω₂)² - g₀ (γ₁ + i γ₂)|²` is conserved with `c₀ = g₀ = mg x₀`. -/
theorem IsEulerPoissonSol.kowalevski_integral_const_of_C_eq_one {p : TopParams}
    {ω γ : ℝ → Fin 3 → ℝ} (h : IsEulerPoissonSol p ω γ) (hA : p.A = 2) (hB : p.B = 2)
    (hC : p.C = 1) (hg1 : p.g 1 = 0) (hg2 : p.g 2 = 0) (t₁ t₂ : ℝ) :
    kowalevskiIntegral (p.g 0) (ω t₁) (γ t₁) = kowalevskiIntegral (p.g 0) (ω t₂) (γ t₂) := by
  have hk := h.kowalevski_integral_const (by linarith) (by linarith) (by linarith) hg1 hg2 t₁ t₂
  simpa [hC] using hk

/-- Non-degenerate steady rotation of the Kowalevski top (`A = B = 2`, `C = 1`,
`g = (c₀, 0, 0)`) about its first principal axis with constant `ω = (ω₀, 0, 0)` and
`γ = (1, 0, 0)`. -/
theorem isEulerPoissonSol_kowalevski_steady (c₀ ω₀ : ℝ) :
    IsEulerPoissonSol ⟨2, 2, 1, ![c₀, 0, 0]⟩ (fun _ ↦ ![ω₀, 0, 0]) (fun _ ↦ ![1, 0, 0]) := by
  rw [isEulerPoissonSol_iff_components]
  intro t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa using hasDerivAt_const t _

/-- Non-steady pendulum-separatrix solution of the Kowalevski top for arbitrary `C, α : ℝ`
with `A = B = 2C` and `g = (2 C α², 0, 0)` (`g₀ / C = 2 α²`):
`ω(t) = (0, 2 α sech(α t), 0)` and `γ(t) = (1 - 2 sech²(α t), 0, -2 sech(α t) tanh(α t))`
satisfy the Euler–Poisson equations and stay on the unit sphere `γ² = 1` for all `t : ℝ`. -/
theorem isEulerPoissonSol_kowalevski_separatrix (C α : ℝ) :
    let p : TopParams := ⟨2 * C, 2 * C, C, ![2 * C * α ^ 2, 0, 0]⟩
    let ω : ℝ → Fin 3 → ℝ := fun t ↦ ![0, 2 * α / Real.cosh (α * t), 0]
    let γ : ℝ → Fin 3 → ℝ := fun t ↦
      ![1 - 2 / Real.cosh (α * t) ^ 2, 0,
        -2 * Real.sinh (α * t) / Real.cosh (α * t) ^ 2]
    IsEulerPoissonSol p ω γ ∧ ∀ t : ℝ, γ t ⬝ᵥ γ t = 1 := by
  intro p ω γ
  have hcosh_ne : ∀ t : ℝ, Real.cosh (α * t) ≠ 0 := fun t ↦ ne_of_gt (Real.cosh_pos (α * t))
  constructor
  · rw [isEulerPoissonSol_iff_components]
    intro t
    have hcu : HasDerivAt (fun s ↦ Real.cosh (α * s)) (α * Real.sinh (α * t)) t := by
      have hd := (Real.hasDerivAt_cosh (α * t)).comp t ((hasDerivAt_id t).const_mul α)
      convert hd using 1
      · funext s; rfl
      · ring
    have hsu : HasDerivAt (fun s ↦ Real.sinh (α * s)) (α * Real.cosh (α * t)) t := by
      have hd := (Real.hasDerivAt_sinh (α * t)).comp t ((hasDerivAt_id t).const_mul α)
      convert hd using 1
      · funext s; rfl
      · ring
    have hu_ne : Real.cosh (α * t) ≠ 0 := hcosh_ne t
    have hu2_ne : Real.cosh (α * t) ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
    have hhyp : Real.sinh (α * t) ^ 2 = Real.cosh (α * t) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (α * t)]
    have hcu2 : HasDerivAt (fun s ↦ Real.cosh (α * s) ^ 2)
        (2 * Real.cosh (α * t) * (α * Real.sinh (α * t))) t := by
      convert hcu.pow 2 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [p, ω] using hasDerivAt_const t (0 : ℝ)
    · have hd := ((hasDerivAt_const t (4 * C * α)).div hcu hu_ne)
      convert hd using 1
      · ext s; simp [p, ω]; ring
      · simp only [p, ω, γ, cons_val]; field_simp [hu_ne]; ring
    · convert hasDerivAt_const t (0 : ℝ) using 1
      · ext s; simp [p, ω]
      · simp [p, ω, γ]
    · have hd := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_const t (2 : ℝ)).div hcu2 hu2_ne)
      convert hd using 1
      · funext s; simp [γ]
      · simp only [ω, γ, cons_val]; field_simp [hu_ne]; ring
    · simpa [ω, γ] using hasDerivAt_const t (0 : ℝ)
    · have hd := ((hsu.const_mul (-2 : ℝ)).div hcu2 hu2_ne)
      convert hd using 1
      · funext s; simp [γ]
      · simp only [ω, γ, cons_val]
        field_simp [hu_ne]
        rw [show Real.sinh (α * t) ^ 2 = Real.cosh (α * t) ^ 2 - 1 from hhyp]
        ring
  · intro t
    have hu_ne : Real.cosh (α * t) ≠ 0 := hcosh_ne t
    have hhyp : Real.sinh (α * t) ^ 2 = Real.cosh (α * t) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (α * t)]
    simp only [γ, vec3_dotProduct, cons_val]
    field_simp [hu_ne]
    nlinarith [hhyp]

/-- Counterexample for eq. (1.7) (`dKgeneric.tex` line 78) without the `C = 1` normalization or
division by `C`: for the physical Kowalevski top `A = B = 4`, `C = 2`, `g = (4, 0, 0)`, the
non-steady separatrix solution `(ω, γ)` stays on `γ² = 1` and solves `IsEulerPoissonSol`, yet
`kowalevskiIntegral (p.g 0)` (`c₀ = mg x₀ = 4`) is non-constant
(`0 ≠ (4 (1 - cosh² 1) / cosh² 1)²`). By contrast, `kowalevskiIntegral (p.g 0 / p.C)`
(`c₀ = mg x₀ / C = 2`) is identically constant. -/
theorem exists_kowalevski_unnormalized_c0_not_const :
    ∃ (p : TopParams) (ω γ : ℝ → Fin 3 → ℝ) (t₁ t₂ : ℝ),
      0 < p.A ∧ 0 < p.B ∧ 0 < p.C ∧ p.A = 2 * p.C ∧ p.B = 2 * p.C ∧
      p.g 1 = 0 ∧ p.g 2 = 0 ∧ (∀ t : ℝ, γ t ⬝ᵥ γ t = 1) ∧
      IsEulerPoissonSol p ω γ ∧
      kowalevskiIntegral (p.g 0) (ω t₁) (γ t₁) ≠
        kowalevskiIntegral (p.g 0) (ω t₂) (γ t₂) := by
  obtain ⟨hsol, hunit⟩ := isEulerPoissonSol_kowalevski_separatrix 2 1
  dsimp only at hsol hunit
  refine ⟨⟨2 * 2, 2 * 2, 2, ![2 * 2 * 1 ^ 2, 0, 0]⟩,
    fun t ↦ ![0, 2 * 1 / Real.cosh (1 * t), 0],
    fun t ↦ ![1 - 2 / Real.cosh (1 * t) ^ 2, 0,
      -2 * Real.sinh (1 * t) / Real.cosh (1 * t) ^ 2],
    0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp, by simp, hunit, hsol, ?_⟩
  have hk0 : kowalevskiIntegral 4
      (![0, 2 * 1 / Real.cosh (1 * 0), 0])
      (![1 - 2 / Real.cosh (1 * 0) ^ 2, 0,
        -2 * Real.sinh (1 * 0) / Real.cosh (1 * 0) ^ 2]) = 0 := by
    simp only [kowalevskiIntegral_def, cons_val, mul_zero, Real.cosh_zero]
    norm_num
  have hcosh1_gt : 1 < Real.cosh 1 := by
    have hsq := Real.cosh_sq_sub_sinh_sq 1
    have hsinh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
    have h1le : 1 ≤ Real.cosh 1 := Real.one_le_cosh 1
    nlinarith [sq_pos_of_pos hsinh_pos]
  have hcosh1_ne : Real.cosh 1 ≠ 0 := ne_of_gt (Real.cosh_pos 1)
  have hval1 :
      (0 ^ 2 - (2 * 1 / Real.cosh (1 * 1)) ^ 2 -
        4 * (1 - 2 / Real.cosh (1 * 1) ^ 2)) =
      4 * (1 - Real.cosh 1 ^ 2) / Real.cosh 1 ^ 2 := by
    simp only [one_mul]
    field_simp [hcosh1_ne]
    ring
  have hne0 : 4 * (1 - Real.cosh 1 ^ 2) / Real.cosh 1 ^ 2 ≠ 0 := by
    have hnum : 1 - Real.cosh 1 ^ 2 ≠ 0 := by nlinarith
    exact div_ne_zero (mul_ne_zero (by norm_num) hnum) (pow_ne_zero 2 hcosh1_ne)
  have hk1_pos : 0 < kowalevskiIntegral 4
      (![0, 2 * 1 / Real.cosh (1 * 1), 0])
      (![1 - 2 / Real.cosh (1 * 1) ^ 2, 0,
        -2 * Real.sinh (1 * 1) / Real.cosh (1 * 1) ^ 2]) := by
    simp only [kowalevskiIntegral_def, cons_val]
    rw [hval1]
    have h1 : 0 < (4 * (1 - Real.cosh 1 ^ 2) / Real.cosh 1 ^ 2) ^ 2 := sq_pos_of_ne_zero hne0
    have h2 : (2 * 0 * (2 * 1 / Real.cosh (1 * 1)) - 4 * 0) ^ 2 = 0 := by norm_num
    linarith
  simp only [cons_val] at hk0 hk1_pos ⊢
  linarith

end Papers.arxiv_2309_11746.RigidBody
