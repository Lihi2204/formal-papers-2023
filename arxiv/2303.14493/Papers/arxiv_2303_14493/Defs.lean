module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I V Barashenkov, Frank Smuts, Alexander
   Chernyavsky, "Integrability and trajectory confinement in $\mathcal{PT}$-symmetric waveguide
   arrays", arXiv:2303.14493 (v1), https://arxiv.org/abs/2303.14493, DOI:
   https://doi.org/10.1088/1751-8121/acc3ce. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Definitions for Cross-Stimulated $\mathcal{PT}$-Symmetric Dimers

Dimer ODE vector fields, Stokes/spin projection to `ℝ³`, Bloch-sphere vector fields, canonical
Darboux phase spaces and Hamiltonians, and Kerr fictitious particle potential and parameters.

## Main declarations

* `Papers.arxiv_2303_14493.standardDimerVF`, `linearDimerVF`, `manakovDimerVF`,
  `karthigaDimerVF`, `kerrDimerVF`, `totalPower`: dimer vector fields on `ℂ × ℂ` and total power.
* `Papers.arxiv_2303_14493.stokesVector`, `linearSpinVF`, `kerrSpinVF`: Stokes projection and
  Bloch-sphere vector fields on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2303_14493.Phase2`, `linearPolarToSpin`, `linearHamiltonian`,
  `kerrPolarToSpin`, `kerrConservedXi`, `kerrHamiltonian`: Darboux coordinates and Hamiltonians.
* `Papers.arxiv_2303_14493.kerrBeta`, `kerrEta`, `kerrPotential`, `kerrCritXi`: Kerr
  fictitious particle potential and bifurcation parameter.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

* Eqs. (1), (2), (13), (15), (16): dimer VFs.
* Eqs. (3), (4), (17): `stokesVector`, spin VFs.
* Eqs. (5), (8), (18), (20), (23): polar maps, `H`.
* Eqs. (25), (25b), (26): `kerrPotential`, `kerrEta`, `kerrBeta`, `kerrCritXi`.
-/

public section

namespace Papers.arxiv_2303_14493

open scoped ContDiff

/-! ### Dimer ODE vector fields on `ℂ × ℂ` -/

/-- Vector field of the standard $\mathcal{PT}$-symmetric dimer solved for `(u', v')`. -/
noncomputable def standardDimerVF (γ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.I * p.2 + Complex.I * ((Complex.normSq p.1 : ℝ) : ℂ) * p.1 + (γ : ℂ) * p.1,
   Complex.I * p.1 + Complex.I * ((Complex.normSq p.2 : ℝ) : ℂ) * p.2 - (γ : ℂ) * p.2)

theorem standardDimerVF_def :
    standardDimerVF = fun (γ : ℝ) (p : ℂ × ℂ) ↦
      (Complex.I * p.2 + Complex.I * ((Complex.normSq p.1 : ℝ) : ℂ) * p.1 + (γ : ℂ) * p.1,
       Complex.I * p.1 + Complex.I * ((Complex.normSq p.2 : ℝ) : ℂ) * p.2 - (γ : ℂ) * p.2) :=
  by rfl

@[simp]
theorem standardDimerVF_apply (γ : ℝ) (p : ℂ × ℂ) :
    standardDimerVF γ p =
      (Complex.I * p.2 + Complex.I * ((Complex.normSq p.1 : ℝ) : ℂ) * p.1 + (γ : ℂ) * p.1,
       Complex.I * p.1 + Complex.I * ((Complex.normSq p.2 : ℝ) : ℂ) * p.2 - (γ : ℂ) * p.2) :=
  by rfl

/-- Vector field of the linear cross-stimulated dimer, solved for `(u', v')`. -/
noncomputable def linearDimerVF (γ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.I * p.2 + ((γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
   Complex.I * p.1 - ((γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2)

theorem linearDimerVF_def :
    linearDimerVF = fun (γ : ℝ) (p : ℂ × ℂ) ↦
      (Complex.I * p.2 + ((γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
       Complex.I * p.1 - ((γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2) := by rfl

@[simp]
theorem linearDimerVF_apply (γ : ℝ) (p : ℂ × ℂ) :
    linearDimerVF γ p =
      (Complex.I * p.2 + ((γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
       Complex.I * p.1 - ((γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2) := by rfl

/-- Vector field of the cross-stimulated dimer with Manakov nonlinearity, solved for
`(U', V')`. -/
noncomputable def manakovDimerVF (γ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.I * p.2 + Complex.I * ((Complex.normSq p.1 + Complex.normSq p.2 : ℝ) : ℂ) * p.1 +
      ((γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
   Complex.I * p.1 + Complex.I * ((Complex.normSq p.1 + Complex.normSq p.2 : ℝ) : ℂ) * p.2 -
      ((γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2)

theorem manakovDimerVF_def :
    manakovDimerVF = fun (γ : ℝ) (p : ℂ × ℂ) ↦
      (Complex.I * p.2 + Complex.I * ((Complex.normSq p.1 + Complex.normSq p.2 : ℝ) : ℂ) * p.1 +
          ((γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
       Complex.I * p.1 + Complex.I * ((Complex.normSq p.1 + Complex.normSq p.2 : ℝ) : ℂ) * p.2 -
          ((γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2) := by rfl

@[simp]
theorem manakovDimerVF_apply (γ : ℝ) (p : ℂ × ℂ) :
    manakovDimerVF γ p =
      (Complex.I * p.2 + Complex.I * ((Complex.normSq p.1 + Complex.normSq p.2 : ℝ) : ℂ) * p.1 +
          ((γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
       Complex.I * p.1 + Complex.I * ((Complex.normSq p.1 + Complex.normSq p.2 : ℝ) : ℂ) * p.2 -
          ((γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2) := by rfl

/-- Vector field of the three-parameter Karthiga et al. dimer, solved for `(u', v')`. -/
noncomputable def karthigaDimerVF (α β γ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.I * p.2 + ((α + β * Complex.normSq p.1 + γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
   Complex.I * p.1 - ((α + β * Complex.normSq p.2 + γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2)

theorem karthigaDimerVF_def :
    karthigaDimerVF = fun (α β γ : ℝ) (p : ℂ × ℂ) ↦
      (Complex.I * p.2 + ((α + β * Complex.normSq p.1 + γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
       Complex.I * p.1 - ((α + β * Complex.normSq p.2 + γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2) :=
  by rfl

@[simp]
theorem karthigaDimerVF_apply (α β γ : ℝ) (p : ℂ × ℂ) :
    karthigaDimerVF α β γ p =
      (Complex.I * p.2 + ((α + β * Complex.normSq p.1 + γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
       Complex.I * p.1 - ((α + β * Complex.normSq p.2 + γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2) :=
  by rfl

/-- Vector field of the Kerr cross-stimulated dimer, solved for `(u', v')`. -/
noncomputable def kerrDimerVF (γ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.I * p.2 + Complex.I * ((Complex.normSq p.1 : ℝ) : ℂ) * p.1 +
      ((γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
   Complex.I * p.1 + Complex.I * ((Complex.normSq p.2 : ℝ) : ℂ) * p.2 -
      ((γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2)

theorem kerrDimerVF_def :
    kerrDimerVF = fun (γ : ℝ) (p : ℂ × ℂ) ↦
      (Complex.I * p.2 + Complex.I * ((Complex.normSq p.1 : ℝ) : ℂ) * p.1 +
          ((γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
       Complex.I * p.1 + Complex.I * ((Complex.normSq p.2 : ℝ) : ℂ) * p.2 -
          ((γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2) := by rfl

@[simp]
theorem kerrDimerVF_apply (γ : ℝ) (p : ℂ × ℂ) :
    kerrDimerVF γ p =
      (Complex.I * p.2 + Complex.I * ((Complex.normSq p.1 : ℝ) : ℂ) * p.1 +
          ((γ * Complex.normSq p.2 : ℝ) : ℂ) * p.1,
       Complex.I * p.1 + Complex.I * ((Complex.normSq p.2 : ℝ) : ℂ) * p.2 -
          ((γ * Complex.normSq p.1 : ℝ) : ℂ) * p.2) := by rfl

/-- Total optical power `P = |u|² + |v|²` carried by a two-channel dimer state `(u, v)`. -/
noncomputable def totalPower (p : ℂ × ℂ) : ℝ := Complex.normSq p.1 + Complex.normSq p.2

theorem totalPower_def : totalPower = fun p ↦ Complex.normSq p.1 + Complex.normSq p.2 := by rfl

@[simp]
theorem totalPower_apply (p : ℂ × ℂ) :
    totalPower p = Complex.normSq p.1 + Complex.normSq p.2 := by rfl

/-- Total optical power is nonnegative. -/
theorem totalPower_nonneg (p : ℂ × ℂ) : 0 ≤ totalPower p :=
  add_nonneg (Complex.normSq_nonneg p.1) (Complex.normSq_nonneg p.2)

/-- Total optical power vanishes if and only if both waveguide amplitudes vanish. -/
theorem totalPower_eq_zero_iff (p : ℂ × ℂ) : totalPower p = 0 ↔ p = 0 := by
  rw [totalPower_apply, add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _), Complex.normSq_eq_zero, Complex.normSq_eq_zero, Prod.ext_iff]
  rfl

/-- Total optical power is strictly positive if and only if `(u, v) ≠ 0`. -/
theorem totalPower_pos_iff (p : ℂ × ℂ) : 0 < totalPower p ↔ p ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (totalPower_nonneg p), ne_comm, ne_eq,
    totalPower_eq_zero_iff]

/-- Setting `α = β = 0` in `karthigaDimerVF` recovers `linearDimerVF`. -/
theorem linearDimerVF_eq_karthigaDimerVF_zero (γ : ℝ) :
    linearDimerVF γ = karthigaDimerVF 0 0 γ := by
  funext p; ext <;> simp

/-! ### Stokes / spin projection and Bloch-sphere ODEs -/

/-- Stokes / spin vector `S = (X, Y, Z)` in `EuclideanSpace ℝ (Fin 3)` associated to `(u, v)`,
with `X = Re(ū v)`, `Y = -Im(ū v)`, and `Z = (|u|² - |v|²) / 2`. -/
noncomputable def stokesVector (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(star p.1 * p.2).re, -(star p.1 * p.2).im, (Complex.normSq p.1 - Complex.normSq p.2) / 2]

theorem stokesVector_def :
    stokesVector = fun p ↦
      !₂[(star p.1 * p.2).re, -(star p.1 * p.2).im,
        (Complex.normSq p.1 - Complex.normSq p.2) / 2] := by rfl

@[simp]
theorem stokesVector_apply (p : ℂ × ℂ) :
    stokesVector p =
      !₂[(star p.1 * p.2).re, -(star p.1 * p.2).im,
        (Complex.normSq p.1 - Complex.normSq p.2) / 2] := by rfl

/-- First Stokes component `X = Re(ū v)`. -/
theorem stokesVector_zero (p : ℂ × ℂ) : stokesVector p 0 = (star p.1 * p.2).re := by rfl

/-- Second Stokes component `Y = -Im(ū v)`. -/
theorem stokesVector_one (p : ℂ × ℂ) : stokesVector p 1 = -(star p.1 * p.2).im := by rfl

/-- Third Stokes component `Z = (|u|² - |v|²) / 2`. -/
theorem stokesVector_two (p : ℂ × ℂ) :
    stokesVector p 2 = (Complex.normSq p.1 - Complex.normSq p.2) / 2 := by rfl

/-- Symmetric real-part formula `X = Re(ū v + u v̄) / 2`. -/
theorem stokesVector_zero_eq_symm (p : ℂ × ℂ) :
    stokesVector p 0 = (star p.1 * p.2 + p.1 * star p.2).re / 2 := by
  have h : p.1 * star p.2 = star (star p.1 * p.2) := by simp [mul_comm]
  rw [stokesVector_zero, h, Complex.add_re, Complex.star_def, Complex.conj_re]; ring

/-- Complexified formula `X = (ū v + u v̄) / 2` for the first Stokes component. -/
theorem coe_stokesVector_zero (p : ℂ × ℂ) :
    (stokesVector p 0 : ℂ) = (star p.1 * p.2 + p.1 * star p.2) / 2 := by
  have h : p.1 * star p.2 = star (star p.1 * p.2) := by simp [mul_comm]
  rw [stokesVector_zero, h, Complex.star_def, Complex.add_conj]; simp

/-- Complexified formula `Y = i (ū v - u v̄) / 2` for the second Stokes component. -/
theorem coe_stokesVector_one (p : ℂ × ℂ) :
    (stokesVector p 1 : ℂ) = Complex.I * (star p.1 * p.2 - p.1 * star p.2) / 2 := by
  have h : p.1 * star p.2 = star (star p.1 * p.2) := by simp [mul_comm]
  rw [stokesVector_one, h, Complex.star_def, Complex.sub_conj]
  push_cast; ring_nf; simp

/-- Squared Euclidean norm of the Stokes vector: `‖S‖² = (P / 2)²`. -/
theorem norm_sq_stokesVector (p : ℂ × ℂ) : ‖stokesVector p‖ ^ 2 = (totalPower p / 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    stokesVector_zero, stokesVector_one, stokesVector_two, totalPower_apply]
  have h1 : (star p.1 * p.2).re ^ 2 + (-(star p.1 * p.2).im) ^ 2 =
      Complex.normSq (star p.1 * p.2) := by rw [neg_sq, Complex.normSq_apply, sq, sq]
  rw [h1, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  ring

/-- Euclidean norm of the Stokes vector: `‖S‖ = P / 2`. -/
theorem norm_stokesVector (p : ℂ × ℂ) : ‖stokesVector p‖ = totalPower p / 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (div_nonneg (totalPower_nonneg p) zero_le_two)]
  exact norm_sq_stokesVector p

/-- Bloch-sphere spin vector field for the linear dimer in slow time `τ = 2 t` on radius `R`. -/
noncomputable def linearSpinVF (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[-γ * S 0 * S 2, -(1 + γ * S 1) * S 2, S 1 + γ * (R ^ 2 - S 2 ^ 2)]

theorem linearSpinVF_def :
    linearSpinVF = fun γ R S ↦
      !₂[-γ * S 0 * S 2, -(1 + γ * S 1) * S 2, S 1 + γ * (R ^ 2 - S 2 ^ 2)] := by rfl

@[simp]
theorem linearSpinVF_apply (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    linearSpinVF γ R S =
      !₂[-γ * S 0 * S 2, -(1 + γ * S 1) * S 2, S 1 + γ * (R ^ 2 - S 2 ^ 2)] := by rfl

/-- Bloch-sphere spin vector field for the Kerr dimer in slow time `τ = 2 t` on radius `R`. -/
noncomputable def kerrSpinVF (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[-S 1 * S 2 - γ * S 0 * S 2, -S 2 + S 0 * S 2 - γ * S 1 * S 2, S 1 + γ * (R ^ 2 - S 2 ^ 2)]

theorem kerrSpinVF_def :
    kerrSpinVF = fun γ R S ↦
      !₂[-S 1 * S 2 - γ * S 0 * S 2, -S 2 + S 0 * S 2 - γ * S 1 * S 2,
        S 1 + γ * (R ^ 2 - S 2 ^ 2)] := by rfl

@[simp]
theorem kerrSpinVF_apply (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    kerrSpinVF γ R S =
      !₂[-S 1 * S 2 - γ * S 0 * S 2, -S 2 + S 0 * S 2 - γ * S 1 * S 2,
        S 1 + γ * (R ^ 2 - S 2 ^ 2)] := by rfl

/-! ### Canonical phase space and Hamiltonians -/

/-- Canonical 4-dimensional Darboux phase space `(q, p) ∈ ℝ² × ℝ²` carrying
`TauCeti.stdSymplecticForm`. -/
abbrev Phase2 : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- Polar-to-spin map `(η, θ) ↦ (X, Y)` for the linear cross-stimulated dimer. -/
noncomputable def linearPolarToSpin (γ η θ : ℝ) : ℝ × ℝ :=
  (Real.exp (-η) * Real.cos θ, -γ⁻¹ + Real.exp (-η) * Real.sin θ)

theorem linearPolarToSpin_def :
    linearPolarToSpin = fun γ η θ ↦
      (Real.exp (-η) * Real.cos θ, -γ⁻¹ + Real.exp (-η) * Real.sin θ) := by rfl

@[simp]
theorem linearPolarToSpin_apply (γ η θ : ℝ) :
    linearPolarToSpin γ η θ =
      (Real.exp (-η) * Real.cos θ, -γ⁻¹ + Real.exp (-η) * Real.sin θ) := by rfl

/-- Canonical Hamiltonian of the linear dimer with `z.1 = (η, θ)` and `z.2 = (p_η, p_θ)`. -/
noncomputable def linearHamiltonian (γ : ℝ) (z : Phase2) : ℝ :=
  Real.exp (-2 * z.1 0) - 2 * γ⁻¹ * Real.exp (-z.1 0) * Real.sin (z.1 1) +
    (γ ^ 2 / 4) * (z.2 0) ^ 2

theorem linearHamiltonian_def :
    linearHamiltonian = fun γ z ↦
      Real.exp (-2 * z.1 0) - 2 * γ⁻¹ * Real.exp (-z.1 0) * Real.sin (z.1 1) +
        (γ ^ 2 / 4) * (z.2 0) ^ 2 := by rfl

@[simp]
theorem linearHamiltonian_apply (γ : ℝ) (z : Phase2) :
    linearHamiltonian γ z =
      Real.exp (-2 * z.1 0) - 2 * γ⁻¹ * Real.exp (-z.1 0) * Real.sin (z.1 1) +
        (γ ^ 2 / 4) * (z.2 0) ^ 2 := by rfl

/-- Polar-to-spin map `(η, θ) ↦ (X, Y)` for the Kerr cross-stimulated dimer. -/
noncomputable def kerrPolarToSpin (γ η θ : ℝ) : ℝ × ℝ :=
  (1 / (1 + γ ^ 2) + Real.exp (-η) * Real.cos θ,
   -γ / (1 + γ ^ 2) + Real.exp (-η) * Real.sin θ)

theorem kerrPolarToSpin_def :
    kerrPolarToSpin = fun γ η θ ↦
      (1 / (1 + γ ^ 2) + Real.exp (-η) * Real.cos θ,
       -γ / (1 + γ ^ 2) + Real.exp (-η) * Real.sin θ) := by rfl

@[simp]
theorem kerrPolarToSpin_apply (γ η θ : ℝ) :
    kerrPolarToSpin γ η θ =
      (1 / (1 + γ ^ 2) + Real.exp (-η) * Real.cos θ,
       -γ / (1 + γ ^ 2) + Real.exp (-η) * Real.sin θ) := by rfl

/-- Conserved quantity `ξ = η - γ θ - γ arctan γ` of the Kerr dimer in polar coordinates. -/
noncomputable def kerrConservedXi (γ η θ : ℝ) : ℝ := η - γ * θ - γ * Real.arctan γ

theorem kerrConservedXi_def :
    kerrConservedXi = fun γ η θ ↦ η - γ * θ - γ * Real.arctan γ := by rfl

@[simp]
theorem kerrConservedXi_apply (γ η θ : ℝ) :
    kerrConservedXi γ η θ = η - γ * θ - γ * Real.arctan γ := by rfl

/-- Canonical Hamiltonian of the Kerr dimer with `z.1 = (η, ξ)` and `z.2 = (p_η, p_ξ)`. -/
noncomputable def kerrHamiltonian (γ : ℝ) (z : Phase2) : ℝ :=
  Real.exp (-2 * z.1 0) + (γ ^ 2 / 4) * (z.2 0) ^ 2 +
    (2 * Real.exp (-z.1 0) / Real.sqrt (1 + γ ^ 2)) * Real.cos ((z.1 0 - z.1 1) / γ)

theorem kerrHamiltonian_def :
    kerrHamiltonian = fun γ z ↦
      Real.exp (-2 * z.1 0) + (γ ^ 2 / 4) * (z.2 0) ^ 2 +
        (2 * Real.exp (-z.1 0) / Real.sqrt (1 + γ ^ 2)) * Real.cos ((z.1 0 - z.1 1) / γ) :=
  by rfl

@[simp]
theorem kerrHamiltonian_apply (γ : ℝ) (z : Phase2) :
    kerrHamiltonian γ z =
      Real.exp (-2 * z.1 0) + (γ ^ 2 / 4) * (z.2 0) ^ 2 +
        (2 * Real.exp (-z.1 0) / Real.sqrt (1 + γ ^ 2)) * Real.cos ((z.1 0 - z.1 1) / γ) :=
  by rfl

/-! ### Kerr fictitious particle potential and parameters -/

/-- Phase shift parameter `β = arctan γ` in the Kerr fictitious particle potential. -/
noncomputable def kerrBeta (γ : ℝ) : ℝ := Real.arctan γ

theorem kerrBeta_def : kerrBeta = Real.arctan := by rfl

@[simp]
theorem kerrBeta_apply (γ : ℝ) : kerrBeta γ = Real.arctan γ := by rfl

/-- Radial polar exponent `η(θ) = γ (θ + β) + ξ` along a level set of `kerrConservedXi`. -/
noncomputable def kerrEta (γ ξ θ : ℝ) : ℝ := γ * (θ + kerrBeta γ) + ξ

theorem kerrEta_def : kerrEta = fun γ ξ θ ↦ γ * (θ + kerrBeta γ) + ξ := by rfl

@[simp]
theorem kerrEta_apply (γ ξ θ : ℝ) : kerrEta γ ξ θ = γ * (θ + kerrBeta γ) + ξ := by rfl

/-- Fictitious Newtonian particle potential `U_ξ(θ)` for the Kerr dimer spin trajectories. -/
noncomputable def kerrPotential (γ ξ θ : ℝ) : ℝ :=
  1 / (1 + γ ^ 2) + Real.exp (-2 * kerrEta γ ξ θ) +
    2 * Real.exp (-kerrEta γ ξ θ) * Real.cos (θ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2)

theorem kerrPotential_def :
    kerrPotential = fun γ ξ θ ↦
      1 / (1 + γ ^ 2) + Real.exp (-2 * kerrEta γ ξ θ) +
        2 * Real.exp (-kerrEta γ ξ θ) * Real.cos (θ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) :=
  by rfl

@[simp]
theorem kerrPotential_apply (γ ξ θ : ℝ) :
    kerrPotential γ ξ θ =
      1 / (1 + γ ^ 2) + Real.exp (-2 * kerrEta γ ξ θ) +
        2 * Real.exp (-kerrEta γ ξ θ) * Real.cos (θ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) :=
  by rfl

/-- Critical bifurcation value `ξ_c = -(3π/2) γ + ln(γ √(1 + γ²))` for the Kerr dimer. -/
noncomputable def kerrCritXi (γ : ℝ) : ℝ :=
  -(3 * Real.pi / 2) * γ + Real.log (γ * Real.sqrt (1 + γ ^ 2))

theorem kerrCritXi_def :
    kerrCritXi = fun γ ↦ -(3 * Real.pi / 2) * γ + Real.log (γ * Real.sqrt (1 + γ ^ 2)) := by rfl

@[simp]
theorem kerrCritXi_apply (γ : ℝ) :
    kerrCritXi γ = -(3 * Real.pi / 2) * γ + Real.log (γ * Real.sqrt (1 + γ ^ 2)) := by rfl

/-! ### Basic algebraic and smoothness identities -/

theorem cos_kerrBeta (γ : ℝ) : Real.cos (kerrBeta γ) = 1 / Real.sqrt (1 + γ ^ 2) :=
  Real.cos_arctan γ

theorem sin_kerrBeta (γ : ℝ) : Real.sin (kerrBeta γ) = γ / Real.sqrt (1 + γ ^ 2) :=
  Real.sin_arctan γ

theorem kerrConservedXi_kerrEta (γ ξ θ : ℝ) :
    kerrConservedXi γ (kerrEta γ ξ θ) θ = ξ := by
  simp only [kerrConservedXi_apply, kerrEta_apply, kerrBeta_apply]; ring

theorem kerrEta_kerrConservedXi (γ η θ : ℝ) :
    kerrEta γ (kerrConservedXi γ η θ) θ = η := by
  simp only [kerrEta_apply, kerrConservedXi_apply, kerrBeta_apply]; ring

theorem kerrEta_add_two_pi (γ ξ θ : ℝ) :
    kerrEta γ ξ (θ + 2 * Real.pi) = kerrEta γ (ξ + 2 * Real.pi * γ) θ := by
  simp only [kerrEta_apply]; ring

/-- Translation symmetry `U_ξ(θ + 2π) = U_{ξ + 2πγ}(θ)` of the Kerr potential. -/
theorem kerrPotential_add_two_pi (γ ξ θ : ℝ) :
    kerrPotential γ ξ (θ + 2 * Real.pi) = kerrPotential γ (ξ + 2 * Real.pi * γ) θ := by
  simp only [kerrPotential_apply, kerrEta_add_two_pi]
  rw [show θ + 2 * Real.pi + kerrBeta γ = θ + kerrBeta γ + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- Expresses `U_ξ(θ)` as `X² + Y²` via the polar-to-spin map `kerrPolarToSpin`. -/
theorem kerrPotential_eq_sum_sq_polar (γ ξ θ : ℝ) :
    kerrPotential γ ξ θ =
      (kerrPolarToSpin γ (kerrEta γ ξ θ) θ).1 ^ 2 +
        (kerrPolarToSpin γ (kerrEta γ ξ θ) θ).2 ^ 2 := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hne : 1 + γ ^ 2 ≠ 0 := hpos.ne'
  have hcos : Real.cos (θ + kerrBeta γ) =
      (Real.cos θ - γ * Real.sin θ) / Real.sqrt (1 + γ ^ 2) := by
    rw [kerrBeta_apply, Real.cos_add, Real.cos_arctan, Real.sin_arctan]; ring
  have hexp : Real.exp (-2 * kerrEta γ ξ θ) = Real.exp (-kerrEta γ ξ θ) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hdiv : 2 * Real.exp (-kerrEta γ ξ θ) * Real.cos (θ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) =
      2 * Real.exp (-kerrEta γ ξ θ) * (Real.cos θ - γ * Real.sin θ) / (1 + γ ^ 2) := by
    rw [hcos]; field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]
  have h1 : Real.exp (-kerrEta γ ξ θ) ^ 2 =
      Real.exp (-kerrEta γ ξ θ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    rw [Real.cos_sq_add_sin_sq θ, mul_one]
  simp only [kerrPotential_apply, kerrPolarToSpin_apply]
  rw [hexp, hdiv, h1]; field_simp [hne]; ring

/-- The Kerr potential `U_ξ(θ)` is everywhere nonnegative. -/
theorem kerrPotential_nonneg (γ ξ θ : ℝ) : 0 ≤ kerrPotential γ ξ θ := by
  rw [kerrPotential_eq_sum_sq_polar]; positivity

private theorem contDiff_normSq_complex : ContDiff ℝ ∞ Complex.normSq := by
  have h : (Complex.normSq : ℂ → ℝ) = fun z ↦ Complex.reCLM z * Complex.reCLM z +
      Complex.imCLM z * Complex.imCLM z := by ext z; simp [Complex.normSq_apply]
  rw [h]; fun_prop

private theorem contDiff_normSq_fst : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ Complex.normSq p.1) :=
  contDiff_normSq_complex.comp contDiff_fst

private theorem contDiff_normSq_snd : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ Complex.normSq p.2) :=
  contDiff_normSq_complex.comp contDiff_snd

private theorem contDiff_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private theorem contDiff_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun x ↦ !₂[f₀ x, f₁ x, f₂ x]) := by
  have hpi : ContDiff ℝ ∞ (fun x (i : Fin 3) ↦ ![f₀ x, f₁ x, f₂ x] i) := by
    refine contDiff_pi.2 fun i ↦ ?_; fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

private theorem contDiff_proj3 (i : Fin 3) :
    ContDiff ℝ ∞ (fun S : EuclideanSpace ℝ (Fin 3) ↦ S i) :=
  (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).contDiff

private theorem contDiff_phase2_fst (i : Fin 2) : ContDiff ℝ ∞ (fun z : Phase2 ↦ z.1 i) :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).contDiff.comp contDiff_fst

private theorem contDiff_phase2_snd (i : Fin 2) : ContDiff ℝ ∞ (fun z : Phase2 ↦ z.2 i) :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).contDiff.comp contDiff_snd

private theorem contDiff_dimerVF {f₁ f₂ b₁ b₂ : ℂ × ℂ → ℝ} (hf₁ : ContDiff ℝ ∞ f₁)
    (hf₂ : ContDiff ℝ ∞ f₂) (hb₁ : ContDiff ℝ ∞ b₁) (hb₂ : ContDiff ℝ ∞ b₂) :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦
      (Complex.I * p.2 + Complex.I * ((f₁ p : ℝ) : ℂ) * p.1 + ((b₁ p : ℝ) : ℂ) * p.1,
       Complex.I * p.1 + Complex.I * ((f₂ p : ℝ) : ℂ) * p.2 - ((b₂ p : ℝ) : ℂ) * p.2)) :=
  ContDiff.prodMk
    (((contDiff_const.mul contDiff_snd).add
      ((contDiff_const.mul (contDiff_ofReal_comp hf₁)).mul contDiff_fst)).add
      ((contDiff_ofReal_comp hb₁).mul contDiff_fst))
    (((contDiff_const.mul contDiff_fst).add
      ((contDiff_const.mul (contDiff_ofReal_comp hf₂)).mul contDiff_snd)).sub
      ((contDiff_ofReal_comp hb₂).mul contDiff_snd))

/-- Smoothness of total optical power on `ℂ × ℂ`. -/
theorem contDiff_totalPower : ContDiff ℝ ∞ totalPower := by
  rw [totalPower_def]; exact contDiff_normSq_fst.add contDiff_normSq_snd

/-- Smoothness of the standard dimer vector field on `ℂ × ℂ`. -/
theorem contDiff_standardDimerVF (γ : ℝ) : ContDiff ℝ ∞ (standardDimerVF γ) := by
  rw [standardDimerVF_def]
  exact contDiff_dimerVF contDiff_normSq_fst contDiff_normSq_snd contDiff_const contDiff_const

/-- Smoothness of the Karthiga et al. dimer vector field on `ℂ × ℂ`. -/
theorem contDiff_karthigaDimerVF (α β γ : ℝ) : ContDiff ℝ ∞ (karthigaDimerVF α β γ) := by
  rw [karthigaDimerVF_def]
  have h1 : ContDiff ℝ ∞
      (fun p : ℂ × ℂ ↦ ((α + β * Complex.normSq p.1 + γ * Complex.normSq p.2 : ℝ) : ℂ)) :=
    contDiff_ofReal_comp ((contDiff_const.add (contDiff_const.mul contDiff_normSq_fst)).add
      (contDiff_const.mul contDiff_normSq_snd))
  have h2 : ContDiff ℝ ∞
      (fun p : ℂ × ℂ ↦ ((α + β * Complex.normSq p.2 + γ * Complex.normSq p.1 : ℝ) : ℂ)) :=
    contDiff_ofReal_comp ((contDiff_const.add (contDiff_const.mul contDiff_normSq_snd)).add
      (contDiff_const.mul contDiff_normSq_fst))
  exact ContDiff.prodMk ((contDiff_const.mul contDiff_snd).add (h1.mul contDiff_fst))
    ((contDiff_const.mul contDiff_fst).sub (h2.mul contDiff_snd))

/-- Smoothness of the linear cross-stimulated dimer vector field on `ℂ × ℂ`. -/
theorem contDiff_linearDimerVF (γ : ℝ) : ContDiff ℝ ∞ (linearDimerVF γ) := by
  rw [linearDimerVF_eq_karthigaDimerVF_zero]; exact contDiff_karthigaDimerVF 0 0 γ

/-- Smoothness of the Manakov cross-stimulated dimer vector field on `ℂ × ℂ`. -/
theorem contDiff_manakovDimerVF (γ : ℝ) : ContDiff ℝ ∞ (manakovDimerVF γ) := by
  rw [manakovDimerVF_def]
  have hsum : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ Complex.normSq p.1 + Complex.normSq p.2) :=
    contDiff_normSq_fst.add contDiff_normSq_snd
  exact contDiff_dimerVF hsum hsum
    (contDiff_const.mul contDiff_normSq_snd) (contDiff_const.mul contDiff_normSq_fst)

/-- Smoothness of the Kerr cross-stimulated dimer vector field on `ℂ × ℂ`. -/
theorem contDiff_kerrDimerVF (γ : ℝ) : ContDiff ℝ ∞ (kerrDimerVF γ) := by
  rw [kerrDimerVF_def]
  exact contDiff_dimerVF contDiff_normSq_fst contDiff_normSq_snd
    (contDiff_const.mul contDiff_normSq_snd) (contDiff_const.mul contDiff_normSq_fst)

/-- Smoothness of the Stokes projection `stokesVector : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_stokesVector : ContDiff ℝ ∞ stokesVector := by
  rw [stokesVector_def]
  have hprod : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ star p.1 * p.2) :=
    (Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd
  exact contDiff_vec3 (Complex.reCLM.contDiff.comp hprod) (Complex.imCLM.contDiff.comp hprod).neg
    ((contDiff_normSq_fst.sub contDiff_normSq_snd).div_const 2)

/-- Smoothness of the linear dimer spin vector field on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_linearSpinVF (γ R : ℝ) : ContDiff ℝ ∞ (linearSpinVF γ R) := by
  rw [linearSpinVF_def]
  exact contDiff_vec3 ((contDiff_const.mul (contDiff_proj3 0)).mul (contDiff_proj3 2))
    ((contDiff_const.add (contDiff_const.mul (contDiff_proj3 1))).neg.mul (contDiff_proj3 2))
    ((contDiff_proj3 1).add (contDiff_const.mul (contDiff_const.sub ((contDiff_proj3 2).pow 2))))

/-- Smoothness of the Kerr dimer spin vector field on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_kerrSpinVF (γ R : ℝ) : ContDiff ℝ ∞ (kerrSpinVF γ R) := by
  rw [kerrSpinVF_def]
  have s0 := contDiff_proj3 0; have s1 := contDiff_proj3 1; have s2 := contDiff_proj3 2
  exact contDiff_vec3 ((s1.neg.mul s2).sub ((contDiff_const.mul s0).mul s2))
    ((s2.neg.add (s0.mul s2)).sub ((contDiff_const.mul s1).mul s2))
    (s1.add (contDiff_const.mul (contDiff_const.sub (s2.pow 2))))

/-- Smoothness of the linear polar-to-spin map `(η, θ) ↦ linearPolarToSpin γ η θ`. -/
theorem contDiff_linearPolarToSpin (γ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ linearPolarToSpin γ p.1 p.2) := by
  simp only [linearPolarToSpin_apply]; fun_prop

/-- Smoothness of `linearHamiltonian γ` on `Phase2`. -/
theorem contDiff_linearHamiltonian (γ : ℝ) : ContDiff ℝ ∞ (linearHamiltonian γ) := by
  rw [linearHamiltonian_def]
  have hq0 := contDiff_phase2_fst 0
  exact ((contDiff_const.mul hq0).exp.sub
    ((contDiff_const.mul hq0.neg.exp).mul (contDiff_phase2_fst 1).sin)).add
    (contDiff_const.mul ((contDiff_phase2_snd 0).pow 2))

/-- Smoothness of the Kerr polar-to-spin map `(η, θ) ↦ kerrPolarToSpin γ η θ`. -/
theorem contDiff_kerrPolarToSpin (γ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ kerrPolarToSpin γ p.1 p.2) := by
  simp only [kerrPolarToSpin_apply]; fun_prop

/-- Smoothness of `kerrHamiltonian γ` on `Phase2`. -/
theorem contDiff_kerrHamiltonian (γ : ℝ) : ContDiff ℝ ∞ (kerrHamiltonian γ) := by
  rw [kerrHamiltonian_def]
  have hq0 := contDiff_phase2_fst 0
  exact ((contDiff_const.mul hq0).exp.add
    (contDiff_const.mul ((contDiff_phase2_snd 0).pow 2))).add
    (((contDiff_const.mul hq0.neg.exp).div_const _).mul
      (((hq0.sub (contDiff_phase2_fst 1)).div_const γ).cos))

/-- Smoothness of the Kerr fictitious potential `θ ↦ kerrPotential γ ξ θ`. -/
theorem contDiff_kerrPotential (γ ξ : ℝ) : ContDiff ℝ ∞ (kerrPotential γ ξ) := by
  simp only [kerrPotential_def, kerrEta_def, kerrBeta_def]; fun_prop

end Papers.arxiv_2303_14493
