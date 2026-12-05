module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roshan Maharana, Kabir Ramola, "Stress
   correlations in near-crystalline packings", arXiv:2312.09555 (v1),
   https://arxiv.org/abs/2312.09555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import PaperLib.NumberTheory.EpsteinZeta.Basic

/-!
# Core Definitions for Near-Crystalline Stress Correlations (`arXiv:2312.09555v1`)

Canonical carriers, interaction potentials, crystalline lattice geometries, finite discrete
Fourier transforms, linearized force-balance matrices, and momentum-space Green's functions for
Maharana and Ramola, *"Stress correlations in near-crystalline packings"* (`arXiv:2312.09555v1`).

## Main declarations

- `harmonicPotential`, `harmonicPairPotential`, `harmonicForceVec`,
  `harmonicInteractionLength`: One-sided repulsive harmonic potential, central bond force, and
  uniform-disorder interaction length (Section 2).
- `ljSmoothedPotential`, `ljPairLength`, `ljInteractionLength`: Second-order smoothed cutoff
  Lennard-Jones potential and bidisperse interaction length (Section 2).
- `triangularBasisVecs`, `triangularNeighbors`, `fccBasisVecs`, `fccNeighbors`,
  `triangularPackingFraction`, `fccPackingFraction`, `crystallineSpacing`: 2D triangular (HCP)
  and 3D FCC nearest-neighbor geometry and packing-fraction spacing (Section 3, linked to
  `ZLattice.unitTriangularLattice` and `ZLattice.fccUnitLattice`).
- `latticeChar`, `latticeDFT`, `latticeInvDFT`, `latticeShiftPhase`: Discrete Fourier transform
  on the periodic `d`-dimensional Bravais lattice `Fin d → ZMod L` via `ZMod.stdAddChar`
  (Section 5).
- `bondStiffnessMatrix`, `bondSizeSensitivity`, `dynMatrix`, `sizeSourceVec`, `dispGreenForce`,
  `dispGreenSize`, `stressGreenSize`, `stressGreenForce`: Linearized force-balance operators and
  momentum-space displacement and stress Green's functions (Sections 5–7).
- `virialStress`, `virialPressure`, `localStressChange`: Global virial stress, pressure, and
  first-order local stress tensor perturbation (Sections 4, 6).

## Source correspondence

Corresponds to Sections 2–7 of `stress_correlation.tex`
(`arXiv:2312.09555v1`).

## Formalization notes

See `Papers/arxiv_2312_09555/README.md` (`## Formalization Notes`) for sign and factor
conventions reconciled across the paper's potential derivative (Eq. 138 vs Eq. 210), Fourier
transform force-balance sign (Eq. 329 vs Eq. 339/381/824), and local-stress summation factor
(Eq. 254 vs Eq. 455).
-/

public section

namespace Papers.arxiv_2312_09555

open Complex Matrix Real

/-! ### Pairwise Interaction Potentials and Quenched Lengths (Section 2) -/

/-- One-sided repulsive pairwise potential with exponent `α` and interaction length `a`. -/
noncomputable def harmonicPotential (K α a r : ℝ) : ℝ :=
  if r < a then (K / α) * (1 - r / a) ^ α else 0

/-- Definitional expansion of `harmonicPotential`. -/
theorem harmonicPotential_def (K α a r : ℝ) :
    harmonicPotential K α a r = if r < a then (K / α) * (1 - r / a) ^ α else 0 := by
  rfl

@[simp]
theorem harmonicPotential_of_lt {K α a r : ℝ} (h : r < a) :
    harmonicPotential K α a r = (K / α) * (1 - r / a) ^ α := by
  rw [harmonicPotential_def, ite_eq_left_iff]
  exact fun hn ↦ False.elim (hn h)

@[simp]
theorem harmonicPotential_of_le {K α a r : ℝ} (h : a ≤ r) :
    harmonicPotential K α a r = 0 := by
  rw [harmonicPotential_def, ite_eq_right_iff]
  exact fun hlt ↦ False.elim (not_lt_of_ge h hlt)

/-- Harmonic (`α = 2`) one-sided pairwise potential. -/
noncomputable def harmonicPairPotential (K a r : ℝ) : ℝ :=
  harmonicPotential K 2 a r

/-- Definitional expansion of `harmonicPairPotential`. -/
theorem harmonicPairPotential_def (K a r : ℝ) :
    harmonicPairPotential K a r = harmonicPotential K 2 a r := by
  rfl

@[simp]
theorem harmonicPairPotential_of_lt {K a r : ℝ} (h : r < a) :
    harmonicPairPotential K a r = (K / 2) * (1 - r / a) ^ 2 := by
  rw [harmonicPairPotential_def, harmonicPotential_of_lt h]
  norm_cast

@[simp]
theorem harmonicPairPotential_of_le {K a r : ℝ} (h : a ≤ r) :
    harmonicPairPotential K a r = 0 := by
  rw [harmonicPairPotential_def, harmonicPotential_of_le h]

/-- Pairwise repulsive harmonic bond force vector on `x = r_j - r_i` along `+x` under
overlap `‖x‖ < a`. -/
noncomputable def harmonicForceVec {d : ℕ} (K a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖x‖ < a ∧ x ≠ 0 then ((K / a) * (1 - ‖x‖ / a) / ‖x‖) • x else 0

/-- Definitional expansion of `harmonicForceVec`. -/
theorem harmonicForceVec_def {d : ℕ} (K a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    harmonicForceVec K a x =
      if ‖x‖ < a ∧ x ≠ 0 then ((K / a) * (1 - ‖x‖ / a) / ‖x‖) • x else 0 := by
  rfl

@[simp]
theorem harmonicForceVec_of_lt {d : ℕ} {K a : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx_lt : ‖x‖ < a) (hx_ne : x ≠ 0) :
    harmonicForceVec K a x = ((K / a) * (1 - ‖x‖ / a) / ‖x‖) • x := by
  rw [harmonicForceVec_def, ite_eq_left_iff]
  exact fun h ↦ False.elim (h ⟨hx_lt, hx_ne⟩)

@[simp]
theorem harmonicForceVec_of_le {d : ℕ} {K a : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx_le : a ≤ ‖x‖) :
    harmonicForceVec K a x = 0 := by
  rw [harmonicForceVec_def, ite_eq_right_iff]
  exact fun h ↦ False.elim (not_lt_of_ge hx_le h.1)

/-- Quenched harmonic interaction length `a_{ij} = 2 a₀ + η a₀ (ζᵢ + ζⱼ)`. -/
def harmonicInteractionLength (a₀ η ζi ζj : ℝ) : ℝ :=
  2 * a₀ + η * a₀ * (ζi + ζj)

/-- Definitional expansion of `harmonicInteractionLength`. -/
theorem harmonicInteractionLength_def (a₀ η ζi ζj : ℝ) :
    harmonicInteractionLength a₀ η ζi ζj = 2 * a₀ + η * a₀ * (ζi + ζj) := by
  rfl

@[simp]
theorem harmonicInteractionLength_zero (a₀ ζi ζj : ℝ) :
    harmonicInteractionLength a₀ 0 ζi ζj = 2 * a₀ := by
  simp [harmonicInteractionLength_def]

/-- Smoothed Lennard-Jones potential with cutoff `2.5 * a`. -/
noncomputable def ljSmoothedPotential (K a c₀ c₂ c₄ r : ℝ) : ℝ :=
  if r < (5 / 2 : ℝ) * a then
    4 * K * ((a / r) ^ 12 - (a / r) ^ 6 + c₀ + c₂ * (r / a) ^ 2 + c₄ * (r / a) ^ 4)
  else 0

/-- Definitional expansion of `ljSmoothedPotential`. -/
theorem ljSmoothedPotential_def (K a c₀ c₂ c₄ r : ℝ) :
    ljSmoothedPotential K a c₀ c₂ c₄ r =
      if r < (5 / 2 : ℝ) * a then
        4 * K * ((a / r) ^ 12 - (a / r) ^ 6 + c₀ + c₂ * (r / a) ^ 2 + c₄ * (r / a) ^ 4)
      else 0 := by
  rfl

@[simp]
theorem ljSmoothedPotential_of_lt {K a c₀ c₂ c₄ r : ℝ} (h : r < (5 / 2 : ℝ) * a) :
    ljSmoothedPotential K a c₀ c₂ c₄ r =
      4 * K * ((a / r) ^ 12 - (a / r) ^ 6 + c₀ + c₂ * (r / a) ^ 2 + c₄ * (r / a) ^ 4) := by
  rw [ljSmoothedPotential_def, ite_eq_left_iff]
  exact fun hn ↦ False.elim (hn h)

@[simp]
theorem ljSmoothedPotential_of_le {K a c₀ c₂ c₄ r : ℝ} (h : (5 / 2 : ℝ) * a ≤ r) :
    ljSmoothedPotential K a c₀ c₂ c₄ r = 0 := by
  rw [ljSmoothedPotential_def, ite_eq_right_iff]
  exact fun hlt ↦ False.elim (not_lt_of_ge h hlt)

/-- Piecewise bidisperse Lennard-Jones interaction length with labels `ti, tj : Bool`. -/
def ljPairLength (lamSS lamSL lamLL η : ℝ) (ti tj : Bool) : ℝ :=
  if !ti && !tj then lamSS
  else if ti != tj then η * (lamSL - lamSS) + lamSS
  else η * (lamLL - lamSS) + lamSS

/-- Definitional expansion of `ljPairLength`. -/
theorem ljPairLength_def (lamSS lamSL lamLL η : ℝ) (ti tj : Bool) :
    ljPairLength lamSS lamSL lamLL η ti tj =
      if !ti && !tj then lamSS
      else if ti != tj then η * (lamSL - lamSS) + lamSS
      else η * (lamLL - lamSS) + lamSS := by
  rfl

/-- Polynomial bidisperse Lennard-Jones interaction length in indicator variables `ti, tj`. -/
def ljInteractionLength (lamSS lamSL lamLL η ti tj : ℝ) : ℝ :=
  lamSS + η * ((ti + tj) * (lamSL - lamSS) + ti * tj * (lamLL + lamSS - 2 * lamSL))

/-- Definitional expansion of `ljInteractionLength`. -/
theorem ljInteractionLength_def (lamSS lamSL lamLL η ti tj : ℝ) :
    ljInteractionLength lamSS lamSL lamLL η ti tj =
      lamSS + η * ((ti + tj) * (lamSL - lamSS) + ti * tj * (lamLL + lamSS - 2 * lamSL)) := by
  rfl

/-! ### Crystalline Lattice Geometries and Packing Fractions (Section 3) -/

/-- Primitive basis vectors of the 2D triangular lattice with spacing `R₀`. -/
noncomputable def triangularBasisVecs (R₀ : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[R₀, 0], !₂[R₀ / 2, R₀ * Real.sqrt 3 / 2]]

/-- Definitional expansion of `triangularBasisVecs`. -/
theorem triangularBasisVecs_def (R₀ : ℝ) :
    triangularBasisVecs R₀ = ![!₂[R₀, 0], !₂[R₀ / 2, R₀ * Real.sqrt 3 / 2]] := by
  rfl

@[simp]
theorem triangularBasisVecs_zero (R₀ : ℝ) :
    triangularBasisVecs R₀ 0 = !₂[R₀, 0] := by
  rw [triangularBasisVecs_def]; rfl

@[simp]
theorem triangularBasisVecs_one (R₀ : ℝ) :
    triangularBasisVecs R₀ 1 = !₂[R₀ / 2, R₀ * Real.sqrt 3 / 2] := by
  rw [triangularBasisVecs_def]; rfl

/-- Six nearest-neighbor displacement vectors `Δ_j = R₀ (cos(j π/3), sin(j π/3))` in the
2D triangular lattice. -/
noncomputable def triangularNeighbors (R₀ : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[R₀, 0],
    !₂[R₀ / 2, R₀ * Real.sqrt 3 / 2],
    !₂[-(R₀ / 2), R₀ * Real.sqrt 3 / 2],
    !₂[-R₀, 0],
    !₂[-(R₀ / 2), -(R₀ * Real.sqrt 3 / 2)],
    !₂[R₀ / 2, -(R₀ * Real.sqrt 3 / 2)]]

/-- Definitional expansion of `triangularNeighbors`. -/
theorem triangularNeighbors_def (R₀ : ℝ) :
    triangularNeighbors R₀ =
      ![!₂[R₀, 0],
        !₂[R₀ / 2, R₀ * Real.sqrt 3 / 2],
        !₂[-(R₀ / 2), R₀ * Real.sqrt 3 / 2],
        !₂[-R₀, 0],
        !₂[-(R₀ / 2), -(R₀ * Real.sqrt 3 / 2)],
        !₂[R₀ / 2, -(R₀ * Real.sqrt 3 / 2)]] := by
  rfl

@[simp]
theorem triangularNeighbors_zero (R₀ : ℝ) : triangularNeighbors R₀ 0 = !₂[R₀, 0] := by
  rw [triangularNeighbors_def]; rfl

@[simp]
theorem triangularNeighbors_one (R₀ : ℝ) :
    triangularNeighbors R₀ 1 = !₂[R₀ / 2, R₀ * Real.sqrt 3 / 2] := by
  rw [triangularNeighbors_def]; rfl

@[simp]
theorem triangularNeighbors_two (R₀ : ℝ) :
    triangularNeighbors R₀ 2 = !₂[-(R₀ / 2), R₀ * Real.sqrt 3 / 2] := by
  rw [triangularNeighbors_def]; rfl

@[simp]
theorem triangularNeighbors_three (R₀ : ℝ) : triangularNeighbors R₀ 3 = !₂[-R₀, 0] := by
  rw [triangularNeighbors_def]; rfl

@[simp]
theorem triangularNeighbors_four (R₀ : ℝ) :
    triangularNeighbors R₀ 4 = !₂[-(R₀ / 2), -(R₀ * Real.sqrt 3 / 2)] := by
  rw [triangularNeighbors_def]; rfl

@[simp]
theorem triangularNeighbors_five (R₀ : ℝ) :
    triangularNeighbors R₀ 5 = !₂[R₀ / 2, -(R₀ * Real.sqrt 3 / 2)] := by
  rw [triangularNeighbors_def]; rfl

/-- Primitive basis vectors of the 3D FCC lattice with nearest-neighbor distance `R₀`. -/
noncomputable def fccBasisVecs (R₀ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[R₀ / Real.sqrt 2, 0, R₀ / Real.sqrt 2],
    !₂[0, R₀ / Real.sqrt 2, R₀ / Real.sqrt 2],
    !₂[R₀ / Real.sqrt 2, R₀ / Real.sqrt 2, 0]]

/-- Definitional expansion of `fccBasisVecs`. -/
theorem fccBasisVecs_def (R₀ : ℝ) :
    fccBasisVecs R₀ =
      ![!₂[R₀ / Real.sqrt 2, 0, R₀ / Real.sqrt 2],
        !₂[0, R₀ / Real.sqrt 2, R₀ / Real.sqrt 2],
        !₂[R₀ / Real.sqrt 2, R₀ / Real.sqrt 2, 0]] := by
  rfl

/-- Twelve nearest-neighbor displacement vectors `(±R₀/√2, ±R₀/√2, 0)` and cyclic
permutations in the 3D FCC lattice. -/
noncomputable def fccNeighbors (R₀ : ℝ) : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  let s := R₀ / Real.sqrt 2
  ![!₂[s, s, 0], !₂[s, -s, 0], !₂[-s, s, 0], !₂[-s, -s, 0],
    !₂[s, 0, s], !₂[s, 0, -s], !₂[-s, 0, s], !₂[-s, 0, -s],
    !₂[0, s, s], !₂[0, s, -s], !₂[0, -s, s], !₂[0, -s, -s]]

/-- Definitional expansion of `fccNeighbors`. -/
theorem fccNeighbors_def (R₀ : ℝ) :
    fccNeighbors R₀ =
      ![!₂[R₀ / Real.sqrt 2, R₀ / Real.sqrt 2, 0],
        !₂[R₀ / Real.sqrt 2, -(R₀ / Real.sqrt 2), 0],
        !₂[-(R₀ / Real.sqrt 2), R₀ / Real.sqrt 2, 0],
        !₂[-(R₀ / Real.sqrt 2), -(R₀ / Real.sqrt 2), 0],
        !₂[R₀ / Real.sqrt 2, 0, R₀ / Real.sqrt 2],
        !₂[R₀ / Real.sqrt 2, 0, -(R₀ / Real.sqrt 2)],
        !₂[-(R₀ / Real.sqrt 2), 0, R₀ / Real.sqrt 2],
        !₂[-(R₀ / Real.sqrt 2), 0, -(R₀ / Real.sqrt 2)],
        !₂[0, R₀ / Real.sqrt 2, R₀ / Real.sqrt 2],
        !₂[0, R₀ / Real.sqrt 2, -(R₀ / Real.sqrt 2)],
        !₂[0, -(R₀ / Real.sqrt 2), R₀ / Real.sqrt 2],
        !₂[0, -(R₀ / Real.sqrt 2), -(R₀ / Real.sqrt 2)]] := by
  rfl

/-- Close-packing fraction `π / (2 √3)` of equal disks in the 2D triangular lattice. -/
noncomputable def triangularPackingFraction : ℝ := Real.pi / (2 * Real.sqrt 3)

/-- Definitional formula for `triangularPackingFraction`. -/
theorem triangularPackingFraction_def :
    triangularPackingFraction = Real.pi / (2 * Real.sqrt 3) := by rfl

/-- Close-packing fraction `π / (3 √2)` of equal spheres in the 3D FCC lattice. -/
noncomputable def fccPackingFraction : ℝ := Real.pi / (3 * Real.sqrt 2)

/-- Definitional formula for `fccPackingFraction`. -/
theorem fccPackingFraction_def :
    fccPackingFraction = Real.pi / (3 * Real.sqrt 2) := by rfl

/-- Overcompressed crystalline nearest-neighbor distance `R₀ = 2 a₀ (φ₀ / φ)^{1/d}`. -/
noncomputable def crystallineSpacing (d : ℕ) (a₀ φ₀ φ : ℝ) : ℝ :=
  2 * a₀ * (φ₀ / φ) ^ (1 / (d : ℝ))

/-- Definitional formula for `crystallineSpacing`. -/
theorem crystallineSpacing_def (d : ℕ) (a₀ φ₀ φ : ℝ) :
    crystallineSpacing d a₀ φ₀ φ = 2 * a₀ * (φ₀ / φ) ^ (1 / (d : ℝ)) := by rfl

/-! ### Finite Periodic Lattice Discrete Fourier Transform (Section 5) -/

/-- Character `exp(2π i (r · k) / L)` on the periodic lattice `Fin d → ZMod L`. -/
noncomputable def latticeChar {d : ℕ} (L : ℕ) [NeZero L] (r k : Fin d → ZMod L) : ℂ :=
  ∏ μ : Fin d, ZMod.stdAddChar (r μ * k μ)

/-- Definitional expansion of `latticeChar`. -/
theorem latticeChar_def {d : ℕ} (L : ℕ) [NeZero L] (r k : Fin d → ZMod L) :
    latticeChar L r k = ∏ μ : Fin d, ZMod.stdAddChar (r μ * k μ) := by rfl

@[simp]
theorem latticeChar_zero_left {d : ℕ} (L : ℕ) [NeZero L] (k : Fin d → ZMod L) :
    latticeChar L 0 k = 1 := by
  rw [latticeChar_def]
  simp

@[simp]
theorem latticeChar_zero_right {d : ℕ} (L : ℕ) [NeZero L] (r : Fin d → ZMod L) :
    latticeChar L r 0 = 1 := by
  rw [latticeChar_def]
  simp

/-- Discrete Fourier transform `ℱ[g](k) = ∑ r, latticeChar L r k * g r`. -/
noncomputable def latticeDFT {d : ℕ} (L : ℕ) [NeZero L] (g : (Fin d → ZMod L) → ℂ)
    (k : Fin d → ZMod L) : ℂ :=
  ∑ r : Fin d → ZMod L, latticeChar L r k * g r

/-- Definitional expansion of `latticeDFT`. -/
theorem latticeDFT_def {d : ℕ} (L : ℕ) [NeZero L] (g : (Fin d → ZMod L) → ℂ)
    (k : Fin d → ZMod L) :
    latticeDFT L g k = ∑ r : Fin d → ZMod L, latticeChar L r k * g r := by rfl

/-- Inverse discrete Fourier transform
`ℱ⁻¹[g̃](r) = (1 / L^d) ∑ k, star (latticeChar L r k) * g̃ k`. -/
noncomputable def latticeInvDFT {d : ℕ} (L : ℕ) [NeZero L] (gHat : (Fin d → ZMod L) → ℂ)
    (r : Fin d → ZMod L) : ℂ :=
  ((L ^ d : ℕ) : ℂ)⁻¹ * ∑ k : Fin d → ZMod L, star (latticeChar L r k) * gHat k

/-- Definitional expansion of `latticeInvDFT`. -/
theorem latticeInvDFT_def {d : ℕ} (L : ℕ) [NeZero L] (gHat : (Fin d → ZMod L) → ℂ)
    (r : Fin d → ZMod L) :
    latticeInvDFT L gHat r =
      ((L ^ d : ℕ) : ℂ)⁻¹ * ∑ k : Fin d → ZMod L, star (latticeChar L r k) * gHat k := by
  rfl

/-- Shift phase factor `F_j(k) = exp(-i ⟨k, Δ_j⟩)`. -/
noncomputable def latticeShiftPhase {d : ℕ} (k Δ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-Complex.I * (inner ℝ k Δ : ℂ))

/-- Definitional expansion of `latticeShiftPhase`. -/
theorem latticeShiftPhase_def {d : ℕ} (k Δ : EuclideanSpace ℝ (Fin d)) :
    latticeShiftPhase k Δ = Complex.exp (-Complex.I * (inner ℝ k Δ : ℂ)) := by rfl

@[simp]
theorem latticeShiftPhase_zero {d : ℕ} (Δ : EuclideanSpace ℝ (Fin d)) :
    latticeShiftPhase 0 Δ = 1 := by
  rw [latticeShiftPhase_def]; simp

/-! ### Linearized Stiffness Matrices and Momentum-Space Green's Functions (Sections 5–7) -/

/-- First-order positional stiffness matrix `C^{μν}` of `harmonicForceVec K (2 * a₀)` along
unit bond direction `u` at bond length `R₀`:
`C^{μν} = (K / (2 a₀ R₀)) ((1 - R₀ / (2 a₀)) δ_{μν} - u_μ u_ν)`. -/
noncomputable def bondStiffnessMatrix {d : ℕ} (K a₀ R₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun μ ν ↦
    (K / (2 * a₀ * R₀)) * ((if μ = ν then 1 - R₀ / (2 * a₀) else 0) - u μ * u ν)

/-- Definitional expansion of `bondStiffnessMatrix`. -/
theorem bondStiffnessMatrix_def {d : ℕ} (K a₀ R₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    bondStiffnessMatrix K a₀ R₀ u =
      Matrix.of fun μ ν ↦
        (K / (2 * a₀ * R₀)) * ((if μ = ν then 1 - R₀ / (2 * a₀) else 0) - u μ * u ν) := by
  rfl

@[simp]
theorem bondStiffnessMatrix_apply {d : ℕ} (K a₀ R₀ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (μ ν : Fin d) :
    bondStiffnessMatrix K a₀ R₀ u μ ν =
      (K / (2 * a₀ * R₀)) * ((if μ = ν then 1 - R₀ / (2 * a₀) else 0) - u μ * u ν) := by
  rw [bondStiffnessMatrix_def]; rfl

/-- First-order interaction-length sensitivity vector `C^{μa} = ∂f^μ/∂a_{ij}` of
`harmonicForceVec K (2 * a₀)` along unit vector `u` at bond length `R₀`:
`C^{μa} = (K (R₀ - a₀) / (4 a₀^3)) u_μ`. -/
noncomputable def bondSizeSensitivity {d : ℕ} (K a₀ R₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun μ ↦ (K * (R₀ - a₀) / (4 * a₀ ^ 3)) * u μ

/-- Definitional expansion of `bondSizeSensitivity`. -/
theorem bondSizeSensitivity_def {d : ℕ} (K a₀ R₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    bondSizeSensitivity K a₀ R₀ u = fun μ ↦ (K * (R₀ - a₀) / (4 * a₀ ^ 3)) * u μ := by
  rfl

@[simp]
theorem bondSizeSensitivity_apply {d : ℕ} (K a₀ R₀ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (μ : Fin d) :
    bondSizeSensitivity K a₀ R₀ u μ = (K * (R₀ - a₀) / (4 * a₀ ^ 3)) * u μ := by
  rw [bondSizeSensitivity_def]

/-- Fourier-space dynamical matrix `A^{μν}(k) = ∑_j (1 - e^{-i k·Δ_j}) C_j^{μν}`. -/
noncomputable def dynMatrix {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ j : Fin M, (1 - latticeShiftPhase k (Δ j)) • (C j).map (Complex.ofRealHom)

/-- Definitional expansion of `dynMatrix`. -/
theorem dynMatrix_def {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    dynMatrix Δ C k =
      ∑ j : Fin M, (1 - latticeShiftPhase k (Δ j)) • (C j).map (Complex.ofRealHom) := by
  rfl

@[simp]
theorem dynMatrix_apply {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (k : EuclideanSpace ℝ (Fin d)) (μ ν : Fin d) :
    dynMatrix Δ C k μ ν =
      ∑ j : Fin M, (1 - latticeShiftPhase k (Δ j)) * (C j μ ν : ℂ) := by
  rw [dynMatrix_def, Matrix.sum_apply]
  simp

/-- Fourier-space particle-size source vector `D^μ(k) = ∑_j (1 + e^{-i k·Δ_j}) C_j^{μa}`. -/
noncomputable def sizeSourceVec {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (Ca : Fin M → Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) : Fin d → ℂ :=
  fun μ ↦ ∑ j : Fin M, (1 + latticeShiftPhase k (Δ j)) * (Ca j μ : ℂ)

/-- Definitional expansion of `sizeSourceVec`. -/
theorem sizeSourceVec_def {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (Ca : Fin M → Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    sizeSourceVec Δ Ca k =
      fun μ ↦ ∑ j : Fin M, (1 + latticeShiftPhase k (Δ j)) * (Ca j μ : ℂ) := by
  rfl

@[simp]
theorem sizeSourceVec_apply {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (Ca : Fin M → Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) (μ : Fin d) :
    sizeSourceVec Δ Ca k μ = ∑ j : Fin M, (1 + latticeShiftPhase k (Δ j)) * (Ca j μ : ℂ) := by
  rw [sizeSourceVec_def]

/-- Force-pinning displacement Green's matrix `𝒢̃(k) = A(k)⁻¹`. -/
noncomputable def dispGreenForce {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  (dynMatrix Δ C k)⁻¹

/-- Definitional expansion of `dispGreenForce`. -/
theorem dispGreenForce_def {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    dispGreenForce Δ C k = (dynMatrix Δ C k)⁻¹ := by rfl

/-- Particle-size displacement Green's vector `G̃(k) = A(k)⁻¹ D(k)`. -/
noncomputable def dispGreenSize {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (Ca : Fin M → Fin d → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) : Fin d → ℂ :=
  dispGreenForce Δ C k *ᵥ sizeSourceVec Δ Ca k

/-- Definitional expansion of `dispGreenSize`. -/
theorem dispGreenSize_def {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (Ca : Fin M → Fin d → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) :
    dispGreenSize Δ C Ca k = dispGreenForce Δ C k *ᵥ sizeSourceVec Δ Ca k := by rfl

/-- Fourier-space Green's function `S_{αβ}(k)` for the change in local stress due to
particle-size disorder (Eq. 484). -/
noncomputable def stressGreenSize {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun α β ↦
    ∑ j : Fin M,
      ((1 + latticeShiftPhase k (Δ j)) * (Ca j β : ℂ) * (Δ j α : ℂ) +
        (latticeShiftPhase k (Δ j) - 1) *
          ((∑ ν : Fin d, (Δ j α : ℂ) * (C j β ν : ℂ) * dispGreenSize Δ C Ca k ν) +
            (f0 j β : ℂ) * dispGreenSize Δ C Ca k α))

/-- Definitional expansion of `stressGreenSize`. -/
theorem stressGreenSize_def {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    stressGreenSize Δ f0 C Ca k =
      Matrix.of fun α β ↦
        ∑ j : Fin M,
          ((1 + latticeShiftPhase k (Δ j)) * (Ca j β : ℂ) * (Δ j α : ℂ) +
            (latticeShiftPhase k (Δ j) - 1) *
              ((∑ ν : Fin d, (Δ j α : ℂ) * (C j β ν : ℂ) * dispGreenSize Δ C Ca k ν) +
                (f0 j β : ℂ) * dispGreenSize Δ C Ca k α)) := by
  rfl

@[simp]
theorem stressGreenSize_apply {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    stressGreenSize Δ f0 C Ca k α β =
      ∑ j : Fin M,
        ((1 + latticeShiftPhase k (Δ j)) * (Ca j β : ℂ) * (Δ j α : ℂ) +
          (latticeShiftPhase k (Δ j) - 1) *
            ((∑ ν : Fin d, (Δ j α : ℂ) * (C j β ν : ℂ) * dispGreenSize Δ C Ca k ν) +
              (f0 j β : ℂ) * dispGreenSize Δ C Ca k α)) := by
  rw [stressGreenSize_def]; rfl

/-- Fourier-space Green's function `𝒮^μ_{αβ}(k)` for the change in local stress due to
a pinned external force in direction `μ` (Eq. 836). -/
noncomputable def stressGreenForce {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (μ : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun α β ↦
    ∑ j : Fin M,
      (latticeShiftPhase k (Δ j) - 1) *
        ((∑ ν : Fin d, (Δ j α : ℂ) * (C j β ν : ℂ) * dispGreenForce Δ C k ν μ) +
          (f0 j β : ℂ) * dispGreenForce Δ C k α μ)

/-- Definitional expansion of `stressGreenForce`. -/
theorem stressGreenForce_def {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (μ : Fin d) :
    stressGreenForce Δ f0 C k μ =
      Matrix.of fun α β ↦
        ∑ j : Fin M,
          (latticeShiftPhase k (Δ j) - 1) *
            ((∑ ν : Fin d, (Δ j α : ℂ) * (C j β ν : ℂ) * dispGreenForce Δ C k ν μ) +
              (f0 j β : ℂ) * dispGreenForce Δ C k α μ) := by
  rfl

@[simp]
theorem stressGreenForce_apply {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (μ α β : Fin d) :
    stressGreenForce Δ f0 C k μ α β =
      ∑ j : Fin M,
        (latticeShiftPhase k (Δ j) - 1) *
          ((∑ ν : Fin d, (Δ j α : ℂ) * (C j β ν : ℂ) * dispGreenForce Δ C k ν μ) +
            (f0 j β : ℂ) * dispGreenForce Δ C k α μ) := by
  rw [stressGreenForce_def]; rfl

/-! ### Global Virial Stress, Pressure, and Local Stress Change (Sections 4, 6) -/

/-- Global virial stress tensor `Σ_{αβ} = (1 / (2 V)) ∑_{i, j} r_{ij}^α f_{ij}^β` for
ordered neighbor pairs `(i, j)` in volume `V`. -/
noncomputable def virialStress {d N M : ℕ} (V : ℝ)
    (r f : Fin N → Fin M → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun α β ↦ (2 * V)⁻¹ * ∑ i : Fin N, ∑ j : Fin M, r i j α * f i j β

/-- Definitional expansion of `virialStress`. -/
theorem virialStress_def {d N M : ℕ} (V : ℝ) (r f : Fin N → Fin M → Fin d → ℝ) :
    virialStress V r f =
      Matrix.of fun α β ↦ (2 * V)⁻¹ * ∑ i : Fin N, ∑ j : Fin M, r i j α * f i j β := by
  rfl

@[simp]
theorem virialStress_apply {d N M : ℕ} (V : ℝ) (r f : Fin N → Fin M → Fin d → ℝ)
    (α β : Fin d) :
    virialStress V r f α β = (2 * V)⁻¹ * ∑ i : Fin N, ∑ j : Fin M, r i j α * f i j β := by
  rw [virialStress_def]; rfl

/-- Global isotropic virial pressure `P = d⁻¹ ∑_μ Σ_{μμ}`. -/
noncomputable def virialPressure {d N M : ℕ} (V : ℝ)
    (r f : Fin N → Fin M → Fin d → ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∑ μ : Fin d, virialStress V r f μ μ

/-- Definitional expansion of `virialPressure`. -/
theorem virialPressure_def {d N M : ℕ} (V : ℝ) (r f : Fin N → Fin M → Fin d → ℝ) :
    virialPressure V r f = (d : ℝ)⁻¹ * ∑ μ : Fin d, virialStress V r f μ μ := by rfl

/-- First-order change in local stress `δσ_{αβ}` at site `i` from displacements `dr` and
interaction-length changes `da` (Eq. 464). -/
noncomputable def localStressChange {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) (dr : Fin M → Fin d → ℝ) (da : Fin M → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun α β ↦
    ∑ j : Fin M,
      (Δ j α * (∑ ν : Fin d, C j β ν * dr j ν) +
        Δ j α * Ca j β * da j + dr j α * f0 j β)

/-- Definitional expansion of `localStressChange`. -/
theorem localStressChange_def {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) (dr : Fin M → Fin d → ℝ) (da : Fin M → ℝ) :
    localStressChange Δ f0 C Ca dr da =
      Matrix.of fun α β ↦
        ∑ j : Fin M,
          (Δ j α * (∑ ν : Fin d, C j β ν * dr j ν) +
            Δ j α * Ca j β * da j + dr j α * f0 j β) := by
  rfl

@[simp]
theorem localStressChange_apply {d M : ℕ} (Δ : Fin M → EuclideanSpace ℝ (Fin d))
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) (dr : Fin M → Fin d → ℝ) (da : Fin M → ℝ) (α β : Fin d) :
    localStressChange Δ f0 C Ca dr da α β =
      ∑ j : Fin M,
        (Δ j α * (∑ ν : Fin d, C j β ν * dr j ν) +
          Δ j α * Ca j β * da j + dr j α * f0 j β) := by
  rw [localStressChange_def]; rfl

end Papers.arxiv_2312_09555

end
