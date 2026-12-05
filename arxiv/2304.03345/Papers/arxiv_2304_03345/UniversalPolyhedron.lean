module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ji, "A note on regular polyhedra over
   finite fields", arXiv:2304.03345v1 (2023-04-06), https://arxiv.org/abs/2304.03345v1. Original
   paper copyright (c) 2023 Caleb Ji, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.GroupTheory.TriangleGroup.Coxeter
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Universal Regular Polyhedron and Specialization over Arbitrary Commutative Rings

Following Section 2 (and Section 3.1's explicit matrix table) of Caleb Ji, *A note on regular
polyhedra over finite fields* (`arXiv:2304.03345v1`), this module formalizes in Lean with standard
axioms Grothendieck's universal two-parameter linear representation of regular 2-polyhedra over
arbitrary commutative rings, functorial specialization along ring homomorphisms, quotient
presentations from oriented triangle groups and the rank-two free group, finiteness over finite
commutative rings, and the faithful realization of every oriented triangle group `Δ(p, 2, q)`
(`p, q ≥ 3`) over `ℝ`.

In a canonical flag basis `(v₀, v₁, v₂)` of `R³` representing a vertex, edge midpoint, and face
center of a regular 2-polyhedron with face-angle parameter `x = cos θ` and dihedral-angle parameter
`y = cos γ`, the vertex, edge, and face reflections act on column vectors by `3 × 3` involutive
matrices `reflVMat R`, `reflEMat R x`, and `reflFMat R y` of determinant `-1`. Right flag
composition yields the universal rotation matrices `rotVMat R x y = reflEMat R x * reflFMat R y`,
`rotEMat R y = reflFMat R y * reflVMat R`, and `rotFMat R x = reflVMat R * reflEMat R x` of
determinant `1`, generating `polyhedronGroup R x y ≤ GL(3, R)`. Evaluating `(X₀, X₁)` in `ℤ[X₀, X₁]`
exhibits every `polyhedronGroup R x y` as a surjective specialization of `universalPolyhedronGroup`,
and intertwining Tits' geometric Coxeter representation over `ℝ` establishes
`TauCeti.TriangleGroup p 2 q ≃* polyhedronGroup ℝ (realCosTheta q) (realCosGamma p q)` (`p, q ≥ 3`).

## Main declarations

* `flagBasisV`, `flagBasisE`, `flagBasisF`: standard canonical flag basis of `Fin 3 → R`.
* `reflVMat`, `reflEMat`, `reflFMat`, `reflV`, `reflE`, `reflF`: universal reflection matrices and
  `GL(3, R)` units, with flag-basis `mulVec` formulas, involutive squares, determinants, and
  vertex-face commutation.
* `rotVMat`, `rotEMat`, `rotFMat`, `rotV`, `rotE`, `rotF`: universal rotation matrices and
  `GL(3, R)` units, with reflection factorizations, traces, characteristic polynomials, and
  oriented cartographic relations.
* `polyhedronGroup`, `universalPolyhedronGroup`: regular polyhedron subgroup of `GL(3, R)` at
  `(x, y)` and the universal regular 2-polyhedron group over `ℤ[X₀, X₁]`.
* `triangleZeroTwoZeroRep`, `freeGroupRep`, `freeGroupOnto`, `triangleRepOfPow`: representations and
  surjective quotient maps from `Δ(0, 2, 0)`, `FreeGroup (Fin 2)`, and `Δ(p, 2, q)`.
* `specializeHom`, `specializeMulEquiv`, `specializeFromUniversal`, `instFinitePolyhedronGroup`:
  functorial specialization, isomorphism under injective ring maps, universal specialization, and
  finiteness over finite commutative rings.
* `realCosTheta`, `realCosGamma`, `realPolyhedronGroupEquivTriangle`: geometric angle cosines over
  `ℝ` and isomorphism `Δ(p, 2, q) ≃* polyhedronGroup ℝ (realCosTheta q) (realCosGamma p q)` for
  `p, q ≥ 3`.

## Source correspondence

* Section 2, lines 278–283: `reflVMat`, `reflEMat`, `reflFMat`, `reflVMat_mulVec_flagBasisV`,
  `reflEMat_mulVec_flagBasisE`, `reflFMat_mulVec_flagBasisF`, `reflV`, `reflE`, `reflF`.
* Section 2 & Section 3.1, lines 289–315 & 396–416: `rotVMat`, `rotEMat`, `rotFMat`, `rotV`,
  `rotE`, `rotF`, `rotV_eq_reflE_mul_reflF`, `rotE_eq_reflF_mul_reflV`, `rotF_eq_reflV_mul_reflE`,
  `rotV_mul_rotE_mul_rotF`, `rotE_sq`, `rotV_mul_rotF_sq`, `trace_rotVMat`, `trace_rotFMat`,
  `charpoly_rotVMat`, `charpoly_rotFMat`.
* Section 2, lines 350–375: `polyhedronGroup`, `polyhedronGroup_eq_closure_rotV_rotF`,
  `universalPolyhedronGroup`, `triangleZeroTwoZeroRep`, `freeGroupOnto`, `triangleRepOfPow`,
  `specializeHom`, `specializeHom_surjective`, `specializeMulEquiv`, `specializeFromUniversal`,
  `instFinitePolyhedronGroup`.
* Section 2, line 357: `realCosTheta`, `realCosGamma`, `realPolyhedronGroupEquivTriangle`,
  `orderOf_real_rotV`, `orderOf_real_rotE`, `orderOf_real_rotF`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2304_03345

section UniversalReflections

variable (R : Type*) [CommRing R]

/-- The vertex vector `v₀ = (1, 0, 0)` of the canonical flag basis of `Fin 3 → R`. -/
def flagBasisV : Fin 3 → R := Pi.single 0 1
/-- Defining formula for `flagBasisV R`. -/
theorem flagBasisV_def : flagBasisV R = Pi.single 0 1 := (rfl)
/-- The edge-midpoint vector `v₁ = (0, 1, 0)` of the canonical flag basis of `Fin 3 → R`. -/
def flagBasisE : Fin 3 → R := Pi.single 1 1
/-- Defining formula for `flagBasisE R`. -/
theorem flagBasisE_def : flagBasisE R = Pi.single 1 1 := (rfl)
/-- The face-center vector `v₂ = (0, 0, 1)` of the canonical flag basis of `Fin 3 → R`. -/
def flagBasisF : Fin 3 → R := Pi.single 2 1
/-- Defining formula for `flagBasisF R`. -/
theorem flagBasisF_def : flagBasisF R = Pi.single 2 1 := (rfl)

private def reflVEntry : Fin 3 → Fin 3 → R
  | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => 0  | 2, 1 => 0 | 2, 2 => 1

private def reflEEntry (x : R) : Fin 3 → Fin 3 → R
  | 0, 0 => 1 | 0, 1 => 1 - x | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 1 + x | 2, 2 => 1

private def reflFEntry (y : R) : Fin 3 → Fin 3 → R
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 - y
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => -1

/-- The universal `3 × 3` vertex reflection matrix in the canonical flag basis `(v₀, v₁, v₂)`,
sending `v₀ ↦ 2 v₁ - v₀` and fixing `v₁` and `v₂`. -/
def reflVMat : Matrix (Fin 3) (Fin 3) R := Matrix.of (reflVEntry R)
/-- Entrywise defining formula for `reflVMat R`. -/
theorem reflVMat_def (i j : Fin 3) : reflVMat R i j = match i, j with
    | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 0  | 2, 1 => 0 | 2, 2 => 1 := by fin_cases i <;> fin_cases j <;> rfl

/-- The universal `3 × 3` edge reflection matrix at face-angle cosine parameter `x`, sending
`v₁ ↦ (1 - x) v₀ - v₁ + (1 + x) v₂` and fixing `v₀` and `v₂`. -/
def reflEMat (x : R) : Matrix (Fin 3) (Fin 3) R := Matrix.of (reflEEntry R x)
/-- Entrywise defining formula for `reflEMat R x`. -/
theorem reflEMat_def (x : R) (i j : Fin 3) : reflEMat R x i j = match i, j with
    | 0, 0 => 1 | 0, 1 => 1 - x | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 1 + x | 2, 2 => 1 := by fin_cases i <;> fin_cases j <;> rfl

/-- The universal `3 × 3` face reflection matrix at dihedral-angle cosine parameter `y`, sending
`v₂ ↦ (1 - y) v₁ - v₂` and fixing `v₀` and `v₁`. -/
def reflFMat (y : R) : Matrix (Fin 3) (Fin 3) R := Matrix.of (reflFEntry R y)
/-- Entrywise defining formula for `reflFMat R y`. -/
theorem reflFMat_def (y : R) (i j : Fin 3) : reflFMat R y i j = match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 - y
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => -1 := by fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem reflVMat_zero_zero : reflVMat R 0 0 = -1 := (rfl)
@[simp, grind =] theorem reflVMat_zero_one : reflVMat R 0 1 = 0 := (rfl)
@[simp, grind =] theorem reflVMat_zero_two : reflVMat R 0 2 = 0 := (rfl)
@[simp, grind =] theorem reflVMat_one_zero : reflVMat R 1 0 = 2 := (rfl)
@[simp, grind =] theorem reflVMat_one_one : reflVMat R 1 1 = 1 := (rfl)
@[simp, grind =] theorem reflVMat_one_two : reflVMat R 1 2 = 0 := (rfl)
@[simp, grind =] theorem reflVMat_two_zero : reflVMat R 2 0 = 0 := (rfl)
@[simp, grind =] theorem reflVMat_two_one : reflVMat R 2 1 = 0 := (rfl)
@[simp, grind =] theorem reflVMat_two_two : reflVMat R 2 2 = 1 := (rfl)
@[simp, grind =] theorem reflEMat_zero_zero (x : R) : reflEMat R x 0 0 = 1 := (rfl)
@[simp, grind =] theorem reflEMat_zero_one (x : R) : reflEMat R x 0 1 = 1 - x := (rfl)
@[simp, grind =] theorem reflEMat_zero_two (x : R) : reflEMat R x 0 2 = 0 := (rfl)
@[simp, grind =] theorem reflEMat_one_zero (x : R) : reflEMat R x 1 0 = 0 := (rfl)
@[simp, grind =] theorem reflEMat_one_one (x : R) : reflEMat R x 1 1 = -1 := (rfl)
@[simp, grind =] theorem reflEMat_one_two (x : R) : reflEMat R x 1 2 = 0 := (rfl)
@[simp, grind =] theorem reflEMat_two_zero (x : R) : reflEMat R x 2 0 = 0 := (rfl)
@[simp, grind =] theorem reflEMat_two_one (x : R) : reflEMat R x 2 1 = 1 + x := (rfl)
@[simp, grind =] theorem reflEMat_two_two (x : R) : reflEMat R x 2 2 = 1 := (rfl)
@[simp, grind =] theorem reflFMat_zero_zero (y : R) : reflFMat R y 0 0 = 1 := (rfl)
@[simp, grind =] theorem reflFMat_zero_one (y : R) : reflFMat R y 0 1 = 0 := (rfl)
@[simp, grind =] theorem reflFMat_zero_two (y : R) : reflFMat R y 0 2 = 0 := (rfl)
@[simp, grind =] theorem reflFMat_one_zero (y : R) : reflFMat R y 1 0 = 0 := (rfl)
@[simp, grind =] theorem reflFMat_one_one (y : R) : reflFMat R y 1 1 = 1 := (rfl)
@[simp, grind =] theorem reflFMat_one_two (y : R) : reflFMat R y 1 2 = 1 - y := (rfl)
@[simp, grind =] theorem reflFMat_two_zero (y : R) : reflFMat R y 2 0 = 0 := (rfl)
@[simp, grind =] theorem reflFMat_two_one (y : R) : reflFMat R y 2 1 = 0 := (rfl)
@[simp, grind =] theorem reflFMat_two_two (y : R) : reflFMat R y 2 2 = -1 := (rfl)

/-- Action of `reflVMat R` on the vertex flag basis vector: `σ_v(v₀) = 2 v₁ - v₀`. -/
theorem reflVMat_mulVec_flagBasisV :
    (reflVMat R).mulVec (flagBasisV R) = (2 : R) • flagBasisE R - flagBasisV R := by
  ext i
  fin_cases i <;> simp [flagBasisV, flagBasisE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem reflVMat_mulVec_flagBasisE :
    (reflVMat R).mulVec (flagBasisE R) = flagBasisE R := by
  ext i; fin_cases i <;> simp [flagBasisE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem reflVMat_mulVec_flagBasisF :
    (reflVMat R).mulVec (flagBasisF R) = flagBasisF R := by
  ext i; fin_cases i <;> simp [flagBasisF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem reflEMat_mulVec_flagBasisV (x : R) :
    (reflEMat R x).mulVec (flagBasisV R) = flagBasisV R := by
  ext i; fin_cases i <;> simp [flagBasisV, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
/-- Action of `reflEMat R x` on the edge-midpoint flag basis vector:
`σ_e(v₁) = (1 - x) v₀ - v₁ + (1 + x) v₂`. -/
theorem reflEMat_mulVec_flagBasisE (x : R) :
    (reflEMat R x).mulVec (flagBasisE R) =
      (1 - x) • flagBasisV R - flagBasisE R + (1 + x) • flagBasisF R := by
  ext i
  fin_cases i <;>
    simp [flagBasisV, flagBasisE, flagBasisF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem reflEMat_mulVec_flagBasisF (x : R) :
    (reflEMat R x).mulVec (flagBasisF R) = flagBasisF R := by
  ext i; fin_cases i <;> simp [flagBasisF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem reflFMat_mulVec_flagBasisV (y : R) :
    (reflFMat R y).mulVec (flagBasisV R) = flagBasisV R := by
  ext i; fin_cases i <;> simp [flagBasisV, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem reflFMat_mulVec_flagBasisE (y : R) :
    (reflFMat R y).mulVec (flagBasisE R) = flagBasisE R := by
  ext i; fin_cases i <;> simp [flagBasisE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
/-- Action of `reflFMat R y` on the face-center flag basis vector: `σ_f(v₂) = (1 - y) v₁ - v₂`. -/
theorem reflFMat_mulVec_flagBasisF (y : R) :
    (reflFMat R y).mulVec (flagBasisF R) = (1 - y) • flagBasisE R - flagBasisF R := by
  ext i
  fin_cases i <;> simp [flagBasisE, flagBasisF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =] theorem det_reflVMat : (reflVMat R).det = -1 := by simp [Matrix.det_fin_three]
@[simp, grind =] theorem det_reflEMat (x : R) : (reflEMat R x).det = -1 := by
  simp [Matrix.det_fin_three]
@[simp, grind =] theorem det_reflFMat (y : R) : (reflFMat R y).det = -1 := by
  simp [Matrix.det_fin_three]
@[simp, grind =] theorem reflVMat_mul_self : reflVMat R * reflVMat R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
@[simp, grind =] theorem reflEMat_mul_self (x : R) : reflEMat R x * reflEMat R x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
@[simp, grind =] theorem reflFMat_mul_self (y : R) : reflFMat R y * reflFMat R y = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
/-- The vertex reflection matrix `reflVMat R` and face reflection matrix `reflFMat R y` commute. -/
theorem reflVMat_mul_reflFMat_comm (y : R) :
    reflVMat R * reflFMat R y = reflFMat R y * reflVMat R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The universal vertex reflection as an element of `GL(3, R)`. -/
def reflV : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨reflVMat R, reflVMat R, reflVMat_mul_self R, reflVMat_mul_self R⟩
/-- Defining formula for `reflV R`. -/
theorem reflV_def :
    reflV R = ⟨reflVMat R, reflVMat R, reflVMat_mul_self R, reflVMat_mul_self R⟩ := (rfl)
@[simp, grind =] theorem val_reflV : (reflV R : Matrix (Fin 3) (Fin 3) R) = reflVMat R := (rfl)
@[simp, grind =] theorem reflV_inv : (reflV R)⁻¹ = reflV R := (rfl)
@[simp, grind =] theorem reflV_mul_self : reflV R * reflV R = 1 := Units.ext (reflVMat_mul_self R)
@[simp, grind =] theorem reflV_sq : reflV R ^ 2 = 1 := by rw [sq, reflV_mul_self]

/-- The universal edge reflection at parameter `x` as an element of `GL(3, R)`. -/
def reflE (x : R) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨reflEMat R x, reflEMat R x, reflEMat_mul_self R x, reflEMat_mul_self R x⟩
/-- Defining formula for `reflE R x`. -/
theorem reflE_def (x : R) :
    reflE R x = ⟨reflEMat R x, reflEMat R x, reflEMat_mul_self R x, reflEMat_mul_self R x⟩ := (rfl)
@[simp, grind =] theorem val_reflE (x : R) :
    (reflE R x : Matrix (Fin 3) (Fin 3) R) = reflEMat R x := (rfl)
@[simp, grind =] theorem reflE_inv (x : R) : (reflE R x)⁻¹ = reflE R x := (rfl)
@[simp, grind =] theorem reflE_mul_self (x : R) :
    reflE R x * reflE R x = 1 := Units.ext (reflEMat_mul_self R x)
@[simp, grind =] theorem reflE_sq (x : R) : reflE R x ^ 2 = 1 := by rw [sq, reflE_mul_self]

/-- The universal face reflection at parameter `y` as an element of `GL(3, R)`. -/
def reflF (y : R) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨reflFMat R y, reflFMat R y, reflFMat_mul_self R y, reflFMat_mul_self R y⟩
/-- Defining formula for `reflF R y`. -/
theorem reflF_def (y : R) :
    reflF R y = ⟨reflFMat R y, reflFMat R y, reflFMat_mul_self R y, reflFMat_mul_self R y⟩ := (rfl)
@[simp, grind =] theorem val_reflF (y : R) :
    (reflF R y : Matrix (Fin 3) (Fin 3) R) = reflFMat R y := (rfl)
@[simp, grind =] theorem reflF_inv (y : R) : (reflF R y)⁻¹ = reflF R y := (rfl)
@[simp, grind =] theorem reflF_mul_self (y : R) :
    reflF R y * reflF R y = 1 := Units.ext (reflFMat_mul_self R y)
@[simp, grind =] theorem reflF_sq (y : R) : reflF R y ^ 2 = 1 := by rw [sq, reflF_mul_self]
/-- The vertex reflection `reflV R` and face reflection `reflF R y` commute in `GL(3, R)`. -/
theorem reflV_mul_reflF_comm (y : R) : reflV R * reflF R y = reflF R y * reflV R :=
  Units.ext (reflVMat_mul_reflFMat_comm R y)
@[simp, grind =] theorem reflV_mul_reflF_sq (y : R) : (reflV R * reflF R y) ^ 2 = 1 := by
  rw [sq, mul_assoc, ← mul_assoc (reflF R y), ← reflV_mul_reflF_comm, mul_assoc, reflF_mul_self,
    mul_one, reflV_mul_self]

end UniversalReflections

section UniversalRotations

variable (R : Type*) [CommRing R]

private def rotVEntry (x y : R) : Fin 3 → Fin 3 → R
  | 0, 0 => 1 | 0, 1 => 1 - x | 0, 2 => (1 - x) * (1 - y) | 1, 0 => 0 | 1, 1 => -1
  | 1, 2 => -1 + y | 2, 0 => 0 | 2, 1 => 1 + x | 2, 2 => -1 + (1 + x) * (1 - y)

private def rotEEntry (y : R) : Fin 3 → Fin 3 → R
  | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 1 - y
  | 2, 0 => 0  | 2, 1 => 0 | 2, 2 => -1

private def rotFEntry (x : R) : Fin 3 → Fin 3 → R
  | 0, 0 => -1 | 0, 1 => -1 + x | 0, 2 => 0 | 1, 0 => 2 | 1, 1 => 1 - 2 * x | 1, 2 => 0
  | 2, 0 => 0  | 2, 1 => 1 + x  | 2, 2 => 1

/-- The universal `3 × 3` vertex rotation matrix `ρ_v` at parameters `(x, y)`. -/
def rotVMat (x y : R) : Matrix (Fin 3) (Fin 3) R := Matrix.of (rotVEntry R x y)
/-- Entrywise defining formula for `rotVMat R x y`. -/
theorem rotVMat_def (x y : R) (i j : Fin 3) : rotVMat R x y i j = match i, j with
    | 0, 0 => 1 | 0, 1 => 1 - x | 0, 2 => (1 - x) * (1 - y) | 1, 0 => 0 | 1, 1 => -1
    | 1, 2 => -1 + y | 2, 0 => 0 | 2, 1 => 1 + x | 2, 2 => -1 + (1 + x) * (1 - y) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The universal `3 × 3` edge rotation matrix `ρ_e` at dihedral parameter `y`. -/
def rotEMat (y : R) : Matrix (Fin 3) (Fin 3) R := Matrix.of (rotEEntry R y)
/-- Entrywise defining formula for `rotEMat R y`. -/
theorem rotEMat_def (y : R) (i j : Fin 3) : rotEMat R y i j = match i, j with
    | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 1 - y
    | 2, 0 => 0  | 2, 1 => 0 | 2, 2 => -1 := by fin_cases i <;> fin_cases j <;> rfl

/-- The universal `3 × 3` face rotation matrix `ρ_f` at face-angle parameter `x`. -/
def rotFMat (x : R) : Matrix (Fin 3) (Fin 3) R := Matrix.of (rotFEntry R x)
/-- Entrywise defining formula for `rotFMat R x`. -/
theorem rotFMat_def (x : R) (i j : Fin 3) : rotFMat R x i j = match i, j with
    | 0, 0 => -1 | 0, 1 => -1 + x | 0, 2 => 0 | 1, 0 => 2 | 1, 1 => 1 - 2 * x | 1, 2 => 0
    | 2, 0 => 0  | 2, 1 => 1 + x  | 2, 2 => 1 := by fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem rotVMat_zero_zero (x y : R) : rotVMat R x y 0 0 = 1 := (rfl)
@[simp, grind =] theorem rotVMat_zero_one (x y : R) : rotVMat R x y 0 1 = 1 - x := (rfl)
@[simp, grind =] theorem rotVMat_zero_two (x y : R) :
    rotVMat R x y 0 2 = (1 - x) * (1 - y) := (rfl)
@[simp, grind =] theorem rotVMat_one_zero (x y : R) : rotVMat R x y 1 0 = 0 := (rfl)
@[simp, grind =] theorem rotVMat_one_one (x y : R) : rotVMat R x y 1 1 = -1 := (rfl)
@[simp, grind =] theorem rotVMat_one_two (x y : R) : rotVMat R x y 1 2 = -1 + y := (rfl)
@[simp, grind =] theorem rotVMat_two_zero (x y : R) : rotVMat R x y 2 0 = 0 := (rfl)
@[simp, grind =] theorem rotVMat_two_one (x y : R) : rotVMat R x y 2 1 = 1 + x := (rfl)
@[simp, grind =] theorem rotVMat_two_two (x y : R) :
    rotVMat R x y 2 2 = -1 + (1 + x) * (1 - y) := (rfl)
@[simp, grind =] theorem rotEMat_zero_zero (y : R) : rotEMat R y 0 0 = -1 := (rfl)
@[simp, grind =] theorem rotEMat_zero_one (y : R) : rotEMat R y 0 1 = 0 := (rfl)
@[simp, grind =] theorem rotEMat_zero_two (y : R) : rotEMat R y 0 2 = 0 := (rfl)
@[simp, grind =] theorem rotEMat_one_zero (y : R) : rotEMat R y 1 0 = 2 := (rfl)
@[simp, grind =] theorem rotEMat_one_one (y : R) : rotEMat R y 1 1 = 1 := (rfl)
@[simp, grind =] theorem rotEMat_one_two (y : R) : rotEMat R y 1 2 = 1 - y := (rfl)
@[simp, grind =] theorem rotEMat_two_zero (y : R) : rotEMat R y 2 0 = 0 := (rfl)
@[simp, grind =] theorem rotEMat_two_one (y : R) : rotEMat R y 2 1 = 0 := (rfl)
@[simp, grind =] theorem rotEMat_two_two (y : R) : rotEMat R y 2 2 = -1 := (rfl)
@[simp, grind =] theorem rotFMat_zero_zero (x : R) : rotFMat R x 0 0 = -1 := (rfl)
@[simp, grind =] theorem rotFMat_zero_one (x : R) : rotFMat R x 0 1 = -1 + x := (rfl)
@[simp, grind =] theorem rotFMat_zero_two (x : R) : rotFMat R x 0 2 = 0 := (rfl)
@[simp, grind =] theorem rotFMat_one_zero (x : R) : rotFMat R x 1 0 = 2 := (rfl)
@[simp, grind =] theorem rotFMat_one_one (x : R) : rotFMat R x 1 1 = 1 - 2 * x := (rfl)
@[simp, grind =] theorem rotFMat_one_two (x : R) : rotFMat R x 1 2 = 0 := (rfl)
@[simp, grind =] theorem rotFMat_two_zero (x : R) : rotFMat R x 2 0 = 0 := (rfl)
@[simp, grind =] theorem rotFMat_two_one (x : R) : rotFMat R x 2 1 = 1 + x := (rfl)
@[simp, grind =] theorem rotFMat_two_two (x : R) : rotFMat R x 2 2 = 1 := (rfl)

/-- Factorization of `rotVMat R x y` into `reflEMat R x * reflFMat R y`. -/
theorem rotVMat_eq_reflEMat_mul_reflFMat (x y : R) :
    rotVMat R x y = reflEMat R x * reflFMat R y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
/-- Factorization of `rotEMat R y` into `reflFMat R y * reflVMat R`. -/
theorem rotEMat_eq_reflFMat_mul_reflVMat (y : R) : rotEMat R y = reflFMat R y * reflVMat R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
/-- Factorization of `rotEMat R y` into `reflVMat R * reflFMat R y`. -/
theorem rotEMat_eq_reflVMat_mul_reflFMat (y : R) : rotEMat R y = reflVMat R * reflFMat R y := by
  rw [rotEMat_eq_reflFMat_mul_reflVMat, reflVMat_mul_reflFMat_comm]
/-- Factorization of `rotFMat R x` into `reflVMat R * reflEMat R x`. -/
theorem rotFMat_eq_reflVMat_mul_reflEMat (x : R) : rotFMat R x = reflVMat R * reflEMat R x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

@[simp, grind =] theorem rotEMat_mul_self (y : R) : rotEMat R y * rotEMat R y = 1 := by
  rw [rotEMat_eq_reflFMat_mul_reflVMat, Matrix.mul_assoc,
    ← Matrix.mul_assoc (reflVMat R), reflVMat_mul_reflFMat_comm, Matrix.mul_assoc,
    reflVMat_mul_self, Matrix.mul_one, reflFMat_mul_self]
@[simp, grind =] theorem det_rotVMat (x y : R) : (rotVMat R x y).det = 1 := by
  rw [rotVMat_eq_reflEMat_mul_reflFMat, Matrix.det_mul, det_reflEMat, det_reflFMat]; ring
@[simp, grind =] theorem det_rotEMat (y : R) : (rotEMat R y).det = 1 := by
  rw [rotEMat_eq_reflFMat_mul_reflVMat, Matrix.det_mul, det_reflFMat, det_reflVMat]; ring
@[simp, grind =] theorem det_rotFMat (x : R) : (rotFMat R x).det = 1 := by
  rw [rotFMat_eq_reflVMat_mul_reflEMat, Matrix.det_mul, det_reflVMat, det_reflEMat]; ring
/-- The trace of `rotVMat R x y` equals `-1 + (1 + x) * (1 - y)`. -/
@[simp, grind =] theorem trace_rotVMat (x y : R) :
    (rotVMat R x y).trace = -1 + (1 + x) * (1 - y) := by simp [Matrix.trace, Fin.sum_univ_three]
/-- The trace of `rotEMat R y` equals `-1`. -/
@[simp, grind =] theorem trace_rotEMat (y : R) : (rotEMat R y).trace = -1 := by
  simp [Matrix.trace, Fin.sum_univ_three]
/-- The trace of `rotFMat R x` equals `1 - 2 * x`. -/
@[simp, grind =] theorem trace_rotFMat (x : R) : (rotFMat R x).trace = 1 - 2 * x := by
  simp [Matrix.trace, Fin.sum_univ_three]

private theorem charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) *
        ((Polynomial.X - Polynomial.C (M 1 1)) * (Polynomial.X - Polynomial.C (M 2 2)) -
          Polynomial.C (M 1 2) * Polynomial.C (M 2 1)) -
      (-Polynomial.C (M 0 1)) *
        ((-Polynomial.C (M 1 0)) * (Polynomial.X - Polynomial.C (M 2 2)) -
          Polynomial.C (M 1 2) * Polynomial.C (M 2 0)) +
      (-Polynomial.C (M 0 2)) *
        ((-Polynomial.C (M 1 0)) * (-Polynomial.C (M 2 1)) -
          (Polynomial.X - Polynomial.C (M 1 1)) * (-Polynomial.C (M 2 0))) := by
  simp only [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1)]; ring

/-- The characteristic polynomial of `rotVMat R x y` factors as
`(X - 1) * (X ^ 2 + C (2 - (1 + x) * (1 - y)) * X + 1)`. -/
theorem charpoly_rotVMat (x y : R) :
    (rotVMat R x y).charpoly =
      (Polynomial.X - 1) *
        (Polynomial.X ^ 2 + Polynomial.C (2 - (1 + x) * (1 - y)) * Polynomial.X + 1) := by
  rw [charpoly_fin_three]
  simp only [rotVMat_zero_zero, rotVMat_zero_one, rotVMat_zero_two, rotVMat_one_zero,
    rotVMat_one_one, rotVMat_one_two, rotVMat_two_zero, rotVMat_two_one, rotVMat_two_two,
    map_zero, map_one, map_ofNat, map_neg, map_add, map_sub, map_mul]; ring
/-- The characteristic polynomial of `rotEMat R y` factors as `(X - 1) * (X + 1) ^ 2`. -/
theorem charpoly_rotEMat (y : R) :
    (rotEMat R y).charpoly = (Polynomial.X - 1) * (Polynomial.X + 1) ^ 2 := by
  rw [charpoly_fin_three]
  simp only [rotEMat_zero_zero, rotEMat_zero_one, rotEMat_zero_two, rotEMat_one_zero,
    rotEMat_one_one, rotEMat_one_two, rotEMat_two_zero, rotEMat_two_one, rotEMat_two_two,
    map_zero, map_one, map_ofNat, map_neg, map_sub]; ring
/-- The characteristic polynomial of `rotFMat R x` factors as
`(X - 1) * (X ^ 2 + C (2 * x) * X + 1)`. -/
theorem charpoly_rotFMat (x : R) :
    (rotFMat R x).charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.C (2 * x) * Polynomial.X + 1) := by
  rw [charpoly_fin_three]
  simp only [rotFMat_zero_zero, rotFMat_zero_one, rotFMat_zero_two, rotFMat_one_zero,
    rotFMat_one_one, rotFMat_one_two, rotFMat_two_zero, rotFMat_two_one, rotFMat_two_two,
    map_zero, map_one, map_ofNat, map_neg, map_add, map_sub, map_mul]; ring

/-- The universal vertex rotation `ρ_v` at parameters `(x, y)` as an element of `GL(3, R)`. -/
def rotV (x y : R) : Matrix.GeneralLinearGroup (Fin 3) R where
  val := rotVMat R x y
  inv := reflFMat R y * reflEMat R x
  val_inv := by
    rw [rotVMat_eq_reflEMat_mul_reflFMat, Matrix.mul_assoc, ← Matrix.mul_assoc (reflFMat R y),
      reflFMat_mul_self, Matrix.one_mul, reflEMat_mul_self]
  inv_val := by
    rw [rotVMat_eq_reflEMat_mul_reflFMat, Matrix.mul_assoc, ← Matrix.mul_assoc (reflEMat R x),
      reflEMat_mul_self, Matrix.one_mul, reflFMat_mul_self]
/-- Underlying matrix characterization of `rotV R x y`. -/
theorem rotV_def (x y : R) : (rotV R x y).val = rotVMat R x y := (rfl)
@[simp, grind =] theorem val_rotV (x y : R) :
    (rotV R x y : Matrix (Fin 3) (Fin 3) R) = rotVMat R x y := (rfl)

/-- The universal edge rotation `ρ_e` at parameter `y` as an element of `GL(3, R)`. -/
def rotE (y : R) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨rotEMat R y, rotEMat R y, rotEMat_mul_self R y, rotEMat_mul_self R y⟩
/-- Underlying matrix characterization of `rotE R y`. -/
theorem rotE_def (y : R) : (rotE R y).val = rotEMat R y := (rfl)
@[simp, grind =] theorem val_rotE (y : R) :
    (rotE R y : Matrix (Fin 3) (Fin 3) R) = rotEMat R y := (rfl)

/-- The universal face rotation `ρ_f` at parameter `x` as an element of `GL(3, R)`. -/
def rotF (x : R) : Matrix.GeneralLinearGroup (Fin 3) R where
  val := rotFMat R x
  inv := reflEMat R x * reflVMat R
  val_inv := by
    rw [rotFMat_eq_reflVMat_mul_reflEMat, Matrix.mul_assoc, ← Matrix.mul_assoc (reflEMat R x),
      reflEMat_mul_self, Matrix.one_mul, reflVMat_mul_self]
  inv_val := by
    rw [rotFMat_eq_reflVMat_mul_reflEMat, Matrix.mul_assoc, ← Matrix.mul_assoc (reflVMat R),
      reflVMat_mul_self, Matrix.one_mul, reflEMat_mul_self]
/-- Underlying matrix characterization of `rotF R x`. -/
theorem rotF_def (x : R) : (rotF R x).val = rotFMat R x := (rfl)
@[simp, grind =] theorem val_rotF (x : R) :
    (rotF R x : Matrix (Fin 3) (Fin 3) R) = rotFMat R x := (rfl)

/-- In `GL(3, R)`, the vertex rotation factors as `rotV R x y = reflE R x * reflF R y`. -/
theorem rotV_eq_reflE_mul_reflF (x y : R) : rotV R x y = reflE R x * reflF R y :=
  Units.ext (rotVMat_eq_reflEMat_mul_reflFMat R x y)
/-- In `GL(3, R)`, the edge rotation factors as `rotE R y = reflF R y * reflV R`. -/
theorem rotE_eq_reflF_mul_reflV (y : R) : rotE R y = reflF R y * reflV R :=
  Units.ext (rotEMat_eq_reflFMat_mul_reflVMat R y)
/-- In `GL(3, R)`, the edge rotation also factors as `rotE R y = reflV R * reflF R y`. -/
theorem rotE_eq_reflV_mul_reflF (y : R) : rotE R y = reflV R * reflF R y :=
  Units.ext (rotEMat_eq_reflVMat_mul_reflFMat R y)
/-- In `GL(3, R)`, the face rotation factors as `rotF R x = reflV R * reflE R x`. -/
theorem rotF_eq_reflV_mul_reflE (x : R) : rotF R x = reflV R * reflE R x :=
  Units.ext (rotFMat_eq_reflVMat_mul_reflEMat R x)

/-- The product `rotF R x * rotV R x y` equals the edge rotation `rotE R y`. -/
@[simp, grind =] theorem rotF_mul_rotV (x y : R) : rotF R x * rotV R x y = rotE R y := by
  rw [rotF_eq_reflV_mul_reflE, rotV_eq_reflE_mul_reflF, mul_assoc,
    ← mul_assoc (reflE R x), reflE_mul_self, one_mul, rotE_eq_reflV_mul_reflF]
/-- Oriented cartographic product relation `rotV R x y * rotE R y * rotF R x = 1`. -/
@[simp, grind =] theorem rotV_mul_rotE_mul_rotF (x y : R) :
    rotV R x y * rotE R y * rotF R x = 1 := by
  rw [rotV_eq_reflE_mul_reflF, rotE_eq_reflF_mul_reflV, rotF_eq_reflV_mul_reflE]
  calc
    (reflE R x * reflF R y) * (reflF R y * reflV R) * (reflV R * reflE R x)
      = reflE R x * (reflF R y * reflF R y) * (reflV R * reflV R) * reflE R x := by group
    _ = 1 := by rw [reflF_mul_self, reflV_mul_self, mul_one, mul_one, reflE_mul_self]
/-- Inverse-generator cartographic relation `(rotF R x)⁻¹ * rotE R y * (rotV R x y)⁻¹ = 1`. -/
theorem rotF_inv_mul_rotE_mul_rotV_inv (x y : R) :
    (rotF R x)⁻¹ * rotE R y * (rotV R x y)⁻¹ = 1 := by
  rw [rotV_eq_reflE_mul_reflF, rotE_eq_reflV_mul_reflF, rotF_eq_reflV_mul_reflE]
  calc
    (reflV R * reflE R x)⁻¹ * (reflV R * reflF R y) * (reflE R x * reflF R y)⁻¹
      = (reflE R x)⁻¹ * ((reflV R)⁻¹ * reflV R) *
          (reflF R y * (reflF R y)⁻¹) * (reflE R x)⁻¹ := by group
    _ = 1 := by simp

@[simp, grind =] theorem rotE_inv (y : R) : (rotE R y)⁻¹ = rotE R y := (rfl)
@[simp, grind =] theorem rotE_mul_self (y : R) :
    rotE R y * rotE R y = 1 := Units.ext (rotEMat_mul_self R y)
/-- The edge rotation `rotE R y` has order dividing `2` (`rotE R y ^ 2 = 1`). -/
@[simp, grind =] theorem rotE_sq (y : R) : rotE R y ^ 2 = 1 := by rw [sq, rotE_mul_self]
/-- The product `rotF R x * rotV R x y` has square `1`. -/
@[grind =] theorem rotF_mul_rotV_sq (x y : R) : (rotF R x * rotV R x y) ^ 2 = 1 := by
  rw [rotF_mul_rotV, rotE_sq]
/-- The product `rotV R x y * rotF R x` has square `1`, realizing `(ρ_v ρ_f)² = 1`. -/
@[simp, grind =] theorem rotV_mul_rotF_sq (x y : R) : (rotV R x y * rotF R x) ^ 2 = 1 := by
  calc
    (rotV R x y * rotF R x) ^ 2
      = rotV R x y * (rotF R x * rotV R x y) * rotF R x := by rw [sq]; group
    _ = rotV R x y * rotE R y * rotF R x := by rw [rotF_mul_rotV]
    _ = 1 := rotV_mul_rotE_mul_rotF R x y

end UniversalRotations

section PolyhedronGroupAndSpecialization

variable (R : Type*) [CommRing R]

/-- The regular 2-polyhedron automorphism group over `R` at angle-cosine parameters `(x, y)`,
defined as the subgroup of `GL(3, R)` generated by `rotV R x y`, `rotE R y`, and `rotF R x`. -/
def polyhedronGroup (x y : R) : Subgroup (Matrix.GeneralLinearGroup (Fin 3) R) :=
  Subgroup.closure {rotV R x y, rotE R y, rotF R x}
/-- Defining formula for `polyhedronGroup R x y`. -/
theorem polyhedronGroup_def (x y : R) :
    polyhedronGroup R x y = Subgroup.closure {rotV R x y, rotE R y, rotF R x} := (rfl)
/-- The vertex rotation `rotV R x y` belongs to `polyhedronGroup R x y`. -/
theorem rotV_mem_polyhedronGroup (x y : R) : rotV R x y ∈ polyhedronGroup R x y :=
  Subgroup.subset_closure (by simp)
/-- The edge rotation `rotE R y` belongs to `polyhedronGroup R x y`. -/
theorem rotE_mem_polyhedronGroup (x y : R) : rotE R y ∈ polyhedronGroup R x y :=
  Subgroup.subset_closure (by simp)
/-- The face rotation `rotF R x` belongs to `polyhedronGroup R x y`. -/
theorem rotF_mem_polyhedronGroup (x y : R) : rotF R x ∈ polyhedronGroup R x y :=
  Subgroup.subset_closure (by simp)

/-- Because `rotE R y = rotF R x * rotV R x y`, `polyhedronGroup R x y` is generated by the two
rotations `rotV R x y` and `rotF R x` alone. -/
@[simp] theorem polyhedronGroup_eq_closure_rotV_rotF (x y : R) :
    polyhedronGroup R x y = Subgroup.closure {rotV R x y, rotF R x} := by
  rw [polyhedronGroup_def]
  refine le_antisymm ?_ (Subgroup.closure_mono fun g hg ↦ by rcases hg with rfl | rfl <;> simp)
  rw [Subgroup.closure_le]; rintro g (rfl | rfl | rfl)
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · rw [← rotF_mul_rotV R x y]
    exact mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
      (Subgroup.subset_closure (Set.mem_insert _ _))
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

/-- Alternative two-generator characterization of `polyhedronGroup R x y` via `(rotV R x y)⁻¹`
and `rotE R y`. -/
theorem polyhedronGroup_eq_closure_rotV_inv_rotE (x y : R) :
    polyhedronGroup R x y = Subgroup.closure {(rotV R x y)⁻¹, rotE R y} := by
  refine le_antisymm ?_ ?_
  · rw [polyhedronGroup_eq_closure_rotV_rotF, Subgroup.closure_le]; rintro g (rfl | rfl)
    · simpa using inv_mem (Subgroup.subset_closure (Set.mem_insert (rotV R x y)⁻¹ {rotE R y}))
    · have hv : rotV R x y ∈ Subgroup.closure {(rotV R x y)⁻¹, rotE R y} := by
        simpa using inv_mem (Subgroup.subset_closure (Set.mem_insert (rotV R x y)⁻¹ {rotE R y}))
      have he : rotE R y ∈ Subgroup.closure {(rotV R x y)⁻¹, rotE R y} :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      rw [eq_inv_of_mul_eq_one_right (rotV_mul_rotE_mul_rotF R x y)]
      exact inv_mem (mul_mem hv he)
  · rw [Subgroup.closure_le]; rintro g (rfl | rfl)
    · exact inv_mem (rotV_mem_polyhedronGroup R x y)
    · exact rotE_mem_polyhedronGroup R x y

/-- Representation of the oriented cartographic group `Δ(0, 2, 0)` into `GL(3, R)` sending
`x ↦ (rotV R x y)⁻¹`, `y ↦ rotE R y`, and `z ↦ (rotF R x)⁻¹`. -/
def triangleZeroTwoZeroRep (x y : R) :
    TauCeti.TriangleGroup 0 2 0 →* Matrix.GeneralLinearGroup (Fin 3) R :=
  TauCeti.TriangleGroup.lift (rotV R x y)⁻¹ (rotE R y) (rotF R x)⁻¹
    (pow_zero _) (rotE_sq R y) (pow_zero _) (rotF_inv_mul_rotE_mul_rotV_inv R x y)
/-- Defining formula for `triangleZeroTwoZeroRep R x y`. -/
theorem triangleZeroTwoZeroRep_def (x y : R) (g : TauCeti.TriangleGroup 0 2 0) :
    triangleZeroTwoZeroRep R x y g =
      TauCeti.TriangleGroup.lift (rotV R x y)⁻¹ (rotE R y) (rotF R x)⁻¹
        (pow_zero _) (rotE_sq R y) (pow_zero _) (rotF_inv_mul_rotE_mul_rotV_inv R x y) g := (rfl)
@[simp, grind =] theorem triangleZeroTwoZeroRep_x (x y : R) :
    triangleZeroTwoZeroRep R x y (TauCeti.TriangleGroup.x 0 2 0) = (rotV R x y)⁻¹ :=
  TauCeti.TriangleGroup.lift_x ..
@[simp, grind =] theorem triangleZeroTwoZeroRep_y (x y : R) :
    triangleZeroTwoZeroRep R x y (TauCeti.TriangleGroup.y 0 2 0) = rotE R y :=
  TauCeti.TriangleGroup.lift_y ..
@[simp, grind =] theorem triangleZeroTwoZeroRep_z (x y : R) :
    triangleZeroTwoZeroRep R x y (TauCeti.TriangleGroup.z 0 2 0) = (rotF R x)⁻¹ :=
  TauCeti.TriangleGroup.lift_z ..
/-- The image of `triangleZeroTwoZeroRep R x y` is `polyhedronGroup R x y`. -/
theorem range_triangleZeroTwoZeroRep (x y : R) :
    (triangleZeroTwoZeroRep R x y).range = polyhedronGroup R x y := by
  rw [TauCeti.TriangleGroup.range_eq_closure, triangleZeroTwoZeroRep_x, triangleZeroTwoZeroRep_y,
    polyhedronGroup_eq_closure_rotV_inv_rotE]

/-- Canonical quotient homomorphism from `FreeGroup (Fin 2)` into `GL(3, R)` sending the two free
generators to `rotV R x y` and `rotF R x`. -/
def freeGroupRep (x y : R) : FreeGroup (Fin 2) →* Matrix.GeneralLinearGroup (Fin 3) R :=
  FreeGroup.lift ![rotV R x y, rotF R x]
/-- Defining formula for `freeGroupRep R x y`. -/
theorem freeGroupRep_def (x y : R) :
    freeGroupRep R x y = FreeGroup.lift ![rotV R x y, rotF R x] := (rfl)
@[simp, grind =] theorem freeGroupRep_of_zero (x y : R) :
    freeGroupRep R x y (FreeGroup.of 0) = rotV R x y := by simp [freeGroupRep]
@[simp, grind =] theorem freeGroupRep_of_one (x y : R) :
    freeGroupRep R x y (FreeGroup.of 1) = rotF R x := by simp [freeGroupRep]
/-- The image of `freeGroupRep R x y` is `polyhedronGroup R x y`. -/
theorem range_freeGroupRep (x y : R) : (freeGroupRep R x y).range = polyhedronGroup R x y := by
  rw [freeGroupRep_def, polyhedronGroup_eq_closure_rotV_rotF, FreeGroup.range_lift_eq_closure]
  congr 1; ext g
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Canonical surjective homomorphism from `FreeGroup (Fin 2)` onto `polyhedronGroup R x y`,
exhibiting every regular polyhedron group over `R` as a quotient of `F₂`. -/
def freeGroupOnto (x y : R) : FreeGroup (Fin 2) →* polyhedronGroup R x y :=
  (freeGroupRep R x y).codRestrict (polyhedronGroup R x y) fun w ↦
    range_freeGroupRep R x y ▸ ⟨w, rfl⟩
@[simp, grind =] theorem coe_freeGroupOnto_apply (x y : R) (w : FreeGroup (Fin 2)) :
    (freeGroupOnto R x y w : Matrix.GeneralLinearGroup (Fin 3) R) = freeGroupRep R x y w := (rfl)
/-- `freeGroupOnto R x y` is surjective onto `polyhedronGroup R x y`. -/
theorem freeGroupOnto_surjective (x y : R) : Function.Surjective (freeGroupOnto R x y) := by
  rintro ⟨g, hg⟩; rw [← range_freeGroupRep R x y] at hg; rcases hg with ⟨w, rfl⟩; exact ⟨w, rfl⟩

variable {R}

/-- Whenever `rotV R x y ^ p = 1` and `rotF R x ^ q = 1`, `TauCeti.TriangleGroup p 2 q` maps
homomorphically to `GL(3, R)` via `x ↦ rotV R x y`, `y ↦ rotV R x y * rotF R x`, and
`z ↦ rotF R x`. -/
def triangleRepOfPow {x y : R} {p q : ℕ} (hv : rotV R x y ^ p = 1) (hf : rotF R x ^ q = 1) :
    TauCeti.TriangleGroup p 2 q →* Matrix.GeneralLinearGroup (Fin 3) R :=
  TauCeti.TriangleGroup.lift (rotV R x y) (rotV R x y * rotF R x) (rotF R x)
    hv (rotV_mul_rotF_sq R x y) hf (by
      calc
        rotF R x * (rotV R x y * rotF R x) * rotV R x y
          = (rotF R x * rotV R x y) ^ 2 := by rw [sq]; group
        _ = 1 := rotF_mul_rotV_sq R x y)
/-- Defining formula for `triangleRepOfPow hv hf`. -/
theorem triangleRepOfPow_def {x y : R} {p q : ℕ}
    (hv : rotV R x y ^ p = 1) (hf : rotF R x ^ q = 1) (g : TauCeti.TriangleGroup p 2 q) :
    triangleRepOfPow hv hf g =
      TauCeti.TriangleGroup.lift (rotV R x y) (rotV R x y * rotF R x) (rotF R x)
        hv (rotV_mul_rotF_sq R x y) hf (by
          calc
            rotF R x * (rotV R x y * rotF R x) * rotV R x y
              = (rotF R x * rotV R x y) ^ 2 := by rw [sq]; group
            _ = 1 := rotF_mul_rotV_sq R x y) g := (rfl)
@[simp, grind =] theorem triangleRepOfPow_x {x y : R} {p q : ℕ}
    (hv : rotV R x y ^ p = 1) (hf : rotF R x ^ q = 1) :
    triangleRepOfPow hv hf (TauCeti.TriangleGroup.x p 2 q) = rotV R x y :=
  TauCeti.TriangleGroup.lift_x ..
@[simp, grind =] theorem triangleRepOfPow_y {x y : R} {p q : ℕ}
    (hv : rotV R x y ^ p = 1) (hf : rotF R x ^ q = 1) :
    triangleRepOfPow hv hf (TauCeti.TriangleGroup.y p 2 q) = rotV R x y * rotF R x :=
  TauCeti.TriangleGroup.lift_y ..
@[simp, grind =] theorem triangleRepOfPow_z {x y : R} {p q : ℕ}
    (hv : rotV R x y ^ p = 1) (hf : rotF R x ^ q = 1) :
    triangleRepOfPow hv hf (TauCeti.TriangleGroup.z p 2 q) = rotF R x :=
  TauCeti.TriangleGroup.lift_z ..
/-- The image of `triangleRepOfPow hv hf` is `polyhedronGroup R x y`. -/
theorem range_triangleRepOfPow {x y : R} {p q : ℕ}
    (hv : rotV R x y ^ p = 1) (hf : rotF R x ^ q = 1) :
    (triangleRepOfPow hv hf).range = polyhedronGroup R x y := by
  rw [TauCeti.TriangleGroup.range_eq_closure, triangleRepOfPow_x, triangleRepOfPow_y,
    polyhedronGroup_eq_closure_rotV_rotF]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]; rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  · rw [Subgroup.closure_le]; rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · have hvMem : rotV R x y ∈ Subgroup.closure {rotV R x y, rotV R x y * rotF R x} :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have hvfMem :
          rotV R x y * rotF R x ∈ Subgroup.closure {rotV R x y, rotV R x y * rotF R x} :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      simpa using mul_mem (inv_mem hvMem) hvfMem

/-- Grothendieck's universal regular 2-polyhedron group over `ℤ[X₀, X₁]`, generated by the
universal rotation matrices at indeterminate cosines `(X₀, X₁)`. -/
noncomputable def universalPolyhedronGroup :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) (MvPolynomial (Fin 2) ℤ)) :=
  polyhedronGroup (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 0) (MvPolynomial.X 1)
/-- Defining formula for `universalPolyhedronGroup`. -/
theorem universalPolyhedronGroup_def :
    universalPolyhedronGroup =
      polyhedronGroup (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 0) (MvPolynomial.X 1) := (rfl)

section Functoriality

variable {S : Type*} [CommRing S] (φ : R →+* S)

@[simp, grind =] theorem map_reflV : Matrix.GeneralLinearGroup.map φ (reflV R) = reflV S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply, map_ofNat]
@[simp, grind =] theorem map_reflE (x : R) :
    Matrix.GeneralLinearGroup.map φ (reflE R x) = reflE S (φ x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply]
@[simp, grind =] theorem map_reflF (y : R) :
    Matrix.GeneralLinearGroup.map φ (reflF R y) = reflF S (φ y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply]
@[simp, grind =] theorem map_rotV (x y : R) :
    Matrix.GeneralLinearGroup.map φ (rotV R x y) = rotV S (φ x) (φ y) := by
  rw [rotV_eq_reflE_mul_reflF, rotV_eq_reflE_mul_reflF, map_mul, map_reflE, map_reflF]
@[simp, grind =] theorem map_rotE (y : R) :
    Matrix.GeneralLinearGroup.map φ (rotE R y) = rotE S (φ y) := by
  rw [rotE_eq_reflF_mul_reflV, rotE_eq_reflF_mul_reflV, map_mul, map_reflF, map_reflV]
@[simp, grind =] theorem map_rotF (x : R) :
    Matrix.GeneralLinearGroup.map φ (rotF R x) = rotF S (φ x) := by
  rw [rotF_eq_reflV_mul_reflE, rotF_eq_reflV_mul_reflE, map_mul, map_reflV, map_reflE]

/-- Image of `polyhedronGroup R x y` under `Matrix.GeneralLinearGroup.map φ`. -/
theorem map_polyhedronGroup (x y : R) :
    (polyhedronGroup R x y).map (Matrix.GeneralLinearGroup.map φ) =
      polyhedronGroup S (φ x) (φ y) := by
  rw [polyhedronGroup_eq_closure_rotV_rotF, polyhedronGroup_eq_closure_rotV_rotF,
    MonoidHom.map_closure, Set.image_pair, map_rotV, map_rotF]

/-- Specialization homomorphism `polyhedronGroup R x y →* polyhedronGroup S (φ x) (φ y)` induced
by a ring homomorphism `φ : R →+* S`. -/
def specializeHom (x y : R) : polyhedronGroup R x y →* polyhedronGroup S (φ x) (φ y) :=
  ((Matrix.GeneralLinearGroup.map φ).comp (polyhedronGroup R x y).subtype).codRestrict
    (polyhedronGroup S (φ x) (φ y)) fun g ↦ by
      rw [← map_polyhedronGroup φ x y]; exact ⟨g.1, g.2, rfl⟩
/-- Defining formula for `specializeHom φ x y` upon coercion to `GL(3, S)`. -/
theorem specializeHom_def (x y : R) (g : polyhedronGroup R x y) :
    (specializeHom φ x y g : Matrix.GeneralLinearGroup (Fin 3) S) =
      Matrix.GeneralLinearGroup.map φ g := (rfl)
@[simp, grind =] theorem coe_specializeHom_apply (x y : R) (g : polyhedronGroup R x y) :
    (specializeHom φ x y g : Matrix.GeneralLinearGroup (Fin 3) S) =
      Matrix.GeneralLinearGroup.map φ g := (rfl)
/-- Every specialization homomorphism `specializeHom φ x y` is surjective. -/
theorem specializeHom_surjective (x y : R) : Function.Surjective (specializeHom φ x y) := by
  rintro ⟨h, hh⟩; rw [← map_polyhedronGroup φ x y] at hh; rcases hh with ⟨g, hg, rfl⟩
  exact ⟨⟨g, hg⟩, rfl⟩
/-- If `φ : R →+* S` is injective, then `specializeHom φ x y` is injective. -/
theorem specializeHom_injective_of_injective {φ : R →+* S} (hφ : Function.Injective φ) (x y : R) :
    Function.Injective (specializeHom φ x y) := by
  intro g₁ g₂ h; have hmat := congrArg Subtype.val h; simp only [coe_specializeHom_apply] at hmat
  refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j ↦ hφ ?_)
  simpa using (Matrix.GeneralLinearGroup.ext_iff _ _).1 hmat i j

/-- An injective ring homomorphism `φ : R →+* S` induces a group isomorphism
`polyhedronGroup R x y ≃* polyhedronGroup S (φ x) (φ y)`. -/
noncomputable def specializeMulEquiv {φ : R →+* S} (hφ : Function.Injective φ) (x y : R) :
    polyhedronGroup R x y ≃* polyhedronGroup S (φ x) (φ y) :=
  MulEquiv.ofBijective (specializeHom φ x y)
    ⟨specializeHom_injective_of_injective hφ x y, specializeHom_surjective φ x y⟩
/-- Defining formula for `specializeMulEquiv hφ x y` on elements. -/
theorem specializeMulEquiv_def {φ : R →+* S} (hφ : Function.Injective φ) (x y : R)
    (g : polyhedronGroup R x y) : specializeMulEquiv hφ x y g = specializeHom φ x y g := (rfl)
@[simp, grind =] theorem coe_specializeMulEquiv_apply {φ : R →+* S} (hφ : Function.Injective φ)
    (x y : R) (g : polyhedronGroup R x y) :
    (specializeMulEquiv hφ x y g : Matrix.GeneralLinearGroup (Fin 3) S) =
      Matrix.GeneralLinearGroup.map φ g := (rfl)

end Functoriality

section UniversalSpecialization

variable (R)

/-- The canonical evaluation ring homomorphism `ℤ[X₀, X₁] →+* R` sending `X₀ ↦ x` and `X₁ ↦ y`. -/
noncomputable def universalEvalRingHom (x y : R) : MvPolynomial (Fin 2) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y]
/-- Defining formula for `universalEvalRingHom R x y`. -/
theorem universalEvalRingHom_def (x y : R) :
    universalEvalRingHom R x y = MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y] := (rfl)
@[simp, grind =] theorem universalEvalRingHom_X_zero (x y : R) :
    universalEvalRingHom R x y (MvPolynomial.X 0) = x := by simp [universalEvalRingHom]
@[simp, grind =] theorem universalEvalRingHom_X_one (x y : R) :
    universalEvalRingHom R x y (MvPolynomial.X 1) = y := by simp [universalEvalRingHom]

/-- Universal specialization homomorphism from `universalPolyhedronGroup` onto
`polyhedronGroup R x y` induced by evaluating `(X₀, X₁)` at `(x, y)`. -/
noncomputable def specializeFromUniversal (x y : R) :
    universalPolyhedronGroup →* polyhedronGroup R x y :=
  ((Matrix.GeneralLinearGroup.map (universalEvalRingHom R x y)).comp
    universalPolyhedronGroup.subtype).codRestrict (polyhedronGroup R x y) fun g ↦ by
      have hmap := map_polyhedronGroup (universalEvalRingHom R x y)
        (MvPolynomial.X 0) (MvPolynomial.X 1)
      rw [universalEvalRingHom_X_zero, universalEvalRingHom_X_one,
        ← universalPolyhedronGroup_def] at hmap
      rw [← hmap]; exact ⟨g.1, g.2, rfl⟩
@[simp, grind =] theorem coe_specializeFromUniversal_apply (x y : R)
    (g : universalPolyhedronGroup) :
    (specializeFromUniversal R x y g : Matrix.GeneralLinearGroup (Fin 3) R) =
      Matrix.GeneralLinearGroup.map (universalEvalRingHom R x y) g := (rfl)
/-- Every regular polyhedron group `polyhedronGroup R x y` over any commutative ring `R` is a
surjective specialization image of `universalPolyhedronGroup`. -/
theorem specializeFromUniversal_surjective (x y : R) :
    Function.Surjective (specializeFromUniversal R x y) := by
  rintro ⟨h, hh⟩
  have hmap := map_polyhedronGroup (universalEvalRingHom R x y)
    (MvPolynomial.X 0) (MvPolynomial.X 1)
  rw [universalEvalRingHom_X_zero, universalEvalRingHom_X_one,
    ← universalPolyhedronGroup_def] at hmap
  rw [← hmap] at hh; rcases hh with ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩

/-- Every regular polyhedron group `polyhedronGroup R x y` over a finite commutative ring `R` is
finite. -/
instance instFinitePolyhedronGroup [Finite R] (x y : R) : Finite (polyhedronGroup R x y) :=
  Finite.of_injective
    (fun g : polyhedronGroup R x y ↦ (g.1 : Matrix (Fin 3) (Fin 3) R))
    (fun _ _ h ↦ Subtype.ext (Units.ext h))

end UniversalSpecialization

end PolyhedronGroupAndSpecialization

section RealTriangleRealization

/-- The interior face angle cosine `cos(((q - 2) π) / q)` of a regular `q`-gon in `ℝ`. -/
noncomputable def realCosTheta (q : ℕ) : ℝ := Real.cos (((q : ℝ) - 2) * Real.pi / q)
/-- Defining formula for `realCosTheta q`. -/
theorem realCosTheta_def (q : ℕ) : realCosTheta q = Real.cos (((q : ℝ) - 2) * Real.pi / q) := (rfl)
/-- The dihedral angle cosine `1 - 2 cos²(π / p) / sin²(π / q)` of the regular `(p, q)` tiling or
polyhedron over `ℝ`. -/
noncomputable def realCosGamma (p q : ℕ) : ℝ :=
  1 - 2 * Real.cos (Real.pi / p) ^ 2 / Real.sin (Real.pi / q) ^ 2
/-- Defining formula for `realCosGamma p q`. -/
theorem realCosGamma_def (p q : ℕ) :
    realCosGamma p q = 1 - 2 * Real.cos (Real.pi / p) ^ 2 / Real.sin (Real.pi / q) ^ 2 := (rfl)

private theorem pi_div_nat_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.pi / n :=
  div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < n))
private theorem pi_div_nat_lt_pi_div_two {n : ℕ} (hn : 3 ≤ n) : Real.pi / n < Real.pi / 2 :=
  div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 2 < n))
private theorem cos_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / n) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [pi_div_nat_pos hn, Real.pi_pos], pi_div_nat_lt_pi_div_two hn⟩
private theorem sin_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.sin (Real.pi / n) :=
  Real.sin_pos_of_pos_of_lt_pi (pi_div_nat_pos hn)
    (by linarith [pi_div_nat_lt_pi_div_two hn, Real.pi_pos])

/-- For `q ≠ 0`, `realCosTheta q = -cos(2 π / q)`. -/
theorem realCosTheta_eq_neg_cos {q : ℕ} (hq : q ≠ 0) :
    realCosTheta q = -Real.cos (2 * (Real.pi / q)) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hang : ((q : ℝ) - 2) * Real.pi / q = Real.pi - 2 * (Real.pi / q) := by field_simp
  rw [realCosTheta_def, hang, Real.cos_pi_sub]
/-- Half-angle identity `1 - realCosTheta q = 2 cos²(π / q)` for `q ≠ 0`. -/
theorem one_sub_realCosTheta {q : ℕ} (hq : q ≠ 0) :
    1 - realCosTheta q = 2 * Real.cos (Real.pi / q) ^ 2 := by
  rw [realCosTheta_eq_neg_cos hq, Real.cos_two_mul]; ring
/-- Half-angle identity `1 + realCosTheta q = 2 sin²(π / q)` for `q ≠ 0`. -/
theorem one_add_realCosTheta {q : ℕ} (hq : q ≠ 0) :
    1 + realCosTheta q = 2 * Real.sin (Real.pi / q) ^ 2 := by
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi / q)
  rw [realCosTheta_eq_neg_cos hq, Real.cos_two_mul]; linear_combination -2 * hpyth

private noncomputable def realScaleVec (p q : ℕ) : Fin 3 → ℝ
  | 0 => 1 | 1 => (Real.cos (Real.pi / q))⁻¹
  | 2 => Real.sin (Real.pi / q) ^ 2 / (Real.cos (Real.pi / q) * Real.cos (Real.pi / p))

private noncomputable def realScaleInvVec (p q : ℕ) : Fin 3 → ℝ
  | 0 => 1 | 1 => Real.cos (Real.pi / q)
  | 2 => (Real.cos (Real.pi / q) * Real.cos (Real.pi / p)) / Real.sin (Real.pi / q) ^ 2

private noncomputable def realScaleGL {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    Matrix.GeneralLinearGroup (Fin 3) ℝ where
  val := Matrix.diagonal (realScaleVec p q)
  inv := Matrix.diagonal (realScaleInvVec p q)
  val_inv := by
    have hcp : Real.cos (Real.pi / p) ≠ 0 := (cos_pi_div_pos hp).ne'
    have hcq : Real.cos (Real.pi / q) ≠ 0 := (cos_pi_div_pos hq).ne'
    have hsq : Real.sin (Real.pi / q) ≠ 0 := (sin_pi_div_pos hq).ne'
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    fin_cases i <;> simp [realScaleVec, realScaleInvVec] <;> field_simp
  inv_val := by
    have hcp : Real.cos (Real.pi / p) ≠ 0 := (cos_pi_div_pos hp).ne'
    have hcq : Real.cos (Real.pi / q) ≠ 0 := (cos_pi_div_pos hq).ne'
    have hsq : Real.sin (Real.pi / q) ≠ 0 := (sin_pi_div_pos hq).ne'
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    fin_cases i <;> simp [realScaleVec, realScaleInvVec] <;> field_simp

private noncomputable def titsIntertwiner {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    LinearMap.GeneralLinearGroup ℝ (Fin 3 → ℝ) ≃* Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  Matrix.GeneralLinearGroup.toLin.symm.trans <|
    ((MulEquiv.inv' (Matrix.GeneralLinearGroup (Fin 3) ℝ)).trans
      (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 3)).symm).trans
        (MulAut.conj (realScaleGL hp hq))

private noncomputable def realCoxeterToGL {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (TauCeti.TriangleGroup.triangleCoxeterMatrix p 2 q
      (by omega) (by decide) (by omega)).Group →* Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  (titsIntertwiner hp hq).toMonoidHom.comp <|
    (LinearMap.GeneralLinearGroup.congrLinearEquiv
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3))).toMonoidHom.comp
        (TauCeti.TriangleGroup.triangleCoxeterMatrix p 2 q
          (by omega) (by decide) (by omega)).toCoxeterSystem.geometricRepresentation.asGroupHom

private theorem val_titsIntertwiner_of_inv_eq_self {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (u : LinearMap.GeneralLinearGroup ℝ (Fin 3 → ℝ)) (hu : u⁻¹ = u) :
    (titsIntertwiner hp hq u : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (realScaleVec p q) *
        Matrix.transpose (Matrix.GeneralLinearGroup.toLin.symm u : Matrix (Fin 3) (Fin 3) ℝ) *
        Matrix.diagonal (realScaleInvVec p q) := by
  have hsymm : (Matrix.GeneralLinearGroup.toLin.symm u)⁻¹ =
      Matrix.GeneralLinearGroup.toLin.symm u := by rw [← map_inv, hu]
  have hop :
      MulEquiv.inv' (Matrix.GeneralLinearGroup (Fin 3) ℝ)
        (Matrix.GeneralLinearGroup.toLin.symm u) =
        MulOpposite.op (Matrix.GeneralLinearGroup.toLin.symm u) := by
    rw [MulEquiv.inv'_apply, Function.comp_apply, hsymm]
  dsimp only [titsIntertwiner, MulEquiv.trans_apply]
  rw [hop, Matrix.GeneralLinearGroup.transposeMulEquiv_symm_apply_op, MulAut.conj_apply]; rfl

private theorem realCoxeterToGL_simple_entry {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (i r c : Fin 3) :
    (realCoxeterToGL hp hq
      ((TauCeti.TriangleGroup.triangleCoxeterMatrix p 2 q
        (by omega) (by decide) (by omega)).simple i) : Matrix (Fin 3) (Fin 3) ℝ) r c =
      realScaleVec p q r *
        ((TauCeti.TriangleGroup.triangleCoxeterMatrix p 2 q
          (by omega) (by decide) (by omega)).geometricReflection i (Finsupp.single r 1) c *
          realScaleInvVec p q c) := by
  let M := TauCeti.TriangleGroup.triangleCoxeterMatrix p 2 q (by omega) (by decide) (by omega)
  let cs := M.toCoxeterSystem
  let φ :=
    (LinearMap.GeneralLinearGroup.congrLinearEquiv
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3))).toMonoidHom.comp
      cs.geometricRepresentation.asGroupHom
  have hsq : (cs.simple i)⁻¹ = cs.simple i := inv_eq_of_mul_eq_one_right (cs.simple_sq i)
  have hu_inv : (φ (cs.simple i))⁻¹ = φ (cs.simple i) := by rw [← map_inv, hsq]
  change (titsIntertwiner hp hq (φ (cs.simple i)) : Matrix (Fin 3) (Fin 3) ℝ) r c = _
  rw [val_titsIntertwiner_of_inv_eq_self hp hq (φ (cs.simple i)) hu_inv,
    Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]; congr 1; congr 1
  have hmat :
      (Matrix.GeneralLinearGroup.toLin.symm (φ (cs.simple i)) : Matrix (Fin 3) (Fin 3) ℝ) =
        LinearMap.toMatrixAlgEquiv' (φ (cs.simple i) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := rfl
  rw [Matrix.transpose_apply, hmat]
  change (φ (cs.simple i) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (Pi.single r 1) c =
    M.geometricReflection i (Finsupp.single r 1) c
  dsimp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3))
    (cs.geometricRepresentation (cs.simple i)
      ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)).symm (Pi.single r 1))) c =
    M.geometricReflection i (Finsupp.single r 1) c
  rw [cs.geometricRepresentation_simple]; simp

private theorem realCoxeterToGL_simple_zero {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    realCoxeterToGL hp hq
      ((TauCeti.TriangleGroup.triangleCoxeterMatrix p 2 q
        (by omega) (by decide) (by omega)).simple 0) = reflV ℝ := by
  have hcp : Real.cos (Real.pi / p) ≠ 0 := (cos_pi_div_pos hp).ne'
  have hcq : Real.cos (Real.pi / q) ≠ 0 := (cos_pi_div_pos hq).ne'
  have hsq : Real.sin (Real.pi / q) ≠ 0 := (sin_pi_div_pos hq).ne'
  apply Units.ext; ext r c; rw [realCoxeterToGL_simple_entry hp hq 0 r c]
  fin_cases r <;> fin_cases c
  · simp [realScaleVec, realScaleInvVec]; ring
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]; field_simp
  · simp [realScaleVec, realScaleInvVec]; field_simp
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]; field_simp

private theorem realCoxeterToGL_simple_one {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    realCoxeterToGL hp hq
      ((TauCeti.TriangleGroup.triangleCoxeterMatrix p 2 q
        (by omega) (by decide) (by omega)).simple 1) = reflE ℝ (realCosTheta q) := by
  have hcp : Real.cos (Real.pi / p) ≠ 0 := (cos_pi_div_pos hp).ne'
  have hcq : Real.cos (Real.pi / q) ≠ 0 := (cos_pi_div_pos hq).ne'
  have hsq : Real.sin (Real.pi / q) ≠ 0 := (sin_pi_div_pos hq).ne'
  have hq0 : q ≠ 0 := by omega
  apply Units.ext; ext r c; rw [realCoxeterToGL_simple_entry hp hq 1 r c]
  fin_cases r <;> fin_cases c
  · simp [realScaleVec, realScaleInvVec]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, CoxeterMatrix.geometricReflection_apply,
      CoxeterMatrix.geometricForm_single_single,
      TauCeti.TriangleGroup.triangleCoxeterMatrix_one_zero, Finsupp.coe_sub, Finsupp.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, realScaleVec, realScaleInvVec,
      val_reflE, reflEMat_zero_one, one_sub_realCosTheta hq0]; simp; ring
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]; field_simp; ring
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.mk_one, CoxeterMatrix.geometricReflection_apply,
      CoxeterMatrix.geometricForm_single_single,
      TauCeti.TriangleGroup.triangleCoxeterMatrix_one_two, Finsupp.coe_sub, Finsupp.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, realScaleVec, realScaleInvVec,
      val_reflE, reflEMat_two_one, one_add_realCosTheta hq0]
    simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), Finsupp.single_eq_same]
    field_simp; ring
  · simp [realScaleVec, realScaleInvVec]; field_simp

private theorem realCoxeterToGL_simple_two {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    realCoxeterToGL hp hq
      ((TauCeti.TriangleGroup.triangleCoxeterMatrix p 2 q
        (by omega) (by decide) (by omega)).simple 2) = reflF ℝ (realCosGamma p q) := by
  have hcp : Real.cos (Real.pi / p) ≠ 0 := (cos_pi_div_pos hp).ne'
  have hcq : Real.cos (Real.pi / q) ≠ 0 := (cos_pi_div_pos hq).ne'
  have hsq : Real.sin (Real.pi / q) ≠ 0 := (sin_pi_div_pos hq).ne'
  apply Units.ext; ext r c; rw [realCoxeterToGL_simple_entry hp hq 2 r c]
  fin_cases r <;> fin_cases c
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]; field_simp
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, CoxeterMatrix.geometricReflection_apply,
      CoxeterMatrix.geometricForm_single_single,
      TauCeti.TriangleGroup.triangleCoxeterMatrix_two_one, Finsupp.coe_sub, Finsupp.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, realScaleVec, realScaleInvVec,
      val_reflF, reflFMat_one_two, realCosGamma_def]
    simp only [Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), Finsupp.single_eq_same]
    field_simp; ring
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]
  · simp [realScaleVec, realScaleInvVec]; field_simp; ring

/-- Faithful linear representation of `TauCeti.TriangleGroup p 2 q` (`p, q ≥ 3`) into `GL(3, ℝ)`
sending `x ↦ rotV`, `y ↦ rotV * rotF`, and `z ↦ rotF` at `(realCosTheta q, realCosGamma p q)`. -/
noncomputable def realTriangleToGL {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    TauCeti.TriangleGroup p 2 q →* Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ((realCoxeterToGL hp hq).comp
    (TauCeti.TriangleGroup.toReflectionGroup (a := p) (b := 2) (c := q)
      (by omega) (by decide) (by omega))).comp
    (TauCeti.TriangleGroup.reflAut p 2 q).toMonoidHom

@[simp, grind =] theorem realTriangleToGL_x {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    realTriangleToGL hp hq (TauCeti.TriangleGroup.x p 2 q) =
      rotV ℝ (realCosTheta q) (realCosGamma p q) := by
  simp only [realTriangleToGL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.TriangleGroup.reflAut_x, map_inv, TauCeti.TriangleGroup.toReflectionGroup_x,
    map_mul, realCoxeterToGL_simple_two hp hq, realCoxeterToGL_simple_one hp hq,
    rotV_eq_reflE_mul_reflF]; simp

@[simp, grind =] theorem realTriangleToGL_z {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    realTriangleToGL hp hq (TauCeti.TriangleGroup.z p 2 q) = rotF ℝ (realCosTheta q) := by
  simp only [realTriangleToGL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.TriangleGroup.reflAut_z, map_inv, TauCeti.TriangleGroup.toReflectionGroup_z,
    map_mul, realCoxeterToGL_simple_one hp hq, realCoxeterToGL_simple_zero hp hq,
    rotF_eq_reflV_mul_reflE]; simp

@[simp, grind =] theorem realTriangleToGL_y {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    realTriangleToGL hp hq (TauCeti.TriangleGroup.y p 2 q) =
      rotV ℝ (realCosTheta q) (realCosGamma p q) * rotF ℝ (realCosTheta q) := by
  have hrel : TauCeti.TriangleGroup.y p 2 q =
      (TauCeti.TriangleGroup.z p 2 q)⁻¹ * (TauCeti.TriangleGroup.x p 2 q)⁻¹ := by
    have hz := TauCeti.TriangleGroup.z_mul_y_mul_x p 2 q
    calc
      TauCeti.TriangleGroup.y p 2 q
        = (TauCeti.TriangleGroup.z p 2 q)⁻¹ *
            (TauCeti.TriangleGroup.z p 2 q * TauCeti.TriangleGroup.y p 2 q *
              TauCeti.TriangleGroup.x p 2 q) *
            (TauCeti.TriangleGroup.x p 2 q)⁻¹ := by group
      _ = (TauCeti.TriangleGroup.z p 2 q)⁻¹ * (TauCeti.TriangleGroup.x p 2 q)⁻¹ := by
        rw [hz, mul_one]
  rw [hrel, map_mul, map_inv, map_inv, realTriangleToGL_z hp hq, realTriangleToGL_x hp hq]
  have hsq := rotV_mul_rotF_sq ℝ (realCosTheta q) (realCosGamma p q)
  calc
    (rotF ℝ (realCosTheta q))⁻¹ * (rotV ℝ (realCosTheta q) (realCosGamma p q))⁻¹
      = ((rotV ℝ (realCosTheta q) (realCosGamma p q) * rotF ℝ (realCosTheta q)) ^ 2) *
          (rotF ℝ (realCosTheta q))⁻¹ *
          (rotV ℝ (realCosTheta q) (realCosGamma p q))⁻¹ := by rw [hsq, one_mul]
    _ = rotV ℝ (realCosTheta q) (realCosGamma p q) * rotF ℝ (realCosTheta q) := by rw [sq]; group

/-- `realTriangleToGL hp hq` is injective for all `p, q ≥ 3`. -/
theorem realTriangleToGL_injective {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    Function.Injective (realTriangleToGL hp hq) := by
  have heq :
      (realCoxeterToGL hp hq).comp
        (TauCeti.TriangleGroup.toReflectionGroup (a := p) (b := 2) (c := q)
          (by omega) (by decide) (by omega)) =
      (titsIntertwiner hp hq).toMonoidHom.comp
        (TauCeti.TriangleGroup.linearRep (a := p) (b := 2) (c := q)
          (by omega) (by decide) (by omega)) := by
    refine MonoidHom.ext fun g ↦ ?_
    simp only [MonoidHom.comp_apply, TauCeti.TriangleGroup.linearRep_def, realCoxeterToGL]; rfl
  rw [realTriangleToGL, heq]
  exact ((titsIntertwiner hp hq).injective.comp
    (TauCeti.TriangleGroup.linearRep_injective (a := p) (b := 2) (c := q)
      (by omega) (by decide) (by omega))).comp
    (TauCeti.TriangleGroup.reflAut p 2 q).injective

/-- For `p, q ≥ 3`, `rotV ℝ (realCosTheta q) (realCosGamma p q) ^ p = 1`. -/
theorem real_rotV_pow {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    rotV ℝ (realCosTheta q) (realCosGamma p q) ^ p = 1 := by
  rw [← realTriangleToGL_x hp hq, ← map_pow, TauCeti.TriangleGroup.x_pow, map_one]
/-- For `q ≥ 3`, `rotF ℝ (realCosTheta q) ^ q = 1`. -/
theorem real_rotF_pow {q : ℕ} (hq : 3 ≤ q) : rotF ℝ (realCosTheta q) ^ q = 1 := by
  rw [← realTriangleToGL_z (le_refl 3) hq, ← map_pow, TauCeti.TriangleGroup.z_pow, map_one]
/-- For `p, q ≥ 3`, `realTriangleToGL hp hq` coincides with `triangleRepOfPow`. -/
theorem realTriangleToGL_eq_triangleRepOfPow {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    realTriangleToGL hp hq = triangleRepOfPow (real_rotV_pow hp hq) (real_rotF_pow hq) := by
  refine TauCeti.TriangleGroup.hom_ext p 2 q ?_ ?_ <;> simp
/-- The image of `realTriangleToGL hp hq` equals
`polyhedronGroup ℝ (realCosTheta q) (realCosGamma p q)`. -/
theorem range_realTriangleToGL {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (realTriangleToGL hp hq).range =
      polyhedronGroup ℝ (realCosTheta q) (realCosGamma p q) := by
  rw [realTriangleToGL_eq_triangleRepOfPow hp hq, range_triangleRepOfPow]

/-- For every pair of integers `p, q ≥ 3`, the regular polyhedron group over `ℝ` at parameters
`(realCosTheta q, realCosGamma p q)` is isomorphic to the oriented triangle group `Δ(p, 2, q)`. -/
noncomputable def realPolyhedronGroupEquivTriangle {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    TauCeti.TriangleGroup p 2 q ≃*
      polyhedronGroup ℝ (realCosTheta q) (realCosGamma p q) :=
  (MonoidHom.ofInjective (realTriangleToGL_injective hp hq)).trans
    (MulEquiv.subgroupCongr (range_realTriangleToGL hp hq))
/-- Defining formula for `realPolyhedronGroupEquivTriangle hp hq` upon coercion to `GL(3, ℝ)`. -/
theorem realPolyhedronGroupEquivTriangle_def {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (g : TauCeti.TriangleGroup p 2 q) :
    (realPolyhedronGroupEquivTriangle hp hq g : Matrix.GeneralLinearGroup (Fin 3) ℝ) =
      realTriangleToGL hp hq g := by
  simp [realPolyhedronGroupEquivTriangle, MonoidHom.ofInjective_apply]
@[simp, grind =] theorem coe_realPolyhedronGroupEquivTriangle_apply {p q : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (g : TauCeti.TriangleGroup p 2 q) :
    (realPolyhedronGroupEquivTriangle hp hq g : Matrix.GeneralLinearGroup (Fin 3) ℝ) =
      realTriangleToGL hp hq g :=
  realPolyhedronGroupEquivTriangle_def hp hq g

/-- For `p, q ≥ 3`, `rotV ℝ (realCosTheta q) (realCosGamma p q)` has exact order `p` in
`GL(3, ℝ)`. -/
theorem orderOf_real_rotV {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    orderOf (rotV ℝ (realCosTheta q) (realCosGamma p q)) = p := by
  rw [← realTriangleToGL_x hp hq,
    orderOf_injective (realTriangleToGL hp hq) (realTriangleToGL_injective hp hq),
    TauCeti.TriangleGroup.orderOf_x]
  have h2 : (2 : ℕ) ≠ 1 := by decide
  have hq1 : q ≠ 1 := by omega
  simp [h2, hq1]
/-- For every `p, q : ℕ`, `rotE ℝ (realCosGamma p q)` has exact order `2` in `GL(3, ℝ)`. -/
theorem orderOf_real_rotE (p q : ℕ) : orderOf (rotE ℝ (realCosGamma p q)) = 2 := by
  refine orderOf_eq_prime (rotE_sq ℝ (realCosGamma p q)) fun h1 ↦ ?_
  have h00 : (rotE ℝ (realCosGamma p q) : Matrix (Fin 3) (Fin 3) ℝ) 0 0 =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := by rw [h1, Units.val_one]
  norm_num at h00
/-- For `q ≥ 3`, `rotF ℝ (realCosTheta q)` has exact order `q` in `GL(3, ℝ)`. -/
theorem orderOf_real_rotF {q : ℕ} (hq : 3 ≤ q) : orderOf (rotF ℝ (realCosTheta q)) = q := by
  rw [← realTriangleToGL_z (le_refl 3) hq,
    orderOf_injective (realTriangleToGL (le_refl 3) hq)
      (realTriangleToGL_injective (le_refl 3) hq),
    TauCeti.TriangleGroup.orderOf_z]; simp

end RealTriangleRealization

end Papers.arxiv_2304_03345

end
