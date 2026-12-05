module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On difference equations
   with `$B$'-type solitons on three dimensional lattice", arXiv:2303.17726 (v1),
   https://arxiv.org/abs/2303.17726. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.Linarith
import TauCeti.Analysis.SpecialFunctions.Trigonometric.UnitInterval

/-!
# Zero-Curvature Problem and 3D Lattice Equation for Euler Angles

Formalization of Sections 1–2 of Sergey M. Sergeev, *On difference equations with `$B$'-type
solitons on three dimensional lattice* (`arXiv:2303.17726v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `rot12`, `rot13`, `rot23`, `rot12Real`, `rot13Real`, `rot23Real`: elementary rotations in
  `SO(3)` and bridges `rot12Real_eq_rotMatZ`, `rot13Real_eq_rotMatY_neg`, `rot23Real_eq_rotMatX`.
* `euler121323`, `euler231312`, `exists_euler121323_real_eq`, `euler121323_real_unique`,
  `exists_euler231312_real_eq`, `IsEulerFlip`, `exists_isEulerFlip_real`, `eulerRMap`.
* `latShift*`, `SatisfiesEulerCosSq`, `IsEulerRadicalSq`, `SatisfiesEulerLatticeEq`,
  `eulerFlip_implies_latticeEq`: 3D lattice shifts and derivation of the 3D Euler lattice equation.
* `erratum_tau2_theta_counterexample`, `erratum_akpPhase_counterexample`: machine-checked
  counterexamples to literal source typos.

## Source correspondence

* `\label{Euler}` (`main.tex:114-136`): `rot*`, `euler121323`, `exists_euler121323_real_eq`,
  `euler121323_unique_of_cos_ne_zero`, `euler121323_real_unique`.
* `\label{ALP}`, `\label{Rmap}` (`main.tex:140-147`): `euler231312`, `IsEulerFlip`,
  `exists_euler231312_real_eq`, `exists_isEulerFlip_real`, `eulerRMap`,
  `isEulerFlip_unique_of_cos_ne_zero`, `isEulerFlip_eulerRMap`.
* `\label{lvar}`, `\label{tau2}`, `\label{EU}`, `\label{phi}` (`main.tex:160-191`): `latShift*`,
  `SatisfiesEulerCosSq`, `IsEulerRadicalSq`, `SatisfiesEulerLatticeEq`,
  `eulerFlip_implies_latticeEq`.

## Formalization notes

* In Eq. (2.3) (`main.tex:174`), the denominator prints `ϑ₁₂ ϑ₁₃` instead of `ϑ₁₂ ϑ₂₃`
  (`erratum_tau2_theta_counterexample`).
* In Eq. (3.3) (`main.tex:210`), the numerator prints `(y - x')` instead of `(y - y')`
  (`erratum_akpPhase_counterexample`).
-/

public section

namespace Papers.arxiv_2303_17726

open Matrix
open scoped Matrix

/-! ### 1. Elementary rotation matrices (`\label{Euler}`) -/

section ElementaryRotations

/-- Elementary rotation matrix $X_{12}(c, s)$ in the $(1, 2)$-plane. -/
@[expose] def rot12 {R : Type*} [Zero R] [One R] [Neg R] (c s : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => c | 0, 1 => -s | 1, 0 => s | 1, 1 => c | 2, 2 => 1 | _, _ => 0

theorem rot12_def {R : Type*} [Zero R] [One R] [Neg R] (c s : R) :
    rot12 c s = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => c | 0, 1 => -s | 1, 0 => s | 1, 1 => c | 2, 2 => 1 | _, _ => 0 := rfl

@[simp, grind =]
theorem rot12_apply {R : Type*} [Zero R] [One R] [Neg R] (c s : R) (i j : Fin 3) :
    rot12 c s i j = match i, j with
      | 0, 0 => c | 0, 1 => -s | 1, 0 => s | 1, 1 => c | 2, 2 => 1 | _, _ => 0 := rfl

/-- Elementary rotation matrix $X_{13}(c, s)$ in the $(1, 3)$-plane. -/
@[expose] def rot13 {R : Type*} [Zero R] [One R] [Neg R] (c s : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => c | 0, 2 => -s | 1, 1 => 1 | 2, 0 => s | 2, 2 => c | _, _ => 0

theorem rot13_def {R : Type*} [Zero R] [One R] [Neg R] (c s : R) :
    rot13 c s = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => c | 0, 2 => -s | 1, 1 => 1 | 2, 0 => s | 2, 2 => c | _, _ => 0 := rfl

@[simp, grind =]
theorem rot13_apply {R : Type*} [Zero R] [One R] [Neg R] (c s : R) (i j : Fin 3) :
    rot13 c s i j = match i, j with
      | 0, 0 => c | 0, 2 => -s | 1, 1 => 1 | 2, 0 => s | 2, 2 => c | _, _ => 0 := rfl

/-- Elementary rotation matrix $X_{23}(c, s)$ in the $(2, 3)$-plane. -/
@[expose] def rot23 {R : Type*} [Zero R] [One R] [Neg R] (c s : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => c | 1, 2 => -s | 2, 1 => s | 2, 2 => c | _, _ => 0

theorem rot23_def {R : Type*} [Zero R] [One R] [Neg R] (c s : R) :
    rot23 c s = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 1, 1 => c | 1, 2 => -s | 2, 1 => s | 2, 2 => c | _, _ => 0 := rfl

@[simp, grind =]
theorem rot23_apply {R : Type*} [Zero R] [One R] [Neg R] (c s : R) (i j : Fin 3) :
    rot23 c s i j = match i, j with
      | 0, 0 => 1 | 1, 1 => c | 1, 2 => -s | 2, 1 => s | 2, 2 => c | _, _ => 0 := rfl

theorem rot12_mul_transpose {R : Type*} [CommRing R] {c s : R} (h : c ^ 2 + s ^ 2 = 1) :
    rot12 c s * (rot12 c s)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, rot12_apply,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.succ_ne_self, Nat.reduceEqDiff, ite_true, ite_false] <;>
    first | ring1 | linear_combination h
theorem det_rot12 {R : Type*} [CommRing R] {c s : R} (h : c ^ 2 + s ^ 2 = 1) :
    (rot12 c s).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [rot12_apply, Fin.isValue]; linear_combination h
/-- `rot12 c s` lies in `SO(3)` over `R` whenever `c ^ 2 + s ^ 2 = 1`. -/
theorem rot12_mem_specialOrthogonalGroup {R : Type*} [CommRing R] {c s : R}
    (h : c ^ 2 + s ^ 2 = 1) : rot12 c s ∈ Matrix.specialOrthogonalGroup (Fin 3) R :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (rot12_mul_transpose h), det_rot12 h⟩
theorem rot13_mul_transpose {R : Type*} [CommRing R] {c s : R} (h : c ^ 2 + s ^ 2 = 1) :
    rot13 c s * (rot13 c s)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, rot13_apply,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.succ_ne_self, Nat.reduceEqDiff, ite_true, ite_false] <;>
    first | ring1 | linear_combination h
theorem det_rot13 {R : Type*} [CommRing R] {c s : R} (h : c ^ 2 + s ^ 2 = 1) :
    (rot13 c s).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [rot13_apply, Fin.isValue]; linear_combination h
/-- `rot13 c s` lies in `SO(3)` over `R` whenever `c ^ 2 + s ^ 2 = 1`. -/
theorem rot13_mem_specialOrthogonalGroup {R : Type*} [CommRing R] {c s : R}
    (h : c ^ 2 + s ^ 2 = 1) : rot13 c s ∈ Matrix.specialOrthogonalGroup (Fin 3) R :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (rot13_mul_transpose h), det_rot13 h⟩
theorem rot23_mul_transpose {R : Type*} [CommRing R] {c s : R} (h : c ^ 2 + s ^ 2 = 1) :
    rot23 c s * (rot23 c s)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, rot23_apply,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.succ_ne_self, Nat.reduceEqDiff, ite_true, ite_false] <;>
    first | ring1 | linear_combination h
theorem det_rot23 {R : Type*} [CommRing R] {c s : R} (h : c ^ 2 + s ^ 2 = 1) :
    (rot23 c s).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [rot23_apply, Fin.isValue]; linear_combination h
/-- `rot23 c s` lies in `SO(3)` over `R` whenever `c ^ 2 + s ^ 2 = 1`. -/
theorem rot23_mem_specialOrthogonalGroup {R : Type*} [CommRing R] {c s : R}
    (h : c ^ 2 + s ^ 2 = 1) : rot23 c s ∈ Matrix.specialOrthogonalGroup (Fin 3) R :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (rot23_mul_transpose h), det_rot23 h⟩

/-- Real elementary rotation $X_{12}(\varphi) = \mathrm{rot12}(\cos\varphi, \sin\varphi)$. -/
@[expose] noncomputable def rot12Real (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rot12 (Real.cos φ) (Real.sin φ)
theorem rot12Real_def (φ : ℝ) : rot12Real φ = rot12 (Real.cos φ) (Real.sin φ) := rfl
@[simp, grind =] theorem rot12Real_apply (φ : ℝ) (i j : Fin 3) :
    rot12Real φ i j = rot12 (Real.cos φ) (Real.sin φ) i j := rfl
/-- Real elementary rotation $X_{13}(\theta) = \mathrm{rot13}(\cos\theta, \sin\theta)$. -/
@[expose] noncomputable def rot13Real (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rot13 (Real.cos θ) (Real.sin θ)
theorem rot13Real_def (θ : ℝ) : rot13Real θ = rot13 (Real.cos θ) (Real.sin θ) := rfl
@[simp, grind =] theorem rot13Real_apply (θ : ℝ) (i j : Fin 3) :
    rot13Real θ i j = rot13 (Real.cos θ) (Real.sin θ) i j := rfl
/-- Real elementary rotation $X_{23}(\psi) = \mathrm{rot23}(\cos\psi, \sin\psi)$. -/
@[expose] noncomputable def rot23Real (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rot23 (Real.cos ψ) (Real.sin ψ)
theorem rot23Real_def (ψ : ℝ) : rot23Real ψ = rot23 (Real.cos ψ) (Real.sin ψ) := rfl
@[simp, grind =] theorem rot23Real_apply (ψ : ℝ) (i j : Fin 3) :
    rot23Real ψ i j = rot23 (Real.cos ψ) (Real.sin ψ) i j := rfl

/-- Complex elementary rotation $X_{12}(\varphi) = \mathrm{rot12}(\cos\varphi, \sin\varphi)$. -/
@[expose] noncomputable def rot12Complex (φ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  rot12 (Complex.cos φ) (Complex.sin φ)
theorem rot12Complex_def (φ : ℂ) : rot12Complex φ = rot12 (Complex.cos φ) (Complex.sin φ) := rfl
@[simp, grind =] theorem rot12Complex_apply (φ : ℂ) (i j : Fin 3) :
    rot12Complex φ i j = rot12 (Complex.cos φ) (Complex.sin φ) i j := rfl

/-- Complex elementary rotation $X_{13}(\theta) = \mathrm{rot13}(\cos\theta, \sin\theta)$. -/
@[expose] noncomputable def rot13Complex (θ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  rot13 (Complex.cos θ) (Complex.sin θ)
theorem rot13Complex_def (θ : ℂ) : rot13Complex θ = rot13 (Complex.cos θ) (Complex.sin θ) := rfl
@[simp, grind =] theorem rot13Complex_apply (θ : ℂ) (i j : Fin 3) :
    rot13Complex θ i j = rot13 (Complex.cos θ) (Complex.sin θ) i j := rfl

/-- Complex elementary rotation $X_{23}(\psi) = \mathrm{rot23}(\cos\psi, \sin\psi)$. -/
@[expose] noncomputable def rot23Complex (ψ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  rot23 (Complex.cos ψ) (Complex.sin ψ)
theorem rot23Complex_def (ψ : ℂ) : rot23Complex ψ = rot23 (Complex.cos ψ) (Complex.sin ψ) := rfl
@[simp, grind =] theorem rot23Complex_apply (ψ : ℂ) (i j : Fin 3) :
    rot23Complex ψ i j = rot23 (Complex.cos ψ) (Complex.sin ψ) i j := rfl

/-- Bridge between `rot12Real` and `Dynamics.rotMatZ`. -/
theorem rot12Real_eq_rotMatZ (φ : ℝ) : rot12Real φ = Dynamics.rotMatZ φ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Bridge between `rot13Real` and `Dynamics.rotMatY (-θ)`. -/
theorem rot13Real_eq_rotMatY_neg (θ : ℝ) : rot13Real θ = Dynamics.rotMatY (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Bridge between `rot23Real` and `Dynamics.rotMatX`. -/
theorem rot23Real_eq_rotMatX (ψ : ℝ) : rot23Real ψ = Dynamics.rotMatX ψ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem rot12Real_mem_specialOrthogonalGroup (φ : ℝ) :
    rot12Real φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rot12_mem_specialOrthogonalGroup (Real.cos_sq_add_sin_sq φ)
theorem rot13Real_mem_specialOrthogonalGroup (θ : ℝ) :
    rot13Real θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rot13_mem_specialOrthogonalGroup (Real.cos_sq_add_sin_sq θ)
theorem rot23Real_mem_specialOrthogonalGroup (ψ : ℝ) :
    rot23Real ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rot23_mem_specialOrthogonalGroup (Real.cos_sq_add_sin_sq ψ)
theorem rot12Complex_mem_specialOrthogonalGroup (φ : ℂ) :
    rot12Complex φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℂ :=
  rot12_mem_specialOrthogonalGroup (Complex.cos_sq_add_sin_sq φ)
theorem rot13Complex_mem_specialOrthogonalGroup (θ : ℂ) :
    rot13Complex θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℂ :=
  rot13_mem_specialOrthogonalGroup (Complex.cos_sq_add_sin_sq θ)
theorem rot23Complex_mem_specialOrthogonalGroup (ψ : ℂ) :
    rot23Complex ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℂ :=
  rot23_mem_specialOrthogonalGroup (Complex.cos_sq_add_sin_sq ψ)

end ElementaryRotations

/-! ### 2. Opposite-order Euler decomposition & `R`-map (`\label{ALP}`, `\label{Rmap}`) -/

section EulerFlip

/-- Forward Euler product $X_{12}(\varphi) X_{13}(\theta) X_{23}(\psi)$ (`\label{Euler}`). -/
@[expose] def euler121323 {R : Type*} [CommRing R] (cφ sφ cθ sθ cψ sψ : R) :
    Matrix (Fin 3) (Fin 3) R :=
  rot12 cφ sφ * rot13 cθ sθ * rot23 cψ sψ
theorem euler121323_def {R : Type*} [CommRing R] (cφ sφ cθ sθ cψ sψ : R) :
    euler121323 cφ sφ cθ sθ cψ sψ = rot12 cφ sφ * rot13 cθ sθ * rot23 cψ sψ := rfl

/-- Opposite-order Euler product $X_{23}(\psi') X_{13}(\theta') X_{12}(\phi')$ (`\label{ALP}`). -/
@[expose] def euler231312 {R : Type*} [CommRing R] (cψ' sψ' cθ' sθ' cφ' sφ' : R) :
    Matrix (Fin 3) (Fin 3) R :=
  rot23 cψ' sψ' * rot13 cθ' sθ' * rot12 cφ' sφ'
theorem euler231312_def {R : Type*} [CommRing R] (cψ' sψ' cθ' sθ' cφ' sφ' : R) :
    euler231312 cψ' sψ' cθ' sθ' cφ' sφ' = rot23 cψ' sψ' * rot13 cθ' sθ' * rot12 cφ' sφ' := rfl

theorem euler121323_mem_specialOrthogonalGroup {R : Type*} [CommRing R]
    {cφ sφ cθ sθ cψ sψ : R}
    (hφ : cφ ^ 2 + sφ ^ 2 = 1) (hθ : cθ ^ 2 + sθ ^ 2 = 1) (hψ : cψ ^ 2 + sψ ^ 2 = 1) :
    euler121323 cφ sφ cθ sθ cψ sψ ∈ Matrix.specialOrthogonalGroup (Fin 3) R :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (rot12_mem_specialOrthogonalGroup hφ)
    (rot13_mem_specialOrthogonalGroup hθ)) (rot23_mem_specialOrthogonalGroup hψ)

theorem euler231312_mem_specialOrthogonalGroup {R : Type*} [CommRing R]
    {cψ' sψ' cθ' sθ' cφ' sφ' : R} (hψ' : cψ' ^ 2 + sψ' ^ 2 = 1)
    (hθ' : cθ' ^ 2 + sθ' ^ 2 = 1) (hφ' : cφ' ^ 2 + sφ' ^ 2 = 1) :
    euler231312 cψ' sψ' cθ' sθ' cφ' sφ' ∈ Matrix.specialOrthogonalGroup (Fin 3) R :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (rot23_mem_specialOrthogonalGroup hψ')
    (rot13_mem_specialOrthogonalGroup hθ')) (rot12_mem_specialOrthogonalGroup hφ')

/-- Entrywise characterization of `euler121323 cφ sφ cθ sθ cψ sψ =
euler231312 cψ' sψ' cθ' sθ' cφ' sφ'`. -/
theorem euler121323_eq_euler231312_iff {R : Type*} [CommRing R]
    (cφ sφ cθ sθ cψ sψ cψ' sψ' cθ' sθ' cφ' sφ' : R) :
    euler121323 cφ sφ cθ sθ cψ sψ = euler231312 cψ' sψ' cθ' sθ' cφ' sφ' ↔
      cφ * cθ = cθ' * cφ' ∧ -sφ * cψ - cφ * sθ * sψ = -cθ' * sφ' ∧
      sφ * sψ - cφ * sθ * cψ = -sθ' ∧ sφ * cθ = cψ' * sφ' - sψ' * sθ' * cφ' ∧
      cφ * cψ - sφ * sθ * sψ = cψ' * cφ' + sψ' * sθ' * sφ' ∧
      -cφ * sψ - sφ * sθ * cψ = -sψ' * cθ' ∧ sθ = sψ' * sφ' + cψ' * sθ' * cφ' ∧
      cθ * sψ = sψ' * cφ' - cψ' * sθ' * sφ' ∧ cθ * cψ = cψ' * cθ' := by
  rw [euler121323_def, euler231312_def]; constructor
  · intro h
    have entry : ∀ i j : Fin 3, (rot12 cφ sφ * rot13 cθ sθ * rot23 cψ sψ) i j =
        (rot23 cψ' sψ' * rot13 cθ' sθ' * rot12 cφ' sφ') i j := fun i j ↦ congrFun₂ h i j
    have e00 := entry 0 0; have e01 := entry 0 1; have e02 := entry 0 2
    have e10 := entry 1 0; have e11 := entry 1 1; have e12 := entry 1 2
    have e20 := entry 2 0; have e21 := entry 2 1; have e22 := entry 2 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, rot12_apply, rot13_apply, rot23_apply,
      Fin.isValue] at e00 e01 e02 e10 e11 e12 e20 e21 e22
    refine ⟨by linear_combination e00, by linear_combination e01, by linear_combination e02,
      by linear_combination e10, by linear_combination e11, by linear_combination e12,
      by linear_combination e20, by linear_combination e21, by linear_combination e22⟩
  · rintro ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, rot12_apply, rot13_apply, rot23_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · linear_combination h00
    · linear_combination h01
    · linear_combination h02
    · linear_combination h10
    · linear_combination h11
    · linear_combination h12
    · linear_combination h20
    · linear_combination h21
    · linear_combination h22

/-- Opposite-order Euler decomposition relation (`\label{ALP}`) with unit-circle constraints. -/
@[expose] def IsEulerFlip {R : Type*} [CommRing R]
    (cφ sφ cθ sθ cψ sψ cφ' sφ' cθ' sθ' cψ' sψ' : R) : Prop :=
  cφ ^ 2 + sφ ^ 2 = 1 ∧ cθ ^ 2 + sθ ^ 2 = 1 ∧ cψ ^ 2 + sψ ^ 2 = 1 ∧
  cφ' ^ 2 + sφ' ^ 2 = 1 ∧ cθ' ^ 2 + sθ' ^ 2 = 1 ∧ cψ' ^ 2 + sψ' ^ 2 = 1 ∧
  euler121323 cφ sφ cθ sθ cψ sψ = euler231312 cψ' sψ' cθ' sθ' cφ' sφ'
@[simp] theorem isEulerFlip_iff {R : Type*} [CommRing R]
    (cφ sφ cθ sθ cψ sψ cφ' sφ' cθ' sθ' cψ' sψ' : R) :
    IsEulerFlip cφ sφ cθ sθ cψ sψ cφ' sφ' cθ' sθ' cψ' sψ' ↔
      cφ ^ 2 + sφ ^ 2 = 1 ∧ cθ ^ 2 + sθ ^ 2 = 1 ∧ cψ ^ 2 + sψ ^ 2 = 1 ∧
      cφ' ^ 2 + sφ' ^ 2 = 1 ∧ cθ' ^ 2 + sθ' ^ 2 = 1 ∧ cψ' ^ 2 + sψ' ^ 2 = 1 ∧
      euler121323 cφ sφ cθ sθ cψ sψ = euler231312 cψ' sψ' cθ' sθ' cφ' sφ' := Iff.rfl

/-- Rational `R`-map (`\label{Rmap}`) expressing `(cφ', sφ', cθ', sθ', cψ', sψ')` in terms of
`(cφ, sφ, cθ, sθ, cψ, sψ)` and `cθ'`. -/
@[expose] def eulerRMap {K : Type*} [Field K]
    (cφ sφ cθ sθ cψ sψ cθ' : K) : K × K × K × K × K × K :=
  ((cφ * cθ) / cθ', (sφ * cψ + cφ * sθ * sψ) / cθ', cθ',
   cφ * sθ * cψ - sφ * sψ, (cθ * cψ) / cθ', (cφ * sψ + sφ * sθ * cψ) / cθ')
theorem eulerRMap_def {K : Type*} [Field K] (cφ sφ cθ sθ cψ sψ cθ' : K) :
    eulerRMap cφ sφ cθ sθ cψ sψ cθ' =
      ((cφ * cθ) / cθ', (sφ * cψ + cφ * sθ * sψ) / cθ', cθ',
       cφ * sθ * cψ - sφ * sψ, (cθ * cψ) / cθ', (cφ * sψ + sφ * sθ * cψ) / cθ') := rfl

/-- Uniqueness of the primed trigonometric tuple in `IsEulerFlip` whenever `cθ' ≠ 0`. -/
theorem isEulerFlip_unique_of_cos_ne_zero {K : Type*} [Field K]
    {cφ sφ cθ sθ cψ sψ cφ' sφ' cθ' sθ' cψ' sψ' : K}
    (hflip : IsEulerFlip cφ sφ cθ sθ cψ sψ cφ' sφ' cθ' sθ' cψ' sψ') (hcθ' : cθ' ≠ 0) :
    (cφ', sφ', cθ', sθ', cψ', sψ') = eulerRMap cφ sφ cθ sθ cψ sψ cθ' := by
  obtain ⟨_, _, _, _, _, _, heq⟩ := (isEulerFlip_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hflip
  obtain ⟨h00, h01, h02, _, _, h12, _, _, h22⟩ :=
    (euler121323_eq_euler231312_iff _ _ _ _ _ _ _ _ _ _ _ _).mp heq
  rw [eulerRMap_def]; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · rw [eq_div_iff hcθ', mul_comm cφ' cθ', ← h00]
  · rw [eq_div_iff hcθ', mul_comm sφ' cθ']; linear_combination h01
  · linear_combination h02
  · rw [eq_div_iff hcθ', ← h22]
  · rw [eq_div_iff hcθ']; linear_combination h12

/-- Conversely, `eulerRMap` yields a valid `IsEulerFlip` whenever `cθ' ≠ 0` and
`cθ' ^ 2 + (cφ * sθ * cψ - sφ * sψ) ^ 2 = 1`. -/
theorem isEulerFlip_eulerRMap {K : Type*} [Field K] {cφ sφ cθ sθ cψ sψ cθ' : K}
    (hφ : cφ ^ 2 + sφ ^ 2 = 1) (hθ : cθ ^ 2 + sθ ^ 2 = 1) (hψ : cψ ^ 2 + sψ ^ 2 = 1)
    (hcθ' : cθ' ≠ 0) (huθ' : cθ' ^ 2 + (cφ * sθ * cψ - sφ * sψ) ^ 2 = 1) :
    let t := eulerRMap cφ sφ cθ sθ cψ sψ cθ'
    IsEulerFlip cφ sφ cθ sθ cψ sψ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
  dsimp only [eulerRMap]; rw [isEulerFlip_iff]
  have hid1 : (cφ * cθ) ^ 2 + (sφ * cψ + cφ * sθ * sψ) ^ 2 = cθ' ^ 2 := by
    linear_combination (sφ ^ 2 + cφ ^ 2 * sθ ^ 2) * hψ + cφ ^ 2 * hθ + hφ - huθ'
  have hid2 : (cθ * cψ) ^ 2 + (cφ * sψ + sφ * sθ * cψ) ^ 2 = cθ' ^ 2 := by
    linear_combination (sψ ^ 2 + sθ ^ 2 * cψ ^ 2) * hφ + cψ ^ 2 * hθ + hψ - huθ'
  refine ⟨hφ, hθ, hψ, ?_, huθ', ?_, ?_⟩
  · field_simp [hcθ']; linear_combination hid1
  · field_simp [hcθ']; linear_combination hid2
  · rw [euler121323_eq_euler231312_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hcθ']
    · field_simp [hcθ']; ring
    · ring
    · field_simp [hcθ']; linear_combination sφ * cθ * huθ' - sφ * cθ * hψ -
        sφ * cθ * sψ ^ 2 * hφ + cθ * cφ * sθ * cψ * sψ * hφ
    · field_simp [hcθ']; linear_combination (cφ * cψ - sφ * sθ * sψ) * huθ' - cφ * cψ * hθ -
        cφ * cψ * sθ ^ 2 * hψ + sφ * sθ * sψ * hψ + (sφ * sθ * sψ ^ 3 -
          cφ * cψ * sθ ^ 2 * sψ ^ 2 - cφ * cψ * sθ ^ 2 * cψ ^ 2 + sφ * sθ * sψ * cψ ^ 2) * hφ
    · field_simp [hcθ']; ring
    · field_simp [hcθ']; linear_combination sθ * huθ' - sθ * (cψ ^ 2 + sψ ^ 2) * hφ -
        sθ * hψ - cφ * cψ * (cφ * sθ * cψ - sφ * sψ) * hθ
    · field_simp [hcθ']; linear_combination cθ * sψ * huθ' - cθ * sψ * hφ +
        cθ * (sφ * cφ * sθ * cψ - sψ * sφ ^ 2) * hψ
    · field_simp [hcθ']

private lemma exists_scaled_cos_sin {a b r : ℝ} (hr : 0 < r) (hab : a ^ 2 + b ^ 2 = r ^ 2) :
    ∃ α : ℝ, r * Real.cos α = a ∧ r * Real.sin α = b := by
  have h1 : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by field_simp [hr.ne']; exact hab
  obtain ⟨t, hcos, hsin⟩ := TauCeti.exists_cos_sin_two_pi_mul_eq h1
  exact ⟨2 * Real.pi * t, by rw [hcos, mul_div_cancel₀ _ hr.ne'],
    by rw [hsin, mul_div_cancel₀ _ hr.ne']⟩

private lemma transpose_mem_so {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Aᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ((Matrix.mem_orthogonalGroup_iff' _ _).mp hA.1),
     by rw [Matrix.det_transpose]; exact (Matrix.mem_specialOrthogonalGroup_iff.mp hA).2⟩

private lemma so3_eq_one_of_col0_col1 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hc0 : ∀ i : Fin 3, M i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0)
    (hc1 : ∀ i : Fin 3, M i 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 1) : M = 1 := by
  have h00 : M 0 0 = 1 := by simpa only [Matrix.one_apply_eq] using hc0 0
  have h10 : M 1 0 = 0 := by
    simpa only [Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0)] using hc0 1
  have h20 : M 2 0 = 0 := by
    simpa only [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0)] using hc0 2
  have h01 : M 0 1 = 0 := by
    simpa only [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] using hc1 0
  have h11 : M 1 1 = 1 := by simpa only [Matrix.one_apply_eq] using hc1 1
  have h21 : M 2 1 = 0 := by
    simpa only [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1)] using hc1 2
  have hMr0 := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).mp hM.1) 0 0
  have hMr1 := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).mp hM.1) 1 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
    h00, h01, h10, h11, mul_one, mul_zero, add_zero, zero_add] at hMr0 hMr1
  have h02 : M 0 2 = 0 := mul_self_eq_zero.mp (by linarith only [hMr0])
  have h12 : M 1 2 = 0 := mul_self_eq_zero.mp (by linarith only [hMr1])
  have hMdet := (Matrix.mem_specialOrthogonalGroup_iff.mp hM).2
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21] at hMdet
  have h22 : M 2 2 = 1 := by linarith only [hMdet]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, one_ne_zero,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, ite_true, ite_false]
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

private lemma so3_eq_one_of_col0_row2 {R E M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hc0 : ∀ i : Fin 3, M i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0)
    (hRM : R * M = E) (hr21 : E 2 1 = R 2 1) (hr22 : E 2 2 = R 2 2)
    (hr2nz : R 2 1 ^ 2 + R 2 2 ^ 2 ≠ 0) : M = 1 := by
  have h00 : M 0 0 = 1 := by simpa only [Matrix.one_apply_eq] using hc0 0
  have h10 : M 1 0 = 0 := by
    simpa only [Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0)] using hc0 1
  have h20 : M 2 0 = 0 := by
    simpa only [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0)] using hc0 2
  have hMr0 := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).mp hM.1) 0 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
    h00, mul_one] at hMr0
  have h012 : M 0 1 * M 0 1 + M 0 2 * M 0 2 = 0 := by linarith only [hMr0]
  have h01 : M 0 1 = 0 := mul_self_eq_zero.mp
    ((add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp h012).1
  have h02 : M 0 2 = 0 := mul_self_eq_zero.mp
    ((add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp h012).2
  have hMr1 := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).mp hM.1) 1 1
  have hMr2 := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).mp hM.1) 2 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
    h10, h20, mul_zero, zero_add] at hMr1 hMr2
  have hMdet := (Matrix.mem_specialOrthogonalGroup_iff.mp hM).2
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h20] at hMdet
  have hsq22 : (M 1 1 - M 2 2) ^ 2 + (M 1 2 + M 2 1) ^ 2 = 0 := by
    linear_combination hMr1 + hMr2 - 2 * hMdet
  have h11_22 : M 1 1 = M 2 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq22).1)
  have h12_21 : M 1 2 = -M 2 1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq22).2)
  have hRM21 := congrFun₂ hRM 2 1
  have hRM22 := congrFun₂ hRM 2 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, h01, h02, mul_zero, zero_add,
    hr21, hr22, h11_22, h12_21] at hRM21 hRM22
  have hlin1 : R 2 1 * (M 2 2 - 1) + R 2 2 * M 2 1 = 0 := by linear_combination hRM21
  have hlin2 : R 2 1 * M 2 1 - R 2 2 * (M 2 2 - 1) = 0 := by linear_combination -hRM22
  have hsq : (R 2 1 ^ 2 + R 2 2 ^ 2) * ((M 2 2 - 1) ^ 2 + M 2 1 ^ 2) = 0 := by
    calc (R 2 1 ^ 2 + R 2 2 ^ 2) * ((M 2 2 - 1) ^ 2 + M 2 1 ^ 2)
        = (R 2 1 * (M 2 2 - 1) + R 2 2 * M 2 1) ^ 2 +
            (R 2 1 * M 2 1 - R 2 2 * (M 2 2 - 1)) ^ 2 := by ring
      _ = 0 := by rw [hlin1, hlin2]; ring
  have hzero := (mul_eq_zero.mp hsq).resolve_left hr2nz
  have h22 : M 2 2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hzero).1)
  have h21 : M 2 1 = 0 := sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hzero).2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, one_ne_zero,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, ite_true, ite_false]
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11_22.trans h22
  · rw [h12_21, h21, neg_zero]
  · exact h20
  · exact h21
  · exact h22

/-- **Global surjectivity of the `X₁₂(φ) X₁₃(θ) X₂₃(ψ)` Euler decomposition (`\label{Euler}`)**:
every `R ∈ SO(3)` admits real Euler angles `(φ, θ, ψ)` with `0 ≤ cos θ` and
`rot12Real φ * rot13Real θ * rot23Real ψ = R`. -/
theorem exists_euler121323_real_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ φ θ ψ : ℝ, 0 ≤ Real.cos θ ∧ rot12Real φ * rot13Real θ * rot23Real ψ = R := by
  have hrow2 : R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 := by
    have h := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).mp hR.1) 2 2
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, sq] using h
  have hcol0 : R 0 0 ^ 2 + R 1 0 ^ 2 + R 2 0 ^ 2 = 1 := by
    have h := congrFun₂ ((Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1) 0 0
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, sq] using h
  have hcol1 : R 0 1 ^ 2 + R 1 1 ^ 2 + R 2 1 ^ 2 = 1 := by
    have h := congrFun₂ ((Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1) 1 1
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, sq] using h
  let r : ℝ := √(1 - R 2 0 ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 1 - R 2 0 ^ 2 :=
    Real.sq_sqrt (by nlinarith only [hrow2, sq_nonneg (R 2 1), sq_nonneg (R 2 2)])
  obtain ⟨tθ, hcθ, hsθ⟩ := TauCeti.exists_cos_sin_two_pi_mul_eq (show r ^ 2 + R 2 0 ^ 2 = 1 by
    linarith only [hrsq])
  have hE_so : ∀ φ θ ψ : ℝ,
      rot12Real φ * rot13Real θ * rot23Real ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    fun φ θ ψ ↦ euler121323_mem_specialOrthogonalGroup (Real.cos_sq_add_sin_sq φ)
      (Real.cos_sq_add_sin_sq θ) (Real.cos_sq_add_sin_sq ψ)
  have hM_mul : ∀ {E : Matrix (Fin 3) (Fin 3) ℝ}, Rᵀ * E = 1 → E = R := fun {E} hM ↦ by
    calc E = (R * Rᵀ) * E := by
          rw [(Matrix.mem_orthogonalGroup_iff _ _).mp hR.1, Matrix.one_mul]
      _ = R * (Rᵀ * E) := Matrix.mul_assoc _ _ _
      _ = R := by rw [hM, Matrix.mul_one]
  by_cases hrz : r = 0
  · have hR20 : R 2 0 ^ 2 = 1 := by linear_combination hrsq - r * hrz
    have h21 : R 2 1 = 0 := sq_eq_zero_iff.mp (by
      nlinarith only [hrow2, hR20, sq_nonneg (R 2 2)])
    have h22 : R 2 2 = 0 := sq_eq_zero_iff.mp (by
      nlinarith only [hrow2, hR20, sq_nonneg (R 2 1)])
    have h00 : R 0 0 = 0 := sq_eq_zero_iff.mp (by
      nlinarith only [hcol0, hR20, sq_nonneg (R 1 0)])
    have h10 : R 1 0 = 0 := sq_eq_zero_iff.mp (by
      nlinarith only [hcol0, hR20, sq_nonneg (R 0 0)])
    obtain ⟨tφ, hcφ, hsφ⟩ := TauCeti.exists_cos_sin_two_pi_mul_eq (show
      R 1 1 ^ 2 + (-R 0 1) ^ 2 = 1 by linear_combination hcol1 - R 2 1 * h21)
    refine ⟨2 * Real.pi * tφ, 2 * Real.pi * tθ, 0, by rw [hcθ]; exact hr0, ?_⟩
    have hE0 : ∀ i : Fin 3, (rot12Real (2 * Real.pi * tφ) * rot13Real (2 * Real.pi * tθ) *
        rot23Real 0) i 0 = R i 0 := fun i ↦ by
      fin_cases i <;>
        simp only [rot12Real_apply, rot13Real_apply, rot23Real_apply, Matrix.mul_apply,
          Fin.sum_univ_three, rot12_apply, rot13_apply, rot23_apply, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue]
      · linear_combination Real.cos (2 * Real.pi * ↑tφ) * hcθ +
          Real.cos (2 * Real.pi * ↑tφ) * hrz - h00
      · linear_combination Real.sin (2 * Real.pi * ↑tφ) * hcθ +
          Real.sin (2 * Real.pi * ↑tφ) * hrz - h10
      · linear_combination hsθ
    have hE1 : ∀ i : Fin 3, (rot12Real (2 * Real.pi * tφ) * rot13Real (2 * Real.pi * tθ) *
        rot23Real 0) i 1 = R i 1 := fun i ↦ by
      fin_cases i <;>
        simp only [rot12Real_apply, rot13Real_apply, rot23Real_apply, Matrix.mul_apply,
          Fin.sum_univ_three, rot12_apply, rot13_apply, rot23_apply, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, Real.cos_zero, Real.sin_zero]
      · linear_combination -hsφ
      · linear_combination hcφ
      · linear_combination -h21
    have hMc0 : ∀ i : Fin 3, (Rᵀ * (rot12Real (2 * Real.pi * tφ) *
        rot13Real (2 * Real.pi * tθ) * rot23Real 0)) i 0 =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := fun i ↦ by
      have hRtR := congrFun₂ ((Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1) i 0
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, hE0] using hRtR
    have hMc1 : ∀ i : Fin 3, (Rᵀ * (rot12Real (2 * Real.pi * tφ) *
        rot13Real (2 * Real.pi * tθ) * rot23Real 0)) i 1 =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i 1 := fun i ↦ by
      have hRtR := congrFun₂ ((Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1) i 1
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, hE1] using hRtR
    exact hM_mul (so3_eq_one_of_col0_col1 (Submonoid.mul_mem _ (transpose_mem_so hR)
      (hE_so _ _ _)) hMc0 hMc1)
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    obtain ⟨φ, hcφ, hsφ⟩ := exists_scaled_cos_sin hrpos
      (show R 0 0 ^ 2 + R 1 0 ^ 2 = r ^ 2 by linear_combination hcol0 - hrsq)
    obtain ⟨ψ, hcψ, hsψ⟩ := exists_scaled_cos_sin hrpos
      (show R 2 2 ^ 2 + R 2 1 ^ 2 = r ^ 2 by linear_combination hrow2 - hrsq)
    refine ⟨φ, 2 * Real.pi * tθ, ψ, by rw [hcθ]; exact hr0, ?_⟩
    have hE0 : ∀ i : Fin 3,
        (rot12Real φ * rot13Real (2 * Real.pi * tθ) * rot23Real ψ) i 0 = R i 0 := fun i ↦ by
      fin_cases i <;>
        simp only [rot12Real_apply, rot13Real_apply, rot23Real_apply, Matrix.mul_apply,
          Fin.sum_univ_three, rot12_apply, rot13_apply, rot23_apply, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue]
      · linear_combination Real.cos φ * hcθ + hcφ
      · linear_combination Real.sin φ * hcθ + hsφ
      · linear_combination hsθ
    have hE21 : (rot12Real φ * rot13Real (2 * Real.pi * tθ) * rot23Real ψ) 2 1 = R 2 1 := by
      simp only [rot12Real_apply, rot13Real_apply, rot23Real_apply, Matrix.mul_apply,
        Fin.sum_univ_three, rot12_apply, rot13_apply, rot23_apply, Fin.isValue]
      linear_combination Real.sin ψ * hcθ + hsψ
    have hE22 : (rot12Real φ * rot13Real (2 * Real.pi * tθ) * rot23Real ψ) 2 2 = R 2 2 := by
      simp only [rot12Real_apply, rot13Real_apply, rot23Real_apply, Matrix.mul_apply,
        Fin.sum_univ_three, rot12_apply, rot13_apply, rot23_apply, Fin.isValue]
      linear_combination Real.cos ψ * hcθ + hcψ
    have hMc0 : ∀ i : Fin 3,
        (Rᵀ * (rot12Real φ * rot13Real (2 * Real.pi * tθ) * rot23Real ψ)) i 0 =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := fun i ↦ by
      have hRtR := congrFun₂ ((Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1) i 0
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, hE0] using hRtR
    have hRM : R * (Rᵀ * (rot12Real φ * rot13Real (2 * Real.pi * tθ) * rot23Real ψ)) =
        rot12Real φ * rot13Real (2 * Real.pi * tθ) * rot23Real ψ := by
      rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff _ _).mp hR.1, Matrix.one_mul]
    have hr2nz : R 2 1 ^ 2 + R 2 2 ^ 2 ≠ 0 := by
      have : R 2 1 ^ 2 + R 2 2 ^ 2 = r ^ 2 := by linear_combination hrow2 - hrsq
      rw [this]; exact pow_ne_zero 2 hrpos.ne'
    exact hM_mul (so3_eq_one_of_col0_row2 (Submonoid.mul_mem _ (transpose_mem_so hR)
      (hE_so _ _ _)) hMc0 hRM hE21 hE22 hr2nz)

/-- Algebraic uniqueness of the Euler tuple `(cφ, sφ, sθ, cψ, sψ)` given `(g, cθ)` with
`cθ ≠ 0` (`\label{Euler}`). -/
theorem euler121323_unique_of_cos_ne_zero {K : Type*} [Field K]
    {cφ sφ cθ sθ cψ sψ : K} {g : Matrix (Fin 3) (Fin 3) K}
    (heq : euler121323 cφ sφ cθ sθ cψ sψ = g) (hcθ : cθ ≠ 0) :
    sθ = g 2 0 ∧ cφ = g 0 0 / cθ ∧ sφ = g 1 0 / cθ ∧ cψ = g 2 2 / cθ ∧ sψ = g 2 1 / cθ := by
  have entry : ∀ i j : Fin 3, (rot12 cφ sφ * rot13 cθ sθ * rot23 cψ sψ) i j = g i j :=
    fun i j ↦ congrFun₂ heq i j
  have e00 := entry 0 0; have e10 := entry 1 0; have e20 := entry 2 0
  have e21 := entry 2 1; have e22 := entry 2 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, rot12_apply, rot13_apply, rot23_apply,
    Fin.isValue] at e00 e10 e20 e21 e22
  refine ⟨by linear_combination e20, (eq_div_iff hcθ).mpr (by linear_combination e00),
    (eq_div_iff hcθ).mpr (by linear_combination e10),
    (eq_div_iff hcθ).mpr (by linear_combination e22),
    (eq_div_iff hcθ).mpr (by linear_combination e21)⟩

/-- Uniqueness of real Euler parameters on the open locus `0 < cθ` (`\label{Euler}`). -/
theorem euler121323_real_unique {cφ₁ sφ₁ cθ₁ sθ₁ cψ₁ sψ₁ cφ₂ sφ₂ cθ₂ sθ₂ cψ₂ sψ₂ : ℝ}
    {g : Matrix (Fin 3) (Fin 3) ℝ}
    (h1 : euler121323 cφ₁ sφ₁ cθ₁ sθ₁ cψ₁ sψ₁ = g)
    (h2 : euler121323 cφ₂ sφ₂ cθ₂ sθ₂ cψ₂ sψ₂ = g)
    (hu1 : cθ₁ ^ 2 + sθ₁ ^ 2 = 1) (hu2 : cθ₂ ^ 2 + sθ₂ ^ 2 = 1)
    (hc1 : 0 < cθ₁) (hc2 : 0 < cθ₂) :
    cφ₁ = cφ₂ ∧ sφ₁ = sφ₂ ∧ cθ₁ = cθ₂ ∧ sθ₁ = sθ₂ ∧ cψ₁ = cψ₂ ∧ sψ₁ = sψ₂ := by
  obtain ⟨hs1, hcφ1, hsφ1, hcψ1, hsψ1⟩ := euler121323_unique_of_cos_ne_zero h1 hc1.ne'
  obtain ⟨hs2, hcφ2, hsφ2, hcψ2, hsψ2⟩ := euler121323_unique_of_cos_ne_zero h2 hc2.ne'
  have hsθ : sθ₁ = sθ₂ := hs1.trans hs2.symm
  have hcθ : cθ₁ = cθ₂ := by
    have hsq : cθ₁ ^ 2 = cθ₂ ^ 2 := by linear_combination hu1 - hu2 - (sθ₁ + sθ₂) * hsθ
    nlinarith [sq_nonneg (cθ₁ - cθ₂)]
  rw [hcθ] at hcφ1 hsφ1 hcψ1 hsψ1
  exact ⟨hcφ1.trans hcφ2.symm, hsφ1.trans hsφ2.symm, hcθ, hsθ,
    hcψ1.trans hcψ2.symm, hsψ1.trans hsψ2.symm⟩

/-- **Opposite-order Euler surjectivity onto `SO(3)` (`\label{ALP}`)**: every `R ∈ SO(3)`
admits primed Euler angles `(φ', θ', ψ')` with `0 ≤ cos θ'` and
`rot23Real ψ' * rot13Real θ' * rot12Real φ' = R`. -/
theorem exists_euler231312_real_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ φ' θ' ψ' : ℝ, 0 ≤ Real.cos θ' ∧ rot23Real ψ' * rot13Real θ' * rot12Real φ' = R := by
  obtain ⟨φ, θ, ψ, hcθ, heq⟩ := exists_euler121323_real_eq (transpose_mem_so hR)
  refine ⟨-φ, -θ, -ψ, by simpa only [Real.cos_neg] using hcθ, ?_⟩
  have ht := congrArg Matrix.transpose heq
  have h12 : (rot12Real φ)ᵀ = rot12Real (-φ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]
  have h13 : (rot13Real θ)ᵀ = rot13Real (-θ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]
  have h23 : (rot23Real ψ)ᵀ = rot23Real (-ψ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, h12, h13, h23,
    Matrix.transpose_transpose, ← Matrix.mul_assoc] at ht
  exact ht

/-- **Global existence of the opposite-order Euler flip on `SO(3)` (`\label{ALP}`,
`\label{Rmap}`)**: every `R ∈ SO(3)` admits unprimed and primed Euler angles realizing `R` and
solving `IsEulerFlip`. -/
theorem exists_isEulerFlip_real {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ φ θ ψ φ' θ' ψ' : ℝ,
      rot12Real φ * rot13Real θ * rot23Real ψ = R ∧
      rot23Real ψ' * rot13Real θ' * rot12Real φ' = R ∧
      IsEulerFlip (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) (Real.cos ψ) (Real.sin ψ)
        (Real.cos φ') (Real.sin φ') (Real.cos θ') (Real.sin θ') (Real.cos ψ') (Real.sin ψ') := by
  obtain ⟨φ, θ, ψ, _, h1⟩ := exists_euler121323_real_eq hR
  obtain ⟨φ', θ', ψ', _, h2⟩ := exists_euler231312_real_eq hR
  refine ⟨φ, θ, ψ, φ', θ', ψ', h1, h2, ?_⟩
  rw [isEulerFlip_iff]
  refine ⟨Real.cos_sq_add_sin_sq φ, Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq ψ,
    Real.cos_sq_add_sin_sq φ', Real.cos_sq_add_sin_sq θ', Real.cos_sq_add_sin_sq ψ', ?_⟩
  change rot12Real φ * rot13Real θ * rot23Real ψ = rot23Real ψ' * rot13Real θ' * rot12Real φ'
  exact h1.trans h2.symm

end EulerFlip

/-! ### 3. 3D cubic lattice (`\label{lvar}`, `\label{tau2}`, `\label{EU}`, `\label{phi}`) -/

section LatticeEquation

/-- Lattice shift in direction `1` (`\label{lvar}`). -/
@[expose] def latShift1 {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) : α :=
  ϑ (n.1 + 1, n.2.1, n.2.2)
theorem latShift1_def {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) :
    latShift1 ϑ = fun n ↦ ϑ (n.1 + 1, n.2.1, n.2.2) := rfl
@[simp, grind =] theorem latShift1_apply {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) :
    latShift1 ϑ n = ϑ (n.1 + 1, n.2.1, n.2.2) := rfl

/-- Lattice shift in direction `2` (`\label{lvar}`). -/
@[expose] def latShift2 {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) : α :=
  ϑ (n.1, n.2.1 + 1, n.2.2)
theorem latShift2_def {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) :
    latShift2 ϑ = fun n ↦ ϑ (n.1, n.2.1 + 1, n.2.2) := rfl
@[simp, grind =] theorem latShift2_apply {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) :
    latShift2 ϑ n = ϑ (n.1, n.2.1 + 1, n.2.2) := rfl

/-- Lattice shift in direction `3` (`\label{lvar}`). -/
@[expose] def latShift3 {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) : α :=
  ϑ (n.1, n.2.1, n.2.2 + 1)
theorem latShift3_def {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) :
    latShift3 ϑ = fun n ↦ ϑ (n.1, n.2.1, n.2.2 + 1) := rfl
@[simp, grind =] theorem latShift3_apply {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) :
    latShift3 ϑ n = ϑ (n.1, n.2.1, n.2.2 + 1) := rfl

/-- Double lattice shift in directions `1, 2` (`\label{lvar}`). -/
@[expose] def latShift12 {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) : α :=
  ϑ (n.1 + 1, n.2.1 + 1, n.2.2)
theorem latShift12_def {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) :
    latShift12 ϑ = fun n ↦ ϑ (n.1 + 1, n.2.1 + 1, n.2.2) := rfl
@[simp, grind =] theorem latShift12_apply {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) :
    latShift12 ϑ n = ϑ (n.1 + 1, n.2.1 + 1, n.2.2) := rfl

/-- Double lattice shift in directions `1, 3` (`\label{lvar}`). -/
@[expose] def latShift13 {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) : α :=
  ϑ (n.1 + 1, n.2.1, n.2.2 + 1)
theorem latShift13_def {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) :
    latShift13 ϑ = fun n ↦ ϑ (n.1 + 1, n.2.1, n.2.2 + 1) := rfl
@[simp, grind =] theorem latShift13_apply {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) :
    latShift13 ϑ n = ϑ (n.1 + 1, n.2.1, n.2.2 + 1) := rfl

/-- Double lattice shift in directions `2, 3` (`\label{lvar}`). -/
@[expose] def latShift23 {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) : α :=
  ϑ (n.1, n.2.1 + 1, n.2.2 + 1)
theorem latShift23_def {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) :
    latShift23 ϑ = fun n ↦ ϑ (n.1, n.2.1 + 1, n.2.2 + 1) := rfl
@[simp, grind =] theorem latShift23_apply {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) :
    latShift23 ϑ n = ϑ (n.1, n.2.1 + 1, n.2.2 + 1) := rfl

/-- Triple lattice shift in directions `1, 2, 3` (`\label{lvar}`). -/
@[expose] def latShift123 {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) : α :=
  ϑ (n.1 + 1, n.2.1 + 1, n.2.2 + 1)
theorem latShift123_def {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) :
    latShift123 ϑ = fun n ↦ ϑ (n.1 + 1, n.2.1 + 1, n.2.2 + 1) := rfl
@[simp, grind =] theorem latShift123_apply {α : Type*} (ϑ : ℤ × ℤ × ℤ → α) (n : ℤ × ℤ × ℤ) :
    latShift123 ϑ n = ϑ (n.1 + 1, n.2.1 + 1, n.2.2 + 1) := rfl

/-- Cosine-square parameterization (`\label{tau2}`, `main.tex:166-175`) with corrected
denominator `ϑ₁₂ * ϑ₂₃` in the formula for `cos^2 θ`. -/
@[expose] def SatisfiesEulerCosSq {K : Type*} [Field K]
    (ϑ : ℤ × ℤ × ℤ → K) (η₁ η₂ η₃ : K) (n : ℤ × ℤ × ℤ) (cφ cθ cψ cφ' cθ' cψ' : K) : Prop :=
  cψ ^ 2 = η₁ ^ 2 * (ϑ n * latShift23 ϑ n) / (latShift2 ϑ n * latShift3 ϑ n) ∧
  cθ' ^ 2 = η₂ ^ 2 * (ϑ n * latShift13 ϑ n) / (latShift1 ϑ n * latShift3 ϑ n) ∧
  cφ ^ 2 = η₃ ^ 2 * (ϑ n * latShift12 ϑ n) / (latShift1 ϑ n * latShift2 ϑ n) ∧
  cψ' ^ 2 = η₁ ^ 2 * (latShift1 ϑ n * latShift123 ϑ n) / (latShift12 ϑ n * latShift13 ϑ n) ∧
  cθ ^ 2 = η₂ ^ 2 * (latShift2 ϑ n * latShift123 ϑ n) / (latShift12 ϑ n * latShift23 ϑ n) ∧
  cφ' ^ 2 = η₃ ^ 2 * (latShift3 ϑ n * latShift123 ϑ n) / (latShift13 ϑ n * latShift23 ϑ n)
@[simp] theorem satisfiesEulerCosSq_iff {K : Type*} [Field K]
    (ϑ : ℤ × ℤ × ℤ → K) (η₁ η₂ η₃ : K) (n : ℤ × ℤ × ℤ) (cφ cθ cψ cφ' cθ' cψ' : K) :
    SatisfiesEulerCosSq ϑ η₁ η₂ η₃ n cφ cθ cψ cφ' cθ' cψ' ↔
      cψ ^ 2 = η₁ ^ 2 * (ϑ n * latShift23 ϑ n) / (latShift2 ϑ n * latShift3 ϑ n) ∧
      cθ' ^ 2 = η₂ ^ 2 * (ϑ n * latShift13 ϑ n) / (latShift1 ϑ n * latShift3 ϑ n) ∧
      cφ ^ 2 = η₃ ^ 2 * (ϑ n * latShift12 ϑ n) / (latShift1 ϑ n * latShift2 ϑ n) ∧
      cψ' ^ 2 = η₁ ^ 2 * (latShift1 ϑ n * latShift123 ϑ n) / (latShift12 ϑ n * latShift13 ϑ n) ∧
      cθ ^ 2 = η₂ ^ 2 * (latShift2 ϑ n * latShift123 ϑ n) / (latShift12 ϑ n * latShift23 ϑ n) ∧
      cφ' ^ 2 = η₃ ^ 2 * (latShift3 ϑ n * latShift123 ϑ n) / (latShift13 ϑ n * latShift23 ϑ n) :=
  Iff.rfl

/-- Radical square relation (`\label{phi}`, `main.tex:188-190`). -/
@[expose] def IsEulerRadicalSq {R : Type*} [CommRing R]
    (ϑ : ℤ × ℤ × ℤ → R) (η₁ η₂ η₃ : R) (n : ℤ × ℤ × ℤ) (H : R) : Prop :=
  H ^ 2 = (latShift1 ϑ n * latShift2 ϑ n - η₃ ^ 2 * ϑ n * latShift12 ϑ n) *
    (latShift1 ϑ n * latShift3 ϑ n - η₂ ^ 2 * ϑ n * latShift13 ϑ n) *
    (latShift2 ϑ n * latShift3 ϑ n - η₁ ^ 2 * ϑ n * latShift23 ϑ n)
@[simp] theorem isEulerRadicalSq_iff {R : Type*} [CommRing R]
    (ϑ : ℤ × ℤ × ℤ → R) (η₁ η₂ η₃ : R) (n : ℤ × ℤ × ℤ) (H : R) :
    IsEulerRadicalSq ϑ η₁ η₂ η₃ n H ↔
      H ^ 2 = (latShift1 ϑ n * latShift2 ϑ n - η₃ ^ 2 * ϑ n * latShift12 ϑ n) *
        (latShift1 ϑ n * latShift3 ϑ n - η₂ ^ 2 * ϑ n * latShift13 ϑ n) *
        (latShift2 ϑ n * latShift3 ϑ n - η₁ ^ 2 * ϑ n * latShift23 ϑ n) := Iff.rfl

/-- 3D lattice equation of motion (`\label{EU}`, `main.tex:180-185`). -/
@[expose] def SatisfiesEulerLatticeEq {K : Type*} [Field K]
    (ϑ : ℤ × ℤ × ℤ → K) (η₁ η₂ η₃ : K) (n : ℤ × ℤ × ℤ) (H : K) : Prop :=
  η₁ ^ 2 * η₂ ^ 2 * η₃ ^ 2 * ϑ n * latShift123 ϑ n =
    η₁ ^ 2 * latShift1 ϑ n * latShift23 ϑ n + η₂ ^ 2 * latShift2 ϑ n * latShift13 ϑ n +
    η₃ ^ 2 * latShift3 ϑ n * latShift12 ϑ n -
    2 * (latShift1 ϑ n * latShift2 ϑ n * latShift3 ϑ n - H) / ϑ n
@[simp] theorem satisfiesEulerLatticeEq_iff {K : Type*} [Field K]
    (ϑ : ℤ × ℤ × ℤ → K) (η₁ η₂ η₃ : K) (n : ℤ × ℤ × ℤ) (H : K) :
    SatisfiesEulerLatticeEq ϑ η₁ η₂ η₃ n H ↔
      η₁ ^ 2 * η₂ ^ 2 * η₃ ^ 2 * ϑ n * latShift123 ϑ n =
        η₁ ^ 2 * latShift1 ϑ n * latShift23 ϑ n + η₂ ^ 2 * latShift2 ϑ n * latShift13 ϑ n +
        η₃ ^ 2 * latShift3 ϑ n * latShift12 ϑ n -
        2 * (latShift1 ϑ n * latShift2 ϑ n * latShift3 ϑ n - H) / ϑ n := Iff.rfl

/-- **Derivation of the 3D lattice equation (`\label{EU}`, `\label{phi}`)**: from `IsEulerFlip`
(`sθ' = cφ * sθ * cψ - sφ * sψ`) and `SatisfiesEulerCosSq`, setting
`H = -(ϑ₁ * ϑ₂ * ϑ₃ * sφ * sθ' * sψ)` yields both `IsEulerRadicalSq` and
`SatisfiesEulerLatticeEq`. -/
theorem eulerFlip_implies_latticeEq {K : Type*} [Field K]
    {ϑ : ℤ × ℤ × ℤ → K} {η₁ η₂ η₃ : K} {n : ℤ × ℤ × ℤ}
    {cφ sφ cθ sθ cψ sψ cφ' sφ' cθ' sθ' cψ' sψ' : K}
    (hflip : IsEulerFlip cφ sφ cθ sθ cψ sψ cφ' sφ' cθ' sθ' cψ' sψ')
    (hcos : SatisfiesEulerCosSq ϑ η₁ η₂ η₃ n cφ cθ cψ cφ' cθ' cψ')
    (hϑ : ϑ n ≠ 0) (hϑ₁ : latShift1 ϑ n ≠ 0) (hϑ₂ : latShift2 ϑ n ≠ 0)
    (hϑ₃ : latShift3 ϑ n ≠ 0) (hϑ₁₂ : latShift12 ϑ n ≠ 0) (hϑ₂₃ : latShift23 ϑ n ≠ 0) :
    let H := -(latShift1 ϑ n * latShift2 ϑ n * latShift3 ϑ n * sφ * sθ' * sψ)
    IsEulerRadicalSq ϑ η₁ η₂ η₃ n H ∧ SatisfiesEulerLatticeEq ϑ η₁ η₂ η₃ n H := by
  obtain ⟨hφ, hθ, hψ, _, hθ', _, heq⟩ := (isEulerFlip_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hflip
  obtain ⟨_, _, h02, _, _, _, _, _, _⟩ :=
    (euler121323_eq_euler231312_iff _ _ _ _ _ _ _ _ _ _ _ _).mp heq
  obtain ⟨hcψ, hcθ', hcφ, _, hcθ, _⟩ := (satisfiesEulerCosSq_iff _ _ _ _ _ _ _ _ _ _ _).mp hcos
  have hsφ_sq : latShift1 ϑ n * latShift2 ϑ n * sφ ^ 2 =
      latShift1 ϑ n * latShift2 ϑ n - η₃ ^ 2 * ϑ n * latShift12 ϑ n := by
    have hs : sφ ^ 2 = 1 - cφ ^ 2 := by linear_combination hφ
    rw [hs, hcφ]; field_simp [hϑ₁, hϑ₂]
  have hsθ'_sq : latShift1 ϑ n * latShift3 ϑ n * sθ' ^ 2 =
      latShift1 ϑ n * latShift3 ϑ n - η₂ ^ 2 * ϑ n * latShift13 ϑ n := by
    have hs : sθ' ^ 2 = 1 - cθ' ^ 2 := by linear_combination hθ'
    rw [hs, hcθ']; field_simp [hϑ₁, hϑ₃]
  have hsψ_sq : latShift2 ϑ n * latShift3 ϑ n * sψ ^ 2 =
      latShift2 ϑ n * latShift3 ϑ n - η₁ ^ 2 * ϑ n * latShift23 ϑ n := by
    have hs : sψ ^ 2 = 1 - cψ ^ 2 := by linear_combination hψ
    rw [hs, hcψ]; field_simp [hϑ₂, hϑ₃]
  refine ⟨?_, ?_⟩
  · rw [isEulerRadicalSq_iff]
    calc (-(latShift1 ϑ n * latShift2 ϑ n * latShift3 ϑ n * sφ * sθ' * sψ)) ^ 2
        = (latShift1 ϑ n * latShift2 ϑ n * sφ ^ 2) * (latShift1 ϑ n * latShift3 ϑ n * sθ' ^ 2) *
          (latShift2 ϑ n * latShift3 ϑ n * sψ ^ 2) := by ring
      _ = (latShift1 ϑ n * latShift2 ϑ n - η₃ ^ 2 * ϑ n * latShift12 ϑ n) *
          (latShift1 ϑ n * latShift3 ϑ n - η₂ ^ 2 * ϑ n * latShift13 ϑ n) *
          (latShift2 ϑ n * latShift3 ϑ n - η₁ ^ 2 * ϑ n * latShift23 ϑ n) := by
          rw [hsφ_sq, hsθ'_sq, hsψ_sq]
  · rw [satisfiesEulerLatticeEq_iff]
    have htrig : cφ ^ 2 * cθ ^ 2 * cψ ^ 2 =
        cψ ^ 2 + cθ' ^ 2 + cφ ^ 2 - 2 * (1 + sφ * sθ' * sψ) := by
      have h02' : cφ * sθ * cψ = sθ' + sφ * sψ := by linear_combination -h02
      have hsq : (cφ * sθ * cψ) ^ 2 = (sθ' + sφ * sψ) ^ 2 := congrArg (· ^ 2) h02'
      linear_combination -hsq + cφ ^ 2 * cψ ^ 2 * hθ - hθ' - sψ ^ 2 * hφ - (1 - cφ ^ 2) * hψ
    rw [hcψ, hcθ', hcφ, hcθ] at htrig
    have hmul := congrArg
      (fun x : K ↦ x * (latShift1 ϑ n * latShift2 ϑ n * latShift3 ϑ n) / ϑ n) htrig
    have hlhs : (η₃ ^ 2 * (ϑ n * latShift12 ϑ n) / (latShift1 ϑ n * latShift2 ϑ n)) *
        (η₂ ^ 2 * (latShift2 ϑ n * latShift123 ϑ n) / (latShift12 ϑ n * latShift23 ϑ n)) *
        (η₁ ^ 2 * (ϑ n * latShift23 ϑ n) / (latShift2 ϑ n * latShift3 ϑ n)) *
        (latShift1 ϑ n * latShift2 ϑ n * latShift3 ϑ n) / ϑ n =
        η₁ ^ 2 * η₂ ^ 2 * η₃ ^ 2 * ϑ n * latShift123 ϑ n := by
      field_simp [hϑ, hϑ₁, hϑ₂, hϑ₃, hϑ₁₂, hϑ₂₃]
    have hrhs : (η₁ ^ 2 * (ϑ n * latShift23 ϑ n) / (latShift2 ϑ n * latShift3 ϑ n) +
          η₂ ^ 2 * (ϑ n * latShift13 ϑ n) / (latShift1 ϑ n * latShift3 ϑ n) +
          η₃ ^ 2 * (ϑ n * latShift12 ϑ n) / (latShift1 ϑ n * latShift2 ϑ n) -
          2 * (1 + sφ * sθ' * sψ)) *
          (latShift1 ϑ n * latShift2 ϑ n * latShift3 ϑ n) / ϑ n =
        η₁ ^ 2 * latShift1 ϑ n * latShift23 ϑ n + η₂ ^ 2 * latShift2 ϑ n * latShift13 ϑ n +
        η₃ ^ 2 * latShift3 ϑ n * latShift12 ϑ n -
        2 * (latShift1 ϑ n * latShift2 ϑ n * latShift3 ϑ n -
          -(latShift1 ϑ n * latShift2 ϑ n * latShift3 ϑ n * sφ * sθ' * sψ)) / ϑ n := by
      field_simp [hϑ, hϑ₁, hϑ₂, hϑ₃]; ring
    simpa only [hlhs, hrhs] using hmul

end LatticeEquation

/-! ### 4. Source discrepancy counterexamples (`main.tex:174`, `main.tex:210`) -/

section ErrataCounterexamples

/-- **Counterexample to literal `main.tex:174`**: over `ℝ`, there exist non-degenerate Euler
angles satisfying `IsEulerFlip` and `SatisfiesEulerCosSq` with `η₁ = η₂ = η₃ = 1` and strictly
positive lattice shifts `ϑ, ϑ₁, ϑ₂, ϑ₃, ϑ₁₂, ϑ₁₃, ϑ₂₃, ϑ₁₂₃` (`ϑ₁₃ ≠ ϑ₂₃`) for which the
literal denominator `ϑ₁₂ * ϑ₁₃` in `main.tex:174` fails both `cos^2 θ` and the `(1, 1)` entry
identity `cφ^2 * cθ^2 = cθ'^2 * cφ'^2`. -/
theorem erratum_tau2_theta_counterexample :
    ∃ (cφ sφ cθ sθ cψ sψ cφ' sφ' cθ' sθ' cψ' sψ' : ℝ) (ϑ : ℤ × ℤ × ℤ → ℝ),
      IsEulerFlip cφ sφ cθ sθ cψ sψ cφ' sφ' cθ' sθ' cψ' sψ' ∧
      SatisfiesEulerCosSq ϑ 1 1 1 (0, 0, 0) cφ cθ cψ cφ' cθ' cψ' ∧
      0 < ϑ (0, 0, 0) ∧ 0 < latShift1 ϑ (0, 0, 0) ∧
      0 < latShift2 ϑ (0, 0, 0) ∧ 0 < latShift3 ϑ (0, 0, 0) ∧
      0 < latShift12 ϑ (0, 0, 0) ∧ 0 < latShift13 ϑ (0, 0, 0) ∧
      0 < latShift23 ϑ (0, 0, 0) ∧ 0 < latShift123 ϑ (0, 0, 0) ∧
      (1 : ℝ) ^ 2 * (latShift2 ϑ (0, 0, 0) * latShift123 ϑ (0, 0, 0)) /
        (latShift12 ϑ (0, 0, 0) * latShift13 ϑ (0, 0, 0)) ≠ cθ ^ 2 ∧
      cφ ^ 2 * ((1 : ℝ) ^ 2 * (latShift2 ϑ (0, 0, 0) * latShift123 ϑ (0, 0, 0)) /
        (latShift12 ϑ (0, 0, 0) * latShift13 ϑ (0, 0, 0))) ≠ cθ' ^ 2 * cφ' ^ 2 := by
  let cφ : ℝ := 3 / 5; let sφ : ℝ := 4 / 5; let cθ : ℝ := 5 / 13; let sθ : ℝ := 12 / 13
  let cψ : ℝ := 8 / 17; let sψ : ℝ := 15 / 17; let sθ' : ℝ := cφ * sθ * cψ - sφ * sψ
  let cθ' : ℝ := Real.sqrt (1 - sθ' ^ 2)
  have huθ' : cθ' ^ 2 + sθ' ^ 2 = 1 := by
    rw [Real.sq_sqrt (by norm_num [sθ', cφ, sφ, cθ, sθ, cψ, sψ])]; ring
  have hcφ_ne : cφ ≠ 0 := by norm_num [cφ]
  have hcψ_ne : cψ ≠ 0 := by norm_num [cψ]
  have hcθ'_ne : cθ' ≠ 0 := by
    intro h0; rw [h0] at huθ'; norm_num [sθ', cφ, sφ, cθ, sθ, cψ, sψ] at huθ'
  let t := eulerRMap cφ sφ cθ sθ cψ sψ cθ'
  have hflip : IsEulerFlip cφ sφ cθ sθ cψ sψ
      t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 :=
    isEulerFlip_eulerRMap (by norm_num [cφ, sφ]) (by norm_num [cθ, sθ])
      (by norm_num [cψ, sψ]) hcθ'_ne huθ'
  let ϑ : ℤ × ℤ × ℤ → ℝ := fun n ↦
    if n = (1, 1, 0) then cφ ^ 2 else if n = (1, 0, 1) then cθ' ^ 2
    else if n = (0, 1, 1) then cψ ^ 2 else if n = (1, 1, 1) then cθ ^ 2 * cφ ^ 2 * cψ ^ 2 else 1
  have hcθ'_sq : cθ' ^ 2 = 1 - sθ' ^ 2 := by linear_combination huθ'
  have hϑ0 : ϑ (0, 0, 0) = 1 := by simp [ϑ]
  have hϑ1 : latShift1 ϑ (0, 0, 0) = 1 := by simp [latShift1, ϑ]
  have hϑ2 : latShift2 ϑ (0, 0, 0) = 1 := by simp [latShift2, ϑ]
  have hϑ3 : latShift3 ϑ (0, 0, 0) = 1 := by simp [latShift3, ϑ]
  have hϑ12 : latShift12 ϑ (0, 0, 0) = cφ ^ 2 := by simp [latShift12, ϑ]
  have hϑ13 : latShift13 ϑ (0, 0, 0) = cθ' ^ 2 := by simp [latShift13, ϑ]
  have hϑ23 : latShift23 ϑ (0, 0, 0) = cψ ^ 2 := by simp [latShift23, ϑ]
  have hϑ123 : latShift123 ϑ (0, 0, 0) = cθ ^ 2 * cφ ^ 2 * cψ ^ 2 := by simp [latShift123, ϑ]
  refine ⟨cφ, sφ, cθ, sθ, cψ, sψ, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2,
    ϑ, hflip, ?_, by rw [hϑ0]; norm_num, by rw [hϑ1]; norm_num, by rw [hϑ2]; norm_num,
    by rw [hϑ3]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesEulerCosSq_iff]; dsimp only [t, eulerRMap]
    rw [hϑ0, hϑ1, hϑ2, hϑ3, hϑ12, hϑ13, hϑ23, hϑ123]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hcθ'_ne, hcφ_ne, hcψ_ne]
  · rw [hϑ12]; norm_num [cφ]
  · rw [hϑ13, hcθ'_sq]; norm_num [sθ', cφ, sφ, cθ, sθ, cψ, sψ]
  · rw [hϑ23]; norm_num [cψ]
  · rw [hϑ123]; norm_num [cθ, cφ, cψ]
  · rw [hϑ2, hϑ12, hϑ13, hϑ123, hcθ'_sq]; norm_num [sθ', cφ, sφ, cθ, sθ, cψ, sψ]
  · dsimp only [t, eulerRMap]; simp only [hϑ2, hϑ12, hϑ13, hϑ123, div_pow, hcθ'_sq]
    norm_num [sθ', cφ, sφ, cθ, sθ, cψ, sψ]

/-- **Counterexample to literal `main.tex:210`**: for `(x, y, x', y') = (2, 3, 5, 7 : ℚ)`, the
literal expression `((x - x') * (y - x')) / ((x - y') * (y - x'))` violates two-soliton exchange
symmetry `(x, y) ↔ (x', y')` and fails the KdV specialization `(y, y') = (-x, -x')`. -/
theorem erratum_akpPhase_counterexample :
    let x : ℚ := 2; let y : ℚ := 3; let x' : ℚ := 5; let y' : ℚ := 7
    let litSA (a b a' b' : ℚ) : ℚ := ((a - a') * (b - a')) / ((a - b') * (b - a'))
    litSA x y x' y' ≠ litSA x' y' x y ∧
      litSA x (-x) x' (-x') ≠ ((x - x') / (x + x')) ^ 2 := by
  dsimp only; norm_num
end ErrataCounterexamples
end Papers.arxiv_2303_17726
