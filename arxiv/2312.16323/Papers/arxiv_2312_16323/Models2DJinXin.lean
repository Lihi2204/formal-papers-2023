module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: II. Multi-dimensional case", arXiv:2312.16323,
   https://arxiv.org/abs/2312.16323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16323/README.md.
-/

public import Papers.arxiv_2312_16323.Models2D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# D2Q8 Eight-Velocity Model and D2Q4/D2Q8 Regularized Jin--Xin Advection Systems

Formalizes Example 6 (, Fig. 1 ), Example 7,
Example 8, Example 9, and Remark 2 of Wissocq and Abgrall
(`arXiv:2312.16323`), under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Example 6 (, Fig. 1 , `main.tex:519-595`):
    `d2q8Vel`, `d2q8Speed`, `d2q8Angle`, `d2q8Vel_zero_eq_speed_cos`, `d2q8Vel_one_eq_speed_sin`,
    `d2q8Maxwellian`, `d2q8Maxwellian_eq_trig`, `isValidMaxwellian_d2q8`, `d2q8HZMat`, `d2q8H`,
    `d2q8MomentsMatrix`, `d2q8H_eq_velPoly`, `d2q8H_mulVec_maxwellian`, `momentsDet_d2q8`,
    `isInvertibleMomentsMatrix_d2q8`.
  - Example 7 (`main.tex:747-749`): `jVelMatrix_d2q4`, `exists_isUnit_jVel_sub_jFlux_d2q4`.
  - Example 8 (, `main.tex:899-952`): `d2q4ReducedPinv`,
    `reducedMomentsPinv_d2q4`, `jinXinAdvMatrix_d2q4_{zero,one}`,
    `jinXinAdvMatrix_d2q4_mulVec_add`.
  - Example 9 (`main.tex:954-989`): `d2q8ReducedPinv`, `reducedMomentsPinv_d2q8`,
    `jVelMatrix_d2q8`, `jinXinAdvMatrix_d2q8_{zero,one}`.
  - Remark 2 (`main.tex:991-993`): `charpoly_jinXinAdvMatrix_d2q4`,
    `spectrum_jinXinAdvMatrix_d2q4`, `charpoly_kineticVelMatrix_d2q4`,
    `spectrum_kineticVelMatrix_d2q4`.

## Formalization Notes

- Example 7 (`main.tex:748`) writes `J_Λ = a^2 I_p` instead of `(a^2 / 2) I_{2p}` (refuted in
  `Errata.lean`).
- Example 8 (`main.tex:930`) omits `⊗ I_p` on `A₂`, and Example 9 (`main.tex:972`) omits `⊗ I_p`
  on `Q̄⁺`; both are restored here.
-/

public section

open Matrix Polynomial
open scoped Kronecker

namespace Papers.arxiv_2312_16323

private lemma charpoly_kronecker_one {n p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) R)).charpoly = M.charpoly ^ p := by
  have hcm : (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) R)).charmatrix =
      M.charmatrix ⊗ₖ (1 : Matrix (Fin p) (Fin p) R[X]) := by
    ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    simp only [Matrix.charmatrix_apply, Matrix.kronecker_apply, Matrix.one_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hr : r₁ = r₂ <;> simp [hi, hr]
  rw [Matrix.charpoly, hcm, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin, Matrix.charpoly]

private lemma hasFDerivAt_comb2 {p : ℕ} (a b c : ℝ)
    {f0 f1 : (Fin p → ℝ) → ℝ} {f0' f1' : (Fin p → ℝ) →L[ℝ] ℝ} {u : Fin p → ℝ} (r : Fin p)
    (hf0 : HasFDerivAt f0 f0' u) (hf1 : HasFDerivAt f1 f1' u)
    {g : (Fin p → ℝ) → ℝ} (hg : ∀ x, g x = a * x r + b * f0 x + c * f1 x) :
    HasFDerivAt g
      (a • ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) r +
        b • f0' + c • f1') u := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) r
  refine (((pr.hasFDerivAt.const_mul a).add (hf0.const_mul b)).add
    (hf1.const_mul c)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [pr, hg x]) |>.congr_fderiv ?_
  ext v; simp [pr]

/-! ### 1. Example 6 & Figure 1: D2Q8 Eight-Velocity Model -/

section MomentsD2Q8

/-- Eight-velocity `D2Q8` kinetic velocities in two dimensions with speed scale `a`. -/
def d2q8Vel (a : ℝ) (i : Fin 2) : Fin 8 → ℝ :=
  ![![a, a, 0, -a, -a, -a, 0, a], ![0, a, a, a, 0, -a, -a, -a]] i

lemma d2q8Vel_def (a : ℝ) (i : Fin 2) :
    d2q8Vel a i = ![![a, a, 0, -a, -a, -a, 0, a], ![0, a, a, a, 0, -a, -a, -a]] i := by rfl

@[simp, grind =]
lemma d2q8Vel_apply (a : ℝ) (i : Fin 2) (w : Fin 8) :
    d2q8Vel a i w = ![![a, a, 0, -a, -a, -a, 0, a], ![0, a, a, a, 0, -a, -a, -a]] i w := by rfl

lemma d2q8Vel_zero (a : ℝ) : d2q8Vel a 0 = ![a, a, 0, -a, -a, -a, 0, a] := by rfl
lemma d2q8Vel_one (a : ℝ) : d2q8Vel a 1 = ![0, a, a, a, 0, -a, -a, -a] := by rfl

/-- Radial speed `a_i` of the `i`-th `D2Q8` wave (`a` on axes, `a √2` on diagonals). -/
noncomputable def d2q8Speed (a : ℝ) (i : Fin 8) : ℝ := if Even i.val then a else a * √2

lemma d2q8Speed_def (a : ℝ) (i : Fin 8) :
    d2q8Speed a i = if Even i.val then a else a * √2 := by rfl

@[simp, grind =]
lemma d2q8Speed_apply (a : ℝ) (i : Fin 8) :
    d2q8Speed a i = if Even i.val then a else a * √2 := by rfl

/-- Azimuthal angle `θ_i = i * π / 4` (for `0 ≤ i < 8`) of the `i`-th `D2Q8` wave. -/
noncomputable def d2q8Angle (i : Fin 8) : ℝ := (i.val : ℝ) * Real.pi / 4

lemma d2q8Angle_def (i : Fin 8) : d2q8Angle i = (i.val : ℝ) * Real.pi / 4 := by rfl

@[simp, grind =]
lemma d2q8Angle_apply (i : Fin 8) : d2q8Angle i = (i.val : ℝ) * Real.pi / 4 := by rfl

private lemma cos_d2q8Angle (i : Fin 8) :
    Real.cos (d2q8Angle i) = ![1, √2 / 2, 0, -(√2 / 2), -1, -(√2 / 2), 0, √2 / 2] i := by
  fin_cases i <;> simp only [d2q8Angle_apply]
  · simp
  · simp [Real.cos_pi_div_four]
  · rw [show ((2 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 by ring]; simp [Real.cos_pi_div_two]
  · rw [show ((3 : ℕ) : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]; simp
  · rw [show ((4 : ℕ) : ℝ) * Real.pi / 4 = Real.pi by ring]; simp [Real.cos_pi]
  · rw [show ((5 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_four]; simp
  · rw [show ((6 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two]; simp
  · rw [show ((7 : ℕ) : ℝ) * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_four]; simp

private lemma sin_d2q8Angle (i : Fin 8) :
    Real.sin (d2q8Angle i) = ![0, √2 / 2, 1, √2 / 2, 0, -(√2 / 2), -1, -(√2 / 2)] i := by
  fin_cases i <;> simp only [d2q8Angle_apply]
  · simp
  · simp [Real.sin_pi_div_four]
  · rw [show ((2 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 by ring]; simp [Real.sin_pi_div_two]
  · rw [show ((3 : ℕ) : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_four]; simp
  · rw [show ((4 : ℕ) : ℝ) * Real.pi / 4 = Real.pi by ring]; simp [Real.sin_pi]
  · rw [show ((5 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_four]; simp
  · rw [show ((6 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]; simp
  · rw [show ((7 : ℕ) : ℝ) * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_four]; simp

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

private lemma d2q8Speed_eq (a : ℝ) (i : Fin 8) :
    d2q8Speed a i = ![a, a * √2, a, a * √2, a, a * √2, a, a * √2] i := by
  fin_cases i <;> simp [d2q8Speed_apply, Nat.even_iff]

/-- Polar parameterization `d2q8Vel a 0 i = a_i cos(θ_i)` of the horizontal `D2Q8` velocities. -/
theorem d2q8Vel_zero_eq_speed_cos (a : ℝ) (i : Fin 8) :
    d2q8Vel a 0 i = d2q8Speed a i * Real.cos (d2q8Angle i) := by
  rw [cos_d2q8Angle, d2q8Speed_eq]
  fin_cases i <;> simp only [Fin.reduceFinMk, d2q8Vel_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, mul_neg] <;>
    (rw [mul_assoc, mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; ring)

/-- Polar parameterization `d2q8Vel a 1 i = a_i sin(θ_i)` of the vertical `D2Q8` velocities. -/
theorem d2q8Vel_one_eq_speed_sin (a : ℝ) (i : Fin 8) :
    d2q8Vel a 1 i = d2q8Speed a i * Real.sin (d2q8Angle i) := by
  rw [sin_d2q8Angle, d2q8Speed_eq]
  fin_cases i <;> simp only [Fin.reduceFinMk, d2q8Vel_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, mul_neg] <;>
    (rw [mul_assoc, mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; ring)

/-- Eight-velocity `D2Q8` Maxwellian state. -/
noncomputable def d2q8Maxwellian {p : ℕ} (a : ℝ)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) : Fin 8 × Fin p → ℝ
  | ⟨i, r⟩ =>
    ![u r / 8 + flux 0 u r / (6 * a), u r / 8 + (flux 0 u r + flux 1 u r) / (6 * a),
      u r / 8 + flux 1 u r / (6 * a), u r / 8 + (-flux 0 u r + flux 1 u r) / (6 * a),
      u r / 8 - flux 0 u r / (6 * a), u r / 8 - (flux 0 u r + flux 1 u r) / (6 * a),
      u r / 8 - flux 1 u r / (6 * a), u r / 8 + (flux 0 u r - flux 1 u r) / (6 * a)] i

lemma d2q8Maxwellian_def {p : ℕ} (a : ℝ)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) :
    d2q8Maxwellian a flux u = fun ⟨i, r⟩ ↦
      ![u r / 8 + flux 0 u r / (6 * a), u r / 8 + (flux 0 u r + flux 1 u r) / (6 * a),
        u r / 8 + flux 1 u r / (6 * a), u r / 8 + (-flux 0 u r + flux 1 u r) / (6 * a),
        u r / 8 - flux 0 u r / (6 * a), u r / 8 - (flux 0 u r + flux 1 u r) / (6 * a),
        u r / 8 - flux 1 u r / (6 * a), u r / 8 + (flux 0 u r - flux 1 u r) / (6 * a)] i := by
  rfl

@[simp, grind =]
lemma d2q8Maxwellian_apply {p : ℕ} (a : ℝ)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) (i : Fin 8) (r : Fin p) :
    d2q8Maxwellian a flux u (i, r) =
      ![u r / 8 + flux 0 u r / (6 * a), u r / 8 + (flux 0 u r + flux 1 u r) / (6 * a),
        u r / 8 + flux 1 u r / (6 * a), u r / 8 + (-flux 0 u r + flux 1 u r) / (6 * a),
        u r / 8 - flux 0 u r / (6 * a), u r / 8 - (flux 0 u r + flux 1 u r) / (6 * a),
        u r / 8 - flux 1 u r / (6 * a), u r / 8 + (flux 0 u r - flux 1 u r) / (6 * a)] i := by
  rfl

/-- Trigonometric representation of the `D2Q8` Maxwellian via `a_i cos(θ_i)` and `a_i sin(θ_i)`. -/
theorem d2q8Maxwellian_eq_trig {p : ℕ} {a : ℝ} (ha : a ≠ 0)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) (i : Fin 8) (r : Fin p) :
    d2q8Maxwellian a flux u (i, r) =
      u r / 8 + (d2q8Speed a i / (6 * a ^ 2)) *
        (Real.cos (d2q8Angle i) * flux 0 u r + Real.sin (d2q8Angle i) * flux 1 u r) := by
  have hre : (d2q8Speed a i / (6 * a ^ 2)) *
      (Real.cos (d2q8Angle i) * flux 0 u r + Real.sin (d2q8Angle i) * flux 1 u r) =
      (d2q8Vel a 0 i * flux 0 u r + d2q8Vel a 1 i * flux 1 u r) / (6 * a ^ 2) := by
    rw [d2q8Vel_zero_eq_speed_cos, d2q8Vel_one_eq_speed_sin]; ring
  rw [hre]; fin_cases i <;> simp <;> field_simp <;> ring

/-- For `a ≠ 0`, `d2q8Maxwellian a flux` is a valid Maxwellian for `d2q8Vel a` and `flux`. -/
theorem isValidMaxwellian_d2q8 {p : ℕ} {a : ℝ} (ha : a ≠ 0)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) :
    IsValidMaxwellian (d2q8Vel a) flux (d2q8Maxwellian a flux) := by
  rw [isValidMaxwellian_iff]; refine ⟨fun u ↦ ?_, fun u i ↦ ?_⟩
  · ext r; rw [kineticProjector_mulVec, Fin.sum_univ_eight]; simp; ring
  · ext r; rw [kineticProjector_mulVec, Fin.sum_univ_eight]
    fin_cases i <;> simp <;> field_simp <;> ring

/-- Scalar `5 × 8` high-order moment block for `D2Q8`. -/
def d2q8HZMat (a : ℝ) : Matrix (Fin 5) (Fin 8) ℝ :=
  Matrix.of ![
    ![a ^ 2, a ^ 2, -3 * a ^ 2, a ^ 2, a ^ 2, a ^ 2, -3 * a ^ 2, a ^ 2],
    ![-3 * a ^ 2, a ^ 2, a ^ 2, a ^ 2, -3 * a ^ 2, a ^ 2, a ^ 2, a ^ 2],
    ![0, a ^ 2, 0, -a ^ 2, 0, a ^ 2, 0, -a ^ 2],
    ![0, a ^ 3, -2 * a ^ 3, a ^ 3, 0, -a ^ 3, 2 * a ^ 3, -a ^ 3],
    ![-2 * a ^ 3, a ^ 3, 0, -a ^ 3, 2 * a ^ 3, -a ^ 3, 0, a ^ 3]]

lemma d2q8HZMat_def (a : ℝ) :
    d2q8HZMat a = Matrix.of ![
      ![a ^ 2, a ^ 2, -3 * a ^ 2, a ^ 2, a ^ 2, a ^ 2, -3 * a ^ 2, a ^ 2],
      ![-3 * a ^ 2, a ^ 2, a ^ 2, a ^ 2, -3 * a ^ 2, a ^ 2, a ^ 2, a ^ 2],
      ![0, a ^ 2, 0, -a ^ 2, 0, a ^ 2, 0, -a ^ 2],
      ![0, a ^ 3, -2 * a ^ 3, a ^ 3, 0, -a ^ 3, 2 * a ^ 3, -a ^ 3],
      ![-2 * a ^ 3, a ^ 3, 0, -a ^ 3, 2 * a ^ 3, -a ^ 3, 0, a ^ 3]] := by rfl

@[simp, grind =]
lemma d2q8HZMat_apply (a : ℝ) (l : Fin 5) (w : Fin 8) :
    d2q8HZMat a l w = (![
      ![a ^ 2, a ^ 2, -3 * a ^ 2, a ^ 2, a ^ 2, a ^ 2, -3 * a ^ 2, a ^ 2],
      ![-3 * a ^ 2, a ^ 2, a ^ 2, a ^ 2, -3 * a ^ 2, a ^ 2, a ^ 2, a ^ 2],
      ![0, a ^ 2, 0, -a ^ 2, 0, a ^ 2, 0, -a ^ 2],
      ![0, a ^ 3, -2 * a ^ 3, a ^ 3, 0, -a ^ 3, 2 * a ^ 3, -a ^ 3],
      ![-2 * a ^ 3, a ^ 3, 0, -a ^ 3, 2 * a ^ 3, -a ^ 3, 0, a ^ 3]] : Fin 5 → Fin 8 → ℝ) l w :=
  by rfl

/-- High-order moment block `ℍ ∈ M_{5p × 8p}(ℝ)` for the `D2Q8` model. -/
def d2q8H (a : ℝ) (p : ℕ) : Matrix (Fin 5 × Fin p) (Fin 8 × Fin p) ℝ :=
  d2q8HZMat a ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

lemma d2q8H_def (a : ℝ) (p : ℕ) :
    d2q8H a p = d2q8HZMat a ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl

@[simp, grind =]
lemma d2q8H_apply (a : ℝ) (p : ℕ) (l : Fin 5) (r : Fin p) (w : Fin 8) (c : Fin p) :
    d2q8H a p (l, r) (w, c) = if r = c then d2q8HZMat a l w else 0 := by
  simp [d2q8H_def, Matrix.one_apply]

/-- Full `D2Q8` moments matrix `Q = momentsMatrix (d2q8Vel a) (d2q8H a p)`. -/
def d2q8MomentsMatrix (a : ℝ) (p : ℕ) : Matrix (MomentRow 2 5 p) (Fin 8 × Fin p) ℝ :=
  momentsMatrix (d2q8Vel a) (d2q8H a p)

lemma d2q8MomentsMatrix_def (a : ℝ) (p : ℕ) :
    d2q8MomentsMatrix a p = momentsMatrix (d2q8Vel a) (d2q8H a p) := by rfl

@[simp, grind =]
lemma d2q8MomentsMatrix_apply (a : ℝ) (p : ℕ) (row : MomentRow 2 5 p) (col : Fin 8 × Fin p) :
    d2q8MomentsMatrix a p row col = momentsMatrix (d2q8Vel a) (d2q8H a p) row col := by rfl

/-- Polynomial expressions for all five `D2Q8` high-order moment blocks in terms of `ℙ`, `Λ₁`,
and `Λ₂`. -/
theorem d2q8H_eq_velPoly (a : ℝ) (p : ℕ) (l : Fin 5) (r : Fin p) (col : Fin 8 × Fin p) :
    d2q8H a p (l, r) col =
      (![kineticProjector 8 p *
          ((4 : ℝ) • (kineticVelMatrix p (d2q8Vel a 0)) ^ 2 - (3 * a ^ 2) • 1),
        kineticProjector 8 p *
          ((4 : ℝ) • (kineticVelMatrix p (d2q8Vel a 1)) ^ 2 - (3 * a ^ 2) • 1),
        kineticProjector 8 p *
          kineticVelMatrix p (d2q8Vel a 0) * kineticVelMatrix p (d2q8Vel a 1),
        kineticProjector 8 p *
          ((3 : ℝ) • ((kineticVelMatrix p (d2q8Vel a 0)) ^ 2 * kineticVelMatrix p (d2q8Vel a 1)) -
            (2 * a ^ 2) • kineticVelMatrix p (d2q8Vel a 1)),
        kineticProjector 8 p *
          ((3 : ℝ) • ((kineticVelMatrix p (d2q8Vel a 1)) ^ 2 * kineticVelMatrix p (d2q8Vel a 0)) -
            (2 * a ^ 2) • kineticVelMatrix p (d2q8Vel a 0))] l) r col := by
  rcases col with ⟨w, c⟩
  have hsq : ∀ i : Fin 2, (kineticVelMatrix p (d2q8Vel a i)) ^ 2 =
      kineticVelMatrix p (fun x ↦ d2q8Vel a i x * d2q8Vel a i x) := fun i ↦ by
    rw [sq, kineticVelMatrix_mul]
  rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl
  · dsimp
    rw [hsq 0, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      kineticProjector_mul_kineticVelMatrix_apply, kineticProjector_apply]
    fin_cases w <;> by_cases hrc : r = c <;> simp [hrc] <;> ring
  · dsimp
    rw [hsq 1, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      kineticProjector_mul_kineticVelMatrix_apply, kineticProjector_apply]
    fin_cases w <;> by_cases hrc : r = c <;> simp [hrc] <;> ring
  · dsimp
    rw [Matrix.mul_assoc, kineticVelMatrix_mul, kineticProjector_mul_kineticVelMatrix_apply]
    fin_cases w <;> by_cases hrc : r = c <;> simp [hrc] <;> ring
  · dsimp
    rw [hsq 0, kineticVelMatrix_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      kineticProjector_mul_kineticVelMatrix_apply]
    fin_cases w <;> by_cases hrc : r = c <;> simp [hrc] <;> ring
  · dsimp
    rw [hsq 1, kineticVelMatrix_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      kineticProjector_mul_kineticVelMatrix_apply]
    fin_cases w <;> by_cases hrc : r = c <;> simp [hrc] <;> ring

/-- The `D2Q8` high-order moments block annihilates `d2q8Maxwellian a flux u`. -/
theorem d2q8H_mulVec_maxwellian {p : ℕ} (a : ℝ)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) :
    d2q8H a p *ᵥ d2q8Maxwellian a flux u = 0 := by
  ext ⟨l, r⟩
  simp only [Matrix.mulVec, dotProduct, d2q8H_apply, Fintype.sum_prod_type, Fin.sum_univ_eight,
    Pi.zero_apply]
  have hsum : ∀ w, (∑ c : Fin p, (if r = c then d2q8HZMat a l w else 0) *
      d2q8Maxwellian a flux u (w, c)) = d2q8HZMat a l w * d2q8Maxwellian a flux u (w, r) := by
    intro w; rw [Finset.sum_eq_single r] <;> simp +contextual [eq_comm]
  simp_rw [hsum]; fin_cases l <;> simp <;> ring

private def d2q8IntMat : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![
    ![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 0, -1, -1, -1, 0, 1], ![0, 1, 1, 1, 0, -1, -1, -1],
    ![1, 1, -3, 1, 1, 1, -3, 1], ![-3, 1, 1, 1, -3, 1, 1, 1], ![0, 1, 0, -1, 0, 1, 0, -1],
    ![0, 1, -2, 1, 0, -1, 2, -1], ![-2, 1, 0, -1, 2, -1, 0, 1]]

private lemma d2q8IntMat_det : d2q8IntMat.det = -9216 := by
  let σ : Equiv.Perm (Fin 8) := Equiv.swap 1 2 * Equiv.swap 4 5
  let D4 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal ![1, 1, 1, 1, 1, 1, 4, 4]
  let Lint : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
    ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0],
    ![1, 0, 4, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 0, 0, 0], ![-3, 4, 0, 0, 0, 1, 0, 0],
    ![0, 4, 12, 3, 0, 0, 4, 0], ![-8, 12, 4, 0, 12, -3, 4, 4]]
  let Uint : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
    ![1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 0, -1, -1, -1], ![0, 0, -1, -2, -2, -2, -1, 0],
    ![0, 0, 0, 8, 8, 8, 0, 0], ![0, 0, 0, 0, 2, 4, 2, 0], ![0, 0, 0, 0, 0, 8, 8, 8],
    ![0, 0, 0, 0, 0, 0, 6, 0], ![0, 0, 0, 0, 0, 0, 0, 12]]
  have hEq : D4 * d2q8IntMat.submatrix σ id = Lint * Uint := by ext i j; revert i j; decide
  have hL : Lintᵀ.IsUpperTriangular := by
    intro i j hij; revert i j hij; change ∀ i j : Fin 8, j < i → Lint j i = 0; decide
  have hU : Uint.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [Uint]
  have hLdet : Lint.det = 16 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hL, Fin.prod_univ_eight]; decide
  have hUdet : Uint.det = -9216 := by
    rw [Matrix.det_of_isUpperTriangular hU, Fin.prod_univ_eight]; decide
  have hDdet : D4.det = 16 := by rw [Matrix.det_diagonal, Fin.prod_univ_eight]; decide
  have hsig : Equiv.Perm.sign σ = 1 := by decide
  have hdetMul := congrArg Matrix.det hEq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_permute, hsig, Units.val_one, Int.cast_one,
    one_mul, hDdet, hLdet, hUdet] at hdetMul
  linarith only [hdetMul]

private lemma momentsMatrixSq_d2q8_eq_kronecker (a : ℝ) (p : ℕ) :
    momentsMatrixSq (by omega : 1 + 2 + 5 = 8) (d2q8MomentsMatrix a p) =
      (Matrix.diagonal ![1, a, a, a ^ 2, a ^ 2, a ^ 2, a ^ 3, a ^ 3] *
        (Int.castRingHom ℝ).mapMatrix d2q8IntMat) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [d2q8MomentsMatrix_def, d2q8H_def]
  exact momentsMatrixSq_kronecker (by omega) (d2q8Vel a) (d2q8HZMat a) _
    (fun w ↦ by fin_cases w <;> simp [d2q8IntMat])
    (fun i w ↦ by fin_cases i <;> fin_cases w <;> simp [d2q8IntMat])
    (fun l w ↦ by fin_cases l <;> fin_cases w <;> simp [d2q8IntMat] <;> ring)

/-- Exact determinant `det(Q_8) = (-9216 a¹⁴)ᵖ` of the `D2Q8` moments matrix. -/
theorem momentsDet_d2q8 (a : ℝ) (p : ℕ) :
    momentsDet (by omega : 1 + 2 + 5 = 8) (d2q8MomentsMatrix a p) = (-9216 * a ^ 14) ^ p := by
  rw [momentsDet_def, momentsMatrixSq_d2q8_eq_kronecker, Matrix.det_kronecker,
    Matrix.det_one, one_pow, mul_one, Fintype.card_fin, Matrix.det_mul, Matrix.det_diagonal,
    Fin.prod_univ_eight, ← RingHom.map_det, d2q8IntMat_det]
  simp only [Matrix.cons_val]; norm_num; ring

/-- For `a ≠ 0`, the `D2Q8` moments matrix is invertible. -/
theorem isInvertibleMomentsMatrix_d2q8 {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    IsInvertibleMomentsMatrix (by omega : 1 + 2 + 5 = 8) (d2q8MomentsMatrix a p) := by
  rw [isInvertibleMomentsMatrix_iff_det_ne_zero, momentsDet_d2q8]
  exact pow_ne_zero p (mul_ne_zero (by norm_num) (pow_ne_zero 14 ha))

end MomentsD2Q8

/-! ### 2. Examples 7, 8, 9 & Remark 2: `J_Λ` and Jin--Xin Systems -/

section JinXinModels

/-- Exact `D2Q4` kinetic velocity Jacobian matrix `J_Λ = (a² / 2) I_{2p}` whenever `a ≠ 0` and
`flux 0`, `flux 1` are differentiable at `u`. -/
theorem jVelMatrix_d2q4 {p : ℕ} {a : ℝ} (ha : a ≠ 0)
    {flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)} {u : Fin p → ℝ}
    (hf0 : DifferentiableAt ℝ (flux 0) u) (hf1 : DifferentiableAt ℝ (flux 1) u) :
    jVelMatrix (d2q4Vel a) (d2q4Maxwellian a flux) u =
      (a ^ 2 / 2) • (1 : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  rw [jVelMatrix_entry_eq_sum]; simp_rw [maxwellianBlock_d2q4 hf0 hf1, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> by_cases hrc : r = c <;>
    simp [hrc] <;> field_simp <;> ring

/-- For any differentiable flux at `u`, choosing `|a|` sufficiently large makes `J_Λ - J_f`
invertible in the `D2Q4` model. -/
theorem exists_isUnit_jVel_sub_jFlux_d2q4 {p : ℕ}
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) {u : Fin p → ℝ}
    (hf0 : DifferentiableAt ℝ (flux 0) u) (hf1 : DifferentiableAt ℝ (flux 1) u) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, a₀ < |a| →
      IsUnit (jVelMatrix (d2q4Vel a) (d2q4Maxwellian a flux) u - jFluxMatrix flux u) := by
  let B := jFluxMatrix flux u
  let M : ℝ := 1 + ∑ k : Fin 2 × Fin p, ∑ j : Fin 2 × Fin p, |B k j|
  have hM_pos : 0 < M := by positivity
  refine ⟨√(2 * M), Real.sqrt_pos.mpr (by positivity), fun a ha ↦ ?_⟩
  have ha_ne : a ≠ 0 := abs_pos.mp (lt_trans (Real.sqrt_pos.mpr (by positivity)) ha)
  have ha2 : 2 * M < a ^ 2 := by
    have h1 := (Real.sqrt_lt' (abs_pos.mpr ha_ne)).mp ha
    rwa [sq_abs] at h1
  rw [jVelMatrix_d2q4 ha_ne hf0 hf1, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine _root_.det_ne_zero_of_sum_row_lt_diag fun k ↦ ?_
  have hrow : ∑ j : Fin 2 × Fin p, |B k j| < a ^ 2 / 2 := by
    have hk_le : ∑ j : Fin 2 × Fin p, |B k j| ≤
        ∑ k' : Fin 2 × Fin p, ∑ j : Fin 2 × Fin p, |B k' j| :=
      Finset.single_le_sum (f := fun k' ↦ ∑ j : Fin 2 × Fin p, |B k' j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    linarith only [ha2, hk_le]
  have hLHS : ∑ j ∈ Finset.univ.erase k,
      ‖((a ^ 2 / 2) • (1 : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ) - B) k j‖ =
      ∑ j ∈ Finset.univ.erase k, |B k j| :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Matrix.one_apply_ne (Finset.mem_erase.mp hj).1.symm]
  have hRHS : a ^ 2 / 2 - |B k k| ≤
      ‖((a ^ 2 / 2) • (1 : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ) - B) k k‖ := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Real.norm_eq_abs]
    linarith only [abs_sub_abs_le_abs_sub (a ^ 2 / 2) (B k k),
      abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 2)]
  have hsum_split : |B k k| + ∑ j ∈ Finset.univ.erase k, |B k j| =
      ∑ j : Fin 2 × Fin p, |B k j| := Finset.add_sum_erase _ (fun j ↦ |B k j|) (Finset.mem_univ k)
  linarith only [hrow, hLHS, hRHS, hsum_split]

/-- Explicit pseudo-inverse `Q̄⁺` of the reduced `D2Q4` moments matrix. -/
noncomputable def d2q4ReducedPinv (a : ℝ) (p : ℕ) :
    Matrix (Fin 4 × Fin p) (ReducedMomentRow 2 p) ℝ :=
  (Matrix.of ![![1 / 4, -(1 / (2 * a)), 0], ![1 / 4, 1 / (2 * a), 0],
      ![1 / 4, 0, -(1 / (2 * a))], ![1 / 4, 0, 1 / (2 * a)]] ⊗ₖ
    (1 : Matrix (Fin p) (Fin p) ℝ)).reindex (Equiv.refl _) (redRowEquiv p).symm

lemma d2q4ReducedPinv_def (a : ℝ) (p : ℕ) :
    d2q4ReducedPinv a p =
      (Matrix.of ![![1 / 4, -(1 / (2 * a)), 0], ![1 / 4, 1 / (2 * a), 0],
          ![1 / 4, 0, -(1 / (2 * a))], ![1 / 4, 0, 1 / (2 * a)]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)).reindex (Equiv.refl _) (redRowEquiv p).symm := by rfl

@[simp, grind =]
lemma d2q4ReducedPinv_apply (a : ℝ) (p : ℕ) (w : Fin 4) (r : Fin p)
    (col : ReducedMomentRow 2 p) :
    d2q4ReducedPinv a p (w, r) col = match col with
      | Sum.inl c => if r = c then 1 / 4 else 0
      | Sum.inr (j, c) => if r = c then
          (if j = 0 then ![-(1 / (2 * a)), 1 / (2 * a), 0, 0] w
            else ![0, 0, -(1 / (2 * a)), 1 / (2 * a)] w) else 0 := by
  rcases col with c | ⟨j, c⟩
  · fin_cases w <;> simp [d2q4ReducedPinv_def, redRowEquiv_apply_inl, Matrix.one_apply]
  · fin_cases j <;> fin_cases w <;>
      simp [d2q4ReducedPinv_def, redRowEquiv_apply_inr, Matrix.one_apply]

/-- Equality between the abstract reflexive inverse `reducedMomentsPinv` of `d2q4MomentsMatrix`
and `d2q4ReducedPinv`. -/
theorem reducedMomentsPinv_d2q4 {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    reducedMomentsPinv (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrix a p) =
      d2q4ReducedPinv a p := by
  rw [d2q4MomentsMatrix_def, d2q4H_def, d2q4ReducedPinv_def]
  exact reducedMomentsPinv_eq_kronecker (by omega) (d2q4Vel a) (Matrix.of ![![1, 1, -1, -1]]) _
    (by simpa [d2q4MomentsMatrix_def, d2q4H_def] using isInvertibleMomentsMatrix_d2q4 ha p)
    (by simp [Fin.sum_univ_four]; ring)
    (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_four])
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_four])
    (fun i j ↦ by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · simp only [d2q4Vel_apply, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
        field_simp; ring
      · simp [Fin.sum_univ_four]
      · simp [Fin.sum_univ_four]
      · simp only [d2q4Vel_apply, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_ne_zero, ↓reduceIte]
        field_simp; ring)
    (fun l ↦ by fin_cases l; simp [Fin.sum_univ_four])
    (fun l j ↦ by fin_cases l; fin_cases j <;> simp [Fin.sum_univ_four])

/-- Horizontal Jin--Xin transport matrix `A₁` for the regularized `D2Q4` model when `a ≠ 0`. -/
theorem jinXinAdvMatrix_d2q4_zero {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    (jinXinAdvMatrix p (d2q4Vel a) (d2q4ReducedPinv a p) 0).reindex
        (redRowEquiv p) (redRowEquiv p) =
      Matrix.of ![![0, 1, 0], ![a ^ 2 / 2, 0, 0], ![0, 0, 0]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [d2q4ReducedPinv_def]
  exact jinXinAdvMatrix_kronecker (d2q4Vel a) _ 0 _
    (fun i₂ ↦ by
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
        simp only [d2q4Vel_apply, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp <;> ring)
    (fun i₂ ↦ by
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
        simp only [d2q4Vel_apply, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp <;> ring)
    (fun i₂ ↦ by fin_cases i₂ <;> simp [Fin.sum_univ_four])

/-- Vertical Jin--Xin transport matrix `A₂` for the regularized `D2Q4` model when `a ≠ 0`. -/
theorem jinXinAdvMatrix_d2q4_one {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    (jinXinAdvMatrix p (d2q4Vel a) (d2q4ReducedPinv a p) 1).reindex
        (redRowEquiv p) (redRowEquiv p) =
      Matrix.of ![![0, 0, 1], ![0, 0, 0], ![a ^ 2 / 2, 0, 0]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [d2q4ReducedPinv_def]
  exact jinXinAdvMatrix_kronecker (d2q4Vel a) _ 1 _
    (fun i₂ ↦ by
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
        simp only [d2q4Vel_apply, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp <;> ring)
    (fun i₂ ↦ by fin_cases i₂ <;> simp [Fin.sum_univ_four])
    (fun i₂ ↦ by
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
        simp only [d2q4Vel_apply, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp <;> ring)

/-- Componentwise Jin--Xin transport action `A₁ U_{x₁} + A₂ U_{x₂}` for the `D2Q4` model. -/
theorem jinXinAdvMatrix_d2q4_mulVec_add {a : ℝ} (ha : a ≠ 0) {p : ℕ}
    (Ux1 Ux2 : ReducedMomentRow 2 p → ℝ) :
    let A := jinXinAdvMatrix p (d2q4Vel a) (d2q4ReducedPinv a p)
    (∀ r : Fin p, (A 0 *ᵥ Ux1 + A 1 *ᵥ Ux2) (Sum.inl r) =
        Ux1 (Sum.inr (0, r)) + Ux2 (Sum.inr (1, r))) ∧
      (∀ r : Fin p, (A 0 *ᵥ Ux1 + A 1 *ᵥ Ux2) (Sum.inr (0, r)) =
        (a ^ 2 / 2) * Ux1 (Sum.inl r)) ∧
      (∀ r : Fin p, (A 0 *ᵥ Ux1 + A 1 *ᵥ Ux2) (Sum.inr (1, r)) =
        (a ^ 2 / 2) * Ux2 (Sum.inl r)) := by
  intro A
  have hA1 := jinXinAdvMatrix_d2q4_zero ha p; have hA2 := jinXinAdvMatrix_d2q4_one ha p
  have hA0 : ∀ row col, A 0 row col =
      (Matrix.of ![![0, 1, 0], ![a ^ 2 / 2, 0, 0], ![0, 0, 0]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)) (redRowEquiv p row) (redRowEquiv p col) := fun row col ↦ by
    rw [← hA1, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  have hA1' : ∀ row col, A 1 row col =
      (Matrix.of ![![0, 0, 1], ![0, 0, 0], ![a ^ 2 / 2, 0, 0]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)) (redRowEquiv p row) (redRowEquiv p col) := fun row col ↦ by
    rw [← hA2, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩ <;>
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_two, hA0, hA1']
      simp [Matrix.one_apply, redRowEquiv_apply_inl, redRowEquiv_apply_inr]

/-- Explicit pseudo-inverse `Q̄⁺` of the reduced `D2Q8` moments matrix. -/
noncomputable def d2q8ReducedPinv (a : ℝ) (p : ℕ) :
    Matrix (Fin 8 × Fin p) (ReducedMomentRow 2 p) ℝ :=
  (Matrix.of ![
      ![1 / 8, 1 / (6 * a), 0], ![1 / 8, 1 / (6 * a), 1 / (6 * a)],
      ![1 / 8, 0, 1 / (6 * a)], ![1 / 8, -(1 / (6 * a)), 1 / (6 * a)],
      ![1 / 8, -(1 / (6 * a)), 0], ![1 / 8, -(1 / (6 * a)), -(1 / (6 * a))],
      ![1 / 8, 0, -(1 / (6 * a))], ![1 / 8, 1 / (6 * a), -(1 / (6 * a))]] ⊗ₖ
    (1 : Matrix (Fin p) (Fin p) ℝ)).reindex (Equiv.refl _) (redRowEquiv p).symm

lemma d2q8ReducedPinv_def (a : ℝ) (p : ℕ) :
    d2q8ReducedPinv a p =
      (Matrix.of ![
          ![1 / 8, 1 / (6 * a), 0], ![1 / 8, 1 / (6 * a), 1 / (6 * a)],
          ![1 / 8, 0, 1 / (6 * a)], ![1 / 8, -(1 / (6 * a)), 1 / (6 * a)],
          ![1 / 8, -(1 / (6 * a)), 0], ![1 / 8, -(1 / (6 * a)), -(1 / (6 * a))],
          ![1 / 8, 0, -(1 / (6 * a))], ![1 / 8, 1 / (6 * a), -(1 / (6 * a))]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)).reindex (Equiv.refl _) (redRowEquiv p).symm := by rfl

@[simp, grind =]
lemma d2q8ReducedPinv_apply (a : ℝ) (p : ℕ) (w : Fin 8) (r : Fin p)
    (col : ReducedMomentRow 2 p) :
    d2q8ReducedPinv a p (w, r) col = match col with
      | Sum.inl c => if r = c then 1 / 8 else 0
      | Sum.inr (j, c) => if r = c then
          (if j = 0 then
              ![1 / (6 * a), 1 / (6 * a), 0, -(1 / (6 * a)),
                -(1 / (6 * a)), -(1 / (6 * a)), 0, 1 / (6 * a)] w
            else
              ![0, 1 / (6 * a), 1 / (6 * a), 1 / (6 * a),
                0, -(1 / (6 * a)), -(1 / (6 * a)), -(1 / (6 * a))] w) else 0 := by
  rcases col with c | ⟨j, c⟩
  · fin_cases w <;> simp [d2q8ReducedPinv_def, redRowEquiv_apply_inl, Matrix.one_apply]
  · fin_cases j <;> fin_cases w <;>
      simp [d2q8ReducedPinv_def, redRowEquiv_apply_inr, Matrix.one_apply]

/-- Equality between `reducedMomentsPinv` of `d2q8MomentsMatrix` and `d2q8ReducedPinv` when
`a ≠ 0`. -/
theorem reducedMomentsPinv_d2q8 {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    reducedMomentsPinv (by omega : 1 + 2 + 5 = 8) (d2q8MomentsMatrix a p) =
      d2q8ReducedPinv a p := by
  rw [d2q8MomentsMatrix_def, d2q8H_def, d2q8ReducedPinv_def]
  exact reducedMomentsPinv_eq_kronecker (by omega) (d2q8Vel a) (d2q8HZMat a) _
    (by simpa [d2q8MomentsMatrix_def, d2q8H_def] using isInvertibleMomentsMatrix_d2q8 ha p)
    (by simp [Fin.sum_univ_eight]; ring)
    (fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · simp only [Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]; ring
      · simp only [Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, one_ne_zero, ↓reduceIte]; ring)
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_eight])
    (fun i j ↦ by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · simp only [d2q8Vel_apply, Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
        field_simp; ring
      · simp only [d2q8Vel_apply, Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_ne_one,
          one_ne_zero, ↓reduceIte]
        field_simp; ring
      · simp only [d2q8Vel_apply, Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_ne_zero, ↓reduceIte]
        field_simp; ring
      · simp only [d2q8Vel_apply, Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_ne_zero, ↓reduceIte]
        field_simp; ring)
    (fun l ↦ by fin_cases l <;> simp [Fin.sum_univ_eight] <;> ring)
    (fun l j ↦ by fin_cases l <;> fin_cases j <;> simp [Fin.sum_univ_eight] <;> ring)

/-- Horizontal Jin--Xin transport matrix `A₁` for the regularized `D2Q8` model when `a ≠ 0`. -/
theorem jinXinAdvMatrix_d2q8_zero {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    (jinXinAdvMatrix p (d2q8Vel a) (d2q8ReducedPinv a p) 0).reindex
        (redRowEquiv p) (redRowEquiv p) =
      Matrix.of ![![0, 1, 0], ![3 * a ^ 2 / 4, 0, 0], ![0, 0, 0]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [d2q8ReducedPinv_def]
  exact jinXinAdvMatrix_kronecker (d2q8Vel a) _ 0 _
    (fun i₂ ↦ by
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
        simp only [d2q8Vel_apply, Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp <;> ring)
    (fun i₂ ↦ by
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
        simp only [d2q8Vel_apply, Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp <;> ring)
    (fun i₂ ↦ by
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
        simp only [d2q8Vel_apply, Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp <;> ring)

/-- Vertical Jin--Xin transport matrix `A₂` for the regularized `D2Q8` model when `a ≠ 0`. -/
theorem jinXinAdvMatrix_d2q8_one {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    (jinXinAdvMatrix p (d2q8Vel a) (d2q8ReducedPinv a p) 1).reindex
        (redRowEquiv p) (redRowEquiv p) =
      Matrix.of ![![0, 0, 1], ![0, 0, 0], ![3 * a ^ 2 / 4, 0, 0]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [d2q8ReducedPinv_def]
  exact jinXinAdvMatrix_kronecker (d2q8Vel a) _ 1 _
    (fun i₂ ↦ by
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
        simp only [d2q8Vel_apply, Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp <;> ring)
    (fun i₂ ↦ by
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
        simp only [d2q8Vel_apply, Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp <;> ring)
    (fun i₂ ↦ by
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
        simp only [d2q8Vel_apply, Fin.sum_univ_eight, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp <;> ring)

private lemma hasFDerivAt_d2q8Maxwellian_general {p : ℕ} (a : ℝ)
    {flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)} {u : Fin p → ℝ}
    (hf0 : DifferentiableAt ℝ (flux 0) u) (hf1 : DifferentiableAt ℝ (flux 1) u) :
    HasFDerivAt (d2q8Maxwellian a flux)
      (ContinuousLinearMap.pi fun ⟨l, r⟩ ↦
        let pr := ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) r
        let df0 := pr.comp (fderiv ℝ (flux 0) u); let df1 := pr.comp (fderiv ℝ (flux 1) u)
        let c := 1 / (6 * a)
        ![(1 / 8 : ℝ) • pr + c • df0 + (0 : ℝ) • df1,
          (1 / 8 : ℝ) • pr + c • df0 + c • df1,
          (1 / 8 : ℝ) • pr + (0 : ℝ) • df0 + c • df1,
          (1 / 8 : ℝ) • pr + (-c) • df0 + c • df1,
          (1 / 8 : ℝ) • pr + (-c) • df0 + (0 : ℝ) • df1,
          (1 / 8 : ℝ) • pr + (-c) • df0 + (-c) • df1,
          (1 / 8 : ℝ) • pr + (0 : ℝ) • df0 + (-c) • df1,
          (1 / 8 : ℝ) • pr + c • df0 + (-c) • df1] l) u := by
  rw [hasFDerivAt_pi]; intro ⟨l, r⟩
  let pr := ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) r
  have hdf0 := pr.hasFDerivAt.comp u hf0.hasFDerivAt
  have hdf1 := pr.hasFDerivAt.comp u hf1.hasFDerivAt
  fin_cases l <;> refine hasFDerivAt_comb2 _ _ _ r hdf0 hdf1 fun x ↦ ?_ <;> · simp [pr]; ring

/-- Exact `D2Q8` kinetic velocity Jacobian matrix `J_Λ = (3 a² / 4) I_{2p}` whenever `flux 0`,
`flux 1` are differentiable at `u`. -/
theorem jVelMatrix_d2q8 {p : ℕ} (a : ℝ)
    {flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)} {u : Fin p → ℝ}
    (hf0 : DifferentiableAt ℝ (flux 0) u) (hf1 : DifferentiableAt ℝ (flux 1) u) :
    jVelMatrix (d2q8Vel a) (d2q8Maxwellian a flux) u =
      (3 * a ^ 2 / 4) • (1 : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ) := by
  have hDiffM := hasFDerivAt_d2q8Maxwellian_general a hf0 hf1
  ext ⟨i, r⟩ ⟨j, c⟩
  rw [jVelMatrix_entry_eq_sum]
  have hblk : ∀ l : Fin 8, maxwellianBlock (d2q8Maxwellian a flux) u l r c =
      (fderiv ℝ (d2q8Maxwellian a flux) u (Pi.single c 1)) (l, r) := fun l ↦ by
    rw [maxwellianBlock_apply, maxwellianJacobian_apply]
  simp_rw [hblk, hDiffM.fderiv, ContinuousLinearMap.pi_apply, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;> by_cases hrc : r = c <;> simp [hrc, eq_comm] <;> ring

/-- Characteristic polynomial of the `D2Q4` Jin--Xin transport matrix `A_i` for `a ≠ 0`:
`(X (X - a / √2) (X + a / √2))ᵖ`. -/
theorem charpoly_jinXinAdvMatrix_d2q4 {a : ℝ} (ha : a ≠ 0) (p : ℕ) (i : Fin 2) :
    (jinXinAdvMatrix p (d2q4Vel a) (d2q4ReducedPinv a p) i).charpoly =
      (X * (X - C (a / √2)) * (X + C (a / √2))) ^ p := by
  have hsq : a / √2 * (a / √2) = a ^ 2 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), ← sq]
  rw [← Matrix.charpoly_reindex (redRowEquiv p)]
  fin_cases i <;> dsimp
  · change ((jinXinAdvMatrix p (d2q4Vel a) (d2q4ReducedPinv a p) 0).reindex
        (redRowEquiv p) (redRowEquiv p)).charpoly = _
    rw [jinXinAdvMatrix_d2q4_zero ha p, charpoly_kronecker_one]
    congr 1; rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, charmatrix_apply_eq, of_apply,
      cons_val', cons_val_zero, cons_val_fin_one, map_zero, sub_zero, cons_val_one, cons_val, ne_eq,
      Fin.reduceEq, not_false_eq_true, charmatrix_apply_ne, neg_zero, mul_zero, zero_ne_one,
      map_one, one_ne_zero, mul_neg, neg_mul, one_mul, neg_neg, add_zero, zero_mul]
    rw [← hsq, Polynomial.C_mul]; ring
  · change ((jinXinAdvMatrix p (d2q4Vel a) (d2q4ReducedPinv a p) 1).reindex
        (redRowEquiv p) (redRowEquiv p)).charpoly = _
    rw [jinXinAdvMatrix_d2q4_one ha p, charpoly_kronecker_one]
    congr 1; rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, charmatrix_apply_eq, of_apply,
      cons_val', cons_val_zero, cons_val_fin_one, map_zero, sub_zero, cons_val_one, cons_val, ne_eq,
      Fin.reduceEq, not_false_eq_true, charmatrix_apply_ne, neg_zero, mul_zero, zero_ne_one,
      one_ne_zero, zero_mul, mul_neg, add_zero, map_one, neg_mul, one_mul, X_mul_C, neg_neg]
    rw [← hsq, Polynomial.C_mul]; ring

/-- Exact eigenvalues `{0, ± a / √2}` of the `D2Q4` Jin--Xin transport matrix `A_i` when `a ≠ 0`
and `0 < p`. -/
theorem spectrum_jinXinAdvMatrix_d2q4 {a : ℝ} (ha : a ≠ 0) {p : ℕ} (hp : 0 < p)
    (i : Fin 2) (μ : ℝ) :
    μ ∈ spectrum ℝ (jinXinAdvMatrix p (d2q4Vel a) (d2q4ReducedPinv a p) i) ↔
      μ = 0 ∨ μ = a / √2 ∨ μ = -(a / √2) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_jinXinAdvMatrix_d2q4 ha p i, Polynomial.eval_pow, pow_eq_zero_iff hp.ne']
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- Characteristic polynomial of the `D2Q4` kinetic velocity matrix `Λ_i`:
`(X² (X - a) (X + a))ᵖ`. -/
theorem charpoly_kineticVelMatrix_d2q4 (a : ℝ) (p : ℕ) (i : Fin 2) :
    (kineticVelMatrix p (d2q4Vel a i)).charpoly = (X ^ 2 * (X - C a) * (X + C a)) ^ p := by
  rw [kineticVelMatrix_def, charpoly_kronecker_one, Matrix.charpoly_diagonal, Fin.prod_univ_four]
  congr 1; fin_cases i <;> simp [sub_neg_eq_add] <;> ring

/-- Exact eigenvalues `{0, ± a}` of the `D2Q4` kinetic velocity matrix `Λ_i` when `0 < p`. -/
theorem spectrum_kineticVelMatrix_d2q4 (a : ℝ) {p : ℕ} (hp : 0 < p) (i : Fin 2) (μ : ℝ) :
    μ ∈ spectrum ℝ (kineticVelMatrix p (d2q4Vel a i)) ↔ μ = 0 ∨ μ = a ∨ μ = -a := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_kineticVelMatrix_d2q4 a p i, Polynomial.eval_pow, pow_eq_zero_iff hp.ne']
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
    sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

end JinXinModels

end Papers.arxiv_2312_16323
