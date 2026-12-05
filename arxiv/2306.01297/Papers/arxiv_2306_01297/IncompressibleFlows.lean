module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Nonlinear Boundary
   Conditions for Initial Boundary Value Problems with Applications in Computational Fluid
   Dynamics", arXiv:2306.01297, https://arxiv.org/abs/2306.01297, DOI:
   https://doi.org/10.1016/j.jcp.2023.112685. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01297.EnergyMethod
public import Papers.arxiv_2306_01297.ViscousEnergyMethod
public import Papers.arxiv_2306_01297.NonlinearBoundaryTheory

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# 2D Incompressible Euler and Navier–Stokes Nonlinear Boundary Conditions

Formalizes Subsections 6.1 (`Eulerex`), 6.4 (`NSex`), and Section 7 (`sec:open_q_number` Remark)
of Jan Nordström, "Nonlinear Boundary Conditions for Initial Boundary Value Problems with
Applications in Computational Fluid Dynamics" (`arXiv:2306.01297v2`, `BC_CFD_NEW_VISC_V10.tex`):
skew-symmetric 2D IEE split system, boundary rotation and congruence diagonalization, inflow
Dirichlet (`R = (-1, 0)ᵀ`) and outflow characteristic bounds, alternative nonnegative-pressure
variables, 2D INSE viscous `6 × 6` block diagonalization, `4 × 4` rank-deficiency reduction,
inflow/outflow bounds, and continuous IBVP energy bridges with a unit-disk shear-flow witness.

## Source correspondence

* `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`): Subsection 6.1 (`Eulerex`, Example 6.1,
  Example 6.2 `IEE_inflow_ex`), Subsection 6.4 (`NSex`, Eq. (6.31) `matrix-vector_lower`), and
  Section 7 (`sec:open_q_number` Remark).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2306_01297

open Filter Matrix MeasureTheory Set TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Interval

section Helpers

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma diag_isUnit {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

private lemma diag_inv_eq {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases h : i = j
    · subst h; simp [hd i]
    · simp [h]

private lemma strongR_zero_mat (m n : ℕ) : StrongRCondition (0 : Matrix (Fin m) (Fin n) ℝ) := by
  rw [strongRCondition_iff, Matrix.transpose_zero, Matrix.zero_mul, sub_zero]
  exact (Matrix.posDef_diagonal_iff (d := fun _ : Fin n ↦ (1 : ℝ))).mpr fun _ ↦ one_pos

private lemma sCondition_zero_R {m n q : ℕ} {S : Matrix (Fin m) (Fin q) ℝ}
    (hS : (1 - Sᵀ * S).PosSemidef) : SCondition (0 : Matrix (Fin m) (Fin n) ℝ) S := by
  rw [sCondition_iff]
  simpa [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero] using hS

private lemma weakR_of_mul_eq_one {m n : ℕ} [NeZero n] {R : Matrix (Fin m) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) : 1 - Rᵀ * R = 0 ∧ WeakRCondition R ∧ ¬ StrongRCondition R := by
  have hzero : 1 - Rᵀ * R = 0 := by rw [hR, sub_self]
  refine ⟨hzero, by rw [weakRCondition_iff, hzero]; exact Matrix.PosSemidef.zero, fun hpd ↦ ?_⟩
  rw [strongRCondition_iff, hzero] at hpd
  have hpos := hpd.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ)) (by simp [funext_iff])
  simp at hpos

private lemma inflow_weak_of_split {mPos mNeg : ℕ} [NeZero mPos]
    {lamPos : Fin mPos → ℝ} {lamNeg : Fin mNeg → ℝ} {wPos : Fin mPos → ℝ} {wNeg : Fin mNeg → ℝ}
    {R : Matrix (Fin mNeg) (Fin mPos) ℝ} {B : ℝ}
    (hPos : ∀ i, 0 ≤ lamPos i) (hNeg : ∀ j, lamNeg j ≤ 0)
    (hsplit : B = wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) +
      wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg)) (hR : Rᵀ * R = 1) :
    (1 - Rᵀ * R = 0 ∧ WeakRCondition R ∧ ¬ StrongRCondition R) ∧
      0 ≤ B + weakBCPenalty lamPos lamNeg R (0 : Matrix (Fin mNeg) (Fin 0) ℝ) wPos wNeg 0 := by
  have hRcond := weakR_of_mul_eq_one hR
  have hweak := genBC_weak_homogeneous hPos hNeg hRcond.2.1 wPos wNeg
  rw [← hsplit] at hweak
  exact ⟨hRcond, by simpa [weakBCPenalty_def] using hweak⟩

private lemma outflow_bounds_of_split {mPos mNeg q : ℕ}
    {lamPos : Fin mPos → ℝ} {lamNeg : Fin mNeg → ℝ} {wPos : Fin mPos → ℝ} {wNeg : Fin mNeg → ℝ}
    {B : ℝ} (hPos : ∀ i, 0 ≤ lamPos i) (hNeg : ∀ j, lamNeg j ≤ 0)
    (hsplit : B = wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) +
      wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg))
    {S : Matrix (Fin mNeg) (Fin q) ℝ} (hS : (1 - Sᵀ * S).PosSemidef) (g : Fin q → ℝ) :
    (StrongRCondition (0 : Matrix (Fin mNeg) (Fin mPos) ℝ) ∧
        SCondition (0 : Matrix (Fin mNeg) (Fin mPos) ℝ) S) ∧
      (sqrtDiagMat (-lamNeg) *ᵥ wNeg =
          (0 : Matrix (Fin mNeg) (Fin mPos) ℝ) *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) + S *ᵥ g →
        -(g ⬝ᵥ g) ≤ B) ∧
      -(g ⬝ᵥ g) ≤ B + weakBCPenalty lamPos lamNeg 0 S wPos wNeg g := by
  have hR := strongR_zero_mat mNeg mPos
  have hSC := sCondition_zero_R (n := mPos) hS
  refine ⟨⟨hR, hSC⟩, fun hbc ↦ ?_, ?_⟩
  · rw [hsplit]; exact genBC_strong_inhomogeneous hPos hNeg hR hSC wPos wNeg g hbc
  · rw [hsplit, weakBCPenalty_def]; exact genBC_weak_inhomogeneous hPos hNeg hR hSC wPos wNeg g

private lemma inv_neg_sqrt_eq {u_n : ℝ} (hu : u_n < 0) :
    Real.sqrt (-1 / u_n) = 1 / Real.sqrt (-u_n) ∧
      Real.sqrt (-(1 / u_n)) = 1 / Real.sqrt (-u_n) := by
  have h1 : -1 / u_n = (-u_n)⁻¹ := by field_simp [hu.ne]
  have h2 : -(1 / u_n) = (-u_n)⁻¹ := by field_simp [hu.ne]
  rw [h1, h2, Real.sqrt_inv, one_div]; exact ⟨rfl, rfl⟩

private lemma sqrt_neg_neg_inv {u_n : ℝ} : Real.sqrt (-(-1 / u_n)) = 1 / Real.sqrt u_n := by
  rw [show -(-1 / u_n) = u_n⁻¹ by ring, Real.sqrt_inv, one_div]

private lemma contDiff_inv2_coord (k : Fin 3) :
    ContDiff ℝ 1 (fun v : Fin 3 → ℝ ↦ (2 : ℝ)⁻¹ * v k) :=
  contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff

private lemma spacePartial_zero_of_only_y1 {g : ℝ → Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ g (x 1)) : spacePartial 0 (fun y ↦ g (y 1)) x = 0 := by
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hL1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) L1 x := L1.hasFDerivAt
  have h1 : L1 (EuclideanSpace.single (0 : Fin 2) 1) = 0 := by simp [L1]
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 1))
      ((fderiv ℝ g (x 1)).comp L1) x := hg.hasFDerivAt.comp x hL1
  rw [spacePartial_apply, hcomp.fderiv]; simp [h1]

end Helpers

/-! ### 1. 2D Incompressible Euler Equations: Split Form and Boundary Diagonalization -/

section IncompressibleEuler

/-- Energy semi-norm diagonal matrix `diag(1, 1, 0)` for 2D incompressible flow. -/
def ieeP : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
theorem ieeP_def : ieeP = Matrix.diagonal ![1, 1, 0] := rfl
/-- First flux matrix `A(U)` for the 2D incompressible Euler equations. -/
def ieeA (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![U 0, 0, 1], ![0, U 0, 0], ![1, 0, 0] ]
theorem ieeA_def (U : Fin 3 → ℝ) :
    ieeA U = Matrix.of ![![U 0, 0, 1], ![0, U 0, 0], ![1, 0, 0] ] := rfl
/-- Second flux matrix `B(U)` for the 2D incompressible Euler equations. -/
def ieeB (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![U 1, 0, 0], ![0, U 1, 1], ![0, 1, 0] ]
theorem ieeB_def (U : Fin 3 → ℝ) :
    ieeB U = Matrix.of ![![U 1, 0, 0], ![0, U 1, 1], ![0, 1, 0] ] := rfl
/-- Scaled first split flux matrix `(1 / 2) • ieeA U`. -/
def ieeFluxA (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • ieeA U
theorem ieeFluxA_def (U : Fin 3 → ℝ) : ieeFluxA U = (1 / 2 : ℝ) • ieeA U := rfl
/-- Scaled second split flux matrix `(1 / 2) • ieeB U`. -/
def ieeFluxB (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • ieeB U
theorem ieeFluxB_def (U : Fin 3 → ℝ) : ieeFluxB U = (1 / 2 : ℝ) • ieeB U := rfl
/-- Split flux family `(ieeFluxA, ieeFluxB)` indexed by `Fin 2`. -/
def ieeFlux : Fin 2 → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := ![ieeFluxA, ieeFluxB]
theorem ieeFlux_def : ieeFlux = ![ieeFluxA, ieeFluxB] := rfl

/-- Symmetry of `ieeP`. -/
theorem ieeP_isSymm : ieeP.IsSymm := Matrix.isSymm_diagonal _
/-- Positive semidefiniteness of `ieeP`. -/
theorem ieeP_posSemidef : ieeP.PosSemidef :=
  (Matrix.posSemidef_diagonal_iff (d := ![1, 1, (0 : ℝ)])).mpr fun i ↦ by fin_cases i <;> norm_num
/-- Symmetry of `ieeA U` for all states `U`. -/
theorem ieeA_isSymm (U : Fin 3 → ℝ) : (ieeA U).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ieeA_def]
/-- Symmetry of `ieeB U` for all states `U`. -/
theorem ieeB_isSymm (U : Fin 3 → ℝ) : (ieeB U).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ieeB_def]

/-- The 2D incompressible Euler split-form system satisfies `IsSkewSymmetricSystem`. -/
theorem ieeFlux_isSkewSymmetricSystem : IsSkewSymmetricSystem ieeFlux ieeFlux (fun _ ↦ 0) := by
  rw [isSkewSymmetricSystem_iff]; refine ⟨fun i v ↦ ?_, fun _ ↦ by simp⟩
  fin_cases i
  · simp [ieeFlux_def, ieeFluxA_def, Matrix.transpose_smul, (ieeA_isSymm v).eq]
  · simp [ieeFlux_def, ieeFluxB_def, Matrix.transpose_smul, (ieeB_isSymm v).eq]

/-- Entrywise `C¹` smoothness of the split flux matrices `ieeFlux`. -/
theorem ieeFlux_contDiff (i : Fin 2) (a b : Fin 3) : ContDiff ℝ 1 (fun v ↦ ieeFlux i v a b) := by
  fin_cases i <;> (fin_cases a <;> fin_cases b <;>
    simp [ieeFlux_def, ieeFluxA_def, ieeFluxB_def, ieeA_def, ieeB_def, one_div,
      contDiff_const, contDiff_inv2_coord])

/-- Normal-tangential boundary matrix `Ã` for 2D incompressible flow. -/
def ieeBoundaryMat (u_n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![u_n, 0, 1], ![0, u_n, 0], ![1, 0, 0] ]
theorem ieeBoundaryMat_def (u_n : ℝ) :
    ieeBoundaryMat u_n = Matrix.of ![![u_n, 0, 1], ![0, u_n, 0], ![1, 0, 0] ] := rfl
/-- Symmetry of `ieeBoundaryMat u_n`. -/
theorem ieeBoundaryMat_isSymm (u_n : ℝ) : (ieeBoundaryMat u_n).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ieeBoundaryMat_def]
/-- Inverse congruence matrix `T⁻¹` mapping `(u_n, u_τ, p)ᵀ` to rotated variables `W`. -/
def ieeTInv (u_n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 1 / u_n], ![0, 1, 0], ![0, 0, 1] ]
theorem ieeTInv_def (u_n : ℝ) :
    ieeTInv u_n = Matrix.of ![![1, 0, 1 / u_n], ![0, 1, 0], ![0, 0, 1] ] := rfl
/-- Congruence transformation matrix `T` diagonalizing `ieeBoundaryMat u_n`. -/
def ieeT (u_n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, -1 / u_n], ![0, 1, 0], ![0, 0, 1] ]
theorem ieeT_def (u_n : ℝ) :
    ieeT u_n = Matrix.of ![![1, 0, -1 / u_n], ![0, 1, 0], ![0, 0, 1] ] := rfl
/-- Rotated characteristic vector `W = (u_n + p / u_n, u_τ, p)ᵀ` for 2D IEE. -/
def ieeW (u_n u_τ p : ℝ) : Fin 3 → ℝ := ![u_n + p / u_n, u_τ, p]
theorem ieeW_def (u_n u_τ p : ℝ) : ieeW u_n u_τ p = ![u_n + p / u_n, u_τ, p] := rfl
/-- Diagonal eigenvalue vector `(u_n, u_n, -1 / u_n)` for rotated 2D IEE. -/
def ieeLambda (u_n : ℝ) : Fin 3 → ℝ := ![u_n, u_n, -1 / u_n]
theorem ieeLambda_def (u_n : ℝ) : ieeLambda u_n = ![u_n, u_n, -1 / u_n] := rfl

/-- Unit-normal rotation identity `Uᵀ (n₁ A + n₂ B) U = U_nᵀ Ã U_n` and its `1/2` split match. -/
theorem iee_boundary_rotation_identity (u v p n₁ n₂ : ℝ) (hn : n₁ ^ 2 + n₂ ^ 2 = 1) :
    let U : Fin 3 → ℝ := ![u, v, p]
    let u_n := n₁ * u + n₂ * v; let u_τ := -n₂ * u + n₁ * v; let U_n : Fin 3 → ℝ := ![u_n, u_τ, p]
    U ⬝ᵥ ((n₁ • ieeA U + n₂ • ieeB U) *ᵥ U) = U_n ⬝ᵥ (ieeBoundaryMat u_n *ᵥ U_n) ∧
      U ⬝ᵥ (normalCoeffMat ieeFlux U (WithLp.toLp 2 ![n₁, n₂]) *ᵥ U) =
        (1 / 2 : ℝ) * (U_n ⬝ᵥ (ieeBoundaryMat u_n *ᵥ U_n)) := by
  dsimp only
  have hfull : ![u, v, p] ⬝ᵥ ((n₁ • ieeA ![u, v, p] + n₂ • ieeB ![u, v, p]) *ᵥ ![u, v, p]) =
      ![n₁ * u + n₂ * v, -n₂ * u + n₁ * v, p] ⬝ᵥ
        (ieeBoundaryMat (n₁ * u + n₂ * v) *ᵥ ![n₁ * u + n₂ * v, -n₂ * u + n₁ * v, p]) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ieeA_def, ieeB_def, ieeBoundaryMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -(n₁ * u + n₂ * v) * (u ^ 2 + v ^ 2) * hn
  refine ⟨hfull, ?_⟩
  rw [normalCoeffMat_def, Fin.sum_univ_two]
  have hflux : (WithLp.toLp 2 ![n₁, n₂] : EuclideanSpace ℝ (Fin 2)) 0 • ieeFlux 0 ![u, v, p] +
      (WithLp.toLp 2 ![n₁, n₂] : EuclideanSpace ℝ (Fin 2)) 1 • ieeFlux 1 ![u, v, p] =
      (1 / 2 : ℝ) • (n₁ • ieeA ![u, v, p] + n₂ • ieeB ![u, v, p]) := by
    simp [ieeFlux_def, ieeFluxA_def, ieeFluxB_def, smul_add, smul_smul, mul_comm]
  rw [hflux, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hfull]

/-- Invertibility and explicit inverse `(ieeT u_n)⁻¹ = ieeTInv u_n`. -/
theorem ieeT_inv_eq (u_n : ℝ) : IsUnit (ieeT u_n) ∧ (ieeT u_n)⁻¹ = ieeTInv u_n := by
  have hmul : ieeTInv u_n * ieeT u_n = 1 := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [ieeTInv_def, ieeT_def, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte] <;> ring
  have hdet : (ieeT u_n).det = 1 := by rw [ieeT_def, Matrix.det_fin_three]; simp
  exact ⟨by rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact isUnit_one, Matrix.inv_eq_left_inv hmul⟩

/-- Congruence diagonalization `Tᵀ Ã T = diag(Λ)` and quadratic-form match when `u_n ≠ 0`. -/
theorem iee_congruence_diagonalization {u_n : ℝ} (hu : u_n ≠ 0) (u_τ p : ℝ) :
    (ieeT u_n)ᵀ * ieeBoundaryMat u_n * ieeT u_n = Matrix.diagonal (ieeLambda u_n) ∧
      ieeTInv u_n * ieeT u_n = 1 ∧ ieeTInv u_n *ᵥ ![u_n, u_τ, p] = ieeW u_n u_τ p ∧
      ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) =
        ieeW u_n u_τ p ⬝ᵥ (Matrix.diagonal (ieeLambda u_n) *ᵥ ieeW u_n u_τ p) := by
  have hdiag : (ieeT u_n)ᵀ * ieeBoundaryMat u_n * ieeT u_n = Matrix.diagonal (ieeLambda u_n) := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [ieeT_def, ieeBoundaryMat_def, ieeLambda_def, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hu] <;> ring
  have hinv : ieeTInv u_n * ieeT u_n = 1 := by
    rw [← (ieeT_inv_eq u_n).2]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (ieeT_inv_eq u_n).1)
  have hW : ieeTInv u_n *ᵥ ![u_n, u_τ, p] = ieeW u_n u_τ p := by
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [ieeTInv_def, ieeW_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> ring
  have hq : ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) =
      ieeW u_n u_τ p ⬝ᵥ (Matrix.diagonal (ieeLambda u_n) *ᵥ ieeW u_n u_τ p) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ieeBoundaryMat_def, ieeW_def,
      ieeLambda_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hu]; ring
  exact ⟨hdiag, hinv, hW, hq⟩

end IncompressibleEuler

/-! ### 2. 2D IEE Inflow, Outflow, and Alternative Variable Formulations -/

section EulerExamples

/-- Ingoing rotated variables `W⁻ = (u_n + p / u_n, u_τ)ᵀ` at 2D IEE inflow (`u_n < 0`). -/
def ieeInflowWMinus (u_n u_τ p : ℝ) : Fin 2 → ℝ := ![u_n + p / u_n, u_τ]
theorem ieeInflowWMinus_def (u_n u_τ p : ℝ) :
    ieeInflowWMinus u_n u_τ p = ![u_n + p / u_n, u_τ] := rfl
/-- Negative eigenvalues `Λ⁻ = (u_n, u_n)` at 2D IEE inflow (`u_n < 0`). -/
def ieeInflowLambdaMinus (u_n : ℝ) : Fin 2 → ℝ := ![u_n, u_n]
theorem ieeInflowLambdaMinus_def (u_n : ℝ) : ieeInflowLambdaMinus u_n = ![u_n, u_n] := rfl
/-- Outgoing rotated variable `W⁺ = (p)` at 2D IEE inflow (`u_n < 0`). -/
def ieeInflowWPlus (p : ℝ) : Fin 1 → ℝ := ![p]
theorem ieeInflowWPlus_def (p : ℝ) : ieeInflowWPlus p = ![p] := rfl
/-- Positive eigenvalue `Λ⁺ = (-1 / u_n)` at 2D IEE inflow (`u_n < 0`). -/
def ieeInflowLambdaPlus (u_n : ℝ) : Fin 1 → ℝ := ![-1 / u_n]
theorem ieeInflowLambdaPlus_def (u_n : ℝ) : ieeInflowLambdaPlus u_n = ![-1 / u_n] := rfl
/-- Repaired inflow boundary coupling matrix `R = (-1, 0)ᵀ` cancelling pressure `p`. -/
def ieeInflowR : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-1], ![0] ]
theorem ieeInflowR_def : ieeInflowR = Matrix.of ![![-1], ![0] ] := rfl
/-- Outgoing rotated variables `W⁺ = (u_n + p / u_n, u_τ)ᵀ` at 2D IEE outflow (`u_n > 0`). -/
def ieeOutflowWPlus (u_n u_τ p : ℝ) : Fin 2 → ℝ := ![u_n + p / u_n, u_τ]
theorem ieeOutflowWPlus_def (u_n u_τ p : ℝ) :
    ieeOutflowWPlus u_n u_τ p = ![u_n + p / u_n, u_τ] := rfl
/-- Positive eigenvalues `Λ⁺ = (u_n, u_n)` at 2D IEE outflow (`u_n > 0`). -/
def ieeOutflowLambdaPlus (u_n : ℝ) : Fin 2 → ℝ := ![u_n, u_n]
theorem ieeOutflowLambdaPlus_def (u_n : ℝ) : ieeOutflowLambdaPlus u_n = ![u_n, u_n] := rfl
/-- Ingoing rotated variable `W⁻ = (p)` at 2D IEE outflow (`u_n > 0`). -/
def ieeOutflowWMinus (p : ℝ) : Fin 1 → ℝ := ![p]
theorem ieeOutflowWMinus_def (p : ℝ) : ieeOutflowWMinus p = ![p] := rfl
/-- Negative eigenvalue `Λ⁻ = (-1 / u_n)` at 2D IEE outflow (`u_n > 0`). -/
def ieeOutflowLambdaMinus (u_n : ℝ) : Fin 1 → ℝ := ![-1 / u_n]
theorem ieeOutflowLambdaMinus_def (u_n : ℝ) : ieeOutflowLambdaMinus u_n = ![-1 / u_n] := rfl
/-- Zero coupling matrix `R = (0, 0)` for the characteristic pressure outflow condition. -/
def ieeOutflowR : Matrix (Fin 1) (Fin 2) ℝ := 0
theorem ieeOutflowR_def : ieeOutflowR = (0 : Matrix (Fin 1) (Fin 2) ℝ) := rfl

private lemma iee_split_quad {u_n : ℝ} (hu : u_n ≠ 0) (u_τ p : ℝ) :
    ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) =
      ![u_n + p / u_n, u_τ] ⬝ᵥ (Matrix.diagonal ![u_n, u_n] *ᵥ ![u_n + p / u_n, u_τ]) +
        ![p] ⬝ᵥ (Matrix.diagonal ![-1 / u_n] *ᵥ ![p]) := by
  rw [(iee_congruence_diagonalization hu u_τ p).2.2.2]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.sum_univ_one, ieeW_def, ieeLambda_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma ieeInflow_sign {u_n : ℝ} (hu : u_n < 0) :
    (∀ i : Fin 1, 0 ≤ ieeInflowLambdaPlus u_n i) ∧
      (∀ j : Fin 2, ieeInflowLambdaMinus u_n j ≤ 0) :=
  ⟨fun i ↦ by
     fin_cases i; rw [ieeInflowLambdaPlus_def]; exact div_nonneg_of_nonpos (by norm_num) hu.le,
   fun j ↦ by fin_cases j <;> simp [ieeInflowLambdaMinus_def, hu.le]⟩

/-- Repaired 2D IEE inflow Dirichlet boundary formulation (`u_n < 0`): `R = (-1, 0)ᵀ` cancels
pressure `p` identically, satisfies `1 - Rᵀ R = 0` (`WeakRCondition`, not `StrongRCondition`),
and yields the weak homogeneous bound. -/
theorem iee_inflow_dirichlet_repaired {u_n : ℝ} (hu : u_n < 0) (u_τ p : ℝ) :
    ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) =
        ieeInflowWPlus p ⬝ᵥ (Matrix.diagonal (ieeInflowLambdaPlus u_n) *ᵥ ieeInflowWPlus p) +
          ieeInflowWMinus u_n u_τ p ⬝ᵥ
            (Matrix.diagonal (ieeInflowLambdaMinus u_n) *ᵥ ieeInflowWMinus u_n u_τ p) ∧
      sqrtDiagMat (-ieeInflowLambdaMinus u_n) *ᵥ ieeInflowWMinus u_n u_τ p -
          ieeInflowR *ᵥ (sqrtDiagMat (ieeInflowLambdaPlus u_n) *ᵥ ieeInflowWPlus p) =
        ![Real.sqrt (-u_n) * u_n, Real.sqrt (-u_n) * u_τ] ∧
      (1 - ieeInflowRᵀ * ieeInflowR = 0 ∧
        WeakRCondition ieeInflowR ∧ ¬ StrongRCondition ieeInflowR) ∧
      0 ≤ ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) +
        weakBCPenalty (ieeInflowLambdaPlus u_n) (ieeInflowLambdaMinus u_n)
          ieeInflowR (0 : Matrix (Fin 2) (Fin 0) ℝ)
          (ieeInflowWPlus p) (ieeInflowWMinus u_n u_τ p) 0 := by
  have hsplit : ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) =
      ieeInflowWPlus p ⬝ᵥ (Matrix.diagonal (ieeInflowLambdaPlus u_n) *ᵥ ieeInflowWPlus p) +
        ieeInflowWMinus u_n u_τ p ⬝ᵥ
          (Matrix.diagonal (ieeInflowLambdaMinus u_n) *ᵥ ieeInflowWMinus u_n u_τ p) :=
    (iee_split_quad hu.ne u_τ p).trans (add_comm _ _)
  have hRmul : ieeInflowRᵀ * ieeInflowR = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [ieeInflowR_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hcancel : sqrtDiagMat (-ieeInflowLambdaMinus u_n) *ᵥ ieeInflowWMinus u_n u_τ p -
      ieeInflowR *ᵥ (sqrtDiagMat (ieeInflowLambdaPlus u_n) *ᵥ ieeInflowWPlus p) =
      ![Real.sqrt (-u_n) * u_n, Real.sqrt (-u_n) * u_τ] := by
    have hsqrt_inv : Real.sqrt (-1 / u_n) = (Real.sqrt (-u_n))⁻¹ := by
      simpa [one_div] using (inv_neg_sqrt_eq hu).1
    have hpos_neg : 0 < -u_n := neg_pos.mpr hu
    have hsq : Real.sqrt (-u_n) ^ 2 = -u_n := Real.sq_sqrt hpos_neg.le
    have hne : Real.sqrt (-u_n) ≠ 0 := (Real.sqrt_pos.mpr hpos_neg).ne'
    have hd1 : sqrtDiagMat (-ieeInflowLambdaMinus u_n) *ᵥ ieeInflowWMinus u_n u_τ p =
        ![Real.sqrt (-u_n) * (u_n + p / u_n), Real.sqrt (-u_n) * u_τ] := by
      ext i; rcases fin2_cases i with rfl | rfl <;>
        simp [sqrtDiagMat_def, Matrix.mulVec_diagonal, ieeInflowLambdaMinus_def,
          ieeInflowWMinus_def]
    have hd2 : sqrtDiagMat (ieeInflowLambdaPlus u_n) *ᵥ ieeInflowWPlus p =
        ![(Real.sqrt (-u_n))⁻¹ * p] := by
      ext i; fin_cases i
      simp [sqrtDiagMat_def, Matrix.mulVec_diagonal, ieeInflowLambdaPlus_def, ieeInflowWPlus_def,
        hsqrt_inv]
    rw [hd1, hd2]; ext i; rcases fin2_cases i with rfl | rfl <;>
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, ieeInflowR_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · have hterm : Real.sqrt (-u_n) * (p / u_n) + (Real.sqrt (-u_n))⁻¹ * p = 0 := by
        field_simp [hu.ne, hne]; rw [hsq]; ring
      linarith
    · ring
  have ⟨hPos, hNeg⟩ := ieeInflow_sign hu
  exact ⟨hsplit, hcancel, inflow_weak_of_split hPos hNeg hsplit hRmul⟩

/-- Strong homogeneous 2D IEE inflow bound via `WeakRCondition ieeInflowR`. -/
theorem iee_inflow_strong_homogeneous {u_n : ℝ} (hu : u_n < 0)
    (wPos : Fin 1 → ℝ) (wNeg : Fin 2 → ℝ)
    (hbc : sqrtDiagMat (-ieeInflowLambdaMinus u_n) *ᵥ wNeg =
      ieeInflowR *ᵥ (sqrtDiagMat (ieeInflowLambdaPlus u_n) *ᵥ wPos)) :
    0 ≤ wPos ⬝ᵥ (Matrix.diagonal (ieeInflowLambdaPlus u_n) *ᵥ wPos) +
      wNeg ⬝ᵥ (Matrix.diagonal (ieeInflowLambdaMinus u_n) *ᵥ wNeg) := by
  have hRmul : ieeInflowRᵀ * ieeInflowR = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [ieeInflowR_def, Matrix.mul_apply, Fin.sum_univ_two]
  have ⟨hPos, hNeg⟩ := ieeInflow_sign hu
  exact genBC_strong_homogeneous hPos hNeg (weakR_of_mul_eq_one hRmul).2.1 wPos wNeg hbc

/-- Strong and weak inhomogeneous 2D IEE outflow pressure boundary bounds (`u_n > 0`). -/
theorem iee_outflow_characteristic {u_n : ℝ} (hu : 0 < u_n) (u_τ p : ℝ)
    {q : ℕ} (S : Matrix (Fin 1) (Fin q) ℝ) (hS : (1 - Sᵀ * S).PosSemidef) (g : Fin q → ℝ) :
    (StrongRCondition ieeOutflowR ∧ SCondition ieeOutflowR S) ∧
      ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) =
        ieeOutflowWPlus u_n u_τ p ⬝ᵥ
            (Matrix.diagonal (ieeOutflowLambdaPlus u_n) *ᵥ ieeOutflowWPlus u_n u_τ p) +
          ieeOutflowWMinus p ⬝ᵥ
            (Matrix.diagonal (ieeOutflowLambdaMinus u_n) *ᵥ ieeOutflowWMinus p) ∧
      sqrtDiagMat (-ieeOutflowLambdaMinus u_n) = Matrix.diagonal ![1 / Real.sqrt u_n] ∧
      (sqrtDiagMat (-ieeOutflowLambdaMinus u_n) *ᵥ ieeOutflowWMinus p =
          ieeOutflowR *ᵥ (sqrtDiagMat (ieeOutflowLambdaPlus u_n) *ᵥ ieeOutflowWPlus u_n u_τ p) +
            S *ᵥ g →
        -(g ⬝ᵥ g) ≤ ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p])) ∧
      -(g ⬝ᵥ g) ≤ ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) +
        weakBCPenalty (ieeOutflowLambdaPlus u_n) (ieeOutflowLambdaMinus u_n)
          ieeOutflowR S (ieeOutflowWPlus u_n u_τ p) (ieeOutflowWMinus p) g := by
  have hsplit : ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) =
      ieeOutflowWPlus u_n u_τ p ⬝ᵥ
          (Matrix.diagonal (ieeOutflowLambdaPlus u_n) *ᵥ ieeOutflowWPlus u_n u_τ p) +
        ieeOutflowWMinus p ⬝ᵥ
          (Matrix.diagonal (ieeOutflowLambdaMinus u_n) *ᵥ ieeOutflowWMinus p) :=
    iee_split_quad hu.ne' u_τ p
  have hsqrt : sqrtDiagMat (-ieeOutflowLambdaMinus u_n) = Matrix.diagonal ![1 / Real.sqrt u_n] := by
    rw [sqrtDiagMat_def]; congr 1; ext i; fin_cases i
    simp [ieeOutflowLambdaMinus_def, sqrt_neg_neg_inv]
  have hPos : ∀ i : Fin 2, 0 ≤ ieeOutflowLambdaPlus u_n i := fun i ↦ by
    fin_cases i <;> simp [ieeOutflowLambdaPlus_def, hu.le]
  have hNeg : ∀ j : Fin 1, ieeOutflowLambdaMinus u_n j ≤ 0 := fun j ↦ by
    fin_cases j; rw [ieeOutflowLambdaMinus_def]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hu.le
  obtain ⟨hcond, hstrong, hweak⟩ := outflow_bounds_of_split hPos hNeg hsplit hS g
  exact ⟨by simpa [ieeOutflowR_def] using hcond, hsplit, hsqrt,
    by simpa [ieeOutflowR_def] using hstrong, by simpa [ieeOutflowR_def] using hweak⟩

/-- Alternative 2D IEE variable vector `(u_n, u_τ, √p)ᵀ` for `p ≥ 0`. -/
def ieeAltW (u_n u_τ p : ℝ) : Fin 3 → ℝ := ![u_n, u_τ, Real.sqrt p]
theorem ieeAltW_def (u_n u_τ p : ℝ) : ieeAltW u_n u_τ p = ![u_n, u_τ, Real.sqrt p] := rfl
/-- Alternative 2D IEE eigenvalue vector `(u_n, u_n, 2 u_n)` having three same-sign entries. -/
def ieeAltLambda (u_n : ℝ) : Fin 3 → ℝ := ![u_n, u_n, 2 * u_n]
theorem ieeAltLambda_def (u_n : ℝ) : ieeAltLambda u_n = ![u_n, u_n, 2 * u_n] := rfl

/-- Alternative 2D IEE diagonalization identity for `p ≥ 0` using `W_alt = (u_n, u_τ, √p)ᵀ` and
`Λ_alt = diag(u_n, u_n, 2 u_n)`. -/
theorem iee_alt_variables_identity {p : ℝ} (hp : 0 ≤ p) (u_n u_τ : ℝ) :
    ieeAltW u_n u_τ p ⬝ᵥ (Matrix.diagonal (ieeAltLambda u_n) *ᵥ ieeAltW u_n u_τ p) =
      ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ieeAltW_def, ieeAltLambda_def,
    ieeBoundaryMat_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp
  linear_combination 2 * u_n * hsq

end EulerExamples

/-! ### 3. 2D Incompressible Navier–Stokes Equations: Viscous Block and Rank Reduction -/

section NavierStokesViscous

/-- Viscous flux vectors `D_i = ieeP *ᵥ U_{x_i}` for the 2D INSE system. -/
def inseViscousFlux (U : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ))
    (i : Fin 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ieeP *ᵥ spacePartial i (U t) x
theorem inseViscousFlux_def (U : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ))
    (i : Fin 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    inseViscousFlux U i t x = ieeP *ᵥ spacePartial i (U t) x := rfl

/-- Pointwise interior viscous dissipation `0 ≤ ∑_i U_{x_i}ᵀ D_i` for `D_i = ieeP *ᵥ U_{x_i}`. -/
theorem inse_viscous_dissipative (U : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ∑ i : Fin 2, spacePartial i (U t) x ⬝ᵥ inseViscousFlux U i t x :=
  Finset.sum_nonneg fun i _ ↦ by
    rw [inseViscousFlux_def]
    simpa only [star_trivial] using
      ieeP_posSemidef.dotProduct_mulVec_nonneg (spacePartial i (U t) x)

/-- Rotated normal/tangential viscous stress vector `F̃ = (Fn, Fτ, 0)ᵀ`. -/
def inseViscousFtilde (Fn Fτ : ℝ) : Fin 3 → ℝ := ![Fn, Fτ, 0]
theorem inseViscousFtilde_def (Fn Fτ : ℝ) : inseViscousFtilde Fn Fτ = ![Fn, Fτ, 0] := rfl

/-- Rotated 2D INSE boundary quadratic form `U_nᵀ Ã U_n - ε (U_nᵀ F̃ + F̃ᵀ U_n)`. -/
def inseViscousBoundaryTerm (u_n u_τ p ε Fn Fτ : ℝ) : ℝ :=
  ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) -
    ε * (![u_n, u_τ, p] ⬝ᵥ inseViscousFtilde Fn Fτ + inseViscousFtilde Fn Fτ ⬝ᵥ ![u_n, u_τ, p])
theorem inseViscousBoundaryTerm_def (u_n u_τ p ε Fn Fτ : ℝ) :
    inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ =
      ![u_n, u_τ, p] ⬝ᵥ (ieeBoundaryMat u_n *ᵥ ![u_n, u_τ, p]) -
        ε * (![u_n, u_τ, p] ⬝ᵥ inseViscousFtilde Fn Fτ +
          inseViscousFtilde Fn Fτ ⬝ᵥ ![u_n, u_τ, p]) := rfl

/-- Rotation identity matching `2 * (Uᵀ (n_i A_i^{1/2}) U - ε Uᵀ (n_i P U_{x_i}))` with
`inseViscousBoundaryTerm` along any unit normal `(n₁, n₂)`. -/
theorem inse_boundary_rotation_identity (u v p u_x v_x p_x u_y v_y p_y n₁ n₂ ε : ℝ)
    (hn : n₁ ^ 2 + n₂ ^ 2 = 1) :
    let U : Fin 3 → ℝ := ![u, v, p]; let Ux : Fin 3 → ℝ := ![u_x, v_x, p_x]
    let Uy : Fin 3 → ℝ := ![u_y, v_y, p_y]; let u_n := n₁ * u + n₂ * v; let u_τ := -n₂ * u + n₁ * v
    let d₀ := n₁ * u_x + n₂ * u_y; let d₁ := n₁ * v_x + n₂ * v_y
    2 * (U ⬝ᵥ (normalCoeffMat ieeFlux U (WithLp.toLp 2 ![n₁, n₂]) *ᵥ U) -
        ε * (U ⬝ᵥ (n₁ • (ieeP *ᵥ Ux) + n₂ • (ieeP *ᵥ Uy)))) =
      inseViscousBoundaryTerm u_n u_τ p ε (n₁ * d₀ + n₂ * d₁) (-n₂ * d₀ + n₁ * d₁) := by
  dsimp only
  have hconv := (iee_boundary_rotation_identity u v p n₁ n₂ hn).2
  have hvisc : ![u, v, p] ⬝ᵥ (n₁ • (ieeP *ᵥ ![u_x, v_x, p_x]) + n₂ • (ieeP *ᵥ ![u_y, v_y, p_y])) =
      ![n₁ * u + n₂ * v, -n₂ * u + n₁ * v, p] ⬝ᵥ
        inseViscousFtilde (n₁ * (n₁ * u_x + n₂ * u_y) + n₂ * (n₁ * v_x + n₂ * v_y))
          (-n₂ * (n₁ * u_x + n₂ * u_y) + n₁ * (n₁ * v_x + n₂ * v_y)) := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ieeP_def,
      Matrix.mulVec_diagonal, Fin.sum_univ_three, inseViscousFtilde_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -(u * (n₁ * u_x + n₂ * u_y) + v * (n₁ * v_x + n₂ * v_y)) * hn
  rw [inseViscousBoundaryTerm_def, hconv, dotProduct_comm (inseViscousFtilde _ _) _, hvisc]; ring

/-- `6 × 6` viscous characteristic block diagonalization of `inseViscousBoundaryTerm` when
`u_n ≠ 0`, via `viscous_characteristic_block_form`. -/
theorem inse_six_by_six_block_form {u_n : ℝ} (hu : u_n ≠ 0) (u_τ p ε Fn Fτ : ℝ) :
    let W := (ieeT u_n)⁻¹ *ᵥ ![u_n, u_τ, p]
    let Λ := Matrix.diagonal (ieeLambda u_n)
    let shift := ε • (Λ⁻¹ *ᵥ ((ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ))
    inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ = Sum.elim (W - shift) (-shift) ⬝ᵥ
      (Matrix.fromBlocks Λ 0 0 (-Λ) *ᵥ Sum.elim (W - shift) (-shift)) := by
  dsimp only
  have hΛ : IsUnit (Matrix.diagonal (ieeLambda u_n)) := diag_isUnit fun i ↦ by
    fin_cases i <;> simp [ieeLambda_def, hu]
  have hvisc := viscous_characteristic_block_form (ieeT_inv_eq u_n).1 hΛ (Matrix.isSymm_diagonal _)
    (iee_congruence_diagonalization hu u_τ p).1 ε ![u_n, u_τ, p] (inseViscousFtilde Fn Fτ)
  have hL : Sum.elim ![u_n, u_τ, p] (ε • inseViscousFtilde Fn Fτ) ⬝ᵥ
      (Matrix.fromBlocks (ieeBoundaryMat u_n) (-1) (-1) 0 *ᵥ
        Sum.elim ![u_n, u_τ, p] (ε • inseViscousFtilde Fn Fτ)) =
      inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ := by
    have hsym := viscous_block_symmetric_form (ieeBoundaryMat u_n) ε ![u_n, u_τ, p]
      (inseViscousFtilde Fn Fτ)
    have hpart : (1 / 2 : ℝ) • (ieeBoundaryMat u_n + (ieeBoundaryMat u_n)ᵀ) =
        ieeBoundaryMat u_n := by
      rw [(ieeBoundaryMat_isSymm u_n).eq]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [hpart] at hsym
    rw [← hsym, inseViscousBoundaryTerm_def, dotProduct_comm (inseViscousFtilde _ _) _,
      dotProduct_smul, smul_eq_mul]; ring
  rw [← hL]; exact hvisc

private lemma ieeLambda_inv_eq {u_n : ℝ} (hu : u_n ≠ 0) :
    (Matrix.diagonal (ieeLambda u_n))⁻¹ = Matrix.diagonal ![1 / u_n, 1 / u_n, -u_n] := by
  rw [diag_inv_eq fun i ↦ by fin_cases i <;> simp [ieeLambda_def, hu] ]
  congr 1; ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [ieeLambda_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> field_simp [hu]

/-- Lower `3 × 3` viscous block rank-deficiency reduction: `Tᵀ F̃ = (Fn, Fτ, -Fn / u_n)ᵀ` and
`-((Tᵀ F̃)ᵀ Λ⁻¹ (Tᵀ F̃)) = -(Fτ)² / u_n`. -/
theorem inse_lower_block_rank_reduction {u_n : ℝ} (hu : u_n ≠ 0) (Fn Fτ : ℝ) :
    let v := (ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ
    v = ![Fn, Fτ, -Fn / u_n] ∧
      -(v ⬝ᵥ ((Matrix.diagonal (ieeLambda u_n))⁻¹ *ᵥ v)) =
        v ⬝ᵥ (Matrix.of ![![-1 / u_n, 0, 0], ![0, -1 / u_n, 0], ![0, 0, u_n] ] *ᵥ v) ∧
      -(v ⬝ᵥ ((Matrix.diagonal (ieeLambda u_n))⁻¹ *ᵥ v)) = -(Fτ ^ 2) / u_n := by
  dsimp only
  have hv : (ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ = ![Fn, Fτ, -Fn / u_n] := by
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [ieeT_def, inseViscousFtilde_def, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  have hquad1 : -(((ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ) ⬝ᵥ
        ((Matrix.diagonal (ieeLambda u_n))⁻¹ *ᵥ ((ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ))) =
      ((ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ) ⬝ᵥ
        (Matrix.of ![![-1 / u_n, 0, 0], ![0, -1 / u_n, 0], ![0, 0, u_n] ] *ᵥ
          ((ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ)) := by
    rw [hv, ieeLambda_inv_eq hu]; simp only [dotProduct, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring
  have hquad2 : -(((ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ) ⬝ᵥ
        ((Matrix.diagonal (ieeLambda u_n))⁻¹ *ᵥ ((ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ))) =
      -(Fτ ^ 2) / u_n := by
    rw [hquad1, hv]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hmul : u_n * (-Fn / u_n) = -Fn := mul_div_cancel₀ (-Fn) hu
    linear_combination (-Fn / u_n) * hmul
  exact ⟨hv, hquad1, hquad2⟩

/-- Reduced `4 × 4` block form of `inseViscousBoundaryTerm` (`u_n ≠ 0`) combining the upper
`3 × 3` shifted characteristic block with the scalar `-1 / u_n` tangential viscous block. -/
theorem inse_four_by_four_reduced {u_n : ℝ} (hu : u_n ≠ 0) (u_τ p ε Fn Fτ : ℝ) :
    let Λ := Matrix.diagonal (ieeLambda u_n)
    let wUpper := ieeW u_n u_τ p - ε • (Λ⁻¹ *ᵥ ((ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ))
    let vLower : Fin 1 → ℝ := ![-ε * Fτ]
    inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ = Sum.elim wUpper vLower ⬝ᵥ
      (Matrix.fromBlocks Λ 0 0 (Matrix.diagonal ![-1 / u_n]) *ᵥ Sum.elim wUpper vLower) := by
  dsimp only
  have h6 := inse_six_by_six_block_form hu u_τ p ε Fn Fτ
  dsimp only at h6
  rw [(ieeT_inv_eq u_n).2, (iee_congruence_diagonalization hu u_τ p).2.2.1] at h6
  rw [h6, dotProduct_fromBlocks_mulVec, dotProduct_fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]; congr 1
  have hΛunit : IsUnit (Matrix.diagonal (ieeLambda u_n)) := diag_isUnit fun i ↦ by
    fin_cases i <;> simp [ieeLambda_def, hu]
  have hΛdet := (Matrix.isUnit_iff_isUnit_det (Matrix.diagonal (ieeLambda u_n))).mp hΛunit
  set q := (ieeT u_n)ᵀ *ᵥ inseViscousFtilde Fn Fτ
  set z := (Matrix.diagonal (ieeLambda u_n))⁻¹ *ᵥ q
  have hlow : (-(ε • z)) ⬝ᵥ ((-Matrix.diagonal (ieeLambda u_n)) *ᵥ (-(ε • z))) =
      ε ^ 2 * -(q ⬝ᵥ z) := by
    have hmul : Matrix.diagonal (ieeLambda u_n) *ᵥ z = q := by
      simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΛdet]
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, neg_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hmul, dotProduct_comm z q]; ring
  rw [hlow, (inse_lower_block_rank_reduction hu Fn Fτ).2.2]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_one, Matrix.cons_val_fin_one]; ring

/-- Rescaled `4`-component reduced characteristic vector for 2D INSE. -/
def inseWRed (u_n u_τ p ε Fn Fτ : ℝ) : Fin 4 → ℝ :=
  ![u_n ^ 2 + p - ε * Fn, u_n * u_τ - ε * Fτ, p - ε * Fn, -ε * Fτ]
theorem inseWRed_def (u_n u_τ p ε Fn Fτ : ℝ) :
    inseWRed u_n u_τ p ε Fn Fτ =
      ![u_n ^ 2 + p - ε * Fn, u_n * u_τ - ε * Fτ, p - ε * Fn, -ε * Fτ] := rfl
/-- Rescaled `4`-entry eigenvalue vector `(1/u_n, 1/u_n, -1/u_n, -1/u_n)` for 2D INSE. -/
def inseLambdaRed (u_n : ℝ) : Fin 4 → ℝ := ![1 / u_n, 1 / u_n, -1 / u_n, -1 / u_n]
theorem inseLambdaRed_def (u_n : ℝ) :
    inseLambdaRed u_n = ![1 / u_n, 1 / u_n, -1 / u_n, -1 / u_n] := rfl

/-- Rescaled `4 × 4` diagonalized boundary form for 2D INSE (`u_n ≠ 0`). -/
theorem inse_four_by_four_rescaled {u_n : ℝ} (hu : u_n ≠ 0) (u_τ p ε Fn Fτ : ℝ) :
    inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ =
      inseWRed u_n u_τ p ε Fn Fτ ⬝ᵥ
        (Matrix.diagonal (inseLambdaRed u_n) *ᵥ inseWRed u_n u_τ p ε Fn Fτ) := by
  have h4 := inse_four_by_four_reduced hu u_τ p ε Fn Fτ
  dsimp only at h4
  have hT := (inse_lower_block_rank_reduction hu Fn Fτ).1
  rw [h4, hT, ieeLambda_inv_eq hu, dotProduct_fromBlocks_mulVec, Matrix.zero_mulVec,
    Matrix.zero_mulVec, dotProduct_zero, dotProduct_zero, add_zero, add_zero]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_one, ieeW_def, ieeLambda_def, inseWRed_def, inseLambdaRed_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp [hu]

end NavierStokesViscous

/-! ### 4. 2D INSE Nonlinear Inflow and Outflow Boundary Conditions -/

section NavierStokesExamples

/-- Ingoing variables `W⁻ = (u_n² + p - ε Fn, u_n u_τ - ε Fτ)ᵀ` at 2D INSE inflow (`u_n < 0`). -/
def inseInflowWMinus (u_n u_τ p ε Fn Fτ : ℝ) : Fin 2 → ℝ :=
  ![u_n ^ 2 + p - ε * Fn, u_n * u_τ - ε * Fτ]
theorem inseInflowWMinus_def (u_n u_τ p ε Fn Fτ : ℝ) :
    inseInflowWMinus u_n u_τ p ε Fn Fτ = ![u_n ^ 2 + p - ε * Fn, u_n * u_τ - ε * Fτ] := rfl
/-- Negative eigenvalues `Λ⁻ = (1 / u_n, 1 / u_n)` at 2D INSE inflow (`u_n < 0`). -/
def inseInflowLambdaMinus (u_n : ℝ) : Fin 2 → ℝ := ![1 / u_n, 1 / u_n]
theorem inseInflowLambdaMinus_def (u_n : ℝ) : inseInflowLambdaMinus u_n = ![1 / u_n, 1 / u_n] := rfl
/-- Outgoing variables `W⁺ = (p - ε Fn, -ε Fτ)ᵀ` at 2D INSE inflow (`u_n < 0`). -/
def inseInflowWPlus (p ε Fn Fτ : ℝ) : Fin 2 → ℝ := ![p - ε * Fn, -ε * Fτ]
theorem inseInflowWPlus_def (p ε Fn Fτ : ℝ) :
    inseInflowWPlus p ε Fn Fτ = ![p - ε * Fn, -ε * Fτ] := rfl
/-- Positive eigenvalues `Λ⁺ = (-1 / u_n, -1 / u_n)` at 2D INSE inflow (`u_n < 0`). -/
def inseInflowLambdaPlus (u_n : ℝ) : Fin 2 → ℝ := ![-1 / u_n, -1 / u_n]
theorem inseInflowLambdaPlus_def (u_n : ℝ) : inseInflowLambdaPlus u_n = ![-1 / u_n, -1 / u_n] := rfl
/-- Outgoing variables `W⁺ = (u_n² + p - ε Fn, u_n u_τ - ε Fτ)ᵀ` at 2D INSE outflow (`u_n > 0`). -/
def inseOutflowWPlus (u_n u_τ p ε Fn Fτ : ℝ) : Fin 2 → ℝ :=
  ![u_n ^ 2 + p - ε * Fn, u_n * u_τ - ε * Fτ]
theorem inseOutflowWPlus_def (u_n u_τ p ε Fn Fτ : ℝ) :
    inseOutflowWPlus u_n u_τ p ε Fn Fτ = ![u_n ^ 2 + p - ε * Fn, u_n * u_τ - ε * Fτ] := rfl
/-- Positive eigenvalues `Λ⁺ = (1 / u_n, 1 / u_n)` at 2D INSE outflow (`u_n > 0`). -/
def inseOutflowLambdaPlus (u_n : ℝ) : Fin 2 → ℝ := ![1 / u_n, 1 / u_n]
theorem inseOutflowLambdaPlus_def (u_n : ℝ) : inseOutflowLambdaPlus u_n = ![1 / u_n, 1 / u_n] := rfl
/-- Ingoing variables `W⁻ = (p - ε Fn, -ε Fτ)ᵀ` at 2D INSE outflow (`u_n > 0`). -/
def inseOutflowWMinus (p ε Fn Fτ : ℝ) : Fin 2 → ℝ := ![p - ε * Fn, -ε * Fτ]
theorem inseOutflowWMinus_def (p ε Fn Fτ : ℝ) :
    inseOutflowWMinus p ε Fn Fτ = ![p - ε * Fn, -ε * Fτ] := rfl
/-- Negative eigenvalues `Λ⁻ = (-1 / u_n, -1 / u_n)` at 2D INSE outflow (`u_n > 0`). -/
def inseOutflowLambdaMinus (u_n : ℝ) : Fin 2 → ℝ := ![-1 / u_n, -1 / u_n]
theorem inseOutflowLambdaMinus_def (u_n : ℝ) :
    inseOutflowLambdaMinus u_n = ![-1 / u_n, -1 / u_n] := rfl

private lemma inse_split_quad {u_n : ℝ} (hu : u_n ≠ 0) (u_τ p ε Fn Fτ : ℝ) :
    inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ =
      ![u_n ^ 2 + p - ε * Fn, u_n * u_τ - ε * Fτ] ⬝ᵥ
          (Matrix.diagonal ![1 / u_n, 1 / u_n] *ᵥ ![u_n ^ 2 + p - ε * Fn, u_n * u_τ - ε * Fτ]) +
        ![p - ε * Fn, -ε * Fτ] ⬝ᵥ
          (Matrix.diagonal ![-1 / u_n, -1 / u_n] *ᵥ ![p - ε * Fn, -ε * Fτ]) := by
  rw [inse_four_by_four_rescaled hu]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, Fin.sum_univ_two,
    inseWRed_def, inseLambdaRed_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma inseInflow_sign {u_n : ℝ} (hu : u_n < 0) :
    (∀ i : Fin 2, 0 ≤ inseInflowLambdaPlus u_n i) ∧
      (∀ j : Fin 2, inseInflowLambdaMinus u_n j ≤ 0) :=
  ⟨fun i ↦ by fin_cases i <;> rw [inseInflowLambdaPlus_def] <;>
    exact le_of_lt (div_pos_of_neg_of_neg (by norm_num) hu),
   fun j ↦ by fin_cases j <;> rw [inseInflowLambdaMinus_def] <;>
    exact div_nonpos_of_nonneg_of_nonpos zero_le_one hu.le⟩

/-- 2D INSE Dirichlet-like inflow formulation (`u_n < 0`): `R = I₂` cancels pressure `p` and shear
stresses `(Fn, Fτ)`, satisfies `1 - Rᵀ R = 0` (`WeakRCondition`, not `StrongRCondition`), and
yields the weak homogeneous bound. -/
theorem inse_inflow_dirichlet {u_n : ℝ} (hu : u_n < 0) (u_τ p ε Fn Fτ : ℝ) :
    inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ =
        inseInflowWPlus p ε Fn Fτ ⬝ᵥ
            (Matrix.diagonal (inseInflowLambdaPlus u_n) *ᵥ inseInflowWPlus p ε Fn Fτ) +
          inseInflowWMinus u_n u_τ p ε Fn Fτ ⬝ᵥ
            (Matrix.diagonal (inseInflowLambdaMinus u_n) *ᵥ inseInflowWMinus u_n u_τ p ε Fn Fτ) ∧
      sqrtDiagMat (-inseInflowLambdaMinus u_n) *ᵥ inseInflowWMinus u_n u_τ p ε Fn Fτ -
          (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
            (sqrtDiagMat (inseInflowLambdaPlus u_n) *ᵥ inseInflowWPlus p ε Fn Fτ) =
        (1 / Real.sqrt (-u_n)) • ![u_n ^ 2, u_n * u_τ] ∧
      (1 - (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 0 ∧
        WeakRCondition (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        ¬ StrongRCondition (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      0 ≤ inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ +
        weakBCPenalty (inseInflowLambdaPlus u_n) (inseInflowLambdaMinus u_n)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 0) ℝ)
          (inseInflowWPlus p ε Fn Fτ) (inseInflowWMinus u_n u_τ p ε Fn Fτ) 0 := by
  have hsplit : inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ =
      inseInflowWPlus p ε Fn Fτ ⬝ᵥ
          (Matrix.diagonal (inseInflowLambdaPlus u_n) *ᵥ inseInflowWPlus p ε Fn Fτ) +
        inseInflowWMinus u_n u_τ p ε Fn Fτ ⬝ᵥ
          (Matrix.diagonal (inseInflowLambdaMinus u_n) *ᵥ inseInflowWMinus u_n u_τ p ε Fn Fτ) :=
    (inse_split_quad hu.ne u_τ p ε Fn Fτ).trans (add_comm _ _)
  have hcancel : sqrtDiagMat (-inseInflowLambdaMinus u_n) *ᵥ inseInflowWMinus u_n u_τ p ε Fn Fτ -
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (sqrtDiagMat (inseInflowLambdaPlus u_n) *ᵥ inseInflowWPlus p ε Fn Fτ) =
      (1 / Real.sqrt (-u_n)) • ![u_n ^ 2, u_n * u_τ] := by
    have ⟨hs1, hs2⟩ := inv_neg_sqrt_eq hu; rw [Matrix.one_mulVec]
    ext i; rcases fin2_cases i with rfl | rfl <;>
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sqrtDiagMat_def,
        Matrix.mulVec_diagonal, Pi.neg_apply, inseInflowLambdaMinus_def, inseInflowWMinus_def,
        inseInflowLambdaPlus_def, inseInflowWPlus_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        hs1, hs2] <;> ring
  have ⟨hPos, hNeg⟩ := inseInflow_sign hu
  exact ⟨hsplit, hcancel, inflow_weak_of_split hPos hNeg hsplit (by simp)⟩

/-- Strong homogeneous 2D INSE inflow bound via `WeakRCondition (1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem inse_inflow_strong_homogeneous {u_n : ℝ} (hu : u_n < 0) (wPos wNeg : Fin 2 → ℝ)
    (hbc : sqrtDiagMat (-inseInflowLambdaMinus u_n) *ᵥ wNeg =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (sqrtDiagMat (inseInflowLambdaPlus u_n) *ᵥ wPos)) :
    0 ≤ wPos ⬝ᵥ (Matrix.diagonal (inseInflowLambdaPlus u_n) *ᵥ wPos) +
      wNeg ⬝ᵥ (Matrix.diagonal (inseInflowLambdaMinus u_n) *ᵥ wNeg) := by
  have hR : WeakRCondition (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    (weakR_of_mul_eq_one (R := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by simp)).2.1
  have ⟨hPos, hNeg⟩ := inseInflow_sign hu
  exact genBC_strong_homogeneous hPos hNeg hR wPos wNeg hbc

/-- Strong and weak inhomogeneous 2D INSE characteristic outflow bounds (`u_n > 0`) with `R = 0`. -/
theorem inse_outflow_characteristic {u_n : ℝ} (hu : 0 < u_n) (u_τ p ε Fn Fτ : ℝ)
    {q : ℕ} (S : Matrix (Fin 2) (Fin q) ℝ) (hS : (1 - Sᵀ * S).PosSemidef) (g : Fin q → ℝ) :
    (StrongRCondition (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        SCondition (0 : Matrix (Fin 2) (Fin 2) ℝ) S) ∧
      inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ =
        inseOutflowWPlus u_n u_τ p ε Fn Fτ ⬝ᵥ
            (Matrix.diagonal (inseOutflowLambdaPlus u_n) *ᵥ inseOutflowWPlus u_n u_τ p ε Fn Fτ) +
          inseOutflowWMinus p ε Fn Fτ ⬝ᵥ
            (Matrix.diagonal (inseOutflowLambdaMinus u_n) *ᵥ inseOutflowWMinus p ε Fn Fτ) ∧
      sqrtDiagMat (-inseOutflowLambdaMinus u_n) =
        Matrix.diagonal ![1 / Real.sqrt u_n, 1 / Real.sqrt u_n] ∧
      (sqrtDiagMat (-inseOutflowLambdaMinus u_n) *ᵥ inseOutflowWMinus p ε Fn Fτ =
          (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
            (sqrtDiagMat (inseOutflowLambdaPlus u_n) *ᵥ inseOutflowWPlus u_n u_τ p ε Fn Fτ) +
            S *ᵥ g →
        -(g ⬝ᵥ g) ≤ inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ) ∧
      -(g ⬝ᵥ g) ≤ inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ +
        weakBCPenalty (inseOutflowLambdaPlus u_n) (inseOutflowLambdaMinus u_n)
          (0 : Matrix (Fin 2) (Fin 2) ℝ) S
          (inseOutflowWPlus u_n u_τ p ε Fn Fτ) (inseOutflowWMinus p ε Fn Fτ) g := by
  have hsplit : inseViscousBoundaryTerm u_n u_τ p ε Fn Fτ =
      inseOutflowWPlus u_n u_τ p ε Fn Fτ ⬝ᵥ
          (Matrix.diagonal (inseOutflowLambdaPlus u_n) *ᵥ inseOutflowWPlus u_n u_τ p ε Fn Fτ) +
        inseOutflowWMinus p ε Fn Fτ ⬝ᵥ
          (Matrix.diagonal (inseOutflowLambdaMinus u_n) *ᵥ inseOutflowWMinus p ε Fn Fτ) :=
    inse_split_quad hu.ne' u_τ p ε Fn Fτ
  have hsqrt : sqrtDiagMat (-inseOutflowLambdaMinus u_n) =
      Matrix.diagonal ![1 / Real.sqrt u_n, 1 / Real.sqrt u_n] := by
    rw [sqrtDiagMat_def]; congr 1; ext i; fin_cases i <;>
      simp [inseOutflowLambdaMinus_def, sqrt_neg_neg_inv]
  have hPos : ∀ i : Fin 2, 0 ≤ inseOutflowLambdaPlus u_n i := fun i ↦ by
    fin_cases i <;> rw [inseOutflowLambdaPlus_def] <;> simp [one_div, inv_nonneg.mpr hu.le]
  have hNeg : ∀ j : Fin 2, inseOutflowLambdaMinus u_n j ≤ 0 := fun j ↦ by
    fin_cases j <;> rw [inseOutflowLambdaMinus_def] <;>
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hu.le
  obtain ⟨hcond, hstrong, hweak⟩ := outflow_bounds_of_split hPos hNeg hsplit hS g
  exact ⟨hcond, hsplit, hsqrt, hstrong, hweak⟩

end NavierStokesExamples

/-! ### 5. Continuous IBVP Energy Bridges and Unit-Disk Shear Witness -/

section ContinuousBridges

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsSmoothBoundedDomain Ω)
  {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
  (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
  (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
  {V U : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ)}
  (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
  {F : EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ)}
include hΩ hρ_cd hρ_pos hρ_zero hρ_norm hV hU

/-- Continuous energy conservation for smooth 2D IEE solutions on a smooth bounded domain. -/
theorem iee_continuous_energyConserving
    (hsol : SolvesSkewFormIBVP Ω ieeP ieeFlux ieeFlux (fun _ ↦ 0) 0 (fun _ _ _ ↦ 0) V U F) :
    IsEnergyConserving Ω ρ ieeP ieeFlux V U :=
  inviscid_energyConserving le_rfl hΩ hρ_cd hρ_pos hρ_zero hρ_norm ieeP_isSymm
    ieeFlux_contDiff ieeFlux_isSkewSymmetricSystem hV hU hsol

/-- Continuous homogeneous energy boundedness for smooth 2D INSE solutions (`ε ≥ 0`) under
nonnegative total boundary flux. -/
theorem inse_continuous_energyBounded {ε : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ i : Fin 2, ContDiff ℝ 1 (inseViscousFlux U i).uncurry)
    (hsol : SolvesSkewFormIBVP Ω ieeP ieeFlux ieeFlux (fun _ ↦ 0) ε (inseViscousFlux U) V U F)
    (hbdy : ∀ τ ≥ (0 : ℝ), 0 ≤ boundaryEnergyFlux Ω ρ ieeFlux V U τ -
      ε * viscousBoundaryFlux Ω ρ (inseViscousFlux U) U τ) :
    IsEnergyBounded Ω ieeP U F :=
  viscous_energyBounded le_rfl hΩ hρ_cd hρ_pos hρ_zero hρ_norm ieeP_isSymm ieeFlux_contDiff
    ieeFlux_isSkewSymmetricSystem hε hD hV hU (fun t _ x _ ↦ inse_viscous_dissipative U t x) hsol
    hbdy

/-- Continuous strong energy boundedness for smooth 2D INSE solutions (`ε ≥ 0`) with boundary
data `G`. -/
theorem inse_continuous_stronglyEnergyBounded {ε : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ i : Fin 2, ContDiff ℝ 1 (inseViscousFlux U i).uncurry)
    (hsol : SolvesSkewFormIBVP Ω ieeP ieeFlux ieeFlux (fun _ ↦ 0) ε (inseViscousFlux U) V U F)
    {m : ℕ} {G : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin m → ℝ)} (hG : Continuous G.uncurry)
    (hbdy : ∀ τ ≥ (0 : ℝ), -boundaryDataNormSq Ω G τ ≤
      boundaryEnergyFlux Ω ρ ieeFlux V U τ -
        ε * viscousBoundaryFlux Ω ρ (inseViscousFlux U) U τ) :
    IsStronglyEnergyBounded Ω ieeP U F G :=
  viscous_stronglyEnergyBounded le_rfl hΩ hρ_cd hρ_pos hρ_zero hρ_norm ieeP_isSymm ieeFlux_contDiff
    ieeFlux_isSkewSymmetricSystem hε hD hV hU (fun t _ x _ ↦ inse_viscous_dissipative U t x) hsol
    hG hbdy

end ContinuousBridges

/-- Concrete 2D unit-disk steady shear-flow non-vacuity witness `U(t, x) = (x₁, 0, 0)` on
`ball (0, 2) 1 ⊆ ℝ²` solving the nonlinear 2D IEE IBVP with energy conservation and strictly
positive initial energy. -/
theorem iee_unitDiskShearWitness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c 1
    let U : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ) := fun _ x ↦ ![x 1, 0, 0]
    let F : EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ) := fun x ↦ ![x 1, 0, 0]
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ ρ ∧ (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧
      (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧ IsSmoothBoundedDomain Ω ∧
      SolvesSkewFormIBVP Ω ieeP ieeFlux ieeFlux (fun _ ↦ 0) 0 (fun _ _ _ ↦ 0) U U F ∧
      IsEnergyConserving Ω ρ ieeP ieeFlux U U ∧ 0 < initialEnergyNormSq Ω ieeP F := by
  intro c Ω U F
  have hΩ : IsSmoothBoundedDomain Ω := isSmoothBoundedDomain_ball c one_pos
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, _, hρ_norm_all⟩ :=
    exists_globalSmoothDefiningFunction (by omega) hΩ
  have hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 := fun x hx ↦ (hρ_norm_all x hx).1
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hU_cd : ContDiff ℝ 1 U.uncurry := contDiff_pi.mpr fun a ↦ by
    fin_cases a
    · exact L1.contDiff.comp contDiff_snd
    · exact contDiff_const
    · exact contDiff_const
  have hsol : SolvesSkewFormIBVP Ω ieeP ieeFlux ieeFlux (fun _ ↦ 0) 0 (fun _ _ _ ↦ 0) U U F := by
    refine ⟨fun _ _ ↦ rfl, fun t _ x _ ↦ ?_⟩
    have ht0 : timeDeriv U t x = 0 := by
      rw [timeDeriv_apply, show (fun s : ℝ ↦ U s x) = fun _ ↦ F x by rfl, deriv_const]
    have hspU0 : spacePartial 0 (U t) x = 0 :=
      spacePartial_zero_of_only_y1 (g := fun r ↦ ![r, 0, 0])
        (differentiableAt_pi.mpr fun i ↦ by
          fin_cases i
          · exact differentiableAt_id
          · exact differentiableAt_const _
          · exact differentiableAt_const _)
    have hspU1 : spacePartial 1 (U t) x = ![1, 0, 0] := by
      have hL1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) L1 x := L1.hasFDerivAt
      have hd : HasFDerivAt (U t)
          (ContinuousLinearMap.pi fun i : Fin 3 ↦ if i = 0 then L1 else 0) x :=
        hasFDerivAt_pi.mpr fun i ↦ by
          fin_cases i
          · exact hL1
          · exact hasFDerivAt_const 0 x
          · exact hasFDerivAt_const 0 x
      rw [spacePartial_apply, hd.fderiv]; ext i; fin_cases i <;> simp [L1]
    have hF0 : (fun y ↦ ieeFlux 0 (U t y) *ᵥ U t y) = fun y ↦ ![y 1 ^ 2 / 2, 0, y 1 / 2] := by
      ext y i; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp only [ieeFlux_def, ieeFluxA_def, ieeA_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, U] <;> ring
    have hF1 : (fun y ↦ ieeFlux 1 (U t y) *ᵥ U t y) = fun _ ↦ 0 := by
      ext y i; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp only [Pi.zero_apply, ieeFlux_def, ieeFluxB_def, ieeB_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, U] <;> ring
    have hspA0 : spacePartial 0 (fun y ↦ ieeFlux 0 (U t y) *ᵥ U t y) x = 0 := by
      rw [hF0]
      exact spacePartial_zero_of_only_y1 (g := fun r ↦ ![r ^ 2 / 2, 0, r / 2])
        (differentiableAt_pi.mpr fun i ↦ by
          fin_cases i
          · exact (differentiableAt_id.pow 2).div_const 2
          · exact differentiableAt_const _
          · exact differentiableAt_id.div_const 2)
    have hspA1 : spacePartial 1 (fun y ↦ ieeFlux 1 (U t y) *ᵥ U t y) x = 0 := by
      rw [hF1, spacePartial_apply, (hasFDerivAt_const (0 : Fin 3 → ℝ) x).fderiv]; rfl
    have hB1 : ieeFlux 1 (U t x) *ᵥ spacePartial 1 (U t) x = 0 := by
      rw [hspU1]; ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [U, ieeFlux_def, ieeFluxB_def, ieeB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [ht0, Matrix.mulVec_zero, zero_add, Fin.sum_univ_two, Fin.sum_univ_two, hspA0, hspA1,
      hspU0, hB1]
    simp [ieeFlux_def]
  have hcons := iee_continuous_energyConserving hΩ hρ_cd hρ_pos hρ_zero hρ_norm hU_cd hU_cd hsol
  have hpos : 0 < initialEnergyNormSq Ω ieeP F := by
    rw [initialEnergyNormSq_def]
    have hFc : Continuous F := continuous_pi_iff.mpr fun a ↦ by
      fin_cases a
      · exact L1.continuous
      · exact continuous_const
      · exact continuous_const
    have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos
      (Metric.measure_ball_pos volume c one_pos).ne'
      ((measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top).ne
    have hle : (∫ _ in Ω, (1 : ℝ)) ≤ ∫ x in Ω, F x ⬝ᵥ (ieeP *ᵥ F x) := by
      refine setIntegral_mono_on
        ((continuous_const.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
          subset_closure)
        (((hFc.dotProduct ((continuous_const (y := ieeP)).matrix_mulVec
          hFc)).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure)
        hΩ.isOpen.measurableSet fun x hx ↦ ?_
      have hx1 : 1 ≤ x 1 := by
        have hdist : |x 1 - 2| < 1 := by
          calc |x 1 - 2| = ‖(x - c) 1‖ := by simp [c, Real.norm_eq_abs]
            _ ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) 1
            _ < 1 := mem_ball_iff_norm.mp hx
        linarith [(abs_lt.mp hdist).1]
      simp only [dotProduct, ieeP_def, Matrix.mulVec_diagonal, Fin.sum_univ_three, F,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      nlinarith
    rw [setIntegral_const, smul_eq_mul, mul_one] at hle; exact hvol_pos.trans_le hle
  exact ⟨ρ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, hΩ, hsol, hcons, hpos⟩

end Papers.arxiv_2306_01297
