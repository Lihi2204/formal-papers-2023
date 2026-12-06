module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou and Anna Li,
"Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks",
arXiv:2305.09328 (v1), https://arxiv.org/abs/2305.09328.
Original paper copyright (c) 2023 Tianwei Hou and Anna Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_09328.SystemModel
public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Navigation Position Estimation and Satellite Constellation Coverage

Formalizes 3D pseudorange equations, Fréchet Jacobians, Gauss–Markov least-squares normal
equations, the iterative LSM Position Solution algorithm, geocentric coverage angle, spherical cap
coverage area, and minimal global satellite counts under standard Lean axioms.

## Main declarations

- **Navigation & LSM**: `directPseudorange`, `risPseudorange`, `pseudorangeJacobian`,
  `hasFDerivAt_directPseudorange`, `hasFDerivAt_risPseudorange`, `inacJacobianMatrix`,
  `lsmNormalStep`, `lsmResidualSq_pythagoras`, `eq_lsmNormalStep_of_lsmResidualSq_le`,
  `lsmPositionLoop`, `lsmPositionSolve`, `lsmPositionSolve_noiseless`.
- **Coverage**: `geocentricCoverageAngle`, `satelliteCoverageArea`, `minRequiredSatellites`,
  `geocentricAngle_eq_of_euclidean_triangle`, `integral_archimedes_spherical_zone`,
  `elevation_ge_iff_mem_closedSphericalCap`, `global_coverage_area_le`,
  `meo_vs_leo_coverage_comparison`, `ten_thousand_lt_minRequiredSatellites_leo`.

## Source correspondence

Formalizes `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`):
Section III-E Eqs. (29)–(37) (`NOMA_RIS_INAC_Arxiv.tex:506–568`), Algorithm 1
(`NOMA_RIS_INAC_Arxiv.tex:574–605`); Section V-7 Eqs. (51)–(52)
(`NOMA_RIS_INAC_Arxiv.tex:847–853`), Fig. 7 (`NOMA_RIS_INAC_Arxiv.tex:856–863`).

## Formalization Notes

1. In Section III-E, Eq. (33) (`NOMA_RIS_INAC_Arxiv.tex:535–539`), differentiating
   `‖x_i - x_u‖ + c * Δt_r` at `x_{u0}` yields `-(x_i - x_{u0}) / r_i`, omitting the minus sign
   (and Eq. (30), `NOMA_RIS_INAC_Arxiv.tex:516`, uses `‖x_R - x_u‖` for the RIS-aided link rather
   than `‖x_4 - x_u‖`).
2. In Algorithm 1 (`NOMA_RIS_INAC_Arxiv.tex:589`), initialization transposes `y_{u0}` and `z_{u0}`
   relative to Eq. (34) (`NOMA_RIS_INAC_Arxiv.tex:540–547`), and the loop tests `P(X)` before
   initializing `X` while keeping `B` fixed across iterations (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open EuclideanGeometry Matrix MeasureTheory Real Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2305_09328

/-! ### Pseudorange Equations & Fréchet Jacobian -/

/-- Direct satellite-to-user pseudorange `ρ_c = dist satPos x + c * dt`. -/
def directPseudorange (satPos : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : ℝ := dist satPos x + c * dt

/-- Defining formula for `directPseudorange`. -/
theorem directPseudorange_def (satPos x : EuclideanSpace ℝ (Fin 3)) (c dt : ℝ) :
    directPseudorange satPos c x dt = dist satPos x + c * dt := by rfl

/-- Coordinate sum-of-squares form of `directPseudorange`. -/
theorem directPseudorange_eq_sqrt_sum (satPos x : EuclideanSpace ℝ (Fin 3)) (c dt : ℝ) :
    directPseudorange satPos c x dt = √(∑ i : Fin 3, (satPos i - x i) ^ 2) + c * dt := by
  rw [directPseudorange_def, EuclideanSpace.dist_eq]; simp_rw [Real.dist_eq, sq_abs]

/-- RIS-aided pseudorange `ρ_R = dist satPos risPos + dist risPos x + c * dt`. -/
def risPseudorange (satPos risPos : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : ℝ := dist satPos risPos + dist risPos x + c * dt

/-- Defining formula for `risPseudorange`. -/
theorem risPseudorange_def (satPos risPos x : EuclideanSpace ℝ (Fin 3)) (c dt : ℝ) :
    risPseudorange satPos risPos c x dt = dist satPos risPos + dist risPos x + c * dt := by rfl

/-- Coordinate sum-of-squares form of `risPseudorange`. -/
theorem risPseudorange_eq_sqrt_sum (satPos risPos x : EuclideanSpace ℝ (Fin 3)) (c dt : ℝ) :
    risPseudorange satPos risPos c x dt = √(∑ i : Fin 3, (satPos i - risPos i) ^ 2) +
      √(∑ i : Fin 3, (risPos i - x i) ^ 2) + c * dt := by
  rw [risPseudorange_def, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp_rw [Real.dist_eq, sq_abs]

/-- Fréchet derivative map `(dx, dt) ↦ -⟪(dist refPos x₀)⁻¹ • (refPos - x₀), dx⟫ + c * dt`. -/
def pseudorangeJacobian (refPos x₀ : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
  (-innerSL ℝ ((dist refPos x₀)⁻¹ • (refPos - x₀))).coprod (c • ContinuousLinearMap.id ℝ ℝ)

/-- Defining formula for `pseudorangeJacobian`. -/
theorem pseudorangeJacobian_def (refPos x₀ : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    pseudorangeJacobian refPos x₀ c = (-innerSL ℝ ((dist refPos x₀)⁻¹ • (refPos - x₀))).coprod
      (c • ContinuousLinearMap.id ℝ ℝ) := by rfl

/-- Evaluation of `pseudorangeJacobian` on `(dx, dt)`. -/
@[simp] theorem pseudorangeJacobian_apply (refPos x₀ dx : EuclideanSpace ℝ (Fin 3)) (c dt : ℝ) :
    pseudorangeJacobian refPos x₀ c (dx, dt) =
      -⟪(dist refPos x₀)⁻¹ • (refPos - x₀), dx⟫ + c * dt := by
  rw [pseudorangeJacobian_def, ContinuousLinearMap.coprod_apply, neg_apply,
    innerSL_apply_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

/-- Division form of `pseudorangeJacobian_apply`. -/
theorem pseudorangeJacobian_apply_div (refPos x₀ dx : EuclideanSpace ℝ (Fin 3)) (c dt : ℝ) :
    pseudorangeJacobian refPos x₀ c (dx, dt) = -⟪refPos - x₀, dx⟫ / dist refPos x₀ + c * dt := by
  rw [pseudorangeJacobian_apply, real_inner_smul_left, inv_mul_eq_div, neg_div]

private lemma hasFDerivAt_dist_left_euc (refPos x₀ : EuclideanSpace ℝ (Fin 3))
    (hx : x₀ ≠ refPos) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ dist refPos x)
      (-innerSL ℝ ((dist refPos x₀)⁻¹ • (refPos - x₀))) x₀ := by
  have hp : ‖x₀ - refPos‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).ne'
  have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ √(‖x - refPos‖ ^ 2))
      ((1 / (2 * √(‖x₀ - refPos‖ ^ 2))) • (2 • (innerSL ℝ (x₀ - refPos)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))) x₀ :=
    (Real.hasDerivAt_sqrt hp).comp_hasFDerivAt x₀ ((hasFDerivAt_id x₀).sub_const refPos).norm_sq
  have hfn : (fun x : EuclideanSpace ℝ (Fin 3) ↦ √(‖x - refPos‖ ^ 2)) = dist refPos :=
    funext fun x ↦ by rw [Real.sqrt_sq (norm_nonneg _), dist_comm, dist_eq_norm]
  have hmap : ((1 / (2 * √(‖x₀ - refPos‖ ^ 2))) • (2 • (innerSL ℝ (x₀ - refPos)).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))) =
      -innerSL ℝ ((dist refPos x₀)⁻¹ • (refPos - x₀)) := by
    rw [ContinuousLinearMap.comp_id]; ext v; rw [smul_apply, smul_apply, neg_apply,
      innerSL_apply_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm,
      dist_comm x₀ refPos, (neg_sub refPos x₀).symm, inner_neg_left, real_inner_smul_left,
      nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    have hne : dist refPos x₀ ≠ 0 := dist_ne_zero.mpr hx.symm; field_simp
  rwa [hfn, hmap] at hcomp

/-- Exact Fréchet derivative of `directPseudorange satPos c` at `(x₀, dt₀)` for `x₀ ≠ satPos`. -/
theorem hasFDerivAt_directPseudorange (satPos x₀ : EuclideanSpace ℝ (Fin 3)) (c dt₀ : ℝ)
    (hx : x₀ ≠ satPos) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ directPseudorange satPos c p.1 p.2)
      (pseudorangeJacobian satPos x₀ c) (x₀, dt₀) := by
  have h1 := (hasFDerivAt_dist_left_euc satPos x₀ hx).comp (x₀, dt₀)
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt
  have h2 := ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt
    (x := (x₀, dt₀))).const_mul c
  have hmap : (-innerSL ℝ ((dist satPos x₀)⁻¹ • (satPos - x₀))).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) +
      c • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ =
      pseudorangeJacobian satPos x₀ c := ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ by
    rw [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', neg_apply, smul_apply, ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, smul_eq_mul, pseudorangeJacobian_apply]
  have hsum := h1.add h2; rwa [hmap] at hsum

/-- Fréchet derivative of `risPseudorange satPos risPos c` at `(x₀, dt₀)` for `x₀ ≠ risPos`. -/
theorem hasFDerivAt_risPseudorange (satPos risPos x₀ : EuclideanSpace ℝ (Fin 3)) (c dt₀ : ℝ)
    (hx : x₀ ≠ risPos) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ risPseudorange satPos risPos c p.1 p.2)
      (pseudorangeJacobian risPos x₀ c) (x₀, dt₀) := by
  have hfn : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ risPseudorange satPos risPos c p.1 p.2) =
      fun p ↦ dist satPos risPos + directPseudorange risPos c p.1 p.2 :=
    funext fun ⟨_, _⟩ ↦ by simp [risPseudorange_def, directPseudorange_def, add_assoc]
  rw [hfn]
  exact (hasFDerivAt_directPseudorange risPos x₀ c dt₀ hx).const_add (dist satPos risPos)

/-- Four-link pseudorange vector combining three direct links and one RIS-aided link. -/
def inacPseudorangeVec (satPos : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (sat4Pos risPos x : EuclideanSpace ℝ (Fin 3)) (c dt : ℝ) : Fin 4 → ℝ :=
  ![directPseudorange (satPos 0) c x dt, directPseudorange (satPos 1) c x dt,
    directPseudorange (satPos 2) c x dt, risPseudorange sat4Pos risPos c x dt]

/-- Defining formula for `inacPseudorangeVec`. -/
theorem inacPseudorangeVec_def (satPos : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (sat4Pos risPos x : EuclideanSpace ℝ (Fin 3)) (c dt : ℝ) :
    inacPseudorangeVec satPos sat4Pos risPos x c dt =
      ![directPseudorange (satPos 0) c x dt, directPseudorange (satPos 1) c x dt,
        directPseudorange (satPos 2) c x dt, risPseudorange sat4Pos risPos c x dt] := by rfl

/-- State increment vector in `Fin 4 → ℝ` for user position and scaled clock-bias offsets. -/
def stateIncrementVec (x x₀ : EuclideanSpace ℝ (Fin 3)) (c dt dt₀ : ℝ) : Fin 4 → ℝ :=
  ![x 0 - x₀ 0, x 1 - x₀ 1, x 2 - x₀ 2, c * (dt - dt₀)]

/-- Defining formula for `stateIncrementVec`. -/
theorem stateIncrementVec_def (x x₀ : EuclideanSpace ℝ (Fin 3)) (c dt dt₀ : ℝ) :
    stateIncrementVec x x₀ c dt dt₀ =
      ![x 0 - x₀ 0, x 1 - x₀ 1, x 2 - x₀ 2, c * (dt - dt₀)] := by rfl

/-- Row vector in `Fin 4 → ℝ` of the pseudorange Fréchet Jacobian at `x₀` relative to `refPos`. -/
def pseudorangeJacobianRow (refPos x₀ : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  let r := dist refPos x₀
  ![-(refPos 0 - x₀ 0) / r, -(refPos 1 - x₀ 1) / r, -(refPos 2 - x₀ 2) / r, 1]

/-- Defining formula for `pseudorangeJacobianRow`. -/
theorem pseudorangeJacobianRow_def (refPos x₀ : EuclideanSpace ℝ (Fin 3)) :
    pseudorangeJacobianRow refPos x₀ =
      ![-(refPos 0 - x₀ 0) / dist refPos x₀, -(refPos 1 - x₀ 1) / dist refPos x₀,
        -(refPos 2 - x₀ 2) / dist refPos x₀, 1] := by rfl

/-- Pairing `pseudorangeJacobianRow` with `stateIncrementVec` equals `pseudorangeJacobian`. -/
theorem dotProduct_pseudorangeJacobianRow_stateIncrement (refPos x x₀ : EuclideanSpace ℝ (Fin 3))
    (c dt dt₀ : ℝ) : dotProduct (pseudorangeJacobianRow refPos x₀)
      (stateIncrementVec x x₀ c dt dt₀) = pseudorangeJacobian refPos x₀ c (x - x₀, dt - dt₀) := by
  rw [pseudorangeJacobian_apply_div, pseudorangeJacobianRow_def, stateIncrementVec_def]
  simp only [Fin.sum_univ_four, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [(by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_three, dotProduct,
    mul_comm] : ⟪refPos - x₀, x - x₀⟫ = (refPos 0 - x₀ 0) * (x 0 - x₀ 0) +
    (refPos 1 - x₀ 1) * (x 1 - x₀ 1) + (refPos 2 - x₀ 2) * (x 2 - x₀ 2))]; ring

/-- Four-link Jacobian matrix stacking three direct rows and one RIS-link row. -/
def inacJacobianMatrix (satPos : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (risPos x₀ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![pseudorangeJacobianRow (satPos 0) x₀, pseudorangeJacobianRow (satPos 1) x₀,
    pseudorangeJacobianRow (satPos 2) x₀, pseudorangeJacobianRow risPos x₀]

/-- Defining formula for `inacJacobianMatrix`. -/
theorem inacJacobianMatrix_def (satPos : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (risPos x₀ : EuclideanSpace ℝ (Fin 3)) :
    inacJacobianMatrix satPos risPos x₀ =
      ![pseudorangeJacobianRow (satPos 0) x₀, pseudorangeJacobianRow (satPos 1) x₀,
        pseudorangeJacobianRow (satPos 2) x₀, pseudorangeJacobianRow risPos x₀] := by rfl

/-- Action of `inacJacobianMatrix` on `stateIncrementVec` across all four links. -/
theorem mulVec_inacJacobianMatrix (satPos : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (risPos x x₀ : EuclideanSpace ℝ (Fin 3)) (c dt dt₀ : ℝ) :
    inacJacobianMatrix satPos risPos x₀ *ᵥ stateIncrementVec x x₀ c dt dt₀ =
      ![pseudorangeJacobian (satPos 0) x₀ c (x - x₀, dt - dt₀),
        pseudorangeJacobian (satPos 1) x₀ c (x - x₀, dt - dt₀),
        pseudorangeJacobian (satPos 2) x₀ c (x - x₀, dt - dt₀),
        pseudorangeJacobian risPos x₀ c (x - x₀, dt - dt₀)] := by
  ext i; rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;>
    first | exact dotProduct_pseudorangeJacobianRow_stateIncrement _ x x₀ c dt dt₀ | omega

/-! ### Least-Squares Normal Equations -/

/-- Gauss–Markov normal-equation step `lsmNormalStep U B = (Uᵀ * U)⁻¹ *ᵥ (Uᵀ *ᵥ B)`. -/
def lsmNormalStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ℝ) (B : m → ℝ) : n → ℝ := (Uᵀ * U)⁻¹ *ᵥ (Uᵀ *ᵥ B)

/-- Defining formula for `lsmNormalStep`. -/
theorem lsmNormalStep_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ℝ) (B : m → ℝ) : lsmNormalStep U B = (Uᵀ * U)⁻¹ *ᵥ (Uᵀ *ᵥ B) := by rfl

/-- Squared Euclidean residual `lsmResidualSq B U X = dotProduct (B - U *ᵥ X) (B - U *ᵥ X)`. -/
def lsmResidualSq {m n : Type*} [Fintype m] [Fintype n]
    (B : m → ℝ) (U : Matrix m n ℝ) (X : n → ℝ) : ℝ := dotProduct (B - U *ᵥ X) (B - U *ᵥ X)

/-- Defining formula for `lsmResidualSq`. -/
theorem lsmResidualSq_def {m n : Type*} [Fintype m] [Fintype n] (B : m → ℝ) (U : Matrix m n ℝ)
    (X : n → ℝ) : lsmResidualSq B U X = dotProduct (B - U *ᵥ X) (B - U *ᵥ X) := by rfl

/-- Nonnegativity of `lsmResidualSq B U X`. -/
theorem lsmResidualSq_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (B : m → ℝ) (U : Matrix m n ℝ) (X : n → ℝ) : 0 ≤ lsmResidualSq B U X := by
  rw [lsmResidualSq_def]
  exact Fintype.sum_nonneg fun i ↦ mul_self_nonneg ((B - U *ᵥ X) i)

/-- Normal-equation identity `(Uᵀ * U) *ᵥ lsmNormalStep U B = Uᵀ *ᵥ B`. -/
theorem mulVec_lsmNormalStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : IsUnit (Uᵀ * U).det) (B : m → ℝ) :
    (Uᵀ * U) *ᵥ lsmNormalStep U B = Uᵀ *ᵥ B := by
  rw [lsmNormalStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]

/-- Residual orthogonality `Uᵀ *ᵥ (B - U *ᵥ lsmNormalStep U B) = 0`. -/
theorem transpose_mulVec_sub_lsmNormalStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : IsUnit (Uᵀ * U).det) (B : m → ℝ) :
    Uᵀ *ᵥ (B - U *ᵥ lsmNormalStep U B) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, mulVec_lsmNormalStep hU B, sub_self]

/-- Pythagorean identity for least squares. -/
theorem lsmResidualSq_pythagoras {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : IsUnit (Uᵀ * U).det) (B : m → ℝ) (X : n → ℝ) :
    lsmResidualSq B U X = lsmResidualSq B U (lsmNormalStep U B) +
      dotProduct (U *ᵥ (X - lsmNormalStep U B)) (U *ᵥ (X - lsmNormalStep U B)) := by
  set Xhat := lsmNormalStep U B; set r := B - U *ᵥ Xhat; set d := U *ᵥ (X - Xhat)
  have horth : dotProduct r d = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_mulVec_sub_lsmNormalStep hU B, zero_dotProduct]
  have horth' : dotProduct d r = 0 := (dotProduct_comm d r).trans horth
  rw [lsmResidualSq_def, lsmResidualSq_def,
    (by simp only [r, d, Matrix.mulVec_sub]; abel : B - U *ᵥ X = r - d)]
  linarith [dotProduct_sub (r - d) r d, sub_dotProduct r d r, sub_dotProduct r d d]

/-- Global quadratic minimality `lsmResidualSq B U (lsmNormalStep U B) ≤ lsmResidualSq B U X`. -/
theorem lsmResidualSq_lsmNormalStep_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : IsUnit (Uᵀ * U).det) (B : m → ℝ) (X : n → ℝ) :
    lsmResidualSq B U (lsmNormalStep U B) ≤ lsmResidualSq B U X := by
  rw [lsmResidualSq_pythagoras hU B X]
  exact le_add_of_nonneg_right (Fintype.sum_nonneg fun _ ↦ mul_self_nonneg _)

/-- Uniqueness of the least-squares minimizer under nonsingular `Uᵀ * U`. -/
theorem eq_lsmNormalStep_of_lsmResidualSq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : IsUnit (Uᵀ * U).det) (B : m → ℝ) {X : n → ℝ}
    (hle : lsmResidualSq B U X ≤ lsmResidualSq B U (lsmNormalStep U B)) :
    X = lsmNormalStep U B := by
  have hpyth := lsmResidualSq_pythagoras hU B X; set d := X - lsmNormalStep U B
  have hdot : dotProduct (U *ᵥ d) (U *ᵥ d) ≤ 0 := by linarith
  have hzero : U *ᵥ d = 0 := by
    ext i; exact mul_self_eq_zero.mp (le_antisymm ((Finset.single_le_sum (fun j _ ↦
      mul_self_nonneg ((U *ᵥ d) j)) (Finset.mem_univ i)).trans hdot) (mul_self_nonneg _))
  have hnorm : (Uᵀ * U) *ᵥ d = 0 := by rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
  exact sub_eq_zero.mp <| by
    change d = 0; rw [← Matrix.one_mulVec d, ← Matrix.nonsing_inv_mul _ hU,
      ← Matrix.mulVec_mulVec, hnorm, Matrix.mulVec_zero]

/-- Square-invertible equivalence `lsmNormalStep V B = V⁻¹ *ᵥ B` when `IsUnit V.det`. -/
theorem lsmNormalStep_eq_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : IsUnit V.det) (B : n → ℝ) : lsmNormalStep V B = V⁻¹ *ᵥ B := by
  have hVV : IsUnit (Vᵀ * V).det := by rw [Matrix.det_mul, Matrix.det_transpose]; exact hV.mul hV
  exact (eq_lsmNormalStep_of_lsmResidualSq_le hVV B ((by
    rw [lsmResidualSq_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV, Matrix.one_mulVec,
      sub_self, zero_dotProduct] : lsmResidualSq B V (V⁻¹ *ᵥ B) = 0) ▸
    lsmResidualSq_nonneg B V (lsmNormalStep V B))).symm

/-! ### Iterative LSM Position Solution -/

/-- Initial state estimate `X₀ : Fin 4 → ℝ` for iterative LSM position estimation. -/
def lsmInitialEstimate (firstPosition : Bool) (priorPos : EuclideanSpace ℝ (Fin 3)) :
    Fin 4 → ℝ := if firstPosition then 0 else ![priorPos 0, priorPos 1, priorPos 2, 0]

/-- Defining formula for `lsmInitialEstimate`. -/
theorem lsmInitialEstimate_def (firstPosition : Bool) (priorPos : EuclideanSpace ℝ (Fin 3)) :
    lsmInitialEstimate firstPosition priorPos =
      if firstPosition then 0 else ![priorPos 0, priorPos 1, priorPos 2, 0] := by rfl

/-- Cold-start specialization of `lsmInitialEstimate`. -/
@[simp] theorem lsmInitialEstimate_true (priorPos : EuclideanSpace ℝ (Fin 3)) :
    lsmInitialEstimate true priorPos = 0 := by rfl

/-- Warm-start specialization of `lsmInitialEstimate`. -/
@[simp] theorem lsmInitialEstimate_false (priorPos : EuclideanSpace ℝ (Fin 3)) :
    lsmInitialEstimate false priorPos = ![priorPos 0, priorPos 1, priorPos 2, 0] := by rfl

/-- Bounded iterative LSM loop with early stopping when `lsmResidualSq B V X < loss`. -/
def lsmPositionLoop {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (B : n → ℝ) (loss : ℝ) : ℕ → (n → ℝ) → (n → ℝ)
  | 0, X => X
  | k + 1, X =>
    if lsmResidualSq B V X < loss then X else lsmPositionLoop V B loss k (X + V⁻¹ *ᵥ B)

/-- Zero-iteration specialization of `lsmPositionLoop`. -/
@[simp] theorem lsmPositionLoop_zero {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (B : n → ℝ) (loss : ℝ) (X : n → ℝ) :
    lsmPositionLoop V B loss 0 X = X := by rfl

/-- Unfolding equation for `lsmPositionLoop` at `k + 1` iterations. -/
theorem lsmPositionLoop_succ {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (B : n → ℝ) (loss : ℝ) (k : ℕ) (X : n → ℝ) :
    lsmPositionLoop V B loss (k + 1) X =
      if lsmResidualSq B V X < loss then X else lsmPositionLoop V B loss k (X + V⁻¹ *ᵥ B) := by rfl

/-- Top-level iterative LSM position solver combining initialization and bounded iteration. -/
def lsmPositionSolve (firstPosition : Bool) (priorPos : EuclideanSpace ℝ (Fin 3))
    (V : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → ℝ) (loss : ℝ) (iters : ℕ) : Fin 4 → ℝ :=
  lsmPositionLoop V B loss iters (lsmInitialEstimate firstPosition priorPos)

/-- Defining equation for `lsmPositionSolve`. -/
theorem lsmPositionSolve_def (firstPosition : Bool) (priorPos : EuclideanSpace ℝ (Fin 3))
    (V : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → ℝ) (loss : ℝ) (iters : ℕ) :
    lsmPositionSolve firstPosition priorPos V B loss iters =
      lsmPositionLoop V B loss iters (lsmInitialEstimate firstPosition priorPos) := by rfl

/-- Early-stopping invariance of `lsmPositionLoop` once `lsmResidualSq B V X < loss`. -/
theorem lsmPositionLoop_eq_of_lt {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (B : n → ℝ) (loss : ℝ) {X : n → ℝ}
    (hstop : lsmResidualSq B V X < loss) : ∀ iters : ℕ, lsmPositionLoop V B loss iters X = X := by
  intro iters
  induction iters with
  | zero => simp
  | succ k _ => rw [lsmPositionLoop_succ, ite_eq_left_iff.mpr fun h ↦ absurd hstop h]

/-- Semigroup property of `lsmPositionLoop` in the iteration count. -/
theorem lsmPositionLoop_add {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (B : n → ℝ) (loss : ℝ) : ∀ (a b : ℕ) (X : n → ℝ),
    lsmPositionLoop V B loss (a + b) X =
      lsmPositionLoop V B loss b (lsmPositionLoop V B loss a X) := by
  intro a
  induction a with
  | zero => intro b X; simp
  | succ a ih =>
    intro b X
    rw [Nat.add_right_comm, lsmPositionLoop_succ, lsmPositionLoop_succ]; split_ifs with hlt
    · exact (lsmPositionLoop_eq_of_lt V B loss hlt b).symm
    · exact ih b (X + V⁻¹ *ᵥ B)

/-- Exact one-step noiseless convergence of `lsmPositionLoop` from `0` when `B = V *ᵥ Xtrue`. -/
theorem lsmPositionLoop_noiseless {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : IsUnit V.det) {B Xtrue : n → ℝ} (hB : B = V *ᵥ Xtrue)
    {loss : ℝ} (hloss : 0 < loss) (hinit : loss ≤ lsmResidualSq B V 0)
    {iters : ℕ} (hiters : 1 ≤ iters) : lsmPositionLoop V B loss iters 0 = Xtrue := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hiters; rw [hk, Nat.add_comm]
  have hstep : (0 : n → ℝ) + V⁻¹ *ᵥ B = Xtrue := by
    rw [zero_add, hB, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec]
  rw [lsmPositionLoop_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hinit), hstep]
  exact lsmPositionLoop_eq_of_lt V B loss (by simpa [lsmResidualSq_def, hB] using hloss) k

/-- Exact one-step noiseless convergence of `lsmPositionSolve` on cold start. -/
theorem lsmPositionSolve_noiseless (priorPos : EuclideanSpace ℝ (Fin 3))
    {V : Matrix (Fin 4) (Fin 4) ℝ} (hV : IsUnit V.det) {B Xtrue : Fin 4 → ℝ}
    (hB : B = V *ᵥ Xtrue) {loss : ℝ} (hloss : 0 < loss) (hinit : loss ≤ lsmResidualSq B V 0)
    {iters : ℕ} (hiters : 1 ≤ iters) : lsmPositionSolve true priorPos V B loss iters = Xtrue := by
  rw [lsmPositionSolve_def, lsmInitialEstimate_true]
  exact lsmPositionLoop_noiseless hV hB hloss hinit hiters

/-! ### Geocentric Coverage Angle, Spherical Cap Area & Minimal Satellites -/

/-- Geocentric coverage half-angle `υ = arccos((rₑ / (rₑ + rₘ)) * cos θ) - θ`. -/
def geocentricCoverageAngle (re rm θ : ℝ) : ℝ :=
  Real.arccos ((re / (re + rm)) * Real.cos θ) - θ

/-- Defining formula for `geocentricCoverageAngle`. -/
theorem geocentricCoverageAngle_def (re rm θ : ℝ) :
    geocentricCoverageAngle re rm θ = Real.arccos ((re / (re + rm)) * Real.cos θ) - θ := by rfl

/-- Spherical cap ground coverage area `A = 2 * π * rₑ ^ 2 * (1 - cos υ)`. -/
def satelliteCoverageArea (re υ : ℝ) : ℝ := 2 * Real.pi * re ^ 2 * (1 - Real.cos υ)

/-- Defining formula for `satelliteCoverageArea`. -/
theorem satelliteCoverageArea_def (re υ : ℝ) :
    satelliteCoverageArea re υ = 2 * Real.pi * re ^ 2 * (1 - Real.cos υ) := by rfl

/-- Minimal number of satellites `⌈2 / (1 - cos υ)⌉` required for global coverage. -/
def minRequiredSatellites (re rm θ : ℝ) : ℕ :=
  Nat.ceil (2 / (1 - Real.cos (geocentricCoverageAngle re rm θ)))

/-- Defining formula for `minRequiredSatellites`. -/
theorem minRequiredSatellites_def (re rm θ : ℝ) : minRequiredSatellites re rm θ =
    Nat.ceil (2 / (1 - Real.cos (geocentricCoverageAngle re rm θ))) := by rfl

private lemma ratio_mul_cos_mem_Icc {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) : (re / (re + rm)) * Real.cos θ ∈ Icc (0 : ℝ) 1 := by
  have hcos0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  have hden : 0 < re + rm := by linarith
  exact ⟨mul_nonneg (div_nonneg hre.le hden.le) hcos0, (mul_le_mul ((div_le_one hden).mpr
    (by linarith)) (Real.cos_le_one θ) hcos0 zero_le_one).trans_eq (one_mul 1)⟩

/-- Nonnegativity of `geocentricCoverageAngle re rm θ`. -/
theorem geocentricCoverageAngle_nonneg {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) : 0 ≤ geocentricCoverageAngle re rm θ := by
  have hle : re / (re + rm) ≤ 1 := (div_le_one (by linarith : 0 < re + rm)).mpr (by linarith)
  have harc := Real.arccos_le_arccos
    (mul_le_of_le_one_left (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩) hle)
  rw [Real.arccos_cos hθ0 (hθ1.trans (by linarith [Real.pi_pos]))] at harc
  rw [geocentricCoverageAngle_def]; linarith

/-- Strict positivity of `geocentricCoverageAngle re rm θ`. -/
theorem geocentricCoverageAngle_pos {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 < rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2) : 0 < geocentricCoverageAngle re rm θ := by
  have hmem := ratio_mul_cos_mem_Icc hre hrm.le hθ0 hθ1.le
  have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hlt : re / (re + rm) < 1 := (div_lt_one (by linarith : 0 < re + rm)).mpr (by linarith)
  have harc := Real.strictAntiOn_arccos ⟨by linarith [hmem.1], hmem.2⟩
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ (mul_lt_of_lt_one_left hcos_pos hlt)
  rw [Real.arccos_cos hθ0 (hθ1.le.trans (by linarith [Real.pi_pos]))] at harc
  rw [geocentricCoverageAngle_def]; linarith

/-- Upper bound `geocentricCoverageAngle re rm θ ≤ π / 2 - θ`. -/
theorem geocentricCoverageAngle_le_pi_div_two_sub {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    geocentricCoverageAngle re rm θ ≤ Real.pi / 2 - θ := by
  have harc := Real.arccos_le_arccos (ratio_mul_cos_mem_Icc hre hrm hθ0 hθ1).1
  rw [Real.arccos_zero] at harc; rw [geocentricCoverageAngle_def]; linarith

/-- Upper bound `geocentricCoverageAngle re rm θ ≤ π / 2`. -/
theorem geocentricCoverageAngle_le_pi_div_two {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) : geocentricCoverageAngle re rm θ ≤ Real.pi / 2 :=
  le_trans (geocentricCoverageAngle_le_pi_div_two_sub hre hrm hθ0 hθ1) (by linarith)

/-- Exact cosine relation `cos(υ + θ) = (rₑ / (rₑ + rₘ)) * cos θ`. -/
theorem cos_geocentricCoverageAngle_add {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    Real.cos (geocentricCoverageAngle re rm θ + θ) = (re / (re + rm)) * Real.cos θ := by
  have hmem := ratio_mul_cos_mem_Icc hre hrm hθ0 hθ1
  rw [geocentricCoverageAngle_def, sub_add_cancel]
  exact Real.cos_arccos (by linarith [hmem.1]) hmem.2

/-- Algebraic expansion of `cos(geocentricCoverageAngle re rm θ)`. -/
theorem cos_geocentricCoverageAngle {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    Real.cos (geocentricCoverageAngle re rm θ) = (re * Real.cos θ ^ 2 +
      √(re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm) * Real.sin θ) / (re + rm) := by
  have hmem := ratio_mul_cos_mem_Icc hre hrm hθ0 hθ1
  set x := (re / (re + rm)) * Real.cos θ; set α := Real.arccos x
  have hcos_α : Real.cos α = x := Real.cos_arccos (by linarith [hmem.1]) hmem.2
  have hsin_α : Real.sin α = √(1 - x ^ 2) := by
    rw [← Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg x)
      (Real.arccos_le_pi x)), Real.sin_sq, hcos_α]
  have hne : re + rm ≠ 0 := (by linarith : 0 < re + rm).ne'
  have hsqrt : √(1 - x ^ 2) = √(re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm) / (re + rm) := by
    rw [(by simp only [x]; rw [mul_pow, div_pow, Real.cos_sq' θ]; field_simp; ring :
        1 - x ^ 2 = (re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm) / (re + rm) ^ 2),
      Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
  rw [geocentricCoverageAngle_def, Real.cos_sub]
  change Real.cos α * Real.cos θ + Real.sin α * Real.sin θ = _
  rw [hcos_α, hsin_α, hsqrt]; simp only [x]; field_simp

/-- Euclidean Law-of-Cosines derivation of `geocentricCoverageAngle` for triangle `O U S`. -/
theorem geocentricAngle_eq_of_euclidean_triangle {O U S : EuclideanSpace ℝ (Fin 3)}
    {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    (hU : dist U O = re) (hS : dist S O = re + rm)
    (hang : EuclideanGeometry.angle O U S = Real.pi / 2 + θ) :
    EuclideanGeometry.angle U O S = geocentricCoverageAngle re rm θ := by
  have hd := slantRange_eq_of_euclidean_triangle hre hθ0 hθ1 hU hS hang
  have hlaw := EuclideanGeometry.law_cos U O S
  rw [hU, hS, dist_comm U S, hd, satelliteSlantRange_def] at hlaw
  set R := √(re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm)
  have hR_sq : R * R = re * re * (Real.sin θ * Real.sin θ) + rm * rm + 2 * re * rm := by
    dsimp only [R]; rw [← sq, Real.sq_sqrt (by positivity)]; ring
  have hne : re + rm ≠ 0 := (by linarith : 0 < re + rm).ne'
  have hcos_eq : Real.cos (EuclideanGeometry.angle U O S) =
      (re * Real.cos θ ^ 2 + R * Real.sin θ) / (re + rm) := by
    have hsc : Real.cos θ * Real.cos θ = 1 - Real.sin θ * Real.sin θ := by
      simpa [sq] using Real.cos_sq' θ
    have hmul : 2 * re * (re + rm) * Real.cos (EuclideanGeometry.angle U O S) =
        2 * re * (re * Real.cos θ ^ 2 + R * Real.sin θ) := by rw [sq, hsc]; linarith [sq R]
    apply mul_left_cancel₀ (by positivity : 2 * re * (re + rm) ≠ 0); rw [hmul]; field_simp
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg U O S, EuclideanGeometry.angle_le_pi U O S⟩
    ⟨geocentricCoverageAngle_nonneg hre hrm hθ0 hθ1, (geocentricCoverageAngle_le_pi_div_two
      hre hrm hθ0 hθ1).trans (by linarith [Real.pi_pos])⟩
    (hcos_eq.trans (cos_geocentricCoverageAngle hre hrm hθ0 hθ1).symm)

/-- Archimedes' spherical-zone integral equals `satelliteCoverageArea re υ`. -/
theorem integral_archimedes_spherical_zone (re υ : ℝ) :
    (∫ _z in (re * Real.cos υ)..re, 2 * Real.pi * re) = satelliteCoverageArea re υ := by
  rw [intervalIntegral.integral_const, smul_eq_mul, satelliteCoverageArea_def]; ring

private lemma dist_add_smul_sphere (O : EuclideanSpace ℝ (Fin 3))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {r : ℝ} (hr : 0 ≤ r) :
    dist (O + r • (u : EuclideanSpace ℝ (Fin 3))) O = r := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere u,
    Real.norm_of_nonneg hr, mul_one]

private lemma dist_sq_sphere_points (O : EuclideanSpace ℝ (Fin 3))
    (u s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (re rm : ℝ) :
    dist (O + (re + rm) • (s : EuclideanSpace ℝ (Fin 3)))
        (O + re • (u : EuclideanSpace ℝ (Fin 3))) ^ 2 = (re + rm) ^ 2 + re ^ 2 -
      2 * re * (re + rm) * ⟪(u : EuclideanSpace ℝ (Fin 3)), (s : EuclideanSpace ℝ (Fin 3))⟫ := by
  have hu := norm_eq_of_mem_sphere u; have hs := norm_eq_of_mem_sphere s
  rw [dist_eq_norm, (by abel : (O + (re + rm) • (s : EuclideanSpace ℝ (Fin 3))) -
      (O + re • (u : EuclideanSpace ℝ (Fin 3))) =
      (re + rm) • (s : EuclideanSpace ℝ (Fin 3)) - re • (u : EuclideanSpace ℝ (Fin 3))),
    norm_sub_sq_real, norm_smul, norm_smul, hs, hu, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (s : EuclideanSpace ℝ (Fin 3)) u]
  simp only [Real.norm_eq_abs, sq_abs, mul_one]; ring

/-- Equivalence between `dist S U ≤ satelliteSlantRange rₑ rₘ θ` and cap membership. -/
theorem dist_le_slantRange_iff_mem_closedSphericalCap (O : EuclideanSpace ℝ (Fin 3))
    (u s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    dist (O + (re + rm) • (s : EuclideanSpace ℝ (Fin 3)))
        (O + re • (u : EuclideanSpace ℝ (Fin 3))) ≤ satelliteSlantRange re rm θ ↔
      u ∈ Metric.closedSphericalCap (s : EuclideanSpace ℝ (Fin 3))
        (Real.cos (geocentricCoverageAngle re rm θ)) := by
  rw [Metric.mem_closedSphericalCap]
  have hd0 := le_trans hrm (rm_le_satelliteSlantRange hre hrm hθ0 hθ1)
  have hR_sq := Real.sq_sqrt (by positivity : 0 ≤ re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm)
  set R := √(re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm)
  have hsl : satelliteSlantRange re rm θ ^ 2 =
      2 * re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm - 2 * re * R * Real.sin θ := by
    rw [satelliteSlantRange_def]; nlinarith
  have hne : re + rm ≠ 0 := (by linarith : 0 < re + rm).ne'
  rw [← sq_le_sq₀ dist_nonneg hd0, dist_sq_sphere_points, hsl,
    cos_geocentricCoverageAngle hre hrm hθ0 hθ1, ← (by rw [Real.cos_sq' θ]; field_simp; ring :
      (re + rm) ^ 2 + re ^ 2 -
        2 * re * (re + rm) * ((re * Real.cos θ ^ 2 + R * Real.sin θ) / (re + rm)) =
        2 * re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm - 2 * re * R * Real.sin θ)]
  have hpos : 0 < 2 * re * (re + rm) := by positivity
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hpos,
    fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hpos.le]⟩

/-- Equivalence between elevation visibility `π / 2 + θ ≤ ∠ O U S` and cap membership. -/
theorem elevation_ge_iff_mem_closedSphericalCap (O : EuclideanSpace ℝ (Fin 3))
    (u s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 < rm) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    Real.pi / 2 + θ ≤ EuclideanGeometry.angle O (O + re • (u : EuclideanSpace ℝ (Fin 3)))
        (O + (re + rm) • (s : EuclideanSpace ℝ (Fin 3))) ↔
      u ∈ Metric.closedSphericalCap (s : EuclideanSpace ℝ (Fin 3))
        (Real.cos (geocentricCoverageAngle re rm θ)) := by
  rw [← dist_le_slantRange_iff_mem_closedSphericalCap O u s hre hrm.le hθ0 hθ1]
  set U := O + re • (u : EuclideanSpace ℝ (Fin 3))
  set S := O + (re + rm) • (s : EuclideanSpace ℝ (Fin 3))
  have hU : dist U O = re := dist_add_smul_sphere O u hre.le
  have hS : dist S O = re + rm := dist_add_smul_sphere O s (by linarith)
  have hd_pos : 0 < dist S U := by have htri := dist_triangle S U O; rw [hU, hS] at htri; linarith
  have hlaw := EuclideanGeometry.law_cos O U S; rw [dist_comm O U, hU, dist_comm O S, hS] at hlaw
  have hcos_iff : Real.pi / 2 + θ ≤ EuclideanGeometry.angle O U S ↔
      Real.cos (EuclideanGeometry.angle O U S) ≤ Real.cos (Real.pi / 2 + θ) :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨EuclideanGeometry.angle_nonneg O U S,
      EuclideanGeometry.angle_le_pi O U S⟩ ⟨by linarith [Real.pi_pos], by linarith⟩).symm
  have hcos_add : Real.cos (Real.pi / 2 + θ) = -Real.sin θ := by rw [Real.cos_add]; simp
  have hsin0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (hθ1.trans (by linarith [Real.pi_pos]))
  have hden : 0 < 2 * re * dist S U := by positivity
  have hmul_iff : Real.cos (EuclideanGeometry.angle O U S) ≤ -Real.sin θ ↔
      (dist S U + re * Real.sin θ) ^ 2 ≤ re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm :=
    ⟨fun h ↦ by have hm := mul_le_mul_of_nonneg_left h hden.le; nlinarith, fun h ↦ by nlinarith⟩
  rw [hcos_iff, hcos_add, hmul_iff, satelliteSlantRange_def, le_sub_iff_add_le]
  exact ⟨Real.le_sqrt_of_sq_le, fun h ↦
    (pow_le_pow_left₀ (by positivity) h 2).trans_eq (Real.sq_sqrt (by positivity))⟩

/-- Equivalence between `∠ U O S ≤ geocentricCoverageAngle rₑ rₘ θ` and cap membership. -/
theorem geocentricAngle_le_iff_mem_closedSphericalCap (O : EuclideanSpace ℝ (Fin 3))
    (u s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    EuclideanGeometry.angle (O + re • (u : EuclideanSpace ℝ (Fin 3))) O
        (O + (re + rm) • (s : EuclideanSpace ℝ (Fin 3))) ≤ geocentricCoverageAngle re rm θ ↔
      u ∈ Metric.closedSphericalCap (s : EuclideanSpace ℝ (Fin 3))
        (Real.cos (geocentricCoverageAngle re rm θ)) := by
  set U := O + re • (u : EuclideanSpace ℝ (Fin 3))
  set S := O + (re + rm) • (s : EuclideanSpace ℝ (Fin 3))
  have hcos_iff : EuclideanGeometry.angle U O S ≤ geocentricCoverageAngle re rm θ ↔
      Real.cos (geocentricCoverageAngle re rm θ) ≤ Real.cos (EuclideanGeometry.angle U O S) :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨geocentricCoverageAngle_nonneg hre hrm hθ0 hθ1,
      (geocentricCoverageAngle_le_pi_div_two hre hrm hθ0 hθ1).trans (by linarith [Real.pi_pos])⟩
      ⟨EuclideanGeometry.angle_nonneg U O S, EuclideanGeometry.angle_le_pi U O S⟩).symm
  have hlaw := EuclideanGeometry.law_cos U O S
  have hds := dist_sq_sphere_points O u s re rm; change dist S U ^ 2 = _ at hds
  rw [dist_comm U S, ← sq, hds, dist_add_smul_sphere O u hre.le,
    dist_add_smul_sphere O s (by linarith)] at hlaw
  rw [Metric.mem_closedSphericalCap, hcos_iff,
    (mul_left_cancel₀ (by positivity : 2 * re * (re + rm) ≠ 0) (by linarith) :
      Real.cos (EuclideanGeometry.angle U O S) =
        ⟪(u : EuclideanSpace ℝ (Fin 3)), (s : EuclideanSpace ℝ (Fin 3))⟫)]

/-- Positivity of `1 - cos(geocentricCoverageAngle re rm θ)`. -/
theorem one_sub_cos_geocentricCoverageAngle_pos {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 < rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2) :
    0 < 1 - Real.cos (geocentricCoverageAngle re rm θ) := by
  have hpos := geocentricCoverageAngle_pos hre hrm hθ0 hθ1
  have hcos := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpos.le,
    (geocentricCoverageAngle_le_pi_div_two hre hrm.le hθ0 hθ1.le).trans
      (by linarith [Real.pi_pos])⟩ hpos
  rw [Real.cos_zero] at hcos; linarith

/-- Positivity of `satelliteCoverageArea`. -/
theorem satelliteCoverageArea_pos {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 < rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2) :
    0 < satelliteCoverageArea re (geocentricCoverageAngle re rm θ) := by
  rw [satelliteCoverageArea_def]
  have h1 := one_sub_cos_geocentricCoverageAngle_pos hre hrm hθ0 hθ1; positivity [Real.pi_pos]

/-- Global Earth surface-area covering bound `4 * π * rₑ ^ 2 ≤ minRequiredSatellites * A`. -/
theorem global_coverage_area_le {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 < rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2) :
    4 * Real.pi * re ^ 2 ≤ (minRequiredSatellites re rm θ : ℝ) *
      satelliteCoverageArea re (geocentricCoverageAngle re rm θ) := by
  set υ := geocentricCoverageAngle re rm θ
  have h1 := one_sub_cos_geocentricCoverageAngle_pos hre hrm hθ0 hθ1
  have hceil : 2 / (1 - Real.cos υ) ≤ (minRequiredSatellites re rm θ : ℝ) := by
    rw [minRequiredSatellites_def]; exact Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_right hceil (satelliteCoverageArea_pos hre hrm hθ0 hθ1).le
  have hid : (2 / (1 - Real.cos υ)) * satelliteCoverageArea re υ = 4 * Real.pi * re ^ 2 := by
    rw [satelliteCoverageArea_def]; have hne : 1 - Real.cos υ ≠ 0 := h1.ne'; field_simp; ring
  linarith

/-- Strict antitonicity of `geocentricCoverageAngle` in elevation angle `θ` on `[0, π / 2]`. -/
theorem strictAntiOn_geocentricCoverageAngle_theta {re rm : ℝ} (hre : 0 < re) (hrm : 0 < rm) :
    StrictAntiOn (geocentricCoverageAngle re rm) (Icc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
    ((Real.continuous_arccos.comp (continuous_const.mul Real.continuous_cos)).sub
      continuous_id |>.continuousOn) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ; set k : ℝ := re / (re + rm)
  have hk0 : 0 < k := by positivity
  have hk1 : k < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hcos0 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hcos1 := Real.cos_le_one θ; have hprod1 : k * Real.cos θ < 1 := by nlinarith
  have hd := ((Real.hasDerivAt_arccos (by linarith [mul_nonneg hk0.le hcos0.le])
    hprod1.ne).comp θ ((Real.hasDerivAt_cos θ).const_mul k)).sub (hasDerivAt_id θ)
  change HasDerivAt (geocentricCoverageAngle re rm) _ θ at hd; rw [hd.deriv]
  have hsq1 : (k * Real.cos θ) ^ 2 < 1 := by nlinarith [mul_nonneg hk0.le hcos0.le]
  have hsin_lt : k * Real.sin θ < √(1 - (k * Real.cos θ) ^ 2) := Real.lt_sqrt_of_sq_lt <| by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ), (by nlinarith : k ^ 2 < 1)]
  have hdiv_lt : (k * Real.sin θ) / √(1 - (k * Real.cos θ) ^ 2) < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by linarith))).mpr hsin_lt
  linarith [(by ring : -(1 / √(1 - (k * Real.cos θ) ^ 2)) * (k * -Real.sin θ) - 1 =
    (k * Real.sin θ) / √(1 - (k * Real.cos θ) ^ 2) - 1)]

private lemma satelliteCoverageArea_lt_of_angle_lt {re υ₁ υ₂ : ℝ} (hre : 0 < re)
    (h0 : 0 ≤ υ₁) (hlt : υ₁ < υ₂) (h1 : υ₂ ≤ Real.pi) :
    satelliteCoverageArea re υ₁ < satelliteCoverageArea re υ₂ := by
  have hcos_lt := Real.strictAntiOn_cos ⟨h0, hlt.le.trans h1⟩ ⟨h0.trans hlt.le, h1⟩ hlt
  rw [satelliteCoverageArea_def, satelliteCoverageArea_def]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hcos_lt 1) (by positivity [Real.pi_pos])

private lemma minSat_le_of_area_lt {re rm₁ θ₁ rm₂ θ₂ : ℝ} (hre : 0 < re)
    (h1_pos : 0 < 1 - Real.cos (geocentricCoverageAngle re rm₂ θ₂))
    (harea : satelliteCoverageArea re (geocentricCoverageAngle re rm₂ θ₂) <
      satelliteCoverageArea re (geocentricCoverageAngle re rm₁ θ₁)) :
    minRequiredSatellites re rm₁ θ₁ ≤ minRequiredSatellites re rm₂ θ₂ := by
  rw [satelliteCoverageArea_def, satelliteCoverageArea_def] at harea
  have hpos : 0 < 2 * Real.pi * re ^ 2 := by positivity [Real.pi_pos]
  have h1_lt : 1 - Real.cos (geocentricCoverageAngle re rm₂ θ₂) <
      1 - Real.cos (geocentricCoverageAngle re rm₁ θ₁) := by nlinarith
  rw [minRequiredSatellites_def, minRequiredSatellites_def]
  exact Nat.ceil_mono (div_le_div_of_nonneg_left zero_le_two h1_pos h1_lt.le)

/-- Strict antitonicity of `satelliteCoverageArea` in elevation angle `θ` on `[0, π / 2]`. -/
theorem strictAntiOn_satelliteCoverageArea_theta {re rm : ℝ} (hre : 0 < re) (hrm : 0 < rm) :
    StrictAntiOn (fun θ ↦ satelliteCoverageArea re (geocentricCoverageAngle re rm θ))
      (Icc 0 (Real.pi / 2)) :=
  fun _ hθ₁ _ hθ₂ hlt ↦ satelliteCoverageArea_lt_of_angle_lt hre
    (geocentricCoverageAngle_nonneg hre hrm.le hθ₂.1 hθ₂.2)
    (strictAntiOn_geocentricCoverageAngle_theta hre hrm hθ₁ hθ₂ hlt)
    ((geocentricCoverageAngle_le_pi_div_two hre hrm.le hθ₁.1 hθ₁.2).trans
      (by linarith [Real.pi_pos]))

/-- Monotonicity of `minRequiredSatellites` in elevation angle `θ` on `[0, π / 2)`. -/
theorem monotoneOn_minRequiredSatellites_theta {re rm : ℝ} (hre : 0 < re) (hrm : 0 < rm) :
    MonotoneOn (minRequiredSatellites re rm) (Ico 0 (Real.pi / 2)) := fun _ hθ₁ _ hθ₂ hle ↦
  hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ minSat_le_of_area_lt hre
    (one_sub_cos_geocentricCoverageAngle_pos hre hrm hθ₂.1 hθ₂.2)
    (strictAntiOn_satelliteCoverageArea_theta hre hrm ⟨hθ₁.1, hθ₁.2.le⟩ ⟨hθ₂.1, hθ₂.2.le⟩ hlt)

/-- Strict monotonicity of `geocentricCoverageAngle` in orbital altitude `rₘ` on `[0, ∞)`. -/
theorem strictMonoOn_geocentricCoverageAngle_rm {re θ : ℝ} (hre : 0 < re)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2) :
    StrictMonoOn (fun rm ↦ geocentricCoverageAngle re rm θ) (Ici 0) := by
  intro rm₁ hrm₁ rm₂ hrm₂ hlt; rw [mem_Ici] at hrm₁ hrm₂
  have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hrat_lt := div_lt_div_of_pos_left hre (by linarith : 0 < re + rm₁)
    (by linarith : re + rm₁ < re + rm₂)
  have hmem₁ := ratio_mul_cos_mem_Icc hre hrm₁ hθ0 hθ1.le
  have hmem₂ := ratio_mul_cos_mem_Icc hre hrm₂ hθ0 hθ1.le
  have harc_lt := Real.strictAntiOn_arccos ⟨by linarith [hmem₂.1], hmem₂.2⟩
    ⟨by linarith [hmem₁.1], hmem₁.2⟩ (mul_lt_mul_of_pos_right hrat_lt hcos_pos)
  dsimp only; rw [geocentricCoverageAngle_def, geocentricCoverageAngle_def]; linarith

/-- Strict monotonicity of `satelliteCoverageArea` in orbital altitude `rₘ` on `[0, ∞)`. -/
theorem strictMonoOn_satelliteCoverageArea_rm {re θ : ℝ} (hre : 0 < re)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2) :
    StrictMonoOn (fun rm ↦ satelliteCoverageArea re (geocentricCoverageAngle re rm θ)) (Ici 0) :=
  fun _ hrm₁ _ hrm₂ hlt ↦ satelliteCoverageArea_lt_of_angle_lt hre
    (geocentricCoverageAngle_nonneg hre hrm₁ hθ0 hθ1.le)
    (strictMonoOn_geocentricCoverageAngle_rm hre hθ0 hθ1 hrm₁ hrm₂ hlt)
    ((geocentricCoverageAngle_le_pi_div_two hre hrm₂ hθ0 hθ1.le).trans
      (by linarith [Real.pi_pos]))

/-- Antitonicity of `minRequiredSatellites` in orbital altitude `rₘ` on `(0, ∞)`. -/
theorem antitoneOn_minRequiredSatellites_rm {re θ : ℝ} (hre : 0 < re)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2) :
    AntitoneOn (fun rm ↦ minRequiredSatellites re rm θ) (Ioi 0) := fun _ hrm₁ _ hrm₂ hle ↦
  hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ minSat_le_of_area_lt hre
    (one_sub_cos_geocentricCoverageAngle_pos hre hrm₁ hθ0 hθ1)
    (strictMonoOn_satelliteCoverageArea_rm hre hθ0 hθ1 hrm₁.le hrm₂.le hlt)

/-- MEO (`rₘ = 20000`) vs. LEO (`rₘ = 500`) comparison (`rₑ = 6378`) for `0 ≤ θ < π / 2`. -/
theorem meo_vs_leo_coverage_comparison {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2) :
    geocentricCoverageAngle 6378 500 θ < geocentricCoverageAngle 6378 20000 θ ∧
      satelliteCoverageArea 6378 (geocentricCoverageAngle 6378 500 θ) <
        satelliteCoverageArea 6378 (geocentricCoverageAngle 6378 20000 θ) ∧
      minRequiredSatellites 6378 20000 θ ≤ minRequiredSatellites 6378 500 θ := by
  refine ⟨strictMonoOn_geocentricCoverageAngle_rm (by norm_num) hθ0 hθ1 ?_ ?_ ?_,
    strictMonoOn_satelliteCoverageArea_rm (by norm_num) hθ0 hθ1 ?_ ?_ ?_,
    antitoneOn_minRequiredSatellites_rm (by norm_num) hθ0 hθ1 ?_ ?_ ?_⟩ <;> norm_num

/-- Exact MEO constellation size `minRequiredSatellites 6378 20000 (π / 3) = 26 ≤ 40`. -/
theorem minRequiredSatellites_meo_pi_div_three :
    minRequiredSatellites 6378 20000 (Real.pi / 3) = 26 := by
  rw [minRequiredSatellites_def]
  have hcos : Real.cos (geocentricCoverageAngle 6378 20000 (Real.pi / 3)) =
      (3189 + √2056887489) / 52756 := by
    rw [cos_geocentricCoverageAngle (by norm_num) (by norm_num) (by positivity [Real.pi_pos])
      (by linarith [Real.pi_pos]), Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsq : ((6378 : ℝ) ^ 2 * (√3 / 2) ^ 2 + 20000 ^ 2 + 2 * 6378 * 20000) * 3 =
        2056887489 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hprod := (Real.sqrt_mul (by positivity) 3).symm.trans (congrArg Real.sqrt hsq); linarith
  have hlo : (45352 : ℝ) < √2056887489 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : √2056887489 < (45353 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1_pos : (0 : ℝ) < 1 - (3189 + √2056887489) / 52756 := by linarith
  refine (Nat.ceil_eq_iff (by norm_num)).mpr ?_
  rw [hcos, lt_div_iff₀ h1_pos, div_le_iff₀ h1_pos]; constructor <;> (norm_num; linarith)

/-- At the nominal INAC elevation angle `θ = π / 10`, MEO requires at most `40` satellites. -/
theorem minRequiredSatellites_meo_pi_div_ten_le :
    minRequiredSatellites 6378 20000 (Real.pi / 10) ≤ 40 := by
  have hle := monotoneOn_minRequiredSatellites_theta (re := 6378) (rm := 20000) (by norm_num)
    (by norm_num) ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by linarith [Real.pi_pos] : Real.pi / 10 ≤ Real.pi / 3)
  rw [minRequiredSatellites_meo_pi_div_three] at hle; omega

/-- LEO requires more than `10000` satellites at `5 * π / 12` (`75°`), strictly more than MEO. -/
theorem ten_thousand_lt_minRequiredSatellites_leo :
    10000 < minRequiredSatellites 6378 500 (5 * Real.pi / 12) ∧
      minRequiredSatellites 6378 20000 (5 * Real.pi / 12) <
        minRequiredSatellites 6378 500 (5 * Real.pi / 12) := by
  set θ := 5 * Real.pi / 12 with hθ_def
  have hθ0 : 0 ≤ θ := by rw [hθ_def]; positivity [Real.pi_pos]
  have hθ1 : θ < Real.pi / 2 := by rw [hθ_def]; linarith [Real.pi_pos]
  have hθ_eq : θ = Real.pi / 4 + Real.pi / 6 := by rw [hθ_def]; ring
  have hcos_θ : Real.cos θ = √2 * (√3 - 1) / 4 := by
    rw [hθ_eq, Real.cos_add, Real.cos_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_four,
      Real.sin_pi_div_six]; ring
  have hsin_θ : Real.sin θ = √2 * (√3 + 1) / 4 := by
    rw [hθ_eq, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.cos_pi_div_four,
      Real.sin_pi_div_six]; ring
  have hs2_lo : (14142135 / 10000000 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : √2 < (14142136 / 10000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_lo : (17320508 / 10000000 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : √3 < (17320509 / 10000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcos_lo : (258819 / 1000000 : ℝ) < Real.cos θ := by rw [hcos_θ]; nlinarith
  have hcos_hi : Real.cos θ < (26 / 100 : ℝ) := by rw [hcos_θ]; nlinarith
  have hsin_lo : (965925 / 1000000 : ℝ) < Real.sin θ := by rw [hsin_θ]; nlinarith
  have hsin_hi : Real.sin θ < (97 / 100 : ℝ) := by rw [hsin_θ]; nlinarith
  have hleo : 10000 < minRequiredSatellites 6378 500 θ := by
    rw [minRequiredSatellites_def, Nat.lt_ceil]
    have hR_lo : (667693 / 100 : ℝ) <
        √(6378 ^ 2 * Real.sin θ ^ 2 + 500 ^ 2 + 2 * 6378 * 500) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hcos_gt : (4999 / 5000 : ℝ) < Real.cos (geocentricCoverageAngle 6378 500 θ) := by
      rw [cos_geocentricCoverageAngle (by norm_num) (by norm_num) hθ0 hθ1.le]; nlinarith
    rw [lt_div_iff₀ (one_sub_cos_geocentricCoverageAngle_pos (by norm_num) (by norm_num) hθ0 hθ1)]
    norm_num; linarith
  have hmeo : minRequiredSatellites 6378 20000 θ ≤ 10000 := by
    rw [minRequiredSatellites_def, Nat.ceil_le]
    have hR_hi : √(6378 ^ 2 * Real.sin θ ^ 2 + 20000 ^ 2 + 2 * 6378 * 20000) ≤ (26378 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.sin_sq_le_one θ]⟩
    have hprod_hi := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hR_hi (by linarith : 0 ≤ Real.sin θ))
      (mul_lt_mul_of_pos_left hsin_hi (by norm_num))
    have hcos_lt : Real.cos (geocentricCoverageAngle 6378 20000 θ) < (99 / 100 : ℝ) := by
      rw [cos_geocentricCoverageAngle (by norm_num) (by norm_num) hθ0 hθ1.le]
      linarith [pow_lt_pow_left₀ (n := 2) hcos_hi (by linarith : 0 ≤ Real.cos θ) (by norm_num)]
    rw [div_le_iff₀ (one_sub_cos_geocentricCoverageAngle_pos (by norm_num) (by norm_num) hθ0 hθ1)]
    norm_num; linarith
  exact ⟨hleo, lt_of_le_of_lt hmeo hleo⟩

end Papers.arxiv_2305_09328
