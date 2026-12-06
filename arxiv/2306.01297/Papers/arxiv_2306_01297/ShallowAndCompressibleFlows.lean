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
public import Papers.arxiv_2306_01297.NonlinearBoundaryTheory
public import PaperLib.Analysis.PDE.CompressibleEuler

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt

/-!
# 2D Shallow Water and Compressible Euler Nonlinear Boundary Applications

Formalizes Subsections 6.2 (`SWEex_2D`) and 6.3 (`CEEex_2D`) of Jan Nordström, "Nonlinear
Boundary Conditions for Initial Boundary Value Problems with Applications in Computational Fluid
Dynamics" (`arXiv:2306.01297v2`, `BC_CFD_NEW_VISC_V10.tex`): skew-symmetric formulations, boundary
flux symmetrization and contraction, characteristic diagonalization, inflow Dirichlet vs.
characteristic boundary treatments, and unconstrained outflow positivity for the 2D shallow water
equations (SWEs) and 2D compressible Euler equations (CEEs), linked to
`TauCeti.PDE.CompressibleEuler`.

## Main declarations

* 2D SWEs: `sweA`, `sweB`, `sweC`, `swe_isSkewSymmetricSystem`, `swe_symmetric_boundary_matrix_eq`,
  `swe_boundary_param_independent`, `swe_rotated_boundary_identity`, `swe_inflow_dirichlet`,
  `swe_inflow_characteristic`, `swe_outflow_unconstrained`.
* 2D CEEs: `ceeP`, `ceeA`, `ceeB`, `cee_soundSpeed_eq`, `cee_isSkewSymmetricSystem`,
  `cee_boundary_double_eq_rotated`, `cee_rotated_eq_contracted`, `cee_outflow_unconstrained`,
  `ceeMachPsi_zero_iff`, `cee_characteristic_diagonal_identity`, `cee_inflow_dirichlet_repaired`,
  `cee_inflow_characteristic`.

## Source correspondence

* `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`): Subsection 6.2 (`SWEex_2D`, Eq. (6.15)
  `boundarmatrix_2D`) and Subsection 6.3 (`CEEex_2D`, Eq. (6.21)
  `boundarmatrix_contraction_rotated`,
  Eq. (6.26) `contracted_CEE_BT`, Eq. (6.27) `IEE_outflow_ex`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01297

open Matrix TauCeti.PDE.CompressibleEuler

private lemma vec1_0 {α : Type*} (a : α) : ![a] 0 = a := rfl
private lemma vec2_0 {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) : ![a, b] 1 = b := rfl
private lemma vec3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

private lemma fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | 0 => h0 | 1 => h1
private lemma fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2

private lemma zero_strongRCondition {mNeg mPos : ℕ} :
    StrongRCondition (0 : Matrix (Fin mNeg) (Fin mPos) ℝ) := by
  rw [strongRCondition_iff]
  simpa using (Matrix.PosDef.one : (1 : Matrix (Fin mPos) (Fin mPos) ℝ).PosDef)

private lemma zero_sCondition_iff {mNeg mPos p : ℕ} (S : Matrix (Fin mNeg) (Fin p) ℝ) :
    SCondition (0 : Matrix (Fin mNeg) (Fin mPos) ℝ) S ↔ (1 - Sᵀ * S).PosSemidef := by
  rw [sCondition_iff]; simp

/-! ### 1. The 2D Shallow Water Equations -/

section ShallowWater2D

/-- Energy norm weight matrix `P = I₃` for the 2D shallow water equations. -/
def sweP : Matrix (Fin 3) (Fin 3) ℝ := 1
/-- Physical 2D shallow water state vector `U = (φ, √φ u, √φ v)`. -/
@[expose] def sweState (φ u v : ℝ) : Fin 3 → ℝ := ![φ, Real.sqrt φ * u, Real.sqrt φ * v]

/-- First directional matrix `A(α, U)` of the skew-symmetric 2D shallow water system. -/
@[expose] def sweA (α : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![α * (U 1 / Real.sqrt (U 0)), (1 - 3 * α) * Real.sqrt (U 0), 0],
      ![2 * α * Real.sqrt (U 0), (1 / 2 : ℝ) * (U 1 / Real.sqrt (U 0)), 0],
      ![0, 0, (1 / 2 : ℝ) * (U 1 / Real.sqrt (U 0))]]

/-- Second directional matrix `B(β, U)` of the skew-symmetric 2D shallow water system. -/
@[expose] def sweB (β : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![β * (U 2 / Real.sqrt (U 0)), 0, (1 - 3 * β) * Real.sqrt (U 0)],
      ![0, (1 / 2 : ℝ) * (U 2 / Real.sqrt (U 0)), 0],
      ![2 * β * Real.sqrt (U 0), 0, (1 / 2 : ℝ) * (U 2 / Real.sqrt (U 0))]]

/-- Transpose flux matrix `A(α, U)ᵀ` multiplying `U_x`. -/
def sweBFlux (α : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (sweA α U)ᵀ
/-- Transpose flux matrix `B(β, U)ᵀ` multiplying `U_y`. -/
def sweBFluxY (β : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (sweB β U)ᵀ
/-- Coriolis zero-order skew matrix `C(f)` for the 2D shallow water equations. -/
def sweC (f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![0, 0, -f], ![0, f, 0]]
/-- Positive definiteness of the shallow water energy matrix `sweP`. -/
theorem sweP_posDef : sweP.PosDef := Matrix.PosDef.one

/-- Skew-symmetry of the two-parameter 2D shallow water system `(A, B)` with `C(f)`. -/
theorem swe_isSkewSymmetricSystem (α β f : ℝ) :
    IsSkewSymmetricSystem ![sweA α, sweB β]
      ![fun v ↦ (sweA α v)ᵀ, fun v ↦ (sweB β v)ᵀ] (fun _ ↦ sweC f) := by
  rw [isSkewSymmetricSystem_iff]
  refine ⟨fun i v ↦ by fin_cases i <;> rfl, fun _ ↦ ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [sweC]

/-- Symmetry of `sweA (1 / 5) U` and `sweB (1 / 5) U` at `α = β = 1 / 5`. -/
theorem sweAB_symm_oneFifth (U : Fin 3 → ℝ) :
    (sweA (1 / 5) U).IsSymm ∧ (sweB (1 / 5) U).IsSymm := by
  constructor
  · refine Matrix.ext (fin3_all (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_)) <;>
      norm_num [sweA]
  · refine Matrix.ext (fin3_all (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_)) <;>
      norm_num [sweB]

/-- Exact symmetric part `(1 / 2)(M + Mᵀ)` of `M = n₁ A(α, U) + n₂ B(β, U)` (`(0, 0)` entry
`α n₁ u + β n₂ v`). -/
@[expose] def sweExactSymmBoundaryMat (α β n₁ n₂ : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := U 1 / Real.sqrt (U 0); let v := U 2 / Real.sqrt (U 0); let u_n := n₁ * u + n₂ * v
  Matrix.of
    ![![α * n₁ * u + β * n₂ * v, ((1 - α) / 2) * n₁ * Real.sqrt (U 0),
        ((1 - β) / 2) * n₂ * Real.sqrt (U 0)],
      ![((1 - α) / 2) * n₁ * Real.sqrt (U 0), (1 / 2 : ℝ) * u_n, 0],
      ![((1 - β) / 2) * n₂ * Real.sqrt (U 0), 0, (1 / 2 : ℝ) * u_n]]

/-- Exact symmetric-part identity `(1 / 2)(M + Mᵀ) = sweExactSymmBoundaryMat α β n₁ n₂ U`. -/
theorem swe_symmetric_boundary_matrix_eq (α β n₁ n₂ : ℝ) (U : Fin 3 → ℝ) :
    let M := n₁ • sweA α U + n₂ • sweB β U
    (1 / 2 : ℝ) • (M + Mᵀ) = sweExactSymmBoundaryMat α β n₁ n₂ U := by
  refine Matrix.ext (fin3_all (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_)) <;>
    simp only [sweA, sweB, sweExactSymmBoundaryMat, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, vec3_0, vec3_1, vec3_2] <;>
    ring

/-- Parameter independence of the 2D shallow water boundary quadratic form for `0 < U₀`. -/
theorem swe_boundary_param_independent (α β n₁ n₂ : ℝ) {U : Fin 3 → ℝ} (hU₁ : 0 < U 0) :
    let u_n := n₁ * (U 1 / Real.sqrt (U 0)) + n₂ * (U 2 / Real.sqrt (U 0))
    U ⬝ᵥ ((n₁ • sweA α U + n₂ • sweB β U) *ᵥ U) =
      U ⬝ᵥ (Matrix.diagonal ![u_n, u_n / 2, u_n / 2] *ᵥ U) := by
  have hs_ne : Real.sqrt (U 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hU₁)
  simp only [dotProduct, Fin.sum_univ_three, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte, sweA, sweB, vec3_0, vec3_1,
    vec3_2]
  norm_num; field_simp [hs_ne]; rw [Real.sq_sqrt hU₁.le]; ring

/-- Rotated shallow water characteristic vector `W = (U₁², U₁² + U_n², U_n U_τ)`. -/
def sweW (U₁ U_n U_τ : ℝ) : Fin 3 → ℝ := ![U₁ ^ 2, U₁ ^ 2 + U_n ^ 2, U_n * U_τ]
/-- Rotated shallow water boundary weights `Λ = diag(-1/(2 U_n √U₁), 1/(2 U_n √U₁), 1/(2 U_n √U₁))`
along normal and tangential components. -/
def sweLambda (U₁ U_n : ℝ) : Fin 3 → ℝ :=
  ![-1 / (2 * U_n * Real.sqrt U₁), 1 / (2 * U_n * Real.sqrt U₁), 1 / (2 * U_n * Real.sqrt U₁)]

/-- Rotated boundary identity for 2D SWE (`0 < U₀`, `n₁² + n₂² = 1`, `U_n ≠ 0`). -/
theorem swe_rotated_boundary_identity (α β n₁ n₂ : ℝ) {U : Fin 3 → ℝ}
    (hU₁ : 0 < U 0) (hn : n₁ ^ 2 + n₂ ^ 2 = 1) (hUn : n₁ * U 1 + n₂ * U 2 ≠ 0) :
    let U_n := n₁ * U 1 + n₂ * U 2; let U_τ := -n₂ * U 1 + n₁ * U 2
    U ⬝ᵥ ((n₁ • sweA α U + n₂ • sweB β U) *ᵥ U) =
      sweW (U 0) U_n U_τ ⬝ᵥ (Matrix.diagonal (sweLambda (U 0) U_n) *ᵥ sweW (U 0) U_n U_τ) := by
  intro U_n U_τ
  rw [swe_boundary_param_independent α β n₁ n₂ hU₁]
  have hs_ne : Real.sqrt (U 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hU₁)
  have hden : 2 * U_n * Real.sqrt (U 0) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hUn) hs_ne
  have hL : U ⬝ᵥ (Matrix.diagonal ![n₁ * (U 1 / Real.sqrt (U 0)) + n₂ * (U 2 / Real.sqrt (U 0)),
      (n₁ * (U 1 / Real.sqrt (U 0)) + n₂ * (U 2 / Real.sqrt (U 0))) / 2,
      (n₁ * (U 1 / Real.sqrt (U 0)) + n₂ * (U 2 / Real.sqrt (U 0))) / 2] *ᵥ U) =
      (U_n / Real.sqrt (U 0)) * (U 0 ^ 2 + (U 1 ^ 2 + U 2 ^ 2) / 2) := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal, vec3_0, vec3_1, vec3_2]
    dsimp [U_n]; ring
  have hR : sweW (U 0) U_n U_τ ⬝ᵥ
      (Matrix.diagonal (sweLambda (U 0) U_n) *ᵥ sweW (U 0) U_n U_τ) =
      (2 * U 0 ^ 2 * U_n ^ 2 + U_n ^ 2 * (U_n ^ 2 + U_τ ^ 2)) / (2 * U_n * Real.sqrt (U 0)) := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal, sweW, sweLambda,
      vec3_0, vec3_1, vec3_2]; ring
  have hnorm : U_n ^ 2 + U_τ ^ 2 = U 1 ^ 2 + U 2 ^ 2 := by
    dsimp [U_n, U_τ]; linear_combination (U 1 ^ 2 + U 2 ^ 2) * hn
  rw [hL, hR, hnorm, eq_div_iff hden]; field_simp [hs_ne]

/-- Outgoing shallow water inflow variable `W⁺ = ![U₁²]`. -/
def sweInflowWPos (U₁ : ℝ) : Fin 1 → ℝ := ![U₁ ^ 2]
/-- Incoming shallow water inflow variables `W⁻ = ![U₁² + U_n², U_n U_τ]`. -/
def sweInflowWNeg (U₁ U_n U_τ : ℝ) : Fin 2 → ℝ := ![U₁ ^ 2 + U_n ^ 2, U_n * U_τ]
/-- Positive shallow water inflow eigenvalue `Λ⁺ = ![-1 / (2 U_n √U₁)]`. -/
def sweInflowLamPos (U₁ U_n : ℝ) : Fin 1 → ℝ := ![-1 / (2 * U_n * Real.sqrt U₁)]
/-- Negative shallow water inflow eigenvalues `Λ⁻ = ![1 / (2 U_n √U₁), 1 / (2 U_n √U₁)]`. -/
def sweInflowLamNeg (U₁ U_n : ℝ) : Fin 2 → ℝ :=
  ![1 / (2 * U_n * Real.sqrt U₁), 1 / (2 * U_n * Real.sqrt U₁)]
/-- Dirichlet inflow coupling matrix `R = ![1; 0]` for the 2D shallow water equations. -/
def sweDirichletR : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]

/-- Nonnegativity of `sweInflowLamPos` when `0 < U₁` and `U_n < 0`. -/
theorem sweInflowLamPos_nonneg {U₁ U_n : ℝ} (hU₁ : 0 < U₁) (hUn : U_n < 0) :
    ∀ i, 0 ≤ sweInflowLamPos U₁ U_n i := fun i ↦ by
  have hs : 0 < Real.sqrt U₁ := Real.sqrt_pos.mpr hU₁
  have hden : 2 * U_n * Real.sqrt U₁ < 0 := by nlinarith
  rw [Fin.eq_zero i, sweInflowLamPos, vec1_0, neg_div]
  exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one hden.le)

/-- Nonpositivity of `sweInflowLamNeg` when `0 < U₁` and `U_n < 0`. -/
theorem sweInflowLamNeg_nonpos {U₁ U_n : ℝ} (hU₁ : 0 < U₁) (hUn : U_n < 0) :
    ∀ j, sweInflowLamNeg U₁ U_n j ≤ 0 := fun j ↦ by
  have hs : 0 < Real.sqrt U₁ := Real.sqrt_pos.mpr hU₁
  have hden : 2 * U_n * Real.sqrt U₁ ≤ 0 := by nlinarith
  fin_cases j <;> exact div_nonpos_of_nonneg_of_nonpos zero_le_one hden

/-- Equivalence between the 3-component rotated shallow water form and the `(1, 2)` splitting. -/
theorem swe_inflow_split_eq (U₁ U_n U_τ : ℝ) :
    sweInflowWPos U₁ ⬝ᵥ (Matrix.diagonal (sweInflowLamPos U₁ U_n) *ᵥ sweInflowWPos U₁) +
        sweInflowWNeg U₁ U_n U_τ ⬝ᵥ
          (Matrix.diagonal (sweInflowLamNeg U₁ U_n) *ᵥ sweInflowWNeg U₁ U_n U_τ) =
      sweW U₁ U_n U_τ ⬝ᵥ (Matrix.diagonal (sweLambda U₁ U_n) *ᵥ sweW U₁ U_n U_τ) := by
  simp only [dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.mulVec_diagonal, sweInflowWPos, sweInflowWNeg, sweInflowLamPos, sweInflowLamNeg,
    sweW, sweLambda, vec1_0, vec2_0, vec2_1, vec3_0, vec3_1, vec3_2]
  ring

/-- `1 - sweDirichletRᵀ * sweDirichletR = 0`, giving `WeakRCondition` and `¬ StrongRCondition`. -/
theorem sweDirichletR_gram_and_conditions :
    (1 - sweDirichletRᵀ * sweDirichletR = 0) ∧
      WeakRCondition sweDirichletR ∧ ¬ StrongRCondition sweDirichletR := by
  have hgram : 1 - sweDirichletRᵀ * sweDirichletR = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [sweDirichletR, Matrix.mul_apply]
  refine ⟨hgram, by rw [weakRCondition_iff, hgram]; exact Matrix.PosSemidef.zero, fun h ↦ ?_⟩
  rw [strongRCondition_iff, hgram,
    show (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ 0) by ext i j; simp,
    Matrix.posDef_diagonal_iff] at h
  exact lt_irrefl (0 : ℝ) (h 0)

/-- Dirichlet-like shallow water inflow: `WeakRCondition sweDirichletR`, `1 - Rᵀ R = 0`, elimination
of `U₁²`, and strong homogeneous nonnegativity via `genBC_strong_homogeneous`. -/
theorem swe_inflow_dirichlet (U₁ U_n U_τ : ℝ) (hU₁ : 0 < U₁) (hUn : U_n < 0) :
    WeakRCondition sweDirichletR ∧
      (1 - sweDirichletRᵀ * sweDirichletR = 0) ∧
      (sqrtDiagMat (-sweInflowLamNeg U₁ U_n) *ᵥ sweInflowWNeg U₁ U_n U_τ -
          sweDirichletR *ᵥ (sqrtDiagMat (sweInflowLamPos U₁ U_n) *ᵥ sweInflowWPos U₁) =
        ![U_n ^ 2 / Real.sqrt (2 * |U_n| * Real.sqrt U₁),
          U_n * U_τ / Real.sqrt (2 * |U_n| * Real.sqrt U₁)]) ∧
      (∀ (wPos : Fin 1 → ℝ) (wNeg : Fin 2 → ℝ),
        sqrtDiagMat (-sweInflowLamNeg U₁ U_n) *ᵥ wNeg =
          sweDirichletR *ᵥ (sqrtDiagMat (sweInflowLamPos U₁ U_n) *ᵥ wPos) →
        0 ≤ wPos ⬝ᵥ (Matrix.diagonal (sweInflowLamPos U₁ U_n) *ᵥ wPos) +
          wNeg ⬝ᵥ (Matrix.diagonal (sweInflowLamNeg U₁ U_n) *ᵥ wNeg)) := by
  have habs : |U_n| = -U_n := abs_of_neg hUn
  have hsqrt : Real.sqrt (-(1 / (2 * U_n * Real.sqrt U₁))) =
      1 / Real.sqrt (2 * |U_n| * Real.sqrt U₁) := by
    rw [show -(1 / (2 * U_n * Real.sqrt U₁)) = 1 / (2 * |U_n| * Real.sqrt U₁) by
      rw [habs]; ring, Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine ⟨sweDirichletR_gram_and_conditions.2.1, sweDirichletR_gram_and_conditions.1, ?_,
    fun wPos wNeg hbc ↦ genBC_strong_homogeneous (sweInflowLamPos_nonneg hU₁ hUn)
      (sweInflowLamNeg_nonpos hU₁ hUn) sweDirichletR_gram_and_conditions.2.1 wPos wNeg hbc⟩
  refine funext (fin2_all ?_ ?_) <;>
    rw [Pi.sub_apply, sqrtDiagMat_def, sqrtDiagMat_def, Matrix.mulVec_diagonal]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.diagonal_apply, ↓reduceIte,
      Pi.neg_apply, sweInflowLamNeg, sweInflowWNeg, sweDirichletR, sweInflowLamPos, sweInflowWPos,
      Matrix.of_apply, vec1_0, vec2_0]
    rw [show -1 / (2 * U_n * Real.sqrt U₁) = -(1 / (2 * U_n * Real.sqrt U₁)) by ring, hsqrt]; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.neg_apply, sweInflowLamNeg,
      sweInflowWNeg, sweDirichletR, sweInflowLamPos, sweInflowWPos, Matrix.of_apply, vec1_0, vec2_1]
    rw [hsqrt]; ring

/-- Weak homogeneous Dirichlet-like shallow water inflow bound via `genBC_weak_homogeneous`. -/
theorem swe_inflow_dirichlet_weak (α β n₁ n₂ : ℝ) {U : Fin 3 → ℝ}
    (hU₁ : 0 < U 0) (hn : n₁ ^ 2 + n₂ ^ 2 = 1) (hUn : n₁ * U 1 + n₂ * U 2 < 0) :
    let U_n := n₁ * U 1 + n₂ * U 2; let U_τ := -n₂ * U 1 + n₁ * U 2
    0 ≤ U ⬝ᵥ ((n₁ • sweA α U + n₂ • sweB β U) *ᵥ U) +
      2 * (sweInflowWNeg (U 0) U_n U_τ ⬝ᵥ (sqrtDiagMat (-sweInflowLamNeg (U 0) U_n) *ᵥ
        (sqrtDiagMat (-sweInflowLamNeg (U 0) U_n) *ᵥ sweInflowWNeg (U 0) U_n U_τ -
          sweDirichletR *ᵥ (sqrtDiagMat (sweInflowLamPos (U 0) U_n) *ᵥ
            sweInflowWPos (U 0))))) := by
  intro U_n U_τ
  rw [swe_rotated_boundary_identity α β n₁ n₂ hU₁ hn (ne_of_lt hUn), ← swe_inflow_split_eq]
  exact genBC_weak_homogeneous (sweInflowLamPos_nonneg hU₁ hUn)
    (sweInflowLamNeg_nonpos hU₁ hUn) sweDirichletR_gram_and_conditions.2.1 _ _

/-- Strong inhomogeneous characteristic SWE inflow bound via `genBC_strong_inhomogeneous`. -/
theorem swe_inflow_characteristic {p : ℕ} (α β n₁ n₂ : ℝ) {U : Fin 3 → ℝ}
    (hU₁ : 0 < U 0) (hn : n₁ ^ 2 + n₂ ^ 2 = 1) (hUn : n₁ * U 1 + n₂ * U 2 < 0)
    {S : Matrix (Fin 2) (Fin p) ℝ} (hS : (1 - Sᵀ * S).PosSemidef) (g : Fin p → ℝ)
    (hbc : sqrtDiagMat (-sweInflowLamNeg (U 0) (n₁ * U 1 + n₂ * U 2)) *ᵥ
        sweInflowWNeg (U 0) (n₁ * U 1 + n₂ * U 2) (-n₂ * U 1 + n₁ * U 2) = S *ᵥ g) :
    StrongRCondition (0 : Matrix (Fin 2) (Fin 1) ℝ) ∧
      SCondition (0 : Matrix (Fin 2) (Fin 1) ℝ) S ∧
      -(g ⬝ᵥ g) ≤ U ⬝ᵥ ((n₁ • sweA α U + n₂ • sweB β U) *ᵥ U) := by
  let U_n := n₁ * U 1 + n₂ * U 2; let U_τ := -n₂ * U 1 + n₁ * U 2
  refine ⟨zero_strongRCondition, (zero_sCondition_iff S).mpr hS, ?_⟩
  rw [swe_rotated_boundary_identity α β n₁ n₂ hU₁ hn (ne_of_lt hUn), ← swe_inflow_split_eq]
  exact genBC_strong_inhomogeneous (sweInflowLamPos_nonneg hU₁ hUn)
    (sweInflowLamNeg_nonpos hU₁ hUn) zero_strongRCondition ((zero_sCondition_iff S).mpr hS)
    (sweInflowWPos (U 0)) (sweInflowWNeg (U 0) U_n U_τ) g
    (by simpa only [U_n, U_τ, Matrix.zero_mulVec, zero_add] using hbc)

/-- Weak inhomogeneous characteristic SWE inflow bound via `genBC_weak_inhomogeneous`. -/
theorem swe_inflow_characteristic_weak {p : ℕ} (α β n₁ n₂ : ℝ) {U : Fin 3 → ℝ}
    (hU₁ : 0 < U 0) (hn : n₁ ^ 2 + n₂ ^ 2 = 1) (hUn : n₁ * U 1 + n₂ * U 2 < 0)
    {S : Matrix (Fin 2) (Fin p) ℝ} (hS : (1 - Sᵀ * S).PosSemidef) (g : Fin p → ℝ) :
    let U_n := n₁ * U 1 + n₂ * U 2; let U_τ := -n₂ * U 1 + n₁ * U 2
    (-(g ⬝ᵥ g)) ≤ U ⬝ᵥ ((n₁ • sweA α U + n₂ • sweB β U) *ᵥ U) +
      weakBCPenalty (sweInflowLamPos (U 0) U_n) (sweInflowLamNeg (U 0) U_n)
        (0 : Matrix (Fin 2) (Fin 1) ℝ) S (sweInflowWPos (U 0)) (sweInflowWNeg (U 0) U_n U_τ) g := by
  intro U_n U_τ
  rw [swe_rotated_boundary_identity α β n₁ n₂ hU₁ hn (ne_of_lt hUn), ← swe_inflow_split_eq,
    weakBCPenalty_def]
  exact genBC_weak_inhomogeneous (sweInflowLamPos_nonneg hU₁ hUn)
    (sweInflowLamNeg_nonpos hU₁ hUn) zero_strongRCondition ((zero_sCondition_iff S).mpr hS)
    (sweInflowWPos (U 0)) (sweInflowWNeg (U 0) U_n U_τ) g

/-- Unconstrained outflow positivity for the 2D shallow water equations (`0 ≤ u_n`, `0 < U₀`). -/
theorem swe_outflow_unconstrained (α β n₁ n₂ : ℝ) {U : Fin 3 → ℝ} (hU₁ : 0 < U 0)
    (hun : 0 ≤ n₁ * (U 1 / Real.sqrt (U 0)) + n₂ * (U 2 / Real.sqrt (U 0))) :
    0 ≤ U ⬝ᵥ ((n₁ • sweA α U + n₂ • sweB β U) *ᵥ U) := by
  rw [swe_boundary_param_independent α β n₁ n₂ hU₁]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal, vec3_0, vec3_1, vec3_2]
  nlinarith [sq_nonneg (U 0), sq_nonneg (U 1), sq_nonneg (U 2)]

end ShallowWater2D

/-! ### 2. The 2D Compressible Euler Equations -/

section CompressibleEuler2D

/-- Skew-symmetric 2D compressible Euler variable vector `Φ = (√ρ, √ρ u, √ρ v, √p)`. -/
@[expose] def ceePhi (ρ u v p : ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt ρ, Real.sqrt ρ * u, Real.sqrt ρ * v, Real.sqrt p]

/-- Energy norm weight matrix `P = diag(1, (γ - 1)/2, (γ - 1)/2, 1)` for 2D Euler. -/
def ceeP (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, (γ - 1) / 2, (γ - 1) / 2, 1]

/-- Symmetry and positive definiteness of `ceeP γ` for ideal-gas adiabatic index `1 < γ`. -/
theorem ceeP_isSymm_and_posDef {γ : ℝ} (hγ : 1 < γ) : (ceeP γ).IsSymm ∧ (ceeP γ).PosDef := by
  refine ⟨Matrix.isSymm_diagonal _, ?_⟩
  rw [ceeP, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i <;> dsimp <;> linarith

/-- Sound speed and energy-norm identities linking `Q = primToCons γ ![ρ, u, v, 0, p]` with
`Φ = ceePhi ρ u v p`. -/
theorem cee_soundSpeed_eq {γ ρ u v p : ℝ}
    (hQ : IsPhysical γ (primToCons γ ![ρ, u, v, 0, p])) :
    let Q := primToCons γ ![ρ, u, v, 0, p]; let Φ := ceePhi ρ u v p
    1 < γ ∧ 0 < ρ ∧ 0 < p ∧ 0 < Φ 0 ∧ 0 < Φ 3 ∧ 0 < soundSpeed γ Q ∧
      (soundSpeed γ Q) ^ 2 = γ * p / ρ ∧ (soundSpeed γ Q) ^ 2 = γ * (Φ 3 / Φ 0) ^ 2 ∧
      Φ ⬝ᵥ (ceeP γ *ᵥ Φ) = density Q + (γ - 1) * totalEnergy Q := by
  obtain ⟨hγ, hρ, hp⟩ := isPhysical_primToCons_iff.mp hQ
  dsimp at hρ hp
  have hp_eq : pressure γ (primToCons γ ![ρ, u, v, 0, p]) = p :=
    pressure_primToCons hγ.ne' hρ.ne'
  have hc_eq : (soundSpeed γ (primToCons γ ![ρ, u, v, 0, p])) ^ 2 = γ * p / ρ := by
    simpa [hp_eq] using soundSpeed_sq hQ
  have hφ_eq : γ * p / ρ = γ * (Real.sqrt p / Real.sqrt ρ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hρ.le]; ring
  have hE : ceePhi ρ u v p ⬝ᵥ (ceeP γ *ᵥ ceePhi ρ u v p) =
      density (primToCons γ ![ρ, u, v, 0, p]) +
        (γ - 1) * totalEnergy (primToCons γ ![ρ, u, v, 0, p]) := by
    have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
    simp only [ceePhi, ceeP, dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal,
      vec4_0, vec4_1, vec4_2, vec4_3, density_def, totalEnergy_def, primToCons_zero,
      primToCons_four]
    dsimp; field_simp [hγ1]; rw [Real.sq_sqrt hρ.le, Real.sq_sqrt hp.le]; ring
  exact ⟨hγ, hρ, hp, Real.sqrt_pos.mpr hρ, Real.sqrt_pos.mpr hp, soundSpeed_pos hQ, hc_eq,
    hc_eq.trans hφ_eq, hE⟩

/-- First directional matrix `A(γ, Φ)` of the 2D skew-symmetric compressible Euler system. -/
@[expose] def ceeA (γ : ℝ) (Φ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let u := Φ 1 / Φ 0
  (1 / 2 : ℝ) • Matrix.of
    ![![u, 0, 0, 0], ![0, ((γ - 1) / 2) * u, 0, 0],
      ![0, 0, ((γ - 1) / 2) * u, 0], ![0, 2 * (γ - 1) * (Φ 3 / Φ 0), 0, (2 - γ) * u]]

/-- Second directional matrix `B(γ, Φ)` of the 2D skew-symmetric compressible Euler system. -/
@[expose] def ceeB (γ : ℝ) (Φ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let v := Φ 2 / Φ 0
  (1 / 2 : ℝ) • Matrix.of
    ![![v, 0, 0, 0], ![0, ((γ - 1) / 2) * v, 0, 0],
      ![0, 0, ((γ - 1) / 2) * v, 0], ![0, 0, 2 * (γ - 1) * (Φ 3 / Φ 0), (2 - γ) * v]]

/-- Skew-symmetry of the 2D compressible Euler system `(A, B)` with zero-order matrix `0`. -/
theorem cee_isSkewSymmetricSystem (γ : ℝ) :
    IsSkewSymmetricSystem ![ceeA γ, ceeB γ]
      ![fun v ↦ (ceeA γ v)ᵀ, fun v ↦ (ceeB γ v)ᵀ] (fun _ ↦ 0) := by
  rw [isSkewSymmetricSystem_iff]
  exact ⟨fun i v ↦ by fin_cases i <;> rfl, fun _ ↦ by simp⟩

/-- Symmetric rotated compressible Euler boundary matrix. -/
@[expose] def ceeRotatedBoundaryMat (γ φ₁ φ₄ u_n : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![u_n, 0, 0, 0], ![0, ((γ - 1) / 2) * u_n, 0, (γ - 1) * (φ₄ / φ₁)],
      ![0, 0, ((γ - 1) / 2) * u_n, 0], ![0, (γ - 1) * (φ₄ / φ₁), 0, (2 - γ) * u_n]]

/-- Rotated boundary identity: `2 Φᵀ (n₁ A + n₂ B) Φ = Φ_rᵀ ceeRotatedBoundaryMat Φ_r`. -/
theorem cee_boundary_double_eq_rotated (γ n₁ n₂ : ℝ) (Φ : Fin 4 → ℝ) (hn : n₁ ^ 2 + n₂ ^ 2 = 1) :
    let u_n := n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0)
    let Φ_r : Fin 4 → ℝ := ![Φ 0, n₁ * Φ 1 + n₂ * Φ 2, -n₂ * Φ 1 + n₁ * Φ 2, Φ 3]
    2 * (Φ ⬝ᵥ ((n₁ • ceeA γ Φ + n₂ • ceeB γ Φ) *ᵥ Φ)) =
      Φ_r ⬝ᵥ (ceeRotatedBoundaryMat γ (Φ 0) (Φ 3) u_n *ᵥ Φ_r) := by
  simp only [dotProduct, Fin.sum_univ_four, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, ceeA, ceeB, ceeRotatedBoundaryMat, vec4_0, vec4_1, vec4_2, vec4_3]
  linear_combination ((γ - 1) / 2 * (n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0))) *
    (Φ 1 ^ 2 + Φ 2 ^ 2) * hn.symm

/-- Contraction of the rotated Euler boundary quadratic form (`φ₁ ≠ 0`, `φ₂ = φ₁ u_n`). -/
theorem cee_rotated_eq_contracted (γ φ₁ φ₂ φ₃ φ₄ u_n : ℝ)
    (hφ₁ : φ₁ ≠ 0) (hφ₂ : φ₂ = φ₁ * u_n) :
    let Φ_r : Fin 4 → ℝ := ![φ₁, φ₂, φ₃, φ₄]
    Φ_r ⬝ᵥ (ceeRotatedBoundaryMat γ φ₁ φ₄ u_n *ᵥ Φ_r) =
      u_n * (φ₁ ^ 2 + ((γ - 1) / 2) * (φ₂ ^ 2 + φ₃ ^ 2) + γ * φ₄ ^ 2) := by
  simp only [dotProduct, Fin.sum_univ_four, Matrix.mulVec, Matrix.of_apply,
    ceeRotatedBoundaryMat, vec4_0, vec4_1, vec4_2, vec4_3]
  subst hφ₂; field_simp [hφ₁]; ring

/-- Combined contraction of the doubled 2D Euler boundary form (`Φ₀ ≠ 0`, `n₁² + n₂² = 1`). -/
theorem cee_boundary_double_eq_contracted (γ n₁ n₂ : ℝ) {Φ : Fin 4 → ℝ}
    (hΦ₀ : Φ 0 ≠ 0) (hn : n₁ ^ 2 + n₂ ^ 2 = 1) :
    let u_n := n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0)
    2 * (Φ ⬝ᵥ ((n₁ • ceeA γ Φ + n₂ • ceeB γ Φ) *ᵥ Φ)) =
      u_n * (Φ 0 ^ 2 + ((γ - 1) / 2) * (Φ 1 ^ 2 + Φ 2 ^ 2) + γ * Φ 3 ^ 2) := by
  intro u_n
  rw [cee_boundary_double_eq_rotated γ n₁ n₂ Φ hn]
  have hrot := cee_rotated_eq_contracted γ (Φ 0) (n₁ * Φ 1 + n₂ * Φ 2) (-n₂ * Φ 1 + n₁ * Φ 2)
    (Φ 3) u_n hΦ₀ (by dsimp [u_n]; field_simp [hΦ₀])
  rw [hrot]; linear_combination ((γ - 1) / 2 * u_n) * (Φ 1 ^ 2 + Φ 2 ^ 2) * hn

/-- Unconstrained 2D Euler outflow positivity (`1 < γ`, `Φ₀ ≠ 0`, `n₁² + n₂² = 1`, `0 ≤ u_n`). -/
theorem cee_outflow_unconstrained (γ n₁ n₂ : ℝ) {Φ : Fin 4 → ℝ}
    (hγ : 1 < γ) (hΦ₀ : Φ 0 ≠ 0) (hn : n₁ ^ 2 + n₂ ^ 2 = 1)
    (hun : 0 ≤ n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0)) :
    0 ≤ Φ ⬝ᵥ ((n₁ • ceeA γ Φ + n₂ • ceeB γ Φ) *ᵥ Φ) := by
  have h2 := cee_boundary_double_eq_contracted γ n₁ n₂ hΦ₀ hn
  have hpos : 0 ≤ 2 * (Φ ⬝ᵥ ((n₁ • ceeA γ Φ + n₂ • ceeB γ Φ) *ᵥ Φ)) := by rw [h2]; positivity
  linarith

/-- Normal Mach-number sign factor `Ψ(γ, M_n) = 1 - 2(γ - 1) / (γ(2 - γ) M_n²)`. -/
@[expose] def ceeMachPsi (γ Mn : ℝ) : ℝ := 1 - 2 * (γ - 1) / (γ * (2 - γ) * Mn ^ 2)

/-- Sign-switch characterization for `ceeMachPsi γ Mn` when `1 < γ < 2` and `Mn ≠ 0`. -/
theorem ceeMachPsi_zero_iff {γ Mn : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hMn : Mn ≠ 0) :
    ceeMachPsi γ Mn = 0 ↔ Mn ^ 2 = 2 * (γ - 1) / (γ * (2 - γ)) := by
  have hden1 : γ * (2 - γ) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have hden2 : γ * (2 - γ) * Mn ^ 2 ≠ 0 := mul_ne_zero hden1 (pow_ne_zero 2 hMn)
  rw [ceeMachPsi, sub_eq_zero]
  constructor <;> intro h
  · field_simp [hden1, hMn] at h ⊢; linarith
  · field_simp [hden2]; rw [h]; field_simp [hden1]

/-- Critical Mach thresholds at `γ = √2` (`|Mn| = 1`) and `γ = 7 / 5` (`0.97 < √(20/21)`). -/
theorem ceeMachPsi_critical_values {Mn : ℝ} (hMn : Mn ≠ 0) :
    (ceeMachPsi (Real.sqrt 2) Mn = 0 ↔ |Mn| = 1) ∧
      2 * ((7 / 5 : ℝ) - 1) / ((7 / 5 : ℝ) * (2 - 7 / 5)) = 20 / 21 ∧
      (0.97 : ℝ) < Real.sqrt (20 / 21) := by
  have h1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hfrac : 2 * (Real.sqrt 2 - 1) / (Real.sqrt 2 * (2 - Real.sqrt 2)) = 1 := by
    have hden : Real.sqrt 2 * (2 - Real.sqrt 2) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    field_simp [hden]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨?_, by norm_num, by rw [Real.lt_sqrt (by norm_num)]; norm_num⟩
  rw [ceeMachPsi_zero_iff h1 h2 hMn, hfrac, ← sq_abs, sq_eq_one_iff]
  exact ⟨fun h ↦ h.resolve_right (by linarith [abs_nonneg Mn]), Or.inl⟩

/-- Characteristic-like rotated compressible Euler vector `W = (φ₁, φ₂ + 2φ₄²/φ₂, φ₃, φ₄)`. -/
def ceeW (φ₁ φ₂ φ₃ φ₄ : ℝ) : Fin 4 → ℝ := ![φ₁, φ₂ + 2 * φ₄ ^ 2 / φ₂, φ₃, φ₄]

/-- Diagonal Euler weights `Λ = diag(u_n, ((γ - 1)/2) u_n, ((γ - 1)/2) u_n, (2 - γ) u_n Ψ)`. -/
def ceeLambda (γ u_n Mn : ℝ) : Fin 4 → ℝ :=
  ![u_n, ((γ - 1) / 2) * u_n, ((γ - 1) / 2) * u_n, (2 - γ) * u_n * ceeMachPsi γ Mn]

/-- Diagonal characteristic boundary identity (`1 < γ`, `γ ≠ 2`, `0 < φ₁`, `0 < φ₄`, `u_n ≠ 0`). -/
theorem cee_characteristic_diagonal_identity {γ φ₁ φ₂ φ₃ φ₄ u_n : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ ≠ 2) (hφ₁ : 0 < φ₁) (hφ₄ : 0 < φ₄) (hu : u_n ≠ 0)
    (hφ₂ : φ₂ = φ₁ * u_n) :
    let c := Real.sqrt (γ * φ₄ ^ 2 / φ₁ ^ 2); let Mn := u_n / c
    ceeW φ₁ φ₂ φ₃ φ₄ ⬝ᵥ (Matrix.diagonal (ceeLambda γ u_n Mn) *ᵥ ceeW φ₁ φ₂ φ₃ φ₄) =
      u_n * (φ₁ ^ 2 + ((γ - 1) / 2) * (φ₂ ^ 2 + φ₃ ^ 2) + γ * φ₄ ^ 2) := by
  have hc_pos : 0 < γ * φ₄ ^ 2 / φ₁ ^ 2 := by positivity
  have hc_sq : Real.sqrt (γ * φ₄ ^ 2 / φ₁ ^ 2) ^ 2 = γ * φ₄ ^ 2 / φ₁ ^ 2 := Real.sq_sqrt hc_pos.le
  have hc_ne : Real.sqrt (γ * φ₄ ^ 2 / φ₁ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc_pos)
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.symm
  have hγ_ne : γ ≠ 0 := by linarith
  have hφ₁_ne : φ₁ ≠ 0 := ne_of_gt hφ₁
  simp only [dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal, ceeW, ceeLambda, ceeMachPsi,
    vec4_0, vec4_1, vec4_2, vec4_3]
  subst hφ₂; field_simp [hφ₁_ne, hu, hc_ne, h2γ, hγ_ne]
  rw [show √(φ₄ ^ 2 * γ / φ₁ ^ 2) = √(γ * φ₄ ^ 2 / φ₁ ^ 2) by ring_nf, hc_sq]
  field_simp [hφ₁_ne, hu, hγ_ne]; ring

/-- Outgoing subcritical compressible Euler inflow variable `W⁺ = ![φ₄]`. -/
@[expose] def ceeInflowWPos (φ₄ : ℝ) : Fin 1 → ℝ := ![φ₄]
/-- Incoming subcritical compressible Euler inflow variables `W⁻ = ![φ₁, φ₂ + 2φ₄²/φ₂, φ₃]`. -/
@[expose] def ceeInflowWNeg (φ₁ φ₂ φ₃ φ₄ : ℝ) : Fin 3 → ℝ := ![φ₁, φ₂ + 2 * φ₄ ^ 2 / φ₂, φ₃]
/-- Positive subcritical compressible Euler inflow eigenvalue `Λ⁺ = ![(2 - γ) u_n Ψ(γ, M_n)]`. -/
@[expose] def ceeInflowLamPos (γ u_n Mn : ℝ) : Fin 1 → ℝ := ![(2 - γ) * u_n * ceeMachPsi γ Mn]
/-- Negative subcritical Euler inflow eigenvalues `Λ⁻ = ![u_n, ((γ-1)/2) u_n, ((γ-1)/2) u_n]`. -/
@[expose] def ceeInflowLamNeg (γ u_n : ℝ) : Fin 3 → ℝ :=
  ![u_n, ((γ - 1) / 2) * u_n, ((γ - 1) / 2) * u_n]

/-- Nonnegativity of `ceeInflowLamPos` at subcritical inflow (`γ < 2`, `u_n < 0`, `Ψ < 0`). -/
theorem ceeInflowLamPos_nonneg {γ u_n Mn : ℝ} (hγ2 : γ < 2) (hu : u_n < 0)
    (hPsi : ceeMachPsi γ Mn < 0) : ∀ i, 0 ≤ ceeInflowLamPos γ u_n Mn i := fun i ↦ by
  rw [Fin.eq_zero i, ceeInflowLamPos, vec1_0, mul_assoc]
  exact mul_nonneg (by linarith) (mul_nonneg_of_nonpos_of_nonpos hu.le hPsi.le)

/-- Nonpositivity of `ceeInflowLamNeg` at inflow (`1 < γ`, `u_n < 0`). -/
theorem ceeInflowLamNeg_nonpos {γ u_n : ℝ} (hγ1 : 1 < γ) (hu : u_n < 0) :
    ∀ j, ceeInflowLamNeg γ u_n j ≤ 0 := fun j ↦ by
  have h1 : 0 ≤ (γ - 1) / 2 := by linarith
  fin_cases j
  · exact hu.le
  · exact mul_nonpos_of_nonneg_of_nonpos h1 hu.le
  · exact mul_nonpos_of_nonneg_of_nonpos h1 hu.le

/-- Equivalence between the 4-component Euler quadratic form and the `(1, 3)` inflow splitting. -/
theorem cee_inflow_split_eq (γ φ₁ φ₂ φ₃ φ₄ u_n Mn : ℝ) :
    ceeInflowWPos φ₄ ⬝ᵥ (Matrix.diagonal (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos φ₄) +
        ceeInflowWNeg φ₁ φ₂ φ₃ φ₄ ⬝ᵥ
          (Matrix.diagonal (ceeInflowLamNeg γ u_n) *ᵥ ceeInflowWNeg φ₁ φ₂ φ₃ φ₄) =
      ceeW φ₁ φ₂ φ₃ φ₄ ⬝ᵥ (Matrix.diagonal (ceeLambda γ u_n Mn) *ᵥ ceeW φ₁ φ₂ φ₃ φ₄) := by
  simp only [dotProduct, Fin.sum_univ_one, Fin.sum_univ_three, Fin.sum_univ_four,
    Matrix.mulVec_diagonal, ceeInflowWPos, ceeInflowWNeg, ceeInflowLamPos, ceeInflowLamNeg,
    ceeW, ceeLambda, vec1_0, vec3_0, vec3_1, vec3_2, vec4_0, vec4_1, vec4_2, vec4_3]
  ring

private lemma cee_boundary_double_eq_inflow_split {γ n₁ n₂ : ℝ} {Φ : Fin 4 → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ ≠ 2) (hΦ₀ : 0 < Φ 0) (hΦ₃ : 0 < Φ 3) (hn : n₁ ^ 2 + n₂ ^ 2 = 1)
    (hu : n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0) ≠ 0) :
    let u_n := n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0)
    let φ₂ := n₁ * Φ 1 + n₂ * Φ 2; let φ₃ := -n₂ * Φ 1 + n₁ * Φ 2
    let Mn := u_n / Real.sqrt (γ * Φ 3 ^ 2 / Φ 0 ^ 2)
    2 * (Φ ⬝ᵥ ((n₁ • ceeA γ Φ + n₂ • ceeB γ Φ) *ᵥ Φ)) =
      ceeInflowWPos (Φ 3) ⬝ᵥ
          (Matrix.diagonal (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos (Φ 3)) +
        ceeInflowWNeg (Φ 0) φ₂ φ₃ (Φ 3) ⬝ᵥ
          (Matrix.diagonal (ceeInflowLamNeg γ u_n) *ᵥ ceeInflowWNeg (Φ 0) φ₂ φ₃ (Φ 3)) := by
  intro u_n φ₂ φ₃ Mn
  have hφ₂ : φ₂ = Φ 0 * u_n := by dsimp [φ₂, u_n]; field_simp [hΦ₀.ne']
  rw [cee_boundary_double_eq_contracted γ n₁ n₂ hΦ₀.ne' hn, cee_inflow_split_eq,
    cee_characteristic_diagonal_identity hγ1 hγ2 hΦ₀ hΦ₃ hu hφ₂]
  have hsq : φ₂ ^ 2 + φ₃ ^ 2 = Φ 1 ^ 2 + Φ 2 ^ 2 := by
    dsimp [φ₂, φ₃]; linear_combination (Φ 1 ^ 2 + Φ 2 ^ 2) * hn
  rw [hsq]

/-- Repaired Dirichlet inflow coupling coefficient `R₂ = (φ₄ / φ₂) √(2(γ - 1) / ((2 - γ) |Ψ|))`. -/
@[expose] def ceeDirichletR2 (γ φ₂ φ₄ Mn : ℝ) : ℝ :=
  (φ₄ / φ₂) * Real.sqrt (2 * (γ - 1) / ((2 - γ) * |ceeMachPsi γ Mn|))
/-- Repaired `3 × 1` Dirichlet inflow coupling matrix `R = ![0; R₂; 0]` for 2D Euler. -/
@[expose] def ceeDirichletR (γ φ₂ φ₄ Mn : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![0], ![ceeDirichletR2 γ φ₂ φ₄ Mn], ![0]]

/-- Subcritical Dirichlet inflow cancellation and failure of `WeakRCondition`: `R₂` eliminates
`φ₄²` in component 2 while `(1 - Rᵀ R)₀₀ = -1 / |Ψ| < 0`. -/
theorem cee_inflow_dirichlet_repaired {γ φ₁ φ₂ φ₃ φ₄ u_n : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 2) (hφ₁ : 0 < φ₁) (hφ₄ : 0 < φ₄)
    (hu : u_n < 0) (hφ₂ : φ₂ = φ₁ * u_n)
    (hPsi : ceeMachPsi γ (u_n / Real.sqrt (γ * φ₄ ^ 2 / φ₁ ^ 2)) < 0) :
    let c := Real.sqrt (γ * φ₄ ^ 2 / φ₁ ^ 2); let Mn := u_n / c
    let R := ceeDirichletR γ φ₂ φ₄ Mn
    (sqrtDiagMat (-ceeInflowLamNeg γ u_n) *ᵥ ceeInflowWNeg φ₁ φ₂ φ₃ φ₄ -
        R *ᵥ (sqrtDiagMat (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos φ₄) =
      ![Real.sqrt |u_n| * φ₁, Real.sqrt (((γ - 1) / 2) * |u_n|) * φ₂,
        Real.sqrt (((γ - 1) / 2) * |u_n|) * φ₃]) ∧
      ((1 - Rᵀ * R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 / |ceeMachPsi γ Mn|) ∧
      ((1 - Rᵀ * R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 < 0) ∧ ¬ WeakRCondition R := by
  intro c Mn R
  have hc_pos : 0 < γ * φ₄ ^ 2 / φ₁ ^ 2 := by positivity
  have hc_sq : c ^ 2 = γ * φ₄ ^ 2 / φ₁ ^ 2 := Real.sq_sqrt hc_pos.le
  have hMn_ne : Mn ≠ 0 := div_ne_zero hu.ne (Real.sqrt_pos.mpr hc_pos).ne'
  have hφ₂_neg : φ₂ < 0 := hφ₂ ▸ mul_neg_of_pos_of_neg hφ₁ hu
  have hu_abs : |u_n| = -u_n := abs_of_neg hu
  have hPsi_abs : |ceeMachPsi γ Mn| = -ceeMachPsi γ Mn := abs_of_neg hPsi
  have hPsi_pos : 0 < |ceeMachPsi γ Mn| := abs_pos.mpr hPsi.ne
  have h2γ : 0 < 2 - γ := by linarith
  have hγ_ne : γ ≠ 0 := by linarith
  have hcancel : Real.sqrt (2 * (γ - 1) / ((2 - γ) * |ceeMachPsi γ Mn|)) *
      Real.sqrt ((2 - γ) * u_n * ceeMachPsi γ Mn) =
      2 * Real.sqrt (((γ - 1) / 2) * |u_n|) := by
    have hden : (2 - γ) * (-ceeMachPsi γ Mn) ≠ 0 := mul_ne_zero h2γ.ne' (neg_ne_zero.mpr hPsi.ne)
    have hprod_eq : (2 * (γ - 1) / ((2 - γ) * |ceeMachPsi γ Mn|)) *
        ((2 - γ) * u_n * ceeMachPsi γ Mn) = 4 * (((γ - 1) / 2) * |u_n|) := by
      rw [hPsi_abs, hu_abs, div_mul_eq_mul_div, div_eq_iff hden]; ring
    have h4 : Real.sqrt 4 = (2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Real.sqrt_mul (by positivity), hprod_eq, Real.sqrt_mul (by norm_num), h4]
  have heq_vec : sqrtDiagMat (-ceeInflowLamNeg γ u_n) *ᵥ ceeInflowWNeg φ₁ φ₂ φ₃ φ₄ -
      R *ᵥ (sqrtDiagMat (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos φ₄) =
      ![Real.sqrt |u_n| * φ₁, Real.sqrt (((γ - 1) / 2) * |u_n|) * φ₂,
        Real.sqrt (((γ - 1) / 2) * |u_n|) * φ₃] := by
    refine funext (fin3_all ?_ ?_ ?_) <;>
      rw [Pi.sub_apply, sqrtDiagMat_def, sqrtDiagMat_def, Matrix.mulVec_diagonal]
    · simp [R, ceeDirichletR, ceeInflowLamNeg, ceeInflowWNeg, Matrix.mulVec, dotProduct, hu_abs]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.neg_apply, R, ceeDirichletR,
        ceeDirichletR2, ceeInflowLamNeg, ceeInflowWNeg, ceeInflowLamPos, ceeInflowWPos,
        Matrix.of_apply, vec1_0, vec3_1]
      rw [show -(((γ - 1) / 2) * u_n) = ((γ - 1) / 2) * |u_n| by rw [hu_abs]; ring]
      calc Real.sqrt (((γ - 1) / 2) * |u_n|) * (φ₂ + 2 * φ₄ ^ 2 / φ₂) -
            (φ₄ / φ₂ * Real.sqrt (2 * (γ - 1) / ((2 - γ) * |ceeMachPsi γ Mn|))) *
              (Real.sqrt ((2 - γ) * u_n * ceeMachPsi γ Mn) * φ₄)
          = Real.sqrt (((γ - 1) / 2) * |u_n|) * (φ₂ + 2 * φ₄ ^ 2 / φ₂) - (φ₄ ^ 2 / φ₂) *
              (Real.sqrt (2 * (γ - 1) / ((2 - γ) * |ceeMachPsi γ Mn|)) *
                Real.sqrt ((2 - γ) * u_n * ceeMachPsi γ Mn)) := by ring
        _ = Real.sqrt (((γ - 1) / 2) * |u_n|) * (φ₂ + 2 * φ₄ ^ 2 / φ₂) -
              (φ₄ ^ 2 / φ₂) * (2 * Real.sqrt (((γ - 1) / 2) * |u_n|)) := by rw [hcancel]
        _ = Real.sqrt (((γ - 1) / 2) * |u_n|) * φ₂ := by ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.neg_apply, R, ceeDirichletR,
        ceeInflowLamNeg, ceeInflowWNeg, Matrix.of_apply, vec1_0, vec3_2, zero_mul, sub_zero]
      rw [show -(((γ - 1) / 2) * u_n) = ((γ - 1) / 2) * |u_n| by rw [hu_abs]; ring]
  have hgram : (1 - Rᵀ * R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 / |ceeMachPsi γ Mn| := by
    have hR2_sq : ceeDirichletR2 γ φ₂ φ₄ Mn ^ 2 =
        (φ₄ / φ₂) ^ 2 * (2 * (γ - 1) / ((2 - γ) * |ceeMachPsi γ Mn|)) := by
      rw [ceeDirichletR2, mul_pow, Real.sq_sqrt (by positivity)]
    have hMn_sq : Mn ^ 2 = φ₂ ^ 2 / (γ * φ₄ ^ 2) := by
      dsimp [Mn]; rw [div_pow, hc_sq, hφ₂]; field_simp [hφ₁.ne', hφ₄.ne']
    have hratio : (φ₄ / φ₂) ^ 2 = 1 / (γ * Mn ^ 2) := by
      rw [hMn_sq]; field_simp [hφ₂_neg.ne, hφ₄.ne', hγ_ne]
    have hpsi_rel : 2 * (γ - 1) / (γ * (2 - γ) * Mn ^ 2) = 1 + |ceeMachPsi γ Mn| := by
      rw [hPsi_abs, ceeMachPsi]; ring
    have h00 : (1 - Rᵀ * R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
        1 - ceeDirichletR2 γ φ₂ φ₄ Mn ^ 2 := by
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, R, ceeDirichletR, Matrix.of_apply, vec1_0, vec3_0, vec3_1, vec3_2]; ring
    have hsplit : 1 / (γ * Mn ^ 2) * (2 * (γ - 1) / ((2 - γ) * |ceeMachPsi γ Mn|)) =
        (2 * (γ - 1) / (γ * (2 - γ) * Mn ^ 2)) / |ceeMachPsi γ Mn| := by
      rw [div_mul_div_comm, one_mul, div_div,
        show γ * Mn ^ 2 * ((2 - γ) * |ceeMachPsi γ Mn|) =
          γ * (2 - γ) * Mn ^ 2 * |ceeMachPsi γ Mn| by ring]
    rw [h00, hR2_sq, hratio, hsplit, hpsi_rel, add_div, div_self hPsi_pos.ne']; ring
  have hneg : (1 - Rᵀ * R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 < 0 := by
    rw [hgram, neg_div]; exact neg_neg_iff_pos.mpr (one_div_pos.mpr hPsi_pos)
  refine ⟨heq_vec, hgram, hneg, fun hW ↦ ?_⟩
  have hpsd := hW.dotProduct_mulVec_nonneg ![1]
  simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec,
    Matrix.cons_val_fin_one, mul_one, one_mul] at hpsd
  linarith [hneg]

/-- Strong inhomogeneous characteristic Euler inflow bound via `genBC_strong_inhomogeneous`. -/
theorem cee_inflow_characteristic {p : ℕ} {γ n₁ n₂ : ℝ} {Φ : Fin 4 → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 2) (hΦ₀ : 0 < Φ 0) (hΦ₃ : 0 < Φ 3)
    (hn : n₁ ^ 2 + n₂ ^ 2 = 1) (hu : n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0) < 0)
    (hPsi : ceeMachPsi γ ((n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0)) /
      Real.sqrt (γ * Φ 3 ^ 2 / Φ 0 ^ 2)) < 0)
    {S : Matrix (Fin 3) (Fin p) ℝ} (hS : (1 - Sᵀ * S).PosSemidef) (g : Fin p → ℝ)
    (hbc : sqrtDiagMat (-ceeInflowLamNeg γ (n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0))) *ᵥ
        ceeInflowWNeg (Φ 0) (n₁ * Φ 1 + n₂ * Φ 2) (-n₂ * Φ 1 + n₁ * Φ 2) (Φ 3) = S *ᵥ g) :
    StrongRCondition (0 : Matrix (Fin 3) (Fin 1) ℝ) ∧
      SCondition (0 : Matrix (Fin 3) (Fin 1) ℝ) S ∧
      -(g ⬝ᵥ g) ≤ 2 * (Φ ⬝ᵥ ((n₁ • ceeA γ Φ + n₂ • ceeB γ Φ) *ᵥ Φ)) := by
  refine ⟨zero_strongRCondition, (zero_sCondition_iff S).mpr hS, ?_⟩
  rw [cee_boundary_double_eq_inflow_split hγ1 hγ2.ne hΦ₀ hΦ₃ hn (ne_of_lt hu)]
  exact genBC_strong_inhomogeneous (ceeInflowLamPos_nonneg hγ2 hu hPsi)
    (ceeInflowLamNeg_nonpos hγ1 hu) zero_strongRCondition ((zero_sCondition_iff S).mpr hS)
    _ _ g (by simpa only [Matrix.zero_mulVec, zero_add] using hbc)

/-- Weak inhomogeneous characteristic Euler inflow bound via `genBC_weak_inhomogeneous`. -/
theorem cee_inflow_characteristic_weak {p : ℕ} {γ n₁ n₂ : ℝ} {Φ : Fin 4 → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 2) (hΦ₀ : 0 < Φ 0) (hΦ₃ : 0 < Φ 3)
    (hn : n₁ ^ 2 + n₂ ^ 2 = 1) (hu : n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0) < 0)
    (hPsi : ceeMachPsi γ ((n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0)) /
      Real.sqrt (γ * Φ 3 ^ 2 / Φ 0 ^ 2)) < 0)
    {S : Matrix (Fin 3) (Fin p) ℝ} (hS : (1 - Sᵀ * S).PosSemidef) (g : Fin p → ℝ) :
    let u_n := n₁ * (Φ 1 / Φ 0) + n₂ * (Φ 2 / Φ 0)
    let φ₂ := n₁ * Φ 1 + n₂ * Φ 2; let φ₃ := -n₂ * Φ 1 + n₁ * Φ 2
    let Mn := u_n / Real.sqrt (γ * Φ 3 ^ 2 / Φ 0 ^ 2)
    (-(g ⬝ᵥ g)) ≤ 2 * (Φ ⬝ᵥ ((n₁ • ceeA γ Φ + n₂ • ceeB γ Φ) *ᵥ Φ)) +
      weakBCPenalty (ceeInflowLamPos γ u_n Mn) (ceeInflowLamNeg γ u_n)
        (0 : Matrix (Fin 3) (Fin 1) ℝ) S (ceeInflowWPos (Φ 3))
        (ceeInflowWNeg (Φ 0) φ₂ φ₃ (Φ 3)) g := by
  intro u_n φ₂ φ₃ Mn
  rw [cee_boundary_double_eq_inflow_split hγ1 hγ2.ne hΦ₀ hΦ₃ hn (ne_of_lt hu), weakBCPenalty_def]
  exact genBC_weak_inhomogeneous (ceeInflowLamPos_nonneg hγ2 hu hPsi)
    (ceeInflowLamNeg_nonpos hγ1 hu) zero_strongRCondition ((zero_sCondition_iff S).mpr hS)
    _ _ g

/-- At supercritical inflow (`1 < γ < 2`, `u_n < 0`, `0 < Ψ`), all `ceeLambda` entries are `< 0`. -/
theorem cee_supercritical_inflow_all_neg {γ u_n Mn : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (hu : u_n < 0) (hPsi : 0 < ceeMachPsi γ Mn) : ∀ i, ceeLambda γ u_n Mn i < 0 := fun i ↦ by
  have h1 : 0 < (γ - 1) / 2 := by linarith
  have h2 : 0 < 2 - γ := by linarith
  fin_cases i
  · exact hu
  · exact mul_neg_of_pos_of_neg h1 hu
  · exact mul_neg_of_pos_of_neg h1 hu
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h2 hu) hPsi

/-- Physical non-vacuity check: concrete inflow states jointly satisfy SWE and Euler hypotheses. -/
theorem swe_cee_physical_inflow_inhabited :
    let U : Fin 3 → ℝ := sweState 1 (-1) 1
    let S2 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let γ : ℝ := 7 / 5; let Q : Fin 5 → ℝ := primToCons γ ![1, -1 / 2, 0, 0, 1]
    let Φ : Fin 4 → ℝ := ceePhi 1 (-1 / 2) 0 1; let Mn := (-1 / 2 : ℝ) / soundSpeed γ Q
    (0 < U 0 ∧ 1 * U 1 + 0 * U 2 < 0 ∧ WeakRCondition sweDirichletR ∧
      StrongRCondition (0 : Matrix (Fin 2) (Fin 1) ℝ) ∧
      SCondition (0 : Matrix (Fin 2) (Fin 1) ℝ) S2) ∧
    (IsPhysical γ Q ∧ 1 < γ ∧ γ < 2 ∧ 0 < Φ 0 ∧ 0 < Φ 3 ∧
      1 * (Φ 1 / Φ 0) + 0 * (Φ 2 / Φ 0) < 0 ∧ ceeMachPsi γ Mn < 0 ∧
      ¬ WeakRCondition (ceeDirichletR γ (Φ 1) (Φ 3) Mn) ∧
      StrongRCondition (0 : Matrix (Fin 3) (Fin 1) ℝ)) := by
  dsimp only
  set Q0 : Fin 5 → ℝ := primToCons (7 / 5) ![1, -1 / 2, 0, 0, 1]
  set S0 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hQ : IsPhysical (7 / 5) Q0 :=
    isPhysical_primToCons_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hS2 : (1 - S0ᵀ * S0).PosSemidef := by
    rw [show (1 - S0ᵀ * S0) = Matrix.diagonal ![3 / 4, 3 / 4] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S0] <;> norm_num,
      Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hp_eq : pressure (7 / 5) Q0 = 1 := pressure_primToCons (by norm_num) (by norm_num)
  have hsound_sq : soundSpeed (7 / 5) Q0 ^ 2 = 7 / 5 := by
    rw [soundSpeed_sq hQ, hp_eq]; simp [Q0]
  have hMn_sq : ((-1 / 2 : ℝ) / soundSpeed (7 / 5) Q0) ^ 2 = 5 / 28 := by
    rw [div_pow, hsound_sq]; norm_num
  have hPsi : ceeMachPsi (7 / 5) ((-1 / 2 : ℝ) / soundSpeed (7 / 5) Q0) < 0 := by
    rw [ceeMachPsi, hMn_sq]; norm_num
  have hc_eq : soundSpeed (7 / 5) Q0 = Real.sqrt (7 / 5 * 1 ^ 2 / 1 ^ 2) := by
    rw [show (7 / 5 : ℝ) * 1 ^ 2 / 1 ^ 2 = soundSpeed (7 / 5) Q0 ^ 2 by
      rw [hsound_sq]; norm_num, Real.sqrt_sq (soundSpeed_nonneg _ _)]
  have hdir := cee_inflow_dirichlet_repaired (γ := 7 / 5) (φ₁ := 1) (φ₂ := -1 / 2) (φ₃ := 0)
    (φ₄ := 1) (u_n := -1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simpa [hc_eq] using hPsi)
  refine ⟨⟨by simp [sweState], by simp [sweState], sweDirichletR_gram_and_conditions.2.1,
      zero_strongRCondition, (zero_sCondition_iff _).mpr hS2⟩,
    ⟨hQ, by norm_num, by norm_num, by simp [ceePhi], by simp [ceePhi],
      by simp [ceePhi]; norm_num, hPsi, ?_, zero_strongRCondition⟩⟩
  simpa [ceePhi, hc_eq] using hdir.2.2.2

end CompressibleEuler2D

end Papers.arxiv_2306_01297
