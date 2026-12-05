module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyu Lei, Jiayu Zhang, and Yinyu Ye,
   "Blessing of High-Order Dimensionality: from Non-Convex to Convex Optimization for Sensor
   Network Localization", arXiv:2308.02278v1 (v1), https://arxiv.org/abs/2308.02278v1. Original
   paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2308_02278.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Semidefinite Relaxation of Sensor Network Localization

Convex formulation, Schur-complement block-matrix equivalence, standard slack-variable SDP
representation, rank and high-dimensional lift structure, and universal-rigidity exact recovery
for the Semidefinite Relaxation (SDR) of Sensor Network Localization (SNL).

## Main declarations

* **Coordinate-to-matrix equivalence and Gram identities**:
  `Papers.arxiv_2308_02278.sensorMatrixEquiv`,
  `Papers.arxiv_2308_02278.norm_anchor_sub_sensor_sq_eq`,
  `Papers.arxiv_2308_02278.norm_anchor_sub_sensor_sq_eq_dotProduct`,
  `Papers.arxiv_2308_02278.norm_sensor_sub_sensor_sq_eq`,
  `Papers.arxiv_2308_02278.sdrSensorTerm`,
  `Papers.arxiv_2308_02278.sdrAnchorTerm`, `Papers.arxiv_2308_02278.SnlProblem.sdrXYObj`,
  `Papers.arxiv_2308_02278.sdrXYObj_gram_eq_snlLossTwoOne`,
  `Papers.arxiv_2308_02278.isMinOn_sdrXYObj_gram_iff`.
* **Schur-complement relaxation, block matrix `Z`, and convexity**:
  `Papers.arxiv_2308_02278.sdrBlockMatrix`, `Papers.arxiv_2308_02278.posSemidef_sdrBlockMatrix_iff`,
  `Papers.arxiv_2308_02278.IsSdrFeasible`, `Papers.arxiv_2308_02278.sdrFeasibleSet`,
  `Papers.arxiv_2308_02278.SnlProblem.sdrZObj`, `Papers.arxiv_2308_02278.sdrFeasibleEquiv`,
  `Papers.arxiv_2308_02278.isMinOn_sdrXYObj_posSemidef_iff_sdrZObj`,
  `Papers.arxiv_2308_02278.convex_sdrFeasibleSet`, `Papers.arxiv_2308_02278.convexOn_sdrZObj`,
  `Papers.arxiv_2308_02278.convex_oneSensorEpigraph`,
  `Papers.arxiv_2308_02278.convexOn_oneSensorSdrObj`.
* **Quadratic-form identities, standard slack SDP, and `(2, 2)` quadratic SDP**:
  `Papers.arxiv_2308_02278.sdrAnchorVec`, `Papers.arxiv_2308_02278.sdrSensorVec`,
  `Papers.arxiv_2308_02278.sdrAnchorVec_quadForm_sdrBlockMatrix`,
  `Papers.arxiv_2308_02278.sdrSensorVec_quadForm_sdrBlockMatrix`,
  `Papers.arxiv_2308_02278.SdpSlackVars`,
  `Papers.arxiv_2308_02278.SnlProblem.IsSdpSlackFeasible`,
  `Papers.arxiv_2308_02278.SnlProblem.sdpSlackObj`,
  `Papers.arxiv_2308_02278.SnlProblem.toSdpSlackVars`,
  `Papers.arxiv_2308_02278.convex_sdpSlackFeasibleSet`,
  `Papers.arxiv_2308_02278.convexOn_sdpSlackObj`,
  `Papers.arxiv_2308_02278.SnlProblem.sdrZObj_le_sdpSlackObj`,
  `Papers.arxiv_2308_02278.SnlProblem.sdpSlackObj_toSdpSlackVars`,
  `Papers.arxiv_2308_02278.SnlProblem.sdrZQuadObj`, `Papers.arxiv_2308_02278.convexOn_sdrZQuadObj`,
  `Papers.arxiv_2308_02278.sdrZQuadObj_gram_eq_snlLoss_two_two`.
* **Solution-matrix rank, `(d + n)`-dimensional lift, and exact recovery**:
  `rank_sdrBlockMatrix`, `rank_sdrBlockMatrix_eq_iff`,
  `Papers.arxiv_2308_02278.isSnlSolution_of_sdrFeasible_of_rank_eq`,
  `Papers.arxiv_2308_02278.stackSensorMatrices`,
  `Papers.arxiv_2308_02278.exists_highDim_lift_of_mem_sdrFeasibleSet`,
  `Papers.arxiv_2308_02278.SnlFramework.trueSdrMatrix`,
  `Papers.arxiv_2308_02278.SnlFramework.isUniversallyRigid_iff_sdrZObj_eq_zero`,
  `Papers.arxiv_2308_02278.SnlFramework.isUniversallyRigid_iff_unique_sdr_min`,
  `Papers.arxiv_2308_02278.SnlFramework.eq_sensorPos_of_isUniversallyRigid_of_isMinOn_sdrZObj`,
  `Papers.arxiv_2308_02278.isUniversallyRigid_threeAnchorOneSensor`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2308.02278v1`):

* Section 4.1 (`\label{SDR_convex}`, `\label{LinksBetweenCoordinateAndXY}`, `\label{y=xtx}`,
  lines 709–731): `sensorMatrixEquiv`, `norm_anchor_sub_sensor_sq_eq`,
  `norm_anchor_sub_sensor_sq_eq_dotProduct`, `norm_sensor_sub_sensor_sq_eq`, `sdrSensorTerm`,
  `sdrAnchorTerm`, `SnlProblem.sdrXYObj`, `sdrXYObj_gram_eq_snlLossTwoOne`,
  `isMinOn_sdrXYObj_gram_iff`.
* Section 4.1 (`\label{SDRYX}`, `\label{zxy}`, `\label{SDRZ}`, lines 732–770): `sdrBlockMatrix`,
  `posSemidef_sdrBlockMatrix_iff`, `IsSdrFeasible`, `sdrFeasibleSet`, `SnlProblem.sdrZObj`,
  `sdrFeasibleEquiv`, `isMinOn_sdrXYObj_posSemidef_iff_sdrZObj`, `convex_sdrFeasibleSet`,
  `convexOn_sdrZObj`, `convex_oneSensorEpigraph`, `convexOn_oneSensorSdrObj`,
  `convexOn_oneSensorSdrObj_threeAnchorOneSensor`.
* Section 4.1 (`\label{sdr_usual_form}`, lines 783–862): `sdrAnchorVec`, `sdrSensorVec`,
  `sdrAnchorVec_quadForm_sdrBlockMatrix`, `sdrSensorVec_quadForm_sdrBlockMatrix`, `SdpSlackVars`,
  `SnlProblem.IsSdpSlackFeasible`, `SnlProblem.sdpSlackObj`, `SnlProblem.toSdpSlackVars`,
  `convex_sdpSlackFeasibleSet`, `convexOn_sdpSlackObj`, `SnlProblem.sdrZObj_le_sdpSlackObj`,
  `SnlProblem.sdpSlackObj_toSdpSlackVars`, `SnlProblem.sdrZQuadObj`, `convexOn_sdrZQuadObj`,
  `sdrZQuadObj_gram_eq_snlLoss_two_two`.
* Section 4.2 (`\label{properties of the solution matrix}`, `\label{x1x2}`, lines 863–894):
  `rank_sdrBlockMatrix`, `le_rank_sdrBlockMatrix`, `rank_sdrBlockMatrix_eq_iff`,
  `isSnlSolution_of_sdrFeasible_of_rank_eq`, `stackSensorMatrices`,
  `exists_highDim_lift_of_mem_sdrFeasibleSet`, `SnlFramework.trueSdrMatrix`,
  `SnlFramework.isMinOn_sdrZObj_trueSdrMatrix`,
  `SnlFramework.isUniversallyRigid_iff_sdrZObj_eq_zero`,
  `SnlFramework.isUniversallyRigid_iff_unique_sdr_min`,
  `SnlFramework.eq_sensorPos_of_isUniversallyRigid_of_isMinOn_sdrZObj`,
  `isUniversallyRigid_threeAnchorOneSensor`.
-/

set_option linter.style.longFile 1700

@[expose] public section

namespace Papers.arxiv_2308_02278

open Matrix

private theorem euclidean_inner_eq_sum {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ u v = ∑ i : Fin k, u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private theorem euclidean_inner_eq_dotProduct {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp :=
  euclidean_inner_eq_sum u v

private theorem isSymm_transpose_mul_self_rect {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ### Coordinate-to-matrix equivalence and Gram identities -/

/-- Linear equivalence identifying an `n`-tuple of sensor positions in `EuclideanSpace ℝ (Fin d)`
with the `d × n` real matrix whose `j`-th column is `(x j).ofLp`. -/
def sensorMatrixEquiv {n d : ℕ} :
    (Fin n → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] Matrix (Fin d) (Fin n) ℝ where
  toFun x := Matrix.of fun k j ↦ x j k
  map_add' x₁ x₂ := by ext k j; simp
  map_smul' c x := by ext k j; simp
  invFun X j := WithLp.toLp 2 fun k ↦ X k j
  left_inv x := by ext j k; simp
  right_inv X := by ext k j; simp

@[simp, grind =]
theorem sensorMatrixEquiv_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (j : Fin n) : sensorMatrixEquiv x k j = x j k := rfl

@[simp]
theorem sensorMatrixEquiv_col {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    (sensorMatrixEquiv x).col j = (x j).ofLp := rfl

@[simp, grind =]
theorem sensorMatrixEquiv_symm_apply {n d : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (j : Fin n) (k : Fin d) : sensorMatrixEquiv.symm X j k = X k j := rfl

/-- Entries of the Gram matrix `Xᵀ * X` for `X = sensorMatrixEquiv x` are pairwise inner products
of sensor positions. -/
theorem transpose_mul_sensorMatrixEquiv_apply {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    ((sensorMatrixEquiv x)ᵀ * sensorMatrixEquiv x) i j = inner ℝ (x i) (x j) := by
  rw [Matrix.mul_apply, euclidean_inner_eq_sum]
  rfl

/-- Diagonal entries of the Gram matrix `Xᵀ * X` for `X = sensorMatrixEquiv x` are squared norms
of sensor positions. -/
theorem transpose_mul_sensorMatrixEquiv_diag {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    ((sensorMatrixEquiv x)ᵀ * sensorMatrixEquiv x) j j = ‖x j‖ ^ 2 := by
  rw [transpose_mul_sensorMatrixEquiv_apply, real_inner_self_eq_norm_sq]

/-- Anchor-sensor squared-distance identity in inner-product form for `Y = Xᵀ * X` with
`X = sensorMatrixEquiv x`. -/
theorem norm_anchor_sub_sensor_sq_eq {n d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    ‖a₀ - x j‖ ^ 2 =
      inner ℝ a₀ a₀ - 2 * inner ℝ a₀ (x j) +
        ((sensorMatrixEquiv x)ᵀ * sensorMatrixEquiv x) j j := by
  rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, transpose_mul_sensorMatrixEquiv_diag]

/-- Anchor-sensor squared-distance identity in `dotProduct` form for `X = sensorMatrixEquiv x` and
`Y = Xᵀ * X`. -/
theorem norm_anchor_sub_sensor_sq_eq_dotProduct {n d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    ‖a₀ - x j‖ ^ 2 =
      a₀.ofLp ⬝ᵥ a₀.ofLp - 2 * (a₀.ofLp ⬝ᵥ (sensorMatrixEquiv x).col j) +
        ((sensorMatrixEquiv x)ᵀ * sensorMatrixEquiv x) j j := by
  rw [norm_anchor_sub_sensor_sq_eq, euclidean_inner_eq_dotProduct,
    euclidean_inner_eq_dotProduct, sensorMatrixEquiv_col]

/-- Sensor-sensor squared-distance identity in terms of the Gram matrix `Y = Xᵀ * X` for
`X = sensorMatrixEquiv x`. -/
theorem norm_sensor_sub_sensor_sq_eq {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) :
    ‖x i - x j‖ ^ 2 =
      ((sensorMatrixEquiv x)ᵀ * sensorMatrixEquiv x) i i -
        2 * ((sensorMatrixEquiv x)ᵀ * sensorMatrixEquiv x) i j +
        ((sensorMatrixEquiv x)ᵀ * sensorMatrixEquiv x) j j := by
  rw [norm_sub_sq_real, transpose_mul_sensorMatrixEquiv_diag,
    transpose_mul_sensorMatrixEquiv_apply, transpose_mul_sensorMatrixEquiv_diag]

/-- Linearized sensor-sensor residual on an unordered pair `e : Sym2 (Fin n)` for a matrix `Y`,
defined symmetrically as `Y_{ii} - (Y_{ij} + Y_{ji}) + Y_{jj} - d_e^2`. -/
def sdrSensorTerm {n m d : ℕ} (P : SnlProblem n m d) (Y : Matrix (Fin n) (Fin n) ℝ)
    (e : Sym2 (Fin n)) : ℝ :=
  Sym2.lift ⟨fun i j ↦ Y i i - (Y i j + Y j i) + Y j j, fun i j ↦ by ring⟩ e -
    P.sensorDist e ^ 2

/-- Definitional unfolding of `Papers.arxiv_2308_02278.sdrSensorTerm`. -/
theorem sdrSensorTerm_def {n m d : ℕ} (P : SnlProblem n m d) (Y : Matrix (Fin n) (Fin n) ℝ)
    (e : Sym2 (Fin n)) :
    sdrSensorTerm P Y e =
      Sym2.lift ⟨fun i j ↦ Y i i - (Y i j + Y j i) + Y j j, fun i j ↦ by ring⟩ e -
        P.sensorDist e ^ 2 := rfl

@[simp, grind =]
theorem sdrSensorTerm_mk {n m d : ℕ} (P : SnlProblem n m d) (Y : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    sdrSensorTerm P Y s(i, j) = Y i i - (Y i j + Y j i) + Y j j - P.sensorDist s(i, j) ^ 2 := rfl

/-- For a symmetric matrix `Y`, `sdrSensorTerm P Y s(i, j)` simplifies to
`Y i i - 2 * Y i j + Y j j - P.sensorDist s(i, j) ^ 2`. -/
theorem sdrSensorTerm_mk_of_isSymm {n m d : ℕ} (P : SnlProblem n m d)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) (i j : Fin n) :
    sdrSensorTerm P Y s(i, j) = Y i i - 2 * Y i j + Y j j - P.sensorDist s(i, j) ^ 2 := by
  rw [sdrSensorTerm_mk, hY.apply i j]; ring

/-- Linearized anchor-sensor residual `a_iᵀ a_i - 2 a_iᵀ x_j + Y_{jj} - d̃_{ij}^2` on an ordered
anchor-sensor pair `e : Fin m × Fin n`. -/
def sdrAnchorTerm {n m d : ℕ} (P : SnlProblem n m d) (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (e : Fin m × Fin n) : ℝ :=
  (P.anchorPos e.1).ofLp ⬝ᵥ (P.anchorPos e.1).ofLp -
    2 * ((P.anchorPos e.1).ofLp ⬝ᵥ X.col e.2) + Y e.2 e.2 - P.anchorDist e ^ 2

/-- Definitional unfolding of `Papers.arxiv_2308_02278.sdrAnchorTerm`. -/
theorem sdrAnchorTerm_def {n m d : ℕ} (P : SnlProblem n m d) (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (e : Fin m × Fin n) :
    sdrAnchorTerm P X Y e =
      (P.anchorPos e.1).ofLp ⬝ᵥ (P.anchorPos e.1).ofLp -
        2 * ((P.anchorPos e.1).ofLp ⬝ᵥ X.col e.2) + Y e.2 e.2 - P.anchorDist e ^ 2 := rfl

/-- Inner-product expression for `sdrAnchorTerm` via `sensorMatrixEquiv.symm X`. -/
theorem sdrAnchorTerm_eq_inner {n m d : ℕ} (P : SnlProblem n m d) (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (e : Fin m × Fin n) :
    sdrAnchorTerm P X Y e =
      ‖P.anchorPos e.1‖ ^ 2 - 2 * inner ℝ (P.anchorPos e.1) (sensorMatrixEquiv.symm X e.2) +
        Y e.2 e.2 - P.anchorDist e ^ 2 := by
  rw [sdrAnchorTerm_def, ← real_inner_self_eq_norm_sq, euclidean_inner_eq_dotProduct,
    euclidean_inner_eq_dotProduct]
  rfl

/-- Objective function of the `(X, Y)` matrix formulation and its semidefinite relaxation:
`∑_{e ∈ N_x} |sdrSensorTerm P Y e| + ∑_{e ∈ N_a} |sdrAnchorTerm P X Y e|`. -/
noncomputable def SnlProblem.sdrXYObj {n m d : ℕ} (P : SnlProblem n m d)
    (X : Matrix (Fin d) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ e ∈ sensorEdges P.graph, |sdrSensorTerm P Y e| +
    ∑ e ∈ anchorEdges P.graph, |sdrAnchorTerm P X Y e|

/-- Definitional unfolding of `SnlProblem.sdrXYObj`. -/
theorem SnlProblem.sdrXYObj_def {n m d : ℕ} (P : SnlProblem n m d)
    (X : Matrix (Fin d) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    P.sdrXYObj X Y =
      ∑ e ∈ sensorEdges P.graph, |sdrSensorTerm P Y e| +
        ∑ e ∈ anchorEdges P.graph, |sdrAnchorTerm P X Y e| := rfl

/-- Nonnegativity of `SnlProblem.sdrXYObj`. -/
theorem SnlProblem.sdrXYObj_nonneg {n m d : ℕ} (P : SnlProblem n m d)
    (X : Matrix (Fin d) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ P.sdrXYObj X Y := by
  rw [SnlProblem.sdrXYObj_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Along the Gram manifold `Y = Xᵀ * X` with `X = sensorMatrixEquiv x`, `P.sdrXYObj X Y` coincides
with the `(2, 1)` SNL loss `P.snlLossTwoOne x`. -/
theorem sdrXYObj_gram_eq_snlLossTwoOne {n m d : ℕ} (P : SnlProblem n m d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    P.sdrXYObj (sensorMatrixEquiv x) ((sensorMatrixEquiv x)ᵀ * sensorMatrixEquiv x) =
      P.snlLossTwoOne x := by
  have hY := isSymm_transpose_mul_self_rect (sensorMatrixEquiv x)
  rw [SnlProblem.sdrXYObj_def, SnlProblem.snlLossTwoOne_def]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      rw [sdrSensorTerm_mk_of_isSymm P hY, sym2Dist_mk, norm_sensor_sub_sensor_sq_eq]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sdrAnchorTerm_def, norm_anchor_sub_sensor_sq_eq_dotProduct]

/-- Minimizing `P.sdrXYObj` subject to the non-convex rank constraint `Y = Xᵀ * X` is equivalent to
minimizing `P.snlLossTwoOne` over all sensor configurations `x`. -/
theorem isMinOn_sdrXYObj_gram_iff {n m d : ℕ} (P : SnlProblem n m d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ P.sdrXYObj p.1 p.2)
      {p | p.2 = p.1ᵀ * p.1}
      (sensorMatrixEquiv x, (sensorMatrixEquiv x)ᵀ * sensorMatrixEquiv x) ↔
      IsMinOn P.snlLossTwoOne Set.univ x := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro h y _
    have hy := h (sensorMatrixEquiv y, (sensorMatrixEquiv y)ᵀ * sensorMatrixEquiv y) rfl
    simpa only [sdrXYObj_gram_eq_snlLossTwoOne] using hy
  · rintro h ⟨X, Y⟩ (rfl : Y = Xᵀ * X)
    let y := sensorMatrixEquiv.symm X
    have hX : X = sensorMatrixEquiv y := (sensorMatrixEquiv.apply_symm_apply X).symm
    rw [hX, sdrXYObj_gram_eq_snlLossTwoOne, sdrXYObj_gram_eq_snlLossTwoOne]
    exact h y (Set.mem_univ y)

/-! ### Schur-complement relaxation, block matrix `Z`, and convexity -/

/-- The `(d + n) × (d + n)` block matrix `Z = [I_d, X; Xᵀ, Y]` of the semidefinite relaxation. -/
def sdrBlockMatrix {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 X Xᵀ Y

/-- Definitional unfolding of `Papers.arxiv_2308_02278.sdrBlockMatrix`. -/
theorem sdrBlockMatrix_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    sdrBlockMatrix X Y = Matrix.fromBlocks 1 X Xᵀ Y := rfl

@[simp, grind =]
theorem sdrBlockMatrix_toBlocks₁₁ {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (sdrBlockMatrix X Y).toBlocks₁₁ = 1 := rfl

@[simp, grind =]
theorem sdrBlockMatrix_toBlocks₁₂ {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (sdrBlockMatrix X Y).toBlocks₁₂ = X := rfl

@[simp, grind =]
theorem sdrBlockMatrix_toBlocks₂₁ {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (sdrBlockMatrix X Y).toBlocks₂₁ = Xᵀ := rfl

@[simp, grind =]
theorem sdrBlockMatrix_toBlocks₂₂ {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (sdrBlockMatrix X Y).toBlocks₂₂ = Y := rfl

/-- Schur-complement characterization: `[I_d, X; Xᵀ, Y]` is positive semidefinite if and only if
`Y - Xᵀ * X` is positive semidefinite. -/
theorem posSemidef_sdrBlockMatrix_iff {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    (sdrBlockMatrix X Y).PosSemidef ↔ (Y - Xᵀ * X).PosSemidef := by
  let _ : Invertible (1 : Matrix (Fin d) (Fin d) ℝ) := invertibleOne
  simpa [sdrBlockMatrix_def] using
    (Matrix.PosDef.fromBlocks₁₁ X Y (Matrix.PosDef.one (n := Fin d) (R := ℝ)))

/-- Feasibility predicate `Z_{1:d, 1:d} = I_d` and `Z ⪰ 0` of the block-matrix SDR problem. -/
def IsSdrFeasible (d n : ℕ) (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) : Prop :=
  Z.toBlocks₁₁ = 1 ∧ Z.PosSemidef

/-- Definitional unfolding of `Papers.arxiv_2308_02278.IsSdrFeasible`. -/
theorem isSdrFeasible_def (d n : ℕ) (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) :
    IsSdrFeasible d n Z = (Z.toBlocks₁₁ = 1 ∧ Z.PosSemidef) := rfl

@[simp, grind =]
theorem isSdrFeasible_iff {d n : ℕ} {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ} :
    IsSdrFeasible d n Z ↔ Z.toBlocks₁₁ = 1 ∧ Z.PosSemidef := Iff.rfl

/-- Feasible set `{Z | Z_{1:d, 1:d} = I_d ∧ Z ⪰ 0}` of the block-matrix SDR problem. -/
def sdrFeasibleSet (d n : ℕ) : Set (Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) :=
  {Z | IsSdrFeasible d n Z}

/-- Definitional unfolding of `Papers.arxiv_2308_02278.sdrFeasibleSet`. -/
theorem sdrFeasibleSet_def (d n : ℕ) :
    sdrFeasibleSet d n = {Z | IsSdrFeasible d n Z} := rfl

@[simp, grind =]
theorem mem_sdrFeasibleSet_iff {d n : ℕ} {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ} :
    Z ∈ sdrFeasibleSet d n ↔ IsSdrFeasible d n Z := Iff.rfl

/-- Every SDR-feasible matrix is symmetric. -/
theorem IsSdrFeasible.isSymm {d n : ℕ} {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ}
    (hZ : IsSdrFeasible d n Z) : Z.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hZ.2.isHermitian

/-- Every SDR-feasible matrix has symmetric lower-right block `Z.toBlocks₂₂`. -/
theorem IsSdrFeasible.isSymm_toBlocks₂₂ {d n : ℕ} {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ}
    (hZ : IsSdrFeasible d n Z) : Z.toBlocks₂₂.IsSymm := by
  ext i j
  exact congr_fun (congr_fun hZ.isSymm (Sum.inr i)) (Sum.inr j)

/-- Every SDR-feasible matrix satisfies `Z.toBlocks₂₁ = Z.toBlocks₁₂ᵀ`. -/
theorem IsSdrFeasible.toBlocks₂₁_eq {d n : ℕ} {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ}
    (hZ : IsSdrFeasible d n Z) : Z.toBlocks₂₁ = Z.toBlocks₁₂ᵀ := by
  ext j k
  exact (congr_fun (congr_fun hZ.isSymm (Sum.inr j)) (Sum.inl k)).symm

/-- Every SDR-feasible matrix `Z` is reconstructed as `sdrBlockMatrix Z.toBlocks₁₂ Z.toBlocks₂₂`. -/
theorem IsSdrFeasible.sdrBlockMatrix_toBlocks {d n : ℕ}
    {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ} (hZ : IsSdrFeasible d n Z) :
    sdrBlockMatrix Z.toBlocks₁₂ Z.toBlocks₂₂ = Z := by
  rw [sdrBlockMatrix_def, ← hZ.1, ← hZ.toBlocks₂₁_eq, Matrix.fromBlocks_toBlocks]

/-- `sdrBlockMatrix X Y` is SDR-feasible if and only if `(Y - Xᵀ * X).PosSemidef`. -/
@[grind =]
theorem isSdrFeasible_sdrBlockMatrix_iff {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    IsSdrFeasible d n (sdrBlockMatrix X Y) ↔ (Y - Xᵀ * X).PosSemidef := by
  rw [isSdrFeasible_iff, sdrBlockMatrix_toBlocks₁₁, and_iff_right rfl,
    posSemidef_sdrBlockMatrix_iff]

/-- Objective function of the block-matrix SDR problem in terms of `Z`. -/
noncomputable def SnlProblem.sdrZObj {n m d : ℕ} (P : SnlProblem n m d)
    (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) : ℝ :=
  P.sdrXYObj Z.toBlocks₁₂ Z.toBlocks₂₂

/-- Definitional unfolding of `SnlProblem.sdrZObj`. -/
theorem SnlProblem.sdrZObj_def {n m d : ℕ} (P : SnlProblem n m d)
    (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) :
    P.sdrZObj Z = P.sdrXYObj Z.toBlocks₁₂ Z.toBlocks₂₂ := rfl

@[simp, grind =]
theorem SnlProblem.sdrZObj_sdrBlockMatrix {n m d : ℕ} (P : SnlProblem n m d)
    (X : Matrix (Fin d) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    P.sdrZObj (sdrBlockMatrix X Y) = P.sdrXYObj X Y := rfl

/-- Nonnegativity of `SnlProblem.sdrZObj`. -/
theorem SnlProblem.sdrZObj_nonneg {n m d : ℕ} (P : SnlProblem n m d)
    (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) : 0 ≤ P.sdrZObj Z :=
  P.sdrXYObj_nonneg Z.toBlocks₁₂ Z.toBlocks₂₂

/-- Explicit block-entry expansion of `P.sdrZObj Z` for any symmetric matrix `Z`. -/
theorem SnlProblem.sdrZObj_eq_of_isSymm {n m d : ℕ} (P : SnlProblem n m d)
    {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ} (hZ : Z.IsSymm) :
    P.sdrZObj Z =
      ∑ e ∈ sensorEdges P.graph,
        |Sym2.lift ⟨fun i j ↦ Z (Sum.inr i) (Sum.inr i) - 2 * Z (Sum.inr i) (Sum.inr j) +
            Z (Sum.inr j) (Sum.inr j), fun i j ↦ by
              have hij : Z (Sum.inr i) (Sum.inr j) = Z (Sum.inr j) (Sum.inr i) :=
                congr_fun (congr_fun hZ (Sum.inr j)) (Sum.inr i)
              linarith⟩ e - P.sensorDist e ^ 2| +
      ∑ e ∈ anchorEdges P.graph,
        |(P.anchorPos e.1).ofLp ⬝ᵥ (P.anchorPos e.1).ofLp -
          2 * ((P.anchorPos e.1).ofLp ⬝ᵥ fun k ↦ Z (Sum.inl k) (Sum.inr e.2)) +
          Z (Sum.inr e.2) (Sum.inr e.2) - P.anchorDist e ^ 2| := by
  have hZ₂₂ : Z.toBlocks₂₂.IsSymm := by
    ext i j; exact congr_fun (congr_fun hZ (Sum.inr i)) (Sum.inr j)
  rw [SnlProblem.sdrZObj_def, SnlProblem.sdrXYObj_def]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j => rw [sdrSensorTerm_mk_of_isSymm P hZ₂₂]; rfl

/-- Exact bijection between feasible pairs `(X, Y)` satisfying `(Y - Xᵀ * X).PosSemidef` and
feasible block matrices `Z ∈ sdrFeasibleSet d n`. -/
def sdrFeasibleEquiv (d n : ℕ) :
    {p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ // (p.2 - p.1ᵀ * p.1).PosSemidef} ≃
      sdrFeasibleSet d n where
  toFun p := ⟨sdrBlockMatrix p.1.1 p.1.2, (isSdrFeasible_sdrBlockMatrix_iff p.1.1 p.1.2).mpr p.2⟩
  invFun Z := ⟨(Z.1.toBlocks₁₂, Z.1.toBlocks₂₂), by
    have h := Z.2.sdrBlockMatrix_toBlocks
    exact (isSdrFeasible_sdrBlockMatrix_iff Z.1.toBlocks₁₂ Z.1.toBlocks₂₂).mp (h.symm ▸ Z.2)⟩
  left_inv p := by ext <;> rfl
  right_inv Z := Subtype.ext Z.2.sdrBlockMatrix_toBlocks

@[simp]
theorem sdrFeasibleEquiv_apply_coe {d n : ℕ}
    (p : {p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ //
      (p.2 - p.1ᵀ * p.1).PosSemidef}) :
    (sdrFeasibleEquiv d n p : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) =
      sdrBlockMatrix p.1.1 p.1.2 := rfl

@[simp]
theorem sdrFeasibleEquiv_symm_apply_coe {d n : ℕ} (Z : sdrFeasibleSet d n) :
    ((sdrFeasibleEquiv d n).symm Z : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) =
      (Z.1.toBlocks₁₂, Z.1.toBlocks₂₂) := rfl

/-- Objective preservation under `sdrFeasibleEquiv`. -/
@[simp]
theorem sdrZObj_sdrFeasibleEquiv {n m d : ℕ} (P : SnlProblem n m d)
    (p : {p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ //
      (p.2 - p.1ᵀ * p.1).PosSemidef}) :
    P.sdrZObj (sdrFeasibleEquiv d n p) = P.sdrXYObj p.1.1 p.1.2 := rfl

/-- Equivalence of minimizing `P.sdrXYObj` over `{(X, Y) | (Y - Xᵀ * X).PosSemidef}` and minimizing
`P.sdrZObj` over `sdrFeasibleSet d n`. -/
theorem isMinOn_sdrXYObj_posSemidef_iff_sdrZObj {n m d : ℕ} (P : SnlProblem n m d)
    (X : Matrix (Fin d) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    IsMinOn (fun p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ P.sdrXYObj p.1 p.2)
      {p | (p.2 - p.1ᵀ * p.1).PosSemidef} (X, Y) ↔
      IsMinOn P.sdrZObj (sdrFeasibleSet d n) (sdrBlockMatrix X Y) := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro h Z hZ
    have hZY : (Z.toBlocks₂₂ - Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂).PosSemidef :=
      (isSdrFeasible_sdrBlockMatrix_iff _ _).mp (hZ.sdrBlockMatrix_toBlocks.symm ▸ hZ)
    rw [SnlProblem.sdrZObj_sdrBlockMatrix, SnlProblem.sdrZObj_def]
    exact h (Z.toBlocks₁₂, Z.toBlocks₂₂) hZY
  · rintro h ⟨X', Y'⟩ hXY'
    have hfeas : sdrBlockMatrix X' Y' ∈ sdrFeasibleSet d n :=
      (isSdrFeasible_sdrBlockMatrix_iff X' Y').mpr hXY'
    simpa only [SnlProblem.sdrZObj_sdrBlockMatrix] using h (sdrBlockMatrix X' Y') hfeas

/-- The SDR feasible set `sdrFeasibleSet d n` is convex. -/
theorem convex_sdrFeasibleSet (d n : ℕ) : Convex ℝ (sdrFeasibleSet d n) := by
  rintro Z₁ ⟨h₁₁, h₁p⟩ Z₂ ⟨h₂₁, h₂p⟩ a b ha hb hab
  refine ⟨?_, (h₁p.smul ha).add (h₂p.smul hb)⟩
  change a • Z₁.toBlocks₁₁ + b • Z₂.toBlocks₁₁ = 1
  rw [h₁₁, h₂₁, ← add_smul, hab, one_smul]

private theorem convexOn_univ_abs_of_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → ℝ) (haff : ∀ x y : E, ∀ a b : ℝ, a + b = 1 → g (a • x + b • y) = a * g x + b * g y) :
    ConvexOn ℝ Set.univ (fun x ↦ |g x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    |g (a • x + b • y)| = |a * g x + b * g y| := by rw [haff x y a b hab]
    _ ≤ |a * g x| + |b * g y| := abs_add_le _ _
    _ = a * |g x| + b * |g y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private theorem convexOn_univ_sq_of_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → ℝ) (haff : ∀ x y : E, ∀ a b : ℝ, a + b = 1 → g (a • x + b • y) = a * g x + b * g y) :
    ConvexOn ℝ Set.univ (fun x ↦ g x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [haff x y a b hab]
  have hb' : b = 1 - a := by linarith
  have hdiff : a * g x ^ 2 + b * g y ^ 2 - (a * g x + b * g y) ^ 2 =
      a * b * (g x - g y) ^ 2 := by rw [hb']; ring
  have hnn : 0 ≤ a * b * (g x - g y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private theorem sdrSensorTerm_affine {n m d : ℕ} (P : SnlProblem n m d) (e : Sym2 (Fin n))
    (Z₁ Z₂ : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) (a b : ℝ) (hab : a + b = 1) :
    sdrSensorTerm P (a • Z₁ + b • Z₂).toBlocks₂₂ e =
      a * sdrSensorTerm P Z₁.toBlocks₂₂ e + b * sdrSensorTerm P Z₂.toBlocks₂₂ e := by
  induction e using Sym2.ind with
  | _ i j =>
    have hb : b = 1 - a := by linarith
    simp only [sdrSensorTerm_mk, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hb]
    ring

private theorem sdrAnchorTerm_affine {n m d : ℕ} (P : SnlProblem n m d) (e : Fin m × Fin n)
    (Z₁ Z₂ : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) (a b : ℝ) (hab : a + b = 1) :
    sdrAnchorTerm P (a • Z₁ + b • Z₂).toBlocks₁₂ (a • Z₁ + b • Z₂).toBlocks₂₂ e =
      a * sdrAnchorTerm P Z₁.toBlocks₁₂ Z₁.toBlocks₂₂ e +
        b * sdrAnchorTerm P Z₂.toBlocks₁₂ Z₂.toBlocks₂₂ e := by
  have hb : b = 1 - a := by linarith
  have hcol : (a • Z₁ + b • Z₂).toBlocks₁₂.col e.2 =
      a • Z₁.toBlocks₁₂.col e.2 + b • Z₂.toBlocks₁₂.col e.2 := by
    ext k; simp [Matrix.toBlocks₁₂]
  rw [sdrAnchorTerm_def, sdrAnchorTerm_def, sdrAnchorTerm_def, hcol, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, hb]
  ring

private theorem convexOn_univ_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (convexOn_const (0 : ℝ) convex_univ)
  | insert i₀ s hi₀ ih =>
    have h0 := hf i₀ (Finset.mem_insert_self i₀ s)
    have hs := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact (h0.add hs).congr fun x _ ↦ by simp [Finset.sum_insert hi₀]

/-- The block-matrix SDR objective `P.sdrZObj` is convex on `Set.univ`. -/
theorem convexOn_sdrZObj {n m d : ℕ} (P : SnlProblem n m d) :
    ConvexOn ℝ Set.univ P.sdrZObj := by
  have hs : ConvexOn ℝ Set.univ
      (fun Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ ↦
        ∑ e ∈ sensorEdges P.graph, |sdrSensorTerm P Z.toBlocks₂₂ e|) :=
    convexOn_univ_finset_sum _ _ fun e _ ↦
      convexOn_univ_abs_of_affine _ (sdrSensorTerm_affine P e)
  have ha : ConvexOn ℝ Set.univ
      (fun Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ ↦
        ∑ e ∈ anchorEdges P.graph, |sdrAnchorTerm P Z.toBlocks₁₂ Z.toBlocks₂₂ e|) :=
    convexOn_univ_finset_sum _ _ fun e _ ↦
      convexOn_univ_abs_of_affine _ (sdrAnchorTerm_affine P e)
  exact (hs.add ha).congr fun _ _ ↦ rfl

/-- The block-matrix SDR objective `P.sdrZObj` is convex on `sdrFeasibleSet d n`. -/
theorem convexOn_sdrZObj_sdrFeasibleSet {n m d : ℕ} (P : SnlProblem n m d) :
    ConvexOn ℝ (sdrFeasibleSet d n) P.sdrZObj :=
  (convexOn_sdrZObj P).subset (Set.subset_univ _) (convex_sdrFeasibleSet d n)

/-- Convexity of the 1-sensor SDR feasible epigraph
`{p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ^ 2 ≤ p.2}`. -/
theorem convex_oneSensorEpigraph (d : ℕ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ^ 2 ≤ p.2} := by
  rintro ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx₁ hx₂
  change ‖a • x₁ + b • x₂‖ ^ 2 ≤ a * y₁ + b * y₂
  have htri : ‖a • x₁ + b • x₂‖ ≤ a * ‖x₁‖ + b * ‖x₂‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb' : b = 1 - a := by linarith
  have hident : a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 =
      a * b * (‖x₁‖ - ‖x₂‖) ^ 2 := by rw [hb']; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x₁‖ - ‖x₂‖))]

/-- One-sensor `(x, y)` SDR objective function
`∑_{e ∈ N_a} |‖a_{e.1}‖^2 - 2 ⟨a_{e.1}, x⟩ + y - d̃_e^2|`. -/
noncomputable def oneSensorSdrObj {m d : ℕ} (P : SnlProblem 1 m d)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ∑ e ∈ anchorEdges P.graph,
    |‖P.anchorPos e.1‖ ^ 2 - 2 * inner ℝ (P.anchorPos e.1) p.1 + p.2 - P.anchorDist e ^ 2|

/-- Definitional unfolding of `Papers.arxiv_2308_02278.oneSensorSdrObj`. -/
theorem oneSensorSdrObj_def {m d : ℕ} (P : SnlProblem 1 m d)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    oneSensorSdrObj P p = ∑ e ∈ anchorEdges P.graph,
      |‖P.anchorPos e.1‖ ^ 2 - 2 * inner ℝ (P.anchorPos e.1) p.1 + p.2 - P.anchorDist e ^ 2| := rfl

private theorem sensorEdges_eq_empty_of_one {m : ℕ} (G : SimpleGraph (Fin 1 ⊕ Fin m)) :
    sensorEdges G = ∅ := by
  ext e; simp only [Finset.notMem_empty, iff_false]; intro he
  have hnd := not_isDiag_of_mem_sensorEdges he
  induction e using Sym2.ind with
  | _ i j => exact hnd (Sym2.mk_isDiag_iff.mpr (Subsingleton.elim i j))

/-- For a 1-sensor SNL problem, `oneSensorSdrObj P (x, y)` coincides with `P.sdrZObj` on the block
matrix associated with `(x, y)`, and SDR feasibility reduces to `‖x‖ ^ 2 ≤ y`. -/
theorem sdrZObj_oneSensor_eq {m d : ℕ} (P : SnlProblem 1 m d)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    let X := sensorMatrixEquiv (fun _ : Fin 1 ↦ x)
    let Y := Matrix.of fun _ _ : Fin 1 ↦ y
    (IsSdrFeasible d 1 (sdrBlockMatrix X Y) ↔ ‖x‖ ^ 2 ≤ y) ∧
      P.sdrZObj (sdrBlockMatrix X Y) = oneSensorSdrObj P (x, y) := by
  intro X Y; refine ⟨?_, ?_⟩
  · rw [isSdrFeasible_sdrBlockMatrix_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hdiag : (Y - Xᵀ * X) 0 0 = y - ‖x‖ ^ 2 := by
      simp only [Y, X, Matrix.sub_apply, Matrix.of_apply, transpose_mul_sensorMatrixEquiv_diag]
    refine ⟨fun ⟨_, hq⟩ ↦ ?_, fun hle ↦ ?_⟩
    · have h1 := hq (fun _ : Fin 1 ↦ (1 : ℝ))
      simpa only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, one_mul, mul_one,
        hdiag, sub_nonneg] using h1
    · refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl), fun v ↦ ?_⟩
      have hv : star v ⬝ᵥ ((Y - Xᵀ * X) *ᵥ v) = (y - ‖x‖ ^ 2) * (v 0) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, hdiag]; ring
      rw [hv]; exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
  · rw [SnlProblem.sdrZObj_sdrBlockMatrix, SnlProblem.sdrXYObj_def,
      sensorEdges_eq_empty_of_one P.graph, Finset.sum_empty, zero_add, oneSensorSdrObj_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sdrAnchorTerm_eq_inner]; simp [X, Y, Subsingleton.elim e.2 0]

/-- Convexity of the 1-sensor SDR objective on `Set.univ`. -/
theorem convexOn_oneSensorSdrObj {m d : ℕ} (P : SnlProblem 1 m d) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∑ e ∈ anchorEdges P.graph,
          |‖P.anchorPos e.1‖ ^ 2 - 2 * inner ℝ (P.anchorPos e.1) p.1 +
            p.2 - P.anchorDist e ^ 2|) := by
  refine convexOn_univ_finset_sum _ _ fun e _ ↦ ?_
  refine convexOn_univ_abs_of_affine _ fun p₁ p₂ a b hab ↦ ?_
  have hb' : b = 1 - a := by linarith
  change ‖P.anchorPos e.1‖ ^ 2 - 2 * inner ℝ (P.anchorPos e.1) (a • p₁.1 + b • p₂.1) +
      (a * p₁.2 + b * p₂.2) - P.anchorDist e ^ 2 =
    a * (‖P.anchorPos e.1‖ ^ 2 - 2 * inner ℝ (P.anchorPos e.1) p₁.1 + p₁.2 - P.anchorDist e ^ 2) +
      b * (‖P.anchorPos e.1‖ ^ 2 - 2 * inner ℝ (P.anchorPos e.1) p₂.1 + p₂.2 -
        P.anchorDist e ^ 2)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hb']
  ring

/-- Convexity of the 1-sensor SDR objective on `{p | ‖p.1‖ ^ 2 ≤ p.2}`. -/
theorem convexOn_oneSensorSdrObj_epigraph {m d : ℕ} (P : SnlProblem 1 m d) :
    ConvexOn ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ^ 2 ≤ p.2} (oneSensorSdrObj P) :=
  (convexOn_oneSensorSdrObj P).subset (Set.subset_univ _) (convex_oneSensorEpigraph d)

/-- Specialization of 1-sensor SDR convexity to `threeAnchorOneSensorFramework.toSnlProblem`. -/
theorem convexOn_oneSensorSdrObj_threeAnchorOneSensor :
    ConvexOn ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ^ 2 ≤ p.2}
      (oneSensorSdrObj threeAnchorOneSensorFramework.toSnlProblem) :=
  convexOn_oneSensorSdrObj_epigraph threeAnchorOneSensorFramework.toSnlProblem

/-! ### Quadratic-form identities, standard slack SDP, and `(2, 2)` quadratic SDP -/

/-- Stacked anchor-sensor test vector `[a₀; -e_j] : Fin d ⊕ Fin n → ℝ`. -/
def sdrAnchorVec {d n : ℕ} (a₀ : EuclideanSpace ℝ (Fin d)) (j : Fin n) : Fin d ⊕ Fin n → ℝ :=
  Sum.elim a₀.ofLp (-Pi.single j 1)

/-- Definitional unfolding of `Papers.arxiv_2308_02278.sdrAnchorVec`. -/
theorem sdrAnchorVec_def {d n : ℕ} (a₀ : EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    sdrAnchorVec a₀ j = Sum.elim a₀.ofLp (-Pi.single j 1) := rfl

@[simp, grind =]
theorem sdrAnchorVec_inl {d n : ℕ} (a₀ : EuclideanSpace ℝ (Fin d)) (j : Fin n) (k : Fin d) :
    sdrAnchorVec a₀ j (Sum.inl k) = a₀ k := rfl

@[simp, grind =]
theorem sdrAnchorVec_inr {d n : ℕ} (a₀ : EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    sdrAnchorVec a₀ j (Sum.inr i) = -(Pi.single j 1 : Fin n → ℝ) i := rfl

/-- Stacked sensor-sensor test vector `[0; e_i - e_j] : Fin d ⊕ Fin n → ℝ`. -/
def sdrSensorVec {d n : ℕ} (i j : Fin n) : Fin d ⊕ Fin n → ℝ :=
  Sum.elim 0 (Pi.single i 1 - Pi.single j 1)

/-- Definitional unfolding of `Papers.arxiv_2308_02278.sdrSensorVec`. -/
theorem sdrSensorVec_def {d n : ℕ} (i j : Fin n) :
    sdrSensorVec (d := d) i j = Sum.elim (0 : Fin d → ℝ) (Pi.single i 1 - Pi.single j 1) := rfl

@[simp, grind =]
theorem sdrSensorVec_inl {d n : ℕ} (i j : Fin n) (k : Fin d) :
    sdrSensorVec (d := d) i j (Sum.inl k) = 0 := rfl

@[simp, grind =]
theorem sdrSensorVec_inr {d n : ℕ} (i j l : Fin n) :
    sdrSensorVec (d := d) i j (Sum.inr l) =
      (Pi.single i 1 : Fin n → ℝ) l - (Pi.single j 1 : Fin n → ℝ) l := rfl

private theorem elim_dotProduct_elim {d n : ℕ} (u₁ v₁ : Fin d → ℝ) (u₂ v₂ : Fin n → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Quadratic-form identity `[a_iᵀ, -e_jᵀ] Z [a_i; -e_j] - d̃_{ij}^2 = W̃_{ij}` for
`Z = sdrBlockMatrix X Y`. -/
theorem sdrAnchorVec_quadForm_sdrBlockMatrix {n m d : ℕ} (P : SnlProblem n m d)
    (X : Matrix (Fin d) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) (e : Fin m × Fin n) :
    sdrAnchorVec (P.anchorPos e.1) e.2 ⬝ᵥ
        (sdrBlockMatrix X Y *ᵥ sdrAnchorVec (P.anchorPos e.1) e.2) -
      P.anchorDist e ^ 2 = sdrAnchorTerm P X Y e := by
  rw [sdrAnchorVec_def, sdrBlockMatrix_def, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, elim_dotProduct_elim]
  simp only [Matrix.one_mulVec, Matrix.mulVec_neg, Matrix.mulVec_single_one,
    dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]
  have h1 : Pi.single e.2 (1 : ℝ) ⬝ᵥ (Xᵀ *ᵥ (P.anchorPos e.1).ofLp) =
      (P.anchorPos e.1).ofLp ⬝ᵥ X.col e.2 := by
    rw [single_dotProduct, one_mul, Matrix.mulVec]; exact dotProduct_comm _ _
  have h2 : Pi.single e.2 (1 : ℝ) ⬝ᵥ Y.col e.2 = Y e.2 e.2 := by
    rw [single_dotProduct, one_mul, Matrix.col_apply]
  rw [h1, h2, sdrAnchorTerm_def]; ring

/-- Quadratic-form identity
`[0, e_iᵀ - e_jᵀ] Z [0; e_i - e_j] - d_{ij}^2 = sdrSensorTerm P Y s(i, j)` for
`Z = sdrBlockMatrix X Y`. -/
theorem sdrSensorVec_quadForm_sdrBlockMatrix {n m d : ℕ} (P : SnlProblem n m d)
    (X : Matrix (Fin d) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    sdrSensorVec i j ⬝ᵥ (sdrBlockMatrix X Y *ᵥ sdrSensorVec i j) - P.sensorDist s(i, j) ^ 2 =
      sdrSensorTerm P Y s(i, j) := by
  rw [sdrSensorVec_def, sdrBlockMatrix_def, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, elim_dotProduct_elim]
  simp only [zero_dotProduct, zero_add, Matrix.mulVec_zero, Matrix.mulVec_sub,
    Matrix.mulVec_single_one, sub_dotProduct, dotProduct_sub, single_dotProduct, one_mul,
    Matrix.col_apply, sdrSensorTerm_mk]
  ring

/-- Symmetric specialization of `sdrSensorVec_quadForm_sdrBlockMatrix`: when `Y.IsSymm`, the
quadratic form equals `Y i i - 2 * Y i j + Y j j - P.sensorDist s(i, j) ^ 2`. -/
theorem sdrSensorVec_quadForm_sdrBlockMatrix_of_isSymm {n m d : ℕ} (P : SnlProblem n m d)
    (X : Matrix (Fin d) (Fin n) ℝ) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm)
    (i j : Fin n) :
    sdrSensorVec i j ⬝ᵥ (sdrBlockMatrix X Y *ᵥ sdrSensorVec i j) - P.sensorDist s(i, j) ^ 2 =
      Y i i - 2 * Y i j + Y j j - P.sensorDist s(i, j) ^ 2 := by
  rw [sdrSensorVec_quadForm_sdrBlockMatrix, sdrSensorTerm_mk_of_isSymm P hY]

/-- Decision variables `(Z, w⁺, w⁻, w̃⁺, w̃⁻)` of the standard slack-variable SDP formulation. -/
@[ext]
structure SdpSlackVars (n m d : ℕ) where
  /-- Block matrix variable `Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ`. -/
  Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ
  /-- Positive-part slack variables on unordered sensor-sensor pairs. -/
  sensorPosSlack : Sym2 (Fin n) → ℝ
  /-- Negative-part slack variables on unordered sensor-sensor pairs. -/
  sensorNegSlack : Sym2 (Fin n) → ℝ
  /-- Positive-part slack variables on ordered anchor-sensor pairs. -/
  anchorPosSlack : Fin m × Fin n → ℝ
  /-- Negative-part slack variables on ordered anchor-sensor pairs. -/
  anchorNegSlack : Fin m × Fin n → ℝ

/-- Componentwise zero for `SdpSlackVars`. -/
instance instZeroSdpSlackVars {n m d : ℕ} : Zero (SdpSlackVars n m d) := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- Componentwise addition for `SdpSlackVars`. -/
instance instAddSdpSlackVars {n m d : ℕ} : Add (SdpSlackVars n m d) :=
  ⟨fun u v ↦ ⟨u.Z + v.Z, u.sensorPosSlack + v.sensorPosSlack,
    u.sensorNegSlack + v.sensorNegSlack, u.anchorPosSlack + v.anchorPosSlack,
    u.anchorNegSlack + v.anchorNegSlack⟩⟩

/-- Componentwise negation for `SdpSlackVars`. -/
instance instNegSdpSlackVars {n m d : ℕ} : Neg (SdpSlackVars n m d) :=
  ⟨fun u ↦ ⟨-u.Z, -u.sensorPosSlack, -u.sensorNegSlack, -u.anchorPosSlack, -u.anchorNegSlack⟩⟩

/-- Componentwise subtraction for `SdpSlackVars`. -/
instance instSubSdpSlackVars {n m d : ℕ} : Sub (SdpSlackVars n m d) :=
  ⟨fun u v ↦ ⟨u.Z - v.Z, u.sensorPosSlack - v.sensorPosSlack,
    u.sensorNegSlack - v.sensorNegSlack, u.anchorPosSlack - v.anchorPosSlack,
    u.anchorNegSlack - v.anchorNegSlack⟩⟩

/-- Componentwise scalar multiplication for `SdpSlackVars`. -/
instance instSMulSdpSlackVars {n m d : ℕ} {R : Type*} [SMul R ℝ] :
    SMul R (SdpSlackVars n m d) :=
  ⟨fun c u ↦ ⟨c • u.Z, c • u.sensorPosSlack, c • u.sensorNegSlack, c • u.anchorPosSlack,
    c • u.anchorNegSlack⟩⟩

/-- Additive commutative group structure on `SdpSlackVars`. -/
instance instAddCommGroupSdpSlackVars {n m d : ℕ} : AddCommGroup (SdpSlackVars n m d) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> exact zero_smul ℕ _
  nsmul_succ k a := by ext <;> exact succ_nsmul _ k
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> exact zero_smul ℤ _
  zsmul_succ' k a := by ext <;> exact SubNegMonoid.zsmul_succ' k _
  zsmul_neg' k a := by ext <;> exact SubNegMonoid.zsmul_neg' k _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

/-- Real vector space structure on `SdpSlackVars`. -/
instance instModuleSdpSlackVars {n m d : ℕ} : Module ℝ (SdpSlackVars n m d) where
  one_smul a := by ext <;> exact one_smul ℝ _
  mul_smul r s a := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r a b := by ext <;> exact smul_add r _ _
  add_smul r s a := by ext <;> exact add_smul r s _
  zero_smul a := by ext <;> exact zero_smul ℝ _

/-- Feasibility predicate of the standard slack-variable SDP formulation. -/
def SnlProblem.IsSdpSlackFeasible {n m d : ℕ} (P : SnlProblem n m d)
    (v : SdpSlackVars n m d) : Prop :=
  (∀ e ∈ anchorEdges P.graph,
      sdrAnchorVec (P.anchorPos e.1) e.2 ⬝ᵥ (v.Z *ᵥ sdrAnchorVec (P.anchorPos e.1) e.2) -
        P.anchorDist e ^ 2 = v.anchorPosSlack e - v.anchorNegSlack e) ∧
    (∀ i j : Fin n, s(i, j) ∈ sensorEdges P.graph →
      sdrSensorVec i j ⬝ᵥ (v.Z *ᵥ sdrSensorVec i j) - P.sensorDist s(i, j) ^ 2 =
        v.sensorPosSlack s(i, j) - v.sensorNegSlack s(i, j)) ∧
    (∀ e ∈ sensorEdges P.graph, 0 ≤ v.sensorPosSlack e ∧ 0 ≤ v.sensorNegSlack e) ∧
    (∀ e ∈ anchorEdges P.graph, 0 ≤ v.anchorPosSlack e ∧ 0 ≤ v.anchorNegSlack e) ∧
    IsSdrFeasible d n v.Z

/-- Definitional unfolding of `SnlProblem.IsSdpSlackFeasible`. -/
theorem SnlProblem.isSdpSlackFeasible_def {n m d : ℕ} (P : SnlProblem n m d)
    (v : SdpSlackVars n m d) :
    P.IsSdpSlackFeasible v =
      ((∀ e ∈ anchorEdges P.graph,
          sdrAnchorVec (P.anchorPos e.1) e.2 ⬝ᵥ (v.Z *ᵥ sdrAnchorVec (P.anchorPos e.1) e.2) -
            P.anchorDist e ^ 2 = v.anchorPosSlack e - v.anchorNegSlack e) ∧
        (∀ i j : Fin n, s(i, j) ∈ sensorEdges P.graph →
          sdrSensorVec i j ⬝ᵥ (v.Z *ᵥ sdrSensorVec i j) - P.sensorDist s(i, j) ^ 2 =
            v.sensorPosSlack s(i, j) - v.sensorNegSlack s(i, j)) ∧
        (∀ e ∈ sensorEdges P.graph, 0 ≤ v.sensorPosSlack e ∧ 0 ≤ v.sensorNegSlack e) ∧
        (∀ e ∈ anchorEdges P.graph, 0 ≤ v.anchorPosSlack e ∧ 0 ≤ v.anchorNegSlack e) ∧
        IsSdrFeasible d n v.Z) := rfl

/-- Linear objective function `∑_{e ∈ N_x} (w_e⁺ + w_e⁻) + ∑_{e ∈ N_a} (w̃_e⁺ + w̃_e⁻)` of the
standard slack-variable SDP formulation. -/
noncomputable def SnlProblem.sdpSlackObj {n m d : ℕ} (P : SnlProblem n m d)
    (v : SdpSlackVars n m d) : ℝ :=
  ∑ e ∈ sensorEdges P.graph, (v.sensorPosSlack e + v.sensorNegSlack e) +
    ∑ e ∈ anchorEdges P.graph, (v.anchorPosSlack e + v.anchorNegSlack e)

/-- Definitional unfolding of `SnlProblem.sdpSlackObj`. -/
theorem SnlProblem.sdpSlackObj_def {n m d : ℕ} (P : SnlProblem n m d)
    (v : SdpSlackVars n m d) :
    P.sdpSlackObj v =
      ∑ e ∈ sensorEdges P.graph, (v.sensorPosSlack e + v.sensorNegSlack e) +
        ∑ e ∈ anchorEdges P.graph, (v.anchorPosSlack e + v.anchorNegSlack e) := rfl

/-- `SnlProblem.sdpSlackObj` bundled as an `ℝ`-linear functional on `SdpSlackVars n m d`. -/
noncomputable def SnlProblem.sdpSlackObjLinear {n m d : ℕ} (P : SnlProblem n m d) :
    SdpSlackVars n m d →ₗ[ℝ] ℝ where
  toFun := P.sdpSlackObj
  map_add' u v := by
    have hsum : ∀ {α : Type} (s : Finset α) (f₁ f₂ g₁ g₂ : α → ℝ),
        ∑ e ∈ s, ((f₁ e + f₂ e) + (g₁ e + g₂ e)) =
          (∑ e ∈ s, (f₁ e + g₁ e)) + ∑ e ∈ s, (f₂ e + g₂ e) := fun s f₁ f₂ g₁ g₂ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change (∑ e ∈ sensorEdges P.graph,
        ((u.sensorPosSlack e + v.sensorPosSlack e) + (u.sensorNegSlack e + v.sensorNegSlack e))) +
      (∑ e ∈ anchorEdges P.graph,
        ((u.anchorPosSlack e + v.anchorPosSlack e) + (u.anchorNegSlack e + v.anchorNegSlack e))) =
      P.sdpSlackObj u + P.sdpSlackObj v
    rw [hsum (sensorEdges P.graph) u.sensorPosSlack v.sensorPosSlack u.sensorNegSlack
        v.sensorNegSlack,
      hsum (anchorEdges P.graph) u.anchorPosSlack v.anchorPosSlack u.anchorNegSlack
        v.anchorNegSlack,
      SnlProblem.sdpSlackObj_def, SnlProblem.sdpSlackObj_def]
    ring
  map_smul' c u := by
    change (∑ e ∈ sensorEdges P.graph, (c * u.sensorPosSlack e + c * u.sensorNegSlack e)) +
      (∑ e ∈ anchorEdges P.graph, (c * u.anchorPosSlack e + c * u.anchorNegSlack e)) =
      c * P.sdpSlackObj u
    rw [SnlProblem.sdpSlackObj_def, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ (mul_add _ _ _).symm

@[simp]
theorem SnlProblem.sdpSlackObjLinear_apply {n m d : ℕ} (P : SnlProblem n m d)
    (v : SdpSlackVars n m d) : P.sdpSlackObjLinear v = P.sdpSlackObj v := rfl

/-- Convexity of the feasible set `{v | P.IsSdpSlackFeasible v}` of the slack-variable SDP. -/
theorem convex_sdpSlackFeasibleSet {n m d : ℕ} (P : SnlProblem n m d) :
    Convex ℝ {v : SdpSlackVars n m d | P.IsSdpSlackFeasible v} := by
  rintro u ⟨hu_anc, hu_sen, hu_snn, hu_ann, huZ⟩ v ⟨hv_anc, hv_sen, hv_snn, hv_ann, hvZ⟩
    a b ha hb hab
  have hb' : b = 1 - a := by linarith
  have hquad : ∀ (w : Fin d ⊕ Fin n → ℝ) (c pos₁ neg₁ pos₂ neg₂ : ℝ),
      w ⬝ᵥ (u.Z *ᵥ w) - c = pos₁ - neg₁ → w ⬝ᵥ (v.Z *ᵥ w) - c = pos₂ - neg₂ →
      w ⬝ᵥ ((a • u.Z + b • v.Z) *ᵥ w) - c = (a * pos₁ + b * pos₂) - (a * neg₁ + b * neg₂) := by
    intro w c pos₁ neg₁ pos₂ neg₂ h1 h2
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hb']
    linear_combination a * h1 + (1 - a) * h2
  refine ⟨fun e he ↦ hquad _ _ _ _ _ _ (hu_anc e he) (hv_anc e he),
    fun i j hij ↦ hquad _ _ _ _ _ _ (hu_sen i j hij) (hv_sen i j hij),
    fun e he ↦ ⟨add_nonneg (mul_nonneg ha (hu_snn e he).1) (mul_nonneg hb (hv_snn e he).1),
      add_nonneg (mul_nonneg ha (hu_snn e he).2) (mul_nonneg hb (hv_snn e he).2)⟩,
    fun e he ↦ ⟨add_nonneg (mul_nonneg ha (hu_ann e he).1) (mul_nonneg hb (hv_ann e he).1),
      add_nonneg (mul_nonneg ha (hu_ann e he).2) (mul_nonneg hb (hv_ann e he).2)⟩,
    convex_sdrFeasibleSet d n huZ hvZ ha hb hab⟩

/-- Convexity of the linear slack-SDP objective `P.sdpSlackObj` on `Set.univ`. -/
theorem convexOn_sdpSlackObj {n m d : ℕ} (P : SnlProblem n m d) :
    ConvexOn ℝ Set.univ P.sdpSlackObj :=
  (P.sdpSlackObjLinear.convexOn convex_univ).congr fun _ _ ↦ rfl

/-- Every feasible point `v` of the slack-variable SDP projects to an SDR-feasible matrix `v.Z`
with `P.sdrZObj v.Z ≤ P.sdpSlackObj v`. -/
theorem SnlProblem.sdrZObj_le_sdpSlackObj {n m d : ℕ} (P : SnlProblem n m d)
    {v : SdpSlackVars n m d} (hv : P.IsSdpSlackFeasible v) :
    IsSdrFeasible d n v.Z ∧ P.sdrZObj v.Z ≤ P.sdpSlackObj v := by
  rcases hv with ⟨h_anc, h_sen, h_snn, h_ann, hZ⟩
  have hZ_blk : v.Z = sdrBlockMatrix v.Z.toBlocks₁₂ v.Z.toBlocks₂₂ :=
    hZ.sdrBlockMatrix_toBlocks.symm
  have habs : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → |p - q| ≤ p + q := fun p q hp hq ↦
    (abs_sub p q).trans_eq (by rw [abs_of_nonneg hp, abs_of_nonneg hq])
  refine ⟨hZ, ?_⟩
  rw [SnlProblem.sdrZObj_def, SnlProblem.sdrXYObj_def, SnlProblem.sdpSlackObj_def]
  refine add_le_add (Finset.sum_le_sum fun e he ↦ ?_) (Finset.sum_le_sum fun e he ↦ ?_)
  · induction e using Sym2.ind with
    | _ i j =>
      have heq := h_sen i j he
      rw [hZ_blk, sdrSensorVec_quadForm_sdrBlockMatrix] at heq
      rw [heq]; exact habs _ _ (h_snn s(i, j) he).1 (h_snn s(i, j) he).2
  · have heq := h_anc e he
    rw [hZ_blk, sdrAnchorVec_quadForm_sdrBlockMatrix] at heq
    rw [heq]; exact habs _ _ (h_ann e he).1 (h_ann e he).2

/-- Canonical positive/negative part slack assignment `(w⁺, w⁻) = (max(W, 0), -min(W, 0))` lifting
a block matrix `Z` to `SdpSlackVars n m d`. -/
def SnlProblem.toSdpSlackVars {n m d : ℕ} (P : SnlProblem n m d)
    (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) : SdpSlackVars n m d where
  Z := Z
  sensorPosSlack e := max (sdrSensorTerm P Z.toBlocks₂₂ e) 0
  sensorNegSlack e := -min (sdrSensorTerm P Z.toBlocks₂₂ e) 0
  anchorPosSlack e := max (sdrAnchorTerm P Z.toBlocks₁₂ Z.toBlocks₂₂ e) 0
  anchorNegSlack e := -min (sdrAnchorTerm P Z.toBlocks₁₂ Z.toBlocks₂₂ e) 0

@[simp]
theorem SnlProblem.toSdpSlackVars_Z {n m d : ℕ} (P : SnlProblem n m d)
    (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) : (P.toSdpSlackVars Z).Z = Z := rfl

private theorem max_zero_sub_neg_min_zero (w : ℝ) : max w 0 - -min w 0 = w := by
  rcases le_total 0 w with hw | hw <;> [rw [max_eq_left hw, min_eq_right hw];
    rw [max_eq_right hw, min_eq_left hw]] <;> ring

private theorem max_zero_add_neg_min_zero (w : ℝ) : max w 0 + -min w 0 = |w| := by
  rcases le_total 0 w with hw | hw
  · rw [max_eq_left hw, min_eq_right hw, abs_of_nonneg hw]; ring
  · rw [max_eq_right hw, min_eq_left hw, abs_of_nonpos hw]; ring

/-- For every SDR-feasible matrix `Z`, `P.toSdpSlackVars Z` is slack-SDP feasible and attains the
exact objective value `P.sdrZObj Z`. -/
theorem SnlProblem.sdpSlackObj_toSdpSlackVars {n m d : ℕ} (P : SnlProblem n m d)
    {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ} (hZ : IsSdrFeasible d n Z) :
    P.IsSdpSlackFeasible (P.toSdpSlackVars Z) ∧
      P.sdpSlackObj (P.toSdpSlackVars Z) = P.sdrZObj Z := by
  have hZ_blk : Z = sdrBlockMatrix Z.toBlocks₁₂ Z.toBlocks₂₂ := hZ.sdrBlockMatrix_toBlocks.symm
  refine ⟨⟨fun e _ ↦ ?_, fun i j _ ↦ ?_,
    fun _ _ ↦ ⟨le_max_right _ _, neg_nonneg.mpr (min_le_right _ _)⟩,
    fun _ _ ↦ ⟨le_max_right _ _, neg_nonneg.mpr (min_le_right _ _)⟩, hZ⟩, ?_⟩
  · change sdrAnchorVec (P.anchorPos e.1) e.2 ⬝ᵥ (Z *ᵥ sdrAnchorVec (P.anchorPos e.1) e.2) -
        P.anchorDist e ^ 2 = max (sdrAnchorTerm P Z.toBlocks₁₂ Z.toBlocks₂₂ e) 0 -
          -min (sdrAnchorTerm P Z.toBlocks₁₂ Z.toBlocks₂₂ e) 0
    rw [max_zero_sub_neg_min_zero]; conv_lhs => rw [hZ_blk]
    exact sdrAnchorVec_quadForm_sdrBlockMatrix P Z.toBlocks₁₂ Z.toBlocks₂₂ e
  · change sdrSensorVec i j ⬝ᵥ (Z *ᵥ sdrSensorVec i j) - P.sensorDist s(i, j) ^ 2 =
        max (sdrSensorTerm P Z.toBlocks₂₂ s(i, j)) 0 -
          -min (sdrSensorTerm P Z.toBlocks₂₂ s(i, j)) 0
    rw [max_zero_sub_neg_min_zero]; conv_lhs => rw [hZ_blk]
    exact sdrSensorVec_quadForm_sdrBlockMatrix P Z.toBlocks₁₂ Z.toBlocks₂₂ i j
  · rw [SnlProblem.sdpSlackObj_def, SnlProblem.sdrZObj_def, SnlProblem.sdrXYObj_def]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ max_zero_add_neg_min_zero _

/-- Equivalence between minimizing `P.sdrZObj` over `sdrFeasibleSet d n` and minimizing
`P.sdpSlackObj` over `{v | P.IsSdpSlackFeasible v}` via `P.toSdpSlackVars`. -/
theorem SnlProblem.isMinOn_sdrZObj_iff_toSdpSlackVars {n m d : ℕ} (P : SnlProblem n m d)
    {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ} (hZ : IsSdrFeasible d n Z) :
    IsMinOn P.sdrZObj (sdrFeasibleSet d n) Z ↔
      IsMinOn P.sdpSlackObj {v | P.IsSdpSlackFeasible v} (P.toSdpSlackVars Z) := by
  have ⟨hfeasZ, hvalZ⟩ := P.sdpSlackObj_toSdpSlackVars hZ
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun h v hv ↦ ?_, fun h Z' hZ' ↦ ?_⟩
  · have ⟨hvZ, hle⟩ := P.sdrZObj_le_sdpSlackObj hv
    rw [hvalZ]; exact (h v.Z hvZ).trans hle
  · have ⟨hfeasZ', hvalZ'⟩ := P.sdpSlackObj_toSdpSlackVars hZ'
    have hineq := h (P.toSdpSlackVars Z') hfeasZ'
    rwa [hvalZ, hvalZ'] at hineq

/-- Convex quadratic SDP objective corresponding to `(b, c) = (2, 2)`:
`∑_{e ∈ N_x} (sdrSensorTerm P Z₂₂ e)^2 + ∑_{e ∈ N_a} (sdrAnchorTerm P Z₁₂ Z₂₂ e)^2`. -/
noncomputable def SnlProblem.sdrZQuadObj {n m d : ℕ} (P : SnlProblem n m d)
    (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) : ℝ :=
  ∑ e ∈ sensorEdges P.graph, sdrSensorTerm P Z.toBlocks₂₂ e ^ 2 +
    ∑ e ∈ anchorEdges P.graph, sdrAnchorTerm P Z.toBlocks₁₂ Z.toBlocks₂₂ e ^ 2

/-- Definitional unfolding of `SnlProblem.sdrZQuadObj`. -/
theorem SnlProblem.sdrZQuadObj_def {n m d : ℕ} (P : SnlProblem n m d)
    (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) :
    P.sdrZQuadObj Z =
      ∑ e ∈ sensorEdges P.graph, sdrSensorTerm P Z.toBlocks₂₂ e ^ 2 +
        ∑ e ∈ anchorEdges P.graph, sdrAnchorTerm P Z.toBlocks₁₂ Z.toBlocks₂₂ e ^ 2 := rfl

/-- Convexity of the `(2, 2)` quadratic SDP objective `P.sdrZQuadObj` on `Set.univ`. -/
theorem convexOn_sdrZQuadObj {n m d : ℕ} (P : SnlProblem n m d) :
    ConvexOn ℝ Set.univ P.sdrZQuadObj := by
  have hs := convexOn_univ_finset_sum (sensorEdges P.graph)
    (fun e (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) ↦ sdrSensorTerm P Z.toBlocks₂₂ e ^ 2)
    fun e _ ↦ convexOn_univ_sq_of_affine _ (sdrSensorTerm_affine P e)
  have ha := convexOn_univ_finset_sum (anchorEdges P.graph)
    (fun e (Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) ↦
      sdrAnchorTerm P Z.toBlocks₁₂ Z.toBlocks₂₂ e ^ 2)
    fun e _ ↦ convexOn_univ_sq_of_affine _ (sdrAnchorTerm_affine P e)
  exact (hs.add ha).congr fun _ _ ↦ rfl

/-- Evaluating `P.sdrZQuadObj` on the Gram block matrix of a configuration `x` recovers the
`(2, 2)` polynomial SNL loss `P.snlLoss 2 2 x`. -/
theorem sdrZQuadObj_gram_eq_snlLoss_two_two {n m d : ℕ} (P : SnlProblem n m d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    P.sdrZQuadObj (sdrBlockMatrix (sensorMatrixEquiv x)
      ((sensorMatrixEquiv x)ᵀ * sensorMatrixEquiv x)) = P.snlLoss 2 2 x := by
  have hY := isSymm_transpose_mul_self_rect (sensorMatrixEquiv x)
  rw [SnlProblem.sdrZQuadObj_def, SnlProblem.snlLoss_def]
  simp only [sdrBlockMatrix_toBlocks₁₂, sdrBlockMatrix_toBlocks₂₂]
  have hpow2 : ∀ t : ℝ, t ^ (2 : ℝ) = t ^ 2 := fun t ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      rw [hpow2, sq_abs, hpow2, hpow2, sdrSensorTerm_mk_of_isSymm P hY, sym2Dist_mk,
        norm_sensor_sub_sensor_sq_eq]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hpow2, sq_abs, hpow2, hpow2, sdrAnchorTerm_def,
      norm_anchor_sub_sensor_sq_eq_dotProduct]

/-! ### Solution-matrix rank, `(d + n)`-dimensional lift, and exact recovery -/

private theorem rank_fromBlocks_one_zero_zero {d n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 S).rank = d + S.rank := by
  let M := Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 S
  let e : ((Fin d → ℝ) × LinearMap.range S.mulVecLin) ≃ₗ[ℝ] LinearMap.range M.mulVecLin :=
    { toFun := fun p ↦ ⟨Sum.elim p.1 p.2.1, by
        rcases p.2 with ⟨_, u₂, rfl⟩
        exact ⟨Sum.elim p.1 u₂, by simp [M, Matrix.fromBlocks_mulVec]⟩⟩
      map_add' := fun p q ↦ by ext idx; cases idx <;> simp
      map_smul' := fun c p ↦ by ext idx; cases idx <;> simp
      invFun := fun w ↦ (w.1 ∘ Sum.inl, ⟨w.1 ∘ Sum.inr, by
        rcases w with ⟨_, u, rfl⟩
        exact ⟨u ∘ Sum.inr, by rw [← Sum.elim_comp_inl_inr u]; simp [M, Matrix.fromBlocks_mulVec]⟩⟩)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun w ↦ by ext idx; cases idx <;> simp }
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) =
    d + Module.finrank ℝ (LinearMap.range S.mulVecLin)
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

private theorem matrix_rank_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.rank = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Matrix.rank_zero⟩
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin :=
    LinearMap.mem_range_self A.mulVecLin (Pi.single j 1)
  rw [hbot, Submodule.mem_bot] at hmem
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using congr_fun hmem i

/-- Block Gaussian elimination formula for the rank of `sdrBlockMatrix X Y`:
`(sdrBlockMatrix X Y).rank = d + (Y - Xᵀ * X).rank`. -/
theorem rank_sdrBlockMatrix {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    (sdrBlockMatrix X Y).rank = d + (Y - Xᵀ * X).rank := by
  let L : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 (-Xᵀ) 1
  let R : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ := Matrix.fromBlocks 1 (-X) 0 1
  have hL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp <| by
    simp [L, Matrix.isUnit_fromBlocks_zero₁₂]
  have hR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp <| by
    simp [R, Matrix.isUnit_fromBlocks_zero₂₁]
  have helim : L * sdrBlockMatrix X Y * R = Matrix.fromBlocks 1 0 0 (Y - Xᵀ * X) := by
    simp [L, R, sdrBlockMatrix_def, Matrix.fromBlocks_multiply, sub_eq_add_neg, add_comm]
  calc
    (sdrBlockMatrix X Y).rank = (L * sdrBlockMatrix X Y).rank :=
      (Matrix.rank_mul_eq_right_of_isUnit_det L (sdrBlockMatrix X Y) hL).symm
    _ = (L * sdrBlockMatrix X Y * R).rank :=
      (Matrix.rank_mul_eq_left_of_isUnit_det R (L * sdrBlockMatrix X Y) hR).symm
    _ = (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (Y - Xᵀ * X)).rank := by rw [helim]
    _ = d + (Y - Xᵀ * X).rank := rank_fromBlocks_one_zero_zero (Y - Xᵀ * X)

/-- Lower bound `d ≤ (sdrBlockMatrix X Y).rank`. -/
theorem le_rank_sdrBlockMatrix {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) : d ≤ (sdrBlockMatrix X Y).rank := by
  rw [rank_sdrBlockMatrix]; exact Nat.le_add_right d _

/-- `sdrBlockMatrix X Y` has rank `d` if and only if `Y = Xᵀ * X`. -/
theorem rank_sdrBlockMatrix_eq_iff {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    (sdrBlockMatrix X Y).rank = d ↔ Y = Xᵀ * X := by
  rw [rank_sdrBlockMatrix, Nat.add_eq_left, matrix_rank_eq_zero_iff, sub_eq_zero]

/-- Rank formula for any SDR-feasible matrix `Z`:
`Z.rank = d + (Z.toBlocks₂₂ - Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂).rank`. -/
theorem IsSdrFeasible.rank_eq {d n : ℕ} {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ}
    (hZ : IsSdrFeasible d n Z) :
    Z.rank = d + (Z.toBlocks₂₂ - Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂).rank := by
  conv_lhs => rw [← hZ.sdrBlockMatrix_toBlocks]
  exact rank_sdrBlockMatrix Z.toBlocks₁₂ Z.toBlocks₂₂

/-- Every SDR-feasible matrix `Z` satisfies `Z.rank = d` iff
`Z.toBlocks₂₂ = Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂`. -/
theorem IsSdrFeasible.rank_eq_iff {d n : ℕ} {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ}
    (hZ : IsSdrFeasible d n Z) :
    Z.rank = d ↔ Z.toBlocks₂₂ = Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂ := by
  conv_lhs => rw [← hZ.sdrBlockMatrix_toBlocks]
  exact rank_sdrBlockMatrix_eq_iff Z.toBlocks₁₂ Z.toBlocks₂₂

/-- If `Z ∈ sdrFeasibleSet d n` satisfies `Z.rank = d` and `P.sdrZObj Z = 0`, then its top-right
block `Z.toBlocks₁₂` yields an exact `d`-dimensional SNL solution. -/
theorem isSnlSolution_of_sdrFeasible_of_rank_eq {n m d : ℕ} (P : SnlProblem n m d)
    {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ} (hZ : Z ∈ sdrFeasibleSet d n)
    (hrank : Z.rank = d) (hobj : P.sdrZObj Z = 0) :
    P.IsSnlSolution (sensorMatrixEquiv.symm Z.toBlocks₁₂) := by
  have hY : Z.toBlocks₂₂ = Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂ := hZ.rank_eq_iff.mp hrank
  let x := sensorMatrixEquiv.symm Z.toBlocks₁₂
  have hX : Z.toBlocks₁₂ = sensorMatrixEquiv x :=
    (sensorMatrixEquiv.apply_symm_apply Z.toBlocks₁₂).symm
  rw [SnlProblem.sdrZObj_def, hY, hX, sdrXYObj_gram_eq_snlLossTwoOne,
    ← P.snlLoss_two_one_eq] at hobj
  exact (P.snlLoss_eq_zero_iff_isSnlSolution (by norm_num) (by norm_num) x).mp hobj

/-- Stack a `d × n` top coordinate block `X` and an `n × n` bottom block `X₂` into an `n`-tuple of
sensor positions in `EuclideanSpace ℝ (Fin (d + n))`, corresponding to `[X; X₂]`. -/
def stackSensorMatrices {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (X₂ : Matrix (Fin n) (Fin n) ℝ) : Fin n → EuclideanSpace ℝ (Fin (d + n)) :=
  fun j ↦ WithLp.toLp 2 (Sum.elim (fun k ↦ X k j) (fun l ↦ X₂ l j) ∘ finSumFinEquiv.symm)

@[simp]
theorem stackSensorMatrices_apply_castAdd {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (X₂ : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (k : Fin d) :
    stackSensorMatrices X X₂ j (Fin.castAdd n k) = X k j := by
  rw [← finSumFinEquiv_apply_left]; simp [stackSensorMatrices]

@[simp]
theorem stackSensorMatrices_apply_natAdd {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (X₂ : Matrix (Fin n) (Fin n) ℝ) (j l : Fin n) :
    stackSensorMatrices X X₂ j (Fin.natAdd d l) = X₂ l j := by
  rw [← finSumFinEquiv_apply_right]; simp [stackSensorMatrices]

private theorem inner_stackSensorMatrices {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (X₂ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    inner ℝ (stackSensorMatrices X X₂ i) (stackSensorMatrices X X₂ j) =
      (Xᵀ * X + X₂ᵀ * X₂) i j := by
  rw [euclidean_inner_eq_sum, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; simp

private theorem inner_embedDim_stackSensorMatrices {d n : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin d) (Fin n) ℝ) (X₂ : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    inner ℝ (embedDim (Nat.le_add_right d n) a₀) (stackSensorMatrices X X₂ j) =
      a₀.ofLp ⬝ᵥ X.col j := by
  rw [euclidean_inner_eq_sum, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hright : ∑ l : Fin n,
      embedDim (Nat.le_add_right d n) a₀ (finSumFinEquiv (Sum.inr l : Fin d ⊕ Fin n)) *
        stackSensorMatrices X X₂ j (finSumFinEquiv (Sum.inr l : Fin d ⊕ Fin n)) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hle : d ≤ ((finSumFinEquiv (Sum.inr l : Fin d ⊕ Fin n)) : ℕ) := by
      simp [finSumFinEquiv_apply_right]
    rw [embedDim_apply_of_le (Nat.le_add_right d n) a₀ hle, zero_mul]
  rw [hright, add_zero, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : Fin.castAdd n k = Fin.castLE (Nat.le_add_right d n) k := rfl
  rw [finSumFinEquiv_apply_left, stackSensorMatrices_apply_castAdd, hcast, embedDim_apply_castLE]
  rfl

/-- Evaluating the `(d + n)`-dimensional augmented `(2, 1)` SNL loss on `stackSensorMatrices X X₂`
recovers `P.sdrXYObj X (Xᵀ * X + X₂ᵀ * X₂)`. -/
theorem snlLossTwoOne_augmentDim_stackSensorMatrices {n m d : ℕ} (P : SnlProblem n m d)
    (X : Matrix (Fin d) (Fin n) ℝ) (X₂ : Matrix (Fin n) (Fin n) ℝ) :
    (P.augmentDim (Nat.le_add_right d n)).snlLossTwoOne (stackSensorMatrices X X₂) =
      P.sdrXYObj X (Xᵀ * X + X₂ᵀ * X₂) := by
  have hY : (Xᵀ * X + X₂ᵀ * X₂).IsSymm :=
    (isSymm_transpose_mul_self_rect X).add (isSymm_transpose_mul_self_rect X₂)
  rw [SnlProblem.snlLossTwoOne_def, SnlProblem.sdrXYObj_def]
  simp only [SnlProblem.augmentDim_graph, SnlProblem.augmentDim_sensorDist,
    SnlProblem.augmentDim_anchorPos, SnlProblem.augmentDim_anchorDist]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      rw [sym2Dist_mk, sdrSensorTerm_mk_of_isSymm P hY, norm_sub_sq_real,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_stackSensorMatrices, inner_stackSensorMatrices, inner_stackSensorMatrices]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have ha_norm : ‖embedDim (Nat.le_add_right d n) (P.anchorPos e.1)‖ ^ 2 =
        (P.anchorPos e.1).ofLp ⬝ᵥ (P.anchorPos e.1).ofLp := by
      rw [(embedDim (Nat.le_add_right d n)).norm_map, ← real_inner_self_eq_norm_sq,
        euclidean_inner_eq_dotProduct]
    rw [norm_sub_sq_real, ha_norm, inner_embedDim_stackSensorMatrices,
      ← real_inner_self_eq_norm_sq (stackSensorMatrices X X₂ e.2),
      inner_stackSensorMatrices, sdrAnchorTerm_def]

/-- Higher-dimensional `(d + n)` lift of any SDR-feasible matrix `Z`: there exists
`X₂ : Matrix (Fin n) (Fin n) ℝ` (with `X₂ ≠ 0 ↔ Z.rank ≠ d`) such that
`X₂ᵀ * X₂ = Z.toBlocks₂₂ - Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂`, and stacking `(Z.toBlocks₁₂; X₂)` gives
`(P.augmentDim (Nat.le_add_right d n)).snlLossTwoOne x̃ = P.sdrZObj Z` (so `P.sdrZObj Z = 0` iff
`x̃` solves the `(d + n)`-dimensional SNL problem). -/
theorem exists_highDim_lift_of_mem_sdrFeasibleSet {n m d : ℕ} (P : SnlProblem n m d)
    {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ} (hZ : Z ∈ sdrFeasibleSet d n) :
    ∃ X₂ : Matrix (Fin n) (Fin n) ℝ,
      X₂ᵀ * X₂ = Z.toBlocks₂₂ - Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂ ∧
      (X₂ ≠ 0 ↔ Z.rank ≠ d) ∧
      (P.augmentDim (Nat.le_add_right d n)).snlLossTwoOne
        (stackSensorMatrices Z.toBlocks₁₂ X₂) = P.sdrZObj Z ∧
      (P.sdrZObj Z = 0 ↔
        (P.augmentDim (Nat.le_add_right d n)).IsSnlSolution
          (stackSensorMatrices Z.toBlocks₁₂ X₂)) := by
  open scoped MatrixOrder in
  have hS : (Z.toBlocks₂₂ - Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂).PosSemidef :=
    (isSdrFeasible_sdrBlockMatrix_iff Z.toBlocks₁₂ Z.toBlocks₂₂).mp
      (hZ.sdrBlockMatrix_toBlocks.symm ▸ hZ)
  open scoped MatrixOrder in
  obtain ⟨X₂, hX₂⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  have hX₂_eq : X₂ᵀ * X₂ = Z.toBlocks₂₂ - Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂ := by
    simpa [Matrix.star_eq_conjTranspose] using hX₂.symm
  have hY : Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂ + X₂ᵀ * X₂ = Z.toBlocks₂₂ := by
    rw [hX₂_eq, add_sub_cancel]
  have hzero_iff : X₂ = 0 ↔ Z.rank = d := by
    rw [hZ.rank_eq_iff, ← sub_eq_zero (a := Z.toBlocks₂₂), ← hX₂_eq]
    constructor
    · rintro rfl; simp
    · intro h0
      have htr : (X₂ᴴ * X₂).trace = 0 := by simpa using congrArg Matrix.trace h0
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr
  have hloss : (P.augmentDim (Nat.le_add_right d n)).snlLossTwoOne
      (stackSensorMatrices Z.toBlocks₁₂ X₂) = P.sdrZObj Z := by
    rw [snlLossTwoOne_augmentDim_stackSensorMatrices, hY, SnlProblem.sdrZObj_def]
  refine ⟨X₂, hX₂_eq, not_iff_not.mpr hzero_iff, hloss, ?_⟩
  rw [← hloss, ← (P.augmentDim (Nat.le_add_right d n)).snlLoss_two_one_eq,
    (P.augmentDim (Nat.le_add_right d n)).snlLoss_eq_zero_iff_isSnlSolution
      (by norm_num) (by norm_num)]

/-- The ground-truth block matrix `Z₀ = [I_d, X; Xᵀ, Xᵀ X]` associated with a framework `F`. -/
def SnlFramework.trueSdrMatrix {n m d : ℕ} (F : SnlFramework n m d) :
    Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ :=
  sdrBlockMatrix (sensorMatrixEquiv F.sensorPos)
    ((sensorMatrixEquiv F.sensorPos)ᵀ * sensorMatrixEquiv F.sensorPos)

/-- Definitional unfolding of `SnlFramework.trueSdrMatrix`. -/
theorem SnlFramework.trueSdrMatrix_def {n m d : ℕ} (F : SnlFramework n m d) :
    F.trueSdrMatrix =
      sdrBlockMatrix (sensorMatrixEquiv F.sensorPos)
        ((sensorMatrixEquiv F.sensorPos)ᵀ * sensorMatrixEquiv F.sensorPos) := rfl

/-- `F.trueSdrMatrix` belongs to `sdrFeasibleSet d n`, achieves `sdrZObj = 0`, has rank `d`, and
is a global minimizer of `F.toSnlProblem.sdrZObj` on `sdrFeasibleSet d n`. -/
theorem SnlFramework.isMinOn_sdrZObj_trueSdrMatrix {n m d : ℕ} (F : SnlFramework n m d) :
    F.trueSdrMatrix ∈ sdrFeasibleSet d n ∧
      F.toSnlProblem.sdrZObj F.trueSdrMatrix = 0 ∧
      F.trueSdrMatrix.rank = d ∧
      IsMinOn F.toSnlProblem.sdrZObj (sdrFeasibleSet d n) F.trueSdrMatrix := by
  have hfeas : F.trueSdrMatrix ∈ sdrFeasibleSet d n := by
    rw [SnlFramework.trueSdrMatrix_def, mem_sdrFeasibleSet_iff, isSdrFeasible_sdrBlockMatrix_iff,
      sub_self]
    exact Matrix.PosSemidef.zero
  have hobj : F.toSnlProblem.sdrZObj F.trueSdrMatrix = 0 := by
    rw [SnlFramework.trueSdrMatrix_def, SnlProblem.sdrZObj_sdrBlockMatrix,
      sdrXYObj_gram_eq_snlLossTwoOne, ← F.toSnlProblem.snlLoss_two_one_eq, ← F.loss_def]
    exact F.loss_sensorPos_eq_zero 2 (by norm_num)
  have hrank : F.trueSdrMatrix.rank = d := by
    rw [SnlFramework.trueSdrMatrix_def, rank_sdrBlockMatrix_eq_iff]
  exact ⟨hfeas, hobj, hrank, isMinOn_iff.mpr fun Z _ ↦ hobj.symm ▸ F.toSnlProblem.sdrZObj_nonneg Z⟩

/-- Exact-recovery characterization of universal rigidity (So–Ye): a framework `F` is universally
rigid if and only if `F.trueSdrMatrix` is the unique matrix in `sdrFeasibleSet d n` with
`F.toSnlProblem.sdrZObj Z = 0`. -/
theorem SnlFramework.isUniversallyRigid_iff_sdrZObj_eq_zero {n m d : ℕ}
    (F : SnlFramework n m d) :
    F.IsUniversallyRigid ↔
      ∀ Z ∈ sdrFeasibleSet d n, F.toSnlProblem.sdrZObj Z = 0 → Z = F.trueSdrMatrix := by
  rw [SnlFramework.isUniversallyRigid_iff]
  constructor
  · intro hur Z hZ hobj
    obtain ⟨X₂, hX₂_eq, _, _, hsol_iff⟩ :=
      exists_highDim_lift_of_mem_sdrFeasibleSet F.toSnlProblem hZ
    have hx := hur (d + n) (Nat.le_add_right d n)
      (stackSensorMatrices Z.toBlocks₁₂ X₂) (hsol_iff.mp hobj)
    have hX : Z.toBlocks₁₂ = sensorMatrixEquiv F.sensorPos := by
      ext k j
      have hkj := congr_arg (fun f : Fin n → EuclideanSpace ℝ (Fin (d + n)) ↦
        f j (Fin.castAdd n k)) hx
      have hcast : Fin.castAdd n k = Fin.castLE (Nat.le_add_right d n) k := rfl
      simpa only [stackSensorMatrices_apply_castAdd, hcast, embedDim_apply_castLE,
        sensorMatrixEquiv_apply] using hkj
    have hX₂ : X₂ = 0 := by
      ext l j
      have hlj := congr_arg (fun f : Fin n → EuclideanSpace ℝ (Fin (d + n)) ↦
        f j (Fin.natAdd d l)) hx
      have hle : d ≤ (Fin.natAdd d l : ℕ) := by simp
      simpa only [stackSensorMatrices_apply_natAdd,
        embedDim_apply_of_le (Nat.le_add_right d n) (F.sensorPos j) hle,
        Matrix.zero_apply] using hlj
    have hY : Z.toBlocks₂₂ =
        (sensorMatrixEquiv F.sensorPos)ᵀ * sensorMatrixEquiv F.sensorPos := by
      have hsub : Z.toBlocks₂₂ - Z.toBlocks₁₂ᵀ * Z.toBlocks₁₂ = 0 := by
        rw [← hX₂_eq, hX₂, Matrix.mul_zero]
      rw [sub_eq_zero.mp hsub, hX]
    rw [← hZ.sdrBlockMatrix_toBlocks, hX, hY, SnlFramework.trueSdrMatrix_def]
  · intro huniq d' hd x hx
    let u : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ projectDim hd (x j)
    let X : Matrix (Fin d) (Fin n) ℝ := sensorMatrixEquiv u
    let B : Matrix {idx : Fin d' // d ≤ (idx : ℕ)} (Fin n) ℝ := Matrix.of fun idx j ↦ x j idx.1
    let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ inner ℝ (x i) (x j)
    have hsplit : ∀ f : Fin d' → ℝ, ∑ idx : Fin d', f idx =
        (∑ k : Fin d, f (Fin.castLE hd k)) + ∑ idx : {idx : Fin d' // d ≤ (idx : ℕ)}, f idx.1 := by
      intro f; classical
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin d' ↦ ↑i < d)]
      congr 1
      · exact Finset.sum_bij (fun idx hidx ↦ ⟨idx.1, (Finset.mem_filter.mp hidx).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ hab ↦ Fin.ext (congr_arg (Fin.val : Fin d → ℕ) hab))
          (fun k _ ↦ ⟨Fin.castLE hd k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
            by ext; rfl⟩) (fun _ _ ↦ rfl)
      · simp only [not_lt]
        exact Finset.sum_bij (fun idx hidx ↦ ⟨idx, (Finset.mem_filter.mp hidx).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ congr_arg Subtype.val hab)
          (fun idx _ ↦ ⟨idx.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
    have hY_eq : Y = Xᵀ * X + Bᵀ * B := by
      ext i j
      simp only [Y, Matrix.of_apply, euclidean_inner_eq_sum, hsplit, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, X, B, sensorMatrixEquiv_apply, u,
        projectDim_apply]
    have hY_sub : Y - Xᵀ * X = Bᴴ * B := by rw [hY_eq, add_sub_cancel_left]; rfl
    have hZ_feas : sdrBlockMatrix X Y ∈ sdrFeasibleSet d n := by
      rw [mem_sdrFeasibleSet_iff, isSdrFeasible_sdrBlockMatrix_iff, hY_sub]
      exact Matrix.posSemidef_conjTranspose_mul_self B
    have hY_symm : Y.IsSymm := by ext i j; simp [Y, real_inner_comm]
    have hobj : F.toSnlProblem.sdrZObj (sdrBlockMatrix X Y) =
        (F.toSnlProblem.augmentDim hd).snlLossTwoOne x := by
      rw [SnlProblem.sdrZObj_sdrBlockMatrix, SnlProblem.sdrXYObj_def, SnlProblem.snlLossTwoOne_def]
      simp only [SnlProblem.augmentDim_graph, SnlProblem.augmentDim_sensorDist,
        SnlProblem.augmentDim_anchorPos, SnlProblem.augmentDim_anchorDist]
      congr 1
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ i j =>
          rw [sdrSensorTerm_mk_of_isSymm _ hY_symm, sym2Dist_mk, norm_sub_sq_real,
            ← real_inner_self_eq_norm_sq (x i), ← real_inner_self_eq_norm_sq (x j)]; rfl
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        have ha_norm : ‖embedDim hd (F.toSnlProblem.anchorPos e.1)‖ ^ 2 =
            (F.toSnlProblem.anchorPos e.1).ofLp ⬝ᵥ (F.toSnlProblem.anchorPos e.1).ofLp := by
          rw [(embedDim hd).norm_map, ← real_inner_self_eq_norm_sq, euclidean_inner_eq_dotProduct]
        have ha_inner : inner ℝ (embedDim hd (F.toSnlProblem.anchorPos e.1)) (x e.2) =
            (F.toSnlProblem.anchorPos e.1).ofLp ⬝ᵥ X.col e.2 := by
          rw [euclidean_inner_eq_sum, hsplit]
          have htail : ∑ idx : {idx : Fin d' // d ≤ (idx : ℕ)},
              embedDim hd (F.toSnlProblem.anchorPos e.1) idx.1 * x e.2 idx.1 = 0 :=
            Finset.sum_eq_zero fun idx _ ↦ by rw [embedDim_apply_of_le hd _ idx.2, zero_mul]
          rw [htail, add_zero, dotProduct]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [embedDim_apply_castLE]; rfl
        rw [sdrAnchorTerm_def, norm_sub_sq_real, ha_norm, ha_inner,
          ← real_inner_self_eq_norm_sq (x e.2)]; rfl
    have hloss0 : (F.toSnlProblem.augmentDim hd).snlLossTwoOne x = 0 := by
      rw [← (F.toSnlProblem.augmentDim hd).snlLoss_two_one_eq]
      exact ((F.toSnlProblem.augmentDim hd).snlLoss_eq_zero_iff_isSnlSolution
        (by norm_num) (by norm_num) x).mpr hx
    have hZ_eq : sdrBlockMatrix X Y = F.trueSdrMatrix :=
      huniq (sdrBlockMatrix X Y) hZ_feas (hobj.trans hloss0)
    have hX_eq : X = sensorMatrixEquiv F.sensorPos := by
      simpa [SnlFramework.trueSdrMatrix_def] using congr_arg Matrix.toBlocks₁₂ hZ_eq
    have hY_gram : Y = Xᵀ * X := by
      simpa [SnlFramework.trueSdrMatrix_def, ← hX_eq] using congr_arg Matrix.toBlocks₂₂ hZ_eq
    have hB_zero : B = 0 := by
      have hBB : Bᴴ * B = 0 := by rw [← hY_sub, hY_gram, sub_self]
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
        (by simpa using congrArg Matrix.trace hBB)
    ext j idx
    by_cases hlt : (idx : ℕ) < d
    · have hidx : idx = Fin.castLE hd ⟨idx.1, hlt⟩ := by ext; rfl
      rw [hidx, embedDim_apply_castLE]; exact congr_fun (congr_fun hX_eq ⟨idx.1, hlt⟩) j
    · have hle : d ≤ (idx : ℕ) := Nat.le_of_not_lt hlt
      rw [embedDim_apply_of_le hd _ hle]; exact congr_fun (congr_fun hB_zero ⟨idx, hle⟩) j

/-- Unique-minimizer formulation of So–Ye exact recovery: `F` is universally rigid if and only if
`F.trueSdrMatrix` is the unique global minimizer of `F.toSnlProblem.sdrZObj` on
`sdrFeasibleSet d n`. -/
theorem SnlFramework.isUniversallyRigid_iff_unique_sdr_min {n m d : ℕ}
    (F : SnlFramework n m d) :
    F.IsUniversallyRigid ↔
      ∀ Z ∈ sdrFeasibleSet d n,
        IsMinOn F.toSnlProblem.sdrZObj (sdrFeasibleSet d n) Z → Z = F.trueSdrMatrix := by
  rw [F.isUniversallyRigid_iff_sdrZObj_eq_zero]
  have ⟨hZ0_mem, hZ0_zero, _, _⟩ := F.isMinOn_sdrZObj_trueSdrMatrix
  refine forall₂_congr fun Z _ ↦ ?_
  rw [show (IsMinOn F.toSnlProblem.sdrZObj (sdrFeasibleSet d n) Z ↔
      F.toSnlProblem.sdrZObj Z = 0) from ⟨fun hmin ↦ le_antisymm
        (hZ0_zero ▸ isMinOn_iff.mp hmin F.trueSdrMatrix hZ0_mem) (F.toSnlProblem.sdrZObj_nonneg Z),
      fun h0 ↦ isMinOn_iff.mpr fun Z' _ ↦ h0.symm ▸ F.toSnlProblem.sdrZObj_nonneg Z'⟩]

/-- Second-order finite convergence of dimension augmentation: when `F` is universally rigid and
`0 < b`, `0 < c`, every global minimizer `Z` of `F.toSnlProblem.sdrZObj` on `sdrFeasibleSet d n`
satisfies `Z = F.trueSdrMatrix`, `Z.rank = d`, and
`sensorMatrixEquiv.symm Z.toBlocks₁₂ = F.sensorPos`, coinciding with the unique global minimizer
of `F.loss b c` on `Set.univ`. -/
theorem SnlFramework.eq_sensorPos_of_isUniversallyRigid_of_isMinOn_sdrZObj {n m d : ℕ}
    {F : SnlFramework n m d} (hur : F.IsUniversallyRigid) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {Z : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ} (hZ : Z ∈ sdrFeasibleSet d n)
    (hmin : IsMinOn F.toSnlProblem.sdrZObj (sdrFeasibleSet d n) Z) :
    Z = F.trueSdrMatrix ∧ Z.rank = d ∧ sensorMatrixEquiv.symm Z.toBlocks₁₂ = F.sensorPos ∧
      (∀ x, IsMinOn (F.loss b c) Set.univ x ↔ x = F.sensorPos) := by
  have hZ_eq : Z = F.trueSdrMatrix := (F.isUniversallyRigid_iff_unique_sdr_min.mp hur) Z hZ hmin
  have ⟨_, _, hZ0_rank, _⟩ := F.isMinOn_sdrZObj_trueSdrMatrix
  have hX : sensorMatrixEquiv.symm Z.toBlocks₁₂ = F.sensorPos := by
    rw [hZ_eq, SnlFramework.trueSdrMatrix_def, sdrBlockMatrix_toBlocks₁₂,
      sensorMatrixEquiv.symm_apply_apply]
  refine ⟨hZ_eq, hZ_eq ▸ hZ0_rank, hX, fun x ↦ ?_⟩
  rw [isMinOn_iff]
  refine ⟨fun hxmin ↦ ?_, ?_⟩
  · have hle : F.loss b c x ≤ 0 :=
      F.loss_sensorPos_eq_zero b hc ▸ hxmin F.sensorPos (Set.mem_univ _)
    have h0 : F.toSnlProblem.snlLoss b c x = 0 :=
      le_antisymm hle (F.toSnlProblem.snlLoss_nonneg b c x)
    exact hur.isGloballyRigid x ((F.toSnlProblem.snlLoss_eq_zero_iff_isSnlSolution hb hc x).mp h0)
  · rintro rfl y _; rw [F.loss_sensorPos_eq_zero b hc, F.loss_def]
    exact F.toSnlProblem.snlLoss_nonneg b c y

/-! ### Concrete universal-rigidity witness: 3-anchor 1-sensor framework -/

private theorem threeAnchorOneSensor_graph :
    threeAnchorOneSensorFramework.graph = completeBipartiteGraph (Fin 1) (Fin 3) := rfl

private theorem threeAnchorOneSensor_sensorPos :
    threeAnchorOneSensorFramework.sensorPos = fun _ ↦ vec2 0 1 := rfl

private theorem threeAnchorOneSensor_anchorPos :
    threeAnchorOneSensorFramework.anchorPos = ![vec2 (-1) 0, vec2 1 0, vec2 0 (2 / 5)] := rfl

private theorem anchorEdges_threeAnchorOneSensor_eq :
    anchorEdges threeAnchorOneSensorFramework.graph = Finset.univ := by
  ext ⟨i, j⟩; rw [mem_anchorEdges_iff, threeAnchorOneSensor_graph]; simp

private theorem norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h0 : vec2 a b = vec2 a b - vec2 0 0 := by
    ext k
    exact (Fin.forall_fin_two (p := fun k ↦ vec2 a b k = (vec2 a b - vec2 0 0) k)).mpr
      ⟨by rw [PiLp.sub_apply, vec2_zero, vec2_zero, sub_zero],
       by rw [PiLp.sub_apply, vec2_one, vec2_one, sub_zero]⟩ k
  rw [h0, norm_vec2_sub_sq]; ring

/-- The planar 3-anchor, 1-sensor framework `threeAnchorOneSensorFramework` is universally rigid:
although its `(2, 1)` low-dimensional loss is non-convex with a spurious local minimizer, its
convex SDR relaxation uniquely recovers `threeAnchorOneSensorFramework.sensorPos`. -/
theorem isUniversallyRigid_threeAnchorOneSensor :
    threeAnchorOneSensorFramework.IsUniversallyRigid := by
  rw [threeAnchorOneSensorFramework.isUniversallyRigid_iff_sdrZObj_eq_zero]
  intro Z hZ hobj
  rw [SnlProblem.sdrZObj_def, SnlProblem.sdrXYObj_def, SnlFramework.toSnlProblem_graph,
    sensorEdges_eq_empty_of_one, anchorEdges_threeAnchorOneSensor_eq, Finset.sum_empty, zero_add,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_one,
    Fin.sum_univ_one] at hobj
  set u₀ : ℝ := Z.toBlocks₁₂ 0 0
  set u₁ : ℝ := Z.toBlocks₁₂ 1 0
  set y : ℝ := Z.toBlocks₂₂ 0 0
  have hterm : ∀ (i : Fin 3) (ax ay d2 : ℝ),
      threeAnchorOneSensorFramework.anchorPos i = vec2 ax ay →
      ‖vec2 ax ay - vec2 0 1‖ ^ 2 = d2 →
      sdrAnchorTerm threeAnchorOneSensorFramework.toSnlProblem Z.toBlocks₁₂ Z.toBlocks₂₂ (i, 0) =
        (ax ^ 2 + ay ^ 2) - 2 * (ax * u₀ + ay * u₁) + y - d2 := by
    intro i ax ay d2 hi hd
    rw [sdrAnchorTerm_eq_inner, SnlFramework.toSnlProblem_anchorPos,
      SnlFramework.toSnlProblem_anchorDist, threeAnchorOneSensor_sensorPos, hi, hd,
      norm_vec2_sq, euclidean_inner_eq_sum, Fin.sum_univ_two]
    simp only [vec2_zero, vec2_one, sensorMatrixEquiv_symm_apply]; rfl
  have ht0 := hterm 0 (-1) 0 2 (by rw [threeAnchorOneSensor_anchorPos]; rfl)
    (by rw [norm_vec2_sub_sq]; norm_num)
  have ht1 := hterm 1 1 0 2 (by rw [threeAnchorOneSensor_anchorPos]; rfl)
    (by rw [norm_vec2_sub_sq]; norm_num)
  have ht2 := hterm 2 0 (2 / 5) (9 / 25) (by rw [threeAnchorOneSensor_anchorPos]; rfl)
    (by rw [norm_vec2_sub_sq]; norm_num)
  rw [ht0, ht1, ht2] at hobj
  have h3 : ∀ r₁ r₂ r₃ : ℝ, |r₁| + |r₂| + |r₃| = 0 → r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 0 := by
    intro r₁ r₂ r₃ h
    have := abs_nonneg r₁; have := abs_nonneg r₂; have := abs_nonneg r₃
    exact ⟨abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith),
      abs_eq_zero.mp (by linarith)⟩
  rcases h3 _ _ _ hobj with ⟨ha0, ha1, ha2⟩
  have hu₀ : u₀ = 0 := by linarith
  have hy : y = 1 := by linarith
  have hu₁ : u₁ = 1 := by linarith
  have hX : Z.toBlocks₁₂ = sensorMatrixEquiv threeAnchorOneSensorFramework.sensorPos := by
    refine Matrix.ext fun k j ↦ ?_
    rw [Subsingleton.elim j 0, sensorMatrixEquiv_apply, threeAnchorOneSensor_sensorPos]
    exact (Fin.forall_fin_two (p := fun k ↦ Z.toBlocks₁₂ k 0 = vec2 0 1 k)).mpr
      ⟨by simpa using hu₀, by simpa using hu₁⟩ k
  have hY : Z.toBlocks₂₂ =
      (sensorMatrixEquiv threeAnchorOneSensorFramework.sensorPos)ᵀ *
        sensorMatrixEquiv threeAnchorOneSensorFramework.sensorPos := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, transpose_mul_sensorMatrixEquiv_diag,
      threeAnchorOneSensor_sensorPos, norm_vec2_sq]
    linarith
  rw [← hZ.sdrBlockMatrix_toBlocks, hX, hY, SnlFramework.trueSdrMatrix_def]

end Papers.arxiv_2308_02278
