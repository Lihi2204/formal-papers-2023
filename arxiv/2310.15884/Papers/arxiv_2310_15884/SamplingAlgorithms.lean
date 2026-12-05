module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth D. Axen, "Efficiently generating
   inverse-Wishart matrices and their Cholesky factors", arXiv:2310.15884 (v1),
   https://arxiv.org/abs/2310.15884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15884.BartlettDecompositions

/-!
# Sampling Algorithms for Wishart and Inverse-Wishart Matrices and Operation Count Comparison

This module formalizes the five sampling and Cholesky-factor conversion algorithms from Section 3
and the $\mathcal{O}(m^3)$ BLAS/LAPACK operation count analysis from Section 4 of Seth D. Axen,
*Efficiently generating inverse-Wishart matrices and their Cholesky factors*
(`arXiv:2310.15884v1`).

## Main declarations

* `Papers.arxiv_2310_15884.posDiagUpperOne`, `rwishartChol`, `rwishartCholMeasure`,
  `pi_upperBartlettCoordinateMeasure_eq_cholWishartMeasure_one`,
  `rwishartCholMeasure_eq_cholWishartMeasure`, `hasLaw_rwishartChol`: the identity upper Cholesky
  factor $I_m$ and Algorithm 1 (`rwishart_chol`), generating
  $U_A = Z U_\Sigma \sim \mathrm{chol}\mathcal{W}_m(n, U_\Sigma)$ from
  $Z \sim \mathrm{chol}\mathcal{W}_m(n, I_m)$.
* `Papers.arxiv_2310_15884.outerInvGram`, `outerInvGram_eq_symmetricInv_upperTriangleGram`,
  `invertPosDiagUpper`, `transpose_invertPosDiagUpper_mul_self`,
  `invertPosDiagUpper_invertPosDiagUpper`, `choleskyUpper`, `targetPrecisionMatrix`: Algorithm 2
  (`cholesky_upper`), computing the upper Cholesky factor of a positive-definite matrix or its
  inverse across all four scale parameterizations ($\Sigma, U_\Sigma, \Omega, U_\Omega$).
* `Papers.arxiv_2310_15884.totalCholeskyUpperCoordinates`, `rinvwishartIndirectMatrixCore`,
  `rinvwishartIndirectCholCore`, `rinvwishartIndirectMatrix`, `rinvwishartIndirectChol`,
  `map_outerInvGram_cholWishartMeasure`,
  `rinvwishartIndirectMatrixMeasure_eq_inverseWishartMeasure`,
  `rinvwishartIndirectCholMeasure_eq_cholInvWishartMeasure`: Algorithm 3
  (`rinvwishart_indirect`), the standard indirect sampling procedure generating
  $B \sim \mathcal{W}^{-1}_m(n, \Omega)$ or $T = \mathrm{cholU}(B) \sim
  \mathrm{chol}\mathcal{W}^{-1}_m(n, U_\Omega)$ by inverting a Cholesky-Wishart draw.
* `Papers.arxiv_2310_15884.rinvwishartChol`, `rinvwishartCholMeasure`,
  `map_upperInvCoordinates_pi_invBartlettCoordinateMeasure`,
  `rinvwishartCholMeasure_eq_cholInvWishartMeasure`, `hasLaw_rinvwishartChol`: Algorithm 4
  (`rinvwishart_chol`), directly generating
  $U_B = Z^{-1} U_\Omega \sim \mathrm{chol}\mathcal{W}^{-1}_m(n, U_\Omega)$ without a Cholesky
  factorization.
* `Papers.arxiv_2310_15884.rinvwishartDirectCholCore`, `rinvwishartDirectMatrixCore`,
  `rinvwishartDirectChol`, `rinvwishartDirectMatrix`,
  `rinvwishartDirectCholMeasure_eq_cholInvWishartMeasure`,
  `rinvwishartDirectMatrixMeasure_eq_inverseWishartMeasure`,
  `rinvwishartDirectCholMeasure_eq_rinvwishartIndirectCholMeasure`,
  `rinvwishartDirectMatrixMeasure_eq_rinvwishartIndirectMatrixMeasure`: Algorithm 5
  (`rinvwishart_direct`) and its exact distributional equivalence with Algorithm 3 across all four
  scale parameterizations and both return modes (`retcholU = true` and `retcholU = false`).
* `Papers.arxiv_2310_15884.card_upperTriangle_diag`, `card_upperTriangle_strict`, `OpCounts`,
  `choleskyUpperOpCounts`, `rwishartCholOpCounts`, `rinvwishartIndirectOpCounts`,
  `rinvwishartCholOpCounts`, `rinvwishartDirectOpCounts`: PRNG call counts (`m` chi and
  $m(m-1)/2$ standard normal draws) and compositional $\mathcal{O}(m^3)$ `TRTRI`, `TRMM`, and
  `POTRF` operation counts of Algorithms 1–5, evaluation theorems for every entry of Table 1, and
  optimality comparison theorems for covariance versus precision parameterizations.
* `Papers.arxiv_2310_15884.examplePosDiagUpper2`, `example_rwishartChol_benchmark`,
  `example_rinvwishart_benchmark`, `example_bartlett_iff_benchmark`: concrete non-diagonal
  $2 \times 2$ benchmark witnesses verifying joint hypothesis satisfaction at $m = 2$, $n = 3$.

## Source correspondence

* Section 3.1, Algorithm 1:
  `posDiagUpperOne`, `rwishartChol`, `rwishartCholMeasure`,
  `pi_upperBartlettCoordinateMeasure_eq_cholWishartMeasure_one`,
  `rwishartCholMeasure_eq_cholWishartMeasure`, `hasLaw_rwishartChol`.
* Section 3.1, Algorithm 2:
  `outerInvGram`, `outerInvGram_eq_symmetricInv_upperTriangleGram`, `invertPosDiagUpper`,
  `transpose_invertPosDiagUpper_mul_self`, `invertPosDiagUpper_invertPosDiagUpper`,
  `choleskyUpper`, `choleskyUpper_not_invert`, `targetPrecisionMatrix`.
* Section 3.1, Algorithm 3:
  `totalCholeskyUpperCoordinates`, `rinvwishartIndirectMatrixCore`, `rinvwishartIndirectCholCore`,
  `rinvwishartIndirectMatrix`, `rinvwishartIndirectChol`, `rinvwishartIndirectMatrixMeasure`,
  `rinvwishartIndirectCholMeasure`, `map_outerInvGram_cholWishartMeasure`,
  `rinvwishartIndirectMatrixMeasure_eq_inverseWishartMeasure`,
  `rinvwishartIndirectCholMeasure_eq_cholInvWishartMeasure`,
  `hasLaw_rinvwishartIndirectMatrix`, `hasLaw_rinvwishartIndirectChol`.
* Section 3.2, Algorithm 4:
  `rinvwishartChol`, `rinvwishartCholMeasure`,
  `map_upperInvCoordinates_pi_invBartlettCoordinateMeasure`,
  `rinvwishartCholMeasure_eq_cholInvWishartMeasure`, `hasLaw_rinvwishartChol`.
* Section 3.2, Algorithm 5:
  `rinvwishartDirectCholCore`, `rinvwishartDirectMatrixCore`, `rinvwishartDirectChol`,
  `rinvwishartDirectMatrix`, `rinvwishartDirectCholMeasure`, `rinvwishartDirectMatrixMeasure`,
  `rinvwishartDirectCholMeasure_eq_cholInvWishartMeasure`,
  `rinvwishartDirectMatrixMeasure_eq_inverseWishartMeasure`,
  `rinvwishartDirectCholMeasure_eq_rinvwishartIndirectCholMeasure`,
  `rinvwishartDirectMatrixMeasure_eq_rinvwishartIndirectMatrixMeasure`,
  `hasLaw_rinvwishartDirectChol`, `hasLaw_rinvwishartDirectMatrix`.
* Section 4 and Table 1:
  `card_upperTriangle_diag`, `card_upperTriangle_strict`,
  `OpCounts`, `trtriOp`, `trmmOp`, `potrfOp`, `choleskyUpperOpCounts`, `rwishartCholOpCounts`,
  `rinvwishartIndirectOpCounts`, `rinvwishartCholOpCounts`, `rinvwishartDirectOpCounts`,
  `table1_sigma_indirect_matrix`, `table1_sigma_indirect_chol`, `table1_sigma_direct_matrix`,
  `table1_sigma_direct_chol`, `table1_cholSigma_indirect_matrix`, `table1_cholSigma_indirect_chol`,
  `table1_cholSigma_direct_matrix`, `table1_cholSigma_direct_chol`,
  `table1_omega_indirect_matrix`, `table1_omega_indirect_chol`, `table1_omega_direct_matrix`,
  `table1_omega_direct_chol`, `table1_cholOmega_indirect_matrix`, `table1_cholOmega_indirect_chol`,
  `table1_cholOmega_direct_matrix`, `table1_cholOmega_direct_chol`,
  `rinvwishartIndirect_total_lt_direct_of_iscov`,
  `rinvwishartDirect_total_lt_indirect_of_not_iscov`,
  `rinvwishartDirect_savings_chol_gt_matrix_of_not_iscov`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2310_15884

variable {m : ℕ} {n : ℝ}

private theorem hasLaw_comp_measurable {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α}
    {X : Ω → α} {f : α → β} (hX : HasLaw X μ P) (hf : Measurable f) :
    HasLaw (fun ω ↦ f (X ω)) (μ.map f) P :=
  ⟨hf.comp_aemeasurable hX.aemeasurable, by
    change P.map (f ∘ X) = μ.map f
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hX.aemeasurable, hX.map_eq]⟩

/-! ### Identity upper Cholesky factor and Algorithm 1 (`rwishart_chol`) -/

/-- The identity matrix $I_m$ as a positive-diagonal upper-triangular Cholesky factor. -/
def posDiagUpperOne (m : ℕ) : PosDiagUpperTriangular m :=
  ⟨1, Matrix.blockTriangular_one, fun i ↦ by rw [Matrix.one_apply_eq]; exact one_pos⟩

@[simp]
theorem coe_posDiagUpperOne (m : ℕ) :
    (posDiagUpperOne m).1 = (1 : Matrix (Fin m) (Fin m) ℝ) :=
  (rfl)

theorem transpose_mul_self_posDiagUpperOne (m : ℕ) :
    (posDiagUpperOne m).1ᵀ * (posDiagUpperOne m).1 = (1 : Matrix (Fin m) (Fin m) ℝ) := by
  simp

theorem det_posDiagUpperOne (m : ℕ) :
    (posDiagUpperOne m).1.det = 1 := by
  rw [coe_posDiagUpperOne, Matrix.det_one]

/-- **Algorithm 1 (`rwishart_chol`) transformation**: given an upper Cholesky factor $U_\Sigma$ and
an upper-triangular coordinate vector $z$ for the standard Bartlett factor $Z$, returns the
upper-triangular coordinate vector of $U_A = Z U_\Sigma$. -/
def rwishartChol (U_S : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) : TauCeti.upperTriangle m → ℝ :=
  upperRightMul m U_S.1 z

theorem rwishartChol_def (U_S : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) :
    rwishartChol U_S z = upperRightMul m U_S.1 z :=
  (rfl)

@[simp]
theorem rwishartChol_apply (U_S : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) (ij : TauCeti.upperTriangle m) :
    rwishartChol U_S z ij = (upperTriangleMatrix m z * U_S.1) ij.1.1 ij.1.2 := by
  rw [rwishartChol_def, upperRightMul_apply]

@[simp]
theorem upperTriangleMatrix_rwishartChol (U_S : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) :
    upperTriangleMatrix m (rwishartChol U_S z) = upperTriangleMatrix m z * U_S.1 :=
  upperTriangleMatrix_upperRightMul U_S.2.1 z

@[simp]
theorem rwishartChol_posDiagUpperOne (z : TauCeti.upperTriangle m → ℝ) :
    rwishartChol (posDiagUpperOne m) z = z := by
  rw [rwishartChol_def, coe_posDiagUpperOne, upperRightMul_one, ContinuousLinearMap.id_apply]

@[fun_prop]
theorem measurable_rwishartChol (U_S : PosDiagUpperTriangular m) :
    Measurable (rwishartChol U_S) :=
  (upperRightMul m U_S.1).continuous.measurable

/-- The output distribution of **Algorithm 1 (`rwishart_chol`)**: the pushforward of the product
upper Bartlett coordinate measure under `rwishartChol U_S`. -/
def rwishartCholMeasure (n : ℝ) (U_S : PosDiagUpperTriangular m) :
    Measure (TauCeti.upperTriangle m → ℝ) :=
  (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)).map (rwishartChol U_S)

theorem rwishartCholMeasure_def (n : ℝ) (U_S : PosDiagUpperTriangular m) :
    rwishartCholMeasure n U_S =
      (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)).map (rwishartChol U_S) :=
  (rfl)

/-- The standard upper Bartlett factor $Z$ generated in lines 2–8 of Algorithm 1 (`rwishart_chol`)
has distribution $\mathrm{chol}\mathcal{W}_m(n, I_m)$. -/
theorem pi_upperBartlettCoordinateMeasure_eq_cholWishartMeasure_one (hn : (m : ℝ) - 1 < n) :
    Measure.pi (upperBartlettCoordinateMeasure (m := m) n) =
      cholWishartMeasure n (posDiagUpperOne m) := by
  have h := map_upperRightMul_pi_upperBartlettCoordinateMeasure hn (posDiagUpperOne m)
  rwa [coe_posDiagUpperOne, upperRightMul_one, ContinuousLinearMap.coe_id', Measure.map_id] at h

/-- **Distributional correctness of Algorithm 1 (`rwishart_chol`)**: for $n > m - 1$ and any upper
Cholesky factor $U_\Sigma \in \mathrm{PosDiagUpperTriangular}(m)$, the output measure
`rwishartCholMeasure n U_S` of Algorithm 1 is `cholWishartMeasure n U_S`. -/
theorem rwishartCholMeasure_eq_cholWishartMeasure (hn : (m : ℝ) - 1 < n)
    (U_S : PosDiagUpperTriangular m) :
    rwishartCholMeasure n U_S = cholWishartMeasure n U_S :=
  map_upperRightMul_pi_upperBartlettCoordinateMeasure hn U_S

/-- **Random-variable law for Algorithm 1 (`rwishart_chol`)**: if $Z$ has the product upper
Bartlett distribution of degree $n > m - 1$, then `rwishartChol U_S (Z ω)` has law
`cholWishartMeasure n U_S`. -/
theorem hasLaw_rwishartChol {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hn : (m : ℝ) - 1 < n) (U_S : PosDiagUpperTriangular m)
    {Z : Ω → TauCeti.upperTriangle m → ℝ}
    (hZ : HasLaw Z (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)) P) :
    HasLaw (fun ω ↦ rwishartChol U_S (Z ω)) (cholWishartMeasure n U_S) P := by
  rw [← rwishartCholMeasure_eq_cholWishartMeasure hn U_S, rwishartCholMeasure_def]
  exact hasLaw_comp_measurable hZ (measurable_rwishartChol U_S)

/-! ### Algorithm 2 (`cholesky_upper`) and Cholesky factor inversion -/

/-- Given upper-triangular coordinates `u` for a matrix $U$, forms the symmetric outer-product
matrix $P = C C^\top$ where $C = U^{-1}$. This models lines 8–9 of Algorithm 2 (`cholesky_upper`)
and lines 4–5 of Algorithm 3 (`rinvwishart_indirect`). -/
def outerInvGram (u : TauCeti.upperTriangle m → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  ⟨(upperTriangleMatrix m u)⁻¹ * ((upperTriangleMatrix m u)⁻¹)ᵀ, by
    have h := Matrix.isHermitian_mul_conjTranspose_self (upperTriangleMatrix m u)⁻¹
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact Matrix.isHermitian_iff_isSelfAdjoint.1 h⟩

@[simp]
theorem coe_outerInvGram (u : TauCeti.upperTriangle m → ℝ) :
    (outerInvGram u : Matrix (Fin m) (Fin m) ℝ) =
      (upperTriangleMatrix m u)⁻¹ * ((upperTriangleMatrix m u)⁻¹)ᵀ :=
  (rfl)

/-- For any invertible upper-triangular coordinate vector `u`, `outerInvGram u` is the outer
product $V V^\top$ of the inverted upper-triangular matrix $V = U^{-1}$ reconstructed from
`upperInvCoordinates m u`. -/
theorem coe_outerInvGram_eq_mul_transpose_upperInvCoordinates
    {u : TauCeti.upperTriangle m → ℝ} (hu : IsUnit (upperTriangleMatrix m u).det) :
    (outerInvGram u : Matrix (Fin m) (Fin m) ℝ) =
      upperTriangleMatrix m (upperInvCoordinates m u) *
        (upperTriangleMatrix m (upperInvCoordinates m u))ᵀ := by
  rw [coe_outerInvGram, upperTriangleMatrix_upperInvCoordinates hu]

/-- For every square real matrix $M$, $M⁻¹ * (M⁻¹)ᵀ = (Mᵀ * M)⁻¹` (including the singular case
where both sides totalize to `0`). -/
theorem matrix_inv_mul_transpose_inv_eq_inv_transpose_mul_self
    (M : Matrix (Fin m) (Fin m) ℝ) :
    M⁻¹ * (M⁻¹)ᵀ = (Mᵀ * M)⁻¹ := by
  by_cases hM : IsUnit M.det
  · rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  · have hMtM : ¬ IsUnit (Mᵀ * M).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, isUnit_iff_ne_zero, mul_ne_zero_iff, and_self,
        ← isUnit_iff_ne_zero]
      exact hM
    rw [Matrix.nonsing_inv_apply_not_isUnit M hM, Matrix.nonsing_inv_apply_not_isUnit _ hMtM,
      Matrix.zero_mul]

/-- `outerInvGram u` coincides unconditionally with the symmetric inverse
`TauCeti.symmetricInv (upperTriangleGram m u)` of the Gram matrix $U^\top U$. -/
theorem outerInvGram_eq_symmetricInv_upperTriangleGram (u : TauCeti.upperTriangle m → ℝ) :
    outerInvGram u = TauCeti.symmetricInv (upperTriangleGram m u) := by
  refine Subtype.ext ?_
  rw [coe_outerInvGram, TauCeti.coe_symmetricInv, coe_upperTriangleGram,
    matrix_inv_mul_transpose_inv_eq_inv_transpose_mul_self]

theorem coe_outerInvGram_eq_inv_upperTriangleGram (u : TauCeti.upperTriangle m → ℝ) :
    (outerInvGram u : Matrix (Fin m) (Fin m) ℝ) =
      (upperTriangleGram m u : Matrix (Fin m) (Fin m) ℝ)⁻¹ := by
  rw [outerInvGram_eq_symmetricInv_upperTriangleGram, TauCeti.coe_symmetricInv]

@[fun_prop]
theorem measurable_outerInvGram :
    Measurable (outerInvGram (m := m)) := by
  have h : outerInvGram (m := m) = TauCeti.symmetricInv ∘ upperTriangleGram m :=
    funext outerInvGram_eq_symmetricInv_upperTriangleGram
  rw [h]
  exact TauCeti.measurable_symmetricInv.comp (measurable_upperTriangleGram m)

/-- On the positive-diagonal region, `outerInvGram u` is positive definite. -/
theorem posDef_outerInvGram {u : TauCeti.upperTriangle m → ℝ}
    (hu : u ∈ posDiagUpperRegion m) :
    (outerInvGram u : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  rw [coe_outerInvGram_eq_inv_upperTriangleGram]
  exact (posDef_upperTriangleGram hu).inv

/-- For a positive-diagonal upper-triangular matrix $U$, the matrix $P = U^{-1} (U^{-1})^\top$ is
symmetric. -/
theorem isSelfAdjoint_inv_mul_transpose_inv (U : PosDiagUpperTriangular m) :
    IsSelfAdjoint (U.1⁻¹ * (U.1⁻¹)ᵀ) := by
  have h := Matrix.isHermitian_mul_conjTranspose_self U.1⁻¹
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact Matrix.isHermitian_iff_isSelfAdjoint.1 h

/-- For a positive-diagonal upper-triangular matrix $U$, the matrix $P = U^{-1} (U^{-1})^\top =
(U^\top U)^{-1}$ is positive definite. -/
theorem posDef_inv_mul_transpose_inv (U : PosDiagUpperTriangular m) :
    (U.1⁻¹ * (U.1⁻¹)ᵀ).PosDef := by
  rw [matrix_inv_mul_transpose_inv_eq_inv_transpose_mul_self]
  exact U.posDef_transpose_mul_self.inv

/-- Lines 8–10 of Algorithm 2 (`cholesky_upper`): given an upper Cholesky factor $U$, computes
$C = U^{-1}$, $P = C C^\top$, and returns the upper Cholesky factor $\mathrm{cholU}(P)$ of
$(U^\top U)^{-1}$. -/
def invertPosDiagUpper (U : PosDiagUpperTriangular m) : PosDiagUpperTriangular m :=
  upperCholesky ⟨⟨U.1⁻¹ * (U.1⁻¹)ᵀ, isSelfAdjoint_inv_mul_transpose_inv U⟩,
    posDef_inv_mul_transpose_inv U⟩

/-- The Gram matrix of `invertPosDiagUpper U` is $U^{-1} (U^{-1})^\top = (U^\top U)^{-1}$. -/
@[simp]
theorem transpose_invertPosDiagUpper_mul_self (U : PosDiagUpperTriangular m) :
    (invertPosDiagUpper U).1ᵀ * (invertPosDiagUpper U).1 = (U.1ᵀ * U.1)⁻¹ := by
  rw [invertPosDiagUpper, transpose_upperCholesky_mul_self]
  exact matrix_inv_mul_transpose_inv_eq_inv_transpose_mul_self U.1

/-- The determinant of `invertPosDiagUpper U` is $(\det U)^{-1}$. -/
@[simp]
theorem det_invertPosDiagUpper (U : PosDiagUpperTriangular m) :
    (invertPosDiagUpper U).1.det = (U.1.det)⁻¹ := by
  have hsq : ((invertPosDiagUpper U).1.det) ^ 2 = ((U.1.det)⁻¹) ^ 2 := by
    rw [← PosDiagUpperTriangular.det_transpose_mul_self, transpose_invertPosDiagUpper_mul_self,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv', U.det_transpose_mul_self, inv_pow]
  have hposL : 0 ≤ (invertPosDiagUpper U).1.det := (invertPosDiagUpper U).det_pos.le
  have hposR : 0 ≤ (U.1.det)⁻¹ := inv_nonneg.2 U.det_pos.le
  nlinarith [sq_nonneg ((invertPosDiagUpper U).1.det - (U.1.det)⁻¹)]

/-- `invertPosDiagUpper` is an involution on `PosDiagUpperTriangular m`. -/
@[simp]
theorem invertPosDiagUpper_invertPosDiagUpper (U : PosDiagUpperTriangular m) :
    invertPosDiagUpper (invertPosDiagUpper U) = U := by
  symm
  refine eq_upperCholesky_of_transpose_mul_self_eq _ U ?_
  change U.1ᵀ * U.1 = (invertPosDiagUpper U).1⁻¹ * ((invertPosDiagUpper U).1⁻¹)ᵀ
  rw [matrix_inv_mul_transpose_inv_eq_inv_transpose_mul_self,
    transpose_invertPosDiagUpper_mul_self,
    Matrix.nonsing_inv_nonsing_inv _ U.posDef_transpose_mul_self.det_pos.ne'.isUnit]

@[simp]
theorem invertPosDiagUpper_posDiagUpperOne (m : ℕ) :
    invertPosDiagUpper (posDiagUpperOne m) = posDiagUpperOne m := by
  symm
  refine eq_upperCholesky_of_transpose_mul_self_eq _ (posDiagUpperOne m) ?_
  change (posDiagUpperOne m).1ᵀ * (posDiagUpperOne m).1 =
    (posDiagUpperOne m).1⁻¹ * ((posDiagUpperOne m).1⁻¹)ᵀ
  simp

/-- If $U_\Sigma$ and $U_\Omega$ are upper Cholesky factors of inverse positive-definite matrices
($U_\Omega^\top U_\Omega = (U_\Sigma^\top U_\Sigma)^{-1}$), then
`invertPosDiagUpper U_S = U_Ω`. -/
theorem invertPosDiagUpper_eq_of_transpose_mul_self_eq_inv
    {U_S U_Ω : PosDiagUpperTriangular m}
    (h : U_Ω.1ᵀ * U_Ω.1 = (U_S.1ᵀ * U_S.1)⁻¹) :
    invertPosDiagUpper U_S = U_Ω := by
  symm
  refine eq_upperCholesky_of_transpose_mul_self_eq _ U_Ω ?_
  change U_Ω.1ᵀ * U_Ω.1 = U_S.1⁻¹ * (U_S.1⁻¹)ᵀ
  rw [h, matrix_inv_mul_transpose_inv_eq_inv_transpose_mul_self]

/-- Package a positive-definite real matrix $S$ as an element of `TauCeti.PosDefMatrix m`. -/
def posDefMatrixOfPosDef (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef) :
    TauCeti.PosDefMatrix m :=
  ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩

@[simp]
theorem coe_posDefMatrixOfPosDef (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef) :
    ((posDefMatrixOfPosDef S hS).1 : Matrix (Fin m) (Fin m) ℝ) = S :=
  (rfl)

/-- **Algorithm 2 (`cholesky_upper`)**: given a matrix parameter $S$ (either a positive-definite
matrix when `ischolU = false`, or its positive-diagonal upper-triangular Cholesky factor when
`ischolU = true`), computes the upper Cholesky factor of $S$ (when `invert = false`) or of its
inverse (when `invert = true`). -/
def choleskyUpper (S : Matrix (Fin m) (Fin m) ℝ) (invert ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    PosDiagUpperTriangular m :=
  if invert then
    let U : PosDiagUpperTriangular m :=
      match ischolU, hS with
      | true, h => ⟨S, h⟩
      | false, h => upperCholesky (posDefMatrixOfPosDef S h)
    invertPosDiagUpper U
  else
    match ischolU, hS with
    | true, h => ⟨S, h⟩
    | false, h => upperCholesky (posDefMatrixOfPosDef S h)

@[simp]
theorem choleskyUpper_false_true (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.IsUpperTriangular ∧ ∀ i, 0 < S i i) :
    choleskyUpper S false true hS = ⟨S, hS⟩ :=
  (rfl)

@[simp]
theorem choleskyUpper_false_false (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef) :
    choleskyUpper S false false hS = upperCholesky (posDefMatrixOfPosDef S hS) :=
  (rfl)

@[simp]
theorem choleskyUpper_true_true (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.IsUpperTriangular ∧ ∀ i, 0 < S i i) :
    choleskyUpper S true true hS = invertPosDiagUpper ⟨S, hS⟩ :=
  (rfl)

@[simp]
theorem choleskyUpper_true_false (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef) :
    choleskyUpper S true false hS =
      invertPosDiagUpper (upperCholesky (posDefMatrixOfPosDef S hS)) :=
  (rfl)

/-- Branch 1 of Algorithm 2 (`invert = false, ischolU = true`): returns $U = S$ with
$U^\top U = S^\top S$. -/
theorem transpose_choleskyUpper_false_true_mul_self (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.IsUpperTriangular ∧ ∀ i, 0 < S i i) :
    (choleskyUpper S false true hS).1ᵀ * (choleskyUpper S false true hS).1 = Sᵀ * S :=
  (rfl)

/-- Branch 2 of Algorithm 2 (`invert = false, ischolU = false`): returns $U = \mathrm{cholU}(S)$
with $U^\top U = S$. -/
theorem transpose_choleskyUpper_false_false_mul_self (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef) :
    (choleskyUpper S false false hS).1ᵀ * (choleskyUpper S false false hS).1 = S := by
  simp

/-- Branch 3 of Algorithm 2 (`invert = true, ischolU = true`): returns the upper Cholesky factor $U$
of $(S^\top S)^{-1}$, satisfying $U^\top U = (S^\top S)^{-1}$. -/
theorem transpose_choleskyUpper_true_true_mul_self (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.IsUpperTriangular ∧ ∀ i, 0 < S i i) :
    (choleskyUpper S true true hS).1ᵀ * (choleskyUpper S true true hS).1 = (Sᵀ * S)⁻¹ := by
  simp

/-- Branch 4 of Algorithm 2 (`invert = true, ischolU = false`): returns the upper Cholesky factor
$U$ of $S^{-1}$, satisfying $U^\top U = S^{-1}$. -/
theorem transpose_choleskyUpper_true_false_mul_self (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef) :
    (choleskyUpper S true false hS).1ᵀ * (choleskyUpper S true false hS).1 = S⁻¹ := by
  simp

/-- Toggling the `invert` flag in `choleskyUpper` applies `invertPosDiagUpper`. In particular,
the factor $U_\Sigma = \mathrm{cholesky\_upper}(S, !\mathrm{iscov}, \mathrm{ischolU})$ computed in
Algorithm 3 and the factor
$U_\Omega = \mathrm{cholesky\_upper}(S, \mathrm{iscov}, \mathrm{ischolU})$ computed in Algorithm 5
satisfy $U_\Sigma = \mathrm{invertPosDiagUpper}(U_\Omega)$ and
$U_\Omega = \mathrm{invertPosDiagUpper}(U_\Sigma)$. -/
theorem choleskyUpper_not_invert (S : Matrix (Fin m) (Fin m) ℝ) (invert ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    choleskyUpper S (!invert) ischolU hS =
      invertPosDiagUpper (choleskyUpper S invert ischolU hS) := by
  cases invert <;> cases ischolU <;> simp

/-- The Gram matrices of `choleskyUpper S (!invert) ischolU hS` and
`choleskyUpper S invert ischolU hS` are matrix inverses of each other. -/
theorem transpose_choleskyUpper_not_invert_mul_self (S : Matrix (Fin m) (Fin m) ℝ)
    (invert ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    ((choleskyUpper S (!invert) ischolU hS).1ᵀ *
        (choleskyUpper S (!invert) ischolU hS).1)⁻¹ =
      (choleskyUpper S invert ischolU hS).1ᵀ * (choleskyUpper S invert ischolU hS).1 := by
  rw [choleskyUpper_not_invert, transpose_invertPosDiagUpper_mul_self]
  have hpos := (choleskyUpper S invert ischolU hS).posDef_transpose_mul_self
  exact Matrix.nonsing_inv_nonsing_inv _ hpos.det_pos.ne'.isUnit

/-- The precision scale matrix $\Omega = \Sigma^{-1}$ represented by the input triple
$(S, \mathrm{iscov}, \mathrm{ischolU})$ across all four parameterizations:
* $\Sigma$ (`iscov = true, ischolU = false`): $\Omega = S^{-1}$,
* $U_\Sigma$ (`iscov = true, ischolU = true`): $\Omega = (S^\top S)^{-1}$,
* $\Omega$ (`iscov = false, ischolU = false`): $\Omega = S$,
* $U_\Omega$ (`iscov = false, ischolU = true`): $\Omega = S^\top S$. -/
def targetPrecisionMatrix (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool) :
    Matrix (Fin m) (Fin m) ℝ :=
  match iscov, ischolU with
  | true, false => S⁻¹
  | true, true => (Sᵀ * S)⁻¹
  | false, false => S
  | false, true => Sᵀ * S

@[simp]
theorem targetPrecisionMatrix_true_false (S : Matrix (Fin m) (Fin m) ℝ) :
    targetPrecisionMatrix S true false = S⁻¹ :=
  (rfl)

@[simp]
theorem targetPrecisionMatrix_true_true (S : Matrix (Fin m) (Fin m) ℝ) :
    targetPrecisionMatrix S true true = (Sᵀ * S)⁻¹ :=
  (rfl)

@[simp]
theorem targetPrecisionMatrix_false_false (S : Matrix (Fin m) (Fin m) ℝ) :
    targetPrecisionMatrix S false false = S :=
  (rfl)

@[simp]
theorem targetPrecisionMatrix_false_true (S : Matrix (Fin m) (Fin m) ℝ) :
    targetPrecisionMatrix S false true = Sᵀ * S :=
  (rfl)

/-- For all four parameterizations $(S, \mathrm{iscov}, \mathrm{ischolU})$, the upper Cholesky
factor $U_\Omega = \mathrm{cholesky\_upper}(S, \mathrm{iscov}, \mathrm{ischolU})$ reconstructs
the precision matrix $U_\Omega^\top U_\Omega = \Omega$. -/
@[simp]
theorem transpose_choleskyUpper_mul_self_eq_targetPrecisionMatrix
    (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    (choleskyUpper S iscov ischolU hS).1ᵀ * (choleskyUpper S iscov ischolU hS).1 =
      targetPrecisionMatrix S iscov ischolU := by
  cases iscov <;> cases ischolU <;> simp

/-- For all four parameterizations $(S, \mathrm{iscov}, \mathrm{ischolU})$, the inverse of the Gram
matrix of $U_\Sigma = \mathrm{cholesky\_upper}(S, !\mathrm{iscov}, \mathrm{ischolU})$ equals the
target precision matrix $\Omega$. -/
theorem inv_transpose_choleskyUpper_not_mul_self_eq_targetPrecisionMatrix
    (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    ((choleskyUpper S (!iscov) ischolU hS).1ᵀ *
        (choleskyUpper S (!iscov) ischolU hS).1)⁻¹ =
      targetPrecisionMatrix S iscov ischolU := by
  rw [transpose_choleskyUpper_not_invert_mul_self,
    transpose_choleskyUpper_mul_self_eq_targetPrecisionMatrix]

/-! ### Algorithm 3 (`rinvwishart_indirect`) -/

/-- Totalized upper Cholesky coordinate map $\mathrm{cholU}(B)$ on symmetric matrices: on the
positive-definite cone it returns `choleskyUpperCoordinates m ⟨B, hB⟩`, and off the cone it
returns `0`. -/
def totalCholeskyUpperCoordinates
    (B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    TauCeti.upperTriangle m → ℝ :=
  @dite _ (B : Matrix (Fin m) (Fin m) ℝ).PosDef (Classical.propDecidable _)
    (fun hB ↦ choleskyUpperCoordinates m ⟨B, hB⟩)
    (fun _ ↦ 0)

@[simp]
theorem totalCholeskyUpperCoordinates_of_posDef
    {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hB : (B : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    totalCholeskyUpperCoordinates B = choleskyUpperCoordinates m ⟨B, hB⟩ := by
  classical
  exact dite_eq_left hB

@[simp]
theorem totalCholeskyUpperCoordinates_of_not_posDef
    {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hB : ¬ (B : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    totalCholeskyUpperCoordinates B = 0 := by
  classical
  exact dite_eq_right hB

@[fun_prop]
theorem measurable_totalCholeskyUpperCoordinates :
    Measurable (totalCholeskyUpperCoordinates (m := m)) := by
  have hs : MeasurableSet
      {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (B : Matrix (Fin m) (Fin m) ℝ).PosDef} :=
    TauCeti.measurableSet_posDefMatrix m
  have hemb : MeasurableEmbedding
      (Subtype.val : TauCeti.PosDefMatrix m →
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
    MeasurableEmbedding.subtype_coe hs
  intro t ht
  have hsplit : totalCholeskyUpperCoordinates ⁻¹' t =
      Subtype.val '' (choleskyUpperCoordinates m ⁻¹' t) ∪
        ({B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
            ¬ (B : Matrix (Fin m) (Fin m) ℝ).PosDef} ∩
          (fun _ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
            (0 : TauCeti.upperTriangle m → ℝ)) ⁻¹' t) := by
    ext B
    by_cases hB : (B : Matrix (Fin m) (Fin m) ℝ).PosDef
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image,
        totalCholeskyUpperCoordinates_of_posDef hB]
      refine ⟨fun hBt ↦ Or.inl ⟨⟨B, hB⟩, hBt, rfl⟩, ?_⟩
      rintro (⟨⟨B', hB'⟩, hBt, rfl⟩ | ⟨hnot, _⟩)
      · exact hBt
      · exact (hnot hB).elim
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image,
        totalCholeskyUpperCoordinates_of_not_posDef hB]
      refine ⟨fun h0t ↦ Or.inr ⟨hB, h0t⟩, ?_⟩
      rintro (⟨⟨B', hB'⟩, _, rfl⟩ | ⟨_, h0t⟩)
      · exact (hB hB').elim
      · exact h0t
  rw [hsplit]
  exact (hemb.measurableSet_image.2 (measurable_choleskyUpperCoordinates m ht)).union
    (hs.compl.inter (measurable_const ht))

/-- Pushing forward `TauCeti.Probability.inverseWishartMeasure n (U_Ω.1ᵀ * U_Ω.1)` along
`totalCholeskyUpperCoordinates` yields `cholInvWishartMeasure n U_Ω`. -/
theorem map_totalCholeskyUpperCoordinates_inverseWishartMeasure (hn : (m : ℝ) - 1 < n)
    (U_Ω : PosDiagUpperTriangular m) :
    (TauCeti.Probability.inverseWishartMeasure n (U_Ω.1ᵀ * U_Ω.1)).map
        totalCholeskyUpperCoordinates =
      cholInvWishartMeasure n U_Ω := by
  rw [← map_upperTriangleGram_cholInvWishartMeasure n U_Ω,
    Measure.map_map measurable_totalCholeskyUpperCoordinates (measurable_upperTriangleGram m)]
  have hae : ∀ᵐ u ∂cholInvWishartMeasure n U_Ω, u ∈ posDiagUpperRegion m := by
    rw [ae_iff]
    exact cholInvWishartMeasure_compl_posDiagUpperRegion hn U_Ω
  have hcongr : totalCholeskyUpperCoordinates ∘ upperTriangleGram m
      =ᵐ[cholInvWishartMeasure n U_Ω] id :=
    hae.mono fun u hu ↦ by
      change totalCholeskyUpperCoordinates (upperTriangleGram m u) = u
      rw [totalCholeskyUpperCoordinates_of_posDef (posDef_upperTriangleGram hu),
        choleskyUpperCoordinates_upperTriangleGram hu]
  rw [Measure.map_congr hcongr, Measure.map_id]

/-- Pushing forward `cholWishartMeasure n U_S` along `outerInvGram` ($U_A \mapsto V V^\top$ where
$V = U_A^{-1}$) produces `TauCeti.Probability.inverseWishartMeasure n (U_S.1ᵀ * U_S.1)⁻¹`. -/
theorem map_outerInvGram_cholWishartMeasure (n : ℝ) (U_S : PosDiagUpperTriangular m) :
    (cholWishartMeasure n U_S).map outerInvGram =
      TauCeti.Probability.inverseWishartMeasure n (U_S.1ᵀ * U_S.1)⁻¹ := by
  have hcomp : outerInvGram (m := m) = TauCeti.symmetricInv ∘ upperTriangleGram m :=
    funext outerInvGram_eq_symmetricInv_upperTriangleGram
  rw [hcomp, ← Measure.map_map TauCeti.measurable_symmetricInv (measurable_upperTriangleGram m),
    map_upperTriangleGram_cholWishartMeasure, TauCeti.Probability.inverseWishartMeasure_def,
    Matrix.nonsing_inv_nonsing_inv _ U_S.posDef_transpose_mul_self.det_pos.ne'.isUnit]

/-- Pushing forward `cholWishartMeasure n U_S` along `totalCholeskyUpperCoordinates ∘ outerInvGram`
($U_A \mapsto \mathrm{cholU}(U_A^{-1} U_A^{-\top})$) yields
`cholInvWishartMeasure n (invertPosDiagUpper U_S)`. -/
theorem map_totalCholeskyUpperCoordinates_outerInvGram_cholWishartMeasure (hn : (m : ℝ) - 1 < n)
    (U_S : PosDiagUpperTriangular m) :
    (cholWishartMeasure n U_S).map (totalCholeskyUpperCoordinates ∘ outerInvGram) =
      cholInvWishartMeasure n (invertPosDiagUpper U_S) := by
  rw [← Measure.map_map measurable_totalCholeskyUpperCoordinates measurable_outerInvGram,
    map_outerInvGram_cholWishartMeasure, ← transpose_invertPosDiagUpper_mul_self U_S,
    map_totalCholeskyUpperCoordinates_inverseWishartMeasure hn]

/-- Core matrix-valued map of **Algorithm 3 (`rinvwishart_indirect`, `retcholU = false`)** given an
upper Cholesky factor $U_\Sigma$: computes $U_A = Z U_\Sigma$, $V = U_A^{-1}$, and returns the
symmetric matrix $B = V V^\top$. -/
def rinvwishartIndirectMatrixCore (U_S : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  outerInvGram (rwishartChol U_S z)

/-- Core Cholesky-factor map of **Algorithm 3 (`rinvwishart_indirect`, `retcholU = true`)** given an
upper Cholesky factor $U_\Sigma$: computes $U_A = Z U_\Sigma$, $V = U_A^{-1}$, $B = V V^\top$, and
returns $T = \mathrm{cholU}(B)$. -/
def rinvwishartIndirectCholCore (U_S : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) : TauCeti.upperTriangle m → ℝ :=
  totalCholeskyUpperCoordinates (rinvwishartIndirectMatrixCore U_S z)

@[fun_prop]
theorem measurable_rinvwishartIndirectMatrixCore (U_S : PosDiagUpperTriangular m) :
    Measurable (rinvwishartIndirectMatrixCore U_S) :=
  measurable_outerInvGram.comp (measurable_rwishartChol U_S)

@[fun_prop]
theorem measurable_rinvwishartIndirectCholCore (U_S : PosDiagUpperTriangular m) :
    Measurable (rinvwishartIndirectCholCore U_S) :=
  measurable_totalCholeskyUpperCoordinates.comp (measurable_rinvwishartIndirectMatrixCore U_S)

/-- **Algorithm 3 (`rinvwishart_indirect`)** for `retcholU = false`: given $(S, \mathrm{iscov},
\mathrm{ischolU})$ and a standard upper Bartlett draw $z$, computes
$U_\Sigma = \mathrm{cholesky\_upper}(S, !\mathrm{iscov}, \mathrm{ischolU})$,
$U_A = Z U_\Sigma$, $V = U_A^{-1}$, and returns $B = V V^\top$. -/
def rinvwishartIndirectMatrix (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef)
    (z : TauCeti.upperTriangle m → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  rinvwishartIndirectMatrixCore (choleskyUpper S (!iscov) ischolU hS) z

/-- **Algorithm 3 (`rinvwishart_indirect`)** for `retcholU = true`: given $(S, \mathrm{iscov},
\mathrm{ischolU})$ and a standard upper Bartlett draw $z$, computes
$U_\Sigma = \mathrm{cholesky\_upper}(S, !\mathrm{iscov}, \mathrm{ischolU})$,
$U_A = Z U_\Sigma$, $V = U_A^{-1}$, $B = V V^\top$, and returns $T = \mathrm{cholU}(B)$. -/
def rinvwishartIndirectChol (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef)
    (z : TauCeti.upperTriangle m → ℝ) : TauCeti.upperTriangle m → ℝ :=
  rinvwishartIndirectCholCore (choleskyUpper S (!iscov) ischolU hS) z

@[fun_prop]
theorem measurable_rinvwishartIndirectMatrix (S : Matrix (Fin m) (Fin m) ℝ)
    (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    Measurable (rinvwishartIndirectMatrix S iscov ischolU hS) :=
  measurable_rinvwishartIndirectMatrixCore _

@[fun_prop]
theorem measurable_rinvwishartIndirectChol (S : Matrix (Fin m) (Fin m) ℝ)
    (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    Measurable (rinvwishartIndirectChol S iscov ischolU hS) :=
  measurable_rinvwishartIndirectCholCore _

/-- Output distribution of **Algorithm 3 (`rinvwishart_indirect`)** when `retcholU = false`. -/
def rinvwishartIndirectMatrixMeasure (n : ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
  (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)).map
    (rinvwishartIndirectMatrix S iscov ischolU hS)

/-- Output distribution of **Algorithm 3 (`rinvwishart_indirect`)** when `retcholU = true`. -/
def rinvwishartIndirectCholMeasure (n : ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    Measure (TauCeti.upperTriangle m → ℝ) :=
  (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)).map
    (rinvwishartIndirectChol S iscov ischolU hS)

/-- **Distributional correctness of Algorithm 3 (`rinvwishart_indirect`, `retcholU = false`)**:
for $n > m - 1$ and all four parameterizations $(S, \mathrm{iscov}, \mathrm{ischolU})$, the random
matrix $B = V V^\top$ returned by Algorithm 3 has law
`TauCeti.Probability.inverseWishartMeasure n (targetPrecisionMatrix S iscov ischolU)`. -/
theorem rinvwishartIndirectMatrixMeasure_eq_inverseWishartMeasure (hn : (m : ℝ) - 1 < n)
    (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    rinvwishartIndirectMatrixMeasure n S iscov ischolU hS =
      TauCeti.Probability.inverseWishartMeasure n (targetPrecisionMatrix S iscov ischolU) := by
  set U_S := choleskyUpper S (!iscov) ischolU hS
  change (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)).map
      (outerInvGram ∘ rwishartChol U_S) = _
  rw [← Measure.map_map measurable_outerInvGram (measurable_rwishartChol U_S),
    ← rwishartCholMeasure_def, rwishartCholMeasure_eq_cholWishartMeasure hn U_S,
    map_outerInvGram_cholWishartMeasure,
    inv_transpose_choleskyUpper_not_mul_self_eq_targetPrecisionMatrix]

/-- **Distributional correctness of Algorithm 3 (`rinvwishart_indirect`, `retcholU = true`)**:
for $n > m - 1$ and all four parameterizations $(S, \mathrm{iscov}, \mathrm{ischolU})$, the upper
Cholesky factor $T = \mathrm{cholU}(B)$ returned by Algorithm 3 has law
`cholInvWishartMeasure n (choleskyUpper S iscov ischolU hS)`. -/
theorem rinvwishartIndirectCholMeasure_eq_cholInvWishartMeasure (hn : (m : ℝ) - 1 < n)
    (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    rinvwishartIndirectCholMeasure n S iscov ischolU hS =
      cholInvWishartMeasure n (choleskyUpper S iscov ischolU hS) := by
  set U_S := choleskyUpper S (!iscov) ischolU hS
  change (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)).map
      ((totalCholeskyUpperCoordinates ∘ outerInvGram) ∘ rwishartChol U_S) = _
  rw [← Measure.map_map
      (measurable_totalCholeskyUpperCoordinates.comp measurable_outerInvGram)
      (measurable_rwishartChol U_S),
    ← rwishartCholMeasure_def, rwishartCholMeasure_eq_cholWishartMeasure hn U_S,
    map_totalCholeskyUpperCoordinates_outerInvGram_cholWishartMeasure hn,
    ← choleskyUpper_not_invert, Bool.not_not]

/-- Random-variable law for Algorithm 3 (`rinvwishart_indirect`, `retcholU = false`). -/
theorem hasLaw_rinvwishartIndirectMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hn : (m : ℝ) - 1 < n) (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef)
    {Z : Ω → TauCeti.upperTriangle m → ℝ}
    (hZ : HasLaw Z (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)) P) :
    HasLaw (fun ω ↦ rinvwishartIndirectMatrix S iscov ischolU hS (Z ω))
      (TauCeti.Probability.inverseWishartMeasure n (targetPrecisionMatrix S iscov ischolU)) P := by
  rw [← rinvwishartIndirectMatrixMeasure_eq_inverseWishartMeasure hn S iscov ischolU hS,
    rinvwishartIndirectMatrixMeasure]
  exact hasLaw_comp_measurable hZ (measurable_rinvwishartIndirectMatrix S iscov ischolU hS)

/-- Random-variable law for Algorithm 3 (`rinvwishart_indirect`, `retcholU = true`). -/
theorem hasLaw_rinvwishartIndirectChol {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hn : (m : ℝ) - 1 < n) (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef)
    {Z : Ω → TauCeti.upperTriangle m → ℝ}
    (hZ : HasLaw Z (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)) P) :
    HasLaw (fun ω ↦ rinvwishartIndirectChol S iscov ischolU hS (Z ω))
      (cholInvWishartMeasure n (choleskyUpper S iscov ischolU hS)) P := by
  rw [← rinvwishartIndirectCholMeasure_eq_cholInvWishartMeasure hn S iscov ischolU hS,
    rinvwishartIndirectCholMeasure]
  exact hasLaw_comp_measurable hZ (measurable_rinvwishartIndirectChol S iscov ischolU hS)

/-! ### Algorithm 4 (`rinvwishart_chol`) -/

/-- **Algorithm 4 (`rinvwishart_chol`) transformation**: given an upper Cholesky factor $U_\Omega$
and an upper-triangular coordinate vector $z$ for the inverse-Wishart Bartlett factor $Z$, computes
$C = Z^{-1}$ (`upperInvCoordinates m z`) and returns the upper-triangular coordinate vector of
$U_B = C U_\Omega$. -/
def rinvwishartChol (U_Ω : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) : TauCeti.upperTriangle m → ℝ :=
  upperRightMul m U_Ω.1 (upperInvCoordinates m z)

theorem rinvwishartChol_def (U_Ω : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) :
    rinvwishartChol U_Ω z = upperRightMul m U_Ω.1 (upperInvCoordinates m z) :=
  (rfl)

theorem rinvwishartChol_eq_upperLeftDivCoordinates (U_Ω : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) :
    rinvwishartChol U_Ω z = upperLeftDivCoordinates m U_Ω.1 z :=
  (upperLeftDivCoordinates_def U_Ω.1 z).symm

@[simp]
theorem rinvwishartChol_apply (U_Ω : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) (ij : TauCeti.upperTriangle m) :
    rinvwishartChol U_Ω z ij =
      (upperTriangleMatrix m (upperInvCoordinates m z) * U_Ω.1) ij.1.1 ij.1.2 := by
  rw [rinvwishartChol_def, upperRightMul_apply]

theorem upperTriangleMatrix_rinvwishartChol (U_Ω : PosDiagUpperTriangular m)
    {z : TauCeti.upperTriangle m → ℝ} (hz : IsUnit (upperTriangleMatrix m z).det) :
    upperTriangleMatrix m (rinvwishartChol U_Ω z) =
      (upperTriangleMatrix m z)⁻¹ * U_Ω.1 := by
  rw [rinvwishartChol_eq_upperLeftDivCoordinates,
    upperTriangleMatrix_upperLeftDivCoordinates U_Ω.2.1 hz]

@[simp]
theorem rinvwishartChol_posDiagUpperOne (z : TauCeti.upperTriangle m → ℝ) :
    rinvwishartChol (posDiagUpperOne m) z = upperInvCoordinates m z := by
  rw [rinvwishartChol_def, coe_posDiagUpperOne, upperRightMul_one, ContinuousLinearMap.id_apply]

@[fun_prop]
theorem measurable_rinvwishartChol (U_Ω : PosDiagUpperTriangular m) :
    Measurable (rinvwishartChol U_Ω) :=
  (upperRightMul m U_Ω.1).continuous.measurable.comp (measurable_upperInvCoordinates m)

/-- The output distribution of **Algorithm 4 (`rinvwishart_chol`)**: the pushforward of the product
inverse-Wishart Bartlett coordinate measure under `rinvwishartChol U_Ω`. -/
def rinvwishartCholMeasure (n : ℝ) (U_Ω : PosDiagUpperTriangular m) :
    Measure (TauCeti.upperTriangle m → ℝ) :=
  (Measure.pi (invBartlettCoordinateMeasure (m := m) n)).map (rinvwishartChol U_Ω)

theorem rinvwishartCholMeasure_def (n : ℝ) (U_Ω : PosDiagUpperTriangular m) :
    rinvwishartCholMeasure n U_Ω =
      (Measure.pi (invBartlettCoordinateMeasure (m := m) n)).map (rinvwishartChol U_Ω) :=
  (rfl)

/-- The inverted upper-triangular matrix $C = Z^{-1}$ computed in line 9 of Algorithm 4
(`rinvwishart_chol`) has distribution $\mathrm{chol}\mathcal{W}^{-1}_m(n, I_m)$. -/
theorem map_upperInvCoordinates_pi_invBartlettCoordinateMeasure (hn : (m : ℝ) - 1 < n) :
    (Measure.pi (invBartlettCoordinateMeasure (m := m) n)).map (upperInvCoordinates m) =
      cholInvWishartMeasure n (posDiagUpperOne m) := by
  have h := map_upperLeftDivCoordinates_pi_invBartlettCoordinateMeasure hn (posDiagUpperOne m)
  have hfun : upperLeftDivCoordinates m (posDiagUpperOne m).1 = upperInvCoordinates m := by
    funext z
    rw [← rinvwishartChol_eq_upperLeftDivCoordinates, rinvwishartChol_posDiagUpperOne]
  rwa [hfun] at h

/-- **Distributional correctness of Algorithm 4 (`rinvwishart_chol`)**: for $n > m - 1$ and any
upper Cholesky factor $U_\Omega \in \mathrm{PosDiagUpperTriangular}(m)$, the output measure
`rinvwishartCholMeasure n U_Ω` of Algorithm 4 is `cholInvWishartMeasure n U_Ω`. -/
theorem rinvwishartCholMeasure_eq_cholInvWishartMeasure (hn : (m : ℝ) - 1 < n)
    (U_Ω : PosDiagUpperTriangular m) :
    rinvwishartCholMeasure n U_Ω = cholInvWishartMeasure n U_Ω := by
  rw [rinvwishartCholMeasure_def, funext (rinvwishartChol_eq_upperLeftDivCoordinates U_Ω),
    map_upperLeftDivCoordinates_pi_invBartlettCoordinateMeasure hn U_Ω]

/-- **Random-variable law for Algorithm 4 (`rinvwishart_chol`)**: if $Z$ has the product
inverse-Wishart Bartlett distribution of degree $n > m - 1$, then `rinvwishartChol U_Ω (Z ω)` has
law `cholInvWishartMeasure n U_Ω`. -/
theorem hasLaw_rinvwishartChol {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hn : (m : ℝ) - 1 < n) (U_Ω : PosDiagUpperTriangular m)
    {Z : Ω → TauCeti.upperTriangle m → ℝ}
    (hZ : HasLaw Z (Measure.pi (invBartlettCoordinateMeasure (m := m) n)) P) :
    HasLaw (fun ω ↦ rinvwishartChol U_Ω (Z ω)) (cholInvWishartMeasure n U_Ω) P := by
  rw [← rinvwishartCholMeasure_eq_cholInvWishartMeasure hn U_Ω, rinvwishartCholMeasure_def]
  exact hasLaw_comp_measurable hZ (measurable_rinvwishartChol U_Ω)

/-! ### Algorithm 5 (`rinvwishart_direct`) and equivalence with Algorithm 3 -/

/-- Core Cholesky-factor map of **Algorithm 5 (`rinvwishart_direct`, `retcholU = true`)** given an
upper Cholesky factor $U_\Omega$: generates $U_B = Z^{-1} U_\Omega$ via `rinvwishartChol U_Ω` and
returns $U_B$. -/
def rinvwishartDirectCholCore (U_Ω : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) : TauCeti.upperTriangle m → ℝ :=
  rinvwishartChol U_Ω z

/-- Core matrix-valued map of **Algorithm 5 (`rinvwishart_direct`, `retcholU = false`)** given an
upper Cholesky factor $U_\Omega$: generates $U_B = Z^{-1} U_\Omega$ via `rinvwishartChol U_Ω` and
returns the symmetric Gram matrix $B = U_B^\top U_B$. -/
def rinvwishartDirectMatrixCore (U_Ω : PosDiagUpperTriangular m)
    (z : TauCeti.upperTriangle m → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  upperTriangleGram m (rinvwishartChol U_Ω z)

@[fun_prop]
theorem measurable_rinvwishartDirectCholCore (U_Ω : PosDiagUpperTriangular m) :
    Measurable (rinvwishartDirectCholCore U_Ω) :=
  measurable_rinvwishartChol U_Ω

@[fun_prop]
theorem measurable_rinvwishartDirectMatrixCore (U_Ω : PosDiagUpperTriangular m) :
    Measurable (rinvwishartDirectMatrixCore U_Ω) :=
  (measurable_upperTriangleGram m).comp (measurable_rinvwishartChol U_Ω)

/-- **Algorithm 5 (`rinvwishart_direct`)** for `retcholU = true`: given $(S, \mathrm{iscov},
\mathrm{ischolU})$ and an inverse-Wishart Bartlett draw $z$, computes
$U_\Omega = \mathrm{cholesky\_upper}(S, \mathrm{iscov}, \mathrm{ischolU})$ and returns
$U_B = \mathrm{rinvwishart\_chol}(m, n, U_\Omega)(z)$. -/
def rinvwishartDirectChol (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef)
    (z : TauCeti.upperTriangle m → ℝ) : TauCeti.upperTriangle m → ℝ :=
  rinvwishartDirectCholCore (choleskyUpper S iscov ischolU hS) z

/-- **Algorithm 5 (`rinvwishart_direct`)** for `retcholU = false`: given $(S, \mathrm{iscov},
\mathrm{ischolU})$ and an inverse-Wishart Bartlett draw $z$, computes
$U_\Omega = \mathrm{cholesky\_upper}(S, \mathrm{iscov}, \mathrm{ischolU})$,
$U_B = \mathrm{rinvwishart\_chol}(m, n, U_\Omega)(z)$, and returns $B = U_B^\top U_B$. -/
def rinvwishartDirectMatrix (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef)
    (z : TauCeti.upperTriangle m → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  rinvwishartDirectMatrixCore (choleskyUpper S iscov ischolU hS) z

@[fun_prop]
theorem measurable_rinvwishartDirectChol (S : Matrix (Fin m) (Fin m) ℝ)
    (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    Measurable (rinvwishartDirectChol S iscov ischolU hS) :=
  measurable_rinvwishartDirectCholCore _

@[fun_prop]
theorem measurable_rinvwishartDirectMatrix (S : Matrix (Fin m) (Fin m) ℝ)
    (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    Measurable (rinvwishartDirectMatrix S iscov ischolU hS) :=
  measurable_rinvwishartDirectMatrixCore _

/-- Output distribution of **Algorithm 5 (`rinvwishart_direct`)** when `retcholU = true`. -/
def rinvwishartDirectCholMeasure (n : ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    Measure (TauCeti.upperTriangle m → ℝ) :=
  (Measure.pi (invBartlettCoordinateMeasure (m := m) n)).map
    (rinvwishartDirectChol S iscov ischolU hS)

/-- Output distribution of **Algorithm 5 (`rinvwishart_direct`)** when `retcholU = false`. -/
def rinvwishartDirectMatrixMeasure (n : ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
  (Measure.pi (invBartlettCoordinateMeasure (m := m) n)).map
    (rinvwishartDirectMatrix S iscov ischolU hS)

/-- **Distributional correctness of Algorithm 5 (`rinvwishart_direct`, `retcholU = true`)**:
for $n > m - 1$ and all four parameterizations $(S, \mathrm{iscov}, \mathrm{ischolU})$, the random
upper Cholesky factor $U_B$ returned by Algorithm 5 has law
`cholInvWishartMeasure n (choleskyUpper S iscov ischolU hS)`. -/
theorem rinvwishartDirectCholMeasure_eq_cholInvWishartMeasure (hn : (m : ℝ) - 1 < n)
    (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    rinvwishartDirectCholMeasure n S iscov ischolU hS =
      cholInvWishartMeasure n (choleskyUpper S iscov ischolU hS) :=
  rinvwishartCholMeasure_eq_cholInvWishartMeasure hn (choleskyUpper S iscov ischolU hS)

/-- **Distributional correctness of Algorithm 5 (`rinvwishart_direct`, `retcholU = false`)**:
for $n > m - 1$ and all four parameterizations $(S, \mathrm{iscov}, \mathrm{ischolU})$, the random
matrix $B = U_B^\top U_B$ returned by Algorithm 5 has law
`TauCeti.Probability.inverseWishartMeasure n (targetPrecisionMatrix S iscov ischolU)`. -/
theorem rinvwishartDirectMatrixMeasure_eq_inverseWishartMeasure (hn : (m : ℝ) - 1 < n)
    (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    rinvwishartDirectMatrixMeasure n S iscov ischolU hS =
      TauCeti.Probability.inverseWishartMeasure n (targetPrecisionMatrix S iscov ischolU) := by
  set U_Ω := choleskyUpper S iscov ischolU hS
  change (Measure.pi (invBartlettCoordinateMeasure (m := m) n)).map
      (upperTriangleGram m ∘ rinvwishartChol U_Ω) = _
  rw [← Measure.map_map (measurable_upperTriangleGram m) (measurable_rinvwishartChol U_Ω),
    ← rinvwishartCholMeasure_def, rinvwishartCholMeasure_eq_cholInvWishartMeasure hn U_Ω,
    map_upperTriangleGram_cholInvWishartMeasure,
    transpose_choleskyUpper_mul_self_eq_targetPrecisionMatrix]

/-- **Equivalence of Algorithm 5 (`rinvwishart_direct`) and Algorithm 3 (`rinvwishart_indirect`)
for Cholesky factors (`retcholU = true`)**: across all four scale parameterizations
($\Sigma, U_\Sigma, \Omega, U_\Omega$), both algorithms produce the exact same distribution
`cholInvWishartMeasure n (choleskyUpper S iscov ischolU hS)`. -/
theorem rinvwishartDirectCholMeasure_eq_rinvwishartIndirectCholMeasure (hn : (m : ℝ) - 1 < n)
    (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    rinvwishartDirectCholMeasure n S iscov ischolU hS =
      rinvwishartIndirectCholMeasure n S iscov ischolU hS := by
  rw [rinvwishartDirectCholMeasure_eq_cholInvWishartMeasure hn,
    rinvwishartIndirectCholMeasure_eq_cholInvWishartMeasure hn]

/-- **Equivalence of Algorithm 5 (`rinvwishart_direct`) and Algorithm 3 (`rinvwishart_indirect`)
for full inverse-Wishart matrices (`retcholU = false`)**: across all four scale parameterizations
($\Sigma, U_\Sigma, \Omega, U_\Omega$), both algorithms produce the exact same distribution
`TauCeti.Probability.inverseWishartMeasure n (targetPrecisionMatrix S iscov ischolU)`. -/
theorem rinvwishartDirectMatrixMeasure_eq_rinvwishartIndirectMatrixMeasure (hn : (m : ℝ) - 1 < n)
    (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef) :
    rinvwishartDirectMatrixMeasure n S iscov ischolU hS =
      rinvwishartIndirectMatrixMeasure n S iscov ischolU hS := by
  rw [rinvwishartDirectMatrixMeasure_eq_inverseWishartMeasure hn,
    rinvwishartIndirectMatrixMeasure_eq_inverseWishartMeasure hn]

/-- Random-variable law for Algorithm 5 (`rinvwishart_direct`, `retcholU = true`). -/
theorem hasLaw_rinvwishartDirectChol {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hn : (m : ℝ) - 1 < n) (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef)
    {Z : Ω → TauCeti.upperTriangle m → ℝ}
    (hZ : HasLaw Z (Measure.pi (invBartlettCoordinateMeasure (m := m) n)) P) :
    HasLaw (fun ω ↦ rinvwishartDirectChol S iscov ischolU hS (Z ω))
      (cholInvWishartMeasure n (choleskyUpper S iscov ischolU hS)) P := by
  rw [← rinvwishartDirectCholMeasure_eq_cholInvWishartMeasure hn S iscov ischolU hS,
    rinvwishartDirectCholMeasure]
  exact hasLaw_comp_measurable hZ (measurable_rinvwishartDirectChol S iscov ischolU hS)

/-- Random-variable law for Algorithm 5 (`rinvwishart_direct`, `retcholU = false`). -/
theorem hasLaw_rinvwishartDirectMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hn : (m : ℝ) - 1 < n) (S : Matrix (Fin m) (Fin m) ℝ) (iscov ischolU : Bool)
    (hS : if ischolU then S.IsUpperTriangular ∧ ∀ i, 0 < S i i else S.PosDef)
    {Z : Ω → TauCeti.upperTriangle m → ℝ}
    (hZ : HasLaw Z (Measure.pi (invBartlettCoordinateMeasure (m := m) n)) P) :
    HasLaw (fun ω ↦ rinvwishartDirectMatrix S iscov ischolU hS (Z ω))
      (TauCeti.Probability.inverseWishartMeasure n (targetPrecisionMatrix S iscov ischolU)) P := by
  rw [← rinvwishartDirectMatrixMeasure_eq_inverseWishartMeasure hn S iscov ischolU hS,
    rinvwishartDirectMatrixMeasure]
  exact hasLaw_comp_measurable hZ (measurable_rinvwishartDirectMatrix S iscov ischolU hS)

/-! ### Section 4 and Table 1: $\mathcal{O}(m^3)$ BLAS and LAPACK operation count comparison -/

/-- Counts of $\mathcal{O}(m^3)$ BLAS and LAPACK operations:
* `trtri`: triangular matrix inversion (`TRTRI`, LAPACK),
* `trmm`: multiplication by a triangular matrix (`TRMM`, BLAS),
* `potrf`: Cholesky factorization (`POTRF`, LAPACK). -/
@[ext]
structure OpCounts where
  /-- Number of `TRTRI` (triangular matrix inversion) operations. -/
  trtri : ℕ
  /-- Number of `TRMM` (triangular matrix multiplication) operations. -/
  trmm : ℕ
  /-- Number of `POTRF` (Cholesky factorization) operations. -/
  potrf : ℕ
  deriving DecidableEq, Repr

namespace OpCounts

/-- Zero operation counts (`0` `TRTRI`, `0` `TRMM`, `0` `POTRF`). -/
instance instZeroOpCounts : Zero OpCounts := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition of operation counts. -/
instance instAddOpCounts : Add OpCounts :=
  ⟨fun a b ↦ ⟨a.trtri + b.trtri, a.trmm + b.trmm, a.potrf + b.potrf⟩⟩

@[simp]
theorem zero_trtri : (0 : OpCounts).trtri = 0 := (rfl)

@[simp]
theorem zero_trmm : (0 : OpCounts).trmm = 0 := (rfl)

@[simp]
theorem zero_potrf : (0 : OpCounts).potrf = 0 := (rfl)

@[simp]
theorem add_trtri (a b : OpCounts) : (a + b).trtri = a.trtri + b.trtri := (rfl)

@[simp]
theorem add_trmm (a b : OpCounts) : (a + b).trmm = a.trmm + b.trmm := (rfl)

@[simp]
theorem add_potrf (a b : OpCounts) : (a + b).potrf = a.potrf + b.potrf := (rfl)

/-- Total number of $\mathcal{O}(m^3)$ BLAS and LAPACK operations. -/
def total (c : OpCounts) : ℕ :=
  c.trtri + c.trmm + c.potrf

@[simp]
theorem total_mk (a b c : ℕ) : (OpCounts.mk a b c).total = a + b + c := (rfl)

end OpCounts

/-- Number of diagonal (chi) PRNG draws in `TauCeti.upperTriangle m`: both Algorithm 1
(`rwishart_chol`) and Algorithm 4 (`rinvwishart_chol`) draw `m` independent chi variates. -/
theorem card_upperTriangle_diag (m : ℕ) :
    Fintype.card {ij : TauCeti.upperTriangle m // ij.1.1 = ij.1.2} = m := by
  let e : {ij : TauCeti.upperTriangle m // ij.1.1 = ij.1.2} ≃ Fin m :=
    { toFun := fun x ↦ x.1.1.2
      invFun := fun j ↦ ⟨⟨(j, j), le_rfl⟩, rfl⟩
      left_inv := fun ⟨⟨⟨i, j⟩, _⟩, h⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext h.symm rfl))
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Number of strictly upper-triangular (standard normal) PRNG draws in `TauCeti.upperTriangle m`:
both Algorithm 1 (`rwishart_chol`) and Algorithm 4 (`rinvwishart_chol`) draw $m(m-1)/2$ independent
standard normal variates. -/
theorem card_upperTriangle_strict (m : ℕ) :
    Fintype.card {ij : TauCeti.upperTriangle m // ij.1.1 ≠ ij.1.2} = m * (m - 1) / 2 := by
  let e : {ij : TauCeti.upperTriangle m // ij.1.1 ≠ ij.1.2} ≃ Σ j : Fin m, Fin j.1 :=
    { toFun := fun x ↦ ⟨x.1.1.2, ⟨x.1.1.1.1, lt_of_le_of_ne x.1.2 (mt Fin.ext x.2)⟩⟩
      invFun := fun y ↦
        ⟨⟨(⟨y.2.1, y.2.2.trans y.1.2⟩, y.1), le_of_lt y.2.2⟩,
          fun h ↦ ne_of_lt y.2.2 (congrArg Fin.val h)⟩
      left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h2 : ∀ n : ℕ, 2 * (∑ j : Fin n, j.1) = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last, mul_add]
      simp only [Fin.val_castSucc, ih, Nat.add_sub_cancel]
      cases k with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel]
        ring
  exact (Nat.div_eq_of_eq_mul_right (by decide) (h2 m).symm).symm

/-- Cost of a single `TRTRI` (triangular matrix inversion $U^{-1}$) operation. -/
def trtriOp : OpCounts := ⟨1, 0, 0⟩

/-- Cost of a single `TRMM` (multiplication by a triangular matrix) operation. -/
def trmmOp : OpCounts := ⟨0, 1, 0⟩

/-- Cost of a single `POTRF` (Cholesky factorization $\mathrm{cholU}(X)$) operation. -/
def potrfOp : OpCounts := ⟨0, 0, 1⟩

/-- Compositional $\mathcal{O}(m^3)$ operation count of **Algorithm 1 (`rwishart_chol`)**:
line 9 performs one triangular matrix multiplication $U_A \gets Z U_\Sigma$ (`trmmOp`). -/
def rwishartCholOpCounts : OpCounts :=
  trmmOp

/-- Compositional $\mathcal{O}(m^3)$ operation count of **Algorithm 2 (`cholesky_upper`)**:
* when `invert = true`: an initial `POTRF` if `ischolU = false`, followed by $C \gets U^{-1}$
  (`trtriOp`), $P \gets C C^\top$ (`trmmOp`), and $\mathrm{cholU}(P)$ (`potrfOp`);
* when `invert = false`: zero operations if `ischolU = true`, and one `POTRF` if
  `ischolU = false`. -/
def choleskyUpperOpCounts (invert ischolU : Bool) : OpCounts :=
  if invert then
    (if ischolU then 0 else potrfOp) + trtriOp + trmmOp + potrfOp
  else
    if ischolU then 0 else potrfOp

/-- Compositional $\mathcal{O}(m^3)$ operation count of **Algorithm 3 (`rinvwishart_indirect`)**:
calls `cholesky_upper(S, !iscov, ischolU)`, `rwishart_chol(m, n, U_Σ)`, computes $V \gets U_A^{-1}$
(`trtriOp`) and $B \gets V V^\top$ (`trmmOp`), and if `retcholU = true` computes
$T \gets \mathrm{cholU}(B)$ (`potrfOp`). -/
def rinvwishartIndirectOpCounts (iscov ischolU retcholU : Bool) : OpCounts :=
  choleskyUpperOpCounts (!iscov) ischolU +
    rwishartCholOpCounts +
    trtriOp +
    trmmOp +
    (if retcholU then potrfOp else 0)

/-- Compositional $\mathcal{O}(m^3)$ operation count of **Algorithm 4 (`rinvwishart_chol`)**:
line 9 computes $C \gets Z^{-1}$ (`trtriOp`) and line 10 computes $U_B \gets C U_\Omega$
(`trmmOp`). -/
def rinvwishartCholOpCounts : OpCounts :=
  trtriOp + trmmOp

/-- Compositional $\mathcal{O}(m^3)$ operation count of **Algorithm 5 (`rinvwishart_direct`)**:
calls `cholesky_upper(S, iscov, ischolU)` and `rinvwishart_chol(m, n, U_Ω)`, and if
`retcholU = false` computes $B \gets U_B^\top U_B$ (`trmmOp`). -/
def rinvwishartDirectOpCounts (iscov ischolU retcholU : Bool) : OpCounts :=
  choleskyUpperOpCounts iscov ischolU +
    rinvwishartCholOpCounts +
    (if retcholU then 0 else trmmOp)

/-! #### Exact evaluation of every entry of Table 1 -/

/-- Table 1, Row 1 ($S = \Sigma$, `iscov = true, ischolU = false`), Algorithm 3
(`rinvwishart_indirect`), full matrix (`retcholU = false`): `(TRTRI, TRMM, POTRF) = (1, 2, 1)`. -/
@[simp]
theorem table1_sigma_indirect_matrix :
    rinvwishartIndirectOpCounts true false false = ⟨1, 2, 1⟩ := (rfl)

/-- Table 1, Row 1 ($S = \Sigma$, `iscov = true, ischolU = false`), Algorithm 3
(`rinvwishart_indirect`), Cholesky factor (`retcholU = true`):
`(TRTRI, TRMM, POTRF) = (1, 2, 2)`. -/
@[simp]
theorem table1_sigma_indirect_chol :
    rinvwishartIndirectOpCounts true false true = ⟨1, 2, 2⟩ := (rfl)

/-- Table 1, Row 1 ($S = \Sigma$, `iscov = true, ischolU = false`), Algorithm 5
(`rinvwishart_direct`), full matrix (`retcholU = false`): `(TRTRI, TRMM, POTRF) = (2, 3, 2)`. -/
@[simp]
theorem table1_sigma_direct_matrix :
    rinvwishartDirectOpCounts true false false = ⟨2, 3, 2⟩ := (rfl)

/-- Table 1, Row 1 ($S = \Sigma$, `iscov = true, ischolU = false`), Algorithm 5
(`rinvwishart_direct`), Cholesky factor (`retcholU = true`):
`(TRTRI, TRMM, POTRF) = (2, 2, 2)`. -/
@[simp]
theorem table1_sigma_direct_chol :
    rinvwishartDirectOpCounts true false true = ⟨2, 2, 2⟩ := (rfl)

/-- Table 1, Row 2 ($S = U_\Sigma$, `iscov = true, ischolU = true`), Algorithm 3
(`rinvwishart_indirect`), full matrix (`retcholU = false`): `(TRTRI, TRMM, POTRF) = (1, 2, 0)`. -/
@[simp]
theorem table1_cholSigma_indirect_matrix :
    rinvwishartIndirectOpCounts true true false = ⟨1, 2, 0⟩ := (rfl)

/-- Table 1, Row 2 ($S = U_\Sigma$, `iscov = true, ischolU = true`), Algorithm 3
(`rinvwishart_indirect`), Cholesky factor (`retcholU = true`):
`(TRTRI, TRMM, POTRF) = (1, 2, 1)`. -/
@[simp]
theorem table1_cholSigma_indirect_chol :
    rinvwishartIndirectOpCounts true true true = ⟨1, 2, 1⟩ := (rfl)

/-- Table 1, Row 2 ($S = U_\Sigma$, `iscov = true, ischolU = true`), Algorithm 5
(`rinvwishart_direct`), full matrix (`retcholU = false`): `(TRTRI, TRMM, POTRF) = (2, 3, 1)`. -/
@[simp]
theorem table1_cholSigma_direct_matrix :
    rinvwishartDirectOpCounts true true false = ⟨2, 3, 1⟩ := (rfl)

/-- Table 1, Row 2 ($S = U_\Sigma$, `iscov = true, ischolU = true`), Algorithm 5
(`rinvwishart_direct`), Cholesky factor (`retcholU = true`):
`(TRTRI, TRMM, POTRF) = (2, 2, 1)`. -/
@[simp]
theorem table1_cholSigma_direct_chol :
    rinvwishartDirectOpCounts true true true = ⟨2, 2, 1⟩ := (rfl)

/-- Table 1, Row 3 ($S = \Omega$, `iscov = false, ischolU = false`), Algorithm 3
(`rinvwishart_indirect`), full matrix (`retcholU = false`): `(TRTRI, TRMM, POTRF) = (2, 3, 2)`. -/
@[simp]
theorem table1_omega_indirect_matrix :
    rinvwishartIndirectOpCounts false false false = ⟨2, 3, 2⟩ := (rfl)

/-- Table 1, Row 3 ($S = \Omega$, `iscov = false, ischolU = false`), Algorithm 3
(`rinvwishart_indirect`), Cholesky factor (`retcholU = true`):
`(TRTRI, TRMM, POTRF) = (2, 3, 3)`. -/
@[simp]
theorem table1_omega_indirect_chol :
    rinvwishartIndirectOpCounts false false true = ⟨2, 3, 3⟩ := (rfl)

/-- Table 1, Row 3 ($S = \Omega$, `iscov = false, ischolU = false`), Algorithm 5
(`rinvwishart_direct`), full matrix (`retcholU = false`): `(TRTRI, TRMM, POTRF) = (1, 2, 1)`. -/
@[simp]
theorem table1_omega_direct_matrix :
    rinvwishartDirectOpCounts false false false = ⟨1, 2, 1⟩ := (rfl)

/-- Table 1, Row 3 ($S = \Omega$, `iscov = false, ischolU = false`), Algorithm 5
(`rinvwishart_direct`), Cholesky factor (`retcholU = true`):
`(TRTRI, TRMM, POTRF) = (1, 1, 1)`. -/
@[simp]
theorem table1_omega_direct_chol :
    rinvwishartDirectOpCounts false false true = ⟨1, 1, 1⟩ := (rfl)

/-- Table 1, Row 4 ($S = U_\Omega$, `iscov = false, ischolU = true`), Algorithm 3
(`rinvwishart_indirect`), full matrix (`retcholU = false`): `(TRTRI, TRMM, POTRF) = (2, 3, 1)`. -/
@[simp]
theorem table1_cholOmega_indirect_matrix :
    rinvwishartIndirectOpCounts false true false = ⟨2, 3, 1⟩ := (rfl)

/-- Table 1, Row 4 ($S = U_\Omega$, `iscov = false, ischolU = true`), Algorithm 3
(`rinvwishart_indirect`), Cholesky factor (`retcholU = true`):
`(TRTRI, TRMM, POTRF) = (2, 3, 2)`. -/
@[simp]
theorem table1_cholOmega_indirect_chol :
    rinvwishartIndirectOpCounts false true true = ⟨2, 3, 2⟩ := (rfl)

/-- Table 1, Row 4 ($S = U_\Omega$, `iscov = false, ischolU = true`), Algorithm 5
(`rinvwishart_direct`), full matrix (`retcholU = false`): `(TRTRI, TRMM, POTRF) = (1, 2, 0)`. -/
@[simp]
theorem table1_cholOmega_direct_matrix :
    rinvwishartDirectOpCounts false true false = ⟨1, 2, 0⟩ := (rfl)

/-- Table 1, Row 4 ($S = U_\Omega$, `iscov = false, ischolU = true`), Algorithm 5
(`rinvwishart_direct`), Cholesky factor (`retcholU = true`):
`(TRTRI, TRMM, POTRF) = (1, 1, 0)`. -/
@[simp]
theorem table1_cholOmega_direct_chol :
    rinvwishartDirectOpCounts false true true = ⟨1, 1, 0⟩ := (rfl)

/-! #### Section 4 optimality and efficiency comparison theorems -/

/-- When parameterized by a covariance matrix $\Sigma$ or its upper Cholesky factor $U_\Sigma$
(`iscov = true`), Algorithm 3 (`rinvwishart_indirect`) requires strictly fewer `TRTRI` operations
and no more `TRMM` or `POTRF` operations than Algorithm 5 (`rinvwishart_direct`). -/
theorem rinvwishartIndirect_componentwise_le_direct_of_iscov (ischolU retcholU : Bool) :
    (rinvwishartIndirectOpCounts true ischolU retcholU).trtri <
        (rinvwishartDirectOpCounts true ischolU retcholU).trtri ∧
      (rinvwishartIndirectOpCounts true ischolU retcholU).trmm ≤
        (rinvwishartDirectOpCounts true ischolU retcholU).trmm ∧
      (rinvwishartIndirectOpCounts true ischolU retcholU).potrf ≤
        (rinvwishartDirectOpCounts true ischolU retcholU).potrf := by
  cases ischolU <;> cases retcholU <;> decide

/-- When parameterized by a covariance matrix $\Sigma$ or its upper Cholesky factor $U_\Sigma$
(`iscov = true`), Algorithm 3 (`rinvwishart_indirect`) requires strictly fewer total
$\mathcal{O}(m^3)$ operations than Algorithm 5 (`rinvwishart_direct`). -/
theorem rinvwishartIndirect_total_lt_direct_of_iscov (ischolU retcholU : Bool) :
    (rinvwishartIndirectOpCounts true ischolU retcholU).total <
      (rinvwishartDirectOpCounts true ischolU retcholU).total := by
  cases ischolU <;> cases retcholU <;> decide

/-- When parameterized by a precision matrix $\Omega = \Sigma^{-1}$ or its upper Cholesky factor
$U_\Omega$ (`iscov = false`), Algorithm 5 (`rinvwishart_direct`) requires strictly fewer `TRTRI`,
strictly fewer `TRMM`, and strictly fewer `POTRF` operations than Algorithm 3
(`rinvwishart_indirect`). -/
theorem rinvwishartDirect_componentwise_lt_indirect_of_not_iscov (ischolU retcholU : Bool) :
    (rinvwishartDirectOpCounts false ischolU retcholU).trtri <
        (rinvwishartIndirectOpCounts false ischolU retcholU).trtri ∧
      (rinvwishartDirectOpCounts false ischolU retcholU).trmm <
        (rinvwishartIndirectOpCounts false ischolU retcholU).trmm ∧
      (rinvwishartDirectOpCounts false ischolU retcholU).potrf <
        (rinvwishartIndirectOpCounts false ischolU retcholU).potrf := by
  cases ischolU <;> cases retcholU <;> decide

/-- When parameterized by a precision matrix $\Omega = \Sigma^{-1}$ or its upper Cholesky factor
$U_\Omega$ (`iscov = false`), Algorithm 5 (`rinvwishart_direct`) requires strictly fewer total
$\mathcal{O}(m^3)$ operations than Algorithm 3 (`rinvwishart_indirect`). -/
theorem rinvwishartDirect_total_lt_indirect_of_not_iscov (ischolU retcholU : Bool) :
    (rinvwishartDirectOpCounts false ischolU retcholU).total <
      (rinvwishartIndirectOpCounts false ischolU retcholU).total := by
  cases ischolU <;> cases retcholU <;> decide

/-- For precision parameterizations (`iscov = false`, i.e., $\Omega$ or $U_\Omega$), Algorithm 5
saves `3` $\mathcal{O}(m^3)$ operations over Algorithm 3 when generating full inverse-Wishart
matrices (`retcholU = false`) and `5` $\mathcal{O}(m^3)$ operations when generating Cholesky
factors (`retcholU = true`). -/
theorem rinvwishartDirect_total_savings_of_not_iscov (ischolU : Bool) :
    (rinvwishartIndirectOpCounts false ischolU false).total -
        (rinvwishartDirectOpCounts false ischolU false).total = 3 ∧
      (rinvwishartIndirectOpCounts false ischolU true).total -
        (rinvwishartDirectOpCounts false ischolU true).total = 5 := by
  cases ischolU <;> decide

/-- For precision parameterizations (`iscov = false`, i.e., $\Omega$ or $U_\Omega$), the total
$\mathcal{O}(m^3)$ operation savings of Algorithm 5 over Algorithm 3 is strictly greater when
generating Cholesky factors (`retcholU = true`) than when generating full matrices
(`retcholU = false`), formalizing the observation in Section 4 that the efficiency advantage is
more pronounced when generating random Cholesky factors. -/
theorem rinvwishartDirect_savings_chol_gt_matrix_of_not_iscov (ischolU : Bool) :
    (rinvwishartIndirectOpCounts false ischolU false).total -
        (rinvwishartDirectOpCounts false ischolU false).total <
      (rinvwishartIndirectOpCounts false ischolU true).total -
        (rinvwishartDirectOpCounts false ischolU true).total := by
  cases ischolU <;> decide

/-! ### Concrete $2 \times 2$ non-vacuity benchmark ($m = 2$, $n = 3$) -/

/-- The concrete non-diagonal $2 \times 2$ upper-triangular matrix
$\begin{pmatrix} 2 & 1 \\ 0 & 3 \end{pmatrix}$. -/
def exampleUpperMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i.1 = 0 ∧ j.1 = 0 then 2
    else if i.1 = 0 ∧ j.1 = 1 then 1
    else if i.1 = 1 ∧ j.1 = 1 then 3
    else 0

theorem isUpperTriangular_exampleUpperMatrix2 :
    exampleUpperMatrix2.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hij).elim
  · exact (not_lt_of_ge (by decide) hij).elim
  · rfl
  · exact (lt_irrefl _ hij).elim

theorem diag_pos_exampleUpperMatrix2 (i : Fin 2) :
    0 < exampleUpperMatrix2 i i := by
  fin_cases i
  · change (0 : ℝ) < 2
    norm_num
  · change (0 : ℝ) < 3
    norm_num

/-- Concrete non-diagonal $2 \times 2$ witness in `PosDiagUpperTriangular 2` with diagonal entries
`2` and `3`, off-diagonal entry `1`, and determinant `6`. -/
def examplePosDiagUpper2 : PosDiagUpperTriangular 2 :=
  ⟨exampleUpperMatrix2, isUpperTriangular_exampleUpperMatrix2, diag_pos_exampleUpperMatrix2⟩

theorem examplePosDiagUpper2_offDiag_ne_zero :
    examplePosDiagUpper2.1 0 1 = 1 :=
  (rfl)

theorem det_examplePosDiagUpper2 :
    examplePosDiagUpper2.1.det = 6 := by
  rw [examplePosDiagUpper2.det_eq_prod_diag, Fin.prod_univ_two]
  change (2 : ℝ) * 3 = 6
  norm_num

theorem example_deg_gt : (2 : ℝ) - 1 < (3 : ℝ) := by
  norm_num

/-- Non-vacuity benchmark: at $m = 2$, $n = 3$, the Cholesky-Wishart measure for
`examplePosDiagUpper2` is a probability measure and coincides with the output distribution of
Algorithm 1 (`rwishart_chol`). -/
theorem example_rwishartChol_benchmark :
    IsProbabilityMeasure (cholWishartMeasure 3 examplePosDiagUpper2) ∧
      rwishartCholMeasure 3 examplePosDiagUpper2 = cholWishartMeasure 3 examplePosDiagUpper2 :=
  ⟨isProbabilityMeasure_cholWishartMeasure example_deg_gt examplePosDiagUpper2,
    rwishartCholMeasure_eq_cholWishartMeasure example_deg_gt examplePosDiagUpper2⟩

/-- Non-vacuity benchmark: at $m = 2$, $n = 3$, the Cholesky-inverse-Wishart measure for
`examplePosDiagUpper2` is a probability measure, coincides with the output distribution of
Algorithm 4 (`rinvwishart_chol`), and Algorithm 3 (`rinvwishart_indirect`) and Algorithm 5
(`rinvwishart_direct`) have identical output distributions in both Cholesky and matrix modes. -/
theorem example_rinvwishart_benchmark :
    IsProbabilityMeasure (cholInvWishartMeasure 3 examplePosDiagUpper2) ∧
      rinvwishartCholMeasure 3 examplePosDiagUpper2 =
        cholInvWishartMeasure 3 examplePosDiagUpper2 ∧
      rinvwishartDirectCholMeasure 3 examplePosDiagUpper2.1 false true examplePosDiagUpper2.2 =
        rinvwishartIndirectCholMeasure 3 examplePosDiagUpper2.1 false true examplePosDiagUpper2.2 ∧
      rinvwishartDirectMatrixMeasure 3 examplePosDiagUpper2.1 false true examplePosDiagUpper2.2 =
        rinvwishartIndirectMatrixMeasure 3 examplePosDiagUpper2.1 false true
          examplePosDiagUpper2.2 :=
  ⟨isProbabilityMeasure_cholInvWishartMeasure example_deg_gt examplePosDiagUpper2,
    rinvwishartCholMeasure_eq_cholInvWishartMeasure example_deg_gt examplePosDiagUpper2,
    rinvwishartDirectCholMeasure_eq_rinvwishartIndirectCholMeasure example_deg_gt
      examplePosDiagUpper2.1 false true examplePosDiagUpper2.2,
    rinvwishartDirectMatrixMeasure_eq_rinvwishartIndirectMatrixMeasure example_deg_gt
      examplePosDiagUpper2.1 false true examplePosDiagUpper2.2⟩

/-- Random-variable non-vacuity benchmark: at $m = 2$, $n = 3$ on the canonical product probability
spaces, the Wishart and inverse-Wishart Bartlett decompositions hold with non-degenerate
off-diagonal scale factor `examplePosDiagUpper2`. -/
theorem example_bartlett_iff_benchmark :
    (iIndepFun (fun (ij : TauCeti.upperTriangle 2) (z : TauCeti.upperTriangle 2 → ℝ) ↦ z ij)
        (Measure.pi (upperBartlettCoordinateMeasure (m := 2) 3)) ∧
      HasLaw (fun z ↦ upperRightMul 2 examplePosDiagUpper2.1 z)
        (cholWishartMeasure 3 examplePosDiagUpper2)
        (Measure.pi (upperBartlettCoordinateMeasure (m := 2) 3))) ∧
    (iIndepFun (fun (ij : TauCeti.upperTriangle 2) (z : TauCeti.upperTriangle 2 → ℝ) ↦ z ij)
        (Measure.pi (invBartlettCoordinateMeasure (m := 2) 3)) ∧
      HasLaw (fun z ↦ upperLeftDivCoordinates 2 examplePosDiagUpper2.1 z)
        (cholInvWishartMeasure 3 examplePosDiagUpper2)
        (Measure.pi (invBartlettCoordinateMeasure (m := 2) 3))) := by
  have h1 : HasLaw (fun z ↦ upperRightMul 2 examplePosDiagUpper2.1 z)
      (cholWishartMeasure 3 examplePosDiagUpper2)
      (Measure.pi (upperBartlettCoordinateMeasure (m := 2) 3)) :=
    hasLaw_rwishartChol example_deg_gt examplePosDiagUpper2 ⟨aemeasurable_id, Measure.map_id⟩
  have h2 : HasLaw (fun z ↦ upperLeftDivCoordinates 2 examplePosDiagUpper2.1 z)
      (cholInvWishartMeasure 3 examplePosDiagUpper2)
      (Measure.pi (invBartlettCoordinateMeasure (m := 2) 3)) := by
    simpa [rinvwishartChol_eq_upperLeftDivCoordinates] using
      hasLaw_rinvwishartChol example_deg_gt examplePosDiagUpper2 ⟨aemeasurable_id, Measure.map_id⟩
  exact ⟨⟨((wishart_bartlett_iff example_deg_gt examplePosDiagUpper2).2 h1).1, h1⟩,
    ⟨((invWishart_bartlett_iff example_deg_gt examplePosDiagUpper2).2 h2).1, h2⟩⟩

end Papers.arxiv_2310_15884
