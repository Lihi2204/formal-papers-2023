module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poula Tadros, "Fields and strings on non
   commutative q-deformed spaces", arXiv:2301.03108 (v1), https://arxiv.org/abs/2301.03108.
   Original paper copyright (c) 2023 Poula Tadros, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumMatrix
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
public import Papers.arxiv_2301_03108.Defs
public import Papers.arxiv_2301_03108.NoncommutativeSpaces
public import TauCeti.QuantumGroups.QuantumPlane.ModuleAlgebra
public import TauCeti.QuantumGroups.UqSl2.Hopf

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# String-Scale $q$-Deformed Uncertainty and Quantum Group Symmetries

This module formalizes Sections 5 and 6 of Poula Tadros, *Fields and strings on non commutative
q-deformed spaces*, verified under standard Lean axioms.

## Main declarations

* **Section 5 ($q$-deformed position uncertainty and string length scale)**:
  `qQuadraticOperator_zero`, `qQuadraticOperator_flipRMatrix_one`,
  `qPositionExpectationNorm_nonneg`, `qPositionExpectationNorm_zero`,
  `qPositionExpectationNorm_flipRMatrix_one`, `qStringLength_nonneg`, `qStringLength_zero`,
  `qStringLength_flipRMatrix_one`, `qStringLength_sq`, `commutatorOp_algHom_rMatrixAlgebra`,
  `qDeformed_stdDev_uncertainty`, `qDeformed_variance_uncertainty`,
  `qDeformed_robertson_schrodinger`, `qStringLength_stdDev_uncertainty`,
  `re_complexExpectation_qQuadraticOperator_eq_zero`, `qPositionExpectationNorm_eq_abs_im`.
* **Non-degenerate Hecke realization on `QuantumInformation.QubitSpace 2` ($q = -1$)**:
  `pauliPositionOps`, `pauliPositionOps_isSymmetric`, `pauliPositionOps_hecke_rel`,
  `pauliPositionOps_algHom`, `commutatorOp_pauliPositionOps`, `pauliMaxUncertState`,
  `isNormalizedState_pauliMaxUncertState`, `complexExpectation_pauliPositionOps_eq`,
  `qPositionExpectationNorm_pauliPositionOps_eq`, `qStringLength_pauliPositionOps_eq`,
  `qDeformed_stdDev_uncertainty_pauliMaxUncertState_eq`.
* **Section 6 (quantum group coactions, `TauCeti.UqSl2` module action, and classical collapse)**:
  `heckeQuantumMatrixCoact`, `heckeQuantumSL2Coact`, `heckeUqSl2Rep`,
  `quantumPlane_linear_endomorphism_coeffs`,
  `quantumPlane_linear_endomorphism_diagonal_of_det_ne_zero`,
  `rMatrix_hecke_linear_endomorphism_diagonal_of_det_ne_zero`, `heckeRMatrix_one`,
  `sl2LinearMvPolyEndo`, `sl2LinearMvPolyEquiv`, `sl2LinearMvPolyShearEquiv`,
  `quantumSL2_b_ne_zero`, `quantumSL2_c_ne_zero`, `quantumSL2_a_mul_b_ne_b_mul_a`,
  `heckeQuantumSL2Coact_coord_zero_ne_diag`, `heckeQuantumSL2Coact_coord_one_ne_diag`,
  `heckeTorusEndo`.

## Source correspondence

* Section 5 (`String theory on q-deformed space`): `qDeformed_stdDev_uncertainty`,
  `qDeformed_variance_uncertainty`, `qDeformed_robertson_schrodinger`,
  `qStringLength_stdDev_uncertainty`, `re_complexExpectation_qQuadraticOperator_eq_zero`,
  `qPositionExpectationNorm_eq_abs_im`, and the `QubitSpace 2` Hecke realization
  `pauliPositionOps`, `pauliMaxUncertState`.
* Section 6 (`Symmetries and theories on dynamical spacetimes`):
  `heckeQuantumMatrixCoact`, `heckeQuantumSL2Coact`, `heckeUqSl2Rep`,
  `quantumPlane_linear_endomorphism_diagonal_of_det_ne_zero`,
  `rMatrix_hecke_linear_endomorphism_diagonal_of_det_ne_zero`, `sl2LinearMvPolyEndo`,
  `quantumSL2_b_ne_zero`, `quantumSL2_c_ne_zero`, `quantumSL2_a_mul_b_ne_b_mul_a`,
  `heckeTorusEndo`.

## Formalization notes

In Section 5, the unnormed position uncertainty inequality omits the modulus/norm on the
expectation value of the commutator quadratic form; for symmetric position operators, the complex
expectation is purely imaginary (`re_complexExpectation_qQuadraticOperator_eq_zero`), witnessed
explicitly by `complexExpectation_pauliPositionOps_eq` (`= 2 * Complex.I`).
-/

public section

namespace Papers.arxiv_2301_03108

open scoped InnerProductSpace TensorProduct

/-! ### Section 5: $q$-Deformed Position Uncertainty and String Length Scale -/

section BasicLimit

/-- Vanishing of `qQuadraticOperator` when the commutator tensor `Q` is zero. -/
@[simp, grind =]
theorem qQuadraticOperator_zero {D : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (X : Fin D → H →ₗ[ℂ] H) (i j : Fin D) :
    qQuadraticOperator (0 : Fin D → Fin D → Fin D → Fin D → ℂ) X i j = 0 := by
  simp [qQuadraticOperator_def]

/-- Classical limit: `qQuadraticOperator` vanishes for `q = 1` and `flipRMatrix`. -/
@[simp, grind =]
theorem qQuadraticOperator_flipRMatrix_one {D : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (X : Fin D → H →ₗ[ℂ] H) (i j : Fin D) :
    qQuadraticOperator (qTensor (1 : ℂ) flipRMatrix) X i j = 0 := by
  simp [qQuadraticOperator_def, qTensor_one_flipRMatrix_apply]

/-- Nonnegativity of `qPositionExpectationNorm`. -/
theorem qPositionExpectationNorm_nonneg {D : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Q : Fin D → Fin D → Fin D → Fin D → ℂ)
    (X : Fin D → H →ₗ[ℂ] H) (ψ : H) (i j : Fin D) :
    0 ≤ qPositionExpectationNorm Q X ψ i j := by
  rw [qPositionExpectationNorm_def]; exact norm_nonneg _

/-- Vanishing of `qPositionExpectationNorm` when `Q = 0`. -/
@[simp, grind =]
theorem qPositionExpectationNorm_zero {D : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (X : Fin D → H →ₗ[ℂ] H) (ψ : H) (i j : Fin D) :
    qPositionExpectationNorm (0 : Fin D → Fin D → Fin D → Fin D → ℂ) X ψ i j = 0 := by
  simp [qPositionExpectationNorm_def]

/-- Classical limit: `qPositionExpectationNorm` vanishes for `q = 1` and `flipRMatrix`. -/
@[simp, grind =]
theorem qPositionExpectationNorm_flipRMatrix_one {D : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (X : Fin D → H →ₗ[ℂ] H) (ψ : H) (i j : Fin D) :
    qPositionExpectationNorm (qTensor (1 : ℂ) flipRMatrix) X ψ i j = 0 := by
  simp [qPositionExpectationNorm_def]

/-- Nonnegativity of `qStringLength`. -/
theorem qStringLength_nonneg {D : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (α' : ℝ) (Q : Fin D → Fin D → Fin D → Fin D → ℂ) (X : Fin D → H →ₗ[ℂ] H) (ψ : H)
    (i j : Fin D) : 0 ≤ qStringLength α' Q X ψ i j := by
  rw [qStringLength_def]; exact Real.sqrt_nonneg _

/-- Vanishing of `qStringLength` when `Q = 0`. -/
@[simp, grind =]
theorem qStringLength_zero {D : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (α' : ℝ) (X : Fin D → H →ₗ[ℂ] H) (ψ : H) (i j : Fin D) :
    qStringLength α' (0 : Fin D → Fin D → Fin D → Fin D → ℂ) X ψ i j = 0 := by
  simp [qStringLength_def]

/-- Classical limit: `qStringLength` vanishes for `q = 1` and `flipRMatrix`. -/
@[simp, grind =]
theorem qStringLength_flipRMatrix_one {D : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (α' : ℝ) (X : Fin D → H →ₗ[ℂ] H) (ψ : H) (i j : Fin D) :
    qStringLength α' (qTensor (1 : ℂ) flipRMatrix) X ψ i j = 0 := by
  simp [qStringLength_def]

/-- Squared $q$-deformed string length $\ell_s^2 = \alpha' |\langle \psi, X^\mu Q^{ij}_{\mu\nu}
X^\nu \psi \rangle|$ for $\alpha' \ge 0$. -/
theorem qStringLength_sq {D : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α' : ℝ} (hα' : 0 ≤ α') (Q : Fin D → Fin D → Fin D → Fin D → ℂ) (X : Fin D → H →ₗ[ℂ] H)
    (ψ : H) (i j : Fin D) :
    qStringLength α' Q X ψ i j ^ 2 = α' * qPositionExpectationNorm Q X ψ i j := by
  rw [qStringLength_def,
    Real.sq_sqrt (mul_nonneg hα' (qPositionExpectationNorm_nonneg Q X ψ i j))]

/-- Any representation `RMatrixAlgebra ℂ D qInv Rmat →ₐ[ℂ] (H →ₗ[ℂ] H)` realizes the
commutator of coordinate operators as `qQuadraticOperator`. -/
theorem commutatorOp_algHom_rMatrixAlgebra {D : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    {qInv : ℂ} {Rmat : Fin D → Fin D → Fin D → Fin D → ℂ}
    (f : RMatrixAlgebra ℂ D qInv Rmat →ₐ[ℂ] (H →ₗ[ℂ] H)) (i j : Fin D) :
    QuantumInformation.commutatorOp (f (RMatrixAlgebra.coord i)) (f (RMatrixAlgebra.coord j)) =
      qQuadraticOperator (qTensor qInv Rmat) (fun k ↦ f (RMatrixAlgebra.coord k)) i j := by
  have hc := congrArg f (RMatrixAlgebra.coord_comm (K := ℂ) (n := D) (qInv := qInv)
    (Rmat := Rmat) i j)
  rw [map_sub, map_mul, map_mul] at hc
  simp only [map_sum, map_smul, map_mul] at hc
  rw [QuantumInformation.commutatorOp_eq_mul_sub_mul, hc, qQuadraticOperator_def]
  rfl

end BasicLimit

section UncertaintyRelations

private lemma inner_commutatorOp_eq_complexExpectation {D : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : Fin D → Fin D → Fin D → Fin D → ℂ}
    {X : Fin D → H →ₗ[ℂ] H} (ψ : H) {i j : Fin D}
    (hcomm : QuantumInformation.commutatorOp (X i) (X j) = qQuadraticOperator Q X i j) :
    ⟪ψ, QuantumInformation.commutatorOp (X i) (X j) ψ⟫_ℂ =
      QuantumInformation.complexExpectation (qQuadraticOperator Q X i j) ψ := by
  rw [hcomm, QuantumInformation.complexExpectation_apply]

/-- **$q$-Deformed Position Standard-Deviation Uncertainty Relation**:
$\frac{1}{2} |\langle \psi, X^\mu Q^{ij}_{\mu\nu} X^\nu \psi \rangle| \le
\Delta_\psi X^i \Delta_\psi X^j$ for symmetric position operators satisfying $[X^i, X^j] =
\sum_{\mu,\nu} Q^{ij}_{\mu\nu} X^\mu X^\nu$. -/
theorem qDeformed_stdDev_uncertainty {D : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : Fin D → Fin D → Fin D → Fin D → ℂ}
    {X : Fin D → H →ₗ[ℂ] H} (ψ : H) {i j : Fin D} (hX : ∀ k, (X k).IsSymmetric)
    (hcomm : QuantumInformation.commutatorOp (X i) (X j) = qQuadraticOperator Q X i j) :
    (1 / 2 : ℝ) * qPositionExpectationNorm Q X ψ i j ≤
      QuantumInformation.stdDev (X i) ψ * QuantumInformation.stdDev (X j) ψ := by
  have h := QuantumInformation.heisenberg_stdDev_uncertainty (ψ := ψ) (hX i) (hX j)
  rwa [inner_commutatorOp_eq_complexExpectation ψ hcomm, ← qPositionExpectationNorm_def] at h

/-- **$q$-Deformed Position Variance Uncertainty Relation**:
$\frac{1}{4} |\langle \psi, X^\mu Q^{ij}_{\mu\nu} X^\nu \psi \rangle|^2 \le
\mathrm{Var}_\psi(X^i) \mathrm{Var}_\psi(X^j)$. -/
theorem qDeformed_variance_uncertainty {D : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : Fin D → Fin D → Fin D → Fin D → ℂ}
    {X : Fin D → H →ₗ[ℂ] H} (ψ : H) {i j : Fin D} (hX : ∀ k, (X k).IsSymmetric)
    (hcomm : QuantumInformation.commutatorOp (X i) (X j) = qQuadraticOperator Q X i j) :
    (1 / 4 : ℝ) * qPositionExpectationNorm Q X ψ i j ^ 2 ≤
      QuantumInformation.variance (X i) ψ * QuantumInformation.variance (X j) ψ := by
  have h := QuantumInformation.heisenberg_variance_uncertainty (ψ := ψ) (hX i) (hX j)
  rwa [inner_commutatorOp_eq_complexExpectation ψ hcomm, ← qPositionExpectationNorm_def] at h

/-- **$q$-Deformed Robertson–Schrödinger Uncertainty Relation**:
$\mathrm{Cov}_\psi(X^i, X^j)^2 + \frac{1}{4} |\langle \psi, X^\mu Q^{ij}_{\mu\nu} X^\nu \psi
\rangle|^2 \le \mathrm{Var}_\psi(X^i) \mathrm{Var}_\psi(X^j)$ on any normalized state. -/
theorem qDeformed_robertson_schrodinger {D : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : Fin D → Fin D → Fin D → Fin D → ℂ}
    {X : Fin D → H →ₗ[ℂ] H} {ψ : H} {i j : Fin D}
    (hψ : QuantumInformation.IsNormalizedState ψ) (hX : ∀ k, (X k).IsSymmetric)
    (hcomm : QuantumInformation.commutatorOp (X i) (X j) = qQuadraticOperator Q X i j) :
    QuantumInformation.covariance (X i) (X j) ψ ^ 2 +
        (1 / 4 : ℝ) * qPositionExpectationNorm Q X ψ i j ^ 2 ≤
      QuantumInformation.variance (X i) ψ * QuantumInformation.variance (X j) ψ := by
  have h := QuantumInformation.robertson_schrodinger_uncertainty hψ (hX i) (hX j)
  rwa [inner_commutatorOp_eq_complexExpectation ψ hcomm, ← qPositionExpectationNorm_def] at h

/-- **String-Length Lower Bound on Position Standard Deviations**:
$\ell_s^2 / (2 \alpha') \le \Delta_\psi X^i \Delta_\psi X^j$ for $\alpha' > 0$. -/
theorem qStringLength_stdDev_uncertainty {D : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α' : ℝ} (hα' : 0 < α')
    {Q : Fin D → Fin D → Fin D → Fin D → ℂ} {X : Fin D → H →ₗ[ℂ] H} (ψ : H) {i j : Fin D}
    (hX : ∀ k, (X k).IsSymmetric)
    (hcomm : QuantumInformation.commutatorOp (X i) (X j) = qQuadraticOperator Q X i j) :
    qStringLength α' Q X ψ i j ^ 2 / (2 * α') ≤
      QuantumInformation.stdDev (X i) ψ * QuantumInformation.stdDev (X j) ψ := by
  rw [qStringLength_sq hα'.le]
  have hα0 : α' ≠ 0 := hα'.ne'
  have heq : α' * qPositionExpectationNorm Q X ψ i j / (2 * α') =
      (1 / 2 : ℝ) * qPositionExpectationNorm Q X ψ i j := by field_simp [hα0]
  rw [heq]
  exact qDeformed_stdDev_uncertainty ψ hX hcomm

/-- Skew-Hermiticity of the commutator quadratic form: for symmetric position operators, the real
part of $\langle \psi, qQuadraticOperator\ Q\ X\ i\ j\ \psi \rangle$ vanishes identically. -/
theorem re_complexExpectation_qQuadraticOperator_eq_zero {D : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : Fin D → Fin D → Fin D → Fin D → ℂ} {X : Fin D → H →ₗ[ℂ] H} (ψ : H) {i j : Fin D}
    (hX : ∀ k, (X k).IsSymmetric)
    (hcomm : QuantumInformation.commutatorOp (X i) (X j) = qQuadraticOperator Q X i j) :
    (QuantumInformation.complexExpectation (qQuadraticOperator Q X i j) ψ).re = 0 := by
  rw [← inner_commutatorOp_eq_complexExpectation ψ hcomm]
  exact QuantumInformation.re_inner_commutatorOp_eq_zero (hX i) (hX j) ψ

/-- Because `complexExpectation (qQuadraticOperator Q X i j) ψ` is purely imaginary, its norm
`qPositionExpectationNorm` equals the absolute value of its imaginary part. -/
theorem qPositionExpectationNorm_eq_abs_im {D : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : Fin D → Fin D → Fin D → Fin D → ℂ}
    {X : Fin D → H →ₗ[ℂ] H} (ψ : H) {i j : Fin D} (hX : ∀ k, (X k).IsSymmetric)
    (hcomm : QuantumInformation.commutatorOp (X i) (X j) = qQuadraticOperator Q X i j) :
    qPositionExpectationNorm Q X ψ i j =
      |(QuantumInformation.complexExpectation (qQuadraticOperator Q X i j) ψ).im| := by
  rw [qPositionExpectationNorm_def, ← inner_commutatorOp_eq_complexExpectation ψ hcomm]
  have hsqrt := congrArg Real.sqrt
    (QuantumInformation.norm_sq_inner_commutatorOp_eq_im_sq (hX i) (hX j) ψ)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at hsqrt

end UncertaintyRelations

section PauliHeckeRealization

/-- Concrete two-qubit Pauli realization $(Z_0, X_0)$ on `QuantumInformation.QubitSpace 2` for the
Hecke $R$-matrix algebra at $q = -1$. -/
noncomputable def pauliPositionOps :
    Fin 2 → QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2 :=
  ![QuantumInformation.pauliZOp 0, QuantumInformation.pauliXOp 0]

/-- Unfolding lemma for `pauliPositionOps`. -/
theorem pauliPositionOps_def :
    pauliPositionOps = ![QuantumInformation.pauliZOp 0, QuantumInformation.pauliXOp 0] := by rfl

/-- Zeroth coordinate operator of `pauliPositionOps` is `pauliZOp 0`. -/
@[simp, grind =]
theorem pauliPositionOps_zero : pauliPositionOps 0 = QuantumInformation.pauliZOp 0 := by rfl

/-- First coordinate operator of `pauliPositionOps` is `pauliXOp 0`. -/
@[simp, grind =]
theorem pauliPositionOps_one : pauliPositionOps 1 = QuantumInformation.pauliXOp 0 := by rfl

/-- Both operators in `pauliPositionOps` are symmetric (Hermitian). -/
theorem pauliPositionOps_isSymmetric : ∀ k : Fin 2, (pauliPositionOps k).IsSymmetric := by
  intro k; fin_cases k
  · exact QuantumInformation.isSymmetric_pauliZOp 0
  · exact QuantumInformation.isSymmetric_pauliXOp 0

/-- `pauliPositionOps` satisfies the defining quadratic $R$-matrix relations of `heckeRMatrix` at
$q = -1$. -/
theorem pauliPositionOps_hecke_rel (μ ν : Fin 2) :
    pauliPositionOps μ * pauliPositionOps ν =
      ((-1 : ℂˣ) : ℂ) • ∑ σ : Fin 2, ∑ τ : Fin 2,
        heckeRMatrix (-1 : ℂˣ) μ ν σ τ • (pauliPositionOps σ * pauliPositionOps τ) := by
  have hanti : QuantumInformation.pauliZOp (0 : Fin 2) * QuantumInformation.pauliXOp 0 =
      -(QuantumInformation.pauliXOp 0 * QuantumInformation.pauliZOp 0) := by
    have h0 := QuantumInformation.anticommutatorOp_pauliZOp_pauliXOp_same (0 : Fin 2)
    rw [QuantumInformation.anticommutatorOp_eq_mul_add_mul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hanti' : QuantumInformation.pauliXOp (0 : Fin 2) * QuantumInformation.pauliZOp 0 =
      -(QuantumInformation.pauliZOp 0 * QuantumInformation.pauliXOp 0) := by
    rw [hanti, neg_neg]
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, pauliPositionOps_zero,
      pauliPositionOps_one, heckeRMatrix_00_00, heckeRMatrix_00_01, heckeRMatrix_00_10,
      heckeRMatrix_00_11, heckeRMatrix_01_00, heckeRMatrix_01_01, heckeRMatrix_01_10,
      heckeRMatrix_01_11, heckeRMatrix_10_00, heckeRMatrix_10_01, heckeRMatrix_10_10,
      heckeRMatrix_10_11, heckeRMatrix_11_00, heckeRMatrix_11_01, heckeRMatrix_11_10,
      heckeRMatrix_11_11, zero_smul, one_smul, zero_add, add_zero, Units.val_neg, Units.val_one,
      inv_neg, inv_one, sub_self, neg_neg, neg_smul]
  · exact hanti
  · exact hanti'

/-- Unital $\mathbb{C}$-algebra representation of `RMatrixAlgebra ℂ 2 (-1) (heckeRMatrix (-1))` on
`QuantumInformation.QubitSpace 2` sending `coord 0 ↦ pauliZOp 0` and `coord 1 ↦ pauliXOp 0`. -/
noncomputable def pauliPositionOps_algHom :
    RMatrixAlgebra ℂ 2 ((-1 : ℂˣ) : ℂ) (heckeRMatrix (-1 : ℂˣ)) →ₐ[ℂ]
      (QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2) :=
  RMatrixAlgebra.lift pauliPositionOps pauliPositionOps_hecke_rel

/-- Evaluation of `pauliPositionOps_algHom` on coordinate generators. -/
theorem pauliPositionOps_algHom_coord (μ : Fin 2) :
    pauliPositionOps_algHom (RMatrixAlgebra.coord μ) = pauliPositionOps μ :=
  RMatrixAlgebra.lift_coord pauliPositionOps pauliPositionOps_hecke_rel μ

/-- Commutator identity $[X^0, X^1] = \sum_{\mu,\nu} Q^{01}_{\mu\nu} X^\mu X^\nu$ for
`pauliPositionOps` at $q = -1$. -/
theorem commutatorOp_pauliPositionOps :
    QuantumInformation.commutatorOp (pauliPositionOps 0) (pauliPositionOps 1) =
      qQuadraticOperator (qTensor (-1 : ℂ) (heckeRMatrix (-1 : ℂˣ))) pauliPositionOps 0 1 := by
  have hq1 : ((-1 : ℂˣ) : ℂ) = (-1 : ℂ) := by simp
  have h := commutatorOp_algHom_rMatrixAlgebra pauliPositionOps_algHom 0 1
  simp_rw [pauliPositionOps_algHom_coord, hq1] at h
  exact h

/-- Normalized two-qubit state $\frac{1}{\sqrt{2}} (|00\rangle + i |10\rangle)$ saturating the
$q = -1$ Hecke uncertainty inequality with purely imaginary nonzero commutator expectation
$2i$. -/
noncomputable def pauliMaxUncertState : QuantumInformation.QubitSpace 2 :=
  ((1 / √2 : ℝ) : ℂ) •
    (QuantumInformation.ket ![false, false] + Complex.I • QuantumInformation.ket ![true, false])

/-- Unfolding lemma for `pauliMaxUncertState`. -/
theorem pauliMaxUncertState_def :
    pauliMaxUncertState = ((1 / √2 : ℝ) : ℂ) •
      (QuantumInformation.ket ![false, false] +
        Complex.I • QuantumInformation.ket ![true, false]) := by rfl

private lemma ket_false_false_ne_true_false :
    (![false, false] : Fin 2 → Bool) ≠ ![true, false] := by
  intro h; have h0 := congrFun h 0; simp at h0

private lemma inner_ket_ff_tf :
    ⟪QuantumInformation.ket ![false, false], QuantumInformation.ket ![true, false]⟫_ℂ = 0 :=
  QuantumInformation.inner_ket_of_ne ket_false_false_ne_true_false

private lemma inner_ket_tf_ff :
    ⟪QuantumInformation.ket ![true, false], QuantumInformation.ket ![false, false]⟫_ℂ = 0 :=
  QuantumInformation.inner_ket_of_ne ket_false_false_ne_true_false.symm

private lemma inner_pauliMaxUncertState_self :
    ⟪pauliMaxUncertState, pauliMaxUncertState⟫_ℂ = 1 := by
  have hcR : (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hc : (((1 / √2 : ℝ) : ℂ)) * (((1 / √2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, hcR]
    norm_num
  rw [pauliMaxUncertState_def]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    QuantumInformation.inner_ket_self, inner_ket_ff_tf, inner_ket_tf_ff, Complex.conj_ofReal,
    Complex.conj_I, mul_zero, add_zero, zero_add, mul_one]
  calc (((1 / √2 : ℝ) : ℂ)) *
        (((1 / √2 : ℝ) : ℂ) + Complex.I * (((1 / √2 : ℝ) : ℂ) * -Complex.I))
      = (((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ)) * (1 - Complex.I * Complex.I) := by ring
    _ = (1 / 2 : ℂ) * (1 - (-1)) := by rw [hc, Complex.I_mul_I]
    _ = 1 := by norm_num

/-- `pauliMaxUncertState` is a normalized quantum state. -/
theorem isNormalizedState_pauliMaxUncertState :
    QuantumInformation.IsNormalizedState pauliMaxUncertState :=
  (QuantumInformation.isNormalizedState_iff_inner_self_eq_one pauliMaxUncertState).mpr
    inner_pauliMaxUncertState_self

private lemma pauliYOp_pauliMaxUncertState :
    QuantumInformation.pauliYOp 0 pauliMaxUncertState = pauliMaxUncertState := by
  have hbf0 : QuantumInformation.bitFlip 0 ![false, false] = ![true, false] := by
    ext i; fin_cases i <;> rfl
  have hbf1 : QuantumInformation.bitFlip 0 ![true, false] = ![false, false] := by
    ext i; fin_cases i <;> rfl
  have hy0 : QuantumInformation.pauliYOp 0 (QuantumInformation.ket ![false, false]) =
      Complex.I • QuantumInformation.ket ![true, false] := by
    rw [QuantumInformation.pauliYOp_ket, hbf0]; simp [QuantumInformation.bitSpin_false]
  have hy1 : QuantumInformation.pauliYOp 0 (QuantumInformation.ket ![true, false]) =
      (-Complex.I) • QuantumInformation.ket ![false, false] := by
    rw [QuantumInformation.pauliYOp_ket, hbf1]; simp [QuantumInformation.bitSpin_true]
  rw [pauliMaxUncertState_def, map_smul, map_add, map_smul, hy0, hy1, smul_smul]
  simp [add_comm]

/-- In `pauliMaxUncertState`, the complex expectation value of `qQuadraticOperator` equals
`2 * I`, demonstrating explicitly that the commutator expectation is purely imaginary and
nonzero. -/
theorem complexExpectation_pauliPositionOps_eq :
    QuantumInformation.complexExpectation
        (qQuadraticOperator (qTensor (-1 : ℂ) (heckeRMatrix (-1 : ℂˣ))) pauliPositionOps 0 1)
        pauliMaxUncertState = 2 * Complex.I := by
  rw [← commutatorOp_pauliPositionOps, QuantumInformation.complexExpectation_apply,
    pauliPositionOps_zero, pauliPositionOps_one,
    QuantumInformation.commutatorOp_pauliZOp_pauliXOp_same 0, LinearMap.smul_apply,
    inner_smul_right, pauliYOp_pauliMaxUncertState, inner_pauliMaxUncertState_self, mul_one]

/-- In `pauliMaxUncertState`, `qPositionExpectationNorm` equals `2`. -/
theorem qPositionExpectationNorm_pauliPositionOps_eq :
    qPositionExpectationNorm (qTensor (-1 : ℂ) (heckeRMatrix (-1 : ℂˣ)))
      pauliPositionOps pauliMaxUncertState 0 1 = 2 := by
  rw [qPositionExpectationNorm_def, complexExpectation_pauliPositionOps_eq, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_ofNat]

/-- Positivity of `qPositionExpectationNorm` in the `QubitSpace 2` Hecke realization. -/
theorem qPositionExpectationNorm_pauliPositionOps_pos :
    0 < qPositionExpectationNorm (qTensor (-1 : ℂ) (heckeRMatrix (-1 : ℂˣ)))
      pauliPositionOps pauliMaxUncertState 0 1 := by
  rw [qPositionExpectationNorm_pauliPositionOps_eq]; norm_num

/-- In `pauliMaxUncertState`, the string length scale equals $\sqrt{2 \alpha'}$. -/
theorem qStringLength_pauliPositionOps_eq (α' : ℝ) :
    qStringLength α' (qTensor (-1 : ℂ) (heckeRMatrix (-1 : ℂˣ)))
      pauliPositionOps pauliMaxUncertState 0 1 = √(2 * α') := by
  rw [qStringLength_def, qPositionExpectationNorm_pauliPositionOps_eq, mul_comm]

/-- Positivity of `qStringLength` for `0 < α'` in the `QubitSpace 2` Hecke realization. -/
theorem qStringLength_pauliPositionOps_pos {α' : ℝ} (hα' : 0 < α') :
    0 < qStringLength α' (qTensor (-1 : ℂ) (heckeRMatrix (-1 : ℂˣ)))
      pauliPositionOps pauliMaxUncertState 0 1 := by
  rw [qStringLength_pauliPositionOps_eq]; exact Real.sqrt_pos.mpr (by linarith)

private lemma expectationValue_pauliZOp_pauliMaxUncertState :
    QuantumInformation.expectationValue (pauliPositionOps 0) pauliMaxUncertState = 0 := by
  rw [QuantumInformation.expectationValue_apply, pauliPositionOps_zero, pauliMaxUncertState_def]
  have hz0 : QuantumInformation.pauliZOp 0 (QuantumInformation.ket ![false, false]) =
      QuantumInformation.ket ![false, false] := by
    rw [QuantumInformation.pauliZOp_ket]; simp [QuantumInformation.bitSpin_false]
  have hz1 : QuantumInformation.pauliZOp 0 (QuantumInformation.ket ![true, false]) =
      -QuantumInformation.ket ![true, false] := by
    rw [QuantumInformation.pauliZOp_ket]; simp [QuantumInformation.bitSpin_true]
  simp only [map_smul, map_add, hz0, hz1, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, inner_neg_right, QuantumInformation.inner_ket_self, inner_ket_ff_tf,
    inner_ket_tf_ff, Complex.conj_ofReal, Complex.conj_I, mul_zero, add_zero, zero_add, neg_mul]
  norm_num

private lemma expectationValue_pauliXOp_pauliMaxUncertState :
    QuantumInformation.expectationValue (pauliPositionOps 1) pauliMaxUncertState = 0 := by
  rw [QuantumInformation.expectationValue_apply, pauliPositionOps_one, pauliMaxUncertState_def]
  have hx0 : QuantumInformation.pauliXOp 0 (QuantumInformation.ket ![false, false]) =
      QuantumInformation.ket ![true, false] := by
    rw [QuantumInformation.pauliXOp_ket]; congr 1; ext i; fin_cases i <;> rfl
  have hx1 : QuantumInformation.pauliXOp 0 (QuantumInformation.ket ![true, false]) =
      QuantumInformation.ket ![false, false] := by
    rw [QuantumInformation.pauliXOp_ket]; congr 1; ext i; fin_cases i <;> rfl
  simp only [map_smul, map_add, hx0, hx1, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, QuantumInformation.inner_ket_self, inner_ket_ff_tf, inner_ket_tf_ff,
    Complex.conj_ofReal, Complex.conj_I, mul_zero, add_zero, zero_add, mul_one]
  norm_num

/-- Standard deviation of `pauliPositionOps 0` in `pauliMaxUncertState` equals `1`. -/
theorem stdDev_pauliPositionOps_zero :
    QuantumInformation.stdDev (pauliPositionOps 0) pauliMaxUncertState = 1 := by
  rw [← QuantumInformation.sqrt_variance,
    isNormalizedState_pauliMaxUncertState.variance_eq_expectationValue_comp_self_sub_sq
      (pauliPositionOps_isSymmetric 0),
    expectationValue_pauliZOp_pauliMaxUncertState, pauliPositionOps_zero,
    QuantumInformation.pauliZOp_comp_self,
    isNormalizedState_pauliMaxUncertState.expectationValue_id]
  norm_num

/-- Standard deviation of `pauliPositionOps 1` in `pauliMaxUncertState` equals `1`. -/
theorem stdDev_pauliPositionOps_one :
    QuantumInformation.stdDev (pauliPositionOps 1) pauliMaxUncertState = 1 := by
  rw [← QuantumInformation.sqrt_variance,
    isNormalizedState_pauliMaxUncertState.variance_eq_expectationValue_comp_self_sub_sq
      (pauliPositionOps_isSymmetric 1),
    expectationValue_pauliXOp_pauliMaxUncertState, pauliPositionOps_one,
    QuantumInformation.pauliXOp_comp_self,
    isNormalizedState_pauliMaxUncertState.expectationValue_id]
  norm_num

/-- Saturation of `qDeformed_stdDev_uncertainty` on `pauliMaxUncertState`: both sides equal
`1`. -/
theorem qDeformed_stdDev_uncertainty_pauliMaxUncertState_eq :
    (1 / 2 : ℝ) * qPositionExpectationNorm (qTensor (-1 : ℂ) (heckeRMatrix (-1 : ℂˣ)))
        pauliPositionOps pauliMaxUncertState 0 1 =
      QuantumInformation.stdDev (pauliPositionOps 0) pauliMaxUncertState *
        QuantumInformation.stdDev (pauliPositionOps 1) pauliMaxUncertState := by
  rw [qPositionExpectationNorm_pauliPositionOps_eq, stdDev_pauliPositionOps_zero,
    stdDev_pauliPositionOps_one]
  norm_num

end PauliHeckeRealization

/-! ### Section 6: Quantum Group Coactions, `UqSl2` Action, and Classical Collapse -/

section QuantumCoactions

/-- Right `QuantumMatrixTwo K q`-comodule algebra coaction on the two-dimensional Hecke $R$-matrix
space `RMatrixAlgebra K 2 (q⁻¹) (heckeRMatrix q)`, conjugated across
`RMatrixAlgebra.quantumPlaneAlgEquiv K q`. -/
noncomputable def heckeQuantumMatrixCoact (K : Type*) [CommRing K] (q : Kˣ) :
    RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) →ₐ[K]
      RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) ⊗[K] QuantumMatrixTwo K q :=
  (Algebra.TensorProduct.map (RMatrixAlgebra.quantumPlaneAlgEquiv K q).symm.toAlgHom
    (AlgHom.id K (QuantumMatrixTwo K q))).comp
      ((TauCeti.QuantumPlane.quantumMatrixCoactAlgHom q).comp
        (RMatrixAlgebra.quantumPlaneAlgEquiv K q).toAlgHom)

/-- Unfolding lemma for `heckeQuantumMatrixCoact`. -/
theorem heckeQuantumMatrixCoact_def (K : Type*) [CommRing K] (q : Kˣ) :
    heckeQuantumMatrixCoact K q =
      (Algebra.TensorProduct.map (RMatrixAlgebra.quantumPlaneAlgEquiv K q).symm.toAlgHom
        (AlgHom.id K (QuantumMatrixTwo K q))).comp
          ((TauCeti.QuantumPlane.quantumMatrixCoactAlgHom q).comp
            (RMatrixAlgebra.quantumPlaneAlgEquiv K q).toAlgHom) := by rfl

/-- Evaluation of `heckeQuantumMatrixCoact` on `coord 0`:
$x^0 \mapsto x^0 \otimes a + x^1 \otimes c$. -/
@[simp, grind =]
theorem heckeQuantumMatrixCoact_coord_zero (K : Type*) [CommRing K] (q : Kˣ) :
    heckeQuantumMatrixCoact K q (RMatrixAlgebra.coord 0) =
      RMatrixAlgebra.coord 0 ⊗ₜ[K] QuantumMatrixTwo.a q +
        RMatrixAlgebra.coord 1 ⊗ₜ[K] QuantumMatrixTwo.c q := by
  simp [heckeQuantumMatrixCoact_def]

/-- Evaluation of `heckeQuantumMatrixCoact` on `coord 1`:
$x^1 \mapsto x^0 \otimes b + x^1 \otimes d$. -/
@[simp, grind =]
theorem heckeQuantumMatrixCoact_coord_one (K : Type*) [CommRing K] (q : Kˣ) :
    heckeQuantumMatrixCoact K q (RMatrixAlgebra.coord 1) =
      RMatrixAlgebra.coord 0 ⊗ₜ[K] QuantumMatrixTwo.b q +
        RMatrixAlgebra.coord 1 ⊗ₜ[K] QuantumMatrixTwo.d q := by
  simp [heckeQuantumMatrixCoact_def]

/-- Right `QuantumSL2 K q` Hopf-algebra coaction on the two-dimensional Hecke $R$-matrix space. -/
noncomputable def heckeQuantumSL2Coact (K : Type*) [CommRing K] (q : Kˣ) :
    RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) →ₐ[K]
      RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) ⊗[K] QuantumSL2 K q :=
  (Algebra.TensorProduct.map (AlgHom.id K _) (QuantumSL2.mkBialgHom q).toAlgHom).comp
    (heckeQuantumMatrixCoact K q)

/-- Unfolding lemma for `heckeQuantumSL2Coact`. -/
theorem heckeQuantumSL2Coact_def (K : Type*) [CommRing K] (q : Kˣ) :
    heckeQuantumSL2Coact K q =
      (Algebra.TensorProduct.map (AlgHom.id K _) (QuantumSL2.mkBialgHom q).toAlgHom).comp
        (heckeQuantumMatrixCoact K q) := by rfl

/-- Evaluation of `heckeQuantumSL2Coact` on `coord 0`:
$x^0 \mapsto x^0 \otimes \bar{a} + x^1 \otimes \bar{c}$. -/
@[simp, grind =]
theorem heckeQuantumSL2Coact_coord_zero (K : Type*) [CommRing K] (q : Kˣ) :
    heckeQuantumSL2Coact K q (RMatrixAlgebra.coord 0) =
      RMatrixAlgebra.coord 0 ⊗ₜ[K] QuantumSL2.a q +
        RMatrixAlgebra.coord 1 ⊗ₜ[K] QuantumSL2.c q := by
  simp only [heckeQuantumSL2Coact_def, AlgHom.comp_apply, heckeQuantumMatrixCoact_coord_zero,
    map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

/-- Evaluation of `heckeQuantumSL2Coact` on `coord 1`:
$x^1 \mapsto x^0 \otimes \bar{b} + x^1 \otimes \bar{d}$. -/
@[simp, grind =]
theorem heckeQuantumSL2Coact_coord_one (K : Type*) [CommRing K] (q : Kˣ) :
    heckeQuantumSL2Coact K q (RMatrixAlgebra.coord 1) =
      RMatrixAlgebra.coord 0 ⊗ₜ[K] QuantumSL2.b q +
        RMatrixAlgebra.coord 1 ⊗ₜ[K] QuantumSL2.d q := by
  simp only [heckeQuantumSL2Coact_def, AlgHom.comp_apply, heckeQuantumMatrixCoact_coord_one,
    map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

/-- Coassociativity of `heckeQuantumSL2Coact`. -/
theorem heckeQuantumSL2Coact_coassoc (K : Type*) [CommRing K] (q : Kˣ)
    (z : RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)) :
    Algebra.TensorProduct.assoc K K K _ (QuantumSL2 K q) (QuantumSL2 K q)
        (Algebra.TensorProduct.map (heckeQuantumSL2Coact K q) (AlgHom.id K (QuantumSL2 K q))
          (heckeQuantumSL2Coact K q z)) =
      Algebra.TensorProduct.map (AlgHom.id K _)
        (Bialgebra.comulAlgHom K (QuantumSL2 K q)) (heckeQuantumSL2Coact K q z) := by
  have heq : ((Algebra.TensorProduct.assoc K K K
      (RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q))
      (QuantumSL2 K q) (QuantumSL2 K q)).toAlgHom.comp
        ((Algebra.TensorProduct.map (heckeQuantumSL2Coact K q)
          (AlgHom.id K (QuantumSL2 K q))).comp (heckeQuantumSL2Coact K q))) =
      (Algebra.TensorProduct.map (AlgHom.id K _)
        (Bialgebra.comulAlgHom K (QuantumSL2 K q))).comp (heckeQuantumSL2Coact K q) := by
    apply RMatrixAlgebra.algHom_ext
    intro μ
    fin_cases μ <;>
      simp only [Fin.zero_eta, Fin.mk_one, AlgHom.comp_apply, heckeQuantumSL2Coact_coord_zero,
        heckeQuantumSL2Coact_coord_one, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Bialgebra.comulAlgHom_apply, QuantumSL2.comul_a, QuantumSL2.comul_b, QuantumSL2.comul_c,
        QuantumSL2.comul_d, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel
  exact DFunLike.congr_fun heq z

/-- Counitality of `heckeQuantumSL2Coact`. -/
theorem heckeQuantumSL2Coact_counit (K : Type*) [CommRing K] (q : Kˣ)
    (z : RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)) :
    Algebra.TensorProduct.rid K K _
        (Algebra.TensorProduct.map (AlgHom.id K _) (Bialgebra.counitAlgHom K (QuantumSL2 K q))
          (heckeQuantumSL2Coact K q z)) = z := by
  have heq : (Algebra.TensorProduct.rid K K
      (RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q))).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id K _)
          (Bialgebra.counitAlgHom K (QuantumSL2 K q))).comp (heckeQuantumSL2Coact K q)) =
      AlgHom.id K _ := by
    apply RMatrixAlgebra.algHom_ext
    intro μ
    fin_cases μ <;> simp
  exact DFunLike.congr_fun heq z

end QuantumCoactions

section UqSl2Action

private noncomputable def conjEndAlgHom {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (e : A ≃ₗ[ℂ] B) :
    Module.End ℂ B →ₐ[ℂ] Module.End ℂ A where
  toFun T := e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap
  map_one' := by ext a; simp
  map_mul' T₁ T₂ := by ext a; simp
  map_zero' := by ext a; simp
  map_add' T₁ T₂ := by ext a; simp
  commutes' c := by ext a; simp

/-- Representation of `TauCeti.UqSl2 q` on the complex two-dimensional Hecke $R$-matrix algebra,
transferred from `TauCeti.QuantumPlane.rep` across `RMatrixAlgebra.quantumPlaneAlgEquiv ℂ q`. -/
noncomputable def heckeUqSl2Rep (q : ℂˣ) :
    TauCeti.UqSl2 q →ₐ[ℂ]
      Module.End ℂ (RMatrixAlgebra ℂ 2 ((q⁻¹ : ℂˣ) : ℂ) (heckeRMatrix q)) :=
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  (conjEndAlgHom (RMatrixAlgebra.quantumPlaneAlgEquiv ℂ q).toLinearEquiv).comp
    (TauCeti.QuantumPlane.rep (q : ℂ))

/-- Pointwise formula for `heckeUqSl2Rep q` in terms of `TauCeti.QuantumPlane.rep`. -/
theorem heckeUqSl2Rep_apply (q : ℂˣ) (u : TauCeti.UqSl2 q)
    (a : RMatrixAlgebra ℂ 2 ((q⁻¹ : ℂˣ) : ℂ) (heckeRMatrix q)) :
    heckeUqSl2Rep q u a =
      (RMatrixAlgebra.quantumPlaneAlgEquiv ℂ q).symm
        (@TauCeti.QuantumPlane.rep (q : ℂ) ⟨q.ne_zero⟩ u
          (RMatrixAlgebra.quantumPlaneAlgEquiv ℂ q a)) := by
  rfl

private lemma heckeUqSl2Rep_apply_smul (q : ℂˣ) [Fact ((q : ℂ) ≠ 0)] (u : TauCeti.UqSl2 q)
    (a : RMatrixAlgebra ℂ 2 ((q⁻¹ : ℂˣ) : ℂ) (heckeRMatrix q)) :
    heckeUqSl2Rep q u a =
      (RMatrixAlgebra.quantumPlaneAlgEquiv ℂ q).symm
        (u • RMatrixAlgebra.quantumPlaneAlgEquiv ℂ q a) := by
  rw [heckeUqSl2Rep_apply, TauCeti.QuantumPlane.smul_def]

/-- Action of raising generator `E` on `coord 0`: $E \cdot x^0 = 0$. -/
@[simp, grind =]
theorem heckeUqSl2Rep_e_coord_zero (q : ℂˣ) :
    heckeUqSl2Rep q (TauCeti.UqSl2.e q) (RMatrixAlgebra.coord 0) = 0 := by
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  rw [heckeUqSl2Rep_apply_smul, RMatrixAlgebra.quantumPlaneAlgEquiv_coord_zero,
    TauCeti.QuantumPlane.e_smul_x, map_zero]

/-- Action of raising generator `E` on `coord 1` when $q - q^{-1} \ne 0$: $E \cdot x^1 = x^0$. -/
theorem heckeUqSl2Rep_e_coord_one {q : ℂˣ} (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0) :
    heckeUqSl2Rep q (TauCeti.UqSl2.e q) (RMatrixAlgebra.coord 1) = RMatrixAlgebra.coord 0 := by
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  rw [heckeUqSl2Rep_apply_smul, RMatrixAlgebra.quantumPlaneAlgEquiv_coord_one,
    TauCeti.QuantumPlane.e_smul_y hq, RMatrixAlgebra.quantumPlaneAlgEquiv_symm_x]

/-- Action of lowering generator `F` on `coord 0` when $q - q^{-1} \ne 0$: $F \cdot x^0 = x^1$. -/
theorem heckeUqSl2Rep_f_coord_zero {q : ℂˣ} (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0) :
    heckeUqSl2Rep q (TauCeti.UqSl2.f q) (RMatrixAlgebra.coord 0) = RMatrixAlgebra.coord 1 := by
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  rw [heckeUqSl2Rep_apply_smul, RMatrixAlgebra.quantumPlaneAlgEquiv_coord_zero,
    TauCeti.QuantumPlane.f_smul_x hq, RMatrixAlgebra.quantumPlaneAlgEquiv_symm_y]

/-- Action of lowering generator `F` on `coord 1`: $F \cdot x^1 = 0$. -/
@[simp, grind =]
theorem heckeUqSl2Rep_f_coord_one (q : ℂˣ) :
    heckeUqSl2Rep q (TauCeti.UqSl2.f q) (RMatrixAlgebra.coord 1) = 0 := by
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  rw [heckeUqSl2Rep_apply_smul, RMatrixAlgebra.quantumPlaneAlgEquiv_coord_one,
    TauCeti.QuantumPlane.f_smul_y, map_zero]

/-- Action of Cartan generator `K` on `coord 0`: $K \cdot x^0 = q x^0$. -/
@[simp, grind =]
theorem heckeUqSl2Rep_k_coord_zero (q : ℂˣ) :
    heckeUqSl2Rep q (TauCeti.UqSl2.k q) (RMatrixAlgebra.coord 0) =
      (q : ℂ) • RMatrixAlgebra.coord 0 := by
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  rw [heckeUqSl2Rep_apply_smul, RMatrixAlgebra.quantumPlaneAlgEquiv_coord_zero,
    TauCeti.QuantumPlane.k_smul_x, map_smul, RMatrixAlgebra.quantumPlaneAlgEquiv_symm_x]

/-- Action of Cartan generator `K` on `coord 1`: $K \cdot x^1 = q^{-1} x^1$. -/
@[simp, grind =]
theorem heckeUqSl2Rep_k_coord_one (q : ℂˣ) :
    heckeUqSl2Rep q (TauCeti.UqSl2.k q) (RMatrixAlgebra.coord 1) =
      ((q⁻¹ : ℂˣ) : ℂ) • RMatrixAlgebra.coord 1 := by
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  rw [heckeUqSl2Rep_apply_smul, RMatrixAlgebra.quantumPlaneAlgEquiv_coord_one,
    TauCeti.QuantumPlane.k_smul_y, map_smul, RMatrixAlgebra.quantumPlaneAlgEquiv_symm_y,
    Units.val_inv_eq_inv_val]

/-- Twisted Leibniz rule for `E` on `RMatrixAlgebra`: $E(a b) = E(a) b + K(a) E(b)$. -/
theorem heckeUqSl2Rep_e_mul (q : ℂˣ)
    (a b : RMatrixAlgebra ℂ 2 ((q⁻¹ : ℂˣ) : ℂ) (heckeRMatrix q)) :
    heckeUqSl2Rep q (TauCeti.UqSl2.e q) (a * b) =
      heckeUqSl2Rep q (TauCeti.UqSl2.e q) a * b +
        heckeUqSl2Rep q (TauCeti.UqSl2.k q) a * heckeUqSl2Rep q (TauCeti.UqSl2.e q) b := by
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  simp only [heckeUqSl2Rep_apply_smul, map_mul, TauCeti.QuantumPlane.e_smul_mul, map_add,
    AlgEquiv.symm_apply_apply]

/-- Twisted Leibniz rule for `F` on `RMatrixAlgebra`: $F(a b) = F(a) K^{-1}(b) + a F(b)$. -/
theorem heckeUqSl2Rep_f_mul (q : ℂˣ)
    (a b : RMatrixAlgebra ℂ 2 ((q⁻¹ : ℂˣ) : ℂ) (heckeRMatrix q)) :
    heckeUqSl2Rep q (TauCeti.UqSl2.f q) (a * b) =
      heckeUqSl2Rep q (TauCeti.UqSl2.f q) a * heckeUqSl2Rep q (TauCeti.UqSl2.kInv q) b +
        a * heckeUqSl2Rep q (TauCeti.UqSl2.f q) b := by
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  simp only [heckeUqSl2Rep_apply_smul, map_mul, TauCeti.QuantumPlane.f_smul_mul, map_add,
    AlgEquiv.symm_apply_apply]

/-- Multiplicativity of `K` on `RMatrixAlgebra`: $K(a b) = K(a) K(b)$. -/
theorem heckeUqSl2Rep_k_mul (q : ℂˣ)
    (a b : RMatrixAlgebra ℂ 2 ((q⁻¹ : ℂˣ) : ℂ) (heckeRMatrix q)) :
    heckeUqSl2Rep q (TauCeti.UqSl2.k q) (a * b) =
      heckeUqSl2Rep q (TauCeti.UqSl2.k q) a * heckeUqSl2Rep q (TauCeti.UqSl2.k q) b := by
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  simp only [heckeUqSl2Rep_apply_smul, map_mul, TauCeti.QuantumPlane.k_smul_mul]

/-- Every element of `TauCeti.UqSl2 q` acts on `1` via the counit. -/
theorem heckeUqSl2Rep_one (q : ℂˣ) (u : TauCeti.UqSl2 q) :
    heckeUqSl2Rep q u 1 = TauCeti.UqSl2.counit (q : ℂ) u • 1 := by
  have : Fact ((q : ℂ) ≠ 0) := ⟨q.ne_zero⟩
  rw [heckeUqSl2Rep_apply_smul, map_one, TauCeti.QuantumPlane.smul_one_eq_counit_smul,
    ← TauCeti.UqSl2.counit_apply, map_smul, map_one]

private lemma hecke_coord_zero_ne_zero {K : Type*} [CommRing K] [Nontrivial K] (q : Kˣ) :
    (RMatrixAlgebra.coord 0 : RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)) ≠ 0 := by
  intro h0
  have hx := congrArg (fun z ↦ (TauCeti.QuantumPlane.basis (q : K)).repr
    (RMatrixAlgebra.quantumPlaneAlgEquiv K q z) (0, 1)) h0
  simp [TauCeti.QuantumPlane.x_eq_basis] at hx

private lemma hecke_coord_one_ne_zero {K : Type*} [CommRing K] [Nontrivial K] (q : Kˣ) :
    (RMatrixAlgebra.coord 1 : RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)) ≠ 0 := by
  intro h0
  have hy := congrArg (fun z ↦ (TauCeti.QuantumPlane.basis (q : K)).repr
    (RMatrixAlgebra.quantumPlaneAlgEquiv K q z) (1, 0)) h0
  simp [TauCeti.QuantumPlane.y_eq_basis] at hy

private lemma sub_inv_ne_zero_of_sq_ne_one {q : ℂˣ} (hq : (q : ℂ) ^ 2 ≠ 1) :
    (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
  intro h
  have h1 : ((q : ℂ) - (q : ℂ)⁻¹) * (q : ℂ) = 0 := by rw [h, zero_mul]
  rw [sub_mul, inv_mul_cancel₀ q.ne_zero, ← sq, sub_eq_zero] at h1
  exact hq h1

/-- Non-triviality of `heckeUqSl2Rep q (e q)` whenever `q ^ 2 ≠ 1`. -/
theorem heckeUqSl2Rep_e_ne_zero {q : ℂˣ} (hq : (q : ℂ) ^ 2 ≠ 1) :
    heckeUqSl2Rep q (TauCeti.UqSl2.e q) ≠ 0 := by
  intro h0
  have hval := LinearMap.congr_fun h0 (RMatrixAlgebra.coord 1)
  rw [heckeUqSl2Rep_e_coord_one (sub_inv_ne_zero_of_sq_ne_one hq), LinearMap.zero_apply] at hval
  exact hecke_coord_zero_ne_zero q hval

/-- Non-triviality of `heckeUqSl2Rep q (f q)` whenever `q ^ 2 ≠ 1`. -/
theorem heckeUqSl2Rep_f_ne_zero {q : ℂˣ} (hq : (q : ℂ) ^ 2 ≠ 1) :
    heckeUqSl2Rep q (TauCeti.UqSl2.f q) ≠ 0 := by
  intro h0
  have hval := LinearMap.congr_fun h0 (RMatrixAlgebra.coord 0)
  rw [heckeUqSl2Rep_f_coord_zero (sub_inv_ne_zero_of_sq_ne_one hq), LinearMap.zero_apply] at hval
  exact hecke_coord_one_ne_zero q hval

/-- Non-triviality of `heckeUqSl2Rep q (k q)` whenever `q ≠ 1`. -/
theorem heckeUqSl2Rep_k_ne_id {q : ℂˣ} (hq : (q : ℂ) ≠ 1) :
    heckeUqSl2Rep q (TauCeti.UqSl2.k q) ≠ LinearMap.id := by
  intro hid
  have hval := LinearMap.congr_fun hid (RMatrixAlgebra.coord 0)
  rw [heckeUqSl2Rep_k_coord_zero, LinearMap.id_apply] at hval
  have hrepr := congrArg (fun z ↦ (TauCeti.QuantumPlane.basis (q : ℂ)).repr
    (RMatrixAlgebra.quantumPlaneAlgEquiv ℂ q z) (0, 1)) hval
  simp only [map_smul, RMatrixAlgebra.quantumPlaneAlgEquiv_coord_zero,
    TauCeti.QuantumPlane.x_eq_basis, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at hrepr
  exact hq hrepr

end UqSl2Action

section ClassicalCollapseAndQuantumEnlargement

private lemma quantumPlane_x_mul_x {K : Type*} [CommRing K] (q : K) :
    TauCeti.QuantumPlane.x q * TauCeti.QuantumPlane.x q =
      TauCeti.QuantumPlane.basis q (0, 2) := by
  simp [TauCeti.QuantumPlane.x_eq_basis]

private lemma quantumPlane_y_mul_y {K : Type*} [CommRing K] (q : K) :
    TauCeti.QuantumPlane.y q * TauCeti.QuantumPlane.y q =
      TauCeti.QuantumPlane.basis q (2, 0) := by
  simp [TauCeti.QuantumPlane.y_eq_basis]

private lemma quantumPlane_y_mul_x {K : Type*} [CommRing K] (q : K) :
    TauCeti.QuantumPlane.y q * TauCeti.QuantumPlane.x q =
      TauCeti.QuantumPlane.basis q (1, 1) := by
  simp [TauCeti.QuantumPlane.x_eq_basis, TauCeti.QuantumPlane.y_eq_basis]

private lemma quantumPlane_x_mul_y_basis {K : Type*} [CommRing K] (q : K) :
    TauCeti.QuantumPlane.x q * TauCeti.QuantumPlane.y q =
      q • TauCeti.QuantumPlane.basis q (1, 1) := by
  rw [TauCeti.QuantumPlane.x_mul_y, quantumPlane_y_mul_x]

/-- **Linear Endomorphism Rigidity on the Quantum Plane**: over any commutative domain `K` with
$q^2 \ne 1$, any $K$-algebra endomorphism of `TauCeti.QuantumPlane q` preserving the span of `x`
and `y` satisfies $a c = 0$, $b d = 0$, and $b c = 0$. -/
theorem quantumPlane_linear_endomorphism_coeffs {K : Type*} [CommRing K] [IsDomain K] {q : K}
    (hq : q ^ 2 ≠ 1) (φ : TauCeti.QuantumPlane q →ₐ[K] TauCeti.QuantumPlane q) {a b c d : K}
    (hx : φ (TauCeti.QuantumPlane.x q) =
      a • TauCeti.QuantumPlane.x q + b • TauCeti.QuantumPlane.y q)
    (hy : φ (TauCeti.QuantumPlane.y q) =
      c • TauCeti.QuantumPlane.x q + d • TauCeti.QuantumPlane.y q) :
    a * c = 0 ∧ b * d = 0 ∧ b * c = 0 := by
  have hrel := congrArg φ (TauCeti.QuantumPlane.x_mul_y q)
  rw [map_mul, map_smul, map_mul, hx, hy] at hrel
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
    quantumPlane_x_mul_x, quantumPlane_y_mul_y, quantumPlane_y_mul_x,
    quantumPlane_x_mul_y_basis] at hrel
  have h02 := congrArg (fun z ↦ (TauCeti.QuantumPlane.basis q).repr z (0, 2)) hrel
  have h20 := congrArg (fun z ↦ (TauCeti.QuantumPlane.basis q).repr z (2, 0)) hrel
  have h11 := congrArg (fun z ↦ (TauCeti.QuantumPlane.basis q).repr z (1, 1)) hrel
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq, OfNat.zero_ne_ofNat,
    OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, zero_ne_one, one_ne_zero,
    and_self, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero] at h02 h20 h11
  have hq1 : 1 - q ≠ 0 := fun h ↦ hq (by rw [(sub_eq_zero.mp h).symm, one_pow])
  have hq2 : 1 - q ^ 2 ≠ 0 := fun h ↦ hq (sub_eq_zero.mp h).symm
  have hac : (1 - q) * (a * c) = 0 := by linear_combination h02
  have hbd : (1 - q) * (b * d) = 0 := by linear_combination h20
  have hbc : (1 - q ^ 2) * (b * c) = 0 := by linear_combination h11
  exact ⟨(mul_eq_zero.mp hac).resolve_left hq1, (mul_eq_zero.mp hbd).resolve_left hq1,
    (mul_eq_zero.mp hbc).resolve_left hq2⟩

/-- **Classical Linear Symmetry Collapse on the Quantum Plane**: over any commutative domain `K`
with $q^2 \ne 1$, any non-degenerate linear $K$-algebra endomorphism (`a * d - b * c ≠ 0`) of
`TauCeti.QuantumPlane q` must be purely diagonal (`b = 0 ∧ c = 0`). -/
theorem quantumPlane_linear_endomorphism_diagonal_of_det_ne_zero {K : Type*} [CommRing K]
    [IsDomain K] {q : K} (hq : q ^ 2 ≠ 1)
    (φ : TauCeti.QuantumPlane q →ₐ[K] TauCeti.QuantumPlane q) {a b c d : K}
    (hx : φ (TauCeti.QuantumPlane.x q) =
      a • TauCeti.QuantumPlane.x q + b • TauCeti.QuantumPlane.y q)
    (hy : φ (TauCeti.QuantumPlane.y q) =
      c • TauCeti.QuantumPlane.x q + d • TauCeti.QuantumPlane.y q)
    (hdet : a * d - b * c ≠ 0) : b = 0 ∧ c = 0 := by
  rcases quantumPlane_linear_endomorphism_coeffs hq φ hx hy with ⟨hac, hbd, hbc⟩
  rw [hbc, sub_zero] at hdet
  exact ⟨(mul_eq_zero.mp hbd).resolve_right (right_ne_zero_of_mul hdet),
    (mul_eq_zero.mp hac).resolve_left (left_ne_zero_of_mul hdet)⟩

/-- **Classical Linear Symmetry Collapse on the Hecke $R$-Matrix Space**: over any commutative
domain `K` with `(q : K) ^ 2 ≠ 1`, every invertible linear $K$-algebra endomorphism of
`RMatrixAlgebra K 2 (q⁻¹) (heckeRMatrix q)` collapses to the diagonal torus (`b = 0 ∧ c = 0`). -/
theorem rMatrix_hecke_linear_endomorphism_diagonal_of_det_ne_zero {K : Type*} [CommRing K]
    [IsDomain K] {q : Kˣ} (hq : (q : K) ^ 2 ≠ 1)
    (ψ : RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) →ₐ[K]
      RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q))
    {a b c d : K}
    (hx : ψ (RMatrixAlgebra.coord 0) =
      a • RMatrixAlgebra.coord 0 + b • RMatrixAlgebra.coord 1)
    (hy : ψ (RMatrixAlgebra.coord 1) =
      c • RMatrixAlgebra.coord 0 + d • RMatrixAlgebra.coord 1)
    (hdet : a * d - b * c ≠ 0) : b = 0 ∧ c = 0 := by
  let E := RMatrixAlgebra.quantumPlaneAlgEquiv K q
  let φ : TauCeti.QuantumPlane (q : K) →ₐ[K] TauCeti.QuantumPlane (q : K) :=
    E.toAlgHom.comp (ψ.comp E.symm.toAlgHom)
  have hφx : φ (TauCeti.QuantumPlane.x (q : K)) =
      a • TauCeti.QuantumPlane.x (q : K) + b • TauCeti.QuantumPlane.y (q : K) := by
    simp [φ, E, hx]
  have hφy : φ (TauCeti.QuantumPlane.y (q : K)) =
      c • TauCeti.QuantumPlane.x (q : K) + d • TauCeti.QuantumPlane.y (q : K) := by
    simp [φ, E, hy]
  exact quantumPlane_linear_endomorphism_diagonal_of_det_ne_zero hq φ hφx hφy hdet

/-- At $q = 1$, `heckeRMatrix 1` coincides with `flipRMatrix`. -/
@[simp, grind =]
theorem heckeRMatrix_one (K : Type*) [CommRing K] :
    heckeRMatrix (1 : Kˣ) = flipRMatrix := by
  funext μ ν σ τ
  fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> fin_cases τ <;> simp

/-- Linear $2 \times 2$ coordinate endomorphism of the classical commutative coordinate ring
`MvPolynomial (Fin 2) K` induced by a matrix `A : Matrix (Fin 2) (Fin 2) K`. -/
noncomputable def sl2LinearMvPolyEndo {K : Type*} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval ![A 0 0 • MvPolynomial.X 0 + A 0 1 • MvPolynomial.X 1,
    A 1 0 • MvPolynomial.X 0 + A 1 1 • MvPolynomial.X 1]

/-- Evaluation of `sl2LinearMvPolyEndo A` on `X 0`. -/
@[simp, grind =]
theorem sl2LinearMvPolyEndo_X_zero {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    sl2LinearMvPolyEndo A (MvPolynomial.X 0) =
      A 0 0 • MvPolynomial.X 0 + A 0 1 • MvPolynomial.X 1 := by
  simp [sl2LinearMvPolyEndo]

/-- Evaluation of `sl2LinearMvPolyEndo A` on `X 1`. -/
@[simp, grind =]
theorem sl2LinearMvPolyEndo_X_one {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    sl2LinearMvPolyEndo A (MvPolynomial.X 1) =
      A 1 0 • MvPolynomial.X 0 + A 1 1 • MvPolynomial.X 1 := by
  simp [sl2LinearMvPolyEndo]

private lemma sl2LinearMvPolyEndo_one {K : Type*} [CommRing K] :
    sl2LinearMvPolyEndo (1 : Matrix (Fin 2) (Fin 2) K) =
      AlgHom.id K (MvPolynomial (Fin 2) K) := by
  apply MvPolynomial.algHom_ext
  intro μ
  fin_cases μ <;> simp [Fin.zero_eta, Fin.mk_one]

private lemma sl2LinearMvPolyEndo_comp {K : Type*} [CommRing K]
    (A B : Matrix (Fin 2) (Fin 2) K) :
    (sl2LinearMvPolyEndo A).comp (sl2LinearMvPolyEndo B) = sl2LinearMvPolyEndo (B * A) := by
  apply MvPolynomial.algHom_ext
  intro μ
  fin_cases μ <;>
    · simp only [AlgHom.comp_apply, Fin.zero_eta, Fin.mk_one, sl2LinearMvPolyEndo_X_zero,
        sl2LinearMvPolyEndo_X_one, map_add, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Algebra.smul_def, map_mul, AlgHom.commutes]
      ring

/-- Any `2 × 2` matrix `A` with determinant `1` acts on `MvPolynomial (Fin 2) K` by an invertible
linear $K$-algebra automorphism `sl2LinearMvPolyEquiv A hdet`. -/
noncomputable def sl2LinearMvPolyEquiv {K : Type*} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) (hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  let B : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]
  have hBA : B * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, Fin.isValue]
    · linear_combination hdet
    · simp; ring
    · simp; ring
    · linear_combination hdet
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, Fin.isValue]
    · linear_combination hdet
    · simp; ring
    · simp; ring
    · linear_combination hdet
  AlgEquiv.ofAlgHom (sl2LinearMvPolyEndo A) (sl2LinearMvPolyEndo B)
    (by rw [sl2LinearMvPolyEndo_comp, hBA, sl2LinearMvPolyEndo_one])
    (by rw [sl2LinearMvPolyEndo_comp, hAB, sl2LinearMvPolyEndo_one])

/-- Underlying algebra homomorphism of `sl2LinearMvPolyEquiv A hdet`. -/
@[simp, grind =]
theorem sl2LinearMvPolyEquiv_toAlgHom {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K)
    (hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) :
    (sl2LinearMvPolyEquiv A hdet).toAlgHom = sl2LinearMvPolyEndo A := by
  rw [sl2LinearMvPolyEquiv]; rfl

/-- Classical invertible $\mathrm{SL}_2$ shear automorphism `X 0 ↦ X 0 + X 1, X 1 ↦ X 1` on
`MvPolynomial (Fin 2) K` at `q = 1`. -/
noncomputable def sl2LinearMvPolyShearEquiv (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  sl2LinearMvPolyEquiv (Matrix.of ![![(1 : K), 1], ![0, 1]]) (by simp)

/-- Action of the `SL₂` shear `Matrix.of ![![1, 1], ![0, 1]]` on `X 0`:
$X_0 \mapsto X_0 + X_1$. -/
theorem sl2LinearMvPolyEndo_shear_X_zero (K : Type*) [CommRing K] :
    sl2LinearMvPolyEndo (Matrix.of ![![(1 : K), 1], ![0, 1]]) (MvPolynomial.X 0) =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp

/-- Action of the `SL₂` shear `Matrix.of ![![1, 1], ![0, 1]]` on `X 1`: $X_1 \mapsto X_1$. -/
theorem sl2LinearMvPolyEndo_shear_X_one (K : Type*) [CommRing K] :
    sl2LinearMvPolyEndo (Matrix.of ![![(1 : K), 1], ![0, 1]]) (MvPolynomial.X 1) =
      MvPolynomial.X 1 := by
  simp

/-- Action of `sl2LinearMvPolyShearEquiv K` on `X 0`. -/
@[simp, grind =]
theorem sl2LinearMvPolyShearEquiv_X_zero (K : Type*) [CommRing K] :
    sl2LinearMvPolyShearEquiv K (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  change (sl2LinearMvPolyShearEquiv K).toAlgHom (MvPolynomial.X 0) = _
  rw [sl2LinearMvPolyShearEquiv, sl2LinearMvPolyEquiv_toAlgHom, sl2LinearMvPolyEndo_shear_X_zero]

/-- Action of `sl2LinearMvPolyShearEquiv K` on `X 1`. -/
@[simp, grind =]
theorem sl2LinearMvPolyShearEquiv_X_one (K : Type*) [CommRing K] :
    sl2LinearMvPolyShearEquiv K (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  change (sl2LinearMvPolyShearEquiv K).toAlgHom (MvPolynomial.X 1) = _
  rw [sl2LinearMvPolyShearEquiv, sl2LinearMvPolyEquiv_toAlgHom, sl2LinearMvPolyEndo_shear_X_one]

private noncomputable def upperTriangularMatrixRep {K : Type*} [CommRing K] (q : Kˣ) :
    QuantumSL2 K q →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  let eA : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (q : K) else 0) else (if j = 0 then 0 else 1)
  let eB : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else 0
  let eD : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then ((q⁻¹ : Kˣ) : K) else 0) else (if j = 0 then 0 else 1)
  QuantumSL2.lift q eA eB 0 eD
    ⟨by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [eA, eB, Matrix.mul_apply, Fin.sum_univ_two],
     by simp,
     by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [eB, eD, Matrix.mul_apply, Fin.sum_univ_two],
     by simp, by simp,
     by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [eA, eD, Matrix.mul_apply, Fin.sum_univ_two, mul_comm (q : K) ((q⁻¹ : Kˣ) : K)]⟩
    (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [eA, eD, Matrix.mul_apply, Fin.sum_univ_two])

/- Lower-triangular 2 × 2 matrix representation `QuantumSL2 K q →ₐ[K] Matrix (Fin 2) (Fin 2) K`
witnessing non-vanishing of `QuantumSL2.c q`. -/
private noncomputable def lowerTriangularMatrixAlgHom {K : Type*} [CommRing K] (q : Kˣ) :
    QuantumSL2 K q →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  let eA : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (q : K) else 0) else (if j = 0 then 0 else 1)
  let eC : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else 0
  let eD : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then ((q⁻¹ : Kˣ) : K) else 0) else (if j = 0 then 0 else 1)
  QuantumSL2.lift q eA 0 eC eD
    ⟨by simp,
     by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [eA, eC, Matrix.mul_apply, Fin.sum_univ_two],
     by simp,
     by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [eC, eD, Matrix.mul_apply, Fin.sum_univ_two],
     by simp,
     by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [eA, eD, Matrix.mul_apply, Fin.sum_univ_two, mul_comm (q : K) ((q⁻¹ : Kˣ) : K)]⟩
    (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [eA, eD, Matrix.mul_apply, Fin.sum_univ_two])

private lemma lowerTriangularMatrixAlgHom_c_01 {K : Type*} [CommRing K] (q : Kˣ) :
    lowerTriangularMatrixAlgHom q (QuantumSL2.c q) 0 1 = 1 := by
  have hc : lowerTriangularMatrixAlgHom q (QuantumSL2.c q) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (0 : K) else 1) else 0 := by
    dsimp only [lowerTriangularMatrixAlgHom]
    exact QuantumSL2.lift_c _ _ _
  rw [hc]; rfl

/-- Over any nontrivial commutative ring `K`, the off-diagonal generator `QuantumSL2.b q` is
nonzero. -/
theorem quantumSL2_b_ne_zero {K : Type*} [CommRing K] [Nontrivial K] (q : Kˣ) :
    QuantumSL2.b q ≠ 0 := by
  intro h0
  have h01 := congrArg (fun z ↦ QuantumSL2.upperTriangularMatrixAlgHom q z 0 1) h0
  simp only [QuantumSL2.upperTriangularMatrixAlgHom_b_01, map_zero, Matrix.zero_apply] at h01
  exact one_ne_zero h01

/-- Over any nontrivial commutative ring `K`, the off-diagonal generator `QuantumSL2.c q` is
nonzero. -/
theorem quantumSL2_c_ne_zero {K : Type*} [CommRing K] [Nontrivial K] (q : Kˣ) :
    QuantumSL2.c q ≠ 0 := by
  intro h0
  have h01 := congrArg (fun z ↦ lowerTriangularMatrixAlgHom q z 0 1) h0
  simp only [lowerTriangularMatrixAlgHom_c_01, map_zero, Matrix.zero_apply] at h01
  exact one_ne_zero h01

/-- Whenever `(q : K) ≠ 1`, `QuantumSL2 K q` is genuinely noncommutative:
`a q * b q ≠ b q * a q`. -/
theorem quantumSL2_a_mul_b_ne_b_mul_a {K : Type*} [CommRing K] {q : Kˣ} (hq : (q : K) ≠ 1) :
    QuantumSL2.a q * QuantumSL2.b q ≠ QuantumSL2.b q * QuantumSL2.a q := by
  intro hcomm
  have h01 := congrArg (fun z ↦ upperTriangularMatrixRep q z 0 1) hcomm
  have ha : upperTriangularMatrixRep q (QuantumSL2.a q) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (q : K) else 0) else (if j = 0 then 0 else 1) := by
    dsimp only [upperTriangularMatrixRep]
    exact QuantumSL2.lift_a _ _ _
  have hb : upperTriangularMatrixRep q (QuantumSL2.b q) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (0 : K) else 1) else 0 := by
    dsimp only [upperTriangularMatrixRep]
    exact QuantumSL2.lift_b _ _ _
  rw [map_mul, map_mul, ha, hb] at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue] at h01
  norm_num at h01
  exact hq (Units.val_eq_one.mpr h01)

/-- Non-diagonality of the quantum $\mathrm{SL}_q(2)$ coaction on `coord 0`: the off-diagonal
`coord 1 ⊗ QuantumSL2.c q` component does not vanish. -/
theorem heckeQuantumSL2Coact_coord_zero_ne_diag {K : Type*} [CommRing K] [Nontrivial K]
    (q : Kˣ) :
    heckeQuantumSL2Coact K q (RMatrixAlgebra.coord 0) ≠
      RMatrixAlgebra.coord 0 ⊗ₜ[K] QuantumSL2.a q := by
  intro hdiag
  let φ : RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) →ₗ[K] K :=
    ((TauCeti.QuantumPlane.basis (q : K)).coord (1, 0)).comp
      (RMatrixAlgebra.quantumPlaneAlgEquiv K q).toLinearMap
  let ψ : QuantumSL2 K q →ₗ[K] K :=
    { toFun := fun z ↦ lowerTriangularMatrixAlgHom q z 0 1
      map_add' := fun u v ↦ by simp
      map_smul' := fun r u ↦ by simp }
  have hval := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map φ ψ) hdiag
  have hφ0 : φ (RMatrixAlgebra.coord 0) = 0 := by simp [φ, TauCeti.QuantumPlane.x_eq_basis]
  have hφ1 : φ (RMatrixAlgebra.coord 1) = 1 := by simp [φ, TauCeti.QuantumPlane.y_eq_basis]
  have hψc : ψ (QuantumSL2.c q) = 1 := lowerTriangularMatrixAlgHom_c_01 q
  rw [heckeQuantumSL2Coact_coord_zero] at hval
  simp only [map_add, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, hφ0, hφ1, hψc, zero_smul, zero_add, one_smul] at hval
  exact one_ne_zero hval

/-- Non-diagonality of the quantum $\mathrm{SL}_q(2)$ coaction on `coord 1`: the off-diagonal
`coord 0 ⊗ QuantumSL2.b q` component does not vanish. -/
theorem heckeQuantumSL2Coact_coord_one_ne_diag {K : Type*} [CommRing K] [Nontrivial K]
    (q : Kˣ) :
    heckeQuantumSL2Coact K q (RMatrixAlgebra.coord 1) ≠
      RMatrixAlgebra.coord 1 ⊗ₜ[K] QuantumSL2.d q := by
  intro hdiag
  let φ : RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) →ₗ[K] K :=
    ((TauCeti.QuantumPlane.basis (q : K)).coord (0, 1)).comp
      (RMatrixAlgebra.quantumPlaneAlgEquiv K q).toLinearMap
  let ψ : QuantumSL2 K q →ₗ[K] K :=
    { toFun := fun z ↦ QuantumSL2.upperTriangularMatrixAlgHom q z 0 1
      map_add' := fun u v ↦ by simp
      map_smul' := fun r u ↦ by simp }
  have hval := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map φ ψ) hdiag
  have hφ0 : φ (RMatrixAlgebra.coord 0) = 1 := by simp [φ, TauCeti.QuantumPlane.x_eq_basis]
  have hφ1 : φ (RMatrixAlgebra.coord 1) = 0 := by simp [φ, TauCeti.QuantumPlane.y_eq_basis]
  have hψb : ψ (QuantumSL2.b q) = 1 := QuantumSL2.upperTriangularMatrixAlgHom_b_01 q
  rw [heckeQuantumSL2Coact_coord_one] at hval
  simp only [map_add, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, hφ0, hφ1, hψb, zero_smul, add_zero, one_smul] at hval
  exact one_ne_zero hval

/-- Classical diagonal torus endomorphism on the Hecke $R$-matrix space recovered by specializing
`heckeQuantumSL2Coact K q` along `QuantumSL2.torusAlgHom q u`. -/
noncomputable def heckeTorusEndo (K : Type*) [CommRing K] (q u : Kˣ) :
    RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) →ₐ[K]
      RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) :=
  (Algebra.TensorProduct.rid K K _).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id K _) (QuantumSL2.torusAlgHom q u)).comp
      (heckeQuantumSL2Coact K q))

/-- Unfolding lemma for `heckeTorusEndo`. -/
theorem heckeTorusEndo_def (K : Type*) [CommRing K] (q u : Kˣ) :
    heckeTorusEndo K q u =
      (Algebra.TensorProduct.rid K K _).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id K _) (QuantumSL2.torusAlgHom q u)).comp
          (heckeQuantumSL2Coact K q)) := by rfl

/-- `heckeTorusEndo` scales `coord 0` by `u`. -/
@[simp, grind =]
theorem heckeTorusEndo_coord_zero (K : Type*) [CommRing K] (q u : Kˣ) :
    heckeTorusEndo K q u (RMatrixAlgebra.coord 0) = (u : K) • RMatrixAlgebra.coord 0 := by
  simp [heckeTorusEndo_def]

/-- `heckeTorusEndo` scales `coord 1` by `u⁻¹`. -/
@[simp, grind =]
theorem heckeTorusEndo_coord_one (K : Type*) [CommRing K] (q u : Kˣ) :
    heckeTorusEndo K q u (RMatrixAlgebra.coord 1) =
      ((u⁻¹ : Kˣ) : K) • RMatrixAlgebra.coord 1 := by
  simp [heckeTorusEndo_def]

end ClassicalCollapseAndQuantumEnlargement

end Papers.arxiv_2301_03108

end
