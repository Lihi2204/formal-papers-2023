module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Patel, Patrick De Leenheer, "On the
   spectral radius properties of a key matrix in periodic impulse control", arXiv:2310.07616,
   https://arxiv.org/abs/2310.07616. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2310_07616.ConvexAppendix
public import Papers.arxiv_2310_07616.SpectralRadius

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Spectral Radius Convexity, Ellipsoid Variational Formula, and Boundary Behavior

Formalization of the main spectral radius convexity theorem (Section 3), the scalar-`D` special
case, the `2 × 2` rotation non-convexity counterexample (Remark and Claim in Section 3), the
boundary asymptotics near `τ = +∞` (Section 4), and the triangular non-necessity counterexample
(Section 6) from Swati Patel and Patrick De Leenheer, *"On the spectral radius properties of a key
matrix in periodic impulse control"* (`arXiv:2310.07616`), under standard Lean axioms.

## Main declarations

* Ellipsoid variational formula and main convexity theorem:
  `posDef_sqrt_diagonal_mul_exp`, `matSpectralRadius_mul_exp_eq_posDef`,
  `ellipsoid_nonempty_and_norm_bounds`, `matSpectralRadius_mul_exp_eq_iSup_ellipsoid`,
  `convexOn_univ_matSpectralRadius_mul_exp`, `convexOn_matSpectralRadius_mul_exp`,
  `continuous_matSpectralRadius_mul_exp`, `strongConvexOn_matSpectralRadius_mul_exp`,
  `strictConvexOn_matSpectralRadius_mul_exp`.
* Scalar-`D` special case:
  `matSpectralRadius_smul_one_mul_exp`, `matSpectralRadius_const_diag_mul_exp`,
  `IsDiagonallySymmetrizable.largestEigenvalue_ne_zero_of_isUnit`,
  `strictMonoOn_or_strictAntiOn_smul_one_mul_exp`,
  `strictMonoOn_or_strictAntiOn_smul_one_mul_exp_of_isUnit`.
* Positivity and boundary asymptotics near `+∞`:
  `matSpectralRadius_mul_exp_pos`, `tendsto_matSpectralRadius_mul_exp_atTop`,
  `tendsto_matSpectralRadius_mul_exp_zero`.
* Non-convexity `2 × 2` rotation counterexample and errata witnesses:
  `not_isDiagonallySymmetrizable_rot`, `spectrum_real_rot_eq_empty`, `exp_smul_rot`,
  `diag_mul_exp_smul_rot`, `charpoly_diag_mul_exp_smul_rot`,
  `spectrum_complex_diag_mul_exp_smul_rot_real_branch`,
  `spectrum_complex_diag_mul_exp_smul_rot_imag_branch`,
  `matSpectralRadius_diag_mul_exp_smul_rot_of_le`,
  `matSpectralRadius_diag_mul_exp_smul_rot_of_lt`,
  `sourceRemark_branch1_eigenvalue_and_specrad_counterexample`,
  `sourceRemark_branch2_eigenvalue_and_specrad_counterexample`,
  `sourceClaim_proof_bound_counterexample`, `strongConvexOn_neg_matSpectralRadius_rot`,
  `not_convexOn_matSpectralRadius_rot_of_lt`, `not_convexOn_matSpectralRadius_rot`.
* Triangular non-necessity counterexample:
  `isUpperTriangular_exp`, `isLowerTriangular_exp`,
  `upperTriangular_not_isDiagonallySymmetrizable`,
  `lowerTriangular_not_isDiagonallySymmetrizable`,
  `matSpectralRadius_diag_mul_exp_of_isUpperTriangular`,
  `convexOn_matSpectralRadius_mul_exp_of_isUpperTriangular`,
  `matSpectralRadius_diag_mul_exp_of_isLowerTriangular`,
  `convexOn_matSpectralRadius_mul_exp_of_isLowerTriangular`,
  `triangular_non_necessity_witness`.

## Source correspondence

* `Manuscript_arXiv.tex`:
  - Section 3, Theorem `\ref{main}` and scalar-`D` remark (lines 256–377):
    `matSpectralRadius_mul_exp_eq_iSup_ellipsoid`, `convexOn_matSpectralRadius_mul_exp`,
    `strongConvexOn_matSpectralRadius_mul_exp`, `matSpectralRadius_smul_one_mul_exp`,
    `strictMonoOn_or_strictAntiOn_smul_one_mul_exp`.
  - Section 3, Remark and Claim (lines 381–437): `exp_smul_rot`, `diag_mul_exp_smul_rot`,
    `matSpectralRadius_diag_mul_exp_smul_rot_of_le`,
    `matSpectralRadius_diag_mul_exp_smul_rot_of_lt`, `strongConvexOn_neg_matSpectralRadius_rot`,
    `not_convexOn_matSpectralRadius_rot`, and the three `source*` counterexamples.
  - Section 4, Lemma `\ref{near-infinity}` (lines 487–523) and positivity (line 611):
    `matSpectralRadius_mul_exp_pos`, `tendsto_matSpectralRadius_mul_exp_atTop`,
    `tendsto_matSpectralRadius_mul_exp_zero`.
  - Section 6, triangular non-necessity counterexample (lines 806–807):
    `isUpperTriangular_exp`, `isLowerTriangular_exp`,
    `convexOn_matSpectralRadius_mul_exp_of_isUpperTriangular`,
    `convexOn_matSpectralRadius_mul_exp_of_isLowerTriangular`, `triangular_non_necessity_witness`.

## Formalization Notes

* Section 3, Remark (lines 406–408): in the quadratic formula for the eigenvalues of
  `D e^{τ A}` with `D = diag(1, d)` and `A = !![0, -1; 1, 0]`, the real part drops the factor
  `cos τ`, printing `1` instead of `cos τ` in both discriminant branches.
* Section 3, Remark (lines 415–416): the resulting spectral radius formulas inherit `1` in place
  of `|cos τ|` in the real-root branch and `(1 + d) / 2 * sqrt (sin^2 τ + 4d/(1+d)^2)` instead
  of `sqrt d` in the complex-conjugate branch
  (`sourceRemark_branch1_eigenvalue_and_specrad_counterexample`,
  `sourceRemark_branch2_eigenvalue_and_specrad_counterexample`).
* Section 3, Claim proof (line 426): the bound `f'(x) ≥ (1 + d) / (4 g(p))` for `x ∈ [g(p), g(0)]`
  omits the square root on `g(p)` and reverses the monotonicity of `x ↦ 1 / √x`; since
  `0 < g(p) < 1`, the reverse strict inequality `f'(g(p)) < (1 + d) / (4 g(p))` holds
  (`sourceClaim_proof_bound_counterexample`), and the repaired Claim still holds using the true
  spectral radius formula `τ ↦ (1 + d) / 2 * (cos τ + sqrt (g τ))` on `[0, p]`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_07616

open Filter Matrix Polynomial Set Topology
open PaperLib.Optimization.FirstOrder (strongConvexOn_of_deriv2_ge)
open scoped InnerProductSpace Matrix

/-! ### 1. Ellipsoid Rayleigh Quotient Formula and Main Convexity Theorem -/

section MainTheorem

private lemma mulVec_dotProduct {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma dotProduct_mulVec_transpose {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u v : Fin N → ℝ) : u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_comm, mulVec_dotProduct, dotProduct_comm]

private lemma isUnit_diagonal_of_ne_zero {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (diagonal d) :=
  Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ Ne.isUnit (hd i))

private lemma diagonal_inv_eq {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun i ↦ (d i)⁻¹) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (hd i))

private lemma diagonal_mul_comm {N : ℕ} (d₁ d₂ : Fin N → ℝ) :
    diagonal d₁ * diagonal d₂ = diagonal d₂ * diagonal d₁ := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm (d₁ i) (d₂ i)

private lemma unitary_mul_transpose {N : ℕ} (Q : Matrix.unitaryGroup (Fin N) ℝ) :
    (Q : Matrix (Fin N) (Fin N) ℝ) * (Q : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self Q
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma unitary_transpose_mul {N : ℕ} (Q : Matrix.unitaryGroup (Fin N) ℝ) :
    (Q : Matrix (Fin N) (Fin N) ℝ)ᵀ * (Q : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self Q
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma unitary_isUnit {N : ℕ} (Q : Matrix.unitaryGroup (Fin N) ℝ) :
    IsUnit (Q : Matrix (Fin N) (Fin N) ℝ) :=
  ⟨⟨(Q : Matrix (Fin N) (Fin N) ℝ), (Q : Matrix (Fin N) (Fin N) ℝ)ᵀ,
    unitary_mul_transpose Q, unitary_transpose_mul Q⟩, rfl⟩

private lemma unitary_inv_eq_transpose {N : ℕ} (Q : Matrix.unitaryGroup (Fin N) ℝ) :
    (Q : Matrix (Fin N) (Fin N) ℝ)⁻¹ = (Q : Matrix (Fin N) (Fin N) ℝ)ᵀ :=
  Matrix.inv_eq_right_inv (unitary_mul_transpose Q)

private lemma dHalf_mul_dHalf {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) :
    diagonal (fun i ↦ Real.sqrt (D i i)) * diagonal (fun i ↦ Real.sqrt (D i i)) = D := by
  rw [Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i ↦ Real.sqrt (D i i) * Real.sqrt (D i i)) = Matrix.diag D := by
    ext i; exact Real.mul_self_sqrt (hDpos i).le
  rw [hdiag, hDdiag.diagonal_diag]

private lemma dHalf_inv_mul_dHalf_inv {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) :
    (diagonal (fun i ↦ Real.sqrt (D i i)))⁻¹ * (diagonal (fun i ↦ Real.sqrt (D i i)))⁻¹ =
      D⁻¹ := by
  have hsqrt_ne : ∀ i, Real.sqrt (D i i) ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hDpos i)).ne'
  rw [diagonal_inv_eq hsqrt_ne, Matrix.diagonal_mul_diagonal]
  have hD_eq : D = diagonal (fun i ↦ D i i) := hDdiag.diagonal_diag.symm
  conv_rhs => rw [hD_eq, diagonal_inv_eq (fun i ↦ (hDpos i).ne')]
  congr 1; ext i; rw [← mul_inv, Real.mul_self_sqrt (hDpos i).le]

private lemma ellipsoid_norm_id {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) (Qm : Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) :
    let dHalf := diagonal (fun i ↦ Real.sqrt (D i i))
    (dHalf⁻¹ *ᵥ (Qm *ᵥ y)) ⬝ᵥ (dHalf⁻¹ *ᵥ (Qm *ᵥ y)) = y ⬝ᵥ ((Qmᵀ * D⁻¹ * Qm) *ᵥ y) := by
  let dHalf := diagonal (fun i ↦ Real.sqrt (D i i))
  have hsqrt_ne : ∀ i, Real.sqrt (D i i) ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hDpos i)).ne'
  have hdHalf_inv_symm : (dHalf⁻¹)ᵀ = dHalf⁻¹ := by
    rw [diagonal_inv_eq hsqrt_ne, Matrix.diagonal_transpose]
  calc
    (dHalf⁻¹ *ᵥ (Qm *ᵥ y)) ⬝ᵥ (dHalf⁻¹ *ᵥ (Qm *ᵥ y))
        = (Qm *ᵥ y) ⬝ᵥ ((dHalf⁻¹)ᵀ *ᵥ (dHalf⁻¹ *ᵥ (Qm *ᵥ y))) := mulVec_dotProduct _ _ _
    _ = (Qm *ᵥ y) ⬝ᵥ (D⁻¹ *ᵥ (Qm *ᵥ y)) := by
          rw [hdHalf_inv_symm, Matrix.mulVec_mulVec, dHalf_inv_mul_dHalf_inv hDdiag hDpos]
    _ = y ⬝ᵥ (Qmᵀ *ᵥ (D⁻¹ *ᵥ (Qm *ᵥ y))) := mulVec_dotProduct _ _ _
    _ = y ⬝ᵥ ((Qmᵀ * D⁻¹ * Qm) *ᵥ y) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- For a symmetric (`IsHermitian`) matrix `S` and a vector of positive diagonal entries `D i i`,
the matrix `D^{1/2} * exp (τ • S) * D^{1/2}` is positive definite for every `τ : ℝ`. -/
theorem posDef_sqrt_diagonal_mul_exp {N : ℕ} {D S : Matrix (Fin N) (Fin N) ℝ}
    (hDpos : ∀ i, 0 < D i i) (hS : S.IsHermitian) (τ : ℝ) :
    (diagonal (fun i ↦ Real.sqrt (D i i)) * NormedSpace.exp (τ • S) *
      diagonal (fun i ↦ Real.sqrt (D i i))).PosDef := by
  let dHalf := diagonal (fun i ↦ Real.sqrt (D i i))
  have hdHalf_unit : IsUnit dHalf :=
    isUnit_diagonal_of_ne_zero fun i ↦ (Real.sqrt_pos.mpr (hDpos i)).ne'
  have hExpPosDef : (NormedSpace.exp (τ • S)).PosDef :=
    Matrix.IsHermitian.posDef_exp (hS.smul (IsSelfAdjoint.all τ))
  have hstar : star dHalf = dHalf := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  simpa only [dHalf, hstar] using hdHalf_unit.posDef_star_left_conjugate_iff.mpr hExpPosDef

/-- Similarity reduction of the spectral radius: if `S = (diagonal t)⁻¹ * A * diagonal t` and
`D` is positive diagonal, then `r(D * exp (τ • A)) = r(D^{1/2} * exp (τ • S) * D^{1/2})`. -/
theorem matSpectralRadius_mul_exp_eq_posDef {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {t : Fin N → ℝ} (ht : ∀ i, t i ≠ 0) (τ : ℝ) :
    matSpectralRadius (D * NormedSpace.exp (τ • A)) =
      matSpectralRadius (diagonal (fun i ↦ Real.sqrt (D i i)) *
        NormedSpace.exp (τ • ((diagonal t)⁻¹ * A * diagonal t)) *
        diagonal (fun i ↦ Real.sqrt (D i i))) := by
  let T : Matrix (Fin N) (Fin N) ℝ := diagonal t
  have hTunit : IsUnit T := isUnit_diagonal_of_ne_zero ht
  have hTinv_comm : T⁻¹ * D = D * T⁻¹ := by
    have hD : D = diagonal (Matrix.diag D) := hDdiag.diagonal_diag.symm
    rw [hD, diagonal_inv_eq ht]; exact diagonal_mul_comm _ _
  have hconj_exp :
      NormedSpace.exp (τ • ((diagonal t)⁻¹ * A * diagonal t)) =
        T⁻¹ * NormedSpace.exp (τ • A) * T := by
    rw [show τ • ((diagonal t)⁻¹ * A * diagonal t) = T⁻¹ * (τ • A) * T by simp [T],
      Matrix.exp_conj' T (τ • A) hTunit]
  have hsim : T⁻¹ * (D * NormedSpace.exp (τ • A)) * T =
      D * NormedSpace.exp (τ • ((diagonal t)⁻¹ * A * diagonal t)) := by
    calc T⁻¹ * (D * NormedSpace.exp (τ • A)) * T
        = (T⁻¹ * D) * (NormedSpace.exp (τ • A) * T) := by simp only [Matrix.mul_assoc]
      _ = D * (T⁻¹ * NormedSpace.exp (τ • A) * T) := by
            rw [hTinv_comm]; simp only [Matrix.mul_assoc]
      _ = D * NormedSpace.exp (τ • ((diagonal t)⁻¹ * A * diagonal t)) := by rw [hconj_exp]
  rw [← matSpectralRadius_conj_of_isUnit hTunit (D * NormedSpace.exp (τ • A)), hsim]
  let dHalf := diagonal (fun i ↦ Real.sqrt (D i i))
  have hsplit : D * NormedSpace.exp (τ • ((diagonal t)⁻¹ * A * diagonal t)) =
      dHalf * (dHalf * NormedSpace.exp (τ • ((diagonal t)⁻¹ * A * diagonal t))) := by
    rw [← Matrix.mul_assoc, dHalf_mul_dHalf hDdiag hDpos]
  rw [hsplit, matSpectralRadius_mul_comm, Matrix.mul_assoc]

/-- For `0 < N`, positive diagonal `D`, and unitary `Q`, the ellipsoid
`{y : Fin N → ℝ // y ⬝ᵥ ((Qᵀ * D⁻¹ * Q) *ᵥ y) = 1}` is nonempty and every element satisfies uniform
norm bounds `0 < dMin ≤ y ⬝ᵥ y ≤ dMax`. -/
theorem ellipsoid_nonempty_and_norm_bounds {N : ℕ} (hN : 0 < N)
    {D : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i)
    (Q : Matrix.unitaryGroup (Fin N) ℝ) :
    let Qm : Matrix (Fin N) (Fin N) ℝ := Q
    let E := {y : Fin N → ℝ // y ⬝ᵥ ((Qmᵀ * D⁻¹ * Qm) *ᵥ y) = 1}
    Nonempty E ∧ ∃ dMin dMax : ℝ, 0 < dMin ∧ dMin ≤ dMax ∧
      ∀ y : E, dMin ≤ y.1 ⬝ᵥ y.1 ∧ y.1 ⬝ᵥ y.1 ≤ dMax := by
  let Qm : Matrix (Fin N) (Fin N) ℝ := Q
  let dHalf := diagonal (fun i ↦ Real.sqrt (D i i))
  have hsqrt_ne : ∀ i, Real.sqrt (D i i) ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hDpos i)).ne'
  have hQqt : Qm * Qmᵀ = 1 := unitary_mul_transpose Q
  have hQtq : Qmᵀ * Qm = 1 := unitary_transpose_mul Q
  let i₀ : Fin N := ⟨0, hN⟩
  let x₀ : Fin N → ℝ := Pi.single i₀ 1
  let y₀ : Fin N → ℝ := Qmᵀ *ᵥ (dHalf *ᵥ x₀)
  have hy₀_inv : dHalf⁻¹ *ᵥ (Qm *ᵥ y₀) = x₀ := by
    have hdHalf_det : IsUnit dHalf.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_ne_zero hsqrt_ne)
    simp only [y₀, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc Qm Qmᵀ dHalf, hQqt, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hdHalf_det, Matrix.one_mulVec]
  have hy₀_mem : y₀ ⬝ᵥ ((Qmᵀ * D⁻¹ * Qm) *ᵥ y₀) = 1 := by
    rw [← ellipsoid_norm_id hDdiag hDpos Qm y₀, hy₀_inv]; simp [x₀]
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let dMin : ℝ := Finset.univ.inf' hne fun i ↦ D i i
  let dMax : ℝ := Finset.univ.sup' hne fun i ↦ D i i
  have hdMin_pos : 0 < dMin := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hDpos i
  have hdMin_le_dMax : dMin ≤ dMax :=
    (Finset.inf'_le (fun i ↦ D i i) (Finset.mem_univ i₀)).trans
      (Finset.le_sup' (fun i ↦ D i i) (Finset.mem_univ i₀))
  refine ⟨⟨⟨y₀, hy₀_mem⟩⟩, dMin, dMax, hdMin_pos, hdMin_le_dMax, fun y ↦ ?_⟩
  let z : Fin N → ℝ := Qm *ᵥ y.1
  have hz_norm : z ⬝ᵥ z = y.1 ⬝ᵥ y.1 := by
    calc
      z ⬝ᵥ z = y.1 ⬝ᵥ (Qmᵀ *ᵥ (Qm *ᵥ y.1)) := mulVec_dotProduct _ _ _
      _ = y.1 ⬝ᵥ ((Qmᵀ * Qm) *ᵥ y.1) := by rw [Matrix.mulVec_mulVec]
      _ = y.1 ⬝ᵥ y.1 := by rw [hQtq, Matrix.one_mulVec]
  have hz_sum : ∑ i : Fin N, (D i i)⁻¹ * (z i) ^ 2 = 1 := by
    have hD_eq : D = diagonal (fun i ↦ D i i) := hDdiag.diagonal_diag.symm
    have hDinv_diag : D⁻¹ = diagonal (fun i ↦ (D i i)⁻¹) := by
      conv_lhs => rw [hD_eq, diagonal_inv_eq (fun i ↦ (hDpos i).ne')]
    have h1 : z ⬝ᵥ (D⁻¹ *ᵥ z) = 1 := by
      calc
        z ⬝ᵥ (D⁻¹ *ᵥ z) = y.1 ⬝ᵥ (Qmᵀ *ᵥ (D⁻¹ *ᵥ (Qm *ᵥ y.1))) :=
          mulVec_dotProduct Qm y.1 (D⁻¹ *ᵥ (Qm *ᵥ y.1))
        _ = y.1 ⬝ᵥ ((Qmᵀ * D⁻¹ * Qm) *ᵥ y.1) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 1 := y.2
    rw [← h1, hDinv_diag, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec_diagonal, sq]; ring
  have hlow : dMax⁻¹ * (y.1 ⬝ᵥ y.1) ≤ 1 := by
    rw [← hz_norm, ← hz_sum, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [sq] using mul_le_mul_of_nonneg_right
      (inv_anti₀ (hDpos i) (Finset.le_sup' (fun j ↦ D j j) (Finset.mem_univ i))) (sq_nonneg (z i))
  have hhigh : 1 ≤ dMin⁻¹ * (y.1 ⬝ᵥ y.1) := by
    rw [← hz_norm, ← hz_sum, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [sq] using mul_le_mul_of_nonneg_right
      (inv_anti₀ hdMin_pos (Finset.inf'_le (fun j ↦ D j j) (Finset.mem_univ i))) (sq_nonneg (z i))
  have hdMax_pos : 0 < dMax := hdMin_pos.trans_le hdMin_le_dMax
  constructor
  · have := mul_le_mul_of_nonneg_left hhigh hdMin_pos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hdMin_pos.ne', one_mul] at this
  · have := mul_le_mul_of_nonneg_left hlow hdMax_pos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hdMax_pos.ne', one_mul] at this

private lemma exp_smul_isHermitian_eq {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.IsHermitian) (τ : ℝ) :
    let Q : Matrix (Fin N) (Fin N) ℝ := hS.eigenvectorUnitary
    NormedSpace.exp (τ • S) = Q * diagonal (fun i ↦ Real.exp (hS.eigenvalues i * τ)) * Qᵀ := by
  let Q : Matrix (Fin N) (Fin N) ℝ := hS.eigenvectorUnitary
  have hQunit : IsUnit Q := unitary_isUnit hS.eigenvectorUnitary
  have hQinv : Q⁻¹ = Qᵀ := unitary_inv_eq_transpose hS.eigenvectorUnitary
  have hspec : S = Q * diagonal hS.eigenvalues * Q⁻¹ := by
    have h := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hstar : star Q = Qᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa [Q, hstar, hQinv] using h
  have hsmul : τ • S = Q * diagonal (fun i ↦ hS.eigenvalues i * τ) * Q⁻¹ := by
    have hdiag : τ • diagonal hS.eigenvalues = diagonal (fun i ↦ hS.eigenvalues i * τ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
    conv_lhs => rw [hspec]
    rw [← smul_mul_assoc, ← mul_smul_comm, hdiag]
  have hexpDiag : NormedSpace.exp (diagonal fun i ↦ hS.eigenvalues i * τ) =
      diagonal (fun i ↦ Real.exp (hS.eigenvalues i * τ)) := by
    rw [Matrix.exp_diagonal]
    congr 1; ext i; rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  rw [hsmul, Matrix.exp_conj Q _ hQunit, hQinv, hexpDiag]

/-- **Ellipsoid Rayleigh quotient variational formula**: for `0 < N`, positive diagonal `D`, and
symmetric conjugate `S = (diagonal t)⁻¹ * A * diagonal t` with eigenvector orthogonal matrix `Q`,
the spectral radius `r(D exp (τ A))` is the supremum of `∑ i, exp (λ_i τ) y_i^2` over the
ellipsoid `{y // y ⬝ᵥ ((Qᵀ * D⁻¹ * Q) *ᵥ y) = 1}`. -/
theorem matSpectralRadius_mul_exp_eq_iSup_ellipsoid {N : ℕ} (hN : 0 < N)
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i)
    {t : Fin N → ℝ} (ht : ∀ i, t i ≠ 0)
    (hS : ((diagonal t)⁻¹ * A * diagonal t).IsHermitian) (τ : ℝ) :
    let Q : Matrix (Fin N) (Fin N) ℝ := hS.eigenvectorUnitary
    matSpectralRadius (D * NormedSpace.exp (τ • A)) =
      ⨆ y : {y : Fin N → ℝ // y ⬝ᵥ ((Qᵀ * D⁻¹ * Q) *ᵥ y) = 1},
        ∑ i : Fin N, Real.exp (hS.eigenvalues i * τ) * (y.1 i) ^ 2 := by
  let Q : Matrix (Fin N) (Fin N) ℝ := hS.eigenvectorUnitary
  let dHalf := diagonal (fun i ↦ Real.sqrt (D i i))
  have hPosDef := posDef_sqrt_diagonal_mul_exp hDpos hS τ
  rw [matSpectralRadius_mul_exp_eq_posDef hDdiag hDpos ht τ,
    matSpectralRadius_posDef_eq_iSup_dotProduct hN hPosDef]
  have hsqrt_ne : ∀ i, Real.sqrt (D i i) ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hDpos i)).ne'
  have hdHalf_det : IsUnit dHalf.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_ne_zero hsqrt_ne)
  have hdHalf_symm : dHalfᵀ = dHalf := Matrix.diagonal_transpose _
  have hQqt : Q * Qᵀ = 1 := unitary_mul_transpose hS.eigenvectorUnitary
  have hQtq : Qᵀ * Q = 1 := unitary_transpose_mul hS.eigenvectorUnitary
  have hleft_inv : ∀ x : Fin N → ℝ, dHalf⁻¹ *ᵥ (Q *ᵥ (Qᵀ *ᵥ (dHalf *ᵥ x))) = x := fun x ↦ by
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc Q Qᵀ dHalf, hQqt, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hdHalf_det, Matrix.one_mulVec]
  have hright_inv : ∀ y : Fin N → ℝ, Qᵀ *ᵥ (dHalf *ᵥ (dHalf⁻¹ *ᵥ (Q *ᵥ y))) = y := fun y ↦ by
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc dHalf dHalf⁻¹ Q, Matrix.mul_nonsing_inv _ hdHalf_det,
      Matrix.one_mul, hQtq, Matrix.one_mulVec]
  let e : {x : Fin N → ℝ // x ⬝ᵥ x = 1} ≃
      {y : Fin N → ℝ // y ⬝ᵥ ((Qᵀ * D⁻¹ * Q) *ᵥ y) = 1} :=
    { toFun := fun x ↦ ⟨Qᵀ *ᵥ (dHalf *ᵥ x.1), by
        rw [← ellipsoid_norm_id hDdiag hDpos Q _, hleft_inv x.1, x.2]⟩
      invFun := fun y ↦ ⟨dHalf⁻¹ *ᵥ (Q *ᵥ y.1), by
        rw [ellipsoid_norm_id hDdiag hDpos Q y.1, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (hleft_inv x.1)
      right_inv := fun y ↦ Subtype.ext (hright_inv y.1) }
  refine Equiv.iSup_congr e fun x ↦ ?_
  have hexp : NormedSpace.exp (τ • ((diagonal t)⁻¹ * A * diagonal t)) =
      Q * diagonal (fun i ↦ Real.exp (hS.eigenvalues i * τ)) * Qᵀ :=
    exp_smul_isHermitian_eq hS τ
  let Λ : Matrix (Fin N) (Fin N) ℝ := diagonal fun i ↦ Real.exp (hS.eigenvalues i * τ)
  have hquad : x.1 ⬝ᵥ ((dHalf * NormedSpace.exp (τ • ((diagonal t)⁻¹ * A * diagonal t)) *
      dHalf) *ᵥ x.1) = (e x).1 ⬝ᵥ (Λ *ᵥ (e x).1) := by
    calc
      x.1 ⬝ᵥ ((dHalf * NormedSpace.exp (τ • ((diagonal t)⁻¹ * A * diagonal t)) * dHalf) *ᵥ x.1)
          = x.1 ⬝ᵥ (dHalf *ᵥ (Q *ᵥ (Λ *ᵥ (Qᵀ *ᵥ (dHalf *ᵥ x.1))))) := by
            rw [hexp]; dsimp only [Q, Λ]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (dHalfᵀ *ᵥ x.1) ⬝ᵥ (Q *ᵥ (Λ *ᵥ (e x).1)) := dotProduct_mulVec_transpose _ _ _
      _ = (Qᵀ *ᵥ (dHalf *ᵥ x.1)) ⬝ᵥ (Λ *ᵥ (e x).1) := by
            rw [hdHalf_symm, dotProduct_mulVec_transpose]
      _ = (e x).1 ⬝ᵥ (Λ *ᵥ (e x).1) := rfl
  rw [hquad, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Λ, Matrix.mulVec_diagonal, sq]; ring

private lemma ellipsoid_exp_sum_bddAbove {N : ℕ} (hN : 0 < N)
    {D : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i)
    (Q : Matrix.unitaryGroup (Fin N) ℝ) (lam : Fin N → ℝ) (τ : ℝ) :
    let Qm : Matrix (Fin N) (Fin N) ℝ := Q
    BddAbove (Set.range fun y : {y : Fin N → ℝ // y ⬝ᵥ ((Qmᵀ * D⁻¹ * Qm) *ᵥ y) = 1} ↦
      ∑ i : Fin N, Real.exp (lam i * τ) * (y.1 i) ^ 2) := by
  obtain ⟨_, _, dMax, _, _, hbounds⟩ :=
    ellipsoid_nonempty_and_norm_bounds hN hDdiag hDpos Q
  refine ⟨(∑ i : Fin N, Real.exp (lam i * τ)) * dMax, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hsq_le : ∀ i : Fin N, (y.1 i) ^ 2 ≤ dMax := fun i ↦ by
    have hi_le : (y.1 i) ^ 2 ≤ y.1 ⬝ᵥ y.1 := by
      rw [dotProduct]
      simpa [sq] using Finset.single_le_sum (f := fun j ↦ y.1 j * y.1 j)
        (fun j _ ↦ mul_self_nonneg (y.1 j)) (Finset.mem_univ i)
    exact hi_le.trans (hbounds y).2
  calc
    ∑ i : Fin N, Real.exp (lam i * τ) * (y.1 i) ^ 2
        ≤ ∑ i : Fin N, Real.exp (lam i * τ) * dMax :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsq_le i) (Real.exp_pos _).le
    _ = (∑ i : Fin N, Real.exp (lam i * τ)) * dMax := (Finset.sum_mul _ _ _).symm

private lemma convexOn_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fun τ ↦ ∑ i ∈ s, f i τ) :=
  ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
    simpa only [smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hx hy ha hb hab⟩

/-- **Main convexity theorem (global form on `ℝ`)**: if `D` is diagonal with positive diagonal
entries and `A` is diagonally symmetrizable, then `τ ↦ r(D exp (τ A))` is convex on `ℝ`. -/
theorem convexOn_univ_matSpectralRadius_mul_exp {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) (hA : IsDiagonallySymmetrizable A) :
    ConvexOn ℝ univ (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [matSpectralRadius_fin_zero] using convexOn_const (0 : ℝ) convex_univ
  · obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
    let Q : Matrix (Fin N) (Fin N) ℝ := hS.eigenvectorUnitary
    let E := {y : Fin N → ℝ // y ⬝ᵥ ((Qᵀ * D⁻¹ * Q) *ᵥ y) = 1}
    obtain ⟨hneE, _, _, _, _, _⟩ :=
      ellipsoid_nonempty_and_norm_bounds hN hDdiag hDpos hS.eigenvectorUnitary
    have _ : Nonempty E := hneE
    have heq : (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) =
        fun τ ↦ ⨆ y : E, ∑ i : Fin N, Real.exp (hS.eigenvalues i * τ) * (y.1 i) ^ 2 := by
      funext τ
      exact matSpectralRadius_mul_exp_eq_iSup_ellipsoid hN hDdiag hDpos (fun i ↦ (ht i).ne') hS τ
    rw [heq]
    refine convexOn_iSup (fun y ↦ convexOn_finset_sum fun i _ ↦ ?_) fun τ _ ↦
      ellipsoid_exp_sum_bddAbove hN hDdiag hDpos hS.eigenvectorUnitary hS.eigenvalues τ
    let L : ℝ →ᵃ[ℝ] ℝ :=
      { toFun := fun τ ↦ hS.eigenvalues i * τ
        linear := hS.eigenvalues i • LinearMap.id
        map_vadd' := fun p v ↦ by simp [smul_eq_mul]; ring }
    simpa [L, mul_comm] using (convexOn_exp.comp_affineMap L).smul (sq_nonneg (y.1 i))

/-- **Main convexity theorem (part 1)**: if `D` is diagonal with positive diagonal entries and `A`
is diagonally symmetrizable, then `τ ↦ r(D exp (τ A))` is convex on `[0, +∞)`. -/
theorem convexOn_matSpectralRadius_mul_exp {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) (hA : IsDiagonallySymmetrizable A) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) :=
  (convexOn_univ_matSpectralRadius_mul_exp hDdiag hDpos hA).subset (subset_univ _) (convex_Ici 0)

/-- Automatic continuity of `τ ↦ r(D exp (τ A))` on `ℝ` when `D` is positive diagonal and `A`
is diagonally symmetrizable. -/
theorem continuous_matSpectralRadius_mul_exp {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) (hA : IsDiagonallySymmetrizable A) :
    Continuous (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) :=
  continuousOn_univ.mp
    ((convexOn_univ_matSpectralRadius_mul_exp hDdiag hDpos hA).continuousOn isOpen_univ)

/-- **Main convexity theorem (part 2 — strong convexity)**: for `0 < N`, positive diagonal `D`,
and non-singular diagonally symmetrizable `A`, for every `p : ℝ` there exists `m > 0` such that
`τ ↦ r(D exp (τ A))` is `m`-strongly convex on `[0, p]`. -/
theorem strongConvexOn_matSpectralRadius_mul_exp {N : ℕ} (hN : 0 < N)
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i)
    (hA : IsDiagonallySymmetrizable A) (hunitA : IsUnit A) :
    ∀ p : ℝ, ∃ m > 0, StrongConvexOn (Icc (0 : ℝ) p) m
      (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) := by
  intro p
  obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
  let Q : Matrix (Fin N) (Fin N) ℝ := hS.eigenvectorUnitary
  let E := {y : Fin N → ℝ // y ⬝ᵥ ((Qᵀ * D⁻¹ * Q) *ᵥ y) = 1}
  obtain ⟨hneE, dMin, _, hdMin, _, hbounds⟩ :=
    ellipsoid_nonempty_and_norm_bounds hN hDdiag hDpos hS.eigenvectorUnitary
  have _ : Nonempty E := hneE
  have hlam_ne : ∀ i : Fin N, hS.eigenvalues i ≠ 0 := fun i ↦
    IsDiagonallySymmetrizable.eigenvalues_ne_zero_of_isUnit hunitA (fun k ↦ (ht k).ne') hS i
  let bSq : Fin N → ℝ := fun i ↦
    if hS.eigenvalues i < 0 then (hS.eigenvalues i) ^ 2 * Real.exp (hS.eigenvalues i * p)
    else (hS.eigenvalues i) ^ 2
  have hbSq_pos : ∀ i : Fin N, 0 < bSq i := fun i ↦ by
    dsimp only [bSq]; split_ifs
    · exact mul_pos (sq_pos_of_ne_zero (hlam_ne i)) (Real.exp_pos _)
    · exact sq_pos_of_ne_zero (hlam_ne i)
  let hneFin : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let bMin : ℝ := Finset.univ.inf' hneFin bSq
  have hbMin_pos : 0 < bMin := (Finset.lt_inf'_iff hneFin).mpr fun i _ ↦ hbSq_pos i
  let m : ℝ := bMin * dMin
  refine ⟨m, mul_pos hbMin_pos hdMin, ?_⟩
  have heq : (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) =
      fun τ ↦ ⨆ y : E, ∑ i : Fin N, Real.exp (hS.eigenvalues i * τ) * (y.1 i) ^ 2 := by
    funext τ
    exact matSpectralRadius_mul_exp_eq_iSup_ellipsoid hN hDdiag hDpos (fun i ↦ (ht i).ne') hS τ
  rw [heq]
  refine strongConvexOn_iSup (fun y ↦ ?_) fun τ _ ↦
    ellipsoid_exp_sum_bddAbove hN hDdiag hDpos hS.eigenvectorUnitary hS.eigenvalues τ
  let f : ℝ → ℝ := fun τ ↦ ∑ i : Fin N, Real.exp (hS.eigenvalues i * τ) * (y.1 i) ^ 2
  let g : ℝ → ℝ := fun τ ↦
    ∑ i : Fin N, hS.eigenvalues i * Real.exp (hS.eigenvalues i * τ) * (y.1 i) ^ 2
  let g' : ℝ → ℝ := fun τ ↦
    ∑ i : Fin N, (hS.eigenvalues i) ^ 2 * Real.exp (hS.eigenvalues i * τ) * (y.1 i) ^ 2
  have hexp_d : ∀ i : Fin N, ∀ τ : ℝ, HasDerivAt (fun t ↦ Real.exp (hS.eigenvalues i * t))
      (Real.exp (hS.eigenvalues i * τ) * hS.eigenvalues i) τ := fun i τ ↦
    (Real.hasDerivAt_exp _).comp τ (by simpa using (hasDerivAt_id τ).const_mul (hS.eigenvalues i))
  have hg : ∀ τ ∈ Icc (0 : ℝ) p, HasDerivAt f (g τ) τ := fun τ _ ↦
    HasDerivAt.fun_sum fun i _ ↦ ((hexp_d i τ).mul_const ((y.1 i) ^ 2)).congr_deriv (by ring)
  have hg' : ∀ τ ∈ Icc (0 : ℝ) p, HasDerivAt g (g' τ) τ := fun τ _ ↦
    HasDerivAt.fun_sum fun i _ ↦
      (((hexp_d i τ).const_mul (hS.eigenvalues i)).mul_const ((y.1 i) ^ 2)).congr_deriv (by ring)
  refine strongConvexOn_of_deriv2_ge (convex_Icc 0 p) hg hg' (fun τ hτ ↦ ?_)
  have hterm : ∀ i : Fin N, bSq i * (y.1 i) ^ 2 ≤
      (hS.eigenvalues i) ^ 2 * Real.exp (hS.eigenvalues i * τ) * (y.1 i) ^ 2 := fun i ↦ by
    dsimp only [bSq]; split_ifs with hlt
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hτ.2 hlt.le))
        (sq_nonneg (hS.eigenvalues i))) (sq_nonneg (y.1 i))
    · exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (mul_nonneg (not_lt.mp hlt) hτ.1)))
        (sq_nonneg (y.1 i))
  calc
    m ≤ bMin * (y.1 ⬝ᵥ y.1) := mul_le_mul_of_nonneg_left (hbounds y).1 hbMin_pos.le
    _ = ∑ i : Fin N, bMin * (y.1 i) ^ 2 := by
          rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin N, bSq i * (y.1 i) ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le bSq (Finset.mem_univ i)) (sq_nonneg (y.1 i))
    _ ≤ g' τ := Finset.sum_le_sum fun i _ ↦ hterm i

/-- For `0 < N`, positive diagonal `D`, and non-singular diagonally symmetrizable `A`,
`τ ↦ r(D exp (τ A))` is strictly convex on `[0, +∞)`. -/
theorem strictConvexOn_matSpectralRadius_mul_exp {N : ℕ} (hN : 0 < N)
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i)
    (hA : IsDiagonallySymmetrizable A) (hunitA : IsUnit A) :
    StrictConvexOn ℝ (Ici (0 : ℝ))
      (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let p : ℝ := max x y + 1
  obtain ⟨m, hm, hsc⟩ :=
    strongConvexOn_matSpectralRadius_mul_exp hN hDdiag hDpos hA hunitA p
  exact (hsc.strictConvexOn hm).2 ⟨hx, (le_max_left x y).trans (by linarith)⟩
    ⟨hy, (le_max_right x y).trans (by linarith)⟩ hxy ha hb hab

/-- Scalar-`D` special case: for `0 < N`, `0 < c`, and diagonally symmetrizable `A`,
`r((c • 1) * exp (τ A)) = c * exp (τ * largestEigenvalue A)` for all `τ ≥ 0`. -/
theorem matSpectralRadius_smul_one_mul_exp {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDiagonallySymmetrizable A)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    matSpectralRadius ((c • (1 : Matrix (Fin N) (Fin N) ℝ)) * NormedSpace.exp (τ • A)) =
      c * Real.exp (τ * largestEigenvalue A) := by
  obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
  let S : Matrix (Fin N) (Fin N) ℝ := (diagonal t)⁻¹ * A * diagonal t
  let Q : Matrix (Fin N) (Fin N) ℝ := hS.eigenvectorUnitary
  have hQunit : IsUnit Q := unitary_isUnit hS.eigenvectorUnitary
  have hQinv : Q⁻¹ = Qᵀ := unitary_inv_eq_transpose hS.eigenvectorUnitary
  have hTunit : IsUnit (diagonal t) := isUnit_diagonal_of_ne_zero fun i ↦ (ht i).ne'
  have hconj_exp : NormedSpace.exp (τ • S) = (diagonal t)⁻¹ * NormedSpace.exp (τ • A) *
      diagonal t := by
    rw [show τ • S = (diagonal t)⁻¹ * (τ • A) * diagonal t by simp [S],
      Matrix.exp_conj' (diagonal t) (τ • A) hTunit]
  have hsim1 : (diagonal t)⁻¹ * ((c • (1 : Matrix (Fin N) (Fin N) ℝ)) *
      NormedSpace.exp (τ • A)) * diagonal t = c • NormedSpace.exp (τ • S) := by
    simp [hconj_exp]
  rw [← matSpectralRadius_conj_of_isUnit hTunit
      ((c • (1 : Matrix (Fin N) (Fin N) ℝ)) * NormedSpace.exp (τ • A)), hsim1]
  have hdiag_conj : Q⁻¹ * (c • NormedSpace.exp (τ • S)) * Q =
      diagonal (fun i ↦ c * Real.exp (hS.eigenvalues i * τ)) := by
    rw [exp_smul_isHermitian_eq hS τ, hQinv]
    calc
      Qᵀ * (c • (Q * diagonal (fun i ↦ Real.exp (hS.eigenvalues i * τ)) * Qᵀ)) * Q
          = c • ((Qᵀ * Q) * diagonal (fun i ↦ Real.exp (hS.eigenvalues i * τ)) * (Qᵀ * Q)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = c • diagonal (fun i ↦ Real.exp (hS.eigenvalues i * τ)) := by
            rw [unitary_transpose_mul hS.eigenvectorUnitary, Matrix.one_mul, Matrix.mul_one]
      _ = diagonal (fun i ↦ c * Real.exp (hS.eigenvalues i * τ)) := by
            rw [← Matrix.diagonal_smul]; rfl
  rw [← matSpectralRadius_conj_of_isUnit hQunit (c • NormedSpace.exp (τ • S)), hdiag_conj]
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [matSpectralRadius_diagonal_nonneg hN fun i ↦ mul_nonneg hc.le (Real.exp_pos _).le]
  have hmax := hA.largestEigenvalue_mem_spectrum_real hN
  rw [IsDiagonallySymmetrizable.spectrum_real_eq_range_eigenvalues (fun i ↦ (ht i).ne') hS] at hmax
  obtain ⟨i₀, hi₀⟩ := hmax
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    have hle : hS.eigenvalues i ≤ largestEigenvalue A :=
      hA.le_largestEigenvalue_of_mem_spectrum_real (by
        rw [IsDiagonallySymmetrizable.spectrum_real_eq_range_eigenvalues (fun k ↦ (ht k).ne') hS]
        exact ⟨i, rfl⟩)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hle hτ)) hc.le
  · calc
      c * Real.exp (τ * largestEigenvalue A)
          = c * Real.exp (hS.eigenvalues i₀ * τ) := by rw [hi₀, mul_comm τ]
      _ ≤ Finset.univ.sup' hne (fun i ↦ c * Real.exp (hS.eigenvalues i * τ)) :=
          Finset.le_sup' (fun i ↦ c * Real.exp (hS.eigenvalues i * τ)) (Finset.mem_univ i₀)

/-- Constant-diagonal special case: if `D` is diagonal with all diagonal entries equal to a
positive constant `D ⟨0, hN⟩ ⟨0, hN⟩`, then `r(D exp (τ A)) = D 0 0 * exp (τ * λ_max(A))`
for all `τ ≥ 0`. -/
theorem matSpectralRadius_const_diag_mul_exp {N : ℕ} (hN : 0 < N)
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i)
    (hDeq : ∀ i j : Fin N, D i i = D j j) (hA : IsDiagonallySymmetrizable A)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    matSpectralRadius (D * NormedSpace.exp (τ • A)) =
      D ⟨0, hN⟩ ⟨0, hN⟩ * Real.exp (τ * largestEigenvalue A) := by
  have hD_smul : D = D ⟨0, hN⟩ ⟨0, hN⟩ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simpa using hDeq i ⟨0, hN⟩
    · simp [hDdiag hij, hij]
  rw [hD_smul]
  simpa using matSpectralRadius_smul_one_mul_exp hN (hDpos ⟨0, hN⟩) hA hτ

/-- If `0 < N`, `A` is diagonally symmetrizable, and `A` is invertible (`IsUnit A`), then
`largestEigenvalue A ≠ 0`. -/
theorem IsDiagonallySymmetrizable.largestEigenvalue_ne_zero_of_isUnit {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDiagonallySymmetrizable A) (hunitA : IsUnit A) :
    largestEigenvalue A ≠ 0 := by
  obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
  have hmax := hA.largestEigenvalue_mem_spectrum_real hN
  rw [IsDiagonallySymmetrizable.spectrum_real_eq_range_eigenvalues (fun i ↦ (ht i).ne') hS] at hmax
  obtain ⟨i₀, hi₀⟩ := hmax
  rw [← hi₀]
  exact IsDiagonallySymmetrizable.eigenvalues_ne_zero_of_isUnit hunitA (fun i ↦ (ht i).ne') hS i₀

/-- In the scalar-`D` case (`0 < N`, `0 < c`), `τ ↦ r((c • 1) exp (τ A))` is strictly increasing
on `[0, +∞)` if `largestEigenvalue A > 0`, and strictly decreasing on `[0, +∞)` if
`largestEigenvalue A < 0`. -/
theorem strictMonoOn_or_strictAntiOn_smul_one_mul_exp {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDiagonallySymmetrizable A) :
    (0 < largestEigenvalue A →
      StrictMonoOn (fun τ : ℝ ↦
        matSpectralRadius ((c • (1 : Matrix (Fin N) (Fin N) ℝ)) * NormedSpace.exp (τ • A)))
        (Ici (0 : ℝ))) ∧
    (largestEigenvalue A < 0 →
      StrictAntiOn (fun τ : ℝ ↦
        matSpectralRadius ((c • (1 : Matrix (Fin N) (Fin N) ℝ)) * NormedSpace.exp (τ • A)))
        (Ici (0 : ℝ))) := by
  constructor
  · intro hpos τ₁ hτ₁ τ₂ hτ₂ hlt
    dsimp only
    rw [matSpectralRadius_smul_one_mul_exp hN hc hA hτ₁,
      matSpectralRadius_smul_one_mul_exp hN hc hA hτ₂]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hpos)) hc
  · intro hneg τ₁ hτ₁ τ₂ hτ₂ hlt
    dsimp only
    rw [matSpectralRadius_smul_one_mul_exp hN hc hA hτ₁,
      matSpectralRadius_smul_one_mul_exp hN hc hA hτ₂]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right hlt hneg)) hc

/-- If additionally `A` is invertible (`IsUnit A`), then `τ ↦ r((c • 1) exp (τ A))` is either
strictly increasing or strictly decreasing on `[0, +∞)`. -/
theorem strictMonoOn_or_strictAntiOn_smul_one_mul_exp_of_isUnit {N : ℕ} (hN : 0 < N) {c : ℝ}
    (hc : 0 < c) {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDiagonallySymmetrizable A)
    (hunitA : IsUnit A) :
    StrictMonoOn (fun τ : ℝ ↦
      matSpectralRadius ((c • (1 : Matrix (Fin N) (Fin N) ℝ)) * NormedSpace.exp (τ • A)))
      (Ici (0 : ℝ)) ∨
    StrictAntiOn (fun τ : ℝ ↦
      matSpectralRadius ((c • (1 : Matrix (Fin N) (Fin N) ℝ)) * NormedSpace.exp (τ • A)))
      (Ici (0 : ℝ)) := by
  have hmono := strictMonoOn_or_strictAntiOn_smul_one_mul_exp hN hc hA
  rcases ne_iff_lt_or_gt.mp (hA.largestEigenvalue_ne_zero_of_isUnit hN hunitA) with hneg | hpos
  · exact Or.inr (hmono.2 hneg)
  · exact Or.inl (hmono.1 hpos)

end MainTheorem

/-! ### 2. Positivity and Boundary Behavior Near Infinity -/

section NearInfinity

/-- For `0 < N`, positive diagonal `D`, and diagonally symmetrizable `A`, `r(D exp (τ A)) > 0`
for all `τ : ℝ`. -/
theorem matSpectralRadius_mul_exp_pos {N : ℕ} (hN : 0 < N) {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) (hA : IsDiagonallySymmetrizable A) (τ : ℝ) :
    0 < matSpectralRadius (D * NormedSpace.exp (τ • A)) := by
  obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
  rw [matSpectralRadius_mul_exp_eq_iSup_ellipsoid hN hDdiag hDpos (fun i ↦ (ht i).ne') hS τ]
  obtain ⟨⟨y₀⟩, dMin, _, hdMin, _, hbounds⟩ :=
    ellipsoid_nonempty_and_norm_bounds hN hDdiag hDpos hS.eigenvectorUnitary
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let eMin : ℝ := Finset.univ.inf' hne fun i ↦ Real.exp (hS.eigenvalues i * τ)
  have heMin_pos : 0 < eMin := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ Real.exp_pos _
  have hlow : 0 < ∑ i : Fin N, Real.exp (hS.eigenvalues i * τ) * (y₀.1 i) ^ 2 := by
    calc
      0 < eMin * dMin := mul_pos heMin_pos hdMin
      _ ≤ eMin * (y₀.1 ⬝ᵥ y₀.1) := mul_le_mul_of_nonneg_left (hbounds y₀).1 heMin_pos.le
      _ = ∑ i : Fin N, eMin * (y₀.1 i) ^ 2 := by
            rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin N, Real.exp (hS.eigenvalues i * τ) * (y₀.1 i) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (Finset.inf'_le (fun j ↦ Real.exp (hS.eigenvalues j * τ)) (Finset.mem_univ i))
              (sq_nonneg (y₀.1 i))
  exact hlow.trans_le (le_ciSup
    (ellipsoid_exp_sum_bddAbove hN hDdiag hDpos hS.eigenvectorUnitary hS.eigenvalues τ) y₀)

/-- If `0 < N`, `D` is positive diagonal, `A` is diagonally symmetrizable, and
`largestEigenvalue A > 0`, then `r(D exp (τ A)) → +∞` as `τ → +∞`. -/
theorem tendsto_matSpectralRadius_mul_exp_atTop {N : ℕ} (hN : 0 < N)
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i)
    (hA : IsDiagonallySymmetrizable A) (hpos : 0 < largestEigenvalue A) :
    Tendsto (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) atTop atTop := by
  obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
  let Q : Matrix (Fin N) (Fin N) ℝ := hS.eigenvectorUnitary
  have hmax := hA.largestEigenvalue_mem_spectrum_real hN
  rw [IsDiagonallySymmetrizable.spectrum_real_eq_range_eigenvalues (fun i ↦ (ht i).ne') hS] at hmax
  obtain ⟨i₀, hi₀⟩ := hmax
  let dHalf := diagonal (fun i ↦ Real.sqrt (D i i))
  have hsqrt_ne : ∀ i, Real.sqrt (D i i) ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hDpos i)).ne'
  let eᵢ : Fin N → ℝ := Pi.single i₀ 1
  let w : Fin N → ℝ := dHalf⁻¹ *ᵥ (Q *ᵥ eᵢ)
  have hQdet : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (unitary_isUnit hS.eigenvectorUnitary)
  have hdHalf_det : IsUnit dHalf.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_ne_zero hsqrt_ne)
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have h1 : Q *ᵥ eᵢ = 0 := by
      have := congrArg (dHalf *ᵥ ·) hw0
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdHalf_det,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have h2 : eᵢ = 0 := by
      have := congrArg (Q⁻¹ *ᵥ ·) h1
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQdet,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    simpa [eᵢ] using congrFun h2 i₀
  let c₀ : ℝ := eᵢ ⬝ᵥ ((Qᵀ * D⁻¹ * Q) *ᵥ eᵢ)
  have hc₀_pos : 0 < c₀ := by
    rw [show c₀ = w ⬝ᵥ w from (ellipsoid_norm_id hDdiag hDpos Q eᵢ).symm, dotProduct]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_ne
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (w i))
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  let α : ℝ := (Real.sqrt c₀)⁻¹
  let y₀ : Fin N → ℝ := α • eᵢ
  have hy₀_mem : y₀ ⬝ᵥ ((Qᵀ * D⁻¹ * Q) *ᵥ y₀) = 1 := by
    dsimp only [y₀]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    change α * (α * c₀) = 1
    rw [← mul_assoc, ← sq, show α ^ 2 = c₀⁻¹ from by simp [α, inv_pow, Real.sq_sqrt hc₀_pos.le],
      inv_mul_cancel₀ hc₀_pos.ne']
  let yE : {y : Fin N → ℝ // y ⬝ᵥ ((Qᵀ * D⁻¹ * Q) *ᵥ y) = 1} := ⟨y₀, hy₀_mem⟩
  have hlower : ∀ τ : ℝ, α ^ 2 * Real.exp (largestEigenvalue A * τ) ≤
      matSpectralRadius (D * NormedSpace.exp (τ • A)) := fun τ ↦ by
    rw [matSpectralRadius_mul_exp_eq_iSup_ellipsoid hN hDdiag hDpos (fun i ↦ (ht i).ne') hS τ]
    have hterm : ∑ i : Fin N, Real.exp (hS.eigenvalues i * τ) * (yE.1 i) ^ 2 =
        α ^ 2 * Real.exp (largestEigenvalue A * τ) := by
      rw [Finset.sum_eq_single i₀]
      · simp [yE, y₀, eᵢ, hi₀, mul_comm]
      · intro i _ hi; simp [yE, y₀, eᵢ, Pi.single_eq_of_ne hi]
      · exact fun hi ↦ absurd (Finset.mem_univ i₀) hi
    exact hterm ▸ le_ciSup
      (ellipsoid_exp_sum_bddAbove hN hDdiag hDpos hS.eigenvectorUnitary hS.eigenvalues τ) yE
  have hα_pos : 0 < α ^ 2 := sq_pos_of_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hc₀_pos).ne')
  exact tendsto_atTop_mono hlower
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpos)).const_mul_atTop hα_pos)

/-- If `0 < N`, `D` is positive diagonal, `A` is diagonally symmetrizable, and
`largestEigenvalue A < 0`, then `r(D exp (τ A)) → 0` as `τ → +∞`. -/
theorem tendsto_matSpectralRadius_mul_exp_zero {N : ℕ} (hN : 0 < N)
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i)
    (hA : IsDiagonallySymmetrizable A) (hneg : largestEigenvalue A < 0) :
    Tendsto (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) atTop (𝓝 0) := by
  obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
  obtain ⟨_, _, dMax, _, _, hbounds⟩ :=
    ellipsoid_nonempty_and_norm_bounds hN hDdiag hDpos hS.eigenvectorUnitary
  have hupper : ∀ᶠ τ : ℝ in atTop,
      matSpectralRadius (D * NormedSpace.exp (τ • A)) ≤
        dMax * Real.exp (largestEigenvalue A * τ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    rw [matSpectralRadius_mul_exp_eq_iSup_ellipsoid hN hDdiag hDpos (fun i ↦ (ht i).ne') hS τ]
    refine ciSup_le fun y ↦ ?_
    calc
      ∑ i : Fin N, Real.exp (hS.eigenvalues i * τ) * (y.1 i) ^ 2
          ≤ ∑ i : Fin N, Real.exp (largestEigenvalue A * τ) * (y.1 i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : hS.eigenvalues i ≤ largestEigenvalue A :=
              hA.le_largestEigenvalue_of_mem_spectrum_real (by
                rw [IsDiagonallySymmetrizable.spectrum_real_eq_range_eigenvalues
                  (fun k ↦ (ht k).ne') hS]
                exact ⟨i, rfl⟩)
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hτ)) (sq_nonneg _)
      _ = Real.exp (largestEigenvalue A * τ) * (y.1 ⬝ᵥ y.1) := by
            rw [← Finset.mul_sum, dotProduct]; congr 1
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ dMax * Real.exp (largestEigenvalue A * τ) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hbounds y).2 (Real.exp_pos _).le
  have htend_rhs : Tendsto (fun τ : ℝ ↦ dMax * Real.exp (largestEigenvalue A * τ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun τ ↦ matSpectralRadius_nonneg _) hupper

end NearInfinity

/-! ### 3. Section 3 Non-Convexity Rotation Counterexample and Errata Witnesses -/

section RotationCounterexample

/-- The `2 × 2` skew-symmetric rotation generator `!![0, -1; 1, 0]` is not diagonally
symmetrizable. -/
theorem not_isDiagonallySymmetrizable_rot :
    ¬ IsDiagonallySymmetrizable (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have hsign := h.isSignSymmetric_and_cycle.1 0 1 (by decide)
  norm_num [Real.sign_of_pos, Real.sign_of_neg] at hsign

/-- The real spectrum of `!![(0 : ℝ), -1; 1, 0]` is empty. -/
theorem spectrum_real_rot_eq_empty :
    spectrum ℝ (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = ∅ := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two]
  have htr : (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
    simp [Matrix.trace]
  have hdet : (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    norm_num [Matrix.det_fin_two]
  rw [htr, hdet]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Set.mem_empty_iff_false, iff_false]
  nlinarith [sq_nonneg μ]

section OperatorNormRot

open scoped Matrix.Norms.Operator

private lemma exp_smul_rot_aux (τ : ℝ) :
    NormedSpace.exp (τ • (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)) =
      !![Real.cos τ, -Real.sin τ; Real.sin τ, Real.cos τ] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ (Real.cos t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sin t) • A
  have hR_eq : ∀ t : ℝ, R t = !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, A]
  have hA_sq : A * A = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (A * R t) t := fun t ↦ by
    have h1 := (Real.hasDerivAt_cos t).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have h2 := (Real.hasDerivAt_sin t).smul_const A
    refine (h1.add h2).congr_deriv ?_
    dsimp only [R]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hA_sq,
      smul_neg, neg_smul, add_comm]
  have hexp_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)))
        ((-NormedSpace.exp (t • (-A))) * A) t := fun t ↦ by
    let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
    have hcomm : Commute (-A) (NormedSpace.exp (t • (-A))) :=
      ((Commute.refl (-A)).smul_right t).exp_right
    refine (hasDerivAt_exp_smul_const' (-A) t).congr_deriv ?_
    calc (-A) * NormedSpace.exp (t • (-A))
        = NormedSpace.exp (t • (-A)) * (-A) := hcomm.eq
      _ = (-NormedSpace.exp (t • (-A))) * A := by simp
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ NormedSpace.exp (t • (-A)) * R t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦
    ((hexp_deriv t).mul (hR_deriv t)).congr_deriv (by
      simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])
  have hconst := is_const_of_deriv_eq_zero
    (fun t ↦ (hF_deriv t).differentiableAt) (fun t ↦ (hF_deriv t).deriv) τ 0
  have hF0 : F 0 = 1 := by simp [F, R]
  rw [hF0] at hconst
  have hexp_inv : NormedSpace.exp (τ • A) * NormedSpace.exp (τ • (-A)) = 1 := by
    have h1 := exp_add_smul_matrix A τ (-τ)
    rw [add_neg_cancel, zero_smul, NormedSpace.exp_zero, neg_smul, ← smul_neg] at h1
    exact h1.symm
  have hres : R τ = NormedSpace.exp (τ • A) := by
    calc
      R τ = 1 * R τ := (Matrix.one_mul _).symm
      _ = (NormedSpace.exp (τ • A) * NormedSpace.exp (τ • (-A))) * R τ := by rw [hexp_inv]
      _ = NormedSpace.exp (τ • A) * F τ := by simp only [F, Matrix.mul_assoc]
      _ = NormedSpace.exp (τ • A) := by rw [hconst, Matrix.mul_one]
  rw [← hres, hR_eq]

end OperatorNormRot

/-- Closed-form matrix exponential of the `2 × 2` rotation generator `!![0, -1; 1, 0]`. -/
theorem exp_smul_rot (τ : ℝ) :
    NormedSpace.exp (τ • (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)) =
      !![Real.cos τ, -Real.sin τ; Real.sin τ, Real.cos τ] :=
  exp_smul_rot_aux τ

/-- Closed-form product `D(d) * exp (τ A)` for `D(d) = !![1, 0; 0, d]` and
`A = !![0, -1; 1, 0]`. -/
theorem diag_mul_exp_smul_rot (d τ : ℝ) :
    !![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0]) =
      !![Real.cos τ, -Real.sin τ; d * Real.sin τ, d * Real.cos τ] := by
  rw [exp_smul_rot]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Exact characteristic polynomial of `D(d) * exp (τ A)`. -/
theorem charpoly_diag_mul_exp_smul_rot (d τ : ℝ) :
    (!![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0])).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((1 + d) * Real.cos τ) * Polynomial.X + Polynomial.C d := by
  rw [diag_mul_exp_smul_rot, Matrix.charpoly_fin_two]
  have htr : (!![Real.cos τ, -Real.sin τ; d * Real.sin τ, d * Real.cos τ] :
      Matrix (Fin 2) (Fin 2) ℝ).trace = (1 + d) * Real.cos τ := by
    simp only [Matrix.trace, Fin.sum_univ_two]
    change Real.cos τ + d * Real.cos τ = (1 + d) * Real.cos τ; ring
  have hdet : (!![Real.cos τ, -Real.sin τ; d * Real.sin τ, d * Real.cos τ] :
      Matrix (Fin 2) (Fin 2) ℝ).det = d := by
    rw [Matrix.det_fin_two]
    calc Real.cos τ * (d * Real.cos τ) - (-Real.sin τ) * (d * Real.sin τ)
        = d * (Real.cos τ ^ 2 + Real.sin τ ^ 2) := by ring
      _ = d := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [htr, hdet]

private lemma mem_spectrum_rot_iff {d : ℝ} (hd : d + 1 ≠ 0) (τ : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ
        ((!![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0])).map
          Complex.ofReal) ↔
      (μ - ((1 + d) / 2 * Real.cos τ : ℂ)) ^ 2 =
        (((1 + d) / 2 : ℂ)) ^ 2 * (((Real.cos τ) ^ 2 - 4 * d / (d + 1) ^ 2 : ℝ) : ℂ) := by
  change μ ∈ spectrum ℂ ((!![(1 : ℝ), 0; 0, d] *
      NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0])).map (Complex.ofRealHom : ℝ →+* ℂ)) ↔ _
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
    charpoly_diag_mul_exp_smul_rot, Polynomial.IsRoot.def, Polynomial.eval_map]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, Complex.ofRealHom_eq_coe,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hcd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast hd
  have halg : (μ - (1 + (d : ℂ)) / 2 * (Real.cos τ : ℂ)) ^ 2 -
      ((1 + (d : ℂ)) / 2) ^ 2 * ((Real.cos τ : ℂ) ^ 2 - 4 * (d : ℂ) / ((d : ℂ) + 1) ^ 2) =
      μ ^ 2 - (1 + (d : ℂ)) * (Real.cos τ : ℂ) * μ + (d : ℂ) := by
    field_simp [hcd1]; ring
  conv_rhs => rw [← sub_eq_zero, halg]

/-- Repaired complex eigenvalue characterization in the real-root branch
`4d / (d + 1)^2 ≤ cos^2 τ`. -/
theorem spectrum_complex_diag_mul_exp_smul_rot_real_branch {d τ : ℝ} (hd : 0 < d)
    (hbr : 4 * d / (d + 1) ^ 2 ≤ (Real.cos τ) ^ 2) :
    spectrum ℂ
      ((!![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0])).map
        Complex.ofReal) =
      {(((1 + d) / 2 * (Real.cos τ + Real.sqrt ((Real.cos τ) ^ 2 - 4 * d / (d + 1) ^ 2)) : ℝ) :
        ℂ),
       (((1 + d) / 2 * (Real.cos τ - Real.sqrt ((Real.cos τ) ^ 2 - 4 * d / (d + 1) ^ 2)) : ℝ) :
        ℂ)} := by
  let Δ : ℝ := (Real.cos τ) ^ 2 - 4 * d / (d + 1) ^ 2
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hbr
  ext μ
  rw [mem_spectrum_rot_iff (by linarith)]
  have hsq : (((1 + d) / 2 : ℂ)) ^ 2 * (Δ : ℂ) =
      (((1 + d) / 2 * Real.sqrt Δ : ℝ) : ℂ) ^ 2 := by
    norm_cast; rw [mul_pow, Real.sq_sqrt hΔ]
  rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;>
  · push_cast at h ⊢; linear_combination h

/-- Repaired complex eigenvalue characterization in the complex-conjugate branch
`cos^2 τ < 4d / (d + 1)^2`. -/
theorem spectrum_complex_diag_mul_exp_smul_rot_imag_branch {d τ : ℝ} (hd : 0 < d)
    (hbr : (Real.cos τ) ^ 2 < 4 * d / (d + 1) ^ 2) :
    spectrum ℂ
      ((!![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0])).map
        Complex.ofReal) =
      {((1 + d) / 2 : ℂ) * ((Real.cos τ : ℂ) +
        Complex.I * (Real.sqrt (4 * d / (d + 1) ^ 2 - (Real.cos τ) ^ 2) : ℂ)),
       ((1 + d) / 2 : ℂ) * ((Real.cos τ : ℂ) -
        Complex.I * (Real.sqrt (4 * d / (d + 1) ^ 2 - (Real.cos τ) ^ 2) : ℂ))} := by
  let Δneg : ℝ := 4 * d / (d + 1) ^ 2 - (Real.cos τ) ^ 2
  have hΔneg : 0 ≤ Δneg := (sub_pos.mpr hbr).le
  ext μ
  rw [mem_spectrum_rot_iff (by linarith)]
  have hsq : (((1 + d) / 2 : ℂ)) ^ 2 * (((Real.cos τ) ^ 2 - 4 * d / (d + 1) ^ 2 : ℝ) : ℂ) =
      (((1 + d) / 2 : ℂ) * (Complex.I * (Real.sqrt Δneg : ℂ))) ^ 2 := by
    rw [show ((Real.cos τ) ^ 2 - 4 * d / (d + 1) ^ 2 : ℝ) = -Δneg by dsimp [Δneg]; ring]
    push_cast; rw [mul_pow, mul_pow, Complex.I_sq]
    have hrt : (Real.sqrt Δneg : ℂ) ^ 2 = (Δneg : ℂ) := by norm_cast; exact Real.sq_sqrt hΔneg
    rw [hrt]; ring
  rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;>
  · push_cast at h ⊢; linear_combination h

/-- Repaired spectral radius in the real-root branch `4d / (d + 1)^2 ≤ cos^2 τ`. -/
theorem matSpectralRadius_diag_mul_exp_smul_rot_of_le {d τ : ℝ} (hd : 0 < d)
    (hbr : 4 * d / (d + 1) ^ 2 ≤ (Real.cos τ) ^ 2) :
    matSpectralRadius (!![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0])) =
      (1 + d) / 2 * (|Real.cos τ| + Real.sqrt ((Real.cos τ) ^ 2 - 4 * d / (d + 1) ^ 2)) := by
  rw [matSpectralRadius_eq_sSup (by omega : 0 < 2),
    spectrum_complex_diag_mul_exp_smul_rot_real_branch hd hbr]
  let c : ℝ := Real.cos τ
  let s : ℝ := Real.sqrt ((Real.cos τ) ^ 2 - 4 * d / (d + 1) ^ 2)
  let r₁ : ℝ := (1 + d) / 2 * (c + s)
  let r₂ : ℝ := (1 + d) / 2 * (c - s)
  have him : (fun z : ℂ ↦ ‖z‖) '' {(r₁ : ℂ), (r₂ : ℂ)} = {|r₁|, |r₂|} := by
    ext x; simp [Complex.norm_real, Real.norm_eq_abs]
  rw [him]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hd1 : 0 < (1 + d) / 2 := by linarith
  have hmax : max |r₁| |r₂| = (1 + d) / 2 * (|c| + s) := by
    rw [show |r₁| = (1 + d) / 2 * |c + s| from by rw [abs_mul, abs_of_pos hd1],
      show |r₂| = (1 + d) / 2 * |c - s| from by rw [abs_mul, abs_of_pos hd1],
      ← mul_max_of_nonneg _ _ hd1.le]
    congr 1
    apply le_antisymm
    · exact max_le ((abs_add_le c s).trans_eq (by rw [abs_of_nonneg hs0]))
        ((abs_sub c s).trans_eq (by rw [abs_of_nonneg hs0]))
    · rcases le_total 0 c with hc0 | hc0
      · exact (le_max_left |c + s| |c - s|).trans_eq'
          (by rw [abs_of_nonneg hc0, abs_of_nonneg (add_nonneg hc0 hs0)])
      · exact (le_max_right |c + s| |c - s|).trans_eq'
          (by rw [abs_of_nonpos hc0, abs_of_nonpos (show c - s ≤ 0 by linarith)]; ring)
  rw [← hmax]
  refine le_antisymm (csSup_le ⟨|r₁|, by simp⟩ ?_)
    (max_le (le_csSup ⟨max |r₁| |r₂|, by rintro _ (rfl | rfl) <;> simp⟩ (by simp))
      (le_csSup ⟨max |r₁| |r₂|, by rintro _ (rfl | rfl) <;> simp⟩ (by simp)))
  rintro _ (rfl | rfl) <;> [exact le_max_left |r₁| |r₂|; exact le_max_right |r₁| |r₂|]

/-- Repaired spectral radius in the complex-conjugate branch `cos^2 τ < 4d / (d + 1)^2`:
`r(D(d) exp (τ A)) = √d`. -/
theorem matSpectralRadius_diag_mul_exp_smul_rot_of_lt {d τ : ℝ} (hd : 0 < d)
    (hbr : (Real.cos τ) ^ 2 < 4 * d / (d + 1) ^ 2) :
    matSpectralRadius (!![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0])) =
      Real.sqrt d := by
  rw [matSpectralRadius_eq_sSup (by omega : 0 < 2),
    spectrum_complex_diag_mul_exp_smul_rot_imag_branch hd hbr]
  let c : ℝ := Real.cos τ
  let s : ℝ := Real.sqrt (4 * d / (d + 1) ^ 2 - (Real.cos τ) ^ 2)
  let z₁ : ℂ := ((1 + d) / 2 : ℂ) * ((c : ℂ) + Complex.I * (s : ℂ))
  let z₂ : ℂ := ((1 + d) / 2 : ℂ) * ((c : ℂ) - Complex.I * (s : ℂ))
  have hs_sq : s ^ 2 = 4 * d / (d + 1) ^ 2 - c ^ 2 := Real.sq_sqrt (sub_pos.mpr hbr).le
  have hnorm_sq : ∀ w : ℂ, (w = z₁ ∨ w = z₂) → ‖w‖ ^ 2 = d := fun w hw ↦ by
    rw [Complex.sq_norm]
    have hd1 : d + 1 ≠ 0 := by linarith
    have hfactor : Complex.normSq (((1 + d) / 2 : ℂ)) = ((1 + d) / 2) ^ 2 := by
      have : (((1 + d) / 2 : ℝ) : ℂ) = ((1 + d) / 2 : ℂ) := by push_cast; rfl
      rw [← this, Complex.normSq_ofReal]; ring
    rcases hw with rfl | rfl
    · rw [Complex.normSq_mul, hfactor, Complex.normSq_apply]
      have hre : ((c : ℂ) + Complex.I * (s : ℂ)).re = c := by simp
      have him : ((c : ℂ) + Complex.I * (s : ℂ)).im = s := by simp
      rw [hre, him, show c * c + s * s = 4 * d / (d + 1) ^ 2 by nlinarith [hs_sq]]
      field_simp [hd1]; ring
    · rw [Complex.normSq_mul, hfactor, Complex.normSq_apply]
      have hre : ((c : ℂ) - Complex.I * (s : ℂ)).re = c := by simp
      have him : ((c : ℂ) - Complex.I * (s : ℂ)).im = -s := by simp
      rw [hre, him, show c * c + (-s) * (-s) = 4 * d / (d + 1) ^ 2 by nlinarith [hs_sq]]
      field_simp [hd1]; ring
  have hnorm_eq : ∀ w : ℂ, (w = z₁ ∨ w = z₂) → ‖w‖ = Real.sqrt d := fun w hw ↦ by
    rw [← Real.sqrt_sq (norm_nonneg w), hnorm_sq w hw]
  have him : (fun z : ℂ ↦ ‖z‖) '' {z₁, z₂} = {Real.sqrt d} := by
    ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact hnorm_eq w hw,
      by rintro rfl; exact ⟨z₁, Or.inl rfl, hnorm_eq z₁ (Or.inl rfl)⟩⟩
  rw [him, csSup_singleton]

/-- Counterexample witnessing the branch-1 (`4d/(d+1)^2 ≤ cos^2 τ`) discrepancy when replacing
`cos τ` by `1` in the `2 × 2` rotation model:
1. At `d = 1 / 9`, `τ₁ = arccos (4 / 5)`, the spectral radius disagrees with
   `(1 + d) / 2 * (1 + √(cos^2 τ₁ - 4d/(d+1)^2))`.
2. At `d = 1 / 9`, `τ₂ = π`, `-1` lies in `spectrum ℂ`, whereas neither expression
   `(1 + d) / 2 * (1 ± √(cos^2 τ₂ - 4d/(d+1)^2))` equals `-1`. -/
theorem sourceRemark_branch1_eigenvalue_and_specrad_counterexample :
    let d : ℝ := 1 / 9
    let τ₁ : ℝ := Real.arccos (4 / 5)
    let τ₂ : ℝ := Real.pi
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, d]
    0 < d ∧ d ≠ 1 ∧
      4 * d / (d + 1) ^ 2 ≤ (Real.cos τ₁) ^ 2 ∧
      matSpectralRadius (D * NormedSpace.exp (τ₁ • A)) ≠
        (1 + d) / 2 * (1 + Real.sqrt ((Real.cos τ₁) ^ 2 - 4 * d / (d + 1) ^ 2)) ∧
      4 * d / (d + 1) ^ 2 ≤ (Real.cos τ₂) ^ 2 ∧
      (-1 : ℂ) ∈ spectrum ℂ ((D * NormedSpace.exp (τ₂ • A)).map Complex.ofReal) ∧
      ((-1 : ℂ) ≠
        (((1 + d) / 2 * (1 + Real.sqrt ((Real.cos τ₂) ^ 2 - 4 * d / (d + 1) ^ 2)) : ℝ) : ℂ)) ∧
      ((-1 : ℂ) ≠
        (((1 + d) / 2 * (1 - Real.sqrt ((Real.cos τ₂) ^ 2 - 4 * d / (d + 1) ^ 2)) : ℝ) : ℂ)) := by
  intro d τ₁ τ₂ A D
  have hd : 0 < d := by norm_num [d]
  have hcos1 : Real.cos τ₁ = 4 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hbr1 : 4 * d / (d + 1) ^ 2 ≤ (Real.cos τ₁) ^ 2 := by rw [hcos1]; norm_num [d]
  have hneq1 : matSpectralRadius (D * NormedSpace.exp (τ₁ • A)) ≠
      (1 + d) / 2 * (1 + Real.sqrt ((Real.cos τ₁) ^ 2 - 4 * d / (d + 1) ^ 2)) := by
    rw [matSpectralRadius_diag_mul_exp_smul_rot_of_le hd hbr1, hcos1]; norm_num [d]
  have hbr2 : 4 * d / (d + 1) ^ 2 ≤ (Real.cos τ₂) ^ 2 := by simp [τ₂, d]; norm_num
  have hsqrt2 : Real.sqrt ((Real.cos τ₂) ^ 2 - 4 * d / (d + 1) ^ 2) = 4 / 5 := by
    have hval : (Real.cos τ₂) ^ 2 - 4 * d / (d + 1) ^ 2 = (4 / 5 : ℝ) ^ 2 := by
      simp [τ₂, d]; norm_num
    rw [hval, Real.sqrt_sq (by norm_num)]
  have hmem_neg1 : (-1 : ℂ) ∈ spectrum ℂ ((D * NormedSpace.exp (τ₂ • A)).map Complex.ofReal) := by
    rw [spectrum_complex_diag_mul_exp_smul_rot_real_branch hd hbr2, hsqrt2]
    right; simp [τ₂, d]; norm_num
  refine ⟨hd, by norm_num [d], hbr1, hneq1, hbr2, hmem_neg1, ?_, ?_⟩ <;>
  · rw [hsqrt2]; norm_num [d]

/-- Counterexample witnessing the branch-2 (`cos^2 τ < 4d/(d+1)^2`) discrepancy when replacing
`cos τ` by `1` in the `2 × 2` rotation model: at `d = 1`, `τ = π / 2`,
`r(D(1) exp ((π/2) A)) = 1 ≠ (1 + d) / 2 * √(sin^2 τ + 4d/(1+d)^2) = √2`, and the true
eigenvalues are `± I` while `1 ± I` are not in the spectrum. -/
theorem sourceRemark_branch2_eigenvalue_and_specrad_counterexample :
    let d : ℝ := 1
    let τ : ℝ := Real.pi / 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, d]
    0 < d ∧ (Real.cos τ) ^ 2 < 4 * d / (d + 1) ^ 2 ∧
      matSpectralRadius (D * NormedSpace.exp (τ • A)) = 1 ∧
      matSpectralRadius (D * NormedSpace.exp (τ • A)) ≠
        (1 + d) / 2 * Real.sqrt ((Real.sin τ) ^ 2 + 4 * d / (1 + d) ^ 2) ∧
      Complex.I ∈ spectrum ℂ ((D * NormedSpace.exp (τ • A)).map Complex.ofReal) ∧
      ((1 + d) / 2 : ℂ) *
        (1 + Complex.I * (Real.sqrt (4 * d / (d + 1) ^ 2 - (Real.cos τ) ^ 2) : ℂ)) ∉
        spectrum ℂ ((D * NormedSpace.exp (τ • A)).map Complex.ofReal) ∧
      ((1 + d) / 2 : ℂ) *
        (1 - Complex.I * (Real.sqrt (4 * d / (d + 1) ^ 2 - (Real.cos τ) ^ 2) : ℂ)) ∉
        spectrum ℂ ((D * NormedSpace.exp (τ • A)).map Complex.ofReal) := by
  intro d τ A D
  have hd : 0 < d := by norm_num [d]
  have hbr : (Real.cos τ) ^ 2 < 4 * d / (d + 1) ^ 2 := by simp [τ, d]
  have hr : matSpectralRadius (D * NormedSpace.exp (τ • A)) = 1 := by
    rw [matSpectralRadius_diag_mul_exp_smul_rot_of_lt hd hbr]; simp [d]
  have hneq : matSpectralRadius (D * NormedSpace.exp (τ • A)) ≠
      (1 + d) / 2 * Real.sqrt ((Real.sin τ) ^ 2 + 4 * d / (1 + d) ^ 2) := by
    rw [hr]; simp only [τ, d, Real.sin_pi_div_two]; norm_num
    intro h; have hsq := congrArg (· ^ 2) h; rw [one_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hspec := spectrum_complex_diag_mul_exp_smul_rot_imag_branch hd hbr
  have hsqrt1 : Real.sqrt (4 * d / (d + 1) ^ 2 - (Real.cos τ) ^ 2) = 1 := by
    rw [show 4 * d / (d + 1) ^ 2 - (Real.cos τ) ^ 2 = (1 : ℝ) by simp [τ, d]; norm_num,
      Real.sqrt_one]
  have hI : Complex.I ∈ spectrum ℂ ((D * NormedSpace.exp (τ • A)).map Complex.ofReal) := by
    rw [hspec, hsqrt1]; left; simp [τ, d]
  have hnot : ∀ s : ℝ, ((1 + d) / 2 : ℂ) * (1 + s * Complex.I *
      (Real.sqrt (4 * d / (d + 1) ^ 2 - (Real.cos τ) ^ 2) : ℂ)) ∉
      spectrum ℂ ((D * NormedSpace.exp (τ • A)).map Complex.ofReal) := fun s hmem ↦ by
    rw [hspec, hsqrt1] at hmem
    simp only [τ, d, Real.cos_pi_div_two, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h <;> have hre := congrArg Complex.re h <;> norm_num at hre
  refine ⟨hd, hbr, hr, hneq, hI, ?_, ?_⟩
  · simpa using hnot 1
  · simpa [sub_eq_add_neg, neg_mul] using hnot (-1)

private lemma rot_g_bounds {d p : ℝ} (hd : 0 < d) (hd1 : d ≠ 1)
    (hp : p ∈ Ioo (0 : ℝ) (Real.pi / 4))
    (hp_lt : p < Real.arccos (2 * Real.sqrt d / (d + 1))) :
    0 < (Real.cos p) ^ 2 - 4 * d / (d + 1) ^ 2 ∧
      (Real.cos p) ^ 2 - 4 * d / (d + 1) ^ 2 < 1 ∧
      ∀ τ ∈ Icc (0 : ℝ) p,
        (Real.cos p) ^ 2 - 4 * d / (d + 1) ^ 2 ≤ (Real.cos τ) ^ 2 - 4 * d / (d + 1) ^ 2 ∧
        0 < Real.cos τ := by
  have hd_pos1 : 0 < d + 1 := by linarith
  have hsq_pos : 0 < (Real.sqrt d - 1) ^ 2 :=
    sq_pos_of_ne_zero fun h ↦ hd1 (by nlinarith [Real.sq_sqrt hd.le])
  have hratio_lt : 2 * Real.sqrt d / (d + 1) < 1 := by
    rw [div_lt_one hd_pos1]; linarith [Real.sq_sqrt hd.le]
  have hratio_pos : 0 < 2 * Real.sqrt d / (d + 1) := by positivity
  have hp_pi : p < Real.pi := hp.2.trans (by linarith [Real.pi_pos])
  have harc_pi : Real.arccos (2 * Real.sqrt d / (d + 1)) ≤ Real.pi :=
    (Real.arccos_lt_pi_div_two.mpr hratio_pos).le.trans (by linarith [Real.pi_pos])
  have hcos_p_gt : 2 * Real.sqrt d / (d + 1) < Real.cos p := by
    have hlt := Real.strictAntiOn_cos ⟨hp.1.le, hp_pi.le⟩ ⟨hp.1.le.trans hp_lt.le, harc_pi⟩ hp_lt
    rwa [Real.cos_arccos (by linarith) hratio_lt.le] at hlt
  have hcos_p_lt : Real.cos p < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hp.1.le, hp_pi.le⟩ hp.1
  have h4d_eq : (2 * Real.sqrt d / (d + 1)) ^ 2 = 4 * d / (d + 1) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hd.le]; ring
  have hgp_pos : 0 < (Real.cos p) ^ 2 - 4 * d / (d + 1) ^ 2 := by
    rw [← h4d_eq]; exact sub_pos.mpr (sq_lt_sq' (by linarith) hcos_p_gt)
  have hgp_lt : (Real.cos p) ^ 2 - 4 * d / (d + 1) ^ 2 < 1 := by
    have : (Real.cos p) ^ 2 < 1 := by nlinarith
    have : 0 < 4 * d / (d + 1) ^ 2 := by positivity
    linarith
  refine ⟨hgp_pos, hgp_lt, fun τ hτ ↦ ?_⟩
  have hcos_ge : Real.cos p ≤ Real.cos τ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hτ.1, hτ.2.trans hp_pi.le⟩ ⟨hp.1.le, hp_pi.le⟩ hτ.2
  have hcos_τ_pos : 0 < Real.cos τ := lt_of_lt_of_le (hratio_pos.trans hcos_p_gt) hcos_ge
  have hsq_le : (Real.cos p) ^ 2 ≤ (Real.cos τ) ^ 2 :=
    sq_le_sq' (by linarith [hratio_pos.trans hcos_p_gt]) hcos_ge
  exact ⟨by linarith, hcos_τ_pos⟩

/-- Counterexample showing why the intermediate bound `f'(x) ≥ (1 + d) / (4 g(p))` fails: for
every `d > 0`, `d ≠ 1`, and `p ∈ (0, π / 4)` with `p < arccos (2 √d / (d + 1))`, letting
`g τ = cos^2 τ - 4d/(d+1)^2` and `f x = (1 + d) / 2 * (1 + √x)`, we have `0 < g p < 1`, so
`deriv f (g p) < (1 + d) / (4 g p)`. -/
theorem sourceClaim_proof_bound_counterexample {d p : ℝ} (hd : 0 < d) (hd1 : d ≠ 1)
    (hp : p ∈ Ioo (0 : ℝ) (Real.pi / 4)) (hp_lt : p < Real.arccos (2 * Real.sqrt d / (d + 1))) :
    let g : ℝ → ℝ := fun τ ↦ (Real.cos τ) ^ 2 - 4 * d / (d + 1) ^ 2
    let f : ℝ → ℝ := fun x ↦ (1 + d) / 2 * (1 + Real.sqrt x)
    0 < g p ∧ g p < 1 ∧ deriv f (g p) < (1 + d) / (4 * g p) := by
  intro g f
  obtain ⟨hgp_pos, hgp_lt, _⟩ := rot_g_bounds hd hd1 hp hp_lt
  have hf_deriv : HasDerivAt f ((1 + d) / (4 * Real.sqrt (g p))) (g p) := by
    have hsqrt := HasDerivAt.sqrt (hasDerivAt_id (g p)) hgp_pos.ne'
    have h1 := ((hasDerivAt_const (g p) (1 : ℝ)).add hsqrt).const_mul ((1 + d) / 2)
    refine h1.congr_deriv ?_
    change (1 + d) / 2 * (0 + 1 / (2 * Real.sqrt (g p))) = (1 + d) / (4 * Real.sqrt (g p))
    ring
  have hlt_sqrt : g p < Real.sqrt (g p) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  refine ⟨hgp_pos, hgp_lt, ?_⟩
  rw [hf_deriv.deriv]
  exact div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)

/-- Strong concavity of the rotation spectral radius on `[0, p]`: for `0 < d`, `d ≠ 1`, and
`p ∈ (0, π / 4)` with `p < arccos (2 √d / (d + 1))`, the function `τ ↦ -r(D(d) exp (τ A))` is
strongly convex on `[0, p]`. -/
theorem strongConvexOn_neg_matSpectralRadius_rot {d p : ℝ} (hd : 0 < d) (hd1 : d ≠ 1)
    (hp : p ∈ Ioo (0 : ℝ) (Real.pi / 4)) (hp_lt : p < Real.arccos (2 * Real.sqrt d / (d + 1))) :
    ∃ m > 0, StrongConvexOn (Icc (0 : ℝ) p) m
      (fun τ : ℝ ↦ -matSpectralRadius
        (!![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0]))) := by
  obtain ⟨hgp_pos, _, hbounds⟩ := rot_g_bounds hd hd1 hp hp_lt
  let c₀ : ℝ := 4 * d / (d + 1) ^ 2
  let g : ℝ → ℝ := fun τ ↦ (Real.cos τ) ^ 2 - c₀
  have hg_pos : ∀ τ ∈ Icc (0 : ℝ) p, 0 < g τ := fun τ hτ ↦ hgp_pos.trans_le (hbounds τ hτ).1
  have heq : ∀ τ ∈ Icc (0 : ℝ) p,
      -matSpectralRadius
          (!![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0])) =
        -((1 + d) / 2 * (Real.cos τ + Real.sqrt (g τ))) := fun τ hτ ↦ by
    rw [matSpectralRadius_diag_mul_exp_smul_rot_of_le hd (sub_nonneg.mp (hg_pos τ hτ).le),
      abs_of_pos (hbounds τ hτ).2]
  let h : ℝ → ℝ := fun τ ↦ -((1 + d) / 2 * (Real.cos τ + Real.sqrt (g τ)))
  let s₁ : ℝ → ℝ := fun τ ↦ -Real.sin (2 * τ) / (2 * Real.sqrt (g τ))
  let h₁ : ℝ → ℝ := fun τ ↦ -((1 + d) / 2 * (-Real.sin τ + s₁ τ))
  let s₂ : ℝ → ℝ := fun τ ↦
    ((-2 * Real.cos (2 * τ)) * (2 * Real.sqrt (g τ)) -
      (-Real.sin (2 * τ)) * (-Real.sin (2 * τ) / Real.sqrt (g τ))) / (2 * Real.sqrt (g τ)) ^ 2
  let h₂ : ℝ → ℝ := fun τ ↦ -((1 + d) / 2 * (-Real.cos τ + s₂ τ))
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g (-Real.sin (2 * τ)) τ := fun τ ↦
    (((Real.hasDerivAt_cos τ).pow 2).sub_const c₀).congr_deriv (by rw [Real.sin_two_mul]; ring)
  have hsin2_deriv : ∀ τ : ℝ, HasDerivAt (fun t ↦ -Real.sin (2 * t)) (-2 * Real.cos (2 * τ)) τ :=
    fun τ ↦ by
      have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by
        simpa using (hasDerivAt_id τ).const_mul 2
      exact ((Real.hasDerivAt_sin (2 * τ)).comp τ h2t).neg.congr_deriv (by ring)
  have hs_deriv : ∀ τ ∈ Icc (0 : ℝ) p, HasDerivAt (fun t ↦ Real.sqrt (g t)) (s₁ τ) τ :=
    fun τ hτ ↦ HasDerivAt.sqrt (hg_deriv τ) (hg_pos τ hτ).ne'
  have hs1_deriv : ∀ τ ∈ Icc (0 : ℝ) p, HasDerivAt s₁ (s₂ τ) τ := fun τ hτ ↦ by
    have hrt : Real.sqrt (g τ) ≠ 0 := (Real.sqrt_pos.mpr (hg_pos τ hτ)).ne'
    have hden : HasDerivAt (fun t ↦ 2 * Real.sqrt (g t)) (-Real.sin (2 * τ) / Real.sqrt (g τ)) τ :=
      ((hs_deriv τ hτ).const_mul 2).congr_deriv (by dsimp [s₁]; field_simp [hrt])
    exact (hsin2_deriv τ).div hden (mul_ne_zero two_ne_zero hrt)
  have hh₁ : ∀ τ ∈ Icc (0 : ℝ) p, HasDerivAt h (h₁ τ) τ := fun τ hτ ↦
    (((Real.hasDerivAt_cos τ).add (hs_deriv τ hτ)).const_mul ((1 + d) / 2)).neg
  have hh₂ : ∀ τ ∈ Icc (0 : ℝ) p, HasDerivAt h₁ (h₂ τ) τ := fun τ hτ ↦
    (((Real.hasDerivAt_sin τ).neg.add (hs1_deriv τ hτ)).const_mul ((1 + d) / 2)).neg
  let m : ℝ := (1 + d) / 2 * Real.cos p
  have hm_pos : 0 < m := mul_pos (by linarith) (hbounds p ⟨hp.1.le, le_rfl⟩).2
  have hh₂_ge : ∀ τ ∈ Icc (0 : ℝ) p, m ≤ h₂ τ := fun τ hτ ↦ by
    have hcos2p_pos : 0 < Real.cos (2 * p) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hp.1, Real.pi_pos], by linarith [hp.2]⟩
    have h2p_pi : 2 * p ≤ Real.pi := by linarith [hp.2, Real.pi_pos]
    have hcos2τ_pos : 0 < Real.cos (2 * τ) := hcos2p_pos.trans_le
      (Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        ⟨by linarith [hp.1], h2p_pi⟩ (by linarith [hτ.2]))
    have hrt_pos : 0 < Real.sqrt (g τ) := Real.sqrt_pos.mpr (hg_pos τ hτ)
    have hs₂_nonpos : s₂ τ ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have h1 : (-2 * Real.cos (2 * τ)) * (2 * Real.sqrt (g τ)) ≤ 0 := by
        nlinarith [hcos2τ_pos, hrt_pos]
      have h2 : 0 ≤ (-Real.sin (2 * τ)) * (-Real.sin (2 * τ) / Real.sqrt (g τ)) := by
        rw [show (-Real.sin (2 * τ)) * (-Real.sin (2 * τ) / Real.sqrt (g τ)) =
            (Real.sin (2 * τ)) ^ 2 / Real.sqrt (g τ) by ring]
        exact div_nonneg (sq_nonneg _) hrt_pos.le
      linarith
    have hp_pi : p ≤ Real.pi := hp.2.le.trans (by linarith [Real.pi_pos])
    have hcos_τ_ge : Real.cos p ≤ Real.cos τ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hτ.1, hτ.2.trans hp_pi⟩ ⟨hp.1.le, hp_pi⟩ hτ.2
    dsimp only [h₂, m]
    nlinarith [show 0 < (1 + d) / 2 by linarith]
  have hsc_h : StrongConvexOn (Icc (0 : ℝ) p) m h :=
    strongConvexOn_of_deriv2_ge (convex_Icc 0 p) hh₁ hh₂ hh₂_ge
  refine ⟨m, hm_pos, hsc_h.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [heq (a • x + b • y) (hsc_h.1 hx hy ha hb hab), heq x hx, heq y hy]
  exact hsc_h.2 hx hy ha hb hab

/-- Consequently, for `0 < d`, `d ≠ 1`, and `p ∈ (0, π / 4)` with
`p < arccos (2 √d / (d + 1))`, the spectral radius `τ ↦ r(D(d) exp (τ A))` is not convex on
`[0, +∞)`. -/
theorem not_convexOn_matSpectralRadius_rot_of_lt {d p : ℝ} (hd : 0 < d) (hd1 : d ≠ 1)
    (hp : p ∈ Ioo (0 : ℝ) (Real.pi / 4)) (hp_lt : p < Real.arccos (2 * Real.sqrt d / (d + 1))) :
    ¬ ConvexOn ℝ (Ici (0 : ℝ))
      (fun τ : ℝ ↦ matSpectralRadius
        (!![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0]))) := by
  intro hconv
  obtain ⟨m, hm, hsc⟩ := strongConvexOn_neg_matSpectralRadius_rot hd hd1 hp hp_lt
  have hlt := (hsc.strictConvexOn hm).2 ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1.ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle := hconv.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show p ∈ Ici 0 from hp.1.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt hle
  linarith

/-- For every `d > 0` with `d ≠ 1`, `τ ↦ r(D(d) exp (τ A))` is not convex on `[0, +∞)`. -/
theorem not_convexOn_matSpectralRadius_rot {d : ℝ} (hd : 0 < d) (hd1 : d ≠ 1) :
    ¬ ConvexOn ℝ (Ici (0 : ℝ))
      (fun τ : ℝ ↦ matSpectralRadius
        (!![(1 : ℝ), 0; 0, d] * NormedSpace.exp (τ • !![(0 : ℝ), -1; 1, 0]))) := by
  have hd_pos1 : 0 < d + 1 := by linarith
  have hsq_pos : 0 < (Real.sqrt d - 1) ^ 2 :=
    sq_pos_of_ne_zero fun h ↦ hd1 (by nlinarith [Real.sq_sqrt hd.le])
  have hratio_lt : 2 * Real.sqrt d / (d + 1) < 1 := by
    rw [div_lt_one hd_pos1]; linarith [Real.sq_sqrt hd.le]
  have harc_pos : 0 < Real.arccos (2 * Real.sqrt d / (d + 1)) := Real.arccos_pos.mpr hratio_lt
  let p : ℝ := min (Real.pi / 4) (Real.arccos (2 * Real.sqrt d / (d + 1))) / 2
  have hp_mem : p ∈ Ioo (0 : ℝ) (Real.pi / 4) :=
    ⟨by positivity [Real.pi_pos, harc_pos],
      (half_lt_self (lt_min (by positivity [Real.pi_pos]) harc_pos)).trans_le (min_le_left _ _)⟩
  have hp_lt : p < Real.arccos (2 * Real.sqrt d / (d + 1)) :=
    (half_lt_self (lt_min (by positivity [Real.pi_pos]) harc_pos)).trans_le (min_le_right _ _)
  exact not_convexOn_matSpectralRadius_rot_of_lt hd hd1 hp_mem hp_lt

end RotationCounterexample

/-! ### 4. Section 6 Triangular Non-Necessity Counterexample -/

section TriangularCounterexample

/-- The matrix exponential of an upper-triangular real matrix is upper-triangular with diagonal
entries `Real.exp (A i i)`. -/
theorem isUpperTriangular_exp {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.BlockTriangular id) :
    (NormedSpace.exp A).BlockTriangular id ∧
      ∀ i : Fin N, NormedSpace.exp A i i = Real.exp (A i i) :=
  ⟨hA.exp, fun i ↦ by rw [Matrix.IsUpperTriangular.exp_apply_diag hA i, Real.exp_eq_exp_ℝ]⟩

/-- The matrix exponential of a lower-triangular real matrix (`Aᵀ.BlockTriangular id`) is
lower-triangular with diagonal entries `Real.exp (A i i)`. -/
theorem isLowerTriangular_exp {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : Aᵀ.BlockTriangular id) :
    (NormedSpace.exp A)ᵀ.BlockTriangular id ∧
      ∀ i : Fin N, NormedSpace.exp A i i = Real.exp (A i i) := by
  have hexpT : (NormedSpace.exp A)ᵀ = NormedSpace.exp Aᵀ := (Matrix.exp_transpose A).symm
  refine ⟨hexpT ▸ hA.exp, fun i ↦ ?_⟩
  change (NormedSpace.exp A)ᵀ i i = Real.exp (A i i)
  rw [hexpT, Matrix.IsUpperTriangular.exp_apply_diag hA i, Real.exp_eq_exp_ℝ,
    Matrix.transpose_apply]

/-- An upper-triangular matrix with at least one nonzero strictly upper-triangular entry
`A i₀ j₀ ≠ 0` (`i₀ < j₀`) fails sign-symmetry, hence is not diagonally symmetrizable. -/
theorem upperTriangular_not_isDiagonallySymmetrizable {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.BlockTriangular id) {i₀ j₀ : Fin N} (hij : i₀ < j₀) (hnz : A i₀ j₀ ≠ 0) :
    ¬ IsDiagonallySymmetrizable A := by
  intro hds
  have hsign := hds.isSignSymmetric_and_cycle.1 i₀ j₀ hij.ne
  rw [hA hij, Real.sign_zero, Real.sign_eq_zero_iff] at hsign
  exact hnz hsign

/-- A lower-triangular matrix with at least one nonzero strictly lower-triangular entry
`A i₀ j₀ ≠ 0` (`j₀ < i₀`) fails sign-symmetry, hence is not diagonally symmetrizable. -/
theorem lowerTriangular_not_isDiagonallySymmetrizable {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : Aᵀ.BlockTriangular id) {i₀ j₀ : Fin N} (hij : j₀ < i₀) (hnz : A i₀ j₀ ≠ 0) :
    ¬ IsDiagonallySymmetrizable A := by
  intro hds
  have hsign := hds.isSignSymmetric_and_cycle.1 i₀ j₀ hij.ne'
  have hzero : A j₀ i₀ = 0 := by simpa [Matrix.transpose_apply] using hA hij
  rw [hzero, Real.sign_zero, Real.sign_eq_zero_iff] at hsign
  exact hnz hsign

private lemma diag_mul_blockTriangular_diag {N : ℕ} {D B : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (i : Fin N) : (D * B) i i = D i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk; rw [hDdiag hk.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Exact spectral radius formula for `D * exp (τ A)` when `D` is nonnegative diagonal and `A` is
upper-triangular (`0 < N`). -/
theorem matSpectralRadius_diag_mul_exp_of_isUpperTriangular {N : ℕ} (hN : 0 < N)
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDnonneg : ∀ i, 0 ≤ D i i)
    (hA : A.BlockTriangular id) (τ : ℝ) :
    matSpectralRadius (D * NormedSpace.exp (τ • A)) =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ D i i * Real.exp (A i i * τ) := by
  have hτA : (τ • A).BlockTriangular id := fun i j hij ↦ by simp [hA hij]
  obtain ⟨hexp_tri, hexp_diag⟩ := isUpperTriangular_exp hτA
  have hD_tri : D.BlockTriangular id := fun i j hij ↦ hDdiag hij.ne'
  rw [matSpectralRadius_of_isUpperTriangular hN (hD_tri.mul hexp_tri)]
  congr 1
  ext i
  rw [diag_mul_blockTriangular_diag hDdiag i, hexp_diag i,
    abs_of_nonneg (mul_nonneg (hDnonneg i) (Real.exp_pos _).le)]
  simp [mul_comm]

/-- For any nonnegative diagonal `D` and upper-triangular `A`, `τ ↦ r(D exp (τ A))` is convex on
`[0, +∞)` (in fact on `ℝ`). -/
theorem convexOn_matSpectralRadius_mul_exp_of_isUpperTriangular {N : ℕ}
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDnonneg : ∀ i, 0 ≤ D i i)
    (hA : A.BlockTriangular id) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [matSpectralRadius_fin_zero] using convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let F : Fin N → ℝ → ℝ := fun i τ ↦ D i i * Real.exp (A i i * τ)
    have heq : (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) =
        fun τ ↦ ⨆ i : Fin N, F i τ := by
      funext τ
      rw [matSpectralRadius_diag_mul_exp_of_isUpperTriangular hN hDdiag hDnonneg hA τ]
      exact le_antisymm
        (Finset.sup'_le _ _ fun i _ ↦ le_ciSup (Set.finite_range (fun j ↦ F j τ)).bddAbove i)
        (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ F j τ) (Finset.mem_univ i))
    rw [heq]
    refine (convexOn_iSup (fun i ↦ ?_) fun τ _ ↦ (Set.finite_range _).bddAbove).subset
      (subset_univ _) (convex_Ici 0)
    let L : ℝ →ᵃ[ℝ] ℝ :=
      { toFun := fun τ ↦ A i i * τ
        linear := A i i • LinearMap.id
        map_vadd' := fun p v ↦ by simp [smul_eq_mul]; ring }
    simpa [F, L] using (convexOn_exp.comp_affineMap L).smul (hDnonneg i)

private lemma matSpectralRadius_diag_mul_exp_transpose_eq {N : ℕ}
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (τ : ℝ) :
    matSpectralRadius (D * NormedSpace.exp (τ • A)) =
      matSpectralRadius (D * NormedSpace.exp (τ • Aᵀ)) := by
  rw [← matSpectralRadius_transpose, Matrix.transpose_mul, ← Matrix.exp_transpose,
    ← Matrix.transpose_smul, hDdiag.isSymm.eq, matSpectralRadius_mul_comm]

/-- Exact spectral radius formula for `D * exp (τ A)` when `D` is nonnegative diagonal and `A` is
lower-triangular (`0 < N`). -/
theorem matSpectralRadius_diag_mul_exp_of_isLowerTriangular {N : ℕ} (hN : 0 < N)
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDnonneg : ∀ i, 0 ≤ D i i)
    (hA : Aᵀ.BlockTriangular id) (τ : ℝ) :
    matSpectralRadius (D * NormedSpace.exp (τ • A)) =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ D i i * Real.exp (A i i * τ) := by
  rw [matSpectralRadius_diag_mul_exp_transpose_eq hDdiag τ]
  simpa [Matrix.transpose_apply] using
    matSpectralRadius_diag_mul_exp_of_isUpperTriangular hN hDdiag hDnonneg hA τ

/-- For any nonnegative diagonal `D` and lower-triangular `A`, `τ ↦ r(D exp (τ A))` is convex on
`[0, +∞)`. -/
theorem convexOn_matSpectralRadius_mul_exp_of_isLowerTriangular {N : ℕ}
    {D A : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDnonneg : ∀ i, 0 ≤ D i i)
    (hA : Aᵀ.BlockTriangular id) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) := by
  have heq : (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) =
      fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • Aᵀ)) :=
    funext (matSpectralRadius_diag_mul_exp_transpose_eq hDdiag)
  rw [heq]
  exact convexOn_matSpectralRadius_mul_exp_of_isUpperTriangular hDdiag hDnonneg hA

/-- Concrete `2 × 2` triangular witness showing diagonal symmetrizability is not necessary for
convexity of `τ ↦ r(D exp (τ A))`: `A = !![0, 1; 0, 1]` is not diagonally symmetrizable, yet
`r(1 * exp (τ A)) = Real.exp (max 0 τ)`, which is convex on `[0, +∞)`. -/
theorem triangular_non_necessity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]
    ¬ IsDiagonallySymmetrizable A ∧
      (∀ τ : ℝ, matSpectralRadius ((1 : Matrix (Fin 2) (Fin 2) ℝ) * NormedSpace.exp (τ • A)) =
        Real.exp (max 0 τ)) ∧
      ConvexOn ℝ (Ici (0 : ℝ))
        (fun τ : ℝ ↦
          matSpectralRadius ((1 : Matrix (Fin 2) (Fin 2) ℝ) * NormedSpace.exp (τ • A))) :=
  by
  intro A
  have hA_tri : A.BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A]
  have hnot : ¬ IsDiagonallySymmetrizable A :=
    upperTriangular_not_isDiagonallySymmetrizable hA_tri (by decide : (0 : Fin 2) < 1) (by simp [A])
  have h1_diag : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsDiag := fun _ _ h ↦ Matrix.one_apply_ne h
  have h1_nn : ∀ i : Fin 2, (0 : ℝ) ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i i := fun _ ↦ by simp
  have hval : ∀ τ : ℝ,
      matSpectralRadius ((1 : Matrix (Fin 2) (Fin 2) ℝ) * NormedSpace.exp (τ • A)) =
        Real.exp (max 0 τ) := fun τ ↦ by
    rw [matSpectralRadius_diag_mul_exp_of_isUpperTriangular (by omega : 0 < 2) h1_diag h1_nn hA_tri]
    have h0 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * Real.exp (A 0 0 * τ) = Real.exp 0 := by simp [A]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.exp (A 1 1 * τ) = Real.exp τ := by simp [A]
    rw [Real.exp_monotone.map_max]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le
      (h0 ▸ Finset.le_sup' (f := fun j : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) j j *
        Real.exp (A j j * τ)) (Finset.mem_univ 0))
      (h1 ▸ Finset.le_sup' (f := fun j : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) j j *
        Real.exp (A j j * τ)) (Finset.mem_univ 1)))
    fin_cases i <;> [exact h0 ▸ le_max_left _ _; exact h1 ▸ le_max_right _ _]
  exact ⟨hnot, hval, convexOn_matSpectralRadius_mul_exp_of_isUpperTriangular h1_diag h1_nn hA_tri⟩

end TriangularCounterexample

end Papers.arxiv_2310_07616
