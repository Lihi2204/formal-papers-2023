module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoya Miyashita, Shuhei Kudo, Yusaku
   Yamamoto, "Roundoff error analysis of the double exponential formula-based method for the
   matrix sign function", arXiv:2309.17228, https://arxiv.org/abs/2309.17228. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JordanBlock
public import PaperLib.Analysis.SpecialFunctions.EllipticLogBound
public import PaperLib.NumericalAnalysis.FloatingPoint.GammaFactor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Analysis.SpecialFunctions.ArctanResolvent
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Sign Function, Integral Representation, and Auxiliary Bounds

Formalization of Section 1 (Eqs. (1)–(3)), Section 4 (Eq. (42)), and Appendix A (Lemmas 1–3) of
Miyashita, Kudo, and Yamamoto (*Roundoff error analysis of the double exponential formula-based
method for the matrix sign function*).

## Main declarations

* `Papers.arxiv_2309_17228.scalarSign`: the scalar sign function on `ℂ` (Eq. (1)) with `@[simp]`
  evaluation and unit-modulus lemmas away from the imaginary axis.
* `Papers.arxiv_2309_17228.jordanMatrixSign` and `Papers.arxiv_2309_17228.matrixSign`: the matrix
  sign function for general Jordan decompositions `A = X * jordanMatrix μ s e * X⁻¹` (Eq. (2))
  and its diagonalizable specialization `A = X * diagonal lam * X⁻¹`, with involution,
  commutation with `A`, decomposition-independence (`jordanMatrixSign_eq_of_conj_jordanMatrix_eq`,
  `matrixSign_eq_of_conj_diagonal_eq`), and non-diagonalizable witness
  (`exists_jordanBlock_fin_two_matrixSign_witness`).
* `Papers.arxiv_2309_17228.resolventIntegrand`: the matrix resolvent integrand
  `(t ^ 2 • I + A ^ 2)⁻¹ * A` and its diagonalization formula.
* `Papers.arxiv_2309_17228.integrableOn_Ioi_zero_div_ofReal_sq_add_sq` and
  `Papers.arxiv_2309_17228.integral_Ioi_zero_div_ofReal_sq_add_sq`: improper integral evaluation
  `(2 / π) * ∫_0^∞ λ / (t^2 + λ^2) dt = sign(λ)` via explicit real arctangent and logarithmic FTC
  primitives.
* `Papers.arxiv_2309_17228.integrableOn_Ioi_zero_resolventIntegrand_of_jordan`,
  `Papers.arxiv_2309_17228.jordanMatrixSign_eq_two_div_pi_smul_integral_Ioi`,
  `Papers.arxiv_2309_17228.integrableOn_Ioi_zero_resolventIntegrand`, and
  `Papers.arxiv_2309_17228.matrixSign_eq_two_div_pi_smul_integral_Ioi`: the improper integral
  representation `sign(A) = (2 / π) ∫_0^∞ (t^2 I + A^2)⁻¹ A dt` (Eq. (3)) for general Jordan
  decompositions and diagonalizable matrices.
* `Papers.arxiv_2309_17228.appendix_lemma1`, `Papers.arxiv_2309_17228.appendix_lemma2_integrableOn`,
  `Papers.arxiv_2309_17228.appendix_lemma2`,
  `Papers.arxiv_2309_17228.appendix_lemma2_not_integrableOn_neg_sq`,
  `Papers.arxiv_2309_17228.not_intervalIntegrable_legendreK_one`,
  `Papers.arxiv_2309_17228.appendix_lemma3`, and
  `Papers.arxiv_2309_17228.frobeniusCondNumber_sandwich`: Appendix A Lemmas 1–3 (with explicit
  divergence at `c = -a^2`) and Section 4 Eq. (42).
-/

public section

namespace Papers.arxiv_2309_17228

open Filter MeasureTheory Set Topology

/-! ### Scalar sign function (Section 1, Eq. (1)) -/

section ScalarSign

/-- Scalar sign function on `ℂ` (Eq. (1)): `1` if `0 < z.re`, `-1` if `z.re < 0`, and `0` on the
imaginary axis `z.re = 0`. -/
noncomputable def scalarSign (z : ℂ) : ℂ :=
  if 0 < z.re then 1 else if z.re < 0 then -1 else 0

/-- Definitional expansion of `scalarSign`. -/
theorem scalarSign_def (z : ℂ) :
    scalarSign z = if 0 < z.re then 1 else if z.re < 0 then -1 else 0 := by rfl

/-- On the open right half-plane `0 < z.re`, `scalarSign z = 1`. -/
@[simp] theorem scalarSign_of_re_pos {z : ℂ} (hz : 0 < z.re) : scalarSign z = 1 := by
  rw [scalarSign_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hz)]

/-- On the open left half-plane `z.re < 0`, `scalarSign z = -1`. -/
@[simp] theorem scalarSign_of_re_neg {z : ℂ} (hz : z.re < 0) : scalarSign z = -1 := by
  rw [scalarSign_def, ite_eq_right_iff.mpr fun h ↦ False.elim ((not_lt.mpr hz.le) h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hz)]

/-- On the imaginary axis `z.re = 0`, `scalarSign z = 0`. -/
@[simp] theorem scalarSign_of_re_eq_zero {z : ℂ} (hz : z.re = 0) : scalarSign z = 0 := by
  rw [scalarSign_def, hz]; simp

/-- Away from the imaginary axis, `scalarSign z ^ 2 = 1`. -/
@[simp] theorem scalarSign_sq_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : scalarSign z ^ 2 = 1 := by
  rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
  · simp [hneg]
  · exact False.elim (hz hzero)
  · simp [hpos]

/-- Away from the imaginary axis, `scalarSign z * scalarSign z = 1`. -/
@[simp] theorem scalarSign_mul_self_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    scalarSign z * scalarSign z = 1 := by
  rw [← sq, scalarSign_sq_of_re_ne_zero hz]

/-- Away from the imaginary axis, `‖scalarSign z‖ = 1`. -/
@[simp] theorem norm_scalarSign_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : ‖scalarSign z‖ = 1 := by
  rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
  · simp [hneg]
  · exact False.elim (hz hzero)
  · simp [hpos]

private lemma scalarSign_re_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    (scalarSign z).re = z.re / |z.re| := by
  rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
  · rw [scalarSign_of_re_neg hneg, abs_of_neg hneg]; simp [div_neg, div_self hneg.ne]
  · exact False.elim (hz hzero)
  · rw [scalarSign_of_re_pos hpos, abs_of_pos hpos]; simp [div_self hpos.ne']

private lemma scalarSign_im (z : ℂ) : (scalarSign z).im = 0 := by
  rw [scalarSign_def]; split_ifs <;> simp

end ScalarSign

/-! ### Matrix sign function and basis independence (Section 1, Eq. (2)) -/

section MatrixSign

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma conj_diagonal_mul_conj_diagonal {X : Matrix n n ℂ} (hX : IsUnit X)
    (d₁ d₂ : n → ℂ) :
    (X * Matrix.diagonal d₁ * X⁻¹) * (X * Matrix.diagonal d₂ * X⁻¹) =
      X * Matrix.diagonal (fun j ↦ d₁ j * d₂ j) * X⁻¹ := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  calc
    (X * Matrix.diagonal d₁ * X⁻¹) * (X * Matrix.diagonal d₂ * X⁻¹)
        = X * Matrix.diagonal d₁ * (X⁻¹ * X) * Matrix.diagonal d₂ * X⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = X * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * X⁻¹ := by
          rw [Matrix.nonsing_inv_mul X hdet, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = X * Matrix.diagonal (fun j ↦ d₁ j * d₂ j) * X⁻¹ := by
          rw [Matrix.diagonal_mul_diagonal]

/-- Matrix sign function `X * diagonal (fun j ↦ scalarSign (lam j)) * X⁻¹` for a diagonalizable
matrix `A = X * diagonal lam * X⁻¹` (Eq. (2)). -/
noncomputable def matrixSign (X : Matrix n n ℂ) (lam : n → ℂ) : Matrix n n ℂ :=
  X * Matrix.diagonal (fun j ↦ scalarSign (lam j)) * X⁻¹

/-- Definitional expansion of `matrixSign`. -/
theorem matrixSign_def (X : Matrix n n ℂ) (lam : n → ℂ) :
    matrixSign X lam = X * Matrix.diagonal (fun j ↦ scalarSign (lam j)) * X⁻¹ := by rfl

/-- For invertible `X` and eigenvalues off the imaginary axis, `matrixSign X lam` is an
involution: `(matrixSign X lam) ^ 2 = 1`. -/
theorem matrixSign_sq_eq_one {X : Matrix n n ℂ} {lam : n → ℂ} (hX : IsUnit X)
    (hlam : ∀ j, (lam j).re ≠ 0) : matrixSign X lam ^ 2 = 1 := by
  rw [matrixSign_def, sq, conj_diagonal_mul_conj_diagonal hX]
  have h1 : (fun j ↦ scalarSign (lam j) * scalarSign (lam j)) = 1 :=
    funext fun j ↦ scalarSign_mul_self_of_re_ne_zero (hlam j)
  simp [h1, Matrix.mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX)]

/-- A diagonalizable matrix `A = X * diagonal lam * X⁻¹` commutes with `matrixSign X lam`. -/
theorem commute_matrixSign {A X : Matrix n n ℂ} {lam : n → ℂ} (hX : IsUnit X)
    (hA : A = X * Matrix.diagonal lam * X⁻¹) : Commute A (matrixSign X lam) := by
  rw [Commute, SemiconjBy, hA, matrixSign_def, conj_diagonal_mul_conj_diagonal hX,
    conj_diagonal_mul_conj_diagonal hX]
  congr 3; ext j; exact mul_comm (lam j) (scalarSign (lam j))

/-- Basis-independence of `matrixSign`: two eigendecompositions of the same matrix with no
purely imaginary eigenvalues define the same `matrixSign`. -/
theorem matrixSign_eq_of_conj_diagonal_eq {X X' : Matrix n n ℂ} {lam lam' : n → ℂ}
    (hX : IsUnit X) (hX' : IsUnit X')
    (heq : X * Matrix.diagonal lam * X⁻¹ = X' * Matrix.diagonal lam' * X'⁻¹)
    (_hlam : ∀ j, (lam j).re ≠ 0) (_hlam' : ∀ j, (lam' j).re ≠ 0) :
    matrixSign X lam = matrixSign X' lam' := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have hdet' : IsUnit X'.det := X'.isUnit_iff_isUnit_det.mp hX'
  set P : Matrix n n ℂ := X'⁻¹ * X
  have hP_comm : P * Matrix.diagonal lam = Matrix.diagonal lam' * P := by
    calc
      P * Matrix.diagonal lam
          = X'⁻¹ * (X * Matrix.diagonal lam * X⁻¹) * X := by
            dsimp [P]; simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul X hdet, Matrix.mul_one]
      _ = (X'⁻¹ * X') * Matrix.diagonal lam' * (X'⁻¹ * X) := by
            rw [heq]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam' * P := by
            rw [Matrix.nonsing_inv_mul X' hdet', Matrix.one_mul]
  have hP_sign : P * Matrix.diagonal (fun j ↦ scalarSign (lam j)) =
      Matrix.diagonal (fun j ↦ scalarSign (lam' j)) * P := by
    ext i j
    have hij := congr_fun (congr_fun hP_comm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
    by_cases hPij : P i j = 0
    · simp [hPij]
    · have hlam_eq : lam j = lam' i := mul_left_cancel₀ hPij (hij.trans (mul_comm _ _))
      rw [hlam_eq, mul_comm]
  rw [matrixSign_def, matrixSign_def]
  calc
    X * Matrix.diagonal (fun j ↦ scalarSign (lam j)) * X⁻¹
        = X' * (P * Matrix.diagonal (fun j ↦ scalarSign (lam j))) * X⁻¹ := by
          dsimp [P]; simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv X' hdet', Matrix.one_mul]
    _ = X' * (Matrix.diagonal (fun j ↦ scalarSign (lam' j)) * P) * X⁻¹ := by rw [hP_sign]
    _ = X' * Matrix.diagonal (fun j ↦ scalarSign (lam' j)) * (X'⁻¹ * (X * X⁻¹)) := by
          dsimp [P]; simp only [Matrix.mul_assoc]
    _ = X' * Matrix.diagonal (fun j ↦ scalarSign (lam' j)) * X'⁻¹ := by
          rw [Matrix.mul_nonsing_inv X hdet, Matrix.mul_one]

end MatrixSign

/-! ### General Jordan-decomposition matrix sign function (Section 1, Eq. (2)) -/

section JordanMatrixSign

private lemma conj_mul_conj {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℂ} (hX : IsUnit X) (M₁ M₂ : Matrix m m ℂ) :
    (X * M₁ * X⁻¹) * (X * M₂ * X⁻¹) = X * (M₁ * M₂) * X⁻¹ := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  calc
    (X * M₁ * X⁻¹) * (X * M₂ * X⁻¹)
        = X * M₁ * (X⁻¹ * X) * M₂ * X⁻¹ := by simp only [Matrix.mul_assoc]
    _ = X * (M₁ * M₂) * X⁻¹ := by
        rw [Matrix.nonsing_inv_mul X hdet, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- General matrix sign function (Section 1, Eq. (2)) for `A = X * Matrix.jordanMatrix μ s e * X⁻¹`
with Jordan blocks of sizes `s : Fin r → ℕ` and eigenvalues `μ : Fin r → ℂ` off the imaginary axis:
`X * (⨁ b, scalarSign (μ b) • I_{s b}) * X⁻¹`. -/
noncomputable def jordanMatrixSign {r m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  X * Matrix.diagonal (fun i ↦ scalarSign (μ (e.symm i).1)) * X⁻¹

/-- Definitional expansion of `jordanMatrixSign`. -/
theorem jordanMatrixSign_def {r m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) :
    jordanMatrixSign X μ s e =
      X * Matrix.diagonal (fun i ↦ scalarSign (μ (e.symm i).1)) * X⁻¹ := by rfl

/-- In block coordinates `(e ⟨b, p⟩, e ⟨b, q⟩)`, the central sign matrix of `jordanMatrixSign`
equals `scalarSign (μ b) • (1 : Matrix (Fin (s b)) (Fin (s b)) ℂ)`. -/
theorem jordanMatrixSign_core_apply_equiv {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (b : Fin r) (p q : Fin (s b)) :
    Matrix.diagonal (fun i ↦ scalarSign (μ (e.symm i).1)) (e ⟨b, p⟩) (e ⟨b, q⟩) =
      (scalarSign (μ b) • (1 : Matrix (Fin (s b)) (Fin (s b)) ℂ)) p q := by
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : e ⟨b, p⟩ ≠ e ⟨b, q⟩ := fun h ↦ hpq (by
      have h1 := e.injective h
      simpa using Sigma.ext_iff.mp h1 |>.2)
    simp [Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hpq]

/-- Off-diagonal block entries of the central sign matrix of `jordanMatrixSign` vanish. -/
theorem jordanMatrixSign_core_apply_equiv_of_ne {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) {b₁ b₂ : Fin r} (h : b₁ ≠ b₂)
    (p : Fin (s b₁)) (q : Fin (s b₂)) :
    Matrix.diagonal (fun i ↦ scalarSign (μ (e.symm i).1)) (e ⟨b₁, p⟩) (e ⟨b₂, q⟩) = 0 := by
  have hne : e ⟨b₁, p⟩ ≠ e ⟨b₂, q⟩ := fun heq ↦ h (by
    have h1 := e.injective heq
    exact congrArg Sigma.fst h1)
  simp [Matrix.diagonal_apply_ne _ hne]

/-- For invertible `X` and Jordan eigenvalues off the imaginary axis, `jordanMatrixSign X μ s e`
is an involution: `(jordanMatrixSign X μ s e) ^ 2 = 1`. -/
theorem jordanMatrixSign_sq_eq_one {r m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ}
    {μ : Fin r → ℂ} {s : Fin r → ℕ} {e : (Σ b : Fin r, Fin (s b)) ≃ Fin m}
    (hX : IsUnit X) (hμ : ∀ b, (μ b).re ≠ 0) :
    jordanMatrixSign X μ s e ^ 2 = 1 := by
  rw [jordanMatrixSign_def, sq, conj_mul_conj hX, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ scalarSign (μ (e.symm i).1) * scalarSign (μ (e.symm i).1)) = 1 :=
    funext fun i ↦ scalarSign_mul_self_of_re_ne_zero (hμ (e.symm i).1)
  simp [h1, Matrix.mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX)]

/-- A matrix `A = X * Matrix.jordanMatrix μ s e * X⁻¹` commutes with `jordanMatrixSign X μ s e`. -/
theorem commute_jordanMatrixSign {r m : ℕ} {A X : Matrix (Fin m) (Fin m) ℂ}
    {μ : Fin r → ℂ} {s : Fin r → ℕ} {e : (Σ b : Fin r, Fin (s b)) ≃ Fin m}
    (hX : IsUnit X) (hA : A = X * Matrix.jordanMatrix μ s e * X⁻¹) :
    Commute A (jordanMatrixSign X μ s e) := by
  rw [Commute, SemiconjBy, hA, jordanMatrixSign_def, conj_mul_conj hX, conj_mul_conj hX]
  congr 2
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.jordanMatrix_apply]
  split_ifs with h
  · rw [show μ (e.symm j).1 = μ (e.symm i).1 from congrArg μ h.symm, mul_comm]
  · simp

/-- When all Jordan blocks have size `1`, `Matrix.jordanMatrix μ (fun _ ↦ 1) e` is diagonal and
`jordanMatrixSign` reduces to `matrixSign`. -/
theorem jordanMatrix_size_one_eq_diagonal {r m : ℕ} (μ : Fin r → ℂ)
    (e : (Σ _ : Fin r, Fin 1) ≃ Fin m) :
    Matrix.jordanMatrix μ (fun _ ↦ 1) e = Matrix.diagonal (fun i ↦ μ (e.symm i).1) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hblk : (e.symm i).1 ≠ (e.symm j).1 := by
      intro hfst
      apply hij
      apply e.symm.injective
      exact Sigma.ext hfst (Subsingleton.helim rfl _ _)
    simp [Matrix.jordanMatrix_apply, hblk, Matrix.diagonal_apply_ne _ hij]

/-- Compatibility of `jordanMatrixSign` with diagonalizable `matrixSign`. -/
theorem jordanMatrixSign_eq_matrixSign {r m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) :
    jordanMatrixSign X μ s e = matrixSign X (fun i ↦ μ (e.symm i).1) := by
  rw [jordanMatrixSign_def, matrixSign_def]

end JordanMatrixSign

/-! ### Resolvent integrand and diagonalization (Section 1, Eq. (3)) -/

section ResolventIntegrand

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix resolvent integrand `(t ^ 2 • 1 + A ^ 2)⁻¹ * A` appearing in Eq. (3). -/
noncomputable def resolventIntegrand (A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  ((t : ℂ) ^ 2 • (1 : Matrix n n ℂ) + A ^ 2)⁻¹ * A

/-- Definitional expansion of `resolventIntegrand`. -/
theorem resolventIntegrand_def (A : Matrix n n ℂ) (t : ℝ) :
    resolventIntegrand A t = ((t : ℂ) ^ 2 • (1 : Matrix n n ℂ) + A ^ 2)⁻¹ * A := by rfl

private lemma ofReal_sq_add_sq_ne_zero {z : ℂ} (hz : z.re ≠ 0) (t : ℝ) :
    (t : ℂ) ^ 2 + z ^ 2 ≠ 0 := by
  intro h0
  have him : ((t : ℂ) ^ 2 + z ^ 2).im = 0 := by rw [h0]; simp
  have hre : ((t : ℂ) ^ 2 + z ^ 2).re = 0 := by rw [h0]; simp
  simp only [Complex.add_re, Complex.add_im, sq, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    at him hre
  have hzim : z.im = 0 := by
    have h2 : 2 * (z.re * z.im) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with htwo | hmul
    · norm_num at htwo
    · exact (mul_eq_zero.mp hmul).resolve_left hz
  rw [hzim, mul_zero, sub_zero] at hre
  have ht2 : 0 ≤ t * t := mul_self_nonneg t
  have hz2 : 0 < z.re * z.re := mul_self_pos.mpr hz
  linarith

/-- For `t : ℝ` and eigenvalues `lam` off the imaginary axis, `(t : ℂ) ^ 2 • 1 + diagonal lam ^ 2`
is invertible. -/
theorem isUnit_ofReal_sq_smul_one_add_diagonal_sq {lam : n → ℂ} (hlam : ∀ j, (lam j).re ≠ 0)
    (t : ℝ) : IsUnit ((t : ℂ) ^ 2 • (1 : Matrix n n ℂ) + Matrix.diagonal lam ^ 2) := by
  have heq : (t : ℂ) ^ 2 • (1 : Matrix n n ℂ) + Matrix.diagonal lam ^ 2 =
      Matrix.diagonal (fun j ↦ (t : ℂ) ^ 2 + lam j ^ 2) := by
    ext i j; by_cases hij : i = j <;> simp [hij, sq]
  rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ofReal_sq_add_sq_ne_zero (hlam j) t)

/-- Diagonalization of `resolventIntegrand A t` when `A = X * diagonal lam * X⁻¹` has no
purely imaginary eigenvalues. -/
theorem resolventIntegrand_eq_conj_diagonal {A X : Matrix n n ℂ} {lam : n → ℂ} (hX : IsUnit X)
    (hA : A = X * Matrix.diagonal lam * X⁻¹) (hlam : ∀ j, (lam j).re ≠ 0) (t : ℝ) :
    resolventIntegrand A t =
      X * Matrix.diagonal (fun j ↦ lam j / ((t : ℂ) ^ 2 + lam j ^ 2)) * X⁻¹ := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  set d : n → ℂ := fun j ↦ (t : ℂ) ^ 2 + lam j ^ 2
  set dinv : n → ℂ := fun j ↦ ((t : ℂ) ^ 2 + lam j ^ 2)⁻¹
  have hB : (t : ℂ) ^ 2 • (1 : Matrix n n ℂ) + A ^ 2 = X * Matrix.diagonal d * X⁻¹ := by
    have hD_eq : (t : ℂ) ^ 2 • (1 : Matrix n n ℂ) + Matrix.diagonal (fun j ↦ lam j * lam j) =
        Matrix.diagonal d := by
      ext i j; by_cases hij : i = j <;> simp [d, hij, sq]
    have hsmul : ((t : ℂ) ^ 2 • (1 : Matrix n n ℂ)) * (X * X⁻¹) =
        X * ((t : ℂ) ^ 2 • (1 : Matrix n n ℂ)) * X⁻¹ := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc]
    have hA2 : A ^ 2 = X * Matrix.diagonal (fun j ↦ lam j * lam j) * X⁻¹ := by
      rw [sq, hA, conj_diagonal_mul_conj_diagonal hX]
    rw [hA2, ← Matrix.mul_one ((t : ℂ) ^ 2 • (1 : Matrix n n ℂ))]
    nth_rw 2 [← Matrix.mul_nonsing_inv X hdet]
    rw [hsmul, ← Matrix.add_mul, ← Matrix.mul_add, hD_eq]
  have hBinv : ((t : ℂ) ^ 2 • (1 : Matrix n n ℂ) + A ^ 2)⁻¹ = X * Matrix.diagonal dinv * X⁻¹ := by
    rw [hB]
    refine Matrix.inv_eq_right_inv ?_
    rw [conj_diagonal_mul_conj_diagonal hX]
    have h1 : (fun j ↦ d j * dinv j) = 1 :=
      funext fun j ↦ mul_inv_cancel₀ (ofReal_sq_add_sq_ne_zero (hlam j) t)
    simp [h1, Matrix.mul_nonsing_inv X hdet]
  rw [resolventIntegrand_def, hBinv, hA, conj_diagonal_mul_conj_diagonal hX]
  congr 2; ext j; simp [dinv, div_eq_inv_mul]

end ResolventIntegrand

/-! ### Scalar improper resolvent integral (Section 1, Eq. (3)) -/

section ScalarImproperIntegral

private def biquadDen (lam : ℂ) (t : ℝ) : ℝ :=
  ((t + lam.im) ^ 2 + lam.re ^ 2) * ((t - lam.im) ^ 2 + lam.re ^ 2)

private lemma biquadDen_pos {lam : ℂ} (hre : lam.re ≠ 0) (t : ℝ) : 0 < biquadDen lam t := by
  have hμ2 : 0 < lam.re ^ 2 := sq_pos_of_ne_zero hre
  dsimp [biquadDen]; positivity

private lemma normSq_ofReal_sq_add_sq (lam : ℂ) (t : ℝ) :
    Complex.normSq ((t : ℂ) ^ 2 + lam ^ 2) = biquadDen lam t := by
  rw [Complex.normSq_apply]; simp [sq, biquadDen]; ring

private lemma div_ofReal_sq_add_sq_re_im {lam : ℂ} (hre : lam.re ≠ 0) (t : ℝ) :
    lam / ((t : ℂ) ^ 2 + lam ^ 2) =
      ((lam.re * (t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t : ℝ) : ℂ) -
      ((lam.im * (-t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t : ℝ) : ℂ) * Complex.I := by
  have hb_ne : biquadDen lam t ≠ 0 := (biquadDen_pos hre t).ne'
  apply Complex.ext
  · simp only [Complex.div_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, sub_zero,
      normSq_ofReal_sq_add_sq]
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    field_simp [hb_ne]; ring
  · simp only [Complex.div_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub,
      normSq_ofReal_sq_add_sq]
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    field_simp [hb_ne]; ring

private lemma integrableOn_and_integral_realPart {lam : ℂ} (hre : lam.re ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ lam.re * (t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t)
      (Ioi 0) volume ∧
    (∫ t in Ioi (0 : ℝ), lam.re * (t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t) =
      (Real.pi / 2) * (scalarSign lam).re := by
  let f : ℝ → ℝ := fun t ↦ lam.re * (t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t
  let F : ℝ → ℝ := fun s ↦ (lam.re / (2 * |lam.re|)) *
    (Real.arctan ((s + lam.im) / |lam.re|) + Real.arctan ((s - lam.im) / |lam.re|))
  have habs_pos : 0 < |lam.re| := abs_pos.mpr hre
  have hF0 : F 0 = 0 := by
    dsimp [F]
    have hneg : (0 - lam.im) / |lam.re| = -((0 + lam.im) / |lam.re|) := by ring
    rw [hneg, Real.arctan_neg]; ring
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f t) t := fun t _ ↦ by
    have hd1 := (Real.hasDerivAt_arctan_div habs_pos.ne' (t + lam.im)).comp t
      ((hasDerivAt_id' t).add_const lam.im)
    have hd2 := (Real.hasDerivAt_arctan_div habs_pos.ne' (t - lam.im)).comp t
      ((hasDerivAt_id' t).sub_const lam.im)
    refine ((hd1.add hd2).const_mul (lam.re / (2 * |lam.re|))).congr_deriv ?_
    dsimp only [Function.comp_def, f, biquadDen]
    have h1 : (t + lam.im) ^ 2 + lam.re ^ 2 ≠ 0 := by positivity
    have h2 : (t - lam.im) ^ 2 + lam.re ^ 2 ≠ 0 := by positivity
    rw [sq_abs]; field_simp [hre, habs_pos.ne', h1, h2]; ring
  have hlim : Tendsto F atTop (𝓝 ((Real.pi / 2) * (scalarSign lam).re)) := by
    have hat1 : Tendsto (fun s : ℝ ↦ Real.arctan ((s + lam.im) / |lam.re|))
        atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const habs_pos)
    have hat2 : Tendsto (fun s : ℝ ↦ Real.arctan ((s - lam.im) / |lam.re|))
        atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        ((tendsto_atTop_add_const_right atTop (-lam.im) tendsto_id).atTop_div_const habs_pos)
    have h1 := (hat1.add hat2).const_mul (lam.re / (2 * |lam.re|))
    convert h1 using 2
    rw [scalarSign_re_of_re_ne_zero hre]; field_simp [habs_pos.ne']; ring
  have hint : IntegrableOn f (Ioi 0) volume := by
    rcases lt_or_gt_of_ne hre with hneg | hpos
    · have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ -f t := fun t _ ↦ by
        dsimp [f]; have hb := biquadDen_pos hre t
        have hdiv : lam.re * (t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity)) hb.le
        linarith
      simpa using (integrableOn_Ioi_deriv_of_nonneg'
        (fun t ht ↦ (hderiv t ht).neg) hnonneg hlim.neg).neg
    · exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ by
        dsimp [f]; have hb := biquadDen_pos hre t
        exact div_nonneg (mul_nonneg hpos.le (by positivity)) hb.le) hlim
  refine ⟨hint, ?_⟩
  simpa [F, hF0] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim

private lemma integrableOn_and_integral_imagPart {lam : ℂ} (hre : lam.re ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ lam.im * (-t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t)
      (Ioi 0) volume ∧
    (∫ t in Ioi (0 : ℝ), lam.im * (-t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t) = 0 := by
  let f_re : ℝ → ℝ := fun t ↦ lam.re * (t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t
  let f_im : ℝ → ℝ := fun t ↦ lam.im * (-t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t
  let F_im : ℝ → ℝ := fun s ↦ (1 / 4 : ℝ) *
    Real.log (((s + lam.im) ^ 2 + lam.re ^ 2) / ((s - lam.im) ^ 2 + lam.re ^ 2))
  have hint_re : IntegrableOn f_re (Ioi 0) volume := (integrableOn_and_integral_realPart hre).1
  have habs_pos : 0 < |lam.re| := abs_pos.mpr hre
  have hint_im : IntegrableOn f_im (Ioi 0) volume := by
    refine (hint_re.norm.const_mul (|lam.im| / |lam.re|)).mono' ?_ ?_
    · exact Continuous.aestronglyMeasurable ((continuous_const.mul (by fun_prop)).div
        (((continuous_id.add continuous_const).pow 2 |>.add continuous_const).mul
          ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const))
        fun t ↦ (biquadDen_pos hre t).ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hb : 0 < biquadDen lam t := biquadDen_pos hre t
      have hnum_le : |-t ^ 2 + lam.re ^ 2 + lam.im ^ 2| ≤ t ^ 2 + lam.re ^ 2 + lam.im ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg lam.re, sq_nonneg lam.im]
      dsimp [f_im, f_re]
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hb,
        abs_of_pos (by positivity : 0 < t ^ 2 + lam.re ^ 2 + lam.im ^ 2)]
      calc
        |lam.im| * |-t ^ 2 + lam.re ^ 2 + lam.im ^ 2| / biquadDen lam t
            ≤ |lam.im| * (t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (abs_nonneg _)) hb.le
        _ = (|lam.im| / |lam.re|) *
              (|lam.re| * (t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t) := by
          field_simp [habs_pos.ne']
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F_im (f_im t) t := fun t _ ↦ by
    have hμ2 : 0 < lam.re ^ 2 := sq_pos_of_ne_zero hre
    have hd_plus : HasDerivAt (fun s : ℝ ↦ (s + lam.im) ^ 2 + lam.re ^ 2) (2 * (t + lam.im)) t := by
      convert (((hasDerivAt_id' t).add_const lam.im).pow 2).add_const (lam.re ^ 2) using 1; ring
    have hd_minus : HasDerivAt (fun s : ℝ ↦ (s - lam.im) ^ 2 + lam.re ^ 2)
        (2 * (t - lam.im)) t := by
      convert (((hasDerivAt_id' t).sub_const lam.im).pow 2).add_const (lam.re ^ 2) using 1; ring
    have hquot_ne : ((t + lam.im) ^ 2 + lam.re ^ 2) / ((t - lam.im) ^ 2 + lam.re ^ 2) ≠ 0 :=
      ne_of_gt (div_pos (by positivity) (by positivity))
    refine (((hd_plus.div hd_minus (by positivity)).log hquot_ne).const_mul (1 / 4 : ℝ)).congr_deriv
      ?_
    dsimp only [Pi.div_apply, f_im, biquadDen]
    have h1 : (t + lam.im) ^ 2 + lam.re ^ 2 ≠ 0 := by positivity
    have h2 : (t - lam.im) ^ 2 + lam.re ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  have hlim : Tendsto F_im atTop (𝓝 0) := by
    have hquot_lim : Tendsto
        (fun s : ℝ ↦ ((s + lam.im) ^ 2 + lam.re ^ 2) / ((s - lam.im) ^ 2 + lam.re ^ 2))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun s : ℝ ↦
          ((1 + lam.im * s⁻¹) ^ 2 + lam.re ^ 2 * s⁻¹ ^ 2) /
            ((1 - lam.im * s⁻¹) ^ 2 + lam.re ^ 2 * s⁻¹ ^ 2))
          atTop (𝓝 (((1 + lam.im * 0) ^ 2 + lam.re ^ 2 * 0 ^ 2) /
            ((1 - lam.im * 0) ^ 2 + lam.re ^ 2 * 0 ^ 2))) :=
        ((((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).pow 2).add
          (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2))).div
          (((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).pow 2).add
          (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2))) (by norm_num))
      have h1' : Tendsto (fun s : ℝ ↦
          ((1 + lam.im * s⁻¹) ^ 2 + lam.re ^ 2 * s⁻¹ ^ 2) /
            ((1 - lam.im * s⁻¹) ^ 2 + lam.re ^ 2 * s⁻¹ ^ 2)) atTop (𝓝 1) := by simpa using h1
      refine h1'.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      field_simp [hs.ne']
    dsimp [F_im]
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hquot_lim).const_mul (1 / 4 : ℝ)
  have hF0 : F_im 0 = 0 := by
    dsimp [F_im]
    have hq0 : ((0 + lam.im) ^ 2 + lam.re ^ 2) / ((0 - lam.im) ^ 2 + lam.re ^ 2) = 1 := by
      have hden : (0 - lam.im) ^ 2 + lam.re ^ 2 ≠ 0 := by
        have : 0 < lam.re ^ 2 := sq_pos_of_ne_zero hre; positivity
      field_simp [hden]; ring
    rw [hq0, Real.log_one, mul_zero]
  refine ⟨hint_im, ?_⟩
  simpa [F_im, hF0] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_im hlim

/-- For `lam : ℂ` with `lam.re ≠ 0`, `t ↦ lam / ((t : ℂ) ^ 2 + lam ^ 2)` is integrable on
`Set.Ioi (0 : ℝ)`. -/
theorem integrableOn_Ioi_zero_div_ofReal_sq_add_sq {lam : ℂ} (hre : lam.re ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ lam / ((t : ℂ) ^ 2 + lam ^ 2)) (Ioi 0) volume := by
  rw [funext (div_ofReal_sq_add_sq_re_im hre)]
  exact ((integrableOn_and_integral_realPart hre).1.ofReal).sub
    (((integrableOn_and_integral_imagPart hre).1.ofReal).mul_const Complex.I)

/-- Scalar improper integral formula (core of Eq. (3)): for `lam : ℂ` with `lam.re ≠ 0`,
`(2 / π : ℂ) * ∫ t in Set.Ioi (0 : ℝ), lam / ((t : ℂ) ^ 2 + lam ^ 2) = scalarSign lam`. -/
theorem integral_Ioi_zero_div_ofReal_sq_add_sq {lam : ℂ} (hre : lam.re ≠ 0) :
    (2 / Real.pi : ℂ) * ∫ t in Ioi (0 : ℝ), lam / ((t : ℂ) ^ 2 + lam ^ 2) = scalarSign lam := by
  have hint1 : Integrable
      (fun t : ℝ ↦ ((lam.re * (t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := (integrableOn_and_integral_realPart hre).1.ofReal
  have hint2 : Integrable
      (fun t : ℝ ↦
        ((lam.im * (-t ^ 2 + lam.re ^ 2 + lam.im ^ 2) / biquadDen lam t : ℝ) : ℂ) * Complex.I)
      (volume.restrict (Ioi 0)) :=
    ((integrableOn_and_integral_imagPart hre).1.ofReal).mul_const Complex.I
  rw [funext (div_ofReal_sq_add_sq_re_im hre), integral_sub hint1 hint2, integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, (integrableOn_and_integral_realPart hre).2,
    (integrableOn_and_integral_imagPart hre).2, Complex.ofReal_zero, zero_mul, sub_zero]
  apply Complex.ext
  · simp; field_simp [Real.pi_ne_zero]
  · simp [scalarSign_im]

end ScalarImproperIntegral

/-! ### Matrix improper integral representation (Section 1, Eq. (3)) -/

section MatrixImproperIntegral

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Local `ContinuousENorm` instance on `Matrix n n ℂ` induced by the Frobenius norm. -/
noncomputable local instance instContinuousENormMatrix : ContinuousENorm (Matrix n n ℂ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

private lemma matrix_eq_sum_single (M : Matrix n n ℂ) :
    M = ∑ i : n, ∑ k : n, M i k • Matrix.single i k (1 : ℂ) := by
  ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

private lemma resolventIntegrand_entry {A X : Matrix n n ℂ} {lam : n → ℂ} (hX : IsUnit X)
    (hA : A = X * Matrix.diagonal lam * X⁻¹) (hlam : ∀ j, (lam j).re ≠ 0) (t : ℝ) (i k : n) :
    resolventIntegrand A t i k =
      ∑ j : n, (X i j * X⁻¹ j k) * (lam j / ((t : ℂ) ^ 2 + lam j ^ 2)) := by
  rw [resolventIntegrand_eq_conj_diagonal hX hA hlam t, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal]; ring

private lemma integrableOn_Ioi_zero_resolventIntegrand_entry {A X : Matrix n n ℂ} {lam : n → ℂ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹) (hlam : ∀ j, (lam j).re ≠ 0)
    (i k : n) :
    IntegrableOn (fun t : ℝ ↦ resolventIntegrand A t i k) (Ioi 0) volume := by
  rw [funext fun t ↦ resolventIntegrand_entry hX hA hlam t i k]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (integrableOn_Ioi_zero_div_ofReal_sq_add_sq (hlam j)).const_mul _

/-- Integrability of `resolventIntegrand A` on `Set.Ioi (0 : ℝ)` when `A = X * diagonal lam * X⁻¹`
has no purely imaginary eigenvalues. -/
theorem integrableOn_Ioi_zero_resolventIntegrand {A X : Matrix n n ℂ} {lam : n → ℂ} (hX : IsUnit X)
    (hA : A = X * Matrix.diagonal lam * X⁻¹) (hlam : ∀ j, (lam j).re ≠ 0) :
    IntegrableOn (resolventIntegrand A) (Ioi 0) volume := by
  rw [funext fun t ↦ matrix_eq_sum_single (resolventIntegrand A t)]
  exact integrable_finsetSum (Finset.univ : Finset n) fun i _ ↦
    integrable_finsetSum (Finset.univ : Finset n) fun k _ ↦
      (integrableOn_Ioi_zero_resolventIntegrand_entry hX hA hlam i k).smul_const
        (Matrix.single i k (1 : ℂ))

/-- Improper integral representation of the matrix sign function (Eq. (3)):
`((2 / π : ℝ) : ℂ) • ∫ t in Set.Ioi (0 : ℝ), resolventIntegrand A t = matrixSign X lam`. -/
theorem matrixSign_eq_two_div_pi_smul_integral_Ioi {A X : Matrix n n ℂ} {lam : n → ℂ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹) (hlam : ∀ j, (lam j).re ≠ 0) :
    ((2 / Real.pi : ℝ) : ℂ) • ∫ t in Ioi (0 : ℝ), resolventIntegrand A t = matrixSign X lam := by
  rw [funext fun t ↦ matrix_eq_sum_single (resolventIntegrand A t), integral_finsetSum _ fun i _ ↦
    integrable_finsetSum (Finset.univ : Finset n) fun k _ ↦
      (integrableOn_Ioi_zero_resolventIntegrand_entry hX hA hlam i k).smul_const
        (Matrix.single i k (1 : ℂ))]
  have hinner : ∀ i : n,
      (∫ t in Ioi (0 : ℝ), ∑ k : n,
        (resolventIntegrand A t i k) • Matrix.single i k (1 : ℂ)) =
      ∑ k : n, (∫ t in Ioi (0 : ℝ), resolventIntegrand A t i k) • Matrix.single i k (1 : ℂ) := by
    intro i
    rw [integral_finsetSum _ fun k _ ↦
      (integrableOn_Ioi_zero_resolventIntegrand_entry hX hA hlam i k).smul_const
        (Matrix.single i k (1 : ℂ))]
    exact Finset.sum_congr rfl fun k _ ↦ integral_smul_const _ _
  simp_rw [hinner]
  rw [matrix_eq_sum_single (matrixSign X lam), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]
  congr 1
  have hentry_int : (∫ t in Ioi (0 : ℝ), resolventIntegrand A t i k) =
      ∑ j : n, (X i j * X⁻¹ j k) * ∫ t in Ioi (0 : ℝ), lam j / ((t : ℂ) ^ 2 + lam j ^ 2) := by
    rw [funext fun t ↦ resolventIntegrand_entry hX hA hlam t i k, integral_finsetSum _ fun j _ ↦
      (integrableOn_Ioi_zero_div_ofReal_sq_add_sq (hlam j)).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hentry_int, Finset.mul_sum, matrixSign_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal]
  have hscalar : ((2 / Real.pi : ℝ) : ℂ) *
      ∫ t in Ioi (0 : ℝ), lam j / ((t : ℂ) ^ 2 + lam j ^ 2) = scalarSign (lam j) := by
    simpa using integral_Ioi_zero_div_ofReal_sq_add_sq (hlam j)
  calc
    ((2 / Real.pi : ℝ) : ℂ) * ((X i j * X⁻¹ j k) *
        ∫ t in Ioi (0 : ℝ), lam j / ((t : ℂ) ^ 2 + lam j ^ 2))
        = (X i j * X⁻¹ j k) * (((2 / Real.pi : ℝ) : ℂ) *
            ∫ t in Ioi (0 : ℝ), lam j / ((t : ℂ) ^ 2 + lam j ^ 2)) := by ring
    _ = X i j * scalarSign (lam j) * X⁻¹ j k := by rw [hscalar]; ring

end MatrixImproperIntegral

/-! ### Matrix improper integral representation for general Jordan forms (Section 1, Eq. (3)) -/

section JordanImproperIntegral

open scoped Matrix.Norms.Frobenius

/-- Local `ContinuousENorm` instance on `Matrix (Fin m) (Fin m) ℂ` induced by the Frobenius
norm. -/
noncomputable local instance instContinuousENormMatrixJordan {m : ℕ} :
    ContinuousENorm (Matrix (Fin m) (Fin m) ℂ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

private lemma integrableOn_inv_sq_add_sq_Ioi {c r : ℝ} (hr : r ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ ((t - c) ^ 2 + r ^ 2)⁻¹) (Ioi 0) volume := by
  have hrpos : 0 < |r| := abs_pos.mpr hr
  let g : ℝ → ℝ := fun t ↦ |r| / ((t - c) ^ 2 + r ^ 2)
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ Real.arctan ((s - c) / |r|)) (g t) t := fun t _ ↦ by
    have hd := (Real.hasDerivAt_arctan_div hrpos.ne' (t - c)).comp t
      ((hasDerivAt_id' t).sub_const c)
    refine hd.congr_deriv ?_
    dsimp only [Function.comp_def, g]
    have hden : (t - c) ^ 2 + r ^ 2 ≠ 0 := by positivity
    rw [sq_abs]; field_simp [hrpos.ne', hden]
  have hlim : Tendsto (fun s : ℝ ↦ Real.arctan ((s - c) / |r|)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_atTop_add_const_right atTop (-c) tendsto_id).atTop_div_const hrpos)
  have hint_g : IntegrableOn g (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ by dsimp [g]; positivity) hlim
  have hmul : IntegrableOn (fun t : ℝ ↦ |r|⁻¹ * g t) (Ioi 0) volume :=
    hint_g.const_mul |r|⁻¹
  refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp [g]
  field_simp [hrpos.ne']

private lemma hasDerivAt_ofReal_mul_sub {lam a : ℂ} (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * (s : ℂ) - lam) a t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasDerivAt
  simpa using ((h1.const_mul a).sub_const lam)

private lemma integrableOn_and_integral_Ioi_zero_jordanSuperdiag
    {lam : ℂ} (hre : lam.re ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun t : ℝ ↦ ((-Complex.I * (t : ℂ) - lam) ^ (m + 1))⁻¹ +
      ((Complex.I * (t : ℂ) - lam) ^ (m + 1))⁻¹) (Ioi 0) volume ∧
    (∫ t in Ioi (0 : ℝ), ((-Complex.I * (t : ℂ) - lam) ^ (m + 1))⁻¹ +
      ((Complex.I * (t : ℂ) - lam) ^ (m + 1))⁻¹) = 0 := by
  let u : ℝ → ℂ := fun t ↦ -Complex.I * (t : ℂ) - lam
  let v : ℝ → ℂ := fun t ↦ Complex.I * (t : ℂ) - lam
  have hu_ne : ∀ t : ℝ, u t ≠ 0 := fun t h ↦ by
    have hre0 : (u t).re = 0 := by rw [h]; simp
    simp only [u, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_self,
      zero_sub] at hre0
    exact hre (by linarith)
  have hv_ne : ∀ t : ℝ, v t ≠ 0 := fun t h ↦ by
    have hre0 : (v t).re = 0 := by rw [h]; simp
    simp only [v, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, zero_sub] at hre0
    exact hre (by linarith)
  have hu_norm_sq : ∀ t : ℝ, ‖u t‖ ^ 2 = (t + lam.im) ^ 2 + lam.re ^ 2 := fun t ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [u]; ring
  have hv_norm_sq : ∀ t : ℝ, ‖v t‖ ^ 2 = (t - lam.im) ^ 2 + lam.re ^ 2 := fun t ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [v]; ring
  have hre_pos : 0 < |lam.re| := abs_pos.mpr hre
  have hu_ge_re : ∀ t : ℝ, |lam.re| ≤ ‖u t‖ := fun t ↦ by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, Real.sqrt_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    rw [hu_norm_sq]; linarith [sq_nonneg (t + lam.im)]
  have hv_ge_re : ∀ t : ℝ, |lam.re| ≤ ‖v t‖ := fun t ↦ by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, Real.sqrt_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    rw [hv_norm_sq]; linarith [sq_nonneg (t - lam.im)]
  have hint_u : IntegrableOn (fun t : ℝ ↦ (u t ^ (m + 1))⁻¹) (Ioi 0) volume := by
    have hdom := (integrableOn_inv_sq_add_sq_Ioi (c := -lam.im) hre).const_mul
      ((|lam.re| ^ (m - 1))⁻¹)
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.inv₀ (Continuous.pow ?_ (m + 1)) (fun t ↦ pow_ne_zero _ (hu_ne t))
      exact (continuous_const.mul Complex.continuous_ofReal).sub continuous_const
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [norm_inv, norm_pow, show m + 1 = (m - 1) + 2 by omega, pow_add]
      have hpow_le : |lam.re| ^ (m - 1) * ((t + lam.im) ^ 2 + lam.re ^ 2) ≤
          ‖u t‖ ^ (m - 1) * ‖u t‖ ^ 2 := by
        refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hu_ge_re t) _)
          (le_of_eq (hu_norm_sq t).symm) (by positivity) (by positivity)
      have hden_pos : 0 < |lam.re| ^ (m - 1) * ((t + lam.im) ^ 2 + lam.re ^ 2) := by positivity
      calc
        (‖u t‖ ^ (m - 1) * ‖u t‖ ^ 2)⁻¹
            ≤ (|lam.re| ^ (m - 1) * ((t + lam.im) ^ 2 + lam.re ^ 2))⁻¹ :=
          inv_anti₀ hden_pos hpow_le
        _ = (|lam.re| ^ (m - 1))⁻¹ * ((t - -lam.im) ^ 2 + lam.re ^ 2)⁻¹ := by
          rw [mul_inv]; ring
  have hint_v : IntegrableOn (fun t : ℝ ↦ (v t ^ (m + 1))⁻¹) (Ioi 0) volume := by
    have hdom := (integrableOn_inv_sq_add_sq_Ioi (c := lam.im) hre).const_mul
      ((|lam.re| ^ (m - 1))⁻¹)
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.inv₀ (Continuous.pow ?_ (m + 1)) (fun t ↦ pow_ne_zero _ (hv_ne t))
      exact (continuous_const.mul Complex.continuous_ofReal).sub continuous_const
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [norm_inv, norm_pow, show m + 1 = (m - 1) + 2 by omega, pow_add]
      have hpow_le : |lam.re| ^ (m - 1) * ((t - lam.im) ^ 2 + lam.re ^ 2) ≤
          ‖v t‖ ^ (m - 1) * ‖v t‖ ^ 2 := by
        refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hv_ge_re t) _)
          (le_of_eq (hv_norm_sq t).symm) (by positivity) (by positivity)
      have hden_pos : 0 < |lam.re| ^ (m - 1) * ((t - lam.im) ^ 2 + lam.re ^ 2) := by positivity
      calc
        (‖v t‖ ^ (m - 1) * ‖v t‖ ^ 2)⁻¹
            ≤ (|lam.re| ^ (m - 1) * ((t - lam.im) ^ 2 + lam.re ^ 2))⁻¹ :=
          inv_anti₀ hden_pos hpow_le
        _ = (|lam.re| ^ (m - 1))⁻¹ * ((t - lam.im) ^ 2 + lam.re ^ 2)⁻¹ := by
          rw [mul_inv]
  have hint : IntegrableOn (fun t : ℝ ↦ (u t ^ (m + 1))⁻¹ + (v t ^ (m + 1))⁻¹) (Ioi 0) volume :=
    hint_u.add hint_v
  refine ⟨hint, ?_⟩
  let c : ℂ := -(Complex.I / (m : ℂ))
  let F : ℝ → ℂ := fun t ↦ c * ((u t ^ m)⁻¹ - (v t ^ m)⁻¹)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F ((u t ^ (m + 1))⁻¹ + (v t ^ (m + 1))⁻¹) t := fun t _ ↦ by
    have hdu : HasDerivAt u (-Complex.I) t := hasDerivAt_ofReal_mul_sub t
    have hdv : HasDerivAt v Complex.I t := hasDerivAt_ofReal_mul_sub t
    have hzu := (hasDerivAt_zpow (-(m : ℤ)) (u t) (Or.inl (hu_ne t))).comp t hdu
    have hzv := (hasDerivAt_zpow (-(m : ℤ)) (v t) (Or.inl (hv_ne t))).comp t hdv
    have hz_eq_u : (fun s : ℝ ↦ u s ^ (-(m : ℤ))) = (fun s : ℝ ↦ (u s ^ m)⁻¹) := by
      ext s; rw [zpow_neg, zpow_natCast]
    have hz_eq_v : (fun s : ℝ ↦ v s ^ (-(m : ℤ))) = (fun s : ℝ ↦ (v s ^ m)⁻¹) := by
      ext s; rw [zpow_neg, zpow_natCast]
    rw [show ((fun x : ℂ ↦ x ^ (-(m : ℤ))) ∘ u) = fun s : ℝ ↦ (u s ^ m)⁻¹ from hz_eq_u] at hzu
    rw [show ((fun x : ℂ ↦ x ^ (-(m : ℤ))) ∘ v) = fun s : ℝ ↦ (v s ^ m)⁻¹ from hz_eq_v] at hzv
    refine ((hzu.sub hzv).const_mul c).congr_deriv ?_
    have hexp_u : u t ^ (-(m : ℤ) - 1) = (u t ^ (m + 1))⁻¹ := by
      rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have hexp_v : v t ^ (-(m : ℤ) - 1) = (v t ^ (m + 1))⁻¹ := by
      rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [hexp_u, hexp_v]
    dsimp [c]
    have hu_pow : u t ^ (m + 1) ≠ 0 := pow_ne_zero _ (hu_ne t)
    have hv_pow : v t ^ (m + 1) ≠ 0 := pow_ne_zero _ (hv_ne t)
    field_simp [hm_ne, hu_pow, hv_pow]
    simp only [Int.cast_neg, Int.cast_natCast]
    rw [Complex.I_sq]
    ring
  have hF0 : F 0 = 0 := by
    simp [F, u, v]
  have hu_lim : Tendsto (fun t : ℝ ↦ (u t ^ m)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖(u t ^ m)⁻¹‖) = (fun t : ℝ ↦ (‖u t‖⁻¹) ^ m) := by
      ext t; rw [norm_inv, norm_pow, inv_pow]
    rw [hnorm]
    have hnorm_atTop : Tendsto (fun t : ℝ ↦ ‖u t‖) atTop atTop := by
      refine tendsto_atTop_mono (fun t ↦ ?_)
        (tendsto_atTop_add_const_right atTop lam.im tendsto_id)
      have h1 : t + lam.im ≤ |t + lam.im| := le_abs_self _
      have h2 : |t + lam.im| ≤ ‖u t‖ := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, Real.sqrt_le_iff]
        refine ⟨norm_nonneg _, ?_⟩
        rw [hu_norm_sq]; linarith [sq_nonneg lam.re]
      exact h1.trans h2
    have hinv_zero : Tendsto (fun t : ℝ ↦ ‖u t‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnorm_atTop
    simpa [zero_pow (by omega : m ≠ 0)] using hinv_zero.pow m
  have hv_lim : Tendsto (fun t : ℝ ↦ (v t ^ m)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖(v t ^ m)⁻¹‖) = (fun t : ℝ ↦ (‖v t‖⁻¹) ^ m) := by
      ext t; rw [norm_inv, norm_pow, inv_pow]
    rw [hnorm]
    have hnorm_atTop : Tendsto (fun t : ℝ ↦ ‖v t‖) atTop atTop := by
      refine tendsto_atTop_mono (fun t ↦ ?_)
        (tendsto_atTop_add_const_right atTop (-lam.im) tendsto_id)
      have h1 : t - lam.im ≤ |t - lam.im| := le_abs_self _
      have h2 : |t - lam.im| ≤ ‖v t‖ := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, Real.sqrt_le_iff]
        refine ⟨norm_nonneg _, ?_⟩
        rw [hv_norm_sq]; linarith [sq_nonneg lam.re]
      dsimp only [id]
      linarith
    have hinv_zero : Tendsto (fun t : ℝ ↦ ‖v t‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnorm_atTop
    simpa [zero_pow (by omega : m ≠ 0)] using hinv_zero.pow m
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using ((hu_lim.sub hv_lim).const_mul c)
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  dsimp only [u, v] at heval
  simpa [hF0] using heval

private lemma notMem_range_I_mul_of_re_ne_zero {r : ℕ} {μ : Fin r → ℂ}
    (hμ : ∀ b, (μ b).re ≠ 0) (a : ℝ) :
    (Complex.I * (a : ℂ)) ∉ Set.range μ := by
  rintro ⟨b, hb⟩
  apply hμ b
  have := congrArg Complex.re hb
  simpa using this

private lemma resolventIntegrand_jordanMatrix_eq {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (hμ : ∀ b, (μ b).re ≠ 0) (t : ℝ) :
    resolventIntegrand (Matrix.jordanMatrix μ s e) t =
      -(1 / 2 : ℂ) •
        (Matrix.jordanMatrixResolvent μ s e (-Complex.I * (t : ℂ)) +
          Matrix.jordanMatrixResolvent μ s e (Complex.I * (t : ℂ))) := by
  let J : Matrix (Fin m) (Fin m) ℂ := Matrix.jordanMatrix μ s e
  let M_minus : Matrix (Fin m) (Fin m) ℂ := (-Complex.I * (t : ℂ)) • 1 - J
  let M_plus : Matrix (Fin m) (Fin m) ℂ := (Complex.I * (t : ℂ)) • 1 - J
  let R_minus : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.jordanMatrixResolvent μ s e (-Complex.I * (t : ℂ))
  let R_plus : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.jordanMatrixResolvent μ s e (Complex.I * (t : ℂ))
  have hnot_minus : (-Complex.I * (t : ℂ)) ∉ Set.range μ := by
    simpa using notMem_range_I_mul_of_re_ne_zero hμ (-t)
  have hnot_plus : (Complex.I * (t : ℂ)) ∉ Set.range μ :=
    notMem_range_I_mul_of_re_ne_zero hμ t
  have hMR_minus : M_minus * R_minus = 1 :=
    Matrix.sub_jordanMatrix_mul_jordanMatrixResolvent μ s e hnot_minus
  have hMR_plus : M_plus * R_plus = 1 :=
    Matrix.sub_jordanMatrix_mul_jordanMatrixResolvent μ s e hnot_plus
  have hRM_minus : R_minus * M_minus = 1 :=
    Matrix.jordanMatrixResolvent_mul_sub_jordanMatrix μ s e hnot_minus
  have hRM_plus : R_plus * M_plus = 1 :=
    Matrix.jordanMatrixResolvent_mul_sub_jordanMatrix μ s e hnot_plus
  have hcomm_M : M_minus * M_plus = M_plus * M_minus := by
    ext i j
    simp only [M_minus, M_plus, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  have hB_eq : (t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2 = M_minus * M_plus := by
    ext i j
    simp only [M_minus, M_plus, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, sq]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; ring_nf; rw [Complex.I_sq]; ring
    · simp only [hij, ↓reduceIte]; ring
  have hB_inv_mul : ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2)⁻¹ *
      ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2) = 1 := by
    have hleft : (R_plus * R_minus) * (M_minus * M_plus) = 1 := by
      calc
        (R_plus * R_minus) * (M_minus * M_plus)
            = R_plus * (R_minus * M_minus) * M_plus := by simp only [Matrix.mul_assoc]
        _ = R_plus * M_plus := by rw [hRM_minus, Matrix.mul_one]
        _ = 1 := hRM_plus
    have hright : (M_minus * M_plus) * (R_plus * R_minus) = 1 := by
      calc
        (M_minus * M_plus) * (R_plus * R_minus)
            = M_minus * (M_plus * R_plus) * R_minus := by simp only [Matrix.mul_assoc]
        _ = M_minus * R_minus := by rw [hMR_plus, Matrix.mul_one]
        _ = 1 := hMR_minus
    rw [hB_eq, Matrix.inv_eq_right_inv hright]
    exact hleft
  have hB_Y : ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2) *
      (-(1 / 2 : ℂ) • (R_minus + R_plus)) = J := by
    rw [Matrix.mul_smul, hB_eq, Matrix.mul_add]
    have h1 : (M_minus * M_plus) * R_minus = M_plus := by
      rw [hcomm_M, Matrix.mul_assoc, hMR_minus, Matrix.mul_one]
    have h2 : (M_minus * M_plus) * R_plus = M_minus := by
      rw [Matrix.mul_assoc, hMR_plus, Matrix.mul_one]
    rw [h1, h2]
    have hsum : M_plus + M_minus = (-2 : ℂ) • J := by
      dsimp [M_plus, M_minus]
      ext i j; simp; ring
    rw [hsum, smul_smul]
    norm_num
  rw [resolventIntegrand_def]
  calc
    ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2)⁻¹ * J
        = ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2)⁻¹ *
            (((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2) *
              (-(1 / 2 : ℂ) • (R_minus + R_plus))) := by rw [hB_Y]
    _ = (((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2)⁻¹ *
            ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2)) *
            (-(1 / 2 : ℂ) • (R_minus + R_plus)) := by simp only [Matrix.mul_assoc]
    _ = -(1 / 2 : ℂ) • (R_minus + R_plus) := by rw [hB_inv_mul, Matrix.one_mul]

private lemma resolventIntegrand_conj_jordanMatrix {r m : ℕ} {A X : Matrix (Fin m) (Fin m) ℂ}
    {μ : Fin r → ℂ} {s : Fin r → ℕ} {e : (Σ b : Fin r, Fin (s b)) ≃ Fin m}
    (hX : IsUnit X) (hA : A = X * Matrix.jordanMatrix μ s e * X⁻¹)
    (hμ : ∀ b, (μ b).re ≠ 0) (t : ℝ) :
    resolventIntegrand A t =
      X * resolventIntegrand (Matrix.jordanMatrix μ s e) t * X⁻¹ := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  let J := Matrix.jordanMatrix μ s e
  let M_minus : Matrix (Fin m) (Fin m) ℂ := (-Complex.I * (t : ℂ)) • 1 - J
  let M_plus : Matrix (Fin m) (Fin m) ℂ := (Complex.I * (t : ℂ)) • 1 - J
  let R_minus := Matrix.jordanMatrixResolvent μ s e (-Complex.I * (t : ℂ))
  let R_plus := Matrix.jordanMatrixResolvent μ s e (Complex.I * (t : ℂ))
  have hnot_minus : (-Complex.I * (t : ℂ)) ∉ Set.range μ := by
    simpa using notMem_range_I_mul_of_re_ne_zero hμ (-t)
  have hnot_plus : (Complex.I * (t : ℂ)) ∉ Set.range μ :=
    notMem_range_I_mul_of_re_ne_zero hμ t
  have hB_eq : (t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2 = M_minus * M_plus := by
    ext i j
    simp only [M_minus, M_plus, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, sq]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; ring_nf; rw [Complex.I_sq]; ring
    · simp only [hij, ↓reduceIte]; ring
  have hBJ_right : ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2) *
      (R_plus * R_minus) = 1 := by
    rw [hB_eq, Matrix.mul_assoc]
    have h1 : M_plus * (R_plus * R_minus) = R_minus := by
      rw [← Matrix.mul_assoc,
        Matrix.sub_jordanMatrix_mul_jordanMatrixResolvent μ s e hnot_plus, Matrix.one_mul]
    rw [h1, Matrix.sub_jordanMatrix_mul_jordanMatrixResolvent μ s e hnot_minus]
  have hBJ_inv : ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2)⁻¹ =
      R_plus * R_minus :=
    Matrix.inv_eq_right_inv hBJ_right
  have hBA_eq : (t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + A ^ 2 =
      X * ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2) * X⁻¹ := by
    have hA2 : A ^ 2 = X * (J ^ 2) * X⁻¹ := by
      rw [sq, hA, conj_mul_conj hX, ← sq]
    have h1 : (t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) =
        X * ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ)) * X⁻¹ := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv X hdet]
    conv_lhs => rw [hA2, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
  have hBA_inv : ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + A ^ 2)⁻¹ =
      X * ((t : ℂ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + J ^ 2)⁻¹ * X⁻¹ := by
    rw [hBA_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [conj_mul_conj hX, hBJ_inv, hBJ_right, Matrix.mul_one, Matrix.mul_nonsing_inv X hdet]
  rw [resolventIntegrand_def, resolventIntegrand_def, hBA_inv, hA, conj_mul_conj hX]

private lemma integrableOn_and_integral_Ioi_zero_resolventIntegrand_jordanMatrix_entry
    {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m)
    (hμ : ∀ b, (μ b).re ≠ 0) (a c : Fin m) :
    IntegrableOn (fun t : ℝ ↦ resolventIntegrand (Matrix.jordanMatrix μ s e) t a c)
      (Ioi 0) volume ∧
    ((2 / Real.pi : ℝ) : ℂ) *
      (∫ t in Ioi (0 : ℝ), resolventIntegrand (Matrix.jordanMatrix μ s e) t a c) =
      if a = c then scalarSign (μ (e.symm a).1) else 0 := by
  have heq : (fun t : ℝ ↦ resolventIntegrand (Matrix.jordanMatrix μ s e) t a c) =
      fun t : ℝ ↦ -(1 / 2 : ℂ) *
        (Matrix.jordanMatrixResolvent μ s e (-Complex.I * (t : ℂ)) a c +
          Matrix.jordanMatrixResolvent μ s e (Complex.I * (t : ℂ)) a c) := by
    ext t
    rw [resolventIntegrand_jordanMatrix_eq μ s e hμ t]
    simp [Matrix.smul_apply, Matrix.add_apply]
  rw [heq]
  by_cases hblk : (e.symm a).1 = (e.symm c).1
  · let b : Fin r := (e.symm a).1
    let p : Fin (s b) := (e.symm a).2
    let q : Fin (s b) := Fin.cast (congrArg s hblk.symm) (e.symm c).2
    by_cases hpq : p.1 ≤ q.1
    · by_cases heq_pq : p.1 = q.1
      · have hac : a = c := by
          apply e.symm.injective
          exact Sigma.ext hblk (Fin.heq_ext_iff (congrArg s hblk) |>.mpr heq_pq)
        subst hac
        have hfn : (fun t : ℝ ↦ -(1 / 2 : ℂ) *
            (Matrix.jordanMatrixResolvent μ s e (-Complex.I * (t : ℂ)) a a +
              Matrix.jordanMatrixResolvent μ s e (Complex.I * (t : ℂ)) a a)) =
            fun t : ℝ ↦ μ b / ((t : ℂ) ^ 2 + μ b ^ 2) := by
          ext t
          simp only [Matrix.jordanMatrixResolvent_apply, Matrix.jordanBlockResolvent_apply]
          have h1 : (-(Complex.I * (t : ℂ)) - μ (e.symm a).1) ≠ 0 := fun h ↦ by
            have hre0 : (-(Complex.I * (t : ℂ)) - μ (e.symm a).1).re = 0 := by rw [h]; simp
            simp at hre0; exact hμ (e.symm a).1 (by linarith)
          have h2 : (Complex.I * (t : ℂ) - μ (e.symm a).1) ≠ 0 := fun h ↦ by
            have hre0 : (Complex.I * (t : ℂ) - μ (e.symm a).1).re = 0 := by rw [h]; simp
            simp at hre0; exact hμ (e.symm a).1 (by linarith)
          have h3 : (t : ℂ) ^ 2 + μ (e.symm a).1 ^ 2 ≠ 0 := by
            intro h
            have hfac : (t : ℂ) ^ 2 + μ (e.symm a).1 ^ 2 =
                (-(Complex.I * (t : ℂ)) - μ (e.symm a).1) *
                  (Complex.I * (t : ℂ) - μ (e.symm a).1) := by
              ring_nf; rw [Complex.I_sq]; ring
            rw [hfac, mul_eq_zero] at h
            exact h.elim h1 h2
          dsimp only [b]
          simp only [Fin.val_cast]
          split_ifs
          · simp only [Nat.sub_self, zero_add, pow_one]
            field_simp [h1, h2, h3]
            ring_nf; rw [Complex.I_sq]; ring
          all_goals simp_all
        rw [hfn]
        refine ⟨integrableOn_Ioi_zero_div_ofReal_sq_add_sq (hμ b), ?_⟩
        simpa using integral_Ioi_zero_div_ofReal_sq_add_sq (hμ b)
      · have hac : a ≠ c := fun h ↦ by subst h; exact heq_pq rfl
        let k : ℕ := q.1 - p.1
        have hk : 1 ≤ k := by omega
        have hfn : (fun t : ℝ ↦ -(1 / 2 : ℂ) *
            (Matrix.jordanMatrixResolvent μ s e (-Complex.I * (t : ℂ)) a c +
              Matrix.jordanMatrixResolvent μ s e (Complex.I * (t : ℂ)) a c)) =
            fun t : ℝ ↦ -(1 / 2 : ℂ) *
              (((-Complex.I * (t : ℂ) - μ b) ^ (k + 1))⁻¹ +
                ((Complex.I * (t : ℂ) - μ b) ^ (k + 1))⁻¹) := by
          ext t
          simp only [Matrix.jordanMatrixResolvent_apply, Matrix.jordanBlockResolvent_apply]
          split_ifs
          simp only [Fin.val_cast]; rfl
        rw [hfn, ite_eq_right_iff.mpr fun h ↦ False.elim (hac h)]
        have hsd := integrableOn_and_integral_Ioi_zero_jordanSuperdiag (hμ b) hk
        refine ⟨hsd.1.const_mul _, ?_⟩
        rw [integral_const_mul, hsd.2, mul_zero, mul_zero]
    · have hac : a ≠ c := fun h ↦ by subst h; exact hpq le_rfl
      have hfn : (fun t : ℝ ↦ -(1 / 2 : ℂ) *
          (Matrix.jordanMatrixResolvent μ s e (-Complex.I * (t : ℂ)) a c +
            Matrix.jordanMatrixResolvent μ s e (Complex.I * (t : ℂ)) a c)) = 0 := by
        ext t
        simp only [Matrix.jordanMatrixResolvent_apply, Matrix.jordanBlockResolvent_apply,
          Fin.val_cast]
        split_ifs <;> simp_all [p, q]
      rw [hfn, ite_eq_right_iff.mpr fun h ↦ False.elim (hac h)]
      exact ⟨integrableOn_zero, by simp⟩
  · have hac : a ≠ c := fun h ↦ by subst h; exact hblk rfl
    have hfn : (fun t : ℝ ↦ -(1 / 2 : ℂ) *
        (Matrix.jordanMatrixResolvent μ s e (-Complex.I * (t : ℂ)) a c +
          Matrix.jordanMatrixResolvent μ s e (Complex.I * (t : ℂ)) a c)) = 0 := by
      ext t
      simp [Matrix.jordanMatrixResolvent_apply, hblk]
    rw [hfn, ite_eq_right_iff.mpr fun h ↦ False.elim (hac h)]
    exact ⟨integrableOn_zero, by simp⟩

private lemma resolventIntegrand_conj_entry {r m : ℕ} {A X : Matrix (Fin m) (Fin m) ℂ}
    {μ : Fin r → ℂ} {s : Fin r → ℕ} {e : (Σ b : Fin r, Fin (s b)) ≃ Fin m}
    (hX : IsUnit X) (hA : A = X * Matrix.jordanMatrix μ s e * X⁻¹)
    (hμ : ∀ b, (μ b).re ≠ 0) (t : ℝ) (i k : Fin m) :
    resolventIntegrand A t i k =
      ∑ a : Fin m, ∑ c : Fin m,
        (X i a * X⁻¹ c k) * resolventIntegrand (Matrix.jordanMatrix μ s e) t a c := by
  rw [resolventIntegrand_conj_jordanMatrix hX hA hμ t, Matrix.mul_apply]
  calc
    ∑ c : Fin m, (X * resolventIntegrand (Matrix.jordanMatrix μ s e) t) i c * X⁻¹ c k
        = ∑ c : Fin m, ∑ a : Fin m,
            (X i a * resolventIntegrand (Matrix.jordanMatrix μ s e) t a c) * X⁻¹ c k := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
    _ = ∑ a : Fin m, ∑ c : Fin m,
          (X i a * X⁻¹ c k) * resolventIntegrand (Matrix.jordanMatrix μ s e) t a c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma integrableOn_Ioi_zero_resolventIntegrand_of_jordan_entry
    {r m : ℕ} {A X : Matrix (Fin m) (Fin m) ℂ}
    {μ : Fin r → ℂ} {s : Fin r → ℕ} {e : (Σ b : Fin r, Fin (s b)) ≃ Fin m}
    (hX : IsUnit X) (hA : A = X * Matrix.jordanMatrix μ s e * X⁻¹)
    (hμ : ∀ b, (μ b).re ≠ 0) (i k : Fin m) :
    IntegrableOn (fun t : ℝ ↦ resolventIntegrand A t i k) (Ioi 0) volume := by
  rw [funext fun t ↦ resolventIntegrand_conj_entry hX hA hμ t i k]
  exact integrable_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun c _ ↦
      (integrableOn_and_integral_Ioi_zero_resolventIntegrand_jordanMatrix_entry
        μ s e hμ a c).1.const_mul _

/-- Integrability of `resolventIntegrand A` on `Set.Ioi (0 : ℝ)` for any matrix
`A = X * Matrix.jordanMatrix μ s e * X⁻¹` with no purely imaginary eigenvalues. -/
theorem integrableOn_Ioi_zero_resolventIntegrand_of_jordan
    {r m : ℕ} {A X : Matrix (Fin m) (Fin m) ℂ}
    {μ : Fin r → ℂ} {s : Fin r → ℕ} {e : (Σ b : Fin r, Fin (s b)) ≃ Fin m}
    (hX : IsUnit X) (hA : A = X * Matrix.jordanMatrix μ s e * X⁻¹)
    (hμ : ∀ b, (μ b).re ≠ 0) :
    IntegrableOn (resolventIntegrand A) (Ioi 0) volume := by
  rw [funext fun t ↦ matrix_eq_sum_single (resolventIntegrand A t)]
  exact integrable_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦
    integrable_finsetSum (Finset.univ : Finset (Fin m)) fun k _ ↦
      (integrableOn_Ioi_zero_resolventIntegrand_of_jordan_entry hX hA hμ i k).smul_const
        (Matrix.single i k (1 : ℂ))

/-- General improper integral representation of the matrix sign function (Section 1, Eq. (3))
for arbitrary Jordan decompositions `A = X * Matrix.jordanMatrix μ s e * X⁻¹` with no purely
imaginary eigenvalues:
`((2 / π : ℝ) : ℂ) • ∫ t in Set.Ioi (0 : ℝ), resolventIntegrand A t = jordanMatrixSign X μ s e`. -/
theorem jordanMatrixSign_eq_two_div_pi_smul_integral_Ioi
    {r m : ℕ} {A X : Matrix (Fin m) (Fin m) ℂ}
    {μ : Fin r → ℂ} {s : Fin r → ℕ} {e : (Σ b : Fin r, Fin (s b)) ≃ Fin m}
    (hX : IsUnit X) (hA : A = X * Matrix.jordanMatrix μ s e * X⁻¹)
    (hμ : ∀ b, (μ b).re ≠ 0) :
    ((2 / Real.pi : ℝ) : ℂ) • ∫ t in Ioi (0 : ℝ), resolventIntegrand A t =
      jordanMatrixSign X μ s e := by
  rw [funext fun t ↦ matrix_eq_sum_single (resolventIntegrand A t), integral_finsetSum _ fun i _ ↦
    integrable_finsetSum (Finset.univ : Finset (Fin m)) fun k _ ↦
      (integrableOn_Ioi_zero_resolventIntegrand_of_jordan_entry hX hA hμ i k).smul_const
        (Matrix.single i k (1 : ℂ))]
  have hinner : ∀ i : Fin m,
      (∫ t in Ioi (0 : ℝ), ∑ k : Fin m,
        (resolventIntegrand A t i k) • Matrix.single i k (1 : ℂ)) =
      ∑ k : Fin m,
        (∫ t in Ioi (0 : ℝ), resolventIntegrand A t i k) • Matrix.single i k (1 : ℂ) := by
    intro i
    rw [integral_finsetSum _ fun k _ ↦
      (integrableOn_Ioi_zero_resolventIntegrand_of_jordan_entry hX hA hμ i k).smul_const
        (Matrix.single i k (1 : ℂ))]
    exact Finset.sum_congr rfl fun k _ ↦ integral_smul_const _ _
  simp_rw [hinner]
  rw [matrix_eq_sum_single (jordanMatrixSign X μ s e), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]
  congr 1
  have hentry_int : (∫ t in Ioi (0 : ℝ), resolventIntegrand A t i k) =
      ∑ a : Fin m, ∑ c : Fin m, (X i a * X⁻¹ c k) *
        ∫ t in Ioi (0 : ℝ), resolventIntegrand (Matrix.jordanMatrix μ s e) t a c := by
    rw [funext fun t ↦ resolventIntegrand_conj_entry hX hA hμ t i k,
      integral_finsetSum _ fun a _ ↦
        integrable_finsetSum Finset.univ fun c _ ↦
          (integrableOn_and_integral_Ioi_zero_resolventIntegrand_jordanMatrix_entry
            μ s e hμ a c).1.const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦
      (integrableOn_and_integral_Ioi_zero_resolventIntegrand_jordanMatrix_entry
        μ s e hμ a c).1.const_mul _]
    exact Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _
  rw [hentry_int, Finset.mul_sum, jordanMatrixSign_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Matrix.mul_diagonal]
  calc
    ∑ c : Fin m, ((2 / Real.pi : ℝ) : ℂ) * ((X i a * X⁻¹ c k) *
        ∫ t in Ioi (0 : ℝ), resolventIntegrand (Matrix.jordanMatrix μ s e) t a c)
        = ∑ c : Fin m, (X i a * X⁻¹ c k) * (((2 / Real.pi : ℝ) : ℂ) *
            ∫ t in Ioi (0 : ℝ), resolventIntegrand (Matrix.jordanMatrix μ s e) t a c) := by
          refine Finset.sum_congr rfl fun c _ ↦ by ring
    _ = ∑ c : Fin m, (X i a * X⁻¹ c k) *
          (if a = c then scalarSign (μ (e.symm a).1) else 0) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [(integrableOn_and_integral_Ioi_zero_resolventIntegrand_jordanMatrix_entry
          μ s e hμ a c).2]
    _ = X i a * scalarSign (μ (e.symm a).1) * X⁻¹ a k := by
        rw [Finset.sum_eq_single a]
        · simp; ring
        · intro c _ hca; simp [hca.symm]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Independence of `jordanMatrixSign` from the choice of Jordan decomposition. -/
theorem jordanMatrixSign_eq_of_conj_jordanMatrix_eq
    {r₁ r₂ m : ℕ} {X₁ X₂ : Matrix (Fin m) (Fin m) ℂ}
    {μ₁ : Fin r₁ → ℂ} {μ₂ : Fin r₂ → ℂ} {s₁ : Fin r₁ → ℕ} {s₂ : Fin r₂ → ℕ}
    {e₁ : (Σ b : Fin r₁, Fin (s₁ b)) ≃ Fin m} {e₂ : (Σ b : Fin r₂, Fin (s₂ b)) ≃ Fin m}
    (hX₁ : IsUnit X₁) (hX₂ : IsUnit X₂)
    (heq : X₁ * Matrix.jordanMatrix μ₁ s₁ e₁ * X₁⁻¹ =
      X₂ * Matrix.jordanMatrix μ₂ s₂ e₂ * X₂⁻¹)
    (hμ₁ : ∀ b, (μ₁ b).re ≠ 0) (hμ₂ : ∀ b, (μ₂ b).re ≠ 0) :
    jordanMatrixSign X₁ μ₁ s₁ e₁ = jordanMatrixSign X₂ μ₂ s₂ e₂ := by
  rw [← jordanMatrixSign_eq_two_div_pi_smul_integral_Ioi hX₁ rfl hμ₁,
    ← jordanMatrixSign_eq_two_div_pi_smul_integral_Ioi hX₂ heq hμ₂]

/-- Concrete non-diagonalizable `2 × 2` Jordan block witness `J = Matrix.jordanBlock 1 2`
verifying `jordanMatrixSign` and its Eq. (3) integral representation. -/
theorem exists_jordanBlock_fin_two_matrixSign_witness :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 1 → ℂ) (s : Fin 1 → ℕ)
      (e : (Σ b : Fin 1, Fin (s b)) ≃ Fin 2),
      J = Matrix.jordanBlock 1 2 ∧
      J = 1 * Matrix.jordanMatrix μ s e * (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ ∧
      (∀ b, (μ b).re ≠ 0) ∧
      jordanMatrixSign 1 μ s e = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ((2 / Real.pi : ℝ) : ℂ) • ∫ t in Ioi (0 : ℝ), resolventIntegrand J t =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let μ : Fin 1 → ℂ := fun _ ↦ 1
  let s : Fin 1 → ℕ := fun _ ↦ 2
  let e : (Σ b : Fin 1, Fin (s b)) ≃ Fin 2 :=
    { toFun := fun ⟨_, j⟩ ↦ j
      invFun := fun j ↦ ⟨0, j⟩
      left_inv := fun ⟨b, j⟩ ↦ by fin_cases b; rfl
      right_inv := fun _ ↦ rfl }
  have hJ_eq : Matrix.jordanBlock 1 2 = Matrix.jordanMatrix μ s e := by
    ext i j
    simp [Matrix.jordanMatrix_apply, e, μ, s]
  have hconj : Matrix.jordanBlock 1 2 =
      1 * Matrix.jordanMatrix μ s e * (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
    rw [hJ_eq, Matrix.one_mul, inv_one, Matrix.mul_one]
  have hμ : ∀ b : Fin 1, (μ b).re ≠ 0 := fun _ ↦ by simp [μ]
  have hsign : jordanMatrixSign 1 μ s e = 1 := by
    rw [jordanMatrixSign_def, Matrix.one_mul, inv_one, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [μ, scalarSign_of_re_pos]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hint : ((2 / Real.pi : ℝ) : ℂ) •
      ∫ t in Ioi (0 : ℝ), resolventIntegrand (Matrix.jordanBlock 1 2) t = 1 := by
    rw [jordanMatrixSign_eq_two_div_pi_smul_integral_Ioi isUnit_one hconj hμ, hsign]
  exact ⟨Matrix.jordanBlock 1 2, μ, s, e, rfl, hconj, hμ, hsign, hint⟩

end JordanImproperIntegral

/-! ### Appendix A (Lemmas 1–3) and Section 4 (Eq. (42)) -/

section AuxiliaryBounds

/-- Appendix A, Lemma 1: for `lam : ℂ` with `lam.re ≠ 0`,
`∫ t : ℝ, (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹ = π / (2 * ‖lam‖ ^ 2 * |lam.re|)`. -/
theorem appendix_lemma1 {lam : ℂ} (hre : lam.re ≠ 0) :
    (∫ t : ℝ, (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹) = Real.pi / (2 * ‖lam‖ ^ 2 * |lam.re|) :=
  Real.integral_inv_norm_sq_add_sq hre

/-- Integrability of the biquadratic integrand in Appendix A, Lemma 2 on `(0, ∞)` for `0 < a`
and `-a ^ 2 < c ≤ a ^ 2` (excluding the divergent endpoint `c = -a ^ 2`). -/
theorem appendix_lemma2_integrableOn {a c : ℝ} (ha : 0 < a) (hc_lo : -a ^ 2 < c)
    (hc_hi : c ≤ a ^ 2) :
    IntegrableOn (fun x : ℝ ↦ (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹)
      (Ioi 0) volume := by
  rcases eq_or_lt_of_le hc_hi with rfl | hc_lt
  · have hfn : (fun x : ℝ ↦ (Real.sqrt (x ^ 4 + 2 * a ^ 2 * x ^ 2 + a ^ 4))⁻¹) =
        fun x : ℝ ↦ (‖(x : ℂ) ^ 2 + (a : ℂ) ^ 2‖)⁻¹ := by
      ext x
      have hsq : x ^ 4 + 2 * a ^ 2 * x ^ 2 + a ^ 4 = (x ^ 2 + a ^ 2) ^ 2 := by ring
      have hnorm : ‖(x : ℂ) ^ 2 + (a : ℂ) ^ 2‖ = x ^ 2 + a ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hsq, Real.sqrt_sq (by positivity), hnorm]
    rw [hfn]
    exact Real.integrableOn_Ioi_zero_inv_norm_add_sq (lam := (a : ℂ)) (by simpa using ha.ne')
  · exact Real.integrableOn_Ioi_zero_inv_sqrt_biquadratic ha (abs_lt.mpr ⟨hc_lo, hc_lt⟩)

/-- Appendix A, Lemma 2 (sharp regular range): for `a, c : ℝ` with `0 < a` and `-a ^ 2 < c ≤ a ^ 2`,
`∫ x in Set.Ioi (0 : ℝ), (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹ =`
`a⁻¹ * TauCeti.Real.legendreK (Real.sqrt (a ^ 2 - c) / (a * Real.sqrt 2))`. -/
theorem appendix_lemma2 {a c : ℝ} (ha : 0 < a) (hc_lo : -a ^ 2 < c) (hc_hi : c ≤ a ^ 2) :
    (∫ x in Ioi (0 : ℝ), (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹) =
      a⁻¹ * TauCeti.Real.legendreK (Real.sqrt (a ^ 2 - c) / (a * Real.sqrt 2)) :=
  Real.integral_Ioi_zero_inv_sqrt_biquadratic ha (abs_le.mpr ⟨hc_lo.le, hc_hi⟩)

/-- Singular endpoint non-integrability for Appendix A, Lemma 2: at `c = -a ^ 2`, the
biquadratic integrand `(x ^ 4 - 2 * a ^ 2 * x ^ 2 + a ^ 4)^(-1/2) = |x ^ 2 - a ^ 2|⁻¹` is not
Lebesgue integrable on `(0, ∞)`. -/
theorem appendix_lemma2_not_integrableOn_neg_sq {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun x : ℝ ↦ (Real.sqrt (x ^ 4 + 2 * (-a ^ 2) * x ^ 2 + a ^ 4))⁻¹)
      (Ioi 0) volume := by
  intro hint
  have hsub : Ioo a (a + 1) ⊆ Ioi (0 : ℝ) := fun x hx ↦ ha.trans hx.1
  have hint_Ioo : IntegrableOn
      (fun x : ℝ ↦ (Real.sqrt (x ^ 4 + 2 * (-a ^ 2) * x ^ 2 + a ^ 4))⁻¹)
      (Ioo a (a + 1)) volume := hint.mono_set hsub
  have hlow : IntegrableOn (fun x : ℝ ↦ (2 * a + 1)⁻¹ * (x - a) ^ (-1 : ℝ))
      (Ioo a (a + 1)) volume := by
    refine hint_Ioo.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hfac : x ^ 4 + 2 * (-a ^ 2) * x ^ 2 + a ^ 4 = (x ^ 2 - a ^ 2) ^ 2 := by ring
    have hsq_pos : 0 < x ^ 2 - a ^ 2 := by nlinarith [hx.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg_one, hfac,
      Real.sqrt_sq hsq_pos.le, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have hprod_le : x ^ 2 - a ^ 2 ≤ (x - a) * (2 * a + 1) := by nlinarith [hx.1, hx.2]
    calc
      (x - a)⁻¹ = ((x - a) * (2 * a + 1))⁻¹ * (2 * a + 1) := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity : (2 * a + 1 : ℝ) ≠ 0), mul_one]
      _ ≤ (x ^ 2 - a ^ 2)⁻¹ * (2 * a + 1) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hsq_pos hprod_le) (by positivity)
  have hmul : IntegrableOn (fun x : ℝ ↦ (2 * a + 1) * ((2 * a + 1)⁻¹ * (x - a) ^ (-1 : ℝ)))
      (Ioo a (a + 1)) volume := hlow.const_mul (2 * a + 1)
  have h1 : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (-1 : ℝ)) (Ioo a (a + 1)) volume := by
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    dsimp only
    have hne : (2 * a + 1 : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hint_ab : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (-1 : ℝ)) volume a (a + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr h1
  have hint_01 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 : ℝ)) volume 0 1 := by
    simpa using hint_ab.comp_add_right a
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hint_01
  linarith

/-- Singular endpoint non-integrability for `K(1)` in Appendix A, Lemma 2: at modulus `k = 1`,
the integrand `(1 - sin^2 θ)^(-1/2)` is not interval integrable on `[0, π / 2]`. -/
theorem not_intervalIntegrable_legendreK_one :
    ¬ IntervalIntegrable (fun θ : ℝ ↦ (1 - (1 : ℝ) ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ))
      volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  intro hint
  have hlow : IntegrableOn (fun θ : ℝ ↦ (Real.pi / 2 - θ) ^ (-1 : ℝ))
      (Ioo (0 : ℝ) (Real.pi / 2)) volume := by
    refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hrem : 0 < Real.pi / 2 - θ := sub_pos.mpr hθ.2
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    have hcos_le : Real.cos θ ≤ Real.pi / 2 - θ := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le hrem.le
    have hrpow : ((1 - (1 : ℝ) ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) = (Real.cos θ)⁻¹ := by
      rw [one_pow, one_mul, ← Real.cos_sq', show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hcos_pos.le]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg_one, hrpow]
    exact inv_anti₀ hcos_pos hcos_le
  have hcomp := (Measure.measurePreserving_sub_left volume (Real.pi / 2)).integrableOn_comp_preimage
    (Homeomorph.subLeft (Real.pi / 2)).measurableEmbedding |>.mpr hlow
  have hpre : (Real.pi / 2 - ·) ⁻¹' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) (Real.pi / 2) := by
    ext t; simp
  rw [hpre] at hcomp
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo (0 : ℝ) (Real.pi / 2)) volume :=
    hcomp.congr_fun (fun t _ ↦ by simp) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos Real.pi_pos)] at hpow
  linarith

/-- Appendix A, Lemma 3: for `k ∈ (-1, 1)`,
`TauCeti.Real.legendreK k ≤ π / 2 * (1 - Real.log (1 - k ^ 2) / π)`. -/
theorem appendix_lemma3 {k : ℝ} (hk : k ∈ Ioo (-1 : ℝ) 1) :
    TauCeti.Real.legendreK k ≤ Real.pi / 2 * (1 - Real.log (1 - k ^ 2) / Real.pi) :=
  Real.legendreK_le_pi_div_two_mul_one_sub_log
    (by rw [sq_lt_one_iff_abs_lt_one]; exact abs_lt.mpr hk)

/-- Section 4, Eq. (42): for every `n × n` matrix `A` over an `RCLike` scalar field (`ℝ` or `ℂ`),
`A.l2CondNumber ≤ A.frobeniusCondNumber ≤ n * A.l2CondNumber`. -/
theorem frobeniusCondNumber_sandwich {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    A.l2CondNumber ≤ A.frobeniusCondNumber ∧
      A.frobeniusCondNumber ≤ (n : ℝ) * A.l2CondNumber :=
  ⟨Matrix.l2CondNumber_le_frobeniusCondNumber A,
    Matrix.frobeniusCondNumber_le_natCast_mul_l2CondNumber A⟩

end AuxiliaryBounds

end Papers.arxiv_2309_17228
