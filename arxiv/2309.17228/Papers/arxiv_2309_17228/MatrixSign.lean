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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Sign Function, Integral Representation, and Auxiliary Bounds

Formalization of Section 1 (Eqs. (1)–(3)), Section 4 (Eq. (39)), and Appendix A (Lemmas 1–3) of
Miyashita, Kudo, and Yamamoto (*Roundoff error analysis of the double exponential formula-based
method for the matrix sign function*).

## Main declarations

* `Papers.arxiv_2309_17228.scalarSign`: the scalar sign function on `ℂ` (Eq. (1)) with `@[simp]`
  evaluation and unit-modulus lemmas away from the imaginary axis.
* `Papers.arxiv_2309_17228.matrixSign`: the matrix sign function of a diagonalizable complex
  matrix with no purely imaginary eigenvalues (Eq. (2)), involution property, commutation with
  `A`, and basis-independence (`matrixSign_eq_of_conj_diagonal_eq`).
* `Papers.arxiv_2309_17228.resolventIntegrand`: the matrix resolvent integrand
  `(t ^ 2 • I + A ^ 2)⁻¹ * A` and its diagonalization formula.
* `Papers.arxiv_2309_17228.integrableOn_Ioi_zero_div_ofReal_sq_add_sq` and
  `Papers.arxiv_2309_17228.integral_Ioi_zero_div_ofReal_sq_add_sq`: improper integral evaluation
  `(2 / π) * ∫_0^∞ λ / (t^2 + λ^2) dt = sign(λ)` via explicit real arctangent and logarithmic FTC
  primitives.
* `Papers.arxiv_2309_17228.integrableOn_Ioi_zero_resolventIntegrand` and
  `Papers.arxiv_2309_17228.matrixSign_eq_two_div_pi_smul_integral_Ioi`: the improper integral
  representation `sign(A) = (2 / π) ∫_0^∞ (t^2 I + A^2)⁻¹ A dt` (Eq. (3)).
* `Papers.arxiv_2309_17228.appendix_lemma1`, `Papers.arxiv_2309_17228.appendix_lemma2`,
  `Papers.arxiv_2309_17228.appendix_lemma3`, and
  `Papers.arxiv_2309_17228.frobeniusCondNumber_sandwich`: Appendix A Lemmas 1–3 and Section 4
  Eq. (39).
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

/-! ### Appendix A (Lemmas 1–3) and Section 4 (Eq. (39)) -/

section AuxiliaryBounds

/-- Appendix A, Lemma 1: for `lam : ℂ` with `lam.re ≠ 0`,
`∫ t : ℝ, (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹ = π / (2 * ‖lam‖ ^ 2 * |lam.re|)`. -/
theorem appendix_lemma1 {lam : ℂ} (hre : lam.re ≠ 0) :
    (∫ t : ℝ, (‖(t : ℂ) ^ 2 + lam ^ 2‖ ^ 2)⁻¹) = Real.pi / (2 * ‖lam‖ ^ 2 * |lam.re|) :=
  Real.integral_inv_norm_sq_add_sq hre

/-- Appendix A, Lemma 2: for `a, c : ℝ` with `0 < a` and `|c| ≤ a ^ 2`,
`∫ x in Set.Ioi (0 : ℝ), (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹ =`
`a⁻¹ * TauCeti.Real.legendreK (Real.sqrt (a ^ 2 - c) / (a * Real.sqrt 2))`. -/
theorem appendix_lemma2 {a c : ℝ} (ha : 0 < a) (hc : |c| ≤ a ^ 2) :
    (∫ x in Ioi (0 : ℝ), (Real.sqrt (x ^ 4 + 2 * c * x ^ 2 + a ^ 4))⁻¹) =
      a⁻¹ * TauCeti.Real.legendreK (Real.sqrt (a ^ 2 - c) / (a * Real.sqrt 2)) :=
  Real.integral_Ioi_zero_inv_sqrt_biquadratic ha hc

/-- Appendix A, Lemma 3: for `k ∈ (-1, 1)`,
`TauCeti.Real.legendreK k ≤ π / 2 * (1 - Real.log (1 - k ^ 2) / π)`. -/
theorem appendix_lemma3 {k : ℝ} (hk : k ∈ Ioo (-1 : ℝ) 1) :
    TauCeti.Real.legendreK k ≤ Real.pi / 2 * (1 - Real.log (1 - k ^ 2) / Real.pi) :=
  Real.legendreK_le_pi_div_two_mul_one_sub_log
    (by rw [sq_lt_one_iff_abs_lt_one]; exact abs_lt.mpr hk)

/-- Section 4, Eq. (39): for every `n × n` matrix `A` over an `RCLike` scalar field (`ℝ` or `ℂ`),
`A.l2CondNumber ≤ A.frobeniusCondNumber ≤ n * A.l2CondNumber`. -/
theorem frobeniusCondNumber_sandwich {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    A.l2CondNumber ≤ A.frobeniusCondNumber ∧
      A.frobeniusCondNumber ≤ (n : ℝ) * A.l2CondNumber :=
  ⟨Matrix.l2CondNumber_le_frobeniusCondNumber A,
    Matrix.frobeniusCondNumber_le_natCast_mul_l2CondNumber A⟩

end AuxiliaryBounds

end Papers.arxiv_2309_17228
