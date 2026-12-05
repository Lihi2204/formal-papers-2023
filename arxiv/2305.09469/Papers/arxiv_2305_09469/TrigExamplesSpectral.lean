module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.TrigRelations
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Spectral `M₂(ℂ)` Diagonalization and Splitting for `Cl(3, 0)` Examples 19–20

Formalizes the explicit `M₂(ℂ)` diagonalization, spectral splitting `split19`, and
generic-logarithm evaluation theorems used in Examples 19–20 (`logarithm3D.tex:1603-1718`) of
`arXiv:2305.09469`.

## Main declarations

* `ex19A`, `zP19`, `zM19`, `ex19U`, `ex19P`, `ex19M`, `split19`, `ex19MatP`: spectral data.
* `cl30EquivMatComplex_split19`, `ex19_matComplex_diagonalization`: `M₂(ℂ)` diagonalization.
* `log30Generic_split19_exp`, `log30Generic_split19_of_arg_sub_lt_pi`,
  `log30Generic_split19_of_arg_sub_gt_pi`: `log30Generic` evaluation on `split19` elements.

## Source correspondence

Corresponds to Section 7 Examples 19–20 (`logarithm3D.tex:1603-1718`) of A. Acus and A. Dargys,
`arXiv:2305.09469`.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

/-! ### Spectral Splitting and `M₂(ℂ)` Diagonalization for Examples 19 & 20 (`Cl(3, 0)`) -/

section Ex19Spectral

private lemma sigWeight30_eq (k : Fin 3) : sigWeight 3 0 rfl k = 1 :=
  sigWeight_of_lt rfl (by omega)

private lemma ofComplex30_add (w z : ℂ) :
    ofComplex30 (p := 3) (q := 0) rfl (w + z) =
      ofComplex30 rfl w + ofComplex30 rfl z := by
  simp only [ofComplex30_def, Complex.add_re, Complex.add_im, add_smul]; abel

private lemma ofComplex30_sub (w z : ℂ) :
    ofComplex30 (p := 3) (q := 0) rfl (w - z) =
      ofComplex30 rfl w - ofComplex30 rfl z := by
  simp only [ofComplex30_def, Complex.sub_re, Complex.sub_im, sub_smul]; abel

private lemma ofComplex30_mul (w z : ℂ) :
    ofComplex30 (p := 3) (q := 0) rfl (w * z) =
      ofComplex30 rfl w * ofComplex30 rfl z := by
  simp only [ofComplex30_def, Complex.mul_re, Complex.mul_im, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, volI_sq_neg_one rfl hI_30, smul_neg, sub_smul, add_smul]
  module

private lemma ofComplex30_exp (z : ℂ) :
    NormedSpace.exp (ofComplex30 (p := 3) (q := 0) rfl z) = ofComplex30 rfl (Complex.exp z) := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  conv_lhs => rw [hz]
  rw [exp_ofComplex30 rfl hI_30 z.re z.im, Complex.ofReal_exp, ← Complex.exp_add, ← hz]

/-- Generic `Cl(3, 0)` multivector `A = -1 - 5 e₁ + 7 e₂ - 9 e₃ + 7 e₁₂ - 5 e₁₃ + 9 e₂₃ + 9 I`
from Examples 19 and 20 (`logarithm3D.tex:1605-1606, 1674-1675`). -/
noncomputable def ex19A : CliffordAlgebra (realCliffordForm 3 0) :=
  ofCoeffs rfl (-1) (-5) 7 (-9) 7 (-5) 9 9

theorem ex19A_def : ex19A = ofCoeffs rfl (-1) (-5) 7 (-9) 7 (-5) 9 9 := (rfl)

/-- Positive-block eigenvalue `z₊ = (√73 - 1) + (9 - √73) i` of `ex19A`. -/
noncomputable def zP19 : ℂ :=
  ((Real.sqrt 73 - 1 : ℝ) : ℂ) + ((9 - Real.sqrt 73 : ℝ) : ℂ) * Complex.I

/-- Negative-block eigenvalue `z₋ = (-√73 - 1) + (9 + √73) i` of `ex19A`. -/
noncomputable def zM19 : ℂ :=
  ((-Real.sqrt 73 - 1 : ℝ) : ℂ) + ((9 + Real.sqrt 73 : ℝ) : ℂ) * Complex.I

/-- Normalized involution generator `u₁₉ = (√73)⁻¹ (-7 e₁ + e₂ - 8 e₃ - e₁₂ - 6 e₁₃ + 2 e₂₃)`. -/
noncomputable def ex19U : CliffordAlgebra (realCliffordForm 3 0) :=
  (Real.sqrt 73)⁻¹ • ofCoeffs rfl 0 (-7) 1 (-8) (-1) (-6) 2 0

/-- Positive idempotent `p₊ = (1 + u₁₉) / 2` for `ex19A`. -/
noncomputable def ex19P : CliffordAlgebra (realCliffordForm 3 0) := (2 : ℝ)⁻¹ • (1 + ex19U)

/-- Negative idempotent `p₋ = (1 - u₁₉) / 2` for `ex19A`. -/
noncomputable def ex19M : CliffordAlgebra (realCliffordForm 3 0) := (2 : ℝ)⁻¹ • (1 - ex19U)

/-- Spectral splitting `split19 w₁ w₂ = p₊ * ofComplex30 w₁ + p₋ * ofComplex30 w₂`. -/
noncomputable def split19 (w₁ w₂ : ℂ) : CliffordAlgebra (realCliffordForm 3 0) :=
  ex19P * ofComplex30 rfl w₁ + ex19M * ofComplex30 rfl w₂

/-- Explicit eigenvector matrix `P ∈ M₂(ℂ)` diagonalizing `cl30EquivMatComplex ex19A`. -/
noncomputable def ex19MatP : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-1 + Complex.I, -1 + Complex.I;
     ((Real.sqrt 73 + 8 : ℝ) : ℂ) + Complex.I, ((-Real.sqrt 73 + 8 : ℝ) : ℂ) + Complex.I]

theorem zP19_def :
    zP19 = ((Real.sqrt 73 - 1 : ℝ) : ℂ) + ((9 - Real.sqrt 73 : ℝ) : ℂ) * Complex.I := (rfl)
theorem zM19_def :
    zM19 = ((-Real.sqrt 73 - 1 : ℝ) : ℂ) + ((9 + Real.sqrt 73 : ℝ) : ℂ) * Complex.I := (rfl)
theorem ex19U_def :
    ex19U = (Real.sqrt 73)⁻¹ • ofCoeffs rfl 0 (-7) 1 (-8) (-1) (-6) 2 0 := (rfl)
theorem ex19P_def : ex19P = (2 : ℝ)⁻¹ • (1 + ex19U) := (rfl)
theorem ex19M_def : ex19M = (2 : ℝ)⁻¹ • (1 - ex19U) := (rfl)
theorem split19_def (w₁ w₂ : ℂ) :
    split19 w₁ w₂ = ex19P * ofComplex30 rfl w₁ + ex19M * ofComplex30 rfl w₂ := (rfl)
theorem ex19MatP_def : ex19MatP = !![-1 + Complex.I, -1 + Complex.I;
    ((Real.sqrt 73 + 8 : ℝ) : ℂ) + Complex.I, ((-Real.sqrt 73 + 8 : ℝ) : ℂ) + Complex.I] := (rfl)

private lemma ex19U_sq : ex19U * ex19U = 1 := by
  let U₀ : CliffordAlgebra (realCliffordForm 3 0) := ofCoeffs rfl 0 (-7) 1 (-8) (-1) (-6) 2 0
  have hd : dotPart rfl U₀ = 73 := by
    rw [dotPart_eq, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
      coeff13_ofCoeffs, coeff23_ofCoeffs]; simp [sigWeight30_eq]; norm_num
  have hw : wedgeScalar rfl U₀ = 0 := by
    rw [wedgeScalar_def, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
      coeff13_ofCoeffs, coeff23_ofCoeffs]; norm_num
  have hvbv : vbvPart rfl U₀ = U₀ := by
    rw [vbvPart_ofCoeffs]; simp [U₀, ofCoeffs_def]; module
  have hsq : U₀ * U₀ = (73 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
    have h := vbvPart_sq rfl U₀
    rw [hvbv, wedgePart_def, hd, hw, zero_smul, smul_zero,
      Algebra.algebraMap_eq_smul_one] at h
    simpa only [add_zero] using h
  rw [ex19U]; change (Real.sqrt 73)⁻¹ • U₀ * ((Real.sqrt 73)⁻¹ • U₀) = 1
  rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul,
    show (Real.sqrt 73)⁻¹ * (Real.sqrt 73)⁻¹ * 73 = 1 by
      have hs : Real.sqrt 73 ≠ 0 := by positivity
      field_simp [hs]; rw [Real.sq_sqrt (by norm_num)], one_smul]

private lemma ex19P_sq : ex19P * ex19P = ex19P := by
  rw [ex19P, smul_mul_assoc, mul_smul_comm, smul_smul,
    show (1 + ex19U) * (1 + ex19U) = (2 : ℝ) • (1 + ex19U) by
      calc (1 + ex19U) * (1 + ex19U) = 1 + ex19U + ex19U + ex19U * ex19U := by noncomm_ring
        _ = (2 : ℝ) • (1 + ex19U) := by rw [ex19U_sq, two_smul]; abel, smul_smul]; norm_num

private lemma ex19P_add_ex19M : ex19P + ex19M = 1 := by
  rw [ex19P, ex19M, ← smul_add, show (1 + ex19U) + (1 - ex19U) = (2 : ℝ) • 1 by
    rw [two_smul]; abel, smul_smul]; norm_num

private lemma ex19M_eq_one_sub : ex19M = 1 - ex19P := by rw [← ex19P_add_ex19M]; abel
private lemma ex19M_sq : ex19M * ex19M = ex19M := by
  rw [ex19M_eq_one_sub]
  calc (1 - ex19P) * (1 - ex19P) = 1 - ex19P - ex19P + ex19P * ex19P := by noncomm_ring
    _ = 1 - ex19P := by rw [ex19P_sq]; abel
private lemma ex19P_mul_ex19M : ex19P * ex19M = 0 := by
  rw [ex19M_eq_one_sub, mul_sub, mul_one, ex19P_sq, sub_self]
private lemma ex19M_mul_ex19P : ex19M * ex19P = 0 := by
  rw [ex19M_eq_one_sub, sub_mul, one_mul, ex19P_sq, sub_self]

theorem split19_add (w₁ w₂ z₁ z₂ : ℂ) :
    split19 w₁ w₂ + split19 z₁ z₂ = split19 (w₁ + z₁) (w₂ + z₂) := by
  simp only [split19, ofComplex30_add, mul_add]; abel
theorem split19_sub (w₁ w₂ z₁ z₂ : ℂ) :
    split19 w₁ w₂ - split19 z₁ z₂ = split19 (w₁ - z₁) (w₂ - z₂) := by
  simp only [split19, ofComplex30_sub, mul_sub]; abel
theorem split19_smul (r : ℝ) (w₁ w₂ : ℂ) :
    r • split19 w₁ w₂ = split19 ((r : ℂ) * w₁) ((r : ℂ) * w₂) := by
  simp only [split19, smul_add, mul_smul_comm, ofComplex30_smul]
theorem split19_one : split19 1 1 = (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
  rw [split19, ofComplex30_one, mul_one, mul_one, ex19P_add_ex19M]
theorem split19_volI : split19 Complex.I Complex.I = volI (p := 3) (q := 0) rfl := by
  rw [split19, show ofComplex30 (p := 3) (q := 0) rfl Complex.I = volI rfl by
    simp [ofComplex30_def], ← add_mul, ex19P_add_ex19M, one_mul]
theorem split19_mul (w₁ w₂ z₁ z₂ : ℂ) :
    split19 w₁ w₂ * split19 z₁ z₂ = split19 (w₁ * z₁) (w₂ * z₂) := by
  have hmul : ∀ e₁ e₂ : CliffordAlgebra (realCliffordForm 3 0), ∀ a b : ℂ,
      (e₁ * ofComplex30 rfl a) * (e₂ * ofComplex30 rfl b) =
        (e₁ * e₂) * ofComplex30 rfl (a * b) := fun e₁ e₂ a b ↦ by
    rw [mul_assoc, ← mul_assoc (ofComplex30 rfl a), (commute_ofComplex30 rfl a e₂).eq,
      mul_assoc, ← mul_assoc e₁, ← ofComplex30_mul]
  rw [split19, split19, split19, add_mul, mul_add, mul_add, hmul, hmul, hmul, hmul]
  simp only [ex19P_sq, ex19M_sq, ex19P_mul_ex19M, ex19M_mul_ex19P, zero_mul, add_zero, zero_add]
theorem split19_pow (w₁ w₂ : ℂ) (n : ℕ) :
    split19 w₁ w₂ ^ n = split19 (w₁ ^ n) (w₂ ^ n) := by
  induction n with | zero => simp [split19_one] | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, split19_mul]
theorem split19_commute (w₁ w₂ z₁ z₂ : ℂ) : Commute (split19 w₁ w₂) (split19 z₁ z₂) := by
  rw [Commute, SemiconjBy, split19_mul, split19_mul, mul_comm w₁ z₁, mul_comm w₂ z₂]
theorem split19_isUnit {w₁ w₂ : ℂ} (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0) : IsUnit (split19 w₁ w₂) :=
  ⟨⟨split19 w₁ w₂, split19 w₁⁻¹ w₂⁻¹,
      by rw [split19_mul, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, split19_one],
      by rw [split19_mul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, split19_one]⟩, rfl⟩
theorem split19_ringInverse {w₁ w₂ : ℂ} (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0) :
    Ring.inverse (split19 w₁ w₂) = split19 w₁⁻¹ w₂⁻¹ := by
  let u : (CliffordAlgebra (realCliffordForm 3 0))ˣ := ⟨split19 w₁ w₂, split19 w₁⁻¹ w₂⁻¹,
    by rw [split19_mul, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, split19_one],
    by rw [split19_mul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, split19_one]⟩
  change Ring.inverse (u : CliffordAlgebra (realCliffordForm 3 0)) = _
  rw [Ring.inverse_unit]; rfl
theorem split19_exp (w₁ w₂ : ℂ) :
    NormedSpace.exp (split19 w₁ w₂) = split19 (Complex.exp w₁) (Complex.exp w₂) := by
  rw [split19, ex19M_eq_one_sub, exp_idem_split ex19P_sq
    (commute_ofComplex30 rfl w₁ ex19P).symm (commute_ofComplex30 rfl w₂ ex19P).symm,
    ← ex19M_eq_one_sub, ofComplex30_exp, ofComplex30_exp]; rfl

private lemma ex19U_volI_eq :
    ex19U * volI rfl = (Real.sqrt 73)⁻¹ • ofCoeffs rfl 0 (-2) (-6) 1 (-8) (-1) (-7) 0 := by
  rw [ex19U, smul_mul_assoc]; congr 1
  simp only [ofCoeffs_def, map_zero, zero_smul, zero_add, add_zero, add_mul, smul_mul_assoc,
    e1_mul_volI, e2_mul_volI, e3_mul_volI, e12_mul_volI, e13_mul_volI, e23_mul_volI,
    sigWeight30_eq, one_smul, mul_one]; module

theorem split19_expansion (w₁ w₂ : ℂ) :
    split19 w₁ w₂ =
      ((w₁.re + w₂.re) / 2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        ((w₁.im + w₂.im) / 2 : ℝ) • volI rfl +
        ((w₁.re - w₂.re) / 2 : ℝ) • ex19U +
        ((w₁.im - w₂.im) / 2 : ℝ) • (ex19U * volI rfl) := by
  rw [split19, ex19P, ex19M, ofComplex30_def, ofComplex30_def]
  simp only [smul_mul_assoc, add_mul, sub_mul, mul_add, mul_smul_comm, one_mul, mul_one,
    smul_add, smul_sub, smul_smul]; module

theorem ex19A_eq_split19 : ex19A = split19 zP19 zM19 := by
  have hs73 : Real.sqrt 73 ≠ 0 := by positivity
  rw [split19_expansion, ex19U_volI_eq, ex19U]
  simp only [zP19, zM19, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add, smul_smul, show (Real.sqrt 73 - 1 + (-Real.sqrt 73 - 1)) / 2 = (-1 : ℝ) by ring,
    show (9 - Real.sqrt 73 + (9 + Real.sqrt 73)) / 2 = (9 : ℝ) by ring,
    show (Real.sqrt 73 - 1 - (-Real.sqrt 73 - 1)) / 2 * (Real.sqrt 73)⁻¹ = (1 : ℝ) by
      field_simp [hs73]; ring,
    show (9 - Real.sqrt 73 - (9 + Real.sqrt 73)) / 2 * (Real.sqrt 73)⁻¹ = (-1 : ℝ) by
      field_simp [hs73]; ring, ex19A_def, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  module

private lemma ex19MatP_det : ex19MatP.det = (2 * Real.sqrt 73 : ℝ) * (1 - Complex.I) := by
  rw [ex19MatP, Matrix.det_fin_two]; apply Complex.ext <;> simp <;> ring

/-- `ex19MatP` is an invertible `2 × 2` complex matrix. -/
theorem ex19MatP_isUnit : IsUnit ex19MatP := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ex19MatP_det]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) fun h ↦ by
    have := congrArg Complex.re h; simp at this

private lemma cl30EquivMatComplex_ofComplex30 (w : ℂ) :
    cl30EquivMatComplex (ofComplex30 (p := 3) (q := 0) rfl w) =
      w • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [ofComplex30_def, map_add, map_smul, map_smul, map_one, cl30EquivMatComplex_volI]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

private lemma cl30EquivMatComplex_ex19U_mul_P :
    cl30EquivMatComplex ex19U * ex19MatP = ex19MatP * !![1, 0; 0, -1] := by
  let U₀ : CliffordAlgebra (realCliffordForm 3 0) := ofCoeffs rfl 0 (-7) 1 (-8) (-1) (-6) 2 0
  have he12 : cl30EquivMatComplex (e12 (p := 3) (q := 0) rfl) =
      !![Complex.I, 0; 0, -Complex.I] := by
    rw [e12_def, map_mul, cl30EquivMatComplex_e1, cl30EquivMatComplex_e2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have he13 : cl30EquivMatComplex (e13 (p := 3) (q := 0) rfl) = !![(0 : ℂ), -1; 1, 0] := by
    rw [e13_def, map_mul, cl30EquivMatComplex_e1, cl30EquivMatComplex_e3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have he23 : cl30EquivMatComplex (e23 (p := 3) (q := 0) rfl) =
      !![(0 : ℂ), Complex.I; Complex.I, 0] := by
    rw [e23_def, map_mul, cl30EquivMatComplex_e2, cl30EquivMatComplex_e3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hU0 : cl30EquivMatComplex U₀ =
      !![(-8 - Complex.I : ℂ), (-1 + Complex.I : ℂ);
         (-13 + 3 * Complex.I : ℂ), (8 + Complex.I : ℂ)] := by
    simp only [U₀, ofCoeffs_def, map_add, map_smul, map_zero, zero_smul, zero_add, add_zero,
      cl30EquivMatComplex_e1, cl30EquivMatComplex_e2, cl30EquivMatComplex_e3, he12, he13, he23]
    ext i j; fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [Complex.real_smul] <;> norm_num
  have hsq73 : ((Real.sqrt 73 : ℝ) : ℂ) ^ 2 = 73 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hU0P : cl30EquivMatComplex U₀ * ex19MatP =
      (Real.sqrt 73) • (ex19MatP * !![1, 0; 0, -1]) := by
    rw [hU0, ex19MatP]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Complex.real_smul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      push_cast <;> ring_nf <;> simp only [Complex.I_sq, hsq73] <;> ring
  rw [ex19U]; change cl30EquivMatComplex ((Real.sqrt 73)⁻¹ • U₀) * ex19MatP = _
  rw [map_smul, Matrix.smul_mul, hU0P, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Exact `M₂(ℂ)` diagonalization of `split19 w₁ w₂` by `ex19MatP`. -/
theorem cl30EquivMatComplex_split19 (w₁ w₂ : ℂ) :
    ex19MatP⁻¹ * cl30EquivMatComplex (split19 w₁ w₂) * ex19MatP = !![w₁, 0; 0, w₂] := by
  have hP : cl30EquivMatComplex ex19P * ex19MatP = ex19MatP * !![(1 : ℂ), 0; 0, 0] := by
    rw [ex19P, map_smul, map_add, map_one, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
      cl30EquivMatComplex_ex19U_mul_P]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Complex.real_smul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hM : cl30EquivMatComplex ex19M * ex19MatP = ex19MatP * !![(0 : ℂ), 0; 0, 1] := by
    rw [ex19M, map_smul, map_sub, map_one, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      cl30EquivMatComplex_ex19U_mul_P]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Complex.real_smul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hS : cl30EquivMatComplex (split19 w₁ w₂) * ex19MatP = ex19MatP * !![w₁, 0; 0, w₂] := by
    rw [split19, map_add, map_mul, map_mul, cl30EquivMatComplex_ofComplex30 w₁,
      cl30EquivMatComplex_ofComplex30 w₂, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, hP, hM]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hdet : IsUnit ex19MatP.det := (Matrix.isUnit_iff_isUnit_det ex19MatP).mp ex19MatP_isUnit
  rw [Matrix.mul_assoc, hS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- `M₂(ℂ)` diagonalization of `ex19A`, `ex19A ± 1`, `ex19A^2 + 1`, and `1 - ex19A^2`. -/
theorem ex19_matComplex_diagonalization :
    IsUnit ex19MatP ∧
      ex19MatP⁻¹ * cl30EquivMatComplex ex19A * ex19MatP = !![zP19, 0; 0, zM19] ∧
      ex19MatP⁻¹ * cl30EquivMatComplex (ex19A - 1) * ex19MatP =
        !![zP19 - 1, 0; 0, zM19 - 1] ∧
      ex19MatP⁻¹ * cl30EquivMatComplex (ex19A + 1) * ex19MatP =
        !![zP19 + 1, 0; 0, zM19 + 1] ∧
      ex19MatP⁻¹ * cl30EquivMatComplex (ex19A ^ 2 + 1) * ex19MatP =
        !![zP19 ^ 2 + 1, 0; 0, zM19 ^ 2 + 1] ∧
      ex19MatP⁻¹ * cl30EquivMatComplex (1 - ex19A ^ 2) * ex19MatP =
        !![1 - zP19 ^ 2, 0; 0, 1 - zM19 ^ 2] := by
  refine ⟨ex19MatP_isUnit, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ex19A_eq_split19]; exact cl30EquivMatComplex_split19 zP19 zM19
  · rw [ex19A_eq_split19, ← split19_one, split19_sub]; exact cl30EquivMatComplex_split19 _ _
  · rw [ex19A_eq_split19, ← split19_one, split19_add]; exact cl30EquivMatComplex_split19 _ _
  · rw [ex19A_eq_split19, split19_pow, ← split19_one, split19_add]
    exact cl30EquivMatComplex_split19 _ _
  · rw [ex19A_eq_split19, split19_pow, ← split19_one, split19_sub]
    exact cl30EquivMatComplex_split19 _ _

theorem split19_inj {w₁ w₂ z₁ z₂ : ℂ} :
    split19 w₁ w₂ = split19 z₁ z₂ ↔ w₁ = z₁ ∧ w₂ = z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hm := congrArg (fun X ↦ ex19MatP⁻¹ * cl30EquivMatComplex X * ex19MatP) h
  rw [cl30EquivMatComplex_split19, cl30EquivMatComplex_split19] at hm
  exact ⟨by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hm,
    by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hm⟩

theorem eq_split19_of_sq_eq {b₁ b₂ : ℂ} (hb : b₁ ≠ b₂)
    {R : CliffordAlgebra (realCliffordForm 3 0)} (hR : R ^ 2 = split19 b₁ b₂) :
    ∃ r₁ r₂ : ℂ, r₁ ^ 2 = b₁ ∧ r₂ ^ 2 = b₂ ∧ R = split19 r₁ r₂ := by
  have hdet : IsUnit ex19MatP.det := (Matrix.isUnit_iff_isUnit_det ex19MatP).mp ex19MatP_isUnit
  set M := ex19MatP⁻¹ * cl30EquivMatComplex R * ex19MatP
  have hM_sq : M * M = !![b₁, 0; 0, b₂] := by
    have hm := congrArg (fun X ↦ ex19MatP⁻¹ * cl30EquivMatComplex X * ex19MatP) hR
    rw [pow_two, map_mul, cl30EquivMatComplex_split19] at hm
    calc M * M = ex19MatP⁻¹ * (cl30EquivMatComplex R * (ex19MatP * ex19MatP⁻¹) *
            cl30EquivMatComplex R) * ex19MatP := by simp only [M]; noncomm_ring
      _ = ex19MatP⁻¹ * (cl30EquivMatComplex R * cl30EquivMatComplex R) * ex19MatP := by
          rw [Matrix.mul_nonsing_inv _ hdet, mul_one]
      _ = !![b₁, 0; 0, b₂] := hm
  have hcomm : M * !![b₁, 0; 0, b₂] = !![b₁, 0; 0, b₂] * M := by
    calc M * !![b₁, 0; 0, b₂] = M * (M * M) := by rw [← hM_sq]
      _ = (M * M) * M := (mul_assoc _ _ _).symm
      _ = !![b₁, 0; 0, b₂] * M := by rw [hM_sq]
  have h01 : M 0 1 = 0 := by
    have he := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 1) hcomm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add] at he
    exact (mul_eq_zero.mp (by linear_combination he : (b₂ - b₁) * M 0 1 = 0)).resolve_left
      (sub_ne_zero.mpr hb.symm)
  have h10 : M 1 0 = 0 := by
    have he := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 0) hcomm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp (by linear_combination he : (b₁ - b₂) * M 1 0 = 0)).resolve_left
      (sub_ne_zero.mpr hb)
  have hr1 : M 0 0 ^ 2 = b₁ := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, pow_two] using
      congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 0) hM_sq
  have hr2 : M 1 1 ^ 2 = b₂ := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, pow_two] using
      congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 1) hM_sq
  refine ⟨M 0 0, M 1 1, hr1, hr2, cl30EquivMatComplex.injective ?_⟩
  have hconj : ex19MatP⁻¹ * cl30EquivMatComplex R * ex19MatP =
      ex19MatP⁻¹ * cl30EquivMatComplex (split19 (M 0 0) (M 1 1)) * ex19MatP := by
    rw [cl30EquivMatComplex_split19]; ext i j; fin_cases i <;> fin_cases j
    · rfl
    · simpa [M] using h01
    · simpa [M] using h10
    · rfl
  have hleft := congrArg (fun X ↦ ex19MatP * X * ex19MatP⁻¹) hconj
  have hclean : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      ex19MatP * (ex19MatP⁻¹ * A * ex19MatP) * ex19MatP⁻¹ = A := fun A ↦ by
    calc ex19MatP * (ex19MatP⁻¹ * A * ex19MatP) * ex19MatP⁻¹
        = (ex19MatP * ex19MatP⁻¹) * A * (ex19MatP * ex19MatP⁻¹) := by noncomm_ring
      _ = A := by rw [Matrix.mul_nonsing_inv _ hdet, one_mul, mul_one]
  simpa only [hclean] using hleft

private lemma one30_ofCoeffs :
    (1 : CliffordAlgebra (realCliffordForm 3 0)) = ofCoeffs rfl 1 0 0 0 0 0 0 0 := by
  simp [ofCoeffs_def]

theorem volI30_ofCoeffs :
    volI (p := 3) (q := 0) rfl = ofCoeffs rfl 0 0 0 0 0 0 0 1 := by simp [ofCoeffs_def]

theorem coeff0_split19 (w₁ w₂ : ℂ) : coeff0 rfl (split19 w₁ w₂) = (w₁.re + w₂.re) / 2 := by
  rw [split19_expansion, ex19U_volI_eq, ex19U]
  simp only [map_add, map_smul, one30_ofCoeffs, volI30_ofCoeffs, coeff0_ofCoeffs, smul_eq_mul]
  ring

theorem coeff123_split19 (w₁ w₂ : ℂ) :
    coeff123 rfl (split19 w₁ w₂) = (w₁.im + w₂.im) / 2 := by
  rw [split19_expansion, ex19U_volI_eq, ex19U]
  simp only [map_add, map_smul, one30_ofCoeffs, volI30_ofCoeffs, coeff123_ofCoeffs, smul_eq_mul]
  ring

theorem coeff3_split19 (w₁ w₂ : ℂ) :
    coeff3 rfl (split19 w₁ w₂) =
      (Real.sqrt 73)⁻¹ * (-4 * (w₁.re - w₂.re) + (w₁.im - w₂.im) / 2) := by
  rw [split19_expansion, ex19U_volI_eq, ex19U]
  simp only [map_add, map_smul, one30_ofCoeffs, volI30_ofCoeffs, coeff3_ofCoeffs, smul_eq_mul]
  ring

private lemma vbvPart_split19 (w₁ w₂ : ℂ) :
    vbvPart rfl (split19 w₁ w₂) = ex19U * ofComplex30 rfl ((w₁ - w₂) / 2) := by
  have hvbvU : vbvPart rfl ex19U = ex19U := by
    rw [ex19U, map_smul, vbvPart_ofCoeffs]; congr 1; simp [ofCoeffs_def]; module
  have hvbvUI : vbvPart rfl (ex19U * volI rfl) = ex19U * volI rfl := by
    rw [ex19U_volI_eq, map_smul, vbvPart_ofCoeffs]; congr 1; simp [ofCoeffs_def]; module
  rw [split19_expansion, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    hvbvU, hvbvUI, one30_ofCoeffs, volI30_ofCoeffs, vbvPart_ofCoeffs, vbvPart_ofCoeffs,
    ← volI30_ofCoeffs]
  simp only [zero_smul, smul_zero, zero_add, add_zero, ofComplex30_def, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im, mul_add, mul_smul_comm, mul_one]

private lemma aPlus_aMinus_split19 {w₁ w₂ : ℂ} (hne : w₁.re ≠ w₂.re) :
    let d_re := (w₁.re - w₂.re) / 2
    let d_im := (w₁.im - w₂.im) / 2
    (w₂.re < w₁.re → aPlus30 rfl (split19 w₁ w₂) = d_re ∧
      aMinus30 rfl (split19 w₁ w₂) = d_im ∧ unitVbv30 rfl (split19 w₁ w₂) = ex19U) ∧
    (w₁.re < w₂.re → aPlus30 rfl (split19 w₁ w₂) = -d_re ∧
      aMinus30 rfl (split19 w₁ w₂) = -d_im ∧ unitVbv30 rfl (split19 w₁ w₂) = -ex19U) := by
  intro d_re d_im
  let sgn : ℝ := if w₂.re < w₁.re then 1 else -1
  have hdre_ne : d_re ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)
  have hsq : vbvPart rfl (split19 w₁ w₂) * vbvPart rfl (split19 w₁ w₂) =
      (d_re ^ 2 - d_im ^ 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        (2 * d_re * d_im) • volI rfl := by
    rw [vbvPart_split19]
    calc (ex19U * ofComplex30 rfl ((w₁ - w₂) / 2)) * (ex19U * ofComplex30 rfl ((w₁ - w₂) / 2))
        = (ex19U * ex19U) * (ofComplex30 rfl ((w₁ - w₂) / 2) *
            ofComplex30 rfl ((w₁ - w₂) / 2)) := by
          rw [mul_assoc, ← mul_assoc (ofComplex30 rfl _),
            (commute_ofComplex30 rfl ((w₁ - w₂) / 2) ex19U).eq]; noncomm_ring
      _ = ofComplex30 rfl (((w₁ - w₂) / 2) * ((w₁ - w₂) / 2)) := by
          rw [ex19U_sq, one_mul, ← ofComplex30_mul]
      _ = (d_re ^ 2 - d_im ^ 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
            (2 * d_re * d_im) • volI rfl := by
          rw [ofComplex30_def]
          simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
            Complex.sub_re, Complex.sub_im]
          congr 1 <;> congr 1 <;> dsimp [d_re, d_im] <;> ring
  have hvbv := vbvPart_sq rfl (split19 w₁ w₂)
  rw [hsq, wedgePart_def, Algebra.algebraMap_eq_smul_one, smul_smul] at hvbv
  have hc0 := congrArg (coeff0 rfl) hvbv
  have hc123 := congrArg (coeff123 rfl) hvbv
  simp only [map_add, map_smul, one30_ofCoeffs, volI30_ofCoeffs, coeff0_ofCoeffs,
    coeff123_ofCoeffs, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hc0 hc123
  have hd : dotPart rfl (split19 w₁ w₂) = d_re ^ 2 - d_im ^ 2 := hc0.symm
  have hw2 : 2 * wedgeScalar rfl (split19 w₁ w₂) = 2 * d_re * d_im := by linarith
  have hdim0 : 2 * wedgeScalar rfl (split19 w₁ w₂) = 0 → d_im = 0 := fun hw0 ↦
    (mul_eq_zero.mp (hw0 ▸ hw2).symm).resolve_left (mul_ne_zero (by norm_num) hdre_ne)
  have hsqrt : Real.sqrt (dotPart rfl (split19 w₁ w₂) ^ 2 +
      (2 * wedgeScalar rfl (split19 w₁ w₂)) ^ 2) = d_re ^ 2 + d_im ^ 2 := by
    rw [hd, hw2, show (d_re ^ 2 - d_im ^ 2) ^ 2 + (2 * d_re * d_im) ^ 2 =
      (d_re ^ 2 + d_im ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have haP : aPlus30 rfl (split19 w₁ w₂) = |d_re| := by
    rw [aPlus30_def]; dsimp only; split_ifs with hw0 hd_pos
    · rw [hd, hdim0 hw0]; simp [Real.sqrt_sq_eq_abs]
    · exact False.elim (hd_pos (by rw [hd, hdim0 hw0]; norm_num; exact sq_nonneg d_re))
    · rw [hsqrt, hd, show (d_re ^ 2 - d_im ^ 2 + (d_re ^ 2 + d_im ^ 2)) / 2 = d_re ^ 2 by ring,
        Real.sqrt_sq_eq_abs]
  have hsgn : d_re / |d_re| = sgn := by
    dsimp [sgn, d_re]; split_ifs with hlt
    · rw [abs_of_pos (by linarith), div_self (by linarith)]
    · have hlt' : (w₁.re - w₂.re) / 2 < 0 :=
        lt_of_le_of_ne (by linarith) (by simpa [d_re] using hdre_ne)
      rw [abs_of_neg hlt', div_neg, div_self hlt'.ne]
  have haM : aMinus30 rfl (split19 w₁ w₂) = sgn * d_im := by
    rw [aMinus30_def]; dsimp only; split_ifs with hw0 hd_pos
    · rw [hdim0 hw0, mul_zero]
    · exact False.elim (hd_pos (by rw [hd, hdim0 hw0]; norm_num; exact sq_nonneg d_re))
    · rw [hsqrt, hd, hw2,
        show (d_re ^ 2 - d_im ^ 2) + (d_re ^ 2 + d_im ^ 2) = 2 * d_re ^ 2 by ring,
        Real.sqrt_mul (by norm_num), ← mul_assoc,
        show Real.sqrt 2 * Real.sqrt 2 = 2 by rw [← pow_two, Real.sq_sqrt (by norm_num)],
        Real.sqrt_sq_eq_abs, show 2 * d_re * d_im / (2 * |d_re|) = (d_re / |d_re|) * d_im by ring,
        hsgn]
  have habs : |d_re| = sgn * d_re := by
    dsimp [sgn, d_re]; split_ifs with hlt
    · rw [abs_of_pos (by linarith), one_mul]
    · have hlt' : (w₁.re - w₂.re) / 2 < 0 :=
        lt_of_le_of_ne (by linarith) (by simpa [d_re] using hdre_ne)
      rw [abs_of_neg hlt', neg_one_mul]
  have hunit : unitVbv30 rfl (split19 w₁ w₂) = sgn • ex19U := by
    have hdenom : |d_re| ^ 2 + (sgn * d_im) ^ 2 = d_re ^ 2 + d_im ^ 2 := by
      rw [sq_abs, mul_pow, show sgn ^ 2 = 1 by dsimp [sgn]; split_ifs <;> norm_num, one_mul]
    have hinv_z : (|d_re| • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
          (sgn * d_im) • volI rfl) * ofComplex30 rfl ((w₁ - w₂) / 2) =
        (sgn * (d_re ^ 2 + d_im ^ 2)) • (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
      rw [ofComplex30_def, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re,
        Complex.sub_im]
      change (|d_re| • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
          (sgn * d_im) • volI rfl) *
          (d_re • (1 : CliffordAlgebra (realCliffordForm 3 0)) + d_im • volI rfl) = _
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        volI_sq_neg_one rfl hI_30, smul_neg, habs]; module
    have hcomm_U : Commute (|d_re| • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
        (sgn * d_im) • volI rfl) ex19U :=
      ((Commute.one_left ex19U).smul_left _).sub_left ((commute_volI rfl ex19U).smul_left _)
    rw [unitVbv30_def, invZ30_def, haP, haM, hdenom, vbvPart_split19, smul_mul_assoc, ← mul_assoc,
      hcomm_U.eq, mul_assoc, hinv_z, mul_smul_comm, mul_one, smul_smul,
      show (d_re ^ 2 + d_im ^ 2)⁻¹ * (sgn * (d_re ^ 2 + d_im ^ 2)) = sgn by
        field_simp [show d_re ^ 2 + d_im ^ 2 ≠ 0 by positivity]]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hs : sgn = 1 := by dsimp [sgn]; simp [hlt]
    exact ⟨by rw [haP, habs, hs, one_mul], by rw [haM, hs, one_mul], by rw [hunit, hs, one_smul]⟩
  · have hs : sgn = -1 := by dsimp [sgn]; simp [not_lt_of_gt hlt]
    exact ⟨by rw [haP, habs, hs, neg_one_mul], by rw [haM, hs, neg_one_mul],
      by rw [hunit, hs, neg_one_smul]⟩

private lemma bisector_ne_zero_of_split19 {w₁ w₂ : ℂ}
    (hw1 : w₁ ≠ 0) (hw2 : w₂ ≠ 0) (hne : w₁.re ≠ w₂.re)
    (hcol : w₁.re * w₂.im ≠ w₂.re * w₁.im) :
    aPlus30 rfl (split19 w₁ w₂) ^ 2 + aMinus30 rfl (split19 w₁ w₂) ^ 2 ≠ 0 ∧
      kPlusSq30 rfl (split19 w₁ w₂) ≠ 0 ∧ kMinusSq30 rfl (split19 w₁ w₂) ≠ 0 ∧
      (log30BisectorX rfl (split19 w₁ w₂) ≠ 0 ∨ log30BisectorY rfl (split19 w₁ w₂) ≠ 0) := by
  have hd_ne : (w₁.re - w₂.re) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)
  obtain ⟨hgt, hlt⟩ := aPlus_aMinus_split19 hne
  have hnw : ∀ z : ℂ, z ≠ 0 → 0 < z.re ^ 2 + z.im ^ 2 := fun z hz ↦ by
    by_contra h; have h0 := le_antisymm (not_lt.mp h) (by positivity)
    exact hz (Complex.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.im]))
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.re])))
  have hnw1 := hnw w₁ hw1; have hnw2 := hnw w₂ hw2
  have haux : ∀ {uP uM : ℂ},
      aPlus30 rfl (split19 w₁ w₂) = (uP.re - uM.re) / 2 →
      aMinus30 rfl (split19 w₁ w₂) = (uP.im - uM.im) / 2 →
      (uP = w₁ ∧ uM = w₂) ∨ (uP = w₂ ∧ uM = w₁) →
      aPlus30 rfl (split19 w₁ w₂) ^ 2 + aMinus30 rfl (split19 w₁ w₂) ^ 2 ≠ 0 ∧
        kPlusSq30 rfl (split19 w₁ w₂) ≠ 0 ∧ kMinusSq30 rfl (split19 w₁ w₂) ≠ 0 ∧
        (log30BisectorX rfl (split19 w₁ w₂) ≠ 0 ∨ log30BisectorY rfl (split19 w₁ w₂) ≠ 0) := by
    intro uP uM haP haM hperm
    have huP_pos : 0 < uP.re ^ 2 + uP.im ^ 2 := by
      rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have huM_pos : 0 < uM.re ^ 2 + uM.im ^ 2 := by
      rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hsr : coeff0 rfl (split19 w₁ w₂) = (uP.re + uM.re) / 2 := by
      rw [coeff0_split19]; rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have hsi : coeff123 rfl (split19 w₁ w₂) = (uP.im + uM.im) / 2 := by
      rw [coeff123_split19]; rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have hkP_eq : kPlusSq30 rfl (split19 w₁ w₂) = uP.re ^ 2 + uP.im ^ 2 := by
      rw [kPlusSq30_def, haP, haM, hsr, hsi]; ring
    have hkM_eq : kMinusSq30 rfl (split19 w₁ w₂) = uM.re ^ 2 + uM.im ^ 2 := by
      rw [kMinusSq30_def, haP, haM, hsr, hsi]; ring
    have ha_ne : aPlus30 rfl (split19 w₁ w₂) ^ 2 + aMinus30 rfl (split19 w₁ w₂) ^ 2 ≠ 0 := by
      rw [haP]; have hsq_pos : 0 < ((uP.re - uM.re) / 2) ^ 2 := by
        rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact sq_pos_of_ne_zero (by first | exact hd_ne | exact fun h ↦ hd_ne (by linarith))
      linarith [sq_nonneg (aMinus30 rfl (split19 w₁ w₂))]
    refine ⟨ha_ne, by rw [hkP_eq]; exact huP_pos.ne', by rw [hkM_eq]; exact huM_pos.ne', ?_⟩
    by_contra hnot; obtain ⟨hbx, hby⟩ := not_or.mp hnot
    have hbx' := not_not.mp hbx; have hby' := not_not.mp hby
    rw [log30BisectorX_def, kPlus30_def, kMinus30_def, haP, hsr, hkP_eq, hkM_eq] at hbx'
    rw [log30BisectorY_def, kPlus30_def, kMinus30_def, haM, hsi, hkP_eq, hkM_eq] at hby'
    have hx : uP.re * Real.sqrt (uM.re ^ 2 + uM.im ^ 2) +
        uM.re * Real.sqrt (uP.re ^ 2 + uP.im ^ 2) = 0 := by linarith
    have hy : uP.im * Real.sqrt (uM.re ^ 2 + uM.im ^ 2) +
        uM.im * Real.sqrt (uP.re ^ 2 + uP.im ^ 2) = 0 := by linarith
    have hmul : (uP.re * uM.im - uM.re * uP.im) * Real.sqrt (uM.re ^ 2 + uM.im ^ 2) = 0 := by
      linear_combination uM.im * hx - uM.re * hy
    have hcol' : uP.re * uM.im = uM.re * uP.im :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (Real.sqrt_pos.mpr huM_pos).ne')
    rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcol hcol'; exact hcol hcol'.symm]
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · obtain ⟨haP, haM, _⟩ := hlt hlt'
    exact haux (by rw [haP]; ring) (by rw [haM]; ring) (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨haP, haM, _⟩ := hgt hgt'
    exact haux haP haM (Or.inl ⟨rfl, rfl⟩)

theorem log30Generic_split19_exp {w₁ w₂ : ℂ} (hw1 : w₁ ≠ 0) (hw2 : w₂ ≠ 0)
    (hne : w₁.re ≠ w₂.re) (hcol : w₁.re * w₂.im ≠ w₂.re * w₁.im) :
    NormedSpace.exp (log30Generic rfl (split19 w₁ w₂) 0 0) = split19 w₁ w₂ := by
  obtain ⟨ha, hkP, hkM, hbis⟩ := bisector_ne_zero_of_split19 hw1 hw2 hne hcol
  exact theoremCl30_generic rfl hI_30 ha hkP hkM hbis 0 0

private lemma log30Generic_split19_eval {w₁ w₂ uP uM : ℂ}
    {pP pM : CliffordAlgebra (realCliffordForm 3 0)} (hp1 : pP + pM = 1)
    (hkp : kPlus30 rfl (split19 w₁ w₂) = ‖uP‖) (hkm : kMinus30 rfl (split19 w₁ w₂) = ‖uM‖)
    (hu : unitVbv30 rfl (split19 w₁ w₂) = pP - pM) {ψ₁ ψ₂ : ℝ}
    (hθ1 : Real.arctan2 (log30ArctanY rfl (split19 w₁ w₂))
      (log30ArctanX rfl (split19 w₁ w₂)) = 2 * ψ₁)
    (hθ2 : Real.arctan2 (log30BisectorY rfl (split19 w₁ w₂))
      (log30BisectorX rfl (split19 w₁ w₂)) = ψ₂) :
    log30Generic rfl (split19 w₁ w₂) 0 0 =
      pP * ofComplex30 rfl ((Real.log ‖uP‖ : ℂ) + ((ψ₂ + ψ₁ : ℝ) : ℂ) * Complex.I) +
        pM * ofComplex30 rfl ((Real.log ‖uM‖ : ℂ) + ((ψ₂ - ψ₁ : ℝ) : ℂ) * Complex.I) := by
  rw [log30Generic_def, log30GenericS_def, log30GenericLog_def, log30GenericArctan_def,
    log30GenericI_def, hkp, hkm, hu, hθ1, hθ2]
  simp only [Int.cast_zero, mul_zero, add_zero, ofComplex30_def, Complex.add_re,
    Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, sub_zero, Complex.add_im,
    Complex.mul_im, mul_one, zero_add]
  have hcP := (commute_volI (p := 3) (q := 0) rfl pP).eq
  have hcM := (commute_volI (p := 3) (q := 0) rfl pM).eq
  conv_lhs => lhs; lhs; lhs; rw [← hp1]
  conv_lhs => lhs; rhs; rw [mul_sub, hcP, hcM]
  conv_lhs => rhs; rw [← one_mul (volI (p := 3) (q := 0) rfl), ← hp1, add_mul]
  simp only [mul_add, mul_smul_comm, mul_one, smul_add, smul_sub]; module

private lemma split19_arctans_of_perm {w₁ w₂ uP uM : ℂ} (huP : uP ≠ 0) (huM : uM ≠ 0)
    (haP : aPlus30 rfl (split19 w₁ w₂) = (uP.re - uM.re) / 2)
    (haM : aMinus30 rfl (split19 w₁ w₂) = (uP.im - uM.im) / 2)
    (hperm : (uP = w₁ ∧ uM = w₂) ∨ (uP = w₂ ∧ uM = w₁))
    (hcase : |Complex.arg uP - Complex.arg uM| < Real.pi ∨
      (Real.pi < Complex.arg uP - Complex.arg uM ∧ Complex.arg uP + Complex.arg uM ≤ 0)) :
    kPlus30 rfl (split19 w₁ w₂) = ‖uP‖ ∧ kMinus30 rfl (split19 w₁ w₂) = ‖uM‖ ∧
      ∃ ψ₁ ψ₂ : ℝ, Real.arctan2 (log30ArctanY rfl (split19 w₁ w₂))
          (log30ArctanX rfl (split19 w₁ w₂)) = 2 * ψ₁ ∧
        Real.arctan2 (log30BisectorY rfl (split19 w₁ w₂))
          (log30BisectorX rfl (split19 w₁ w₂)) = ψ₂ ∧
        ((|Complex.arg uP - Complex.arg uM| < Real.pi ∧
            ψ₂ + ψ₁ = Complex.arg uP ∧ ψ₂ - ψ₁ = Complex.arg uM) ∨
          (Real.pi < Complex.arg uP - Complex.arg uM ∧ Complex.arg uP + Complex.arg uM ≤ 0 ∧
            ψ₂ + ψ₁ = Complex.arg uP ∧ ψ₂ - ψ₁ = Complex.arg uM + 2 * Real.pi)) := by
  have hsr : coeff0 rfl (split19 w₁ w₂) = (uP.re + uM.re) / 2 := by
    rw [coeff0_split19]; rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hsi : coeff123 rfl (split19 w₁ w₂) = (uP.im + uM.im) / 2 := by
    rw [coeff123_split19]; rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hkp : kPlus30 rfl (split19 w₁ w₂) = ‖uP‖ := by
    rw [kPlus30_def, kPlusSq30_def, haP, haM, hsr, hsi, Complex.norm_def, Complex.normSq_apply]
    congr 1; ring
  have hkm : kMinus30 rfl (split19 w₁ w₂) = ‖uM‖ := by
    rw [kMinus30_def, kMinusSq30_def, haP, haM, hsr, hsi, Complex.norm_def, Complex.normSq_apply]
    congr 1; ring
  have hnP : 0 < ‖uP‖ := norm_pos_iff.mpr huP
  have hnM : 0 < ‖uM‖ := norm_pos_iff.mpr huM
  have hP := Complex.norm_mul_exp_arg_mul_I uP
  have hM := Complex.norm_mul_exp_arg_mul_I uM
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hP hM
  have hPre : uP.re = ‖uP‖ * Real.cos (Complex.arg uP) := by simp [congrArg Complex.re hP.symm]
  have hPim : uP.im = ‖uP‖ * Real.sin (Complex.arg uP) := by simp [congrArg Complex.im hP.symm]
  have hMre : uM.re = ‖uM‖ * Real.cos (Complex.arg uM) := by simp [congrArg Complex.re hM.symm]
  have hMim : uM.im = ‖uM‖ * Real.sin (Complex.arg uM) := by simp [congrArg Complex.im hM.symm]
  set α := Complex.arg uP; set β := Complex.arg uM
  have hax : log30ArctanX rfl (split19 w₁ w₂) = (‖uP‖ * ‖uM‖) * Real.cos (α - β) := by
    rw [log30ArctanX_def, haP, haM, hsr, hsi,
      show -(((uP.re - uM.re) / 2) ^ 2 - ((uP.re + uM.re) / 2) ^ 2) -
        (((uP.im - uM.im) / 2) ^ 2 - ((uP.im + uM.im) / 2) ^ 2) = uP.re * uM.re + uP.im * uM.im
        by ring, hPre, hPim, hMre, hMim, Real.cos_sub]; ring
  have hay : log30ArctanY rfl (split19 w₁ w₂) = (‖uP‖ * ‖uM‖) * Real.sin (α - β) := by
    rw [log30ArctanY_def, haP, haM, hsr, hsi,
      show ((uP.re - uM.re) / 2 + (uP.re + uM.re) / 2) *
          ((uP.im - uM.im) / 2 - (uP.im + uM.im) / 2) -
        ((uP.re - uM.re) / 2 - (uP.re + uM.re) / 2) *
          ((uP.im - uM.im) / 2 + (uP.im + uM.im) / 2) = uP.im * uM.re - uP.re * uM.im by ring,
      hPre, hPim, hMre, hMim, Real.sin_sub]; ring
  have hbx : log30BisectorX rfl (split19 w₁ w₂) =
      (‖uP‖ * ‖uM‖) * (Real.cos α + Real.cos β) := by
    rw [log30BisectorX_def, haP, hsr, hkp, hkm,
      show ((uP.re - uM.re) / 2 + (uP.re + uM.re) / 2) * ‖uM‖ -
        ((uP.re - uM.re) / 2 - (uP.re + uM.re) / 2) * ‖uP‖ = uP.re * ‖uM‖ + uM.re * ‖uP‖ by ring,
      hPre, hMre]; ring
  have hby : log30BisectorY rfl (split19 w₁ w₂) =
      (‖uP‖ * ‖uM‖) * (Real.sin α + Real.sin β) := by
    rw [log30BisectorY_def, haM, hsi, hkp, hkm,
      show ((uP.im - uM.im) / 2 + (uP.im + uM.im) / 2) * ‖uM‖ -
        ((uP.im - uM.im) / 2 - (uP.im + uM.im) / 2) * ‖uP‖ = uP.im * ‖uM‖ + uM.im * ‖uP‖ by ring,
      hPim, hMim]; ring
  have ha1 := Complex.arg_mem_Ioc uP; have ha2 := Complex.arg_mem_Ioc uM
  refine ⟨hkp, hkm, ?_⟩
  rcases hcase with hlt | ⟨hgt, hsum⟩
  · refine ⟨(α - β) / 2, (α + β) / 2, ?_, ?_, Or.inl ⟨hlt, by ring, by ring⟩⟩
    · have hm := abs_lt.mp hlt
      rw [hay, hax, Real.arctan2_mul_sin_cos (mul_pos hnP hnM) ⟨hm.1, hm.2.le⟩]; ring
    · have hm := abs_lt.mp hlt
      have hcp : 0 < Real.cos ((α - β) / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have hm2 : (α + β) / 2 ∈ Set.Ioc (-Real.pi) Real.pi :=
        ⟨by linarith [ha1.1, ha2.1], by linarith [ha1.2, ha2.2]⟩
      have hmul := Real.arctan2_mul_sin_cos (mul_pos (mul_pos hnP hnM) (mul_pos two_pos hcp)) hm2
      rw [hby, hbx, Real.sin_add_sin, Real.cos_add_cos,
        show ‖uP‖ * ‖uM‖ * (2 * Real.sin ((α + β) / 2) * Real.cos ((α - β) / 2)) =
          (‖uP‖ * ‖uM‖ * (2 * Real.cos ((α - β) / 2))) * Real.sin ((α + β) / 2) by ring,
        show ‖uP‖ * ‖uM‖ * (2 * Real.cos ((α + β) / 2) * Real.cos ((α - β) / 2)) =
          (‖uP‖ * ‖uM‖ * (2 * Real.cos ((α - β) / 2))) * Real.cos ((α + β) / 2) by ring]
      exact hmul
  · refine ⟨(α - β) / 2 - Real.pi, (α + β) / 2 + Real.pi, ?_, ?_,
      Or.inr ⟨hgt, hsum, by ring, by ring⟩⟩
    · have hm : α - β - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
        ⟨by linarith, by linarith [ha1.2, ha2.1]⟩
      have hs : Real.sin (α - β) = Real.sin (α - β - 2 * Real.pi) := by
        rw [← Real.sin_add_two_pi (α - β - 2 * Real.pi)]; ring_nf
      have hc : Real.cos (α - β) = Real.cos (α - β - 2 * Real.pi) := by
        rw [← Real.cos_add_two_pi (α - β - 2 * Real.pi)]; ring_nf
      rw [hay, hax, hs, hc, Real.arctan2_mul_sin_cos (mul_pos hnP hnM) hm]; ring
    · have hcn : 0 < -Real.cos ((α - β) / 2) := by
        rw [← Real.cos_sub_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [ha1.2, ha2.1]⟩
      have hm2 : (α + β) / 2 + Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
        ⟨by linarith [ha1.1, ha2.1], by linarith⟩
      have hmul := Real.arctan2_mul_sin_cos (mul_pos (mul_pos hnP hnM) (mul_pos two_pos hcn)) hm2
      have hs : Real.sin ((α + β) / 2) * Real.cos ((α - β) / 2) =
          (-Real.cos ((α - β) / 2)) * Real.sin ((α + β) / 2 + Real.pi) := by
        rw [Real.sin_add_pi]; ring
      have hc : Real.cos ((α + β) / 2) * Real.cos ((α - β) / 2) =
          (-Real.cos ((α - β) / 2)) * Real.cos ((α + β) / 2 + Real.pi) := by
        rw [Real.cos_add_pi]; ring
      rw [hby, hbx, Real.sin_add_sin, Real.cos_add_cos,
        show ‖uP‖ * ‖uM‖ * (2 * Real.sin ((α + β) / 2) * Real.cos ((α - β) / 2)) =
          (‖uP‖ * ‖uM‖ * (2 * -Real.cos ((α - β) / 2))) *
            Real.sin ((α + β) / 2 + Real.pi) by rw [mul_assoc 2, hs]; ring,
        show ‖uP‖ * ‖uM‖ * (2 * Real.cos ((α + β) / 2) * Real.cos ((α - β) / 2)) =
          (‖uP‖ * ‖uM‖ * (2 * -Real.cos ((α - β) / 2))) *
            Real.cos ((α + β) / 2 + Real.pi) by rw [mul_assoc 2, hc]; ring]
      exact hmul

theorem log30Generic_split19_of_arg_sub_lt_pi {w₁ w₂ : ℂ} (hw1 : w₁ ≠ 0) (hw2 : w₂ ≠ 0)
    (hne : w₁.re ≠ w₂.re) (hdiff : |Complex.arg w₁ - Complex.arg w₂| < Real.pi) :
    log30Generic rfl (split19 w₁ w₂) 0 0 =
      split19 ((Real.log ‖w₁‖ : ℂ) + (Complex.arg w₁ : ℂ) * Complex.I)
        ((Real.log ‖w₂‖ : ℂ) + (Complex.arg w₂ : ℂ) * Complex.I) := by
  obtain ⟨hgt, hlt⟩ := aPlus_aMinus_split19 hne
  rcases lt_or_gt_of_ne hne with hre_lt | hre_gt
  · obtain ⟨haP, haM, hunit⟩ := hlt hre_lt
    have hdiff' : |Complex.arg w₂ - Complex.arg w₁| < Real.pi := by rwa [abs_sub_comm]
    obtain ⟨hkp, hkm, ψ₁, ψ₂, hθ1, hθ2, hc⟩ := split19_arctans_of_perm hw2 hw1
      (by rw [haP]; ring) (by rw [haM]; ring) (Or.inr ⟨rfl, rfl⟩) (Or.inl hdiff')
    rcases hc with ⟨_, h1, h2⟩ | ⟨_, _⟩
    · have hu_eq : -ex19U = ex19M - ex19P := by
        rw [ex19P, ex19M, ← one_smul ℝ (1 : CliffordAlgebra (realCliffordForm 3 0))]; module
      have hev := log30Generic_split19_eval ((add_comm ex19M ex19P).trans ex19P_add_ex19M)
        hkp hkm (hunit.trans hu_eq) hθ1 hθ2
      rw [h1, h2] at hev; rw [hev, split19]; abel
    · exact False.elim (by linarith [(abs_lt.mp hdiff').2])
  · obtain ⟨haP, haM, hunit⟩ := hgt hre_gt
    obtain ⟨hkp, hkm, ψ₁, ψ₂, hθ1, hθ2, hc⟩ :=
      split19_arctans_of_perm hw1 hw2 haP haM (Or.inl ⟨rfl, rfl⟩) (Or.inl hdiff)
    rcases hc with ⟨_, h1, h2⟩ | ⟨_, _⟩
    · have hu_eq : ex19U = ex19P - ex19M := by
        rw [ex19P, ex19M, ← one_smul ℝ (1 : CliffordAlgebra (realCliffordForm 3 0))]; module
      have hev := log30Generic_split19_eval ex19P_add_ex19M hkp hkm (hunit.trans hu_eq) hθ1 hθ2
      rw [h1, h2] at hev; exact hev
    · exact False.elim (by linarith [(abs_lt.mp hdiff).2])

theorem log30Generic_split19_of_arg_sub_gt_pi {w₁ w₂ : ℂ} (hw1 : w₁ ≠ 0) (hw2 : w₂ ≠ 0)
    (hre : w₂.re < w₁.re) (hgt : Real.pi < Complex.arg w₁ - Complex.arg w₂)
    (hsum : Complex.arg w₁ + Complex.arg w₂ ≤ 0) :
    log30Generic rfl (split19 w₁ w₂) 0 0 =
      split19 ((Real.log ‖w₁‖ : ℂ) + (Complex.arg w₁ : ℂ) * Complex.I)
        ((Real.log ‖w₂‖ : ℂ) + ((Complex.arg w₂ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨haP, haM, hunit⟩ := (aPlus_aMinus_split19 hre.ne').1 hre
  obtain ⟨hkp, hkm, ψ₁, ψ₂, hθ1, hθ2, hc⟩ :=
    split19_arctans_of_perm hw1 hw2 haP haM (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨hgt, hsum⟩)
  rcases hc with ⟨hlt, _⟩ | ⟨_, _, h1, h2⟩
  · exact False.elim (by linarith [(abs_lt.mp hlt).2])
  · have hu_eq : ex19U = ex19P - ex19M := by
      rw [ex19P, ex19M, ← one_smul ℝ (1 : CliffordAlgebra (realCliffordForm 3 0))]; module
    have hev := log30Generic_split19_eval ex19P_add_ex19M hkp hkm (hunit.trans hu_eq) hθ1 hθ2
    rw [h1, h2] at hev; exact hev

end Ex19Spectral

end Papers.arxiv_2305_09469

end
