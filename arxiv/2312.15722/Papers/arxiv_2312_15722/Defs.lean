module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Abdalmoaty, Jared Miller, Mingzhou
   Yin, Roy S. Smith, "Frequency-Domain Identification of Discrete-Time Systems using
   Sum-of-Rational Optimization", arXiv:2312.15722 (v1), https://arxiv.org/abs/2312.15722v1, DOI:
   https://doi.org/10.3929/ethz-b-000646581. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.SchurCohnMatrix
public import PaperLib.Optimization.SumOfSquares.SumOfRatios
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Definitions and Core Bridges for Sum-of-Rational System Identification

This module sets up the canonical carrier types, real polynomial reformulations, support sets,
standing assumptions, and optimization programs for frequency-domain identification of discrete-time
SISO LTI models via sum-of-rational optimization (`arXiv:2312.15722v1`), proved under standard Lean
axioms.

## Main declarations

- **Parameter split (`Fin n ⊕ Fin n → ℝ`)**: `aPart`, `bPart`, `mkParam`, `polyA`, `polyB`, and
  `card_paramIndex`.
- **Transfer function and frequency-domain MSE**: `denPolyVal`, `numPolyVal`, `transferFunction`,
  `denPolyVal_exp_eq_aeval_antiRecip`, `weightedFreqMSE`, `weightedFreqMSE_nonneg`.
- **Sum-of-ratios real polynomials**: `qRePoly`, `qImPoly`, `qPoly`, `pRePoly`, `pImPoly`, `pPoly`,
  evaluation identities (`eval_qPoly`, `eval_qPoly_pos_iff`, `eval_qPoly_mkParam`, `eval_pPoly`),
  bounded-degree SOS and degree bounds (`isBoundedDegreeSOS_qPoly`, `isBoundedDegreeSOS_pPoly`,
  `totalDegree_qPoly_le`, `polyHalfDegree_qPoly_le`, `totalDegree_pPoly_le`,
  `polyHalfDegree_pPoly_le`), and `weightedFreqMSE_eq_sumOfRatiosEval`.
- **Support sets and assumptions**: `K0Set`, `schurCohnPMI`, `schurStableOpen`,
  `schurStableMargin`, `KsSet`, `regularLocus`, `Assumption1`, `Assumption2`, together with
  closedness, openness, margin inclusion, symmetry, PMI half-degree bound, and compactness.
- **Optimization problems**: `sysidOpt`, `sysidOptEReal`, `sysidRatOpt`, `sysidRatOptEReal`,
  `sysidMeasLP`, `sysidMeasLPEReal`, `sysidSDP_K0`, `sysidSDP_K0EReal`, `sysidSDP_Ks`,
  `sysidSDP_KsEReal`, with boundedness-below and regular-locus equivalence bridges.

## Source correspondence

Corresponds to `arXiv:2312.15722v1`:
- `sections/introduction.tex`:
  - `\eqref{eq:transfer_function}`: `denPolyVal`, `numPolyVal`, `transferFunction`.
  - `\eqref{eq:gain_datas}`, `\eqref{eq:mse_plant}`, `\eqref{eq:gain_base}`: `weightedFreqMSE`,
    `sysidOpt`, `sysidOptEReal`.
- `sections/rational_sysid.tex`:
  - `\label{assum1}`, `\label{assum2}`: `Assumption1`, `Assumption2`, `K0Set`, `regularLocus`.
  - `\eqref{eq:stable_pmi_orig}`, `\eqref{eq:stable_pmi}`, `\label{rmk:compact_delta}`:
    `schurCohnPMI`, `schurStableOpen`, `schurStableMargin`, `KsSet`, `isClosed_KsSet`,
    `isCompact_KsSet`.
  - `\eqref{eq:per_residual}`, `\eqref{eq:poly_base}`, `\eqref{eq:gain_rat}`: `qRePoly`, `qImPoly`,
    `qPoly`, `pRePoly`, `pImPoly`, `pPoly`, `sysidRatOpt`, `sysidRatOptEReal`,
    `sysidOpt_eq_sysidRatOpt_of_subset_regularLocus`.
  - `\eqref{eq:rational_meas_sparse}`: `sysidMeasLP`, `sysidMeasLPEReal`.
- `sections/rational_sdp.tex`:
  - `\eqref{eq:sum_of_rational_lmi}`: `sysidSDP_K0`, `sysidSDP_K0EReal`, `sysidSDP_Ks`,
    `sysidSDP_KsEReal`, `bddBelow_sysidSDP_K0`, `bddBelow_sysidSDP_Ks`.

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for the source-paper errata regarding
the unguarded `\label{thm:meas_lower_bound}` claim (`sections/rational_sysid.tex:171-202`) and the
index typo in Table 1 (`sections/rational_sdp.tex:58`).
-/

public section

open Complex MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2312_15722

/-! ### 1. Parameter split (`Fin n ⊕ Fin n → ℝ`) -/

/-- Denominator coefficient vector `a : Fin n → ℝ` extracted from `(a, b) : Fin n ⊕ Fin n → ℝ`. -/
def aPart {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) : Fin n → ℝ := fun k ↦ x (Sum.inl k)
theorem aPart_def {n : ℕ} : (aPart (n := n)) = fun x k ↦ x (Sum.inl k) := by rfl
@[simp, grind =] theorem aPart_apply {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    aPart x k = x (Sum.inl k) := by rfl

/-- Numerator coefficient vector `b : Fin n → ℝ` extracted from `(a, b) : Fin n ⊕ Fin n → ℝ`. -/
def bPart {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) : Fin n → ℝ := fun k ↦ x (Sum.inr k)
theorem bPart_def {n : ℕ} : (bPart (n := n)) = fun x k ↦ x (Sum.inr k) := by rfl
@[simp, grind =] theorem bPart_apply {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    bPart x k = x (Sum.inr k) := by rfl

/-- Combine parameter vectors `a b : Fin n → ℝ` into a joint point `Fin n ⊕ Fin n → ℝ`. -/
def mkParam {n : ℕ} (a b : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ := Sum.elim a b
theorem mkParam_def {n : ℕ} (a b : Fin n → ℝ) : mkParam a b = Sum.elim a b := by rfl
@[simp, grind =] theorem mkParam_apply {n : ℕ} (a b : Fin n → ℝ) (i : Fin n ⊕ Fin n) :
    mkParam a b i = Sum.elim a b i := by rfl

@[simp, grind =] theorem aPart_mkParam {n : ℕ} (a b : Fin n → ℝ) :
    aPart (mkParam a b) = a := by rfl
@[simp, grind =] theorem bPart_mkParam {n : ℕ} (a b : Fin n → ℝ) :
    bPart (mkParam a b) = b := by rfl
@[simp, grind =] theorem mkParam_aPart_bPart {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) :
    mkParam (aPart x) (bPart x) = x := by ext i; cases i <;> rfl

/-- Coordinate polynomials `a_k` in `MvPolynomial (Fin n ⊕ Fin n) ℝ`. -/
noncomputable def polyA (n : ℕ) : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  fun k ↦ MvPolynomial.X (Sum.inl k)
theorem polyA_def (n : ℕ) : polyA n = fun k ↦ MvPolynomial.X (Sum.inl k) := by rfl
@[simp, grind =] theorem polyA_apply (n : ℕ) (k : Fin n) :
    polyA n k = MvPolynomial.X (Sum.inl k) := by rfl

/-- Coordinate polynomials `b_k` in `MvPolynomial (Fin n ⊕ Fin n) ℝ`. -/
noncomputable def polyB (n : ℕ) : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  fun k ↦ MvPolynomial.X (Sum.inr k)
theorem polyB_def (n : ℕ) : polyB n = fun k ↦ MvPolynomial.X (Sum.inr k) := by rfl
@[simp, grind =] theorem polyB_apply (n : ℕ) (k : Fin n) :
    polyB n k = MvPolynomial.X (Sum.inr k) := by rfl

theorem eval_polyA {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    MvPolynomial.eval x (polyA n k) = aPart x k := by simp
theorem eval_polyB {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    MvPolynomial.eval x (polyB n k) = bPart x k := by simp

theorem totalDegree_polyA_le (n : ℕ) (k : Fin n) : (polyA n k).totalDegree ≤ 1 := by
  rw [polyA_apply]; exact (MvPolynomial.totalDegree_X _).le
theorem totalDegree_polyB_le (n : ℕ) (k : Fin n) : (polyB n k).totalDegree ≤ 1 := by
  rw [polyB_apply]; exact (MvPolynomial.totalDegree_X _).le

/-- Cardinality of `Fin n ⊕ Fin n` is `2 * n`. -/
theorem card_paramIndex (n : ℕ) : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]

/-! ### 2. Transfer function and weighted frequency-domain MSE -/

/-- Denominator polynomial `1 + ∑_{k=1}^n a_k z^{-k}` evaluated at `z : ℂ`. -/
noncomputable def denPolyVal {n : ℕ} (a : Fin n → ℝ) (z : ℂ) : ℂ :=
  1 + ∑ k : Fin n, (a k : ℂ) * z⁻¹ ^ (k.1 + 1)
theorem denPolyVal_def {n : ℕ} (a : Fin n → ℝ) :
    denPolyVal a = fun z ↦ 1 + ∑ k : Fin n, (a k : ℂ) * z⁻¹ ^ (k.1 + 1) := by rfl
@[grind =] theorem denPolyVal_apply {n : ℕ} (a : Fin n → ℝ) (z : ℂ) :
    denPolyVal a z = 1 + ∑ k : Fin n, (a k : ℂ) * z⁻¹ ^ (k.1 + 1) := by rfl

/-- Numerator polynomial `∑_{k=1}^n b_k z^{-k}` evaluated at `z : ℂ`. -/
noncomputable def numPolyVal {n : ℕ} (b : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ k : Fin n, (b k : ℂ) * z⁻¹ ^ (k.1 + 1)
theorem numPolyVal_def {n : ℕ} (b : Fin n → ℝ) :
    numPolyVal b = fun z ↦ ∑ k : Fin n, (b k : ℂ) * z⁻¹ ^ (k.1 + 1) := by rfl
@[grind =] theorem numPolyVal_apply {n : ℕ} (b : Fin n → ℝ) (z : ℂ) :
    numPolyVal b z = ∑ k : Fin n, (b k : ℂ) * z⁻¹ ^ (k.1 + 1) := by rfl

/-- Discrete-time rational transfer function `G(z; (a, b)) = B(z⁻¹) / (1 + A(z⁻¹))`. -/
noncomputable def transferFunction {n : ℕ} (a b : Fin n → ℝ) (z : ℂ) : ℂ :=
  numPolyVal b z / denPolyVal a z
theorem transferFunction_def {n : ℕ} (a b : Fin n → ℝ) :
    transferFunction a b = fun z ↦ numPolyVal b z / denPolyVal a z := by rfl
@[simp, grind =] theorem transferFunction_apply {n : ℕ} (a b : Fin n → ℝ) (z : ℂ) :
    transferFunction a b z = numPolyVal b z / denPolyVal a z := by rfl

/-- On the unit circle `z = exp (I * ω)`, `denPolyVal a z` equals the evaluation of
`Polynomial.schurCohnAntiRecipPoly n a` at `exp (-I * ω)`. -/
theorem denPolyVal_exp_eq_aeval_antiRecip {n : ℕ} (a : Fin n → ℝ) (ω : ℝ) :
    denPolyVal a (Complex.exp (Complex.I * ω)) =
      Polynomial.aeval (Complex.exp (-Complex.I * ω)) (Polynomial.schurCohnAntiRecipPoly n a) := by
  rw [denPolyVal_apply, Polynomial.aeval_schurCohnAntiRecipPoly, ← Complex.exp_neg, neg_mul]
  rfl

/-- Weighted frequency-domain mean squared residual `J_D(a, b)` across frequencies `ω`. -/
noncomputable def weightedFreqMSE {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (a b : Fin n → ℝ) : ℝ :=
  ∑ f : Fin N_f, ‖W f * (G f - transferFunction a b (Complex.exp (Complex.I * ω f)))‖ ^ 2
theorem weightedFreqMSE_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ) :
    weightedFreqMSE (n := n) ω G W = fun a b ↦
      ∑ f : Fin N_f, ‖W f * (G f - transferFunction a b (Complex.exp (Complex.I * ω f)))‖ ^ 2 := by
  rfl
@[grind =] theorem weightedFreqMSE_apply {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (a b : Fin n → ℝ) : weightedFreqMSE ω G W a b =
      ∑ f : Fin N_f, ‖W f * (G f - transferFunction a b (Complex.exp (Complex.I * ω f)))‖ ^ 2 := by
  rfl
theorem weightedFreqMSE_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (a b : Fin n → ℝ) : 0 ≤ weightedFreqMSE ω G W a b :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### 3. Real numerator and denominator polynomials `p_f`, `q_f` -/

private lemma exp_inv_pow_eq (ω : ℝ) (k : ℕ) :
    (Complex.exp (Complex.I * ω))⁻¹ ^ (k + 1) =
      Complex.exp (-(((k + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I) := by
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma exp_inv_pow_re (ω : ℝ) (k : ℕ) :
    ((Complex.exp (Complex.I * ω))⁻¹ ^ (k + 1)).re = Real.cos (((k + 1 : ℕ) : ℝ) * ω) := by
  rw [exp_inv_pow_eq, show -(((k + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I =
    (((-(((k + 1 : ℕ) : ℝ) * ω)) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Real.cos_neg]

private lemma exp_inv_pow_im (ω : ℝ) (k : ℕ) :
    ((Complex.exp (Complex.I * ω))⁻¹ ^ (k + 1)).im = -Real.sin (((k + 1 : ℕ) : ℝ) * ω) := by
  rw [exp_inv_pow_eq, show -(((k + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I =
    (((-(((k + 1 : ℕ) : ℝ) * ω)) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_one, zero_mul, add_zero, zero_add, Real.sin_neg]

private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp
private lemma im_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by simp

private lemma totalDegree_finsetSum_le' {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {m : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ m) :
    (∑ i ∈ s, f i).totalDegree ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_sub_le' {σ : Type*} {p q : MvPolynomial σ ℝ} {m : ℕ}
    (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ m) : (p - q).totalDegree ≤ m := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hp <|
    (show (-q).totalDegree ≤ q.totalDegree by
      rw [show -q = (-1 : ℝ) • q by simp]; exact MvPolynomial.totalDegree_smul_le _ _).trans hq)

/-- Real part polynomial `Re(1 + A(e^{-I ω}))` of degree at most `1`. -/
noncomputable def qRePoly (n : ℕ) (ω : ℝ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  1 + ∑ k : Fin n, C (Real.cos (((k.1 + 1 : ℕ) : ℝ) * ω)) * polyA n k
theorem qRePoly_def (n : ℕ) (ω : ℝ) : qRePoly n ω =
    1 + ∑ k : Fin n, C (Real.cos (((k.1 + 1 : ℕ) : ℝ) * ω)) * polyA n k := by rfl

/-- Imaginary part polynomial `Im(1 + A(e^{-I ω}))` of degree at most `1`. -/
noncomputable def qImPoly (n : ℕ) (ω : ℝ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  -∑ k : Fin n, C (Real.sin (((k.1 + 1 : ℕ) : ℝ) * ω)) * polyA n k
theorem qImPoly_def (n : ℕ) (ω : ℝ) :
    qImPoly n ω = -∑ k : Fin n, C (Real.sin (((k.1 + 1 : ℕ) : ℝ) * ω)) * polyA n k := by rfl

/-- Real denominator polynomial `q_f(a) = ‖1 + A(e^{-I ω})‖^2`. -/
noncomputable def qPoly (n : ℕ) (ω : ℝ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  qRePoly n ω ^ 2 + qImPoly n ω ^ 2
theorem qPoly_def (n : ℕ) (ω : ℝ) : qPoly n ω = qRePoly n ω ^ 2 + qImPoly n ω ^ 2 := by rfl

/-- Real part polynomial `Re(W G (1 + A(e^{-I ω})) - W B(e^{-I ω}))` of degree at most `1`. -/
noncomputable def pRePoly (n : ℕ) (ω : ℝ) (G W : ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  C (W * G).re +
    ∑ k : Fin n, C (W * G * Complex.exp (-(((k.1 + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I)).re *
      polyA n k -
    ∑ k : Fin n, C (W * Complex.exp (-(((k.1 + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I)).re * polyB n k
theorem pRePoly_def (n : ℕ) (ω : ℝ) (G W : ℂ) : pRePoly n ω G W = C (W * G).re +
    ∑ k : Fin n, C (W * G * Complex.exp (-(((k.1 + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I)).re *
      polyA n k -
    ∑ k : Fin n,
      C (W * Complex.exp (-(((k.1 + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I)).re * polyB n k := by rfl

/-- Imaginary part polynomial `Im(W G (1 + A(e^{-I ω})) - W B(e^{-I ω}))` of degree at most `1`. -/
noncomputable def pImPoly (n : ℕ) (ω : ℝ) (G W : ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  C (W * G).im +
    ∑ k : Fin n, C (W * G * Complex.exp (-(((k.1 + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I)).im *
      polyA n k -
    ∑ k : Fin n, C (W * Complex.exp (-(((k.1 + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I)).im * polyB n k
theorem pImPoly_def (n : ℕ) (ω : ℝ) (G W : ℂ) : pImPoly n ω G W = C (W * G).im +
    ∑ k : Fin n, C (W * G * Complex.exp (-(((k.1 + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I)).im *
      polyA n k -
    ∑ k : Fin n,
      C (W * Complex.exp (-(((k.1 + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I)).im * polyB n k := by rfl

/-- Real numerator polynomial `p_f(a, b) = ‖W G (1 + A(e^{-I ω})) - W B(e^{-I ω})‖^2`. -/
noncomputable def pPoly (n : ℕ) (ω : ℝ) (G W : ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  pRePoly n ω G W ^ 2 + pImPoly n ω G W ^ 2
theorem pPoly_def (n : ℕ) (ω : ℝ) (G W : ℂ) :
    pPoly n ω G W = pRePoly n ω G W ^ 2 + pImPoly n ω G W ^ 2 := by rfl

theorem totalDegree_qRePoly_le (n : ℕ) (ω : ℝ) : (qRePoly n ω).totalDegree ≤ 1 := by
  rw [qRePoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  exact totalDegree_finsetSum_le' Finset.univ _ fun k _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_polyA_le n k)

theorem totalDegree_qImPoly_le (n : ℕ) (ω : ℝ) : (qImPoly n ω).totalDegree ≤ 1 := by
  rw [qImPoly_def, show -(∑ k : Fin n, C (Real.sin (((k.1 + 1 : ℕ) : ℝ) * ω)) * polyA n k) =
    (-1 : ℝ) • ∑ k : Fin n, C (Real.sin (((k.1 + 1 : ℕ) : ℝ) * ω)) * polyA n k by simp]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans
    (totalDegree_finsetSum_le' Finset.univ _ fun k _ ↦ ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_polyA_le n k)

theorem totalDegree_pRePoly_le (n : ℕ) (ω : ℝ) (G W : ℂ) :
    (pRePoly n ω G W).totalDegree ≤ 1 := by
  rw [pRePoly_def]
  refine totalDegree_sub_le' ((MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le 1)) ?_)) ?_
  · exact totalDegree_finsetSum_le' Finset.univ _ fun k _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_polyA_le n k)
  · exact totalDegree_finsetSum_le' Finset.univ _ fun k _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_polyB_le n k)

theorem totalDegree_pImPoly_le (n : ℕ) (ω : ℝ) (G W : ℂ) :
    (pImPoly n ω G W).totalDegree ≤ 1 := by
  rw [pImPoly_def]
  refine totalDegree_sub_le' ((MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le 1)) ?_)) ?_
  · exact totalDegree_finsetSum_le' Finset.univ _ fun k _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_polyA_le n k)
  · exact totalDegree_finsetSum_le' Finset.univ _ fun k _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_polyB_le n k)

theorem eval_qRePoly {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (ω : ℝ) :
    MvPolynomial.eval x (qRePoly n ω) =
      (denPolyVal (aPart x) (Complex.exp (Complex.I * ω))).re := by
  rw [qRePoly_def, denPolyVal_apply]
  simp only [map_add, map_one, map_sum, map_mul, eval_C, eval_polyA, Complex.add_re,
    Complex.one_re, Complex.re_sum, re_ofReal_mul, exp_inv_pow_re, mul_comm (aPart x _)]

theorem eval_qImPoly {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (ω : ℝ) :
    MvPolynomial.eval x (qImPoly n ω) =
      (denPolyVal (aPart x) (Complex.exp (Complex.I * ω))).im := by
  rw [qImPoly_def, denPolyVal_apply]
  simp only [map_neg, map_sum, map_mul, eval_C, eval_polyA, Complex.add_im, Complex.one_im,
    zero_add, Complex.im_sum, im_ofReal_mul, exp_inv_pow_im, mul_comm (aPart x _)]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (neg_mul _ _).symm

@[simp, grind =] theorem eval_qPoly {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (ω : ℝ) :
    MvPolynomial.eval x (qPoly n ω) =
      ‖denPolyVal (aPart x) (Complex.exp (Complex.I * ω))‖ ^ 2 := by
  rw [qPoly_def, map_add, map_pow, map_pow, eval_qRePoly, eval_qImPoly,
    Complex.sq_norm, Complex.normSq_apply, sq, sq]

theorem eval_qPoly_nonneg {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (ω : ℝ) :
    0 ≤ MvPolynomial.eval x (qPoly n ω) := by rw [eval_qPoly]; positivity

theorem eval_qPoly_pos_iff {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (ω : ℝ) :
    0 < MvPolynomial.eval x (qPoly n ω) ↔
      denPolyVal (aPart x) (Complex.exp (Complex.I * ω)) ≠ 0 := by
  rw [eval_qPoly, sq_pos_iff, norm_ne_zero_iff]

theorem eval_qPoly_mkParam {n : ℕ} (a b : Fin n → ℝ) (ω : ℝ) :
    MvPolynomial.eval (mkParam a b) (qPoly n ω) =
      ‖denPolyVal a (Complex.exp (Complex.I * ω))‖ ^ 2 := by
  rw [eval_qPoly, aPart_mkParam]

theorem eval_pRePoly {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (ω : ℝ) (G W : ℂ) :
    MvPolynomial.eval x (pRePoly n ω G W) =
      (W * G * denPolyVal (aPart x) (Complex.exp (Complex.I * ω)) -
        W * numPolyVal (bPart x) (Complex.exp (Complex.I * ω))).re := by
  rw [pRePoly_def, denPolyVal_apply, numPolyVal_apply]
  have hexp (k : Fin n) :
      Complex.exp (-(((k.1 + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I) =
        (Complex.exp (Complex.I * ω))⁻¹ ^ (k.1 + 1) := (exp_inv_pow_eq ω k.1).symm
  simp_rw [hexp, map_sub, map_add, map_sum, map_mul, eval_C, eval_polyA, eval_polyB,
    mul_add, Finset.mul_sum, Complex.sub_re, Complex.add_re, Complex.re_sum, mul_one]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm (W * G) (aPart x k : ℂ), re_ofReal_mul, mul_comm (aPart x k)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm W (bPart x k : ℂ), re_ofReal_mul, mul_comm (bPart x k)]

theorem eval_pImPoly {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (ω : ℝ) (G W : ℂ) :
    MvPolynomial.eval x (pImPoly n ω G W) =
      (W * G * denPolyVal (aPart x) (Complex.exp (Complex.I * ω)) -
        W * numPolyVal (bPart x) (Complex.exp (Complex.I * ω))).im := by
  rw [pImPoly_def, denPolyVal_apply, numPolyVal_apply]
  have hexp (k : Fin n) :
      Complex.exp (-(((k.1 + 1 : ℕ) : ℝ) * ω : ℂ) * Complex.I) =
        (Complex.exp (Complex.I * ω))⁻¹ ^ (k.1 + 1) := (exp_inv_pow_eq ω k.1).symm
  simp_rw [hexp, map_sub, map_add, map_sum, map_mul, eval_C, eval_polyA, eval_polyB,
    mul_add, Finset.mul_sum, Complex.sub_im, Complex.add_im, Complex.im_sum, mul_one]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm (W * G) (aPart x k : ℂ), im_ofReal_mul, mul_comm (aPart x k)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm W (bPart x k : ℂ), im_ofReal_mul, mul_comm (bPart x k)]

@[simp, grind =] theorem eval_pPoly {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (ω : ℝ) (G W : ℂ) :
    MvPolynomial.eval x (pPoly n ω G W) =
      ‖W * G * denPolyVal (aPart x) (Complex.exp (Complex.I * ω)) -
        W * numPolyVal (bPart x) (Complex.exp (Complex.I * ω))‖ ^ 2 := by
  rw [pPoly_def, map_add, map_pow, map_pow, eval_pRePoly, eval_pImPoly,
    Complex.sq_norm, Complex.normSq_apply, sq, sq]

theorem eval_pPoly_mkParam {n : ℕ} (a b : Fin n → ℝ) (ω : ℝ) (G W : ℂ) :
    MvPolynomial.eval (mkParam a b) (pPoly n ω G W) =
      ‖W * G * denPolyVal a (Complex.exp (Complex.I * ω)) -
        W * numPolyVal b (Complex.exp (Complex.I * ω))‖ ^ 2 := by
  rw [eval_pPoly, aPart_mkParam, bPart_mkParam]

theorem eval_pPoly_nonneg {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) (ω : ℝ) (G W : ℂ) :
    0 ≤ MvPolynomial.eval x (pPoly n ω G W) := by rw [eval_pPoly]; positivity

theorem isBoundedDegreeSOS_qPoly (n : ℕ) (ω : ℝ) : IsBoundedDegreeSOS 1 (qPoly n ω) := by
  rw [qPoly_def]
  exact (isBoundedDegreeSOS_sq (totalDegree_qRePoly_le n ω)).add
    (isBoundedDegreeSOS_sq (totalDegree_qImPoly_le n ω))

theorem isBoundedDegreeSOS_pPoly (n : ℕ) (ω : ℝ) (G W : ℂ) :
    IsBoundedDegreeSOS 1 (pPoly n ω G W) := by
  rw [pPoly_def]
  exact (isBoundedDegreeSOS_sq (totalDegree_pRePoly_le n ω G W)).add
    (isBoundedDegreeSOS_sq (totalDegree_pImPoly_le n ω G W))

theorem totalDegree_qPoly_le (n : ℕ) (ω : ℝ) : (qPoly n ω).totalDegree ≤ 2 :=
  (isBoundedDegreeSOS_qPoly n ω).totalDegree_le
theorem polyHalfDegree_qPoly_le (n : ℕ) (ω : ℝ) : polyHalfDegree (qPoly n ω) ≤ 1 :=
  polyHalfDegree_le_iff.mpr (totalDegree_qPoly_le n ω)

theorem totalDegree_pPoly_le (n : ℕ) (ω : ℝ) (G W : ℂ) : (pPoly n ω G W).totalDegree ≤ 2 :=
  (isBoundedDegreeSOS_pPoly n ω G W).totalDegree_le
theorem polyHalfDegree_pPoly_le (n : ℕ) (ω : ℝ) (G W : ℂ) :
    polyHalfDegree (pPoly n ω G W) ≤ 1 :=
  polyHalfDegree_le_iff.mpr (totalDegree_pPoly_le n ω G W)

/-- Where all frequency denominators are nonzero, `weightedFreqMSE` equals `sumOfRatiosEval`
for `(pPoly, qPoly)` at `mkParam a b`. -/
theorem weightedFreqMSE_eq_sumOfRatiosEval {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {a b : Fin n → ℝ} (hden : ∀ f : Fin N_f, denPolyVal a (Complex.exp (Complex.I * ω f)) ≠ 0) :
    weightedFreqMSE ω G W a b =
      sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f))
        (mkParam a b) := by
  rw [weightedFreqMSE_apply, sumOfRatiosEval_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [eval_pPoly_mkParam, eval_qPoly_mkParam, transferFunction_apply, ← div_pow, ← norm_div]
  congr 2; have hd := hden f; field_simp

theorem weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) {x : Fin n ⊕ Fin n → ℝ}
    (hden : ∀ f : Fin N_f, denPolyVal (aPart x) (Complex.exp (Complex.I * ω f)) ≠ 0) :
    weightedFreqMSE ω G W (aPart x) (bPart x) =
      sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) x := by
  simpa [mkParam_aPart_bPart] using
    weightedFreqMSE_eq_sumOfRatiosEval ω G W (a := aPart x) (b := bPart x) hden

/-! ### 4. Support sets and standing assumptions -/

/-- A priori bounded basic semialgebraic support set `K_0 = basicClosedSet Gset`. -/
def K0Set {n : ℕ} (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) : Set (Fin n ⊕ Fin n → ℝ) :=
  MvPolynomial.basicClosedSet Gset
theorem K0Set_def {n : ℕ} (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) :
    K0Set Gset = MvPolynomial.basicClosedSet Gset := by rfl
@[simp, grind =] theorem mem_K0Set_iff {n : ℕ} {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    {x : Fin n ⊕ Fin n → ℝ} :
    x ∈ K0Set Gset ↔ ∀ g ∈ Gset, 0 ≤ MvPolynomial.eval x g := MvPolynomial.mem_basicClosedSet_iff

theorem isClosed_K0Set {n : ℕ} (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) :
    IsClosed (K0Set Gset) := MvPolynomial.isClosed_basicClosedSet Gset

theorem K0Set_eq_basicClosedSet_inter_pmiSet_empty {n : ℕ}
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) :
    K0Set Gset =
      MvPolynomial.basicClosedSet Gset ∩
        pmiSet (0 : Matrix Empty Empty (MvPolynomial (Fin n ⊕ Fin n) ℝ)) := by
  rw [K0Set_def, pmiSet_empty, Set.inter_univ]

/-- Multivariate Schur–Cohn PMI matrix `Ξ(a) - δ I_n` over `MvPolynomial (Fin n ⊕ Fin n) ℝ`. -/
noncomputable def schurCohnPMI (n : ℕ) (δ : ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
  MvPolynomial.schurCohnPolyMatrix n (polyA n) -
    (C δ : MvPolynomial (Fin n ⊕ Fin n) ℝ) •
      (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℝ))
theorem schurCohnPMI_def (n : ℕ) (δ : ℝ) : schurCohnPMI n δ =
    MvPolynomial.schurCohnPolyMatrix n (polyA n) -
      (C δ : MvPolynomial (Fin n ⊕ Fin n) ℝ) •
        (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℝ)) := by rfl
@[grind =] theorem schurCohnPMI_apply (n : ℕ) (δ : ℝ) (i j : Fin n) : schurCohnPMI n δ i j =
    MvPolynomial.schurCohnPolyMatrix n (polyA n) i j - if i = j then C δ else 0 := by
  rw [schurCohnPMI_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Entrywise evaluation of `schurCohnPMI n δ` at `x` recovers
`schurCohnMatrix n (aPart x) - δ • 1`. -/
theorem map_eval_schurCohnPMI (n : ℕ) (δ : ℝ) (x : Fin n ⊕ Fin n → ℝ) :
    (schurCohnPMI n δ).map (MvPolynomial.eval x) =
      Polynomial.schurCohnMatrix n (aPart x) - δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h1 := MvPolynomial.map_eval_schurCohnPolyMatrix n (polyA n) x
  simp only [eval_polyA] at h1
  ext i j
  have h1ij := congrFun (congrFun h1 i) j
  simp only [Matrix.map_apply, schurCohnPMI_apply, map_sub, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply] at h1ij ⊢
  rw [h1ij]; split_ifs <;> simp

theorem schurCohnPMI_isSymm (n : ℕ) (δ : ℝ) : (schurCohnPMI n δ)ᵀ = schurCohnPMI n δ := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.transpose_apply, schurCohnPMI_apply, MvPolynomial.schurCohnPolyMatrix_apply]
  congr 1
  · exact Finset.sum_congr rfl fun r _ ↦ by ring
  · simp [eq_comm]

theorem pmiHalfDegree_schurCohnPMI_le (n : ℕ) (δ : ℝ) :
    pmiHalfDegree (schurCohnPMI n δ) ≤ 1 := by
  rw [pmiHalfDegree_le_iff]; intro i j; rw [polyHalfDegree_le_iff, schurCohnPMI_apply]
  refine totalDegree_sub_le'
    (MvPolynomial.totalDegree_schurCohnPolyMatrix_le (totalDegree_polyA_le n) i j) ?_
  split_ifs <;> simp

/-- Open Schur-stable parameter set `S = {(a, b) | Ξ(a) ≻ 0}`. -/
def schurStableOpen (n : ℕ) : Set (Fin n ⊕ Fin n → ℝ) :=
  {x | (Polynomial.schurCohnMatrix n (aPart x)).PosDef}
theorem schurStableOpen_def (n : ℕ) :
    schurStableOpen n = {x | (Polynomial.schurCohnMatrix n (aPart x)).PosDef} := by rfl
@[simp, grind =] theorem mem_schurStableOpen_iff {n : ℕ} {x : Fin n ⊕ Fin n → ℝ} :
    x ∈ schurStableOpen n ↔ (Polynomial.schurCohnMatrix n (aPart x)).PosDef := by
  rw [schurStableOpen_def]; rfl

theorem mem_schurStableOpen_iff_hasRootsInUnitDisk {n : ℕ} {x : Fin n ⊕ Fin n → ℝ} :
    x ∈ schurStableOpen n ↔ (Polynomial.schurCohnRecipPoly n (aPart x)).HasRootsInUnitDisk := by
  rw [mem_schurStableOpen_iff, Matrix.posDef_schurCohnMatrix_iff_hasRootsInUnitDisk]

theorem isOpen_schurStableOpen (n : ℕ) : IsOpen (schurStableOpen n) := by
  have ha : Continuous (aPart (n := n)) :=
    continuous_pi fun k ↦ continuous_apply (Sum.inl k)
  rw [schurStableOpen_def]
  exact (Matrix.isOpen_setOf_posDef_schurCohnMatrix n).preimage ha

/-- Closed `δ`-margin Schur-stable parameter set `S_δ = {(a, b) | Ξ(a) - δ I_n succeq 0}`. -/
noncomputable def schurStableMargin (n : ℕ) (δ : ℝ) : Set (Fin n ⊕ Fin n → ℝ) :=
  pmiSet (schurCohnPMI n δ)
theorem schurStableMargin_def (n : ℕ) (δ : ℝ) :
    schurStableMargin n δ = pmiSet (schurCohnPMI n δ) := by rfl
@[simp, grind =] theorem mem_schurStableMargin_iff {n : ℕ} {δ : ℝ} {x : Fin n ⊕ Fin n → ℝ} :
    x ∈ schurStableMargin n δ ↔
      (Polynomial.schurCohnMatrix n (aPart x) - δ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  rw [schurStableMargin_def, mem_pmiSet_iff, map_eval_schurCohnPMI]

theorem isClosed_schurStableMargin (n : ℕ) (δ : ℝ) : IsClosed (schurStableMargin n δ) :=
  schurStableMargin_def n δ ▸ isClosed_pmiSet (schurCohnPMI n δ)

theorem schurStableMargin_subset_schurStableOpen {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    schurStableMargin n δ ⊆ schurStableOpen n := fun _ hx ↦
  mem_schurStableOpen_iff.mpr
    (Matrix.posDef_schurCohnMatrix_of_sub_smul_posSemidef hδ (mem_schurStableMargin_iff.mp hx))

/-- Stabilized support set `K_s = K_0 ∩ S_δ`. -/
noncomputable def KsSet {n : ℕ} (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) :
    Set (Fin n ⊕ Fin n → ℝ) := K0Set Gset ∩ schurStableMargin n δ
theorem KsSet_def {n : ℕ} (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) :
    KsSet Gset δ = K0Set Gset ∩ schurStableMargin n δ := by rfl
theorem KsSet_eq_basicClosedSet_inter_pmiSet {n : ℕ}
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) :
    KsSet Gset δ = MvPolynomial.basicClosedSet Gset ∩ pmiSet (schurCohnPMI n δ) := by rfl
@[grind =] theorem mem_KsSet_iff {n : ℕ} {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {δ : ℝ}
    {x : Fin n ⊕ Fin n → ℝ} :
    x ∈ KsSet Gset δ ↔ x ∈ K0Set Gset ∧ x ∈ schurStableMargin n δ := by rw [KsSet_def]; rfl

theorem isClosed_KsSet {n : ℕ} (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) :
    IsClosed (KsSet Gset δ) :=
  KsSet_def Gset δ ▸ (isClosed_K0Set Gset).inter (isClosed_schurStableMargin n δ)

/-- Under the Archimedean compactness representation condition, `KsSet Gset δ` is compact
(Remark 1). -/
theorem isCompact_KsSet {n : ℕ} {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule) (δ : ℝ) :
    IsCompact (KsSet Gset δ) := by
  rw [KsSet_eq_basicClosedSet_inter_pmiSet]
  refine isCompact_basicClosedSet_inter_pmiSet ?_ (schurCohnPMI n δ)
  rw [← MvPolynomial.basicClosedSet_quadraticModuleClosure Gset]
  exact hArch.isCompact_basicClosedSet

/-- Regular locus where all denominator evaluations `1 + A(e^{-I ω_f})` are nonzero. -/
noncomputable def regularLocus (n N_f : ℕ) (ω : Fin N_f → ℝ) : Set (Fin n ⊕ Fin n → ℝ) :=
  {x | ∀ f : Fin N_f, denPolyVal (aPart x) (Complex.exp (Complex.I * ω f)) ≠ 0}
theorem regularLocus_def (n N_f : ℕ) (ω : Fin N_f → ℝ) : regularLocus n N_f ω =
    {x | ∀ f : Fin N_f, denPolyVal (aPart x) (Complex.exp (Complex.I * ω f)) ≠ 0} := by rfl
@[simp, grind =] theorem mem_regularLocus_iff {n N_f : ℕ} {ω : Fin N_f → ℝ}
    {x : Fin n ⊕ Fin n → ℝ} : x ∈ regularLocus n N_f ω ↔
      ∀ f : Fin N_f, denPolyVal (aPart x) (Complex.exp (Complex.I * ω f)) ≠ 0 := by
  rw [regularLocus_def]; rfl

/-- Standing Assumption 1: `Gset` is a finite BSA generator set whose quadratic
module is Archimedean and whose locus `K0Set Gset` contains `(aStar, bStar)`. -/
def Assumption1 {n : ℕ} (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ))
    (aStar bStar : Fin n → ℝ) : Prop :=
  Gset.Finite ∧ (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule ∧
    mkParam aStar bStar ∈ K0Set Gset
theorem assumption1_def {n : ℕ} (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ))
    (aStar bStar : Fin n → ℝ) : Assumption1 Gset aStar bStar =
      (Gset.Finite ∧ (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule ∧
        mkParam aStar bStar ∈ K0Set Gset) := by rfl
@[grind =] theorem assumption1_iff {n : ℕ} {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    {aStar bStar : Fin n → ℝ} : Assumption1 Gset aStar bStar ↔
      Gset.Finite ∧ (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule ∧
        mkParam aStar bStar ∈ K0Set Gset := by rw [assumption1_def]

theorem Assumption1.isCompact_K0Set {n : ℕ} {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    {aStar bStar : Fin n → ℝ} (h : Assumption1 Gset aStar bStar) : IsCompact (K0Set Gset) := by
  rw [K0Set_def, ← MvPolynomial.basicClosedSet_quadraticModuleClosure Gset]
  exact (assumption1_iff.mp h).2.1.isCompact_basicClosedSet

theorem Assumption1.isCompact_KsSet {n : ℕ} {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    {aStar bStar : Fin n → ℝ} (h : Assumption1 Gset aStar bStar) (δ : ℝ) :
    IsCompact (KsSet Gset δ) :=
  Papers.arxiv_2312_15722.isCompact_KsSet (assumption1_iff.mp h).2.1 δ

/-- Standing Assumption 2: there exists a point in `K0Set Gset` where all
denominator evaluations at frequencies `ω` are nonzero. -/
def Assumption2 {n N_f : ℕ} (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ))
    (ω : Fin N_f → ℝ) : Prop := (K0Set Gset ∩ regularLocus n N_f ω).Nonempty
theorem assumption2_def {n N_f : ℕ} (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ))
    (ω : Fin N_f → ℝ) :
    Assumption2 Gset ω = (K0Set Gset ∩ regularLocus n N_f ω).Nonempty := by rfl
@[grind =] theorem assumption2_iff {n N_f : ℕ} {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    {ω : Fin N_f → ℝ} :
    Assumption2 Gset ω ↔ (K0Set Gset ∩ regularLocus n N_f ω).Nonempty := by rw [assumption2_def]

/-! ### 5. Optimization programs and bridge lemmas -/

/-- Real-valued system identification optimization objective `P^*` (`\eqref{eq:gain_base}`). -/
noncomputable def sysidOpt {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : ℝ :=
  sInf ((fun x ↦ weightedFreqMSE ω G W (aPart x) (bPart x)) '' K)
theorem sysidOpt_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) :
    sysidOpt ω G W K = sInf ((fun x ↦ weightedFreqMSE ω G W (aPart x) (bPart x)) '' K) := by rfl

theorem bddBelow_sysidOpt {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) :
    BddBelow ((fun x ↦ weightedFreqMSE ω G W (aPart x) (bPart x)) '' K) :=
  ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ weightedFreqMSE_nonneg ω G W _ _⟩

theorem sysidOpt_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : 0 ≤ sysidOpt ω G W K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [sysidOpt_def]
  · rw [sysidOpt_def]
    exact le_csInf (hKne.image _) fun _ ⟨_, _, hv⟩ ↦ hv ▸ weightedFreqMSE_nonneg ω G W _ _

theorem sysidOpt_le_eval {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {K : Set (Fin n ⊕ Fin n → ℝ)} {x : Fin n ⊕ Fin n → ℝ} (hx : x ∈ K) :
    sysidOpt ω G W K ≤ weightedFreqMSE ω G W (aPart x) (bPart x) :=
  sysidOpt_def ω G W K ▸ csInf_le (bddBelow_sysidOpt ω G W K) ⟨x, hx, rfl⟩

/-- Extended-real system identification optimization objective (`⊤` when `K = ∅`). -/
noncomputable def sysidOptEReal {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : EReal :=
  ⨅ x ∈ K, (weightedFreqMSE ω G W (aPart x) (bPart x) : EReal)
theorem sysidOptEReal_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : sysidOptEReal ω G W K =
      ⨅ x ∈ K, (weightedFreqMSE ω G W (aPart x) (bPart x) : EReal) := by rfl
@[simp] theorem sysidOptEReal_empty {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ) :
    sysidOptEReal (n := n) ω G W ∅ = ⊤ := by simp [sysidOptEReal_def]

theorem sysidOptEReal_le_eval {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {K : Set (Fin n ⊕ Fin n → ℝ)} {x : Fin n ⊕ Fin n → ℝ} (hx : x ∈ K) :
    sysidOptEReal ω G W K ≤ (weightedFreqMSE ω G W (aPart x) (bPart x) : EReal) :=
  sysidOptEReal_def ω G W K ▸ iInf₂_le x hx

theorem sysidOptEReal_eq_coe_sysidOpt {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {K : Set (Fin n ⊕ Fin n → ℝ)} (hKne : K.Nonempty) :
    sysidOptEReal ω G W K = (sysidOpt ω G W K : EReal) := by
  rw [sysidOptEReal_def, sysidOpt_def]
  refine le_antisymm ?_ (le_iInf₂ fun x hx ↦
    EReal.coe_le_coe_iff.mpr (csInf_le (bddBelow_sysidOpt ω G W K) ⟨x, hx, rfl⟩))
  obtain ⟨x₀, hx₀⟩ := hKne
  have hle {x} (hx : x ∈ K) :
      (⨅ y ∈ K, (weightedFreqMSE ω G W (aPart y) (bPart y) : EReal)) ≤
        (weightedFreqMSE ω G W (aPart x) (bPart x) : EReal) := iInf₂_le x hx
  cases hval : (⨅ y ∈ K, (weightedFreqMSE ω G W (aPart y) (bPart y) : EReal)) with
  | bot => exact bot_le
  | top => exact absurd (hval ▸ hle hx₀) (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr (le_csInf ⟨_, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hv⟩ ↦
      EReal.coe_le_coe_iff.mp (hv ▸ hval ▸ hle hx))

/-- Real-valued sum-of-ratios reformulation (`\eqref{eq:gain_rat}`). -/
noncomputable def sysidRatOpt {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : ℝ :=
  sumOfRatiosOpt (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) K
theorem sysidRatOpt_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : sysidRatOpt ω G W K =
      sumOfRatiosOpt (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) K := by rfl

theorem bddBelow_sysidRatOpt {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : BddBelow
      (sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) '' K) :=
  ⟨0, fun _ ⟨x, _, hv⟩ ↦ by
    rw [← hv, sumOfRatiosEval_apply]
    exact Finset.sum_nonneg fun f _ ↦
      div_nonneg (eval_pPoly_nonneg x (ω f) (G f) (W f)) (eval_qPoly_nonneg x (ω f))⟩

theorem bddBelow_sysidRatOpt_of_subset {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {K K' : Set (Fin n ⊕ Fin n → ℝ)} (hK : K ⊆ K') (hbdd : BddBelow
      (sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) '' K')) :
    BddBelow (sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f))
      (fun f ↦ qPoly n (ω f)) '' K) :=
  hbdd.mono (Set.image_mono hK)

theorem sysidRatOpt_le_eval {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {K : Set (Fin n ⊕ Fin n → ℝ)} {x : Fin n ⊕ Fin n → ℝ} (hx : x ∈ K) :
    sysidRatOpt ω G W K ≤ sumOfRatiosEval
      (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) x :=
  sysidRatOpt_def ω G W K ▸ sumOfRatiosOpt_le_eval (bddBelow_sysidRatOpt ω G W K) hx

/-- Extended-real sum-of-ratios reformulation (`⊤` when `K = ∅`). -/
noncomputable def sysidRatOptEReal {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : EReal :=
  sumOfRatiosOptEReal (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) K
theorem sysidRatOptEReal_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : sysidRatOptEReal ω G W K =
      sumOfRatiosOptEReal (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) K := by
  rfl
@[simp] theorem sysidRatOptEReal_empty {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ) :
    sysidRatOptEReal (n := n) ω G W ∅ = ⊤ := by
  simp [sysidRatOptEReal_def]

theorem sysidRatOptEReal_le_eval {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {K : Set (Fin n ⊕ Fin n → ℝ)} {x : Fin n ⊕ Fin n → ℝ} (hx : x ∈ K) :
    sysidRatOptEReal ω G W K ≤ (sumOfRatiosEval
      (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) x : EReal) :=
  sysidRatOptEReal_def ω G W K ▸ sumOfRatiosOptEReal_le_eval hx

theorem sysidRatOptEReal_eq_coe_sysidRatOpt {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {K : Set (Fin n ⊕ Fin n → ℝ)} (hKne : K.Nonempty) :
    sysidRatOptEReal ω G W K = (sysidRatOpt ω G W K : EReal) :=
  sysidRatOptEReal_def ω G W K ▸ sysidRatOpt_def ω G W K ▸
    sumOfRatiosOptEReal_eq_coe_sumOfRatiosOpt hKne (bddBelow_sysidRatOpt ω G W K)

/-- Real-valued measure LP relaxation (`\eqref{eq:rational_meas_sparse}`). -/
noncomputable def sysidMeasLP {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : ℝ :=
  sumOfRatiosMeasLP (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) K
theorem sysidMeasLP_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : sysidMeasLP ω G W K =
      sumOfRatiosMeasLP (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) K := by rfl

/-- Extended-real measure LP relaxation (`\eqref{eq:rational_meas_sparse}`). -/
noncomputable def sysidMeasLPEReal {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : EReal :=
  sumOfRatiosMeasLPEReal (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) K
theorem sysidMeasLPEReal_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : sysidMeasLPEReal ω G W K = sumOfRatiosMeasLPEReal
      (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) K := by rfl
@[simp] theorem sysidMeasLPEReal_empty {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ) :
    sysidMeasLPEReal (n := n) ω G W ∅ = ⊤ := by
  simp [sysidMeasLPEReal_def]

/-- Real-valued order-`d` SDP relaxation over `K_0` (`\eqref{eq:sum_of_rational_lmi}`). -/
noncomputable def sysidSDP_K0 {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (d : ℕ) : ℝ :=
  sumOfRatiosSDP (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) Gset
    (0 : Matrix Empty Empty (MvPolynomial (Fin n ⊕ Fin n) ℝ)) d (fun _ ↦ 1)
theorem sysidSDP_K0_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (d : ℕ) : sysidSDP_K0 ω G W Gset d =
      sumOfRatiosSDP (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) Gset
        (0 : Matrix Empty Empty (MvPolynomial (Fin n ⊕ Fin n) ℝ)) d (fun _ ↦ 1) := by rfl

/-- Extended-real order-`d` SDP relaxation over `K_0` (`\eqref{eq:sum_of_rational_lmi}`). -/
noncomputable def sysidSDP_K0EReal {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (d : ℕ) : EReal :=
  sumOfRatiosSDPEReal (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) Gset
    (0 : Matrix Empty Empty (MvPolynomial (Fin n ⊕ Fin n) ℝ)) d (fun _ ↦ 1)
theorem sysidSDP_K0EReal_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (d : ℕ) : sysidSDP_K0EReal ω G W Gset d =
      sumOfRatiosSDPEReal (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) Gset
        (0 : Matrix Empty Empty (MvPolynomial (Fin n ⊕ Fin n) ℝ)) d (fun _ ↦ 1) := by rfl

/-- Real-valued order-`d` SDP relaxation over `K_s` (`\eqref{eq:sum_of_rational_lmi}`). -/
noncomputable def sysidSDP_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) (d : ℕ) : ℝ :=
  sumOfRatiosSDP (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) Gset
    (schurCohnPMI n δ) d (fun _ ↦ 1)
theorem sysidSDP_Ks_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) (d : ℕ) :
    sysidSDP_Ks ω G W Gset δ d =
      sumOfRatiosSDP (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) Gset
        (schurCohnPMI n δ) d (fun _ ↦ 1) := by rfl

/-- Extended-real order-`d` SDP relaxation over `K_s` (`\eqref{eq:sum_of_rational_lmi}`). -/
noncomputable def sysidSDP_KsEReal {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) (d : ℕ) : EReal :=
  sumOfRatiosSDPEReal (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) Gset
    (schurCohnPMI n δ) d (fun _ ↦ 1)
theorem sysidSDP_KsEReal_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) (d : ℕ) :
    sysidSDP_KsEReal ω G W Gset δ d =
      sumOfRatiosSDPEReal (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) Gset
        (schurCohnPMI n δ) d (fun _ ↦ 1) := by rfl

/-- Boundedness below of the order-`d` SDP relaxation over `K_0` for every `d : ℕ`. -/
theorem bddBelow_sysidSDP_K0 {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (d : ℕ) :
    BddBelow {v | ∃ L_μ L_ν,
      IsSumOfRatiosSDPFeasible d (fun _ : Fin N_f ↦ 1) Gset
        (0 : Matrix Empty Empty (MvPolynomial (Fin n ⊕ Fin n) ℝ))
        (fun f ↦ qPoly n (ω f)) L_μ L_ν ∧
      v = sumOfRatiosSDPObj (fun f ↦ pPoly n (ω f) (G f) (W f)) L_ν} :=
  bddBelow_sumOfRatiosSDP_of_isBoundedDegreeSOS fun f ↦
    (isBoundedDegreeSOS_pPoly n (ω f) (G f) (W f)).mono (Nat.le_add_left 1 d)

/-- Boundedness below of the order-`d` SDP relaxation over `K_s` for every `d : ℕ`. -/
theorem bddBelow_sysidSDP_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) (d : ℕ) :
    BddBelow {v | ∃ L_μ L_ν,
      IsSumOfRatiosSDPFeasible d (fun _ : Fin N_f ↦ 1) Gset (schurCohnPMI n δ)
        (fun f ↦ qPoly n (ω f)) L_μ L_ν ∧
      v = sumOfRatiosSDPObj (fun f ↦ pPoly n (ω f) (G f) (W f)) L_ν} :=
  bddBelow_sumOfRatiosSDP_of_isBoundedDegreeSOS fun f ↦
    (isBoundedDegreeSOS_pPoly n (ω f) (G f) (W f)).mono (Nat.le_add_left 1 d)

/-- On any subset `K ⊆ regularLocus n N_f ω`, `sysidOpt` equals `sysidRatOpt`. -/
theorem sysidOpt_eq_sysidRatOpt_of_subset_regularLocus {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) {K : Set (Fin n ⊕ Fin n → ℝ)} (hK : K ⊆ regularLocus n N_f ω) :
    sysidOpt ω G W K = sysidRatOpt ω G W K := by
  rw [sysidOpt_def, sysidRatOpt_def, sumOfRatiosOpt_def]
  congr 1; ext v; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W
      (mem_regularLocus_iff.mp (hK hx))).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W
      (mem_regularLocus_iff.mp (hK hx))⟩

/-- On any subset `K ⊆ regularLocus n N_f ω`, `sysidOptEReal` equals `sysidRatOptEReal`. -/
theorem sysidOptEReal_eq_sysidRatOptEReal_of_subset_regularLocus {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) {K : Set (Fin n ⊕ Fin n → ℝ)} (hK : K ⊆ regularLocus n N_f ω) :
    sysidOptEReal ω G W K = sysidRatOptEReal ω G W K := by
  rw [sysidOptEReal_def, sysidRatOptEReal_def, sumOfRatiosOptEReal_def]
  refine iInf_congr fun x ↦ iInf_congr fun hx ↦ ?_
  rw [weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W (mem_regularLocus_iff.mp (hK hx))]

end Papers.arxiv_2312_15722
